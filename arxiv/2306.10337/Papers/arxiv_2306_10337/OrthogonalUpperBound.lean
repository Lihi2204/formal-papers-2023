module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randal E. Bryant, "Notes on "Bounds on
   BDD-Based Bucket Elimination''", arXiv:2306.10337, https://arxiv.org/abs/2306.10337. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10337.PHPTraceP
public import Papers.arxiv_2306_10337.PHPTraceH
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial ROBDD Upper Bounds for Orthogonal-Order Bucket Elimination (`PH` and `HP`)

This module proves that when the BDD variable ordering and the bucket elimination ordering are
orthogonal on `PHPₙ` (`main.tex:175-183, 358-384, 432-478`), **every** intermediate ROBDD in the
full execution trace of `runBucketElim` has size at most `2 + 32 * n * (n + 1) * (n + 2)` (`O(n³)`):

* **PH** (`bddOrder = holeMajorOrder n`, `bucketOrder = pigeonMajorOrder n`): every trace ROBDD
  satisfies `IsPTraceFn n u.eval`, which factors at every level of `holeMajorOrder n` through at
  most `32 * (n + 2)` states.
* **HP** (`bddOrder = pigeonMajorOrder n`, `bucketOrder = holeMajorOrder n`): every trace ROBDD
  satisfies `IsHTraceFn n u.eval`, which factors at every level of `pigeonMajorOrder n` through at
  most `32 * (n + 2)` states.

Together with `Papers.arxiv_2306_10337.SingleOrderLowerBound`, this establishes the complete
exponential-vs-polynomial separation between single-order (`PP`, `HH`) and orthogonal-order
(`PH`, `HP`) BDD-based bucket elimination on `PHPₙ`.

## Main results

* `Papers.arxiv_2306_10337.card_nodes_le_of_isPTraceFn`: `O(n³)` ROBDD size bound under
  `holeMajorOrder n` for any function in `IsPTraceFn n`.
* `Papers.arxiv_2306_10337.ph_bucketElim_poly_upper_bound`: for all `n : ℕ`, every ROBDD in the
  trace of `runBucketElim (holeMajorOrder n) (pigeonMajorOrder n) (phpCNF n)` has at most
  `2 + 32 * n * (n + 1) * (n + 2)` nodes.
* `Papers.arxiv_2306_10337.card_nodes_le_of_isHTraceFn`: `O(n³)` ROBDD size bound under
  `pigeonMajorOrder n` for any function in `IsHTraceFn n`.
* `Papers.arxiv_2306_10337.hp_bucketElim_poly_upper_bound`: for all `n : ℕ`, every ROBDD in the
  trace of `runBucketElim (pigeonMajorOrder n) (holeMajorOrder n) (phpCNF n)` has at most
  `2 + 32 * n * (n + 1) * (n + 2)` nodes.
-/

public section

namespace Papers.arxiv_2306_10337

open Cslib.Logic.PL

/-! ### Uniform state-bound and reusable prefix-suffix factorization helpers -/

private theorem card_nodes_le_of_uniform_state {n : ℕ}
    (πᵥ : PHPVar n ≃ Fin (n * (n + 1))) {u : OBDD (PHPVar n)} (hu : u.IsROBDD πᵥ)
    (S : Type*) [Fintype S] (hB : Fintype.card S ≤ 32 * (n + 2))
    (state : Fin (n * (n + 1)) → (PHPVar n → Bool) → S)
    (hdet : ∀ (k : Fin (n * (n + 1))) (τ₁ τ₂ : PHPVar n → Bool), state k τ₁ = state k τ₂ →
      ∀ ρ : PHPVar n → Bool, u.eval (OBDD.splice πᵥ k τ₁ ρ) = u.eval (OBDD.splice πᵥ k τ₂ ρ)) :
    u.nodes.card ≤ 2 + 32 * n * (n + 1) * (n + 2) := by
  have h := OBDD.card_nodes_le_of_state_bound πᵥ hu (fun _ => S) state hdet
  have hsum : (∑ _k : Fin (n * (n + 1)), Fintype.card S) ≤
      n * (n + 1) * (32 * (n + 2)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simpa using Nat.mul_le_mul_left (n * (n + 1)) hB
  have heq : n * (n + 1) * (32 * (n + 2)) = 32 * n * (n + 1) * (n + 2) := by ring
  omega

private theorem card_nodes_le_of_le_one {n : ℕ} (hn : n ≤ 1)
    (πᵥ : PHPVar n ≃ Fin (n * (n + 1))) {u : OBDD (PHPVar n)} (hu : u.IsROBDD πᵥ) :
    u.nodes.card ≤ 2 + 32 * n * (n + 1) * (n + 2) := by
  have hcard : Fintype.card (PHPVar n → Bool) ≤ 32 * (n + 2) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    interval_cases n <;> decide
  exact card_nodes_le_of_uniform_state πᵥ hu (PHPVar n → Bool) hcard
    (fun _ τ => τ) (fun _ _ _ h _ => by rw [h])

private theorem card_nodes_le_of_false {n : ℕ} (πᵥ : PHPVar n ≃ Fin (n * (n + 1)))
    {u : OBDD (PHPVar n)} (hu : u.IsROBDD πᵥ) (hf : ∀ σ, u.eval σ = false) :
    u.nodes.card ≤ 2 + 32 * n * (n + 1) * (n + 2) :=
  card_nodes_le_of_uniform_state πᵥ hu Unit (by simp; omega)
    (fun _ _ => ()) (fun _ _ _ _ _ => by rw [hf, hf])

private theorem card_nodes_le_of_pigeonClause {n : ℕ} (πᵥ : PHPVar n ≃ Fin (n * (n + 1)))
    {u : OBDD (PHPVar n)} (hu : u.IsROBDD πᵥ) (j₀ : Fin (n + 1))
    (hf : ∀ σ, u.eval σ = (phpPigeonClause n j₀).eval σ) :
    u.nodes.card ≤ 2 + 32 * n * (n + 1) * (n + 2) := by
  let state : Fin (n * (n + 1)) → (PHPVar n → Bool) → Bool := fun k τ =>
    decide (∃ i : Fin n, (πᵥ (i, j₀) : ℕ) < k.val ∧ τ (i, j₀) = true)
  refine card_nodes_le_of_uniform_state πᵥ hu Bool (by simp; omega) state ?_
  intro k τ₁ τ₂ hs ρ
  have hs' : (∃ i : Fin n, (πᵥ (i, j₀) : ℕ) < k.val ∧ τ₁ (i, j₀) = true) ↔
      (∃ i : Fin n, (πᵥ (i, j₀) : ℕ) < k.val ∧ τ₂ (i, j₀) = true) := by
    simpa [state, decide_eq_decide] using hs
  have hsplit : ∀ τ : PHPVar n → Bool,
      (phpPigeonClause n j₀).eval (OBDD.splice πᵥ k τ ρ) = true ↔
        (∃ i : Fin n, (πᵥ (i, j₀) : ℕ) < k.val ∧ τ (i, j₀) = true) ∨
        (∃ i : Fin n, k.val ≤ (πᵥ (i, j₀) : ℕ) ∧ ρ (i, j₀) = true) := by
    intro τ
    rw [eval_phpPigeonClause]
    constructor
    · rintro ⟨i, hi⟩
      rw [OBDD.splice_eq_ite] at hi
      split_ifs at hi with hlt
      · exact Or.inl ⟨i, hlt, hi⟩
      · exact Or.inr ⟨i, Nat.le_of_not_lt hlt, hi⟩
    · rintro (⟨i, hlt, hi⟩ | ⟨i, hge, hi⟩)
      · exact ⟨i, by rw [OBDD.splice_of_lt _ _ _ hlt]; exact hi⟩
      · exact ⟨i, by rw [OBDD.splice_of_ge _ _ _ hge]; exact hi⟩
  rw [hf, hf, Bool.eq_iff_iff, hsplit τ₁, hsplit τ₂, hs']

private theorem card_nodes_le_of_holeClause {n : ℕ} (πᵥ : PHPVar n ≃ Fin (n * (n + 1)))
    {u : OBDD (PHPVar n)} (hu : u.IsROBDD πᵥ) (i₀ : Fin n) (j₀ k₀ : Fin (n + 1))
    (hf : ∀ σ, u.eval σ = (phpHoleClause n i₀ j₀ k₀).eval σ) :
    u.nodes.card ≤ 2 + 32 * n * (n + 1) * (n + 2) := by
  let state : Fin (n * (n + 1)) → (PHPVar n → Bool) → Bool × Bool := fun k τ =>
    (if (πᵥ (i₀, j₀) : ℕ) < k.val then τ (i₀, j₀) else false,
     if (πᵥ (i₀, k₀) : ℕ) < k.val then τ (i₀, k₀) else false)
  refine card_nodes_le_of_uniform_state πᵥ hu (Bool × Bool) (by simp; omega) state ?_
  intro k τ₁ τ₂ hs ρ
  have h1 := congrArg Prod.fst hs
  have h2 := congrArg Prod.snd hs
  dsimp only [state] at h1 h2
  have hsp1 : OBDD.splice πᵥ k τ₁ ρ (i₀, j₀) = OBDD.splice πᵥ k τ₂ ρ (i₀, j₀) := by
    rw [OBDD.splice_eq_ite, OBDD.splice_eq_ite]
    split_ifs with hlt
    · simpa [hlt] using h1
    · rfl
  have hsp2 : OBDD.splice πᵥ k τ₁ ρ (i₀, k₀) = OBDD.splice πᵥ k τ₂ ρ (i₀, k₀) := by
    rw [OBDD.splice_eq_ite, OBDD.splice_eq_ite]
    split_ifs with hlt
    · simpa [hlt] using h2
    · rfl
  rw [hf, hf, Bool.eq_iff_iff, eval_phpHoleClause, eval_phpHoleClause, hsp1, hsp2]

/-- Generic prefix-suffix factorization for `holeClausesPrefix n t s r` under ANY variable order. -/
private theorem holeClausesPrefix_splice_eq {n : ℕ} (πᵥ : PHPVar n ≃ Fin (n * (n + 1)))
    (t : Fin n) (s : Fin (n + 1)) (r : ℕ) (k : Fin (n * (n + 1))) (τ₁ τ₂ ρ : PHPVar n → Bool)
    (hpts : (if (πᵥ (t, s) : ℕ) < k.val then τ₁ (t, s) else false) =
            (if (πᵥ (t, s) : ℕ) < k.val then τ₂ (t, s) else false))
    (hpre : decide (∀ j ∈ ((List.finRange (n + 1)).filter (s < ·)).take r,
              (πᵥ (t, j) : ℕ) < k.val → τ₁ (t, j) = false) =
            decide (∀ j ∈ ((List.finRange (n + 1)).filter (s < ·)).take r,
              (πᵥ (t, j) : ℕ) < k.val → τ₂ (t, j) = false)) :
    holeClausesPrefix n t s r (OBDD.splice πᵥ k τ₁ ρ) =
      holeClausesPrefix n t s r (OBDD.splice πᵥ k τ₂ ρ) := by
  have hsp_ts : OBDD.splice πᵥ k τ₁ ρ (t, s) = OBDD.splice πᵥ k τ₂ ρ (t, s) := by
    rw [OBDD.splice_eq_ite, OBDD.splice_eq_ite]
    split_ifs with hlt
    · simpa [hlt] using hpts
    · rfl
  have hpre_iff :
      (∀ j ∈ ((List.finRange (n + 1)).filter (s < ·)).take r,
        (πᵥ (t, j) : ℕ) < k.val → τ₁ (t, j) = false) ↔
      (∀ j ∈ ((List.finRange (n + 1)).filter (s < ·)).take r,
        (πᵥ (t, j) : ℕ) < k.val → τ₂ (t, j) = false) := by
    simpa [decide_eq_decide] using hpre
  have hiff : ∀ τ : PHPVar n → Bool,
      holeClausesPrefix n t s r (OBDD.splice πᵥ k τ ρ) = true ↔
        OBDD.splice πᵥ k τ ρ (t, s) = false ∨
        ((∀ j ∈ ((List.finRange (n + 1)).filter (s < ·)).take r,
            (πᵥ (t, j) : ℕ) < k.val → τ (t, j) = false) ∧
         (∀ j ∈ ((List.finRange (n + 1)).filter (s < ·)).take r,
            k.val ≤ (πᵥ (t, j) : ℕ) → ρ (t, j) = false)) := by
    intro τ
    rw [holeClausesPrefix_eq_all, List.all_eq_true]
    simp only [eval_phpHoleClause]
    constructor
    · intro hall
      by_cases hts : OBDD.splice πᵥ k τ ρ (t, s) = false
      · exact Or.inl hts
      · refine Or.inr ⟨fun j hj hlt => ?_, fun j hj hge => ?_⟩
        · rcases hall j hj with h1 | h2
          · exact absurd h1 hts
          · rwa [OBDD.splice_of_lt _ _ _ hlt] at h2
        · rcases hall j hj with h1 | h2
          · exact absurd h1 hts
          · rwa [OBDD.splice_of_ge _ _ _ hge] at h2
    · rintro (hts | ⟨h1, h2⟩) j hj
      · exact Or.inl hts
      · right
        rw [OBDD.splice_eq_ite]
        split_ifs with hlt
        · exact h1 j hj hlt
        · exact h2 j hj (Nat.le_of_not_lt hlt)
  rw [Bool.eq_iff_iff, hiff τ₁, hiff τ₂, hsp_ts, hpre_iff]

/-- Generic prefix-suffix factorization for `holeRowFreeFrom n t s` under ANY variable order. -/
private theorem holeRowFreeFrom_splice_eq {n : ℕ} (πᵥ : PHPVar n ≃ Fin (n * (n + 1)))
    (t : Fin n) (s : ℕ) (k : Fin (n * (n + 1))) (τ₁ τ₂ ρ : PHPVar n → Bool)
    (hz : (∀ j : Fin (n + 1), s ≤ j.val → (πᵥ (t, j) : ℕ) < k.val → τ₁ (t, j) = false) ↔
          (∀ j : Fin (n + 1), s ≤ j.val → (πᵥ (t, j) : ℕ) < k.val → τ₂ (t, j) = false)) :
    holeRowFreeFrom n t s (OBDD.splice πᵥ k τ₁ ρ) =
      holeRowFreeFrom n t s (OBDD.splice πᵥ k τ₂ ρ) := by
  have hsp : ∀ τ : PHPVar n → Bool,
      holeRowFreeFrom n t s (OBDD.splice πᵥ k τ ρ) = true ↔
        (∀ j : Fin (n + 1), s ≤ j.val → (πᵥ (t, j) : ℕ) < k.val → τ (t, j) = false) ∧
        (∀ j : Fin (n + 1), s ≤ j.val → k.val ≤ (πᵥ (t, j) : ℕ) → ρ (t, j) = false) := by
    intro τ
    rw [holeRowFreeFrom_eq_decide, decide_eq_true_eq]
    constructor
    · intro hall
      exact ⟨fun j hjs hlt => by have := hall j hjs; rwa [OBDD.splice_of_lt _ _ _ hlt] at this,
        fun j hjs hge => by have := hall j hjs; rwa [OBDD.splice_of_ge _ _ _ hge] at this⟩
    · rintro ⟨h1, h2⟩ j hjs
      rw [OBDD.splice_eq_ite]
      split_ifs with hlt
      · exact h1 j hjs hlt
      · exact h2 j hjs (Nat.le_of_not_lt hlt)
  rw [Bool.eq_iff_iff, hsp τ₁, hsp τ₂, hz]

/-- Generic splitting of a predicate count on `Fin m` around a pivot index `j₀ : Fin m`. -/
private theorem card_filter_split_pivot {m : ℕ} (j₀ : Fin m) (P : Fin m → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun j : Fin m => j.val < j₀.val ∧ P j).card +
      (if P j₀ then 1 else 0) +
      (Finset.univ.filter fun j : Fin m => j₀.val < j.val ∧ P j).card := by
  have hunion : Finset.univ.filter P =
      (Finset.univ.filter fun j : Fin m => j.val < j₀.val ∧ P j) ∪
      (if P j₀ then {j₀} else ∅) ∪
      (Finset.univ.filter fun j : Fin m => j₀.val < j.val ∧ P j) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_trichotomy j.val j₀.val with hlt | heq | hgt
    · have hne : j ≠ j₀ := fun h => hlt.ne (congrArg Fin.val h)
      split_ifs <;> simp [hlt, hne, Nat.not_lt_of_gt hlt]
    · have hjeq : j = j₀ := Fin.ext heq
      subst hjeq
      split_ifs with hp <;> simp [hp]
    · have hne : j ≠ j₀ := fun h => hgt.ne' (congrArg Fin.val h)
      split_ifs <;> simp [hgt, hne, Nat.not_lt_of_gt hgt]
  have hd1 : Disjoint
      (Finset.univ.filter fun j : Fin m => j.val < j₀.val ∧ P j)
      (if P j₀ then {j₀} else ∅) := by
    split_ifs
    · rw [Finset.disjoint_singleton_right]; simp
    · exact Finset.disjoint_empty_right _
  have hd2 : Disjoint
      ((Finset.univ.filter fun j : Fin m => j.val < j₀.val ∧ P j) ∪ (if P j₀ then {j₀} else ∅))
      (Finset.univ.filter fun j : Fin m => j₀.val < j.val ∧ P j) := by
    rw [Finset.disjoint_union_left]
    constructor
    · rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
    · split_ifs
      · rw [Finset.disjoint_singleton_left]; simp
      · exact Finset.disjoint_empty_left _
  rw [hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  split_ifs <;> simp

private theorem card_filter_eq_of_split_pivot {m : ℕ} (j₀ : Fin m)
    (P₁ P₂ : Fin m → Prop) [DecidablePred P₁] [DecidablePred P₂]
    (hlt : (Finset.univ.filter fun j : Fin m => j.val < j₀.val ∧ P₁ j).card =
           (Finset.univ.filter fun j : Fin m => j.val < j₀.val ∧ P₂ j).card)
    (heq : P₁ j₀ ↔ P₂ j₀)
    (hgt : (Finset.univ.filter fun j : Fin m => j₀.val < j.val ∧ P₁ j).card =
           (Finset.univ.filter fun j : Fin m => j₀.val < j.val ∧ P₂ j).card) :
    (Finset.univ.filter P₁).card = (Finset.univ.filter P₂).card := by
  rw [card_filter_split_pivot j₀ P₁, card_filter_split_pivot j₀ P₂, hlt, hgt]
  simp only [heq]

/-! ### PH upper bound (`holeMajorOrder` for BDD, `pigeonMajorOrder` for buckets) -/

private theorem holeMajor_lt_iff_coords {n : ℕ} (k : Fin (n * (n + 1))) (p : PHPVar n) :
    let q := (holeMajorOrder n).symm k
    (holeMajorOrder n p : ℕ) < k.val ↔ p.2.val < q.2.val ∨ (p.2 = q.2 ∧ p.1.val < q.1.val) := by
  dsimp only
  have h1 : (holeMajorOrder n p : ℕ) < k.val ↔
      holeMajorOrder n p < holeMajorOrder n ((holeMajorOrder n).symm k) := by
    rw [Equiv.apply_symm_apply]; rfl
  rw [h1, holeMajorOrder_lt_iff]
  rfl

private theorem holeMajor_splice_col_lt {n : ℕ} (k : Fin (n * (n + 1))) (τ ρ : PHPVar n → Bool)
    {j : Fin (n + 1)} (hj : j.val < ((holeMajorOrder n).symm k).2.val) (i : Fin n) :
    OBDD.splice (holeMajorOrder n) k τ ρ (i, j) = τ (i, j) :=
  OBDD.splice_of_lt _ _ _ ((holeMajor_lt_iff_coords k (i, j)).mpr (Or.inl hj))

private theorem holeMajor_splice_col_gt {n : ℕ} (k : Fin (n * (n + 1))) (τ ρ : PHPVar n → Bool)
    {j : Fin (n + 1)} (hj : ((holeMajorOrder n).symm k).2.val < j.val) (i : Fin n) :
    OBDD.splice (holeMajorOrder n) k τ ρ (i, j) = ρ (i, j) := by
  apply OBDD.splice_of_ge
  by_contra hlt
  have h := (holeMajor_lt_iff_coords k (i, j)).mp (Nat.lt_of_not_ge hlt)
  dsimp only at h
  rcases h with h1 | ⟨h1, _⟩
  · omega
  · have : j.val = ((holeMajorOrder n).symm k).2.val := congrArg Fin.val h1; omega

private theorem holeMajor_remPigeonPlaced_lt {n t : ℕ} (k : Fin (n * (n + 1)))
    (τ ρ : PHPVar n → Bool) {j : Fin (n + 1)}
    (hj : j.val < ((holeMajorOrder n).symm k).2.val) :
    remPigeonPlaced n t j (OBDD.splice (holeMajorOrder n) k τ ρ) = remPigeonPlaced n t j τ := by
  rw [remPigeonPlaced_eq_decide, remPigeonPlaced_eq_decide, decide_eq_decide]
  exact exists_congr fun i => and_congr_right fun _ => by
    rw [holeMajor_splice_col_lt k τ ρ hj i]

private theorem holeMajor_remPigeonPlaced_gt {n t : ℕ} (k : Fin (n * (n + 1)))
    (τ ρ : PHPVar n → Bool) {j : Fin (n + 1)}
    (hj : ((holeMajorOrder n).symm k).2.val < j.val) :
    remPigeonPlaced n t j (OBDD.splice (holeMajorOrder n) k τ ρ) = remPigeonPlaced n t j ρ := by
  rw [remPigeonPlaced_eq_decide, remPigeonPlaced_eq_decide, decide_eq_decide]
  exact exists_congr fun i => and_congr_right fun _ => by
    rw [holeMajor_splice_col_gt k τ ρ hj i]

private theorem holeMajor_exists_col_eq {n : ℕ} (k : Fin (n * (n + 1))) (P : Fin n → Prop)
    (τ₁ τ₂ ρ : PHPVar n → Bool)
    (hcur : (∃ i : Fin n, P i ∧ i.val < ((holeMajorOrder n).symm k).1.val ∧
              τ₁ (i, ((holeMajorOrder n).symm k).2) = true) ↔
            (∃ i : Fin n, P i ∧ i.val < ((holeMajorOrder n).symm k).1.val ∧
              τ₂ (i, ((holeMajorOrder n).symm k).2) = true)) :
    (∃ i : Fin n, P i ∧ OBDD.splice (holeMajorOrder n) k τ₁ ρ
        (i, ((holeMajorOrder n).symm k).2) = true) ↔
    (∃ i : Fin n, P i ∧ OBDD.splice (holeMajorOrder n) k τ₂ ρ
        (i, ((holeMajorOrder n).symm k).2) = true) := by
  set q := (holeMajorOrder n).symm k
  have hsp : ∀ τ : PHPVar n → Bool,
      (∃ i : Fin n, P i ∧ OBDD.splice (holeMajorOrder n) k τ ρ (i, q.2) = true) ↔
        (∃ i : Fin n, P i ∧ i.val < q.1.val ∧ τ (i, q.2) = true) ∨
        (∃ i : Fin n, P i ∧ q.1.val ≤ i.val ∧ ρ (i, q.2) = true) := by
    intro τ
    constructor
    · rintro ⟨i, hi, hv⟩
      rw [OBDD.splice_eq_ite] at hv
      split_ifs at hv with hlt
      · have h := (holeMajor_lt_iff_coords k (i, q.2)).mp hlt
        dsimp only at h
        rcases h with h1 | ⟨_, h2⟩
        · exact absurd h1 (lt_irrefl _)
        · exact Or.inl ⟨i, hi, h2, hv⟩
      · have hiq : q.1.val ≤ i.val := by
          by_contra hlt'
          exact hlt ((holeMajor_lt_iff_coords k (i, q.2)).mpr
            (Or.inr ⟨rfl, Nat.lt_of_not_ge hlt'⟩))
        exact Or.inr ⟨i, hi, hiq, hv⟩
    · rintro (⟨i, hi, hiq, hv⟩ | ⟨i, hi, hiq, hv⟩)
      · refine ⟨i, hi, ?_⟩
        rw [OBDD.splice_of_lt _ _ _ ((holeMajor_lt_iff_coords k (i, q.2)).mpr (Or.inr ⟨rfl, hiq⟩))]
        exact hv
      · refine ⟨i, hi, ?_⟩
        have hge : k.val ≤ (holeMajorOrder n (i, q.2) : ℕ) := by
          by_contra hlt'
          have h := (holeMajor_lt_iff_coords k (i, q.2)).mp (Nat.lt_of_not_ge hlt')
          dsimp only at h
          rcases h with h1 | ⟨_, h2⟩
          · exact lt_irrefl _ h1
          · exact absurd h2 (Nat.not_lt_of_ge hiq)
        rw [OBDD.splice_of_ge _ _ _ hge]
        exact hv
  rw [hsp τ₁, hsp τ₂, hcur]

/-- **PH size bound for any function in `IsPTraceFn n`**: any ROBDD under `holeMajorOrder n`
computing a function satisfying `IsPTraceFn n` has at most `2 + 32 * n * (n + 1) * (n + 2)`
reachable nodes. -/
theorem card_nodes_le_of_isPTraceFn {n : ℕ} {u : OBDD (PHPVar n)}
    (hu : u.IsROBDD (holeMajorOrder n)) (hp : IsPTraceFn n u.eval) :
    u.nodes.card ≤ 2 + 32 * n * (n + 1) * (n + 2) := by
  rcases hp with hf | ⟨j₀, hf⟩ | ⟨i₀, j₀, k₀, _, hf⟩ | ⟨hn, s, hf⟩ | ⟨hn, s, r, hf⟩ |
    ⟨t, s, r, hf⟩ | ⟨hn, s, r, hf⟩ | ⟨t, hf⟩
  · exact card_nodes_le_of_false (holeMajorOrder n) hu hf
  · exact card_nodes_le_of_pigeonClause (holeMajorOrder n) hu j₀ hf
  · exact card_nodes_le_of_holeClause (holeMajorOrder n) hu i₀ j₀ k₀ hf
  · -- `hole0Stage hn s`: state `(cnt : Fin (n + 2), curRem : Bool, zPre : Bool)`
    let state : Fin (n * (n + 1)) → (PHPVar n → Bool) → Fin (n + 2) × Bool × Bool := fun k τ =>
      let q := (holeMajorOrder n).symm k
      let cnt : Fin (n + 2) := ⟨(Finset.univ.filter fun j : Fin (n + 1) =>
        j.val < q.2.val ∧ j.val < s ∧ remPigeonPlaced n 0 j τ = false).card,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin (n + 1)))⟩
      let curRem := decide (∃ i : Fin n, 0 < i.val ∧ i.val < q.1.val ∧ τ (i, q.2) = true)
      let zPre := decide (∀ j : Fin (n + 1), s ≤ j.val →
        (holeMajorOrder n (⟨0, hn⟩, j) : ℕ) < k.val → τ (⟨0, hn⟩, j) = false)
      (cnt, curRem, zPre)
    refine card_nodes_le_of_uniform_state (holeMajorOrder n) hu (Fin (n + 2) × Bool × Bool)
      (by simp; omega) state ?_
    intro k τ₁ τ₂ hs ρ
    set q := (holeMajorOrder n).symm k
    have hcnt : (Finset.univ.filter fun j : Fin (n + 1) =>
        j.val < q.2.val ∧ j.val < s ∧ remPigeonPlaced n 0 j τ₁ = false).card =
        (Finset.univ.filter fun j : Fin (n + 1) =>
        j.val < q.2.val ∧ j.val < s ∧ remPigeonPlaced n 0 j τ₂ = false).card := by
      simpa [state, q, Fin.ext_iff] using congrArg Prod.fst hs
    have hcur : (∃ i : Fin n, 0 < i.val ∧ i.val < q.1.val ∧ τ₁ (i, q.2) = true) ↔
        (∃ i : Fin n, 0 < i.val ∧ i.val < q.1.val ∧ τ₂ (i, q.2) = true) := by
      simpa [state, q, decide_eq_decide] using congrArg (fun x => x.2.1) hs
    have hz : (∀ j : Fin (n + 1), s ≤ j.val →
          (holeMajorOrder n (⟨0, hn⟩, j) : ℕ) < k.val → τ₁ (⟨0, hn⟩, j) = false) ↔
        (∀ j : Fin (n + 1), s ≤ j.val →
          (holeMajorOrder n (⟨0, hn⟩, j) : ℕ) < k.val → τ₂ (⟨0, hn⟩, j) = false) := by
      simpa [state, q, decide_eq_decide] using congrArg (fun x => x.2.2) hs
    have hrem_eq : remPigeonPlaced n 0 q.2 (OBDD.splice (holeMajorOrder n) k τ₁ ρ) =
        remPigeonPlaced n 0 q.2 (OBDD.splice (holeMajorOrder n) k τ₂ ρ) := by
      rw [remPigeonPlaced_eq_decide, remPigeonPlaced_eq_decide, decide_eq_decide]
      exact holeMajor_exists_col_eq k (fun i => 0 < i.val) τ₁ τ₂ ρ hcur
    have hA_eq : unplacedBefore n 0 s (OBDD.splice (holeMajorOrder n) k τ₁ ρ) =
        unplacedBefore n 0 s (OBDD.splice (holeMajorOrder n) k τ₂ ρ) := by
      rw [unplacedBefore_eq_card, unplacedBefore_eq_card]
      refine card_filter_eq_of_split_pivot q.2 _ _ ?_ (by rw [hrem_eq]) ?_
      · have hlt_eq : ∀ τ : PHPVar n → Bool,
            (Finset.univ.filter fun j : Fin (n + 1) => j.val < q.2.val ∧
              j.val < s ∧ remPigeonPlaced n 0 j (OBDD.splice (holeMajorOrder n) k τ ρ) = false) =
            (Finset.univ.filter fun j : Fin (n + 1) =>
              j.val < q.2.val ∧ j.val < s ∧ remPigeonPlaced n 0 j τ = false) := by
          intro τ; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact and_congr_right fun hj => by rw [holeMajor_remPigeonPlaced_lt k τ ρ hj]
        rw [hlt_eq τ₁, hlt_eq τ₂, hcnt]
      · have hgt_eq : ∀ τ : PHPVar n → Bool,
            (Finset.univ.filter fun j : Fin (n + 1) => q.2.val < j.val ∧
              j.val < s ∧ remPigeonPlaced n 0 j (OBDD.splice (holeMajorOrder n) k τ ρ) = false) =
            (Finset.univ.filter fun j : Fin (n + 1) =>
              q.2.val < j.val ∧ j.val < s ∧ remPigeonPlaced n 0 j ρ = false) := by
          intro τ; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact and_congr_right fun hj => by rw [holeMajor_remPigeonPlaced_gt k τ ρ hj]
        rw [hgt_eq τ₁, hgt_eq τ₂]
    have hZ_eq := holeRowFreeFrom_splice_eq (holeMajorOrder n) ⟨0, hn⟩ s k τ₁ τ₂ ρ hz
    rw [hf, hf, pHole0StageFn_eq_decide, pHole0StageFn_eq_decide, hA_eq, hZ_eq]
  · -- `hole0Acc hn s r`: state `(cnt, curRem, zPre, pigPre, p0s, hcPre)`
    let state : Fin (n * (n + 1)) → (PHPVar n → Bool) →
        Fin (n + 2) × Bool × Bool × Bool × Bool × Bool := fun k τ =>
      let q := (holeMajorOrder n).symm k
      let cnt : Fin (n + 2) := ⟨(Finset.univ.filter fun j : Fin (n + 1) =>
        j.val < q.2.val ∧ j.val < s.val ∧ remPigeonPlaced n 0 j τ = false).card,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin (n + 1)))⟩
      let curRem := decide (∃ i : Fin n, 0 < i.val ∧ i.val < q.1.val ∧ τ (i, q.2) = true)
      let zPre := decide (∀ j : Fin (n + 1), s.val ≤ j.val →
        (holeMajorOrder n (⟨0, hn⟩, j) : ℕ) < k.val → τ (⟨0, hn⟩, j) = false)
      let pigPre := decide (∃ i : Fin n, (holeMajorOrder n (i, s) : ℕ) < k.val ∧ τ (i, s) = true)
      let p0s := if (holeMajorOrder n (⟨0, hn⟩, s) : ℕ) < k.val then τ (⟨0, hn⟩, s) else false
      let hcPre := decide (∀ j ∈ ((List.finRange (n + 1)).filter (s < ·)).take r,
        (holeMajorOrder n (⟨0, hn⟩, j) : ℕ) < k.val → τ (⟨0, hn⟩, j) = false)
      (cnt, curRem, zPre, pigPre, p0s, hcPre)
    refine card_nodes_le_of_uniform_state (holeMajorOrder n) hu
      (Fin (n + 2) × Bool × Bool × Bool × Bool × Bool) (by simp; omega) state ?_
    intro k τ₁ τ₂ hs ρ
    set q := (holeMajorOrder n).symm k
    have hcnt : (Finset.univ.filter fun j : Fin (n + 1) =>
        j.val < q.2.val ∧ j.val < s.val ∧ remPigeonPlaced n 0 j τ₁ = false).card =
        (Finset.univ.filter fun j : Fin (n + 1) =>
        j.val < q.2.val ∧ j.val < s.val ∧ remPigeonPlaced n 0 j τ₂ = false).card := by
      simpa [state, q, Fin.ext_iff] using congrArg Prod.fst hs
    have hcur : (∃ i : Fin n, 0 < i.val ∧ i.val < q.1.val ∧ τ₁ (i, q.2) = true) ↔
        (∃ i : Fin n, 0 < i.val ∧ i.val < q.1.val ∧ τ₂ (i, q.2) = true) := by
      simpa [state, q, decide_eq_decide] using congrArg (fun x => x.2.1) hs
    have hz : (∀ j : Fin (n + 1), s.val ≤ j.val →
          (holeMajorOrder n (⟨0, hn⟩, j) : ℕ) < k.val → τ₁ (⟨0, hn⟩, j) = false) ↔
        (∀ j : Fin (n + 1), s.val ≤ j.val →
          (holeMajorOrder n (⟨0, hn⟩, j) : ℕ) < k.val → τ₂ (⟨0, hn⟩, j) = false) := by
      simpa [state, q, decide_eq_decide] using congrArg (fun x => x.2.2.1) hs
    have hpig_s : (∃ i : Fin n, (holeMajorOrder n (i, s) : ℕ) < k.val ∧ τ₁ (i, s) = true) ↔
        (∃ i : Fin n, (holeMajorOrder n (i, s) : ℕ) < k.val ∧ τ₂ (i, s) = true) := by
      simpa [state, q, decide_eq_decide] using congrArg (fun x => x.2.2.2.1) hs
    have hp0s : (if (holeMajorOrder n (⟨0, hn⟩, s) : ℕ) < k.val then τ₁ (⟨0, hn⟩, s) else false) =
        (if (holeMajorOrder n (⟨0, hn⟩, s) : ℕ) < k.val then τ₂ (⟨0, hn⟩, s) else false) :=
      congrArg (fun x => x.2.2.2.2.1) hs
    have hhc : decide (∀ j ∈ ((List.finRange (n + 1)).filter (s < ·)).take r,
          (holeMajorOrder n (⟨0, hn⟩, j) : ℕ) < k.val → τ₁ (⟨0, hn⟩, j) = false) =
        decide (∀ j ∈ ((List.finRange (n + 1)).filter (s < ·)).take r,
          (holeMajorOrder n (⟨0, hn⟩, j) : ℕ) < k.val → τ₂ (⟨0, hn⟩, j) = false) :=
      congrArg (fun x => x.2.2.2.2.2) hs
    have hrem_eq : remPigeonPlaced n 0 q.2 (OBDD.splice (holeMajorOrder n) k τ₁ ρ) =
        remPigeonPlaced n 0 q.2 (OBDD.splice (holeMajorOrder n) k τ₂ ρ) := by
      rw [remPigeonPlaced_eq_decide, remPigeonPlaced_eq_decide, decide_eq_decide]
      exact holeMajor_exists_col_eq k (fun i => 0 < i.val) τ₁ τ₂ ρ hcur
    have hA_eq : unplacedBefore n 0 s.val (OBDD.splice (holeMajorOrder n) k τ₁ ρ) =
        unplacedBefore n 0 s.val (OBDD.splice (holeMajorOrder n) k τ₂ ρ) := by
      rw [unplacedBefore_eq_card, unplacedBefore_eq_card]
      refine card_filter_eq_of_split_pivot q.2 _ _ ?_ (by rw [hrem_eq]) ?_
      · have hlt_eq : ∀ τ : PHPVar n → Bool,
            (Finset.univ.filter fun j : Fin (n + 1) => j.val < q.2.val ∧ j.val < s.val ∧
              remPigeonPlaced n 0 j (OBDD.splice (holeMajorOrder n) k τ ρ) = false) =
            (Finset.univ.filter fun j : Fin (n + 1) =>
              j.val < q.2.val ∧ j.val < s.val ∧ remPigeonPlaced n 0 j τ = false) := by
          intro τ; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact and_congr_right fun hj => by rw [holeMajor_remPigeonPlaced_lt k τ ρ hj]
        rw [hlt_eq τ₁, hlt_eq τ₂, hcnt]
      · have hgt_eq : ∀ τ : PHPVar n → Bool,
            (Finset.univ.filter fun j : Fin (n + 1) => q.2.val < j.val ∧ j.val < s.val ∧
              remPigeonPlaced n 0 j (OBDD.splice (holeMajorOrder n) k τ ρ) = false) =
            (Finset.univ.filter fun j : Fin (n + 1) =>
              q.2.val < j.val ∧ j.val < s.val ∧ remPigeonPlaced n 0 j ρ = false) := by
          intro τ; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact and_congr_right fun hj => by rw [holeMajor_remPigeonPlaced_gt k τ ρ hj]
        rw [hgt_eq τ₁, hgt_eq τ₂]
    have hZ_eq := holeRowFreeFrom_splice_eq (holeMajorOrder n) ⟨0, hn⟩ s.val k τ₁ τ₂ ρ hz
    have hpig_eq : (phpPigeonClause n s).eval (OBDD.splice (holeMajorOrder n) k τ₁ ρ) =
        (phpPigeonClause n s).eval (OBDD.splice (holeMajorOrder n) k τ₂ ρ) := by
      have hsp : ∀ τ : PHPVar n → Bool,
          (phpPigeonClause n s).eval (OBDD.splice (holeMajorOrder n) k τ ρ) = true ↔
            (∃ i : Fin n, (holeMajorOrder n (i, s) : ℕ) < k.val ∧ τ (i, s) = true) ∨
            (∃ i : Fin n, k.val ≤ (holeMajorOrder n (i, s) : ℕ) ∧ ρ (i, s) = true) := by
        intro τ
        rw [eval_phpPigeonClause]
        constructor
        · rintro ⟨i, hi⟩
          rw [OBDD.splice_eq_ite] at hi
          split_ifs at hi with hlt
          · exact Or.inl ⟨i, hlt, hi⟩
          · exact Or.inr ⟨i, Nat.le_of_not_lt hlt, hi⟩
        · rintro (⟨i, hlt, hi⟩ | ⟨i, hge, hi⟩)
          · exact ⟨i, by rw [OBDD.splice_of_lt _ _ _ hlt]; exact hi⟩
          · exact ⟨i, by rw [OBDD.splice_of_ge _ _ _ hge]; exact hi⟩
      rw [Bool.eq_iff_iff, hsp τ₁, hsp τ₂, hpig_s]
    have hhc_eq := holeClausesPrefix_splice_eq (holeMajorOrder n) ⟨0, hn⟩ s r k τ₁ τ₂ ρ hp0s hhc
    rw [hf, hf, pHole0StageFn_eq_decide, pHole0StageFn_eq_decide, hA_eq, hZ_eq, hpig_eq, hhc_eq]
  · -- `midAcc t s r`: state `(cntAB, aPos, curPlaced, zPre, pts, hcPre)`
    let colUnplaced : Fin (n + 1) → (PHPVar n → Bool) → Prop := fun j σ =>
      if j.val < s.val then remPigeonPlaced n t.val j σ = false
      else σ (t, j) = false ∧ remPigeonPlaced n t.val j σ = false
    have hAB_eq : ∀ σ : PHPVar n → Bool,
        unplacedBefore n t.val s.val σ + unplacedFrom n t s.val σ =
          (Finset.univ.filter fun j : Fin (n + 1) => colUnplaced j σ).card := by
      intro σ
      rw [unplacedBefore_eq_card, unplacedFrom_eq_card, ← Finset.card_union_of_disjoint]
      · congr 1; ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, colUnplaced]
        split_ifs with hlt
        · simp only [hlt, Nat.not_le_of_gt hlt, true_and, false_and, or_false]
        · simp only [hlt, Nat.le_of_not_lt hlt, true_and, false_and, false_or]
      · rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
    let state : Fin (n * (n + 1)) → (PHPVar n → Bool) →
        Fin (n + 2) × Bool × Bool × Bool × Bool × Bool := fun k τ =>
      let q := (holeMajorOrder n).symm k
      let cntAB : Fin (n + 2) := ⟨(Finset.univ.filter fun j : Fin (n + 1) =>
        j.val < q.2.val ∧ colUnplaced j τ).card,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin (n + 1)))⟩
      let aPos := decide (∃ j : Fin (n + 1),
        j.val < q.2.val ∧ j.val < s.val ∧ remPigeonPlaced n t.val j τ = false)
      let curPlaced := decide (∃ i : Fin n,
        (if q.2.val < s.val then t.val < i.val else t.val ≤ i.val) ∧
          i.val < q.1.val ∧ τ (i, q.2) = true)
      let zPre := decide (∀ j : Fin (n + 1), s.val ≤ j.val →
        (holeMajorOrder n (t, j) : ℕ) < k.val → τ (t, j) = false)
      let pts := if (holeMajorOrder n (t, s) : ℕ) < k.val then τ (t, s) else false
      let hcPre := decide (∀ j ∈ ((List.finRange (n + 1)).filter (s < ·)).take r,
        (holeMajorOrder n (t, j) : ℕ) < k.val → τ (t, j) = false)
      (cntAB, aPos, curPlaced, zPre, pts, hcPre)
    refine card_nodes_le_of_uniform_state (holeMajorOrder n) hu
      (Fin (n + 2) × Bool × Bool × Bool × Bool × Bool) (by simp; omega) state ?_
    intro k τ₁ τ₂ hs ρ
    set q := (holeMajorOrder n).symm k
    have hcnt : (Finset.univ.filter fun j : Fin (n + 1) =>
        j.val < q.2.val ∧ colUnplaced j τ₁).card =
        (Finset.univ.filter fun j : Fin (n + 1) =>
        j.val < q.2.val ∧ colUnplaced j τ₂).card := by
      simpa [state, q, Fin.ext_iff] using congrArg Prod.fst hs
    have haPos : (∃ j : Fin (n + 1),
          j.val < q.2.val ∧ j.val < s.val ∧ remPigeonPlaced n t.val j τ₁ = false) ↔
        (∃ j : Fin (n + 1),
          j.val < q.2.val ∧ j.val < s.val ∧ remPigeonPlaced n t.val j τ₂ = false) := by
      simpa [state, q, decide_eq_decide] using congrArg (fun x => x.2.1) hs
    have hcur : (∃ i : Fin n,
          (if q.2.val < s.val then t.val < i.val else t.val ≤ i.val) ∧
            i.val < q.1.val ∧ τ₁ (i, q.2) = true) ↔
        (∃ i : Fin n,
          (if q.2.val < s.val then t.val < i.val else t.val ≤ i.val) ∧
            i.val < q.1.val ∧ τ₂ (i, q.2) = true) := by
      simpa [state, q, decide_eq_decide] using congrArg (fun x => x.2.2.1) hs
    have hz : (∀ j : Fin (n + 1), s.val ≤ j.val →
          (holeMajorOrder n (t, j) : ℕ) < k.val → τ₁ (t, j) = false) ↔
        (∀ j : Fin (n + 1), s.val ≤ j.val →
          (holeMajorOrder n (t, j) : ℕ) < k.val → τ₂ (t, j) = false) := by
      simpa [state, q, decide_eq_decide] using congrArg (fun x => x.2.2.2.1) hs
    have hpts : (if (holeMajorOrder n (t, s) : ℕ) < k.val then τ₁ (t, s) else false) =
        (if (holeMajorOrder n (t, s) : ℕ) < k.val then τ₂ (t, s) else false) :=
      congrArg (fun x => x.2.2.2.2.1) hs
    have hhc : decide (∀ j ∈ ((List.finRange (n + 1)).filter (s < ·)).take r,
          (holeMajorOrder n (t, j) : ℕ) < k.val → τ₁ (t, j) = false) =
        decide (∀ j ∈ ((List.finRange (n + 1)).filter (s < ·)).take r,
          (holeMajorOrder n (t, j) : ℕ) < k.val → τ₂ (t, j) = false) :=
      congrArg (fun x => x.2.2.2.2.2) hs
    have hcol_iff_exists : ∀ (j : Fin (n + 1)) (σ : PHPVar n → Bool),
        colUnplaced j σ ↔
          ¬ ∃ i : Fin n, (if j.val < s.val then t.val < i.val else t.val ≤ i.val) ∧
            σ (i, j) = true := by
      intro j σ
      dsimp only [colUnplaced]
      split_ifs with hj
      · rw [remPigeonPlaced_eq_decide, decide_eq_false_iff_not]
      · rw [remPigeonPlaced_eq_decide, decide_eq_false_iff_not]
        constructor
        · rintro ⟨htf, hgt⟩ ⟨i, hi, hv⟩
          rcases eq_or_lt_of_le hi with heq | hlt
          · exact Bool.false_ne_true (htf.symm.trans (Fin.ext heq.symm ▸ hv))
          · exact hgt ⟨i, hlt, hv⟩
        · intro hall
          exact ⟨Bool.eq_false_iff.mpr fun hv => hall ⟨t, le_rfl, hv⟩,
            fun ⟨i, hi, hv⟩ => hall ⟨i, Nat.le_of_lt hi, hv⟩⟩
    have hcol_cur : colUnplaced q.2 (OBDD.splice (holeMajorOrder n) k τ₁ ρ) ↔
        colUnplaced q.2 (OBDD.splice (holeMajorOrder n) k τ₂ ρ) := by
      rw [hcol_iff_exists, hcol_iff_exists]
      exact not_congr (holeMajor_exists_col_eq k
        (fun i => if q.2.val < s.val then t.val < i.val else t.val ≤ i.val) τ₁ τ₂ ρ hcur)
    have hAB_splice :
        unplacedBefore n t.val s.val (OBDD.splice (holeMajorOrder n) k τ₁ ρ) +
          unplacedFrom n t s.val (OBDD.splice (holeMajorOrder n) k τ₁ ρ) =
        unplacedBefore n t.val s.val (OBDD.splice (holeMajorOrder n) k τ₂ ρ) +
          unplacedFrom n t s.val (OBDD.splice (holeMajorOrder n) k τ₂ ρ) := by
      rw [hAB_eq, hAB_eq]
      refine card_filter_eq_of_split_pivot q.2 _ _ ?_ hcol_cur ?_
      · have hlt_eq : ∀ τ : PHPVar n → Bool,
            (Finset.univ.filter fun j : Fin (n + 1) =>
              j.val < q.2.val ∧ colUnplaced j (OBDD.splice (holeMajorOrder n) k τ ρ)) =
            (Finset.univ.filter fun j : Fin (n + 1) => j.val < q.2.val ∧ colUnplaced j τ) := by
          intro τ; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine and_congr_right fun hj => ?_
          dsimp only [colUnplaced]; split_ifs
          · rw [holeMajor_remPigeonPlaced_lt k τ ρ hj]
          · rw [holeMajor_splice_col_lt k τ ρ hj t, holeMajor_remPigeonPlaced_lt k τ ρ hj]
        rw [hlt_eq τ₁, hlt_eq τ₂, hcnt]
      · have hgt_eq : ∀ τ : PHPVar n → Bool,
            (Finset.univ.filter fun j : Fin (n + 1) =>
              q.2.val < j.val ∧ colUnplaced j (OBDD.splice (holeMajorOrder n) k τ ρ)) =
            (Finset.univ.filter fun j : Fin (n + 1) => q.2.val < j.val ∧ colUnplaced j ρ) := by
          intro τ; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine and_congr_right fun hj => ?_
          dsimp only [colUnplaced]; split_ifs
          · rw [holeMajor_remPigeonPlaced_gt k τ ρ hj]
          · rw [holeMajor_splice_col_gt k τ ρ hj t, holeMajor_remPigeonPlaced_gt k τ ρ hj]
        rw [hgt_eq τ₁, hgt_eq τ₂]
    have h1leA :
        (1 ≤ unplacedBefore n t.val s.val (OBDD.splice (holeMajorOrder n) k τ₁ ρ)) ↔
        (1 ≤ unplacedBefore n t.val s.val (OBDD.splice (holeMajorOrder n) k τ₂ ρ)) := by
      have hpos : ∀ τ : PHPVar n → Bool,
          1 ≤ unplacedBefore n t.val s.val (OBDD.splice (holeMajorOrder n) k τ ρ) ↔
            (∃ j : Fin (n + 1), j.val < q.2.val ∧ j.val < s.val ∧
              remPigeonPlaced n t.val j τ = false) ∨
            (q.2.val < s.val ∧ colUnplaced q.2 (OBDD.splice (holeMajorOrder n) k τ ρ)) ∨
            (∃ j : Fin (n + 1), q.2.val < j.val ∧ j.val < s.val ∧
              remPigeonPlaced n t.val j ρ = false) := by
        intro τ
        rw [unplacedBefore_eq_card, Nat.succ_le_iff, Finset.card_pos]
        simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hjs, hr⟩
          rcases lt_trichotomy j.val q.2.val with hlt | heq | hgt
          · rw [holeMajor_remPigeonPlaced_lt k τ ρ hlt] at hr; exact Or.inl ⟨j, hlt, hjs, hr⟩
          · have hjeq : j = q.2 := Fin.ext heq; subst hjeq
            exact Or.inr (Or.inl ⟨hjs, by
              dsimp only [colUnplaced]; simp only [hjs, ↓reduceIte, hr]⟩)
          · rw [holeMajor_remPigeonPlaced_gt k τ ρ hgt] at hr
            exact Or.inr (Or.inr ⟨j, hgt, hjs, hr⟩)
        · rintro (⟨j, hlt, hjs, hr⟩ | ⟨hqs, hcol⟩ | ⟨j, hgt, hjs, hr⟩)
          · exact ⟨j, hjs, by rwa [holeMajor_remPigeonPlaced_lt k τ ρ hlt]⟩
          · exact ⟨q.2, hqs, by
              dsimp only [colUnplaced] at hcol; simp only [hqs, ↓reduceIte] at hcol; exact hcol⟩
          · exact ⟨j, hjs, by rwa [holeMajor_remPigeonPlaced_gt k τ ρ hgt]⟩
      rw [hpos τ₁, hpos τ₂, haPos, hcol_cur]
    have hZ_eq := holeRowFreeFrom_splice_eq (holeMajorOrder n) t s.val k τ₁ τ₂ ρ hz
    have hhc_eq := holeClausesPrefix_splice_eq (holeMajorOrder n) t s r k τ₁ τ₂ ρ hpts hhc
    rw [hf, hf, pStageFn_eq_decide, pStageFn_eq_decide, hhc_eq]
    congr 1
    rw [decide_eq_decide, hAB_splice, hZ_eq, h1leA]
  · -- `lastAcc hn s r`: state `(cnt, pts, hcPre)`
    let tLast : Fin n := ⟨n - 1, by omega⟩
    let state : Fin (n * (n + 1)) → (PHPVar n → Bool) → Fin (n + 2) × Bool × Bool := fun k τ =>
      let cnt : Fin (n + 2) := ⟨(Finset.univ.filter fun j : Fin (n + 1) =>
        (holeMajorOrder n (tLast, j) : ℕ) < k.val ∧ s.val ≤ j.val ∧ τ (tLast, j) = true).card,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin (n + 1)))⟩
      let pts := if (holeMajorOrder n (tLast, s) : ℕ) < k.val then τ (tLast, s) else false
      let hcPre := decide (∀ j ∈ ((List.finRange (n + 1)).filter (s < ·)).take r,
        (holeMajorOrder n (tLast, j) : ℕ) < k.val → τ (tLast, j) = false)
      (cnt, pts, hcPre)
    refine card_nodes_le_of_uniform_state (holeMajorOrder n) hu (Fin (n + 2) × Bool × Bool)
      (by simp; omega) state ?_
    intro k τ₁ τ₂ hs ρ
    have hcnt : (Finset.univ.filter fun j : Fin (n + 1) =>
        (holeMajorOrder n (tLast, j) : ℕ) < k.val ∧ s.val ≤ j.val ∧ τ₁ (tLast, j) = true).card =
        (Finset.univ.filter fun j : Fin (n + 1) =>
        (holeMajorOrder n (tLast, j) : ℕ) < k.val ∧ s.val ≤ j.val ∧ τ₂ (tLast, j) = true).card := by
      simpa [state, Fin.ext_iff] using congrArg Prod.fst hs
    have hpts : (if (holeMajorOrder n (tLast, s) : ℕ) < k.val then τ₁ (tLast, s) else false) =
        (if (holeMajorOrder n (tLast, s) : ℕ) < k.val then τ₂ (tLast, s) else false) :=
      congrArg (fun x => x.2.1) hs
    have hhc : decide (∀ j ∈ ((List.finRange (n + 1)).filter (s < ·)).take r,
          (holeMajorOrder n (tLast, j) : ℕ) < k.val → τ₁ (tLast, j) = false) =
        decide (∀ j ∈ ((List.finRange (n + 1)).filter (s < ·)).take r,
          (holeMajorOrder n (tLast, j) : ℕ) < k.val → τ₂ (tLast, j) = false) :=
      congrArg (fun x => x.2.2) hs
    have hcard_split : ∀ τ : PHPVar n → Bool,
        (Finset.univ.filter fun j : Fin (n + 1) =>
          s.val ≤ j.val ∧ OBDD.splice (holeMajorOrder n) k τ ρ (tLast, j) = true).card =
        (Finset.univ.filter fun j : Fin (n + 1) =>
          (holeMajorOrder n (tLast, j) : ℕ) < k.val ∧ s.val ≤ j.val ∧ τ (tLast, j) = true).card +
        (Finset.univ.filter fun j : Fin (n + 1) =>
          k.val ≤ (holeMajorOrder n (tLast, j) : ℕ) ∧ s.val ≤ j.val ∧
            ρ (tLast, j) = true).card := by
      intro τ
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        rw [OBDD.splice_eq_ite]
        split_ifs with hlt
        · simp only [hlt, Nat.not_le_of_gt hlt, true_and, false_and, or_false]
        · simp only [hlt, Nat.le_of_not_lt hlt, true_and, false_and, false_or]
      · rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
    have hhc_eq := holeClausesPrefix_splice_eq (holeMajorOrder n) tLast s r k τ₁ τ₂ ρ hpts hhc
    rw [hf, hf, pLastHoleFn_eq_decide, pLastHoleFn_eq_decide, hhc_eq]
    congr 1
    change decide (2 ≤ (Finset.univ.filter fun j : Fin (n + 1) =>
        s.val ≤ j.val ∧ OBDD.splice (holeMajorOrder n) k τ₁ ρ (tLast, j) = true).card) =
      decide (2 ≤ (Finset.univ.filter fun j : Fin (n + 1) =>
        s.val ≤ j.val ∧ OBDD.splice (holeMajorOrder n) k τ₂ ρ (tLast, j) = true).card)
    rw [hcard_split τ₁, hcard_split τ₂, hcnt]
  · -- `holeElim t`: state `(cnt : Fin (n + 2), curPlaced : Bool)`
    let state : Fin (n * (n + 1)) → (PHPVar n → Bool) → Fin (n + 2) × Bool := fun k τ =>
      let q := (holeMajorOrder n).symm k
      let cnt : Fin (n + 2) := ⟨(Finset.univ.filter fun j : Fin (n + 1) =>
        j.val < q.2.val ∧ ¬ ∃ i : Fin n, t ≤ i.val ∧ τ (i, j) = true).card,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin (n + 1)))⟩
      let curPlaced := decide (∃ i : Fin n, t ≤ i.val ∧ i.val < q.1.val ∧ τ (i, q.2) = true)
      (cnt, curPlaced)
    refine card_nodes_le_of_uniform_state (holeMajorOrder n) hu (Fin (n + 2) × Bool)
      (by simp; omega) state ?_
    intro k τ₁ τ₂ hs ρ
    set q := (holeMajorOrder n).symm k
    have hcnt : (Finset.univ.filter fun j : Fin (n + 1) =>
        j.val < q.2.val ∧ ¬ ∃ i : Fin n, t ≤ i.val ∧ τ₁ (i, j) = true).card =
        (Finset.univ.filter fun j : Fin (n + 1) =>
        j.val < q.2.val ∧ ¬ ∃ i : Fin n, t ≤ i.val ∧ τ₂ (i, j) = true).card := by
      simpa [state, q, Fin.ext_iff] using congrArg Prod.fst hs
    have hcur : (∃ i : Fin n, t ≤ i.val ∧ i.val < q.1.val ∧ τ₁ (i, q.2) = true) ↔
        (∃ i : Fin n, t ≤ i.val ∧ i.val < q.1.val ∧ τ₂ (i, q.2) = true) := by
      simpa [state, q, decide_eq_decide] using congrArg Prod.snd hs
    have hcur_iff :
        (¬ ∃ i : Fin n, t ≤ i.val ∧ OBDD.splice (holeMajorOrder n) k τ₁ ρ (i, q.2) = true) ↔
        (¬ ∃ i : Fin n, t ≤ i.val ∧ OBDD.splice (holeMajorOrder n) k τ₂ ρ (i, q.2) = true) :=
      not_congr (holeMajor_exists_col_eq k (fun i => t ≤ i.val) τ₁ τ₂ ρ hcur)
    rw [hf, hf, holeElimFn_eq_decide, holeElimFn_eq_decide]
    congr 1; congr 1
    refine card_filter_eq_of_split_pivot q.2 _ _ ?_ hcur_iff ?_
    · have hlt_eq : ∀ τ : PHPVar n → Bool,
          (Finset.univ.filter fun j : Fin (n + 1) => j.val < q.2.val ∧
            ¬ ∃ i : Fin n, t ≤ i.val ∧ OBDD.splice (holeMajorOrder n) k τ ρ (i, j) = true) =
          (Finset.univ.filter fun j : Fin (n + 1) =>
            j.val < q.2.val ∧ ¬ ∃ i : Fin n, t ≤ i.val ∧ τ (i, j) = true) := by
        intro τ; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_congr_right fun hj => not_congr (exists_congr fun i =>
          and_congr_right fun _ => by rw [holeMajor_splice_col_lt k τ ρ hj i])
      rw [hlt_eq τ₁, hlt_eq τ₂, hcnt]
    · have hgt_eq : ∀ τ : PHPVar n → Bool,
          (Finset.univ.filter fun j : Fin (n + 1) => q.2.val < j.val ∧
            ¬ ∃ i : Fin n, t ≤ i.val ∧ OBDD.splice (holeMajorOrder n) k τ ρ (i, j) = true) =
          (Finset.univ.filter fun j : Fin (n + 1) =>
            q.2.val < j.val ∧ ¬ ∃ i : Fin n, t ≤ i.val ∧ ρ (i, j) = true) := by
        intro τ; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_congr_right fun hj => not_congr (exists_congr fun i =>
          and_congr_right fun _ => by rw [holeMajor_splice_col_gt k τ ρ hj i])
      rw [hgt_eq τ₁, hgt_eq τ₂]

/-- **Polynomial ROBDD upper bound for orthogonal `PH` bucket elimination** (all `n : ℕ`):
every ROBDD generated during `runBucketElim (holeMajorOrder n) (pigeonMajorOrder n) (phpCNF n)`
has at most `2 + 32 * n * (n + 1) * (n + 2)` nodes (`O(n³)`). -/
theorem ph_bucketElim_poly_upper_bound (n : ℕ) :
    ∀ u ∈ (runBucketElim (holeMajorOrder n) (pigeonMajorOrder n) (phpCNF n)).trace,
      u.nodes.card ≤ 2 + 32 * n * (n + 1) * (n + 2) := by
  by_cases hn2 : 2 ≤ n
  · intro u hu
    obtain ⟨hu_robdd, hu_fn⟩ := pBucket_trace_classified hn2 (holeMajorOrder n) u hu
    exact card_nodes_le_of_isPTraceFn hu_robdd hu_fn
  · intro u hu
    exact card_nodes_le_of_le_one (by omega) (holeMajorOrder n)
      (runBucketElim_trace_robdd (holeMajorOrder n) (pigeonMajorOrder n) (phpCNF n) u hu)

/-! ### HP upper bound (`pigeonMajorOrder` for BDD, `holeMajorOrder` for buckets) -/

private theorem pigeonMajor_lt_iff_coords {n : ℕ} (k : Fin (n * (n + 1))) (p : PHPVar n) :
    let q := (pigeonMajorOrder n).symm k
    (pigeonMajorOrder n p : ℕ) < k.val ↔ p.1.val < q.1.val ∨ (p.1 = q.1 ∧ p.2.val < q.2.val) := by
  dsimp only
  have h1 : (pigeonMajorOrder n p : ℕ) < k.val ↔
      pigeonMajorOrder n p < pigeonMajorOrder n ((pigeonMajorOrder n).symm k) := by
    rw [Equiv.apply_symm_apply]; rfl
  rw [h1, pigeonMajorOrder_lt_iff]
  rfl

private theorem pigeonMajor_splice_row_lt {n : ℕ} (k : Fin (n * (n + 1))) (τ ρ : PHPVar n → Bool)
    {i : Fin n} (hi : i.val < ((pigeonMajorOrder n).symm k).1.val) (j : Fin (n + 1)) :
    OBDD.splice (pigeonMajorOrder n) k τ ρ (i, j) = τ (i, j) :=
  OBDD.splice_of_lt _ _ _ ((pigeonMajor_lt_iff_coords k (i, j)).mpr (Or.inl hi))

private theorem pigeonMajor_splice_row_gt {n : ℕ} (k : Fin (n * (n + 1))) (τ ρ : PHPVar n → Bool)
    {i : Fin n} (hi : ((pigeonMajorOrder n).symm k).1.val < i.val) (j : Fin (n + 1)) :
    OBDD.splice (pigeonMajorOrder n) k τ ρ (i, j) = ρ (i, j) := by
  apply OBDD.splice_of_ge
  by_contra hlt
  have h := (pigeonMajor_lt_iff_coords k (i, j)).mp (Nat.lt_of_not_ge hlt)
  dsimp only at h
  rcases h with h1 | ⟨h1, _⟩
  · omega
  · have : i.val = ((pigeonMajorOrder n).symm k).1.val := congrArg Fin.val h1; omega

private theorem pigeonMajor_remHoleUsed_lt {n t : ℕ} (k : Fin (n * (n + 1)))
    (τ ρ : PHPVar n → Bool) {i : Fin n}
    (hi : i.val < ((pigeonMajorOrder n).symm k).1.val) :
    remHoleUsed n t i (OBDD.splice (pigeonMajorOrder n) k τ ρ) = remHoleUsed n t i τ := by
  rw [remHoleUsed_eq_decide, remHoleUsed_eq_decide, decide_eq_decide]
  exact exists_congr fun j => and_congr_right fun _ => by
    rw [pigeonMajor_splice_row_lt k τ ρ hi j]

private theorem pigeonMajor_remHoleUsed_gt {n t : ℕ} (k : Fin (n * (n + 1)))
    (τ ρ : PHPVar n → Bool) {i : Fin n}
    (hi : ((pigeonMajorOrder n).symm k).1.val < i.val) :
    remHoleUsed n t i (OBDD.splice (pigeonMajorOrder n) k τ ρ) = remHoleUsed n t i ρ := by
  rw [remHoleUsed_eq_decide, remHoleUsed_eq_decide, decide_eq_decide]
  exact exists_congr fun j => and_congr_right fun _ => by
    rw [pigeonMajor_splice_row_gt k τ ρ hi j]

private theorem pigeonMajor_exists_row_eq {n : ℕ} (k : Fin (n * (n + 1))) (P : Fin (n + 1) → Prop)
    (τ₁ τ₂ ρ : PHPVar n → Bool)
    (hcur : (∃ j : Fin (n + 1), P j ∧ j.val < ((pigeonMajorOrder n).symm k).2.val ∧
              τ₁ (((pigeonMajorOrder n).symm k).1, j) = true) ↔
            (∃ j : Fin (n + 1), P j ∧ j.val < ((pigeonMajorOrder n).symm k).2.val ∧
              τ₂ (((pigeonMajorOrder n).symm k).1, j) = true)) :
    (∃ j : Fin (n + 1), P j ∧ OBDD.splice (pigeonMajorOrder n) k τ₁ ρ
        (((pigeonMajorOrder n).symm k).1, j) = true) ↔
    (∃ j : Fin (n + 1), P j ∧ OBDD.splice (pigeonMajorOrder n) k τ₂ ρ
        (((pigeonMajorOrder n).symm k).1, j) = true) := by
  set q := (pigeonMajorOrder n).symm k
  have hsp : ∀ τ : PHPVar n → Bool,
      (∃ j : Fin (n + 1), P j ∧ OBDD.splice (pigeonMajorOrder n) k τ ρ (q.1, j) = true) ↔
        (∃ j : Fin (n + 1), P j ∧ j.val < q.2.val ∧ τ (q.1, j) = true) ∨
        (∃ j : Fin (n + 1), P j ∧ q.2.val ≤ j.val ∧ ρ (q.1, j) = true) := by
    intro τ
    constructor
    · rintro ⟨j, hj, hv⟩
      rw [OBDD.splice_eq_ite] at hv
      split_ifs at hv with hlt
      · have h := (pigeonMajor_lt_iff_coords k (q.1, j)).mp hlt
        dsimp only at h
        rcases h with h1 | ⟨_, h2⟩
        · exact absurd h1 (lt_irrefl _)
        · exact Or.inl ⟨j, hj, h2, hv⟩
      · have hjq : q.2.val ≤ j.val := by
          by_contra hlt'
          exact hlt ((pigeonMajor_lt_iff_coords k (q.1, j)).mpr
            (Or.inr ⟨rfl, Nat.lt_of_not_ge hlt'⟩))
        exact Or.inr ⟨j, hj, hjq, hv⟩
    · rintro (⟨j, hj, hjq, hv⟩ | ⟨j, hj, hjq, hv⟩)
      · refine ⟨j, hj, ?_⟩
        rw [OBDD.splice_of_lt _ _ _ ((pigeonMajor_lt_iff_coords k (q.1, j)).mpr
          (Or.inr ⟨rfl, hjq⟩))]
        exact hv
      · refine ⟨j, hj, ?_⟩
        have hge : k.val ≤ (pigeonMajorOrder n (q.1, j) : ℕ) := by
          by_contra hlt'
          have h := (pigeonMajor_lt_iff_coords k (q.1, j)).mp (Nat.lt_of_not_ge hlt')
          dsimp only at h
          rcases h with h1 | ⟨_, h2⟩
          · exact lt_irrefl _ h1
          · exact absurd h2 (Nat.not_lt_of_ge hjq)
        rw [OBDD.splice_of_ge _ _ _ hge]
        exact hv
  rw [hsp τ₁, hsp τ₂, hcur]

/-- **HP size bound for any function in `IsHTraceFn n`**: any ROBDD under `pigeonMajorOrder n`
computing a function satisfying `IsHTraceFn n` has at most `2 + 32 * n * (n + 1) * (n + 2)`
reachable nodes. -/
theorem card_nodes_le_of_isHTraceFn {n : ℕ} {u : OBDD (PHPVar n)}
    (hu : u.IsROBDD (pigeonMajorOrder n)) (hh : IsHTraceFn n u.eval) :
    u.nodes.card ≤ 2 + 32 * n * (n + 1) * (n + 2) := by
  rcases hh with hf | ⟨j₀, hf⟩ | ⟨i₀, j₀, k₀, _, hf⟩ | ⟨t, hf⟩ | ⟨t, s, r, hf⟩
  · exact card_nodes_le_of_false (pigeonMajorOrder n) hu hf
  · exact card_nodes_le_of_pigeonClause (pigeonMajorOrder n) hu j₀ hf
  · exact card_nodes_le_of_holeClause (pigeonMajorOrder n) hu i₀ j₀ k₀ hf
  · -- `pigeonElim t`: state `(cnt : Fin (n + 1), curUsed : Bool)`
    let state : Fin (n * (n + 1)) → (PHPVar n → Bool) → Fin (n + 1) × Bool := fun k τ =>
      let q := (pigeonMajorOrder n).symm k
      let cnt : Fin (n + 1) := ⟨(Finset.univ.filter fun i : Fin n =>
        i.val < q.1.val ∧ ∃ j : Fin (n + 1), t ≤ j.val ∧ τ (i, j) = true).card,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩
      let curUsed := decide (∃ j : Fin (n + 1), t ≤ j.val ∧ j.val < q.2.val ∧ τ (q.1, j) = true)
      (cnt, curUsed)
    refine card_nodes_le_of_uniform_state (pigeonMajorOrder n) hu (Fin (n + 1) × Bool)
      (by simp; omega) state ?_
    intro k τ₁ τ₂ hs ρ
    set q := (pigeonMajorOrder n).symm k
    have hcnt : (Finset.univ.filter fun i : Fin n =>
        i.val < q.1.val ∧ ∃ j : Fin (n + 1), t ≤ j.val ∧ τ₁ (i, j) = true).card =
        (Finset.univ.filter fun i : Fin n =>
        i.val < q.1.val ∧ ∃ j : Fin (n + 1), t ≤ j.val ∧ τ₂ (i, j) = true).card := by
      simpa [state, q, Fin.ext_iff] using congrArg Prod.fst hs
    have hcur : (∃ j : Fin (n + 1), t ≤ j.val ∧ j.val < q.2.val ∧ τ₁ (q.1, j) = true) ↔
        (∃ j : Fin (n + 1), t ≤ j.val ∧ j.val < q.2.val ∧ τ₂ (q.1, j) = true) := by
      simpa [state, q, decide_eq_decide] using congrArg Prod.snd hs
    have hcur_iff := pigeonMajor_exists_row_eq k (fun j => t ≤ j.val) τ₁ τ₂ ρ hcur
    rw [hf, hf, pigeonElimFn_eq_decide, pigeonElimFn_eq_decide]
    congr 1; congr 1
    refine card_filter_eq_of_split_pivot q.1 _ _ ?_ hcur_iff ?_
    · have hlt_eq : ∀ τ : PHPVar n → Bool,
          (Finset.univ.filter fun i : Fin n => i.val < q.1.val ∧
            ∃ j : Fin (n + 1), t ≤ j.val ∧ OBDD.splice (pigeonMajorOrder n) k τ ρ (i, j) = true) =
          (Finset.univ.filter fun i : Fin n =>
            i.val < q.1.val ∧ ∃ j : Fin (n + 1), t ≤ j.val ∧ τ (i, j) = true) := by
        intro τ; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_congr_right fun hi => exists_congr fun j =>
          and_congr_right fun _ => by rw [pigeonMajor_splice_row_lt k τ ρ hi j]
      rw [hlt_eq τ₁, hlt_eq τ₂, hcnt]
    · have hgt_eq : ∀ τ : PHPVar n → Bool,
          (Finset.univ.filter fun i : Fin n => q.1.val < i.val ∧
            ∃ j : Fin (n + 1), t ≤ j.val ∧ OBDD.splice (pigeonMajorOrder n) k τ ρ (i, j) = true) =
          (Finset.univ.filter fun i : Fin n =>
            q.1.val < i.val ∧ ∃ j : Fin (n + 1), t ≤ j.val ∧ ρ (i, j) = true) := by
        intro τ; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_congr_right fun hi => exists_congr fun j =>
          and_congr_right fun _ => by rw [pigeonMajor_splice_row_gt k τ ρ hi j]
      rw [hgt_eq τ₁, hgt_eq τ₂]
  · -- `stageAcc t s r`: state `(cntCD, freeBelow, curUsed, wPre, pst, hcPre)`
    let rowUsed : Fin n → (PHPVar n → Bool) → Prop := fun i σ =>
      if i.val < s.val then remHoleUsed n t.val i σ = true
      else σ (i, t) = true ∨ remHoleUsed n t.val i σ = true
    have hCD_eq : ∀ σ : PHPVar n → Bool,
        hUsedBefore n t.val s.val σ + hUsedFrom n t s.val σ =
          (Finset.univ.filter fun i : Fin n => rowUsed i σ).card := by
      intro σ
      rw [hUsedBefore_eq_card, hUsedFrom_eq_card, ← Finset.card_union_of_disjoint]
      · congr 1; ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, rowUsed]
        split_ifs with hlt
        · simp only [hlt, Nat.not_le_of_gt hlt, true_and, false_and, or_false]
        · simp only [hlt, Nat.le_of_not_lt hlt, true_and, false_and, false_or]
      · rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hClt_iff : ∀ σ : PHPVar n → Bool,
        hUsedBefore n t.val s.val σ < s.val ↔
          ∃ i : Fin n, i.val < s.val ∧ remHoleUsed n t.val i σ = false := by
      intro σ
      rw [hUsedBefore_eq_card]
      have hcard_lt : (Finset.univ.filter fun i : Fin n => i.val < s.val).card = s.val := by
        have hbij : (Finset.univ.filter fun i : Fin n => i.val < s.val) =
            (Finset.univ : Finset (Fin s.val)).image fun x => ⟨x.val, lt_trans x.isLt s.isLt⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro h; exact ⟨⟨i.val, h⟩, rfl⟩
          · rintro ⟨x, rfl⟩; exact x.isLt
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Fin.ext (by simpa [Fin.ext_iff] using hab)
      have hsub : (Finset.univ.filter fun i : Fin n =>
          i.val < s.val ∧ remHoleUsed n t.val i σ = true) ⊆
          (Finset.univ.filter fun i : Fin n => i.val < s.val) := by
        intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1
      constructor
      · intro hlt
        have hssub : (Finset.univ.filter fun i : Fin n =>
            i.val < s.val ∧ remHoleUsed n t.val i σ = true) ⊂
            (Finset.univ.filter fun i : Fin n => i.val < s.val) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by rw [heq, hcard_lt] at hlt; omega⟩
        obtain ⟨i, hi1, hi2⟩ := Finset.exists_of_ssubset hssub
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
        exact ⟨i, hi1, Bool.eq_false_iff.mpr fun ht => hi2 ⟨hi1, ht⟩⟩
      · rintro ⟨i, his, hrf⟩
        calc
          (Finset.univ.filter fun i : Fin n =>
              i.val < s.val ∧ remHoleUsed n t.val i σ = true).card
            < (Finset.univ.filter fun i : Fin n => i.val < s.val).card := by
              refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩)
              have hmem : i ∈ Finset.univ.filter fun i : Fin n => i.val < s.val := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact his
              rw [← heq] at hmem
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              exact Bool.false_ne_true (hrf.symm.trans hmem.2)
          _ = s.val := hcard_lt
    let state : Fin (n * (n + 1)) → (PHPVar n → Bool) →
        Fin (n + 1) × Bool × Bool × Bool × Bool × Bool := fun k τ =>
      let q := (pigeonMajorOrder n).symm k
      let cntCD : Fin (n + 1) := ⟨(Finset.univ.filter fun i : Fin n =>
        i.val < q.1.val ∧ rowUsed i τ).card,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩
      let freeBelow := decide (∃ i : Fin n,
        i.val < q.1.val ∧ i.val < s.val ∧ remHoleUsed n t.val i τ = false)
      let curUsed := decide (∃ j : Fin (n + 1),
        (if q.1.val < s.val then t.val < j.val else t.val ≤ j.val) ∧
          j.val < q.2.val ∧ τ (q.1, j) = true)
      let wPre := decide (∃ i : Fin n, s.val ≤ i.val ∧
        (pigeonMajorOrder n (i, t) : ℕ) < k.val ∧ τ (i, t) = true)
      let pst := if (pigeonMajorOrder n (s, t) : ℕ) < k.val then τ (s, t) else false
      let hcPre := decide (∀ j ∈ ((List.finRange (n + 1)).filter (t < ·)).take r,
        (pigeonMajorOrder n (s, j) : ℕ) < k.val → τ (s, j) = false)
      (cntCD, freeBelow, curUsed, wPre, pst, hcPre)
    refine card_nodes_le_of_uniform_state (pigeonMajorOrder n) hu
      (Fin (n + 1) × Bool × Bool × Bool × Bool × Bool) (by simp; omega) state ?_
    intro k τ₁ τ₂ hs ρ
    set q := (pigeonMajorOrder n).symm k
    have hcnt : (Finset.univ.filter fun i : Fin n => i.val < q.1.val ∧ rowUsed i τ₁).card =
        (Finset.univ.filter fun i : Fin n => i.val < q.1.val ∧ rowUsed i τ₂).card := by
      simpa [state, q, Fin.ext_iff] using congrArg Prod.fst hs
    have hfree : (∃ i : Fin n,
          i.val < q.1.val ∧ i.val < s.val ∧ remHoleUsed n t.val i τ₁ = false) ↔
        (∃ i : Fin n,
          i.val < q.1.val ∧ i.val < s.val ∧ remHoleUsed n t.val i τ₂ = false) := by
      simpa [state, q, decide_eq_decide] using congrArg (fun x => x.2.1) hs
    have hcur : (∃ j : Fin (n + 1),
          (if q.1.val < s.val then t.val < j.val else t.val ≤ j.val) ∧
            j.val < q.2.val ∧ τ₁ (q.1, j) = true) ↔
        (∃ j : Fin (n + 1),
          (if q.1.val < s.val then t.val < j.val else t.val ≤ j.val) ∧
            j.val < q.2.val ∧ τ₂ (q.1, j) = true) := by
      simpa [state, q, decide_eq_decide] using congrArg (fun x => x.2.2.1) hs
    have hw : (∃ i : Fin n, s.val ≤ i.val ∧
          (pigeonMajorOrder n (i, t) : ℕ) < k.val ∧ τ₁ (i, t) = true) ↔
        (∃ i : Fin n, s.val ≤ i.val ∧
          (pigeonMajorOrder n (i, t) : ℕ) < k.val ∧ τ₂ (i, t) = true) := by
      simpa [state, q, decide_eq_decide] using congrArg (fun x => x.2.2.2.1) hs
    have hpst : (if (pigeonMajorOrder n (s, t) : ℕ) < k.val then τ₁ (s, t) else false) =
        (if (pigeonMajorOrder n (s, t) : ℕ) < k.val then τ₂ (s, t) else false) :=
      congrArg (fun x => x.2.2.2.2.1) hs
    have hhc : decide (∀ j ∈ ((List.finRange (n + 1)).filter (t < ·)).take r,
          (pigeonMajorOrder n (s, j) : ℕ) < k.val → τ₁ (s, j) = false) =
        decide (∀ j ∈ ((List.finRange (n + 1)).filter (t < ·)).take r,
          (pigeonMajorOrder n (s, j) : ℕ) < k.val → τ₂ (s, j) = false) :=
      congrArg (fun x => x.2.2.2.2.2) hs
    have hrow_iff_exists : ∀ (i : Fin n) (σ : PHPVar n → Bool),
        rowUsed i σ ↔
          ∃ j : Fin (n + 1), (if i.val < s.val then t.val < j.val else t.val ≤ j.val) ∧
            σ (i, j) = true := by
      intro i σ
      dsimp only [rowUsed]
      split_ifs with hi
      · rw [remHoleUsed_eq_decide, decide_eq_true_eq]
      · rw [remHoleUsed_eq_decide, decide_eq_true_eq]
        constructor
        · rintro (ht | ⟨j, hj, hv⟩)
          · exact ⟨t, le_rfl, ht⟩
          · exact ⟨j, Nat.le_of_lt hj, hv⟩
        · rintro ⟨j, hj, hv⟩
          rcases eq_or_lt_of_le hj with heq | hlt
          · exact Or.inl (Fin.ext heq.symm ▸ hv)
          · exact Or.inr ⟨j, hlt, hv⟩
    have hrow_cur : rowUsed q.1 (OBDD.splice (pigeonMajorOrder n) k τ₁ ρ) ↔
        rowUsed q.1 (OBDD.splice (pigeonMajorOrder n) k τ₂ ρ) := by
      rw [hrow_iff_exists, hrow_iff_exists]
      exact pigeonMajor_exists_row_eq k
        (fun j => if q.1.val < s.val then t.val < j.val else t.val ≤ j.val) τ₁ τ₂ ρ hcur
    have hCD_splice :
        hUsedBefore n t.val s.val (OBDD.splice (pigeonMajorOrder n) k τ₁ ρ) +
          hUsedFrom n t s.val (OBDD.splice (pigeonMajorOrder n) k τ₁ ρ) =
        hUsedBefore n t.val s.val (OBDD.splice (pigeonMajorOrder n) k τ₂ ρ) +
          hUsedFrom n t s.val (OBDD.splice (pigeonMajorOrder n) k τ₂ ρ) := by
      rw [hCD_eq, hCD_eq]
      refine card_filter_eq_of_split_pivot q.1 _ _ ?_ hrow_cur ?_
      · have hlt_eq : ∀ τ : PHPVar n → Bool,
            (Finset.univ.filter fun i : Fin n =>
              i.val < q.1.val ∧ rowUsed i (OBDD.splice (pigeonMajorOrder n) k τ ρ)) =
            (Finset.univ.filter fun i : Fin n => i.val < q.1.val ∧ rowUsed i τ) := by
          intro τ; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine and_congr_right fun hi => ?_
          dsimp only [rowUsed]; split_ifs
          · rw [pigeonMajor_remHoleUsed_lt k τ ρ hi]
          · rw [pigeonMajor_splice_row_lt k τ ρ hi t, pigeonMajor_remHoleUsed_lt k τ ρ hi]
        rw [hlt_eq τ₁, hlt_eq τ₂, hcnt]
      · have hgt_eq : ∀ τ : PHPVar n → Bool,
            (Finset.univ.filter fun i : Fin n =>
              q.1.val < i.val ∧ rowUsed i (OBDD.splice (pigeonMajorOrder n) k τ ρ)) =
            (Finset.univ.filter fun i : Fin n => q.1.val < i.val ∧ rowUsed i ρ) := by
          intro τ; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine and_congr_right fun hi => ?_
          dsimp only [rowUsed]; split_ifs
          · rw [pigeonMajor_remHoleUsed_gt k τ ρ hi]
          · rw [pigeonMajor_splice_row_gt k τ ρ hi t, pigeonMajor_remHoleUsed_gt k τ ρ hi]
        rw [hgt_eq τ₁, hgt_eq τ₂]
    have hClt_splice :
        (hUsedBefore n t.val s.val (OBDD.splice (pigeonMajorOrder n) k τ₁ ρ) < s.val) ↔
        (hUsedBefore n t.val s.val (OBDD.splice (pigeonMajorOrder n) k τ₂ ρ) < s.val) := by
      have hsp : ∀ τ : PHPVar n → Bool,
          (∃ i : Fin n, i.val < s.val ∧
            remHoleUsed n t.val i (OBDD.splice (pigeonMajorOrder n) k τ ρ) = false) ↔
            (∃ i : Fin n, i.val < q.1.val ∧ i.val < s.val ∧ remHoleUsed n t.val i τ = false) ∨
            (q.1.val < s.val ∧ ¬ rowUsed q.1 (OBDD.splice (pigeonMajorOrder n) k τ ρ)) ∨
            (∃ i : Fin n, q.1.val < i.val ∧ i.val < s.val ∧ remHoleUsed n t.val i ρ = false) := by
        intro τ
        constructor
        · rintro ⟨i, his, hrf⟩
          rcases lt_trichotomy i.val q.1.val with hlt | heq | hgt
          · rw [pigeonMajor_remHoleUsed_lt k τ ρ hlt] at hrf; exact Or.inl ⟨i, hlt, his, hrf⟩
          · have hieq : i = q.1 := Fin.ext heq; subst hieq
            exact Or.inr (Or.inl ⟨his, by
              dsimp only [rowUsed]; simp only [his, ↓reduceIte, hrf]; exact Bool.false_ne_true⟩)
          · rw [pigeonMajor_remHoleUsed_gt k τ ρ hgt] at hrf
            exact Or.inr (Or.inr ⟨i, hgt, his, hrf⟩)
        · rintro (⟨i, hlt, his, hrf⟩ | ⟨hqs, hnr⟩ | ⟨i, hgt, his, hrf⟩)
          · exact ⟨i, his, by rwa [pigeonMajor_remHoleUsed_lt k τ ρ hlt]⟩
          · exact ⟨q.1, hqs, Bool.eq_false_iff.mpr fun ht =>
              hnr (by dsimp only [rowUsed]; simp only [hqs, ↓reduceIte, ht])⟩
          · exact ⟨i, his, by rwa [pigeonMajor_remHoleUsed_gt k τ ρ hgt]⟩
      rw [hClt_iff, hClt_iff, hsp τ₁, hsp τ₂, hfree, hrow_cur]
    have hW_eq : pigeonPlacedFrom n t s.val (OBDD.splice (pigeonMajorOrder n) k τ₁ ρ) =
        pigeonPlacedFrom n t s.val (OBDD.splice (pigeonMajorOrder n) k τ₂ ρ) := by
      have hsp : ∀ τ : PHPVar n → Bool,
          pigeonPlacedFrom n t s.val (OBDD.splice (pigeonMajorOrder n) k τ ρ) = true ↔
            (∃ i : Fin n, s.val ≤ i.val ∧
              (pigeonMajorOrder n (i, t) : ℕ) < k.val ∧ τ (i, t) = true) ∨
            (∃ i : Fin n, s.val ≤ i.val ∧
              k.val ≤ (pigeonMajorOrder n (i, t) : ℕ) ∧ ρ (i, t) = true) := by
        intro τ
        rw [pigeonPlacedFrom_eq_decide, decide_eq_true_eq]
        constructor
        · rintro ⟨i, his, hv⟩
          rw [OBDD.splice_eq_ite] at hv
          split_ifs at hv with hlt
          · exact Or.inl ⟨i, his, hlt, hv⟩
          · exact Or.inr ⟨i, his, Nat.le_of_not_lt hlt, hv⟩
        · rintro (⟨i, his, hlt, hv⟩ | ⟨i, his, hge, hv⟩)
          · exact ⟨i, his, by rw [OBDD.splice_of_lt _ _ _ hlt]; exact hv⟩
          · exact ⟨i, his, by rw [OBDD.splice_of_ge _ _ _ hge]; exact hv⟩
      rw [Bool.eq_iff_iff, hsp τ₁, hsp τ₂, hw]
    have hhc_eq := holeClausesPrefix_splice_eq (pigeonMajorOrder n) s t r k τ₁ τ₂ ρ hpst hhc
    rw [hf, hf, hStageFn_eq_decide, hStageFn_eq_decide, hhc_eq]
    congr 1
    rw [decide_eq_decide, hW_eq, hCD_splice, hClt_splice]

/-- **Polynomial ROBDD upper bound for orthogonal `HP` bucket elimination** (all `n : ℕ`):
every ROBDD generated during `runBucketElim (pigeonMajorOrder n) (holeMajorOrder n) (phpCNF n)`
has at most `2 + 32 * n * (n + 1) * (n + 2)` nodes (`O(n³)`). -/
theorem hp_bucketElim_poly_upper_bound (n : ℕ) :
    ∀ u ∈ (runBucketElim (pigeonMajorOrder n) (holeMajorOrder n) (phpCNF n)).trace,
      u.nodes.card ≤ 2 + 32 * n * (n + 1) * (n + 2) := by
  by_cases hn2 : 2 ≤ n
  · intro u hu
    obtain ⟨hu_robdd, hu_fn⟩ := hBucket_trace_classified hn2 (pigeonMajorOrder n) u hu
    exact card_nodes_le_of_isHTraceFn hu_robdd hu_fn
  · intro u hu
    exact card_nodes_le_of_le_one (by omega) (pigeonMajorOrder n)
      (runBucketElim_trace_robdd (pigeonMajorOrder n) (holeMajorOrder n) (phpCNF n) u hu)

/-- **Combined polynomial refutation guarantee for orthogonal `PH` bucket elimination** (all `n`):
running `runBucketElim` on `phpCNF n` with `pigeonMajorOrder n` for the buckets and
`holeMajorOrder n` for the BDDs returns `unsat`, performs at most
`(n + 1) * (n^2 + 2 * n + 2) / 2` (`O(n³)`) BDD operations, and keeps every intermediate ROBDD
within `2 + 32 * n * (n + 1) * (n + 2)` (`O(n³)`) nodes. -/
theorem ph_bucketElim_poly_refutation (n : ℕ) :
    (runBucketElim (holeMajorOrder n) (pigeonMajorOrder n) (phpCNF n)).isSat = false ∧
      2 * (runBucketElim (holeMajorOrder n) (pigeonMajorOrder n) (phpCNF n)).ops ≤
        (n + 1) * (n ^ 2 + 2 * n + 2) ∧
      ∀ u ∈ (runBucketElim (holeMajorOrder n) (pigeonMajorOrder n) (phpCNF n)).trace,
        u.nodes.card ≤ 2 + 32 * n * (n + 1) * (n + 2) :=
  ⟨runBucketElim_phpCNF_unsat n (holeMajorOrder n) (pigeonMajorOrder n),
    runBucketElim_phpCNF_ops_le n (holeMajorOrder n) (pigeonMajorOrder n),
    ph_bucketElim_poly_upper_bound n⟩

/-- **Combined polynomial refutation guarantee for orthogonal `HP` bucket elimination** (all `n`):
running `runBucketElim` on `phpCNF n` with `holeMajorOrder n` for the buckets and
`pigeonMajorOrder n` for the BDDs returns `unsat`, performs at most
`(n + 1) * (n^2 + 2 * n + 2) / 2` (`O(n³)`) BDD operations, and keeps every intermediate ROBDD
within `2 + 32 * n * (n + 1) * (n + 2)` (`O(n³)`) nodes. -/
theorem hp_bucketElim_poly_refutation (n : ℕ) :
    (runBucketElim (pigeonMajorOrder n) (holeMajorOrder n) (phpCNF n)).isSat = false ∧
      2 * (runBucketElim (pigeonMajorOrder n) (holeMajorOrder n) (phpCNF n)).ops ≤
        (n + 1) * (n ^ 2 + 2 * n + 2) ∧
      ∀ u ∈ (runBucketElim (pigeonMajorOrder n) (holeMajorOrder n) (phpCNF n)).trace,
        u.nodes.card ≤ 2 + 32 * n * (n + 1) * (n + 2) :=
  ⟨runBucketElim_phpCNF_unsat n (pigeonMajorOrder n) (holeMajorOrder n),
    runBucketElim_phpCNF_ops_le n (pigeonMajorOrder n) (holeMajorOrder n),
    hp_bucketElim_poly_upper_bound n⟩

end Papers.arxiv_2306_10337
