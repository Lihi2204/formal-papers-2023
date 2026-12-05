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
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Exponential ROBDD Lower Bounds for Single-Order Bucket Elimination (`PP` and `HH`)

This module proves the exponential lower bounds on ROBDD node counts during single-order BDD-based
bucket elimination on the direct pigeonhole principle formula `PHPₙ` (`main.tex:175-183, 358-384,
432-478`):

* Under **PP** (`bddOrder = pigeonMajorOrder n`, `bucketOrder = pigeonMajorOrder n`), eliminating
  holes `0, ..., t - 1` produces an ROBDD for `holeElimFn n t`, which has at least
  `Nat.choose (n + 1) (n - t)` reachable nodes. Setting `t = n / 2` (`3 ≤ n`) yields an
  exponential lower bound `2^(n + 1) / (n + 2)`.
* Under **HH** (`bddOrder = holeMajorOrder n`, `bucketOrder = holeMajorOrder n`), eliminating
  pigeons `0, ..., t - 1` produces an ROBDD for `pigeonElimFn n t`, which has at least
  `Nat.choose n t` reachable nodes. Setting `t = n / 2` (`2 ≤ n`) yields an exponential lower
  bound `2^n / (n + 1)`.

## Main results

* `Papers.arxiv_2306_10337.holeElimFn_robdd_size_ge`: binomial lower bound on any
  `pigeonMajorOrder`-ordered OBDD computing `holeElimFn n t` (`1 ≤ t`, `t + 1 < n`).
* `Papers.arxiv_2306_10337.pp_bucketElim_exp_lower_bound`: exponential ROBDD lower bound for
  `PP` bucket elimination (`3 ≤ n`).
* `Papers.arxiv_2306_10337.pigeonElimFn_robdd_size_ge`: binomial lower bound on any
  `holeMajorOrder`-ordered OBDD computing `pigeonElimFn n t` (`t < n`).
* `Papers.arxiv_2306_10337.hh_bucketElim_exp_lower_bound`: exponential ROBDD lower bound for
  `HH` bucket elimination (`2 ≤ n`).
-/

public section

namespace Papers.arxiv_2306_10337

/-! ### Central binomial lower bound -/

/-- Every central binomial coefficient satisfies `2^m ≤ (m + 1) * m.choose (m / 2)`. -/
theorem two_pow_le_mul_choose_half (m : ℕ) : 2 ^ m ≤ (m + 1) * m.choose (m / 2) := by
  calc 2 ^ m = ∑ k ∈ Finset.range (m + 1), m.choose k := (Nat.sum_range_choose m).symm
    _ ≤ ∑ _k ∈ Finset.range (m + 1), m.choose (m / 2) :=
      Finset.sum_le_sum fun k _ => Nat.choose_le_middle k m
    _ = (m + 1) * m.choose (m / 2) := by
      simp

/-! ### PP lower bound (`pigeonMajorOrder` for both BDD and buckets) -/

/-- Any `pigeonMajorOrder`-ordered OBDD computing `holeElimFn n t` (`1 ≤ t`, `t + 1 < n`) has at
least `(n + 1).choose (n - t)` reachable nodes. -/
theorem holeElimFn_robdd_size_ge {n t : ℕ} (ht1 : 1 ≤ t) (ht2 : t + 1 < n)
    {u : OBDD (PHPVar n)} (hu : u.IsOrdered (pigeonMajorOrder n))
    (hev : ∀ σ, u.eval σ = holeElimFn n t σ) :
    (n + 1).choose (n - t) ≤ u.nodes.card := by
  let cut := (t + 1) * (n + 1)
  let Sset : Finset (Finset (Fin (n + 1))) := Finset.univ.powersetCard (n - t)
  let assign : Finset (Fin (n + 1)) → PHPVar n → Bool := fun S p =>
    decide (p.1.val = t ∧ p.2 ∈ S)
  have hcut_iff : ∀ p : PHPVar n, (pigeonMajorOrder n p : ℕ) < cut ↔ p.1.val ≤ t := by
    intro p
    rw [pigeonMajorOrder_apply_val]
    dsimp only [cut]
    constructor
    · intro hlt
      by_contra hgt
      have hge : t + 1 ≤ p.1.val := by omega
      have hmul : (t + 1) * (n + 1) ≤ p.1.val * (n + 1) := Nat.mul_le_mul_right _ hge
      omega
    · intro hle
      have hmul : p.1.val * (n + 1) ≤ t * (n + 1) := Nat.mul_le_mul_right _ hle
      have hp2 : p.2.val < n + 1 := p.2.isLt
      have hsucc : t * (n + 1) + (n + 1) = (t + 1) * (n + 1) := (Nat.add_one_mul t (n + 1)).symm
      omega
  have hcard_Sset : Sset.card = (n + 1).choose (n - t) := by
    simp [Sset, Finset.card_powersetCard]
  rw [← hcard_Sset]
  refine OBDD.card_nodes_ge_of_distinct_cofactors (pigeonMajorOrder n) hu cut Sset assign ?_
  intro S₁ hS₁ S₂ hS₂ hne
  rw [Finset.mem_powersetCard] at hS₁ hS₂
  have hnot_sub : ¬ S₁ ⊆ S₂ := fun hsub =>
    hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  obtain ⟨j₀, hj₀1, hj₀2⟩ := Finset.not_subset.mp hnot_sub
  let ρ : PHPVar n → Bool := fun p => decide (p.1.val = t + 1 ∧ p.2 = j₀)
  refine ⟨ρ, ?_⟩
  have hplaced : ∀ (S : Finset (Fin (n + 1))) (j : Fin (n + 1)),
      (∃ i : Fin n, t ≤ i.val ∧ OBDD.splice (pigeonMajorOrder n) cut (assign S) ρ (i, j) = true) ↔
        j ∈ S ∨ j = j₀ := by
    intro S j
    constructor
    · rintro ⟨i, hit, hval⟩
      rw [OBDD.splice_eq_ite] at hval
      split_ifs at hval with hlt
      · have hle : i.val ≤ t := (hcut_iff (i, j)).mp hlt
        simp only [assign, decide_eq_true_eq] at hval
        exact Or.inl hval.2
      · simp only [ρ, decide_eq_true_eq] at hval
        exact Or.inr hval.2
    · rintro (hjS | hjj)
      · refine ⟨⟨t, by omega⟩, le_rfl, ?_⟩
        rw [OBDD.splice_of_lt _ _ _ ((hcut_iff (⟨t, by omega⟩, j)).mpr le_rfl)]
        simp [assign, hjS]
      · refine ⟨⟨t + 1, ht2⟩, Nat.le_succ t, ?_⟩
        have hge : cut ≤ (pigeonMajorOrder n (⟨t + 1, ht2⟩, j) : ℕ) :=
          Nat.le_of_not_lt (fun h => by have := (hcut_iff _).mp h; dsimp only at this; omega)
        rw [OBDD.splice_of_ge _ _ _ hge]
        simp [ρ, hjj]
  have hunplaced : ∀ S : Finset (Fin (n + 1)),
      (Finset.univ.filter fun j : Fin (n + 1) =>
        ¬ ∃ i : Fin n, t ≤ i.val ∧
          OBDD.splice (pigeonMajorOrder n) cut (assign S) ρ (i, j) = true) =
      (S ∪ {j₀})ᶜ := by
    intro S
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hplaced S j, Finset.mem_compl,
      Finset.mem_union, Finset.mem_singleton]
  have h1 : u.eval (OBDD.splice (pigeonMajorOrder n) cut (assign S₁) ρ) = false := by
    rw [hev, holeElimFn_eq_decide, hunplaced S₁, Finset.card_compl, Fintype.card_fin]
    have hunion : S₁ ∪ {j₀} = S₁ := Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hj₀1)
    rw [hunion, hS₁.2, decide_eq_false_iff_not]
    omega
  have h2 : u.eval (OBDD.splice (pigeonMajorOrder n) cut (assign S₂) ρ) = true := by
    rw [hev, holeElimFn_eq_decide, hunplaced S₂, Finset.card_compl, Fintype.card_fin]
    have hdisj : Disjoint S₂ {j₀} := Finset.disjoint_singleton_right.mpr hj₀2
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, hS₂.2, decide_eq_true_eq]
    omega
  rw [h1, h2]
  decide

/-- **Exponential ROBDD lower bound for single-order `PP` bucket elimination** (`3 ≤ n`):
running BDD-based bucket elimination on `PHPₙ` with `pigeonMajorOrder n` for both the BDD and
bucket orderings produces an intermediate ROBDD in its trace with at least
`(n + 1).choose ((n + 1) / 2)` (hence at least `2^(n + 1) / (n + 2)`) nodes. -/
theorem pp_bucketElim_exp_lower_bound {n : ℕ} (hn : 3 ≤ n) :
    ∃ u ∈ (runBucketElim (pigeonMajorOrder n) (pigeonMajorOrder n) (phpCNF n)).trace,
      (n + 1).choose ((n + 1) / 2) ≤ u.nodes.card ∧
      2 ^ (n + 1) ≤ (n + 2) * u.nodes.card := by
  let t := n / 2
  have ht1 : 1 ≤ t := by dsimp only [t]; omega
  have ht2 : t + 1 < n := by dsimp only [t]; omega
  have hnt : n - t = (n + 1) / 2 := by dsimp only [t]; omega
  obtain ⟨u, hu_mem, hu_robdd, hu_eval⟩ :=
    pBucket_stage_holeElim (by omega) ht1 (by omega) (pigeonMajorOrder n)
  have hchoose : (n + 1).choose ((n + 1) / 2) ≤ u.nodes.card := by
    rw [← hnt]
    exact holeElimFn_robdd_size_ge ht1 ht2 hu_robdd.isOrdered hu_eval
  have hexp : 2 ^ (n + 1) ≤ (n + 2) * u.nodes.card :=
    (two_pow_le_mul_choose_half (n + 1)).trans (Nat.mul_le_mul_left (n + 2) hchoose)
  exact ⟨u, hu_mem, hchoose, hexp⟩

/-! ### HH lower bound (`holeMajorOrder` for both BDD and buckets) -/

/-- Any `holeMajorOrder`-ordered OBDD computing `pigeonElimFn n t` (`t < n`) has at
least `n.choose t` reachable nodes. -/
theorem pigeonElimFn_robdd_size_ge {n t : ℕ} (ht2 : t < n)
    {u : OBDD (PHPVar n)} (hu : u.IsOrdered (holeMajorOrder n))
    (hev : ∀ σ, u.eval σ = pigeonElimFn n t σ) :
    n.choose t ≤ u.nodes.card := by
  let cut := (t + 1) * n
  let Sset : Finset (Finset (Fin n)) := Finset.univ.powersetCard (n - t)
  let assign : Finset (Fin n) → PHPVar n → Bool := fun S p =>
    decide (p.2.val = t ∧ p.1 ∈ S)
  have hcut_iff : ∀ p : PHPVar n, (holeMajorOrder n p : ℕ) < cut ↔ p.2.val ≤ t := by
    intro p
    rw [holeMajorOrder_apply_val]
    dsimp only [cut]
    constructor
    · intro hlt
      by_contra hgt
      have hge : t + 1 ≤ p.2.val := by omega
      have hmul : (t + 1) * n ≤ p.2.val * n := Nat.mul_le_mul_right _ hge
      omega
    · intro hle
      have hmul : p.2.val * n ≤ t * n := Nat.mul_le_mul_right _ hle
      have hp1 : p.1.val < n := p.1.isLt
      have hsucc : t * n + n = (t + 1) * n := (Nat.add_one_mul t n).symm
      omega
  have hcard_Sset : Sset.card = n.choose t := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      Nat.choose_symm (Nat.le_of_lt ht2)]
  rw [← hcard_Sset]
  refine OBDD.card_nodes_ge_of_distinct_cofactors (holeMajorOrder n) hu cut Sset assign ?_
  intro S₁ hS₁ S₂ hS₂ hne
  rw [Finset.mem_powersetCard] at hS₁ hS₂
  have hnot_sub : ¬ S₁ ⊆ S₂ := fun hsub =>
    hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  obtain ⟨i₀, hi₀1, hi₀2⟩ := Finset.not_subset.mp hnot_sub
  let ρ : PHPVar n → Bool := fun p => decide (p.2.val = t + 1 ∧ p.1 = i₀)
  refine ⟨ρ, ?_⟩
  have hused : ∀ (S : Finset (Fin n)) (i : Fin n),
      (∃ k : Fin (n + 1), t ≤ k.val ∧
        OBDD.splice (holeMajorOrder n) cut (assign S) ρ (i, k) = true) ↔
        i ∈ S ∨ i = i₀ := by
    intro S i
    constructor
    · rintro ⟨k, hkt, hval⟩
      rw [OBDD.splice_eq_ite] at hval
      split_ifs at hval with hlt
      · simp only [assign, decide_eq_true_eq] at hval
        exact Or.inl hval.2
      · simp only [ρ, decide_eq_true_eq] at hval
        exact Or.inr hval.2
    · rintro (hiS | hii)
      · refine ⟨⟨t, by omega⟩, le_rfl, ?_⟩
        rw [OBDD.splice_of_lt _ _ _ ((hcut_iff (i, ⟨t, by omega⟩)).mpr le_rfl)]
        simp [assign, hiS]
      · refine ⟨⟨t + 1, by omega⟩, Nat.le_succ t, ?_⟩
        have hge : cut ≤ (holeMajorOrder n (i, ⟨t + 1, by omega⟩) : ℕ) :=
          Nat.le_of_not_lt (fun h => by have := (hcut_iff _).mp h; dsimp only at this; omega)
        rw [OBDD.splice_of_ge _ _ _ hge]
        simp [ρ, hii]
  have hset : ∀ S : Finset (Fin n),
      (Finset.univ.filter fun i : Fin n =>
        ∃ k : Fin (n + 1), t ≤ k.val ∧
          OBDD.splice (holeMajorOrder n) cut (assign S) ρ (i, k) = true) =
      S ∪ {i₀} := by
    intro S
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hused S i, Finset.mem_union,
      Finset.mem_singleton]
  have h1 : u.eval (OBDD.splice (holeMajorOrder n) cut (assign S₁) ρ) = true := by
    rw [hev, pigeonElimFn_eq_decide, hset S₁]
    have hunion : S₁ ∪ {i₀} = S₁ := Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hi₀1)
    rw [hunion, hS₁.2, decide_eq_true_eq]
  have h2 : u.eval (OBDD.splice (holeMajorOrder n) cut (assign S₂) ρ) = false := by
    rw [hev, pigeonElimFn_eq_decide, hset S₂]
    have hdisj : Disjoint S₂ {i₀} := Finset.disjoint_singleton_right.mpr hi₀2
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, hS₂.2, decide_eq_false_iff_not]
    omega
  rw [h1, h2]
  decide

/-- **Exponential ROBDD lower bound for single-order `HH` bucket elimination** (`2 ≤ n`):
running BDD-based bucket elimination on `PHPₙ` with `holeMajorOrder n` for both the BDD and
bucket orderings produces an intermediate ROBDD in its trace with at least `n.choose (n / 2)`
(hence at least `2^n / (n + 1)`) nodes. -/
theorem hh_bucketElim_exp_lower_bound {n : ℕ} (hn : 2 ≤ n) :
    ∃ u ∈ (runBucketElim (holeMajorOrder n) (holeMajorOrder n) (phpCNF n)).trace,
      n.choose (n / 2) ≤ u.nodes.card ∧
      2 ^ n ≤ (n + 1) * u.nodes.card := by
  let t := n / 2
  have ht1 : 1 ≤ t := by dsimp only [t]; omega
  have ht2 : t < n := by dsimp only [t]; omega
  obtain ⟨u, hu_mem, hu_robdd, hu_eval⟩ :=
    hBucket_stage_pigeonElim hn ht1 ht2 (holeMajorOrder n)
  have hchoose : n.choose (n / 2) ≤ u.nodes.card :=
    pigeonElimFn_robdd_size_ge ht2 hu_robdd.isOrdered hu_eval
  have hexp : 2 ^ n ≤ (n + 1) * u.nodes.card :=
    (two_pow_le_mul_choose_half n).trans (Nat.mul_le_mul_left (n + 1) hchoose)
  exact ⟨u, hu_mem, hchoose, hexp⟩

end Papers.arxiv_2306_10337
