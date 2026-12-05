/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Fernau, Kshitij Gajjar, "Sum
   labelling graphs of maximum degree two", arXiv:2301.02178, https://arxiv.org/abs/2301.02178,
   DOI: https://doi.org/10.1016/j.disc.2024.113893. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DegreeTwoDecomp
public import PaperLib.Combinatorics.SimpleGraph.SumGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.SumGraph.LinearSchemes
public import Mathlib.Data.Nat.Fib.Basic

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Shared Definitions and Sequence Infrastructure (`arXiv:2301.02178`)

This module introduces the paper-specific definitions and reusable structural lemmas shared across
the formalization of Henning Fernau and Kshitij Gajjar, *Sum Labelling Graphs of Maximum Degree
Two* (`arXiv:2301.02178`):

- **Non-trivial arithmetic progressions (`Papers.arxiv_2301_02178.HasNTAP`)**: Section 4.1.2
  (lines 760–766) defines a non-trivial `3`-term arithmetic progression `x, x + d, x + 2d` in a
  label set `S` whose step `d > 0` does not belong to `S`. We establish scaling and extension
  monotonicity together with the NTAP property for the Singla–Tiwari–Tripathi linear-range cycle
  schemes (`n ≥ 6`).
- **Generalized Fibonacci sequences (`Papers.arxiv_2301_02178.sumFib`,
  `Papers.arxiv_2301_02178.fiboScheme`)**: Equation (1) (, Section 3.2
  lines 432–438), strict monotonicity, representation in terms of `Nat.fib`, and unique-sum
  characterization `sumFib_add_eq_iff`.
- **Multiplicity carrier and sum-number helpers (`Papers.arxiv_2301_02178.kCopyGraph`,
  `two_le_sumNumber_cycleListGraph`, `sumNumber_sum_bot_le`, `sumNumber_le_of_isSumLabeling`)**:
  `k`-copy disjoint union carrier for multi-component examples and basic sum-number bounds.

## Main declarations

- `Papers.arxiv_2301_02178.HasNTAP`,
  `Papers.arxiv_2301_02178.hasNTAP_iff`, `Papers.arxiv_2301_02178.HasNTAP.image_mul`,
  `Papers.arxiv_2301_02178.HasNTAP.mono_of_notMem`,
  `Papers.arxiv_2301_02178.HasNTAP.mono_of_forall_gt`.
- `Papers.arxiv_2301_02178.sttEvenCycleLabel_hasNTAP`,
  `Papers.arxiv_2301_02178.sttOddCycleLabel_hasNTAP`,
  `Papers.arxiv_2301_02178.exists_isSumLabeling_cycleGraph_of_six_le`.
- `Papers.arxiv_2301_02178.sumFib`, `Papers.arxiv_2301_02178.sumFib_eq_fib`,
  `Papers.arxiv_2301_02178.sumFib_strictMono`, `Papers.arxiv_2301_02178.sumFib_add_eq_iff`,
  `Papers.arxiv_2301_02178.fiboScheme`, `Papers.arxiv_2301_02178.fiboScheme_rec`.
- `Papers.arxiv_2301_02178.kCopyGraph`,
  `Papers.arxiv_2301_02178.two_le_sumNumber_cycleListGraph`,
  `Papers.arxiv_2301_02178.sumNumber_sum_bot_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.02178`):
-  (Section 3.2, lines 432–438): `sumFib`, `fiboScheme`, `fiboScheme_rec`.
- Section 4.1.2 NTAP definition (lines 760–766): `HasNTAP`, `HasNTAP.image_mul`,
  `HasNTAP.mono_of_notMem`, `HasNTAP.mono_of_forall_gt`.
- Section 4.2.1 STT linear-range NTAP discussion (lines 998–1004): `sttEvenCycleLabel_hasNTAP`,
  `sttOddCycleLabel_hasNTAP`, `exists_isSumLabeling_cycleGraph_of_six_le`.

## Formalization Notes

None.
-/

public section

open SimpleGraph PaperLib.SimpleGraph
open scoped Finset

namespace Papers.arxiv_2301_02178

/-! ### 1. Non-Trivial Arithmetic Progressions (NTAP) -/

section NTAP

/-- A set of positive labels `S : Set ℕ` contains a **non-trivial arithmetic progression** (NTAP,
Section 4.1.2 lines 760–766) if there exist `x` and `d > 0` such that `x, x + d, x + 2 * d ∈ S`
while the step `d ∉ S`. -/
@[expose]
def HasNTAP (S : Set ℕ) : Prop :=
  ∃ x d : ℕ, 0 < d ∧ x ∈ S ∧ x + d ∈ S ∧ x + 2 * d ∈ S ∧ d ∉ S

/-- Logical characterization of `HasNTAP`. -/
@[grind =]
theorem hasNTAP_iff {S : Set ℕ} :
    HasNTAP S ↔ ∃ x d : ℕ, 0 < d ∧ x ∈ S ∧ x + d ∈ S ∧ x + 2 * d ∈ S ∧ d ∉ S := Iff.rfl

@[simp]
theorem not_hasNTAP_empty : ¬ HasNTAP ∅ := by
  rintro ⟨_, _, _, hx, _⟩
  exact hx

@[simp]
theorem not_hasNTAP_singleton (a : ℕ) : ¬ HasNTAP {a} := by
  rintro ⟨x, d, hd, hx, hxd, _⟩
  rw [Set.mem_singleton_iff] at hx hxd
  omega

/-- Scaling a set of labels by a positive integer preserves `HasNTAP`. -/
theorem HasNTAP.image_mul {S : Set ℕ} {c : ℕ} (hc : 0 < c) (hS : HasNTAP S) :
    HasNTAP ((fun n ↦ c * n) '' S) := by
  obtain ⟨x, d, hd, hx, hxd, hx2d, hdn⟩ := hS
  refine ⟨c * x, c * d, Nat.mul_pos hc hd, ⟨x, hx, rfl⟩,
    ⟨x + d, hxd, by dsimp only; rw [Nat.mul_add]⟩,
    ⟨x + 2 * d, hx2d, by dsimp only; rw [Nat.mul_add, Nat.mul_left_comm]⟩, ?_⟩
  rintro ⟨m, hm, hcm⟩
  exact hdn ((Nat.mul_left_cancel hc hcm) ▸ hm)

/-- Extending a set of labels preserves `HasNTAP` whenever some existing witness step avoids the
larger set. -/
theorem HasNTAP.mono_of_notMem {S T : Set ℕ} {x d : ℕ} (hd : 0 < d) (hx : x ∈ S)
    (hxd : x + d ∈ S) (hx2d : x + 2 * d ∈ S) (hST : S ⊆ T) (hdT : d ∉ T) : HasNTAP T :=
  ⟨x, d, hd, hST hx, hST hxd, hST hx2d, hdT⟩

/-- Extending a set of labels by elements strictly larger than every existing label preserves
`HasNTAP`. -/
theorem HasNTAP.mono_of_forall_gt {S T : Set ℕ} (hS : HasNTAP S) (hST : S ⊆ T)
    (hgt : ∀ t ∈ T, t ∉ S → ∀ s ∈ S, s < t) : HasNTAP T := by
  obtain ⟨x, d, hd, hx, hxd, hx2d, hdn⟩ := hS
  refine ⟨x, d, hd, hST hx, hST hxd, hST hx2d, fun hdT ↦ ?_⟩
  have hlt := hgt d hdT hdn (x + 2 * d) hx2d
  omega

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨n + 2, hn⟩ => absurd hn (by omega)

/-- For even `n ≥ 6`, the Singla–Tiwari–Tripathi labelling `sttEvenCycleLabel n` contains the NTAP
`n - 2, n - 1, n` of step `1 ∉ Set.range (sttEvenCycleLabel n)` (Section 4.2.1, lines 998–1004). -/
theorem sttEvenCycleLabel_hasNTAP {n : ℕ} (heven : Even n) (hn : 6 ≤ n) :
    HasNTAP (Set.range (sttEvenCycleLabel n)) := by
  have hinv := sttEvenCycleLabel_invariants heven hn
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := even_iff_exists_two_mul.mp heven
  have hm : 3 ≤ m := by omega
  refine ⟨2 * m - 2, 1, by decide,
    ⟨.inl ⟨0, by omega⟩, by simp⟩,
    ⟨.inl ⟨2 * m - 1, by omega⟩, by
      have hp : (2 * m - 1) % 2 ≠ 0 := by omega
      simp only [sttEvenCycleLabel_inl, hp, ↓reduceIte]; omega⟩,
    ⟨.inl ⟨2, by omega⟩, by
      simp only [sttEvenCycleLabel_inl, Nat.mod_self, ↓reduceIte]⟩, ?_⟩
  rintro ⟨i | k, h1⟩
  · have := hinv.2.1 i; omega
  · induction k using fin2_cases <;> simp [sttEvenCycleLabel_inr] at h1 <;> omega

/-- Combined sum-labelling, isolate-ordering, and `HasNTAP` invariants for `sttEvenCycleLabel n`
(`Even n`, `6 ≤ n`). -/
theorem sttEvenCycleLabel_props {n : ℕ} (heven : Even n) (hn : 6 ≤ n) :
    IsSumLabeling (cycleGraph n ⊕g (⊥ : SimpleGraph (Fin 2))) (sttEvenCycleLabel n) ∧
    (∀ v : Fin n, sttEvenCycleLabel n (.inl v) < sttEvenCycleLabel n (.inr 0)) ∧
    sttEvenCycleLabel n (.inr 0) < sttEvenCycleLabel n (.inr 1) ∧
    sttEvenCycleLabel n (.inr 1) - sttEvenCycleLabel n (.inr 0) ∉
      Set.range (sttEvenCycleLabel n ∘ Sum.inl) ∧
    sttEvenCycleLabel n (.inr 1) ≠ 2 * sttEvenCycleLabel n (.inr 0) ∧
    HasNTAP (Set.range (sttEvenCycleLabel n)) := by
  obtain ⟨his, _, hlt0, h01, hdiff, hne2⟩ := sttEvenCycleLabel_invariants heven hn
  exact ⟨his, hlt0, h01, hdiff, hne2, sttEvenCycleLabel_hasNTAP heven hn⟩

/-- For odd `n ≥ 7`, the Singla–Tiwari–Tripathi labelling `sttOddCycleLabel n` contains the NTAP
`n - 3, n - 2, n - 1` of step `1 ∉ Set.range (sttOddCycleLabel n)`
(Section 4.2.1, lines 998–1004). -/
theorem sttOddCycleLabel_hasNTAP {n : ℕ} (hodd : Odd n) (hn : 7 ≤ n) :
    HasNTAP (Set.range (sttOddCycleLabel n)) := by
  have hinv := sttOddCycleLabel_invariants hodd hn
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := hodd
  have hm : 3 ≤ m := by omega
  refine ⟨2 * m - 2, 1, by decide,
    ⟨.inl ⟨0, by omega⟩, by simp only [sttOddCycleLabel_inl, ↓reduceIte]; omega⟩,
    ⟨.inl ⟨2 * m, by omega⟩, by
      have h0 : 2 * m ≠ 0 := by omega
      have hp : (2 * m) % 2 ≠ 1 := by omega
      simp only [sttOddCycleLabel_inl, h0, hp, ↓reduceIte]; omega⟩,
    ⟨.inl ⟨1, by omega⟩, by
      simp only [sttOddCycleLabel_inl, one_ne_zero, Nat.one_mod, ↓reduceIte]; omega⟩, ?_⟩
  rintro ⟨i | k, h1⟩
  · have := hinv.2.1 i; omega
  · induction k using fin2_cases <;> simp [sttOddCycleLabel_inr] at h1 <;> omega

/-- Combined sum-labelling, isolate-ordering, and `HasNTAP` invariants for `sttOddCycleLabel n`
(`Odd n`, `7 ≤ n`). -/
theorem sttOddCycleLabel_props {n : ℕ} (hodd : Odd n) (hn : 7 ≤ n) :
    IsSumLabeling (cycleGraph n ⊕g (⊥ : SimpleGraph (Fin 2))) (sttOddCycleLabel n) ∧
    (∀ v : Fin n, sttOddCycleLabel n (.inl v) < sttOddCycleLabel n (.inr 0)) ∧
    sttOddCycleLabel n (.inr 0) < sttOddCycleLabel n (.inr 1) ∧
    sttOddCycleLabel n (.inr 1) - sttOddCycleLabel n (.inr 0) ∉
      Set.range (sttOddCycleLabel n ∘ Sum.inl) ∧
    sttOddCycleLabel n (.inr 1) ≠ 2 * sttOddCycleLabel n (.inr 0) ∧
    HasNTAP (Set.range (sttOddCycleLabel n)) := by
  obtain ⟨his, _, hlt0, h01, hdiff, hne2⟩ := sttOddCycleLabel_invariants hodd hn
  exact ⟨his, hlt0, h01, hdiff, hne2, sttOddCycleLabel_hasNTAP hodd hn⟩

/-- Every cycle `cycleGraph n` with `n ≥ 6` admits a linear-range `2`-isolate sum labelling
satisfying `HasNTAP` with range at most `2 * n - 1`. -/
theorem exists_isSumLabeling_cycleGraph_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    ∃ f : Fin n ⊕ Fin 2 → ℕ,
      IsSumLabeling (cycleGraph n ⊕g (⊥ : SimpleGraph (Fin 2))) f ∧
      HasNTAP (Set.range f) ∧ labelingRange f ≤ 2 * n - 1 := by
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨his, hlb, hlt0, _, _, _⟩ := sttEvenCycleLabel_invariants heven hn
    refine ⟨sttEvenCycleLabel n, his, sttEvenCycleLabel_hasNTAP heven hn, ?_⟩
    rw [labelingRange_le_iff]
    have hr0 : sttEvenCycleLabel n (.inr 0) = 3 * n - 5 := by simp
    have hr1 : sttEvenCycleLabel n (.inr 1) = 3 * n - 3 := by simp
    rintro (u | i) (v | j)
    · have hu := hlt0 u; have hv := hlb v; rw [hr0] at hu; omega
    · have hu := hlt0 u; rw [hr0] at hu
      induction j using fin2_cases <;> [rw [hr0]; rw [hr1]] <;> omega
    · have hv := hlb v
      induction i using fin2_cases <;> [rw [hr0]; rw [hr1]] <;> omega
    · induction i using fin2_cases <;> induction j using fin2_cases <;> omega
  · have hn7 : 7 ≤ n := by
      rcases eq_or_lt_of_le hn with rfl | hgt
      · exact absurd hodd (by decide)
      · exact hgt
    obtain ⟨his, hlb, hlt0, _, _, _⟩ := sttOddCycleLabel_invariants hodd hn7
    refine ⟨sttOddCycleLabel n, his, sttOddCycleLabel_hasNTAP hodd hn7, ?_⟩
    rw [labelingRange_le_iff]
    have hr0 : sttOddCycleLabel n (.inr 0) = 3 * n - 6 := by simp
    have hr1 : sttOddCycleLabel n (.inr 1) = 3 * n - 4 := by simp
    rintro (u | i) (v | j)
    · have hu := hlt0 u; have hv := hlb v; rw [hr0] at hu; omega
    · have hu := hlt0 u; rw [hr0] at hu
      induction j using fin2_cases <;> [rw [hr0]; rw [hr1]] <;> omega
    · have hv := hlb v
      induction i using fin2_cases <;> [rw [hr0]; rw [hr1]] <;> omega
    · induction i using fin2_cases <;> induction j using fin2_cases <;> omega

end NTAP

/-! ### 2. Generalized Fibonacci Sequences (`eq:fibo-scheme`) -/

section SumFib

/-- `0`-indexed generalized Fibonacci sequence starting with `sumFib a b 0 = a` and
`sumFib a b 1 = b`, satisfying `sumFib a b (n + 2) = sumFib a b n + sumFib a b (n + 1)`. -/
@[expose]
def sumFib (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | n + 2 => sumFib a b n + sumFib a b (n + 1)

@[simp]
theorem sumFib_zero (a b : ℕ) : sumFib a b 0 = a := rfl

@[simp]
theorem sumFib_one (a b : ℕ) : sumFib a b 1 = b := rfl

@[simp]
theorem sumFib_add_two (a b n : ℕ) :
    sumFib a b (n + 2) = sumFib a b n + sumFib a b (n + 1) := rfl

/-- Closed form of `sumFib x (x + y)` in terms of `Nat.fib`. -/
theorem sumFib_eq_fib (x y : ℕ) :
    ∀ k : ℕ, sumFib x (x + y) k = Nat.fib (k + 1) * x + Nat.fib k * y
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    rw [sumFib_add_two, sumFib_eq_fib x y k, sumFib_eq_fib x y (k + 1),
      show k + 2 + 1 = (k + 1) + 2 from rfl,
      Nat.fib_add_two (n := k + 1), Nat.fib_add_two (n := k)]
    ring

/-- Every term of `sumFib a b` is positive when `0 < a` and `0 < b`. -/
theorem sumFib_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : ∀ n : ℕ, 0 < sumFib a b n
  | 0 => ha
  | 1 => hb
  | n + 2 => Nat.add_pos_left (sumFib_pos ha hb n) _

/-- Consecutive terms of `sumFib a b` strictly increase when `0 < a < b`. -/
theorem sumFib_lt_succ {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    ∀ n : ℕ, sumFib a b n < sumFib a b (n + 1)
  | 0 => hab
  | 1 => by rw [sumFib_one, sumFib_add_two, sumFib_zero, sumFib_one]; omega
  | n + 2 => by
    have h1 := sumFib_lt_succ ha hab n
    have h2 := sumFib_lt_succ ha hab (n + 1)
    rw [sumFib_add_two (n := n + 1), sumFib_add_two (n := n)]
    omega

/-- `sumFib a b` is strictly monotone when `0 < a < b`. -/
theorem sumFib_strictMono {a b : ℕ} (ha : 0 < a) (hab : a < b) : StrictMono (sumFib a b) :=
  strictMono_nat_of_lt_succ (sumFib_lt_succ ha hab)

/-- Monotonicity of `sumFib a b` when `0 < a < b`. -/
theorem sumFib_le_of_le {a b m n : ℕ} (ha : 0 < a) (hab : a < b) (hmn : m ≤ n) :
    sumFib a b m ≤ sumFib a b n :=
  (sumFib_strictMono ha hab).monotone hmn

/-- Lower bound `a + b ≤ sumFib a b k` for all `k ≥ 2` when `0 < a < b`. -/
theorem sumFib_ge_add {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    ∀ k : ℕ, 2 ≤ k → a + b ≤ sumFib a b k
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => by simp
  | k + 3, _ => by
    have ih := sumFib_ge_add ha hab (k + 2) (by omega)
    have hlt := sumFib_lt_succ ha hab (k + 2)
    change a + b ≤ sumFib a b ((k + 2) + 1)
    omega

/-- Unique-sum characterization of `sumFib a b`: for `0 < a < b` and `i < j`,
`sumFib a b i + sumFib a b j = sumFib a b k` holds if and only if `k = j + 1` and `i + 1 = j`. -/
theorem sumFib_add_eq_iff {a b : ℕ} (ha : 0 < a) (hab : a < b) {i j k : ℕ} (hij : i < j) :
    sumFib a b i + sumFib a b j = sumFib a b k ↔ k = j + 1 ∧ i + 1 = j := by
  have hmono := sumFib_strictMono ha hab
  have hpos : ∀ m, 0 < sumFib a b m := sumFib_pos ha (ha.trans hab)
  rcases Nat.lt_trichotomy k (j + 1) with hlt | rfl | hgt
  · have hle : sumFib a b k ≤ sumFib a b j := hmono.monotone (Nat.lt_succ_iff.mp hlt)
    have hpi := hpos i
    constructor
    · intro heq; omega
    · rintro ⟨rfl, _⟩; omega
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [sumFib_add_two]
    constructor
    · intro heq
      have heq' : sumFib a b i = sumFib a b m := by omega
      exact ⟨rfl, congrArg (· + 1) (hmono.injective heq')⟩
    · rintro ⟨_, hm⟩
      have him : i = m := by omega
      rw [him]
  · have hle : sumFib a b (j + 2) ≤ sumFib a b k := hmono.monotone hgt
    have hij' : sumFib a b i < sumFib a b (j + 1) := hmono (by omega)
    rw [sumFib_add_two] at hle
    constructor
    · intro heq; omega
    · rintro ⟨hk, _⟩; omega

/-- The `1`-indexed generalized Fibonacci path scheme `λ^φ_{x, y}` of Equation (1)
(, Section 3.2 lines 432–438), satisfying `fiboScheme x y 1 = x`,
`fiboScheme x y 2 = y`, and `fiboScheme x y n = fiboScheme x y (n - 2) + fiboScheme x y (n - 1)`
for `n > 2` (with `fiboScheme x y 0 = 0`). -/
@[expose]
def fiboScheme (x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumFib x y n

@[simp]
theorem fiboScheme_zero (x y : ℕ) : fiboScheme x y 0 = 0 := rfl

@[simp]
theorem fiboScheme_one (x y : ℕ) : fiboScheme x y 1 = x := rfl

@[simp]
theorem fiboScheme_two (x y : ℕ) : fiboScheme x y 2 = y := rfl

@[simp]
theorem fiboScheme_succ_eq_sumFib (x y n : ℕ) : fiboScheme x y (n + 1) = sumFib x y n := rfl

/-- Three-term recurrence `λ^φ_{x, y}(n) = λ^φ_{x, y}(n - 2) + λ^φ_{x, y}(n - 1)` for `n > 2`
(, line 436). -/
theorem fiboScheme_rec {x y n : ℕ} (hn : 2 < n) :
    fiboScheme x y n = fiboScheme x y (n - 2) + fiboScheme x y (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  simp

end SumFib

/-! ### 3. Multiplicity Carrier and Sum-Number Helpers -/

section Helpers

/-- Upper bound `G.sumNumber ≤ k` directly from a sum labelling of `G ⊕g ⊥_k`. -/
theorem sumNumber_le_of_isSumLabeling {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    {f : V ⊕ Fin k → ℕ} (hf : IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin k))) f) :
    sumNumber G ≤ k :=
  sumNumber_le_of_isSumGraph (isSumGraph_iff.mpr ⟨f, hf⟩)

/-- Every nonempty disjoint union of cycles of order at least `3` has sum number at least `2`. -/
theorem two_le_sumNumber_cycleListGraph {cs : List ℕ} (hne : cs ≠ []) (hcs : ∀ n ∈ cs, 3 ≤ n) :
    2 ≤ sumNumber (cycleListGraph cs) := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons n cs' =>
    have hn : 3 ≤ n := hcs n (by simp)
    have : Nonempty (CycleListVert (n :: cs')) := show Nonempty (Fin n ⊕ CycleListVert cs') from
      ⟨.inl ⟨0, by omega⟩⟩
    have hmin : (cycleListGraph (n :: cs')).minDegree = 2 :=
      (isRegularOfDegree_two_cycleListGraph hcs).minDegree_eq
    exact hmin ▸ minDegree_le_sumNumber (cycleListGraph (n :: cs'))

/-- Appending pre-existing isolated vertices does not increase the sum number. -/
theorem sumNumber_sum_bot_le {V W : Type*} [Finite V] [Finite W] (G : SimpleGraph V) :
    sumNumber (G ⊕g (⊥ : SimpleGraph W)) ≤ sumNumber G := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  rw [sumNumber_le_iff]
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let iso : ((G ⊕g (⊥ : SimpleGraph W)) ⊕g (⊥ : SimpleGraph (Fin (sumNumber G)))) ≃g
      (G ⊕g (⊥ : SimpleGraph (Fin (Fintype.card W + (sumNumber G))))) :=
    Iso.sumAssoc.trans (Iso.sumCongr Iso.refl
      ⟨(Equiv.sumCongr eW (Equiv.refl _)).trans finSumFinEquiv,
        by rintro (a | a) (b | b) <;> simp⟩)
  rw [Iso.isSumGraph_iff iso, ← sumNumber_le_iff]
  exact Nat.le_add_left (sumNumber G) (Fintype.card W)

/-- Disjoint union of `k` copies of a graph `H : SimpleGraph W` on `Fin k × W`. -/
@[expose]
def kCopyGraph (k : ℕ) {W : Type*} (H : SimpleGraph W) : SimpleGraph (Fin k × W) where
  Adj p q := p.1 = q.1 ∧ H.Adj p.2 q.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := H.loopless.irrefl _ h.2

@[simp]
theorem kCopyGraph_adj {k : ℕ} {W : Type*} {H : SimpleGraph W} {p q : Fin k × W} :
    (kCopyGraph k H).Adj p q ↔ p.1 = q.1 ∧ H.Adj p.2 q.2 := Iff.rfl

/-- Decidable adjacency instance on `kCopyGraph k H`. -/
instance instDecidableRelKCopyGraphAdj (k : ℕ) {W : Type*} (H : SimpleGraph W)
    [DecidableRel H.Adj] : DecidableRel (kCopyGraph k H).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- If `H` has no isolated vertices, then `kCopyGraph k H` has no isolated vertices. -/
theorem hasNoIsolatedVertices_kCopyGraph {k : ℕ} {W : Type*} {H : SimpleGraph W}
    (hH : H.HasNoIsolatedVertices) : (kCopyGraph k H).HasNoIsolatedVertices := by
  rintro ⟨i, w⟩
  obtain ⟨w', hw'⟩ := hH w
  exact ⟨(i, w'), rfl, hw'⟩

/-- Vertex degree in `kCopyGraph k H` equals vertex degree in `H`. -/
theorem degree_kCopyGraph (k : ℕ) {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (i : Fin k) (w : W) :
    (kCopyGraph k H).degree (i, w) = H.degree w := by
  classical
  simp only [SimpleGraph.degree]
  refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
  · intro p hp
    rw [mem_neighborFinset, kCopyGraph_adj] at hp
    exact (H.mem_neighborFinset w p.2).mpr hp.2
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [mem_neighborFinset, kCopyGraph_adj] at hp₁ hp₂
    exact Prod.ext (hp₁.1.symm.trans hp₂.1) heq
  · intro w' hw'
    refine ⟨(i, w'), ?_, rfl⟩
    exact ((kCopyGraph k H).mem_neighborFinset (i, w) (i, w')).mpr
      ⟨rfl, (H.mem_neighborFinset w w').mp hw'⟩

end Helpers

end Papers.arxiv_2301_02178
