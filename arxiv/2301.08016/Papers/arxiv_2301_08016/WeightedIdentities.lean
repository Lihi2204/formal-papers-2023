module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Bhatnagar, Archna Kumari, Michael J.
   Schlosser, "A weighted extension of Fibonacci numbers", arXiv:2301.08016 (v1),
   https://arxiv.org/abs/2301.08016. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BoardTiling.Basic
public import PaperLib.Combinatorics.BoardTiling.Counting
public import Papers.arxiv_2301_08016.Defs
public import Papers.arxiv_2301_08016.TilingCombinatorics
public import Papers.arxiv_2301_08016.FaultAndBinomial

import Mathlib.Tactic.Ring

/-!
# Weighted Fibonacci Identities and Vajda's Identity

Formalization of Section 4 Theorems 1--3 (`\label{sec:weigh}`, lines 498--777) of
Bhatnagar--Kumari--Schlosser, *A weighted extension of Fibonacci numbers* (`arXiv:2301.08016v1`),
together with the classical Vajda, Cassini, and Catalan specializations from Section 1
(`\eqref{vajda}`, lines 148--157) and the corresponding $q$-Fibonacci specializations. All results
are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_08016.sum_mul_weightedFib_add_one`,
  `Papers.arxiv_2301_08016.sum_mul_weightedFib`,
  `Papers.arxiv_2301_08016.sum_boardTilings_erase_bot_eq`,
  `Papers.arxiv_2301_08016.combWeightedFib_succ_filter_last_domino`:
  weighted sum of $w_k f_k$ and last-domino combinatorial proof.
- `Papers.arxiv_2301_08016.combWeightedFib_add_add_one`,
  `Papers.arxiv_2301_08016.weightedFib_add_add_one`:
  fault-splitting addition formula.
- `Papers.arxiv_2301_08016.weightedFib_vajda`,
  `Papers.arxiv_2301_08016.weightedFib_vajda_zero_left`,
  `Papers.arxiv_2301_08016.fib_vajda`,
  `Papers.arxiv_2301_08016.fib_cassini`,
  `Papers.arxiv_2301_08016.fib_catalan`:
  weighted Vajda identity, Cigler's $i = 0$ specialization, and classical
  Vajda, Cassini, and Catalan identities over `ℤ`.
- `Papers.arxiv_2301_08016.sum_pow_mul_weightedFib_q_add_one`,
  `Papers.arxiv_2301_08016.sum_pow_mul_weightedFib_q`,
  `Papers.arxiv_2301_08016.weightedFib_add_add_one_q`,
  `Papers.arxiv_2301_08016.weightedFib_vajda_q`,
  `Papers.arxiv_2301_08016.weightedFib_cigler_q`:
  $q$-Fibonacci specializations of Theorems 1--3 (`w k = q ^ k`).

## Source correspondence

- Source file: `main.tex` (`arXiv:2301.08016v1`):
  - Section 4, Theorem 1 (lines 502--515): `sum_mul_weightedFib_add_one`,
    `sum_mul_weightedFib`, `sum_boardTilings_erase_bot_eq`,
    `combWeightedFib_succ_filter_last_domino`.
  - Section 4, Theorem 2 (`\label{Fib-71}`, lines 518--541): `combWeightedFib_add_add_one`,
    `weightedFib_add_add_one`.
  - Section 4, Theorem 3 (`\label{Fib-81}`, lines 627--777) and Section 1 (`\eqref{vajda}`,
    lines 148--157): `weightedFib_vajda`, `weightedFib_vajda_zero_left`, `fib_vajda`,
    `fib_cassini`, `fib_catalan`.
  - Section 4, $q$-Fibonacci specializations (remark at line 500):
    `sum_pow_mul_weightedFib_q_add_one`, `sum_pow_mul_weightedFib_q`,
    `weightedFib_add_add_one_q`, `weightedFib_vajda_q`, `weightedFib_cigler_q`.
-/

public section

namespace Papers.arxiv_2301_08016

open Finset

/-! ### Private Combinatorial Word Helpers -/

section Helpers

private lemma append_cons_mem_boardWords_one_two {m n l : ℕ} (hl : l = 1 ∨ l = 2)
    {u v : List ℕ} (hu : u ∈ Finpartition.boardWords ({1, 2} : Set ℕ) m)
    (hv : v ∈ Finpartition.boardWords ({1, 2} : Set ℕ) n) :
    u ++ l :: v ∈ Finpartition.boardWords ({1, 2} : Set ℕ) (m + l + n) := by
  have hm := Finpartition.mem_boardWords.mp hu
  have hn := Finpartition.mem_boardWords.mp hv
  refine Finpartition.mem_boardWords.mpr ⟨by simp [hm.1, hn.1]; omega, fun x hx ↦ ?_⟩
  simp only [List.mem_append, List.mem_cons] at hx
  rcases hx with ha | rfl | hb
  · exact hm.2 x ha
  · exact ⟨by omega, by simp [hl]⟩
  · exact hn.2 x hb

private lemma replicate_one_mem_boardWords (m : ℕ) :
    List.replicate m 1 ∈ Finpartition.boardWords ({1, 2} : Set ℕ) m := by
  refine Finpartition.mem_boardWords.mpr ⟨by simp, fun x hx ↦ ?_⟩
  rw [(List.mem_replicate.mp hx).2]
  simp

private lemma split_first_mem {α : Type*} {l : List α} {a : α} (ha : a ∈ l) :
    ∃ p q : List α, l = p ++ a :: q ∧ a ∉ p := by
  classical
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      exact ⟨[], xs, rfl, by simp⟩
    · have hmem : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      rcases ih hmem with ⟨p, q, rfl, hp⟩
      exact ⟨x :: p, q, rfl, by simp [Ne.symm hxa, hp]⟩

private lemma split_last_mem {α : Type*} {u : List α} {a : α} (ha : a ∈ u) :
    ∃ v p : List α, u = v ++ a :: p ∧ a ∉ p := by
  rcases split_first_mem (List.mem_reverse.mpr ha) with ⟨p, q, hrev, hp⟩
  have h := congrArg List.reverse hrev
  simp only [List.reverse_reverse, List.reverse_append, List.reverse_cons,
    List.append_assoc, List.singleton_append] at h
  exact ⟨q.reverse, p.reverse, h, by simpa using hp⟩

private lemma eq_replicate_of_all_mem {u : List ℕ} {a b : ℕ}
    (hu : ∀ x ∈ u, x = a ∨ x = b) (hb : b ∉ u) :
    u = List.replicate u.length a := by
  refine List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ ?_⟩
  rcases hu x hx with rfl | rfl
  · rfl
  · exact (hb hx).elim

private lemma append_cons_replicate_inj {a b : ℕ} (hab : a ≠ b) {v₁ v₂ : List ℕ} {m₁ m₂ : ℕ}
    (h : v₁ ++ a :: List.replicate m₁ b = v₂ ++ a :: List.replicate m₂ b) :
    m₁ = m₂ ∧ v₁ = v₂ := by
  have hm : m₁ = m₂ := by
    have hr := congrArg List.reverse h
    simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.append_assoc, List.singleton_append] at hr
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hget := congrArg (fun l : List ℕ ↦ l[m₁]?) hr
      rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
        List.getElem?_cons_zero, List.getElem?_append_left (by simp [hlt]),
        List.getElem?_replicate] at hget
      simp only [hlt, ↓reduceIte] at hget
      exact hab (Option.some.inj hget)
    · have hget := congrArg (fun l : List ℕ ↦ l[m₂]?) hr
      rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate,
        List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
        List.getElem?_cons_zero] at hget
      simp only [hlt, ↓reduceIte] at hget
      exact hab (Option.some.inj hget.symm)
  subst hm
  exact ⟨rfl, List.append_cancel_right h⟩

private lemma boardTilingOfWord_replicate_one (m : ℕ) :
    Finpartition.boardTilingOfWord m (List.replicate m 1) = ⊥ := by
  have hw : List.replicate m 1 ∈ Finpartition.boardWords Set.univ m :=
    Finpartition.boardWords_mono (Set.subset_univ _) _ (replicate_one_mem_boardWords m)
  refine Finpartition.ext (Finset.ext fun I ↦ ?_)
  rw [Finpartition.mem_parts_boardTilingOfWord_iff hw, Finpartition.mem_bot_iff]
  refine ⟨fun ⟨u, l, v, hsplit, hI⟩ ↦ ?_, fun ⟨x, hx, hI⟩ ↦ ?_⟩
  · have hl1 : l = 1 := by
      have hlmem : l ∈ List.replicate m 1 := by simp [hsplit]
      exact (List.mem_replicate.mp hlmem).2
    have husum : u.sum = u.length := by
      have hu1 : u = List.replicate u.length 1 := List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦
        (List.mem_replicate.mp (by rw [hsplit]; simp [hx])).2⟩
      conv_lhs => rw [hu1]
      simp
    have hulen : u.length + 1 ≤ m := by
      have hlen := congrArg List.length hsplit
      simp only [List.length_replicate, List.length_append, List.length_cons] at hlen
      omega
    refine ⟨u.length + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hulen⟩, ?_⟩
    rw [hI, husum, hl1, Finset.Icc_self]
  · have hx' := Finset.mem_Icc.mp hx
    refine ⟨List.replicate (x - 1) 1, 1, List.replicate (m - x) 1, ?_, ?_⟩
    · conv_lhs => rw [show m = (x - 1) + 1 + (m - x) by omega,
        List.replicate_add, List.replicate_add, List.replicate_one, List.append_assoc]
      rfl
    · simp only [List.sum_replicate, smul_eq_mul, mul_one, Nat.sub_add_cancel hx'.1,
        Finset.Icc_self, hI]

end Helpers


/-! ### Sum of Weighted Fibonacci Numbers and Last-Domino Combinatorial Proof -/

section SumWeightedFib

/-- Over any semiring `R`, $(\sum_{k = 1}^n w_k f_k) + 1 = f_{n + 2}$ for all $n \ge 0$. -/
theorem sum_mul_weightedFib_add_one {R : Type*} [Semiring R] (w : ℕ → R) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, w k * weightedFib w k) + 1 = weightedFib w (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), add_right_comm, ih,
      show n + 1 + 2 = (n + 1) + 2 from rfl, ← weightedFib_add_two]

/-- Over any ring `R`, $\sum_{k = 1}^n w_k f_k = f_{n + 2} - 1$ for all $n \ge 0$. -/
theorem sum_mul_weightedFib {R : Type*} [Ring R] (w : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, w k * weightedFib w k = weightedFib w (n + 2) - 1 :=
  eq_sub_of_add_eq (sum_mul_weightedFib_add_one w n)

/-- Combinatorial last-domino decomposition of `(boardTilings {1, 2} (n + 1)).erase ⊥`:
tilings of an $(n + 1)$-board containing at least one domino have total weight
$\sum_{k = 1}^n w_k f_k$. -/
theorem sum_boardTilings_erase_bot_eq {R : Type*} [CommSemiring R] (w : ℕ → R) (n : ℕ) :
    ∑ T ∈ (Finpartition.boardTilings ({1, 2} : Set ℕ) (n + 1)).erase ⊥, tilingWeight w T =
      ∑ k ∈ Finset.Icc 1 n, w k * combWeightedFib w k := by
  have hword :
      ∑ T ∈ (Finpartition.boardTilings ({1, 2} : Set ℕ) (n + 1)).erase ⊥, tilingWeight w T =
        ∑ u ∈ (Finpartition.boardWords ({1, 2} : Set ℕ) (n + 1)).erase
          (List.replicate (n + 1) 1), wordWeight w 0 u := by
    refine Finset.sum_bij (fun T _ ↦ Finpartition.wordOfBoardTiling T) ?_ ?_ ?_ ?_
    · intro T hT
      rcases Finset.mem_erase.mp hT with ⟨hTne, hTmem⟩
      have hbt := Finpartition.mem_boardTilings.mp hTmem
      refine Finset.mem_erase.mpr ⟨fun hrep ↦ hTne ?_,
        Finpartition.wordOfBoardTiling_mem_boardWords hbt⟩
      rw [← Finpartition.boardTilingOfWord_wordOfBoardTiling hbt, hrep,
        boardTilingOfWord_replicate_one]
    · intro T₁ hT₁ T₂ hT₂ hEq
      have hbt₁ := Finpartition.mem_boardTilings.mp (Finset.mem_erase.mp hT₁).2
      have hbt₂ := Finpartition.mem_boardTilings.mp (Finset.mem_erase.mp hT₂).2
      rw [← Finpartition.boardTilingOfWord_wordOfBoardTiling hbt₁,
        ← Finpartition.boardTilingOfWord_wordOfBoardTiling hbt₂, hEq]
    · intro u hu
      rcases Finset.mem_erase.mp hu with ⟨hne, humem⟩
      refine ⟨Finpartition.boardTilingOfWord (n + 1) u, Finset.mem_erase.mpr ⟨?_,
        Finpartition.boardTilingOfWord_mem_boardTilings humem⟩,
        Finpartition.wordOfBoardTiling_boardTilingOfWord humem⟩
      intro hbot
      apply hne
      have h1 := congrArg Finpartition.wordOfBoardTiling hbot
      rw [Finpartition.wordOfBoardTiling_boardTilingOfWord humem,
        ← boardTilingOfWord_replicate_one (n + 1),
        Finpartition.wordOfBoardTiling_boardTilingOfWord (replicate_one_mem_boardWords (n + 1))]
        at h1
      exact h1
    · intro T hT
      have hbt := Finpartition.mem_boardTilings.mp (Finset.mem_erase.mp hT).2
      have hw := Finpartition.wordOfBoardTiling_mem_boardWords hbt
      conv_lhs => rw [← Finpartition.boardTilingOfWord_wordOfBoardTiling hbt]
      exact tilingWeight_boardTilingOfWord w hw
  rw [hword]
  have hrhs :
      ∑ x ∈ (Finset.Icc 1 n).sigma (fun k ↦ Finpartition.boardWords ({1, 2} : Set ℕ) (k - 1)),
          w x.1 * wordWeight w 0 x.2 =
        ∑ k ∈ Finset.Icc 1 n, w k * combWeightedFib w k := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    conv_rhs =>
      arg 2
      rw [← Nat.sub_add_cancel hk1, combWeightedFib_succ_eq_sum_boardWords]
    rw [Finset.mul_sum]
  rw [← hrhs]
  refine (Finset.sum_bij (fun x _ ↦ x.2 ++ 2 :: List.replicate (n - x.1) 1) ?_ ?_ ?_ ?_).symm
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hk, hv⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    refine Finset.mem_erase.mpr ⟨fun hrep ↦ ?_, ?_⟩
    · have h2 : 2 ∈ List.replicate (n + 1) 1 := by
        rw [← hrep]
        simp
      simp at h2
    · rw [show n + 1 = (x.1 - 1) + 2 + (n - x.1) by omega]
      exact append_cons_mem_boardWords_one_two (Or.inr rfl) hv
        (replicate_one_mem_boardWords (n - x.1))
  · rintro ⟨k₁, v₁⟩ hx₁ ⟨k₂, v₂⟩ hx₂ hEq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hx₁ hx₂
    dsimp only at hEq
    rcases append_cons_replicate_inj (by omega : (2 : ℕ) ≠ 1) hEq with ⟨hdiff, hv⟩
    have hk : k₁ = k₂ := by omega
    subst hk
    rw [hv]
  · intro u hu
    rcases Finset.mem_erase.mp hu with ⟨hne, humem⟩
    have hup := Finpartition.mem_boardWords.mp humem
    have h2 : 2 ∈ u := by
      by_contra hnot
      have hrep := eq_replicate_of_all_mem (fun x hx ↦ by simpa using (hup.2 x hx).2) hnot
      have hlen : u.length = n + 1 := by
        have hs := hup.1
        conv_lhs at hs => rw [hrep]
        simpa using hs
      exact hne (by rwa [← hlen])
    rcases split_last_mem h2 with ⟨v, p, hsplit, hp⟩
    have hprep : p = List.replicate p.length 1 :=
      eq_replicate_of_all_mem (fun x hx ↦ by simpa using (hup.2 x (by simp [hsplit, hx])).2) hp
    have hsum : v.sum + 2 + p.length = n + 1 := by
      have hs := hup.1
      rw [hsplit, hprep] at hs
      simp only [List.sum_append, List.sum_cons, List.sum_replicate, smul_eq_mul, mul_one] at hs
      omega
    have hk_mem : n - p.length ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hv_mem : v ∈ Finpartition.boardWords ({1, 2} : Set ℕ) (n - p.length - 1) :=
      Finpartition.mem_boardWords.mpr ⟨by omega, fun x hx ↦ hup.2 x (by simp [hsplit, hx])⟩
    refine ⟨⟨n - p.length, v⟩, Finset.mem_sigma.mpr ⟨hk_mem, hv_mem⟩, ?_⟩
    calc
      (⟨n - p.length, v⟩ : Σ k, List ℕ).2 ++
          2 :: List.replicate (n - (⟨n - p.length, v⟩ : Σ k, List ℕ).1) 1
        = v ++ 2 :: List.replicate p.length 1 := by
          dsimp only; rw [show n - (n - p.length) = p.length by omega]
      _ = v ++ 2 :: p := by rw [← hprep]
      _ = u := hsplit.symm
  · rintro ⟨k, v⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hx
    have hvsum := (Finpartition.mem_boardWords.mp hx.2).1
    dsimp only
    rw [wordWeight_append, zero_add, hvsum, wordWeight_cons_two,
      Nat.sub_add_cancel hx.1.1, wordWeight_replicate_one, mul_one, mul_comm]

/-- Combinatorial identity $(\sum_{k = 1}^n w_k f_k) + 1 = f_{n + 2}$ via `combWeightedFib`,
proved by separating the all-squares tiling `⊥` from tilings with at least one domino. -/
theorem combWeightedFib_succ_filter_last_domino {R : Type*} [CommSemiring R] (w : ℕ → R)
    (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, w k * combWeightedFib w k) + 1 = combWeightedFib w (n + 2) := by
  rw [← sum_boardTilings_erase_bot_eq w n,
    ← tilingWeight_bot w (n + 1),
    Finset.sum_erase_add _ _ (Finpartition.bot_mem_boardTilings (by simp) (n + 1)),
    combWeightedFib_succ]

end SumWeightedFib

/-! ### Fault-Splitting Addition Formula and Weighted Vajda Identity -/

section FaultSplittingAndVajda

/-- Combinatorial fault-splitting identity:
$f_{m + n + 1} = f_{m + 1} f_{n + 1}^{(m)} + w_m f_m f_n^{(m + 1)}$. -/
theorem combWeightedFib_add_add_one {R : Type*} [CommSemiring R] (w : ℕ → R) (m n : ℕ) :
    combWeightedFib w (m + n + 1) =
      combWeightedFib w (m + 1) * combShiftedWeightedFib w m (n + 1) +
        w m * (combWeightedFib w m * combShiftedWeightedFib w (m + 1) n) := by
  rw [combWeightedFib_succ,
    ← Finset.sum_filter_add_sum_filter_not
      (Finpartition.boardTilings ({1, 2} : Set ℕ) (m + n)) (fun T ↦ HasFaultAt T m),
    sum_boardTilings_filter_hasFaultAt, sum_boardTilings_filter_not_hasFaultAt]

/-- Addition formula for `weightedFib` over any commutative semiring `R`:
$f_{m + n + 1} = f_{m + 1} f_{n + 1}^{(m)} + w_m f_m f_n^{(m + 1)}$. -/
theorem weightedFib_add_add_one {R : Type*} [CommSemiring R] (w : ℕ → R) (m n : ℕ) :
    weightedFib w (m + n + 1) =
      weightedFib w (m + 1) * shiftedWeightedFib w m (n + 1) +
        w m * weightedFib w m * shiftedWeightedFib w (m + 1) n := by
  simp only [← combWeightedFib_eq_weightedFib, ← combShiftedWeightedFib_eq_shiftedWeightedFib,
    mul_assoc]
  exact combWeightedFib_add_add_one w m n

/-- Weighted Vajda identity over any commutative ring `R`:
$$f_{n + i + 1} f_{n + j + 1}^{(i + 1)} = f_{n + i + j + 2} f_n^{(i + 1)}
  + (-1)^n \left(\prod_{t = 1}^n w_{i + t}\right) f_{i + 1} f_{j + 1}^{(n + i + 1)}.$$ -/
theorem weightedFib_vajda {R : Type*} [CommRing R] (w : ℕ → R) (n i j : ℕ) :
    weightedFib w (n + i + 1) * shiftedWeightedFib w (i + 1) (n + j + 1) =
      weightedFib w (n + i + j + 2) * shiftedWeightedFib w (i + 1) n +
        (-1 : R) ^ n * (∏ t ∈ Finset.Icc 1 n, w (i + t)) *
          weightedFib w (i + 1) * shiftedWeightedFib w (n + i + 1) (j + 1) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    have h1 :
        weightedFib w ((n + 1) + i + j + 2) =
          weightedFib w (n + i + 2) * shiftedWeightedFib w (n + i + 1) (j + 2) +
            w (n + i + 1) * weightedFib w (n + i + 1) *
              shiftedWeightedFib w (n + i + 2) (j + 1) := by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        weightedFib_add_add_one w (n + i + 1) (j + 1)
    have h2 :
        shiftedWeightedFib w (i + 1) ((n + 1) + j + 1) =
          shiftedWeightedFib w (i + 1) (n + 1) * shiftedWeightedFib w (n + i + 1) (j + 2) +
            w (n + i + 1) * shiftedWeightedFib w (i + 1) n *
              shiftedWeightedFib w (n + i + 2) (j + 1) := by
      have hs := weightedFib_add_add_one (fun k ↦ w (k + (i + 1))) n (j + 1)
      simp only [← shiftedWeightedFib_eq_weightedFib_shift, shiftedWeightedFib_shift] at hs
      simpa [show n + (i + 1) = n + i + 1 by omega,
        show (i + 1) + n = n + i + 1 by omega,
        show (i + 1) + (n + 1) = n + i + 2 by omega,
        show n + (j + 1) + 1 = (n + 1) + j + 1 by omega,
        show (j + 1) + 1 = j + 2 by omega] using hs
    have h0 := ih 0
    simp only [add_zero, zero_add, shiftedWeightedFib_one, mul_one] at h0
    have hprod :
        (∏ t ∈ Finset.Icc 1 (n + 1), w (i + t)) =
          (∏ t ∈ Finset.Icc 1 n, w (i + t)) * w (n + i + 1) := by
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
      congr 1; congr 1; omega
    have hn1 : (n + 1) + i + 1 = n + i + 2 := by omega
    rw [hn1, h1, h2, hprod, pow_succ]
    calc
      weightedFib w (n + i + 2) *
          (shiftedWeightedFib w (i + 1) (n + 1) * shiftedWeightedFib w (n + i + 1) (j + 2) +
            w (n + i + 1) * shiftedWeightedFib w (i + 1) n *
              shiftedWeightedFib w (n + i + 2) (j + 1))
        = weightedFib w (n + i + 2) * shiftedWeightedFib w (i + 1) (n + 1) *
            shiftedWeightedFib w (n + i + 1) (j + 2) +
          w (n + i + 1) * shiftedWeightedFib w (n + i + 2) (j + 1) *
            (weightedFib w (n + i + 2) * shiftedWeightedFib w (i + 1) n) := by ring
      _ = weightedFib w (n + i + 2) * shiftedWeightedFib w (i + 1) (n + 1) *
            shiftedWeightedFib w (n + i + 1) (j + 2) +
          w (n + i + 1) * shiftedWeightedFib w (n + i + 2) (j + 1) *
            (weightedFib w (n + i + 1) * shiftedWeightedFib w (i + 1) (n + 1) -
              (-1 : R) ^ n * (∏ t ∈ Finset.Icc 1 n, w (i + t)) * weightedFib w (i + 1)) := by
        rw [← eq_sub_of_add_eq h0.symm]
      _ = (weightedFib w (n + i + 2) * shiftedWeightedFib w (n + i + 1) (j + 2) +
            w (n + i + 1) * weightedFib w (n + i + 1) *
              shiftedWeightedFib w (n + i + 2) (j + 1)) *
            shiftedWeightedFib w (i + 1) (n + 1) +
          (-1 : R) ^ n * (-1 : R) * ((∏ t ∈ Finset.Icc 1 n, w (i + t)) * w (n + i + 1)) *
            weightedFib w (i + 1) * shiftedWeightedFib w (n + i + 2) (j + 1) := by ring

/-- Cigler's `i = 0` specialization of the weighted Vajda identity. -/
theorem weightedFib_vajda_zero_left {R : Type*} [CommRing R] (w : ℕ → R) (n j : ℕ) :
    weightedFib w (n + 1) * shiftedWeightedFib w 1 (n + j + 1) =
      weightedFib w (n + j + 2) * shiftedWeightedFib w 1 n +
        (-1 : R) ^ n * (∏ t ∈ Finset.Icc 1 n, w t) *
          shiftedWeightedFib w (n + 1) (j + 1) := by
  simpa using weightedFib_vajda w n 0 j

/-- Classical Vajda identity for Fibonacci numbers:
$F_{n + i} F_{n + j} - F_n F_{n + i + j} = (-1)^n F_i F_j$. -/
theorem fib_vajda (n i j : ℕ) :
    (Nat.fib (n + i) : ℤ) * Nat.fib (n + j) - Nat.fib n * Nat.fib (n + i + j) =
      (-1 : ℤ) ^ n * Nat.fib i * Nat.fib j := by
  cases i with
  | zero =>
    simp only [Nat.add_zero, Nat.fib_zero, Nat.cast_zero, mul_zero, zero_mul]
    ring
  | succ i' =>
    cases j with
    | zero =>
      simp only [Nat.add_zero, Nat.fib_zero, Nat.cast_zero, mul_zero]
      ring
    | succ j' =>
      have hv := weightedFib_vajda (fun _ : ℕ ↦ (1 : ℤ)) n i' j'
      simp only [weightedFib_const_one, shiftedWeightedFib_const_one, Finset.prod_const_one,
        mul_one] at hv
      have hi : n + i' + 1 = n + (i' + 1) := by omega
      have hj : n + j' + 1 = n + (j' + 1) := by omega
      have hij : n + i' + j' + 2 = n + (i' + 1) + (j' + 1) := by omega
      rw [hi, hj, hij] at hv
      rw [hv]
      ring

/-- Catalan's Fibonacci identity:
$F_n^2 - F_{n - i} F_{n + i} = (-1)^{n - i} F_i^2$ for $i \le n$. -/
theorem fib_catalan {n i : ℕ} (hi : i ≤ n) :
    (Nat.fib n : ℤ) ^ 2 - Nat.fib (n - i) * Nat.fib (n + i) =
      (-1 : ℤ) ^ (n - i) * (Nat.fib i : ℤ) ^ 2 := by
  have hv := fib_vajda (n - i) i i
  rw [Nat.sub_add_cancel hi] at hv
  rw [sq, sq, hv]
  ring

/-- Cassini's Fibonacci identity:
$F_n^2 - F_{n - 1} F_{n + 1} = (-1)^{n - 1}$ for $1 \le n$. -/
theorem fib_cassini {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib n : ℤ) ^ 2 - Nat.fib (n - 1) * Nat.fib (n + 1) = (-1 : ℤ) ^ (n - 1) := by
  simpa using fib_catalan hn

end FaultSplittingAndVajda

/-! ### $q$-Fibonacci Specializations -/

section QFibonacciSpecializations

private lemma sum_Icc_add (n i : ℕ) :
    ∑ t ∈ Finset.Icc 1 n, (i + t) = n * i + n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    have hdiv : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    have hdiv' : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 1)).two_dvd
    have htri : n * (n + 1) / 2 + (n + 1) = (n + 1) * (n + 2) / 2 := by
      refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
      calc
        2 * (n * (n + 1) / 2 + (n + 1)) = 2 * (n * (n + 1) / 2) + 2 * (n + 1) := by ring
        _ = n * (n + 1) + 2 * (n + 1) := by rw [hdiv]
        _ = (n + 1) * (n + 2) := by ring
        _ = 2 * ((n + 1) * (n + 2) / 2) := hdiv'.symm
    calc
      n * i + n * (n + 1) / 2 + (i + (n + 1)) =
          (n + 1) * i + (n * (n + 1) / 2 + (n + 1)) := by ring
      _ = (n + 1) * i + (n + 1) * (n + 2) / 2 := by rw [htri]

/-- $q$-Fibonacci specialization of the weighted Fibonacci sum identity over any semiring `R`. -/
theorem sum_pow_mul_weightedFib_q_add_one {R : Type*} [Semiring R] (q : R) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, q ^ k * weightedFib (fun m ↦ q ^ m) k) + 1 =
      weightedFib (fun m ↦ q ^ m) (n + 2) :=
  sum_mul_weightedFib_add_one (fun m ↦ q ^ m) n

/-- $q$-Fibonacci specialization of the weighted Fibonacci sum identity over any ring `R`. -/
theorem sum_pow_mul_weightedFib_q {R : Type*} [Ring R] (q : R) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, q ^ k * weightedFib (fun m ↦ q ^ m) k =
      weightedFib (fun m ↦ q ^ m) (n + 2) - 1 :=
  sum_mul_weightedFib (fun m ↦ q ^ m) n

/-- $q$-Fibonacci specialization of the fault-splitting addition formula over
any commutative semiring `R`. -/
theorem weightedFib_add_add_one_q {R : Type*} [CommSemiring R] (q : R) (m n : ℕ) :
    weightedFib (fun m ↦ q ^ m) (m + n + 1) =
      weightedFib (fun m ↦ q ^ m) (m + 1) * shiftedWeightedFib (fun m ↦ q ^ m) m (n + 1) +
        q ^ m * weightedFib (fun m ↦ q ^ m) m *
          shiftedWeightedFib (fun m ↦ q ^ m) (m + 1) n :=
  weightedFib_add_add_one (fun m ↦ q ^ m) m n

/-- $q$-Fibonacci specialization of the weighted Vajda identity over any commutative ring `R`. -/
theorem weightedFib_vajda_q {R : Type*} [CommRing R] (q : R) (n i j : ℕ) :
    weightedFib (fun m ↦ q ^ m) (n + i + 1) *
        shiftedWeightedFib (fun m ↦ q ^ m) (i + 1) (n + j + 1) =
      weightedFib (fun m ↦ q ^ m) (n + i + j + 2) *
          shiftedWeightedFib (fun m ↦ q ^ m) (i + 1) n +
        (-1 : R) ^ n * q ^ (n * i + n * (n + 1) / 2) *
          weightedFib (fun m ↦ q ^ m) (i + 1) *
          shiftedWeightedFib (fun m ↦ q ^ m) (n + i + 1) (j + 1) := by
  have hprod : ∏ t ∈ Finset.Icc 1 n, q ^ (i + t) = q ^ (n * i + n * (n + 1) / 2) := by
    rw [Finset.prod_pow_eq_pow_sum, sum_Icc_add]
  simpa [hprod] using weightedFib_vajda (fun m ↦ q ^ m) n i j

/-- $q$-Fibonacci specialization of Cigler's `i = 0` identity over any commutative ring `R`. -/
theorem weightedFib_cigler_q {R : Type*} [CommRing R] (q : R) (n j : ℕ) :
    weightedFib (fun m ↦ q ^ m) (n + 1) *
        shiftedWeightedFib (fun m ↦ q ^ m) 1 (n + j + 1) =
      weightedFib (fun m ↦ q ^ m) (n + j + 2) *
          shiftedWeightedFib (fun m ↦ q ^ m) 1 n +
        (-1 : R) ^ n * q ^ (n * (n + 1) / 2) *
          shiftedWeightedFib (fun m ↦ q ^ m) (n + 1) (j + 1) := by
  simpa using weightedFib_vajda_q q n 0 j

end QFibonacciSpecializations

end Papers.arxiv_2301_08016
