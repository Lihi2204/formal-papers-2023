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
public import PaperLib.Combinatorics.BoardTiling.DominoStrip
public import Papers.arxiv_2301_08016.Defs
public import Papers.arxiv_2301_08016.TilingCombinatorics
public import Papers.arxiv_2301_08016.FaultAndBinomial

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Weighted Fibonacci Sum Identities and `DominoStrip` Weighted Bijection

Formalization of Theorems 4--8 (`\label{Fib-21}`, `main.tex`, lines 779--901) of
Bhatnagar--Kumari--Schlosser, *A weighted extension of Fibonacci numbers* (`arXiv:2301.08016v1`),
and the weighted bijection `dominoStripWeight` to
`Finpartition.dominoTilings (Combinatorics.Grid.stripBoard n)`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2301_08016

open Finset

/-! ### Private Combinatorial Word and Product Helpers -/

section Helpers

private lemma append_mem_boardWords_one_two {m n : ℕ} {u v : List ℕ}
    (hu : u ∈ Finpartition.boardWords ({1, 2} : Set ℕ) m)
    (hv : v ∈ Finpartition.boardWords ({1, 2} : Set ℕ) n) :
    u ++ v ∈ Finpartition.boardWords ({1, 2} : Set ℕ) (m + n) := by
  have hm := Finpartition.mem_boardWords.mp hu; have hn := Finpartition.mem_boardWords.mp hv
  exact Finpartition.mem_boardWords.mpr ⟨by simp [hm.1, hn.1], fun l hl ↦ by
    rcases List.mem_append.mp hl with ha | hb <;> [exact hm.2 l ha; exact hn.2 l hb]⟩

private lemma append_cons_mem_boardWords_one_two {m n l : ℕ} (hl : l = 1 ∨ l = 2)
    {u v : List ℕ} (hu : u ∈ Finpartition.boardWords ({1, 2} : Set ℕ) m)
    (hv : v ∈ Finpartition.boardWords ({1, 2} : Set ℕ) n) :
    u ++ l :: v ∈ Finpartition.boardWords ({1, 2} : Set ℕ) (m + l + n) := by
  have hm := Finpartition.mem_boardWords.mp hu; have hn := Finpartition.mem_boardWords.mp hv
  refine Finpartition.mem_boardWords.mpr ⟨by simp [hm.1, hn.1]; omega, fun x hx ↦ ?_⟩
  simp only [List.mem_append, List.mem_cons] at hx
  rcases hx with ha | rfl | hb <;> [exact hm.2 x ha; exact ⟨by omega, by simp [hl]⟩;
    exact hn.2 x hb]

private lemma replicate_two_mem_boardWords (m : ℕ) :
    List.replicate m 2 ∈ Finpartition.boardWords ({1, 2} : Set ℕ) (2 * m) :=
  Finpartition.mem_boardWords.mpr ⟨by simp [Nat.mul_comm], fun _ hx ↦ by
    rw [(List.mem_replicate.mp hx).2]; simp⟩

private lemma split_first_mem {α : Type*} {l : List α} {a : α} (ha : a ∈ l) :
    ∃ p q : List α, l = p ++ a :: q ∧ a ∉ p := by
  classical
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa; exact ⟨[], xs, rfl, by simp⟩
    · rcases ih ((List.mem_cons.mp ha).resolve_left (Ne.symm hxa)) with ⟨p, q, rfl, hp⟩
      exact ⟨x :: p, q, rfl, by simp [Ne.symm hxa, hp]⟩

private lemma split_last_mem {α : Type*} {u : List α} {a : α} (ha : a ∈ u) :
    ∃ v p : List α, u = v ++ a :: p ∧ a ∉ p := by
  rcases split_first_mem (List.mem_reverse.mpr ha) with ⟨p, q, hrev, hp⟩
  have h := congrArg List.reverse hrev
  simp only [List.reverse_reverse, List.reverse_append, List.reverse_cons, List.append_assoc,
    List.singleton_append] at h
  exact ⟨q.reverse, p.reverse, h, by simpa using hp⟩

private lemma eq_replicate_two_of_not_mem_one {N : ℕ} {u : List ℕ}
    (hu : u ∈ Finpartition.boardWords ({1, 2} : Set ℕ) N) (hnot : 1 ∉ u) :
    u = List.replicate u.length 2 ∧ 2 * u.length = N := by
  have hup := Finpartition.mem_boardWords.mp hu
  have hrep : u = List.replicate u.length 2 := List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ by
    rcases (by simpa using (hup.2 x hx).2 : x = 1 ∨ x = 2) with rfl | rfl
    · exact (hnot hx).elim
    · rfl⟩
  have hs := hup.1; conv_lhs at hs => rw [hrep]
  simp only [List.sum_replicate, smul_eq_mul] at hs; exact ⟨hrep, by omega⟩

private lemma append_cons_replicate_inj {a b : ℕ} (hab : a ≠ b) {v₁ v₂ : List ℕ} {m₁ m₂ : ℕ}
    (h : v₁ ++ a :: List.replicate m₁ b = v₂ ++ a :: List.replicate m₂ b) :
    m₁ = m₂ ∧ v₁ = v₂ := by
  have hm : m₁ = m₂ := by
    by_contra hne
    wlog hlt : m₁ < m₂ generalizing m₁ m₂ v₁ v₂
    · exact this h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hr := congrArg List.reverse h
    simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.append_assoc,
      List.singleton_append] at hr
    have hg := congrArg (fun l : List ℕ ↦ l[m₁]?) hr
    rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
      List.getElem?_cons_zero, List.getElem?_append_left (by simp [hlt]),
      List.getElem?_replicate] at hg
    simp only [hlt, ↓reduceIte] at hg; exact hab (Option.some.inj hg)
  subst hm; exact ⟨rfl, List.append_cancel_right h⟩

private lemma wordWeight_replicate_two {R : Type*} [CommSemiring R] (w : ℕ → R) (offset m : ℕ) :
    wordWeight w offset (List.replicate m 2) = ∏ j ∈ Finset.range m, w (offset + 2 * j + 1) := by
  induction m generalizing offset with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, wordWeight_cons_two, ih (offset + 2), Finset.prod_range_succ',
      mul_comm]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ by ring_nf

private lemma prod_range_eq_prod_Icc_step {R : Type*} [CommSemiring R] (w : ℕ → R)
    (c : ℕ) {k n : ℕ} (hk : k ≤ n) :
    (∏ j ∈ Finset.range (n - k), w (2 * k + c + 2 * j + 1)) =
      ∏ t ∈ Finset.Icc (k + 1) n, w (2 * t + c - 1) :=
  Finset.prod_bij (fun j _ ↦ k + 1 + j)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
    (fun _ _ _ _ hab ↦ by omega) (fun t ht ↦ ⟨t - (k + 1), Finset.mem_range.mpr
      (by rw [Finset.mem_Icc] at ht; omega), by rw [Finset.mem_Icc] at ht; omega⟩)
    (fun j _ ↦ by congr 1; omega)

private lemma prod_Icc_div_cancel {F : Type*} [Field F] (f : ℕ → F) {k n : ℕ} (hk : k ≤ n)
    (hf : ∀ t ∈ Finset.Icc 1 n, f t ≠ 0) :
    (∏ t ∈ Finset.Icc 1 n, f t) / (∏ t ∈ Finset.Icc 1 k, f t) =
      ∏ t ∈ Finset.Icc (k + 1) n, f t := by
  have hu : Finset.Icc 1 n = Finset.Icc 1 k ∪ Finset.Icc (k + 1) n := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) n) :=
    Finset.disjoint_left.mpr fun t h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  have hne : (∏ t ∈ Finset.Icc 1 k, f t) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t ht ↦
    hf t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, le_trans (Finset.mem_Icc.mp ht).2 hk⟩)
  rw [hu, Finset.prod_union hd, mul_div_cancel_left₀ _ hne]

private lemma count_and_sum_one_two {u : List ℕ} (hu : ∀ l ∈ u, l = 1 ∨ l = 2) :
    u.count 1 + u.count 2 = u.length ∧ u.sum + u.count 1 = 2 * u.length := by
  induction u with
  | nil => simp
  | cons l t ih =>
    have iht := ih fun x hx ↦ hu x (List.mem_cons_of_mem l hx)
    rcases hu l List.mem_cons_self with rfl | rfl <;> simp only [List.sum_cons, List.count_cons,
      beq_self_eq_true, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true, add_zero,
      List.length_cons] <;> omega

private lemma boardWord_len_le_one_or_concat {m : ℕ} {q : List ℕ} {l : ℕ}
    (hq : q ++ [l] ∈ Finpartition.boardWords ({1, 2} : Set ℕ) m) :
    (l = 1 ∨ l = 2) ∧ q ∈ Finpartition.boardWords ({1, 2} : Set ℕ) (m - l) := by
  have hm := Finpartition.mem_boardWords.mp hq
  exact ⟨by simpa using (hm.2 l (by simp)).2, Finpartition.mem_boardWords.mpr
    ⟨by have := hm.1; simp at this; omega, fun x hx ↦ hm.2 x (by simp [hx])⟩⟩

private lemma boardWords_zero_eq {u : List ℕ}
    (hu : u ∈ Finpartition.boardWords ({1, 2} : Set ℕ) 0) : u = [] := by
  have hm := Finpartition.mem_boardWords.mp hu
  rcases u with _ | ⟨x, _⟩
  · rfl
  · have := (hm.2 x (by simp)).1; simp only [List.sum_cons] at hm; omega

private lemma boardWords_one_eq {u : List ℕ}
    (hu : u ∈ Finpartition.boardWords ({1, 2} : Set ℕ) 1) : u = [1] := by
  have hm := Finpartition.mem_boardWords.mp hu
  rcases u with _ | ⟨x, xs⟩
  · simp at hm
  · rcases (hm.2 x (by simp)).2 with rfl | rfl
    · rw [boardWords_zero_eq (u := xs) (Finpartition.mem_boardWords.mpr
        ⟨by simp at hm; omega, fun y hy ↦ hm.2 y (by simp [hy])⟩)]
    · simp at hm; omega

end Helpers

/-! ### Last-Square Even/Odd Sums (Theorems 4 and 5) -/

section EvenOddSums

private lemma sum_boardWords_filter_one_mem {R : Type*} [CommSemiring R] (w : ℕ → R)
    (n c : ℕ) (hc : c ≤ 1) :
    ∑ u ∈ (Finpartition.boardWords ({1, 2} : Set ℕ) (2 * n + c)).filter (fun u ↦ 1 ∈ u),
        wordWeight w 0 u =
      ∑ k ∈ Finset.Icc (1 - c) n,
        (∏ t ∈ Finset.Icc (k + 1) n, w (2 * t + c - 1)) * combWeightedFib w (2 * k + c) := by
  have hsigma :
      ∑ x ∈ (Finset.Icc (1 - c) n).sigma
          (fun k ↦ Finpartition.boardWords ({1, 2} : Set ℕ) (2 * k + c - 1)),
        (∏ t ∈ Finset.Icc (x.1 + 1) n, w (2 * t + c - 1)) * wordWeight w 0 x.2 =
      ∑ k ∈ Finset.Icc (1 - c) n,
        (∏ t ∈ Finset.Icc (k + 1) n, w (2 * t + c - 1)) * combWeightedFib w (2 * k + c) := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := (Finset.mem_Icc.mp hk).1; dsimp only
    conv_rhs => rw [show 2 * k + c = (2 * k + c - 1) + 1 by omega,
      combWeightedFib_succ_eq_sum_boardWords, Finset.mul_sum]
  rw [← hsigma]; refine (Finset.sum_bij (fun x _ ↦ x.2 ++ 1 :: List.replicate (n - x.1) 2)
    (fun ⟨k, v⟩ hx ↦ by
      rcases Finset.mem_sigma.mp hx with ⟨hk, hv⟩; rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
      dsimp only at hk1 hkn hv ⊢; refine Finset.mem_filter.mpr ⟨?_, by simp⟩
      rw [show 2 * n + c = (2 * k + c - 1) + 1 + 2 * (n - k) by omega]
      exact append_cons_mem_boardWords_one_two (Or.inl rfl) hv (replicate_two_mem_boardWords _))
    (fun ⟨k₁, v₁⟩ hx₁ ⟨k₂, v₂⟩ hx₂ hEq ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hx₁ hx₂; dsimp only at hEq
      rcases append_cons_replicate_inj (by omega : (1 : ℕ) ≠ 2) hEq with ⟨_, hv⟩
      have hk : k₁ = k₂ := by omega
      subst hk; exact congrArg (Sigma.mk k₁) hv)
    (fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨humem, h1⟩
      have hup := Finpartition.mem_boardWords.mp humem
      rcases split_last_mem h1 with ⟨v, p, hsplit, hp⟩
      have hprep : p = List.replicate p.length 2 := List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ by
        rcases (by simpa using (hup.2 x (by rw [hsplit]; simp [hx])).2 : x = 1 ∨ x = 2)
          with rfl | rfl <;> [exact (hp hx).elim; rfl]⟩
      have hsum : v.sum + 1 + 2 * p.length = 2 * n + c := by
        have hs := hup.1; rw [hsplit, hprep] at hs
        simp only [List.sum_append, List.sum_cons, List.sum_replicate, smul_eq_mul] at hs; omega
      have hv_mem : v ∈ Finpartition.boardWords ({1, 2} : Set ℕ) (2 * (n - p.length) + c - 1) :=
        Finpartition.mem_boardWords.mpr ⟨by omega, fun x hx ↦ hup.2 x (by simp [hsplit, hx])⟩
      refine ⟨⟨n - p.length, v⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr
        ⟨by dsimp only; omega, by dsimp only; omega⟩, hv_mem⟩, ?_⟩
      dsimp only; rw [show n - (n - p.length) = p.length by omega, ← hprep, ← hsplit])
    (fun ⟨k, v⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hx
      have hvsum := (Finpartition.mem_boardWords.mp hx.2).1; have hk1 := hx.1.1; dsimp only
      rw [wordWeight_append, zero_add, hvsum, wordWeight_cons_one,
        show 2 * k + c - 1 + 1 = 2 * k + c by omega, wordWeight_replicate_two,
        prod_range_eq_prod_Icc_step w c hx.1.2, mul_comm])).symm

/-- Combinatorial last-square decomposition of a `2n`-board:
$\sum_{k = 1}^n \left(\prod_{t = k + 1}^n w_{2t - 1}\right) f_{2k} + \prod_{t = 1}^n w_{2t - 1}
= f_{2n + 1}$. -/
theorem sum_prod_odd_mul_combWeightedFib_even {R : Type*} [CommSemiring R] (w : ℕ → R) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n,
        (∏ t ∈ Finset.Icc (k + 1) n, w (2 * t - 1)) * combWeightedFib w (2 * k)) +
      (∏ t ∈ Finset.Icc 1 n, w (2 * t - 1)) =
      combWeightedFib w (2 * n + 1) := by
  rw [combWeightedFib_succ_eq_sum_boardWords]
  have h0 : ∏ j ∈ Finset.range n, w (0 + 2 * j + 1) = ∏ t ∈ Finset.Icc 1 n, w (2 * t - 1) := by
    simpa only [Nat.sub_zero, add_zero] using prod_range_eq_prod_Icc_step w 0 (Nat.zero_le n)
  rw [← Finset.sum_erase_add _ _ (replicate_two_mem_boardWords n), wordWeight_replicate_two, h0]
  congr 1
  have hfilt : (Finpartition.boardWords ({1, 2} : Set ℕ) (2 * n)).erase (List.replicate n 2) =
      (Finpartition.boardWords ({1, 2} : Set ℕ) (2 * n + 0)).filter (fun u ↦ 1 ∈ u) := by
    ext u; simp only [Finset.mem_erase, Finset.mem_filter, add_zero]
    refine ⟨fun ⟨hne, hu⟩ ↦ ⟨hu, ?_⟩, fun ⟨hu, h1⟩ ↦ ⟨fun hEq ↦ by simp [hEq] at h1, hu⟩⟩
    by_contra hnot; obtain ⟨hrep', _⟩ := eq_replicate_two_of_not_mem_one hu hnot
    exact hne (by rwa [show u.length = n by omega] at hrep')
  rw [hfilt]; simpa using (sum_boardWords_filter_one_mem w n 0 (Nat.zero_le 1)).symm

/-- Field form of the even-index weighted Fibonacci sum:
$$\sum_{k = 1}^n \frac{w_1 w_3 \cdots w_{2n - 1}}{w_1 w_3 \cdots w_{2k - 1}} f_{2k}
= f_{2n + 1} - w_1 w_3 \cdots w_{2n - 1}.$$ -/
theorem sum_div_odd_prod_mul_weightedFib_even {F : Type*} [Field F] (w : ℕ → F) (n : ℕ)
    (hw : ∀ t ∈ Finset.Icc 1 n, w (2 * t - 1) ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
        (∏ t ∈ Finset.Icc 1 n, w (2 * t - 1)) / (∏ t ∈ Finset.Icc 1 k, w (2 * t - 1)) *
          weightedFib w (2 * k) =
      weightedFib w (2 * n + 1) - ∏ t ∈ Finset.Icc 1 n, w (2 * t - 1) := by
  refine eq_sub_of_add_eq ?_
  have hcomb := sum_prod_odd_mul_combWeightedFib_even w n
  simp only [combWeightedFib_eq_weightedFib] at hcomb; rw [← hcomb]; congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [prod_Icc_div_cancel (fun t ↦ w (2 * t - 1)) (Finset.mem_Icc.mp hk).2 hw]

/-- Combinatorial last-square decomposition of a `(2n + 1)`-board. -/
theorem sum_prod_even_mul_combWeightedFib_odd {R : Type*} [CommSemiring R] (w : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n,
        (∏ t ∈ Finset.Icc (k + 1) n, w (2 * t)) * combWeightedFib w (2 * k + 1) =
      combWeightedFib w (2 * n + 2) := by
  rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, combWeightedFib_succ_eq_sum_boardWords]
  have hfilt : Finpartition.boardWords ({1, 2} : Set ℕ) (2 * n + 1) =
      (Finpartition.boardWords ({1, 2} : Set ℕ) (2 * n + 1)).filter (fun u ↦ 1 ∈ u) := by
    ext u; simp only [Finset.mem_filter, iff_self_and]
    intro hu; by_contra hnot; obtain ⟨_, _⟩ := eq_replicate_two_of_not_mem_one hu hnot; omega
  rw [hfilt]; simpa [show ∀ t, 2 * t + 1 - 1 = 2 * t by intro t; omega] using
    (sum_boardWords_filter_one_mem w n 1 le_rfl).symm

/-- Field form of the odd-index weighted Fibonacci sum. -/
theorem sum_div_even_prod_mul_weightedFib_odd {F : Type*} [Field F] (w : ℕ → F) (n : ℕ)
    (hw : ∀ t ∈ Finset.Icc 1 n, w (2 * t) ≠ 0) :
    ∑ k ∈ Finset.Icc 0 n,
        (∏ t ∈ Finset.Icc 1 n, w (2 * t)) / (∏ t ∈ Finset.Icc 1 k, w (2 * t)) *
          weightedFib w (2 * k + 1) =
      weightedFib w (2 * n + 2) := by
  have hcomb := sum_prod_even_mul_combWeightedFib_odd w n
  simp only [combWeightedFib_eq_weightedFib] at hcomb; rw [← hcomb]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [prod_Icc_div_cancel (fun t ↦ w (2 * t)) (Finset.mem_Icc.mp hk).2 hw]

end EvenOddSums

/-! ### Last-Common-Fault Decomposition and Weighted Sum of Squares (Theorem 6) -/

section WeightedSquares

private def HasLastCommonFault (n : ℕ) (T₁ : Finpartition (Finset.Icc 1 n))
    (T₂ : Finpartition (Finset.Icc 1 (n + 1))) (k : ℕ) : Prop :=
  HasFaultAt T₁ k ∧ HasFaultAt T₂ k ∧
    ∀ j ∈ Finset.Icc (k + 1) n, ¬ (HasFaultAt T₁ j ∧ HasFaultAt T₂ j)

private lemma hasFaultAt_zero {m : ℕ} (T : Finpartition (Finset.Icc 1 m)) : HasFaultAt T 0 := by
  rw [hasFaultAt_iff]; intro hmem
  have h := Finset.mem_Icc.mp (Finpartition.subset _ hmem (Finset.mem_insert_self 0 {1})); omega

private lemma exists_unique_lastCommonFault {n : ℕ} (T₁ : Finpartition (Finset.Icc 1 n))
    (T₂ : Finpartition (Finset.Icc 1 (n + 1))) :
    ∃! k, k ∈ Finset.Icc 0 n ∧ HasLastCommonFault n T₁ T₂ k := by
  classical
  let S := (Finset.Icc 0 n).filter fun k ↦ HasFaultAt T₁ k ∧ HasFaultAt T₂ k
  have h0 : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩, hasFaultAt_zero T₁, hasFaultAt_zero T₂⟩
  have hkf := Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0⟩)
  refine ⟨S.max' ⟨0, h0⟩, ⟨hkf.1, hkf.2.1, hkf.2.2, fun j hj hfj ↦ ?_⟩, fun k' ⟨hk'm, hk'f⟩ ↦ ?_⟩
  · have := Finset.le_max' S j (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hj).2⟩, hfj⟩)
    have := (Finset.mem_Icc.mp hj).1; omega
  · by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hk'f.2.2 _ (Finset.mem_Icc.mpr ⟨hlt, (Finset.mem_Icc.mp hkf.1).2⟩) hkf.2
    · have := Finset.le_max' S k' (Finset.mem_filter.mpr ⟨hk'm, hk'f.1, hk'f.2.1⟩); omega

private def lastFaultSuffix (m : ℕ) : List ℕ × List ℕ :=
  if m % 2 = 0 then (List.replicate (m / 2) 2, 1 :: List.replicate (m / 2) 2)
  else (1 :: List.replicate (m / 2) 2, List.replicate ((m + 1) / 2) 2)

private lemma lastFaultSuffix_mem_boardWords (m : ℕ) :
    (lastFaultSuffix m).1 ∈ Finpartition.boardWords ({1, 2} : Set ℕ) m ∧
      (lastFaultSuffix m).2 ∈ Finpartition.boardWords ({1, 2} : Set ℕ) (m + 1) := by
  have hrep : ∀ k, List.replicate k 2 ∈ Finpartition.boardWords ({1, 2} : Set ℕ) (2 * k) :=
    replicate_two_mem_boardWords
  have hcons : ∀ k,
      1 :: List.replicate k 2 ∈ Finpartition.boardWords ({1, 2} : Set ℕ) (2 * k + 1) := fun k ↦
    Finpartition.mem_boardWords.mpr ⟨by simp; omega, fun _ hx ↦ by
      rcases List.mem_cons.mp hx with rfl | hx <;> [simp; simp [(List.mem_replicate.mp hx).2]]⟩
  unfold lastFaultSuffix; split_ifs
  · exact ⟨by convert hrep (m / 2) using 2; omega, by convert hcons (m / 2) using 2; omega⟩
  · exact ⟨by convert hcons (m / 2) using 2; omega,
      by convert hrep ((m + 1) / 2) using 2; omega⟩

private lemma lastFaultSuffix_add_two (m : ℕ) :
    lastFaultSuffix (m + 2) = ((lastFaultSuffix m).1 ++ [2], (lastFaultSuffix m).2 ++ [2]) := by
  unfold lastFaultSuffix; split_ifs <;> try omega
  · simp only [show (m + 2) / 2 = m / 2 + 1 by omega, List.replicate_succ', List.cons_append]
  · simp only [show (m + 2) / 2 = m / 2 + 1 by omega,
      show (m + 2 + 1) / 2 = (m + 1) / 2 + 1 by omega, List.replicate_succ', List.cons_append]

private lemma wordWeight_lastFaultSuffix {R : Type*} [CommSemiring R] (w : ℕ → R) (k m : ℕ) :
    wordWeight w k (lastFaultSuffix m).1 * wordWeight w k (lastFaultSuffix m).2 =
      ∏ t ∈ Finset.Icc (k + 1) (k + m), w t := by
  induction m using Nat.twoStepInduction with
  | zero => simp [lastFaultSuffix]
  | one => simp [lastFaultSuffix, Finset.Icc_self]
  | more m ih _ =>
    rw [lastFaultSuffix_add_two]; have hm := lastFaultSuffix_mem_boardWords m
    simp only [wordWeight_append, wordWeight_cons_two, wordWeight_nil, mul_one,
      (Finpartition.mem_boardWords.mp hm.1).1, (Finpartition.mem_boardWords.mp hm.2).1]
    rw [show k + (m + 2) = k + m + 2 by omega,
      Finset.prod_Icc_succ_top (by omega : k + 1 ≤ k + m + 2),
      Finset.prod_Icc_succ_top (by omega : k + 1 ≤ k + m + 1), ← ih]; ring

private lemma sum_prefix_replicate_two {t : ℕ} {a b : List ℕ} (h : List.replicate t 2 = a ++ b) :
    a.sum % 2 = 0 := by
  have ha : a = List.replicate (min t a.length) 2 := by
    have := congrArg (List.take a.length) h
    rw [List.take_left, List.take_replicate, min_comm] at this; exact this.symm
  rw [ha, List.sum_replicate, smul_eq_mul]; omega

private lemma sum_prefix_cons_one_replicate_two {t : ℕ} {a b : List ℕ}
    (h : 1 :: List.replicate t 2 = a ++ b) (ha : 1 ≤ a.sum) : a.sum % 2 = 1 := by
  rcases a with _ | ⟨x, xs⟩
  · simp at ha
  · simp only [List.cons_append, List.cons.injEq] at h
    have := sum_prefix_replicate_two h.2; rw [List.sum_cons, h.1]; omega

private lemma lastFaultSuffix_no_common_prefix (m r : ℕ) (hr : 1 ≤ r)
    {a₁ b₁ a₂ b₂ : List ℕ} (h₁ : (lastFaultSuffix m).1 = a₁ ++ b₁) (hs₁ : a₁.sum = r)
    (h₂ : (lastFaultSuffix m).2 = a₂ ++ b₂) (hs₂ : a₂.sum = r) : False := by
  unfold lastFaultSuffix at h₁ h₂
  split_ifs at h₁ h₂ <;> [
    (have := sum_prefix_replicate_two h₁; have := sum_prefix_cons_one_replicate_two h₂ (by omega));
    (have := sum_prefix_cons_one_replicate_two h₁ (by omega); have := sum_prefix_replicate_two h₂)]
    <;> omega

private lemma eq_lastFaultSuffix_of_no_common_prefix (m : ℕ) :
    ∀ {s₁ s₂ : List ℕ}, s₁ ∈ Finpartition.boardWords ({1, 2} : Set ℕ) m →
      s₂ ∈ Finpartition.boardWords ({1, 2} : Set ℕ) (m + 1) →
      (∀ r ∈ Finset.Icc 1 m, ¬ ((∃ a₁ b₁, s₁ = a₁ ++ b₁ ∧ a₁.sum = r) ∧
        (∃ a₂ b₂, s₂ = a₂ ++ b₂ ∧ a₂.sum = r))) →
      (s₁, s₂) = lastFaultSuffix m := by
  induction m using Nat.twoStepInduction with
  | zero => intro s₁ s₂ hs₁ hs₂ _; rw [boardWords_zero_eq hs₁, boardWords_one_eq hs₂]; rfl
  | one =>
    intro s₁ s₂ hs₁ hs₂ hno; obtain rfl := boardWords_one_eq hs₁
    rcases List.eq_nil_or_concat s₂ with rfl | ⟨q₂, l₂, rfl⟩
    · have h0 := (Finpartition.mem_boardWords.mp hs₂).1; simp at h0
    · simp only [List.concat_eq_append] at hs₂ hno ⊢
      rcases boardWord_len_le_one_or_concat hs₂ with ⟨rfl | rfl, hq₂⟩
      · obtain rfl := boardWords_one_eq hq₂
        exact (hno 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) ⟨⟨[1], [], rfl, rfl⟩,
          ⟨[1], [1], rfl, rfl⟩⟩).elim
      · rw [boardWords_zero_eq hq₂]; rfl
  | more m ih _ =>
    intro s₁ s₂ hs₁ hs₂ hno
    rcases List.eq_nil_or_concat s₂ with rfl | ⟨q₂, l₂, rfl⟩
    · have h0 := (Finpartition.mem_boardWords.mp hs₂).1; simp at h0
    · simp only [List.concat_eq_append] at hs₂ hno ⊢
      rcases boardWord_len_le_one_or_concat hs₂ with ⟨rfl | rfl, hq₂⟩
      · exact (hno (m + 2) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
          ⟨⟨s₁, [], (List.append_nil _).symm, (Finpartition.mem_boardWords.mp hs₁).1⟩,
            ⟨q₂, [1], rfl, (Finpartition.mem_boardWords.mp hq₂).1⟩⟩).elim
      · rcases List.eq_nil_or_concat s₁ with rfl | ⟨q₁, l₁, rfl⟩
        · have h0 := (Finpartition.mem_boardWords.mp hs₁).1; simp at h0
        · simp only [List.concat_eq_append] at hs₁ hno ⊢
          rcases boardWord_len_le_one_or_concat hs₁ with ⟨rfl | rfl, hq₁⟩
          · exact (hno (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              ⟨⟨q₁, [1], rfl, (Finpartition.mem_boardWords.mp hq₁).1⟩,
                ⟨q₂, [2], rfl, (Finpartition.mem_boardWords.mp hq₂).1⟩⟩).elim
          · have hqpair : (q₁, q₂) = lastFaultSuffix m :=
              ih (by simpa using hq₁) (by simpa using hq₂) fun r hr ⟨⟨a₁, b₁, h₁, hs₁'⟩,
                ⟨a₂, b₂, h₂, hs₂'⟩⟩ ↦ by
                rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
                exact hno r (Finset.mem_Icc.mpr ⟨hr1, by omega⟩)
                  ⟨⟨a₁, b₁ ++ [2], by rw [h₁, List.append_assoc], hs₁'⟩,
                    ⟨a₂, b₂ ++ [2], by rw [h₂, List.append_assoc], hs₂'⟩⟩
            rw [lastFaultSuffix_add_two, ← congrArg Prod.fst hqpair, ← congrArg Prod.snd hqpair]

private lemma hasFaultAt_word_iff {n k : ℕ} (hkn : k ≤ n) {u : List ℕ}
    (hu : u ∈ Finpartition.boardWords ({1, 2} : Set ℕ) n) :
    HasFaultAt (Finpartition.boardTilingOfWord n u) k ↔
      ∃ p ∈ Finpartition.boardWords ({1, 2} : Set ℕ) k,
        ∃ s ∈ Finpartition.boardWords ({1, 2} : Set ℕ) (n - k), u = p ++ s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [Nat.add_sub_cancel_left]; exact hasFaultAt_boardTilingOfWord_iff hu

private lemma hasFaultAt_append_add_iff {n k r : ℕ} (hkr : k + r ≤ n) (hr : 1 ≤ r)
    {p s : List ℕ} (hp : p ∈ Finpartition.boardWords ({1, 2} : Set ℕ) k)
    (hs : s ∈ Finpartition.boardWords ({1, 2} : Set ℕ) (n - k)) :
    HasFaultAt (Finpartition.boardTilingOfWord n (p ++ s)) (k + r) ↔
      ∃ a b : List ℕ, s = a ++ b ∧ a.sum = r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ n)
  rw [Nat.add_sub_cancel_left] at hs
  rw [hasFaultAt_word_iff hkr (append_mem_boardWords_one_two hp hs)]
  refine ⟨fun ⟨A, hA, B, _, hEq⟩ ↦ ?_, fun ⟨a, b, hsab, hasum⟩ ↦ ?_⟩
  · have hAp : p.length < A.length := by
      by_contra hle; have htk := congrArg (List.take A.length) hEq
      rw [List.take_append_of_le_length (by omega), List.take_left] at htk
      have hs' := List.sum_take_add_sum_drop p A.length
      rw [htk, (Finpartition.mem_boardWords.mp hp).1, (Finpartition.mem_boardWords.mp hA).1] at hs'
      omega
    have htk := congrArg (List.take p.length) hEq
    rw [List.take_left, List.take_append_of_le_length hAp.le] at htk
    have hdrop : s = A.drop p.length ++ B := List.append_cancel_left <| by
      calc p ++ s = A ++ B := hEq
        _ = (A.take p.length ++ A.drop p.length) ++ B := by rw [List.take_append_drop]
        _ = p ++ (A.drop p.length ++ B) := by rw [← htk, List.append_assoc]
    have hs' := List.sum_take_add_sum_drop A p.length
    rw [← htk, (Finpartition.mem_boardWords.mp hp).1, (Finpartition.mem_boardWords.mp hA).1] at hs'
    exact ⟨A.drop p.length, B, hdrop, by omega⟩
  · have hs_parts := Finpartition.mem_boardWords.mp hs
    exact ⟨p ++ a, append_mem_boardWords_one_two hp (Finpartition.mem_boardWords.mpr
      ⟨hasum, fun x hx ↦ hs_parts.2 x (by simp [hsab, hx])⟩), b, Finpartition.mem_boardWords.mpr
      ⟨by have := hs_parts.1; rw [hsab, List.sum_append] at this; omega,
        fun x hx ↦ hs_parts.2 x (by simp [hsab, hx])⟩, by rw [hsab, List.append_assoc]⟩

private lemma append_lastFaultSuffix_mem {k n : ℕ} (hkn : k ≤ n) {p₁ p₂ : List ℕ}
    (hp₁ : p₁ ∈ Finpartition.boardWords ({1, 2} : Set ℕ) k)
    (hp₂ : p₂ ∈ Finpartition.boardWords ({1, 2} : Set ℕ) k) :
    p₁ ++ (lastFaultSuffix (n - k)).1 ∈ Finpartition.boardWords ({1, 2} : Set ℕ) n ∧
      p₂ ++ (lastFaultSuffix (n - k)).2 ∈ Finpartition.boardWords ({1, 2} : Set ℕ) (n + 1) := by
  have hs := lastFaultSuffix_mem_boardWords (n - k)
  exact ⟨by convert append_mem_boardWords_one_two hp₁ hs.1 using 2; omega,
    by convert append_mem_boardWords_one_two hp₂ hs.2 using 2; omega⟩

private lemma hasLastCommonFault_append_lastFaultSuffix {k n : ℕ} (hkn : k ≤ n)
    {a₁ a₂ : List ℕ} (ha₁ : a₁ ∈ Finpartition.boardWords ({1, 2} : Set ℕ) k)
    (ha₂ : a₂ ∈ Finpartition.boardWords ({1, 2} : Set ℕ) k) :
    HasLastCommonFault n (Finpartition.boardTilingOfWord n (a₁ ++ (lastFaultSuffix (n - k)).1))
      (Finpartition.boardTilingOfWord (n + 1) (a₂ ++ (lastFaultSuffix (n - k)).2)) k := by
  have hs := lastFaultSuffix_mem_boardWords (n - k)
  obtain ⟨h1, h2⟩ := append_lastFaultSuffix_mem hkn ha₁ ha₂
  have hs2 : (lastFaultSuffix (n - k)).2 ∈
      Finpartition.boardWords ({1, 2} : Set ℕ) (n + 1 - k) := by
    rw [show n + 1 - k = n - k + 1 by omega]; exact hs.2
  refine ⟨(hasFaultAt_word_iff hkn h1).mpr ⟨a₁, ha₁, _, hs.1, rfl⟩,
    (hasFaultAt_word_iff (by omega) h2).mpr ⟨a₂, ha₂, _, hs2, rfl⟩, fun j hj ⟨hf₁, hf₂⟩ ↦ ?_⟩
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩; rw [show j = k + (j - k) by omega] at hf₁ hf₂
  rcases (hasFaultAt_append_add_iff (by omega) (by omega) ha₁ hs.1).mp hf₁ with ⟨_, _, h₁, hs₁⟩
  rcases (hasFaultAt_append_add_iff (by omega) (by omega) ha₂ hs2).mp hf₂ with ⟨_, _, h₂, hs₂⟩
  exact lastFaultSuffix_no_common_prefix (n - k) (j - k) (by omega) h₁ hs₁ h₂ hs₂

/-- Combinatorial last-common-fault proof of Theorem 6: decomposing pairs
`(T₁, T₂)` of `{1, 2}`-board tilings of `[n]` and `[n + 1]` by their last common fault
`k ∈ {0, ..., n}` yields
$f_{n + 1} f_{n + 2} = \sum_{k = 0}^n \left(\prod_{t = k + 1}^n w_t\right) f_{k + 1}^2$. -/
theorem combWeightedFib_mul_succ_eq_last_common_fault {R : Type*} [CommSemiring R]
    (w : ℕ → R) (n : ℕ) :
    combWeightedFib w (n + 1) * combWeightedFib w (n + 2) =
      ∑ k ∈ Finset.Icc 0 n,
        (∏ t ∈ Finset.Icc (k + 1) n, w t) * combWeightedFib w (k + 1) ^ 2 := by
  rw [combWeightedFib_succ, combWeightedFib_succ, Finset.sum_mul_sum, ← Finset.sum_product']
  have hrhs :
      ∑ x ∈ (Finset.Icc 0 n).sigma (fun k ↦
          Finpartition.boardWords ({1, 2} : Set ℕ) k ×ˢ Finpartition.boardWords ({1, 2} : Set ℕ) k),
        (∏ t ∈ Finset.Icc (x.1 + 1) n, w t) * (wordWeight w 0 x.2.1 * wordWeight w 0 x.2.2) =
      ∑ k ∈ Finset.Icc 0 n, (∏ t ∈ Finset.Icc (k + 1) n, w t) * combWeightedFib w (k + 1) ^ 2 := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sq, combWeightedFib_succ_eq_sum_boardWords, Finset.sum_mul_sum, ← Finset.sum_product',
      Finset.mul_sum]
  rw [← hrhs]
  refine (Finset.sum_bij (fun x _ ↦
    (Finpartition.boardTilingOfWord n (x.2.1 ++ (lastFaultSuffix (n - x.1)).1),
      Finpartition.boardTilingOfWord (n + 1) (x.2.2 ++ (lastFaultSuffix (n - x.1)).2)))
    (fun x hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product] at hx
      obtain ⟨h1, h2⟩ := append_lastFaultSuffix_mem hx.1.2 hx.2.1 hx.2.2
      exact Finset.mem_product.mpr ⟨Finpartition.boardTilingOfWord_mem_boardTilings h1,
        Finpartition.boardTilingOfWord_mem_boardTilings h2⟩)
    (fun ⟨k₁, p₁, p₂⟩ hx₁ ⟨k₂, q₁, q₂⟩ hx₂ hEq ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product] at hx₁ hx₂
      have hEq₁ := congrArg Prod.fst hEq; have hEq₂ := congrArg Prod.snd hEq
      dsimp only at hEq₁ hEq₂
      have hl₁ := hasLastCommonFault_append_lastFaultSuffix hx₁.1.2 hx₁.2.1 hx₁.2.2
      have hl₂ := hasLastCommonFault_append_lastFaultSuffix hx₂.1.2 hx₂.2.1 hx₂.2.2
      rw [hEq₁, hEq₂] at hl₁; rcases exists_unique_lastCommonFault _ _ with ⟨_, _, huniq⟩
      have hk : k₁ = k₂ := (huniq k₁ ⟨Finset.mem_Icc.mpr hx₁.1, hl₁⟩).trans
        (huniq k₂ ⟨Finset.mem_Icc.mpr hx₂.1, hl₂⟩).symm
      subst hk; have hw₁ := congrArg Finpartition.wordOfBoardTiling hEq₁
      have hw₂ := congrArg Finpartition.wordOfBoardTiling hEq₂
      have m₁ := append_lastFaultSuffix_mem hx₁.1.2 hx₁.2.1 hx₁.2.2
      have m₂ := append_lastFaultSuffix_mem hx₂.1.2 hx₂.2.1 hx₂.2.2
      rw [Finpartition.wordOfBoardTiling_boardTilingOfWord m₁.1,
        Finpartition.wordOfBoardTiling_boardTilingOfWord m₂.1] at hw₁
      rw [Finpartition.wordOfBoardTiling_boardTilingOfWord m₁.2,
        Finpartition.wordOfBoardTiling_boardTilingOfWord m₂.2] at hw₂
      rw [List.append_cancel_right hw₁, List.append_cancel_right hw₂])
    (fun ⟨T₁, T₂⟩ hT ↦ by
      rcases Finset.mem_product.mp hT with ⟨hT₁, hT₂⟩; dsimp only at hT₁ hT₂
      rcases exists_unique_lastCommonFault T₁ T₂ with ⟨k, ⟨hkmem, hf₁, hf₂, hno⟩, _⟩
      have hkn : k ≤ n := (Finset.mem_Icc.mp hkmem).2
      have hbt₁ := Finpartition.mem_boardTilings.mp hT₁
      have hbt₂ := Finpartition.mem_boardTilings.mp hT₂
      have hTeq₁ := Finpartition.boardTilingOfWord_wordOfBoardTiling hbt₁
      have hTeq₂ := Finpartition.boardTilingOfWord_wordOfBoardTiling hbt₂
      rcases (hasFaultAt_word_iff hkn (Finpartition.wordOfBoardTiling_mem_boardWords hbt₁)).mp
        (hTeq₁.symm ▸ hf₁) with ⟨p₁, hp₁, s₁, hs₁, hsp₁⟩
      rcases (hasFaultAt_word_iff (by omega : k ≤ n + 1)
        (Finpartition.wordOfBoardTiling_mem_boardWords hbt₂)).mp
        (hTeq₂.symm ▸ hf₂) with ⟨p₂, hp₂, s₂, hs₂, hsp₂⟩
      rw [show n + 1 - k = n - k + 1 by omega] at hs₂
      have hs_eq : (s₁, s₂) = lastFaultSuffix (n - k) :=
        eq_lastFaultSuffix_of_no_common_prefix (n - k) hs₁ hs₂ fun r hr ⟨⟨a₁, b₁, h₁, hsa₁⟩,
          ⟨a₂, b₂, h₂, hsa₂⟩⟩ ↦ by
          rcases Finset.mem_Icc.mp hr with ⟨hr1, _⟩
          refine hno (k + r) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ⟨?_, ?_⟩
          · rw [← hTeq₁, hsp₁]
            exact (hasFaultAt_append_add_iff (by omega) hr1 hp₁ hs₁).mpr ⟨a₁, b₁, h₁, hsa₁⟩
          · rw [← hTeq₂, hsp₂]
            exact (hasFaultAt_append_add_iff (by omega) hr1 hp₂
              (by rw [show n + 1 - k = n - k + 1 by omega]; exact hs₂)).mpr ⟨a₂, b₂, h₂, hsa₂⟩
      refine ⟨⟨k, (p₁, p₂)⟩, Finset.mem_sigma.mpr ⟨hkmem, Finset.mem_product.mpr ⟨hp₁, hp₂⟩⟩, ?_⟩
      exact Prod.ext (by dsimp only; rw [(congrArg Prod.fst hs_eq).symm, ← hsp₁, hTeq₁])
        (by dsimp only; rw [(congrArg Prod.snd hs_eq).symm, ← hsp₂, hTeq₂]))
    (fun ⟨k, p₁, p₂⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product] at hx
      obtain ⟨h1, h2⟩ := append_lastFaultSuffix_mem hx.1.2 hx.2.1 hx.2.2; dsimp only
      rw [tilingWeight_boardTilingOfWord w h1, tilingWeight_boardTilingOfWord w h2,
        wordWeight_append, wordWeight_append, zero_add, zero_add,
        (Finpartition.mem_boardWords.mp hx.2.1).1, (Finpartition.mem_boardWords.mp hx.2.2).1,
        ← show k + (n - k) = n by omega, ← wordWeight_lastFaultSuffix w k (n - k)]
      simp only [Nat.add_sub_cancel' hx.1.2]; ring)).symm

/-- Fraction-free weighted sum of squares. -/
theorem sum_prod_mul_weightedFib_sq {R : Type*} [CommSemiring R] (w : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, (∏ t ∈ Finset.Icc (k + 1) n, w t) * weightedFib w (k + 1) ^ 2 =
      weightedFib w (n + 1) * weightedFib w (n + 2) := by
  simp only [← combWeightedFib_eq_weightedFib]
  exact (combWeightedFib_mul_succ_eq_last_common_fault w n).symm

/-- Field form of the weighted sum of squares. -/
theorem sum_div_prod_mul_weightedFib_sq {F : Type*} [Field F] (w : ℕ → F) (n : ℕ)
    (hw : ∀ t ∈ Finset.Icc 1 n, w t ≠ 0) :
    ∑ k ∈ Finset.Icc 0 n,
        (∏ t ∈ Finset.Icc 1 n, w t) / (∏ t ∈ Finset.Icc 1 k, w t) *
          weightedFib w (k + 1) ^ 2 =
      weightedFib w (n + 1) * weightedFib w (n + 2) := by
  rw [← sum_prod_mul_weightedFib_sq w n]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [prod_Icc_div_cancel w (Finset.mem_Icc.mp hk).2 hw]

end WeightedSquares

/-! ### Weighted Binomial-Shifted-Fibonacci Convolutions (Theorems 7 and 8) -/

section WeightedBinomConvolution

private lemma sum_weightedBinom_mul_combShiftedWeightedFib_aux {R : Type*} [CommSemiring R]
    (w : ℕ → R) (M n : ℕ) (hMn1 : 2 * n ≤ M + 1) (hMn2 : M ≤ 2 * n) :
    ∑ k ∈ Finset.Icc (2 * n - M) n,
        weightedBinom w n (n - k) * combShiftedWeightedFib w (2 * n - k) (M + k - 2 * n + 1) =
      combWeightedFib w (M + 1) := by
  rw [combWeightedFib_succ_eq_sum_boardWords]
  have hlhs : ∑ x ∈ (Finset.Icc (2 * n - M) n).sigma (fun k ↦
          ((Finpartition.boardWords ({1, 2} : Set ℕ) (n + (n - k))).filter
            (fun u₁ ↦ u₁.length = n ∧ u₁.count 2 = n - k)) ×ˢ
          Finpartition.boardWords ({1, 2} : Set ℕ) (M + k - 2 * n)),
        wordWeight w 0 x.2.1 * wordWeight w (2 * n - x.1) x.2.2 =
      ∑ k ∈ Finset.Icc (2 * n - M) n,
        weightedBinom w n (n - k) * combShiftedWeightedFib w (2 * n - k) (M + k - 2 * n + 1) := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [weightedBinom_eq_sum_boardWords, combShiftedWeightedFib_eq_sum_boardWords,
      Finset.sum_mul_sum, ← Finset.sum_product']
  rw [← hlhs]; refine Finset.sum_bij (fun x _ ↦ x.2.1 ++ x.2.2)
    (fun ⟨k, u₁, u₂⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product, Finset.mem_filter] at hx
      rw [show M = (n + (n - k)) + (M + k - 2 * n) by omega]
      exact append_mem_boardWords_one_two hx.2.1.1 hx.2.2)
    (fun ⟨k₁, u₁, u₂⟩ hx₁ ⟨k₂, v₁, v₂⟩ hx₂ hEq ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product, Finset.mem_filter]
        at hx₁ hx₂; dsimp only at hx₁ hx₂ hEq
      obtain ⟨rfl, rfl⟩ := List.append_inj hEq (by rw [hx₁.2.1.2.1, hx₂.2.1.2.1])
      have hk : k₁ = k₂ := by omega
      subst hk; rfl)
    (fun u hu ↦ by
      have humem := Finpartition.mem_boardWords.mp hu
      have hu12 : ∀ l ∈ u, l = 1 ∨ l = 2 := fun l hl ↦ by simpa using (humem.2 l hl).2
      obtain ⟨hucnt, husum⟩ := count_and_sum_one_two hu12
      have hu₁len : (u.take n).length = n := List.length_take_of_le (by omega)
      obtain ⟨hu₁cnt, hu₁sum⟩ := count_and_sum_one_two (u := u.take n) fun l hl ↦
        hu12 l (List.mem_of_mem_take hl)
      rw [hu₁len] at hu₁cnt hu₁sum
      have hsplit : (u.take n).sum + (u.drop n).sum = M := by
        have := List.sum_take_add_sum_drop u n; omega
      set k := (u.take n).count 1
      have hu₁mem : u.take n ∈ (Finpartition.boardWords ({1, 2} : Set ℕ) (n + (n - k))).filter
          (fun v ↦ v.length = n ∧ v.count 2 = n - k) := Finset.mem_filter.mpr
        ⟨Finpartition.mem_boardWords.mpr ⟨by omega, fun l hl ↦ humem.2 l (List.mem_of_mem_take hl)⟩,
          hu₁len, by omega⟩
      have hu₂mem : u.drop n ∈ Finpartition.boardWords ({1, 2} : Set ℕ) (M + k - 2 * n) :=
        Finpartition.mem_boardWords.mpr ⟨by omega, fun l hl ↦ humem.2 l (List.mem_of_mem_drop hl)⟩
      exact ⟨⟨k, (u.take n, u.drop n)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr
        ⟨by dsimp only; omega, by dsimp only; omega⟩, Finset.mem_product.mpr ⟨hu₁mem, hu₂mem⟩⟩,
        List.take_append_drop n u⟩)
    (fun ⟨k, u₁, u₂⟩ hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product, Finset.mem_filter] at hx
      have hu₁sum : u₁.sum = 2 * n - k := by
        rw [(Finpartition.mem_boardWords.mp hx.2.1.1).1]; omega
      dsimp only; rw [wordWeight_append, zero_add, hu₁sum])

/-- Combinatorial first-`n`-tiles decomposition. -/
theorem sum_weightedBinom_mul_combShiftedWeightedFib_even {R : Type*} [CommSemiring R]
    (w : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        weightedBinom w n (n - k) * combShiftedWeightedFib w (2 * n - k) k =
      combWeightedFib w (2 * n) := by
  cases n with
  | zero => simp
  | succ m =>
    set n := m + 1
    rw [Finset.sum_range_succ', Nat.sub_zero, combShiftedWeightedFib_zero, mul_zero, add_zero]
    have hshift :
        ∑ k ∈ Finset.range n,
            weightedBinom w n (n - (k + 1)) * combShiftedWeightedFib w (2 * n - (k + 1)) (k + 1) =
          ∑ k ∈ Finset.Icc (2 * n - (2 * n - 1)) n, weightedBinom w n (n - k) *
              combShiftedWeightedFib w (2 * n - k) ((2 * n - 1) + k - 2 * n + 1) :=
      Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
        (fun _ _ _ _ hab ↦ by omega) (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr
          (by rw [Finset.mem_Icc] at hk; omega), by rw [Finset.mem_Icc] at hk; omega⟩)
        (fun k hk ↦ by have := Finset.mem_range.mp hk; congr 2; omega)
    rw [hshift, show 2 * n = (2 * n - 1) + 1 by omega]
    exact sum_weightedBinom_mul_combShiftedWeightedFib_aux w (2 * n - 1) n (by omega) (by omega)

/-- Recurrence-form binomial-shifted-Fibonacci identity. -/
theorem sum_weightedBinom_mul_shiftedWeightedFib_even {R : Type*} [CommSemiring R]
    (w : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        weightedBinom w n (n - k) * shiftedWeightedFib w (2 * n - k) k =
      weightedFib w (2 * n) := by
  simp only [← combWeightedFib_eq_weightedFib, ← combShiftedWeightedFib_eq_shiftedWeightedFib]
  exact sum_weightedBinom_mul_combShiftedWeightedFib_even w n

/-- Combinatorial first-`n`-tiles decomposition. -/
theorem sum_weightedBinom_mul_combShiftedWeightedFib_odd {R : Type*} [CommSemiring R]
    (w : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        weightedBinom w n (n - k) * combShiftedWeightedFib w (2 * n - k) (k + 1) =
      combWeightedFib w (2 * n + 1) := by
  have hIcc : Finset.range (n + 1) = Finset.Icc (2 * n - 2 * n) n := by
    rw [Nat.sub_self]; ext x; simp only [Finset.mem_range, Finset.mem_Icc]; omega
  rw [hIcc, show ∑ k ∈ Finset.Icc (2 * n - 2 * n) n,
      weightedBinom w n (n - k) * combShiftedWeightedFib w (2 * n - k) (k + 1) =
    ∑ k ∈ Finset.Icc (2 * n - 2 * n) n, weightedBinom w n (n - k) *
      combShiftedWeightedFib w (2 * n - k) (2 * n + k - 2 * n + 1) from
    Finset.sum_congr rfl fun k _ ↦ by congr 2; omega]
  exact sum_weightedBinom_mul_combShiftedWeightedFib_aux w (2 * n) n (by omega) le_rfl

/-- Recurrence-form binomial-shifted-Fibonacci identity. -/
theorem sum_weightedBinom_mul_shiftedWeightedFib_odd {R : Type*} [CommSemiring R]
    (w : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        weightedBinom w n (n - k) * shiftedWeightedFib w (2 * n - k) (k + 1) =
      weightedFib w (2 * n + 1) := by
  simp only [← combWeightedFib_eq_weightedFib, ← combShiftedWeightedFib_eq_shiftedWeightedFib]
  exact sum_weightedBinom_mul_combShiftedWeightedFib_odd w n

end WeightedBinomConvolution

/-! ### `DominoStrip` Weighted Bijection -/

section DominoStrip

/-- Weight of a partition `P` of `stripBoard n` via `Finpartition.dominoStripToBoardTiling`. -/
@[expose] noncomputable def dominoStripWeight {R : Type*} [CommSemiring R] (w : ℕ → R) {n : ℕ}
    (P : Finpartition (Combinatorics.Grid.stripBoard n)) : R :=
  tilingWeight w (Finpartition.dominoStripToBoardTiling n P)

/-- Definitional unfolding of `dominoStripWeight`. -/
theorem dominoStripWeight_def {R : Type*} [CommSemiring R] (w : ℕ → R) {n : ℕ}
    (P : Finpartition (Combinatorics.Grid.stripBoard n)) :
    dominoStripWeight w P = tilingWeight w (Finpartition.dominoStripToBoardTiling n P) := rfl

/-- Block-product formula for `dominoStripWeight`. -/
theorem dominoStripWeight_eq_prod_parts {R : Type*} [CommSemiring R] (w : ℕ → R) {n : ℕ}
    (P : Finpartition (Combinatorics.Grid.stripBoard n)) :
    dominoStripWeight w P =
      ∏ I ∈ (Finpartition.dominoStripToBoardTiling n P).parts, tileWeight w I :=
  by rw [dominoStripWeight_def, tilingWeight_def]

/-- Product formula for `dominoStripWeight w P` over horizontal dominoes in `P`. -/
theorem dominoStripWeight_eq_prod_horizDomino {R : Type*} [CommSemiring R] (w : ℕ → R) {n : ℕ}
    {P : Finpartition (Combinatorics.Grid.stripBoard n)} (hP : P.IsDominoTiling) :
    dominoStripWeight w P =
      ∏ c ∈ (Finset.Icc (1 : ℕ) n).filter
          (fun c : ℕ ↦ Combinatorics.Grid.horizDomino 1 (c : ℤ) ∈ P.parts), w c := by
  classical
  rw [dominoStripWeight_def, tilingWeight_eq_prod_dominoes]
  refine (Finset.prod_bij (fun c _ ↦ ({c, c + 1} : Finset ℕ))
    (fun c hc ↦ Finset.mem_filter.mpr
      ⟨(Finpartition.pair_succ_mem_parts_dominoStripToBoardTiling_iff hP (Or.inl rfl)).mpr
        (Finset.mem_filter.mp hc).2, Finset.card_pair (by omega)⟩)
    (fun c₁ _ c₂ _ hEq ↦ by
      have h1 : c₁ ∈ ({c₂, c₂ + 1} : Finset ℕ) := hEq ▸ Finset.mem_insert_self c₁ _
      have h2 : c₂ ∈ ({c₁, c₁ + 1} : Finset ℕ) := hEq.symm ▸ Finset.mem_insert_self c₂ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2; omega)
    (fun I hI ↦ by
      rcases Finset.mem_filter.mp hI with ⟨hIpart, hIcard⟩
      rcases (Finpartition.isBoardTiling_iff.mp
        (Finpartition.isBoardTiling_dominoStripToBoardTiling hP)) I hIpart with ⟨hcont, _⟩
      rcases Finpartition.isContiguousInterval_iff.mp hcont with ⟨a, b, ha, _, rfl⟩
      rw [Nat.card_Icc] at hIcard; obtain rfl : b = a + 1 := by omega
      have ha_le : a ≤ n := (Finset.mem_Icc.mp ((Finpartition.dominoStripToBoardTiling n P).subset
        hIpart (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))).2
      have hpair : Finset.Icc a (a + 1) = ({a, a + 1} : Finset ℕ) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hpair] at hIpart; refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha, ha_le⟩,
        (Finpartition.pair_succ_mem_parts_dominoStripToBoardTiling_iff hP (Or.inl rfl)).mp hIpart⟩,
        hpair.symm⟩)
    (fun c _ ↦ (tileWeight_pair_succ w c).symm)).symm

/-- Lifting a `{1, 2}`-board tiling via `Finpartition.boardTilingToDominoStrip` preserves weight. -/
theorem dominoStripWeight_boardTilingToDominoStrip {R : Type*} [CommSemiring R] (w : ℕ → R)
    {n : ℕ} {T : Finpartition (Finset.Icc 1 n)} (hT : T.IsBoardTiling ({1, 2} : Set ℕ)) :
    dominoStripWeight w (Finpartition.boardTilingToDominoStrip n T) = tilingWeight w T := by
  rw [dominoStripWeight_def, Finpartition.dominoStripToBoardTiling_boardTilingToDominoStrip hT]

/-- Under constant weight `1`, every partition of `stripBoard n` has weight `1`. -/
@[simp] theorem dominoStripWeight_const_one {R : Type*} [CommSemiring R] {n : ℕ}
    (P : Finpartition (Combinatorics.Grid.stripBoard n)) :
    dominoStripWeight (fun _ : ℕ ↦ (1 : R)) P = 1 :=
  by rw [dominoStripWeight_def, tilingWeight_const_one]

/-- Total weighted sum of all domino tilings of `stripBoard n` equals `weightedFib w (n + 1)`. -/
theorem sum_dominoTilings_stripBoard_eq_weightedFib {R : Type*} [CommSemiring R] (w : ℕ → R)
    (n : ℕ) :
    ∑ P ∈ Finpartition.dominoTilings (Combinatorics.Grid.stripBoard n), dominoStripWeight w P =
      weightedFib w (n + 1) := by
  rw [← combWeightedFib_eq_weightedFib, combWeightedFib_succ]
  refine Finset.sum_bij (fun P _ ↦ Finpartition.dominoStripToBoardTiling n P)
    (fun P hP ↦ Finpartition.dominoStripToBoardTiling_mem_boardTilings
      (Finpartition.mem_dominoTilings.mp hP))
    (fun P₁ hP₁ P₂ hP₂ hEq ↦ by
      rw [← Finpartition.boardTilingToDominoStrip_dominoStripToBoardTiling
          (Finpartition.mem_dominoTilings.mp hP₁),
        ← Finpartition.boardTilingToDominoStrip_dominoStripToBoardTiling
          (Finpartition.mem_dominoTilings.mp hP₂), hEq])
    (fun T hT ↦ ⟨Finpartition.boardTilingToDominoStrip n T,
      Finpartition.boardTilingToDominoStrip_mem_dominoTilings n T,
      Finpartition.dominoStripToBoardTiling_boardTilingToDominoStrip
        (Finpartition.mem_boardTilings.mp hT)⟩) (fun _ _ ↦ rfl)

end DominoStrip

end Papers.arxiv_2301_08016
