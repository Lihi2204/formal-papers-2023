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
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Papers.arxiv_2301_08016.Defs
public import Papers.arxiv_2301_08016.TilingCombinatorics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fault-Splitting Factorizations and Weighted Binomial Coefficients

Formalization of Sections 3.3--3.4 (`main.tex`, lines 421--483) of
Bhatnagar--Kumari--Schlosser, *A weighted extension of Fibonacci numbers* (`arXiv:2301.08016v1`),
proved under standard Lean axioms on `Finpartition.boardTilings`, `Finpartition.boardWords`,
`weightedBinom`, `weightedBinomInt`, and `QAnalogue.qBinom`.

## Main declarations

- `instDecidableHasFaultAt`, `not_hasFaultAt_boardTilingOfWord_iff`,
  `hasFaultAt_boardTilingOfWord_iff`, `sum_boardTilings_filter_hasFaultAt`,
  `sum_boardTilings_filter_not_hasFaultAt`: fault characterizations and sum factorizations.
- `card_parts_boardTilingOfWord`, `dominoCount_boardTilingOfWord`,
  `weightedBinom_eq_sum_boardWords`, `weightedBinom_zero_right`, `weightedBinom_eq_zero_of_lt`,
  `weightedBinomInt_of_lt`, `weightedBinom_succ_succ`, `weightedBinomInt_rec`,
  `weightedBinom_unique`: Proposition 1 (`\eqref{Newbino}`) recurrence and uniqueness for $g_k^n$.
- `weightedBinom_one_right`, `weightedBinom_self`, `weightedBinom_pow_q`, `weightedQBinom`,
  `weightedQBinom_def`, `weightedQBinom_zero_right`, `weightedQBinom_eq_zero_of_lt`,
  `weightedQBinom_self`, `weightedQBinom_succ_succ`, `weightedQBinom_pow_q`,
  `exists_weightedBinom_witness`: Remarks 1--3 (`\eqref{wbin}`), $q$-binomial reduction, and
  non-vacuity witness.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_08016

open Finset

/-! ### Private Board-Word and Composition Helpers -/

section Helpers

private def compositionOfUnivWord {n : ℕ} {u : List ℕ}
    (hu : u ∈ Finpartition.boardWords Set.univ n) : Composition n :=
  ⟨u, fun hl ↦ Nat.pos_of_ne_zero (by
    have h1 := ((Finpartition.mem_boardWords.mp hu).2 _ hl).1
    omega), (Finpartition.mem_boardWords.mp hu).1⟩

private lemma boardTilingOfWord_eq_compositionOfUnivWord {n : ℕ} {u : List ℕ}
    (hu : u ∈ Finpartition.boardWords Set.univ n) :
    Finpartition.boardTilingOfWord n u =
      Finpartition.boardTilingOfComposition (compositionOfUnivWord hu) :=
  Finpartition.boardTilingOfWord_blocks (compositionOfUnivWord hu)

private lemma boardWord_interval_inj {n : ℕ} {u : List ℕ}
    (hu : u ∈ Finpartition.boardWords Set.univ n) :
    Function.Injective fun i : Fin u.length ↦
      Finset.Icc ((u.take i).sum + 1) ((u.take i).sum + u[i]) := by
  let c := compositionOfUnivWord hu
  intro i j hEq
  dsimp only at hEq
  have h1 : ∀ k : Fin u.length, 1 ≤ u[k] := fun k ↦
    ((Finpartition.mem_boardWords.mp hu).2 u[k] (List.getElem_mem k.2)).1
  have hi := Finset.mem_Icc.mp (hEq ▸ Finset.mem_Icc.mpr ⟨le_rfl, by have := h1 i; omega⟩)
  have hj := Finset.mem_Icc.mp (hEq.symm ▸ Finset.mem_Icc.mpr ⟨le_rfl, by have := h1 j; omega⟩)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have hm1 : c.sizeUpTo i < c.sizeUpTo (i + 1) := c.sizeUpTo_strict_mono i.2
    have hm2 : c.sizeUpTo (i + 1) ≤ c.sizeUpTo j := c.monotone_sizeUpTo hlt
    change (u.take i).sum < _ at hm1; change _ ≤ (u.take j).sum at hm2; omega
  · have hm1 : c.sizeUpTo j < c.sizeUpTo (j + 1) := c.sizeUpTo_strict_mono j.2
    have hm2 : c.sizeUpTo (j + 1) ≤ c.sizeUpTo i := c.monotone_sizeUpTo hlt
    change (u.take j).sum < _ at hm1; change _ ≤ (u.take i).sum at hm2; omega

private lemma mem_parts_boardTilingOfComposition_iff_fin {n : ℕ} {u : List ℕ}
    (hu : u ∈ Finpartition.boardWords Set.univ n) {I : Finset ℕ} :
    I ∈ (Finpartition.boardTilingOfComposition (compositionOfUnivWord hu)).parts ↔
      ∃ i : Fin u.length, I = Finset.Icc ((u.take i).sum + 1) ((u.take i).sum + u[i]) := by
  let c := compositionOfUnivWord hu
  rw [Finpartition.mem_parts_boardTilingOfComposition]
  refine ⟨fun ⟨i, hI⟩ ↦ ⟨⟨i.1, i.2⟩, ?_⟩, fun ⟨i, hI⟩ ↦ ⟨⟨i.1, i.2⟩, ?_⟩⟩
  · rw [hI, c.sizeUpTo_succ' i]; rfl
  · rw [hI, c.sizeUpTo_succ' ⟨i.1, i.2⟩]; rfl

private lemma append_mem_boardWords {Λ : Set ℕ} {m n : ℕ} {u v : List ℕ}
    (hu : u ∈ Finpartition.boardWords Λ m) (hv : v ∈ Finpartition.boardWords Λ n) :
    u ++ v ∈ Finpartition.boardWords Λ (m + n) := by
  have hm := Finpartition.mem_boardWords.mp hu
  have hn := Finpartition.mem_boardWords.mp hv
  refine Finpartition.mem_boardWords.mpr ⟨by simp [hm.1, hn.1], fun l hl ↦ ?_⟩
  rcases List.mem_append.mp hl with ha | hb
  · exact hm.2 l ha
  · exact hn.2 l hb

private lemma append_cons_mem_boardWords {Λ : Set ℕ} {m n l : ℕ} (hl1 : 1 ≤ l) (hlΛ : l ∈ Λ)
    {u v : List ℕ} (hu : u ∈ Finpartition.boardWords Λ m)
    (hv : v ∈ Finpartition.boardWords Λ n) :
    u ++ l :: v ∈ Finpartition.boardWords Λ (m + l + n) := by
  have hm := Finpartition.mem_boardWords.mp hu
  have hn := Finpartition.mem_boardWords.mp hv
  refine Finpartition.mem_boardWords.mpr ⟨by simp [hm.1, hn.1]; omega, fun x hx ↦ ?_⟩
  simp only [List.mem_append, List.mem_cons] at hx
  rcases hx with ha | rfl | hb
  · exact hm.2 x ha
  · exact ⟨hl1, hlΛ⟩
  · exact hn.2 x hb

private lemma append_singleton_mem_boardWords_iff {Λ : Set ℕ} {n l : ℕ} {v : List ℕ} :
    v ++ [l] ∈ Finpartition.boardWords Λ n ↔
      1 ≤ l ∧ l ≤ n ∧ l ∈ Λ ∧ v ∈ Finpartition.boardWords Λ (n - l) := by
  have hr : v ++ [l] = (l :: v.reverse).reverse := by simp
  rw [hr, Finpartition.reverse_mem_boardWords_iff, Finpartition.cons_mem_boardWords_iff,
    Finpartition.reverse_mem_boardWords_iff]

private lemma disjoint_image_append_one_two (A B : Finset (List ℕ)) :
    Disjoint (A.image (· ++ [1])) (B.image (· ++ [2])) := by
  rw [Finset.disjoint_left]
  intro u h1 h2
  rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
  have hlast := congrArg List.getLast? hEq
  simp at hlast

private lemma length_le_of_append_eq {u₁ u₂ v₁ v₂ : List ℕ}
    (hu : ∀ l ∈ u₁, 1 ≤ l) (heq : u₁ ++ u₂ = v₁ ++ v₂) (hsum : u₁.sum ≤ v₁.sum) :
    u₁.length ≤ v₁.length := by
  by_contra hgt
  have hlt : v₁.length < u₁.length := Nat.lt_of_not_ge hgt
  have hpref : v₁ = u₁.take v₁.length := by
    have htk := congrArg (List.take v₁.length) heq
    rw [List.take_append_of_le_length hlt.le, List.take_left] at htk; exact htk.symm
  have hdrop_ne : u₁.drop v₁.length ≠ [] := fun hnil ↦ by
    have := List.length_drop (l := u₁) (i := v₁.length); rw [hnil, List.length_nil] at this; omega
  rcases List.exists_cons_of_ne_nil hdrop_ne with ⟨x, _, hdrop⟩
  have hx : 1 ≤ x := hu x (by rw [← List.take_append_drop v₁.length u₁, hdrop]; simp)
  have hs := List.sum_take_add_sum_drop u₁ v₁.length
  rw [← hpref, hdrop, List.sum_cons] at hs; omega

private lemma boardWords_append_inj {Λ : Set ℕ} {m : ℕ} {u₁ u₂ v₁ v₂ : List ℕ}
    (hu : u₁ ∈ Finpartition.boardWords Λ m) (hv : v₁ ∈ Finpartition.boardWords Λ m)
    (heq : u₁ ++ u₂ = v₁ ++ v₂) : u₁ = v₁ ∧ u₂ = v₂ :=
  have hsum : u₁.sum = v₁.sum :=
    (Finpartition.mem_boardWords.mp hu).1.trans (Finpartition.mem_boardWords.mp hv).1.symm
  List.append_inj heq (le_antisymm
    (length_le_of_append_eq (fun l hl ↦ ((Finpartition.mem_boardWords.mp hu).2 l hl).1)
      heq hsum.le)
    (length_le_of_append_eq (fun l hl ↦ ((Finpartition.mem_boardWords.mp hv).2 l hl).1)
      heq.symm hsum.symm.le))

end Helpers

/-! ### Fault-Splitting Characterizations and Sum Factorizations -/

section FaultSplitting

/-- Decidability of `HasFaultAt T m`. -/
instance instDecidableHasFaultAt {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) (m : ℕ) :
    Decidable (HasFaultAt T m) :=
  decidable_of_iff (({m, m + 1} : Finset ℕ) ∉ T.parts) hasFaultAt_iff.symm

/-- Exact characterization of tilings with no fault at `m` when `1 ≤ m` and `1 ≤ n`: the domino
`{m, m + 1}` splits the word as `u₁ ++ 2 :: u₂` with `u₁` on `[m - 1]` and `u₂` on `[n - 1]`. -/
theorem not_hasFaultAt_boardTilingOfWord_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {u : List ℕ} (hu : u ∈ Finpartition.boardWords ({1, 2} : Set ℕ) (m + n)) :
    ¬ HasFaultAt (Finpartition.boardTilingOfWord (m + n) u) m ↔
      ∃ u₁ ∈ Finpartition.boardWords ({1, 2} : Set ℕ) (m - 1),
        ∃ u₂ ∈ Finpartition.boardWords ({1, 2} : Set ℕ) (n - 1),
          u = u₁ ++ 2 :: u₂ := by
  rw [hasFaultAt_iff, not_not]
  have hIcc : ({m, m + 1} : Finset ℕ) = Finset.Icc m (m + 1) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]; omega
  refine ⟨fun hmem ↦ ?_, fun ⟨u₁, hu₁, u₂, _, heq⟩ ↦ ?_⟩
  · rcases (Finpartition.mem_parts_boardTilingOfWord_iff
      (Finpartition.boardWords_mono (Set.subset_univ _) _ hu)).mp hmem with ⟨a, l, b, rfl, hI⟩
    have hl1 : 1 ≤ l := ((Finpartition.mem_boardWords.mp hu).2 l (by simp)).1
    have hcard := congrArg Finset.card hI
    rw [Finset.card_pair (by omega), Nat.card_Icc] at hcard
    have hl2 : l = 2 := by omega
    subst hl2
    have hm_mem := Finset.mem_Icc.mp (hI ▸ Finset.mem_insert_self m {m + 1})
    have ha_mem : a.sum + 1 ∈ ({m, m + 1} : Finset ℕ) :=
      hI.symm ▸ Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
    have hu_parts := Finpartition.mem_boardWords.mp hu
    have hs := hu_parts.1
    simp only [List.sum_append, List.sum_cons] at hs
    refine ⟨a, Finpartition.mem_boardWords.mpr ⟨by omega, fun x hx ↦ hu_parts.2 x (by simp [hx])⟩,
      b, Finpartition.mem_boardWords.mpr ⟨by omega, fun x hx ↦ hu_parts.2 x (by simp [hx])⟩, rfl⟩
  · subst heq
    refine (Finpartition.mem_parts_boardTilingOfWord_iff
      (Finpartition.boardWords_mono (Set.subset_univ _) _ hu)).mpr ⟨u₁, 2, u₂, rfl, ?_⟩
    rw [hIcc, (Finpartition.mem_boardWords.mp hu₁).1, Nat.sub_add_cancel hm,
      show m - 1 + 2 = m + 1 by omega]

private lemma hasFaultAt_of_zero {m n : ℕ} (h : m = 0 ∨ n = 0)
    (T : Finpartition (Finset.Icc 1 (m + n))) : HasFaultAt T m := by
  rw [hasFaultAt_iff]
  intro hmem
  have h1 := Finset.mem_Icc.mp (Finpartition.subset _ hmem (Finset.mem_insert_self m {m + 1}))
  have h2 := Finset.mem_Icc.mp
    (Finpartition.subset _ hmem (Finset.mem_insert_of_mem (Finset.mem_singleton_self (m + 1))))
  omega

/-- Exact characterization of tilings of `[m + n]` with a fault at `m`: `u` splits as `u₁ ++ u₂`
with `u₁ ∈ boardWords {1, 2} m` and `u₂ ∈ boardWords {1, 2} n`. -/
theorem hasFaultAt_boardTilingOfWord_iff {m n : ℕ} {u : List ℕ}
    (hu : u ∈ Finpartition.boardWords ({1, 2} : Set ℕ) (m + n)) :
    HasFaultAt (Finpartition.boardTilingOfWord (m + n) u) m ↔
      ∃ u₁ ∈ Finpartition.boardWords ({1, 2} : Set ℕ) m,
        ∃ u₂ ∈ Finpartition.boardWords ({1, 2} : Set ℕ) n,
          u = u₁ ++ u₂ := by
  by_cases hzero : m = 0 ∨ n = 0
  · refine ⟨fun _ ↦ ?_, fun _ ↦ hasFaultAt_of_zero hzero _⟩
    rcases hzero with rfl | rfl
    · exact ⟨[], by simp, u, by simpa using hu, rfl⟩
    · exact ⟨u, by simpa using hu, [], by simp, (List.append_nil u).symm⟩
  · push Not at hzero
    have hm : 1 ≤ m := Nat.pos_of_ne_zero hzero.1
    have hn : 1 ≤ n := Nat.pos_of_ne_zero hzero.2
    set T := Finpartition.boardTilingOfWord (m + n) u
    refine ⟨fun hfault ↦ ?_, fun ⟨u₁, hu₁, u₂, _, heq⟩ ↦ ?_⟩
    · have hmmem : m ∈ Finset.Icc 1 (m + n) := Finset.mem_Icc.mpr ⟨hm, by omega⟩
      have hpart := T.part_mem.mpr hmmem
      rcases (Finpartition.mem_parts_boardTilingOfWord_iff
        (Finpartition.boardWords_mono (Set.subset_univ _) _ hu)).mp hpart with
          ⟨a₀, l, b₀, rfl, hI⟩
      have hup := Finpartition.mem_boardWords.mp hu
      have hmI := Finset.mem_Icc.mp (hI ▸ T.mem_part_self.mpr hmmem)
      have hsum_eq : a₀.sum + l = m := by
        rcases (hup.2 l (by simp)).2 with rfl | rfl
        · omega
        · rcases (by omega : m = a₀.sum + 1 ∨ m = a₀.sum + 2) with hm1 | hm2
          · exfalso
            apply hasFaultAt_iff.mp hfault
            have hpair : ({m, m + 1} : Finset ℕ) = Finset.Icc (a₀.sum + 1) (a₀.sum + 2) := by
              ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]; omega
            rwa [hpair, ← hI]
          · omega
      have hs := hup.1
      simp only [List.sum_append, List.sum_cons] at hs
      refine ⟨a₀ ++ [l], Finpartition.mem_boardWords.mpr ⟨by simp [hsum_eq], fun y hy ↦ ?_⟩,
        b₀, Finpartition.mem_boardWords.mpr ⟨by omega, fun x hx ↦ hup.2 x (by simp [hx])⟩, by simp⟩
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact hup.2 y (by simp [hy])
      · exact hup.2 _ (by simp)
    · intro hnot
      rcases (not_hasFaultAt_boardTilingOfWord_iff hm hn hu).mp
        (by simpa [hasFaultAt_iff] using hnot) with ⟨a, ha, b, _, heq2⟩
      have hEq : u₁ ++ u₂ = a ++ 2 :: b := heq.symm.trans heq2
      have hsum1 : u₁.sum = m := (Finpartition.mem_boardWords.mp hu₁).1
      have hsum_a : a.sum = m - 1 := (Finpartition.mem_boardWords.mp ha).1
      by_cases hlen : u₁.length ≤ a.length
      · have htk := congrArg (List.take u₁.length) hEq
        rw [List.take_left, List.take_append_of_le_length hlen] at htk
        have hs := List.sum_take_add_sum_drop a u₁.length; rw [← htk] at hs; omega
      · have htk := congrArg (List.take (a.length + 1)) (by simpa [List.append_assoc] using hEq :
          u₁ ++ u₂ = (a ++ [2]) ++ b)
        have halen : (a ++ [2]).length = a.length + 1 := by simp
        rw [List.take_append_of_le_length (by omega), ← halen, List.take_left, halen] at htk
        have hs := List.sum_take_add_sum_drop u₁ (a.length + 1); rw [htk] at hs; simp at hs; omega

/-- Sum of `tilingWeight w T` over `{1, 2}`-board tilings of `[m + n]` with a fault at `m`. -/
theorem sum_boardTilings_filter_hasFaultAt {R : Type*} [CommSemiring R] (w : ℕ → R) (m n : ℕ) :
    ∑ T ∈ (Finpartition.boardTilings ({1, 2} : Set ℕ) (m + n)).filter (fun T ↦ HasFaultAt T m),
        tilingWeight w T =
      combWeightedFib w (m + 1) * combShiftedWeightedFib w m (n + 1) := by
  rw [combWeightedFib_succ_eq_sum_boardWords, combShiftedWeightedFib_eq_sum_boardWords,
    Finset.sum_mul_sum, ← Finset.sum_product']
  refine (Finset.sum_bij (fun (p : List ℕ × List ℕ) _ ↦
    Finpartition.boardTilingOfWord (m + n) (p.1 ++ p.2))
    (fun p hp ↦ by
      simp only [Finset.mem_product] at hp
      have h12 := append_mem_boardWords hp.1 hp.2
      exact Finset.mem_filter.mpr ⟨Finpartition.boardTilingOfWord_mem_boardTilings h12,
        (hasFaultAt_boardTilingOfWord_iff h12).mpr ⟨p.1, hp.1, p.2, hp.2, rfl⟩⟩)
    (fun p hp q hq hEq ↦ by
      simp only [Finset.mem_product] at hp hq
      have hw := congrArg Finpartition.wordOfBoardTiling hEq
      rw [Finpartition.wordOfBoardTiling_boardTilingOfWord (append_mem_boardWords hp.1 hp.2),
        Finpartition.wordOfBoardTiling_boardTilingOfWord (append_mem_boardWords hq.1 hq.2)] at hw
      obtain ⟨h1, h2⟩ := boardWords_append_inj hp.1 hq.1 hw
      exact Prod.ext h1 h2)
    (fun T hT ↦ by
      have hbt := Finpartition.mem_boardTilings.mp (Finset.mem_filter.mp hT).1
      have hTeq := Finpartition.boardTilingOfWord_wordOfBoardTiling hbt
      have hu := Finpartition.wordOfBoardTiling_mem_boardWords hbt
      rcases (hasFaultAt_boardTilingOfWord_iff hu).mp
        (by rw [hTeq]; exact (Finset.mem_filter.mp hT).2) with ⟨u₁, hu₁, u₂, hu₂, hsplit⟩
      exact ⟨(u₁, u₂), Finset.mem_product.mpr ⟨hu₁, hu₂⟩, by rw [← hsplit, hTeq]⟩)
    (fun p hp ↦ by
      simp only [Finset.mem_product] at hp
      rw [tilingWeight_boardTilingOfWord w (append_mem_boardWords hp.1 hp.2), wordWeight_append,
        (Finpartition.mem_boardWords.mp hp.1).1, zero_add])).symm

/-- Sum of `tilingWeight w T` over `{1, 2}`-board tilings of `[m + n]` without a fault at `m`
(i.e. containing the domino `{m, m + 1}`). -/
theorem sum_boardTilings_filter_not_hasFaultAt {R : Type*} [CommSemiring R] (w : ℕ → R)
    (m n : ℕ) :
    ∑ T ∈ (Finpartition.boardTilings ({1, 2} : Set ℕ) (m + n)).filter
        (fun T ↦ ¬ HasFaultAt T m), tilingWeight w T =
      w m * (combWeightedFib w m * combShiftedWeightedFib w (m + 1) n) := by
  by_cases hzero : m = 0 ∨ n = 0
  · rw [Finset.filter_eq_empty_iff.mpr fun T _ ↦ not_not.mpr (hasFaultAt_of_zero hzero T),
      Finset.sum_empty]
    rcases hzero with rfl | rfl <;> simp
  · push Not at hzero
    have hm : 1 ≤ m := Nat.pos_of_ne_zero hzero.1
    have hn : 1 ≤ n := Nat.pos_of_ne_zero hzero.2
    have hmn_eq : (m - 1) + 2 + (n - 1) = m + n := by omega
    have mk_word {a b : List ℕ} (ha : a ∈ Finpartition.boardWords ({1, 2} : Set ℕ) (m - 1))
        (hb : b ∈ Finpartition.boardWords ({1, 2} : Set ℕ) (n - 1)) :
        a ++ 2 :: b ∈ Finpartition.boardWords ({1, 2} : Set ℕ) (m + n) :=
      hmn_eq ▸ append_cons_mem_boardWords (by omega) (by simp) ha hb
    conv_rhs =>
      rw [← Nat.sub_add_cancel hm, ← Nat.sub_add_cancel hn, combWeightedFib_succ_eq_sum_boardWords,
        combShiftedWeightedFib_eq_sum_boardWords, Finset.sum_mul_sum, ← Finset.sum_product',
        Finset.mul_sum]
    refine (Finset.sum_bij (fun (p : List ℕ × List ℕ) _ ↦
      Finpartition.boardTilingOfWord (m + n) (p.1 ++ 2 :: p.2))
      (fun p hp ↦ by
        simp only [Finset.mem_product] at hp
        have h12 := mk_word hp.1 hp.2
        exact Finset.mem_filter.mpr ⟨Finpartition.boardTilingOfWord_mem_boardTilings h12,
          (not_hasFaultAt_boardTilingOfWord_iff hm hn h12).mpr ⟨p.1, hp.1, p.2, hp.2, rfl⟩⟩)
      (fun p hp q hq hEq ↦ by
        simp only [Finset.mem_product] at hp hq
        have hw := congrArg Finpartition.wordOfBoardTiling hEq
        rw [Finpartition.wordOfBoardTiling_boardTilingOfWord (mk_word hp.1 hp.2),
          Finpartition.wordOfBoardTiling_boardTilingOfWord (mk_word hq.1 hq.2)] at hw
        obtain ⟨h1, h2⟩ := boardWords_append_inj hp.1 hq.1 hw
        exact Prod.ext h1 (List.cons.inj h2).2)
      (fun T hT ↦ by
        have hbt := Finpartition.mem_boardTilings.mp (Finset.mem_filter.mp hT).1
        have hTeq := Finpartition.boardTilingOfWord_wordOfBoardTiling hbt
        rcases (not_hasFaultAt_boardTilingOfWord_iff hm hn
          (Finpartition.wordOfBoardTiling_mem_boardWords hbt)).mp
          (by rw [hTeq]; exact (Finset.mem_filter.mp hT).2) with ⟨u₁, hu₁, u₂, hu₂, hsplit⟩
        exact ⟨(u₁, u₂), Finset.mem_product.mpr ⟨hu₁, hu₂⟩, by rw [← hsplit, hTeq]⟩)
      (fun p hp ↦ by
        simp only [Finset.mem_product] at hp
        rw [tilingWeight_boardTilingOfWord w (mk_word hp.1 hp.2), wordWeight_append,
          wordWeight_cons_two, zero_add, (Finpartition.mem_boardWords.mp hp.1).1,
          show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega]
        ring)).symm

end FaultSplitting

/-! ### Weighted Binomial Coefficients and $q$-Binomial Specialization -/

section WeightedBinomial

private lemma card_filter_fin_eq_count {α : Type*} [DecidableEq α] (u : List α) (a : α) :
    #(Finset.univ.filter fun i : Fin u.length ↦ u[i] = a) = u.count a := by
  induction u with
  | nil => simp
  | cons l t ih =>
    rw [Finset.card_filter,
      show (∑ i : Fin (l :: t).length, if (l :: t)[i] = a then 1 else 0) =
        ∑ i : Fin (t.length + 1), if (l :: t)[i] = a then 1 else 0 from rfl,
      Fin.sum_univ_succ, List.count_cons,
      show (fun i : Fin t.length ↦ if (l :: t)[i.succ] = a then (1 : ℕ) else 0) =
        fun i : Fin t.length ↦ if t[i] = a then 1 else 0 from rfl,
      ← Finset.card_filter, ih]
    by_cases h : l = a <;> simp [h]
    omega

private lemma card_filter_boardTilingOfWord {n : ℕ} {u : List ℕ}
    (hu : u ∈ Finpartition.boardWords Set.univ n) (p : Finset ℕ → Prop) [DecidablePred p]
    (q : ℕ → Prop) [DecidablePred q]
    (hpq : ∀ i : Fin u.length,
      p (Finset.Icc ((u.take i).sum + 1) ((u.take i).sum + u[i])) ↔ q u[i]) :
    #((Finpartition.boardTilingOfWord n u).parts.filter p) =
      #(Finset.univ.filter fun i : Fin u.length ↦ q u[i]) := by
  rw [boardTilingOfWord_eq_compositionOfUnivWord hu]
  refine (Finset.card_bij
    (fun (i : Fin u.length) _ ↦ Finset.Icc ((u.take i).sum + 1) ((u.take i).sum + u[i]))
    (fun i hi ↦ Finset.mem_filter.mpr
      ⟨(mem_parts_boardTilingOfComposition_iff_fin hu).mpr ⟨i, rfl⟩,
        (hpq i).mpr (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ hEq ↦ boardWord_interval_inj hu hEq)
    (fun I hI ↦ by
      rcases Finset.mem_filter.mp hI with ⟨hIpart, hIp⟩
      rcases (mem_parts_boardTilingOfComposition_iff_fin hu).mp hIpart with ⟨i, rfl⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpq i).mp hIp⟩, rfl⟩)).symm

/-- The number of tiles of `Finpartition.boardTilingOfWord n u` equals `u.length` for every
`u ∈ Finpartition.boardWords Set.univ n`. -/
theorem card_parts_boardTilingOfWord {n : ℕ} {u : List ℕ}
    (hu : u ∈ Finpartition.boardWords Set.univ n) :
    #(Finpartition.boardTilingOfWord n u).parts = u.length := by
  simpa using card_filter_boardTilingOfWord hu (fun _ ↦ True) (fun _ ↦ True) fun _ ↦ Iff.rfl

/-- The number of dominoes in `Finpartition.boardTilingOfWord n u` equals `u.count 2` for every
`u ∈ Finpartition.boardWords Set.univ n`. -/
theorem dominoCount_boardTilingOfWord {n : ℕ} {u : List ℕ}
    (hu : u ∈ Finpartition.boardWords Set.univ n) :
    dominoCount (Finpartition.boardTilingOfWord n u) = u.count 2 := by
  rw [dominoCount_def, ← card_filter_fin_eq_count u 2]
  exact card_filter_boardTilingOfWord hu (fun I ↦ #I = 2) (fun l ↦ l = 2) fun i ↦ by
    have hl1 : 1 ≤ u[i] := ((Finpartition.mem_boardWords.mp hu).2 _ (List.getElem_mem i.2)).1
    rw [Nat.card_Icc]; omega

/-- Word-level sum expression for `weightedBinom w n k`. -/
theorem weightedBinom_eq_sum_boardWords {R : Type*} [CommSemiring R] (w : ℕ → R) (n k : ℕ) :
    weightedBinom w n k =
      ∑ u ∈ (Finpartition.boardWords ({1, 2} : Set ℕ) (n + k)).filter
        (fun u ↦ u.length = n ∧ u.count 2 = k), wordWeight w 0 u := by
  rw [weightedBinom_def]
  refine Finset.sum_bij (fun T _ ↦ Finpartition.wordOfBoardTiling T) ?_ ?_ ?_ ?_
  · intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTmem, hparts, hdom⟩
    have hbt := Finpartition.mem_boardTilings.mp hTmem
    have hw := Finpartition.wordOfBoardTiling_mem_boardWords hbt
    have hwu := Finpartition.boardWords_mono (Set.subset_univ _) _ hw
    have hTeq := Finpartition.boardTilingOfWord_wordOfBoardTiling hbt
    exact Finset.mem_filter.mpr ⟨hw,
      by rw [← card_parts_boardTilingOfWord hwu, hTeq, hparts],
      by rw [← dominoCount_boardTilingOfWord hwu, hTeq, hdom]⟩
  · intro T₁ hT₁ T₂ hT₂ hEq
    have hbt₁ := Finpartition.mem_boardTilings.mp (Finset.mem_filter.mp hT₁).1
    have hbt₂ := Finpartition.mem_boardTilings.mp (Finset.mem_filter.mp hT₂).1
    rw [← Finpartition.boardTilingOfWord_wordOfBoardTiling hbt₁,
      ← Finpartition.boardTilingOfWord_wordOfBoardTiling hbt₂, hEq]
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨humem, hlen, hcnt⟩
    have humem_u := Finpartition.boardWords_mono (Set.subset_univ _) _ humem
    exact ⟨Finpartition.boardTilingOfWord (n + k) u, Finset.mem_filter.mpr
      ⟨Finpartition.boardTilingOfWord_mem_boardTilings humem,
        by rw [card_parts_boardTilingOfWord humem_u, hlen],
        by rw [dominoCount_boardTilingOfWord humem_u, hcnt]⟩,
      Finpartition.wordOfBoardTiling_boardTilingOfWord humem⟩
  · intro T hT
    have hbt := Finpartition.mem_boardTilings.mp (Finset.mem_filter.mp hT).1
    conv_lhs => rw [← Finpartition.boardTilingOfWord_wordOfBoardTiling hbt]
    exact tilingWeight_boardTilingOfWord w (Finpartition.wordOfBoardTiling_mem_boardWords hbt)

/-- Initial condition $g_0^n = 1$ for all $n \ge 0$. -/
@[simp]
theorem weightedBinom_zero_right {R : Type*} [CommSemiring R] (w : ℕ → R) (n : ℕ) :
    weightedBinom w n 0 = 1 := by
  rw [weightedBinom_eq_sum_boardWords]
  have huniv :
      (Finpartition.boardWords ({1, 2} : Set ℕ) (n + 0)).filter
        (fun u ↦ u.length = n ∧ u.count 2 = 0) = {List.replicate n 1} := by
    ext u
    simp only [Finset.mem_filter, Finpartition.mem_boardWords, Finset.mem_singleton]
    refine ⟨fun ⟨⟨_, hmem⟩, hlen, hcnt⟩ ↦ ?_, fun h ↦ ?_⟩
    · refine List.eq_replicate_iff.mpr ⟨hlen, fun x hx ↦ ?_⟩
      have hne2 : x ≠ 2 := fun h2 ↦ by have := List.count_pos_iff.mpr (h2 ▸ hx); omega
      rcases (hmem x hx).2 with rfl | rfl <;> simp_all
    · subst h
      exact ⟨⟨by simp, fun l hl ↦ by rw [(List.mem_replicate.mp hl).2]; simp⟩, by simp,
        by simp [List.count_replicate]⟩
  rw [huniv, Finset.sum_singleton, wordWeight_replicate_one]

/-- Vanishing condition $g_k^n = 0$ for $k > n$. -/
theorem weightedBinom_eq_zero_of_lt {R : Type*} [CommSemiring R] (w : ℕ → R) {n k : ℕ}
    (hk : n < k) :
    weightedBinom w n k = 0 := by
  rw [weightedBinom_def, Finset.filter_eq_empty_iff.mpr fun T _ h ↦ by
    have := Finset.card_filter_le T.parts (fun I ↦ #I = 2)
    rw [← dominoCount_def] at this; omega, Finset.sum_empty]

/-- Vanishing condition $g_k^n = 0$ on integer indices for $k > n$. -/
theorem weightedBinomInt_of_lt {R : Type*} [CommSemiring R] (w : ℕ → R) {n : ℕ} {k : ℤ}
    (hk : (n : ℤ) < k) :
    weightedBinomInt w n k = 0 := by
  rw [weightedBinomInt_def]
  split_ifs
  · exact weightedBinom_eq_zero_of_lt w (by omega)
  · omega

/-- Recurrence relation for `weightedBinom`:
$g_k^n = w_{n + k - 1} g_{k - 1}^{n - 1} + g_k^{n - 1}$ for `1 ≤ n` and `1 ≤ k`. -/
theorem weightedBinom_succ_succ {R : Type*} [CommSemiring R] (w : ℕ → R) {n k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) :
    weightedBinom w n k =
      w (n + k - 1) * weightedBinom w (n - 1) (k - 1) + weightedBinom w (n - 1) k := by
  rw [weightedBinom_eq_sum_boardWords, weightedBinom_eq_sum_boardWords,
    weightedBinom_eq_sum_boardWords]
  set S₁ := ((Finpartition.boardWords ({1, 2} : Set ℕ) (n - 1 + k)).filter
    (fun v ↦ v.length = n - 1 ∧ v.count 2 = k)).image (· ++ [1])
  set S₂ := ((Finpartition.boardWords ({1, 2} : Set ℕ) (n - 1 + (k - 1))).filter
    (fun v ↦ v.length = n - 1 ∧ v.count 2 = k - 1)).image (· ++ [2])
  have hS :
      (Finpartition.boardWords ({1, 2} : Set ℕ) (n + k)).filter
          (fun u ↦ u.length = n ∧ u.count 2 = k) =
        S₁ ∪ S₂ := by
    ext u
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨hu, hlen, hcnt⟩ ↦ ?_, fun hu ↦ ?_⟩
    · have hne : u ≠ [] := fun h ↦ by simp [h] at hlen; omega
      rcases List.eq_nil_or_concat u with hnil | ⟨v, l, rfl⟩
      · exact (hne hnil).elim
      · rw [List.concat_eq_append] at hu hlen hcnt ⊢
        rcases append_singleton_mem_boardWords_iff.mp hu with ⟨_, _, hlΛ, hv⟩
        rcases hlΛ with rfl | rfl
        · exact Or.inl ⟨v, ⟨by rwa [show n - 1 + k = n + k - 1 by omega],
            by simp at hlen; omega, by simpa [List.count_append] using hcnt⟩, rfl⟩
        · exact Or.inr ⟨v, ⟨by rwa [show n - 1 + (k - 1) = n + k - 2 by omega],
            by simp at hlen; omega, by simp [List.count_append] at hcnt; omega⟩, rfl⟩
    · rcases hu with ⟨v, ⟨hv, hvlen, hvcnt⟩, rfl⟩ | ⟨v, ⟨hv, hvlen, hvcnt⟩, rfl⟩
      · exact ⟨append_singleton_mem_boardWords_iff.mpr ⟨le_rfl, by omega, Or.inl rfl,
          by rwa [show n + k - 1 = n - 1 + k by omega]⟩,
          by simp [hvlen]; omega, by simp [List.count_append, hvcnt]⟩
      · exact ⟨append_singleton_mem_boardWords_iff.mpr ⟨by omega, by omega, Or.inr rfl,
          by rwa [show n + k - 2 = n - 1 + (k - 1) by omega]⟩,
          by simp [hvlen]; omega, by simp [List.count_append, hvcnt]; omega⟩
  rw [hS, Finset.sum_union (disjoint_image_append_one_two _ _),
    Finset.sum_image (fun _ _ _ _ h ↦ List.append_cancel_right h),
    Finset.sum_image (fun _ _ _ _ h ↦ List.append_cancel_right h), Finset.mul_sum, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvsum := (Finpartition.mem_boardWords.mp (Finset.mem_filter.mp hv).1).1
    rw [wordWeight_append, zero_add, hvsum, wordWeight_cons_two, wordWeight_nil, mul_one,
      show n - 1 + (k - 1) + 1 = n + k - 1 by omega, mul_comm]
  · exact Finset.sum_congr rfl fun v _ ↦ by simp [wordWeight_append]

/-- Integer-indexed recurrence relation for `weightedBinomInt`, valid for all `1 ≤ n` and
`k : ℤ`. -/
theorem weightedBinomInt_rec {R : Type*} [CommSemiring R] (w : ℕ → R) {n : ℕ} (hn : 1 ≤ n)
    (k : ℤ) :
    weightedBinomInt w n k =
      w (n + k.toNat - 1) * weightedBinomInt w (n - 1) (k - 1) + weightedBinomInt w (n - 1) k := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [weightedBinomInt_of_neg w n hk, weightedBinomInt_of_neg w (n - 1) (by omega),
      weightedBinomInt_of_neg w (n - 1) hk, mul_zero, add_zero]
  · simp [weightedBinomInt_def]
  · have hkeq : k = ((k.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    have hksub : k - 1 = ((k.toNat - 1 : ℕ) : ℤ) := by omega
    conv_lhs => rw [hkeq]
    conv_rhs => rw [hksub, hkeq]
    simp only [weightedBinomInt_natCast]
    exact weightedBinom_succ_succ w hn (by omega)

/-- Uniqueness of `weightedBinom w` from its initial conditions and recurrence. -/
theorem weightedBinom_unique {R : Type*} [CommSemiring R] (w : ℕ → R) (G : ℕ → ℕ → R)
    (h0 : ∀ n, G n 0 = 1) (hlt : ∀ n k, n < k → G n k = 0)
    (hrec : ∀ n k, 1 ≤ n → 1 ≤ k → G n k = w (n + k - 1) * G (n - 1) (k - 1) + G (n - 1) k) :
    ∀ n k, G n k = weightedBinom w n k := by
  intro n
  induction n with
  | zero =>
    rintro (_ | k)
    · simp [h0]
    · rw [hlt 0 (k + 1) (Nat.succ_pos k), weightedBinom_eq_zero_of_lt w (Nat.succ_pos k)]
  | succ n ih =>
    rintro (_ | k)
    · simp [h0]
    · rw [hrec (n + 1) (k + 1) (Nat.succ_pos n) (Nat.succ_pos k),
        weightedBinom_succ_succ w (Nat.succ_pos n) (Nat.succ_pos k), Nat.succ_sub_one,
        Nat.succ_sub_one, ih k, ih (k + 1)]

/-- Evaluation $g_1^n = \sum_{i = 1}^n w_i$ for all $n \ge 1$. -/
theorem weightedBinom_one_right {R : Type*} [CommSemiring R] (w : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    weightedBinom w n 1 = ∑ i ∈ Finset.Icc 1 n, w i := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [weightedBinom_succ_succ w le_rfl le_rfl, weightedBinom_zero_right,
      weightedBinom_eq_zero_of_lt w Nat.zero_lt_one]; simp
  | succ k hk ih =>
    rw [weightedBinom_succ_succ w (by omega : 1 ≤ k + 1) le_rfl]
    simp only [Nat.add_sub_cancel, Nat.sub_self, weightedBinom_zero_right, mul_one]
    rw [ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), add_comm]

/-- Diagonal evaluation $g_n^n = \prod_{j = 0}^{n - 1} w_{2j + 1}$. -/
theorem weightedBinom_self {R : Type*} [CommSemiring R] (w : ℕ → R) (n : ℕ) :
    weightedBinom w n n = ∏ j ∈ Finset.range n, w (2 * j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [weightedBinom_succ_succ w (Nat.succ_pos n) (Nat.succ_pos n), Nat.succ_sub_one,
      weightedBinom_eq_zero_of_lt w (Nat.lt_succ_self n), add_zero, ih, Finset.prod_range_succ,
      show n + 1 + (n + 1) - 1 = 2 * n + 1 by omega, mul_comm]

/-- In the $q$-case $w_m = q^m$, $g_k^n = q^{k^2} \binom{n}{k}_q$. -/
theorem weightedBinom_pow_q {R : Type*} [CommSemiring R] (q : R) (n k : ℕ) :
    weightedBinom (fun m ↦ q ^ m) n k = q ^ (k ^ 2) * QAnalogue.qBinom q n k := by
  symm
  refine weightedBinom_unique (fun m ↦ q ^ m) (fun n k ↦ q ^ (k ^ 2) * QAnalogue.qBinom q n k)
    (fun m ↦ by simp) (fun m r hmr ↦ by rw [QAnalogue.qBinom_eq_zero_of_lt q hmr, mul_zero])
    ?_ n k
  intro m r hm hr
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  simp only [Nat.succ_sub_one]
  by_cases hrm : r' ≤ m'
  · rw [QAnalogue.qBinom_succ_succ', mul_add, add_comm]
    congr 1
    have hsq : (r' + 1) ^ 2 = r' ^ 2 + (2 * r' + 1) := by ring
    rw [← mul_assoc, ← pow_add,
      show (r' + 1) ^ 2 + (m' - r') = (m' + 1 + (r' + 1) - 1) + r' ^ 2 by omega,
      pow_add, mul_assoc]
  · simp [QAnalogue.qBinom_eq_zero_of_lt q (by omega : m' < r'),
      QAnalogue.qBinom_eq_zero_of_lt q (by omega : m' < r' + 1),
      QAnalogue.qBinom_eq_zero_of_lt q (by omega : m' + 1 < r' + 1)]

/-- Normalized weighted $q$-binomial coefficient
$\begin{bmatrix} n \\ k \end{bmatrix}_w := g_k^n / (w_1 w_3 \cdots w_{2k - 1})$ over a field. -/
noncomputable def weightedQBinom {F : Type*} [Field F] (w : ℕ → F) (n k : ℕ) : F :=
  weightedBinom w n k / ∏ j ∈ Finset.range k, w (2 * j + 1)

/-- Definitional unfolding of `weightedQBinom`. -/
theorem weightedQBinom_def {F : Type*} [Field F] (w : ℕ → F) (n k : ℕ) :
    weightedQBinom w n k = weightedBinom w n k / ∏ j ∈ Finset.range k, w (2 * j + 1) := by rfl

/-- Boundary value $\begin{bmatrix} n \\ 0 \end{bmatrix}_w = 1$. -/
@[simp]
theorem weightedQBinom_zero_right {F : Type*} [Field F] (w : ℕ → F) (n : ℕ) :
    weightedQBinom w n 0 = 1 := by
  simp [weightedQBinom_def]

/-- Vanishing condition $\begin{bmatrix} n \\ k \end{bmatrix}_w = 0$ for $n < k$. -/
theorem weightedQBinom_eq_zero_of_lt {F : Type*} [Field F] (w : ℕ → F) {n k : ℕ} (hk : n < k) :
    weightedQBinom w n k = 0 := by
  rw [weightedQBinom_def, weightedBinom_eq_zero_of_lt w hk, zero_div]

/-- Diagonal value $\begin{bmatrix} n \\ n \end{bmatrix}_w = 1$ when odd-index weights are
nonzero. -/
theorem weightedQBinom_self {F : Type*} [Field F] (w : ℕ → F) {n : ℕ}
    (hw : ∀ j < n, w (2 * j + 1) ≠ 0) :
    weightedQBinom w n n = 1 := by
  rw [weightedQBinom_def, weightedBinom_self]
  exact div_self (Finset.prod_ne_zero_iff.mpr fun j hj ↦ hw j (Finset.mem_range.mp hj))

/-- Three-term recurrence for `weightedQBinom` when odd-index weights below `k` are nonzero. -/
theorem weightedQBinom_succ_succ {F : Type*} [Field F] (w : ℕ → F) {n k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hw : ∀ j < k, w (2 * j + 1) ≠ 0) :
    weightedQBinom w n k =
      (w (n + k - 1) / w (2 * k - 1)) * weightedQBinom w (n - 1) (k - 1) +
        weightedQBinom w (n - 1) k := by
  have hprod : ∏ j ∈ Finset.range k, w (2 * j + 1) =
      (∏ j ∈ Finset.range (k - 1), w (2 * j + 1)) * w (2 * k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, Finset.prod_range_succ]
    rw [show 2 * (k - 1) + 1 = 2 * k - 1 by omega]
  have hpne : (∏ j ∈ Finset.range (k - 1), w (2 * j + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ hw j (by have := Finset.mem_range.mp hj; omega)
  have hkne : w (2 * k - 1) ≠ 0 := by
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega]; exact hw (k - 1) (by omega)
  simp only [weightedQBinom_def]
  rw [weightedBinom_succ_succ w hn hk, hprod]
  field_simp

/-- In the $q$-case with $q \ne 0$, `weightedQBinom` reduces directly to `QAnalogue.qBinom`. -/
theorem weightedQBinom_pow_q {F : Type*} [Field F] {q : F} (hq : q ≠ 0) (n k : ℕ) :
    weightedQBinom (fun m ↦ q ^ m) n k = QAnalogue.qBinom q n k := by
  have hprod : ∏ j ∈ Finset.range k, q ^ (2 * j + 1) = q ^ (k ^ 2) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, ← pow_add, show k ^ 2 + (2 * k + 1) = (k + 1) ^ 2 by ring]
  rw [weightedQBinom_def, weightedBinom_pow_q, hprod, mul_div_cancel_left₀ _ (pow_ne_zero _ hq)]

/-- Non-vacuity witness on `ℚ`: for the nonconstant weight sequence $w_m = 2^m$, all odd-index
weights are nonzero, both `weightedBinom w` and `weightedQBinom w` satisfy their three-term
recurrences for all $n, k \ge 1$, and $g_2^3 \ne 0$ and $\begin{bmatrix} 3 \\ 2 \end{bmatrix}_w
\ne 0$. -/
theorem exists_weightedBinom_witness :
    ∃ w : ℕ → ℚ,
      (∀ j : ℕ, w (2 * j + 1) ≠ 0) ∧
      (∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
        weightedBinom w n k =
          w (n + k - 1) * weightedBinom w (n - 1) (k - 1) + weightedBinom w (n - 1) k) ∧
      (∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
        weightedQBinom w n k =
          (w (n + k - 1) / w (2 * k - 1)) * weightedQBinom w (n - 1) (k - 1) +
            weightedQBinom w (n - 1) k) ∧
      weightedBinom w 3 2 ≠ 0 ∧
      weightedQBinom w 3 2 ≠ 0 := by
  have hqb : QAnalogue.qBinom (2 : ℚ) 3 2 = 7 := by
    rw [QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_self, QAnalogue.qBinom_one_right,
      QAnalogue.qInt_succ, QAnalogue.qInt_one_right]
    norm_num
  refine ⟨fun m ↦ (2 : ℚ) ^ m, fun j ↦ pow_ne_zero _ (by norm_num),
    fun n k hn hk ↦ weightedBinom_succ_succ _ hn hk,
    fun n k hn hk ↦ weightedQBinom_succ_succ _ hn hk (fun j _ ↦ pow_ne_zero _ (by norm_num)),
    ?_, ?_⟩
  · rw [weightedBinom_pow_q, hqb]
    norm_num
  · rw [weightedQBinom_pow_q (by norm_num), hqb]
    norm_num

end WeightedBinomial

end Papers.arxiv_2301_08016
