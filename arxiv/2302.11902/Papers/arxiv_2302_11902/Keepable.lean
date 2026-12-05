module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Dürr, Mathieu Mari, Ulrike
   Schmidt-Kraepelin, "On price-induced minmax matchings", arXiv:2302.11902,
   https://arxiv.org/abs/2302.11902. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11902.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Characterizations of Keepable Edge Sets (Section 2, Part 1)

Formalization of Lemma 1 (`lem:alternating`), Corollary 1 (`cor:order`), Corollary 2
(`cor:partition`), complement symmetry, empty-part simplification, and the Figure 1
(`fig:3-2`) example from Section 2 (`sec:keepable`) of *On price-induced minmax matchings*
(Christoph Dürr, Mathieu Mari, Ulrike Schmidt-Kraepelin, `arXiv:2302.11902`).

## Main results

- `isKeepable_iff_not_hasAlternatingWalk` (`lem:alternating`): an edge set $S \subseteq E(G)$
  in a finite graph is keepable iff there is no alternating walk with respect to $S$.
- `isKeepable_iff_exists_real_prices`, `isKeepable_iff_exists_nonneg_prices`: equivalence
  between $[0, 1]$-valued, nonnegative, and unrestricted real vertex prices on finite graphs.
- `isKeepable_sdiff_iff`: complement symmetry ($S$ is keepable iff $E \setminus S$ is keepable).
- `isKeepable_iff_exists_order` (`cor:order`): characterization via a strict total order
  $\prec$ on $V$ and a vertex subset $R \subseteq V$.
- `isKeepable_iff_exists_orderedPartition` (`cor:partition`): characterization via an even-length
  ordered partition $A_1, \ldots, A_{2m}$ of $V$.
- `orderedPartition_merge_empty`: merging $A_{i-1}, A_i, A_{i+1}$ when $A_i = \emptyset$ preserves
  the induced edge set.
- `figOneGraph`, `not_isKeepable_figOneMatching`, `competitiveRatio_figOneGraph` (`fig:3-2`):
  non-keepability of $\{af, bc, de\}$ and competitive ratio $2/3$ on the 6-vertex graph of
  Figure 1.
-/

public section

namespace Papers.arxiv_2302_11902

open SimpleGraph

/-! ### 1. Alternating-Walk Telescoping and Elimination Procedure (Lemma 1 & Corollary 1) -/

section AlternatingWalk

variable {V : Type*}

private def altSum {G : SimpleGraph V} (p : V → ℝ) :
    ∀ {u v : V}, G.Walk u v → Bool → ℝ
  | _, _, .nil, _ => 0
  | u, _, .cons (v := v) _ w, false => (p u + p v - 1) + altSum p w true
  | u, _, .cons (v := v) _ w, true => (1 - p u - p v) + altSum p w false

private lemma altSum_eq {G : SimpleGraph V} (p : V → ℝ) :
    ∀ {u v : V} (w : G.Walk u v) (b : Bool),
      altSum p w b =
        if b then (if Even w.length then p v - p u else 1 - p u - p v)
        else (if Even w.length then p u - p v else p u + p v - 1) := by
  intro u v w
  induction w with
  | nil =>
    intro b
    cases b <;> simp [altSum]
  | @cons u v z h w ih =>
    intro b
    have hlen : (Walk.cons h w).length = w.length + 1 := rfl
    cases b
    · by_cases he : Even w.length
      · have ho : ¬ Even (w.length + 1) := by
          rcases he with ⟨k, hk⟩
          intro ⟨m, hm⟩
          omega
        simp only [altSum, hlen, ih true, Bool.false_eq_true, ↓reduceIte, ho, he]
        ring
      · have he' : Even (w.length + 1) := by
          obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
          exact ⟨k + 1, by omega⟩
        simp only [altSum, hlen, ih true, Bool.false_eq_true, ↓reduceIte, he', he]
        ring
    · by_cases he : Even w.length
      · have ho : ¬ Even (w.length + 1) := by
          rcases he with ⟨k, hk⟩
          intro ⟨m, hm⟩
          omega
        simp only [altSum, hlen, ih false, Bool.false_eq_true, ↓reduceIte, ho, he]
        ring
      · have he' : Even (w.length + 1) := by
          obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
          exact ⟨k + 1, by omega⟩
        simp only [altSum, hlen, ih false, Bool.false_eq_true, ↓reduceIte, he', he]
        ring

private lemma altSum_nonneg {G : SimpleGraph V} {S : Set (Sym2 V)} {p : V → ℝ}
    (hp : ∀ ⦃u v : V⦄, G.Adj u v → (s(u, v) ∈ S ↔ p u + p v ≤ 1)) :
    ∀ {u v : V} (w : G.Walk u v) (b : Bool),
      (∀ (i : ℕ) (hi : i < w.edges.length), w.edges[i] ∈ S ↔ (i % 2 = 1 ↔ b = false)) →
      0 ≤ altSum p w b := by
  intro u v w
  induction w with
  | nil =>
    intro b _
    simp [altSum]
  | @cons u v z h w ih =>
    intro b halt
    have h0 := halt 0 (by simp [Walk.edges_cons])
    have htail : ∀ (i : ℕ) (hi : i < w.edges.length),
        w.edges[i] ∈ S ↔ (i % 2 = 1 ↔ !b = false) := by
      intro i hi
      have hi' : i + 1 < (Walk.cons h w).edges.length := by
        simpa [Walk.edges_cons] using Nat.succ_lt_succ hi
      have hstep := halt (i + 1) hi'
      simp only [Walk.edges_cons, List.getElem_cons_succ] at hstep
      rw [hstep]
      cases b <;> simp <;> omega
    cases b
    · have hnotS : s(u, v) ∉ S := by
        simpa [Walk.edges_cons] using h0
      have hgt : 1 < p u + p v := by
        by_contra hle
        push Not at hle
        exact hnotS ((hp h).mpr hle)
      have hrest := ih true (by simpa using htail)
      simp only [altSum]
      linarith
    · have hinS : s(u, v) ∈ S := by
        simpa [Walk.edges_cons] using h0
      have hle : p u + p v ≤ 1 := (hp h).mp hinS
      have hrest := ih false (by simpa using htail)
      simp only [altSum]
      linarith

private lemma altSum_pos_of_cons {G : SimpleGraph V} {S : Set (Sym2 V)} {p : V → ℝ}
    (hp : ∀ ⦃u v : V⦄, G.Adj u v → (s(u, v) ∈ S ↔ p u + p v ≤ 1))
    {u v z : V} (h : G.Adj u v) (w : G.Walk v z)
    (halt : ∀ (i : ℕ) (hi : i < (Walk.cons h w).edges.length),
      (Walk.cons h w).edges[i] ∈ S ↔ Odd i) :
    0 < altSum p (Walk.cons h w) false := by
  have h0 := halt 0 (by simp [Walk.edges_cons])
  have hnotS : s(u, v) ∉ S := by
    simpa [Walk.edges_cons] using h0
  have hgt : 1 < p u + p v := by
    by_contra hle
    push Not at hle
    exact hnotS ((hp h).mpr hle)
  have htail : ∀ (i : ℕ) (hi : i < w.edges.length),
      w.edges[i] ∈ S ↔ (i % 2 = 1 ↔ true = false) := by
    intro i hi
    have hi' : i + 1 < (Walk.cons h w).edges.length := by
      simpa [Walk.edges_cons] using Nat.succ_lt_succ hi
    have hstep := halt (i + 1) hi'
    simp only [Walk.edges_cons, List.getElem_cons_succ, Nat.odd_iff] at hstep
    rw [hstep]
    simp only [Bool.true_eq_false, iff_false]
    omega
  have hrest := altSum_nonneg hp w true htail
  simp only [altSum]
  linarith

/-- Any edge set realized by arbitrary real vertex prices `p : V → ℝ` admits no alternating
walk. -/
theorem not_hasAlternatingWalk_of_real_prices {G : SimpleGraph V} {S : Set (Sym2 V)}
    {p : V → ℝ} (hp : ∀ ⦃u v : V⦄, G.Adj u v → (s(u, v) ∈ S ↔ p u + p v ≤ 1)) :
    ¬ HasAlternatingWalk G S := by
  rw [hasAlternatingWalk_iff]
  rintro ⟨v₀, w, hwalk⟩
  rcases isAlternatingWalk_iff.mp hwalk with ⟨hpos, heven, halt⟩
  cases w with
  | nil => simp at hpos
  | cons h w' =>
    have hgt : 0 < altSum p (Walk.cons h w') false := altSum_pos_of_cons hp h w' halt
    have heven' : Even (w'.length + 1) := heven
    have heq : altSum p (Walk.cons h w') false = p v₀ - p v₀ := by
      rw [altSum_eq]
      simp [heven']
    linarith

private lemma walk_append_alt {G : SimpleGraph V} {S : Set (Sym2 V)}
    {u v z : V} (w₁ : G.Walk u v) (w₂ : G.Walk v z)
    (he₁ : Even w₁.length)
    (h₁ : ∀ (i : ℕ) (hi : i < w₁.edges.length), w₁.edges[i] ∈ S ↔ Odd i)
    (h₂ : ∀ (i : ℕ) (hi : i < w₂.edges.length), w₂.edges[i] ∈ S ↔ Odd i) :
    ∀ (i : ℕ) (hi : i < (w₁.append w₂).edges.length), (w₁.append w₂).edges[i] ∈ S ↔ Odd i := by
  intro i hi
  have hedge : (w₁.append w₂).edges = w₁.edges ++ w₂.edges := Walk.edges_append w₁ w₂
  have hlen1 : w₁.edges.length = w₁.length := Walk.length_edges w₁
  by_cases hlt : i < w₁.edges.length
  · have hget : (w₁.append w₂).edges[i] = w₁.edges[i] := by
      simp [hedge, List.getElem_append_left hlt]
    exact hget ▸ h₁ i hlt
  · have hge : w₁.edges.length ≤ i := Nat.le_of_not_lt hlt
    have hj : i - w₁.edges.length < w₂.edges.length := by
      have hi' : i < (w₁.edges ++ w₂.edges).length := hedge ▸ hi
      rw [List.length_append] at hi'
      omega
    have hget : (w₁.append w₂).edges[i] = w₂.edges[i - w₁.edges.length] := by
      simp [hedge, List.getElem_append_right hge]
    rw [hget, h₂ (i - w₁.edges.length) hj]
    rcases he₁ with ⟨k, hk⟩
    simp only [Nat.odd_iff]
    omega

private lemma iter_two_step_walk {G : SimpleGraph V} {S : Set (Sym2 V)} {A : Finset V}
    (stepOut stepIn : A → A)
    (hout : ∀ x : A, G.Adj x.1 (stepOut x).1 ∧ s(x.1, (stepOut x).1) ∉ S)
    (hin : ∀ x : A, G.Adj x.1 (stepIn x).1 ∧ s(x.1, (stepIn x).1) ∈ S) :
    ∀ (m : ℕ) (x : A),
      ∃ w : G.Walk x.1 ((stepIn ∘ stepOut)^[m] x).1,
        w.length = 2 * m ∧ ∀ (i : ℕ) (hi : i < w.edges.length), w.edges[i] ∈ S ↔ Odd i := by
  intro m
  induction m with
  | zero =>
    intro x
    exact ⟨.nil, rfl, fun i hi ↦ by simp at hi⟩
  | succ m ih =>
    intro x
    let y := stepOut x
    let z := stepIn y
    let hstep : G.Walk x.1 z.1 := Walk.cons (hout x).1 (Walk.cons (hin y).1 .nil)
    have hstep_len : hstep.length = 2 := rfl
    have hstep_alt : ∀ (i : ℕ) (hi : i < hstep.edges.length), hstep.edges[i] ∈ S ↔ Odd i := by
      intro i hi
      have hlt : i < 2 := by simpa [hstep] using hi
      interval_cases i
      · simp [hstep, (hout x).2]
      · simp only [hstep, Walk.edges_cons, Walk.edges_nil, List.getElem_cons_succ,
          List.getElem_cons_zero]
        exact iff_of_true (hin y).2 ⟨0, rfl⟩
    obtain ⟨w', hw'_len, hw'_alt⟩ := ih z
    have hiter : ((stepIn ∘ stepOut)^[m] z).1 = ((stepIn ∘ stepOut)^[m + 1] x).1 :=
      congrArg Subtype.val (Function.iterate_succ_apply (stepIn ∘ stepOut) m x).symm
    refine ⟨(hstep.append w').copy rfl hiter, ?_, ?_⟩
    · rw [Walk.length_copy, Walk.length_append, hstep_len, hw'_len]
      omega
    · intro i hi
      have hi' : i < (hstep.append w').edges.length := by simpa [Walk.edges_copy] using hi
      have hcopy : ((hstep.append w').copy rfl hiter).edges = (hstep.append w').edges :=
        Walk.edges_copy _ _ _
      simp only [hcopy]
      exact walk_append_alt hstep w' ⟨1, rfl⟩ hstep_alt hw'_alt i hi'

private lemma exists_elimList_or_altWalk {G : SimpleGraph V} {S : Set (Sym2 V)} :
    ∀ (A : Finset V),
      (∃ (L : List V) (R : Set V),
        L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ A) ∧
        ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j → G.Adj L[i] L[j] →
          (s(L[i], L[j]) ∈ S ↔ L[i] ∈ R)) ∨
      HasAlternatingWalk G S := by
  classical
  intro A
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases hA : A.Nonempty
    · by_cases hAllIn : ∃ u ∈ A, ∀ v ∈ A, G.Adj u v → s(u, v) ∈ S
      · obtain ⟨u, huA, huIn⟩ := hAllIn
        have hlt : (A.erase u).card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem huA
        rcases ih (A.erase u).card hlt (A.erase u) rfl with
          ⟨L, R, hnd, hmem, hord⟩ | halt
        · left
          refine ⟨u :: L, insert u R, ?_, ?_, ?_⟩
          · rw [List.nodup_cons]
            exact ⟨fun huL ↦ (Finset.notMem_erase u A) ((hmem u).mp huL), hnd⟩
          · intro x
            simp only [List.mem_cons, hmem, Finset.mem_erase]
            constructor
            · rintro (rfl | ⟨-, hxA⟩)
              · exact huA
              · exact hxA
            · intro hxA
              by_cases hxu : x = u
              · exact Or.inl hxu
              · exact Or.inr ⟨hxu, hxA⟩
          · intro i j hi hj hij hadj
            cases i with
            | zero =>
              cases j with
              | zero => exact (Nat.lt_irrefl 0 hij).elim
              | succ j' =>
                have hj' : j' < L.length := Nat.lt_of_succ_lt_succ hj
                have hjL : L[j'] ∈ L := List.getElem_mem hj'
                have hjA : L[j'] ∈ A := (Finset.mem_erase.mp ((hmem _).mp hjL)).2
                simp only [List.getElem_cons_zero, List.getElem_cons_succ, Set.mem_insert_iff,
                  true_or, iff_true] at hadj ⊢
                exact huIn L[j'] hjA hadj
            | succ i' =>
              cases j with
              | zero => exact (Nat.not_lt_zero _ hij).elim
              | succ j' =>
                have hi' : i' < L.length := Nat.lt_of_succ_lt_succ hi
                have hj' : j' < L.length := Nat.lt_of_succ_lt_succ hj
                have hiNe : L[i'] ≠ u :=
                  (Finset.mem_erase.mp ((hmem _).mp (List.getElem_mem hi'))).1
                simp only [List.getElem_cons_succ, Set.mem_insert_iff, hiNe, false_or] at hadj ⊢
                exact hord i' j' hi' hj' (Nat.lt_of_succ_lt_succ hij) hadj
        · exact Or.inr halt
      · by_cases hAllOut : ∃ u ∈ A, ∀ v ∈ A, G.Adj u v → s(u, v) ∉ S
        · obtain ⟨u, huA, huOut⟩ := hAllOut
          have hlt : (A.erase u).card < n := by
            rw [← hcard]
            exact Finset.card_erase_lt_of_mem huA
          rcases ih (A.erase u).card hlt (A.erase u) rfl with
            ⟨L, R, hnd, hmem, hord⟩ | halt
          · left
            refine ⟨u :: L, R \ {u}, ?_, ?_, ?_⟩
            · rw [List.nodup_cons]
              exact ⟨fun huL ↦ (Finset.notMem_erase u A) ((hmem u).mp huL), hnd⟩
            · intro x
              simp only [List.mem_cons, hmem, Finset.mem_erase]
              constructor
              · rintro (rfl | ⟨-, hxA⟩)
                · exact huA
                · exact hxA
              · intro hxA
                by_cases hxu : x = u
                · exact Or.inl hxu
                · exact Or.inr ⟨hxu, hxA⟩
            · intro i j hi hj hij hadj
              cases i with
              | zero =>
                cases j with
                | zero => exact (Nat.lt_irrefl 0 hij).elim
                | succ j' =>
                  have hj' : j' < L.length := Nat.lt_of_succ_lt_succ hj
                  have hjL : L[j'] ∈ L := List.getElem_mem hj'
                  have hjA : L[j'] ∈ A := (Finset.mem_erase.mp ((hmem _).mp hjL)).2
                  simp only [List.getElem_cons_zero, List.getElem_cons_succ, Set.mem_sdiff,
                    Set.mem_singleton_iff, not_true_eq_false, and_false, iff_false] at hadj ⊢
                  exact huOut L[j'] hjA hadj
              | succ i' =>
                cases j with
                | zero => exact (Nat.not_lt_zero _ hij).elim
                | succ j' =>
                  have hi' : i' < L.length := Nat.lt_of_succ_lt_succ hi
                  have hj' : j' < L.length := Nat.lt_of_succ_lt_succ hj
                  have hiNe : L[i'] ≠ u :=
                    (Finset.mem_erase.mp ((hmem _).mp (List.getElem_mem hi'))).1
                  simp only [List.getElem_cons_succ, Set.mem_sdiff, Set.mem_singleton_iff, hiNe,
                    not_false_eq_true, and_true] at hadj ⊢
                  exact hord i' j' hi' hj' (Nat.lt_of_succ_lt_succ hij) hadj
          · exact Or.inr halt
        · right
          push Not at hAllIn hAllOut
          have hexOut : ∀ x : A, ∃ y : A, G.Adj x.1 y.1 ∧ s(x.1, y.1) ∉ S := by
            intro x
            obtain ⟨y, hyA, hadj, hnotS⟩ := hAllIn x.1 x.2
            exact ⟨⟨y, hyA⟩, hadj, hnotS⟩
          have hexIn : ∀ x : A, ∃ y : A, G.Adj x.1 y.1 ∧ s(x.1, y.1) ∈ S := by
            intro x
            obtain ⟨y, hyA, hadj, hinS⟩ := hAllOut x.1 x.2
            exact ⟨⟨y, hyA⟩, hadj, hinS⟩
          choose stepOut hout using hexOut
          choose stepIn hin using hexIn
          obtain ⟨u₀, hu₀⟩ := hA
          let f : A → A := stepIn ∘ stepOut
          let g : Fin (Fintype.card A + 1) → A := fun k ↦ f^[k.val] ⟨u₀, hu₀⟩
          obtain ⟨a, b, hab, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
          have hlt_ab : a.val < b.val ∨ b.val < a.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab)
          obtain ⟨p, q, hpq, hIter⟩ : ∃ p q : ℕ, p < q ∧ f^[p] ⟨u₀, hu₀⟩ = f^[q] ⟨u₀, hu₀⟩ := by
            rcases hlt_ab with h1 | h2
            · exact ⟨a.val, b.val, h1, hEq⟩
            · exact ⟨b.val, a.val, h2, hEq.symm⟩
          let m := q - p
          have hm : 0 < m := Nat.sub_pos_of_lt hpq
          let x₀ : A := f^[p] ⟨u₀, hu₀⟩
          have hloop : f^[m] x₀ = x₀ := by
            change f^[q - p] (f^[p] ⟨u₀, hu₀⟩) = f^[p] ⟨u₀, hu₀⟩
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hpq)]
            exact hIter.symm
          obtain ⟨w, hwlen, hwalt⟩ := iter_two_step_walk stepOut stepIn hout hin m x₀
          have hloopVal : (f^[m] x₀).1 = x₀.1 := congrArg Subtype.val hloop
          rw [hasAlternatingWalk_iff]
          refine ⟨x₀.1, w.copy rfl hloopVal, isAlternatingWalk_iff.mpr ⟨?_, ?_, ?_⟩⟩
          · rw [Walk.length_copy, hwlen]
            omega
          · rw [Walk.length_copy, hwlen]
            exact ⟨m, by omega⟩
          · intro i hi
            have hi' : i < w.edges.length := by simpa [Walk.edges_copy] using hi
            have hcopy : (w.copy rfl hloopVal).edges = w.edges := Walk.edges_copy _ _ _
            simp only [hcopy]
            exact hwalt i hi'
    · left
      rw [Finset.not_nonempty_iff_eq_empty] at hA
      subst hA
      refine ⟨[], ∅, List.nodup_nil, by simp, fun i _ hi _ _ _ ↦ (Nat.not_lt_zero i hi).elim⟩

private lemma isKeepable_of_elimList {G : SimpleGraph V} {S : Set (Sym2 V)}
    (hS : S ⊆ G.edgeSet) {L : List V} {R : Set V}
    (hmem : ∀ x, x ∈ L)
    (hord : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j → G.Adj L[i] L[j] →
      (s(L[i], L[j]) ∈ S ↔ L[i] ∈ R)) :
    IsKeepable G S := by
  classical
  rw [isKeepable_iff]
  refine ⟨hS, ?_⟩
  by_cases hlen : L.length = 0
  · refine ⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun u _ _ ↦ ?_⟩
    have hu : u ∈ L := hmem u
    rw [List.eq_nil_of_length_eq_zero hlen] at hu
    exact (List.not_mem_nil hu).elim
  · have hn_pos : (0 : ℝ) < (L.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hlen)
    let ε : ℝ := 1 / (2 * (L.length : ℝ))
    have hε_pos : 0 < ε := by positivity
    let p : V → ℝ := fun u ↦
      if u ∈ R then (L.idxOf u : ℝ) * ε else 1 - (L.idxOf u : ℝ) * ε
    have hidx_lt : ∀ u : V, L.idxOf u < L.length := fun u ↦ List.idxOf_lt_length_of_mem (hmem u)
    have hidx_mul_lt : ∀ u : V, (L.idxOf u : ℝ) * ε < 1 / 2 := by
      intro u
      have h1 : (L.idxOf u : ℝ) < (L.length : ℝ) := Nat.cast_lt.mpr (hidx_lt u)
      dsimp only [ε]
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hidx_mul_nonneg : ∀ u : V, 0 ≤ (L.idxOf u : ℝ) * ε := fun u ↦
      mul_nonneg (Nat.cast_nonneg _) hε_pos.le
    refine ⟨p, fun u ↦ ?_, fun u v huv ↦ ?_⟩
    · dsimp only [p]
      split_ifs
      · exact ⟨hidx_mul_nonneg u, by linarith [hidx_mul_lt u]⟩
      · exact ⟨by linarith [hidx_mul_lt u], by linarith [hidx_mul_nonneg u]⟩
    · have hget_u : L[L.idxOf u]'(hidx_lt u) = u := List.getElem_idxOf (hidx_lt u)
      have hget_v : L[L.idxOf v]'(hidx_lt v) = v := List.getElem_idxOf (hidx_lt v)
      have hne_idx : L.idxOf u ≠ L.idxOf v := by
        intro heq
        have : u = v := by
          rw [← hget_u, ← hget_v]
          congr 1
        exact huv.ne this
      have hordered : ∀ a b : V, G.Adj a b → L.idxOf a < L.idxOf b →
          (s(a, b) ∈ S ↔ p a + p b ≤ 1) := by
        intro a b hab hlt
        have ha : L[L.idxOf a]'(hidx_lt a) = a := List.getElem_idxOf (hidx_lt a)
        have hb : L[L.idxOf b]'(hidx_lt b) = b := List.getElem_idxOf (hidx_lt b)
        have hstep : s(a, b) ∈ S ↔ a ∈ R := by
          have := hord (L.idxOf a) (L.idxOf b) (hidx_lt a) (hidx_lt b) hlt
            (by simpa [ha, hb] using hab)
          simpa [ha, hb] using this
        have hdiff_pos : (0 : ℝ) < ((L.idxOf b : ℝ) - (L.idxOf a : ℝ)) * ε := by
          have hltR : (L.idxOf a : ℝ) < (L.idxOf b : ℝ) := Nat.cast_lt.mpr hlt
          exact mul_pos (sub_pos.mpr hltR) hε_pos
        rw [hstep]
        dsimp only [p]
        by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R <;> simp only [haR, hbR, ↓reduceIte]
        · exact iff_of_true trivial (by linarith [hidx_mul_lt a, hidx_mul_lt b])
        · exact iff_of_true trivial (by linarith)
        · exact iff_of_false id (by linarith)
        · exact iff_of_false id (by linarith [hidx_mul_lt a, hidx_mul_lt b])
      rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
      · exact hordered u v huv hlt
      · rw [Sym2.eq_swap, add_comm]
        exact hordered v u huv.symm hgt

/-- **Lemma 1** (`lem:alternating`, `main.tex:133-135`): In a finite graph `G`, an edge subset
`S ⊆ E(G)` is keepable if and only if there is no alternating walk with respect to `S`. -/
theorem isKeepable_iff_not_hasAlternatingWalk [Finite V] {G : SimpleGraph V} {S : Set (Sym2 V)}
    (hS : S ⊆ G.edgeSet) : IsKeepable G S ↔ ¬ HasAlternatingWalk G S := by
  classical
  have : Fintype V := Fintype.ofFinite V
  constructor
  · intro hkeep
    rcases isKeepable_iff.mp hkeep with ⟨-, p, -, hiff⟩
    exact not_hasAlternatingWalk_of_real_prices hiff
  · intro hno
    rcases exists_elimList_or_altWalk (G := G) (S := S) Finset.univ with
      ⟨L, R, -, hmem, hord⟩ | halt
    · exact isKeepable_of_elimList hS (fun x ↦ (hmem x).mpr (Finset.mem_univ x)) hord
    · exact (hno halt).elim

/-- On a finite graph, keepability via `[0, 1]`-valued prices is equivalent to keepability via
arbitrary real prices `p : V → ℝ`. -/
theorem isKeepable_iff_exists_real_prices [Finite V] {G : SimpleGraph V} {S : Set (Sym2 V)} :
    IsKeepable G S ↔
      S ⊆ G.edgeSet ∧ ∃ p : V → ℝ, S = (priceSubgraph G p).edgeSet := by
  constructor
  · intro hkeep
    rcases isKeepable_iff.mp hkeep with ⟨hS, p, -, hiff⟩
    refine ⟨hS, p, ?_⟩
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeSet, priceSubgraph_adj]
      exact ⟨fun h ↦ let huv := G.mem_edgeSet.mp (hS h); ⟨huv, (hiff huv).mp h⟩,
        fun h ↦ (hiff h.1).mpr h.2⟩
  · rintro ⟨hS, p, hEq⟩
    rw [isKeepable_iff_not_hasAlternatingWalk hS]
    refine not_hasAlternatingWalk_of_real_prices (p := p) fun u v huv ↦ ?_
    rw [hEq]
    simp only [mem_edgeSet, priceSubgraph_adj, huv, true_and]

/-- On a finite graph, keepability via `[0, 1]`-valued prices is equivalent to keepability via
nonnegative real prices `p : V → ℝ` with `∀ v, 0 ≤ p v`. -/
theorem isKeepable_iff_exists_nonneg_prices [Finite V] {G : SimpleGraph V} {S : Set (Sym2 V)} :
    IsKeepable G S ↔
      S ⊆ G.edgeSet ∧ ∃ p : V → ℝ, (∀ v, 0 ≤ p v) ∧ S = (priceSubgraph G p).edgeSet := by
  constructor
  · intro hkeep
    rcases isKeepable_iff.mp hkeep with ⟨hS, p, hp, hiff⟩
    refine ⟨hS, p, fun v ↦ (hp v).1, ?_⟩
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeSet, priceSubgraph_adj]
      exact ⟨fun h ↦ let huv := G.mem_edgeSet.mp (hS h); ⟨huv, (hiff huv).mp h⟩,
        fun h ↦ (hiff h.1).mpr h.2⟩
  · rintro ⟨hS, p, -, hEq⟩
    exact isKeepable_iff_exists_real_prices.mpr ⟨hS, p, hEq⟩

private lemma exists_sorted_list_of_isStrictTotalOrder
    {r : V → V → Prop} (hr : IsStrictTotalOrder V r) :
    ∀ (A : Finset V), ∃ L : List V,
      L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ A) ∧
      ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j → r L[i] L[j] := by
  classical
  intro A
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases hA : A.Nonempty
    · have hexMin : ∃ u ∈ A, ∀ v ∈ A, v ≠ u → r u v := by
        clear hcard ih n
        induction A using Finset.cons_induction with
        | empty => simp at hA
        | cons a s ha ihs =>
          by_cases hs : s.Nonempty
          · obtain ⟨u, hu, hmin⟩ := ihs hs
            have hau : a ≠ u := fun h ↦ ha (h ▸ hu)
            by_cases hru : r a u
            · refine ⟨a, Finset.mem_cons_self a s, fun v hv hne ↦ ?_⟩
              rcases Finset.mem_cons.mp hv with rfl | hvs
              · exact (hne rfl).elim
              · by_cases hvu : v = u
                · exact hvu ▸ hru
                · exact hr.trans a u v hru (hmin v hvs hvu)
            · have hur : r u a := by
                by_contra hnot
                exact hau (hr.trichotomous a u hru hnot)
              refine ⟨u, Finset.mem_cons_of_mem hu, fun v hv hne ↦ ?_⟩
              rcases Finset.mem_cons.mp hv with rfl | hvs
              · exact hur
              · exact hmin v hvs hne
          · rw [Finset.not_nonempty_iff_eq_empty] at hs
            subst hs
            refine ⟨a, Finset.mem_cons_self a ∅, fun v hv hne ↦ ?_⟩
            rcases Finset.mem_cons.mp hv with rfl | hvs
            · exact (hne rfl).elim
            · exact (Finset.notMem_empty v hvs).elim
      obtain ⟨u, huA, hmin⟩ := hexMin
      have hlt : (A.erase u).card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem huA
      obtain ⟨L, hnd, hmem, hord⟩ := ih (A.erase u).card hlt (A.erase u) rfl
      refine ⟨u :: L, ?_, ?_, ?_⟩
      · rw [List.nodup_cons]
        exact ⟨fun huL ↦ (Finset.notMem_erase u A) ((hmem u).mp huL), hnd⟩
      · intro x
        simp only [List.mem_cons, hmem, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨-, hxA⟩)
          · exact huA
          · exact hxA
        · intro hxA
          by_cases hxu : x = u
          · exact Or.inl hxu
          · exact Or.inr ⟨hxu, hxA⟩
      · intro i j hi hj hij
        cases i with
        | zero =>
          cases j with
          | zero => exact (Nat.lt_irrefl 0 hij).elim
          | succ j' =>
            have hj' : j' < L.length := Nat.lt_of_succ_lt_succ hj
            have hjL : L[j'] ∈ L := List.getElem_mem hj'
            rcases Finset.mem_erase.mp ((hmem _).mp hjL) with ⟨hne, hjA⟩
            exact hmin L[j'] hjA hne
        | succ i' =>
          cases j with
          | zero => exact (Nat.not_lt_zero _ hij).elim
          | succ j' =>
            exact hord i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
              (Nat.lt_of_succ_lt_succ hij)
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      subst hA
      exact ⟨[], List.nodup_nil, by simp, fun i _ hi _ _ ↦ (Nat.not_lt_zero i hi).elim⟩

/-- **Corollary 1** (`cor:order`, `main.tex:159-161`): In a finite graph `G`, an edge subset
`S ⊆ E(G)` is keepable if and only if there exist a strict total order `r` on `V` and a subset
`R ⊆ V` such that every edge `uv ∈ E(G)` with `r u v` lies in `S` iff `u ∈ R`. -/
theorem isKeepable_iff_exists_order [Finite V] {G : SimpleGraph V} {S : Set (Sym2 V)}
    (hS : S ⊆ G.edgeSet) :
    IsKeepable G S ↔
      ∃ (r : V → V → Prop), IsStrictTotalOrder V r ∧
        ∃ R : Set V, ∀ ⦃u v : V⦄, G.Adj u v → r u v → (s(u, v) ∈ S ↔ u ∈ R) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  constructor
  · intro hkeep
    have hno : ¬ HasAlternatingWalk G S := (isKeepable_iff_not_hasAlternatingWalk hS).mp hkeep
    rcases exists_elimList_or_altWalk (G := G) (S := S) Finset.univ with
      ⟨L, R, -, hmem, hord⟩ | halt
    · let r : V → V → Prop := fun u v ↦ L.idxOf u < L.idxOf v
      have hmemAll : ∀ x, x ∈ L := fun x ↦ (hmem x).mpr (Finset.mem_univ x)
      have hidx_lt : ∀ x, L.idxOf x < L.length := fun x ↦ List.idxOf_lt_length_of_mem (hmemAll x)
      have hidx_inj : ∀ x y : V, L.idxOf x = L.idxOf y → x = y := by
        intro x y hEq
        have hx : L[L.idxOf x]'(hidx_lt x) = x := List.getElem_idxOf (hidx_lt x)
        have hy : L[L.idxOf y]'(hidx_lt y) = y := List.getElem_idxOf (hidx_lt y)
        rw [← hx, ← hy]
        congr 1
      have hr : IsStrictTotalOrder V r :=
        { irrefl := fun _ ↦ Nat.lt_irrefl _
          trans := fun _ _ _ h1 h2 ↦ Nat.lt_trans h1 h2
          trichotomous := fun x y h1 h2 ↦ by
            dsimp only [r] at h1 h2
            exact hidx_inj x y (by omega) }
      refine ⟨r, hr, R, fun u v huv hlt ↦ ?_⟩
      have hu : L[L.idxOf u]'(hidx_lt u) = u := List.getElem_idxOf (hidx_lt u)
      have hv : L[L.idxOf v]'(hidx_lt v) = v := List.getElem_idxOf (hidx_lt v)
      have h := hord (L.idxOf u) (L.idxOf v) (hidx_lt u) (hidx_lt v) hlt
        (by simpa [hu, hv] using huv)
      simpa [hu, hv] using h
    · exact (hno halt).elim
  · rintro ⟨r, hr, R, hord⟩
    obtain ⟨L, -, hmem, hsort⟩ := exists_sorted_list_of_isStrictTotalOrder hr Finset.univ
    refine isKeepable_of_elimList hS (fun x ↦ (hmem x).mpr (Finset.mem_univ x))
      fun i j hi hj hij hadj ↦ hord hadj (hsort i j hi hj hij)

/-- Complement symmetry remark (`main.tex:148`): in a finite graph, `S ⊆ E(G)` is keepable iff its
edge complement `G.edgeSet \ S` is keepable. -/
theorem isKeepable_sdiff_iff [Finite V] {G : SimpleGraph V} {S : Set (Sym2 V)}
    (hS : S ⊆ G.edgeSet) : IsKeepable G S ↔ IsKeepable G (G.edgeSet \ S) := by
  rw [isKeepable_iff_exists_order hS, isKeepable_iff_exists_order Set.sdiff_subset]
  constructor
  · rintro ⟨r, hr, R, hord⟩
    refine ⟨r, hr, Rᶜ, fun u v huv hru ↦ ?_⟩
    simp only [Set.mem_sdiff, mem_edgeSet, huv, true_and, Set.mem_compl_iff]
    exact (hord huv hru).not
  · rintro ⟨r, hr, R, hord⟩
    refine ⟨r, hr, Rᶜ, fun u v huv hru ↦ ?_⟩
    have h := hord huv hru
    simp only [Set.mem_sdiff, mem_edgeSet, huv, true_and] at h
    rw [Set.mem_compl_iff, ← h, not_not]

end AlternatingWalk

/-! ### 2. Ordered Partition Characterization (Corollary 2) -/

section OrderedPartition

variable {V : Type*}

/-- Every vertex belongs to a unique part of an ordered partition. -/
theorem existsUnique_mem_of_isOrderedPartition {m : ℕ} {A : Fin (2 * m) → Set V}
    (hA : IsOrderedPartition A) (v : V) : ∃! i : Fin (2 * m), v ∈ A i := by
  rcases isOrderedPartition_iff.mp hA with ⟨hdisj, hunion⟩
  have hv : v ∈ ⋃ i, A i := hunion ▸ Set.mem_univ v
  rcases Set.mem_iUnion.mp hv with ⟨i, hi⟩
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (hdisj hne) hj hi

/-- **Corollary 2** (`cor:partition`, `main.tex:165-167`): In a finite graph `G`, an edge subset
`S ⊆ E(G)` is keepable iff there exists an ordered partition $A_1, \ldots, A_{2m}$ of `V` (here
0-indexed as `A : Fin (2 * m) → Set V`, so 1-indexed oddness is `Odd ((min i j).val + 1)`) such that
every edge `uv ∈ E(G)` with `u ∈ A i` and `v ∈ A j` lies in `S` iff `min(i+1, j+1)` is odd. -/
theorem isKeepable_iff_exists_orderedPartition [Finite V] {G : SimpleGraph V} {S : Set (Sym2 V)}
    (hS : S ⊆ G.edgeSet) :
    IsKeepable G S ↔
      ∃ (m : ℕ) (A : Fin (2 * m) → Set V), IsOrderedPartition A ∧
        ∀ ⦃u v : V⦄, G.Adj u v → ∀ ⦃i j : Fin (2 * m)⦄, u ∈ A i → v ∈ A j →
          (s(u, v) ∈ S ↔ Odd ((min i j).val + 1)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  constructor
  · intro hkeep
    obtain ⟨r, hr, R, hord⟩ := (isKeepable_iff_exists_order hS).mp hkeep
    obtain ⟨L, -, hmem, hsort⟩ := exists_sorted_list_of_isStrictTotalOrder hr Finset.univ
    have hmemAll : ∀ x, x ∈ L := fun x ↦ (hmem x).mpr (Finset.mem_univ x)
    let A : Fin (2 * L.length) → Set V := fun k ↦
      {v : V | L.idxOf v = k.val / 2 ∧ (v ∈ R ↔ k.val % 2 = 0)}
    refine ⟨L.length, A, isOrderedPartition_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      rw [Set.disjoint_left]
      rintro v ⟨hvi, hRi⟩ ⟨hvj, hRj⟩
      apply hij
      apply Fin.ext
      have hdiv : i.val / 2 = j.val / 2 := hvi.symm.trans hvj
      have hmod : i.val % 2 = j.val % 2 := by
        have hiff : i.val % 2 = 0 ↔ j.val % 2 = 0 := hRi.symm.trans hRj
        omega
      omega
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hlt : L.idxOf v < L.length := List.idxOf_lt_length_of_mem (hmemAll v)
      by_cases hvR : v ∈ R
      · refine ⟨⟨2 * L.idxOf v, by omega⟩, ?_⟩
        simp only [A, Set.mem_ofPred_eq, hvR, true_iff]
        omega
      · refine ⟨⟨2 * L.idxOf v + 1, by omega⟩, ?_⟩
        simp only [A, Set.mem_ofPred_eq, hvR, false_iff]
        omega
    · intro u v huv i j ⟨huIdx, huR⟩ ⟨hvIdx, hvR⟩
      have hltU : L.idxOf u < L.length := List.idxOf_lt_length_of_mem (hmemAll u)
      have hltV : L.idxOf v < L.length := List.idxOf_lt_length_of_mem (hmemAll v)
      have hgetU : L[L.idxOf u]'hltU = u := List.getElem_idxOf hltU
      have hgetV : L[L.idxOf v]'hltV = v := List.getElem_idxOf hltV
      have hneIdx : L.idxOf u ≠ L.idxOf v := by
        intro heq
        apply huv.ne
        rw [← hgetU, ← hgetV]
        congr 1
      rcases Nat.lt_or_gt_of_ne hneIdx with hlt | hgt
      · have hru : r u v := by
          have := hsort (L.idxOf u) (L.idxOf v) hltU hltV hlt
          simpa [hgetU, hgetV] using this
        have hij : i ≤ j := by
          change i.val ≤ j.val
          omega
        rw [min_eq_left hij, hord huv hru, huR, Nat.odd_iff]
        omega
      · have hrv : r v u := by
          have := hsort (L.idxOf v) (L.idxOf u) hltV hltU hgt
          simpa [hgetU, hgetV] using this
        have hji : j ≤ i := by
          change j.val ≤ i.val
          omega
        rw [min_eq_right hji, Sym2.eq_swap, hord huv.symm hrv, hvR, Nat.odd_iff]
        omega
  · rintro ⟨m, A, hA, hpart⟩
    rw [isKeepable_iff_exists_order hS]
    let eFin : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let idx : V → Fin (2 * m) := fun v ↦ (existsUnique_mem_of_isOrderedPartition hA v).choose
    have hidx_mem : ∀ v : V, v ∈ A (idx v) :=
      fun v ↦ (existsUnique_mem_of_isOrderedPartition hA v).choose_spec.1
    let r : V → V → Prop := fun u v ↦
      idx u < idx v ∨ (idx u = idx v ∧ eFin u < eFin v)
    have hr : IsStrictTotalOrder V r :=
      { irrefl := fun x h ↦ by
          rcases h with h1 | ⟨-, h2⟩
          · exact lt_irrefl _ h1
          · exact lt_irrefl _ h2
        trans := fun x y z hxy hyz ↦ by
          rcases hxy with h1 | ⟨he1, h1⟩ <;> rcases hyz with h2 | ⟨he2, h2⟩
          · exact Or.inl (lt_trans h1 h2)
          · exact Or.inl (he2 ▸ h1)
          · exact Or.inl (he1.symm ▸ h2)
          · exact Or.inr ⟨he1.trans he2, lt_trans h1 h2⟩
        trichotomous := fun x y hxy hyx ↦ by
          have hidxEq : idx x = idx y := by
            rcases lt_trichotomy (idx x) (idx y) with h1 | hEq | h2
            · exact (hxy (Or.inl h1)).elim
            · exact hEq
            · exact (hyx (Or.inl h2)).elim
          rcases lt_trichotomy (eFin x) (eFin y) with h1 | hEq | h2
          · exact (hxy (Or.inr ⟨hidxEq, h1⟩)).elim
          · exact eFin.injective hEq
          · exact (hyx (Or.inr ⟨hidxEq.symm, h2⟩)).elim }
    refine ⟨r, hr, {u : V | Odd ((idx u).val + 1)}, fun u v huv hru ↦ ?_⟩
    have hle : idx u ≤ idx v := by
      rcases hru with h1 | ⟨h1, -⟩
      · exact le_of_lt h1
      · exact le_of_eq h1
    have h := hpart huv (hidx_mem u) (hidx_mem v)
    rw [min_eq_left hle] at h
    exact h

/-- Empty-part simplification (`main.tex:168`): if an ordered partition $A_1, \ldots, A_{2m}$ has
an interior empty part $A_k = \emptyset$ ($0 < k$ and $k + 1 < 2m$), merging $A_{k-1}, A_k, A_{k+1}$
into $A_{k-1} \cup A_{k+1}$ yields an ordered partition of size `2 * (m - 1)` defining the exact
same edge set. -/
theorem orderedPartition_merge_empty {m : ℕ} {A : Fin (2 * (m + 1)) → Set V}
    (hA : IsOrderedPartition A) {k : Fin (2 * (m + 1))} (hk_pos : 0 < k.val)
    (hk_lt : k.val + 1 < 2 * (m + 1)) (hempty : A k = ∅) :
    ∃ A' : Fin (2 * m) → Set V, IsOrderedPartition A' ∧
      ∀ ⦃u v : V⦄ ⦃i j : Fin (2 * (m + 1))⦄ ⦃i' j' : Fin (2 * m)⦄,
        u ∈ A i → v ∈ A j → u ∈ A' i' → v ∈ A' j' →
        (Odd ((min i j).val + 1) ↔ Odd ((min i' j').val + 1)) := by
  have hAdisj : Pairwise fun i j ↦ Disjoint (A i) (A j) := (isOrderedPartition_iff.mp hA).1
  let A' : Fin (2 * m) → Set V := fun t ↦
    if ht : t.val < k.val - 1 then A ⟨t.val, by omega⟩
    else if t.val = k.val - 1 then A ⟨k.val - 1, by omega⟩ ∪ A ⟨k.val + 1, hk_lt⟩
    else A ⟨t.val + 2, by omega⟩
  have hmemA' : ∀ (u : V) (i : Fin (2 * (m + 1))), u ∈ A i →
      ∃ t : Fin (2 * m), u ∈ A' t ∧
        (i.val < k.val - 1 → t.val = i.val) ∧
        (i.val = k.val - 1 ∨ i.val = k.val + 1 → t.val = k.val - 1) ∧
        (k.val + 1 < i.val → t.val = i.val - 2) := by
    intro u i hui
    have hik : i ≠ k := fun h ↦ by
      subst h
      rw [hempty] at hui
      exact hui
    have hikVal : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
    by_cases h1 : i.val < k.val - 1
    · refine ⟨⟨i.val, by omega⟩, ?_, fun _ ↦ rfl, fun h ↦ by omega, fun h ↦ by omega⟩
      dsimp only [A']
      split_ifs
      exact hui
    · by_cases h2 : i.val = k.val - 1 ∨ i.val = k.val + 1
      · refine ⟨⟨k.val - 1, by omega⟩, ?_, fun h ↦ by omega, fun _ ↦ rfl, fun h ↦ by omega⟩
        dsimp only [A']
        split_ifs with ha hb
        · omega
        · rcases h2 with h2a | h2b
          · exact Or.inl (by convert hui using 2; exact Fin.ext h2a.symm)
          · exact Or.inr (by convert hui using 2; exact Fin.ext h2b.symm)
        · omega
      · have h3 : k.val + 1 < i.val := by omega
        refine ⟨⟨i.val - 2, by omega⟩, ?_, fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ rfl⟩
        dsimp only [A']
        split_ifs with ha hb
        · omega
        · omega
        · have heq : (⟨i.val - 2 + 2, by omega⟩ : Fin (2 * (m + 1))) = i :=
            Fin.ext (by dsimp only; omega)
          exact heq.symm ▸ hui
  have hpartA' : IsOrderedPartition A' := by
    rw [isOrderedPartition_iff]
    constructor
    · intro t₁ t₂ hne
      rw [Set.disjoint_left]
      intro u hu1 hu2
      have hdisj : ∀ a b : Fin (2 * (m + 1)), a.val ≠ b.val → u ∈ A a → u ∈ A b → False :=
        fun a b hab ha hb ↦ Set.disjoint_left.mp (hAdisj (fun h ↦ hab (congrArg Fin.val h))) ha hb
      have hneVal : t₁.val ≠ t₂.val := fun h ↦ hne (Fin.ext h)
      dsimp only [A'] at hu1 hu2
      split_ifs at hu1 hu2
      · exact hdisj _ _ (by dsimp only; omega) hu1 hu2
      · rcases hu2 with hu2a | hu2b
        · exact hdisj _ _ (by dsimp only; omega) hu1 hu2a
        · exact hdisj _ _ (by dsimp only; omega) hu1 hu2b
      · exact hdisj _ _ (by dsimp only; omega) hu1 hu2
      · rcases hu1 with hu1a | hu1b
        · exact hdisj _ _ (by dsimp only; omega) hu1a hu2
        · exact hdisj _ _ (by dsimp only; omega) hu1b hu2
      · exact hneVal (by omega)
      · rcases hu1 with hu1a | hu1b
        · exact hdisj _ _ (by dsimp only; omega) hu1a hu2
        · exact hdisj _ _ (by dsimp only; omega) hu1b hu2
      · exact hdisj _ _ (by dsimp only; omega) hu1 hu2
      · rcases hu2 with hu2a | hu2b
        · exact hdisj _ _ (by dsimp only; omega) hu1 hu2a
        · exact hdisj _ _ (by dsimp only; omega) hu1 hu2b
      · exact hdisj _ _ (by dsimp only; omega) hu1 hu2
    · ext u
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨i, hi, -⟩ := existsUnique_mem_of_isOrderedPartition hA u
      obtain ⟨t, ht, -⟩ := hmemA' u i hi
      exact ⟨t, ht⟩
  refine ⟨A', hpartA', fun u v i j i' j' hui hvj hui' hvj' ↦ ?_⟩
  obtain ⟨ti, hti, hi1, hi2, hi3⟩ := hmemA' u i hui
  obtain ⟨tj, htj, hj1, hj2, hj3⟩ := hmemA' v j hvj
  have heqi : i' = ti := (existsUnique_mem_of_isOrderedPartition hpartA' u).unique hui' hti
  have heqj : j' = tj := (existsUnique_mem_of_isOrderedPartition hpartA' v).unique hvj' htj
  rw [heqi, heqj]
  have hik : i.val ≠ k.val := fun h ↦ by
    have : i = k := Fin.ext h
    subst this; rw [hempty] at hui; exact hui
  have hjk : j.val ≠ k.val := fun h ↦ by
    have : j = k := Fin.ext h
    subst this; rw [hempty] at hvj; exact hvj
  have hpar : ∀ (x : Fin (2 * (m + 1))) (tx : Fin (2 * m)),
      x.val ≠ k.val →
      (x.val < k.val - 1 → tx.val = x.val) →
      (x.val = k.val - 1 ∨ x.val = k.val + 1 → tx.val = k.val - 1) →
      (k.val + 1 < x.val → tx.val = x.val - 2) →
      tx.val % 2 = x.val % 2 := by
    intro x tx hxk h1 h2 h3
    by_cases ha : x.val < k.val - 1
    · rw [h1 ha]
    · by_cases hb : x.val = k.val - 1 ∨ x.val = k.val + 1
      · rw [h2 hb]; omega
      · rw [h3 (by omega)]; omega
  have hmono : ∀ (a b : Fin (2 * (m + 1))) (ta tb : Fin (2 * m)),
      a.val ≠ k.val → b.val ≠ k.val →
      (a.val < k.val - 1 → ta.val = a.val) →
      (a.val = k.val - 1 ∨ a.val = k.val + 1 → ta.val = k.val - 1) →
      (k.val + 1 < a.val → ta.val = a.val - 2) →
      (b.val < k.val - 1 → tb.val = b.val) →
      (b.val = k.val - 1 ∨ b.val = k.val + 1 → tb.val = k.val - 1) →
      (k.val + 1 < b.val → tb.val = b.val - 2) →
      a ≤ b → ta ≤ tb := by
    intro a b ta tb hak hbk ha1 ha2 ha3 hb1 hb2 hb3 hab
    change ta.val ≤ tb.val
    change a.val ≤ b.val at hab
    by_cases hA1 : a.val < k.val - 1
    · rw [ha1 hA1]
      by_cases hB1 : b.val < k.val - 1
      · rw [hb1 hB1]; omega
      · by_cases hB2 : b.val = k.val - 1 ∨ b.val = k.val + 1
        · rw [hb2 hB2]; omega
        · rw [hb3 (by omega)]; omega
    · by_cases hA2 : a.val = k.val - 1 ∨ a.val = k.val + 1
      · rw [ha2 hA2]
        by_cases hB2 : b.val = k.val - 1 ∨ b.val = k.val + 1
        · rw [hb2 hB2]
        · rw [hb3 (by omega)]; omega
      · rw [ha3 (by omega), hb3 (by omega)]; omega
  rcases le_total i j with hij | hji
  · have htij : ti ≤ tj := hmono i j ti tj hik hjk hi1 hi2 hi3 hj1 hj2 hj3 hij
    rw [min_eq_left hij, min_eq_left htij, Nat.odd_iff, Nat.odd_iff]
    have hp := hpar i ti hik hi1 hi2 hi3
    omega
  · have htji : tj ≤ ti := hmono j i tj ti hjk hik hj1 hj2 hj3 hi1 hi2 hi3 hji
    rw [min_eq_right hji, min_eq_right htji, Nat.odd_iff, Nat.odd_iff]
    have hp := hpar j tj hjk hj1 hj2 hj3
    omega

end OrderedPartition

/-! ### 3. Figure 1 Example (`fig:3-2`, `main.tex:113-131`) -/

section FigureOne

/-- The 6-vertex graph of Figure 1 (`fig:3-2`, `main.tex:113-131`) on `Fin 6`
(`a=0, b=1, c=2, d=3, e=4, f=5`), formed by two triangles `{0,1,5}` and `{2,3,4}` joined by the
bridge `1-2`. -/
@[expose]
def figOneGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2)
  symm.symm u v h := by
    fin_cases u <;> fin_cases v <;> simp_all
  loopless.irrefl u h := by
    fin_cases u <;> simp at h

/-- Decidable adjacency for `figOneGraph`. -/
instance instDecidableRelFigOneGraphAdj : DecidableRel figOneGraph.Adj := fun u v ↦ by
  change Decidable ((u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2))
  infer_instance

/-- The unique perfect matching `{af, bc, de}` of `figOneGraph`. -/
def figOneMatching : Set (Sym2 (Fin 6)) :=
  {s(0, 5), s(1, 2), s(3, 4)}

/-- The edge set `{af, bc, de}` in Figure 1 admits the alternating walk `(a,b,c,d,e,c,b,f,a)` and
is therefore not keepable (`fig:3-2`, `main.tex:129`). -/
theorem not_isKeepable_figOneMatching : ¬ IsKeepable figOneGraph figOneMatching := by
  have hsub : figOneMatching ⊆ figOneGraph.edgeSet := by
    intro e he
    simp only [figOneMatching, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl <;> decide
  rw [isKeepable_iff_not_hasAlternatingWalk hsub]
  push Not
  rw [hasAlternatingWalk_iff]
  let w : figOneGraph.Walk (0 : Fin 6) 0 :=
    Walk.cons (by decide : figOneGraph.Adj 0 1) <|
    Walk.cons (by decide : figOneGraph.Adj 1 2) <|
    Walk.cons (by decide : figOneGraph.Adj 2 3) <|
    Walk.cons (by decide : figOneGraph.Adj 3 4) <|
    Walk.cons (by decide : figOneGraph.Adj 4 2) <|
    Walk.cons (by decide : figOneGraph.Adj 2 1) <|
    Walk.cons (by decide : figOneGraph.Adj 1 5) <|
    Walk.cons (by decide : figOneGraph.Adj 5 0) .nil
  refine ⟨0, w, isAlternatingWalk_iff.mpr ⟨by decide, ⟨4, rfl⟩, fun i hi ↦ ?_⟩⟩
  have hlt : i < 8 := by simpa [w] using hi
  interval_cases i <;>
    simp only [w, Walk.edges_cons, Walk.edges_nil, List.getElem_cons_zero,
      List.getElem_cons_succ, figOneMatching, Set.mem_insert_iff, Set.mem_singleton_iff] <;>
    decide

/-- The matching number of `figOneGraph` is `3`. -/
theorem matchingNumber_figOneGraph : matchingNumber figOneGraph = 3 := by
  apply le_antisymm
  · have h := two_mul_matchingNumber_le_card figOneGraph
    simp only [Fintype.card_fin] at h
    omega
  · let M : figOneGraph.Subgraph :=
      { verts := Set.univ
        Adj := fun u v ↦
          (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 0) ∨
          (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
          (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)
        adj_sub := fun h ↦ by rcases h with h | h | h | h | h | h <;> simp_all [figOneGraph]
        edge_vert := fun _ ↦ Set.mem_univ _
        symm.symm := fun _ _ h ↦ by rcases h with h | h | h | h | h | h <;> tauto }
    have hM : M.IsMatching := by
      intro u _
      fin_cases u
      · exact ⟨5, by simp [M], fun y hy ↦ by fin_cases y <;> simp [M] at hy ⊢⟩
      · exact ⟨2, by simp [M], fun y hy ↦ by fin_cases y <;> simp [M] at hy ⊢⟩
      · exact ⟨1, by simp [M], fun y hy ↦ by fin_cases y <;> simp [M] at hy ⊢⟩
      · exact ⟨4, by simp [M], fun y hy ↦ by fin_cases y <;> simp [M] at hy ⊢⟩
      · exact ⟨3, by simp [M], fun y hy ↦ by fin_cases y <;> simp [M] at hy ⊢⟩
      · exact ⟨0, by simp [M], fun y hy ↦ by fin_cases y <;> simp [M] at hy ⊢⟩
    have hcard : M.edgeSet.ncard = 3 := by
      have h2 := two_mul_ncard_edgeSet_eq_ncard_verts hM
      have hv : M.verts.ncard = 6 := by simp [M]
      omega
    exact hcard ▸ ncard_edgeSet_le_matchingNumber hM

private lemma figOneGraph_exists_maximal_le_two_of_edge {p : Fin 6 → ℝ}
    (h1 : p 0 + p 5 ≤ 1) (h2 : p 3 + p 4 ≤ 1)
    (he : p 0 + p 1 ≤ 1 ∨ p 1 + p 5 ≤ 1 ∨ p 2 + p 3 ≤ 1 ∨ p 2 + p 4 ≤ 1) :
    minmaxMatchingSize (priceSubgraph figOneGraph p) ≤ 2 := by
  have mkPair : ∀ (a b c d : Fin 6), a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      (priceSubgraph figOneGraph p).Adj a b → (priceSubgraph figOneGraph p).Adj c d →
      (∀ x y : Fin 6, x ∉ ({a, b, c, d} : Set (Fin 6)) → y ∉ ({a, b, c, d} : Set (Fin 6)) →
        ¬ figOneGraph.Adj x y) →
      minmaxMatchingSize (priceSubgraph figOneGraph p) ≤ 2 := by
    intro a b c d hab hcd hac had hbc hbd hAB hCD hno
    let M : (priceSubgraph figOneGraph p).Subgraph :=
      { verts := {a, b, c, d}
        Adj := fun u v ↦ (u = a ∧ v = b) ∨ (u = b ∧ v = a) ∨ (u = c ∧ v = d) ∨ (u = d ∧ v = c)
        adj_sub := fun h ↦ by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hAB
          · exact hAB.symm
          · exact hCD
          · exact hCD.symm
        edge_vert := fun h ↦ by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        symm.symm := fun _ _ h ↦ by tauto }
    have hM : M.IsMatching := by
      intro u hu
      simp only [M, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · refine ⟨b, Or.inl ⟨rfl, rfl⟩, fun y hy ↦ ?_⟩
        rcases hy with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · rfl
        · exact (hab h).elim
        · exact (hac h).elim
        · exact (had h).elim
      · refine ⟨a, Or.inr (Or.inl ⟨rfl, rfl⟩), fun y hy ↦ ?_⟩
        rcases hy with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact (hab h.symm).elim
        · rfl
        · exact (hbc h).elim
        · exact (hbd h).elim
      · refine ⟨d, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun y hy ↦ ?_⟩
        rcases hy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · exact (hac h.symm).elim
        · exact (hbc h.symm).elim
        · rfl
        · exact (hcd h).elim
      · refine ⟨c, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), fun y hy ↦ ?_⟩
        rcases hy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
        · exact (had h.symm).elim
        · exact (hbd h.symm).elim
        · exact (hcd h.symm).elim
        · rfl
    have hMax : IsMaximalMatching M := by
      rw [isMaximalMatching_iff]
      refine ⟨hM, fun u v huv ↦ ?_⟩
      by_contra hcov
      push Not at hcov
      exact hno u v hcov.1 hcov.2 (priceSubgraph_adj.mp huv).1
    have hcard : M.edgeSet.ncard = 2 := by
      have h2 := two_mul_ncard_edgeSet_eq_ncard_verts hM
      have hv : M.verts.ncard = 4 := by
        change ({a, b, c, d} : Set (Fin 6)).ncard = 4
        have hfin : ({a, b, c, d} : Finset (Fin 6)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hcd]
          · simp [hbc, hbd]
          · simp [hab, hac, had]
        simpa using (Set.ncard_coe_finset ({a, b, c, d} : Finset (Fin 6))).trans hfin
      omega
    exact hcard ▸ minmaxMatchingSize_le_ncard_edgeSet hMax
  rcases he with h01 | h15 | h23 | h24
  · exact mkPair 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (priceSubgraph_adj.mpr ⟨by decide, h01⟩) (priceSubgraph_adj.mpr ⟨by decide, h2⟩)
      fun x y hx hy ↦ (by decide : ∀ a b : Fin 6,
        a ∉ ({0, 1, 3, 4} : Finset (Fin 6)) → b ∉ ({0, 1, 3, 4} : Finset (Fin 6)) →
          ¬ figOneGraph.Adj a b) x y (by simpa using hx) (by simpa using hy)
  · exact mkPair 1 5 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (priceSubgraph_adj.mpr ⟨by decide, h15⟩) (priceSubgraph_adj.mpr ⟨by decide, h2⟩)
      fun x y hx hy ↦ (by decide : ∀ a b : Fin 6,
        a ∉ ({1, 5, 3, 4} : Finset (Fin 6)) → b ∉ ({1, 5, 3, 4} : Finset (Fin 6)) →
          ¬ figOneGraph.Adj a b) x y (by simpa using hx) (by simpa using hy)
  · exact mkPair 0 5 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (priceSubgraph_adj.mpr ⟨by decide, h1⟩) (priceSubgraph_adj.mpr ⟨by decide, h23⟩)
      fun x y hx hy ↦ (by decide : ∀ a b : Fin 6,
        a ∉ ({0, 5, 2, 3} : Finset (Fin 6)) → b ∉ ({0, 5, 2, 3} : Finset (Fin 6)) →
          ¬ figOneGraph.Adj a b) x y (by simpa using hx) (by simpa using hy)
  · exact mkPair 0 5 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (priceSubgraph_adj.mpr ⟨by decide, h1⟩) (priceSubgraph_adj.mpr ⟨by decide, h24⟩)
      fun x y hx hy ↦ (by decide : ∀ a b : Fin 6,
        a ∉ ({0, 5, 2, 4} : Finset (Fin 6)) → b ∉ ({0, 5, 2, 4} : Finset (Fin 6)) →
          ¬ figOneGraph.Adj a b) x y (by simpa using hx) (by simpa using hy)

/-- Under any real vertex pricing `p` of `figOneGraph`, the minmax matching size of the induced
subgraph is at most `2` (`fig:3-2`, `main.tex:129`). -/
theorem figOneGraph_minmax_le_two (p : Fin 6 → ℝ) :
    minmaxMatchingSize (priceSubgraph figOneGraph p) ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨M, hM, hcard⟩ := exists_isMinmaxMatching (priceSubgraph figOneGraph p)
  have hMmatch : M.IsMatching := hM.isMaximalMatching.isMatching
  have hM3 : M.edgeSet.ncard = 3 := by
    have hle := (minmaxMatchingSize_le_matchingNumber (priceSubgraph figOneGraph p)).trans
      (matchingNumber_mono (priceSubgraph_le figOneGraph p))
    rw [matchingNumber_figOneGraph] at hle
    omega
  have hV6 : M.verts.ncard = 6 := by
    rw [← two_mul_ncard_edgeSet_eq_ncard_verts hMmatch, hM3]
  have hVuniv : M.verts = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [hV6, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h05 : M.Adj 0 5 := by
    obtain ⟨w, hw⟩ := exists_adj_of_isMatching hMmatch (hVuniv ▸ Set.mem_univ (0 : Fin 6))
    have h0w : figOneGraph.Adj 0 w := (priceSubgraph_adj.mp (M.adj_sub hw)).1
    fin_cases w
    · exact (figOneGraph.loopless.irrefl 0 h0w).elim
    · obtain ⟨u, hu⟩ := exists_adj_of_isMatching hMmatch (hVuniv ▸ Set.mem_univ (5 : Fin 6))
      have h5u : figOneGraph.Adj 5 u := (priceSubgraph_adj.mp (M.adj_sub hu)).1
      fin_cases u
      · have : (1 : Fin 6) = 5 := hMmatch.eq_of_adj_left hw hu.symm
        exact ((by decide : (1 : Fin 6) ≠ 5) this).elim
      · have : (0 : Fin 6) = 5 := hMmatch.eq_of_adj_left hw.symm hu.symm
        exact ((by decide : (0 : Fin 6) ≠ 5) this).elim
      all_goals exact ((by decide : ¬ figOneGraph.Adj 5 _) h5u).elim
    · exact ((by decide : ¬ figOneGraph.Adj 0 2) h0w).elim
    · exact ((by decide : ¬ figOneGraph.Adj 0 3) h0w).elim
    · exact ((by decide : ¬ figOneGraph.Adj 0 4) h0w).elim
    · exact hw
  have h34 : M.Adj 3 4 := by
    obtain ⟨w, hw⟩ := exists_adj_of_isMatching hMmatch (hVuniv ▸ Set.mem_univ (3 : Fin 6))
    have h3w : figOneGraph.Adj 3 w := (priceSubgraph_adj.mp (M.adj_sub hw)).1
    fin_cases w
    · exact ((by decide : ¬ figOneGraph.Adj 3 0) h3w).elim
    · exact ((by decide : ¬ figOneGraph.Adj 3 1) h3w).elim
    · obtain ⟨u, hu⟩ := exists_adj_of_isMatching hMmatch (hVuniv ▸ Set.mem_univ (4 : Fin 6))
      have h4u : figOneGraph.Adj 4 u := (priceSubgraph_adj.mp (M.adj_sub hu)).1
      fin_cases u
      · exact ((by decide : ¬ figOneGraph.Adj 4 0) h4u).elim
      · exact ((by decide : ¬ figOneGraph.Adj 4 1) h4u).elim
      · have : (3 : Fin 6) = 4 := hMmatch.eq_of_adj_left hw.symm hu.symm
        exact ((by decide : (3 : Fin 6) ≠ 4) this).elim
      · have : (2 : Fin 6) = 4 := hMmatch.eq_of_adj_left hw hu.symm
        exact ((by decide : (2 : Fin 6) ≠ 4) this).elim
      · exact (figOneGraph.loopless.irrefl 4 h4u).elim
      · exact ((by decide : ¬ figOneGraph.Adj 4 5) h4u).elim
    · exact (figOneGraph.loopless.irrefl 3 h3w).elim
    · exact hw
    · exact ((by decide : ¬ figOneGraph.Adj 3 5) h3w).elim
  have h12 : M.Adj 1 2 := by
    obtain ⟨w, hw⟩ := exists_adj_of_isMatching hMmatch (hVuniv ▸ Set.mem_univ (1 : Fin 6))
    have h1w : figOneGraph.Adj 1 w := (priceSubgraph_adj.mp (M.adj_sub hw)).1
    fin_cases w
    · have : (5 : Fin 6) = 1 := hMmatch.eq_of_adj_left h05 hw.symm
      exact ((by decide : (5 : Fin 6) ≠ 1) this).elim
    · exact (figOneGraph.loopless.irrefl 1 h1w).elim
    · exact hw
    · exact ((by decide : ¬ figOneGraph.Adj 1 3) h1w).elim
    · exact ((by decide : ¬ figOneGraph.Adj 1 4) h1w).elim
    · have : (0 : Fin 6) = 1 := hMmatch.eq_of_adj_left h05.symm hw.symm
      exact ((by decide : (0 : Fin 6) ≠ 1) this).elim
  have hp05 : p 0 + p 5 ≤ 1 := (priceSubgraph_adj.mp (M.adj_sub h05)).2
  have hp12 : p 1 + p 2 ≤ 1 := (priceSubgraph_adj.mp (M.adj_sub h12)).2
  have hp34 : p 3 + p 4 ≤ 1 := (priceSubgraph_adj.mp (M.adj_sub h34)).2
  have hno4 : ¬ (p 0 + p 1 ≤ 1 ∨ p 1 + p 5 ≤ 1 ∨ p 2 + p 3 ≤ 1 ∨ p 2 + p 4 ≤ 1) := by
    intro hor
    have hle2 := figOneGraph_exists_maximal_le_two_of_edge hp05 hp34 hor
    omega
  push Not at hno4
  linarith

/-- The minmax matching size of `figOneGraph` is `2`. -/
theorem minmaxMatchingSize_figOneGraph : minmaxMatchingSize figOneGraph = 2 := by
  apply le_antisymm
  · simpa [priceSubgraph_zero] using figOneGraph_minmax_le_two (fun _ ↦ 0)
  · have h := matchingNumber_le_two_mul_minmaxMatchingSize figOneGraph
    rw [matchingNumber_figOneGraph] at h
    omega

/-- The competitive ratio of `figOneGraph` is `2 / 3` (`fig:3-2`, `main.tex:129`). -/
theorem competitiveRatio_figOneGraph : competitiveRatio figOneGraph = 2 / 3 := by
  rw [competitiveRatio_eq_iff, matchingNumber_figOneGraph]
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩, fun p _ ↦ ?_⟩
  · simp [minmaxMatchingSize_figOneGraph]
  · have hle : (minmaxMatchingSize (priceSubgraph figOneGraph p) : ℝ) ≤ 2 := by
      exact_mod_cast figOneGraph_minmax_le_two p
    linarith

end FigureOne

end Papers.arxiv_2302_11902
