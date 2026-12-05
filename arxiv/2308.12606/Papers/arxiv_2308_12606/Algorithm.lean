module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piyush Kanti Bhunre, Tanmay Sen, Arijit
   Sarkar, "A Greedy Approach for Offering to Telecom Subscribers", arXiv:2308.12606 (v1),
   https://arxiv.org/abs/2308.12606. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12606.Problem
import Mathlib.Data.Nat.Log

/-!
# Greedy Offer Algorithm, Data Structures & Complexity (`arXiv:2308.12606v1`, Section 3.1–3.3)

This module formalizes Algorithm `GreedyOffer` (`AGO`), its $k$-priority-queue / root-list /
lookup-table invariant, its constraint feasibility guarantee, and its time and space complexity
bounds from Section 3.1–3.3 and Theorem 2 of Bhunre, Sen, and Sarkar (`arXiv:2308.12606v1`).

## Main declarations

- `availPairs`: set of valid `(subscriber, offerType)` pairs $(i, j) \in S \times \{j : n_j > 0\}$.
- `greedyChoice`: greedy selection of $(i, j) \in \mathrm{availPairs}(S, \mathrm{rem})$ maximizing
  $f_i(\delta_j)$.
- `greedyTraceAux` and `greedyTrace`: ordered list of greedy assignments produced by `GreedyOffer`.
- `traceToMatrix` and `greedyAssignment`: binary assignment matrix $X^{\mathrm{greedy}}$ induced by
  the greedy trace.
- `greedyAssignment_isFeasible`: proof that `GreedyOffer` satisfies all constraints of
  Eq. (2) (`main.tex` line 371).
- `greedyTrace_length`: exact iteration count $\min(n, K)$.
- `OfferQueueSystem` and `OfferQueueInvariant`: invariant for the $k$ max-priority queues
  $Q_1, \dots, Q_k$, root array $L$, and $n \times k$ lookup table $T$ (Figure 1).
- `initOfferQueueSystem_invariant`, `findMaxOfMax_eq_global_max`, and `offerQueue_step_invariant`:
  initialization, root-list lookup correctness, and queue deletion invariant preservation.
- `greedyTotalOps_bound` and `greedySpaceCells_bound`: $O(k n \log n)$ operation bound and
  $O(k n)$ space bound (Section 3.3).

## Source correspondence

- `main.tex` lines 258–386 (Section 3, Figure 1, Section 3.3).
- `main.tex` lines 450–454 (complexity statement of Theorem 2).
-/

public section

namespace Papers.arxiv_2308_12606

open scoped BigOperators

section GreedyExecution

variable {ι κ : Type*}

/-- Available `(subscriber, offerType)` pairs $(i, j)$ with $i \in S$ and remaining capacity
$\mathrm{rem}(j) > 0$. -/
def availPairs [Fintype κ]
    (S : Finset ι) (rem : κ → ℕ) : Finset (ι × κ) :=
  S ×ˢ (Finset.univ.filter fun j => 0 < rem j)

lemma mem_availPairs [Fintype κ]
    {S : Finset ι} {rem : κ → ℕ} {q : ι × κ} :
    q ∈ availPairs S rem ↔ q.1 ∈ S ∧ 0 < rem q.2 := by
  unfold availPairs
  simp

lemma availPairs_nonempty_iff [Fintype κ]
    {S : Finset ι} {rem : κ → ℕ} :
    (availPairs S rem).Nonempty ↔ S.Nonempty ∧ ∃ j, 0 < rem j := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨hq1, hq2⟩ := mem_availPairs.mp hq
    exact ⟨⟨q.1, hq1⟩, ⟨q.2, hq2⟩⟩
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨(i, j), mem_availPairs.mpr ⟨hi, hj⟩⟩

/-- Greedy selection step (`main.tex` lines 270–271, 353): selects an available pair
$(i, j) \in \mathrm{availPairs}(S, \mathrm{rem})$ maximizing $f_i(\delta_j)$. -/
noncomputable def greedyChoice [Fintype κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (S : Finset ι) (rem : κ → ℕ)
    (h : (availPairs S rem).Nonempty) : ι × κ :=
  Classical.choose
    (Finset.exists_max_image (availPairs S rem)
      (fun q => subscriberRevenue (α q.1) (γ q.1) (p q.1) (δ q.2)) h)

lemma greedyChoice_mem [Fintype κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (S : Finset ι) (rem : κ → ℕ)
    (h : (availPairs S rem).Nonempty) :
    greedyChoice α γ p δ S rem h ∈ availPairs S rem :=
  (Classical.choose_spec
    (Finset.exists_max_image (availPairs S rem)
      (fun q => subscriberRevenue (α q.1) (γ q.1) (p q.1) (δ q.2)) h)).1

lemma greedyChoice_fst_mem [Fintype κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (S : Finset ι) (rem : κ → ℕ)
    (h : (availPairs S rem).Nonempty) :
    (greedyChoice α γ p δ S rem h).1 ∈ S :=
  (mem_availPairs.mp (greedyChoice_mem α γ p δ S rem h)).1

lemma greedyChoice_snd_pos [Fintype κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (S : Finset ι) (rem : κ → ℕ)
    (h : (availPairs S rem).Nonempty) :
    0 < rem (greedyChoice α γ p δ S rem h).2 :=
  (mem_availPairs.mp (greedyChoice_mem α γ p δ S rem h)).2

lemma greedyChoice_max [Fintype κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (S : Finset ι) (rem : κ → ℕ)
    (h : (availPairs S rem).Nonempty) {q : ι × κ} (hq : q ∈ availPairs S rem) :
    subscriberRevenue (α q.1) (γ q.1) (p q.1) (δ q.2) ≤
      subscriberRevenue (α (greedyChoice α γ p δ S rem h).1)
        (γ (greedyChoice α γ p δ S rem h).1)
        (p (greedyChoice α γ p δ S rem h).1)
        (δ (greedyChoice α γ p δ S rem h).2) :=
  (Classical.choose_spec
    (Finset.exists_max_image (availPairs S rem)
      (fun r => subscriberRevenue (α r.1) (γ r.1) (p r.1) (δ r.2)) h)).2 q hq

/-- Recursive execution trace of `GreedyOffer` for `fuel` steps starting from active subscribers $S$
and remaining offer counts `rem`. -/
noncomputable def greedyTraceAux [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) : ℕ → Finset ι → (κ → ℕ) → List (ι × κ)
  | 0, _, _ => []
  | fuel + 1, S, rem =>
    if h : (availPairs S rem).Nonempty then
      let c := greedyChoice α γ p δ S rem h
      c :: greedyTraceAux α γ p δ fuel (S.erase c.1) (Function.update rem c.2 (rem c.2 - 1))
    else
      []

@[simp]
lemma greedyTraceAux_zero [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (S : Finset ι) (rem : κ → ℕ) :
    greedyTraceAux α γ p δ 0 S rem = [] := by
  unfold greedyTraceAux; rfl

lemma greedyTraceAux_succ [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (fuel : ℕ) (S : Finset ι) (rem : κ → ℕ) :
    greedyTraceAux α γ p δ (fuel + 1) S rem =
      if h : (availPairs S rem).Nonempty then
        let c := greedyChoice α γ p δ S rem h
        c :: greedyTraceAux α γ p δ fuel (S.erase c.1) (Function.update rem c.2 (rem c.2 - 1))
      else
        [] := by
  conv_lhs => unfold greedyTraceAux

/-- Full greedy assignment trace produced by Algorithm `GreedyOffer` (`main.tex` lines 345–368). -/
noncomputable def greedyTrace [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (cap : κ → ℕ) : List (ι × κ) :=
  greedyTraceAux α γ p δ (Fintype.card ι) Finset.univ cap

lemma greedyTrace_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (cap : κ → ℕ) :
    greedyTrace α γ p δ cap = greedyTraceAux α γ p δ (Fintype.card ι) Finset.univ cap := by
  unfold greedyTrace; rfl

/-- Convert an assignment trace `tr : List (ι × κ)` into a binary matrix
$X \in \mathbb{N}^{\iota \times \kappa}$ with $X_{i,j} = 1$ iff $(i, j) \in \mathrm{tr}$. -/
def traceToMatrix [DecidableEq ι] [DecidableEq κ] (tr : List (ι × κ)) : Matrix ι κ ℕ :=
  Matrix.of fun i j => if (i, j) ∈ tr then 1 else 0

lemma traceToMatrix_apply [DecidableEq ι] [DecidableEq κ]
    (tr : List (ι × κ)) (i : ι) (j : κ) :
    traceToMatrix tr i j = if (i, j) ∈ tr then 1 else 0 := by
  unfold traceToMatrix; rfl

/-- Binary assignment matrix $X^{\mathrm{greedy}}$ returned by Algorithm `GreedyOffer`. -/
noncomputable def greedyAssignment [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (cap : κ → ℕ) : Matrix ι κ ℕ :=
  traceToMatrix (greedyTrace α γ p δ cap)

lemma greedyAssignment_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (cap : κ → ℕ) :
    greedyAssignment α γ p δ cap = traceToMatrix (greedyTrace α γ p δ cap) := by
  unfold greedyAssignment; rfl

lemma greedyTraceAux_fst_mem_and_nodup [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) :
    ∀ (fuel : ℕ) (S : Finset ι) (rem : κ → ℕ),
      (∀ q ∈ greedyTraceAux α γ p δ fuel S rem, q.1 ∈ S) ∧
      ((greedyTraceAux α γ p δ fuel S rem).map Prod.fst).Nodup
  | 0, _, _ => by simp [greedyTraceAux]
  | fuel + 1, S, rem => by
    unfold greedyTraceAux
    split_ifs with h
    · set c := greedyChoice α γ p δ S rem h
      obtain ⟨hsub, hnodup⟩ :=
        greedyTraceAux_fst_mem_and_nodup α γ p δ fuel (S.erase c.1)
          (Function.update rem c.2 (rem c.2 - 1))
      refine ⟨?_, ?_⟩
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact greedyChoice_fst_mem α γ p δ S rem h
        · exact Finset.mem_of_mem_erase (hsub q hq)
      · simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, hnodup⟩
        rintro ⟨q, hq, hqc⟩
        have hmem := hsub q hq
        rw [hqc] at hmem
        exact Finset.notMem_erase c.1 S hmem
    · simp

lemma greedyTraceAux_count_snd_le [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) :
    ∀ (fuel : ℕ) (S : Finset ι) (rem : κ → ℕ) (j : κ),
      ((greedyTraceAux α γ p δ fuel S rem).filter (fun q => decide (q.2 = j))).length ≤ rem j
  | 0, _, _, _ => by simp [greedyTraceAux]
  | fuel + 1, S, rem, j => by
    unfold greedyTraceAux
    split_ifs with h
    · set c := greedyChoice α γ p δ S rem h
      have ih :=
        greedyTraceAux_count_snd_le α γ p δ fuel (S.erase c.1)
          (Function.update rem c.2 (rem c.2 - 1)) j
      simp only [List.filter_cons]
      by_cases hcj : c.2 = j
      · simp only [hcj, decide_true, ↓reduceIte, List.length_cons]
        rw [hcj, Function.update_self] at ih
        have hpos : 0 < rem j := hcj ▸ greedyChoice_snd_pos α γ p δ S rem h
        omega
      · simp only [hcj, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [Function.update_of_ne (Ne.symm hcj)] at ih
        exact ih
    · simp

private lemma traceToMatrix_row_sum_le_one [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    ∀ (tr : List (ι × κ)), (tr.map Prod.fst).Nodup → ∀ i : ι, ∑ j, traceToMatrix tr i j ≤ 1
  | [], _, i => by simp [traceToMatrix_apply]
  | (i', j') :: rest, hnodup, i => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    obtain ⟨hnotmem, hnodup'⟩ := hnodup
    by_cases hii' : i = i'
    · subst hii'
      have hrow : ∀ j, traceToMatrix ((i, j') :: rest) i j = if j = j' then 1 else 0 := by
        intro j
        rw [traceToMatrix_apply]
        simp only [List.mem_cons, Prod.mk.injEq, true_and]
        by_cases hjj' : j = j'
        · simp [hjj']
        · have hnot : (i, j) ∉ rest := fun hm => hnotmem ⟨(i, j), hm, rfl⟩
          simp [hjj', hnot]
      simp [hrow]
    · have hrow : ∀ j, traceToMatrix ((i', j') :: rest) i j = traceToMatrix rest i j := by
        intro j
        rw [traceToMatrix_apply, traceToMatrix_apply]
        simp [hii']
      simp only [hrow]
      exact traceToMatrix_row_sum_le_one rest hnodup' i

private lemma traceToMatrix_col_sum_le [Fintype ι] [DecidableEq ι] [DecidableEq κ] :
    ∀ (tr : List (ι × κ)) (j : κ),
      ∑ i, traceToMatrix tr i j ≤ (tr.filter (fun q => decide (q.2 = j))).length
  | [], j => by simp [traceToMatrix_apply]
  | (i', j') :: rest, j => by
    have ih := traceToMatrix_col_sum_le rest j
    have hpt : ∀ i,
        traceToMatrix ((i', j') :: rest) i j ≤
          traceToMatrix rest i j + (if i = i' ∧ j = j' then 1 else 0) := by
      intro i
      rw [traceToMatrix_apply, traceToMatrix_apply]
      simp only [List.mem_cons, Prod.mk.injEq]
      by_cases hmem : (i, j) ∈ rest <;> by_cases heq : i = i' ∧ j = j' <;> simp [hmem, heq]
    have hsum :
        ∑ i : ι, (if i = i' ∧ j = j' then (1 : ℕ) else 0) = if j' = j then 1 else 0 := by
      by_cases hjj' : j' = j
      · subst hjj'
        simp
      · have hne : j ≠ j' := Ne.symm hjj'
        simp [hjj', hne]
    calc
      ∑ i, traceToMatrix ((i', j') :: rest) i j
          ≤ ∑ i, (traceToMatrix rest i j + if i = i' ∧ j = j' then 1 else 0) :=
        Finset.sum_le_sum fun i _ => hpt i
      _ = (∑ i, traceToMatrix rest i j) + ∑ i, (if i = i' ∧ j = j' then 1 else 0) :=
        Finset.sum_add_distrib
      _ ≤ (rest.filter (fun q => decide (q.2 = j))).length + (if j' = j then 1 else 0) := by
        rw [hsum]; omega
      _ = (((i', j') :: rest).filter (fun q => decide (q.2 = j))).length := by
        simp only [List.filter_cons]
        by_cases hjj' : j' = j <;> simp [hjj']

/-- Any trace with distinct subscribers and offer counts within `cap` induces a feasible
binary assignment matrix. -/
theorem traceToMatrix_isFeasible [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (cap : κ → ℕ) (tr : List (ι × κ))
    (hnodup : (tr.map Prod.fst).Nodup)
    (hcap : ∀ j, (tr.filter (fun q => decide (q.2 = j))).length ≤ cap j) :
    IsFeasibleAssignment cap (traceToMatrix tr) := by
  rw [isFeasibleAssignment_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact traceToMatrix_row_sum_le_one tr hnodup i
  · intro j
    exact le_trans (traceToMatrix_col_sum_le tr j) (hcap j)
  · intro i j
    rw [traceToMatrix_apply]
    split_ifs <;> simp

/-- Exact number of greedy assignments made by `greedyTraceAux` when `S.card ≤ fuel`:
$\min(|S|, \sum_j \mathrm{rem}(j))$ (`main.tex` line 351). -/
theorem greedyTraceAux_length [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) :
    ∀ (fuel : ℕ) (S : Finset ι) (rem : κ → ℕ),
      S.card ≤ fuel →
        (greedyTraceAux α γ p δ fuel S rem).length = min S.card (totalOffers rem)
  | 0, S, rem, hcard => by
    have hS : S.card = 0 := Nat.eq_zero_of_le_zero hcard
    simp [greedyTraceAux, hS]
  | fuel + 1, S, rem, hcard => by
    unfold greedyTraceAux
    split_ifs with h
    · set c := greedyChoice α γ p δ S rem h
      have hc1 : c.1 ∈ S := greedyChoice_fst_mem α γ p δ S rem h
      have hc2 : 0 < rem c.2 := greedyChoice_snd_pos α γ p δ S rem h
      have hcard' : (S.erase c.1).card ≤ fuel := by
        rw [Finset.card_erase_of_mem hc1]
        omega
      have ih :=
        greedyTraceAux_length α γ p δ fuel (S.erase c.1)
          (Function.update rem c.2 (rem c.2 - 1)) hcard'
      have htot :
          totalOffers (Function.update rem c.2 (rem c.2 - 1)) = totalOffers rem - 1 := by
        rw [totalOffers_def, totalOffers_def]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c.2),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ c.2)]
        rw [Function.update_self]
        have hsum_eq :
            ∑ x ∈ Finset.univ.erase c.2, Function.update rem c.2 (rem c.2 - 1) x =
              ∑ x ∈ Finset.univ.erase c.2, rem x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          exact Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
        rw [hsum_eq]
        omega
      rw [List.length_cons, ih, Finset.card_erase_of_mem hc1, htot]
      have hScard_pos : 0 < S.card := Finset.card_pos.mpr ⟨c.1, hc1⟩
      have htot_pos : 0 < totalOffers rem := by
        rw [totalOffers_def]
        exact lt_of_lt_of_le hc2
          (Finset.single_le_sum (fun j _ => Nat.zero_le (rem j)) (Finset.mem_univ c.2))
      omega
    · rw [List.length_nil]
      rw [availPairs_nonempty_iff, not_and_or] at h
      rcases h with hS | hrem
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        simp [hS]
      · push Not at hrem
        have htot : totalOffers rem = 0 := by
          rw [totalOffers_def]
          exact Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hrem j)
        simp [htot]

/-- Exact number of iterations executed by `GreedyOffer`:
$\min(n, K)$ where $n = |\iota|$ and $K = \sum_j n_j$. -/
theorem greedyTrace_length [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (cap : κ → ℕ) :
    (greedyTrace α γ p δ cap).length = min (Fintype.card ι) (totalOffers cap) := by
  unfold greedyTrace
  have h := greedyTraceAux_length α γ p δ (Fintype.card ι) Finset.univ cap (by simp)
  simpa using h

/-- Constraint feasibility of `GreedyOffer` (`main.tex` line 371):
the binary matrix returned by `GreedyOffer` satisfies every constraint of Eq. (2). -/
theorem greedyAssignment_isFeasible [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (cap : κ → ℕ) :
    IsFeasibleAssignment cap (greedyAssignment α γ p δ cap) := by
  rw [greedyAssignment_def]
  exact traceToMatrix_isFeasible cap (greedyTrace α γ p δ cap)
    (greedyTraceAux_fst_mem_and_nodup α γ p δ (Fintype.card ι) Finset.univ cap).2
    (greedyTraceAux_count_snd_le α γ p δ (Fintype.card ι) Finset.univ cap)

end GreedyExecution

section DataStructuresAndComplexity

variable {ι κ : Type*}

/-- Abstract configuration of the $k$-priority-queue data structure (`main.tex` Section 3.1,
Figure 1): active subscribers `active`, remaining offer counts `rem`, priority queue
contents `queues`, root list `roots` ($L$), and membership lookup table `lookup` ($T$). -/
structure OfferQueueSystem (ι κ : Type*) where
  /-- Current unassigned subscribers $S$. -/
  active : Finset ι
  /-- Remaining offer counts $n_j$ per offer type $j$. -/
  rem : κ → ℕ
  /-- Active subscriber set stored in max-priority queue $Q_j$. -/
  queues : κ → Finset ι
  /-- Root list $L$ holding the max-priority subscriber of each non-empty queue $Q_j$. -/
  roots : κ → Option ι
  /-- Two-dimensional lookup table $T_{i,j}$ recording presence of subscriber $i$ in $Q_j$. -/
  lookup : ι → κ → Bool

/-- Structural invariant maintained across iterations of `GreedyOffer` (`main.tex` lines 288–368):
each positive-capacity queue $Q_j$ stores exactly the active subscribers $S$, empty queues are
deleted, $L[j]$ stores the maximum-revenue subscriber in $Q_j$, and $T_{i,j}$ tracks membership
in $Q_j$. -/
def OfferQueueInvariant (α γ p : ι → ℝ) (δ : κ → ℝ) (st : OfferQueueSystem ι κ) : Prop :=
  (∀ j, if 0 < st.rem j then st.queues j = st.active else st.queues j = ∅) ∧
  (∀ j, match st.roots j with
    | none => st.queues j = ∅
    | some i => i ∈ st.queues j ∧
        ∀ i' ∈ st.queues j,
          subscriberRevenue (α i') (γ i') (p i') (δ j) ≤
            subscriberRevenue (α i) (γ i) (p i) (δ j)) ∧
  (∀ i j, st.lookup i j = true ↔ i ∈ st.queues j)

/-- Initial configuration of the $k$-priority-queue data structure (`main.tex` lines 347–349)
with $S = \mathrm{univ}$, $\mathrm{rem} = \mathrm{cap}$, and $Q_j, L[j], T_{i,j}$ initialized. -/
noncomputable def initOfferQueueSystem [Fintype ι] [DecidableEq ι]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (cap : κ → ℕ) : OfferQueueSystem ι κ :=
  let queues₀ : κ → Finset ι := fun j => if 0 < cap j then Finset.univ else ∅
  let roots₀ : κ → Option ι := fun j =>
    if hne : (queues₀ j).Nonempty then
      some (Classical.choose
        (Finset.exists_max_image (queues₀ j)
          (fun i => subscriberRevenue (α i) (γ i) (p i) (δ j)) hne))
    else
      none
  let lookup₀ : ι → κ → Bool := fun i j => decide (i ∈ queues₀ j)
  ⟨Finset.univ, cap, queues₀, roots₀, lookup₀⟩

/-- Initialization (`main.tex` lines 347–349) establishes `OfferQueueInvariant`. -/
theorem initOfferQueueSystem_invariant [Fintype ι] [DecidableEq ι]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (cap : κ → ℕ) :
    OfferQueueInvariant α γ p δ (initOfferQueueSystem α γ p δ cap) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    unfold initOfferQueueSystem
    dsimp only
    split_ifs <;> rfl
  · intro j
    unfold initOfferQueueSystem
    dsimp only
    set Qj : Finset ι := if 0 < cap j then Finset.univ else ∅
    by_cases hne : Qj.Nonempty
    · rw [dite_eq_left hne]
      set spec := Classical.choose_spec
        (Finset.exists_max_image Qj
          (fun i => subscriberRevenue (α i) (γ i) (p i) (δ j)) hne)
      exact ⟨spec.1, spec.2⟩
    · rw [dite_eq_right hne]
      exact Finset.not_nonempty_iff_eq_empty.mp hne
  · intro i j
    unfold initOfferQueueSystem
    simp

/-- Correctness of `FindMaxOfMax` (`main.tex` line 353): under `OfferQueueInvariant`, any root
entry `(j₀, i₀)` maximizing $f_i(\delta_j)$ across the $k$ roots $L[1..k]$ achieves the global
maximum over all available `(subscriber, offerType)` pairs in
$\mathrm{availPairs}(S, \mathrm{rem})$. -/
theorem findMaxOfMax_eq_global_max [Fintype κ]
    {α γ p : ι → ℝ} {δ : κ → ℝ} {st : OfferQueueSystem ι κ}
    (hinv : OfferQueueInvariant α γ p δ st)
    {i₀ : ι} {j₀ : κ}
    (hmaxRoot : ∀ j i, st.roots j = some i →
      subscriberRevenue (α i) (γ i) (p i) (δ j) ≤
        subscriberRevenue (α i₀) (γ i₀) (p i₀) (δ j₀)) :
    ∀ q ∈ availPairs st.active st.rem,
      subscriberRevenue (α q.1) (γ q.1) (p q.1) (δ q.2) ≤
        subscriberRevenue (α i₀) (γ i₀) (p i₀) (δ j₀) := by
  intro q hq
  obtain ⟨hq1, hq2⟩ := mem_availPairs.mp hq
  have hq_queue : st.queues q.2 = st.active := by
    have h1 := hinv.1 q.2
    simp only [hq2, ↓reduceIte] at h1
    exact h1
  have hroot_q := hinv.2.1 q.2
  cases hopt : st.roots q.2 with
  | none =>
    rw [hopt] at hroot_q
    rw [hq_queue] at hroot_q
    rw [hroot_q] at hq1
    exact False.elim (Finset.notMem_empty q.1 hq1)
  | some r =>
    rw [hopt] at hroot_q
    have hq_in_r : q.1 ∈ st.queues q.2 := by rw [hq_queue]; exact hq1
    exact le_trans (hroot_q.2 q.1 hq_in_r) (hmaxRoot q.2 r hopt)

/-- One iteration update of `OfferQueueSystem` (`main.tex` lines 357–365): removes selected
subscriber $i_0$ from $S$ and all queues $Q_1, \dots, Q_k$, decrements $\mathrm{rem}(j_0)$,
deletes $Q_{j_0}$ if its count reaches $0$, and updates roots and lookup table. -/
noncomputable def offerQueueStep [DecidableEq ι] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (st : OfferQueueSystem ι κ) (i₀ : ι) (j₀ : κ) :
    OfferQueueSystem ι κ :=
  let active' := st.active.erase i₀
  let rem' := Function.update st.rem j₀ (st.rem j₀ - 1)
  let queues' : κ → Finset ι := fun j => if 0 < rem' j then active' else ∅
  let roots' : κ → Option ι := fun j =>
    if hne : (queues' j).Nonempty then
      some (Classical.choose
        (Finset.exists_max_image (queues' j)
          (fun i => subscriberRevenue (α i) (γ i) (p i) (δ j)) hne))
    else
      none
  let lookup' : ι → κ → Bool := fun i j => decide (i ∈ queues' j)
  ⟨active', rem', queues', roots', lookup'⟩

/-- The queue-system invariant is preserved by every step of `GreedyOffer`. -/
theorem offerQueue_step_invariant [DecidableEq ι] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (st : OfferQueueSystem ι κ) (i₀ : ι) (j₀ : κ) :
    OfferQueueInvariant α γ p δ (offerQueueStep α γ p δ st i₀ j₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    unfold offerQueueStep
    dsimp only
    split_ifs <;> rfl
  · intro j
    unfold offerQueueStep
    dsimp only
    set Qj : Finset ι :=
      if 0 < Function.update st.rem j₀ (st.rem j₀ - 1) j then st.active.erase i₀ else ∅
    by_cases hne : Qj.Nonempty
    · rw [dite_eq_left hne]
      set spec := Classical.choose_spec
        (Finset.exists_max_image Qj
          (fun i => subscriberRevenue (α i) (γ i) (p i) (δ j)) hne)
      exact ⟨spec.1, spec.2⟩
    · rw [dite_eq_right hne]
      exact Finset.not_nonempty_iff_eq_empty.mp hne
  · intro i j
    unfold offerQueueStep
    simp

/-- Heap construction operation count $O(kn)$ (`main.tex` line 377). -/
def heapConstructionOps (n k : ℕ) : ℕ :=
  k * n

/-- Per-iteration operation count $k + k \lceil \log_2(n + 1) \rceil$ for `FindMaxOfMax` ($O(k)$)
and deleting a subscriber from $k$ binary heaps ($O(k \log n)$, `main.tex` lines 353, 359). -/
def iterationOps (n k : ℕ) : ℕ :=
  k + k * Nat.clog 2 (n + 1)

/-- Total operation count of `GreedyOffer` over $m$ loop iterations. -/
def greedyTotalOps (n k m : ℕ) : ℕ :=
  heapConstructionOps n k + m * iterationOps n k

/-- Memory cell count $kn + k + nk$ for the $k$ binary heaps, root array $L$, and $n \times k$
lookup table $T$ (`main.tex` lines 315, 383–386). -/
def greedySpaceCells (n k : ℕ) : ℕ :=
  k * n + k + n * k

/-- General $O(k n \log n)$ operation bound (`main.tex` line 381 & Theorem 2) for
$m = \min(n, K)$ iterations. -/
theorem greedyTotalOps_bound (n k K : ℕ) :
    greedyTotalOps n k (min n K) ≤ k * n + n * (k + k * Nat.clog 2 (n + 1)) := by
  unfold greedyTotalOps heapConstructionOps iterationOps
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.min_le_left n K)) _

/-- Sharpened $O(k m \log n)$ operation bound when total offers $m = K \le n$
(`main.tex` line 380). -/
theorem greedyTotalOps_bound_when_offers_le {n k K : ℕ} (hKn : K ≤ n) :
    greedyTotalOps n k (min n K) = k * n + K * (k + k * Nat.clog 2 (n + 1)) := by
  unfold greedyTotalOps heapConstructionOps iterationOps
  rw [Nat.min_eq_right hKn]

/-- Linear $O(k n)$ space complexity bound (`main.tex` line 386 & Theorem 2) for $n \ge 1$. -/
theorem greedySpaceCells_bound {n k : ℕ} (hn : 1 ≤ n) :
    greedySpaceCells n k ≤ 3 * (k * n) := by
  unfold greedySpaceCells
  have hk : k ≤ k * n := Nat.le_mul_of_pos_right k hn
  have hnk : n * k = k * n := Nat.mul_comm n k
  omega

end DataStructuresAndComplexity

end Papers.arxiv_2308_12606
