module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Lingas, Mia Persson, "$(\min,+)$
   Matrix and Vector Products for Inputs Decomposable into Few Monotone Subsequences",
   arXiv:2309.01136, https://arxiv.org/abs/2309.01136, DOI:
   https://doi.org/10.1016/j.tcs.2025.115158. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_01136/README.md.
-/

public import Papers.arxiv_2309_01136.FFTConvolution
public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Patience Sorting and $O(n^{3/2} \log n)$ Greedy Monotone Subsequence Decomposition

This module formalizes Fact 4 (`\label{fac: 2}`, `main.tex:395-399`; Fomin, Kratsch, and
Novelli 2002; Yang, Chen, Lu, and Zheng 2007): given a sequence `f : Fin n → ℤ`, patience sorting
with binary search (`Cslib.Query.lowerBoundBy`) extracts a maximum-cardinality monotone
subsequence from any remaining index subset `R` in $O(|R| \log |R|)$ comparisons, and iterating
this extraction yields a decomposition into at most $\mathrm{mon}(f)(\lfloor \log_2 n \rfloor + 1)$
monotone subsequences in $O(n^{3/2} \log n)$ total comparisons/steps.

## Main definitions

* `patienceNonDecrStep`, `patienceNonIncrStep`, `patienceMaxStep`: pure patience-sorting
  extractors for maximum non-decreasing, non-increasing, and monotone subsequences.
* `patienceMaxStepQ`, `greedyMonotoneDecompQ`: `FreeM` patience-sorting and greedy monotone
  subsequence decomposition algorithms.

## Main results

* `isMaxMonotoneStep_patienceMaxStep`: `patienceMaxStep` satisfies
  `PaperLib.Order.IsMaxMonotoneStep`.
* `eval_greedyMonotoneDecompQ`: correctness of `greedyMonotoneDecompQ` (matching
  `PaperLib.Order.greedyMonotoneDecomp`).
* `greedyMonotoneDecompQ_length_le`: subsequence count bound
  $\le \mathrm{mon}(f)(\lfloor \log_2 n \rfloor + 1)$.
* `cost_greedyMonotoneDecompQ_le`: total comparison/step cost bound
  $2 |R|^{3/2} (\lfloor \log_2 |R| \rfloor + 1)$.
-/

public section

namespace Papers.arxiv_2309_01136

open Cslib Cslib.FreeM Cslib.Query Cslib.Algorithms.Lean PaperLib

/-! ### Patience Sorting for Maximum Non-Decreasing Subsequence -/

/-- A single pile in patience sorting: the last (smallest) tail index `tail` and a valid
non-decreasing subsequence `chain` (stored in reverse order, head = `tail`) of length equal to
`pileIndex + 1`. -/
structure PatiencePile (n : ℕ) where
  /-- Current tail index of the pile (head of `chain`). -/
  tail : Fin n
  /-- Witness non-decreasing subsequence ending at `tail`, stored newest-first. -/
  chain : List (Fin n)
  deriving DecidableEq

/-- Pure one-element update of the patience-sorting pile array for non-decreasing subsequences:
places `x` onto the first pile whose tail value strictly exceeds `f x` (creating a new pile if
none), updating its witness chain and recording `x`'s pile index. -/
def patienceInsert {α : Type*} [LinearOrder α] {n : ℕ} (f : Fin n → α)
    (piles : List (PatiencePile n)) (x : Fin n) : List (PatiencePile n) × ℕ :=
  let pos := lowerBound (fun j => decide (f ((piles.getD j ⟨x, []⟩).tail) ≤ f x)) 0 piles.length
  let prevChain := if pos = 0 then [] else (piles.getD (pos - 1) ⟨x, []⟩).chain
  let newPile : PatiencePile n := ⟨x, x :: prevChain⟩
  let piles' := if pos < piles.length then piles.set pos newPile else piles ++ [newPile]
  (piles', pos)

/-- Left-fold helper for patience sorting. -/
def patienceFold {α : Type*} [LinearOrder α] {n : ℕ} (f : Fin n → α)
    (piles : List (PatiencePile n)) (assign : List (Fin n × ℕ)) :
    List (Fin n) → List (PatiencePile n) × List (Fin n × ℕ)
  | [] => (piles, assign)
  | y :: ys =>
    let res := patienceInsert f piles y
    patienceFold f res.1 ((y, res.2) :: assign) ys

/-- Pure maximum non-decreasing subsequence of `f` on `R : Finset (Fin n)` via patience sorting. -/
noncomputable def patienceNonDecrStep {α : Type*} [LinearOrder α] {n : ℕ} (f : Fin n → α)
    (R : Finset (Fin n)) : Finset (Fin n) :=
  let xs := R.sort (· ≤ ·)
  let piles := (patienceFold f [] [] xs).1
  match piles.getLast? with
  | none => ∅
  | some p => p.chain.toFinset

/-- Pure maximum non-increasing subsequence of `f` on `R : Finset (Fin n)` via patience sorting
on the dual linear order `αᵒᵈ`. -/
noncomputable def patienceNonIncrStep {α : Type*} [LinearOrder α] {n : ℕ} (f : Fin n → α)
    (R : Finset (Fin n)) : Finset (Fin n) :=
  patienceNonDecrStep (fun i => OrderDual.toDual (f i)) R

/-- Pure maximum monotone subsequence of `f` on `R : Finset (Fin n)`: the larger of the
patience-sorting non-decreasing and non-increasing subsequences. -/
noncomputable def patienceMaxStep {α : Type*} [LinearOrder α] {n : ℕ} (f : Fin n → α)
    (R : Finset (Fin n)) : Finset (Fin n) :=
  let s₁ := patienceNonDecrStep f R
  let s₂ := patienceNonIncrStep f R
  if s₂.card ≤ s₁.card then s₁ else s₂

/-! ### Invariant and Optimality Proof for Patience Sorting -/

private structure PatienceInv {α : Type*} [LinearOrder α] {n : ℕ} (f : Fin n → α)
    (seen : List (Fin n)) (piles : List (PatiencePile n)) (assign : List (Fin n × ℕ)) : Prop where
  tails_mono : ∀ (i j : ℕ) (hi : i < piles.length) (hj : j < piles.length),
    i ≤ j → f (piles[i].tail) ≤ f (piles[j].tail)
  chain_len : ∀ (j : ℕ) (hj : j < piles.length), piles[j].chain.length = j + 1
  chain_head : ∀ (j : ℕ) (hj : j < piles.length),
    piles[j].chain.head? = some piles[j].tail
  chain_sub : ∀ (j : ℕ) (hj : j < piles.length), ∀ x ∈ piles[j].chain, x ∈ seen
  chain_sorted_idx : ∀ (j : ℕ) (hj : j < piles.length),
    piles[j].chain.Pairwise (· > ·)
  chain_mono : ∀ (j : ℕ) (hj : j < piles.length),
    piles[j].chain.Pairwise (fun a b => f b ≤ f a)
  assign_mem : ∀ x ∈ seen, ∃ p < piles.length, (x, p) ∈ assign
  assign_sub : ∀ x p, (x, p) ∈ assign → x ∈ seen
  assign_tail_le : ∀ x p, (x, p) ∈ assign →
    ∃ hp : p < piles.length, f (piles[p].tail) ≤ f x
  assign_anti : ∀ x y p, (x, p) ∈ assign → (y, p) ∈ assign → x < y → f y < f x

private theorem patienceInv_nil {α : Type*} [LinearOrder α] {n : ℕ} (f : Fin n → α) :
    PatienceInv f [] [] [] where
  tails_mono _ _ hi := by simp at hi
  chain_len _ hj := by simp at hj
  chain_head _ hj := by simp at hj
  chain_sub _ hj := by simp at hj
  chain_sorted_idx _ hj := by simp at hj
  chain_mono _ hj := by simp at hj
  assign_mem _ hx := by simp at hx
  assign_sub _ _ h := by simp at h
  assign_tail_le _ _ h := by simp at h
  assign_anti _ _ _ h := by simp at h

private theorem list_getD_eq_getElem {β : Type*} (l : List β) (d : β) {i : ℕ}
    (hi : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem patienceInv_step {α : Type*} [LinearOrder α] {n : ℕ} (f : Fin n → α)
    {seen : List (Fin n)} {piles : List (PatiencePile n)} {assign : List (Fin n × ℕ)}
    {x : Fin n} (hfresh : ∀ y ∈ seen, y < x) (hinv : PatienceInv f seen piles assign) :
    PatienceInv f (x :: seen) (patienceInsert f piles x).1
      ((x, (patienceInsert f piles x).2) :: assign) := by
  let t : ℕ → Bool := fun j => decide (f ((piles.getD j ⟨x, []⟩).tail) ≤ f x)
  have ht_mono : ∀ m m', 0 ≤ m → m ≤ m' → m' < piles.length → t m' = true → t m = true := by
    intro m m' _ hmm' hm' ht'
    have hm : m < piles.length := lt_of_le_of_lt hmm' hm'
    simp only [t, list_getD_eq_getElem _ _ hm, list_getD_eq_getElem _ _ hm',
      decide_eq_true_eq] at ht' ⊢
    exact (hinv.tails_mono m m' hm hm' hmm').trans ht'
  obtain ⟨_, hpos_le, hlt_true, hge_false⟩ := lowerBound_spec t ht_mono
  simp only [Nat.zero_le, max_eq_right] at hpos_le
  set pos := lowerBound t 0 piles.length
  set prevChain := if pos = 0 then [] else (piles.getD (pos - 1) ⟨x, []⟩).chain
  set newPile : PatiencePile n := ⟨x, x :: prevChain⟩
  set piles' := if pos < piles.length then piles.set pos newPile else piles ++ [newPile]
  have hlen' : piles'.length = if pos < piles.length then piles.length else piles.length + 1 := by
    dsimp only [piles']
    split_ifs <;> simp
  have hpos_lt' : pos < piles'.length := by
    rw [hlen']
    split_ifs with h <;> omega
  have hget_pos : piles'[pos] = newPile := by
    dsimp only [piles']
    split_ifs with h
    · simp
    · have hpeq : pos = piles.length := by omega
      simp [hpeq]
  have hget_ne : ∀ (j : ℕ) (hj : j < piles'.length), j ≠ pos →
      ∃ hj₀ : j < piles.length, piles'[j] = piles[j] := by
    intro j hj hjne
    dsimp only [piles'] at hj ⊢
    split_ifs at hj ⊢ with h
    · rw [List.length_set] at hj
      exact ⟨hj, List.getElem_set_ne (Ne.symm hjne) _⟩
    · rw [List.length_append, List.length_singleton] at hj
      have hj₀ : j < piles.length := by omega
      exact ⟨hj₀, List.getElem_append_left hj₀⟩
  have hprev_len : prevChain.length = pos := by
    dsimp only [prevChain]
    split_ifs with h
    · simp [h]
    · have hlt : pos - 1 < piles.length := by omega
      rw [list_getD_eq_getElem _ _ hlt, hinv.chain_len (pos - 1) hlt]
      omega
  have hprev_sub : ∀ y ∈ prevChain, y ∈ seen := by
    dsimp only [prevChain]
    split_ifs with h
    · simp
    · intro y hy
      have hlt : pos - 1 < piles.length := by omega
      rw [list_getD_eq_getElem _ _ hlt] at hy
      exact hinv.chain_sub (pos - 1) hlt y hy
  have hprev_le_x : ∀ y ∈ prevChain, f y ≤ f x := by
    dsimp only [prevChain]
    split_ifs with h
    · simp
    · intro y hy
      have hlt : pos - 1 < piles.length := by omega
      rw [list_getD_eq_getElem _ _ hlt] at hy
      have htail : f (piles[pos - 1].tail) ≤ f x := by
        have ht1 := hlt_true (pos - 1) (Nat.zero_le _) (by omega)
        simp only [t, list_getD_eq_getElem _ _ hlt, decide_eq_true_eq] at ht1
        exact ht1
      have hhead := hinv.chain_head (pos - 1) hlt
      have hmono := hinv.chain_mono (pos - 1) hlt
      cases hc : piles[pos - 1].chain with
      | nil => simp [hc] at hy
      | cons hd tl =>
        rw [hc, List.head?_cons] at hhead
        have hdeq : hd = piles[pos - 1].tail := Option.some.inj hhead
        rw [hc, List.mem_cons] at hy
        rcases hy with rfl | hytl
        · exact hdeq ▸ htail
        · rw [hc, List.pairwise_cons] at hmono
          exact (hmono.1 y hytl).trans (hdeq ▸ htail)
  have hnew_tail_le_old : ∀ (h : pos < piles.length), f x < f (piles[pos].tail) := by
    intro h
    have hf := hge_false pos (le_refl _) h
    simp only [t, list_getD_eq_getElem _ _ h, decide_eq_false_iff_not, not_le] at hf
    exact hf
  change PatienceInv f (x :: seen) piles' ((x, pos) :: assign)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj hij
    by_cases hip : i = pos
    · subst hip
      by_cases hjp : j = pos
      · subst hjp; exact le_rfl
      · obtain ⟨hj₀, hgetj⟩ := hget_ne j hj hjp
        rw [hget_pos, hgetj]
        have hlt_pos : pos < piles.length := lt_of_le_of_lt hij hj₀
        exact le_of_lt (lt_of_lt_of_le (hnew_tail_le_old hlt_pos)
          (hinv.tails_mono pos j hlt_pos hj₀ hij))
    · obtain ⟨hi₀, hgeti⟩ := hget_ne i hi hip
      rw [hgeti]
      by_cases hjp : j = pos
      · subst hjp
        rw [hget_pos]
        have ht1 := hlt_true i (Nat.zero_le _) (lt_of_le_of_ne hij hip)
        simp only [t, list_getD_eq_getElem _ _ hi₀, decide_eq_true_eq] at ht1
        exact ht1
      · obtain ⟨hj₀, hgetj⟩ := hget_ne j hj hjp
        rw [hgetj]
        exact hinv.tails_mono i j hi₀ hj₀ hij
  · intro j hj
    by_cases hjp : j = pos
    · subst hjp; rw [hget_pos]; simp [newPile, hprev_len]
    · obtain ⟨hj₀, hgetj⟩ := hget_ne j hj hjp
      rw [hgetj]; exact hinv.chain_len j hj₀
  · intro j hj
    by_cases hjp : j = pos
    · subst hjp; rw [hget_pos]; simp [newPile]
    · obtain ⟨hj₀, hgetj⟩ := hget_ne j hj hjp
      rw [hgetj]; exact hinv.chain_head j hj₀
  · intro j hj y hy
    by_cases hjp : j = pos
    · subst hjp
      rw [hget_pos] at hy
      rcases List.mem_cons.mp hy with rfl | hyp
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hprev_sub y hyp)
    · obtain ⟨hj₀, hgetj⟩ := hget_ne j hj hjp
      rw [hgetj] at hy
      exact List.mem_cons_of_mem _ (hinv.chain_sub j hj₀ y hy)
  · intro j hj
    by_cases hjp : j = pos
    · subst hjp
      rw [hget_pos]
      refine List.pairwise_cons.mpr ⟨fun y hy => hfresh y (hprev_sub y hy), ?_⟩
      dsimp only [prevChain]
      split_ifs with h
      · exact List.Pairwise.nil
      · have hlt : pos - 1 < piles.length := by omega
        rw [list_getD_eq_getElem _ _ hlt]
        exact hinv.chain_sorted_idx (pos - 1) hlt
    · obtain ⟨hj₀, hgetj⟩ := hget_ne j hj hjp
      rw [hgetj]; exact hinv.chain_sorted_idx j hj₀
  · intro j hj
    by_cases hjp : j = pos
    · subst hjp
      rw [hget_pos]
      refine List.pairwise_cons.mpr ⟨hprev_le_x, ?_⟩
      dsimp only [prevChain]
      split_ifs with h
      · exact List.Pairwise.nil
      · have hlt : pos - 1 < piles.length := by omega
        rw [list_getD_eq_getElem _ _ hlt]
        exact hinv.chain_mono (pos - 1) hlt
    · obtain ⟨hj₀, hgetj⟩ := hget_ne j hj hjp
      rw [hgetj]; exact hinv.chain_mono j hj₀
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hys
    · exact ⟨pos, hpos_lt', List.mem_cons_self⟩
    · obtain ⟨p, hp, hmem⟩ := hinv.assign_mem y hys
      refine ⟨p, ?_, List.mem_cons_of_mem _ hmem⟩
      rw [hlen']; split_ifs <;> omega
  · intro y p hmem
    rcases List.mem_cons.mp hmem with heq | hmem'
    · obtain ⟨rfl, _⟩ := Prod.mk.inj heq; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hinv.assign_sub y p hmem')
  · intro y p hmem
    rcases List.mem_cons.mp hmem with heq | hmem'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hpos_lt', by rw [hget_pos]⟩
    · obtain ⟨hp, hle⟩ := hinv.assign_tail_le y p hmem'
      have hp' : p < piles'.length := by rw [hlen']; split_ifs <;> omega
      refine ⟨hp', ?_⟩
      by_cases hpp : p = pos
      · subst hpp
        rw [hget_pos]
        exact le_of_lt (lt_of_lt_of_le (hnew_tail_le_old hp) hle)
      · obtain ⟨_, hgetp⟩ := hget_ne p hp' hpp
        rw [hgetp]; exact hle
  · intro y z p hy hz hyz
    rcases List.mem_cons.mp hy with heq | hy'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rcases List.mem_cons.mp hz with heq' | hz'
      · obtain ⟨rfl, _⟩ := Prod.mk.inj heq'; exact absurd hyz (lt_irrefl _)
      · exact absurd (hfresh z (hinv.assign_sub z pos hz')) (not_lt.mpr hyz.le)
    · rcases List.mem_cons.mp hz with heq | hz'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨hp, hle⟩ := hinv.assign_tail_le y pos hy'
        exact lt_of_lt_of_le (hnew_tail_le_old hp) hle
      · exact hinv.assign_anti y z p hy' hz' hyz

private theorem patienceFold_inv {α : Type*} [LinearOrder α] {n : ℕ} (f : Fin n → α) :
    ∀ (xs seen : List (Fin n)) (piles : List (PatiencePile n)) (assign : List (Fin n × ℕ)),
      xs.Pairwise (· < ·) →
      (∀ y ∈ seen, ∀ z ∈ xs, y < z) →
      PatienceInv f seen piles assign →
      PatienceInv f (xs.reverse ++ seen)
        (patienceFold f piles assign xs).1 (patienceFold f piles assign xs).2 := by
  intro xs
  induction xs with
  | nil =>
    intro seen piles assign _ _ hinv
    simpa [patienceFold] using hinv
  | cons x xs ih =>
    intro seen piles assign hxs hlt hinv
    rw [List.pairwise_cons] at hxs
    have hfresh : ∀ y ∈ seen, y < x := fun y hy => hlt y hy x List.mem_cons_self
    have hstep := patienceInv_step f hfresh hinv
    have hlt' : ∀ y ∈ x :: seen, ∀ z ∈ xs, y < z := by
      intro y hy z hz
      rcases List.mem_cons.mp hy with rfl | hys
      · exact hxs.1 z hz
      · exact hlt y hys z (List.mem_cons_of_mem _ hz)
    have hrec := ih (x :: seen) _ _ hxs.2 hlt' hstep
    simpa [patienceFold, List.reverse_cons, List.append_assoc] using hrec

/-- `patienceNonDecrStep f R` is a subset of `R` on which `f` is non-decreasing, and achieves the
maximum cardinality among all non-decreasing subsequences in `R`. -/
theorem patienceNonDecrStep_spec {α : Type*} [LinearOrder α] {n : ℕ} (f : Fin n → α)
    (R : Finset (Fin n)) :
    patienceNonDecrStep f R ⊆ R ∧
    MonotoneOn f (patienceNonDecrStep f R) ∧
    ∀ S ⊆ R, MonotoneOn f S → S.card ≤ (patienceNonDecrStep f R).card := by
  classical
  let xs := R.sort (· ≤ ·)
  have hxs_nodup : xs.Nodup := R.sort_nodup (· ≤ ·)
  have hxs_sorted : xs.Pairwise (· ≤ ·) := R.pairwise_sort (· ≤ ·)
  have hxs_lt : xs.Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hxs_sorted i j hi hj hij)
        (fun heq => by
          have := (hxs_nodup.getElem_inj_iff (i := i) (j := j)).mp heq
          omega)
  have hinv := patienceFold_inv f xs [] [] [] hxs_lt (by simp) (patienceInv_nil f)
  set res := patienceFold f [] [] xs
  have hmem_iff : ∀ y, y ∈ xs.reverse ++ [] ↔ y ∈ R := fun y => by
    simp [xs, Finset.mem_sort]
  have hdef : patienceNonDecrStep f R =
      match res.1.getLast? with | none => ∅ | some p => p.chain.toFinset := rfl
  have hsub : patienceNonDecrStep f R ⊆ R := by
    rw [hdef]
    cases hlast : res.1.getLast? with
    | none => exact Finset.empty_subset R
    | some p =>
      intro y hy
      have hlen : 0 < res.1.length := by
        cases h0 : res.1 with
        | nil => simp [h0] at hlast
        | cons _ _ => simp
      have hpeq : res.1[res.1.length - 1] = p := by
        rw [List.getLast?_eq_some_iff] at hlast
        obtain ⟨init, hinit⟩ := hlast
        simp [hinit]
      rw [← hpeq] at hy
      have hy' : y ∈ res.1[res.1.length - 1].chain := List.mem_toFinset.mp hy
      exact (hmem_iff y).mp (hinv.chain_sub (res.1.length - 1) (by omega) y hy')
  have hmono : MonotoneOn f (patienceNonDecrStep f R) := by
    rw [hdef]
    cases hlast : res.1.getLast? with
    | none => simp [MonotoneOn]
    | some p =>
      have hlen : 0 < res.1.length := by
        cases h0 : res.1 with
        | nil => simp [h0] at hlast
        | cons _ _ => simp
      have hpeq : res.1[res.1.length - 1] = p := by
        rw [List.getLast?_eq_some_iff] at hlast
        obtain ⟨init, hinit⟩ := hlast
        simp [hinit]
      intro a ha b hb hab
      rw [Finset.mem_coe, List.mem_toFinset, ← hpeq] at ha hb
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have hidx := hinv.chain_sorted_idx (res.1.length - 1) (by omega)
        have hval := hinv.chain_mono (res.1.length - 1) (by omega)
        have hba : ∃ (i j : ℕ) (hi : i < res.1[res.1.length - 1].chain.length)
            (hj : j < res.1[res.1.length - 1].chain.length),
            i < j ∧ res.1[res.1.length - 1].chain[i] = b ∧
            res.1[res.1.length - 1].chain[j] = a := by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
          rcases lt_trichotomy i j with hij | rfl | hji
          · exact ⟨i, j, hi, hj, hij, rfl, rfl⟩
          · exact absurd hlt (lt_irrefl _)
          · exfalso
            have := List.pairwise_iff_getElem.mp hidx j i hj hi hji
            exact absurd hlt (not_lt.mpr (le_of_lt this))
        obtain ⟨i, j, hi, hj, hij, hbi, haj⟩ := hba
        have := List.pairwise_iff_getElem.mp hval i j hi hj hij
        rwa [hbi, haj] at this
  have hmax : ∀ S ⊆ R, MonotoneOn f S → S.card ≤ (patienceNonDecrStep f R).card := by
    intro S hSR hSmono
    have hcard_eq : (patienceNonDecrStep f R).card = res.1.length := by
      dsimp only [patienceNonDecrStep]
      change (match res.1.getLast? with | none => ∅ | some p => p.chain.toFinset).card =
        res.1.length
      cases hlast : res.1.getLast? with
      | none =>
        have : res.1 = [] := List.getLast?_eq_none_iff.mp hlast
        simp [this]
      | some p =>
        have hlen : 0 < res.1.length := by
          cases h0 : res.1 with
          | nil => simp [h0] at hlast
          | cons _ _ => simp
        have hpeq : res.1[res.1.length - 1] = p := by
          rw [List.getLast?_eq_some_iff] at hlast
          obtain ⟨init, hinit⟩ := hlast
          simp [hinit]
        rw [← hpeq]
        have hnd : res.1[res.1.length - 1].chain.Nodup :=
          (hinv.chain_sorted_idx (res.1.length - 1) (by omega)).imp (fun h => ne_of_gt h)
        rw [List.toFinset_card_of_nodup hnd, hinv.chain_len (res.1.length - 1) (by omega)]
        omega
    rw [hcard_eq]
    have hchoose : ∀ x ∈ S, ∃ p : Fin res.1.length, (x, p.1) ∈ res.2 := by
      intro x hx
      obtain ⟨p, hp, hmem⟩ := hinv.assign_mem x ((hmem_iff x).mpr (hSR hx))
      exact ⟨⟨p, hp⟩, hmem⟩
    choose g hg using fun x : S => hchoose x.1 x.2
    have hginj : Function.Injective g := by
      intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      apply Subtype.ext
      rcases lt_trichotomy x y with hlt | heq | hgt
      · exfalso
        have h1 : f y < f x := hinv.assign_anti x y (g ⟨x, hx⟩).1 (hg ⟨x, hx⟩)
          (hxy ▸ hg ⟨y, hy⟩) hlt
        exact not_lt.mpr (hSmono hx hy hlt.le) h1
      · exact heq
      · exfalso
        have h1 : f x < f y := hinv.assign_anti y x (g ⟨y, hy⟩).1 (hg ⟨y, hy⟩)
          (hxy.symm ▸ hg ⟨x, hx⟩) hgt
        exact not_lt.mpr (hSmono hy hx hgt.le) h1
    simpa using Fintype.card_le_of_injective g hginj
  exact ⟨hsub, hmono, hmax⟩

/-- `patienceMaxStep f` satisfies `PaperLib.Order.IsMaxMonotoneStep`. -/
theorem isMaxMonotoneStep_patienceMaxStep {α : Type*} [LinearOrder α] {n : ℕ} (f : Fin n → α) :
    PaperLib.Order.IsMaxMonotoneStep f (patienceMaxStep f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R
    dsimp only [patienceMaxStep]
    split_ifs
    · exact (patienceNonDecrStep_spec f R).1
    · exact (patienceNonDecrStep_spec (fun i => OrderDual.toDual (f i)) R).1
  · intro R
    rw [PaperLib.Order.isMonotoneSubseq_iff]
    dsimp only [patienceMaxStep]
    split_ifs
    · exact Or.inl (patienceNonDecrStep_spec f R).2.1
    · right
      have h := (patienceNonDecrStep_spec (fun i => OrderDual.toDual (f i)) R).2.1
      intro a ha b hb hab
      exact h ha hb hab
  · intro R S hSR hSmono
    rw [PaperLib.Order.isMonotoneSubseq_iff] at hSmono
    dsimp only [patienceMaxStep]
    rcases hSmono with hm | ha
    · have h1 := (patienceNonDecrStep_spec f R).2.2 S hSR hm
      split_ifs <;> omega
    · have h2 := (patienceNonDecrStep_spec (fun i => OrderDual.toDual (f i)) R).2.2 S hSR
        (fun a hA b hB hab => ha hA hB hab)
      rw [← patienceNonIncrStep] at h2
      split_ifs <;> omega

/-! ### `FreeM` Patience Sorting and Greedy Decomposition Algorithm -/

/-- `FreeM` patience-sorting insertion using `Cslib.Query.lowerBoundBy`, charging `tick` once
per binary-search comparison. -/
def patienceInsertQ {Q : Type → Type} {α : Type*} [LinearOrder α] {n : ℕ}
    (tick : FreeM Q Unit) (f : Fin n → α) (piles : List (PatiencePile n)) (x : Fin n) :
    FreeM Q (List (PatiencePile n) × ℕ) := do
  let pos ← lowerBoundBy
    (fun j => do
      tick
      pure (decide (f ((piles.getD j ⟨x, []⟩).tail) ≤ f x)))
    0 piles.length
  let prevChain := if pos = 0 then [] else (piles.getD (pos - 1) ⟨x, []⟩).chain
  let newPile : PatiencePile n := ⟨x, x :: prevChain⟩
  let piles' := if pos < piles.length then piles.set pos newPile else piles ++ [newPile]
  pure (piles', pos)

/-- `FreeM` patience-sorting fold over an index list. -/
def patienceFoldQ {Q : Type → Type} {α : Type*} [LinearOrder α] {n : ℕ}
    (tick : FreeM Q Unit) (f : Fin n → α) (piles : List (PatiencePile n)) :
    List (Fin n) → FreeM Q (List (PatiencePile n))
  | [] => pure piles
  | y :: ys => do
    let res ← patienceInsertQ tick f piles y
    patienceFoldQ tick f res.1 ys

/-- `FreeM` maximum non-decreasing subsequence extractor. -/
noncomputable def patienceNonDecrStepQ {Q : Type → Type} {α : Type*} [LinearOrder α] {n : ℕ}
    (tick : FreeM Q Unit) (f : Fin n → α) (R : Finset (Fin n)) : FreeM Q (Finset (Fin n)) := do
  let piles ← patienceFoldQ tick f [] (R.sort (· ≤ ·))
  pure <| match piles.getLast? with
    | none => ∅
    | some p => p.chain.toFinset

/-- `FreeM` maximum monotone subsequence extractor. -/
noncomputable def patienceMaxStepQ {Q : Type → Type} {α : Type*} [LinearOrder α] {n : ℕ}
    (tick : FreeM Q Unit) (f : Fin n → α) (R : Finset (Fin n)) : FreeM Q (Finset (Fin n)) := do
  let s₁ ← patienceNonDecrStepQ tick f R
  let s₂ ← patienceNonDecrStepQ tick (fun i => OrderDual.toDual (f i)) R
  pure (if s₂.card ≤ s₁.card then s₁ else s₂)

/-- `FreeM` greedy monotone subsequence decomposition algorithm (Fact 4):
iteratively extracts `patienceMaxStepQ` until `R` is empty. -/
noncomputable def greedyMonotoneDecompQ {Q : Type → Type} {α : Type*} [LinearOrder α] {n : ℕ}
    (tick : FreeM Q Unit) (f : Fin n → α) (R : Finset (Fin n)) :
    FreeM Q (List (Finset (Fin n))) :=
  if R.Nonempty then do
    let s ← patienceMaxStepQ tick f R
    if _ : (R \ s).card < R.card then do
      let rest ← greedyMonotoneDecompQ tick f (R \ s)
      pure (s :: rest)
    else
      pure [s]
  else
    pure []
termination_by R.card

private theorem eval_patienceInsertQ {Q : Type → Type} {α : Type*} [LinearOrder α] {n : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit) (f : Fin n → α)
    (piles : List (PatiencePile n)) (x : Fin n) :
    (patienceInsertQ tick f piles x).eval oracle = patienceInsert f piles x := by
  simp [patienceInsertQ, patienceInsert]

private theorem eval_patienceFoldQ {Q : Type → Type} {α : Type*} [LinearOrder α] {n : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit) (f : Fin n → α) :
    ∀ (xs : List (Fin n)) (piles : List (PatiencePile n)) (assign : List (Fin n × ℕ)),
      (patienceFoldQ tick f piles xs).eval oracle = (patienceFold f piles assign xs).1
  | [], _, _ => rfl
  | y :: ys, piles, assign => by
    simp only [patienceFoldQ, patienceFold, FreeM.eval_bind, eval_patienceInsertQ]
    exact eval_patienceFoldQ oracle tick f ys _ _

/-- Evaluating `patienceNonDecrStepQ` agrees with pure `patienceNonDecrStep`. -/
theorem eval_patienceNonDecrStepQ {Q : Type → Type} {α : Type*} [LinearOrder α] {n : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit) (f : Fin n → α)
    (R : Finset (Fin n)) :
    (patienceNonDecrStepQ tick f R).eval oracle = patienceNonDecrStep f R := by
  simp only [patienceNonDecrStepQ, patienceNonDecrStep, FreeM.eval_bind, FreeM.eval_pure]
  rw [eval_patienceFoldQ oracle tick f _ [] []]

/-- Evaluating `patienceMaxStepQ` agrees with pure `patienceMaxStep`. -/
theorem eval_patienceMaxStepQ {Q : Type → Type} {α : Type*} [LinearOrder α] {n : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit) (f : Fin n → α)
    (R : Finset (Fin n)) :
    (patienceMaxStepQ tick f R).eval oracle = patienceMaxStep f R := by
  simp only [patienceMaxStepQ, patienceMaxStep, FreeM.eval_bind, FreeM.eval_pure,
    eval_patienceNonDecrStepQ, patienceNonIncrStep]
  rfl

/-- Evaluating `greedyMonotoneDecompQ` computes `PaperLib.Order.greedyMonotoneDecomp`
using `patienceMaxStep`. -/
theorem eval_greedyMonotoneDecompQ {Q : Type → Type} {α : Type*} [LinearOrder α] {n : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit) (f : Fin n → α)
    (R : Finset (Fin n)) :
    (greedyMonotoneDecompQ tick f R).eval oracle =
      PaperLib.Order.greedyMonotoneDecomp f (patienceMaxStep f)
        (isMaxMonotoneStep_patienceMaxStep f) R := by
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | _ m ih =>
    rw [greedyMonotoneDecompQ]
    rcases R.eq_empty_or_nonempty with rfl | hR
    · simp
    · have hlt : (R \ patienceMaxStep f R).card < R.card :=
        (isMaxMonotoneStep_patienceMaxStep f).card_sdiff_lt hR
      simp only [hR, ↓reduceIte, FreeM.eval_bind, eval_patienceMaxStepQ, hlt, ↓reduceDIte,
        FreeM.eval_pure]
      rw [PaperLib.Order.greedyMonotoneDecomp_nonempty _ _ _ hR,
        ih (R \ patienceMaxStep f R).card (hcard ▸ hlt) (R \ patienceMaxStep f R) rfl]

/-- Subsequence count bound for `greedyMonotoneDecompQ`: for `0 < n`, it returns at most
`monCount f * (Nat.log 2 n + 1)` monotone subsequences covering `Fin n`. -/
theorem greedyMonotoneDecompQ_length_le {Q : Type → Type} {n : ℕ} (hn : 0 < n)
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit) (f : Fin n → ℤ) :
    ((greedyMonotoneDecompQ tick f Finset.univ).eval oracle).length ≤
      monCount f * (Nat.log 2 n + 1) := by
  rw [eval_greedyMonotoneDecompQ]
  exact PaperLib.Order.greedyMonotoneDecomp_length_le hn f (patienceMaxStep f)
    (isMaxMonotoneStep_patienceMaxStep f)

private theorem length_patienceInsert_le {α : Type*} [LinearOrder α] {n : ℕ} (f : Fin n → α)
    (piles : List (PatiencePile n)) (x : Fin n) :
    (patienceInsert f piles x).1.length ≤ piles.length + 1 := by
  dsimp only [patienceInsert]
  split_ifs <;> simp

private theorem cost_patienceInsertQ_le {Q : Type → Type} {α : Type*} [LinearOrder α] {n : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℕ)
    (tick : FreeM Q Unit) {c : ℕ} (htick : tick.cost oracle weight ≤ c)
    (f : Fin n → α) (piles : List (PatiencePile n)) (x : Fin n) :
    (patienceInsertQ tick f piles x).cost oracle weight ≤ c * (Nat.log 2 piles.length + 1) := by
  simp only [patienceInsertQ, FreeM.cost_bind, FreeM.cost_pure, add_zero]
  refine cost_lowerBoundBy_le oracle weight _ fun m _ _ => ?_
  simpa only [FreeM.cost_bind, FreeM.cost_pure, add_zero] using htick

private theorem cost_patienceFoldQ_le {Q : Type → Type} {α : Type*} [LinearOrder α] {n : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℕ)
    (tick : FreeM Q Unit) {c : ℕ} (htick : tick.cost oracle weight ≤ c)
    (f : Fin n → α) :
    ∀ (xs : List (Fin n)) (piles : List (PatiencePile n)) (M : ℕ),
      piles.length + xs.length ≤ M →
      (patienceFoldQ tick f piles xs).cost oracle weight ≤
        xs.length * (c * (Nat.log 2 M + 1))
  | [], _, _, _ => by simp [patienceFoldQ]
  | y :: ys, piles, M, hM => by
    simp only [patienceFoldQ, FreeM.cost_bind, eval_patienceInsertQ, List.length_cons]
    have h1 := cost_patienceInsertQ_le oracle weight tick htick f piles y
    have hlog : Nat.log 2 piles.length ≤ Nat.log 2 M := Nat.log_mono_right (by omega)
    have hlen' : (patienceInsert f piles y).1.length + ys.length ≤ M := by
      have := length_patienceInsert_le f piles y
      simp only [List.length_cons] at hM
      omega
    have h2 := cost_patienceFoldQ_le oracle weight tick htick f ys (patienceInsert f piles y).1 M
      hlen'
    have h1' : (patienceInsertQ tick f piles y).cost oracle weight ≤ c * (Nat.log 2 M + 1) :=
      h1.trans (Nat.mul_le_mul_left c (Nat.add_le_add_right hlog 1))
    calc (patienceInsertQ tick f piles y).cost oracle weight +
          (patienceFoldQ tick f (patienceInsert f piles y).1 ys).cost oracle weight
        ≤ c * (Nat.log 2 M + 1) + ys.length * (c * (Nat.log 2 M + 1)) := Nat.add_le_add h1' h2
      _ = (ys.length + 1) * (c * (Nat.log 2 M + 1)) := by ring

/-- Cost bound for `patienceMaxStepQ`: at most `2 * c * R.card * (Nat.log 2 R.card + 1)`. -/
theorem cost_patienceMaxStepQ_le {Q : Type → Type} {α : Type*} [LinearOrder α] {n : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℕ)
    (tick : FreeM Q Unit) {c : ℕ} (htick : tick.cost oracle weight ≤ c)
    (f : Fin n → α) (R : Finset (Fin n)) :
    (patienceMaxStepQ tick f R).cost oracle weight ≤
      2 * c * (R.card * (Nat.log 2 R.card + 1)) := by
  have h1 : (patienceNonDecrStepQ tick f R).cost oracle weight ≤
      R.card * (c * (Nat.log 2 R.card + 1)) := by
    simp only [patienceNonDecrStepQ, FreeM.cost_bind, FreeM.cost_pure, add_zero]
    have h := cost_patienceFoldQ_le oracle weight tick htick f (R.sort (· ≤ ·)) [] R.card
      (by simp)
    simpa only [Finset.length_sort] using h
  have h2 : (patienceNonDecrStepQ tick (fun i => OrderDual.toDual (f i)) R).cost oracle weight ≤
      R.card * (c * (Nat.log 2 R.card + 1)) := by
    simp only [patienceNonDecrStepQ, FreeM.cost_bind, FreeM.cost_pure, add_zero]
    have h := cost_patienceFoldQ_le oracle weight tick htick (fun i => OrderDual.toDual (f i))
      (R.sort (· ≤ ·)) [] R.card (by simp)
    simpa only [Finset.length_sort] using h
  simp only [patienceMaxStepQ, FreeM.cost_bind, FreeM.cost_pure, add_zero]
  calc (patienceNonDecrStepQ tick f R).cost oracle weight +
        (patienceNonDecrStepQ tick (fun i => OrderDual.toDual (f i)) R).cost oracle weight
      ≤ R.card * (c * (Nat.log 2 R.card + 1)) + R.card * (c * (Nat.log 2 R.card + 1)) :=
        Nat.add_le_add h1 h2
    _ = 2 * c * (R.card * (Nat.log 2 R.card + 1)) := by ring

/-- **Fact 4 comparison/step cost bound**: `greedyMonotoneDecompQ` incurs
cost at most `2 * c * |R|^(3/2) * (⌊log₂ |R|⌋ + 1)` (i.e., $O(n^{3/2} \log n)$). -/
theorem cost_greedyMonotoneDecompQ_le {Q : Type → Type} {α : Type*} [LinearOrder α] {n : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℕ)
    (tick : FreeM Q Unit) {c : ℕ} (htick : tick.cost oracle weight ≤ c)
    (f : Fin n → α) (R : Finset (Fin n)) :
    (((greedyMonotoneDecompQ tick f R).cost oracle weight : ℕ) : ℝ) ≤
      2 * (c : ℝ) * (R.card : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 R.card + 1 : ℝ) := by
  have hnat : (greedyMonotoneDecompQ tick f R).cost oracle weight ≤
      2 * c * PaperLib.Order.greedyMonotoneLogWork f (patienceMaxStep f)
        (isMaxMonotoneStep_patienceMaxStep f) R := by
    induction hcard : R.card using Nat.strong_induction_on generalizing R with
    | _ m ih =>
      rw [greedyMonotoneDecompQ]
      rcases R.eq_empty_or_nonempty with rfl | hR
      · simp
      · have hlt : (R \ patienceMaxStep f R).card < R.card :=
          (isMaxMonotoneStep_patienceMaxStep f).card_sdiff_lt hR
        simp only [hR, ↓reduceIte, FreeM.cost_bind, eval_patienceMaxStepQ, hlt, ↓reduceDIte,
          FreeM.cost_pure, add_zero]
        rw [PaperLib.Order.greedyMonotoneLogWork_nonempty _ _ _ hR]
        have hstep := cost_patienceMaxStepQ_le oracle weight tick htick f R
        have hrec := ih (R \ patienceMaxStep f R).card (hcard ▸ hlt) (R \ patienceMaxStep f R) rfl
        calc (patienceMaxStepQ tick f R).cost oracle weight +
              (greedyMonotoneDecompQ tick f (R \ patienceMaxStep f R)).cost oracle weight
            ≤ 2 * c * (R.card * (Nat.log 2 R.card + 1)) +
              2 * c * PaperLib.Order.greedyMonotoneLogWork f (patienceMaxStep f)
                (isMaxMonotoneStep_patienceMaxStep f) (R \ patienceMaxStep f R) :=
              Nat.add_le_add hstep hrec
          _ = 2 * c * (R.card * (Nat.log 2 R.card + 1) +
                PaperLib.Order.greedyMonotoneLogWork f (patienceMaxStep f)
                  (isMaxMonotoneStep_patienceMaxStep f) (R \ patienceMaxStep f R)) := by ring
  have hlog := PaperLib.Order.greedyMonotoneLogWork_le_rpow f (patienceMaxStep f)
    (isMaxMonotoneStep_patienceMaxStep f) R
  calc (((greedyMonotoneDecompQ tick f R).cost oracle weight : ℕ) : ℝ)
      ≤ ((2 * c * PaperLib.Order.greedyMonotoneLogWork f (patienceMaxStep f)
          (isMaxMonotoneStep_patienceMaxStep f) R : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = 2 * (c : ℝ) * (PaperLib.Order.greedyMonotoneLogWork f (patienceMaxStep f)
          (isMaxMonotoneStep_patienceMaxStep f) R : ℝ) := by push_cast; ring
    _ ≤ 2 * (c : ℝ) * ((R.card : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 R.card + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 2 * (c : ℝ) * (R.card : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 R.card + 1 : ℝ) := by ring

/-! ### $O(cn)$ Uniform Subsequence Decomposition -/

/-- Compute a list of up to `c` distinct values occurring in `f : Fin n → ℤ` in at most `2 * c * n`
ticks, returning a `Fin c → Finset (Fin n)` uniform decomposition. -/
def uniformDecompQ {Q : Type → Type} {n : ℕ} (tick : FreeM Q Unit) (c : ℕ) (f : Fin n → ℤ) :
    FreeM Q (Fin c → Finset (Fin n)) := do
  let vals ← foldFinM n
    (fun k acc => do
      let found ← foldFinM c
        (fun idx hit => do
          tick
          pure (hit || match acc[idx.1]? with | none => false | some v => decide (v = f k)))
        false
      pure (if found then acc else acc ++ [f k]))
    ([] : List ℤ)
  tabulate c fun r => do
    foldFinM n
      (fun k S => do
        tick
        pure (match vals[r.1]? with
          | none => S
          | some v => if f k = v then insert k S else S))
      ∅

/-- Pure specification of `uniformDecompQ`. -/
def uniformDecompPure {n : ℕ} (c : ℕ) (f : Fin n → ℤ) : Fin c → Finset (Fin n) :=
  let vals := foldFin n
    (fun k acc =>
      let found := foldFin c
        (fun idx hit => hit || match acc[idx.1]? with | none => false | some v => decide (v = f k))
        false
      if found then acc else acc ++ [f k])
    ([] : List ℤ)
  fun r => foldFin n
    (fun k S => match vals[r.1]? with
      | none => S
      | some v => if f k = v then insert k S else S)
    ∅

/-- Evaluation of `uniformDecompQ`. -/
theorem eval_uniformDecompQ {Q : Type → Type} {n : ℕ} (oracle : {ι : Type} → Q ι → ι)
    (tick : FreeM Q Unit) (c : ℕ) (f : Fin n → ℤ) :
    (uniformDecompQ tick c f).eval oracle = uniformDecompPure c f := by
  simp only [uniformDecompQ, uniformDecompPure, FreeM.eval_bind, eval_tabulate]
  have h1 : (foldFinM n (fun k (acc : List ℤ) => do
        let found ← foldFinM c (fun idx hit => do
          tick; pure (hit || match acc[idx.1]? with | none => false | some v => decide (v = f k)))
          false
        pure (if found then acc else acc ++ [f k])) ([] : List ℤ)).eval oracle =
      foldFin n (fun k acc =>
        let found := foldFin c (fun idx hit =>
          hit || match acc[idx.1]? with | none => false | some v => decide (v = f k)) false
        if found then acc else acc ++ [f k]) [] :=
    eval_foldFinM oracle n _ _ (fun k acc => by
      simp only [FreeM.eval_bind, FreeM.eval_pure]
      rw [eval_foldFinM oracle c _ _
        (fun _ _ => by simp only [FreeM.eval_bind, FreeM.eval_pure]; rfl) false]) []
  rw [h1]
  funext r
  exact eval_foldFinM oracle n _ _
    (fun _ _ => by simp only [FreeM.eval_bind, FreeM.eval_pure]) ∅

/-- Cost bound for `uniformDecompQ`: at most `2 * c * n * ct`. -/
theorem cost_uniformDecompQ_le {Q : Type → Type} {n : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    (tick : FreeM Q Unit) {ct : ℝ} (htick : tick.cost oracle weight ≤ ct)
    (c : ℕ) (f : Fin n → ℤ) :
    (uniformDecompQ tick c f).cost oracle weight ≤ 2 * (c : ℝ) * (n : ℝ) * ct := by
  rw [uniformDecompQ, FreeM.cost_bind, cost_tabulate]
  let f1 : Fin n → List ℤ → FreeM Q (List ℤ) := fun k acc => do
    let found ← foldFinM c
      (fun idx hit => do
        tick
        pure (hit || match acc[idx.1]? with | none => false | some v => decide (v = f k)))
      false
    pure (if found then acc else acc ++ [f k])
  have h1 : (foldFinM n f1 ([] : List ℤ)).cost oracle weight ≤ (n : ℝ) * ((c : ℝ) * ct) := by
    refine (cost_foldFinM_le oracle weight n f1 ((c : ℝ) * ct) (fun k acc => ?_) []).trans
      (by simp [nsmul_eq_mul])
    dsimp only [f1]
    rw [FreeM.cost_bind, FreeM.cost_pure, add_zero]
    refine (cost_foldFinM_le oracle weight c _ ct (fun _ _ => ?_) false).trans
      (by simp [nsmul_eq_mul])
    simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
  let vals := (foldFinM n f1 ([] : List ℤ)).eval oracle
  have h2 : ∑ r : Fin c, (foldFinM n
      (fun k (S : Finset (Fin n)) => do
        tick
        pure (match vals[r.1]? with
          | none => S
          | some v => if f k = v then insert k S else S))
      ∅).cost oracle weight ≤ (c : ℝ) * ((n : ℝ) * ct) := by
    have hstep : ∀ r : Fin c, (foldFinM n
        (fun k (S : Finset (Fin n)) => do
          tick
          pure (match vals[r.1]? with
            | none => S
            | some v => if f k = v then insert k S else S))
        ∅).cost oracle weight ≤ (n : ℝ) * ct := fun r => by
      refine (cost_foldFinM_le oracle weight n _ ct (fun _ _ => ?_) ∅).trans
        (by simp [nsmul_eq_mul])
      simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
    calc _ ≤ ∑ _r : Fin c, ((n : ℝ) * ct) := Finset.sum_le_sum fun r _ => hstep r
      _ = (c : ℝ) * ((n : ℝ) * ct) := by simp
  linarith

private theorem foldFin_or_eq_true_iff {c : ℕ} (p : Fin c → Bool) :
    ∀ (init : Bool), foldFin c (fun idx hit => hit || p idx) init = true ↔
      init = true ∨ ∃ idx : Fin c, p idx = true := by
  induction c with
  | zero =>
    intro init; simp
  | succ c ih =>
    intro init
    simp only [foldFin_succ, ih, Bool.or_eq_true, Fin.exists_fin_succ]
    tauto

/-- Correctness of `uniformDecompPure` when `f` has at most `c` distinct values. -/
theorem uniformDecompPure_spec {n c : ℕ} {f : Fin n → ℤ}
    (hf : HasDistinctValueBound f c) :
    IsUniformDecomp f (uniformDecompPure c f) := by
  classical
  let step : Fin n → List ℤ → List ℤ := fun k acc =>
    let found := foldFin c
      (fun idx hit => hit || match acc[idx.1]? with | none => false | some v => decide (v = f k))
      false
    if found then acc else acc ++ [f k]
  have hinv : ∀ (m : ℕ) (g : Fin m → ℤ) (acc : List ℤ),
      acc.Nodup → (∀ v ∈ acc, v ∈ Finset.univ.image f) → (∀ j : Fin m, g j ∈ Finset.univ.image f) →
      let res := foldFin m (fun k a =>
        let found := foldFin c
          (fun idx hit => hit || match a[idx.1]? with | none => false | some v => decide (v = g k))
          false
        if found then a else a ++ [g k]) acc
      res.Nodup ∧ (∀ v ∈ res, v ∈ Finset.univ.image f) ∧
      (∀ v ∈ acc, v ∈ res) ∧ (∀ k : Fin m, g k ∈ res) := by
    intro m
    induction m with
    | zero =>
      intro g acc hnd hsub _
      simp only [foldFin_zero]
      exact ⟨hnd, hsub, fun _ h => h, fun k => Fin.elim0 k⟩
    | succ m ih =>
      intro g acc hnd hsub hg
      simp only [foldFin_succ]
      have hlen : acc.length ≤ c := by
        calc acc.length = acc.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
          _ ≤ (Finset.univ.image f).card :=
            Finset.card_le_card (fun v hv => hsub v (List.mem_toFinset.mp hv))
          _ ≤ c := hf
      set found := foldFin c
        (fun idx hit => hit || match acc[idx.1]? with | none => false | some v => decide (v = g 0))
        false
      have hfound : found = true ↔ g 0 ∈ acc := by
        rw [foldFin_or_eq_true_iff]
        simp only [Bool.false_eq_true, false_or]
        constructor
        · rintro ⟨idx, hidx⟩
          cases hget : acc[idx.1]? with
          | none => simp [hget] at hidx
          | some v =>
            simp only [hget, decide_eq_true_eq] at hidx
            subst hidx
            exact List.mem_of_getElem? hget
        · intro hmem
          obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
          refine ⟨⟨i, lt_of_lt_of_le hi hlen⟩, ?_⟩
          simp [List.getElem?_eq_getElem hi, heq]
      let acc' := if found then acc else acc ++ [g 0]
      have hnd' : acc'.Nodup := by
        dsimp only [acc']
        split_ifs with h
        · exact hnd
        · rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
          rw [List.mem_singleton.mp hb] at heq
          subst heq
          exact h (hfound.mpr ha)
      have hsub' : ∀ v ∈ acc', v ∈ Finset.univ.image f := by
        intro v hv
        dsimp only [acc'] at hv
        split_ifs at hv
        · exact hsub v hv
        · rcases List.mem_append.mp hv with h1 | h2
          · exact hsub v h1
          · rw [List.mem_singleton.mp h2]; exact hg 0
      have h0in : g 0 ∈ acc' := by
        dsimp only [acc']
        split_ifs with h
        · exact hfound.mp h
        · simp
      have hacc_in : ∀ v ∈ acc, v ∈ acc' := by
        intro v hv; dsimp only [acc']; split_ifs <;> simp [hv]
      obtain ⟨h1, h2, h3, h4⟩ := ih (fun k => g k.succ) acc' hnd' hsub' (fun k => hg k.succ)
      refine ⟨h1, h2, fun v hv => h3 v (hacc_in v hv), fun k => ?_⟩
      refine Fin.cases ?_ (fun k' => h4 k') k
      exact h3 (g 0) h0in
  obtain ⟨hnd, hsub, _, hcov_vals⟩ :=
    hinv n f [] List.nodup_nil (by simp) (fun j => Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  set vals := foldFin n step []
  have hlen : vals.length ≤ c := by
    calc vals.length = vals.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (Finset.univ.image f).card :=
        Finset.card_le_card (fun v hv => hsub v (List.mem_toFinset.mp hv))
      _ ≤ c := hf
  have hfold_mem : ∀ (m : ℕ) (h : Fin m → ℤ) (v : ℤ) (S : Finset (Fin n)) (k : Fin n),
      (∀ (j : Fin m), ∃ t : Fin n, h j = f t) →
      (∀ (S₀ : Finset (Fin n)) (x : Fin n),
        x ∈ foldFin n (fun q T => if f q = v then insert q T else T) S₀ ↔ x ∈ S₀ ∨ f x = v) := by
    intro _ _ v _ _ _ S₀ x
    have hgen : ∀ (p : ℕ) (g : Fin p → ℤ) (T₀ : Finset (Fin n)) (y : Fin n),
        (∀ q : Fin n, (∃ j : Fin p, g j = f q) → True) →
        ∀ (idx : Fin p → Fin n),
          y ∈ foldFin p (fun j T => if g j = v then insert (idx j) T else T) T₀ ↔
            y ∈ T₀ ∨ ∃ j : Fin p, idx j = y ∧ g j = v := by
      intro p
      induction p with
      | zero => intro g T₀ y _ _; simp
      | succ p ihp =>
        intro g T₀ y _ idx
        simp only [foldFin_succ,
          ihp (fun j => g j.succ) _ y (fun _ _ => trivial) (fun j => idx j.succ)]
        by_cases hg0 : g 0 = v
        · simp only [hg0, ↓reduceIte, Finset.mem_insert, Fin.exists_fin_succ]
          tauto
        · simp only [hg0, ↓reduceIte, Fin.exists_fin_succ, and_false, false_or]
    have := hgen n f S₀ x (fun _ _ => trivial) id
    simpa [id] using this
  constructor
  · intro k
    have hmem : f k ∈ vals := hcov_vals k
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem hmem
    refine ⟨⟨idx, lt_of_lt_of_le hidx hlen⟩, ?_⟩
    dsimp only [uniformDecompPure]
    change k ∈ foldFin n
      (fun q (S : Finset (Fin n)) =>
        match vals[idx]? with
        | none => S
        | some v => if f q = v then insert q S else S)
      (∅ : Finset (Fin n))
    rw [List.getElem?_eq_getElem hidx]
    exact (hfold_mem n f vals[idx] ∅ k (fun j => ⟨j, rfl⟩) ∅ k).mpr (Or.inr hval.symm)
  · intro r i hi j hj
    dsimp only [uniformDecompPure] at hi hj
    cases hget : vals[r.1]? with
    | none =>
      have hempty : foldFin n
          (fun q (S : Finset (Fin n)) =>
            match (none : Option ℤ) with
            | none => S
            | some v => if f q = v then insert q S else S)
          (∅ : Finset (Fin n)) = ∅ := by
        clear hi hj hget
        have hconst : ∀ (p : ℕ) (S : Finset (Fin n)), foldFin p (fun _ T => T) S = S := by
          intro p
          induction p with
          | zero => intro _; simp only [foldFin_zero]
          | succ p ihp => intro S; simp only [foldFin_succ]; exact ihp S
        exact hconst n ∅
      rw [hget] at hi
      simp [hempty] at hi
    | some v =>
      rw [hget] at hi hj
      have hi' := (hfold_mem n f v ∅ i (fun q => ⟨q, rfl⟩) ∅ i).mp hi
      have hj' := (hfold_mem n f v ∅ j (fun q => ⟨q, rfl⟩) ∅ j).mp hj
      simp only [Finset.notMem_empty, false_or] at hi' hj'
      exact hi'.trans hj'.symm

end Papers.arxiv_2309_01136
