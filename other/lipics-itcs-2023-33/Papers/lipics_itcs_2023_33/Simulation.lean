module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadev Chattopadhyay, Nikhil S. Mande,
   Swagato Sanyal, and Suhail Sherif, "Lifting to Parity Decision Trees via Stifling",
   lipics-itcs-2023-33, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.33. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_33.Defs
public import Papers.lipics_itcs_2023_33.LinearAlgebra
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Simulation Algorithms and Correctness (`Section 2`)

This module formalizes the simulation of parity decision trees and parity-constraint protocols
using `k`-stifled gadgets from "Lifting to Parity Decision Trees via Stifling"
(`lipics-itcs-2023-33`, DOI: `10.4230/LIPIcs.ITCS.2023.33`):

* `Papers.lipics_itcs_2023_33.rowReduce`: the `ROW-REDUCE` subroutine (`Algorithm 2`), with
  equivalence invariant (`claim14_rowReduce`).
* `Papers.lipics_itcs_2023_33.SimState`, `Papers.lipics_itcs_2023_33.ValidState`: simulation
  state invariants (`Claim 16`).
* `Papers.lipics_itcs_2023_33.claim17_completion`: completing the partial assignment for any
  consistent outer string (`Claim 17`).
-/

public section

namespace Papers.lipics_itcs_2023_33

open Cslib Cslib.BitString Finset Module

/-! ### Simulation State and `ROW-REDUCE` (`Algorithm 2`) -/

/-- A recorded entry `(M[i], A[i], marked_i)` in the simulation history. -/
structure SimEntry (n m : ℕ) where
  /-- The processed parity vector `M[i]`. -/
  parity : Fin n × Fin m → Bool
  /-- The recorded parity answer `A[i]`. -/
  ans : Bool
  /-- Which block (if any) this entry marked. -/
  marked : Option (Fin n)

/-- State maintained by the simulation algorithm (`Section 2.3`). -/
structure SimState (n m : ℕ) where
  /-- Processed parity entries `(M[i], A[i], marked_i)` in chronological order. -/
  entries : List (SimEntry n m)
  /-- Indices in `entries` of parities marking each block `j`. -/
  mark : Fin n → Finset ℕ
  /-- Currently unset coordinates within each block `j`. -/
  free : Fin n → Finset (Fin m)
  /-- Outer coordinates `x_j` queried so far. -/
  queried : Finset (Fin n)

/-- Initial simulation state at the root of the parity decision tree. -/
@[expose] def SimState.init (n m : ℕ) : SimState n m where
  entries := []
  mark := fun _ => ∅
  free := fun _ => Finset.univ
  queried := ∅

@[simp] theorem SimState.init_entries (n m : ℕ) : (SimState.init n m).entries = [] := rfl
@[simp] theorem SimState.init_mark (n m : ℕ) (j : Fin n) : (SimState.init n m).mark j = ∅ := rfl
@[simp] theorem SimState.init_free (n m : ℕ) (j : Fin n) :
    (SimState.init n m).free j = Finset.univ := rfl
@[simp] theorem SimState.init_queried (n m : ℕ) : (SimState.init n m).queried = ∅ := rfl

/-- An assignment `y` matches all processed parity entries stored in `entries`. -/
@[expose] def MatchesEntries {n m : ℕ} (entries : List (SimEntry n m))
    (y : Fin n × Fin m → Bool) : Prop :=
  ∀ e ∈ entries, e.parity ⬝ᵥ y = e.ans

/-- Restriction of a parity vector `P` to `S` inside block `j`, zeroed elsewhere on `Fin m`. -/
@[expose] def blockMask {n m : ℕ} (j : Fin n) (S : Finset (Fin m))
    (P : Fin n × Fin m → Bool) : Fin m → Bool :=
  fun c => if c ∈ S then P (j, c) else false

/-- Restriction of a parity vector `P` to block `j`. -/
@[expose] def blockVec {n m : ℕ} (j : Fin n) (P : Fin n × Fin m → Bool) : Fin m → Bool :=
  fun c => P (j, c)

private theorem blockMask_add {n m : ℕ} (j : Fin n) (S : Finset (Fin m))
    (P Q : Fin n × Fin m → Bool) :
    blockMask j S (P + Q) = blockMask j S P + blockMask j S Q := by
  ext c
  by_cases hc : c ∈ S <;> simp [blockMask, hc, Bool.zero_eq_false]

private theorem blockMask_smul {n m : ℕ} (j : Fin n) (S : Finset (Fin m)) (c : Bool)
    (P : Fin n × Fin m → Bool) :
    blockMask j S (c • P) = c • blockMask j S P := by
  ext a
  by_cases ha : a ∈ S <;> simp [blockMask, ha, Bool.mul_eq_and]

private theorem blockMask_sum {n m : ℕ} {α : Type*} (s : Finset α) (j : Fin n)
    (S : Finset (Fin m)) (f : α → (Fin n × Fin m → Bool)) :
    blockMask j S (∑ i ∈ s, f i) = ∑ i ∈ s, blockMask j S (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext c
    simp [blockMask, Bool.zero_eq_false]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, blockMask_add, ih, Finset.sum_insert ha]

private theorem dotProduct_smul_bool {ι : Type*} [Fintype ι] (c : Bool) (u v : ι → Bool) :
    (c • u) ⬝ᵥ v = c * (u ⬝ᵥ v) := by
  cases c
  · simp
  · simp

private theorem span_blockMask_mem_iff {n m : ℕ} (parities : ℕ → (Fin n × Fin m → Bool))
    (markJ : Finset ℕ) (freeJ : Finset (Fin m)) (j : Fin n)
    (P : Fin n × Fin m → Bool) :
    (toZModSpace (Fin m) (blockMask j freeJ P) ∈
        Submodule.span (ZMod 2)
          (Set.range fun i : markJ =>
            toZModSpace (Fin m) (blockMask j freeJ (parities i.1)))) ↔
      ∃ coeff : markJ → Bool,
        blockMask j freeJ P =
          ∑ i : markJ, coeff i • blockMask j freeJ (parities i.1) := by
  classical
  let e := (Fintype.equivFin markJ).symm
  let v : Fin (Fintype.card markJ) → (Fin m → Bool) :=
    fun r => blockMask j freeJ (parities (e r).1)
  have hrange : Set.range (fun i : markJ =>
      toZModSpace (Fin m) (blockMask j freeJ (parities i.1))) =
      Set.range (fun r => toZModSpace (Fin m) (v r)) := by
    ext z
    simp only [Set.mem_range, v]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, by simp⟩
    · rintro ⟨r, rfl⟩
      exact ⟨e r, rfl⟩
  rw [hrange, mem_span_zmod_iff_exists_bool]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i => c (e.symm i), ?_⟩
    rw [hc]
    refine Fintype.sum_equiv e (fun r => c r • v r)
      (fun i => c (e.symm i) • blockMask j freeJ (parities i.1)) fun r => ?_
    simp [v]
  · rintro ⟨coeff, hc⟩
    refine ⟨fun r => coeff (e r), ?_⟩
    rw [hc]
    exact Fintype.sum_equiv e.symm _ (fun r => coeff (e r) • v r) fun i => by simp [v]

/-- Recursive loop of `ROW-REDUCE` scanning blocks `j` from `idx` to `n - 1` (`Algorithm 2`). -/
noncomputable def rowReduceLoop {n m : ℕ} (parities : ℕ → (Fin n × Fin m → Bool))
    (answers : ℕ → Bool) (mark : Fin n → Finset ℕ) (free : Fin n → Finset (Fin m))
    (P : Fin n × Fin m → Bool) (b : Bool) (idx : ℕ) :
    (Fin n × Fin m → Bool) × Bool × Option (Fin n) :=
  if h : idx < n then
    let j : Fin n := ⟨idx, h⟩
    let prop := toZModSpace (Fin m) (blockMask j (free j) P) ∈
      Submodule.span (ZMod 2)
        (Set.range fun i : mark j =>
          toZModSpace (Fin m) (blockMask j (free j) (parities i.1)))
    by
      classical
      exact if hmem : prop then
        let coeff := Classical.choose
          ((span_blockMask_mem_iff parities (mark j) (free j) j P).mp hmem)
        let P' := P + ∑ i : mark j, coeff i • parities i.1
        let b' := b + ∑ i : mark j, coeff i * answers i.1
        rowReduceLoop parities answers mark free P' b' (idx + 1)
      else
        (P, b, some j)
  else
    (P, b, none)
termination_by n - idx

/-- Parity extraction from `SimState.entries`. -/
@[expose] def SimState.parityAt {n m : ℕ} (st : SimState n m) (i : ℕ) :
    Fin n × Fin m → Bool :=
  (st.entries.getD i ⟨0, false, none⟩).parity

theorem SimState.parityAt_eq {n m : ℕ} (st : SimState n m) (i : ℕ) :
    st.parityAt i = (st.entries.getD i ⟨0, false, none⟩).parity :=
  rfl

/-- Answer extraction from `SimState.entries`. -/
@[expose] def SimState.ansAt {n m : ℕ} (st : SimState n m) (i : ℕ) : Bool :=
  (st.entries.getD i ⟨0, false, none⟩).ans

/-- The `ROW-REDUCE` subroutine (`Algorithm 2`). -/
@[expose] noncomputable def rowReduce {n m : ℕ} (st : SimState n m)
    (P : Fin n × Fin m → Bool) : (Fin n × Fin m → Bool) × Bool × Option (Fin n) :=
  rowReduceLoop st.parityAt st.ansAt st.mark st.free P false 0

/-- The output parity and marked block of `rowReduceLoop` depend only on parities, `mark`, and
`free`, not on `answers` or `b`. -/
theorem rowReduceLoop_indep {n m : ℕ} (parities : ℕ → (Fin n × Fin m → Bool))
    (answers₁ answers₂ : ℕ → Bool) (mark : Fin n → Finset ℕ) (free : Fin n → Finset (Fin m))
    (P : Fin n × Fin m → Bool) (b₁ b₂ : Bool) (idx : ℕ) :
    (rowReduceLoop parities answers₁ mark free P b₁ idx).1 =
      (rowReduceLoop parities answers₂ mark free P b₂ idx).1 ∧
    (rowReduceLoop parities answers₁ mark free P b₁ idx).2.2 =
      (rowReduceLoop parities answers₂ mark free P b₂ idx).2.2 := by
  classical
  by_cases h : idx < n
  · unfold rowReduceLoop
    simp only [h, ↓reduceDIte]
    split_ifs with hmem
    · exact rowReduceLoop_indep parities answers₁ answers₂ mark free _ _ _ (idx + 1)
    · exact ⟨rfl, rfl⟩
  · unfold rowReduceLoop
    simp [h]
termination_by n - idx

/-- The output parity and marked block of `rowReduce` depend only on parities, `mark`, and
`free`. -/
theorem rowReduce_indep {n m : ℕ} {s₁ s₂ : SimState n m}
    (hp : s₁.parityAt = s₂.parityAt) (hm : s₁.mark = s₂.mark) (hf : s₁.free = s₂.free)
    (P : Fin n × Fin m → Bool) :
    (rowReduce s₁ P).1 = (rowReduce s₂ P).1 ∧ (rowReduce s₁ P).2.2 = (rowReduce s₂ P).2.2 := by
  rw [rowReduce, rowReduce, hp, hm, hf]
  exact rowReduceLoop_indep s₂.parityAt s₁.ansAt s₂.ansAt s₂.mark s₂.free P false false 0

private theorem rowReduceLoop_spec {n m : ℕ} (parities : ℕ → (Fin n × Fin m → Bool))
    (answers : ℕ → Bool) (mark : Fin n → Finset ℕ) (free : Fin n → Finset (Fin m))
    (hdisj : ∀ j i, i ∈ mark j → ∀ j₁ < j, ∀ c ∈ free j₁, parities i (j₁, c) = false)
    (P : Fin n × Fin m → Bool) (b : Bool) (idx : ℕ)
    (hP_lt : ∀ j₁ : Fin n, j₁.1 < idx → ∀ c ∈ free j₁, P (j₁, c) = false) :
    let res := rowReduceLoop parities answers mark free P b idx
    (∀ y, (∀ j i, i ∈ mark j → parities i ⬝ᵥ y = answers i) →
      P ⬝ᵥ y + b = res.1 ⬝ᵥ y + res.2.1) ∧
    (∀ j : Fin n, res.2.2 = some j → idx ≤ j.1 ∧
      (∀ j₁ < j, ∀ c ∈ free j₁, res.1 (j₁, c) = false) ∧
      toZModSpace (Fin m) (blockMask j (free j) res.1) ∉
        Submodule.span (ZMod 2)
          (Set.range fun i : mark j =>
            toZModSpace (Fin m) (blockMask j (free j) (parities i.1)))) ∧
    (res.2.2 = none → ∀ j₁ c, c ∈ free j₁ → res.1 (j₁, c) = false) := by
  classical
  by_cases h : idx < n
  · let j : Fin n := ⟨idx, h⟩
    let prop := toZModSpace (Fin m) (blockMask j (free j) P) ∈
      Submodule.span (ZMod 2)
        (Set.range fun i : mark j =>
          toZModSpace (Fin m) (blockMask j (free j) (parities i.1)))
    by_cases hmem : prop
    · let coeff :=
        Classical.choose ((span_blockMask_mem_iff parities (mark j) (free j) j P).mp hmem)
      have hcoeff : blockMask j (free j) P =
          ∑ i : mark j, coeff i • blockMask j (free j) (parities i.1) :=
        Classical.choose_spec
          ((span_blockMask_mem_iff parities (mark j) (free j) j P).mp hmem)
      let P' := P + ∑ i : mark j, coeff i • parities i.1
      let b' := b + ∑ i : mark j, coeff i * answers i.1
      have hP'_lt : ∀ j₁ : Fin n, j₁.1 < idx + 1 → ∀ c ∈ free j₁, P' (j₁, c) = false := by
        intro j₁ hj₁ c hc
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj₁ with hlt | heq
        · have hp := hP_lt j₁ hlt c hc
          have hsum : (∑ i : mark j, coeff i • parities i.1) (j₁, c) = false := by
            rw [Finset.sum_apply]
            refine Finset.sum_eq_zero fun i _ => ?_
            have hjlt : j₁ < j := hlt
            have h0 := hdisj j i.1 i.2 j₁ hjlt c hc
            simp [h0, Bool.mul_eq_and, Bool.zero_eq_false]
          change P (j₁, c) + (∑ i : mark j, coeff i • parities i.1) (j₁, c) = false
          rw [hp, hsum]
          decide
        · have hfj : j₁ = j := Fin.ext heq
          subst hfj
          have hc' := congrFun hcoeff c
          simp only [blockMask, hc, ↓reduceIte] at hc'
          have hsum : (∑ i : mark j, coeff i • parities i.1) (j, c) =
              ∑ i : mark j, coeff i • blockMask j (free j) (parities i.1) c := by
            rw [Finset.sum_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [blockMask, hc, Bool.mul_eq_and]
          have hc'' : P (j, c) = (∑ i : mark j, coeff i • parities i.1) (j, c) := by
            rw [hsum, hc']
            simp [Finset.sum_apply]
          change P (j, c) + (∑ i : mark j, coeff i • parities i.1) (j, c) = false
          rw [← hc'']
          cases P (j, c) <;> decide
      have ih := rowReduceLoop_spec parities answers mark free hdisj P' b' (idx + 1) hP'_lt
      have hrun : rowReduceLoop parities answers mark free P b idx =
          rowReduceLoop parities answers mark free P' b' (idx + 1) := by
        conv_lhs => rw [rowReduceLoop]
        simp only [eq_true h, ↓reduceDIte]
        split_ifs with h_1
        · rfl
        · exact absurd hmem h_1
      rw [hrun]
      refine ⟨fun y hy => ?_, fun j' hj' => ?_, ih.2.2⟩
      · have hih := ih.1 y hy
        rw [← hih]
        have hdot : P' ⬝ᵥ y + b' = P ⬝ᵥ y + b := by
          have hsumdot : (∑ i : mark j, coeff i • parities i.1) ⬝ᵥ y =
              ∑ i : mark j, coeff i * answers i.1 := by
            rw [sum_dotProduct]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [dotProduct_smul_bool, hy j i.1 i.2]
          dsimp only [P', b']
          rw [add_dotProduct, hsumdot]
          generalize (∑ i : mark j, coeff i * answers i.1) = s
          cases P ⬝ᵥ y <;> cases b <;> cases s <;> decide
        exact hdot.symm
      · have hj'' := ih.2.1 j' hj'
        exact ⟨Nat.le_of_succ_le hj''.1, hj''.2.1, hj''.2.2⟩
    · have hrun : rowReduceLoop parities answers mark free P b idx = (P, b, some j) := by
        conv_lhs => rw [rowReduceLoop]
        simp only [eq_true h, ↓reduceDIte]
        split_ifs with h_1
        · exact absurd h_1 hmem
        · rfl
      rw [hrun]
      refine ⟨fun _ _ => rfl, fun j' hj' => ?_, fun hnone => by contradiction⟩
      cases hj'
      exact ⟨le_rfl, fun j₁ hj₁ c hc => hP_lt j₁ hj₁ c hc, hmem⟩
  · have hrun : rowReduceLoop parities answers mark free P b idx = (P, b, none) := by
      conv_lhs => rw [rowReduceLoop]
      simp [h]
    rw [hrun]
    refine ⟨fun _ _ => rfl, fun j' hj' => by contradiction, fun _ j₁ c hc => ?_⟩
    exact hP_lt j₁ (lt_of_lt_of_le j₁.2 (not_lt.mp h)) c hc
termination_by n - idx

/-- Simulation state validity invariants (`Claim 16` + block/query book-keeping). -/
structure ValidState {n m : ℕ} (k : ℕ) (st : SimState n m) : Prop where
  /-- Every index in `mark j` is a valid index into `entries`. -/
  mark_lt : ∀ j i, i ∈ st.mark j → i < st.entries.length
  /-- `mark j` records exactly the entries that marked block `j`. -/
  mark_spec : ∀ (i : ℕ) (hi : i < st.entries.length) (j : Fin n),
    i ∈ st.mark j ↔ (st.entries[i]'hi).marked = some j
  /-- Disjointness invariant (`Claim 16`, part 1). -/
  disjoint_mark_lt : ∀ (i : ℕ) (hi : i < st.entries.length),
    match (st.entries[i]'hi).marked with
    | some j => ∀ j₁ < j, ∀ c ∈ st.free j₁, (st.entries[i]'hi).parity (j₁, c) = false
    | none => ∀ j₁ c, c ∈ st.free j₁ → (st.entries[i]'hi).parity (j₁, c) = false
  /-- Linear independence invariant (`Claim 16`, part 2). -/
  linIndep : ∀ j : Fin n, LinearIndependent (ZMod 2)
    (fun (i : st.mark j) (c : st.free j) =>
      bitEquiv.symm ((st.entries[i.1]'(mark_lt j i.1 i.2)).parity (j, c.1)))
  /-- Each block is marked at most `k` times. -/
  mark_card_le : ∀ j : Fin n, (st.mark j).card ≤ k
  /-- Queried blocks have exactly `k` marks and `k` remaining free variables. -/
  queried_spec : ∀ j : Fin n, j ∈ st.queried → (st.mark j).card = k ∧ (st.free j).card = k
  /-- Unqueried blocks still have all `m` variables free. -/
  free_univ_of_not_queried : ∀ j : Fin n, j ∉ st.queried → st.free j = Finset.univ

/-- Initial state satisfies `ValidState`. -/
theorem validState_init {n m : ℕ} (k : ℕ) : ValidState k (SimState.init n m) where
  mark_lt _ _ hi := by simp [SimState.init] at hi
  mark_spec i hi _ := by simp [SimState.init] at hi
  disjoint_mark_lt i hi := by simp [SimState.init] at hi
  linIndep j := by
    rw [Fintype.linearIndependent_iff]
    intro c _ i
    exact absurd i.2 (Finset.notMem_empty _)
  mark_card_le _ := by simp [SimState.init]
  queried_spec _ hj := by simp [SimState.init] at hj
  free_univ_of_not_queried _ _ := rfl

private theorem ValidState.disjoint_helper {n m k : ℕ} {st : SimState n m}
    (hst : ValidState k st) :
    ∀ j i, i ∈ st.mark j → ∀ j₁ < j, ∀ c ∈ st.free j₁, st.parityAt i (j₁, c) = false := by
  intro j i hi j₁ hj₁ c hc
  have hlt := hst.mark_lt j i hi
  have hm := (hst.mark_spec i hlt j).mp hi
  have hd := hst.disjoint_mark_lt i hlt
  rw [hm] at hd
  simpa [SimState.parityAt, List.getD_eq_getElem?_getD, hlt] using hd j₁ hj₁ c hc

/-- **`Claim 14`** (correctness of `ROW-REDUCE`): for any assignment matching all prior entries,
the original parity query `P` equals `P' + b` where `(P', b, j) = rowReduce st P`. -/
theorem claim14_rowReduce {n m k : ℕ} {st : SimState n m} (hst : ValidState k st)
    (P : Fin n × Fin m → Bool) (y : Fin n × Fin m → Bool)
    (hy : MatchesEntries st.entries y) :
    let res := rowReduce st P
    (P ⬝ᵥ y = false ↔ res.1 ⬝ᵥ y = res.2.1) ∧
    P ⬝ᵥ y = res.1 ⬝ᵥ y + res.2.1 := by
  have hspec := rowReduceLoop_spec st.parityAt st.ansAt st.mark st.free hst.disjoint_helper
    P false 0 (fun j₁ hj₁ => absurd hj₁ (Nat.not_lt_zero _))
  have hy' : ∀ j i, i ∈ st.mark j → st.parityAt i ⬝ᵥ y = st.ansAt i := by
    intro j i hi
    have hlt := hst.mark_lt j i hi
    simpa [SimState.parityAt, SimState.ansAt, List.getD_eq_getElem?_getD, hlt] using
      hy _ (List.getElem_mem hlt)
  have hdot := hspec.1 y hy'
  change P ⬝ᵥ y + false = (rowReduce st P).1 ⬝ᵥ y + (rowReduce st P).2.1 at hdot
  have hbool : ∀ a : Bool, a + false = a := by decide
  rw [hbool] at hdot
  refine ⟨?_, hdot⟩
  rw [hdot]
  cases (rowReduce st P).1 ⬝ᵥ y <;> cases (rowReduce st P).2.1 <;> decide

/-- A queried block (`(mark j).card = (free j).card`) spans all vectors on `free j`, so
`rowReduce` never marks an already-queried block. -/
theorem rowReduce_ne_some_of_queried {n m k : ℕ} {st : SimState n m} (hst : ValidState k st)
    (P : Fin n × Fin m → Bool) {j : Fin n} (hj : j ∈ st.queried) :
    (rowReduce st P).2.2 ≠ some j := by
  classical
  have hspec := rowReduceLoop_spec st.parityAt st.ansAt st.mark st.free hst.disjoint_helper
    P false 0 (fun j₁ hj₁ => absurd hj₁ (Nat.not_lt_zero _))
  intro hsome
  have hnot := (hspec.2.1 j hsome).2.2
  apply hnot
  obtain ⟨hm, hf⟩ := hst.queried_spec j hj
  have hli := hst.linIndep j
  let v : st.mark j → (st.free j → ZMod 2) := fun i c =>
    bitEquiv.symm ((st.entries[i.1]'(hst.mark_lt j i.1 i.2)).parity (j, c.1))
  have hv_span : Submodule.span (ZMod 2) (Set.range v) = ⊤ := by
    let b := Basis.span hli
    have hrank : finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) =
        finrank (ZMod 2) (st.free j → ZMod 2) := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_coe, hm, ← hf, ← Fintype.card_coe,
        ← Module.finrank_fintype_fun_eq_card (ZMod 2)]
    exact Submodule.eq_top_of_finrank_eq hrank
  let resP := (rowReduce st P).1
  have hmem : (fun c : st.free j => bitEquiv.symm (resP (j, c.1))) ∈
      Submodule.span (ZMod 2) (Set.range v) := by
    rw [hv_span]
    trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨cZ, hcZ⟩ := hmem
  let coeff : st.mark j → Bool := fun i => bitEquiv (cZ i)
  have heq_mask : blockMask j (st.free j) resP =
      ∑ i : st.mark j, coeff i • blockMask j (st.free j) (st.parityAt i.1) := by
    ext a
    rw [Finset.sum_apply]
    by_cases ha : a ∈ st.free j
    · apply bitEquiv.symm.injective
      have hca := congrFun hcZ ⟨a, ha⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v] at hca
      rw [map_sum]
      simp only [blockMask, ha, ↓reduceIte, Pi.smul_apply, smul_eq_mul, map_mul,
        bitEquiv.symm_apply_apply, coeff]
      have hp (i : st.mark j) :
          st.parityAt i.1 (j, a) = (st.entries[i.1]'(hst.mark_lt j i.1 i.2)).parity (j, a) := by
        have hlt := hst.mark_lt j i.1 i.2
        simp [SimState.parityAt, List.getD_eq_getElem?_getD, hlt]
      simp only [hp]
      exact hca.symm
    · simp [blockMask, ha, Bool.mul_eq_and]
  exact (span_blockMask_mem_iff st.parityAt (st.mark j) (st.free j) j resP).mpr ⟨coeff, heq_mask⟩

/-- Evaluate a parity on the fixed part of a partial assignment `pa`. -/
@[expose] def evalOnPa {n m : ℕ} (pa : Fin n → PartialAssignment (Fin m))
    (P : Fin n × Fin m → Bool) : Bool :=
  P ⬝ᵥ (fun p => (pa p.1 p.2).getD false)

theorem evalOnPa_eq_dotProduct {n m : ℕ} {st : SimState n m}
    {pa : Fin n → PartialAssignment (Fin m)} (hpa : ∀ j, (pa j).free = st.free j)
    {P : Fin n × Fin m → Bool} (hP : ∀ j c, c ∈ st.free j → P (j, c) = false)
    {y : Fin n × Fin m → Bool} (hy : ∀ j, (pa j).Agrees (fun c => y (j, c))) :
    P ⬝ᵥ y = evalOnPa pa P := by
  simp only [evalOnPa, dotProduct]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hc : p.2 ∈ st.free p.1
  · rw [hP p.1 p.2 hc]
    simp [Bool.mul_eq_and]
  · have hnf : p.2 ∉ (pa p.1).free := by simpa [hpa p.1] using hc
    cases h : pa p.1 p.2 with
    | none => exact absurd (PartialAssignment.mem_free.mpr h) hnf
    | some b =>
      have hyb := hy p.1 p.2 b h
      simp [hyb]

/-- Invariant linking partial assignments `pa` and outer input `x` (`Section 2.5`). -/
structure PaValid {n m : ℕ} (g : (Fin m → Bool) → Bool) (st : SimState n m)
    (pa : Fin n → PartialAssignment (Fin m)) (x : Fin n → Bool) : Prop where
  /-- Free variables in `pa j` match `st.free j`. -/
  free_eq : ∀ j : Fin n, (pa j).free = st.free j
  /-- Any queried block has all its completions evaluating `g` to `x j`. -/
  eval_queried : ∀ j ∈ st.queried, ∀ u : Fin m → Bool, (pa j).Agrees u → g u = x j
  /-- Every unmarked entry already evaluates on the fixed bits of `pa` to its recorded answer. -/
  unmarked_ans : ∀ e ∈ st.entries, e.marked = none → e.ans = evalOnPa pa e.parity

/-- Initial partial assignment `(fun _ _ => none)` satisfies `PaValid`. -/
theorem paValid_init {n m : ℕ} (g : (Fin m → Bool) → Bool) (x : Fin n → Bool) :
    PaValid g (SimState.init n m) (fun _ _ => none) x where
  free_eq j := by
    ext c
    simp [SimState.init]
  eval_queried j hj := by simp [SimState.init] at hj
  unmarked_ans _ he := by simp [SimState.init] at he

/-- Updating `pa` when pushing an unmarked entry preserves `PaValid`. -/
theorem PaValid.pushUnmarked {n m : ℕ} {g : (Fin m → Bool) → Bool}
    {st : SimState n m} {pa : Fin n → PartialAssignment (Fin m)} {x : Fin n → Bool}
    (hpa : PaValid g st pa x) (P : Fin n × Fin m → Bool) :
    PaValid g
      { entries := st.entries ++ [⟨(rowReduce st P).1, evalOnPa pa (rowReduce st P).1, none⟩]
        mark := st.mark
        free := st.free
        queried := st.queried } pa x where
  free_eq := hpa.free_eq
  eval_queried := hpa.eval_queried
  unmarked_ans e he hm := by
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hpa.unmarked_ans e he hm
    · rfl

/-- Updating `pa` when pushing a marked entry preserves `PaValid`. -/
theorem PaValid.pushMarked {n m : ℕ} {g : (Fin m → Bool) → Bool}
    {st : SimState n m} {pa : Fin n → PartialAssignment (Fin m)} {x : Fin n → Bool}
    (hpa : PaValid g st pa x) (P : Fin n × Fin m → Bool) (ans' : Bool) (j : Fin n) :
    PaValid g
      { entries := st.entries ++ [⟨(rowReduce st P).1, ans', some j⟩]
        mark := Function.update st.mark j (insert st.entries.length (st.mark j))
        free := st.free
        queried := st.queried } pa x where
  free_eq := hpa.free_eq
  eval_queried := hpa.eval_queried
  unmarked_ans e he hm := by
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hpa.unmarked_ans e he hm
    · simp at hm

/-- Pushing an unmarked entry preserves `ValidState`. -/
theorem ValidState.pushUnmarked {n m k : ℕ} {st : SimState n m} (hst : ValidState k st)
    {P : Fin n × Fin m → Bool} (ans' : Bool)
    (hnone : (rowReduce st P).2.2 = none) :
    ValidState k
      { entries := st.entries ++ [⟨(rowReduce st P).1, ans', none⟩]
        mark := st.mark
        free := st.free
        queried := st.queried } := by
  have hspec := rowReduceLoop_spec st.parityAt st.ansAt st.mark st.free hst.disjoint_helper
    P false 0 (fun j₁ hj₁ => absurd hj₁ (Nat.not_lt_zero _))
  have hnone' := hspec.2.2 hnone
  let eNew : SimEntry n m := ⟨(rowReduce st P).1, ans', none⟩
  refine
    { mark_lt := fun j i hi => by
        simp only [List.length_append, List.length_singleton]
        exact Nat.lt_succ_of_lt (hst.mark_lt j i hi)
      mark_spec := fun i hi j => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa using hi) with hlt | heq
        · simp only [List.getElem_append_left hlt]
          exact hst.mark_spec i hlt j
        · subst heq
          simp only [List.getElem_concat_length, reduceCtorEq, iff_false]
          intro hm
          exact Nat.lt_irrefl _ (hst.mark_lt j _ hm)
      disjoint_mark_lt := fun i hi => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa using hi) with hlt | heq
        · simp only [List.getElem_append_left hlt]
          exact hst.disjoint_mark_lt i hlt
        · subst heq
          simpa [eNew, rowReduce] using hnone'
      linIndep := fun j => by
        have hli := hst.linIndep j
        convert hli using 1
        ext i c
        simp [List.getElem_append_left (hst.mark_lt j i.1 i.2)]
      mark_card_le := hst.mark_card_le
      queried_spec := hst.queried_spec
      free_univ_of_not_queried := hst.free_univ_of_not_queried }

/-- Appending a new entry marking block `j` (with `(st.mark j).card < k`) preserves `ValidState`. -/
theorem ValidState.pushMarked {n m k : ℕ} {st : SimState n m} (hst : ValidState k st)
    {P : Fin n × Fin m → Bool} (ans' : Bool) {j : Fin n}
    (hsome : (rowReduce st P).2.2 = some j) (hlt_k : (st.mark j).card < k) :
    ValidState k
      { entries := st.entries ++ [⟨(rowReduce st P).1, ans', some j⟩]
        mark := Function.update st.mark j (insert st.entries.length (st.mark j))
        free := st.free
        queried := st.queried } := by
  classical
  have hspec := rowReduceLoop_spec st.parityAt st.ansAt st.mark st.free hst.disjoint_helper
    P false 0 (fun j₁ hj₁ => absurd hj₁ (Nat.not_lt_zero _))
  have hsome' := hspec.2.1 j hsome
  have hj_nq : j ∉ st.queried := fun hq => rowReduce_ne_some_of_queried hst P hq hsome
  have hj_univ : st.free j = Finset.univ := hst.free_univ_of_not_queried j hj_nq
  let idx := st.entries.length
  let eNew : SimEntry n m := ⟨(rowReduce st P).1, ans', some j⟩
  let newEntries := st.entries ++ [eNew]
  let newMark := Function.update st.mark j (insert idx (st.mark j))
  have hmark_lt : ∀ j' i, i ∈ newMark j' → i < newEntries.length := by
    have hlen : newEntries.length = st.entries.length + 1 := by simp [newEntries]
    intro j' i hi
    rw [hlen]
    rcases eq_or_ne j' j with rfl | hne
    · simp only [newMark, Function.update_self, mem_insert] at hi
      rcases hi with rfl | hi'
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hst.mark_lt j' i hi')
    · simp only [newMark, Function.update_of_ne hne] at hi
      exact Nat.lt_succ_of_lt (hst.mark_lt j' i hi)
  have hmark_spec : ∀ (i : ℕ) (hi : i < newEntries.length) (j' : Fin n),
      i ∈ newMark j' ↔ (newEntries[i]'hi).marked = some j' := by
    intro i hi j'
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa [newEntries] using hi) with hlt | heq
    · have hin : i < st.entries.length := hlt
      simp only [newEntries, List.getElem_append_left hlt]
      rcases eq_or_ne j' j with rfl | hne
      · simp only [newMark, Function.update_self, mem_insert,
          show i ≠ idx from Nat.ne_of_lt hin, false_or]
        exact hst.mark_spec i hin j'
      · simp only [newMark, Function.update_of_ne hne]
        exact hst.mark_spec i hin j'
    · subst heq
      simp only [newEntries, List.getElem_concat_length, eNew, Option.some.injEq]
      rcases eq_or_ne j' j with rfl | hne
      · simp [newMark, idx]
      · simp only [newMark, Function.update_of_ne hne]
        refine ⟨fun hi' => absurd (hst.mark_lt j' _ hi') (Nat.lt_irrefl _),
          fun h => absurd h.symm hne⟩
  have hdisj : ∀ (i : ℕ) (hi : i < newEntries.length),
      match (newEntries[i]'hi).marked with
      | some j' => ∀ j₁ < j', ∀ c ∈ st.free j₁, (newEntries[i]'hi).parity (j₁, c) = false
      | none => ∀ j₁ c, c ∈ st.free j₁ → (newEntries[i]'hi).parity (j₁, c) = false := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa [newEntries] using hi) with hlt | heq
    · simp only [newEntries, List.getElem_append_left hlt]
      exact hst.disjoint_mark_lt i hlt
    · subst heq
      simpa [newEntries, eNew, rowReduce] using hsome'.2.1
  have hli : ∀ j' : Fin n, LinearIndependent (ZMod 2)
      (fun (i : newMark j') (c : st.free j') =>
        bitEquiv.symm ((newEntries[i.1]'(hmark_lt j' i.1 i.2)).parity (j', c.1))) := by
    intro j'
    rcases eq_or_ne j' j with rfl | hne
    · let r := Fintype.card (st.mark j')
      let e : Fin r ≃ st.mark j' := (Fintype.equivFin (st.mark j')).symm
      let vOld : Fin r → (st.free j' → ZMod 2) :=
        (fun i c => bitEquiv.symm ((st.entries[i.1]'(hst.mark_lt j' i.1 i.2)).parity (j', c.1))) ∘
          e
      have hvOld_li : LinearIndependent (ZMod 2) vOld :=
        (hst.linIndep j').comp e e.injective
      let w : st.free j' → ZMod 2 := fun c => bitEquiv.symm ((rowReduce st P).1 (j', c.1))
      have hw_not_mem : w ∉ Submodule.span (ZMod 2) (Set.range vOld) := by
        intro hw
        apply hsome'.2.2
        rw [Submodule.mem_span_range_iff_exists_fun] at hw
        obtain ⟨cZ, hcZ⟩ := hw
        have heq_mask : blockMask j' (st.free j') (rowReduce st P).1 =
            ∑ i : st.mark j', bitEquiv (cZ (e.symm i)) •
              blockMask j' (st.free j') (st.parityAt i.1) := by
          ext a
          rw [Finset.sum_apply]
          by_cases ha : a ∈ st.free j'
          · apply bitEquiv.symm.injective
            have hca := congrFun hcZ ⟨a, ha⟩
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vOld, w,
              Function.comp_apply] at hca
            rw [map_sum]
            simp only [blockMask, ha, ↓reduceIte, Pi.smul_apply, smul_eq_mul, map_mul,
              bitEquiv.symm_apply_apply]
            have hsum_eq :
                ∑ i : st.mark j', cZ (e.symm i) * bitEquiv.symm (st.parityAt i.1 (j', a)) =
                  ∑ x : Fin r, cZ x * bitEquiv.symm
                    ((st.entries[(e x).1]'(hst.mark_lt j' (e x).1 (e x).2)).parity (j', a)) := by
              refine (Fintype.sum_equiv e.symm _ _ fun i => ?_)
              have hlt := hst.mark_lt j' i.1 i.2
              simp [SimState.parityAt, List.getD_eq_getElem?_getD, hlt]
            rw [hsum_eq]
            exact hca.symm
          · simp only [blockMask, ha, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Bool.mul_eq_and,
              Bool.and_false]
            exact (Finset.sum_eq_zero fun _ _ => rfl).symm
        exact (span_blockMask_mem_iff st.parityAt (st.mark j') (st.free j') j' _).mpr
          ⟨_, heq_mask⟩
      have hsnoc_li : LinearIndependent (ZMod 2)
          (Fin.snoc (α := fun _ => st.free j' → ZMod 2) vOld w) :=
        linearIndependent_snoc_of_notMem_span hvOld_li hw_not_mem
      have hidx_nmem : idx ∉ st.mark j' := fun hm => Nat.lt_irrefl _ (hst.mark_lt j' idx hm)
      let eNew : newMark j' ≃ Fin (r + 1) :=
        { toFun := fun i =>
            if h : i.1 = idx then Fin.last r
            else
              let i' : st.mark j' := ⟨i.1, by
                have hi := i.2
                simp only [newMark, Function.update_self, mem_insert] at hi
                exact hi.resolve_left h⟩
              (e.symm i').castSucc
          invFun := fun a =>
            if ha : a.1 < r then ⟨(e ⟨a.1, ha⟩).1, by simp [newMark, (e ⟨a.1, ha⟩).2]⟩
            else ⟨idx, by simp [newMark]⟩
          left_inv := fun i => by
            dsimp only
            by_cases hi : i.1 = idx
            · simp only [eq_true hi, ↓reduceDIte]
              split_ifs with h
              · exfalso; simp at h
              · exact Subtype.ext hi.symm
            · simp only [eq_false hi, ↓reduceDIte]
              split_ifs with h
              · apply Subtype.ext
                dsimp only
                exact congrArg Subtype.val (e.apply_symm_apply _)
              · exfalso
                exact h (e.symm _).isLt
          right_inv := fun a => by
            dsimp only
            by_cases ha : a.1 < r
            · have hne_idx : (e ⟨a.1, ha⟩).1 ≠ idx :=
                Nat.ne_of_lt (hst.mark_lt j' _ (e ⟨a.1, ha⟩).2)
              simp only [eq_true ha, ↓reduceDIte, eq_false hne_idx]
              exact Fin.ext (by simp)
            · simp only [eq_false ha, ↓reduceDIte]
              exact Fin.ext (by simp only [Fin.val_last]; omega) }
      have hfun : (fun (i : newMark j') (c : st.free j') =>
          bitEquiv.symm ((newEntries[i.1]'(hmark_lt j' i.1 i.2)).parity (j', c.1))) =
          (fun i => Fin.snoc (α := fun _ => st.free j' → ZMod 2) vOld w (eNew i)) := by
        ext i c
        simp only [eNew, Equiv.coe_fn_mk]
        by_cases hi : i.1 = idx
        · simp only [eq_true hi, ↓reduceDIte]
          simp [hi, newEntries, idx, w]
          rfl
        · simp only [eq_false hi, ↓reduceDIte]
          have hlt : i.1 < st.entries.length := by
            have hi' := i.2
            simp only [newMark, Function.update_self, mem_insert] at hi'
            exact hst.mark_lt j' i.1 (hi'.resolve_left hi)
          simp [newEntries, List.getElem_append_left hlt, vOld]
      rw [hfun]
      exact hsnoc_li.comp eNew eNew.injective
    · have hli := hst.linIndep j'
      have hupd : newMark j' = st.mark j' := by simp [newMark, hne]
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hi' : i.1 ∈ st.mark j' := hupd ▸ i.2
      let c' : st.mark j' → ZMod 2 := fun a => c ⟨a.1, hupd.symm ▸ a.2⟩
      have hc' : ∑ a : st.mark j', c' a •
          (fun d : st.free j' =>
            bitEquiv.symm ((st.entries[a.1]'(hst.mark_lt j' a.1 a.2)).parity (j', d.1))) = 0 := by
        rw [← hc]
        refine (Fintype.sum_equiv (Equiv.subtypeEquivRight fun x => by simp [hupd]) _ _
          fun a => ?_).symm
        ext d
        have ha_lt := hst.mark_lt j' a.1 (hupd ▸ a.2)
        simp [c', newEntries, List.getElem_append_left ha_lt]
      exact Fintype.linearIndependent_iff.mp hli c' hc' ⟨i.1, hi'⟩
  refine
    { mark_lt := hmark_lt
      mark_spec := hmark_spec
      disjoint_mark_lt := hdisj
      linIndep := hli
      mark_card_le := fun j' => by
        rcases eq_or_ne j' j with rfl | hne
        · have hidx : idx ∉ st.mark j' := fun hm => Nat.lt_irrefl _ (hst.mark_lt j' idx hm)
          dsimp only
          rw [Function.update_self, card_insert_of_notMem hidx]
          exact hlt_k
        · dsimp only
          rw [Function.update_of_ne hne]
          exact hst.mark_card_le j'
      queried_spec := fun j' hj' => by
        have hne : j' ≠ j := fun h => hj_nq (h ▸ hj')
        simpa [newMark, hne] using hst.queried_spec j' hj'
      free_univ_of_not_queried := hst.free_univ_of_not_queried }

/-- Linear independence of `st.mark j` vectors on `Fin m` when `j ∉ st.queried`
(`st.free j = univ`), reindexed by `Fin (Fintype.card (st.mark j))`. -/
@[expose] noncomputable def validBlockBasisVecs {n m : ℕ} (st : SimState n m) (j : Fin n) :
    Fin (Fintype.card (st.mark j)) → (Fin m → Bool) :=
  let e := (Fintype.equivFin (st.mark j)).symm
  fun i => blockVec j (st.parityAt (e i).1)

theorem linearIndependent_validBlockBasisVecs {n m k : ℕ} {st : SimState n m}
    (hst : ValidState k st) {j : Fin n} (_hj : j ∉ st.queried) :
    LinearIndependent (ZMod 2)
      (fun i => toZModSpace (Fin m) (validBlockBasisVecs st j i)) := by
  classical
  let e := (Fintype.equivFin (st.mark j)).symm
  have hli := (hst.linIndep j).comp e e.injective
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc i
  apply hli c _ i
  ext ⟨a, ha⟩
  have ha' := congrFun hc a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, validBlockBasisVecs,
    toZModSpace_apply, blockVec, SimState.parityAt, List.getD_eq_getElem?_getD,
    Pi.zero_apply] at ha'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Pi.zero_apply]
  refine Eq.trans ?_ ha'
  refine Finset.sum_congr rfl fun x _ => ?_
  have hlt := hst.mark_lt j (e x).1 (e x).2
  rw [show ((Fintype.equivFin (st.mark j)).symm x) = e x from rfl, List.getElem?_eq_getElem hlt]
  rfl

/-- Shrinking block `j`'s free variables to `S = findVars hv` and adding `j` to `queried`
preserves `ValidState`. -/
theorem ValidState.shrinkBlock {n m k : ℕ} {st : SimState n m} (hst : ValidState k st)
    {j : Fin n} (hj_nq : j ∉ st.queried) (hm_eq : (st.mark j).card = k) :
    let hv := linearIndependent_validBlockBasisVecs hst hj_nq
    let S := findVars hv
    ValidState k
      { entries := st.entries
        mark := st.mark
        free := Function.update st.free j S
        queried := insert j st.queried } := by
  classical
  intro hv S
  let newFree := Function.update st.free j S
  have hsub : S ⊆ st.free j := by
    rw [hst.free_univ_of_not_queried j hj_nq]
    exact Finset.subset_univ S
  have hli : ∀ j' : Fin n, LinearIndependent (ZMod 2)
      (fun (i : st.mark j') (c : newFree j') =>
        bitEquiv.symm ((st.entries[i.1]'(hst.mark_lt j' i.1 i.2)).parity (j', c.1))) := by
    intro j'
    rcases eq_or_ne j' j with rfl | hne
    · have hfv := linearIndependent_findVars hv
      let e := (Fintype.equivFin (st.mark j')).symm
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hc' : ∑ x : Fin (Fintype.card (st.mark j')), c (e x) •
          (fun d : S => toZModSpace (Fin m) (validBlockBasisVecs st j' x) d.1) = 0 := by
        ext ⟨d, hd⟩
        have hcd := congrFun hc ⟨d, by simpa [newFree] using hd⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcd ⊢
        refine (Fintype.sum_equiv e _ _ fun x => ?_).trans hcd
        have hlt := hst.mark_lt j' (e x).1 (e x).2
        simp only [validBlockBasisVecs, SimState.parityAt, blockVec, toZModSpace_apply,
          List.getD_eq_getElem?_getD, e]
        rw [List.getElem?_eq_getElem hlt]
        rfl
      have hz := Fintype.linearIndependent_iff.mp hfv (fun x => c (e x)) hc' (e.symm i)
      simpa using hz
    · have hfn : newFree j' = st.free j' := Function.update_of_ne hne _ _
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hc' : ∑ a : st.mark j', c a •
          (fun d : st.free j' =>
            bitEquiv.symm ((st.entries[a.1]'(hst.mark_lt j' a.1 a.2)).parity (j', d.1))) = 0 := by
        ext ⟨d, hd⟩
        simpa [hfn] using congrFun hc ⟨d, hfn ▸ hd⟩
      exact Fintype.linearIndependent_iff.mp (hst.linIndep j') c hc' i
  refine
    { mark_lt := hst.mark_lt
      mark_spec := hst.mark_spec
      disjoint_mark_lt := fun i hi => by
        have hd := hst.disjoint_mark_lt i hi
        cases hmark : (st.entries[i]'hi).marked with
        | some j' =>
          rw [hmark] at hd
          intro j₁ hj₁ c hc
          rcases eq_or_ne j₁ j with rfl | hne
          · exact hd j₁ hj₁ c (hsub (by simpa [newFree] using hc))
          · exact hd j₁ hj₁ c (by simpa [newFree, hne] using hc)
        | none =>
          rw [hmark] at hd
          intro j₁ c hc
          rcases eq_or_ne j₁ j with rfl | hne
          · exact hd j₁ c (hsub (by simpa [newFree] using hc))
          · exact hd j₁ c (by simpa [newFree, hne] using hc)
      linIndep := hli
      mark_card_le := hst.mark_card_le
      queried_spec := fun j' hj' => by
        rcases eq_or_ne j' j with rfl | hne
        · dsimp only
          rw [Function.update_self]
          exact ⟨hm_eq, by rw [card_findVars hv, Fintype.card_coe, hm_eq]⟩
        · have hj'_old : j' ∈ st.queried := by
            simpa [mem_insert, hne] using hj'
          simpa [newFree, hne] using hst.queried_spec j' hj'_old
      free_univ_of_not_queried := fun j' hj' => by
        have hne : j' ≠ j := fun h => hj' (by simp [h])
        have hnq : j' ∉ st.queried := fun h => hj' (mem_insert_of_mem h)
        simpa [newFree, hne] using hst.free_univ_of_not_queried j' hnq }

/-- Shrinking block `j` with `stifle` preserves `PaValid`. -/
theorem PaValid.shrinkBlock {n m k : ℕ} {g : (Fin m → Bool) → Bool} (hg : Stifled k g)
    {st : SimState n m} (hst : ValidState k st)
    {pa : Fin n → PartialAssignment (Fin m)} {x : Fin n → Bool} (hpa : PaValid g st pa x)
    {j : Fin n} (hj_nq : j ∉ st.queried) (hm_eq : (st.mark j).card = k) :
    let hv := linearIndependent_validBlockBasisVecs hst hj_nq
    let S := findVars hv
    have hS : S.card ≤ k := by rw [card_findVars hv, Fintype.card_coe, hm_eq]
    PaValid g
      { entries := st.entries
        mark := st.mark
        free := Function.update st.free j S
        queried := insert j st.queried }
      (Function.update pa j (stifle hg hS (x j))) x := by
  classical
  intro hv S hS
  refine
    { free_eq := fun j' => by
        rcases eq_or_ne j' j with rfl | hne
        · simp [free_stifle]
        · simp [Function.update_of_ne hne, hpa.free_eq j']
      eval_queried := fun j' hj' u hu => by
        rcases eq_or_ne j' j with rfl | hne
        · simp only [Function.update_self] at hu
          exact eval_eq_of_agrees_stifle hg hS (x j') hu
        · have hj'_old : j' ∈ st.queried := by simpa [mem_insert, hne] using hj'
          simp only [Function.update_of_ne hne] at hu
          exact hpa.eval_queried j' hj'_old u hu
      unmarked_ans := fun e he hm => by
        rw [hpa.unmarked_ans e he hm]
        simp only [evalOnPa, dotProduct]
        refine Finset.sum_congr rfl fun p _ => ?_
        rcases eq_or_ne p.1 j with rfl | hne
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
          have hdisj := hst.disjoint_mark_lt i hi
          rw [hm] at hdisj
          have hzero := hdisj p.1 p.2 ((hst.free_univ_of_not_queried p.1 hj_nq) ▸ Finset.mem_univ _)
          rw [hzero]
          simp [Bool.mul_eq_and]
        · simp [Function.update_of_ne hne] }

/-- **`Claim 17`** (partial-assignment completion): starting from any valid simulation state and
any `w` consistent with `x` on queried coordinates, there exists a full input `y` satisfying
`g^n(y) = w` and matching all recorded processed parity entries. -/
theorem claim17_completion {n m k : ℕ} {g : (Fin m → Bool) → Bool} (hg : Stifled k g)
    {st : SimState n m} (hst : ValidState k st)
    {pa : Fin n → PartialAssignment (Fin m)} {x : Fin n → Bool} (hpa : PaValid g st pa x)
    (w : Fin n → Bool) (hw : ∀ j ∈ st.queried, w j = x j) :
    ∃ y : Fin n × Fin m → Bool,
      (∀ j : Fin n, g (fun c => y (j, c)) = w j) ∧ MatchesEntries st.entries y := by
  classical
  let chooseFree (j : Fin n) : Finset (Fin m) :=
    if hq : j ∈ st.queried then st.free j
    else findVars (linearIndependent_validBlockBasisVecs hst hq)
  have hchoose_card (j : Fin n) : (chooseFree j).card = (st.mark j).card := by
    by_cases hq : j ∈ st.queried
    · obtain ⟨hm, hf⟩ := hst.queried_spec j hq
      simp only [chooseFree, hq, ↓reduceDIte, hm, hf]
    · simp only [chooseFree, hq, ↓reduceDIte, card_findVars, Fintype.card_coe]
  have hchoose_le (j : Fin n) : (chooseFree j).card ≤ k := by
    rw [hchoose_card j]
    exact hst.mark_card_le j
  let pa' (j : Fin n) : PartialAssignment (Fin m) :=
    if hq : j ∈ st.queried then pa j
    else stifle hg (by simpa [chooseFree, hq] using hchoose_le j) (w j)
  have hpa'_free (j : Fin n) : (pa' j).free = chooseFree j := by
    by_cases hq : j ∈ st.queried
    · simp only [pa', chooseFree, hq, ↓reduceDIte, hpa.free_eq j]
    · simp only [pa', chooseFree, hq, ↓reduceDIte, free_stifle]
  have hpa'_eval (j : Fin n) (u : Fin m → Bool) (hu : (pa' j).Agrees u) : g u = w j := by
    by_cases hq : j ∈ st.queried
    · simp only [pa', hq, ↓reduceDIte] at hu
      rw [hpa.eval_queried j hq u hu, hw j hq]
    · simp only [pa', hq, ↓reduceDIte] at hu
      exact eval_eq_of_agrees_stifle hg _ (w j) hu
  have hchoose_li (j : Fin n) : LinearIndependent (ZMod 2)
      (fun (i : st.mark j) (c : chooseFree j) =>
        bitEquiv.symm ((st.entries[i.1]'(hst.mark_lt j i.1 i.2)).parity (j, c.1))) := by
    by_cases hq : j ∈ st.queried
    · have hli := hst.linIndep j
      have hc_eq : chooseFree j = st.free j := by simp [chooseFree, hq]
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hc' : ∑ a : st.mark j, c a •
          (fun d : st.free j =>
            bitEquiv.symm ((st.entries[a.1]'(hst.mark_lt j a.1 a.2)).parity (j, d.1))) = 0 := by
        ext ⟨d, hd⟩
        simpa [hc_eq] using congrFun hc ⟨d, hc_eq ▸ hd⟩
      exact Fintype.linearIndependent_iff.mp hli c hc' i
    · let hv := linearIndependent_validBlockBasisVecs hst hq
      let hfv := linearIndependent_findVars hv
      let e := (Fintype.equivFin (st.mark j)).symm
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hc' : ∑ r : Fin (Fintype.card (st.mark j)), c (e r) •
          (fun d : findVars hv => toZModSpace (Fin m) (validBlockBasisVecs st j r) d.1) = 0 := by
        ext ⟨d, hd⟩
        have hcd := congrFun hc ⟨d, by simpa [chooseFree, hq] using hd⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcd ⊢
        refine (Fintype.sum_equiv e _ _ fun r => ?_).trans hcd
        have hlt := hst.mark_lt j (e r).1 (e r).2
        simp only [validBlockBasisVecs, SimState.parityAt, blockVec, toZModSpace_apply,
          List.getD_eq_getElem?_getD, e]
        rw [List.getElem?_eq_getElem hlt]
        rfl
      have hz := Fintype.linearIndependent_iff.mp hfv (fun r => c (e r)) hc' (e.symm i)
      simpa using hz
  have hchoose_sub (j : Fin n) : chooseFree j ⊆ st.free j := by
    by_cases hq : j ∈ st.queried
    · simp only [chooseFree, hq, ↓reduceDIte]
      exact Subset.rfl
    · simp only [chooseFree, hq, ↓reduceDIte]
      rw [hst.free_univ_of_not_queried j hq]
      exact Finset.subset_univ _
  let base (j : Fin n) (c : Fin m) : Bool := (pa' j c).getD false
  let mkY (u : ∀ j : Fin n, chooseFree j → Bool) : Fin n × Fin m → Bool :=
    fun p => if h : p.2 ∈ chooseFree p.1 then u p.1 ⟨p.2, h⟩ else base p.1 p.2
  have hmkY_agrees (u : ∀ j : Fin n, chooseFree j → Bool) (j : Fin n) :
      (pa' j).Agrees (fun c => mkY u (j, c)) := by
    intro c b hcb
    have hnf : c ∉ chooseFree j := by
      rw [← hpa'_free j, PartialAssignment.mem_free, hcb]
      simp
    simp [mkY, hnf, base, hcb]
  have hstep : ∀ d : ℕ, d ≤ n → ∃ u : ∀ j : Fin n, chooseFree j → Bool,
      ∀ (i : ℕ) (hi : i < st.entries.length) (j : Fin n),
        (st.entries[i]'hi).marked = some j → n - d ≤ j.1 →
          (st.entries[i]'hi).parity ⬝ᵥ mkY u = (st.entries[i]'hi).ans := by
    intro d hd
    induction d with
    | zero =>
      refine ⟨fun _ _ => false, fun i hi j _ hj => ?_⟩
      omega
    | succ d ih =>
      obtain ⟨uPrev, huPrev⟩ := ih (Nat.le_of_succ_le hd)
      let j₀ : Fin n := ⟨n - (d + 1), Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos d) hd)
        (Nat.succ_pos d)⟩
      let yFrozen := mkY uPrev
      let eM := (Fintype.equivFin (st.mark j₀)).symm
      let rows : Fin (Fintype.card (st.mark j₀)) → (Fin m → Bool) := fun r c =>
        (st.entries[(eM r).1]'(hst.mark_lt j₀ (eM r).1 (eM r).2)).parity (j₀, c)
      have hrows_li : LinearIndependent (ZMod 2)
          (fun r (c : chooseFree j₀) => toZModSpace (Fin m) (rows r) c.1) := by
        have hli := (hchoose_li j₀).comp eM eM.injective
        have hfun : (fun r (c : chooseFree j₀) => toZModSpace (Fin m) (rows r) c.1) =
            ((fun (i : st.mark j₀) (c : chooseFree j₀) =>
              bitEquiv.symm
                ((st.entries[i.1]'(hst.mark_lt j₀ i.1 i.2)).parity (j₀, c.1))) ∘ eM) := by
          ext r c
          rfl
        rw [hfun]
        exact hli
      let rest (r : Fin (Fintype.card (st.mark j₀))) : Bool :=
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin m)).filter
          (fun p => ¬ (p.1 = j₀ ∧ p.2 ∈ chooseFree j₀)),
          (st.entries[(eM r).1]'(hst.mark_lt j₀ (eM r).1 (eM r).2)).parity p * yFrozen p
      let target (r : Fin (Fintype.card (st.mark j₀))) : Bool :=
        (st.entries[(eM r).1]'(hst.mark_lt j₀ (eM r).1 (eM r).2)).ans + rest r
      obtain ⟨u₀, hu₀⟩ := solveLinearSystem rows hrows_li target
      let uNew : ∀ j : Fin n, chooseFree j → Bool := fun j c =>
        if h : j = j₀ then u₀ ⟨c.1, h ▸ c.2⟩ else uPrev j c
      have hyNew_split (p : Fin n × Fin m) (hp : ¬ (p.1 = j₀ ∧ p.2 ∈ chooseFree j₀)) :
          mkY uNew p = yFrozen p := by
        by_cases h1 : p.1 = j₀
        · have h2 : p.2 ∉ chooseFree j₀ := fun h => hp ⟨h1, h⟩
          simp [mkY, yFrozen, h1, h2]
        · by_cases h2 : p.2 ∈ chooseFree p.1 <;> simp [mkY, yFrozen, uNew, h1, h2]
      refine ⟨uNew, fun i hi j hm hj => ?_⟩
      rcases lt_or_eq_of_le hj with hj_gt | hj_eq
      · have hj_ge : n - d ≤ j.1 := by
          change n - (d + 1) < j.1 at hj_gt
          omega
        have hold := huPrev i hi j hm hj_ge
        rw [← hold, dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p.1 = j₀ ∧ p.2 ∈ chooseFree j₀
        · have hlt_j : p.1 < j := by
            rw [hp.1]
            change n - (d + 1) < j.1 at hj_gt
            exact hj_gt
          have hdisj := hst.disjoint_mark_lt i hi
          rw [hm] at hdisj
          have hzero : (st.entries[i]'hi).parity p = false :=
            hdisj p.1 hlt_j p.2 (hchoose_sub p.1 (hp.1 ▸ hp.2))
          rw [hzero]
          simp [Bool.mul_eq_and]
        · rw [hyNew_split p hp]
      · have hjj₀ : j = j₀ := Fin.ext hj_eq.symm
        subst hjj₀
        have him : i ∈ st.mark j₀ := (hst.mark_spec i hi j₀).mpr hm
        let r : Fin (Fintype.card (st.mark j₀)) := eM.symm ⟨i, him⟩
        have hr : (eM r).1 = i := by
          change (eM (eM.symm ⟨i, him⟩)).1 = i
          simp
        have hdot : (st.entries[i]'hi).parity ⬝ᵥ mkY uNew =
            (∑ c : chooseFree j₀, rows r c.1 * u₀ c) + rest r := by
          rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun p : Fin n × Fin m => p.1 = j₀ ∧ p.2 ∈ chooseFree j₀)]
          congr 1
          · symm
            refine Finset.sum_bij (fun (c : chooseFree j₀) _ => (j₀, c.1))
              (fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, c.2⟩)
              (fun c₁ _ c₂ _ h => Subtype.ext (congrArg Prod.snd h))
              (fun p hp => by
                obtain ⟨hp1, hp2⟩ := (Finset.mem_filter.mp hp).2
                exact ⟨⟨p.2, hp1 ▸ hp2⟩, Finset.mem_univ _, Prod.ext hp1.symm rfl⟩)
              (fun c _ => ?_)
            have hpar : rows r c.1 = (st.entries[i]'hi).parity (j₀, c.1) := by
              simp [rows, hr]
            simp [hpar, mkY, uNew, c.2]
          · refine Finset.sum_congr rfl fun p hp => ?_
            have hp' : ¬ (p.1 = j₀ ∧ p.2 ∈ chooseFree j₀) := (Finset.mem_filter.mp hp).2
            rw [hyNew_split p hp']
            congr 1
            simp [hr]
        rw [hdot, hu₀ r]
        have ht : target r = (st.entries[i]'hi).ans + rest r := by simp [target, hr]
        rw [ht]
        generalize (st.entries[i]'hi).ans = a
        generalize rest r = b
        cases a <;> cases b <;> decide
  obtain ⟨u, hu⟩ := hstep n le_rfl
  refine ⟨mkY u, fun j => hpa'_eval j _ (hmkY_agrees u j), fun e he => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  cases hmark : (st.entries[i]'hi).marked with
  | some j => exact hu i hi j hmark (by simp)
  | none =>
    have hdisj := hst.disjoint_mark_lt i hi
    rw [hmark] at hdisj
    have hzero : ∀ j c, c ∈ chooseFree j → (st.entries[i]'hi).parity (j, c) = false :=
      fun j c hc => hdisj j c (hchoose_sub j hc)
    rw [evalOnPa_eq_dotProduct (st := { st with free := chooseFree }) hpa'_free hzero
      (hmkY_agrees u)]
    have heval : evalOnPa pa' (st.entries[i]'hi).parity =
        evalOnPa pa (st.entries[i]'hi).parity := by
      simp only [evalOnPa, dotProduct]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hq : p.1 ∈ st.queried
      · simp [pa', hq]
      · have hz := hdisj p.1 p.2 ((hst.free_univ_of_not_queried p.1 hq) ▸ Finset.mem_univ _)
        rw [hz]
        simp [Bool.mul_eq_and]
    rw [heval, ← hpa.unmarked_ans _ (List.getElem_mem hi) hmark]

end Papers.lipics_itcs_2023_33
