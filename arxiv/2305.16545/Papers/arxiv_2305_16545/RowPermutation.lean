module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Coleman, David Torres Ramos, Vihan
   Lakshman, Chen Luo, Anshumali Shrivastava, "CARAMEL: A Succinct Read-Only Lookup Table via
   Compressed Static Functions", arXiv:2305.16545, https://arxiv.org/abs/2305.16545. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16545.CodingEntropy
public import Papers.arxiv_2305_16545.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# CARAMEL: Row Permutation Problem (Definition 3) and Greedy Heuristic (Algorithm 2)

This module formalizes Section 4.2 (`main.tex:494-536`) of `arXiv:2305.16545`:

* **Row Permutation Problem** (Definition 3, `main.tex:529-531`):
  row-multiset and flat-multiset invariance (`rowPermute_rowMultiset`, `rowPermute_flatMultiset`),
  equivalence-relation and finiteness properties of `rowPermuteSet A`, existence of a global
  entropy-minimizing row permutation (`exists_rowPermuteMinimizer`), and a concrete strict
  improvement witness (`rowPermute_strict_improvement_witness`).
* **Greedy Row Permutation Algorithm** (Algorithm 2,
  `main.tex:494-521`): computable state-transition implementation `permuteGreedy` with proved
  validity (`permuteGreedy_mem_rowPermuteSet`), permanent locking of relocated entries
  (`applyMove_spec`), exact unlocked-availability tracking under duplicate-free rows
  (`applyMove_exactAvail`, `permuteGreedy_exactAvail`), step-progress and termination bound
  `≤ N * m / (B + 1)` (`permuteGreedy_terminates`), and a concrete executable witness reducing
  column entropy from `2` bits to `0` bits.
-/

public section

namespace Papers.arxiv_2305_16545

open scoped BigOperators

section RowPermutationProblem

variable {N m : ℕ} {Val : Type*}

/-- Identity row permutation leaves `A` unchanged. -/
theorem rowPermute_one (A : Matrix (Fin N) (Fin m) Val) :
    rowPermute A (fun _ => 1) = A := by
  ext i j
  simp [rowPermute_apply]

/-- Composition law for row-wise column permutations. -/
theorem rowPermute_comp (A : Matrix (Fin N) (Fin m) Val)
    (π₁ π₂ : Fin N → Equiv.Perm (Fin m)) :
    rowPermute (rowPermute A π₁) π₂ = rowPermute A (fun i => π₁ i * π₂ i) := by
  ext i j
  simp [rowPermute_apply, Equiv.Perm.mul_apply]

/-- Every matrix lies in its own row-permutation orbit `𝒜(A)`. -/
theorem mem_rowPermuteSet_self (A : Matrix (Fin N) (Fin m) Val) :
    A ∈ rowPermuteSet A :=
  mem_rowPermuteSet_iff.mpr ⟨fun _ => 1, rowPermute_one A⟩

/-- Row permutation orbit membership is symmetric. -/
theorem rowPermuteSet_symm {A B : Matrix (Fin N) (Fin m) Val}
    (h : B ∈ rowPermuteSet A) : A ∈ rowPermuteSet B := by
  rcases mem_rowPermuteSet_iff.mp h with ⟨π, rfl⟩
  rw [mem_rowPermuteSet_iff]
  refine ⟨fun i => (π i)⁻¹, ?_⟩
  rw [rowPermute_comp]
  ext i j
  simp [rowPermute_apply]

/-- Row permutation orbit membership is transitive. -/
theorem rowPermuteSet_trans {A B C : Matrix (Fin N) (Fin m) Val}
    (hAB : B ∈ rowPermuteSet A) (hBC : C ∈ rowPermuteSet B) :
    C ∈ rowPermuteSet A := by
  rcases mem_rowPermuteSet_iff.mp hAB with ⟨π₁, rfl⟩
  rcases mem_rowPermuteSet_iff.mp hBC with ⟨π₂, rfl⟩
  exact mem_rowPermuteSet_iff.mpr ⟨fun i => π₁ i * π₂ i, (rowPermute_comp A π₁ π₂).symm⟩

/-- Every row permutation preserves the multiset of entries in each row `i`. -/
theorem rowPermute_rowMultiset (A : Matrix (Fin N) (Fin m) Val)
    (π : Fin N → Equiv.Perm (Fin m)) (i : Fin N) :
    rowMultiset (rowPermute A π) i = rowMultiset A i := by
  rw [rowMultiset_eq_map, rowMultiset_eq_map]
  simp only [rowPermute_apply]
  have hmap : (Finset.univ : Finset (Fin m)).val.map (fun j => A i (π i j)) =
      ((Finset.univ : Finset (Fin m)).val.map (π i)).map (A i) := by
    rw [Multiset.map_map]; rfl
  rw [hmap]
  have hperm : (Finset.univ : Finset (Fin m)).val.map (π i) =
      (Finset.univ : Finset (Fin m)).val := by
    have hfin : (Finset.univ : Finset (Fin m)).map (π i).toEmbedding = Finset.univ := by
      ext j
      simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
      exact ⟨(π i)⁻¹ j, (π i).apply_symm_apply j⟩
    exact congrArg Finset.val hfin
  rw [hperm]

/-- Every row permutation preserves the flattened multiset of all entries of `A`. -/
theorem rowPermute_flatMultiset (A : Matrix (Fin N) (Fin m) Val)
    (π : Fin N → Equiv.Perm (Fin m)) :
    flatMultiset (rowPermute A π) = flatMultiset A := by
  rw [flatMultiset_eq_map, flatMultiset_eq_map]
  let e : Equiv.Perm (Fin N × Fin m) :=
    { toFun := fun p => (p.1, π p.1 p.2)
      invFun := fun p => (p.1, (π p.1)⁻¹ p.2)
      left_inv := fun ⟨i, j⟩ => by simp
      right_inv := fun ⟨i, j⟩ => by simp }
  have hmap : ((Finset.univ : Finset (Fin N × Fin m)).val.map fun p => rowPermute A π p.1 p.2) =
      ((Finset.univ : Finset (Fin N × Fin m)).val.map e).map fun p => A p.1 p.2 := by
    rw [Multiset.map_map]
    rfl
  rw [hmap]
  have hperm : (Finset.univ : Finset (Fin N × Fin m)).val.map e =
      (Finset.univ : Finset (Fin N × Fin m)).val := by
    have hfin : (Finset.univ : Finset (Fin N × Fin m)).map e.toEmbedding = Finset.univ := by
      ext p
      simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
      exact ⟨e.symm p, e.apply_symm_apply p⟩
    exact congrArg Finset.val hfin
  rw [hperm]

/-- The feasible set `𝒜(A) = rowPermuteSet A` of Definition 3 is finite. -/
theorem rowPermuteSet_finite (A : Matrix (Fin N) (Fin m) Val) :
    (rowPermuteSet A).Finite := by
  rw [rowPermuteSet_eq_range]
  exact Set.finite_range (rowPermute A)

/-- **Existence of an Optimal Row Permutation** (Definition 3,
`main.tex:529-531`): for every `N × m` matrix `A`, there exists `A_star ∈ 𝒜(A)` minimizing
`totalColumnEntropy` over `𝒜(A)`. -/
theorem exists_rowPermuteMinimizer [DecidableEq Val] (A : Matrix (Fin N) (Fin m) Val) :
    ∃ A_star : Matrix (Fin N) (Fin m) Val, IsRowPermuteMinimizer A A_star := by
  have hne : (Finset.univ : Finset (Fin N → Equiv.Perm (Fin m))).Nonempty :=
    ⟨fun _ => 1, Finset.mem_univ _⟩
  obtain ⟨π_star, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ (fun π => totalColumnEntropy (rowPermute A π)) hne
  refine ⟨rowPermute A π_star, isRowPermuteMinimizer_iff.mpr ⟨?_, ?_⟩⟩
  · exact mem_rowPermuteSet_iff.mpr ⟨π_star, rfl⟩
  · intro A' hA'
    rcases mem_rowPermuteSet_iff.mp hA' with ⟨π, rfl⟩
    exact hmin π (Finset.mem_univ π)

/-- Any global minimizer `A_star` of Definition 3 improves on (or matches) both `A` and the
single-flat-CSF entropy bound `m * H₀(flatMultiset A)`. -/
theorem totalColumnEntropy_minimizer_le [DecidableEq Val] {A A_star : Matrix (Fin N) (Fin m) Val}
    (hmin : IsRowPermuteMinimizer A A_star) :
    totalColumnEntropy A_star ≤ totalColumnEntropy A ∧
      totalColumnEntropy A ≤ (m : ℝ) * empiricalEntropy (flatMultiset A) :=
  ⟨(isRowPermuteMinimizer_iff.mp hmin).2 A (mem_rowPermuteSet_self A),
    totalColumnEntropy_le_mul_flat A⟩

/-- Concrete non-degenerate witness for Definition 3:
on the `2 × 2` matrix `A = [[0, 1], [1, 0]]`, `totalColumnEntropy A = 2`, while swapping the
second row produces `A_star = [[0, 1], [0, 1]] ∈ 𝒜(A)` with `totalColumnEntropy A_star = 0`,
which is a global minimizer (`IsRowPermuteMinimizer A A_star`). -/
theorem rowPermute_strict_improvement_witness :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => if i = j then 0 else 1
    let A_star : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun _ j => if j = 0 then 0 else 1
    IsRowPermuteMinimizer A A_star ∧
      totalColumnEntropy A = 2 ∧
      totalColumnEntropy A_star = 0 := by
  intro A A_star
  let π : Fin 2 → Equiv.Perm (Fin 2) := fun i => if i = 0 then 1 else Equiv.swap 0 1
  have hmem : A_star ∈ rowPermuteSet A := by
    rw [mem_rowPermuteSet_iff]
    refine ⟨π, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hH_star : totalColumnEntropy A_star = 0 := by
    rw [totalColumnEntropy_eq_sum, Fin.sum_univ_two]
    have hc0 : columnMultiset A_star 0 = Multiset.replicate 2 0 := by decide
    have hc1 : columnMultiset A_star 1 = Multiset.replicate 2 1 := by decide
    rw [hc0, hc1, empiricalEntropy_replicate, empiricalEntropy_replicate, add_zero]
  have hH_A : totalColumnEntropy A = 2 := by
    rw [totalColumnEntropy_eq_sum, Fin.sum_univ_two]
    have hc0 : columnMultiset A 0 = balancedTwoMultiset 1 := by
      rw [balancedTwoMultiset_one]; decide
    have hc1 : columnMultiset A 1 = balancedTwoMultiset 1 := by
      rw [balancedTwoMultiset_one]; decide
    rw [hc0, hc1, (literalPaperH0_balanced_two_eq (le_refl 1)).2.2.1]
    norm_num
  refine ⟨isRowPermuteMinimizer_iff.mpr
      ⟨hmem, fun A' _ => hH_star ▸ totalColumnEntropy_nonneg A'⟩,
    hH_A, hH_star⟩

end RowPermutationProblem

section GreedyPermuteAlgorithm

variable {N m : ℕ} {Val : Type*}

/-- State of Algorithm 2 (`\label{alg:permute_greedy}`, `main.tex:494-521`):
current matrix `mat`, ineligible/locked rows `ineligible c` (`E(c)`), and remaining unlocked
row occurrences `availRows v` (`T(v)`). -/
@[ext]
structure PermuteState (N m : ℕ) (Val : Type*) where
  /-- Current row-permuted matrix `A`. -/
  mat : Matrix (Fin N) (Fin m) Val
  /-- Set `E(c)` of rows already locked in column `c`. -/
  ineligible : Fin m → Finset (Fin N)
  /-- Set `T(v)` of rows containing an unlocked occurrence of value `v`. -/
  availRows : Val → Finset (Fin N)

/-- Initial state of Algorithm 2 (`main.tex:500-501`). -/
def PermuteState.init [DecidableEq Val] (A : Matrix (Fin N) (Fin m) Val) :
    PermuteState N m Val where
  mat := A
  ineligible := fun _ => ∅
  availRows := fun v =>
    Finset.univ.filter fun r => (List.finRange m).any fun c => decide (A r c = v)

private theorem mem_init_availRows_iff [DecidableEq Val] (A : Matrix (Fin N) (Fin m) Val)
    (v : Val) (r : Fin N) :
    r ∈ (PermuteState.init A).availRows v ↔ ∃ c : Fin m, A r c = v := by
  simp [PermuteState.init]

/-- Computable deduplicated list of distinct values appearing in matrix `A`. -/
def matrixDistinctVals [DecidableEq Val] (A : Matrix (Fin N) (Fin m) Val) : List Val :=
  ((List.finRange N).flatMap fun i => (List.finRange m).map fun j => A i j).dedup

/-- Membership in `matrixDistinctVals A` characterizes entries appearing in `A`. -/
theorem mem_matrixDistinctVals_iff [DecidableEq Val] {A : Matrix (Fin N) (Fin m) Val} {v : Val} :
    v ∈ matrixDistinctVals A ↔ ∃ (i : Fin N) (j : Fin m), A i j = v := by
  simp [matrixDistinctVals]

/-- Weight `|T(v) \ E(c)|` of relocating value `v` to column `c` (`main.tex:506`). -/
def candidateWeight (st : PermuteState N m Val) (v : Val) (c : Fin m) : ℕ :=
  (st.availRows v \ st.ineligible c).card

/-- Total number of locked `(row, col)` cells `∑ c, |E(c)|`. -/
def totalIneligible (st : PermuteState N m Val) : ℕ :=
  ∑ c : Fin m, (st.ineligible c).card

/-- The total number of locked cells never exceeds `N * m`. -/
theorem totalIneligible_le (st : PermuteState N m Val) :
    totalIneligible st ≤ N * m := by
  unfold totalIneligible
  calc
    ∑ c : Fin m, (st.ineligible c).card
      ≤ ∑ _c : Fin m, N := Finset.sum_le_sum fun c _ => by
          simpa using Finset.card_le_univ (st.ineligible c)
    _ = m * N := by simp
    _ = N * m := mul_comm m N

/-- Best destination column `c'` and weight `w'` for a given value `v` (`main.tex:506`). -/
def bestColForVal (st : PermuteState N m Val) (v : Val) : Option (Fin m × ℕ) :=
  (List.finRange m).foldl
    (fun acc c =>
      let w := candidateWeight st v c
      match acc with
      | none => some (c, w)
      | some (cb, wb) => if wb < w then some (c, w) else some (cb, wb))
    none

/-- Best `(v⋆, c⋆, w⋆)` maximizing `|T(v) \ E(c)|` over `v ∈ vals` and `c : Fin m`
(`main.tex:505-509`). -/
def bestMove (st : PermuteState N m Val) (vals : List Val) : Option (Val × Fin m × ℕ) :=
  vals.foldl
    (fun acc v =>
      match bestColForVal st v with
      | none => acc
      | some (c, w) =>
        match acc with
        | none => some (v, c, w)
        | some (vb, cb, wb) => if wb < w then some (v, c, w) else some (vb, cb, wb))
    none

private theorem bestColForVal_spec (st : PermuteState N m Val) (v : Val) :
    match bestColForVal st v with
    | none => m = 0
    | some (c, w) => w = candidateWeight st v c ∧ ∀ c' : Fin m, candidateWeight st v c' ≤ w := by
  have hfold : ∀ (cs : List (Fin m)) (acc : Option (Fin m × ℕ)),
      (match acc with
        | none => True
        | some (cb, wb) => wb = candidateWeight st v cb) →
      let res := cs.foldl
        (fun acc c =>
          let w := candidateWeight st v c
          match acc with
          | none => some (c, w)
          | some (cb, wb) => if wb < w then some (c, w) else some (cb, wb))
        acc
      match res with
      | none => acc = none ∧ cs = []
      | some (c, w) =>
        w = candidateWeight st v c ∧
        (∀ c' ∈ cs, candidateWeight st v c' ≤ w) ∧
        (∀ cb wb, acc = some (cb, wb) → wb ≤ w) := by
    intro cs
    induction cs with
    | nil =>
      intro acc hacc
      cases acc with
      | none => simp
      | some p =>
        rcases p with ⟨cb, wb⟩
        dsimp only at hacc ⊢
        refine ⟨hacc, (fun _ h => nomatch h), fun _ _ heq => ?_⟩
        injection heq with hp
        injection hp with _ hwb
        subst hwb
        rfl
    | cons x xs ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      cases acc with
      | none =>
        have hih := ih (some (x, candidateWeight st v x)) rfl
        dsimp only at hih ⊢
        cases hres : List.foldl _ (some (x, candidateWeight st v x)) xs with
        | none => rw [hres] at hih; exact absurd hih.1 (by simp)
        | some p =>
          rw [hres] at hih
          refine ⟨hih.1, ?_, fun _ _ h => nomatch h⟩
          intro c' hc'
          rcases List.mem_cons.mp hc' with hEq | hmem
          · rw [hEq]; exact hih.2.2 x (candidateWeight st v x) rfl
          · exact hih.2.1 c' hmem
      | some q =>
        rcases q with ⟨cb, wb⟩
        dsimp only at hacc
        by_cases hlt : wb < candidateWeight st v x
        · simp only [hlt, ↓reduceIte]
          have hih := ih (some (x, candidateWeight st v x)) rfl
          dsimp only at hih ⊢
          cases hres : List.foldl _ (some (x, candidateWeight st v x)) xs with
          | none => rw [hres] at hih; exact absurd hih.1 (by simp)
          | some p =>
            rw [hres] at hih
            refine ⟨hih.1, ?_, ?_⟩
            · intro c' hc'
              rcases List.mem_cons.mp hc' with hEq | hmem
              · rw [hEq]; exact hih.2.2 x (candidateWeight st v x) rfl
              · exact hih.2.1 c' hmem
            · intro cb' wb' heq
              injection heq with hpair
              injection hpair with _ hwb
              subst hwb
              exact le_trans (le_of_lt hlt) (hih.2.2 x (candidateWeight st v x) rfl)
        · simp only [hlt, ↓reduceIte]
          have hih := ih (some (cb, wb)) hacc
          dsimp only at hih ⊢
          cases hres : List.foldl _ (some (cb, wb)) xs with
          | none => rw [hres] at hih; exact absurd hih.1 (by simp)
          | some p =>
            rw [hres] at hih
            refine ⟨hih.1, ?_, ?_⟩
            · intro c' hc'
              rcases List.mem_cons.mp hc' with hEq | hmem
              · rw [hEq]; exact le_trans (Nat.le_of_not_lt hlt) (hih.2.2 cb wb rfl)
              · exact hih.2.1 c' hmem
            · intro cb' wb' heq
              injection heq with hpair
              injection hpair with _ hwb
              subst hwb
              exact hih.2.2 cb wb rfl
  have h := hfold (List.finRange m) none trivial
  cases hres : bestColForVal st v with
  | none =>
    have h' := hres
    unfold bestColForVal at h'
    rw [h'] at h
    have hlen := congrArg List.length h.2
    simpa using hlen
  | some p =>
    have h' := hres
    unfold bestColForVal at h'
    rw [h'] at h
    exact ⟨h.1, fun c' => h.2.1 c' (List.mem_finRange c')⟩

private theorem bestMove_spec (st : PermuteState N m Val) (vals : List Val) :
    match bestMove st vals with
    | none => m = 0 ∨ vals = []
    | some (v, c, w) =>
      w = candidateWeight st v c ∧
      ∀ v' ∈ vals, ∀ c' : Fin m, candidateWeight st v' c' ≤ w := by
  have hfold : ∀ (vs : List Val) (acc : Option (Val × Fin m × ℕ)),
      (match acc with
        | none => True
        | some (vb, cb, wb) => wb = candidateWeight st vb cb) →
      let res := vs.foldl
        (fun acc v =>
          match bestColForVal st v with
          | none => acc
          | some (c, w) =>
            match acc with
            | none => some (v, c, w)
            | some (vb, cb, wb) => if wb < w then some (v, c, w) else some (vb, cb, wb))
        acc
      match res with
      | none => acc = none ∧ (m = 0 ∨ vs = [])
      | some (v, c, w) =>
        w = candidateWeight st v c ∧
        (∀ v' ∈ vs, ∀ c' : Fin m, candidateWeight st v' c' ≤ w) ∧
        (∀ vb cb wb, acc = some (vb, cb, wb) → wb ≤ w) := by
    intro vs
    induction vs with
    | nil =>
      intro acc hacc
      cases acc with
      | none => exact ⟨rfl, Or.inr rfl⟩
      | some p =>
        rcases p with ⟨vb, cb, wb⟩
        dsimp only at hacc ⊢
        refine ⟨hacc, (fun _ h => nomatch h), fun _ _ _ heq => ?_⟩
        injection heq with hp
        injection hp with _ hp2
        injection hp2 with _ hwb
        subst hwb
        rfl
    | cons x xs ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      have hbc := bestColForVal_spec st x
      cases hcx : bestColForVal st x with
      | none =>
        rw [hcx] at hbc
        dsimp only
        have hih := ih acc hacc
        dsimp only at hih ⊢
        cases hres : List.foldl _ acc xs with
        | none =>
          rw [hres] at hih
          exact ⟨hih.1, Or.inl hbc⟩
        | some p =>
          rw [hres] at hih
          rcases p with ⟨v, c, w⟩
          exact ⟨hih.1, fun _ _ c' => absurd hbc (Nat.ne_of_gt (Fin.pos c')), hih.2.2⟩
      | some cw =>
        rcases cw with ⟨cx, wx⟩
        rw [hcx] at hbc
        dsimp only
        cases acc with
        | none =>
          have hih := ih (some (x, cx, wx)) hbc.1
          dsimp only at hih ⊢
          cases hres : List.foldl _ (some (x, cx, wx)) xs with
          | none => rw [hres] at hih; exact absurd hih.1 (by simp)
          | some p =>
            rw [hres] at hih
            rcases p with ⟨v, c, w⟩
            refine ⟨hih.1, ?_, fun _ _ _ h => nomatch h⟩
            intro v' hv' c'
            rcases List.mem_cons.mp hv' with hEq | hmem
            · rw [hEq]; exact le_trans (hbc.2 c') (hih.2.2 x cx wx rfl)
            · exact hih.2.1 v' hmem c'
        | some q =>
          rcases q with ⟨vb, cb, wb⟩
          dsimp only at hacc
          by_cases hlt : wb < wx
          · simp only [hlt, ↓reduceIte]
            have hih := ih (some (x, cx, wx)) hbc.1
            dsimp only at hih ⊢
            cases hres : List.foldl _ (some (x, cx, wx)) xs with
            | none => rw [hres] at hih; exact absurd hih.1 (by simp)
            | some p =>
              rw [hres] at hih
              rcases p with ⟨v, c, w⟩
              refine ⟨hih.1, ?_, ?_⟩
              · intro v' hv' c'
                rcases List.mem_cons.mp hv' with hEq | hmem
                · rw [hEq]; exact le_trans (hbc.2 c') (hih.2.2 x cx wx rfl)
                · exact hih.2.1 v' hmem c'
              · intro _ _ wb' heq
                injection heq with hp; injection hp with _ hp2; injection hp2 with _ hwb
                subst hwb
                exact le_trans (le_of_lt hlt) (hih.2.2 x cx wx rfl)
          · simp only [hlt, ↓reduceIte]
            have hih := ih (some (vb, cb, wb)) hacc
            dsimp only at hih ⊢
            cases hres : List.foldl _ (some (vb, cb, wb)) xs with
            | none => rw [hres] at hih; exact absurd hih.1 (by simp)
            | some p =>
              rw [hres] at hih
              rcases p with ⟨v, c, w⟩
              refine ⟨hih.1, ?_, ?_⟩
              · intro v' hv' c'
                rcases List.mem_cons.mp hv' with hEq | hmem
                · rw [hEq]
                  exact le_trans (hbc.2 c')
                    (le_trans (Nat.le_of_not_lt hlt) (hih.2.2 vb cb wb rfl))
                · exact hih.2.1 v' hmem c'
              · intro _ _ wb' heq
                injection heq with hp; injection hp with _ hp2; injection hp2 with _ hwb
                subst hwb
                exact hih.2.2 vb cb wb rfl
  have h := hfold vals none trivial
  cases hres : bestMove st vals with
  | none =>
    have h' := hres
    unfold bestMove at h'
    rw [h'] at h
    exact h.2
  | some p =>
    have h' := hres
    unfold bestMove at h'
    rw [h'] at h
    exact ⟨h.1, h.2.1⟩

/-- Find a column `c` in row `r` with `mat r c = v` (`main.tex:511`). -/
def findCol [DecidableEq Val] (mat : Matrix (Fin N) (Fin m) Val) (r : Fin N) (v : Val) :
    Option (Fin m) :=
  (List.finRange m).find? fun c => decide (mat r c = v)

private theorem findCol_spec [DecidableEq Val] {mat : Matrix (Fin N) (Fin m) Val}
    {r : Fin N} {v : Val} {c : Fin m} (h : findCol mat r v = some c) :
    mat r c = v := by
  have hs := List.find?_some h
  simpa [decide_eq_true_eq] using hs

private theorem findCol_isSome_of_exists [DecidableEq Val] {mat : Matrix (Fin N) (Fin m) Val}
    {r : Fin N} {v : Val} (hex : ∃ c : Fin m, mat r c = v) :
    ∃ c : Fin m, findCol mat r v = some c ∧ mat r c = v := by
  cases h : findCol mat r v with
  | some c => exact ⟨c, rfl, findCol_spec h⟩
  | none =>
    rcases hex with ⟨c, hc⟩
    have hnone := List.find?_eq_none.mp h c (List.mem_finRange c)
    simp [hc] at hnone

/-- Single row-swap permutation performed by Algorithm 2 for move `(vStar, cStar)`
(`main.tex:510-514`). -/
def movePerm [DecidableEq Val] (st : PermuteState N m Val) (vStar : Val) (cStar : Fin m) :
    Fin N → Equiv.Perm (Fin m) := fun r =>
  if r ∈ st.availRows vStar \ st.ineligible cStar then
    match findCol st.mat r vStar with
    | some c => Equiv.swap c cStar
    | none => 1
  else 1

/-- Execute one outer greedy iteration for move `(vStar, cStar)` (`main.tex:510-514`). -/
def applyMove [DecidableEq Val] (st : PermuteState N m Val) (vStar : Val) (cStar : Fin m) :
    PermuteState N m Val :=
  let elig := st.availRows vStar \ st.ineligible cStar
  { mat := rowPermute st.mat (movePerm st vStar cStar)
    ineligible := fun c => if c = cStar then st.ineligible cStar ∪ elig else st.ineligible c
    availRows := fun v => if v = vStar then st.availRows vStar \ elig else st.availRows v }

/-- Core state invariant of Algorithm 2 (`main.tex:494-521`). -/
structure PermuteInv (A : Matrix (Fin N) (Fin m) Val) (st : PermuteState N m Val) : Prop where
  /-- Current matrix `st.mat` is a valid row permutation of `A`. -/
  mem_orbit : st.mat ∈ rowPermuteSet A
  /-- Every locked cell `(r, c)` has been removed from `availRows` for its stored value. -/
  locked_unavail : ∀ (r : Fin N) (c : Fin m),
    r ∈ st.ineligible c → r ∉ st.availRows (st.mat r c)
  /-- Every row listed in `availRows v` currently contains `v` in `st.mat`. -/
  avail_present : ∀ (v : Val) (r : Fin N),
    r ∈ st.availRows v → ∃ c : Fin m, st.mat r c = v

/-- Exact unlocked-availability invariant corresponding to the duplicate-free-row precondition
of Algorithm 2 (`main.tex:498`): `availRows v` equals the set of rows containing `v` in some
unlocked column. -/
def ExactAvail (st : PermuteState N m Val) : Prop :=
  ∀ (v : Val) (r : Fin N),
    r ∈ st.availRows v ↔ ∃ c : Fin m, st.mat r c = v ∧ r ∉ st.ineligible c

/-- The initial state satisfies `PermuteInv A`. -/
theorem permuteInv_init [DecidableEq Val] (A : Matrix (Fin N) (Fin m) Val) :
    PermuteInv A (PermuteState.init A) where
  mem_orbit := mem_rowPermuteSet_self A
  locked_unavail := fun _ _ h => by simp [PermuteState.init] at h
  avail_present := fun v r h => (mem_init_availRows_iff A v r).mp h

/-- The initial state satisfies `ExactAvail`. -/
theorem exactAvail_init [DecidableEq Val] (A : Matrix (Fin N) (Fin m) Val) :
    ExactAvail (PermuteState.init A) := by
  intro v r
  simp [PermuteState.init]

private theorem row_injective_of_mem_rowPermuteSet {A A' : Matrix (Fin N) (Fin m) Val}
    (hdup : ∀ r : Fin N, Function.Injective (A r)) (hmem : A' ∈ rowPermuteSet A) :
    ∀ r : Fin N, Function.Injective (A' r) := by
  rcases mem_rowPermuteSet_iff.mp hmem with ⟨π, rfl⟩
  intro r c₁ c₂ heq
  exact (π r).injective (hdup r heq)

private theorem movePerm_fix_locked [DecidableEq Val] {A : Matrix (Fin N) (Fin m) Val}
    {st : PermuteState N m Val} (hinv : PermuteInv A st) (vStar : Val) (cStar : Fin m)
    {r : Fin N} {c : Fin m} (hrc : r ∈ st.ineligible c) :
    movePerm st vStar cStar r c = c := by
  unfold movePerm
  by_cases hrel : r ∈ st.availRows vStar \ st.ineligible cStar
  · simp only [hrel, ↓reduceIte]
    have hrv : r ∈ st.availRows vStar := (Finset.mem_sdiff.mp hrel).1
    have hrcStar : r ∉ st.ineligible cStar := (Finset.mem_sdiff.mp hrel).2
    have hc_ne_cStar : c ≠ cStar := fun heq => hrcStar (heq ▸ hrc)
    obtain ⟨c_v, hfind, hmat_cv⟩ := findCol_isSome_of_exists (hinv.avail_present vStar r hrv)
    rw [hfind]
    have hc_ne_cv : c ≠ c_v := by
      intro heq
      subst heq
      have hunav := hinv.locked_unavail r c hrc
      rw [hmat_cv] at hunav
      exact hunav hrv
    exact Equiv.swap_apply_of_ne_of_ne hc_ne_cv hc_ne_cStar
  · simp [hrel]

/-- **Core Greedy-Step Invariant (`main.tex:510-514`)**: `applyMove` preserves `PermuteInv`,
never overwrites any previously locked cell, places `vStar` into every eligible row of column
`cStar` and locks it, and increases `totalIneligible` by `candidateWeight st vStar cStar`. -/
theorem applyMove_spec [DecidableEq Val] {A : Matrix (Fin N) (Fin m) Val}
    {st : PermuteState N m Val} (hinv : PermuteInv A st) (vStar : Val) (cStar : Fin m) :
    let st' := applyMove st vStar cStar
    PermuteInv A st' ∧
      (∀ c, st.ineligible c ⊆ st'.ineligible c) ∧
      (∀ r c, r ∈ st.ineligible c → st'.mat r c = st.mat r c) ∧
      (∀ r ∈ st.availRows vStar \ st.ineligible cStar,
        st'.mat r cStar = vStar ∧ r ∈ st'.ineligible cStar) ∧
      totalIneligible st' = totalIneligible st + candidateWeight st vStar cStar := by
  intro st'
  set elig := st.availRows vStar \ st.ineligible cStar
  have horbit' : st'.mat ∈ rowPermuteSet A :=
    rowPermuteSet_trans hinv.mem_orbit
      (mem_rowPermuteSet_iff.mpr ⟨movePerm st vStar cStar, rfl⟩)
  have hsub : ∀ c, st.ineligible c ⊆ st'.ineligible c := by
    intro c
    dsimp only [st', applyMove]
    split_ifs with h
    · subst h; exact Finset.subset_union_left
    · exact Finset.Subset.refl _
  have hlocked : ∀ r c, r ∈ st.ineligible c → st'.mat r c = st.mat r c := by
    intro r c hrc
    dsimp only [st', applyMove]
    rw [rowPermute_apply, movePerm_fix_locked hinv vStar cStar hrc]
  have htarget : ∀ r ∈ elig, st'.mat r cStar = vStar ∧ r ∈ st'.ineligible cStar := by
    intro r hrel
    have hrv : r ∈ st.availRows vStar := (Finset.mem_sdiff.mp hrel).1
    obtain ⟨c_v, hfind, hmat_cv⟩ := findCol_isSome_of_exists (hinv.avail_present vStar r hrv)
    refine ⟨?_, ?_⟩
    · dsimp only [st', applyMove]
      rw [rowPermute_apply]
      simp only [movePerm, elig] at hrel ⊢
      simp only [hrel, ↓reduceIte, hfind, Equiv.swap_apply_right, hmat_cv]
    · dsimp only [st', applyMove]
      simp only [↓reduceIte, Finset.mem_union]
      exact Or.inr hrel
  have hinv' : PermuteInv A st' := by
    refine ⟨horbit', ?_, ?_⟩
    · intro r c hrc'
      by_cases hcc : c = cStar
      · subst hcc
        have hrc_u : r ∈ st.ineligible c ∪ elig := by
          dsimp only [st', applyMove] at hrc'
          simpa only [↓reduceIte] using hrc'
        rcases Finset.mem_union.mp hrc_u with hold | hnew
        · rw [hlocked r c hold]
          have hunav := hinv.locked_unavail r c hold
          dsimp only [st', applyMove]
          split_ifs with hv
          · rw [hv] at hunav
            intro hmem
            exact hunav (Finset.mem_sdiff.mp hmem).1
          · exact hunav
        · rw [(htarget r hnew).1]
          dsimp only [st', applyMove]
          simp only [↓reduceIte]
          intro hmem
          exact (Finset.mem_sdiff.mp hmem).2 hnew
      · have hold : r ∈ st.ineligible c := by
          simpa [st', applyMove, hcc] using hrc'
        rw [hlocked r c hold]
        have hunav := hinv.locked_unavail r c hold
        dsimp only [st', applyMove]
        split_ifs with hv
        · rw [hv] at hunav
          intro hmem
          exact hunav (Finset.mem_sdiff.mp hmem).1
        · exact hunav
    · intro v r hrv'
      have hrv : r ∈ st.availRows v := by
        dsimp only [st', applyMove] at hrv'
        split_ifs at hrv' with hv
        · subst hv
          exact (Finset.mem_sdiff.mp hrv').1
        · exact hrv'
      obtain ⟨c, hc⟩ := hinv.avail_present v r hrv
      refine ⟨(movePerm st vStar cStar r)⁻¹ c, ?_⟩
      dsimp only [st', applyMove]
      simp [rowPermute_apply, hc]
  have htot : totalIneligible st' = totalIneligible st + candidateWeight st vStar cStar := by
    unfold totalIneligible candidateWeight
    have hdisj : Disjoint (st.ineligible cStar) elig := Finset.disjoint_sdiff
    have hcard_union : (st.ineligible cStar ∪ elig).card =
        (st.ineligible cStar).card + elig.card := Finset.card_union_of_disjoint hdisj
    have hsplit_st' := (Finset.add_sum_erase Finset.univ (fun c => (st'.ineligible c).card)
      (Finset.mem_univ cStar)).symm
    have hsplit_st := (Finset.add_sum_erase Finset.univ (fun c => (st.ineligible c).card)
      (Finset.mem_univ cStar)).symm
    have herase_eq : ∑ c ∈ Finset.univ.erase cStar, (st'.ineligible c).card =
        ∑ c ∈ Finset.univ.erase cStar, (st.ineligible c).card := by
      refine Finset.sum_congr rfl fun c hc => ?_
      have hne : c ≠ cStar := (Finset.mem_erase.mp hc).1
      simp [st', applyMove, hne]
    have hcStar_eq : (st'.ineligible cStar).card = (st.ineligible cStar).card + elig.card := by
      simpa [st', applyMove, elig] using hcard_union
    rw [hsplit_st', hsplit_st, herase_eq, hcStar_eq]
    change (st.ineligible cStar).card + elig.card +
        ∑ c ∈ Finset.univ.erase cStar, (st.ineligible c).card =
      (st.ineligible cStar).card +
        ∑ c ∈ Finset.univ.erase cStar, (st.ineligible c).card + elig.card
    omega
  exact ⟨hinv', hsub, hlocked, htarget, htot⟩

/-- Under duplicate-free rows (`main.tex:498`), `applyMove` preserves the exact unlocked-occurrence
invariant `ExactAvail`: `st'.availRows v` tracks every remaining unlocked occurrence of `v`. -/
theorem applyMove_exactAvail [DecidableEq Val] {A : Matrix (Fin N) (Fin m) Val}
    (hdup : ∀ r : Fin N, Function.Injective (A r))
    {st : PermuteState N m Val} (hinv : PermuteInv A st) (hex : ExactAvail st)
    (vStar : Val) (cStar : Fin m) :
    ExactAvail (applyMove st vStar cStar) := by
  have hspec := applyMove_spec hinv vStar cStar
  set st' := applyMove st vStar cStar
  set elig := st.availRows vStar \ st.ineligible cStar
  have hinj' : ∀ r : Fin N, Function.Injective (st'.mat r) :=
    row_injective_of_mem_rowPermuteSet hdup hspec.1.mem_orbit
  intro v r
  constructor
  · intro hrv'
    have hrv : r ∈ st.availRows v := by
      dsimp only [st', applyMove] at hrv'
      split_ifs at hrv' with hv
      · subst hv; exact (Finset.mem_sdiff.mp hrv').1
      · exact hrv'
    obtain ⟨c, hmat, hunlocked⟩ := (hex v r).mp hrv
    let c' := (movePerm st vStar cStar r)⁻¹ c
    refine ⟨c', ?_, ?_⟩
    · dsimp only [st', applyMove, c']
      simp [rowPermute_apply, hmat]
    · intro hlock'
      by_cases hcc : c' = cStar
      · have hu : r ∈ st.ineligible cStar ∪ elig := by
          dsimp only [st', applyMove] at hlock'
          simpa only [hcc, ↓reduceIte] using hlock'
        rcases Finset.mem_union.mp hu with hold | hnew
        · have hfix := movePerm_fix_locked hinv vStar cStar hold
          have hce : c = cStar := by
            have : movePerm st vStar cStar r c' = c :=
              (movePerm st vStar cStar r).apply_symm_apply c
            rw [hcc, hfix] at this
            exact this.symm
          exact hunlocked (hce ▸ hold)
        · have hv_eq : v = vStar := by
            have h1 : st'.mat r c' = v := by
              dsimp only [st', applyMove, c']
              simp [rowPermute_apply, hmat]
            rw [hcc, (hspec.2.2.2.1 r hnew).1] at h1
            exact h1.symm
          subst hv_eq
          dsimp only [st', applyMove] at hrv'
          simp only [↓reduceIte] at hrv'
          exact (Finset.mem_sdiff.mp hrv').2 hnew
      · have hold : r ∈ st.ineligible c' := by
          simpa [st', applyMove, hcc] using hlock'
        have hfix := movePerm_fix_locked hinv vStar cStar hold
        have hce : c = c' := by
          have : movePerm st vStar cStar r c' = c :=
            (movePerm st vStar cStar r).apply_symm_apply c
          rw [hfix] at this
          exact this.symm
        exact hunlocked (hce ▸ hold)
  · rintro ⟨c', hmat', hunlocked'⟩
    let c := movePerm st vStar cStar r c'
    have hmat : st.mat r c = v := by
      simpa [st', applyMove, rowPermute_apply, c] using hmat'
    have hunlocked : r ∉ st.ineligible c := by
      intro hold
      have hfix := movePerm_fix_locked hinv vStar cStar hold
      have hce : c' = c := (movePerm st vStar cStar r).injective (by simpa [c] using hfix.symm)
      exact hunlocked' (hspec.2.1 c' (hce ▸ hold))
    have hrv : r ∈ st.availRows v := (hex v r).mpr ⟨c, hmat, hunlocked⟩
    dsimp only [st', applyMove]
    split_ifs with hv
    · subst hv
      refine Finset.mem_sdiff.mpr ⟨hrv, ?_⟩
      intro hrel
      have ht := hspec.2.2.2.1 r hrel
      have hc'_eq : c' = cStar := hinj' r (hmat'.trans ht.1.symm)
      exact hunlocked' (hc'_eq ▸ ht.2)
    · exact hrv

/-- Fuel-driven greedy loop of Algorithm 2 (`main.tex:502-518`), returning the final state together
with the number of active relocation iterations executed. -/
def permuteGreedyLoop [DecidableEq Val] (B : ℕ) (vals : List Val) :
    ℕ → PermuteState N m Val → PermuteState N m Val × ℕ
  | 0, st => (st, 0)
  | fuel + 1, st =>
    match bestMove st vals with
    | none => (st, 0)
    | some (vStar, cStar, wStar) =>
      if B < wStar then
        let res := permuteGreedyLoop B vals fuel (applyMove st vStar cStar)
        (res.1, res.2 + 1)
      else
        (st, 0)

/-- Executable Algorithm 2 (`\label{alg:permute_greedy}`, `main.tex:494-521`):
greedily relocates blocks of size `> B` using fuel `N * m` (proved sufficient below). -/
def permuteGreedy [DecidableEq Val] (B : ℕ) (A : Matrix (Fin N) (Fin m) Val) :
    Matrix (Fin N) (Fin m) Val :=
  (permuteGreedyLoop B (matrixDistinctVals A) (N * m) (PermuteState.init A)).1.mat

/-- **Validity of Algorithm 2**: for every block-size threshold `B` and every matrix `A`, the
output of `permuteGreedy B A` lies in `rowPermuteSet A` (hence preserves every row multiset). -/
theorem permuteGreedy_mem_rowPermuteSet [DecidableEq Val] (B : ℕ)
    (A : Matrix (Fin N) (Fin m) Val) :
    permuteGreedy B A ∈ rowPermuteSet A := by
  have hloop : ∀ (fuel : ℕ) (vals : List Val) (st : PermuteState N m Val),
      st.mat ∈ rowPermuteSet A →
      (permuteGreedyLoop B vals fuel st).1.mat ∈ rowPermuteSet A := by
    intro fuel
    induction fuel with
    | zero => intro _ _ h; exact h
    | succ k ih =>
      intro vals st hst
      unfold permuteGreedyLoop
      cases hbm : bestMove st vals with
      | none => exact hst
      | some mv =>
        rcases mv with ⟨vStar, cStar, wStar⟩
        dsimp only
        split_ifs
        · exact ih vals (applyMove st vStar cStar)
            (rowPermuteSet_trans hst
              (mem_rowPermuteSet_iff.mpr ⟨movePerm st vStar cStar, rfl⟩))
        · exact hst
  exact hloop (N * m) (matrixDistinctVals A) (PermuteState.init A) (mem_rowPermuteSet_self A)

/-- **Termination & Invariant Theorem for Algorithm 2 (`main.tex:494-521`)**:
On any matrix `A`, running `permuteGreedyLoop` with fuel `N * m`:
1. preserves `PermuteInv A`;
2. executes `steps` active iterations satisfying `steps * (B + 1) ≤ N * m` (hence at most
   `N * m / (B + 1)` iterations);
3. terminates strictly at the Algorithm 2 stopping condition: every value `v : Val` and column
   `c : Fin m` satisfies `candidateWeight res.1 v c ≤ B`. -/
theorem permuteGreedy_terminates [DecidableEq Val] (B : ℕ) (A : Matrix (Fin N) (Fin m) Val) :
    let res := permuteGreedyLoop B (matrixDistinctVals A) (N * m) (PermuteState.init A)
    PermuteInv A res.1 ∧
      res.2 * (B + 1) ≤ N * m ∧
      (∀ (v : Val) (c : Fin m), candidateWeight res.1 v c ≤ B) := by
  have hloop : ∀ (fuel : ℕ) (vals : List Val) (st : PermuteState N m Val),
      PermuteInv A st →
      totalIneligible st + fuel * (B + 1) ≥ N * m →
      let res := permuteGreedyLoop B vals fuel st
      PermuteInv A res.1 ∧
        totalIneligible st + res.2 * (B + 1) ≤ totalIneligible res.1 ∧
        (∀ v ∈ vals, ∀ c : Fin m, candidateWeight res.1 v c ≤ B) := by
    intro fuel
    induction fuel with
    | zero =>
      intro vals st hinv hge
      have hfull : totalIneligible st = N * m := le_antisymm (totalIneligible_le st) (by omega)
      refine ⟨hinv, by simp [permuteGreedyLoop], ?_⟩
      intro v _ c
      have hcol_full : (st.ineligible c).card = N := by
        by_contra hne
        have hlt : (st.ineligible c).card < N :=
          lt_of_le_of_ne (by simpa using Finset.card_le_univ (st.ineligible c)) hne
        have hsum_lt : totalIneligible st < ∑ _c' : Fin m, N := by
          unfold totalIneligible
          exact Finset.sum_lt_sum
            (fun c' _ => by simpa using Finset.card_le_univ (st.ineligible c'))
            ⟨c, Finset.mem_univ c, hlt⟩
        have hsum_eq : (∑ _c' : Fin m, N) = N * m := by simp [mul_comm]
        omega
      have huniv : st.ineligible c = Finset.univ :=
        Finset.eq_univ_of_card (st.ineligible c) (by simpa using hcol_full)
      have hemp : st.availRows v \ Finset.univ = ∅ := by
        ext x; simp
      simp [permuteGreedyLoop, candidateWeight, huniv, hemp]
    | succ k ih =>
      intro vals st hinv hge
      dsimp only [permuteGreedyLoop]
      have hbm := bestMove_spec st vals
      cases hres : bestMove st vals with
      | none =>
        rw [hres] at hbm
        refine ⟨hinv, by simp, ?_⟩
        intro v hv c
        rcases hbm with hm0 | hnil
        · exact absurd hm0 (Nat.ne_of_gt (Fin.pos c))
        · subst hnil; cases hv
      | some mv =>
        rcases mv with ⟨vStar, cStar, wStar⟩
        rw [hres] at hbm
        by_cases hB : B < wStar
        · simp only [hB, ↓reduceIte]
          have hstep := applyMove_spec hinv vStar cStar
          have hge' : totalIneligible (applyMove st vStar cStar) + k * (B + 1) ≥ N * m := by
            rw [hstep.2.2.2.2, ← hbm.1]
            have : (k + 1) * (B + 1) = k * (B + 1) + (B + 1) := by ring
            omega
          have hih := ih vals (applyMove st vStar cStar) hstep.1 hge'
          refine ⟨hih.1, ?_, hih.2.2⟩
          have hstep_wt : totalIneligible (applyMove st vStar cStar) =
              totalIneligible st + wStar := hbm.1 ▸ hstep.2.2.2.2
          have hmul_eq :
              ((permuteGreedyLoop B vals k (applyMove st vStar cStar)).2 + 1) * (B + 1) =
              (permuteGreedyLoop B vals k (applyMove st vStar cStar)).2 * (B + 1) + (B + 1) := by
            ring
          linarith [hih.2.1]
        · simp only [hB, ↓reduceIte]
          refine ⟨hinv, by simp, ?_⟩
          intro v hv c
          exact le_trans (hbm.2 v hv c) (Nat.le_of_not_lt hB)
  intro res
  have hge0 : totalIneligible (PermuteState.init A) + (N * m) * (B + 1) ≥ N * m := by
    have : N * m ≤ (N * m) * (B + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos B)
    omega
  have hmain := hloop (N * m) (matrixDistinctVals A) (PermuteState.init A) (permuteInv_init A) hge0
  refine ⟨hmain.1, ?_, ?_⟩
  · have hle := totalIneligible_le res.1
    have h0 : totalIneligible (PermuteState.init A) = 0 := by
      simp [totalIneligible, PermuteState.init]
    have hstep := hmain.2.1
    dsimp only [res] at hle ⊢
    omega
  · intro v c
    by_cases hv : v ∈ matrixDistinctVals A
    · exact hmain.2.2 v hv c
    · have hempty : res.1.availRows v = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        obtain ⟨c', hc'⟩ := hmain.1.avail_present v r hr
        rcases mem_rowPermuteSet_iff.mp hmain.1.mem_orbit with ⟨π, hπ⟩
        have hA : A r (π r c') = v := by
          have := congrFun (congrFun hπ r) c'
          simpa [rowPermute_apply] using this.trans hc'
        exact hv (mem_matrixDistinctVals_iff.mpr ⟨r, π r c', hA⟩)
      simp [candidateWeight, hempty]

/-- Under duplicate-free rows (`main.tex:498`), the final state of Algorithm 2 satisfies
`ExactAvail`: every remaining unlocked occurrence of every value `v` is tracked in `availRows v`. -/
theorem permuteGreedy_exactAvail [DecidableEq Val] (B : ℕ) {A : Matrix (Fin N) (Fin m) Val}
    (hdup : ∀ r : Fin N, Function.Injective (A r)) :
    ExactAvail (permuteGreedyLoop B (matrixDistinctVals A) (N * m) (PermuteState.init A)).1 := by
  have hloop : ∀ (fuel : ℕ) (vals : List Val) (st : PermuteState N m Val),
      PermuteInv A st → ExactAvail st →
      ExactAvail (permuteGreedyLoop B vals fuel st).1 := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ hex; exact hex
    | succ k ih =>
      intro vals st hinv hex
      unfold permuteGreedyLoop
      cases hbm : bestMove st vals with
      | none => exact hex
      | some mv =>
        rcases mv with ⟨vStar, cStar, wStar⟩
        dsimp only
        split_ifs
        · exact ih vals (applyMove st vStar cStar) (applyMove_spec hinv vStar cStar).1
            (applyMove_exactAvail hdup hinv hex vStar cStar)
        · exact hex
  exact hloop (N * m) (matrixDistinctVals A) (PermuteState.init A) (permuteInv_init A)
    (exactAvail_init A)

/-- Concrete executable witness for Algorithm 2:
on the duplicate-free-row `2 × 2` matrix `A = [[0, 1], [1, 0]]`, `permuteGreedy 0 A` stays in
`rowPermuteSet A` and strictly reduces `totalColumnEntropy` from `2` bits to `0` bits. -/
theorem permuteGreedy_concrete_witness :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => if i = j then 0 else 1
    (∀ r : Fin 2, Function.Injective (A r)) ∧
      permuteGreedy 0 A ∈ rowPermuteSet A ∧
      totalColumnEntropy (permuteGreedy 0 A) = 0 ∧
      totalColumnEntropy (permuteGreedy 0 A) < totalColumnEntropy A := by
  intro A
  have hdup : ∀ r : Fin 2, Function.Injective (A r) := by
    intro r c₁ c₂ h
    fin_cases r <;> fin_cases c₁ <;> fin_cases c₂ <;> simp [A] at h ⊢
  have hmem := permuteGreedy_mem_rowPermuteSet 0 A
  set A' := permuteGreedy 0 A
  have hvals_mem0 : (0 : ℤ) ∈ matrixDistinctVals A :=
    mem_matrixDistinctVals_iff.mpr ⟨0, 0, by decide⟩
  have hA'_row0 : rowMultiset A' 0 = ({0, 1} : Multiset ℤ) := by
    rcases mem_rowPermuteSet_iff.mp hmem with ⟨π, hπ⟩
    rw [← hπ, rowPermute_rowMultiset]
    decide
  have hA'_row1 : rowMultiset A' 1 = ({0, 1} : Multiset ℤ) := by
    rcases mem_rowPermuteSet_iff.mp hmem with ⟨π, hπ⟩
    rw [← hπ, rowPermute_rowMultiset]
    decide
  have hconst_cols : A' 0 0 = A' 1 0 ∧ A' 0 1 = A' 1 1 := by
    have hstep1 : ∃ vStar cStar,
        bestMove (PermuteState.init A) (matrixDistinctVals A) = some (vStar, cStar, 2) := by
      have hbm := bestMove_spec (PermuteState.init A) (matrixDistinctVals A)
      cases hres : bestMove (PermuteState.init A) (matrixDistinctVals A) with
      | none =>
        rw [hres] at hbm
        rcases hbm with h0 | hnil
        · omega
        · rw [hnil] at hvals_mem0; cases hvals_mem0
      | some mv =>
        rcases mv with ⟨vStar, cStar, wStar⟩
        rw [hres] at hbm
        have hge2 : 2 ≤ wStar := by
          have hw0 : candidateWeight (PermuteState.init A) 0 0 = 2 := by decide
          exact hw0 ▸ hbm.2 0 hvals_mem0 0
        have hle2 : wStar ≤ 2 := by
          rw [hbm.1]
          unfold candidateWeight
          simpa using Finset.card_le_univ
            ((PermuteState.init A).availRows vStar \ (PermuteState.init A).ineligible cStar)
        have hw2 : wStar = 2 := by omega
        exact ⟨vStar, cStar, by rw [hw2]⟩
    rcases hstep1 with ⟨vStar, cStar, hbm1⟩
    let st1 := applyMove (PermuteState.init A) vStar cStar
    have hs1 := applyMove_spec (permuteInv_init A) vStar cStar
    have hbm1_spec := bestMove_spec (PermuteState.init A) (matrixDistinctVals A)
    rw [hbm1] at hbm1_spec
    have helig_univ :
        (PermuteState.init A).availRows vStar \ (PermuteState.init A).ineligible cStar =
          Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [candidateWeight] using hbm1_spec.1.symm)
    have hcol_locked : ∀ r : Fin 2, st1.mat r cStar = vStar ∧ r ∈ st1.ineligible cStar :=
      fun r => hs1.2.2.2.1 r (helig_univ ▸ Finset.mem_univ r)
    have hloop_pres : ∀ (fuel : ℕ) (vals : List ℤ) (st : PermuteState 2 2 ℤ),
        PermuteInv A st →
        ∀ r c, r ∈ st.ineligible c →
          (permuteGreedyLoop 0 vals fuel st).1.mat r c = st.mat r c := by
      intro fuel
      induction fuel with
      | zero => intro _ _ _ _ _ _; rfl
      | succ k ih =>
        intro vals st hinv r c hrc
        unfold permuteGreedyLoop
        cases hbm : bestMove st vals with
        | none => rfl
        | some mv =>
          rcases mv with ⟨v', c', w'⟩
          dsimp only
          split_ifs
          · have hst := applyMove_spec hinv v' c'
            have hih := ih vals (applyMove st v' c') hst.1 r c (hst.2.1 c hrc)
            exact hih.trans (hst.2.2.1 r c hrc)
          · rfl
    have hA'_eq : A' =
        (permuteGreedyLoop 0 (matrixDistinctVals A) 3 st1).1.mat := by
      dsimp only [A', permuteGreedy]
      change (permuteGreedyLoop 0 (matrixDistinctVals A) (3 + 1)
          (PermuteState.init A)).1.mat = _
      conv_lhs =>
        unfold permuteGreedyLoop
        rw [hbm1]
      simp [st1]
    have hsame_cStar : A' 0 cStar = A' 1 cStar := by
      rw [hA'_eq,
        hloop_pres 3 _ st1 hs1.1 0 cStar (hcol_locked 0).2,
        hloop_pres 3 _ st1 hs1.1 1 cStar (hcol_locked 1).2,
        (hcol_locked 0).1, (hcol_locked 1).1]
    have hrow_pair : ∀ r : Fin 2, ({A' r 0, A' r 1} : Multiset ℤ) = ({0, 1} : Multiset ℤ) := by
      intro r
      have hrm : rowMultiset A' r = ({A' r 0, A' r 1} : Multiset ℤ) := by
        rw [rowMultiset_eq_map]
        have huniv : (Finset.univ : Finset (Fin 2)).val = {0, 1} := by decide
        rw [huniv]
        simp
      fin_cases r
      · exact hrm.symm.trans hA'_row0
      · exact hrm.symm.trans hA'_row1
    have hsum_row : ∀ r : Fin 2, A' r 0 + A' r 1 = 1 := by
      intro r
      have h := congrArg Multiset.sum (hrow_pair r)
      simpa using h
    have h0s := hsum_row 0
    have h1s := hsum_row 1
    fin_cases cStar
    · change A' 0 0 = A' 1 0 at hsame_cStar
      exact ⟨hsame_cStar, by omega⟩
    · change A' 0 1 = A' 1 1 at hsame_cStar
      exact ⟨by omega, hsame_cStar⟩
  have hH_A' : totalColumnEntropy A' = 0 := by
    rw [totalColumnEntropy_eq_sum, Fin.sum_univ_two]
    have hc0 : columnMultiset A' 0 = Multiset.replicate 2 (A' 0 0) := by
      rw [columnMultiset_eq_map]
      have huniv : (Finset.univ : Finset (Fin 2)).val = {0, 1} := by decide
      rw [huniv]
      simp [hconst_cols.1, Multiset.replicate_succ]
    have hc1 : columnMultiset A' 1 = Multiset.replicate 2 (A' 0 1) := by
      rw [columnMultiset_eq_map]
      have huniv : (Finset.univ : Finset (Fin 2)).val = {0, 1} := by decide
      rw [huniv]
      simp [hconst_cols.2, Multiset.replicate_succ]
    rw [hc0, hc1, empiricalEntropy_replicate, empiricalEntropy_replicate, add_zero]
  have hH_A : totalColumnEntropy A = 2 := rowPermute_strict_improvement_witness.2.1
  refine ⟨hdup, hmem, hH_A', by linarith⟩

end GreedyPermuteAlgorithm

end Papers.arxiv_2305_16545
