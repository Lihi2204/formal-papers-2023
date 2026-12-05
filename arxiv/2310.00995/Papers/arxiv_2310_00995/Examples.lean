module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper Nalbach, Valentin Promies, Erika
   Ábrahám, Paul Kobialka, "FMplex: A Novel Method for Solving Linear Real Arithmetic Problems",
   arXiv:2310.00995, https://arxiv.org/abs/2310.00995, DOI: https://doi.org/10.4204/EPTCS.390.2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00995.Defs
public import Papers.arxiv_2310_00995.Preliminaries
public import Papers.arxiv_2310_00995.VarElim
public import Papers.arxiv_2310_00995.Algorithm
public import Papers.arxiv_2310_00995.Soundness
public import Papers.arxiv_2310_00995.Termination
public import Papers.arxiv_2310_00995.Backtracking
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Example 4 and Joint Non-Vacuity Witnesses

Formalizes **Example 4** (`main.tex:815-848`) of
*FMplex: A Novel Method for Solving Linear Real Arithmetic Problems* (`arXiv:2310.00995`), proving
that **Algorithm 1c** (even without Line 673, `useIgnore = false`) can certify unsatisfiability
purely via local-conflict backtracking without ever encountering a global conflict, together with
joint non-vacuity witnesses for Algorithms 1a, 1b, and 1c on non-degenerate multi-variable systems.

## Main definitions

- `fmplex1cRecTrace`, `fmplex1cFoundGlobalConflict`: instrumented trace recording global-conflict
  encounters during execution of Algorithm 1c.
- `example4Mat`, `example4Rhs`: the 5×3 linear system from **Example 4** (`main.tex:820-835`).
- `staticMaxLowerStrategy`: static variable ordering eliminating `x₃, x₂, x₁` with lower-bound
  branching (`main.tex:838-847`).
- `satWitnessMat`, `satWitnessRhs`: non-degenerate 4×2 satisfiable system bounded on both sides in
  every coordinate.

## Main results

- `example4_unsat_without_global_conflict`: **Example 4** (`main.tex:815-848`).
- `nonvacuity_unsat_algorithms`, `nonvacuity_sat_algorithms`: joint non-vacuity witnesses across
  Algorithms 1a, 1b, and 1c.
-/

public section

namespace Papers.arxiv_2310_00995

open Matrix

/-! ### Global-Conflict Instrumentation for Algorithm 1c -/

/-- Computable Boolean check recording whether any call visited during `fmplex1cRec` encounters a
global conflict (matching the exact control flow of `fmplex1cRec`). -/
def fmplex1cLoopHasGC {m₀ m n : ℕ} (useIgnore : Bool) (lvl : ℕ) (bmap : Fin m → Fin m₀)
    (step : Fin m → Finset (Fin m₀) → FMplexResultC m₀ n × Bool) :
    List (Fin m) → Finset (Fin m₀) → Bool → Bool
  | [], _, seen => seen
  | i :: rest, I_acc, seen =>
    match step i I_acc with
    | (.unsat _, gc) => seen || gc
    | (.sat _, gc) => seen || gc
    | (.partialUnsat l _, gc) =>
      if l < lvl then
        seen || gc
      else
        let I_next := if useIgnore then insert (bmap i) I_acc else I_acc
        fmplex1cLoopHasGC useIgnore lvl bmap step rest I_next (seen || gc)

/-- Unfolding of `fmplex1cLoopHasGC` on an empty pivot list. -/
theorem fmplex1cLoopHasGC_nil {m₀ m n : ℕ} (useIgnore : Bool) (lvl : ℕ) (bmap : Fin m → Fin m₀)
    (step : Fin m → Finset (Fin m₀) → FMplexResultC m₀ n × Bool)
    (I_acc : Finset (Fin m₀)) (seen : Bool) :
    fmplex1cLoopHasGC useIgnore lvl bmap step [] I_acc seen = seen := by rfl

/-- Unfolding of `fmplex1cLoopHasGC` on a nonempty pivot list. -/
theorem fmplex1cLoopHasGC_cons {m₀ m n : ℕ} (useIgnore : Bool) (lvl : ℕ) (bmap : Fin m → Fin m₀)
    (step : Fin m → Finset (Fin m₀) → FMplexResultC m₀ n × Bool) (i : Fin m) (rest : List (Fin m))
    (I_acc : Finset (Fin m₀)) (seen : Bool) :
    fmplex1cLoopHasGC useIgnore lvl bmap step (i :: rest) I_acc seen =
      match step i I_acc with
      | (.unsat _, gc) => seen || gc
      | (.sat _, gc) => seen || gc
      | (.partialUnsat l _, gc) =>
        if l < lvl then
          seen || gc
        else
          let I_next := if useIgnore then insert (bmap i) I_acc else I_acc
          fmplex1cLoopHasGC useIgnore lvl bmap step rest I_next (seen || gc) := by rfl

/-- Instrumented run returning `(result, foundGlobalConflict)` with identical recursion tree to
`fmplex1cRec`. -/
def fmplex1cRecTrace {m₀ n : ℕ} (useIgnore : Bool) (strat : BranchStrategyC m₀ n) :
    (m : ℕ) → Matrix (Fin m) (Fin n) ℚ → (Fin m → ℚ) → Matrix (Fin m) (Fin m₀) ℚ →
    Finset (Fin m₀) → Finset (Fin m₀) → (Fin m → Fin m₀) →
    ℕ → (Fin m → ℕ) → Finset (Fin n) → FMplexResultC m₀ n × Bool
  | m, A, b, F, N, I, bmap, lvl, bt, rem =>
    if IsTrivialSat A b then
      (.sat (fun _ => 0), false)
    else
      match findGlobalConflict A b F with
      | some i => (.unsat (rowSupport (F i)), true)
      | none =>
        match findLocalConflict A b F bt with
        | some i => (.partialUnsat (bt i - 1) (rowSupport (F i)), false)
        | none =>
          if hrem : rem.Nonempty then
            let I_cur : Finset (Fin m) :=
              if useIgnore then Finset.univ.filter fun r => bmap r ∈ I else ∅
            let sel := strat m A b F N I lvl bt rem I_cur hrem
            let rem' := rem.erase sel.var
            match sel.side with
            | none =>
              match fmplex1cRecTrace useIgnore strat (noBounds A sel.var).card
                  (projMatrixUnbounded A sel.var * A) (projMatrixUnbounded A sel.var *ᵥ b)
                  (projMatrixUnbounded A sel.var * F) N I
                  (fun k => bmap (unboundedParentRow A sel.var k))
                  (lvl + 1) (btLvlUnbounded A sel.var bt) rem' with
              | (.unsat K', gc) => (.unsat K', gc)
              | (.sat α, gc) =>
                (.sat (Function.update α sel.var (unboundedWitnessRat A b sel.var α)), gc)
              | (.partialUnsat l K', gc) =>
                if l < lvl then
                  (.partialUnsat l K', gc)
                else if lvl = 0 then
                  (.unsat K', gc)
                else
                  (.partialUnsat (lvl - 1) K', gc)
            | some _ =>
              let res := fmplex1cLoop useIgnore lvl bmap
                (fun i I_acc => (fmplex1cRecTrace useIgnore strat (m - 1)
                  (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                  (projMatrix A sel.var i * F) (insert (bmap i) N) I_acc
                  (fun k => bmap (projParentRow i k))
                  (lvl + 1) (btLvlNext A sel.var i lvl bt) rem').1)
                (fun i α => Function.update α sel.var (boundValRat A b sel.var i α))
                sel.order I ∅
              let gc := fmplex1cLoopHasGC useIgnore lvl bmap
                (fun i I_acc => fmplex1cRecTrace useIgnore strat (m - 1)
                  (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                  (projMatrix A sel.var i * F) (insert (bmap i) N) I_acc
                  (fun k => bmap (projParentRow i k))
                  (lvl + 1) (btLvlNext A sel.var i lvl bt) rem')
                sel.order I false
              (res, gc)
          else if lvl = 0 then
            (.unsat ∅, false)
          else
            (.partialUnsat (lvl - 1) ∅, false)
termination_by _ _ _ _ _ _ _ _ _ rem => rem.card
decreasing_by all_goals exact Finset.card_erase_lt_of_mem sel.var_mem

/-- Unfolding equation for `fmplex1cRecTrace`. -/
theorem fmplex1cRecTrace_eq {m₀ n : ℕ} (useIgnore : Bool) (strat : BranchStrategyC m₀ n) (m : ℕ)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (F : Matrix (Fin m) (Fin m₀) ℚ)
    (N I : Finset (Fin m₀)) (bmap : Fin m → Fin m₀) (lvl : ℕ) (bt : Fin m → ℕ)
    (rem : Finset (Fin n)) :
    fmplex1cRecTrace useIgnore strat m A b F N I bmap lvl bt rem =
      if IsTrivialSat A b then
        (.sat (fun _ => 0), false)
      else
        match findGlobalConflict A b F with
        | some i => (.unsat (rowSupport (F i)), true)
        | none =>
          match findLocalConflict A b F bt with
          | some i => (.partialUnsat (bt i - 1) (rowSupport (F i)), false)
          | none =>
            if hrem : rem.Nonempty then
              let I_cur : Finset (Fin m) :=
                if useIgnore then Finset.univ.filter fun r => bmap r ∈ I else ∅
              let sel := strat m A b F N I lvl bt rem I_cur hrem
              let rem' := rem.erase sel.var
              match sel.side with
              | none =>
                match fmplex1cRecTrace useIgnore strat (noBounds A sel.var).card
                    (projMatrixUnbounded A sel.var * A) (projMatrixUnbounded A sel.var *ᵥ b)
                    (projMatrixUnbounded A sel.var * F) N I
                    (fun k => bmap (unboundedParentRow A sel.var k))
                    (lvl + 1) (btLvlUnbounded A sel.var bt) rem' with
                | (.unsat K', gc) => (.unsat K', gc)
                | (.sat α, gc) =>
                  (.sat (Function.update α sel.var (unboundedWitnessRat A b sel.var α)), gc)
                | (.partialUnsat l K', gc) =>
                  if l < lvl then
                    (.partialUnsat l K', gc)
                  else if lvl = 0 then
                    (.unsat K', gc)
                  else
                    (.partialUnsat (lvl - 1) K', gc)
              | some _ =>
                let res := fmplex1cLoop useIgnore lvl bmap
                  (fun i I_acc => (fmplex1cRecTrace useIgnore strat (m - 1)
                    (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                    (projMatrix A sel.var i * F) (insert (bmap i) N) I_acc
                    (fun k => bmap (projParentRow i k))
                    (lvl + 1) (btLvlNext A sel.var i lvl bt) rem').1)
                  (fun i α => Function.update α sel.var (boundValRat A b sel.var i α))
                  sel.order I ∅
                let gc := fmplex1cLoopHasGC useIgnore lvl bmap
                  (fun i I_acc => fmplex1cRecTrace useIgnore strat (m - 1)
                    (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                    (projMatrix A sel.var i * F) (insert (bmap i) N) I_acc
                    (fun k => bmap (projParentRow i k))
                    (lvl + 1) (btLvlNext A sel.var i lvl bt) rem')
                  sel.order I false
                (res, gc)
            else if lvl = 0 then
              (.unsat ∅, false)
            else
              (.partialUnsat (lvl - 1) ∅, false) := by
  rw [fmplex1cRecTrace]
  rfl

/-- The first projection of `fmplex1cRecTrace` equals `fmplex1cRec` identically. -/
theorem fmplex1cRecTrace_fst {m₀ n : ℕ} (useIgnore : Bool) (strat : BranchStrategyC m₀ n) :
    ∀ k : ℕ, ∀ {m : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
      {F : Matrix (Fin m) (Fin m₀) ℚ} {N I : Finset (Fin m₀)} {bmap : Fin m → Fin m₀}
      {lvl : ℕ} {bt : Fin m → ℕ} {rem : Finset (Fin n)},
      rem.card = k →
      (fmplex1cRecTrace useIgnore strat m A b F N I bmap lvl bt rem).1 =
        fmplex1cRec useIgnore strat m A b F N I bmap lvl bt rem := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m A b F N I bmap lvl bt rem hcard
    rw [fmplex1cRecTrace_eq, fmplex1cRec_eq]
    by_cases htriv : IsTrivialSat A b
    · simp [htriv]
    · simp only [htriv, ↓reduceIte]
      cases hgc : findGlobalConflict A b F with
      | some i => rfl
      | none =>
        dsimp only
        cases hlc : findLocalConflict A b F bt with
        | some i => rfl
        | none =>
          dsimp only
          by_cases hrem : rem.Nonempty
          · simp only [hrem, ↓reduceDIte]
            set I_cur : Finset (Fin m) :=
              if useIgnore then Finset.univ.filter fun r => bmap r ∈ I else ∅
            set sel := strat m A b F N I lvl bt rem I_cur hrem
            set rem' := rem.erase sel.var
            have hlt : rem'.card < k := hcard ▸ Finset.card_erase_lt_of_mem sel.var_mem
            cases hside : sel.side with
            | none =>
              dsimp only
              have hsub :
                  (fmplex1cRecTrace useIgnore strat (noBounds A sel.var).card
                    (projMatrixUnbounded A sel.var * A) (projMatrixUnbounded A sel.var *ᵥ b)
                    (projMatrixUnbounded A sel.var * F) N I
                    (fun k => bmap (unboundedParentRow A sel.var k))
                    (lvl + 1) (btLvlUnbounded A sel.var bt) rem').1 =
                  fmplex1cRec useIgnore strat (noBounds A sel.var).card
                    (projMatrixUnbounded A sel.var * A) (projMatrixUnbounded A sel.var *ᵥ b)
                    (projMatrixUnbounded A sel.var * F) N I
                    (fun k => bmap (unboundedParentRow A sel.var k))
                    (lvl + 1) (btLvlUnbounded A sel.var bt) rem' :=
                ih rem'.card hlt rfl
              cases hpair : fmplex1cRecTrace useIgnore strat (noBounds A sel.var).card
                  (projMatrixUnbounded A sel.var * A) (projMatrixUnbounded A sel.var *ᵥ b)
                  (projMatrixUnbounded A sel.var * F) N I
                  (fun k => bmap (unboundedParentRow A sel.var k))
                  (lvl + 1) (btLvlUnbounded A sel.var bt) rem' with
              | mk r gc =>
                rw [hpair] at hsub
                dsimp only at hsub ⊢
                rw [← hsub]
                cases r with
                | sat α => rfl
                | unsat K' => rfl
                | partialUnsat l K' =>
                  dsimp only
                  split_ifs <;> rfl
            | some _ =>
              dsimp only
              have hfun : (fun i I_acc => (fmplex1cRecTrace useIgnore strat (m - 1)
                  (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                  (projMatrix A sel.var i * F) (insert (bmap i) N) I_acc
                  (fun k => bmap (projParentRow i k))
                  (lvl + 1) (btLvlNext A sel.var i lvl bt) rem').1) =
                (fun i I_acc => fmplex1cRec useIgnore strat (m - 1)
                  (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                  (projMatrix A sel.var i * F) (insert (bmap i) N) I_acc
                  (fun k => bmap (projParentRow i k))
                  (lvl + 1) (btLvlNext A sel.var i lvl bt) rem') := by
                funext i I_acc
                exact ih rem'.card hlt rfl
              rw [hfun]
          · simp only [hrem, ↓reduceDIte]
            split_ifs <;> rfl

/-- Whether the run `fmplex1c useIgnore strat A₀ b₀` encounters any global conflict. -/
def fmplex1cFoundGlobalConflict {m₀ n : ℕ} (useIgnore : Bool) (strat : BranchStrategyC m₀ n)
    (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ) : Bool :=
  (fmplex1cRecTrace useIgnore strat m₀ A₀ b₀ 1 ∅ ∅ id 0 (fun _ => 0) Finset.univ).2

/-- Unfolding equation for `fmplex1cFoundGlobalConflict`. -/
theorem fmplex1cFoundGlobalConflict_eq {m₀ n : ℕ} (useIgnore : Bool)
    (strat : BranchStrategyC m₀ n) (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ) :
    fmplex1cFoundGlobalConflict useIgnore strat A₀ b₀ =
      (fmplex1cRecTrace useIgnore strat m₀ A₀ b₀ 1 ∅ ∅ id 0 (fun _ => 0) Finset.univ).2 := by
  rfl

/-! ### Example 4 System and Strategy (`main.tex:815-848`) -/

/-- Coefficient matrix of **Example 4** (`main.tex:820-835`). -/
def example4Mat : Matrix (Fin 5) (Fin 3) ℚ :=
  Matrix.of fun i j => match i.1, j.1 with
    | 0, 2 => -1
    | 1, 0 => 1
    | 1, 1 => -1
    | 1, 2 => -1
    | 2, 0 => 1
    | 3, 0 => -1
    | 3, 1 => 1
    | 4, 1 => -1
    | 4, 2 => 1
    | _, _ => 0

/-- Right-hand side vector `[0, 0, -1, -1, 0]` of **Example 4** (`main.tex:832-835`). -/
def example4Rhs : Fin 5 → ℚ := fun i =>
  match i.1 with
  | 2 => -1
  | 3 => -1
  | _ => 0

/-- Static variable-order strategy eliminating the largest remaining variable (`x₃, x₂, x₁` on
`Fin 3`) and always branching on lower bounds in ascending row order (`main.tex:838-847`). -/
def staticMaxLowerStrategy (m₀ n : ℕ) : BranchStrategyC m₀ n :=
  fun _m A _b _F _N _I _lvl _bt rem I_cur hrem =>
    let j := rem.max' hrem
    if hLU : (lowerBounds A j).Nonempty ∧ (upperBounds A j).Nonempty then
      { var := j
        var_mem := Finset.max'_mem rem hrem
        side := some false
        side_valid := hLU
        order := ((lowerBounds A j) \ I_cur).sort (· ≤ ·)
        order_nodup := Finset.sort_nodup _ _
        order_mem := fun i => Finset.mem_sort (· ≤ ·) }
    else
      { var := j
        var_mem := Finset.max'_mem rem hrem
        side := none
        side_valid := hLU
        order := []
        order_nodup := List.nodup_nil
        order_mem := fun _ => by simp }

/-! ### Explicit Intermediate States of Example 4 (`main.tex:838-847`) -/

private def ex4C1Mat : Matrix (Fin 4) (Fin 3) ℚ :=
  Matrix.of fun i j => match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => -1
    | 1, 0 => 1
    | 2, 0 => -1
    | 2, 1 => 1
    | 3, 1 => -1
    | _, _ => 0

private def ex4C1Rhs : Fin 4 → ℚ := fun i =>
  match i.1 with | 1 => -1 | 2 => -1 | _ => 0

private def ex4C1F : Matrix (Fin 4) (Fin 5) ℚ :=
  Matrix.of fun i j => match i.1, j.1 with
    | 0, 0 => -1
    | 0, 1 => 1
    | 1, 2 => 1
    | 2, 3 => 1
    | 3, 0 => 1
    | 3, 4 => 1
    | _, _ => 0

private def ex4C1Bt : Fin 4 → ℕ := fun i => if i.1 = 0 then 1 else 0

private def ex4C11Mat : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j => match i.1, j.1 with
    | 0, 0 => 1
    | 2, 0 => -1
    | _, _ => 0

private def ex4C11Rhs : Fin 3 → ℚ := fun i =>
  match i.1 with | 0 => -1 | 1 => -1 | _ => 0

private def ex4C11F : Matrix (Fin 3) (Fin 5) ℚ :=
  Matrix.of fun i j => match i.1, j.1 with
    | 0, 2 => 1
    | 1, 0 => -1
    | 1, 1 => 1
    | 1, 3 => 1
    | 2, 0 => 2
    | 2, 1 => -1
    | 2, 4 => 1
    | _, _ => 0

private def ex4C11Bt : Fin 3 → ℕ := fun i => i.1

private def ex4C2Mat : Matrix (Fin 4) (Fin 3) ℚ :=
  Matrix.of fun i j => match i.1, j.1 with
    | 0, 0 => -1
    | 0, 1 => 1
    | 1, 0 => 1
    | 2, 0 => -1
    | 2, 1 => 1
    | 3, 0 => 1
    | 3, 1 => -2
    | _, _ => 0

private def ex4C2Rhs : Fin 4 → ℚ := fun i =>
  match i.1 with | 1 => -1 | 2 => -1 | _ => 0

private def ex4C2F : Matrix (Fin 4) (Fin 5) ℚ :=
  Matrix.of fun i j => match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => -1
    | 1, 2 => 1
    | 2, 3 => 1
    | 3, 1 => 1
    | 3, 4 => 1
    | _, _ => 0

private def ex4C2Bt : Fin 4 → ℕ := fun i => if i.1 = 0 then 1 else 0

private def ex4C21Mat : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j => match i.1, j.1 with
    | 0, 0 => -1 / 2
    | 1, 0 => 1
    | 2, 0 => -1 / 2
    | _, _ => 0

private def ex4C21Rhs : Fin 3 → ℚ := fun i =>
  match i.1 with | 1 => -1 | 2 => -1 | _ => 0

private def ex4C21F : Matrix (Fin 3) (Fin 5) ℚ :=
  Matrix.of fun i j => match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => -1 / 2
    | 0, 4 => 1 / 2
    | 1, 2 => 1
    | 2, 1 => 1 / 2
    | 2, 3 => 1
    | 2, 4 => 1 / 2
    | _, _ => 0

private def ex4C21Bt : Fin 3 → ℕ := fun i => if i.1 = 0 then 1 else 0

private def ex4C211Mat : Matrix (Fin 2) (Fin 3) ℚ := 0

private def ex4C211Rhs : Fin 2 → ℚ := fun i =>
  match i.1 with | 0 => -1 | _ => -2

private def ex4C211F : Matrix (Fin 2) (Fin 5) ℚ :=
  Matrix.of fun i j => match i.1, j.1 with
    | 0, 0 => 2
    | 0, 1 => -1
    | 0, 2 => 1
    | 0, 4 => 1
    | 1, 0 => -2
    | 1, 1 => 2
    | 1, 3 => 2
    | _, _ => 0

private def ex4C211Bt : Fin 2 → ℕ := fun i => if i.1 = 0 then 1 else 3

/-! ### Helper Lemmas for Finite Sorting and Projection Checks -/

private theorem finset_sort_singleton {α : Type*} [LinearOrder α] (a : α) :
    ({a} : Finset α).sort (· ≤ ·) = [a] := by
  have hlen : (({a} : Finset α).sort (· ≤ ·)).length = 1 := by
    rw [Finset.length_sort, Finset.card_singleton]
  match h : ({a} : Finset α).sort (· ≤ ·) with
  | [] => simp [h] at hlen
  | [x] =>
    have hx : x ∈ ({a} : Finset α) := (Finset.mem_sort (· ≤ ·)).mp (by simp [h])
    rw [Finset.mem_singleton.mp hx]
  | _ :: _ :: _ => simp [h] at hlen

private theorem finset_sort_pair {α : Type*} [LinearOrder α] {a b : α} (hab : a < b) :
    ({a, b} : Finset α).sort (· ≤ ·) = [a, b] := by
  have hne : a ≠ b := ne_of_lt hab
  have hlen : (({a, b} : Finset α).sort (· ≤ ·)).length = 2 := by
    rw [Finset.length_sort, Finset.card_pair hne]
  have hpw := Finset.pairwise_sort ({a, b} : Finset α) (· ≤ ·)
  have hnd := Finset.sort_nodup ({a, b} : Finset α) (· ≤ ·)
  match h : ({a, b} : Finset α).sort (· ≤ ·) with
  | [] => simp [h] at hlen
  | [_] => simp [h] at hlen
  | [x, y] =>
    rw [h] at hpw hnd
    have hxy_le : x ≤ y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
    have hxy_ne : x ≠ y := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self)
    have hx : x ∈ ({a, b} : Finset α) := (Finset.mem_sort (· ≤ ·)).mp (by simp [h])
    have hy : y ∈ ({a, b} : Finset α) := (Finset.mem_sort (· ≤ ·)).mp (by simp [h])
    rcases Finset.mem_insert.mp hx with rfl | hxb
    · rcases Finset.mem_insert.mp hy with rfl | hyb
      · exact (hxy_ne rfl).elim
      · rw [Finset.mem_singleton.mp hyb]
    · rw [Finset.mem_singleton.mp hxb] at hxy_le hxy_ne
      rcases Finset.mem_insert.mp hy with rfl | hyb
      · exact (not_lt.mpr hxy_le hab).elim
      · exact (hxy_ne (Finset.mem_singleton.mp hyb).symm).elim
  | _ :: _ :: _ :: _ => simp [h] at hlen

private theorem findGlobalConflict_eq_none_of {m m₀ n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ}
    {b : Fin m → ℚ} {F : Matrix (Fin m) (Fin m₀) ℚ}
    (hno : ∀ i : Fin m, ¬ IsGlobalConflict A b F i) :
    findGlobalConflict A b F = none := by
  cases h : findGlobalConflict A b F with
  | none => rfl
  | some i => exact (hno i (findGlobalConflict_eq_some h)).elim

private theorem findLocalConflict_eq_none_of {m m₀ n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ}
    {b : Fin m → ℚ} {F : Matrix (Fin m) (Fin m₀) ℚ} {bt : Fin m → ℕ}
    (hno : ∀ i : Fin m, ¬ IsLocalConflict A b F i) :
    findLocalConflict A b F bt = none := by
  cases h : findLocalConflict A b F bt with
  | none => rfl
  | some i => exact (hno i (findLocalConflict_eq_some h).1).elim

private theorem findLocalConflict_eq_some_of_unique_min {m m₀ n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {F : Matrix (Fin m) (Fin m₀) ℚ}
    {bt : Fin m → ℕ} {i₀ : Fin m} (hloc₀ : IsLocalConflict A b F i₀)
    (huniq : ∀ r : Fin m, r ≠ i₀ → IsLocalConflict A b F r → bt i₀ < bt r) :
    findLocalConflict A b F bt = some i₀ := by
  cases h : findLocalConflict A b F bt with
  | none => exact (findLocalConflict_eq_none h i₀ hloc₀).elim
  | some r =>
    obtain ⟨hr_loc, hr_min⟩ := findLocalConflict_eq_some h
    have hle : bt r ≤ bt i₀ := hr_min i₀ hloc₀
    have hreq : r = i₀ := by
      by_contra hne
      exact not_lt.mpr hle (huniq r hne hr_loc)
    rw [hreq]

/-- Helper computing `projMatrix A j i * M` row-by-row via `projMatrix_row_of_*`. -/
private theorem projMatrix_mul_apply_of_neg {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℚ}
    {j : Fin n} {i : Fin m} (M : Matrix (Fin m) (Fin p) ℚ) {k : Fin (m - 1)}
    (hneg : A (projParentRow i k) j < 0) (t : Fin p) :
    (projMatrix A j i * M) k t =
      (A i j)⁻¹ * M i t - (A (projParentRow i k) j)⁻¹ * M (projParentRow i k) t := by
  change projMatrix A j i k ⬝ᵥ (fun s => M s t) = _
  rw [projMatrix_row_of_neg hneg, sub_dotProduct, smul_dotProduct, smul_dotProduct,
    single_dotProduct, single_dotProduct, one_mul, one_mul, smul_eq_mul, smul_eq_mul]

private theorem projMatrix_mul_apply_of_pos {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℚ}
    {j : Fin n} {i : Fin m} (M : Matrix (Fin m) (Fin p) ℚ) {k : Fin (m - 1)}
    (hpos : 0 < A (projParentRow i k) j) (t : Fin p) :
    (projMatrix A j i * M) k t =
      -(A i j)⁻¹ * M i t + (A (projParentRow i k) j)⁻¹ * M (projParentRow i k) t := by
  change projMatrix A j i k ⬝ᵥ (fun s => M s t) = _
  rw [projMatrix_row_of_pos hpos, add_dotProduct, smul_dotProduct, smul_dotProduct,
    single_dotProduct, single_dotProduct, one_mul, one_mul, smul_eq_mul, smul_eq_mul]

private theorem projMatrix_mulVec_apply_of_neg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ}
    {j : Fin n} {i : Fin m} (v : Fin m → ℚ) {k : Fin (m - 1)}
    (hneg : A (projParentRow i k) j < 0) :
    (projMatrix A j i *ᵥ v) k =
      (A i j)⁻¹ * v i - (A (projParentRow i k) j)⁻¹ * v (projParentRow i k) := by
  change projMatrix A j i k ⬝ᵥ v = _
  rw [projMatrix_row_of_neg hneg, sub_dotProduct, smul_dotProduct, smul_dotProduct,
    single_dotProduct, single_dotProduct, one_mul, one_mul, smul_eq_mul, smul_eq_mul]

private theorem projMatrix_mulVec_apply_of_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ}
    {j : Fin n} {i : Fin m} (v : Fin m → ℚ) {k : Fin (m - 1)}
    (hpos : 0 < A (projParentRow i k) j) :
    (projMatrix A j i *ᵥ v) k =
      -(A i j)⁻¹ * v i + (A (projParentRow i k) j)⁻¹ * v (projParentRow i k) := by
  change projMatrix A j i k ⬝ᵥ v = _
  rw [projMatrix_row_of_pos hpos, add_dotProduct, smul_dotProduct, smul_dotProduct,
    single_dotProduct, single_dotProduct, one_mul, one_mul, smul_eq_mul, smul_eq_mul]

private theorem projMatrix_mulVec_apply_of_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ}
    {j : Fin n} {i : Fin m} (v : Fin m → ℚ) {k : Fin (m - 1)}
    (hzero : A (projParentRow i k) j = 0) :
    (projMatrix A j i *ᵥ v) k = v (projParentRow i k) := by
  change projMatrix A j i k ⬝ᵥ v = _
  rw [projMatrix_row_of_zero hzero, single_dotProduct, one_mul]

/-- Clean bounded-branch unfolding of `fmplex1cRecTrace` avoiding rewriting inside the unused
unbounded branch. -/
private theorem fmplex1cRecTrace_of_bounded {m₀ m n : ℕ} {useIgnore : Bool}
    {strat : BranchStrategyC m₀ n} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {F : Matrix (Fin m) (Fin m₀) ℚ} {N I : Finset (Fin m₀)} {bmap : Fin m → Fin m₀}
    {lvl : ℕ} {bt : Fin m → ℕ} {rem : Finset (Fin n)}
    (htriv : ¬ IsTrivialSat A b) (hgc : findGlobalConflict A b F = none)
    (hlc : findLocalConflict A b F bt = none) (hrem : rem.Nonempty)
    {j : Fin n} {sideb : Bool} {ord : List (Fin m)}
    (hvar : (strat m A b F N I lvl bt rem
      (if useIgnore then Finset.univ.filter fun r => bmap r ∈ I else ∅) hrem).var = j)
    (hside : (strat m A b F N I lvl bt rem
      (if useIgnore then Finset.univ.filter fun r => bmap r ∈ I else ∅) hrem).side = some sideb)
    (hord : (strat m A b F N I lvl bt rem
      (if useIgnore then Finset.univ.filter fun r => bmap r ∈ I else ∅) hrem).order = ord) :
    fmplex1cRecTrace useIgnore strat m A b F N I bmap lvl bt rem =
      (fmplex1cLoop useIgnore lvl bmap
        (fun i I_acc => (fmplex1cRecTrace useIgnore strat (m - 1)
          (projMatrix A j i * A) (projMatrix A j i *ᵥ b) (projMatrix A j i * F)
          (insert (bmap i) N) I_acc (fun k => bmap (projParentRow i k))
          (lvl + 1) (btLvlNext A j i lvl bt) (rem.erase j)).1)
        (fun i α => Function.update α j (boundValRat A b j i α)) ord I ∅,
       fmplex1cLoopHasGC useIgnore lvl bmap
        (fun i I_acc => fmplex1cRecTrace useIgnore strat (m - 1)
          (projMatrix A j i * A) (projMatrix A j i *ᵥ b) (projMatrix A j i * F)
          (insert (bmap i) N) I_acc (fun k => bmap (projParentRow i k))
          (lvl + 1) (btLvlNext A j i lvl bt) (rem.erase j)) ord I false) := by
  rw [fmplex1cRecTrace_eq]
  simp only [htriv, ↓reduceIte, hgc, hlc, hrem, ↓reduceDIte]
  set I_cur : Finset (Fin m) := if useIgnore then Finset.univ.filter fun r => bmap r ∈ I else ∅
  set sel := strat m A b F N I lvl bt rem I_cur hrem
  have hside' : sel.side = some sideb := hside
  have hvar' : sel.var = j := hvar
  have hord' : sel.order = ord := hord
  rw [hside']
  dsimp only
  rw [hvar', hord']

/-- Helper extracting `var`, `side`, and `order` from `staticMaxLowerStrategy` on a bounded
variable. -/
private theorem staticMaxLowerStrategy_bounded {m₀ m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ}
    {b : Fin m → ℚ} {F : Matrix (Fin m) (Fin m₀) ℚ} {N I : Finset (Fin m₀)}
    {lvl : ℕ} {bt : Fin m → ℕ} {rem : Finset (Fin n)} {I_cur : Finset (Fin m)}
    (hrem : rem.Nonempty) {j : Fin n} (hj : rem.max' hrem = j)
    (hLU : (lowerBounds A j).Nonempty ∧ (upperBounds A j).Nonempty) :
    (staticMaxLowerStrategy m₀ n m A b F N I lvl bt rem I_cur hrem).var = j ∧
    (staticMaxLowerStrategy m₀ n m A b F N I lvl bt rem I_cur hrem).side = some false ∧
    (staticMaxLowerStrategy m₀ n m A b F N I lvl bt rem I_cur hrem).order =
      ((lowerBounds A j) \ I_cur).sort (· ≤ ·) := by
  unfold staticMaxLowerStrategy
  dsimp only
  have hLU' : (lowerBounds A (rem.max' hrem)).Nonempty ∧ (upperBounds A (rem.max' hrem)).Nonempty :=
    hj.symm ▸ hLU
  rw [dite_eq_left hLU']
  exact ⟨hj, rfl, by dsimp only; rw [hj]⟩

/-! ### Step-by-Step Verification of the 6 Nodes of Example 4 -/

private theorem ex4_step_C1 :
    projMatrix example4Mat 2 0 * example4Mat = ex4C1Mat ∧
    projMatrix example4Mat 2 0 *ᵥ example4Rhs = ex4C1Rhs ∧
    projMatrix example4Mat 2 0 * (1 : Matrix (Fin 5) (Fin 5) ℚ) = ex4C1F ∧
    btLvlNext example4Mat 2 0 0 (fun _ => 0) = ex4C1Bt := by
  have hp0 : projParentRow (0 : Fin 5) (0 : Fin 4) = 1 := by rw [projParentRow_eq]; decide
  have hp1 : projParentRow (0 : Fin 5) (1 : Fin 4) = 2 := by rw [projParentRow_eq]; decide
  have hp2 : projParentRow (0 : Fin 5) (2 : Fin 4) = 3 := by rw [projParentRow_eq]; decide
  have hp3 : projParentRow (0 : Fin 5) (3 : Fin 4) = 4 := by rw [projParentRow_eq]; decide
  have h0 : example4Mat (projParentRow 0 (0 : Fin 4)) 2 < 0 := by rw [hp0]; decide
  have h1 : example4Mat (projParentRow 0 (1 : Fin 4)) 2 = 0 := by rw [hp1]; decide
  have h2 : example4Mat (projParentRow 0 (2 : Fin 4)) 2 = 0 := by rw [hp2]; decide
  have h3 : 0 < example4Mat (projParentRow 0 (3 : Fin 4)) 2 := by rw [hp3]; decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext k t
    fin_cases k
    · change (projMatrix example4Mat 2 0 * example4Mat) 0 t = ex4C1Mat 0 t
      rw [projMatrix_mul_apply_of_neg _ h0, hp0]
      fin_cases t <;> norm_num [example4Mat, ex4C1Mat]
    · change (projMatrix example4Mat 2 0 * example4Mat) 1 t = ex4C1Mat 1 t
      rw [congr_fun (projMatrix_mul_row_of_zero _ _ _ _ h1) t, hp1]
      fin_cases t <;> decide
    · change (projMatrix example4Mat 2 0 * example4Mat) 2 t = ex4C1Mat 2 t
      rw [congr_fun (projMatrix_mul_row_of_zero _ _ _ _ h2) t, hp2]
      fin_cases t <;> decide
    · change (projMatrix example4Mat 2 0 * example4Mat) 3 t = ex4C1Mat 3 t
      rw [projMatrix_mul_apply_of_pos _ h3, hp3]
      fin_cases t <;> norm_num [example4Mat, ex4C1Mat]
  · ext k
    fin_cases k
    · change (projMatrix example4Mat 2 0 *ᵥ example4Rhs) 0 = ex4C1Rhs 0
      rw [projMatrix_mulVec_apply_of_neg _ h0, hp0]; norm_num [example4Mat, example4Rhs, ex4C1Rhs]
    · change (projMatrix example4Mat 2 0 *ᵥ example4Rhs) 1 = ex4C1Rhs 1
      rw [projMatrix_mulVec_apply_of_zero _ h1, hp1]; decide
    · change (projMatrix example4Mat 2 0 *ᵥ example4Rhs) 2 = ex4C1Rhs 2
      rw [projMatrix_mulVec_apply_of_zero _ h2, hp2]; decide
    · change (projMatrix example4Mat 2 0 *ᵥ example4Rhs) 3 = ex4C1Rhs 3
      rw [projMatrix_mulVec_apply_of_pos _ h3, hp3]; norm_num [example4Mat, example4Rhs, ex4C1Rhs]
  · ext k t
    fin_cases k
    · change (projMatrix example4Mat 2 0 * (1 : Matrix (Fin 5) (Fin 5) ℚ)) 0 t = ex4C1F 0 t
      rw [projMatrix_mul_apply_of_neg _ h0, hp0]
      fin_cases t <;> simp [Matrix.one_apply, example4Mat, ex4C1F]
    · change (projMatrix example4Mat 2 0 * (1 : Matrix (Fin 5) (Fin 5) ℚ)) 1 t = ex4C1F 1 t
      rw [congr_fun (projMatrix_mul_row_of_zero _ _ _ _ h1) t, hp1]
      fin_cases t <;> simp [Matrix.one_apply, ex4C1F]
    · change (projMatrix example4Mat 2 0 * (1 : Matrix (Fin 5) (Fin 5) ℚ)) 2 t = ex4C1F 2 t
      rw [congr_fun (projMatrix_mul_row_of_zero _ _ _ _ h2) t, hp2]
      fin_cases t <;> simp [Matrix.one_apply, ex4C1F]
    · change (projMatrix example4Mat 2 0 * (1 : Matrix (Fin 5) (Fin 5) ℚ)) 3 t = ex4C1F 3 t
      rw [projMatrix_mul_apply_of_pos _ h3, hp3]
      fin_cases t <;> simp [Matrix.one_apply, example4Mat, ex4C1F]
  · funext k
    fin_cases k
    · change btLvlNext example4Mat 2 0 0 (fun _ => 0) 0 = ex4C1Bt 0
      rw [btLvlNext_of_sub (ne_of_lt h0)]
      · rfl
      · rintro ⟨hpos, _⟩
        rw [congr_fun (projMatrix_row_of_neg h0) 0, hp0] at hpos
        norm_num [example4Mat, Pi.single_apply] at hpos
    · change btLvlNext example4Mat 2 0 0 (fun _ => 0) 1 = ex4C1Bt 1
      rw [btLvlNext_of_zero h1]; rfl
    · change btLvlNext example4Mat 2 0 0 (fun _ => 0) 2 = ex4C1Bt 2
      rw [btLvlNext_of_zero h2]; rfl
    · change btLvlNext example4Mat 2 0 0 (fun _ => 0) 3 = ex4C1Bt 3
      rw [btLvlNext_of_pos (ne_of_gt h3)]
      · rfl
      · constructor
        · rw [congr_fun (projMatrix_row_of_pos h3) 0, hp3]
          norm_num [example4Mat, Pi.single_apply]
        · rw [congr_fun (projMatrix_row_of_pos h3) _, hp3]
          norm_num [example4Mat, Pi.single_apply]

private theorem ex4_step_C11 :
    projMatrix ex4C1Mat 1 0 * ex4C1Mat = ex4C11Mat ∧
    projMatrix ex4C1Mat 1 0 *ᵥ ex4C1Rhs = ex4C11Rhs ∧
    projMatrix ex4C1Mat 1 0 * ex4C1F = ex4C11F ∧
    btLvlNext ex4C1Mat 1 0 1 ex4C1Bt = ex4C11Bt := by
  have hp0 : projParentRow (0 : Fin 4) (0 : Fin 3) = 1 := by rw [projParentRow_eq]; decide
  have hp1 : projParentRow (0 : Fin 4) (1 : Fin 3) = 2 := by rw [projParentRow_eq]; decide
  have hp2 : projParentRow (0 : Fin 4) (2 : Fin 3) = 3 := by rw [projParentRow_eq]; decide
  have h0 : ex4C1Mat (projParentRow 0 (0 : Fin 3)) 1 = 0 := by rw [hp0]; decide
  have h1 : 0 < ex4C1Mat (projParentRow 0 (1 : Fin 3)) 1 := by rw [hp1]; decide
  have h2 : ex4C1Mat (projParentRow 0 (2 : Fin 3)) 1 < 0 := by rw [hp2]; decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext k t
    fin_cases k
    · change (projMatrix ex4C1Mat 1 0 * ex4C1Mat) 0 t = ex4C11Mat 0 t
      rw [congr_fun (projMatrix_mul_row_of_zero _ _ _ _ h0) t, hp0]
      fin_cases t <;> decide
    · change (projMatrix ex4C1Mat 1 0 * ex4C1Mat) 1 t = ex4C11Mat 1 t
      rw [projMatrix_mul_apply_of_pos _ h1, hp1]
      fin_cases t <;> norm_num [ex4C1Mat, ex4C11Mat]
    · change (projMatrix ex4C1Mat 1 0 * ex4C1Mat) 2 t = ex4C11Mat 2 t
      rw [projMatrix_mul_apply_of_neg _ h2, hp2]
      fin_cases t <;> norm_num [ex4C1Mat, ex4C11Mat]
  · ext k
    fin_cases k
    · change (projMatrix ex4C1Mat 1 0 *ᵥ ex4C1Rhs) 0 = ex4C11Rhs 0
      rw [projMatrix_mulVec_apply_of_zero _ h0, hp0]; decide
    · change (projMatrix ex4C1Mat 1 0 *ᵥ ex4C1Rhs) 1 = ex4C11Rhs 1
      rw [projMatrix_mulVec_apply_of_pos _ h1, hp1]; norm_num [ex4C1Mat, ex4C1Rhs, ex4C11Rhs]
    · change (projMatrix ex4C1Mat 1 0 *ᵥ ex4C1Rhs) 2 = ex4C11Rhs 2
      rw [projMatrix_mulVec_apply_of_neg _ h2, hp2]; norm_num [ex4C1Mat, ex4C1Rhs, ex4C11Rhs]
  · ext k t
    fin_cases k
    · change (projMatrix ex4C1Mat 1 0 * ex4C1F) 0 t = ex4C11F 0 t
      rw [congr_fun (projMatrix_mul_row_of_zero _ _ _ _ h0) t, hp0]
      fin_cases t <;> decide
    · change (projMatrix ex4C1Mat 1 0 * ex4C1F) 1 t = ex4C11F 1 t
      rw [projMatrix_mul_apply_of_pos _ h1, hp1]
      fin_cases t <;> norm_num [ex4C1Mat, ex4C1F, ex4C11F]
    · change (projMatrix ex4C1Mat 1 0 * ex4C1F) 2 t = ex4C11F 2 t
      rw [projMatrix_mul_apply_of_neg _ h2, hp2]
      fin_cases t <;> norm_num [ex4C1Mat, ex4C1F, ex4C11F]
  · funext k
    fin_cases k
    · change btLvlNext ex4C1Mat 1 0 1 ex4C1Bt 0 = ex4C11Bt 0
      rw [btLvlNext_of_zero h0, hp0]; decide
    · change btLvlNext ex4C1Mat 1 0 1 ex4C1Bt 1 = ex4C11Bt 1
      rw [btLvlNext_of_pos (ne_of_gt h1)]
      · rw [hp1]; decide
      · constructor
        · rw [congr_fun (projMatrix_row_of_pos h1) 0, hp1]
          norm_num [ex4C1Mat, Pi.single_apply]
        · rw [congr_fun (projMatrix_row_of_pos h1) _, hp1]
          norm_num [ex4C1Mat, Pi.single_apply]
    · change btLvlNext ex4C1Mat 1 0 1 ex4C1Bt 2 = ex4C11Bt 2
      rw [btLvlNext_of_sub (ne_of_lt h2)]
      · decide
      · rintro ⟨hpos, _⟩
        rw [congr_fun (projMatrix_row_of_neg h2) 0, hp2] at hpos
        norm_num [ex4C1Mat, Pi.single_apply] at hpos

private theorem ex4_step_C2 :
    projMatrix example4Mat 2 1 * example4Mat = ex4C2Mat ∧
    projMatrix example4Mat 2 1 *ᵥ example4Rhs = ex4C2Rhs ∧
    projMatrix example4Mat 2 1 * (1 : Matrix (Fin 5) (Fin 5) ℚ) = ex4C2F ∧
    btLvlNext example4Mat 2 1 0 (fun _ => 0) = ex4C2Bt := by
  have hp0 : projParentRow (1 : Fin 5) (0 : Fin 4) = 0 := by rw [projParentRow_eq]; decide
  have hp1 : projParentRow (1 : Fin 5) (1 : Fin 4) = 2 := by rw [projParentRow_eq]; decide
  have hp2 : projParentRow (1 : Fin 5) (2 : Fin 4) = 3 := by rw [projParentRow_eq]; decide
  have hp3 : projParentRow (1 : Fin 5) (3 : Fin 4) = 4 := by rw [projParentRow_eq]; decide
  have h0 : example4Mat (projParentRow 1 (0 : Fin 4)) 2 < 0 := by rw [hp0]; decide
  have h1 : example4Mat (projParentRow 1 (1 : Fin 4)) 2 = 0 := by rw [hp1]; decide
  have h2 : example4Mat (projParentRow 1 (2 : Fin 4)) 2 = 0 := by rw [hp2]; decide
  have h3 : 0 < example4Mat (projParentRow 1 (3 : Fin 4)) 2 := by rw [hp3]; decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext k t
    fin_cases k
    · change (projMatrix example4Mat 2 1 * example4Mat) 0 t = ex4C2Mat 0 t
      rw [projMatrix_mul_apply_of_neg _ h0, hp0]
      fin_cases t <;> norm_num [example4Mat, ex4C2Mat]
    · change (projMatrix example4Mat 2 1 * example4Mat) 1 t = ex4C2Mat 1 t
      rw [congr_fun (projMatrix_mul_row_of_zero _ _ _ _ h1) t, hp1]
      fin_cases t <;> decide
    · change (projMatrix example4Mat 2 1 * example4Mat) 2 t = ex4C2Mat 2 t
      rw [congr_fun (projMatrix_mul_row_of_zero _ _ _ _ h2) t, hp2]
      fin_cases t <;> decide
    · change (projMatrix example4Mat 2 1 * example4Mat) 3 t = ex4C2Mat 3 t
      rw [projMatrix_mul_apply_of_pos _ h3, hp3]
      fin_cases t <;> norm_num [example4Mat, ex4C2Mat]
  · ext k
    fin_cases k
    · change (projMatrix example4Mat 2 1 *ᵥ example4Rhs) 0 = ex4C2Rhs 0
      rw [projMatrix_mulVec_apply_of_neg _ h0, hp0]; norm_num [example4Mat, example4Rhs, ex4C2Rhs]
    · change (projMatrix example4Mat 2 1 *ᵥ example4Rhs) 1 = ex4C2Rhs 1
      rw [projMatrix_mulVec_apply_of_zero _ h1, hp1]; decide
    · change (projMatrix example4Mat 2 1 *ᵥ example4Rhs) 2 = ex4C2Rhs 2
      rw [projMatrix_mulVec_apply_of_zero _ h2, hp2]; decide
    · change (projMatrix example4Mat 2 1 *ᵥ example4Rhs) 3 = ex4C2Rhs 3
      rw [projMatrix_mulVec_apply_of_pos _ h3, hp3]; norm_num [example4Mat, example4Rhs, ex4C2Rhs]
  · ext k t
    fin_cases k
    · change (projMatrix example4Mat 2 1 * (1 : Matrix (Fin 5) (Fin 5) ℚ)) 0 t = ex4C2F 0 t
      rw [projMatrix_mul_apply_of_neg _ h0, hp0]
      fin_cases t <;> simp [Matrix.one_apply, example4Mat, ex4C2F]
    · change (projMatrix example4Mat 2 1 * (1 : Matrix (Fin 5) (Fin 5) ℚ)) 1 t = ex4C2F 1 t
      rw [congr_fun (projMatrix_mul_row_of_zero _ _ _ _ h1) t, hp1]
      fin_cases t <;> simp [Matrix.one_apply, ex4C2F]
    · change (projMatrix example4Mat 2 1 * (1 : Matrix (Fin 5) (Fin 5) ℚ)) 2 t = ex4C2F 2 t
      rw [congr_fun (projMatrix_mul_row_of_zero _ _ _ _ h2) t, hp2]
      fin_cases t <;> simp [Matrix.one_apply, ex4C2F]
    · change (projMatrix example4Mat 2 1 * (1 : Matrix (Fin 5) (Fin 5) ℚ)) 3 t = ex4C2F 3 t
      rw [projMatrix_mul_apply_of_pos _ h3, hp3]
      fin_cases t <;> simp [Matrix.one_apply, example4Mat, ex4C2F]
  · funext k
    fin_cases k
    · change btLvlNext example4Mat 2 1 0 (fun _ => 0) 0 = ex4C2Bt 0
      rw [btLvlNext_of_sub (ne_of_lt h0)]
      · rfl
      · rintro ⟨hpos, _⟩
        rw [congr_fun (projMatrix_row_of_neg h0) 1, hp0] at hpos
        norm_num [example4Mat, Pi.single_apply] at hpos
    · change btLvlNext example4Mat 2 1 0 (fun _ => 0) 1 = ex4C2Bt 1
      rw [btLvlNext_of_zero h1]; rfl
    · change btLvlNext example4Mat 2 1 0 (fun _ => 0) 2 = ex4C2Bt 2
      rw [btLvlNext_of_zero h2]; rfl
    · change btLvlNext example4Mat 2 1 0 (fun _ => 0) 3 = ex4C2Bt 3
      rw [btLvlNext_of_pos (ne_of_gt h3)]
      · rfl
      · constructor
        · rw [congr_fun (projMatrix_row_of_pos h3) 1, hp3]
          norm_num [example4Mat, Pi.single_apply]
        · rw [congr_fun (projMatrix_row_of_pos h3) _, hp3]
          norm_num [example4Mat, Pi.single_apply]

private theorem ex4_step_C21 :
    projMatrix ex4C2Mat 1 3 * ex4C2Mat = ex4C21Mat ∧
    projMatrix ex4C2Mat 1 3 *ᵥ ex4C2Rhs = ex4C21Rhs ∧
    projMatrix ex4C2Mat 1 3 * ex4C2F = ex4C21F ∧
    btLvlNext ex4C2Mat 1 3 1 ex4C2Bt = ex4C21Bt := by
  have hp0 : projParentRow (3 : Fin 4) (0 : Fin 3) = 0 := by rw [projParentRow_eq]; decide
  have hp1 : projParentRow (3 : Fin 4) (1 : Fin 3) = 1 := by rw [projParentRow_eq]; decide
  have hp2 : projParentRow (3 : Fin 4) (2 : Fin 3) = 2 := by rw [projParentRow_eq]; decide
  have h0 : 0 < ex4C2Mat (projParentRow 3 (0 : Fin 3)) 1 := by rw [hp0]; decide
  have h1 : ex4C2Mat (projParentRow 3 (1 : Fin 3)) 1 = 0 := by rw [hp1]; decide
  have h2 : 0 < ex4C2Mat (projParentRow 3 (2 : Fin 3)) 1 := by rw [hp2]; decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext k t
    fin_cases k
    · change (projMatrix ex4C2Mat 1 3 * ex4C2Mat) 0 t = ex4C21Mat 0 t
      rw [projMatrix_mul_apply_of_pos _ h0, hp0]
      fin_cases t <;> norm_num [ex4C2Mat, ex4C21Mat]
    · change (projMatrix ex4C2Mat 1 3 * ex4C2Mat) 1 t = ex4C21Mat 1 t
      rw [congr_fun (projMatrix_mul_row_of_zero _ _ _ _ h1) t, hp1]
      fin_cases t <;> decide
    · change (projMatrix ex4C2Mat 1 3 * ex4C2Mat) 2 t = ex4C21Mat 2 t
      rw [projMatrix_mul_apply_of_pos _ h2, hp2]
      fin_cases t <;> norm_num [ex4C2Mat, ex4C21Mat]
  · ext k
    fin_cases k
    · change (projMatrix ex4C2Mat 1 3 *ᵥ ex4C2Rhs) 0 = ex4C21Rhs 0
      rw [projMatrix_mulVec_apply_of_pos _ h0, hp0]; norm_num [ex4C2Mat, ex4C2Rhs, ex4C21Rhs]
    · change (projMatrix ex4C2Mat 1 3 *ᵥ ex4C2Rhs) 1 = ex4C21Rhs 1
      rw [projMatrix_mulVec_apply_of_zero _ h1, hp1]; decide
    · change (projMatrix ex4C2Mat 1 3 *ᵥ ex4C2Rhs) 2 = ex4C21Rhs 2
      rw [projMatrix_mulVec_apply_of_pos _ h2, hp2]; norm_num [ex4C2Mat, ex4C2Rhs, ex4C21Rhs]
  · ext k t
    fin_cases k
    · change (projMatrix ex4C2Mat 1 3 * ex4C2F) 0 t = ex4C21F 0 t
      rw [projMatrix_mul_apply_of_pos _ h0, hp0]
      fin_cases t <;> norm_num [ex4C2Mat, ex4C2F, ex4C21F]
    · change (projMatrix ex4C2Mat 1 3 * ex4C2F) 1 t = ex4C21F 1 t
      rw [congr_fun (projMatrix_mul_row_of_zero _ _ _ _ h1) t, hp1]
      fin_cases t <;> decide
    · change (projMatrix ex4C2Mat 1 3 * ex4C2F) 2 t = ex4C21F 2 t
      rw [projMatrix_mul_apply_of_pos _ h2, hp2]
      fin_cases t <;> norm_num [ex4C2Mat, ex4C2F, ex4C21F]
  · funext k
    fin_cases k
    · change btLvlNext ex4C2Mat 1 3 1 ex4C2Bt 0 = ex4C21Bt 0
      rw [btLvlNext_of_pos (ne_of_gt h0)]
      · rw [hp0]; decide
      · constructor
        · rw [congr_fun (projMatrix_row_of_pos h0) 3, hp0]
          norm_num [ex4C2Mat, Pi.single_apply]
        · rw [congr_fun (projMatrix_row_of_pos h0) _, hp0]
          norm_num [ex4C2Mat, Pi.single_apply]
    · change btLvlNext ex4C2Mat 1 3 1 ex4C2Bt 1 = ex4C21Bt 1
      rw [btLvlNext_of_zero h1, hp1]; decide
    · change btLvlNext ex4C2Mat 1 3 1 ex4C2Bt 2 = ex4C21Bt 2
      rw [btLvlNext_of_pos (ne_of_gt h2)]
      · rw [hp2]; decide
      · constructor
        · rw [congr_fun (projMatrix_row_of_pos h2) 3, hp2]
          norm_num [ex4C2Mat, Pi.single_apply]
        · rw [congr_fun (projMatrix_row_of_pos h2) _, hp2]
          norm_num [ex4C2Mat, Pi.single_apply]

private theorem ex4_step_C211 :
    projMatrix ex4C21Mat 0 0 * ex4C21Mat = ex4C211Mat ∧
    projMatrix ex4C21Mat 0 0 *ᵥ ex4C21Rhs = ex4C211Rhs ∧
    projMatrix ex4C21Mat 0 0 * ex4C21F = ex4C211F ∧
    btLvlNext ex4C21Mat 0 0 2 ex4C21Bt = ex4C211Bt := by
  have hp0 : projParentRow (0 : Fin 3) (0 : Fin 2) = 1 := by rw [projParentRow_eq]; decide
  have hp1 : projParentRow (0 : Fin 3) (1 : Fin 2) = 2 := by rw [projParentRow_eq]; decide
  have h0 : 0 < ex4C21Mat (projParentRow 0 (0 : Fin 2)) 0 := by
    rw [hp0]; norm_num [ex4C21Mat]
  have h1 : ex4C21Mat (projParentRow 0 (1 : Fin 2)) 0 < 0 := by
    rw [hp1]; norm_num [ex4C21Mat]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext k t
    fin_cases k
    · change (projMatrix ex4C21Mat 0 0 * ex4C21Mat) 0 t = ex4C211Mat 0 t
      rw [projMatrix_mul_apply_of_pos _ h0, hp0]
      fin_cases t <;> norm_num [ex4C21Mat, ex4C211Mat]
    · change (projMatrix ex4C21Mat 0 0 * ex4C21Mat) 1 t = ex4C211Mat 1 t
      rw [projMatrix_mul_apply_of_neg _ h1, hp1]
      fin_cases t <;> norm_num [ex4C21Mat, ex4C211Mat]
  · ext k
    fin_cases k
    · change (projMatrix ex4C21Mat 0 0 *ᵥ ex4C21Rhs) 0 = ex4C211Rhs 0
      rw [projMatrix_mulVec_apply_of_pos _ h0, hp0]; norm_num [ex4C21Mat, ex4C21Rhs, ex4C211Rhs]
    · change (projMatrix ex4C21Mat 0 0 *ᵥ ex4C21Rhs) 1 = ex4C211Rhs 1
      rw [projMatrix_mulVec_apply_of_neg _ h1, hp1]; norm_num [ex4C21Mat, ex4C21Rhs, ex4C211Rhs]
  · ext k t
    fin_cases k
    · change (projMatrix ex4C21Mat 0 0 * ex4C21F) 0 t = ex4C211F 0 t
      rw [projMatrix_mul_apply_of_pos _ h0, hp0]
      fin_cases t <;> norm_num [ex4C21Mat, ex4C21F, ex4C211F]
    · change (projMatrix ex4C21Mat 0 0 * ex4C21F) 1 t = ex4C211F 1 t
      rw [projMatrix_mul_apply_of_neg _ h1, hp1]
      fin_cases t <;> norm_num [ex4C21Mat, ex4C21F, ex4C211F]
  · funext k
    fin_cases k
    · change btLvlNext ex4C21Mat 0 0 2 ex4C21Bt 0 = ex4C211Bt 0
      rw [btLvlNext_of_pos (ne_of_gt h0)]
      · rw [hp0]; decide
      · constructor
        · rw [congr_fun (projMatrix_row_of_pos h0) 0, hp0]
          norm_num [ex4C21Mat, Pi.single_apply]
        · rw [congr_fun (projMatrix_row_of_pos h0) _, hp0]
          norm_num [ex4C21Mat, Pi.single_apply]
    · change btLvlNext ex4C21Mat 0 0 2 ex4C21Bt 1 = ex4C211Bt 1
      rw [btLvlNext_of_sub (ne_of_lt h1)]
      · decide
      · rintro ⟨hpos, _⟩
        rw [congr_fun (projMatrix_row_of_neg h1) 0, hp1] at hpos
        norm_num [ex4C21Mat, Pi.single_apply] at hpos

private theorem ex4_trace_C11 (N : Finset (Fin 5)) (bmap : Fin 3 → Fin 5) :
    fmplex1cRecTrace false (staticMaxLowerStrategy 5 3) 3 ex4C11Mat ex4C11Rhs ex4C11F
      N ∅ bmap 2 ex4C11Bt ({0} : Finset (Fin 3)) =
      (.partialUnsat 0 ({0, 1, 3} : Finset (Fin 5)), false) := by
  rw [fmplex1cRecTrace_eq]
  have htriv : ¬ IsTrivialSat ex4C11Mat ex4C11Rhs := by
    intro h
    have h00 := (isTrivialSat_iff.mp h).1 0 0
    norm_num [ex4C11Mat] at h00
  have hgc : findGlobalConflict ex4C11Mat ex4C11Rhs ex4C11F = none := by
    refine findGlobalConflict_eq_none_of fun i hg => ?_
    obtain ⟨hconf, hFpos⟩ := isGlobalConflict_iff.mp hg
    obtain ⟨hAi0, _⟩ := isConflict_iff.mp hconf
    fin_cases i
    · have := hAi0 0; norm_num [ex4C11Mat] at this
    · have := hFpos 0; norm_num [ex4C11F] at this
    · have := hAi0 0; norm_num [ex4C11Mat] at this
  have hloc1 : IsLocalConflict ex4C11Mat ex4C11Rhs ex4C11F 1 := by
    rw [isLocalConflict_iff, isConflict_iff]
    refine ⟨⟨fun j => by fin_cases j <;> decide, by decide⟩, fun h => ?_⟩
    have := h 0; norm_num [ex4C11F] at this
  have hlc : findLocalConflict ex4C11Mat ex4C11Rhs ex4C11F ex4C11Bt = some 1 := by
    refine findLocalConflict_eq_some_of_unique_min hloc1 fun r hne hrl => ?_
    obtain ⟨hAi0, _⟩ := isConflict_iff.mp (isLocalConflict_iff.mp hrl).1
    fin_cases r
    · exfalso; have := hAi0 0; norm_num [ex4C11Mat] at this
    · exact (hne rfl).elim
    · exfalso; have := hAi0 0; norm_num [ex4C11Mat] at this
  have hsupp : rowSupport (ex4C11F 1) = ({0, 1, 3} : Finset (Fin 5)) := by
    ext t
    rw [mem_rowSupport]
    fin_cases t <;> decide
  simp only [htriv, ↓reduceIte, hgc, hlc, hsupp]
  rfl

private theorem ex4_trace_C1 (N : Finset (Fin 5)) (bmap : Fin 4 → Fin 5) :
    fmplex1cRecTrace false (staticMaxLowerStrategy 5 3) 4 ex4C1Mat ex4C1Rhs ex4C1F
      N ∅ bmap 1 ex4C1Bt ({0, 1} : Finset (Fin 3)) =
      (.partialUnsat 0 ({0, 1, 3} : Finset (Fin 5)), false) := by
  have htriv : ¬ IsTrivialSat ex4C1Mat ex4C1Rhs := by
    intro h
    have h00 := (isTrivialSat_iff.mp h).1 0 0
    norm_num [ex4C1Mat] at h00
  have hgc : findGlobalConflict ex4C1Mat ex4C1Rhs ex4C1F = none := by
    refine findGlobalConflict_eq_none_of fun i hg => ?_
    obtain ⟨hAi0, _⟩ := isConflict_iff.mp (isGlobalConflict_iff.mp hg).1
    fin_cases i
    · have := hAi0 0; norm_num [ex4C1Mat] at this
    · have := hAi0 0; norm_num [ex4C1Mat] at this
    · have := hAi0 0; norm_num [ex4C1Mat] at this
    · have := hAi0 1; norm_num [ex4C1Mat] at this
  have hlc : findLocalConflict ex4C1Mat ex4C1Rhs ex4C1F ex4C1Bt = none := by
    refine findLocalConflict_eq_none_of fun i hl => ?_
    obtain ⟨hAi0, _⟩ := isConflict_iff.mp (isLocalConflict_iff.mp hl).1
    fin_cases i
    · have := hAi0 0; norm_num [ex4C1Mat] at this
    · have := hAi0 0; norm_num [ex4C1Mat] at this
    · have := hAi0 0; norm_num [ex4C1Mat] at this
    · have := hAi0 1; norm_num [ex4C1Mat] at this
  have hrem : ({0, 1} : Finset (Fin 3)).Nonempty := ⟨1, by simp⟩
  have hmax : ({0, 1} : Finset (Fin 3)).max' hrem = 1 :=
    (Finset.max'_eq_iff _ hrem _).mpr ⟨by simp, fun x hx => by fin_cases x <;> simp_all⟩
  have hL : lowerBounds ex4C1Mat 1 = {0, 3} := by
    ext i; rw [mem_lowerBounds]; fin_cases i <;> decide
  have hU : upperBounds ex4C1Mat 1 = {2} := by
    ext i; rw [mem_upperBounds]; fin_cases i <;> decide
  have hLU : (lowerBounds ex4C1Mat 1).Nonempty ∧ (upperBounds ex4C1Mat 1).Nonempty := by
    rw [hL, hU]; exact ⟨⟨0, by simp⟩, ⟨2, by simp⟩⟩
  have hord : ((lowerBounds ex4C1Mat 1) \ ∅).sort (· ≤ ·) = [0, 3] := by
    rw [Finset.sdiff_empty, hL]
    exact finset_sort_pair (by decide : (0 : Fin 4) < 3)
  obtain ⟨hvar, hside, horder⟩ := staticMaxLowerStrategy_bounded (m₀ := 5) (b := ex4C1Rhs)
    (F := ex4C1F) (N := N) (I := ∅) (lvl := 1) (bt := ex4C1Bt) (I_cur := ∅) hrem hmax hLU
  rw [hord] at horder
  rw [fmplex1cRecTrace_of_bounded htriv hgc hlc hrem hvar hside horder]
  have herase : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
  rw [herase, fmplex1cLoop_cons, fmplex1cLoopHasGC_cons]
  obtain ⟨hM, hR, hF, hB⟩ := ex4_step_C11
  simp only [hM, hR, hF, hB]
  rw [ex4_trace_C11]
  simp

private theorem ex4_trace_C211 (N : Finset (Fin 5)) (bmap : Fin 2 → Fin 5) :
    fmplex1cRecTrace false (staticMaxLowerStrategy 5 3) 2 ex4C211Mat ex4C211Rhs ex4C211F
      N ∅ bmap 3 ex4C211Bt (∅ : Finset (Fin 3)) =
      (.partialUnsat 0 ({0, 1, 2, 4} : Finset (Fin 5)), false) := by
  rw [fmplex1cRecTrace_eq]
  have htriv : ¬ IsTrivialSat ex4C211Mat ex4C211Rhs := by
    intro h
    have hb0 := (isTrivialSat_iff.mp h).2 0
    norm_num [ex4C211Rhs] at hb0
  have hgc : findGlobalConflict ex4C211Mat ex4C211Rhs ex4C211F = none := by
    refine findGlobalConflict_eq_none_of fun i hg => ?_
    have hFpos := (isGlobalConflict_iff.mp hg).2
    fin_cases i
    · have := hFpos 1; norm_num [ex4C211F] at this
    · have := hFpos 0; norm_num [ex4C211F] at this
  have hloc0 : IsLocalConflict ex4C211Mat ex4C211Rhs ex4C211F 0 := by
    rw [isLocalConflict_iff, isConflict_iff]
    refine ⟨⟨fun _ => rfl, by decide⟩, fun h => ?_⟩
    have := h 1; norm_num [ex4C211F] at this
  have hlc : findLocalConflict ex4C211Mat ex4C211Rhs ex4C211F ex4C211Bt = some 0 := by
    refine findLocalConflict_eq_some_of_unique_min hloc0 fun r hne _ => ?_
    fin_cases r
    · exact (hne rfl).elim
    · decide
  have hsupp : rowSupport (ex4C211F 0) = ({0, 1, 2, 4} : Finset (Fin 5)) := by
    ext t
    rw [mem_rowSupport]
    fin_cases t <;> decide
  simp only [htriv, ↓reduceIte, hgc, hlc, hsupp]
  rfl

private theorem ex4_trace_C21 (N : Finset (Fin 5)) (bmap : Fin 3 → Fin 5) :
    fmplex1cRecTrace false (staticMaxLowerStrategy 5 3) 3 ex4C21Mat ex4C21Rhs ex4C21F
      N ∅ bmap 2 ex4C21Bt ({0} : Finset (Fin 3)) =
      (.partialUnsat 0 ({0, 1, 2, 4} : Finset (Fin 5)), false) := by
  have htriv : ¬ IsTrivialSat ex4C21Mat ex4C21Rhs := by
    intro h
    have h10 := (isTrivialSat_iff.mp h).1 1 0
    norm_num [ex4C21Mat] at h10
  have hgc : findGlobalConflict ex4C21Mat ex4C21Rhs ex4C21F = none := by
    refine findGlobalConflict_eq_none_of fun i hg => ?_
    obtain ⟨hAi0, _⟩ := isConflict_iff.mp (isGlobalConflict_iff.mp hg).1
    fin_cases i
    · have := hAi0 0; norm_num [ex4C21Mat] at this
    · have := hAi0 0; norm_num [ex4C21Mat] at this
    · have := hAi0 0; norm_num [ex4C21Mat] at this
  have hlc : findLocalConflict ex4C21Mat ex4C21Rhs ex4C21F ex4C21Bt = none := by
    refine findLocalConflict_eq_none_of fun i hl => ?_
    obtain ⟨hAi0, _⟩ := isConflict_iff.mp (isLocalConflict_iff.mp hl).1
    fin_cases i
    · have := hAi0 0; norm_num [ex4C21Mat] at this
    · have := hAi0 0; norm_num [ex4C21Mat] at this
    · have := hAi0 0; norm_num [ex4C21Mat] at this
  have hrem : ({0} : Finset (Fin 3)).Nonempty := ⟨0, by simp⟩
  have hmax : ({0} : Finset (Fin 3)).max' hrem = 0 :=
    (Finset.max'_eq_iff _ hrem _).mpr ⟨by simp, fun x hx => by fin_cases x <;> simp_all⟩
  have hL : lowerBounds ex4C21Mat 0 = {0, 2} := by
    ext i; rw [mem_lowerBounds]; fin_cases i <;> simp [ex4C21Mat] <;> norm_num
  have hU : upperBounds ex4C21Mat 0 = {1} := by
    ext i; rw [mem_upperBounds]; fin_cases i <;> simp [ex4C21Mat]
  have hLU : (lowerBounds ex4C21Mat 0).Nonempty ∧ (upperBounds ex4C21Mat 0).Nonempty := by
    rw [hL, hU]; exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
  have hord : ((lowerBounds ex4C21Mat 0) \ ∅).sort (· ≤ ·) = [0, 2] := by
    rw [Finset.sdiff_empty, hL]
    exact finset_sort_pair (by decide : (0 : Fin 3) < 2)
  obtain ⟨hvar, hside, horder⟩ := staticMaxLowerStrategy_bounded (m₀ := 5) (b := ex4C21Rhs)
    (F := ex4C21F) (N := N) (I := ∅) (lvl := 2) (bt := ex4C21Bt) (I_cur := ∅) hrem hmax hLU
  rw [hord] at horder
  rw [fmplex1cRecTrace_of_bounded htriv hgc hlc hrem hvar hside horder]
  have herase : ({0} : Finset (Fin 3)).erase 0 = ∅ := by decide
  rw [herase, fmplex1cLoop_cons, fmplex1cLoopHasGC_cons]
  obtain ⟨hM, hR, hF, hB⟩ := ex4_step_C211
  simp only [hM, hR, hF, hB]
  rw [ex4_trace_C211]
  simp

private theorem ex4_trace_C2 (N : Finset (Fin 5)) (bmap : Fin 4 → Fin 5) :
    fmplex1cRecTrace false (staticMaxLowerStrategy 5 3) 4 ex4C2Mat ex4C2Rhs ex4C2F
      N ∅ bmap 1 ex4C2Bt ({0, 1} : Finset (Fin 3)) =
      (.partialUnsat 0 ({0, 1, 2, 4} : Finset (Fin 5)), false) := by
  have htriv : ¬ IsTrivialSat ex4C2Mat ex4C2Rhs := by
    intro h
    have h00 := (isTrivialSat_iff.mp h).1 0 0
    norm_num [ex4C2Mat] at h00
  have hgc : findGlobalConflict ex4C2Mat ex4C2Rhs ex4C2F = none := by
    refine findGlobalConflict_eq_none_of fun i hg => ?_
    obtain ⟨hAi0, _⟩ := isConflict_iff.mp (isGlobalConflict_iff.mp hg).1
    fin_cases i
    · have := hAi0 0; norm_num [ex4C2Mat] at this
    · have := hAi0 0; norm_num [ex4C2Mat] at this
    · have := hAi0 0; norm_num [ex4C2Mat] at this
    · have := hAi0 0; norm_num [ex4C2Mat] at this
  have hlc : findLocalConflict ex4C2Mat ex4C2Rhs ex4C2F ex4C2Bt = none := by
    refine findLocalConflict_eq_none_of fun i hl => ?_
    obtain ⟨hAi0, _⟩ := isConflict_iff.mp (isLocalConflict_iff.mp hl).1
    fin_cases i
    · have := hAi0 0; norm_num [ex4C2Mat] at this
    · have := hAi0 0; norm_num [ex4C2Mat] at this
    · have := hAi0 0; norm_num [ex4C2Mat] at this
    · have := hAi0 0; norm_num [ex4C2Mat] at this
  have hrem : ({0, 1} : Finset (Fin 3)).Nonempty := ⟨1, by simp⟩
  have hmax : ({0, 1} : Finset (Fin 3)).max' hrem = 1 :=
    (Finset.max'_eq_iff _ hrem _).mpr ⟨by simp, fun x hx => by fin_cases x <;> simp_all⟩
  have hL : lowerBounds ex4C2Mat 1 = {3} := by
    ext i; rw [mem_lowerBounds]; fin_cases i <;> decide
  have hU : upperBounds ex4C2Mat 1 = {0, 2} := by
    ext i; rw [mem_upperBounds]; fin_cases i <;> decide
  have hLU : (lowerBounds ex4C2Mat 1).Nonempty ∧ (upperBounds ex4C2Mat 1).Nonempty := by
    rw [hL, hU]; exact ⟨⟨3, by simp⟩, ⟨0, by simp⟩⟩
  have hord : ((lowerBounds ex4C2Mat 1) \ ∅).sort (· ≤ ·) = [3] := by
    rw [Finset.sdiff_empty, hL]
    exact finset_sort_singleton (3 : Fin 4)
  obtain ⟨hvar, hside, horder⟩ := staticMaxLowerStrategy_bounded (m₀ := 5) (b := ex4C2Rhs)
    (F := ex4C2F) (N := N) (I := ∅) (lvl := 1) (bt := ex4C2Bt) (I_cur := ∅) hrem hmax hLU
  rw [hord] at horder
  rw [fmplex1cRecTrace_of_bounded htriv hgc hlc hrem hvar hside horder]
  have herase : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
  rw [herase, fmplex1cLoop_cons, fmplex1cLoopHasGC_cons]
  obtain ⟨hM, hR, hF, hB⟩ := ex4_step_C21
  simp only [hM, hR, hF, hB]
  rw [ex4_trace_C21]
  simp

private theorem ex4_trace_root :
    fmplex1cRecTrace false (staticMaxLowerStrategy 5 3) 5 example4Mat example4Rhs
      1 ∅ ∅ id 0 (fun _ => 0) Finset.univ = (.unsat Finset.univ, false) := by
  have htriv : ¬ IsTrivialSat example4Mat example4Rhs := by
    intro h
    have h02 := (isTrivialSat_iff.mp h).1 0 2
    norm_num [example4Mat] at h02
  have hgc :
      findGlobalConflict example4Mat example4Rhs (1 : Matrix (Fin 5) (Fin 5) ℚ) = none := by
    refine findGlobalConflict_eq_none_of fun i hg => ?_
    obtain ⟨hAi0, _⟩ := isConflict_iff.mp (isGlobalConflict_iff.mp hg).1
    fin_cases i
    · have := hAi0 2; norm_num [example4Mat] at this
    · have := hAi0 0; norm_num [example4Mat] at this
    · have := hAi0 0; norm_num [example4Mat] at this
    · have := hAi0 0; norm_num [example4Mat] at this
    · have := hAi0 1; norm_num [example4Mat] at this
  have hlc :
      findLocalConflict example4Mat example4Rhs (1 : Matrix (Fin 5) (Fin 5) ℚ) (fun _ => 0) =
        none := by
    refine findLocalConflict_eq_none_of fun i hl => ?_
    obtain ⟨hAi0, _⟩ := isConflict_iff.mp (isLocalConflict_iff.mp hl).1
    fin_cases i
    · have := hAi0 2; norm_num [example4Mat] at this
    · have := hAi0 0; norm_num [example4Mat] at this
    · have := hAi0 0; norm_num [example4Mat] at this
    · have := hAi0 0; norm_num [example4Mat] at this
    · have := hAi0 1; norm_num [example4Mat] at this
  have hrem : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨2, Finset.mem_univ _⟩
  have hmax : (Finset.univ : Finset (Fin 3)).max' hrem = 2 :=
    (Finset.max'_eq_iff _ hrem _).mpr ⟨Finset.mem_univ _, fun x _ => by fin_cases x <;> decide⟩
  have hL : lowerBounds example4Mat 2 = {0, 1} := by
    ext i; rw [mem_lowerBounds]; fin_cases i <;> decide
  have hU : upperBounds example4Mat 2 = {4} := by
    ext i; rw [mem_upperBounds]; fin_cases i <;> decide
  have hLU : (lowerBounds example4Mat 2).Nonempty ∧ (upperBounds example4Mat 2).Nonempty := by
    rw [hL, hU]; exact ⟨⟨0, by simp⟩, ⟨4, by simp⟩⟩
  have hord : ((lowerBounds example4Mat 2) \ ∅).sort (· ≤ ·) = [0, 1] := by
    rw [Finset.sdiff_empty, hL]
    exact finset_sort_pair (by decide : (0 : Fin 5) < 1)
  obtain ⟨hvar, hside, horder⟩ := staticMaxLowerStrategy_bounded (m₀ := 5) (b := example4Rhs)
    (F := (1 : Matrix (Fin 5) (Fin 5) ℚ)) (N := ∅) (I := ∅) (lvl := 0) (bt := fun _ => 0)
    (I_cur := ∅) hrem hmax hLU
  rw [hord] at horder
  rw [fmplex1cRecTrace_of_bounded htriv hgc hlc hrem hvar hside horder]
  have herase : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  rw [herase, fmplex1cLoop_cons, fmplex1cLoopHasGC_cons]
  obtain ⟨hM1, hR1, hF1, hB1⟩ := ex4_step_C1
  simp only [hM1, hR1, hF1, hB1]
  rw [ex4_trace_C1]
  dsimp only
  simp only [Nat.not_lt_zero, ↓reduceIte, Bool.false_eq_true, Bool.or_self]
  rw [fmplex1cLoop_cons, fmplex1cLoopHasGC_cons]
  obtain ⟨hM2, hR2, hF2, hB2⟩ := ex4_step_C2
  simp only [hM2, hR2, hF2, hB2]
  rw [ex4_trace_C2]
  dsimp only
  simp only [Nat.not_lt_zero, ↓reduceIte, Bool.false_eq_true, Bool.or_self]
  rw [fmplex1cLoop_nil, fmplex1cLoopHasGC_nil]
  simp only [↓reduceIte, Finset.empty_union]
  have huniv : ({0, 1, 3} : Finset (Fin 5)) ∪ {0, 1, 2, 4} = Finset.univ := by decide
  rw [huniv]

/-- **Example 4** (`main.tex:815-848`):
On the 5×3 system `example4Mat x ≤ example4Rhs`, Algorithm 1c without Line 673
(`useIgnore = false`) and the paper's static order `x₃, x₂, x₁` with lower-bound branching
(`staticMaxLowerStrategy`):
1. certifies that `example4Mat x ≤ example4Rhs` is unsatisfiable;
2. terminates with `.unsat Finset.univ` (combining both local-conflict branches); and
3. encounters **zero** global conflicts throughout its entire execution
   (`fmplex1cFoundGlobalConflict = false`), demonstrating that Theorem 6 does not carry over to
   Algorithm 1c (`main.tex:811`). -/
theorem example4_unsat_without_global_conflict :
    ¬ IsSatisfiable example4Mat example4Rhs ∧
    fmplex1c false (staticMaxLowerStrategy 5 3) example4Mat example4Rhs = .unsat Finset.univ ∧
    fmplex1cFoundGlobalConflict false (staticMaxLowerStrategy 5 3) example4Mat example4Rhs =
      false := by
  have hres :
      fmplex1c false (staticMaxLowerStrategy 5 3) example4Mat example4Rhs =
        .unsat Finset.univ := by
    rw [fmplex1c_eq, ← fmplex1cRecTrace_fst false (staticMaxLowerStrategy 5 3) Finset.univ.card rfl,
      ex4_trace_root]
  have hgc :
      fmplex1cFoundGlobalConflict false (staticMaxLowerStrategy 5 3) example4Mat example4Rhs =
        false := by
    rw [fmplex1cFoundGlobalConflict_eq, ex4_trace_root]
  have hunsat : ¬ IsSatisfiable example4Mat example4Rhs :=
    (fmplex1c_unsat_iff false (staticMaxLowerStrategy 5 3) example4Mat example4Rhs).mpr
      ⟨Finset.univ, hres⟩
  exact ⟨hunsat, hres, hgc⟩

/-! ### Joint Non-Vacuity Witnesses on Non-Degenerate Multi-Variable Systems -/

/-- Non-degenerate 2-variable, 4-constraint satisfiable system (`-x₁ ≤ 0, x₁ - x₂ ≤ 0, x₂ ≤ 2,
-x₁ - x₂ ≤ -1`, satisfied by `x = (1, 1)`), bounded on both sides in every coordinate. -/
def satWitnessMat : Matrix (Fin 4) (Fin 2) ℚ :=
  Matrix.of fun i j => match i.1, j.1 with
    | 0, 0 => -1
    | 1, 0 => 1
    | 1, 1 => -1
    | 2, 1 => 1
    | 3, 0 => -1
    | 3, 1 => -1
    | _, _ => 0

/-- Right-hand side `[0, 0, 2, -1]` for `satWitnessMat`. -/
def satWitnessRhs : Fin 4 → ℚ := fun i =>
  match i.1 with
  | 2 => 2
  | 3 => -1
  | _ => 0

/-- Joint non-vacuity witness on an unsatisfiable 3-variable, 5-constraint system (`example4Mat`):
Algorithms 1a, 1b, and 1c all terminate with `.unsat`, where Algorithms 1a and 1b return genuine
minimal unsatisfiable subsets (`IsMinimalUnsat`). -/
theorem nonvacuity_unsat_algorithms :
    ¬ IsSatisfiable example4Mat example4Rhs ∧
    (∃ K₁ : Finset (Fin 5),
      fmplex1a (defaultBranchStrategy 5 3) example4Mat example4Rhs = .unsat K₁ ∧
      IsMinimalUnsat example4Mat example4Rhs K₁) ∧
    (∃ K₂ : Finset (Fin 5),
      fmplex1b (defaultBranchStrategy 5 3) example4Mat example4Rhs = .unsat K₂ ∧
      IsMinimalUnsat example4Mat example4Rhs K₂) ∧
    (∃ K₃ : Finset (Fin 5),
      fmplex1c true (staticMaxLowerStrategy 5 3) example4Mat example4Rhs = .unsat K₃) := by
  have hunsat : ¬ IsSatisfiable example4Mat example4Rhs :=
    example4_unsat_without_global_conflict.1
  obtain ⟨K₁, hK₁⟩ := (fmplex1a_global_conflict_iff_unsat
    (defaultBranchStrategy 5 3) example4Mat example4Rhs).mp hunsat
  obtain ⟨K₂, hK₂⟩ := (fmplex1b_global_conflict_iff_unsat
    (defaultBranchStrategy 5 3) example4Mat example4Rhs).mp hunsat
  obtain ⟨K₃, hK₃⟩ :=
    (fmplex1c_unsat_iff true (staticMaxLowerStrategy 5 3) example4Mat example4Rhs).mp hunsat
  exact ⟨hunsat, ⟨K₁, hK₁, (fmplex1a_unsat_sound _ hK₁).1⟩,
    ⟨K₂, hK₂, (fmplex1b_unsat_sound _ hK₂).1⟩, ⟨K₃, hK₃⟩⟩

/-- Joint non-vacuity witness on a satisfiable 2-variable, 4-constraint system (`satWitnessMat`):
Algorithms 1a, 1b, and 1c all return concrete rational solutions satisfying
`satWitnessMat x ≤ satWitnessRhs`. -/
theorem nonvacuity_sat_algorithms :
    IsSatisfiable satWitnessMat satWitnessRhs ∧
    (∃ α₁ : Fin 2 → ℚ,
      fmplex1a (defaultBranchStrategy 4 2) satWitnessMat satWitnessRhs = .sat α₁ ∧
      SatisfiesRat satWitnessMat satWitnessRhs α₁) ∧
    (∃ α₂ : Fin 2 → ℚ,
      fmplex1b (defaultBranchStrategy 4 2) satWitnessMat satWitnessRhs = .sat α₂ ∧
      SatisfiesRat satWitnessMat satWitnessRhs α₂) ∧
    (∃ α₃ : Fin 2 → ℚ,
      fmplex1c true (staticMaxLowerStrategy 4 2) satWitnessMat satWitnessRhs = .sat α₃ ∧
      SatisfiesRat satWitnessMat satWitnessRhs α₃) := by
  have hsat : IsSatisfiable satWitnessMat satWitnessRhs := by
    rw [isSatisfiable_iff]
    refine ⟨fun _ => (1 : ℝ), satisfiesReal_iff.mpr fun i => ?_⟩
    rw [evalMat_apply, evalRhs_apply]
    fin_cases i <;> norm_num [satWitnessMat, satWitnessRhs]
  obtain ⟨α₁, hα₁⟩ :=
    (fmplex1a_sat_iff (defaultBranchStrategy 4 2) satWitnessMat satWitnessRhs).mp hsat
  obtain ⟨α₂, hα₂⟩ :=
    (fmplex1b_sat_iff (defaultBranchStrategy 4 2) satWitnessMat satWitnessRhs).mp hsat
  obtain ⟨α₃, hα₃⟩ :=
    (fmplex1c_sat_iff true (staticMaxLowerStrategy 4 2) satWitnessMat satWitnessRhs).mp hsat
  exact ⟨hsat, ⟨α₁, hα₁, fmplex1a_sat_sound _ hα₁⟩, ⟨α₂, hα₂, fmplex1b_sat_sound _ hα₂⟩,
    ⟨α₃, hα₃, fmplex1c_sat_sound _ _ hα₃⟩⟩

end Papers.arxiv_2310_00995
