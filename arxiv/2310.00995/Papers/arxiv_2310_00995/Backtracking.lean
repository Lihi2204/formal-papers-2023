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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Backtracking of Local Conflicts (Algorithm 1c and Theorem 11)

Formalizes Section 4.3 (*Backtracking of Local Conflicts*) and **Algorithm 1c**
(`algo:backtracking`, `main.tex:622-680,780-812`) of
*FMplex: A Novel Method for Solving Linear Real Arithmetic Problems* (`arXiv:2310.00995`).

## Formalization note on the backtracking-level update (`main.tex:795-798`)

The literal recurrence in `main.tex:795-798` sets `bt_lvl'(i'') := lvl` in the `otherwise`
(subtraction) branch and does not separate retained zero-coefficient rows (`A_{i', j} = 0`).
At the root (`lvl = 0`), subtracting two lower bounds produces a child at depth `1` whose
literal `bt_lvl'` equals `0 = lvl`, refuting **Theorem 11** (`main.tex:802-805`) on satisfiable
root systems (witnessed publicly by `backtracking_literal_btLvl_counterexample`) and
contradicting the paper's own Example 4 (`main.tex:842`), which assigns backtrack level `1`
(`lvl + 1`) at the root (`lvl = 0`) and preserves `0` on retained rows (`main.tex:840`).

Under the sharp repair `btLvlNext` (preserving `bt r` on retained rows `A r j = 0`, taking
`max (bt i) (bt r)` on positive additions, and assigning child depth `lvl + 1` on subtractions),
**Theorem 11** (`backtracking_local_conflict_unsat`) and full soundness and completeness of
**Algorithm 1c** (`fmplex1c_sat_iff`, `fmplex1c_unsat_iff`) hold unconditionally under standard
Lean axioms. Example 4 (`main.tex:815-848`) and joint non-vacuity witnesses are verified in
`Examples.lean`.

## Main definitions

- `btLvlLiteral`, `btLvlNext`, `btLvlUnbounded`: literal vs. repaired backtracking-level updates.
- `FMplexResultC`, `BranchStrategyC`, `findLocalConflict`, `fmplex1cRec`, `fmplex1c`:
  **Algorithm 1c** (`main.tex:622-680`, parameterized by `useIgnore : Bool` to cover both full
  Algorithm 1c and the variant omitting Line 673 referenced at `main.tex:811`).
- `CallState1c`, `Step1cUnbounded`, `Step1cBounded`, `Subtree1c`, `InTree1c`: recursion tree of
  Algorithm 1c.

## Main results

- `backtracking_literal_btLvl_counterexample`: public disproof of Theorem 11 under the literal
  `main.tex:795-798` formula (`lvl` in the `otherwise` branch).
- `backtracking_local_conflict_unsat`: **Theorem 11** (`main.tex:802-809`, repaired `btLvlNext`).
- `fmplex1c_sat_sound`, `fmplex1c_sat_iff`, `fmplex1c_unsat_iff`: soundness and completeness of
  **Algorithm 1c** (`main.tex:811`).
-/

public section

namespace Papers.arxiv_2310_00995

open Matrix

/-! ### Backtracking-Level Update Formulas & Case-1 Counterexample -/

/-- Literal backtracking-level update formula from `main.tex:795-798`, assigning `lvl` (the parent
level) in the `otherwise` branch. -/
def btLvlLiteral {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n) (i : Fin m)
    (lvl : ℕ) (bt : Fin m → ℕ) (k : Fin (m - 1)) : ℕ :=
  let r := projParentRow i k
  if 0 < projMatrix A j i k i ∧ 0 < projMatrix A j i k r then
    max (bt i) (bt r)
  else
    lvl

/-- Repaired backtracking-level update formula matching `main.tex:789,840-844`:
preserves `bt r` on retained rows (`A r j = 0`), takes `max (bt i) (bt r)` on positive additions
(`P_{k,i} > 0 ∧ P_{k,r} > 0`), and assigns child depth `lvl + 1` on subtractions (`P_{k,i} < 0`). -/
def btLvlNext {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n) (i : Fin m)
    (lvl : ℕ) (bt : Fin m → ℕ) (k : Fin (m - 1)) : ℕ :=
  let r := projParentRow i k
  if A r j = 0 then
    bt r
  else if 0 < projMatrix A j i k i ∧ 0 < projMatrix A j i k r then
    max (bt i) (bt r)
  else
    lvl + 1

/-- Backtracking-level update for an unbounded elimination step (`P_{j,⊥}` retains rows
unchanged). -/
def btLvlUnbounded {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n)
    (bt : Fin m → ℕ) (k : Fin (noBounds A j).card) : ℕ :=
  bt (unboundedParentRow A j k)

/-- Unfolding lemma for `btLvlUnbounded`. -/
@[simp]
theorem btLvlUnbounded_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n)
    (bt : Fin m → ℕ) (k : Fin (noBounds A j).card) :
    btLvlUnbounded A j bt k = bt (unboundedParentRow A j k) := by rfl

/-- Evaluation formula for `btLvlNext` on a zero-coefficient parent row. -/
theorem btLvlNext_of_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {j : Fin n} {i : Fin m}
    {lvl : ℕ} {bt : Fin m → ℕ} {k : Fin (m - 1)} (h0 : A (projParentRow i k) j = 0) :
    btLvlNext A j i lvl bt k = bt (projParentRow i k) := by
  unfold btLvlNext
  dsimp only
  exact ite_eq_left h0

/-- Evaluation formula for `btLvlNext` on an addition row (opposite nonzero signs). -/
theorem btLvlNext_of_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {j : Fin n} {i : Fin m}
    {lvl : ℕ} {bt : Fin m → ℕ} {k : Fin (m - 1)} (h0 : A (projParentRow i k) j ≠ 0)
    (hpos : 0 < projMatrix A j i k i ∧ 0 < projMatrix A j i k (projParentRow i k)) :
    btLvlNext A j i lvl bt k = max (bt i) (bt (projParentRow i k)) := by
  unfold btLvlNext
  dsimp only
  rw [ite_eq_right h0, ite_eq_left hpos]

/-- Evaluation formula for `btLvlNext` on a subtraction row (negative pivot multiplier). -/
theorem btLvlNext_of_sub {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {j : Fin n} {i : Fin m}
    {lvl : ℕ} {bt : Fin m → ℕ} {k : Fin (m - 1)} (h0 : A (projParentRow i k) j ≠ 0)
    (hneg : ¬ (0 < projMatrix A j i k i ∧ 0 < projMatrix A j i k (projParentRow i k))) :
    btLvlNext A j i lvl bt k = lvl + 1 := by
  unfold btLvlNext
  dsimp only
  rw [ite_eq_right h0, ite_eq_right hneg]

/-- `btLvlNext` preserves the upper bound `≤ lvl + 1` whenever `∀ r, bt r ≤ lvl`. -/
theorem btLvlNext_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n) (i : Fin m)
    {lvl : ℕ} {bt : Fin m → ℕ} (hbt : ∀ r, bt r ≤ lvl) (k : Fin (m - 1)) :
    btLvlNext A j i lvl bt k ≤ lvl + 1 := by
  unfold btLvlNext
  dsimp only
  split_ifs
  · exact Nat.le_succ_of_le (hbt _)
  · exact Nat.le_succ_of_le (max_le (hbt i) (hbt _))
  · exact le_refl _

/-- Key positivity characterization of `btLvlNext`: whenever `btLvlNext A j i lvl bt k ≤ d` for
some `d ≤ lvl`, row `k` of `projMatrix A j i` is entrywise nonnegative and only combines parent
rows `t` satisfying `bt t ≤ d`. -/
theorem projMatrix_nonneg_of_btLvlNext_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {j : Fin n}
    {i : Fin m} {lvl d : ℕ} {bt : Fin m → ℕ} {k : Fin (m - 1)}
    (hd : d ≤ lvl) (hle : btLvlNext A j i lvl bt k ≤ d) :
    (∀ t : Fin m, 0 ≤ projMatrix A j i k t) ∧
    (∀ t : Fin m, projMatrix A j i k t ≠ 0 → bt t ≤ d) := by
  unfold btLvlNext at hle
  dsimp only at hle
  set r := projParentRow i k
  by_cases hr0 : A r j = 0
  · rw [ite_eq_left hr0] at hle
    have hrow := projMatrix_row_of_zero hr0
    refine ⟨fun t => ?_, fun t ht => ?_⟩
    · rw [congr_fun hrow t]
      by_cases htr : t = r
      · subst htr; rw [Pi.single_eq_same]; norm_num
      · rw [Pi.single_eq_of_ne htr]
    · rw [congr_fun hrow t] at ht
      have htr : t = r := by_contra fun hne => ht (Pi.single_eq_of_ne hne 1)
      exact htr ▸ hle
  · rw [ite_eq_right hr0] at hle
    by_cases hpos : 0 < projMatrix A j i k i ∧ 0 < projMatrix A j i k r
    · rw [ite_eq_left hpos] at hle
      have hbi : bt i ≤ d := le_trans (le_max_left _ _) hle
      have hbr : bt r ≤ d := le_trans (le_max_right _ _) hle
      refine ⟨fun t => ?_, fun t ht => ?_⟩
      · by_cases hti : t = i
        · exact hti ▸ hpos.1.le
        · by_cases htr : t = r
          · exact htr ▸ hpos.2.le
          · rw [projMatrix_eq_zero_of_ne A j i k hti htr]
      · by_cases hti : t = i
        · exact hti ▸ hbi
        · by_cases htr : t = r
          · exact htr ▸ hbr
          · exact (ht (projMatrix_eq_zero_of_ne A j i k hti htr)).elim
    · rw [ite_eq_right hpos] at hle
      omega

/-- Minimal 3×1 satisfiable root system (`-x₁ ≤ 0, -x₁ ≤ -1, x₁ ≤ 2`) demonstrating that the
literal `bt_lvl'` formula (`main.tex:795-798`) refutes Theorem 11 (`main.tex:802-805`). -/
def btCounterMat : Matrix (Fin 3) (Fin 1) ℚ :=
  Matrix.of fun i _ => match i.1 with
    | 0 => -1
    | 1 => -1
    | 2 => 1
    | _ => 0

/-- Right-hand side `[0, -1, 2]` for `btCounterMat`. -/
def btCounterRhs : Fin 3 → ℚ := fun i =>
  match i.1 with
  | 0 => 0
  | 1 => -1
  | 2 => 2
  | _ => 0

/-- **Case-1 Counterexample to Theorem 11 under literal `bt_lvl'` (`main.tex:795-805`)**:
On the satisfiable root system `btCounterMat x ≤ btCounterRhs` at level `lvl = 0` (`x₁ = 1`
satisfies all three constraints; `x₁` is bounded on both sides), taking the bounded child
`P_{0, 0}` at level `1` produces a local conflict in row `0` (`0 ≤ -1`) whose literal backtrack
level `btLvlLiteral` equals `0 = lvl`, contradicting Theorem 11's claim that the level-`0`
system is unsatisfiable. Under the repaired formula `btLvlNext`, the same row receives level
`1 = lvl + 1`. -/
theorem backtracking_literal_btLvl_counterexample :
    (0 : Fin 3) ∈ lowerBounds btCounterMat 0 ∧
    (2 : Fin 3) ∈ upperBounds btCounterMat 0 ∧
    IsSatisfiable btCounterMat btCounterRhs ∧
    IsLocalConflict (projMatrix btCounterMat 0 0 * btCounterMat)
      (projMatrix btCounterMat 0 0 *ᵥ btCounterRhs)
      (projMatrix btCounterMat 0 0 * (1 : Matrix (Fin 3) (Fin 3) ℚ)) 0 ∧
    btLvlLiteral btCounterMat 0 0 0 (fun _ => 0) 0 = 0 ∧
    btLvlNext btCounterMat 0 0 0 (fun _ => 0) 0 = 1 := by
  have hL : (0 : Fin 3) ∈ lowerBounds btCounterMat 0 := by
    rw [mem_lowerBounds]; decide
  have hU : (2 : Fin 3) ∈ upperBounds btCounterMat 0 := by
    rw [mem_upperBounds]; decide
  have hsat : IsSatisfiable btCounterMat btCounterRhs := by
    rw [isSatisfiable_iff]
    refine ⟨fun _ => (1 : ℝ), satisfiesReal_iff.mpr fun i => ?_⟩
    rw [evalMat_apply, evalRhs_apply]
    fin_cases i <;> norm_num [btCounterMat, btCounterRhs]
  have hp : projParentRow (0 : Fin 3) (0 : Fin 2) = 1 := by
    rw [projParentRow_eq]; decide
  have hrow0 : projMatrix btCounterMat 0 0 0 =
      (-1 : ℚ) • Pi.single (0 : Fin 3) 1 - (-1 : ℚ) • Pi.single (1 : Fin 3) 1 := by
    have hneg : btCounterMat (projParentRow (0 : Fin 3) (0 : Fin 2)) 0 < 0 := by
      rw [hp]; decide
    have h := projMatrix_row_of_neg hneg
    rw [hp] at h
    have ha0 : btCounterMat 0 0 = -1 := by decide
    have ha1 : btCounterMat 1 0 = -1 := by decide
    rw [ha0, ha1] at h
    simpa using h
  have hpi0 : projMatrix btCounterMat 0 0 0 0 = -1 := by
    rw [hrow0]; norm_num [Pi.single_apply]
  have hpi1 : projMatrix btCounterMat 0 0 0 1 = 1 := by
    rw [hrow0]; norm_num [Pi.single_apply]
  have hpi2 : projMatrix btCounterMat 0 0 0 2 = 0 := by
    rw [hrow0]; norm_num [Pi.single_apply]
  have hloc : IsLocalConflict (projMatrix btCounterMat 0 0 * btCounterMat)
      (projMatrix btCounterMat 0 0 *ᵥ btCounterRhs)
      (projMatrix btCounterMat 0 0 * (1 : Matrix (Fin 3) (Fin 3) ℚ)) 0 := by
    rw [isLocalConflict_iff, isConflict_iff]
    refine ⟨⟨fun j => ?_, ?_⟩, ?_⟩
    · fin_cases j
      exact projMatrix_mul_col_self (by decide : btCounterMat 0 0 ≠ 0) 0
    · change (∑ t : Fin 3, projMatrix btCounterMat 0 0 0 t * btCounterRhs t) < 0
      rw [Fin.sum_univ_three, hpi0, hpi1, hpi2]
      norm_num [btCounterRhs]
    · intro hnonneg
      have h0 := hnonneg 0
      rw [Matrix.mul_one, hpi0] at h0
      linarith
  have hlit : btLvlLiteral btCounterMat 0 0 0 (fun _ => 0) 0 = 0 := by
    unfold btLvlLiteral
    dsimp only
    rw [hpi0]
    norm_num
  have hrep : btLvlNext btCounterMat 0 0 0 (fun _ => 0) 0 = 1 := by
    unfold btLvlNext
    dsimp only
    rw [hp, hpi0]
    have ha1 : btCounterMat 1 0 = -1 := by decide
    rw [ha1]
    norm_num
  exact ⟨hL, hU, hsat, hloc, hlit, hrep⟩

/-! ### Algorithm 1c (`algo:backtracking`, `main.tex:622-680`) -/

/-- Output of **Algorithm 1c** (`main.tex:638-639`). -/
inductive FMplexResultC (m₀ n : ℕ) where
  /-- Satisfiable, returning a rational assignment `α : Fin n → ℚ`. -/
  | sat (α : Fin n → ℚ)
  /-- Unsatisfiable, returning conflicting input row indices `K ⊆ Fin m₀`. -/
  | unsat (K : Finset (Fin m₀))
  /-- Local conflict or exhausted sub-problem with backtrack target level `l` and core `K`. -/
  | partialUnsat (lvl : ℕ) (K : Finset (Fin m₀))

/-- Branching strategy for **Algorithm 1c**, allowed to inspect the full call state including
`lvl` and `bt_lvl` (covering heuristics such as Min-Fanout, `main.tex:915-918`). -/
abbrev BranchStrategyC (m₀ n : ℕ) : Type :=
  (m : ℕ) → (A : Matrix (Fin m) (Fin n) ℚ) → (b : Fin m → ℚ) →
    (F : Matrix (Fin m) (Fin m₀) ℚ) → (N I : Finset (Fin m₀)) →
    (lvl : ℕ) → (bt : Fin m → ℕ) →
    (rem : Finset (Fin n)) → (I_cur : Finset (Fin m)) →
    rem.Nonempty → BranchSelection A rem I_cur

/-- Single fold step for `findLocalConflict`. -/
private def localConflictStep {m m₀ n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (F : Matrix (Fin m) (Fin m₀) ℚ) (bt : Fin m → ℕ) (acc : Option (Fin m)) (i : Fin m) :
    Option (Fin m) :=
  if IsLocalConflict A b F i then
    match acc with
    | none => some i
    | some best => if bt i < bt best then some i else some best
  else
    acc

/-- Computable argmin local-conflict finder (`main.tex:649-651`): selects a local-conflict row
minimizing `bt i` whenever any local conflict exists. -/
def findLocalConflict {m m₀ n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (F : Matrix (Fin m) (Fin m₀) ℚ) (bt : Fin m → ℕ) : Option (Fin m) :=
  (List.finRange m).foldl (localConflictStep A b F bt) none

/-- Helper invariant for `findLocalConflict`'s `foldl` accumulator. -/
private theorem findLocalConflict_foldl_spec {m m₀ n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (F : Matrix (Fin m) (Fin m₀) ℚ) (bt : Fin m → ℕ) :
    ∀ (l : List (Fin m)) (acc : Option (Fin m)),
      (∀ best, acc = some best → IsLocalConflict A b F best) →
      (∀ i, l.foldl (localConflictStep A b F bt) acc = some i →
        IsLocalConflict A b F i ∧
          (∀ r ∈ l, IsLocalConflict A b F r → bt i ≤ bt r) ∧
          (∀ best, acc = some best → bt i ≤ bt best)) ∧
      (l.foldl (localConflictStep A b F bt) acc = none →
        acc = none ∧ ∀ r ∈ l, ¬ IsLocalConflict A b F r) := by
  intro l
  induction l with
  | nil =>
    intro acc hacc
    refine ⟨fun i hi => ⟨hacc i hi, fun _ hr => (List.not_mem_nil hr).elim, fun best hb => ?_⟩,
      fun hnone => ⟨hnone, fun _ hr => (List.not_mem_nil hr).elim⟩⟩
    rw [hb] at hi
    cases hi
    exact le_refl _
  | cons r rest ih =>
    intro acc hacc
    dsimp only [List.foldl]
    have hacc' : ∀ b', localConflictStep A b F bt acc r = some b' → IsLocalConflict A b F b' := by
      intro b' hb'
      unfold localConflictStep at hb'
      by_cases hloc : IsLocalConflict A b F r
      · rw [ite_eq_left hloc] at hb'
        cases hacc_eq : acc with
        | none =>
          rw [hacc_eq] at hb'; cases hb'; exact hloc
        | some best =>
          rw [hacc_eq] at hb'
          dsimp only at hb'
          by_cases hlt : bt r < bt best
          · rw [ite_eq_left hlt] at hb'; cases hb'; exact hloc
          · rw [ite_eq_right hlt] at hb'; cases hb'; exact hacc b' hacc_eq
      · rw [ite_eq_right hloc] at hb'
        exact hacc b' hb'
    obtain ⟨ih_some, ih_none⟩ := ih (localConflictStep A b F bt acc r) hacc'
    refine ⟨fun i hi => ?_, fun hnone => ?_⟩
    · obtain ⟨hloc_i, hmin_rest, hle_acc'⟩ := ih_some i hi
      refine ⟨hloc_i, fun s hs hloc_s => ?_, fun best hb => ?_⟩
      · rcases List.mem_cons.mp hs with rfl | hs_rest
        · have hstep : ∀ c, localConflictStep A b F bt acc s = some c → bt c ≤ bt s := by
            intro c hc
            unfold localConflictStep at hc
            rw [ite_eq_left hloc_s] at hc
            cases hacc_eq : acc with
            | none => rw [hacc_eq] at hc; cases hc; exact le_refl _
            | some best =>
              rw [hacc_eq] at hc
              dsimp only at hc
              by_cases hlt : bt s < bt best
              · rw [ite_eq_left hlt] at hc; cases hc; exact le_refl _
              · rw [ite_eq_right hlt] at hc; cases hc; exact not_lt.mp hlt
          have hsome : ∃ c, localConflictStep A b F bt acc s = some c := by
            unfold localConflictStep
            rw [ite_eq_left hloc_s]
            cases acc with
            | none => exact ⟨s, rfl⟩
            | some best =>
              dsimp only
              by_cases hlt : bt s < bt best
              · exact ⟨s, ite_eq_left hlt⟩
              · exact ⟨best, ite_eq_right hlt⟩
          obtain ⟨c, hc⟩ := hsome
          exact le_trans (hle_acc' c hc) (hstep c hc)
        · exact hmin_rest s hs_rest hloc_s
      · have hsome : ∃ c, localConflictStep A b F bt acc r = some c ∧ bt c ≤ bt best := by
          unfold localConflictStep
          rw [hb]
          by_cases hloc_r : IsLocalConflict A b F r
          · rw [ite_eq_left hloc_r]
            dsimp only
            by_cases hlt : bt r < bt best
            · exact ⟨r, ite_eq_left hlt, hlt.le⟩
            · exact ⟨best, ite_eq_right hlt, le_refl _⟩
          · exact ⟨best, ite_eq_right hloc_r, le_refl _⟩
        obtain ⟨c, hc, hcle⟩ := hsome
        exact le_trans (hle_acc' c hc) hcle
    · obtain ⟨hacc'_none, hnone_rest⟩ := ih_none hnone
      unfold localConflictStep at hacc'_none
      by_cases hloc_r : IsLocalConflict A b F r
      · exfalso
        rw [ite_eq_left hloc_r] at hacc'_none
        cases acc with
        | none => cases hacc'_none
        | some best =>
          dsimp only at hacc'_none
          split_ifs at hacc'_none
      · rw [ite_eq_right hloc_r] at hacc'_none
        refine ⟨hacc'_none, fun s hs => ?_⟩
        rcases List.mem_cons.mp hs with rfl | hs_rest
        · exact hloc_r
        · exact hnone_rest s hs_rest

/-- Characterization of `findLocalConflict` returning `some i` (both local conflict and
`argmin` of `bt`, matching `main.tex:650`). -/
theorem findLocalConflict_eq_some {m m₀ n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {F : Matrix (Fin m) (Fin m₀) ℚ} {bt : Fin m → ℕ} {i : Fin m}
    (h : findLocalConflict A b F bt = some i) :
    IsLocalConflict A b F i ∧ ∀ r : Fin m, IsLocalConflict A b F r → bt i ≤ bt r := by
  have hspec := (findLocalConflict_foldl_spec A b F bt (List.finRange m) none
    (fun _ hb => nomatch hb)).1 i h
  exact ⟨hspec.1, fun r hr => hspec.2.1 r (List.mem_finRange r) hr⟩

/-- Characterization of `findLocalConflict` returning `none`. -/
theorem findLocalConflict_eq_none {m m₀ n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {F : Matrix (Fin m) (Fin m₀) ℚ} {bt : Fin m → ℕ}
    (h : findLocalConflict A b F bt = none) (r : Fin m) :
    ¬ IsLocalConflict A b F r := by
  have hspec := (findLocalConflict_foldl_spec A b F bt (List.finRange m) none
    (fun _ hb => nomatch hb)).2 h
  exact hspec.2 r (List.mem_finRange r)

/-- Bounded-branch loop of **Algorithm 1c** (`main.tex:656-679`), threading `I_acc` (updated when
`useIgnore = true`, corresponding to Line 673) and accumulated conflict core `K_acc`. -/
def fmplex1cLoop {m₀ m n : ℕ} (useIgnore : Bool) (lvl : ℕ) (bmap : Fin m → Fin m₀)
    (step : Fin m → Finset (Fin m₀) → FMplexResultC m₀ n)
    (update : Fin m → (Fin n → ℚ) → (Fin n → ℚ)) :
    List (Fin m) → Finset (Fin m₀) → Finset (Fin m₀) → FMplexResultC m₀ n
  | [], _, K_acc =>
    if lvl = 0 then .unsat K_acc else .partialUnsat (lvl - 1) K_acc
  | i :: rest, I_acc, K_acc =>
    match step i I_acc with
    | .unsat K' => .unsat K'
    | .sat α => .sat (update i α)
    | .partialUnsat l K' =>
      if l < lvl then
        .partialUnsat l K'
      else
        let I_next := if useIgnore then insert (bmap i) I_acc else I_acc
        fmplex1cLoop useIgnore lvl bmap step update rest I_next (K_acc ∪ K')

/-- Unfolding of `fmplex1cLoop` on an empty pivot list. -/
theorem fmplex1cLoop_nil {m₀ m n : ℕ} (useIgnore : Bool) (lvl : ℕ) (bmap : Fin m → Fin m₀)
    (step : Fin m → Finset (Fin m₀) → FMplexResultC m₀ n)
    (update : Fin m → (Fin n → ℚ) → (Fin n → ℚ)) (I_acc K_acc : Finset (Fin m₀)) :
    fmplex1cLoop useIgnore lvl bmap step update [] I_acc K_acc =
      if lvl = 0 then .unsat K_acc else .partialUnsat (lvl - 1) K_acc := by rfl

/-- Unfolding of `fmplex1cLoop` on a nonempty pivot list. -/
theorem fmplex1cLoop_cons {m₀ m n : ℕ} (useIgnore : Bool) (lvl : ℕ) (bmap : Fin m → Fin m₀)
    (step : Fin m → Finset (Fin m₀) → FMplexResultC m₀ n)
    (update : Fin m → (Fin n → ℚ) → (Fin n → ℚ)) (i : Fin m) (rest : List (Fin m))
    (I_acc K_acc : Finset (Fin m₀)) :
    fmplex1cLoop useIgnore lvl bmap step update (i :: rest) I_acc K_acc =
      match step i I_acc with
      | .unsat K' => .unsat K'
      | .sat α => .sat (update i α)
      | .partialUnsat l K' =>
        if l < lvl then
          .partialUnsat l K'
        else
          let I_next := if useIgnore then insert (bmap i) I_acc else I_acc
          fmplex1cLoop useIgnore lvl bmap step update rest I_next (K_acc ∪ K') := by rfl

/-- Recursive engine for **Algorithm 1c** (`algo:backtracking`, `main.tex:622-680`) using the
repaired backtracking-level update `btLvlNext`. When `useIgnore = true` it implements full
Algorithm 1c including Line 673; when `useIgnore = false` it omits Line 673 (`main.tex:811`). -/
def fmplex1cRec {m₀ n : ℕ} (useIgnore : Bool) (strat : BranchStrategyC m₀ n) :
    (m : ℕ) → Matrix (Fin m) (Fin n) ℚ → (Fin m → ℚ) → Matrix (Fin m) (Fin m₀) ℚ →
    Finset (Fin m₀) → Finset (Fin m₀) → (Fin m → Fin m₀) →
    ℕ → (Fin m → ℕ) → Finset (Fin n) → FMplexResultC m₀ n
  | m, A, b, F, N, I, bmap, lvl, bt, rem =>
    if IsTrivialSat A b then
      .sat (fun _ => 0)
    else
      match findGlobalConflict A b F with
      | some i => .unsat (rowSupport (F i))
      | none =>
        match findLocalConflict A b F bt with
        | some i => .partialUnsat (bt i - 1) (rowSupport (F i))
        | none =>
          if hrem : rem.Nonempty then
            let I_cur : Finset (Fin m) :=
              if useIgnore then Finset.univ.filter fun r => bmap r ∈ I else ∅
            let sel := strat m A b F N I lvl bt rem I_cur hrem
            let rem' := rem.erase sel.var
            match sel.side with
            | none =>
              match fmplex1cRec useIgnore strat (noBounds A sel.var).card
                  (projMatrixUnbounded A sel.var * A) (projMatrixUnbounded A sel.var *ᵥ b)
                  (projMatrixUnbounded A sel.var * F) N I
                  (fun k => bmap (unboundedParentRow A sel.var k))
                  (lvl + 1) (btLvlUnbounded A sel.var bt) rem' with
              | .unsat K' => .unsat K'
              | .sat α => .sat (Function.update α sel.var (unboundedWitnessRat A b sel.var α))
              | .partialUnsat l K' =>
                if l < lvl then
                  .partialUnsat l K'
                else if lvl = 0 then
                  .unsat K'
                else
                  .partialUnsat (lvl - 1) K'
            | some _ =>
              fmplex1cLoop useIgnore lvl bmap
                (fun i I_acc => fmplex1cRec useIgnore strat (m - 1)
                  (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                  (projMatrix A sel.var i * F) (insert (bmap i) N) I_acc
                  (fun k => bmap (projParentRow i k))
                  (lvl + 1) (btLvlNext A sel.var i lvl bt) rem')
                (fun i α => Function.update α sel.var (boundValRat A b sel.var i α))
                sel.order I ∅
          else if lvl = 0 then
            .unsat ∅
          else
            .partialUnsat (lvl - 1) ∅
termination_by _ _ _ _ _ _ _ _ _ rem => rem.card
decreasing_by all_goals exact Finset.card_erase_lt_of_mem sel.var_mem

/-- Unfolding equation for `fmplex1cRec`. -/
theorem fmplex1cRec_eq {m₀ n : ℕ} (useIgnore : Bool) (strat : BranchStrategyC m₀ n) (m : ℕ)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (F : Matrix (Fin m) (Fin m₀) ℚ)
    (N I : Finset (Fin m₀)) (bmap : Fin m → Fin m₀) (lvl : ℕ) (bt : Fin m → ℕ)
    (rem : Finset (Fin n)) :
    fmplex1cRec useIgnore strat m A b F N I bmap lvl bt rem =
      if IsTrivialSat A b then
        .sat (fun _ => 0)
      else
        match findGlobalConflict A b F with
        | some i => .unsat (rowSupport (F i))
        | none =>
          match findLocalConflict A b F bt with
          | some i => .partialUnsat (bt i - 1) (rowSupport (F i))
          | none =>
            if hrem : rem.Nonempty then
              let I_cur : Finset (Fin m) :=
                if useIgnore then Finset.univ.filter fun r => bmap r ∈ I else ∅
              let sel := strat m A b F N I lvl bt rem I_cur hrem
              let rem' := rem.erase sel.var
              match sel.side with
              | none =>
                match fmplex1cRec useIgnore strat (noBounds A sel.var).card
                    (projMatrixUnbounded A sel.var * A) (projMatrixUnbounded A sel.var *ᵥ b)
                    (projMatrixUnbounded A sel.var * F) N I
                    (fun k => bmap (unboundedParentRow A sel.var k))
                    (lvl + 1) (btLvlUnbounded A sel.var bt) rem' with
                | .unsat K' => .unsat K'
                | .sat α => .sat (Function.update α sel.var (unboundedWitnessRat A b sel.var α))
                | .partialUnsat l K' =>
                  if l < lvl then
                    .partialUnsat l K'
                  else if lvl = 0 then
                    .unsat K'
                  else
                    .partialUnsat (lvl - 1) K'
              | some _ =>
                fmplex1cLoop useIgnore lvl bmap
                  (fun i I_acc => fmplex1cRec useIgnore strat (m - 1)
                    (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                    (projMatrix A sel.var i * F) (insert (bmap i) N) I_acc
                    (fun k => bmap (projParentRow i k))
                    (lvl + 1) (btLvlNext A sel.var i lvl bt) rem')
                  (fun i α => Function.update α sel.var (boundValRat A b sel.var i α))
                  sel.order I ∅
            else if lvl = 0 then
              .unsat ∅
            else
              .partialUnsat (lvl - 1) ∅ := by
  rw [fmplex1cRec]
  rfl

/-- Top-level call `FMplex(A₀ x ≤ b₀)` to **Algorithm 1c** (`main.tex:622-680`). -/
def fmplex1c {m₀ n : ℕ} (useIgnore : Bool) (strat : BranchStrategyC m₀ n)
    (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ) : FMplexResultC m₀ n :=
  fmplex1cRec useIgnore strat m₀ A₀ b₀ 1 ∅ ∅ id 0 (fun _ => 0) Finset.univ

/-- Unfolding equation for `fmplex1c`. -/
theorem fmplex1c_eq {m₀ n : ℕ} (useIgnore : Bool) (strat : BranchStrategyC m₀ n)
    (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ) :
    fmplex1c useIgnore strat A₀ b₀ =
      fmplex1cRec useIgnore strat m₀ A₀ b₀ 1 ∅ ∅ id 0 (fun _ => 0) Finset.univ := by rfl

/-! ### Recursion Tree of Algorithm 1c & Theorem 11 (`main.tex:802-809`) -/

/-- A call state in the recursion tree of **Algorithm 1c**. -/
structure CallState1c (m₀ n : ℕ) where
  /-- Number of rows of the intermediate system. -/
  rows : ℕ
  /-- Coefficient matrix `A`. -/
  mat : Matrix (Fin rows) (Fin n) ℚ
  /-- Right-hand side vector `b`. -/
  rhs : Fin rows → ℚ
  /-- Origin combination matrix `F`. -/
  comb : Matrix (Fin rows) (Fin m₀) ℚ
  /-- Current non-basis `N`. -/
  nonBasis : Finset (Fin m₀)
  /-- Current ignored-constraint set `I`. -/
  ignored : Finset (Fin m₀)
  /-- Basis mapping `B_{N,F}`. -/
  bmap : Fin rows → Fin m₀
  /-- Recursion depth `lvl`. -/
  lvl : ℕ
  /-- Backtracking levels `bt_lvl : Fin rows → ℕ`. -/
  btLvl : Fin rows → ℕ
  /-- Remaining uneliminated variables `rem`. -/
  rem : Finset (Fin n)

/-- Initial root call state of Algorithm 1c for `A₀ x ≤ b₀`. -/
def rootCall1c {m₀ n : ℕ} (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ) :
    CallState1c m₀ n where
  rows := m₀
  mat := A₀
  rhs := b₀
  comb := 1
  nonBasis := ∅
  ignored := ∅
  bmap := id
  lvl := 0
  btLvl := fun _ => 0
  rem := Finset.univ

/-- Accumulated ignored set passed to the `k`-th bounded branch of Algorithm 1c. -/
def accIgnoredC {m₀ m : ℕ} (useIgnore : Bool) (bmap : Fin m → Fin m₀) (I : Finset (Fin m₀)) :
    List (Fin m) → ℕ → Finset (Fin m₀)
  | [], _ => I
  | _, 0 => I
  | i :: rest, k + 1 =>
    let I_next := if useIgnore then insert (bmap i) I else I
    accIgnoredC useIgnore bmap I_next rest k

/-- Single unbounded elimination transition in the recursion tree of Algorithm 1c. -/
def Step1cUnbounded {m₀ n : ℕ} (useIgnore : Bool) (strat : BranchStrategyC m₀ n)
    (s s' : CallState1c m₀ n) : Prop :=
  ¬ IsTrivialSat s.mat s.rhs ∧
    findGlobalConflict s.mat s.rhs s.comb = none ∧
    findLocalConflict s.mat s.rhs s.comb s.btLvl = none ∧
    ∃ hrem : s.rem.Nonempty,
      let I_cur : Finset (Fin s.rows) :=
        if useIgnore then Finset.univ.filter fun r => s.bmap r ∈ s.ignored else ∅
      let sel := strat s.rows s.mat s.rhs s.comb s.nonBasis s.ignored s.lvl s.btLvl s.rem I_cur hrem
      sel.side = none ∧
      s' =
        { rows := (noBounds s.mat sel.var).card
          mat := projMatrixUnbounded s.mat sel.var * s.mat
          rhs := projMatrixUnbounded s.mat sel.var *ᵥ s.rhs
          comb := projMatrixUnbounded s.mat sel.var * s.comb
          nonBasis := s.nonBasis
          ignored := s.ignored
          bmap := fun k => s.bmap (unboundedParentRow s.mat sel.var k)
          lvl := s.lvl + 1
          btLvl := btLvlUnbounded s.mat sel.var s.btLvl
          rem := s.rem.erase sel.var }

/-- Single `k`-th bounded elimination transition in the recursion tree of Algorithm 1c (requiring
every earlier sibling `t < k` to return `.partialUnsat l K` with `s.lvl ≤ l`, i.e., not triggering
a backjump above `s.lvl`). -/
def Step1cBounded {m₀ n : ℕ} (useIgnore : Bool) (strat : BranchStrategyC m₀ n)
    (s : CallState1c m₀ n) (k : ℕ) (s' : CallState1c m₀ n) : Prop :=
  ¬ IsTrivialSat s.mat s.rhs ∧
    findGlobalConflict s.mat s.rhs s.comb = none ∧
    findLocalConflict s.mat s.rhs s.comb s.btLvl = none ∧
    ∃ hrem : s.rem.Nonempty,
      let I_cur : Finset (Fin s.rows) :=
        if useIgnore then Finset.univ.filter fun r => s.bmap r ∈ s.ignored else ∅
      let sel := strat s.rows s.mat s.rhs s.comb s.nonBasis s.ignored s.lvl s.btLvl s.rem I_cur hrem
      (∃ b : Bool, sel.side = some b) ∧
      ∃ hk : k < sel.order.length,
        (∀ t : ℕ, (htk : t < k) →
          let i_t := sel.order[t]'(Nat.lt_trans htk hk)
          ∃ l K', s.lvl ≤ l ∧
            fmplex1cRec useIgnore strat (s.rows - 1)
              (projMatrix s.mat sel.var i_t * s.mat) (projMatrix s.mat sel.var i_t *ᵥ s.rhs)
              (projMatrix s.mat sel.var i_t * s.comb) (insert (s.bmap i_t) s.nonBasis)
              (accIgnoredC useIgnore s.bmap s.ignored sel.order t)
              (fun r => s.bmap (projParentRow i_t r))
              (s.lvl + 1) (btLvlNext s.mat sel.var i_t s.lvl s.btLvl)
              (s.rem.erase sel.var) = .partialUnsat l K') ∧
        let i := sel.order[k]'hk
        s' =
          { rows := s.rows - 1
            mat := projMatrix s.mat sel.var i * s.mat
            rhs := projMatrix s.mat sel.var i *ᵥ s.rhs
            comb := projMatrix s.mat sel.var i * s.comb
            nonBasis := insert (s.bmap i) s.nonBasis
            ignored := accIgnoredC useIgnore s.bmap s.ignored sel.order k
            bmap := fun r => s.bmap (projParentRow i r)
            lvl := s.lvl + 1
            btLvl := btLvlNext s.mat sel.var i s.lvl s.btLvl
            rem := s.rem.erase sel.var }

/-- Descendant relation in the recursion tree of **Algorithm 1c**. -/
inductive Subtree1c {m₀ n : ℕ} (useIgnore : Bool) (strat : BranchStrategyC m₀ n) :
    CallState1c m₀ n → CallState1c m₀ n → Prop
  | refl (s : CallState1c m₀ n) : Subtree1c useIgnore strat s s
  | step_unbounded {s s₁ t : CallState1c m₀ n} :
      Subtree1c useIgnore strat s s₁ → Step1cUnbounded useIgnore strat s₁ t →
      Subtree1c useIgnore strat s t
  | step_bounded {s s₁ t : CallState1c m₀ n} {k : ℕ} :
      Subtree1c useIgnore strat s s₁ → Step1cBounded useIgnore strat s₁ k t →
      Subtree1c useIgnore strat s t

/-- Calls reachable in the recursion tree of `fmplex1c useIgnore strat A₀ b₀`. -/
def InTree1c {m₀ n : ℕ} (useIgnore : Bool) (strat : BranchStrategyC m₀ n)
    (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ) (s : CallState1c m₀ n) : Prop :=
  Subtree1c useIgnore strat (rootCall1c A₀ b₀) s

/-- Key nonnegative relative-matrix invariant along `Subtree1c`: for any descendant `t` of `s`,
`s.lvl ≤ t.lvl` and there exists a relative matrix `R` with `R * s.mat = t.mat`,
`R *ᵥ s.rhs = t.rhs`, and every row `r` with `t.btLvl r ≤ s.lvl` has `0 ≤ R r`. -/
theorem Subtree1c.exists_nonneg_relMatrix {m₀ n : ℕ} {useIgnore : Bool}
    {strat : BranchStrategyC m₀ n} {s t : CallState1c m₀ n}
    (h : Subtree1c useIgnore strat s t) :
    s.lvl ≤ t.lvl ∧
    ∃ R : Matrix (Fin t.rows) (Fin s.rows) ℚ,
      R * s.mat = t.mat ∧ R *ᵥ s.rhs = t.rhs ∧
      ∀ r : Fin t.rows, t.btLvl r ≤ s.lvl → ∀ c : Fin s.rows, 0 ≤ R r c := by
  induction h with
  | refl =>
    refine ⟨le_refl _, 1, Matrix.one_mul _, Matrix.one_mulVec _, fun r _ c => ?_⟩
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [Matrix.one_apply_ne hrc]
  | @step_unbounded s₁ t _ hstep ih =>
    obtain ⟨hlvl, R, hRA, hRb, hRpos⟩ := ih
    obtain ⟨_, _, _, hrem, _, ht⟩ := hstep
    subst ht
    let I_cur : Finset (Fin s₁.rows) :=
      if useIgnore then Finset.univ.filter fun r => s₁.bmap r ∈ s₁.ignored else ∅
    let sel := strat s₁.rows s₁.mat s₁.rhs s₁.comb s₁.nonBasis s₁.ignored s₁.lvl s₁.btLvl
      s₁.rem I_cur hrem
    refine ⟨Nat.le_succ_of_le hlvl, projMatrixUnbounded s₁.mat sel.var * R, ?_, ?_, ?_⟩
    · rw [Matrix.mul_assoc, hRA]
    · rw [← Matrix.mulVec_mulVec, hRb]
    · intro r hle c
      rw [projMatrixUnbounded_mul_row]
      exact hRpos (unboundedParentRow s₁.mat sel.var r) hle c
  | @step_bounded s₁ t k _ hstep ih =>
    obtain ⟨hlvl, R, hRA, hRb, hRpos⟩ := ih
    obtain ⟨_, _, _, hrem, _, hk, _, ht⟩ := hstep
    subst ht
    let I_cur : Finset (Fin s₁.rows) :=
      if useIgnore then Finset.univ.filter fun r => s₁.bmap r ∈ s₁.ignored else ∅
    let sel := strat s₁.rows s₁.mat s₁.rhs s₁.comb s₁.nonBasis s₁.ignored s₁.lvl s₁.btLvl
      s₁.rem I_cur hrem
    let i := sel.order[k]'hk
    refine ⟨Nat.le_succ_of_le hlvl, projMatrix s₁.mat sel.var i * R, ?_, ?_, ?_⟩
    · rw [Matrix.mul_assoc, hRA]
    · rw [← Matrix.mulVec_mulVec, hRb]
    · intro r hle c
      obtain ⟨hP_nonneg, hP_bt⟩ := projMatrix_nonneg_of_btLvlNext_le hlvl hle
      rw [Matrix.mul_apply]
      refine Finset.sum_nonneg fun u _ => ?_
      by_cases hPu : projMatrix s₁.mat sel.var i r u = 0
      · rw [hPu, zero_mul]
      · exact mul_nonneg (hP_nonneg u) (hRpos u (hP_bt u hPu) c)

/-- **Theorem 11** (`main.tex:802-809`, under the repaired `btLvlNext` recurrence):
Let `s` be a call to Algorithm 1c at level `s.lvl`, and let `t` be any call in the recursion tree
below `s`. If `t` has a local conflict in row `i` with `t.btLvl i = s.lvl` (more generally
`t.btLvl i ≤ s.lvl`), then the system `s.mat x ≤ s.rhs` is unsatisfiable. -/
theorem backtracking_local_conflict_unsat {m₀ n : ℕ} {useIgnore : Bool}
    {strat : BranchStrategyC m₀ n} {s t : CallState1c m₀ n}
    (hsub : Subtree1c useIgnore strat s t) {i : Fin t.rows}
    (hloc : IsLocalConflict t.mat t.rhs t.comb i) (hbt : t.btLvl i ≤ s.lvl) :
    ¬ IsSatisfiable s.mat s.rhs := by
  obtain ⟨_, R, hRA, hRb, hRpos⟩ := hsub.exists_nonneg_relMatrix
  have hconf : IsConflict t.mat t.rhs i := (isLocalConflict_iff.mp hloc).1
  obtain ⟨hAi0, hbi_neg⟩ := isConflict_iff.mp hconf
  rw [farkas_lemma_unsat]
  refine ⟨R i, hRpos i hbt, ?_, ?_⟩
  · funext j
    have hmul : (R * s.mat) i j = (R i ᵥ* s.mat) j := rfl
    rw [← hmul, hRA, hAi0 j]
    rfl
  · have hmul : (R *ᵥ s.rhs) i = R i ⬝ᵥ s.rhs := rfl
    rw [← hmul, hRb]
    exact hbi_neg

/-! ### Soundness and Completeness of Algorithm 1c (`main.tex:811`) -/

/-- Ancestor system `(m_d, A_d, b_d)` at depth `d` along the active call stack of Algorithm 1c. -/
private structure AncSys (n : ℕ) where
  rows : ℕ
  mat : Matrix (Fin rows) (Fin n) ℚ
  rhs : Fin rows → ℚ

/-- Full call-stack invariant for `fmplex1cRec` at depth `lvl`, tracking every ancestor system
`0 ≤ d ≤ lvl` and its relative transformation matrix `R_d`. -/
private structure StackInv {m₀ n : ℕ} (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ)
    {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (F : Matrix (Fin m) (Fin m₀) ℚ)
    (N I : Finset (Fin m₀)) (bmap : Fin m → Fin m₀) (lvl : ℕ) (bt : Fin m → ℕ)
    (rem : Finset (Fin n)) (anc : (d : ℕ) → d ≤ lvl → AncSys n) : Prop where
  valid : ValidState A₀ b₀ A b F N bmap rem
  bt_le : ∀ r : Fin m, bt r ≤ lvl
  anc_zero : anc 0 (Nat.zero_le lvl) = ⟨m₀, A₀, b₀⟩
  anc_top : anc lvl (le_refl lvl) = ⟨m, A, b⟩
  rel_root : ∀ r : Fin m, bt r = 0 → ∀ t : Fin m₀, 0 ≤ F r t
  rel_anc : ∀ d (hd : d ≤ lvl),
    ∃ R : Matrix (Fin m) (Fin (anc d hd).rows) ℚ,
      R * (anc d hd).mat = A ∧ R *ᵥ (anc d hd).rhs = b ∧
      ∀ r : Fin m, bt r ≤ d → ∀ t : Fin (anc d hd).rows, 0 ≤ R r t
  ignored_unsat : ∀ t ∈ I,
    ¬ ∃ β : Fin n → ℝ, SatisfiesReal A₀ b₀ β ∧ SatisfiesEqReal A₀ b₀ (insert t N) β

/-- Extend an ancestor stack by appending a new child at depth `lvl + 1`. -/
private def pushAnc {n : ℕ} {lvl : ℕ} (anc : (d : ℕ) → d ≤ lvl → AncSys n) (top : AncSys n) :
    (d : ℕ) → d ≤ lvl + 1 → AncSys n :=
  fun d _hd =>
    if h : d ≤ lvl then anc d h else top

private theorem pushAnc_of_le {n : ℕ} {lvl : ℕ} (anc : (d : ℕ) → d ≤ lvl → AncSys n)
    (top : AncSys n) {d : ℕ} (hd : d ≤ lvl) :
    pushAnc anc top d (Nat.le_succ_of_le hd) = anc d hd := by
  unfold pushAnc
  exact dite_eq_left hd

private theorem pushAnc_top {n : ℕ} {lvl : ℕ} (anc : (d : ℕ) → d ≤ lvl → AncSys n)
    (top : AncSys n) :
    pushAnc anc top (lvl + 1) (le_refl _) = top := by
  unfold pushAnc
  have h : ¬ lvl + 1 ≤ lvl := Nat.not_succ_le_self lvl
  exact dite_eq_right h

/-- Root call satisfies `StackInv`. -/
private theorem stackInv_root {m₀ n : ℕ} (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ) :
    StackInv A₀ b₀ A₀ b₀ 1 ∅ ∅ id 0 (fun _ => 0) Finset.univ (fun _ _ => ⟨m₀, A₀, b₀⟩) where
  valid := validState_root A₀ b₀
  bt_le := fun _ => le_refl 0
  anc_zero := rfl
  anc_top := rfl
  rel_root := fun r _ t => by
    by_cases hrt : r = t
    · subst hrt; simp
    · simp [Matrix.one_apply_ne hrt]
  rel_anc := fun d hd => by
    refine ⟨1, Matrix.one_mul _, Matrix.one_mulVec _, fun r _ t => ?_⟩
    by_cases hrt : r = t
    · subst hrt; simp
    · simp [Matrix.one_apply_ne hrt]
  ignored_unsat := fun _ ht => (Finset.notMem_empty _ ht).elim

/-- Unbounded step preserves `StackInv`. -/
private theorem StackInv.step_unbounded {m₀ m n : ℕ} {A₀ : Matrix (Fin m₀) (Fin n) ℚ}
    {b₀ : Fin m₀ → ℚ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {F : Matrix (Fin m) (Fin m₀) ℚ} {N I : Finset (Fin m₀)} {bmap : Fin m → Fin m₀}
    {lvl : ℕ} {bt : Fin m → ℕ} {rem : Finset (Fin n)} {anc : (d : ℕ) → d ≤ lvl → AncSys n}
    (hs : StackInv A₀ b₀ A b F N I bmap lvl bt rem anc) {j : Fin n}
    (hunb : ¬ ((lowerBounds A j).Nonempty ∧ (upperBounds A j).Nonempty)) :
    StackInv A₀ b₀ (projMatrixUnbounded A j * A) (projMatrixUnbounded A j *ᵥ b)
      (projMatrixUnbounded A j * F) N I (fun k => bmap (unboundedParentRow A j k))
      (lvl + 1) (btLvlUnbounded A j bt) (rem.erase j)
      (pushAnc anc ⟨(noBounds A j).card, projMatrixUnbounded A j * A,
        projMatrixUnbounded A j *ᵥ b⟩) where
  valid := hs.valid.step_unbounded hunb
  bt_le := fun k => Nat.le_succ_of_le (hs.bt_le _)
  anc_zero := by
    rw [pushAnc_of_le anc _ (Nat.zero_le lvl), hs.anc_zero]
  anc_top := pushAnc_top _ _
  rel_root := fun k h0 t => by
    rw [projMatrixUnbounded_mul_row]
    exact hs.rel_root (unboundedParentRow A j k) h0 t
  rel_anc := fun d hd => by
    by_cases hle : d ≤ lvl
    · have hpush : pushAnc anc
          ⟨(noBounds A j).card, projMatrixUnbounded A j * A, projMatrixUnbounded A j *ᵥ b⟩ d hd =
          anc d hle := pushAnc_of_le anc _ hle
      obtain ⟨R, hRA, hRb, hRpos⟩ := hs.rel_anc d hle
      rw [hpush]
      refine ⟨projMatrixUnbounded A j * R, by rw [Matrix.mul_assoc, hRA],
        by rw [← Matrix.mulVec_mulVec, hRb], fun k hbt t => ?_⟩
      rw [projMatrixUnbounded_mul_row]
      exact hRpos (unboundedParentRow A j k) hbt t
    · have hdeq : d = lvl + 1 := by omega
      subst hdeq
      rw [pushAnc_top]
      refine ⟨1, Matrix.one_mul _, Matrix.one_mulVec _, fun r _ t => ?_⟩
      by_cases hrt : r = t
      · subst hrt; simp
      · simp [Matrix.one_apply_ne hrt]
  ignored_unsat := hs.ignored_unsat

/-- Bounded step preserves `StackInv` (for any `I_acc` satisfying `ignored_unsat` relative
to `N`). -/
private theorem StackInv.step_bounded {m₀ m n : ℕ} {A₀ : Matrix (Fin m₀) (Fin n) ℚ}
    {b₀ : Fin m₀ → ℚ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {F : Matrix (Fin m) (Fin m₀) ℚ} {N I I_acc : Finset (Fin m₀)} {bmap : Fin m → Fin m₀}
    {lvl : ℕ} {bt : Fin m → ℕ} {rem : Finset (Fin n)} {anc : (d : ℕ) → d ≤ lvl → AncSys n}
    (hs : StackInv A₀ b₀ A b F N I bmap lvl bt rem anc) {j : Fin n} (hj : j ∈ rem)
    {i : Fin m} (hi : A i j ≠ 0)
    (hI_acc : ∀ t ∈ I_acc, ¬ ∃ β : Fin n → ℝ, SatisfiesReal A₀ b₀ β ∧
      SatisfiesEqReal A₀ b₀ (insert t N) β) :
    StackInv A₀ b₀ (projMatrix A j i * A) (projMatrix A j i *ᵥ b)
      (projMatrix A j i * F) (insert (bmap i) N) I_acc (fun k => bmap (projParentRow i k))
      (lvl + 1) (btLvlNext A j i lvl bt) (rem.erase j)
      (pushAnc anc ⟨m - 1, projMatrix A j i * A, projMatrix A j i *ᵥ b⟩) where
  valid := hs.valid.step_bounded hj hi
  bt_le := btLvlNext_le A j i hs.bt_le
  anc_zero := by
    rw [pushAnc_of_le anc _ (Nat.zero_le lvl), hs.anc_zero]
  anc_top := pushAnc_top _ _
  rel_root := fun k h0 t => by
    obtain ⟨hP_nonneg, hP_bt⟩ := projMatrix_nonneg_of_btLvlNext_le (Nat.zero_le lvl) h0.le
    rw [Matrix.mul_apply]
    refine Finset.sum_nonneg fun u _ => ?_
    by_cases hPu : projMatrix A j i k u = 0
    · rw [hPu, zero_mul]
    · exact mul_nonneg (hP_nonneg u) (hs.rel_root u (Nat.eq_zero_of_le_zero (hP_bt u hPu)) t)
  rel_anc := fun d hd => by
    by_cases hle : d ≤ lvl
    · have hpush : pushAnc anc
          ⟨m - 1, projMatrix A j i * A, projMatrix A j i *ᵥ b⟩ d hd = anc d hle :=
        pushAnc_of_le anc _ hle
      obtain ⟨R, hRA, hRb, hRpos⟩ := hs.rel_anc d hle
      rw [hpush]
      refine ⟨projMatrix A j i * R, by rw [Matrix.mul_assoc, hRA],
        by rw [← Matrix.mulVec_mulVec, hRb], fun k hbt t => ?_⟩
      obtain ⟨hP_nonneg, hP_bt⟩ := projMatrix_nonneg_of_btLvlNext_le hle hbt
      rw [Matrix.mul_apply]
      refine Finset.sum_nonneg fun u _ => ?_
      by_cases hPu : projMatrix A j i k u = 0
      · rw [hPu, zero_mul]
      · exact mul_nonneg (hP_nonneg u) (hRpos u (hP_bt u hPu) t)
    · have hdeq : d = lvl + 1 := by omega
      subst hdeq
      rw [pushAnc_top]
      refine ⟨1, Matrix.one_mul _, Matrix.one_mulVec _, fun r _ t => ?_⟩
      by_cases hrt : r = t
      · subst hrt; simp
      · simp [Matrix.one_apply_ne hrt]
  ignored_unsat := fun t ht ⟨β, hβsat, hβeq⟩ => by
    refine hI_acc t ht ⟨β, hβsat, satisfiesEqReal_iff.mpr fun s hs' => ?_⟩
    apply satisfiesEqReal_iff.mp hβeq s
    rcases Finset.mem_insert.mp hs' with rfl | hsN
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hsN)

/-- Master inductive soundness theorem for **Algorithm 1c**:
1. Every `.sat α` output satisfies `A x ≤ b` over `ℚ`.
2. Every `.unsat K` output certifies `¬ IsSatisfiable A₀ b₀`.
3. Every `.partialUnsat l K` output satisfies `l < lvl` and certifies that the ancestor system
   at depth `l + 1` is unsatisfiable. -/
private theorem fmplex1cRec_sound {m₀ n : ℕ} (useIgnore : Bool) (strat : BranchStrategyC m₀ n)
    (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ) :
    ∀ k : ℕ, ∀ {m : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
      {F : Matrix (Fin m) (Fin m₀) ℚ} {N I : Finset (Fin m₀)} {bmap : Fin m → Fin m₀}
      {lvl : ℕ} {bt : Fin m → ℕ} {rem : Finset (Fin n)} {anc : (d : ℕ) → d ≤ lvl → AncSys n},
      rem.card = k → StackInv A₀ b₀ A b F N I bmap lvl bt rem anc →
      (∀ α, fmplex1cRec useIgnore strat m A b F N I bmap lvl bt rem = .sat α →
        SatisfiesRat A b α) ∧
      (∀ K, fmplex1cRec useIgnore strat m A b F N I bmap lvl bt rem = .unsat K →
        ¬ IsSatisfiable A₀ b₀) ∧
      (∀ l K, fmplex1cRec useIgnore strat m A b F N I bmap lvl bt rem = .partialUnsat l K →
        ∃ hl : l < lvl, ¬ IsSatisfiable (anc (l + 1) hl).mat (anc (l + 1) hl).rhs) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m A b F N I bmap lvl bt rem anc hcard hs
    have hunsat_of_lvl0 : lvl = 0 → ¬ IsSatisfiable A b → ¬ IsSatisfiable A₀ b₀ := by
      intro hl0 hnot
      subst hl0
      have htop : (⟨m, A, b⟩ : AncSys n) = ⟨m₀, A₀, b₀⟩ := hs.anc_top.symm.trans hs.anc_zero
      cases htop
      exact hnot
    have hunsat_of_top : ∀ l, l = lvl - 1 → 0 < lvl → ¬ IsSatisfiable A b →
        ∃ hl : l < lvl, ¬ IsSatisfiable (anc (l + 1) hl).mat (anc (l + 1) hl).rhs := by
      intro l hl hpos hnot
      have hlt : l < lvl := by omega
      refine ⟨hlt, ?_⟩
      have heq : l + 1 = lvl := by omega
      have hanc_eq : anc (l + 1) hlt = ⟨m, A, b⟩ := by
        have h1 : anc (l + 1) hlt = anc lvl (le_refl lvl) := by
          congr
        rw [h1, hs.anc_top]
      rw [hanc_eq]
      exact hnot
    rw [fmplex1cRec_eq]
    by_cases htriv : IsTrivialSat A b
    · simp only [htriv, ↓reduceIte]
      refine ⟨fun α hα => ?_, (fun _ hK => nomatch hK), (fun _ _ hp => nomatch hp)⟩
      cases hα
      exact satisfiesRat_zero_of_isTrivialSat htriv
    · simp only [htriv, ↓reduceIte]
      cases hgc : findGlobalConflict A b F with
      | some i =>
        dsimp only
        refine ⟨(fun _ hα => nomatch hα), fun K hK => ?_, (fun _ _ hp => nomatch hp)⟩
        exact not_isSatisfiable_of_isMinimalUnsat
          (globalConflict_is_minimalUnsat hs.valid (findGlobalConflict_eq_some hgc))
      | none =>
        dsimp only
        cases hlc : findLocalConflict A b F bt with
        | some i =>
          dsimp only
          have hloc : IsLocalConflict A b F i := (findLocalConflict_eq_some hlc).1
          have hbt_pos : 0 < bt i := by
            by_contra h0
            have hbt0 : bt i = 0 := Nat.eq_zero_of_not_pos h0
            exact (isLocalConflict_iff.mp hloc).2 (hs.rel_root i hbt0)
          have hbt_le : bt i ≤ lvl := hs.bt_le i
          have hlt : bt i - 1 < lvl := by omega
          have hsub_eq : bt i - 1 + 1 = bt i := by omega
          refine ⟨(fun _ hα => nomatch hα), (fun _ hK => nomatch hK), fun l K hp => ?_⟩
          cases hp
          refine ⟨hlt, ?_⟩
          obtain ⟨R, hRA, hRb, hRpos⟩ := hs.rel_anc (bt i - 1 + 1) hlt
          obtain ⟨hAi0, hbi_neg⟩ := isConflict_iff.mp (isLocalConflict_iff.mp hloc).1
          rw [farkas_lemma_unsat]
          refine ⟨R i, hRpos i (by omega), ?_, ?_⟩
          · funext j
            have hmul : (R * (anc (bt i - 1 + 1) hlt).mat) i j =
                (R i ᵥ* (anc (bt i - 1 + 1) hlt).mat) j := rfl
            rw [← hmul, hRA, hAi0 j]
            rfl
          · have hmul : (R *ᵥ (anc (bt i - 1 + 1) hlt).rhs) i =
                R i ⬝ᵥ (anc (bt i - 1 + 1) hlt).rhs := rfl
            rw [← hmul, hRb]
            exact hbi_neg
        | none =>
          dsimp only
          by_cases hrem : rem.Nonempty
          · simp only [hrem, ↓reduceDIte]
            set I_cur : Finset (Fin m) :=
              if useIgnore then Finset.univ.filter fun r => bmap r ∈ I else ∅
            set sel := strat m A b F N I lvl bt rem I_cur hrem
            set rem' := rem.erase sel.var
            have hlt_card : rem'.card < k := hcard ▸ Finset.card_erase_lt_of_mem sel.var_mem
            cases hside : sel.side with
            | none =>
              dsimp only
              have hunb := branchSelection_unbounded_of_none sel hside
              set anc' := pushAnc anc ⟨(noBounds A sel.var).card,
                projMatrixUnbounded A sel.var * A, projMatrixUnbounded A sel.var *ᵥ b⟩
              have hs' := hs.step_unbounded hunb
              obtain ⟨ih_sat, ih_unsat, ih_part⟩ := ih rem'.card hlt_card rfl hs'
              cases hres : fmplex1cRec useIgnore strat (noBounds A sel.var).card
                  (projMatrixUnbounded A sel.var * A) (projMatrixUnbounded A sel.var *ᵥ b)
                  (projMatrixUnbounded A sel.var * F) N I
                  (fun k => bmap (unboundedParentRow A sel.var k))
                  (lvl + 1) (btLvlUnbounded A sel.var bt) rem' with
              | sat α =>
                dsimp only
                refine ⟨fun α' hα' => ?_, (fun _ hK => nomatch hK),
                  (fun _ _ hp => nomatch hp)⟩
                cases hα'
                exact update_unboundedWitnessRat_satisfies hunb (ih_sat α hres)
              | unsat K' =>
                dsimp only
                refine ⟨(fun _ hα => nomatch hα), fun K hK => ?_, (fun _ _ hp => nomatch hp)⟩
                exact ih_unsat K' hres
              | partialUnsat l K' =>
                dsimp only
                obtain ⟨hl_lt, hanc'_unsat⟩ := ih_part l K' hres
                by_cases hll : l < lvl
                · simp only [hll, ↓reduceIte]
                  refine ⟨(fun _ hα => nomatch hα), (fun _ hK => nomatch hK), fun l' K'' hp => ?_⟩
                  cases hp
                  rw [pushAnc_of_le anc _ hll] at hanc'_unsat
                  exact ⟨hll, hanc'_unsat⟩
                · simp only [hll, ↓reduceIte]
                  have hleq : l = lvl := by omega
                  have hchild_unsat : ¬ IsSatisfiable (projMatrixUnbounded A sel.var * A)
                      (projMatrixUnbounded A sel.var *ᵥ b) := by
                    have htop : pushAnc anc ⟨(noBounds A sel.var).card,
                        projMatrixUnbounded A sel.var * A,
                        projMatrixUnbounded A sel.var *ᵥ b⟩ (l + 1) hl_lt =
                        ⟨(noBounds A sel.var).card, projMatrixUnbounded A sel.var * A,
                          projMatrixUnbounded A sel.var *ᵥ b⟩ := by
                      have h1 : pushAnc anc ⟨(noBounds A sel.var).card,
                          projMatrixUnbounded A sel.var * A,
                          projMatrixUnbounded A sel.var *ᵥ b⟩ (l + 1) hl_lt =
                          pushAnc anc ⟨(noBounds A sel.var).card,
                          projMatrixUnbounded A sel.var * A,
                          projMatrixUnbounded A sel.var *ᵥ b⟩ (lvl + 1) (le_refl _) := by congr
                      rw [h1]
                      exact pushAnc_top _ _
                    rw [htop] at hanc'_unsat
                    exact hanc'_unsat
                  have hpar_unsat : ¬ IsSatisfiable A b := by
                    intro hsat
                    obtain ⟨α, hα⟩ := isSatisfiable_iff.mp hsat
                    exact hchild_unsat (isSatisfiable_iff.mpr
                      ⟨α, (restrictedProjUnbounded_satisfies_iff hunb α).mpr
                        ⟨α sel.var, by simpa using hα⟩⟩)
                  by_cases hlvl0 : lvl = 0
                  · simp only [hlvl0, ↓reduceIte]
                    refine ⟨(fun _ hα => nomatch hα), fun _ _ => hunsat_of_lvl0 hlvl0 hpar_unsat,
                      (fun _ _ hp => nomatch hp)⟩
                  · simp only [hlvl0, ↓reduceIte]
                    refine ⟨(fun _ hα => nomatch hα), (fun _ hK => nomatch hK), fun l' K'' hp => ?_⟩
                    cases hp
                    exact hunsat_of_top (lvl - 1) rfl (Nat.pos_of_ne_zero hlvl0) hpar_unsat
            | some sideb =>
              dsimp only
              have hLU := branchSelection_bounded_of_some sel hside
              let boundSet : Finset (Fin m) :=
                if sideb then upperBounds A sel.var else lowerBounds A sel.var
              have hloop : ∀ (l : List (Fin m)) (I_acc K_acc : Finset (Fin m₀)),
                  (∀ i ∈ l, A i sel.var ≠ 0) →
                  (∀ t ∈ I_acc, ¬ ∃ β : Fin n → ℝ, SatisfiesReal A₀ b₀ β ∧
                    SatisfiesEqReal A₀ b₀ (insert t N) β) →
                  (∀ i : Fin m, i ∈ boundSet → i ∉ l →
                    ¬ IsSatisfiable (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)) →
                  (∀ α, fmplex1cLoop useIgnore lvl bmap
                    (fun i I' => fmplex1cRec useIgnore strat (m - 1)
                      (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                      (projMatrix A sel.var i * F) (insert (bmap i) N) I'
                      (fun k => bmap (projParentRow i k))
                      (lvl + 1) (btLvlNext A sel.var i lvl bt) rem')
                    (fun i α => Function.update α sel.var (boundValRat A b sel.var i α))
                    l I_acc K_acc = .sat α → SatisfiesRat A b α) ∧
                  (∀ K, fmplex1cLoop useIgnore lvl bmap
                    (fun i I' => fmplex1cRec useIgnore strat (m - 1)
                      (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                      (projMatrix A sel.var i * F) (insert (bmap i) N) I'
                      (fun k => bmap (projParentRow i k))
                      (lvl + 1) (btLvlNext A sel.var i lvl bt) rem')
                    (fun i α => Function.update α sel.var (boundValRat A b sel.var i α))
                    l I_acc K_acc = .unsat K → ¬ IsSatisfiable A₀ b₀) ∧
                  (∀ l' K', fmplex1cLoop useIgnore lvl bmap
                    (fun i I' => fmplex1cRec useIgnore strat (m - 1)
                      (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                      (projMatrix A sel.var i * F) (insert (bmap i) N) I'
                      (fun k => bmap (projParentRow i k))
                      (lvl + 1) (btLvlNext A sel.var i lvl bt) rem')
                    (fun i α => Function.update α sel.var (boundValRat A b sel.var i α))
                    l I_acc K_acc = .partialUnsat l' K' →
                    ∃ hl : l' < lvl, ¬ IsSatisfiable (anc (l' + 1) hl).mat
                      (anc (l' + 1) hl).rhs) := by
                intro l
                induction l with
                | nil =>
                  intro I_acc K_acc _ _ hall_unsat
                  have hpar_unsat : ¬ IsSatisfiable A b := by
                    intro hsat
                    obtain ⟨α, hα⟩ := isSatisfiable_iff.mp hsat
                    have hex_r : ∃ r : ℝ, SatisfiesReal A b (Function.update α sel.var r) :=
                      ⟨α sel.var, by simpa using hα⟩
                    cases sideb with
                    | false =>
                      obtain ⟨i, hi, hproj⟩ := (exists_update_satisfies_iff_lower hLU.1 α).mp hex_r
                      exact hall_unsat i (by simpa [boundSet] using hi) (List.not_mem_nil)
                        (isSatisfiable_iff.mpr ⟨α, hproj⟩)
                    | true =>
                      obtain ⟨i, hi, hproj⟩ := (exists_update_satisfies_iff_upper hLU.2 α).mp hex_r
                      exact hall_unsat i (by simpa [boundSet] using hi) (List.not_mem_nil)
                        (isSatisfiable_iff.mpr ⟨α, hproj⟩)
                  rw [fmplex1cLoop_nil]
                  by_cases hlvl0 : lvl = 0
                  · simp only [hlvl0, ↓reduceIte]
                    exact ⟨(fun _ hα => nomatch hα), fun _ _ => hunsat_of_lvl0 hlvl0 hpar_unsat,
                      (fun _ _ hp => nomatch hp)⟩
                  · simp only [hlvl0, ↓reduceIte]
                    refine ⟨(fun _ hα => nomatch hα), (fun _ hK => nomatch hK), fun l' K' hp => ?_⟩
                    cases hp
                    exact hunsat_of_top (lvl - 1) rfl (Nat.pos_of_ne_zero hlvl0) hpar_unsat
                | cons i rest ihr =>
                  intro I_acc K_acc hall hI_acc hall_unsat
                  have hi : A i sel.var ≠ 0 := hall i List.mem_cons_self
                  have hs' := hs.step_bounded sel.var_mem hi hI_acc
                  obtain ⟨ih_sat, ih_unsat, ih_part⟩ := ih rem'.card hlt_card rfl hs'
                  rw [fmplex1cLoop_cons]
                  cases hres : fmplex1cRec useIgnore strat (m - 1)
                      (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                      (projMatrix A sel.var i * F) (insert (bmap i) N) I_acc
                      (fun k => bmap (projParentRow i k))
                      (lvl + 1) (btLvlNext A sel.var i lvl bt) rem' with
                  | sat α =>
                    dsimp only
                    refine ⟨fun α' hα' => ?_, (fun _ hK => nomatch hK),
                      (fun _ _ hp => nomatch hp)⟩
                    cases hα'
                    exact update_boundValRat_satisfies hi (ih_sat α hres)
                  | unsat K' =>
                    dsimp only
                    refine ⟨(fun _ hα => nomatch hα), fun K hK => ?_, (fun _ _ hp => nomatch hp)⟩
                    exact ih_unsat K' hres
                  | partialUnsat l₀ K' =>
                    dsimp only
                    obtain ⟨hl₀_lt, hanc'_unsat⟩ := ih_part l₀ K' hres
                    by_cases hll : l₀ < lvl
                    · simp only [hll, ↓reduceIte]
                      refine ⟨(fun _ hα => nomatch hα), (fun _ hK => nomatch hK),
                        fun l' K'' hp => ?_⟩
                      cases hp
                      rw [pushAnc_of_le anc _ hll] at hanc'_unsat
                      exact ⟨hll, hanc'_unsat⟩
                    · simp only [hll, ↓reduceIte]
                      have hleq : l₀ = lvl := by omega
                      have hchild_unsat : ¬ IsSatisfiable (projMatrix A sel.var i * A)
                          (projMatrix A sel.var i *ᵥ b) := by
                        have htop : pushAnc anc ⟨m - 1, projMatrix A sel.var i * A,
                            projMatrix A sel.var i *ᵥ b⟩ (l₀ + 1) hl₀_lt =
                            ⟨m - 1, projMatrix A sel.var i * A,
                              projMatrix A sel.var i *ᵥ b⟩ := by
                          have h1 : pushAnc anc ⟨m - 1, projMatrix A sel.var i * A,
                              projMatrix A sel.var i *ᵥ b⟩ (l₀ + 1) hl₀_lt =
                              pushAnc anc ⟨m - 1, projMatrix A sel.var i * A,
                              projMatrix A sel.var i *ᵥ b⟩ (lvl + 1) (le_refl _) := by congr
                          rw [h1]
                          exact pushAnc_top _ _
                        rw [htop] at hanc'_unsat
                        exact hanc'_unsat
                      have hI_next : ∀ t ∈ (if useIgnore then insert (bmap i) I_acc else I_acc),
                          ¬ ∃ β : Fin n → ℝ, SatisfiesReal A₀ b₀ β ∧
                            SatisfiesEqReal A₀ b₀ (insert t N) β := by
                        cases useIgnore with
                        | false => exact hI_acc
                        | true =>
                          intro t ht
                          rcases Finset.mem_insert.mp ht with rfl | htacc
                          · rintro ⟨β, hβsat, hβeq⟩
                            apply hchild_unsat
                            rw [isSatisfiable_iff]
                            exact ⟨β, (hs'.valid.sol_iff β).mpr ⟨β, fun _ _ => rfl, hβsat, hβeq⟩⟩
                          · exact hI_acc t htacc
                      have hall_next : ∀ r : Fin m, r ∈ boundSet → r ∉ rest →
                          ¬ IsSatisfiable (projMatrix A sel.var r * A)
                            (projMatrix A sel.var r *ᵥ b) := by
                        intro r hr hrnot
                        by_cases hri : r = i
                        · exact hri ▸ hchild_unsat
                        · exact hall_unsat r hr (fun hmem =>
                            (List.mem_cons.mp hmem).elim hri hrnot)
                      exact ihr (if useIgnore then insert (bmap i) I_acc else I_acc) (K_acc ∪ K')
                        (fun r hr => hall r (List.mem_cons_of_mem i hr)) hI_next hall_next
              refine hloop sel.order I ∅ (fun i hi => branchSelection_coeff_ne_zero sel hi)
                hs.ignored_unsat ?_
              intro i hi_bnd hnot_ord hsat_i
              have hi_cur : i ∈ I_cur := by
                by_contra hnot_cur
                cases sideb with
                | false =>
                  have hi_l : i ∈ lowerBounds A sel.var := by simpa [boundSet] using hi_bnd
                  exact hnot_ord ((branchSelection_mem_order_false sel hside i).mpr
                    (Finset.mem_sdiff.mpr ⟨hi_l, hnot_cur⟩))
                | true =>
                  have hi_u : i ∈ upperBounds A sel.var := by simpa [boundSet] using hi_bnd
                  exact hnot_ord ((branchSelection_mem_order_true sel hside i).mpr
                    (Finset.mem_sdiff.mpr ⟨hi_u, hnot_cur⟩))
              cases huse : useIgnore with
              | false =>
                simp only [I_cur, huse, Bool.false_eq_true, ↓reduceIte] at hi_cur
                exact Finset.notMem_empty i hi_cur
              | true =>
                simp only [I_cur, huse, ↓reduceIte, Finset.mem_filter] at hi_cur
                have hne : A i sel.var ≠ 0 := by
                  cases sideb with
                  | false => exact ne_of_lt (mem_lowerBounds.mp (by simpa [boundSet] using hi_bnd))
                  | true => exact ne_of_gt (mem_upperBounds.mp (by simpa [boundSet] using hi_bnd))
                have hv' := hs.valid.step_bounded sel.var_mem hne
                obtain ⟨α', hα'⟩ := isSatisfiable_iff.mp hsat_i
                obtain ⟨β, _, hβsat, hβeq⟩ := (hv'.sol_iff α').mp hα'
                exact hs.ignored_unsat (bmap i) hi_cur.2 ⟨β, hβsat, hβeq⟩
          · exfalso
            have hA0 : ∀ i j, A i j = 0 := fun i j =>
              hs.valid.col_zero j (fun hj => hrem ⟨j, hj⟩) i
            have hex_neg : ∃ i : Fin m, b i < 0 := by
              by_contra hno
              push Not at hno
              exact htriv (isTrivialSat_iff.mpr ⟨hA0, hno⟩)
            obtain ⟨i, hbi⟩ := hex_neg
            have hconf : IsConflict A b i := isConflict_iff.mpr ⟨hA0 i, hbi⟩
            by_cases hFpos : ∀ t : Fin m₀, 0 ≤ F i t
            · exact findGlobalConflict_eq_none hgc i (isGlobalConflict_iff.mpr ⟨hconf, hFpos⟩)
            · exact findLocalConflict_eq_none hlc i (isLocalConflict_iff.mpr ⟨hconf, hFpos⟩)

/-- Soundness of **Algorithm 1c** on `.sat`: every returned rational assignment satisfies
`A₀ x ≤ b₀`. -/
theorem fmplex1c_sat_sound {m₀ n : ℕ} (useIgnore : Bool) (strat : BranchStrategyC m₀ n)
    {A₀ : Matrix (Fin m₀) (Fin n) ℚ} {b₀ : Fin m₀ → ℚ} {α : Fin n → ℚ}
    (h : fmplex1c useIgnore strat A₀ b₀ = .sat α) :
    SatisfiesRat A₀ b₀ α := by
  rw [fmplex1c_eq] at h
  exact (fmplex1cRec_sound useIgnore strat A₀ b₀ Finset.univ.card rfl (stackInv_root A₀ b₀)).1 α h

/-- At the root (`lvl = 0`), **Algorithm 1c** never returns `.partialUnsat`. -/
theorem fmplex1c_ne_partialUnsat {m₀ n : ℕ} (useIgnore : Bool) (strat : BranchStrategyC m₀ n)
    (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ) (l : ℕ) (K : Finset (Fin m₀)) :
    fmplex1c useIgnore strat A₀ b₀ ≠ .partialUnsat l K := by
  intro hp
  rw [fmplex1c_eq] at hp
  obtain ⟨hl, _⟩ := (fmplex1cRec_sound useIgnore strat A₀ b₀ Finset.univ.card rfl
    (stackInv_root A₀ b₀)).2.2 l K hp
  exact Nat.not_lt_zero l hl

/-- Soundness and completeness of **Algorithm 1c** on satisfiable systems (`main.tex:811`):
`A₀ x ≤ b₀` is satisfiable iff `fmplex1c useIgnore strat A₀ b₀` returns `.sat α` (for both
`useIgnore = true` and `useIgnore = false`, and for every valid strategy `strat`). -/
theorem fmplex1c_sat_iff {m₀ n : ℕ} (useIgnore : Bool) (strat : BranchStrategyC m₀ n)
    (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ) :
    IsSatisfiable A₀ b₀ ↔ ∃ α : Fin n → ℚ, fmplex1c useIgnore strat A₀ b₀ = .sat α := by
  constructor
  · intro hsat
    cases hres : fmplex1c useIgnore strat A₀ b₀ with
    | sat α => exact ⟨α, rfl⟩
    | unsat K =>
      exfalso
      rw [fmplex1c_eq] at hres
      exact (fmplex1cRec_sound useIgnore strat A₀ b₀ Finset.univ.card rfl
        (stackInv_root A₀ b₀)).2.1 K hres hsat
    | partialUnsat l K =>
      exact (fmplex1c_ne_partialUnsat useIgnore strat A₀ b₀ l K hres).elim
  · rintro ⟨α, hα⟩
    exact isSatisfiable_iff.mpr
      ⟨fun k => (α k : ℝ), satisfiesReal_of_satisfiesRat (fmplex1c_sat_sound useIgnore strat hα)⟩

/-- Soundness and completeness of **Algorithm 1c** on unsatisfiable systems (`main.tex:811`):
`A₀ x ≤ b₀` is unsatisfiable iff `fmplex1c useIgnore strat A₀ b₀` returns `.unsat K`. -/
theorem fmplex1c_unsat_iff {m₀ n : ℕ} (useIgnore : Bool) (strat : BranchStrategyC m₀ n)
    (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ) :
    ¬ IsSatisfiable A₀ b₀ ↔ ∃ K : Finset (Fin m₀), fmplex1c useIgnore strat A₀ b₀ = .unsat K := by
  constructor
  · intro hunsat
    cases hres : fmplex1c useIgnore strat A₀ b₀ with
    | sat α =>
      exfalso
      exact hunsat ((fmplex1c_sat_iff useIgnore strat A₀ b₀).mpr ⟨α, hres⟩)
    | unsat K => exact ⟨K, rfl⟩
    | partialUnsat l K =>
      exact (fmplex1c_ne_partialUnsat useIgnore strat A₀ b₀ l K hres).elim
  · rintro ⟨K, hK⟩
    rw [fmplex1c_eq] at hK
    exact (fmplex1cRec_sound useIgnore strat A₀ b₀ Finset.univ.card rfl
      (stackInv_root A₀ b₀)).2.1 K hK

end Papers.arxiv_2310_00995
