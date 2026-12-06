module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amalee Wilson, Andres Noetzli, Andrew
   Reynolds, Byron Cook, Cesare Tinelli, Clark Barrett, "Partitioning Strategies for Distributed
   SMT Solving", arXiv:2306.05854, https://arxiv.org/abs/2306.05854. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2306_05854.Algorithm
import Mathlib.Tactic.Linarith

/-!
# Evaluation Metrics and Intended-Domain Non-Vacuity Witnesses

This module formalizes:

1. **Section 5 Evaluation Metrics (`main.tex:909-913`)** of *Partitioning Strategies for
   Distributed SMT Solving* (`arXiv:2306.05854`):
   * Simulated parallel solving time `parallelSolveTime` (`main.tex:909`): partitioning time plus
     the maximum partition runtime for unsatisfiable benchmarks, or plus the minimum runtime among
     satisfiable partitions for satisfiable benchmarks.
   * PAR-2 score `par2Score` (`main.tex:911`): sum of runtimes for solved benchmarks plus twice
     the timeout multiplied by the number of unsolved benchmarks (`par2Score_eq_solved_add_penalty`,
     `par2Score_nonneg`, `par2Score_le_max`, `par2Score_strictly_improves_on_solve`).
2. **Concrete non-degenerate intended-domain witnesses** on a genuine two-sorted integer/Boolean
   SMT theory `liaTheory` (over `ℤ` with order predicate `≤` and internal Skolem symbols) and on a
   nontrivial Mathlib `FirstOrder.Language.Structure`:
   * Necessity of solving emitted partitions after partitioning-solver UNSAT (`main.tex:613`,
     `early_unsat_necessity_witness`).
   * All four cubes of the two-atom `CUBE` example (`main.tex:690`, `lia_two_atom_cube_witness`)
     are mutually exclusive, covering, and individually satisfiable.
   * Full `algorithm1Run` executions with internal-symbol filtering for both `CUBE` (`N = 4`) and
     `SCATTER` (`N = 3`, requiring `N - 1 = 2` calls) (`algorithm1_cube_witness`,
     `algorithm1_scatter_witness`).
   * Joint inhabitation of CDCL(`T`) conflict clauses and `PropagatedTrail` with mutually entailing
     variables (`cdcl_conflict_and_trail_witness`), plus a nontrivial Mathlib
     `FirstOrder.Language` specialization witness (`fo_partition_witness`).

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_05854

open Cslib.Logic.PL
open Cslib.Algorithms.Lean.CDCL

/-! ### Section 5 Evaluation Metrics (`main.tex:909-913`) -/

section EvaluationMetrics

/-- Outcome reported by a sequential solver on a single partition (`main.tex:909`). -/
inductive PartitionOutcome where
  /-- The partition was determined satisfiable. -/
  | sat
  /-- The partition was determined unsatisfiable. -/
  | unsat
deriving DecidableEq

/-- Maximum of a list of real numbers (returning `0` on the empty list). -/
def listMax : List ℝ → ℝ
  | [] => 0
  | [x] => x
  | x :: y :: rest => max x (listMax (y :: rest))

/-- Minimum of a list of real numbers (returning `0` on the empty list). -/
def listMin : List ℝ → ℝ
  | [] => 0
  | [x] => x
  | x :: y :: rest => min x (listMin (y :: rest))

@[simp] theorem listMax_nil : listMax [] = 0 := by rfl
@[simp] theorem listMax_singleton (x : ℝ) : listMax [x] = x := by rfl
@[simp] theorem listMax_cons_cons (x y : ℝ) (rest : List ℝ) :
    listMax (x :: y :: rest) = max x (listMax (y :: rest)) := by rfl

@[simp] theorem listMin_nil : listMin [] = 0 := by rfl
@[simp] theorem listMin_singleton (x : ℝ) : listMin [x] = x := by rfl
@[simp] theorem listMin_cons_cons (x y : ℝ) (rest : List ℝ) :
    listMin (x :: y :: rest) = min x (listMin (y :: rest)) := by rfl

theorem le_listMax_of_mem {xs : List ℝ} {x : ℝ} (hx : x ∈ xs) : x ≤ listMax xs := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
      cases rest with
      | nil =>
          simp only [List.mem_singleton] at hx
          subst hx
          simp [listMax]
      | cons b bs =>
          simp only [listMax]
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact le_max_left _ _
          · exact le_trans (ih hmem) (le_max_right _ _)

theorem listMin_le_of_mem {xs : List ℝ} {x : ℝ} (hx : x ∈ xs) : listMin xs ≤ x := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
      cases rest with
      | nil =>
          simp only [List.mem_singleton] at hx
          subst hx
          simp [listMin]
      | cons b bs =>
          simp only [listMin]
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (ih hmem)

theorem listMin_mem {xs : List ℝ} (hne : xs ≠ []) : listMin xs ∈ xs := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons a rest ih =>
      cases rest with
      | nil => simp [listMin]
      | cons b bs =>
          simp only [listMin]
          rcases min_choice a (listMin (b :: bs)) with h | h
          · rw [h]; exact List.mem_cons_self
          · rw [h]; exact List.mem_cons_of_mem a (ih (List.cons_ne_nil b bs))

theorem listMax_nonneg {xs : List ℝ} (hnn : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ listMax xs := by
  cases xs with
  | nil => simp [listMax]
  | cons a rest => exact le_trans (hnn a List.mem_cons_self) (le_listMax_of_mem List.mem_cons_self)

theorem listMin_nonneg {xs : List ℝ} (hnn : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ listMin xs := by
  cases xs with
  | nil => simp [listMin]
  | cons a rest =>
      exact hnn (listMin (a :: rest)) (listMin_mem (List.cons_ne_nil a rest))

/-- Runtimes of all satisfiable partitions in a list of partition results. -/
def satRuntimes (results : List (PartitionOutcome × ℝ)) : List ℝ :=
  (results.filter fun r => decide (r.1 = .sat)).map Prod.snd

/-- Simulated parallel solving time (`main.tex:909`):
* if any partition is satisfiable, `tPart` plus the minimum runtime of the satisfiable partitions;
* otherwise (unsatisfiable benchmark), `tPart` plus the maximum runtime of all partitions. -/
def parallelSolveTime (tPart : ℝ) (results : List (PartitionOutcome × ℝ)) : ℝ :=
  let satTs := satRuntimes results
  if satTs.isEmpty then
    tPart + listMax (results.map Prod.snd)
  else
    tPart + listMin satTs

/-- For an unsatisfiable benchmark (no satisfiable partitions), the simulated parallel solving
time equals partitioning time plus the maximum partition runtime (`main.tex:909`). -/
theorem parallelSolveTime_unsat (tPart : ℝ) {results : List (PartitionOutcome × ℝ)}
    (hunsat : ∀ r ∈ results, r.1 = .unsat) :
    parallelSolveTime tPart results = tPart + listMax (results.map Prod.snd) := by
  have hempty : satRuntimes results = [] := by
    rw [satRuntimes, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro r hr
    simp [hunsat r hr]
  simp [parallelSolveTime, hempty]

/-- For a satisfiable benchmark (at least one satisfiable partition), the simulated parallel
solving time equals partitioning time plus the minimum runtime among satisfiable partitions
(`main.tex:909`). -/
theorem parallelSolveTime_sat (tPart : ℝ) {results : List (PartitionOutcome × ℝ)}
    (hsat : ∃ r ∈ results, r.1 = .sat) :
    parallelSolveTime tPart results = tPart + listMin (satRuntimes results) := by
  rcases hsat with ⟨r, hr, hro⟩
  have hmem : r.2 ∈ satRuntimes results := by
    rw [satRuntimes, List.mem_map]
    exact ⟨r, List.mem_filter.mpr ⟨hr, by simp [hro]⟩, rfl⟩
  have hne : satRuntimes results ≠ [] := List.ne_nil_of_mem hmem
  have hfalse : (satRuntimes results).isEmpty = false := by
    cases h : satRuntimes results with
    | nil => exact False.elim (hne h)
    | cons _ _ => rfl
  simp [parallelSolveTime, hfalse]

/-- Simulated parallel solving time is always bounded above by partitioning time plus the maximum
partition runtime (`main.tex:909`). -/
theorem parallelSolveTime_le_add_max (tPart : ℝ) (results : List (PartitionOutcome × ℝ)) :
    parallelSolveTime tPart results ≤ tPart + listMax (results.map Prod.snd) := by
  unfold parallelSolveTime
  dsimp only
  split_ifs with hempty
  · exact le_rfl
  · have hne : satRuntimes results ≠ [] := by
      intro hnil
      rw [hnil] at hempty
      simp at hempty
    have hminMem : listMin (satRuntimes results) ∈ satRuntimes results := listMin_mem hne
    rw [satRuntimes, List.mem_map] at hminMem
    rcases hminMem with ⟨r, hr, hval⟩
    have hrMem : r ∈ results := (List.mem_filter.mp hr).1
    have hle : r.2 ≤ listMax (results.map Prod.snd) :=
      le_listMax_of_mem (List.mem_map_of_mem hrMem)
    change r.2 = listMin (satRuntimes results) at hval
    linarith

/-- Simulated parallel solving time is at least the partitioning time when partition runtimes are
nonnegative. -/
theorem le_parallelSolveTime (tPart : ℝ) {results : List (PartitionOutcome × ℝ)}
    (hnn : ∀ r ∈ results, 0 ≤ r.2) :
    tPart ≤ parallelSolveTime tPart results := by
  unfold parallelSolveTime
  dsimp only
  split_ifs
  · have hmax : 0 ≤ listMax (results.map Prod.snd) := by
      apply listMax_nonneg
      intro x hx
      rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
      exact hnn r hr
    linarith
  · have hmin : 0 ≤ listMin (satRuntimes results) := by
      apply listMin_nonneg
      intro x hx
      rw [satRuntimes, List.mem_map] at hx
      rcases hx with ⟨r, hr, rfl⟩
      exact hnn r (List.mem_filter.mp hr).1
    linarith

/-- Per-instance PAR-2 contribution: runtime `t` if solved (`some t`), or `2 * timeout` if
unsolved (`none`) (`main.tex:911`). -/
def par2Instance (timeout : ℝ) : Option ℝ → ℝ
  | some t => t
  | none => 2 * timeout

/-- PAR-2 score over a list of benchmark results (`some t` for solved in runtime `t`, `none` for
unsolved / timed out) (`main.tex:911`). -/
def par2Score (timeout : ℝ) (runs : List (Option ℝ)) : ℝ :=
  (runs.map (par2Instance timeout)).sum

@[simp] theorem par2Score_nil (timeout : ℝ) : par2Score timeout [] = 0 := by
  simp [par2Score]

@[simp] theorem par2Score_cons (timeout : ℝ) (r : Option ℝ) (runs : List (Option ℝ)) :
    par2Score timeout (r :: runs) = par2Instance timeout r + par2Score timeout runs := by
  simp [par2Score]

/-- Additivity of PAR-2 score across disjoint benchmark sets. -/
theorem par2Score_append (timeout : ℝ) (runs₁ runs₂ : List (Option ℝ)) :
    par2Score timeout (runs₁ ++ runs₂) = par2Score timeout runs₁ + par2Score timeout runs₂ := by
  simp [par2Score]

/-- **Exact PAR-2 decomposition formula (`main.tex:911`)**:
"The PAR-2 score is the sum of the runtimes for all solved instances plus *twice* the timeout
value multiplied by the number of unsolved instances." -/
theorem par2Score_eq_solved_add_penalty (timeout : ℝ) (runs : List (Option ℝ)) :
    par2Score timeout runs =
      (runs.filterMap id).sum + 2 * timeout * (runs.count none : ℝ) := by
  induction runs with
  | nil => simp [par2Score]
  | cons r rs ih =>
      cases r with
      | none =>
          simp only [par2Score_cons, par2Instance, List.filterMap_cons, id_eq,
            List.count_cons_self, Nat.cast_add, Nat.cast_one, ih]
          linarith
      | some t =>
          simp only [par2Score_cons, par2Instance, List.filterMap_cons, id_eq, List.sum_cons,
            List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte, Nat.add_zero, ih]
          linarith

/-- Nonnegativity of PAR-2 score when the timeout and all solved runtimes are nonnegative. -/
theorem par2Score_nonneg {timeout : ℝ} (ht : 0 ≤ timeout) {runs : List (Option ℝ)}
    (hnn : ∀ t, some t ∈ runs → 0 ≤ t) :
    0 ≤ par2Score timeout runs := by
  induction runs with
  | nil => simp
  | cons r rs ih =>
      rw [par2Score_cons]
      have hrs : 0 ≤ par2Score timeout rs := ih fun t ht' => hnn t (List.mem_cons_of_mem r ht')
      cases r with
      | none =>
          simp only [par2Instance]
          linarith
      | some t =>
          simp only [par2Instance]
          have h0 : 0 ≤ t := hnn t List.mem_cons_self
          linarith

/-- Upper bound on PAR-2 score: at most `2 * timeout * runs.length` when every solved instance
finishes within the timeout. -/
theorem par2Score_le_max {timeout : ℝ} (ht : 0 ≤ timeout) {runs : List (Option ℝ)}
    (hle : ∀ t, some t ∈ runs → t ≤ timeout) :
    par2Score timeout runs ≤ 2 * timeout * (runs.length : ℝ) := by
  induction runs with
  | nil => simp
  | cons r rs ih =>
      rw [par2Score_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hrs := ih fun t ht' => hle t (List.mem_cons_of_mem r ht')
      cases r with
      | none =>
          simp only [par2Instance]
          linarith
      | some t =>
          simp only [par2Instance]
          have hlt : t ≤ timeout := hle t List.mem_cons_self
          linarith

/-- Solving a previously unsolved benchmark in time `t ≤ timeout` strictly improves (reduces) the
PAR-2 score by `2 * timeout - t ≥ timeout` (`main.tex:911`). -/
theorem par2Score_strictly_improves_on_solve {timeout t : ℝ} (htPos : 0 < timeout)
    (htLe : t ≤ timeout) (runs : List (Option ℝ)) :
    par2Score timeout (some t :: runs) + timeout ≤ par2Score timeout (none :: runs) ∧
    par2Score timeout (some t :: runs) < par2Score timeout (none :: runs) := by
  simp only [par2Score_cons, par2Instance]
  constructor <;> linarith

end EvaluationMetrics

/-! ### Concrete Non-Degenerate Intended-Domain Witnesses -/

section ConcreteWitnesses

/-- Function and predicate symbols of a concrete quantifier-free integer arithmetic SMT signature
(`Int` sort + `Bool` sort): constant `0 : Int` and binary relation `≤ : Int × Int → Bool`. -/
inductive LiaFunc : List (Option PUnit.{1}) → Option PUnit.{1} → Type
  /-- The integer constant `0`. -/
  | zero : LiaFunc [] (some PUnit.unit)
  /-- The binary integer ordering predicate `≤`. -/
  | le : LiaFunc [some PUnit.unit, some PUnit.unit] none

/-- Concrete two-sorted SMT signature (`Int` + `Bool`) for intended-domain witnesses. -/
abbrev liaSig : MSSignature.{0, 0} where
  Sorts := PUnit
  Funcs := LiaFunc

/-- Free variables of `liaSig`: `Fin 2` integer variables (`x₀, x₁`) and `Fin 2` Boolean vars. -/
abbrev liaVar : Option PUnit → Type
  | none => Fin 2
  | some _ => Fin 2

/-- Internal solver symbols (e.g., an internal Skolem constant of sort `Int`) not present in
`liaSig`, exercising AST-level filtering (`main.tex:678`). -/
inductive LiaInternal : List (Option PUnit.{1}) → Option PUnit.{1} → Type
  /-- Fresh internal Skolem constant of sort `Int`. -/
  | skolem : LiaInternal [] (some PUnit.unit)

/-- Standard integer interpretation of `liaSig` determined by integer variable assignment `vx`
and Boolean variable assignment `vb`. -/
noncomputable def liaInterp (vx : Fin 2 → ℤ) (vb : Fin 2 → Bool) :
    MSInterp.{0, 0, 0, 0} liaSig liaVar where
  domain _ := ℤ
  nonempty _ := ⟨0⟩
  interpFunc := fun {args} {ret} f xs =>
    match f with
    | .zero => (0 : ℤ)
    | .le =>
        let a : ℤ := xs ⟨0, by decide⟩
        let b : ℤ := xs ⟨1, by decide⟩
        ULift.up (decide (a ≤ b))
  varVal := fun {s} x =>
    match s, x with
    | none, b => ULift.up (vb b)
    | some _, i => vx i

/-- Concrete SMT theory `T_LIA` consisting of all standard integer interpretations `liaInterp`. -/
def liaTheory : MSTheory.{0, 0, 0, 0} liaSig liaVar where
  models := { I | ∃ vx vb, I = liaInterp vx vb }

/-- The integer term `0` in `liaSig`. -/
def liaZero : MSTerm liaSig liaVar [] (some PUnit.unit) :=
  MSTerm.func LiaFunc.zero (fun i => Fin.elim0 i)

/-- The integer variable term `xᵢ` (`i : Fin 2`) in `liaSig`. -/
def liaIntVar (i : Fin 2) : MSTerm liaSig liaVar [] (some PUnit.unit) :=
  MSTerm.fvar (S := liaSig) (V := liaVar) (Γ := []) (s := some PUnit.unit) i

/-- The atomic arithmetic formula `0 ≤ xᵢ` (`i : Fin 2`). -/
def liaNonnegFormula (i : Fin 2) : MSFormula liaSig liaVar :=
  MSTerm.func LiaFunc.le (fun j => match j with
    | ⟨0, _⟩ => liaZero
    | ⟨1, _⟩ => liaIntVar i)

/-- Bundled atom `0 ≤ xᵢ` (`i : Fin 2`). -/
def liaNonnegAtom (i : Fin 2) : MSAtom liaSig liaVar where
  formula := liaNonnegFormula i
  isAtom := by
    rw [liaNonnegFormula, MSTerm.isAtom_func_iff]
    rintro ⟨k, hk⟩
    match k with
    | 0 =>
        rw [liaZero, MSTerm.noBoolTerm_func_iff]
        intro m
        exact Fin.elim0 m
    | 1 =>
        exact MSTerm.noBoolTerm_fvar (S := liaSig) (V := liaVar) (s := PUnit.unit) i

private theorem satisfies_liaNonnegFormula (vx : Fin 2 → ℤ) (vb : Fin 2 → Bool) (i : Fin 2) :
    Satisfies (liaInterp vx vb) (liaNonnegFormula i) ↔ (0 : ℤ) ≤ vx i := by
  simp only [liaNonnegFormula, satisfies_func, liaInterp, evalTerm_func, evalTerm_fvar, liaZero,
    liaIntVar, decide_eq_true_eq]
  rfl

/-- **Necessity witness for early UNSAT after emitting partitions (`main.tex:613`)**:
there exist a genuine SMT theory `liaTheory`, a satisfiable formula `φ` (`0 ≤ x₀`), and an
emitted partitioning formula `p₁` (`0 ≤ x₀`) such that the partitioning solver's blocked formula
`φ ∧ ¬p₁` is unsatisfiable while `φ` itself is satisfiable. This witnesses why emitted partitions
must still be solved when the partitioning solver returns UNSAT after adding blocking lemmas. -/
theorem early_unsat_necessity_witness :
    Unsatisfiable liaTheory (blockedFormula (liaNonnegFormula 0) [liaNonnegFormula 0]) ∧
    Satisfiable liaTheory (liaNonnegFormula 0) := by
  constructor
  · rw [unsatisfiable_iff]
    intro I _ hsat
    rcases (satisfies_blockedFormula_iff I _ _).mp hsat with ⟨hφ, hblock⟩
    exact hblock (liaNonnegFormula 0) List.mem_cons_self hφ
  · rw [satisfiable_iff]
    refine ⟨liaInterp (fun _ => 1) (fun _ => false), ⟨fun _ => 1, fun _ => false, rfl⟩, ?_⟩
    rw [satisfies_liaNonnegFormula]
    omega

/-- **Concrete two-atom Cube-and-Conquer witness (`main.tex:690`)**:
over `liaTheory` with the two arithmetic atoms `0 ≤ x₀` and `0 ≤ x₁`, the `CUBE` strategy emits
4 mutually exclusive, exhaustive partitioning formulas, and every one of the 4 cubes is
individually satisfiable (by `(1, 1)`, `(1, -1)`, `(-1, 1)`, `(-1, -1)` in `ℤ²`). -/
theorem lia_two_atom_cube_witness :
    let ps := cubePartitionFormulas [liaNonnegAtom 0, liaNonnegAtom 1]
    ps.length = 4 ∧
    IsExactPartition liaTheory ps ∧
    ∀ p ∈ ps, Satisfiable liaTheory p := by
  refine ⟨by simp, cubePartitionFormulas_isExactPartition liaTheory _, ?_⟩
  intro p hp
  rw [cubePartitionFormulas_two_atoms] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · rw [satisfiable_iff]
    refine ⟨liaInterp ![1, 1] (fun _ => false), ⟨![1, 1], fun _ => false, rfl⟩, ?_⟩
    simp only [cubeToFormula_cons, cubeToFormula_nil, litToFormula_true, satisfies_and,
      satisfies_verum, and_true, liaNonnegAtom, satisfies_liaNonnegFormula]
    decide
  · rw [satisfiable_iff]
    refine ⟨liaInterp ![1, -1] (fun _ => false), ⟨![1, -1], fun _ => false, rfl⟩, ?_⟩
    simp only [cubeToFormula_cons, cubeToFormula_nil, litToFormula_true, litToFormula_false,
      satisfies_and, satisfies_not, satisfies_verum, and_true, liaNonnegAtom,
      satisfies_liaNonnegFormula]
    decide
  · rw [satisfiable_iff]
    refine ⟨liaInterp ![-1, 1] (fun _ => false), ⟨![-1, 1], fun _ => false, rfl⟩, ?_⟩
    simp only [cubeToFormula_cons, cubeToFormula_nil, litToFormula_true, litToFormula_false,
      satisfies_and, satisfies_not, satisfies_verum, and_true, liaNonnegAtom,
      satisfies_liaNonnegFormula]
    decide
  · rw [satisfiable_iff]
    refine ⟨liaInterp ![-1, -1] (fun _ => false), ⟨![-1, -1], fun _ => false, rfl⟩, ?_⟩
    simp only [cubeToFormula_cons, cubeToFormula_nil, litToFormula_false, satisfies_and,
      satisfies_not, satisfies_verum, and_true, liaNonnegAtom, satisfies_liaNonnegFormula]
    decide

/-- Extended atom `0 ≤ skolem` containing an internal solver symbol (`LiaInternal.skolem`),
which must be filtered out by `collectAtoms` (`main.tex:678`). -/
def liaInternalAtom : MSAtom (liaSig.addInternal LiaInternal) liaVar where
  formula :=
    MSTerm.func (Sum.inl LiaFunc.le) (fun j => match j with
      | ⟨0, _⟩ => MSTerm.func (Sum.inl LiaFunc.zero) (fun i => Fin.elim0 i)
      | ⟨1, _⟩ => MSTerm.func (Sum.inr LiaInternal.skolem) (fun i => Fin.elim0 i))
  isAtom := by
    rw [MSTerm.isAtom_func_iff]
    rintro ⟨k, hk⟩
    match k with
    | 0 =>
        rw [MSTerm.noBoolTerm_func_iff]
        intro m
        exact Fin.elim0 m
    | 1 =>
        rw [MSTerm.noBoolTerm_func_iff]
        intro m
        exact Fin.elim0 m

/-- Embed an original `liaSig` atom into `liaSig.addInternal LiaInternal`. -/
def embedLiaNonnegAtom (i : Fin 2) : MSAtom (liaSig.addInternal LiaInternal) liaVar :=
  embedAtom (IntFuncs := LiaInternal) (liaNonnegAtom i)

/-- Concrete solver snapshot on `liaSig.addInternal LiaInternal` where variable `0` is an
internal Skolem atom (filtered out) and variables `1, 2` are the original arithmetic atoms
`0 ≤ x₀` and `0 ≤ x₁`. -/
def liaWitnessSnapshot (t : NNReal) : SolverSnapshot liaSig LiaInternal liaVar where
  atomOfVar := fun
    | 0 => liaInternalAtom
    | 1 => embedLiaNonnegAtom 0
    | _ => embedLiaNonnegAtom 1
  activity := { score := #[100, 50, 20], inc := 1 }
  heapOrder := { heap := #[0, 1, 2], pos := #[0, 1, 2] }
  trail := [⟨(2, true), true⟩, ⟨(1, true), true⟩, ⟨(0, true), true⟩]
  clClauses := [[(0, true), (1, false)], [(1, true), (2, true)]]
  randOrder := [0, 1, 2]
  elapsedTime := t
  polarities := fun _ => true

private theorem tryRestrictAtom_liaInternalAtom :
    tryRestrictAtom (S := liaSig) (IntFuncs := LiaInternal) liaInternalAtom = none := by
  apply tryRestrictAtom_eq_none_of_term_eq_none
  apply tryRestrictTerm_func_inl_none_of_arg (S := liaSig) (IntFuncs := LiaInternal)
    LiaFunc.le _ (⟨1, by decide⟩ : Fin [some PUnit.unit, some PUnit.unit].length)
  exact tryRestrictTerm_func_inr (S := liaSig) (IntFuncs := LiaInternal) LiaInternal.skolem _

private theorem tryRestrictAtom_embedLiaNonnegAtom (i : Fin 2) :
    tryRestrictAtom (S := liaSig) (IntFuncs := LiaInternal) (embedLiaNonnegAtom i) =
      some (liaNonnegAtom i) :=
  tryRestrictAtom_embedAtom (liaNonnegAtom i)

/-- **Algorithm 1 `CUBE` joint non-vacuity and filtering witness (`main.tex:624-646`, `678`,
`688`)**: running Algorithm 1 with `N = 4`, `cubeSize = 2`, `HEAP`/`SPEC`/`CUBE`/`CHECK` filters
out the highest-activity internal Skolem atom (variable `0`), selects the two original arithmetic
atoms, terminates in 1 call (`done = true`), and gives an exact 4-way partition of `liaTheory`. -/
theorem algorithm1_cube_witness :
    let cfg : PartitionConfig :=
      { numPartitions := 4, cubeSize := 2, atomSource := .heap, atomSelHeur := .spec,
        ptype := .cube, t1 := 1, t2 := 5, tHeur := .check }
    let st := algorithm1Run cfg [liaWitnessSnapshot 10]
    st.done = true ∧
    st.emitted.length = 4 ∧
    IsExactPartition liaTheory st.emitted := by
  intro cfg st
  have hcol : collectAtoms .heap .spec (liaWitnessSnapshot 10) =
      [(liaNonnegAtom 0, true), (liaNonnegAtom 1, true)] := by
    have hvars : collectVars .heap .spec (liaWitnessSnapshot 10) = [0, 1, 2] := by
      rw [collectVars_heap_spec, heapSpecVars_eq_of_sorted]
      · rfl
      · decide
    rw [collectAtoms_eq_of_vars hvars]
    simp only [List.filterMap_cons, List.filterMap_nil, liaWitnessSnapshot,
      tryRestrictAtom_liaInternalAtom, tryRestrictAtom_embedLiaNonnegAtom, Option.map_none,
      Option.map_some]
  have hstep : algorithm1Step cfg PartitionState.init (liaWitnessSnapshot 10) =
      ({ (PartitionState.init : PartitionState liaSig liaVar) with
          checks := 1
          emitted := cubePartitionFormulas
            (([(liaNonnegAtom 0, true), (liaNonnegAtom 1, true)].take 2).map Prod.fst)
          lastPartTick := some 1
          done := true }, true) := by
    simpa only [cfg, hcol, PartitionState.init_checks, PartitionState.init_lastPartTick,
      currentTick_check, Nat.cast_one, zero_add] using
      algorithm1Step_emit_cube (cfg := cfg) (st := PartitionState.init)
        (snap := liaWitnessSnapshot 10) PartitionState.init_done rfl
        (by simp [cfg]) (by simp [cfg, hcol])
  have hdone : st.done = true := by
    simp only [st, algorithm1Run_cons, algorithm1RunFrom_nil, hstep]
  refine ⟨hdone, ?_, ?_⟩
  · exact algorithm1_done_cube_count (by decide) rfl [liaWitnessSnapshot 10] hdone
  · exact algorithm1_done_isExactPartition liaTheory (by decide) [liaWitnessSnapshot 10] hdone

/-- **Algorithm 1 `SCATTER` joint non-vacuity and sharp `N - 1` call witness (`main.tex:624-646`,
`694-701`)**: for `N = 3`, `cubeSize = 1`, `DECISION`/`SPEC`/`SCATTER`/`CHECK`, Algorithm 1 is not
yet finished after 1 call (`done = false`, `emitted.length = 1`), finishes after 2 = `N - 1` calls
(`done = true`, `emitted.length = 3`), and produces an exact 3-way partition of `liaTheory`. -/
theorem algorithm1_scatter_witness :
    let cfg : PartitionConfig :=
      { numPartitions := 3, cubeSize := 1, atomSource := .decision, atomSelHeur := .spec,
        ptype := .scatter, t1 := 1, t2 := 1, tHeur := .check }
    let st1 := algorithm1Run cfg [liaWitnessSnapshot 10]
    let st2 := algorithm1Run cfg [liaWitnessSnapshot 10, liaWitnessSnapshot 20]
    st1.done = false ∧ st1.emitted.length = 1 ∧
    st2.done = true ∧ st2.emitted.length = 3 ∧
    IsExactPartition liaTheory st2.emitted := by
  intro cfg st1 st2
  have hcol : ∀ t, collectAtoms .decision .spec (liaWitnessSnapshot t) =
      [(liaNonnegAtom 0, true), (liaNonnegAtom 1, true)] := by
    intro t
    have hvars : collectVars .decision .spec (liaWitnessSnapshot t) = [0, 1, 2] := by
      rw [collectVars_decision_spec, decisionSpecVars_eq_reverse_decisionVars]
      simp only [liaWitnessSnapshot, decisionVars_cons_decision, decisionVars_nil]
      rfl
    rw [collectAtoms_eq_of_vars hvars]
    simp only [List.filterMap_cons, List.filterMap_nil, liaWitnessSnapshot,
      tryRestrictAtom_liaInternalAtom, tryRestrictAtom_embedLiaNonnegAtom, Option.map_none,
      Option.map_some]
  have hstep1 := algorithm1Step_emit_scatter_cont (cfg := cfg) (st := PartitionState.init)
    (snap := liaWitnessSnapshot 10) PartitionState.init_done rfl (by simp [cfg])
    (by simp [cfg, hcol]) (by simp [cfg])
  have hst1_eq : st1 = (algorithm1Step cfg PartitionState.init (liaWitnessSnapshot 10)).1 := by
    simp only [st1, algorithm1Run_cons, algorithm1RunFrom_nil]
  have hst1_done : st1.done = false := by
    rw [hst1_eq, hstep1]
  have hst1_len : st1.emitted.length = 1 := by
    rw [hst1_eq, hstep1]
    simp
  have hst1_checks : st1.checks = 1 := by
    rw [hst1_eq, hstep1]
    simp
  have hst1_tick : st1.lastPartTick = some 1 := by
    rw [hst1_eq, hstep1]
    simp [cfg]
  have hst1_used : st1.usedCubes.length = 1 := by
    rw [hst1_eq, hstep1]
    simp
  have hstep2 := algorithm1Step_emit_scatter_done (cfg := cfg) (st := st1)
    (snap := liaWitnessSnapshot 20) hst1_done rfl
    (by
      simp only [cfg, hst1_checks, hst1_tick, isTimeToPartition_some_eq_true, currentTick_check]
      norm_cast)
    (by simp [cfg, hcol])
    (by simp [cfg, hst1_used])
  have hst2_done : st2.done = true := by
    have hst2_eq : st2 = (algorithm1Step cfg st1 (liaWitnessSnapshot 20)).1 := by
      simp only [st2, algorithm1Run_cons, algorithm1RunFrom_cons, algorithm1RunFrom_nil, hst1_eq]
    rw [hst2_eq, hstep2]
  refine ⟨hst1_done, hst1_len, hst2_done, ?_, ?_⟩
  · exact algorithm1_done_scatter_count (by decide) rfl
      [liaWitnessSnapshot 10, liaWitnessSnapshot 20] hst2_done
  · exact algorithm1_done_isExactPartition liaTheory (by decide)
      [liaWitnessSnapshot 10, liaWitnessSnapshot 20] hst2_done

/-- **Algorithm 1 fractional-second `TIME` witness (`main.tex:632`, `731-733`)**:
exercising nonnegative real timing parameters (`t1 = 0`, `t2 = 0.1` seconds) with `tHeur = .time`
for `SCATTER` (`N = 3`), completing after two snapshots at `t = 0` and `t = 0.1` seconds. -/
theorem algorithm1_scatter_fractional_time_witness :
    let cfg : PartitionConfig :=
      { numPartitions := 3, cubeSize := 1, atomSource := .decision, atomSelHeur := .spec,
        ptype := .scatter, t1 := 0, t2 := (0.1 : NNReal), tHeur := .time }
    let st := algorithm1Run cfg [liaWitnessSnapshot 0, liaWitnessSnapshot (0.1 : NNReal)]
    st.done = true ∧
    st.emitted.length = 3 ∧
    IsExactPartition liaTheory st.emitted := by
  intro cfg st
  have hcol : ∀ t, collectAtoms .decision .spec (liaWitnessSnapshot t) =
      [(liaNonnegAtom 0, true), (liaNonnegAtom 1, true)] := by
    intro t
    have hvars : collectVars .decision .spec (liaWitnessSnapshot t) = [0, 1, 2] := by
      rw [collectVars_decision_spec, decisionSpecVars_eq_reverse_decisionVars]
      simp only [liaWitnessSnapshot, decisionVars_cons_decision, decisionVars_nil]
      rfl
    rw [collectAtoms_eq_of_vars hvars]
    simp only [List.filterMap_cons, List.filterMap_nil, liaWitnessSnapshot,
      tryRestrictAtom_liaInternalAtom, tryRestrictAtom_embedLiaNonnegAtom, Option.map_none,
      Option.map_some]
  have hstep1 := algorithm1Step_emit_scatter_cont (cfg := cfg) (st := PartitionState.init)
    (snap := liaWitnessSnapshot 0) PartitionState.init_done rfl (by simp [cfg])
    (by simp [cfg, hcol]) (by simp [cfg])
  let st1 := (algorithm1Step cfg PartitionState.init (liaWitnessSnapshot 0)).1
  have hst1_done : st1.done = false := by
    dsimp only [st1]
    rw [hstep1]
  have hst1_tick : st1.lastPartTick = some 0 := by
    dsimp only [st1]
    rw [hstep1]
    simp [cfg, liaWitnessSnapshot]
  have hst1_used : st1.usedCubes.length = 1 := by
    dsimp only [st1]
    rw [hstep1]
    simp
  have hstep2 := algorithm1Step_emit_scatter_done (cfg := cfg) (st := st1)
    (snap := liaWitnessSnapshot (0.1 : NNReal)) hst1_done rfl
    (by
      simp only [cfg, hst1_tick, isTimeToPartition_some_eq_true, currentTick_time,
        liaWitnessSnapshot, zero_add, le_refl])
    (by simp [cfg, hcol])
    (by simp [cfg, hst1_used])
  have hdone : st.done = true := by
    have hst_eq : st = (algorithm1Step cfg st1 (liaWitnessSnapshot (0.1 : NNReal))).1 := by
      simp only [st, st1, algorithm1Run_cons, algorithm1RunFrom_cons, algorithm1RunFrom_nil]
    rw [hst_eq, hstep2]
  refine ⟨hdone, ?_, ?_⟩
  · exact algorithm1_done_scatter_count (by decide) rfl
      [liaWitnessSnapshot 0, liaWitnessSnapshot (0.1 : NNReal)] hdone
  · exact algorithm1_done_isExactPartition liaTheory (by decide)
      [liaWitnessSnapshot 0, liaWitnessSnapshot (0.1 : NNReal)] hdone

/-- **CDCL(`T`) conflict-clause and decision-trail joint non-vacuity witness (`main.tex:484`,
`664`)**: on `liaTheory` with mutually entailing variables `0 ≠ 1` (both mapped to `0 ≤ x₀`),
there is a concrete `PropagatedTrail` and a concrete `T`-valid `IsConflictClause` falsified by a
trail, witnessing non-vacuity of `conflictClause_trail_inconsistent` and
`mutuallyEntailing_not_both_decisions`. -/
theorem cdcl_conflict_and_trail_witness :
    let atomOfVar : ℕ → MSAtom liaSig liaVar := fun
      | 0 => liaNonnegAtom 0
      | 1 => liaNonnegAtom 0
      | _ => liaNonnegAtom 1
    let M : Trail := [⟨(1, true), false⟩, ⟨(0, true), true⟩]
    let badM : Trail := [⟨(0, false), true⟩, ⟨(0, true), true⟩]
    let conflict : Clause ℕ := [(0, true), (0, false)]
    PropagatedTrail liaTheory atomOfVar M ∧
    MutuallyEntail liaTheory atomOfVar 0 1 ∧
    IsConflictClause liaTheory atomOfVar badM conflict := by
  intro atomOfVar M badM conflict
  refine ⟨?_, ?_, ?_⟩
  · refine PropagatedTrail.propagate (1, true) ?_
    refine PropagatedTrail.decide (0, true) PropagatedTrail.nil ?_ ?_
    · simp [Trail.vars]
    · intro v hv; simp [Trail.vars] at hv
  · exact (mutuallyEntail_iff liaTheory).mpr (equiv_refl liaTheory (liaNonnegAtom 0).formula)
  · rw [isConflictClause_iff]
    refine ⟨?_, ?_⟩
    · rw [valid_iff]
      intro I _
      rw [satisfies_clauseToFormula, Clause.eval_relabel, Clause.eval_eq_true_iff]
      cases h : (boolAbstraction I ∘ atomOfVar) 0
      · exact ⟨(0, false), by simp [conflict], h⟩
      · exact ⟨(0, true), by simp [conflict], h⟩
    · intro l hl
      simp only [conflict, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp [Trail.lits, badM, Std.Sat.Literal.negate]

/-- **Mathlib `FirstOrder.Language` specialization witness**: on a nontrivial two-element structure
`Bool` for `FirstOrder.Language.empty`, `ofFOTheory` satisfies the embedded sentence
`∃ x, ∃ y, ¬(x = y)` and `ofFOTheory_cubePartition_satisfiable_iff` is non-vacuously inhabited. -/
theorem fo_partition_witness :
    let φ : FirstOrder.Language.empty.Sentence :=
      FirstOrder.Language.BoundedFormula.ex
        (FirstOrder.Language.BoundedFormula.ex
          (FirstOrder.Language.Term.bdEqual
            (FirstOrder.Language.Term.var (Sum.inr 0))
            (FirstOrder.Language.Term.var (Sum.inr 1))).not)
    Satisfiable (ofFOTheory.{0, 0, 0} (∅ : FirstOrder.Language.empty.Theory)) (ofFOFormula φ) := by
  intro φ
  rw [satisfiable_ofFOTheory_iff]
  refine ⟨Bool, ⟨false⟩, FirstOrder.Language.emptyStructure, ?_, ?_⟩
  · simp [FirstOrder.Language.Theory.model_iff]
  · simp only [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize, φ,
      FirstOrder.Language.BoundedFormula.realize_ex,
      FirstOrder.Language.BoundedFormula.realize_not,
      FirstOrder.Language.BoundedFormula.realize_bdEqual,
      FirstOrder.Language.Term.realize_var, Sum.elim_inr]
    exact ⟨false, true, by decide⟩

end ConcreteWitnesses

end Papers.arxiv_2306_05854
