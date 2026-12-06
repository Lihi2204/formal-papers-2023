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

public import Papers.arxiv_2306_05854.Syntax
import Mathlib.Data.Nat.Find

/-!
# Parallel SMT Partitioning: Cube-and-Conquer, Scattering, and Blocking Lemmas

This module formalizes the mathematical properties of divide-and-conquer parallel SMT partitioning
from Sections 2 and 4 (`main.tex:495-509`, `main.tex:606-613`, `main.tex:684-701`) of
*Partitioning Strategies for Distributed SMT Solving* (`arXiv:2306.05854`):

* **General subproblem & partition soundness** (`main.tex:497-505`): equisatisfiability soundness
  (`subproblem_satisfiable_of_mem`, `subproblem_unsatisfiable_of_forall`), partition disjointness
  (`IsDisjointFor`, `IsPairwiseDisjoint`), covering (`IsCovering`), and exact partitioning
  (`isExactPartition_iff_existsUnique`).
* **Cube-and-Conquer partitioning** (`main.tex:505`, `main.tex:687-691`): indexed (`cubeOfSign`)
  and list-based (`allCubes`, `cubePartitionFormulas`) constructions yielding `2 ^ n` mutually
  exclusive, exhaustive cubes, plus the explicit two-atom example of `main.tex:690`.
* **Scattering partitioning** (`main.tex:508`, `main.tex:694-701`): dynamic non-cube partitioning
  formulas `scatterEmitted` / `scatterPartitionFormulas` for arbitrary cube sequences of arbitrary
  (possibly varying) cube sizes, with proofs of pairwise disjointness, exhaustiveness,
  equisatisfiability, and the blocking-lemma equivalence
  $\bigwedge_{i=1}^k \neg p_i \equiv \bigwedge_{i=1}^k \neg C_i$ (`main.tex:606`, `main.tex:696`).
* **Partitioning-solver early termination soundness** (`main.tex:611-613`): SAT early termination,
  UNSAT before any partitions, and UNSAT after emitting partitions reducing satisfiability to the
  emitted partitions.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_05854

open Cslib.Logic.PL

universe u v w r

section GeneralPartitioning

variable {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w}
variable (T : MSTheory.{u, v, w, r} S V)

/-- A partition (subproblem) formed by conjoining a partitioning formula `p` to the original
formula `φ` (`main.tex:501`). -/
def partition (φ p : MSFormula S V) : MSFormula S V :=
  φ.and p

/-- List of subproblems `[φ ∧ p₁, ..., φ ∧ pₙ]` produced by a list of partitioning formulas
(`main.tex:501`). -/
def makeSubproblems (φ : MSFormula S V) (ps : List (MSFormula S V)) : List (MSFormula S V) :=
  ps.map (partition φ)

@[simp] theorem makeSubproblems_length (φ : MSFormula S V) (ps : List (MSFormula S V)) :
    (makeSubproblems φ ps).length = ps.length := by
  simp [makeSubproblems]

/-- Disjunction equisatisfiability reduces satisfiability of `φ` to satisfiability of at least one
subproblem (`main.tex:497`). -/
theorem subproblem_equisat_satisfiable_iff {φ : MSFormula S V} {subproblems : List (MSFormula S V)}
    (heq : Equisatisfiable T φ (disjFormulas subproblems)) :
    Satisfiable T φ ↔ ∃ ψ ∈ subproblems, Satisfiable T ψ := by
  rw [(equisatisfiable_iff T).mp heq]
  constructor
  · intro hsat
    rcases (satisfiable_iff T).mp hsat with ⟨I, hI, hdisj⟩
    rcases satisfies_disjFormulas.mp hdisj with ⟨ψ, hψ, hIψ⟩
    exact ⟨ψ, hψ, (satisfiable_iff T).mpr ⟨I, hI, hIψ⟩⟩
  · rintro ⟨ψ, hψ, hsat⟩
    rcases (satisfiable_iff T).mp hsat with ⟨I, hI, hIψ⟩
    exact (satisfiable_iff T).mpr ⟨I, hI, satisfies_disjFormulas.mpr ⟨ψ, hψ, hIψ⟩⟩

/-- If the disjunction of subproblems is equisatisfiable with `φ` and any subproblem is satisfiable,
then `φ` is satisfiable (`main.tex:497`). -/
theorem subproblem_satisfiable_of_mem {φ : MSFormula S V} {subproblems : List (MSFormula S V)}
    (heq : Equisatisfiable T φ (disjFormulas subproblems))
    {ψ : MSFormula S V} (hψ : ψ ∈ subproblems) (hsat : Satisfiable T ψ) :
    Satisfiable T φ :=
  (subproblem_equisat_satisfiable_iff T heq).mpr ⟨ψ, hψ, hsat⟩

/-- If the disjunction of subproblems is equisatisfiable with `φ` and every subproblem is
unsatisfiable, then `φ` is unsatisfiable (`main.tex:497`). -/
theorem subproblem_unsatisfiable_of_forall {φ : MSFormula S V} {subproblems : List (MSFormula S V)}
    (heq : Equisatisfiable T φ (disjFormulas subproblems))
    (hunsat : ∀ ψ ∈ subproblems, Unsatisfiable T ψ) :
    Unsatisfiable T φ := by
  rw [unsatisfiable_iff_not_satisfiable, subproblem_equisat_satisfiable_iff T heq]
  rintro ⟨ψ, hψ, hsat⟩
  exact (unsatisfiable_iff_not_satisfiable T).mp (hunsat ψ hψ) hsat

/-- Disjointness of partitions `φ ∧ pᵢ` relative to `φ` modulo `T`: for all distinct indices
`i ≠ j`, `φ ∧ pᵢ ∧ pⱼ` is `T`-unsatisfiable (`main.tex:505`). -/
def IsDisjointFor (φ : MSFormula S V) (ps : List (MSFormula S V)) : Prop :=
  ∀ i j : Fin ps.length, i ≠ j → Unsatisfiable T ((φ.and (ps.get i)).and (ps.get j))

/-- Formula-independent pairwise disjointness of partitioning formulas modulo `T`: for all distinct
indices `i ≠ j`, `pᵢ ∧ pⱼ` is `T`-unsatisfiable (`main.tex:508`, `main.tex:688`). -/
def IsPairwiseDisjoint (ps : List (MSFormula S V)) : Prop :=
  ∀ i j : Fin ps.length, i ≠ j → Unsatisfiable T ((ps.get i).and (ps.get j))

/-- Exhaustiveness (covering) of partitioning formulas modulo `T`: `⋁ᵢ pᵢ` is `T`-valid. -/
def IsCovering (ps : List (MSFormula S V)) : Prop :=
  Valid T (disjFormulas ps)

/-- Exact partition modulo `T`: covering and pairwise disjoint. -/
def IsExactPartition (ps : List (MSFormula S V)) : Prop :=
  IsCovering T ps ∧ IsPairwiseDisjoint T ps

theorem IsExactPartition.isCovering {ps : List (MSFormula S V)}
    (h : IsExactPartition T ps) : IsCovering T ps :=
  h.1

theorem IsExactPartition.isPairwiseDisjoint {ps : List (MSFormula S V)}
    (h : IsExactPartition T ps) : IsPairwiseDisjoint T ps :=
  h.2

theorem IsPairwiseDisjoint.isDisjointFor {φ : MSFormula S V} {ps : List (MSFormula S V)}
    (hdisj : IsPairwiseDisjoint T ps) : IsDisjointFor T φ ps := by
  intro i j hij
  rw [unsatisfiable_iff]
  intro I hI hsat
  simp only [satisfies_and] at hsat
  exact (unsatisfiable_iff T).mp (hdisj i j hij) I hI (satisfies_and.mpr ⟨hsat.1.2, hsat.2⟩)

/-- A list of partitioning formulas forms an exact partition modulo `T` if and only if every
`T`-interpretation satisfies a unique partitioning formula. -/
theorem isExactPartition_iff_existsUnique {ps : List (MSFormula S V)} :
    IsExactPartition T ps ↔ ∀ I ∈ T.models, ∃! i : Fin ps.length, Satisfies I (ps.get i) := by
  constructor
  · rintro ⟨hcov, hdisj⟩ I hI
    have hdisjSat : Satisfies I (disjFormulas ps) := (valid_iff T).mp hcov I hI
    rcases satisfies_disjFormulas.mp hdisjSat with ⟨p, hp, hsat⟩
    rcases List.mem_iff_get.mp hp with ⟨i, rfl⟩
    refine ⟨i, hsat, fun j hj => ?_⟩
    by_contra hne
    exact (unsatisfiable_iff T).mp (hdisj j i hne) I hI (satisfies_and.mpr ⟨hj, hsat⟩)
  · intro huniq
    refine ⟨?_, ?_⟩
    · rw [IsCovering, valid_iff]
      intro I hI
      rcases huniq I hI with ⟨i, hi, _⟩
      exact satisfies_disjFormulas.mpr ⟨ps.get i, List.get_mem ps i, hi⟩
    · intro i j hij
      rw [unsatisfiable_iff]
      intro I hI hsat
      rcases satisfies_and.mp hsat with ⟨hi, hj⟩
      rcases huniq I hI with ⟨k, _, hk⟩
      exact hij ((hk i hi).trans (hk j hj).symm)

/-- Covering partitioning formulas preserve equivalence with the disjunction of subproblems
`⋁ᵢ (φ ∧ pᵢ)`. -/
theorem IsCovering.equiv_disj_subproblems {φ : MSFormula S V} {ps : List (MSFormula S V)}
    (hcov : IsCovering T ps) :
    Equiv T φ (disjFormulas (makeSubproblems φ ps)) := by
  rw [equiv_iff]
  intro I hI
  rw [satisfies_disjFormulas]
  constructor
  · intro hφ
    have hdisj := (valid_iff T).mp hcov I hI
    rcases satisfies_disjFormulas.mp hdisj with ⟨p, hp, hpSat⟩
    exact ⟨partition φ p, List.mem_map_of_mem hp, satisfies_and.mpr ⟨hφ, hpSat⟩⟩
  · rintro ⟨ψ, hψ, hsat⟩
    rcases List.mem_map.mp hψ with ⟨p, _, rfl⟩
    exact (satisfies_and.mp hsat).1

/-- Covering partitioning formulas yield exact equisatisfiability for parallel solving
(`main.tex:497`, `main.tex:501`). -/
theorem IsCovering.satisfiable_iff {φ : MSFormula S V} {ps : List (MSFormula S V)}
    (hcov : IsCovering T ps) :
    Satisfiable T φ ↔ ∃ p ∈ ps, Satisfiable T (φ.and p) := by
  have heq := equiv_imp_equisatisfiable T (hcov.equiv_disj_subproblems (φ := φ))
  rw [subproblem_equisat_satisfiable_iff T heq]
  constructor
  · rintro ⟨ψ, hψ, hsat⟩
    rcases List.mem_map.mp hψ with ⟨p, hp, rfl⟩
    exact ⟨p, hp, hsat⟩
  · rintro ⟨p, hp, hsat⟩
    exact ⟨partition φ p, List.mem_map_of_mem hp, hsat⟩

/-- Covering partitioning formulas yield exact equivalence for unsatisfiability (`main.tex:497`). -/
theorem IsCovering.unsatisfiable_iff {φ : MSFormula S V} {ps : List (MSFormula S V)}
    (hcov : IsCovering T ps) :
    Unsatisfiable T φ ↔ ∀ p ∈ ps, Unsatisfiable T (φ.and p) := by
  rw [unsatisfiable_iff_not_satisfiable, hcov.satisfiable_iff]
  simp only [unsatisfiable_iff_not_satisfiable, not_exists, not_and]

end GeneralPartitioning

/-! ### Cube-and-Conquer Partitioning (`main.tex:505`, `main.tex:687-691`) -/

section CubeAndConquer

variable {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w}

/-- The cube over `n` atoms determined by polarity assignment `b : Fin n → Bool`, constructed
directly as a `Cslib.Logic.PL.Term` (`main.tex:505`, `main.tex:688`). -/
def cubeOfSign {n : ℕ} (atoms : Fin n → MSAtom S V) (b : Fin n → Bool) : MSCube S V :=
  List.ofFn fun i => (atoms i, b i)

theorem satisfies_cubeOfSign_iff {n : ℕ} (I : MSInterp.{u, v, w, r} S V)
    (atoms : Fin n → MSAtom S V) (b : Fin n → Bool) :
    Satisfies I (cubeToFormula (cubeOfSign atoms b)) ↔
      ∀ i : Fin n, boolAbstraction I (atoms i) = b i := by
  rw [satisfies_cubeToFormula, Term.eval_eq_true_iff, cubeOfSign]
  constructor
  · intro h i
    exact h (atoms i, b i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · intro h l hl
    rcases List.mem_ofFn.mp hl with ⟨i, rfl⟩
    exact h i

/-- Every interpretation satisfies a unique cube among the `2 ^ n` sign-assignment cubes
(`main.tex:505`, `main.tex:688`). -/
theorem cubeOfSign_existsUnique {n : ℕ} (I : MSInterp.{u, v, w, r} S V)
    (atoms : Fin n → MSAtom S V) :
    ∃! b : Fin n → Bool, Satisfies I (cubeToFormula (cubeOfSign atoms b)) := by
  refine ⟨fun i => boolAbstraction I (atoms i), ?_, ?_⟩
  · exact (satisfies_cubeOfSign_iff I atoms _).mpr fun _ => rfl
  · intro b hb
    funext i
    exact ((satisfies_cubeOfSign_iff I atoms b).mp hb i).symm

/-- Distinct sign assignments yield mutually exclusive cubes (`main.tex:688`). -/
theorem cubeOfSign_disjoint {n : ℕ} (atoms : Fin n → MSAtom S V)
    {b₁ b₂ : Fin n → Bool} (hne : b₁ ≠ b₂) (I : MSInterp.{u, v, w, r} S V) :
    ¬ Satisfies I ((cubeToFormula (cubeOfSign atoms b₁)).and
        (cubeToFormula (cubeOfSign atoms b₂))) := by
  intro hsat
  rcases satisfies_and.mp hsat with ⟨h₁, h₂⟩
  rcases cubeOfSign_existsUnique I atoms with ⟨b, _, huniq⟩
  exact hne ((huniq b₁ h₁).trans (huniq b₂ h₂).symm)

/-- Distinct sign assignments yield distinct syntactic cubes (`main.tex:505`), so the `2 ^ n`
sign assignments in `Fin n → Bool` index `2 ^ n` distinct cubes. -/
theorem cubeOfSign_injective {n : ℕ} (atoms : Fin n → MSAtom S V) :
    Function.Injective (cubeOfSign atoms) := by
  intro b₁ b₂ h
  funext i
  have hget : (cubeOfSign atoms b₁)[i.1]'(by simp [cubeOfSign]) =
      (cubeOfSign atoms b₂)[i.1]'(by simp [cubeOfSign]) := by
    simp [h]
  simp only [cubeOfSign, List.getElem_ofFn, Prod.mk.injEq] at hget
  exact hget.2

/-- Cube-and-conquer equisatisfiability over `Fin n → Bool` (`main.tex:497`, `main.tex:505`). -/
theorem cubeOfSign_satisfiable_iff (T : MSTheory.{u, v, w, r} S V)
    (φ : MSFormula S V) {n : ℕ} (atoms : Fin n → MSAtom S V) :
    Satisfiable T φ ↔
      ∃ b : Fin n → Bool, Satisfiable T (φ.and (cubeToFormula (cubeOfSign atoms b))) := by
  constructor
  · intro hsat
    rcases (satisfiable_iff T).mp hsat with ⟨I, hI, hφ⟩
    rcases cubeOfSign_existsUnique I atoms with ⟨b, hb, _⟩
    exact ⟨b, (satisfiable_iff T).mpr ⟨I, hI, satisfies_and.mpr ⟨hφ, hb⟩⟩⟩
  · rintro ⟨_, hsat⟩
    rcases (satisfiable_iff T).mp hsat with ⟨I, hI, hIφ⟩
    exact (satisfiable_iff T).mpr ⟨I, hI, (satisfies_and.mp hIφ).1⟩

/-- Executable enumeration of all `2 ^ atoms.length` cubes over a list of atoms
(`main.tex:505`, `main.tex:688-690`). -/
def allCubes : List (MSAtom S V) → List (MSCube S V)
  | [] => [[]]
  | a :: as =>
      let rest := allCubes as
      rest.map ((a, true) :: ·) ++ rest.map ((a, false) :: ·)

/-- The list of `2 ^ atoms.length` cube partitioning formulas emitted by the `CUBE` strategy
(`main.tex:688-690`). -/
def cubePartitionFormulas (atoms : List (MSAtom S V)) : List (MSFormula S V) :=
  (allCubes atoms).map cubeToFormula

@[simp] theorem allCubes_length (atoms : List (MSAtom S V)) :
    (allCubes atoms).length = 2 ^ atoms.length := by
  induction atoms with
  | nil => rfl
  | cons a as ih =>
      simp only [allCubes, List.length_append, List.length_map, ih, List.length_cons, pow_succ]
      omega

@[simp] theorem cubePartitionFormulas_length (atoms : List (MSAtom S V)) :
    (cubePartitionFormulas atoms).length = 2 ^ atoms.length := by
  simp [cubePartitionFormulas]

/-- When `N = 2 ^ atoms.length`, the `CUBE` strategy emits exactly `N` partitioning formulas
(`main.tex:688`). -/
theorem cubePartitionFormulas_length_eq {N : ℕ} {atoms : List (MSAtom S V)}
    (hN : 2 ^ atoms.length = N) :
    (cubePartitionFormulas atoms).length = N := by
  rw [cubePartitionFormulas_length, hN]

private theorem allCubes_cons_getElem_left (a : MSAtom S V) (as : List (MSAtom S V))
    (k : ℕ) (hk : k < (allCubes as).length) :
    (allCubes (a :: as))[k]'(by
        have hlen : (allCubes (a :: as)).length = (allCubes as).length + (allCubes as).length := by
          simp [allCubes]
        omega) =
      (a, true) :: (allCubes as)[k]'hk := by
  simp only [allCubes]
  rw [List.getElem_append_left (by rw [List.length_map]; exact hk)]
  simp

private theorem allCubes_cons_getElem_right (a : MSAtom S V) (as : List (MSAtom S V))
    (k : ℕ) (hge : (allCubes as).length ≤ k) (hk : k < (allCubes (a :: as)).length) :
    (allCubes (a :: as))[k]'hk =
      (a, false) :: (allCubes as)[k - (allCubes as).length]'(by
        have hlen : (allCubes (a :: as)).length = (allCubes as).length + (allCubes as).length := by
          simp [allCubes]
        omega) := by
  simp only [allCubes]
  rw [List.getElem_append_right (by rw [List.length_map]; exact hge)]
  simp

/-- Every interpretation satisfies a unique cube in `allCubes atoms`. -/
private theorem allCubes_existsUnique (I : MSInterp.{u, v, w, r} S V)
    (atoms : List (MSAtom S V)) :
    ∃! i : Fin (allCubes atoms).length, Satisfies I (cubeToFormula ((allCubes atoms).get i)) := by
  induction atoms with
  | nil =>
      refine ⟨⟨0, by simp [allCubes]⟩, ?_, ?_⟩
      · simp [allCubes]
      · intro j _
        apply Fin.ext
        have hj : j.1 < 1 := Nat.lt_of_lt_of_eq j.2 (by rfl)
        change j.1 = 0
        omega
  | cons a as ih =>
      rcases ih with ⟨i₀, hi₀, huniq⟩
      have hlen : (allCubes (a :: as)).length = (allCubes as).length + (allCubes as).length := by
        simp [allCubes]
      by_cases ha : Satisfies I a.formula
      · refine ⟨⟨i₀.1, by rw [hlen]; omega⟩, ?_, ?_⟩
        · dsimp only
          rw [List.get_eq_getElem, allCubes_cons_getElem_left a as i₀.1 i₀.2,
            cubeToFormula_cons, litToFormula_true, satisfies_and]
          exact ⟨ha, by simpa [List.get_eq_getElem] using hi₀⟩
        · intro j hj
          by_cases hlt : j.1 < (allCubes as).length
          · rw [List.get_eq_getElem, allCubes_cons_getElem_left a as j.1 hlt,
              cubeToFormula_cons, litToFormula_true, satisfies_and] at hj
            have heq : (⟨j.1, hlt⟩ : Fin (allCubes as).length) = i₀ :=
              huniq ⟨j.1, hlt⟩ (by simpa [List.get_eq_getElem] using hj.2)
            exact Fin.ext (by dsimp; exact congrArg (fun x : Fin (allCubes as).length => x.1) heq)
          · have hge : (allCubes as).length ≤ j.1 := Nat.not_lt.mp hlt
            rw [List.get_eq_getElem, allCubes_cons_getElem_right a as j.1 hge j.2,
              cubeToFormula_cons, litToFormula_false, satisfies_and, satisfies_not] at hj
            exact False.elim (hj.1 ha)
      · refine ⟨⟨(allCubes as).length + i₀.1, by rw [hlen]; omega⟩, ?_, ?_⟩
        · dsimp only
          rw [List.get_eq_getElem,
            allCubes_cons_getElem_right a as ((allCubes as).length + i₀.1) (by omega)
              (by rw [hlen]; omega),
            cubeToFormula_cons, litToFormula_false, satisfies_and, satisfies_not]
          refine ⟨ha, ?_⟩
          have hsub : (allCubes as).length + i₀.1 - (allCubes as).length = i₀.1 := by omega
          simpa [List.get_eq_getElem, hsub] using hi₀
        · intro j hj
          by_cases hlt : j.1 < (allCubes as).length
          · rw [List.get_eq_getElem, allCubes_cons_getElem_left a as j.1 hlt,
              cubeToFormula_cons, litToFormula_true, satisfies_and] at hj
            exact False.elim (ha hj.1)
          · have hge : (allCubes as).length ≤ j.1 := Nat.not_lt.mp hlt
            have hjlt : j.1 - (allCubes as).length < (allCubes as).length := by
              have h2 := Nat.lt_of_lt_of_eq j.2 hlen
              omega
            rw [List.get_eq_getElem, allCubes_cons_getElem_right a as j.1 hge j.2,
              cubeToFormula_cons, litToFormula_false, satisfies_and, satisfies_not] at hj
            have heq : (⟨j.1 - (allCubes as).length, hjlt⟩ : Fin (allCubes as).length) = i₀ :=
              huniq ⟨j.1 - (allCubes as).length, hjlt⟩ (by simpa [List.get_eq_getElem] using hj.2)
            have hval : j.1 - (allCubes as).length = i₀.1 :=
              congrArg (fun x : Fin (allCubes as).length => x.1) heq
            exact Fin.ext (by dsimp; omega)

/-- The `CUBE` partitioning formulas form an exact partition (both covering and mutually
exclusive) modulo any theory `T` (`main.tex:505`, `main.tex:688`). -/
theorem cubePartitionFormulas_isExactPartition (T : MSTheory.{u, v, w, r} S V)
    (atoms : List (MSAtom S V)) :
    IsExactPartition T (cubePartitionFormulas atoms) := by
  rw [isExactPartition_iff_existsUnique]
  intro I _
  rcases allCubes_existsUnique I atoms with ⟨i, hi, huniq⟩
  have hlen : (cubePartitionFormulas atoms).length = (allCubes atoms).length := by
    simp [cubePartitionFormulas]
  refine ⟨⟨i.1, by rw [hlen]; exact i.2⟩, ?_, ?_⟩
  · simpa [cubePartitionFormulas, List.get_eq_getElem] using hi
  · intro j hj
    have hj_lt : j.1 < (allCubes atoms).length := Nat.lt_of_lt_of_eq j.2 hlen
    rw [List.get_eq_getElem] at hj
    simp only [cubePartitionFormulas, List.getElem_map] at hj
    have hj' : Satisfies I (cubeToFormula ((allCubes atoms).get ⟨j.1, hj_lt⟩)) := by
      simpa [List.get_eq_getElem] using hj
    have hval : j.1 = i.1 :=
      congrArg (fun x : Fin (allCubes atoms).length => x.1) (huniq ⟨j.1, hj_lt⟩ hj')
    exact Fin.ext hval

theorem cubePartitionFormulas_isCovering (T : MSTheory.{u, v, w, r} S V)
    (atoms : List (MSAtom S V)) :
    IsCovering T (cubePartitionFormulas atoms) :=
  (cubePartitionFormulas_isExactPartition T atoms).1

theorem cubePartitionFormulas_isPairwiseDisjoint (T : MSTheory.{u, v, w, r} S V)
    (atoms : List (MSAtom S V)) :
    IsPairwiseDisjoint T (cubePartitionFormulas atoms) :=
  (cubePartitionFormulas_isExactPartition T atoms).2

theorem cubePartitionFormulas_isDisjointFor (T : MSTheory.{u, v, w, r} S V)
    (φ : MSFormula S V) (atoms : List (MSAtom S V)) :
    IsDisjointFor T φ (cubePartitionFormulas atoms) :=
  (cubePartitionFormulas_isPairwiseDisjoint T atoms).isDisjointFor T

/-- Soundness and completeness of parallel `CUBE` partitioning (`main.tex:497`, `main.tex:688`). -/
theorem cubePartitionFormulas_satisfiable_iff (T : MSTheory.{u, v, w, r} S V)
    (φ : MSFormula S V) (atoms : List (MSAtom S V)) :
    Satisfiable T φ ↔ ∃ p ∈ cubePartitionFormulas atoms, Satisfiable T (φ.and p) :=
  (cubePartitionFormulas_isCovering T atoms).satisfiable_iff T

/-- Unsatisfiability equivalence for parallel `CUBE` partitioning (`main.tex:497`). -/
theorem cubePartitionFormulas_unsatisfiable_iff (T : MSTheory.{u, v, w, r} S V)
    (φ : MSFormula S V) (atoms : List (MSAtom S V)) :
    Unsatisfiable T φ ↔ ∀ p ∈ cubePartitionFormulas atoms, Unsatisfiable T (φ.and p) :=
  (cubePartitionFormulas_isCovering T atoms).unsatisfiable_iff T

/-- Explicit enumeration for two atoms `x₁, x₂` matching the worked example of `main.tex:690`:
`x₁ ∧ x₂`, `x₁ ∧ ¬x₂`, `¬x₁ ∧ x₂`, and `¬x₁ ∧ ¬x₂`. -/
theorem allCubes_two_atoms (x₁ x₂ : MSAtom S V) :
    allCubes [x₁, x₂] =
      [ [(x₁, true), (x₂, true)],
        [(x₁, true), (x₂, false)],
        [(x₁, false), (x₂, true)],
        [(x₁, false), (x₂, false)] ] := by
  rfl

/-- Explicit four-element enumeration of `cubePartitionFormulas` for two atoms (`main.tex:690`). -/
theorem cubePartitionFormulas_two_atoms (x₁ x₂ : MSAtom S V) :
    cubePartitionFormulas [x₁, x₂] =
      [ cubeToFormula [(x₁, true), (x₂, true)],
        cubeToFormula [(x₁, true), (x₂, false)],
        cubeToFormula [(x₁, false), (x₂, true)],
        cubeToFormula [(x₁, false), (x₂, false)] ] := by
  simp only [cubePartitionFormulas, allCubes_two_atoms, List.map_cons, List.map_nil]

end CubeAndConquer

/-! ### Scattering Partitioning and Blocking Lemmas (`main.tex:508`, `606`, `694-701`) -/

section Scattering

variable {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w}

/-- The conjunction `¬C₁ ∧ ⋯ ∧ ¬Cₖ` negating all previously used cubes (`main.tex:508`,
`main.tex:700`). -/
def negatedCubesPrefix (cubes : List (MSCube S V)) : MSFormula S V :=
  conjFormulas (cubes.map fun c => (cubeToFormula c).not)

theorem satisfies_negatedCubesPrefix_iff (I : MSInterp.{u, v, w, r} S V)
    (cubes : List (MSCube S V)) :
    Satisfies I (negatedCubesPrefix cubes) ↔
      ∀ c ∈ cubes, ¬ Satisfies I (cubeToFormula c) := by
  rw [negatedCubesPrefix, satisfies_conjFormulas]
  constructor
  · intro h c hc
    exact satisfies_not.mp (h _ (List.mem_map_of_mem hc))
  · intro h φ hφ
    rcases List.mem_map.mp hφ with ⟨c, hc, rfl⟩
    exact satisfies_not.mpr (h c hc)

/-- A single scattering partitioning formula `¬C₁ ∧ ⋯ ∧ ¬Cᵢ₋₁ ∧ Cᵢ` given previous cubes `prev`
and current cube `c` (`main.tex:508`, `main.tex:696`). -/
def scatterStepFormula (prev : List (MSCube S V)) (c : MSCube S V) : MSFormula S V :=
  (negatedCubesPrefix prev).and (cubeToFormula c)

private def scatterEmittedAux (prev : List (MSCube S V)) :
    List (MSCube S V) → List (MSFormula S V)
  | [] => []
  | c :: rest => scatterStepFormula prev c :: scatterEmittedAux (prev ++ [c]) rest

/-- The first `k = cubes.length` scattering partitioning formulas `p₁, ..., pₖ` emitted
incrementally from `cubes = [C₁, ..., Cₖ]` (`main.tex:508`, `main.tex:696`). -/
def scatterEmitted (cubes : List (MSCube S V)) : List (MSFormula S V) :=
  scatterEmittedAux [] cubes

/-- Complete sequence of `N = cubes.length + 1` scattering partitioning formulas:
`C₁`, `¬C₁ ∧ C₂`, ..., `¬C₁ ∧ ⋯ ∧ ¬C_{N-2} ∧ C_{N-1}`, and final `¬C₁ ∧ ⋯ ∧ ¬C_{N-1}`
(`main.tex:508`, `main.tex:700`). Works for cubes of arbitrary, possibly varying sizes
(`main.tex:698`). -/
def scatterPartitionFormulas (cubes : List (MSCube S V)) : List (MSFormula S V) :=
  scatterEmitted cubes ++ [negatedCubesPrefix cubes]

private theorem scatterEmittedAux_length (prev rest : List (MSCube S V)) :
    (scatterEmittedAux prev rest).length = rest.length := by
  induction rest generalizing prev with
  | nil => rfl
  | cons c cs ih => simp [scatterEmittedAux, ih]

@[simp] theorem scatterEmitted_nil :
    scatterEmitted ([] : List (MSCube S V)) = [] := by
  rfl

theorem scatterEmitted_append_singleton (cubes : List (MSCube S V)) (c : MSCube S V) :
    scatterEmitted (cubes ++ [c]) = scatterEmitted cubes ++ [scatterStepFormula cubes c] := by
  have haux : ∀ (prev rest : List (MSCube S V)),
      scatterEmittedAux prev (rest ++ [c]) =
        scatterEmittedAux prev rest ++ [scatterStepFormula (prev ++ rest) c] := by
    intro prev rest
    induction rest generalizing prev with
    | nil => simp [scatterEmittedAux]
    | cons x xs ih =>
        simp only [List.cons_append, scatterEmittedAux]
        rw [ih (prev ++ [x])]
        simp [List.append_assoc]
  simpa [scatterEmitted] using haux [] cubes

theorem scatterPartitionFormulas_eq (cubes : List (MSCube S V)) :
    scatterPartitionFormulas cubes = scatterEmitted cubes ++ [negatedCubesPrefix cubes] := by
  rfl

@[simp] theorem scatterEmitted_length (cubes : List (MSCube S V)) :
    (scatterEmitted cubes).length = cubes.length :=
  scatterEmittedAux_length [] cubes

@[simp] theorem scatterPartitionFormulas_length (cubes : List (MSCube S V)) :
    (scatterPartitionFormulas cubes).length = cubes.length + 1 := by
  simp [scatterPartitionFormulas]

private theorem scatterEmittedAux_get (prev rest : List (MSCube S V))
    (i : Fin (scatterEmittedAux prev rest).length) :
    (scatterEmittedAux prev rest).get i =
      scatterStepFormula (prev ++ rest.take i.1)
        (rest.get ⟨i.1, by simpa [scatterEmittedAux_length] using i.2⟩) := by
  induction rest generalizing prev with
  | nil =>
      exact Fin.elim0 (i.cast (scatterEmittedAux_length prev []))
  | cons c cs ih =>
      refine Fin.cases ?_ ?_ i
      · simp [scatterEmittedAux]
      · intro j
        have hj' : j.1 < (scatterEmittedAux (prev ++ [c]) cs).length := by
          simp
        have hrec := ih (prev ++ [c]) ⟨j.1, hj'⟩
        simp only [scatterEmittedAux, List.get_eq_getElem, List.append_assoc,
          List.singleton_append] at hrec ⊢
        exact hrec

/-- Exact formula at position `i < cubes.length` in `scatterEmitted cubes`: it conjoins
the negations of all earlier cubes `cubes.take i` with `cubes.get i` (`main.tex:508`). -/
theorem scatterEmitted_get (cubes : List (MSCube S V))
    (i : Fin (scatterEmitted cubes).length) :
    (scatterEmitted cubes).get i =
      scatterStepFormula (cubes.take i.1)
        (cubes.get ⟨i.1, by simpa using i.2⟩) := by
  simpa [scatterEmitted] using scatterEmittedAux_get [] cubes i

/-- Satisfaction characterization for each emitted scattering partitioning formula
(`main.tex:508`). -/
theorem satisfies_scatterEmitted_get_iff (I : MSInterp.{u, v, w, r} S V)
    (cubes : List (MSCube S V)) (i : Fin (scatterEmitted cubes).length) :
    Satisfies I ((scatterEmitted cubes).get i) ↔
      (∀ j : Fin cubes.length, j.1 < i.1 → ¬ Satisfies I (cubeToFormula (cubes.get j))) ∧
        Satisfies I (cubeToFormula (cubes.get ⟨i.1, by simpa using i.2⟩)) := by
  rw [scatterEmitted_get, scatterStepFormula, satisfies_and, satisfies_negatedCubesPrefix_iff]
  constructor
  · rintro ⟨hprev, hcur⟩
    refine ⟨fun j hj => ?_, hcur⟩
    apply hprev (cubes.get j)
    rw [List.mem_iff_get]
    have hj' : j.1 < (cubes.take i.1).length := by
      rw [List.length_take]
      exact Nat.lt_min.mpr ⟨hj, j.2⟩
    refine ⟨⟨j.1, hj'⟩, ?_⟩
    simp [List.get_eq_getElem]
  · rintro ⟨hprev, hcur⟩
    refine ⟨fun c hc => ?_, hcur⟩
    rcases List.mem_iff_get.mp hc with ⟨k, rfl⟩
    have hklt : k.1 < i.1 := (Nat.lt_min.mp (by simpa [List.length_take] using k.2)).1
    have hklen : k.1 < cubes.length := (Nat.lt_min.mp (by simpa [List.length_take] using k.2)).2
    have heq : (cubes.take i.1).get k = cubes.get ⟨k.1, hklen⟩ := by
      simp [List.get_eq_getElem]
    rw [heq]
    exact hprev ⟨k.1, hklen⟩ hklt

private theorem scatterPartitionFormulas_getElem_left (cubes : List (MSCube S V))
    (k : ℕ) (hk : k < cubes.length) :
    (scatterPartitionFormulas cubes)[k]'(by simp [scatterPartitionFormulas_length]; omega) =
      (scatterEmitted cubes).get ⟨k, by simpa using hk⟩ := by
  simp only [scatterPartitionFormulas, List.get_eq_getElem]
  rw [List.getElem_append_left (by simpa using hk)]

private theorem scatterPartitionFormulas_getElem_last (cubes : List (MSCube S V)) :
    (scatterPartitionFormulas cubes)[cubes.length]'(by simp [scatterPartitionFormulas_length]) =
      negatedCubesPrefix cubes := by
  simp only [scatterPartitionFormulas]
  rw [List.getElem_append_right (by simp)]
  simp

/-- Every interpretation satisfies a unique partitioning formula in `scatterPartitionFormulas cubes`
(`main.tex:508`, `main.tex:696-700`). -/
theorem scatterPartitionFormulas_existsUnique (I : MSInterp.{u, v, w, r} S V)
    (cubes : List (MSCube S V)) :
    ∃! i : Fin (scatterPartitionFormulas cubes).length,
      Satisfies I ((scatterPartitionFormulas cubes).get i) := by
  classical
  have hlen : (scatterPartitionFormulas cubes).length = cubes.length + 1 :=
    scatterPartitionFormulas_length cubes
  by_cases hex : ∃ k : ℕ, ∃ hk : k < cubes.length, Satisfies I (cubeToFormula (cubes.get ⟨k, hk⟩))
  · let k₀ := Nat.find hex
    have hk₀_spec : ∃ hk : k₀ < cubes.length, Satisfies I (cubeToFormula (cubes.get ⟨k₀, hk⟩)) :=
      Nat.find_spec hex
    rcases hk₀_spec with ⟨hk₀_lt, hk₀_sat⟩
    have hk₀_min : ∀ j : Fin cubes.length, j.1 < k₀ →
        ¬ Satisfies I (cubeToFormula (cubes.get j)) := by
      intro j hj hsat
      exact Nat.find_min hex hj ⟨j.2, hsat⟩
    refine ⟨⟨k₀, by rw [hlen]; omega⟩, ?_, ?_⟩
    · dsimp only
      rw [List.get_eq_getElem, scatterPartitionFormulas_getElem_left cubes k₀ hk₀_lt,
        satisfies_scatterEmitted_get_iff]
      exact ⟨hk₀_min, hk₀_sat⟩
    · intro j hj
      by_cases hjlt : j.1 < cubes.length
      · rw [List.get_eq_getElem, scatterPartitionFormulas_getElem_left cubes j.1 hjlt,
          satisfies_scatterEmitted_get_iff] at hj
        have hle1 : k₀ ≤ j.1 := Nat.find_min' hex ⟨hjlt, hj.2⟩
        have hle2 : j.1 ≤ k₀ := by
          by_contra hgt
          exact hj.1 ⟨k₀, hk₀_lt⟩ (Nat.lt_of_not_ge hgt) hk₀_sat
        exact Fin.ext (Nat.le_antisymm hle2 hle1)
      · have hjeq : j.1 = cubes.length := by
          have hj2 := Nat.lt_of_lt_of_eq j.2 hlen
          omega
        rw [List.get_eq_getElem] at hj
        have hlast : (scatterPartitionFormulas cubes)[j.1]'j.2 = negatedCubesPrefix cubes := by
          simp only [hjeq]
          exact scatterPartitionFormulas_getElem_last cubes
        rw [hlast, satisfies_negatedCubesPrefix_iff] at hj
        exact False.elim (hj (cubes.get ⟨k₀, hk₀_lt⟩) (List.get_mem cubes _) hk₀_sat)
  · push Not at hex
    refine ⟨⟨cubes.length, by rw [hlen]; omega⟩, ?_, ?_⟩
    · dsimp only
      rw [List.get_eq_getElem, scatterPartitionFormulas_getElem_last cubes,
        satisfies_negatedCubesPrefix_iff]
      intro c hc
      rcases List.mem_iff_get.mp hc with ⟨j, rfl⟩
      exact hex j.1 j.2
    · intro j hj
      by_cases hjlt : j.1 < cubes.length
      · rw [List.get_eq_getElem, scatterPartitionFormulas_getElem_left cubes j.1 hjlt,
          satisfies_scatterEmitted_get_iff] at hj
        exact False.elim (hex j.1 hjlt hj.2)
      · have hj2 := Nat.lt_of_lt_of_eq j.2 hlen
        exact Fin.ext (by dsimp; omega)

/-- Scattering partitioning formulas form an exact partition (covering and pairwise disjoint)
modulo any theory `T` for any sequence of cubes (`main.tex:508`, `main.tex:695-700`). -/
theorem scatterPartitionFormulas_isExactPartition (T : MSTheory.{u, v, w, r} S V)
    (cubes : List (MSCube S V)) :
    IsExactPartition T (scatterPartitionFormulas cubes) := by
  rw [isExactPartition_iff_existsUnique]
  intro I _
  exact scatterPartitionFormulas_existsUnique I cubes

theorem scatterPartitionFormulas_isCovering (T : MSTheory.{u, v, w, r} S V)
    (cubes : List (MSCube S V)) :
    IsCovering T (scatterPartitionFormulas cubes) :=
  (scatterPartitionFormulas_isExactPartition T cubes).1

/-- By construction, scattering partitioning formulas are pairwise disjoint (`main.tex:508`). -/
theorem scatterPartitionFormulas_isPairwiseDisjoint (T : MSTheory.{u, v, w, r} S V)
    (cubes : List (MSCube S V)) :
    IsPairwiseDisjoint T (scatterPartitionFormulas cubes) :=
  (scatterPartitionFormulas_isExactPartition T cubes).2

theorem scatterPartitionFormulas_isDisjointFor (T : MSTheory.{u, v, w, r} S V)
    (φ : MSFormula S V) (cubes : List (MSCube S V)) :
    IsDisjointFor T φ (scatterPartitionFormulas cubes) :=
  (scatterPartitionFormulas_isPairwiseDisjoint T cubes).isDisjointFor T

/-- Soundness and completeness of parallel scattering partitioning (`main.tex:497`,
`main.tex:508`, `main.tex:696-700`). -/
theorem scatterPartitionFormulas_satisfiable_iff (T : MSTheory.{u, v, w, r} S V)
    (φ : MSFormula S V) (cubes : List (MSCube S V)) :
    Satisfiable T φ ↔ ∃ p ∈ scatterPartitionFormulas cubes, Satisfiable T (φ.and p) :=
  (scatterPartitionFormulas_isCovering T cubes).satisfiable_iff T

/-- Unsatisfiability equivalence for parallel scattering partitioning (`main.tex:497`). -/
theorem scatterPartitionFormulas_unsatisfiable_iff (T : MSTheory.{u, v, w, r} S V)
    (φ : MSFormula S V) (cubes : List (MSCube S V)) :
    Unsatisfiable T φ ↔ ∀ p ∈ scatterPartitionFormulas cubes, Unsatisfiable T (φ.and p) :=
  (scatterPartitionFormulas_isCovering T cubes).unsatisfiable_iff T

/-- The emitted prefix `scatterEmitted cubes` is already pairwise disjoint at every intermediate
step before the final partition is emitted (`main.tex:508`, `main.tex:696`). -/
theorem scatterEmitted_isPairwiseDisjoint (T : MSTheory.{u, v, w, r} S V)
    (cubes : List (MSCube S V)) :
    IsPairwiseDisjoint T (scatterEmitted cubes) := by
  intro i j hij
  rw [unsatisfiable_iff]
  intro I hI hsat
  have hdisj := scatterPartitionFormulas_isPairwiseDisjoint T cubes
  have hi_c : i.1 < cubes.length := Nat.lt_of_lt_of_eq i.2 (scatterEmitted_length cubes)
  have hj_c : j.1 < cubes.length := Nat.lt_of_lt_of_eq j.2 (scatterEmitted_length cubes)
  have hi : i.1 < (scatterPartitionFormulas cubes).length := by
    rw [scatterPartitionFormulas_length]; omega
  have hj : j.1 < (scatterPartitionFormulas cubes).length := by
    rw [scatterPartitionFormulas_length]; omega
  have hne : (⟨i.1, hi⟩ : Fin (scatterPartitionFormulas cubes).length) ≠ ⟨j.1, hj⟩ := by
    intro heq
    have hval : i.1 = j.1 :=
      congrArg (fun x : Fin (scatterPartitionFormulas cubes).length => x.1) heq
    exact hij (Fin.ext hval)
  have hgi : (scatterPartitionFormulas cubes).get ⟨i.1, hi⟩ = (scatterEmitted cubes).get i := by
    rw [List.get_eq_getElem]
    exact scatterPartitionFormulas_getElem_left cubes i.1 hi_c
  have hgj : (scatterPartitionFormulas cubes).get ⟨j.1, hj⟩ = (scatterEmitted cubes).get j := by
    rw [List.get_eq_getElem]
    exact scatterPartitionFormulas_getElem_left cubes j.1 hj_c
  rw [← hgi, ← hgj] at hsat
  exact (unsatisfiable_iff T).mp (hdisj ⟨i.1, hi⟩ ⟨j.1, hj⟩ hne) I hI hsat

end Scattering

/-! ### Blocking Lemmas and Early-Termination Soundness (`main.tex:606-613`, `main.tex:696`) -/

section BlockingAndEarlyTermination

variable {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w}

/-- The conjunction of blocking lemmas `¬p₁ ∧ ⋯ ∧ ¬pₖ` added to the partitioning solver after
emitting partitioning formulas `p₁, ..., pₖ` (`main.tex:606`, `main.tex:696`). -/
def blockingLemmas (emitted : List (MSFormula S V)) : MSFormula S V :=
  conjFormulas (emitted.map MSTerm.not)

theorem blockingLemmas_eq_conj (emitted : List (MSFormula S V)) :
    blockingLemmas emitted = conjFormulas (emitted.map MSTerm.not) := by
  rfl

/-- The formula maintained by the partitioning solver after emitting `emitted` and conjoining
their blocking lemmas (`main.tex:606`, `main.tex:613`). -/
def blockedFormula (φ : MSFormula S V) (emitted : List (MSFormula S V)) : MSFormula S V :=
  φ.and (blockingLemmas emitted)

theorem satisfies_blockingLemmas_iff (I : MSInterp.{u, v, w, r} S V)
    (emitted : List (MSFormula S V)) :
    Satisfies I (blockingLemmas emitted) ↔ ∀ p ∈ emitted, ¬ Satisfies I p := by
  rw [blockingLemmas, satisfies_conjFormulas]
  constructor
  · intro h p hp
    exact satisfies_not.mp (h _ (List.mem_map_of_mem hp))
  · intro h ψ hψ
    rcases List.mem_map.mp hψ with ⟨p, hp, rfl⟩
    exact satisfies_not.mpr (h p hp)

theorem satisfies_blockedFormula_iff (I : MSInterp.{u, v, w, r} S V)
    (φ : MSFormula S V) (emitted : List (MSFormula S V)) :
    Satisfies I (blockedFormula φ emitted) ↔
      Satisfies I φ ∧ ∀ p ∈ emitted, ¬ Satisfies I p := by
  rw [blockedFormula, satisfies_and (I := I), satisfies_blockingLemmas_iff (I := I)]

/-- **Blocking-lemma algebraic equivalence for scattering** (`main.tex:606`, `main.tex:696`):
conjoining the negations `¬p₁ ∧ ⋯ ∧ ¬pₖ` of the emitted scattering partitioning formulas is
semantically identical in every interpretation to `¬C₁ ∧ ⋯ ∧ ¬Cₖ`. -/
theorem satisfies_blockingLemmas_scatterEmitted_iff (I : MSInterp.{u, v, w, r} S V)
    (cubes : List (MSCube S V)) :
    Satisfies I (blockingLemmas (scatterEmitted cubes)) ↔
      Satisfies I (negatedCubesPrefix cubes) := by
  rw [satisfies_blockingLemmas_iff, satisfies_negatedCubesPrefix_iff]
  constructor
  · intro hblock
    have hfin : ∀ k : ℕ, (hk : k < cubes.length) →
        ¬ Satisfies I (cubeToFormula (cubes.get ⟨k, hk⟩)) := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
          intro hk hsat
          have hmem : (scatterEmitted cubes).get ⟨k, by simpa using hk⟩ ∈ scatterEmitted cubes :=
            List.get_mem _ _
          have hnot := hblock _ hmem
          apply hnot
          rw [satisfies_scatterEmitted_get_iff]
          exact ⟨fun j hj => ih j.1 hj j.2, hsat⟩
    intro c hc
    rcases List.mem_iff_get.mp hc with ⟨j, rfl⟩
    exact hfin j.1 j.2
  · intro hneg p hp
    rcases List.mem_iff_get.mp hp with ⟨i, rfl⟩
    rw [satisfies_scatterEmitted_get_iff]
    rintro ⟨_, hcur⟩
    exact hneg _ (List.get_mem cubes _) hcur

/-- Appending the blocking-lemma conjunction `¬p₁ ∧ ⋯ ∧ ¬pₖ` to any emitted list `emitted` always
yields a covering set of partitioning formulas. -/
theorem emitted_append_blocking_isCovering (T : MSTheory.{u, v, w, r} S V)
    (emitted : List (MSFormula S V)) :
    IsCovering T (emitted ++ [blockingLemmas emitted]) := by
  rw [IsCovering, valid_iff]
  intro I _
  rw [satisfies_disjFormulas]
  by_cases h : ∃ p ∈ emitted, Satisfies I p
  · rcases h with ⟨p, hp, hsat⟩
    exact ⟨p, List.mem_append_left _ hp, hsat⟩
  · push Not at h
    exact ⟨blockingLemmas emitted, List.mem_append_right _ (List.mem_singleton_self _),
      (satisfies_blockingLemmas_iff I emitted).mpr h⟩

/-- If `emitted` is pairwise disjoint, then `emitted ++ [blockingLemmas emitted]` is an exact
partition modulo `T`. -/
theorem emitted_append_blocking_isExactPartition (T : MSTheory.{u, v, w, r} S V)
    {emitted : List (MSFormula S V)} (hdisj : IsPairwiseDisjoint T emitted) :
    IsExactPartition T (emitted ++ [blockingLemmas emitted]) := by
  refine ⟨emitted_append_blocking_isCovering T emitted, ?_⟩
  intro i j hij
  rw [unsatisfiable_iff]
  intro I hI hsat
  rcases satisfies_and.mp hsat with ⟨hi, hj⟩
  have hlen : (emitted ++ [blockingLemmas emitted]).length = emitted.length + 1 := by simp
  by_cases hilt : i.1 < emitted.length
  · have hgi : (emitted ++ [blockingLemmas emitted]).get i = emitted.get ⟨i.1, hilt⟩ := by
      simp only [List.get_eq_getElem]
      rw [List.getElem_append_left hilt]
    rw [hgi] at hi
    by_cases hjlt : j.1 < emitted.length
    · have hgj : (emitted ++ [blockingLemmas emitted]).get j = emitted.get ⟨j.1, hjlt⟩ := by
        simp only [List.get_eq_getElem]
        rw [List.getElem_append_left hjlt]
      rw [hgj] at hj
      have hne : (⟨i.1, hilt⟩ : Fin emitted.length) ≠ ⟨j.1, hjlt⟩ := by
        intro h
        have hval : i.1 = j.1 := congrArg (fun x : Fin emitted.length => x.1) h
        exact hij (Fin.ext hval)
      exact (unsatisfiable_iff T).mp (hdisj ⟨i.1, hilt⟩ ⟨j.1, hjlt⟩ hne) I hI
        (satisfies_and.mpr ⟨hi, hj⟩)
    · have hjeq : j.1 = emitted.length := by
        have h2 := Nat.lt_of_lt_of_eq j.2 hlen; omega
      have hgj : (emitted ++ [blockingLemmas emitted]).get j = blockingLemmas emitted := by
        simp only [List.get_eq_getElem]
        rw [List.getElem_append_right (by omega)]
        simp [hjeq]
      rw [hgj, satisfies_blockingLemmas_iff] at hj
      exact hj _ (List.get_mem emitted ⟨i.1, hilt⟩) hi
  · have hieq : i.1 = emitted.length := by
      have h2 := Nat.lt_of_lt_of_eq i.2 hlen; omega
    have hgi : (emitted ++ [blockingLemmas emitted]).get i = blockingLemmas emitted := by
      simp only [List.get_eq_getElem]
      rw [List.getElem_append_right (by omega)]
      simp [hieq]
    rw [hgi, satisfies_blockingLemmas_iff] at hi
    have hjlt : j.1 < emitted.length := by
      have h2 := Nat.lt_of_lt_of_eq j.2 hlen
      by_contra hge
      exact hij (Fin.ext (by omega))
    have hgj : (emitted ++ [blockingLemmas emitted]).get j = emitted.get ⟨j.1, hjlt⟩ := by
      simp only [List.get_eq_getElem]
      rw [List.getElem_append_left hjlt]
    rw [hgj] at hj
    exact hi _ (List.get_mem emitted ⟨j.1, hjlt⟩) hj

/-- **Early SAT termination soundness (`main.tex:612`)**: if the partitioning solver determines that
its blocked formula `φ ∧ ¬p₁ ∧ ⋯ ∧ ¬pₖ` is satisfiable, then the original problem `φ` is
satisfiable, with no need to solve any emitted partitions. -/
theorem early_sat_soundness (T : MSTheory.{u, v, w, r} S V)
    {φ : MSFormula S V} {emitted : List (MSFormula S V)}
    (hsat : Satisfiable T (blockedFormula φ emitted)) :
    Satisfiable T φ := by
  rcases (satisfiable_iff T).mp hsat with ⟨I, hI, hIφ⟩
  exact (satisfiable_iff T).mpr ⟨I, hI, ((satisfies_blockedFormula_iff I φ emitted).mp hIφ).1⟩

/-- **Early UNSAT termination before any partitions (`main.tex:612`)**: if the partitioning solver
determines unsatisfiability when no partitions have been emitted (`emitted = []`), then the
original problem `φ` is unsatisfiable. -/
theorem early_unsat_no_partitions_soundness (T : MSTheory.{u, v, w, r} S V)
    {φ : MSFormula S V}
    (hunsat : Unsatisfiable T (blockedFormula φ [])) :
    Unsatisfiable T φ := by
  rw [unsatisfiable_iff]
  intro I hI hφ
  exact (unsatisfiable_iff T).mp hunsat I hI
    ((satisfies_blockedFormula_iff I φ []).mpr ⟨hφ, by simp⟩)

/-- **UNSAT after emitting partitions (`main.tex:613`)**: if the partitioning solver determines that
`φ ∧ ¬p₁ ∧ ⋯ ∧ ¬pₖ` is unsatisfiable after emitting `emitted`, then the original formula `φ` is
satisfiable if and only if at least one of the emitted partitions `φ ∧ pᵢ` is satisfiable. -/
theorem early_unsat_with_partitions_satisfiable_iff (T : MSTheory.{u, v, w, r} S V)
    {φ : MSFormula S V} {emitted : List (MSFormula S V)}
    (hunsat : Unsatisfiable T (blockedFormula φ emitted)) :
    Satisfiable T φ ↔ ∃ p ∈ emitted, Satisfiable T (φ.and p) := by
  have hcov := emitted_append_blocking_isCovering T emitted
  rw [hcov.satisfiable_iff]
  constructor
  · rintro ⟨p, hp, hsat⟩
    rcases List.mem_append.mp hp with hp' | hp'
    · exact ⟨p, hp', hsat⟩
    · rw [List.mem_singleton] at hp'
      subst hp'
      exact False.elim ((unsatisfiable_iff_not_satisfiable T).mp hunsat hsat)
  · rintro ⟨p, hp, hsat⟩
    exact ⟨p, List.mem_append_left _ hp, hsat⟩

/-- Corollary of `early_unsat_with_partitions_satisfiable_iff`: once the partitioning solver
returns UNSAT after emitting `emitted`, `φ` is unsatisfiable iff all emitted partitions are
unsatisfiable (`main.tex:613`). -/
theorem early_unsat_with_partitions_unsatisfiable_iff (T : MSTheory.{u, v, w, r} S V)
    {φ : MSFormula S V} {emitted : List (MSFormula S V)}
    (hunsat : Unsatisfiable T (blockedFormula φ emitted)) :
    Unsatisfiable T φ ↔ ∀ p ∈ emitted, Unsatisfiable T (φ.and p) := by
  rw [unsatisfiable_iff_not_satisfiable,
    early_unsat_with_partitions_satisfiable_iff T hunsat]
  simp only [unsatisfiable_iff_not_satisfiable, not_exists, not_and]

end BlockingAndEarlyTermination

/-! ### Direct Instantiation on Mathlib `FirstOrder.Language` Theories -/

section FirstOrderSpecialization

/-- Cube-and-conquer partitioning specialized directly to any Mathlib `FirstOrder.Language.Theory`
and sentence `φ : L.Sentence`. -/
theorem ofFOTheory_cubePartition_satisfiable_iff {L : FirstOrder.Language.{u, v}}
    (T : L.Theory) (φ : L.Sentence)
    (atoms : List (MSAtom (ofFirstOrderLanguage L) (ofFOVar Empty))) :
    (∃ (M : Type r) (_ : Nonempty M) (_ : L.Structure M), T.Model M ∧ M ⊨ φ) ↔
      ∃ p ∈ cubePartitionFormulas atoms,
        Satisfiable (ofFOTheory.{u, v, r} T) ((ofFOFormula φ).and p) := by
  rw [← satisfiable_ofFOTheory_iff.{u, v, r} T φ]
  exact cubePartitionFormulas_satisfiable_iff (ofFOTheory.{u, v, r} T) (ofFOFormula φ) atoms

/-- Scattering partitioning specialized directly to any Mathlib `FirstOrder.Language.Theory`
and sentence `φ : L.Sentence`. -/
theorem ofFOTheory_scatterPartition_satisfiable_iff {L : FirstOrder.Language.{u, v}}
    (T : L.Theory) (φ : L.Sentence)
    (cubes : List (MSCube (ofFirstOrderLanguage L) (ofFOVar Empty))) :
    (∃ (M : Type r) (_ : Nonempty M) (_ : L.Structure M), T.Model M ∧ M ⊨ φ) ↔
      ∃ p ∈ scatterPartitionFormulas cubes,
        Satisfiable (ofFOTheory.{u, v, r} T) ((ofFOFormula φ).and p) := by
  rw [← satisfiable_ofFOTheory_iff.{u, v, r} T φ]
  exact scatterPartitionFormulas_satisfiable_iff (ofFOTheory.{u, v, r} T) (ofFOFormula φ) cubes

end FirstOrderSpecialization

end Papers.arxiv_2306_05854
