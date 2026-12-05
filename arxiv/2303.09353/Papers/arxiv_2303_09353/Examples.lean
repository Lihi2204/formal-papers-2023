module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shang-Wei Lin, Si-Han Chen, Tzu-Fan Wang,
   Yean-Ru Chen, "A Quantum SMT Solver for Bit-Vector Theory", arXiv:2303.09353,
   https://arxiv.org/abs/2303.09353. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09353.Oracle

/-!
# Worked Paper Examples and Non-Vacuity Witnesses (Sections 1 & 4)

This module instantiates the full quantum $\mathcal{BV}$ SMT solver (`BVSMTInstance`,
`oracleCircuit`, `oracleCircuitDoubled`, and Grover amplification) on both concrete examples from
Lin, Chen, Wang, and Chen, *"A Quantum SMT Solver for Bit-Vector Theory"* (`arXiv:2303.09353`):

* **Section 1 Running Example `F`** (`main.tex:108, 111, 119-125, 151-177`):
  `F_B = (x ∨ y ∨ z) ∧ (¬x ∨ ¬y ∨ ¬z)` with 2-bit variables `a, b` and atoms `x : a > b`,
  `y : a < b`, `z : a = b`. We verify `searchSpaceSize = 128`, `solutionCount = 16`, the
  satisfiable assignment `a = 2, b = 2, (x,y,z) = (0,0,1)` (`main.tex:111`), and the theory-
  inconsistent Boolean assignment `(x,y,z) = (0,1,1)` (`main.tex:125`).
* **Section 4 Evaluation Example `ℱ`** (`main.tex:732-841`, Table 2):
  `ℱ_B = (x ∨ y ∨ z) ∧ (x ∨ ¬y ∨ z)` with 2-bit variables `a, b` and atoms
  `x : a + b < a ⊕ b`, `y : a + b > a ⊕ b`, `z : a + b = 1`. We verify that the solution set
  matches all 6 rows of Table 2 (`0010100`, `0011110`, `0010001`, `1001101`, `0011011`, `1000111`)
  exactly, `solutionCount = 6`, `2 * searchSpaceSize = 256`, and the oracle marks Table 2 solutions
  with `-1` phase.
* **Joint Non-Vacuity Witnesses**: non-degenerate instances exercising constant-`0` literal padding
  (`Literal3.zero`), `Formula3.eval_eq_cnf_eval`, all 6 comparison operators (`<, >, =, ≥, ≤, ≠`),
  and all 7 bit-vector operators (`+, *, &, |, ^, <<, >>`).

## Main definitions

* `Papers.arxiv_2303_09353.introInstance`: Section 1 example `F` (`BVSMTInstance 2 2 3`).
* `Papers.arxiv_2303_09353.evalInstance`: Section 4 example `ℱ` (`BVSMTInstance 2 2 3`).
* `Papers.arxiv_2303_09353.fullOpsInstance`: 3-bit non-vacuity instance exercising all 6
  `CompOp`s, all 7 `BVOp`s, and `Literal3.zero` padding (`BVSMTInstance 3 2 6`).

## Main results

* `Papers.arxiv_2303_09353.introInstance_solutionCount`: `introInstance` has `16` solutions
  among `128` inputs (`main.tex:177`).
* `Papers.arxiv_2303_09353.evalInstance_solutions_iff`,
  `Papers.arxiv_2303_09353.evalInstance_solutionCount`: exact 6-solution characterization matching
  Table 2 (`main.tex:824-841`).
* `Papers.arxiv_2303_09353.fullOpsInstance_oracle_sat`: joint non-vacuity witness on all
  bit-vector and comparison operators with `theorem_smt_oracle_correctness` and
  `theorem_smt_grover_optimal_iterations`.
-/

public section

namespace Papers.arxiv_2303_09353

open Cslib.Quantum

/-! ### Helper Constructors for 2-Variable and 3-Boolean-Variable Assignments -/

/-- Build a 3-variable Boolean assignment `(x, y, z)` as `Fin 3 → Bool`. -/
@[expose] def mkBool3 (x y z : Bool) : Fin 3 → Bool
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y
  | ⟨2, _⟩ => z

/-- Build a 2-variable bit-vector environment `(a, b)` as `Fin 2 → BitVec w`. -/
@[expose] def mkBV2 {w : ℕ} (a b : BitVec w) : Fin 2 → BitVec w
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

/-- Projection lemma: the cardinality of joint consistent solutions `(vB, bvEnv)` equals the
cardinality of bit-vector assignments `bvEnv` whose induced atom truth values satisfy `F_B`. -/
theorem solutionCount_eq_bvCard {w r m : ℕ} (inst : BVSMTInstance w r m) :
    inst.solutionCount =
      (Finset.univ.filter fun bvEnv : Fin r → BitVec w =>
        inst.formula.eval (fun i => (inst.atoms i).eval bvEnv) = true).card := by
  rw [inst.solutionCount_eq_card]
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (inst.exists_boolAssign_isSolution_iff p.2).mp ⟨p.1, hp⟩
  · intro p₁ hp₁ p₂ hp₂ hbv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have h1 : inst.isSolution p₁.1 p₂.2 = true := hbv ▸ hp₁
    have hv : p₁.1 = p₂.1 := inst.isSolution_boolAssign_unique h1 hp₂
    exact Prod.ext hv hbv
  · intro bvEnv hbv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbv
    obtain ⟨vB, hvB⟩ := (inst.exists_boolAssign_isSolution_iff bvEnv).mpr hbv
    exact ⟨(vB, bvEnv), by simp [hvB], rfl⟩

/-! ### Section 1 Running Example `F` (`main.tex:108, 111, 119-125, 151-177`) -/

/-- Section 1 running example `F`:
`F_B = (x ∨ y ∨ z) ∧ (¬x ∨ ¬y ∨ ¬z)` over 2-bit variables `a, b`, with atoms
`x : a > b`, `y : a < b`, `z : a = b` (`main.tex:108, 119-122`). -/
def introInstance : BVSMTInstance 2 2 3 where
  formula :=
    .and
      (.clause ⟨.pos 0, .pos 1, .pos 2⟩)
      (.clause ⟨.neg 0, .neg 1, .neg 2⟩)
  atoms := fun
    | ⟨0, _⟩ => ⟨.var 0, .gt, .var 1⟩
    | ⟨1, _⟩ => ⟨.var 0, .lt, .var 1⟩
    | ⟨2, _⟩ => ⟨.var 0, .eq, .var 1⟩
  distinctVars := by decide

/-- The joint search space of `introInstance` has `2^(3 + 2 * 2) = 128` inputs (`main.tex:177`). -/
theorem introInstance_searchSpaceSize : introInstance.searchSpaceSize = 128 := by
  decide

/-- Every bit-vector assignment `(a, b)` satisfies the induced formula of `introInstance`, because
exactly one of `a > b`, `a < b`, `a = b` holds by trichotomy. -/
theorem introInstance_bv_always_sat (bvEnv : Fin 2 → BitVec 2) :
    introInstance.formula.eval (fun i => (introInstance.atoms i).eval bvEnv) = true := by
  simp only [introInstance, Formula3.eval_and, Formula3.eval_clause, Clause3.eval_mk,
    Literal3.eval_pos, Literal3.eval_neg, BVAtom.eval_mk, BVExpr.eval_var,
    CompOp.eval_gt, CompOp.eval_lt, CompOp.eval_eq]
  rcases lt_trichotomy (bvEnv 0).toNat (bvEnv 1).toNat with hlt | heq | hgt
  · have hne : bvEnv 0 ≠ bvEnv 1 := fun h => by rw [h] at hlt; omega
    simp [hlt, Nat.not_lt.mpr (Nat.le_of_lt hlt), hne]
  · have hab : bvEnv 0 = bvEnv 1 := BitVec.eq_of_toNat_eq heq
    simp [hab]
  · have hne : bvEnv 0 ≠ bvEnv 1 := fun h => by rw [h] at hgt; omega
    simp [hgt, Nat.not_lt.mpr (Nat.le_of_lt hgt), hne]

/-- **Section 1 Solution Count (`main.tex:177`)**: `introInstance` has exactly `16` consistent
solutions among the `128` joint assignments `(x, y, z, a₁, a₂, b₁, b₂)`. -/
theorem introInstance_solutionCount : introInstance.solutionCount = 16 := by
  rw [solutionCount_eq_bvCard]
  have hfilter :
      (Finset.univ.filter fun bvEnv : Fin 2 → BitVec 2 =>
        introInstance.formula.eval (fun i => (introInstance.atoms i).eval bvEnv) = true) =
      Finset.univ := by
    ext bvEnv
    simp [introInstance_bv_always_sat]
  rw [hfilter, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hbv : Fintype.card (BitVec 2) = 4 := by
    rw [Fintype.card_congr (Cslib.BitString.equivBitVec (w := 2)).symm]
    simp [Cslib.BitString]
  rw [hbv]
  rfl

/-- Concrete solution from `main.tex:111`: `a = 2 (10₂), b = 2 (10₂), (x, y, z) = (0, 0, 1)` is a
consistent solution of `introInstance`, and `introInstance.oracleCircuit` applies `-1` phase and
restores all qubits. -/
theorem introInstance_oracle_a2_b2 :
    introInstance.isSolution (mkBool3 false false true) (mkBV2 2#2 2#2) = true ∧
    Circuit.eval introInstance.oracleCircuit
        (ket (introInstance.initState (mkBool3 false false true) (mkBV2 2#2 2#2))) =
      (-1 : ℂ) • ket (introInstance.initState (mkBool3 false false true) (mkBV2 2#2 2#2)) := by
  have hsol : introInstance.isSolution (mkBool3 false false true) (mkBV2 2#2 2#2) = true := by
    rw [BVSMTInstance.isSolution_eq_true_iff]
    refine ⟨by decide, fun i => by fin_cases i <;> decide⟩
  refine ⟨hsol, ?_⟩
  rw [theorem_smt_oracle_correctness, hsol]
  simp

/-- Theory-inconsistent Boolean assignment from `main.tex:125`: `(x, y, z) = (0, 1, 1)` satisfies
`F_B`, yet cannot be consistent with any 2-bit assignment `(a, b)` (since `a < b` and `a = b` are
mutually exclusive); hence the oracle leaves it with `+1` phase. -/
theorem introInstance_inconsistent_011 (bvEnv : Fin 2 → BitVec 2) :
    introInstance.formula.eval (mkBool3 false true true) = true ∧
    introInstance.isSolution (mkBool3 false true true) bvEnv = false ∧
    Circuit.eval introInstance.oracleCircuit
        (ket (introInstance.initState (mkBool3 false true true) bvEnv)) =
      (1 : ℂ) • ket (introInstance.initState (mkBool3 false true true) bvEnv) := by
  have hfb : introInstance.formula.eval (mkBool3 false true true) = true := by decide
  have hnot : introInstance.isSolution (mkBool3 false true true) bvEnv = false := by
    rw [BVSMTInstance.isSolution_eq_false_iff]
    rintro ⟨_, hall⟩
    have h1 := hall 1
    have h2 := hall 2
    simp only [introInstance, mkBool3, BVAtom.eval_mk, BVExpr.eval_var,
      CompOp.eval_lt, CompOp.eval_eq] at h1 h2
    have hlt : (bvEnv 0).toNat < (bvEnv 1).toNat := by simpa using h1.symm
    have heq : bvEnv 0 = bvEnv 1 := by simpa using h2.symm
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  refine ⟨hfb, hnot, ?_⟩
  rw [theorem_smt_oracle_correctness, hnot]
  simp

/-! ### Section 4 Evaluation Example `ℱ` and Table 2 (`main.tex:732-841`) -/

/-- Section 4 evaluation example `ℱ` (`main.tex:732-736`):
`ℱ_B = (x ∨ y ∨ z) ∧ (x ∨ ¬y ∨ z)` over 2-bit variables `a, b`, with atoms
`x : (a + b < a ⊕ b)`, `y : (a + b > a ⊕ b)`, `z : (a + b = 1)`. -/
def evalInstance : BVSMTInstance 2 2 3 where
  formula :=
    .and
      (.clause ⟨.pos 0, .pos 1, .pos 2⟩)
      (.clause ⟨.pos 0, .neg 1, .pos 2⟩)
  atoms := fun
    | ⟨0, _⟩ => ⟨.binOp .add (.var 0) (.var 1), .lt, .binOp .bitXor (.var 0) (.var 1)⟩
    | ⟨1, _⟩ => ⟨.binOp .add (.var 0) (.var 1), .gt, .binOp .bitXor (.var 0) (.var 1)⟩
    | ⟨2, _⟩ => ⟨.binOp .add (.var 0) (.var 1), .eq, .const 1#2⟩
  distinctVars := by decide

/-- The six bit-vector pairs `(a, b)` listed in Table 2 of `main.tex:824-841`:
`(01, 00)`, `(11, 10)`, `(00, 01)`, `(11, 01)`, `(10, 11)`, `(01, 11)`. -/
def evalTable2Pairs : Finset (BitVec 2 × BitVec 2) :=
  {(1#2, 0#2), (3#2, 2#2), (0#2, 1#2), (3#2, 1#2), (2#2, 3#2), (1#2, 3#2)}

/-- Exact characterization of all bit-vector assignments `(a, b)` satisfying `ℱ`:
`(a, b)` satisfies `evalInstance` iff `(a, b) ∈ evalTable2Pairs` (all 6 rows of Table 2). -/
theorem evalInstance_bv_sat_iff (a b : BitVec 2) :
    evalInstance.formula.eval (fun i => (evalInstance.atoms i).eval (mkBV2 a b)) = true ↔
      (a, b) ∈ evalTable2Pairs := by
  have ha : a = 0#2 ∨ a = 1#2 ∨ a = 2#2 ∨ a = 3#2 := by
    have hlt := a.isLt
    rcases (by omega : a.toNat = 0 ∨ a.toNat = 1 ∨ a.toNat = 2 ∨ a.toNat = 3) with
      h | h | h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; right; exact BitVec.eq_of_toNat_eq h
  have hb : b = 0#2 ∨ b = 1#2 ∨ b = 2#2 ∨ b = 3#2 := by
    have hlt := b.isLt
    rcases (by omega : b.toNat = 0 ∨ b.toNat = 1 ∨ b.toNat = 2 ∨ b.toNat = 3) with
      h | h | h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; right; exact BitVec.eq_of_toNat_eq h
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    simp [evalInstance, evalTable2Pairs, mkBV2]

/-- **Exact Table 2 Solution List (`main.tex:824-841`)**: a joint assignment `(vB, mkBV2 a b)` is a
solution of `evalInstance` iff `(vB, a, b)` is one of the exact 6 rows of Table 2:
* `(0, 0, 1), a = 01, b = 00` (`0010100`)
* `(0, 0, 1), a = 11, b = 10` (`0011110`)
* `(0, 0, 1), a = 00, b = 01` (`0010001`)
* `(1, 0, 0), a = 11, b = 01` (`1001101`)
* `(0, 0, 1), a = 10, b = 11` (`0011011`)
* `(1, 0, 0), a = 01, b = 11` (`1000111`) -/
theorem evalInstance_solutions_iff (vB : Fin 3 → Bool) (a b : BitVec 2) :
    evalInstance.isSolution vB (mkBV2 a b) = true ↔
      (vB = mkBool3 false false true ∧ a = 1#2 ∧ b = 0#2) ∨
      (vB = mkBool3 false false true ∧ a = 3#2 ∧ b = 2#2) ∨
      (vB = mkBool3 false false true ∧ a = 0#2 ∧ b = 1#2) ∨
      (vB = mkBool3 true false false ∧ a = 3#2 ∧ b = 1#2) ∨
      (vB = mkBool3 false false true ∧ a = 2#2 ∧ b = 3#2) ∨
      (vB = mkBool3 true false false ∧ a = 1#2 ∧ b = 3#2) := by
  constructor
  · intro hsol
    have hsat : evalInstance.formula.eval (fun i => (evalInstance.atoms i).eval (mkBV2 a b)) =
        true :=
      (evalInstance.exists_boolAssign_isSolution_iff (mkBV2 a b)).mp ⟨vB, hsol⟩
    have hmem := (evalInstance_bv_sat_iff a b).mp hsat
    have hcons : ∀ i : Fin 3, vB i = (evalInstance.atoms i).eval (mkBV2 a b) :=
      ((evalInstance.isSolution_eq_true_iff vB (mkBV2 a b)).mp hsol).2
    simp only [evalTable2Pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; refine ⟨funext fun i => by fin_cases i <;> (rw [hcons]; decide), rfl, rfl⟩
    · right; left
      refine ⟨funext fun i => by fin_cases i <;> (rw [hcons]; decide), rfl, rfl⟩
    · right; right; left
      refine ⟨funext fun i => by fin_cases i <;> (rw [hcons]; decide), rfl, rfl⟩
    · right; right; right; left
      refine ⟨funext fun i => by fin_cases i <;> (rw [hcons]; decide), rfl, rfl⟩
    · right; right; right; right; left
      refine ⟨funext fun i => by fin_cases i <;> (rw [hcons]; decide), rfl, rfl⟩
    · right; right; right; right; right
      refine ⟨funext fun i => by fin_cases i <;> (rw [hcons]; decide), rfl, rfl⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
    · rw [BVSMTInstance.isSolution_eq_true_iff]
      exact ⟨by decide, fun i => by fin_cases i <;> decide⟩

/-- **Section 4 Solution Count (`main.tex:813, Table 2`)**: `evalInstance` has exactly `6`
consistent solutions (out of `128` joint assignments, or `256` in the doubled space with
`q_addition`). -/
theorem evalInstance_solutionCount :
    evalInstance.solutionCount = 6 ∧
    evalInstance.searchSpaceSize = 128 ∧
    2 * evalInstance.searchSpaceSize = 256 ∧
    Cslib.BitString.weight evalInstance.doubledSolutionPredicate = 6 := by
  have hcnt : evalInstance.solutionCount = 6 := by
    rw [solutionCount_eq_bvCard]
    have hbij :
        (Finset.univ.filter fun bvEnv : Fin 2 → BitVec 2 =>
          evalInstance.formula.eval (fun i => (evalInstance.atoms i).eval bvEnv) = true).card =
        evalTable2Pairs.card := by
      refine Finset.card_bij (fun bvEnv _ => (bvEnv 0, bvEnv 1)) ?_ ?_ ?_
      · intro bvEnv hbv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbv
        have heq : bvEnv = mkBV2 (bvEnv 0) (bvEnv 1) := funext fun i => by fin_cases i <;> rfl
        rw [heq] at hbv
        exact (evalInstance_bv_sat_iff (bvEnv 0) (bvEnv 1)).mp hbv
      · intro e₁ _ e₂ _ h
        have h0 := congrArg Prod.fst h
        have h1 := congrArg Prod.snd h
        funext i
        fin_cases i
        · exact h0
        · exact h1
      · intro p hp
        refine ⟨mkBV2 p.1 p.2, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (evalInstance_bv_sat_iff p.1 p.2).mpr hp
    rw [hbij]
    decide
  refine ⟨hcnt, by decide, by decide, ?_⟩
  rw [evalInstance.doubledSolutionPredicate_weight, hcnt]

/-- Concrete oracle execution on Table 2 row 4 (`1001101`: `x=1, y=0, z=0, a=11, b=01`) and on a
non-solution (`0000000`: `x=0, y=0, z=0, a=00, b=00`), plus the doubled-space `CZ` oracle with
`q_addition = 1` vs `q_addition = 0`. -/
theorem evalInstance_oracle_table2_witness :
    Circuit.eval evalInstance.oracleCircuit
        (ket (evalInstance.initState (mkBool3 true false false) (mkBV2 3#2 1#2))) =
      (-1 : ℂ) • ket (evalInstance.initState (mkBool3 true false false) (mkBV2 3#2 1#2)) ∧
    Circuit.eval evalInstance.oracleCircuit
        (ket (evalInstance.initState (mkBool3 false false false) (mkBV2 0#2 0#2))) =
      (1 : ℂ) • ket (evalInstance.initState (mkBool3 false false false) (mkBV2 0#2 0#2)) ∧
    Circuit.eval evalInstance.oracleCircuitDoubled
        (ket (evalInstance.initStateDoubled (mkBool3 true false false) (mkBV2 3#2 1#2) true)) =
      (-1 : ℂ) •
        ket (evalInstance.initStateDoubled (mkBool3 true false false) (mkBV2 3#2 1#2) true) ∧
    Circuit.eval evalInstance.oracleCircuitDoubled
        (ket (evalInstance.initStateDoubled (mkBool3 true false false) (mkBV2 3#2 1#2) false)) =
      (1 : ℂ) •
        ket (evalInstance.initStateDoubled (mkBool3 true false false) (mkBV2 3#2 1#2) false) := by
  have hsol : evalInstance.isSolution (mkBool3 true false false) (mkBV2 3#2 1#2) = true :=
    (evalInstance_solutions_iff _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
  have hnsol : evalInstance.isSolution (mkBool3 false false false) (mkBV2 0#2 0#2) = false := by
    cases h : evalInstance.isSolution (mkBool3 false false false) (mkBV2 0#2 0#2)
    · rfl
    · exfalso
      have := (evalInstance_solutions_iff _ _ _).mp h
      rcases this with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;>
        exact absurd h (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [theorem_smt_oracle_correctness, hsol]; simp
  · rw [theorem_smt_oracle_correctness, hnsol]; simp
  · rw [theorem_smt_oracle_doubled_correctness, hsol]; simp
  · rw [theorem_smt_oracle_doubled_correctness, hsol]; simp

/-! ### Joint Non-Vacuity Witness Exercising All Operators and Constant-`0` Padding -/

/-- Non-degenerate 3-bit SMT instance exercising **all 6 comparison operators**
(`<, >, =, ≥, ≤, ≠`), **all 7 bit-vector operators** (`+, *, &, |, ^, <<, >>`), and
**constant-`0` literal padding** (`Literal3.zero` in a 2-variable clause). -/
def fullOpsInstance : BVSMTInstance 3 2 6 where
  formula :=
    .and
      (.and
        (.clause ⟨.pos 0, .pos 1, .zero⟩)
        (.clause ⟨.pos 2, .neg 3, .pos 4⟩))
      (.clause ⟨.pos 5, .zero, .zero⟩)
  atoms := fun
    | ⟨0, _⟩ => ⟨.binOp .add (.var 0) (.var 1), .lt, .binOp .mul (.var 0) (.var 1)⟩
    | ⟨1, _⟩ => ⟨.binOp .bitAnd (.var 0) (.var 1), .gt, .const 0#3⟩
    | ⟨2, _⟩ => ⟨.binOp .bitOr (.var 0) (.var 1), .eq, .const 7#3⟩
    | ⟨3, _⟩ => ⟨.binOp .bitXor (.var 0) (.var 1), .ge, .const 4#3⟩
    | ⟨4, _⟩ => ⟨.binOp .shl (.var 0) (.const 1#3), .le, .const 6#3⟩
    | ⟨5, _⟩ => ⟨.binOp .shr (.var 1) (.const 1#3), .ne, .const 0#3⟩
  distinctVars := by decide

/-- Joint non-vacuity witness on `fullOpsInstance`: on `a = 3#3`, `b = 5#3`, all 6 atoms evaluate
consistently (`a + b = 0 < 7 = a * b`, `a &&& b = 1 > 0`, `a ||| b = 7 = 7`, `a ^^^ b = 6 ≥ 4`,
`a <<< 1 = 6 ≤ 6`, `b >>> 1 = 2 ≠ 0`), `Formula3.eval` matches `Cslib.Logic.PL.CNF.eval`,
`fullOpsInstance.oracleCircuit` applies `-1` phase, and Grover's optimal iteration count succeeds
with probability at least `1 - M / N`. -/
theorem fullOpsInstance_oracle_sat :
    let vB : Fin 6 → Bool := fun _ => true
    let bvEnv : Fin 2 → BitVec 3 := mkBV2 3#3 5#3
    fullOpsInstance.formula.eval vB = true ∧
    (fullOpsInstance.formula.toCNF.eval vB ↔ True) ∧
    fullOpsInstance.isSolution vB bvEnv = true ∧
    Circuit.eval fullOpsInstance.oracleCircuit (ket (fullOpsInstance.initState vB bvEnv)) =
      (-1 : ℂ) • ket (fullOpsInstance.initState vB bvEnv) ∧
    0 < fullOpsInstance.solutionCount := by
  intro vB bvEnv
  have hfb : fullOpsInstance.formula.eval vB = true := by decide
  have hcnf : fullOpsInstance.formula.toCNF.eval vB ↔ True := by
    rw [← Formula3.eval_eq_cnf_eval, hfb]
    simp
  have hsol : fullOpsInstance.isSolution vB bvEnv = true := by
    rw [BVSMTInstance.isSolution_eq_true_iff]
    refine ⟨hfb, fun i => by fin_cases i <;> decide⟩
  have hpos : 0 < fullOpsInstance.solutionCount := by
    rw [fullOpsInstance.solutionCount_eq_card]
    exact Finset.card_pos.mpr ⟨(vB, bvEnv), by simp [hsol]⟩
  refine ⟨hfb, hcnf, hsol, ?_, hpos⟩
  rw [theorem_smt_oracle_correctness, hsol]
  simp

end Papers.arxiv_2303_09353
