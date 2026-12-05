module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenhao Shi, Hao Chen, Ruibang Liu,
   Guoqiang Li, "Data-Flow-Based Normalization Generation Algorithm of R1CS for Zero-Knowledge
   Proof", arXiv:2309.04274, https://arxiv.org/abs/2309.04274. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2309_04274.Defs
public import Papers.arxiv_2309_04274.RNodeGraph
public import Papers.arxiv_2309_04274.WeightedPageRank

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# R1CS Normalization Pipeline, Paradigm Soundness, and Canonicality (`arXiv:2309.04274`)

This module formalizes the normalization transformations, sorting rules, soundness/existence
theorems, uniqueness criteria, and symmetry obstructions from Sections 2.3 and 4.5–4.6 of Shi,
Chen, Liu, and Li (`arXiv:2309.04274`, `main.tex`):

* Section 2.3 normalization identities (`main.tex:191-199`): splitting mixed quadratic constraints
  and merging linear chains preserve existential satisfiability.
* Stage 1 (`decomposeR1CS`, Requirement 1, `main.tex:180`): computable decomposition of an
  arbitrary R1CS over a commutative ring into a semantically equivalent R1CS whose non-linear
  constraints are all pure variable multiplications `x_a * x_b = x_c`.
* Stage 2 (`exists_req1_req2_equivalent`, Requirement 2, `main.tex:181`): terminating elimination
  of linear-chain intermediate variables preserving Requirement 1 and interface semantics.
* Stage 3 (`canonicalizeR1CS`, Requirement 3 and Sections 4.5–4.6, `main.tex:182, 540-608`):
  quadratic variable sorting keys, Eq. (9) newly introduced linear variable weights
  (`main.tex:604`), canonical row/variable ordering with `×` before `+`, and end-to-end paradigm
  existence (`exists_r1cs_paradigm`).
* Canonicality and sharpness: exact matrix uniqueness (`canonicalizeR1CS_unique_of_injective`)
  under arbitrary constraint reordering, variable permutation, and quadratic `A ↔ B` swaps
  whenever sorting keys are tie-free, paired with the concrete automorphism obstruction
  (`exists_automorphic_r1cs_tied_scores`) showing that tie-free keys are strictly necessary.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2309_04274

/-! ### Section 2.3: Concrete Constraint Splitting and Linear Merging Equivalences -/

section ConcreteIdentities

variable {F : Type*} [CommRing F]

/-- Splitting a mixed quadratic-plus-linear constraint (`main.tex:192`):
`a * b + c + d = f ↔ ∃ r, a * b = r ∧ r + c + d = f`. -/
theorem split_quad_add_equiv (a b c d f : F) :
    a * b + c + d = f ↔ ∃ r : F, a * b = r ∧ r + c + d = f := by
  constructor
  · intro h
    exact ⟨a * b, rfl, h⟩
  · rintro ⟨r, rfl, h⟩
    exact h

/-- Splitting a constant-scaled quadratic constraint (`main.tex:193`):
`5 * a * b = c ↔ ∃ r, 5 * a = r ∧ r * b = c`. -/
theorem split_scaled_quad_equiv (a b c : F) :
    5 * a * b = c ↔ ∃ r : F, 5 * a = r ∧ r * b = c := by
  constructor
  · intro h
    exact ⟨5 * a, rfl, h⟩
  · rintro ⟨r, rfl, h⟩
    exact h

/-- Merging consecutive linear constraints by eliminating intermediate variable `c`
(`main.tex:198`): `(∃ c, a + b = c ∧ c + d = e) ↔ a + b + d = e`. -/
theorem merge_linear_equiv (a b d e : F) :
    (∃ c : F, a + b = c ∧ c + d = e) ↔ a + b + d = e := by
  constructor
  · rintro ⟨c, rfl, h⟩
    exact h
  · intro h
    exact ⟨a + b, rfl, h⟩

end ConcreteIdentities

/-! ### Stage 1: General Quadratic Decomposition (Requirement 1, `main.tex:180`) -/

section Stage1Decomposition

variable {F : Type*} [CommRing F] {m n : ℕ}

/-- Auxiliary variable index `(i, t)` (`t = 0, 1, 2` for `A_i · x`, `B_i · x`, `C_i · x`) inside
`Fin (n + m * 3)`. -/
private def auxVarIdx (i : Fin m) (t : Fin 3) : Fin (n + m * 3) :=
  Fin.natAdd n (finProdFinEquiv (i, t))

/-- Pad a length-`(n + 1)` coefficient vector with zeros on the `m * 3` auxiliary variables. -/
private def padCoeffVec (v : Fin (n + 1) → F) : Fin (n + m * 3 + 1) → F :=
  Fin.cases (v 0) (Fin.addCases (fun j : Fin n ↦ v j.succ) (fun _ : Fin (m * 3) ↦ 0))

/-- Restrict an extended assignment on `Fin (n + m * 3 + 1)` to the original `n + 1` entries. -/
private def restrictAssign (x : Fin (n + m * 3 + 1) → F) : Fin (n + 1) → F :=
  Fin.cases (x 0) (fun j : Fin n ↦ x (Fin.castAdd (m * 3) j).succ)

private theorem padCoeffVec_dotProduct (v : Fin (n + 1) → F) (x : Fin (n + m * 3 + 1) → F) :
    padCoeffVec (m := m) v ⬝ᵥ x = v ⬝ᵥ restrictAssign x := by
  simp only [dotProduct, Fin.sum_univ_succ, padCoeffVec, restrictAssign, Fin.cases_zero,
    Fin.cases_succ]
  congr 1
  rw [Fin.sum_univ_add]
  have hzero :
      ∑ k : Fin (m * 3),
          Fin.addCases (fun j : Fin n ↦ v j.succ) (fun _ : Fin (m * 3) ↦ (0 : F))
            (Fin.natAdd n k) * x (Fin.natAdd n k).succ = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

private theorem dotProduct_single_eq {k : ℕ} (j : Fin k) (x : Fin k → F) :
    (Pi.single j (1 : F)) ⬝ᵥ x = x j := by
  classical
  simp [dotProduct, Pi.single_apply]

/-- Computable Requirement-1 decomposition of an arbitrary `R1CS F m n` into an
`R1CS F (m * 4) (n + m * 3)`: each constraint `i` is split into three linear definitions
`u_i = A_i · x`, `v_i = B_i · x`, `w_i = C_i · x` and one pure quadratic constraint
`u_i * v_i = w_i` (`main.tex:180, 188-194`). -/
def decomposeR1CS (R : R1CS F m n) : R1CS F (m * 4) (n + m * 3) where
  A := Matrix.of fun r ↦
    match finProdFinEquiv.symm r with
    | (i, 0) => padCoeffVec (m := m) (R.A i)
    | (i, 1) => padCoeffVec (m := m) (R.B i)
    | (i, 2) => padCoeffVec (m := m) (R.C i)
    | (i, 3) => Pi.single (auxVarIdx (n := n) i 0).succ 1
  B := Matrix.of fun r ↦
    match finProdFinEquiv.symm r with
    | (_, 0) => Pi.single 0 1
    | (_, 1) => Pi.single 0 1
    | (_, 2) => Pi.single 0 1
    | (i, 3) => Pi.single (auxVarIdx (n := n) i 1).succ 1
  C := Matrix.of fun r ↦
    match finProdFinEquiv.symm r with
    | (i, 0) => Pi.single (auxVarIdx (n := n) i 0).succ 1
    | (i, 1) => Pi.single (auxVarIdx (n := n) i 1).succ 1
    | (i, 2) => Pi.single (auxVarIdx (n := n) i 2).succ 1
    | (i, 3) => Pi.single (auxVarIdx (n := n) i 2).succ 1

private theorem decomposeR1CS_row_zero (R : R1CS F m n) (i : Fin m) :
    (decomposeR1CS R).A (finProdFinEquiv (i, 0)) = padCoeffVec (m := m) (R.A i) ∧
    (decomposeR1CS R).B (finProdFinEquiv (i, 0)) = Pi.single 0 1 ∧
    (decomposeR1CS R).C (finProdFinEquiv (i, 0)) = Pi.single (auxVarIdx (n := n) i 0).succ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> funext j <;>
    · dsimp only [decomposeR1CS, Matrix.of_apply]
      rw [Equiv.symm_apply_apply]

private theorem decomposeR1CS_row_one (R : R1CS F m n) (i : Fin m) :
    (decomposeR1CS R).A (finProdFinEquiv (i, 1)) = padCoeffVec (m := m) (R.B i) ∧
    (decomposeR1CS R).B (finProdFinEquiv (i, 1)) = Pi.single 0 1 ∧
    (decomposeR1CS R).C (finProdFinEquiv (i, 1)) = Pi.single (auxVarIdx (n := n) i 1).succ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> funext j <;>
    · dsimp only [decomposeR1CS, Matrix.of_apply]
      rw [Equiv.symm_apply_apply]

private theorem decomposeR1CS_row_two (R : R1CS F m n) (i : Fin m) :
    (decomposeR1CS R).A (finProdFinEquiv (i, 2)) = padCoeffVec (m := m) (R.C i) ∧
    (decomposeR1CS R).B (finProdFinEquiv (i, 2)) = Pi.single 0 1 ∧
    (decomposeR1CS R).C (finProdFinEquiv (i, 2)) = Pi.single (auxVarIdx (n := n) i 2).succ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> funext j <;>
    · dsimp only [decomposeR1CS, Matrix.of_apply]
      rw [Equiv.symm_apply_apply]

private theorem decomposeR1CS_row_three (R : R1CS F m n) (i : Fin m) :
    (decomposeR1CS R).A (finProdFinEquiv (i, 3)) = Pi.single (auxVarIdx (n := n) i 0).succ 1 ∧
    (decomposeR1CS R).B (finProdFinEquiv (i, 3)) = Pi.single (auxVarIdx (n := n) i 1).succ 1 ∧
    (decomposeR1CS R).C (finProdFinEquiv (i, 3)) = Pi.single (auxVarIdx (n := n) i 2).succ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> funext j <;>
    · dsimp only [decomposeR1CS, Matrix.of_apply]
      rw [Equiv.symm_apply_apply]

/-- Every row of `decomposeR1CS R` is either a pure quadratic constraint or a linear constraint
(Requirement 1 of Definition 2.5, `main.tex:180`). -/
theorem decomposeR1CS_satisfiesReq1 (R : R1CS F m n) : (decomposeR1CS R).SatisfiesReq1 := by
  rw [R1CS.satisfiesReq1_iff]
  intro r
  obtain ⟨⟨i, t⟩, rfl⟩ := finProdFinEquiv.surjective r
  have hconst0 : R1CS.IsConstVec (Pi.single (0 : Fin (n + m * 3 + 1)) (1 : F)) := by
    rw [R1CS.isConstVec_iff]
    intro j
    exact Pi.single_eq_of_ne (Fin.succ_ne_zero j) 1
  fin_cases t
  · right; rw [R1CS.isLinearRow_iff]; right
    change R1CS.IsConstVec ((decomposeR1CS R).B (finProdFinEquiv (i, 0)))
    rw [(decomposeR1CS_row_zero R i).2.1]; exact hconst0
  · right; rw [R1CS.isLinearRow_iff]; right
    change R1CS.IsConstVec ((decomposeR1CS R).B (finProdFinEquiv (i, 1)))
    rw [(decomposeR1CS_row_one R i).2.1]; exact hconst0
  · right; rw [R1CS.isLinearRow_iff]; right
    change R1CS.IsConstVec ((decomposeR1CS R).B (finProdFinEquiv (i, 2)))
    rw [(decomposeR1CS_row_two R i).2.1]; exact hconst0
  · left; rw [R1CS.isPureQuadraticRow_iff]
    obtain ⟨hA, hB, hC⟩ := decomposeR1CS_row_three R i
    exact ⟨auxVarIdx i 0, auxVarIdx i 1, auxVarIdx i 2, hA, hB, hC⟩

/-- `decomposeR1CS R` is semantically equivalent to `R` on all `n` original variables. -/
theorem decomposeR1CS_semanticallyEquivOn (R : R1CS F m n) :
    R.SemanticallyEquivOn (decomposeR1CS R) (Function.Embedding.refl (Fin n))
      (Fin.castAddEmb (m * 3)) := by
  rw [R1CS.semanticallyEquivOn_iff]
  intro y
  constructor
  · rintro ⟨x, hsat, hy⟩
    rw [R1CS.satisfies_iff] at hsat
    rcases hsat with ⟨hx0, hrows⟩
    let auxVal : Fin (m * 3) → F := fun k ↦
      match finProdFinEquiv.symm k with
      | (i, 0) => R.A i ⬝ᵥ x
      | (i, 1) => R.B i ⬝ᵥ x
      | (i, 2) => R.C i ⬝ᵥ x
    let x' : Fin (n + m * 3 + 1) → F :=
      Fin.cases (1 : F) (Fin.addCases (fun j : Fin n ↦ x j.succ) auxVal)
    have hrest : restrictAssign x' = x := by
      funext j
      refine Fin.cases ?_ ?_ j
      · simp [restrictAssign, x', hx0]
      · intro k
        simp [restrictAssign, x']
    have haux : ∀ (i : Fin m) (t : Fin 3),
        x' (auxVarIdx (n := n) i t).succ =
          match t with
          | 0 => R.A i ⬝ᵥ x
          | 1 => R.B i ⬝ᵥ x
          | 2 => R.C i ⬝ᵥ x := by
      intro i t
      dsimp only [x', auxVarIdx, auxVal]
      rw [Fin.cases_succ, Fin.addCases_right, Equiv.symm_apply_apply]
      fin_cases t <;> rfl
    refine ⟨x', (R1CS.satisfies_iff).mpr ⟨rfl, fun r ↦ ?_⟩, fun j ↦ by simpa [x'] using hy j⟩
    rw [R1CS.satisfiesRow_iff]
    obtain ⟨⟨i, t⟩, rfl⟩ := finProdFinEquiv.surjective r
    fin_cases t
    · obtain ⟨hA, hB, hC⟩ := decomposeR1CS_row_zero R i
      change ((decomposeR1CS R).A (finProdFinEquiv (i, 0)) ⬝ᵥ x') *
          ((decomposeR1CS R).B (finProdFinEquiv (i, 0)) ⬝ᵥ x') =
        (decomposeR1CS R).C (finProdFinEquiv (i, 0)) ⬝ᵥ x'
      rw [hA, hB, hC, padCoeffVec_dotProduct, hrest, dotProduct_single_eq, dotProduct_single_eq,
        haux i 0]
      simp [x']
    · obtain ⟨hA, hB, hC⟩ := decomposeR1CS_row_one R i
      change ((decomposeR1CS R).A (finProdFinEquiv (i, 1)) ⬝ᵥ x') *
          ((decomposeR1CS R).B (finProdFinEquiv (i, 1)) ⬝ᵥ x') =
        (decomposeR1CS R).C (finProdFinEquiv (i, 1)) ⬝ᵥ x'
      rw [hA, hB, hC, padCoeffVec_dotProduct, hrest, dotProduct_single_eq, dotProduct_single_eq,
        haux i 1]
      simp [x']
    · obtain ⟨hA, hB, hC⟩ := decomposeR1CS_row_two R i
      change ((decomposeR1CS R).A (finProdFinEquiv (i, 2)) ⬝ᵥ x') *
          ((decomposeR1CS R).B (finProdFinEquiv (i, 2)) ⬝ᵥ x') =
        (decomposeR1CS R).C (finProdFinEquiv (i, 2)) ⬝ᵥ x'
      rw [hA, hB, hC, padCoeffVec_dotProduct, hrest, dotProduct_single_eq, dotProduct_single_eq,
        haux i 2]
      simp [x']
    · obtain ⟨hA, hB, hC⟩ := decomposeR1CS_row_three R i
      change ((decomposeR1CS R).A (finProdFinEquiv (i, 3)) ⬝ᵥ x') *
          ((decomposeR1CS R).B (finProdFinEquiv (i, 3)) ⬝ᵥ x') =
        (decomposeR1CS R).C (finProdFinEquiv (i, 3)) ⬝ᵥ x'
      rw [hA, hB, hC, dotProduct_single_eq, dotProduct_single_eq, dotProduct_single_eq,
        haux i 0, haux i 1, haux i 2]
      exact (R1CS.satisfiesRow_iff).mp (hrows i)
  · rintro ⟨x', hsat', hy⟩
    rw [R1CS.satisfies_iff] at hsat'
    rcases hsat' with ⟨hx0, hrows⟩
    refine ⟨restrictAssign x', (R1CS.satisfies_iff).mpr
      ⟨by simpa [restrictAssign] using hx0, fun i ↦ ?_⟩,
      fun j ↦ by simpa [restrictAssign] using hy j⟩
    have h0 := (R1CS.satisfiesRow_iff).mp (hrows (finProdFinEquiv (i, 0)))
    have h1 := (R1CS.satisfiesRow_iff).mp (hrows (finProdFinEquiv (i, 1)))
    have h2 := (R1CS.satisfiesRow_iff).mp (hrows (finProdFinEquiv (i, 2)))
    have h3 := (R1CS.satisfiesRow_iff).mp (hrows (finProdFinEquiv (i, 3)))
    obtain ⟨hA0, hB0, hC0⟩ := decomposeR1CS_row_zero R i
    obtain ⟨hA1, hB1, hC1⟩ := decomposeR1CS_row_one R i
    obtain ⟨hA2, hB2, hC2⟩ := decomposeR1CS_row_two R i
    obtain ⟨hA3, hB3, hC3⟩ := decomposeR1CS_row_three R i
    rw [hA0, hB0, hC0, padCoeffVec_dotProduct, dotProduct_single_eq, dotProduct_single_eq,
      hx0, mul_one] at h0
    rw [hA1, hB1, hC1, padCoeffVec_dotProduct, dotProduct_single_eq, dotProduct_single_eq,
      hx0, mul_one] at h1
    rw [hA2, hB2, hC2, padCoeffVec_dotProduct, dotProduct_single_eq, dotProduct_single_eq,
      hx0, mul_one] at h2
    rw [hA3, hB3, hC3, dotProduct_single_eq, dotProduct_single_eq, dotProduct_single_eq] at h3
    rw [R1CS.satisfiesRow_iff, h0, h1, h2]
    exact h3

end Stage1Decomposition

/-! ### Stage 2: Eliminating Linear Intermediate Variables (Requirement 2, `main.tex:181`) -/

section Stage2LinearElimination

variable {F : Type*} [CommRing F]

/-- Single elimination step: given an R1CS with `m + 1` rows satisfying Requirement 1 and a
linear definer row `i₀` for a non-external variable `v₀`, substitute row `i₀` into all other
linear rows and drop row `i₀`, preserving Requirement 1 and interface semantics. -/
private theorem eliminateLinearVarStep {m n k : ℕ} (R : R1CS F (m + 1) n) (ι : Fin k ↪ Fin n)
    (i₀ : Fin (m + 1)) (v₀ : Fin n) (hreq1 : R.SatisfiesReq1)
    (hv₀_ext : v₀ ∉ Set.range ι) (hdef : R.IsLinearDefinerOf i₀ v₀) :
    ∃ R' : R1CS F m n, R'.SatisfiesReq1 ∧ R.SemanticallyEquivOn R' ι ι := by
  classical
  rw [R1CS.isLinearDefinerOf_iff] at hdef
  rcases hdef with ⟨hlin₀, hnotquad, u, hu⟩
  have hcoeff₀ : R.linearRowVarCoeff i₀ v₀ = (u : F) := hu.symm
  let α : Fin (m + 1) → F := fun j ↦ R.linearRowVarCoeff j v₀ * (u⁻¹ : Fˣ)
  let R' : R1CS F m n :=
    { A := Matrix.of fun j ↦
        let j' := i₀.succAbove j
        if R.IsLinearRow j' then
          Fin.cases (R.linearRowConst j' - α j' * R.linearRowConst i₀)
            (fun w : Fin n ↦ R.linearRowVarCoeff j' w - α j' * R.linearRowVarCoeff i₀ w)
        else R.A j'
      B := Matrix.of fun j ↦
        let j' := i₀.succAbove j
        if R.IsLinearRow j' then Pi.single 0 1 else R.B j'
      C := Matrix.of fun j ↦
        let j' := i₀.succAbove j
        if R.IsLinearRow j' then 0 else R.C j' }
  have hR'_lin_row : ∀ (j : Fin m), R.IsLinearRow (i₀.succAbove j) →
      R'.IsLinearRow j ∧
      R'.linearRowConst j = R.linearRowConst (i₀.succAbove j) -
        α (i₀.succAbove j) * R.linearRowConst i₀ ∧
      ∀ w : Fin n, R'.linearRowVarCoeff j w =
        R.linearRowVarCoeff (i₀.succAbove j) w -
          α (i₀.succAbove j) * R.linearRowVarCoeff i₀ w := by
    intro j hj
    refine ⟨(R1CS.isLinearRow_iff).mpr (Or.inr ((R1CS.isConstVec_iff).mpr fun w ↦ ?_)), ?_,
      fun w ↦ ?_⟩
    · simp only [R', Matrix.of_apply, hj, ite_true]
      exact Pi.single_eq_of_ne (Fin.succ_ne_zero w) 1
    · rw [R1CS.linearRowConst_eq]
      simp [R', hj]
    · rw [R1CS.linearRowVarCoeff_eq]
      simp only [R', Matrix.of_apply, hj, ite_true, Fin.cases_succ,
        Pi.single_eq_same, mul_one, Pi.zero_apply, sub_zero]
      have h0 : (Pi.single (0 : Fin (n + 1)) (1 : F) : Fin (n + 1) → F) w.succ = 0 := by
        simp [Fin.succ_ne_zero]
      rw [h0, mul_zero, add_zero]
  have hR'_quad_row : ∀ (j : Fin m), ¬ R.IsLinearRow (i₀.succAbove j) →
      R'.A j = R.A (i₀.succAbove j) ∧
      R'.B j = R.B (i₀.succAbove j) ∧
      R'.C j = R.C (i₀.succAbove j) := by
    intro j hj
    refine ⟨?_, ?_, ?_⟩ <;> funext w <;> simp [R', hj]
  have hR'_req1 : R'.SatisfiesReq1 := by
    rw [R1CS.satisfiesReq1_iff]
    intro j
    by_cases hj : R.IsLinearRow (i₀.succAbove j)
    · exact Or.inr (hR'_lin_row j hj).1
    · left
      have hq : R.IsPureQuadraticRow (i₀.succAbove j) :=
        ((R1CS.satisfiesReq1_iff).mp hreq1 (i₀.succAbove j)).resolve_right hj
      rw [R1CS.isPureQuadraticRow_iff] at hq ⊢
      rcases hq with ⟨a, b, c, hA, hB, hC⟩
      refine ⟨a, b, c, ?_, ?_, ?_⟩
      · ext w; simp [R', hj, hA]
      · ext w; simp [R', hj, hB]
      · ext w; simp [R', hj, hC]
  have hα_cancel : ∀ j : Fin (m + 1),
      R.linearRowVarCoeff j v₀ - α j * R.linearRowVarCoeff i₀ v₀ = 0 := by
    intro j
    simp only [α, hcoeff₀, mul_assoc]
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, sub_self]
  refine ⟨R', hR'_req1, (R1CS.semanticallyEquivOn_iff).mpr fun y ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨x, hsat, hy⟩
    rw [R1CS.satisfies_iff] at hsat
    rcases hsat with ⟨hx0, hrows⟩
    have hlin₀_eq : R.linearRowConst i₀ + ∑ w : Fin n, R.linearRowVarCoeff i₀ w * x w.succ = 0 :=
      (R.satisfiesRow_iff_linear hlin₀ hx0).mp (hrows i₀)
    refine ⟨x, (R1CS.satisfies_iff).mpr ⟨hx0, fun j ↦ ?_⟩, hy⟩
    by_cases hj : R.IsLinearRow (i₀.succAbove j)
    · obtain ⟨hlin', hconst', hcoeff'⟩ := hR'_lin_row j hj
      rw [R'.satisfiesRow_iff_linear hlin' hx0, hconst']
      simp_rw [hcoeff']
      have hlinj_eq :
          R.linearRowConst (i₀.succAbove j) +
            ∑ w : Fin n, R.linearRowVarCoeff (i₀.succAbove j) w * x w.succ = 0 :=
        (R.satisfiesRow_iff_linear hj hx0).mp (hrows (i₀.succAbove j))
      have hsum_split :
          ∑ w : Fin n,
              (R.linearRowVarCoeff (i₀.succAbove j) w -
                α (i₀.succAbove j) * R.linearRowVarCoeff i₀ w) * x w.succ =
            (∑ w : Fin n, R.linearRowVarCoeff (i₀.succAbove j) w * x w.succ) -
              α (i₀.succAbove j) * (∑ w : Fin n, R.linearRowVarCoeff i₀ w * x w.succ) := by
        simp_rw [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsum_split]
      have hcombine :
          R.linearRowConst (i₀.succAbove j) - α (i₀.succAbove j) * R.linearRowConst i₀ +
              ((∑ w : Fin n, R.linearRowVarCoeff (i₀.succAbove j) w * x w.succ) -
                α (i₀.succAbove j) * (∑ w : Fin n, R.linearRowVarCoeff i₀ w * x w.succ)) =
            (R.linearRowConst (i₀.succAbove j) +
                ∑ w : Fin n, R.linearRowVarCoeff (i₀.succAbove j) w * x w.succ) -
              α (i₀.succAbove j) *
                (R.linearRowConst i₀ + ∑ w : Fin n, R.linearRowVarCoeff i₀ w * x w.succ) := by
        ring
      rw [hcombine, hlinj_eq, hlin₀_eq, mul_zero, sub_zero]
    · have hrowj := hrows (i₀.succAbove j)
      obtain ⟨hA, hB, hC⟩ := hR'_quad_row j hj
      rw [R1CS.satisfiesRow_iff] at hrowj ⊢
      rw [hA, hB, hC]
      exact hrowj
  · rintro ⟨x', hsat', hy'⟩
    rw [R1CS.satisfies_iff] at hsat'
    rcases hsat' with ⟨hx0', hrows'⟩
    let val : F := -(u⁻¹ : Fˣ) *
      (R.linearRowConst i₀ +
        ∑ w ∈ Finset.univ.erase v₀, R.linearRowVarCoeff i₀ w * x' w.succ)
    let x : Fin (n + 1) → F := Function.update x' v₀.succ val
    have hx0 : x 0 = 1 := by
      simp only [x, Function.update_of_ne (Fin.succ_ne_zero v₀).symm, hx0']
    have hx_ne : ∀ w : Fin n, w ≠ v₀ → x w.succ = x' w.succ := by
      intro w hw
      simp [x, Function.update_of_ne (Fin.succ_injective n |>.ne hw)]
    have hrow₀_lin :
        R.linearRowConst i₀ + ∑ w : Fin n, R.linearRowVarCoeff i₀ w * x w.succ = 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]
      have herase :
          ∑ w ∈ Finset.univ.erase v₀, R.linearRowVarCoeff i₀ w * x w.succ =
            ∑ w ∈ Finset.univ.erase v₀, R.linearRowVarCoeff i₀ w * x' w.succ := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [hx_ne w (Finset.ne_of_mem_erase hw)]
      rw [herase]
      have hxv₀ : x v₀.succ = val := by simp [x]
      rw [hxv₀, hcoeff₀]
      have hcancel : (u : F) * val =
          -(R.linearRowConst i₀ +
            ∑ w ∈ Finset.univ.erase v₀, R.linearRowVarCoeff i₀ w * x' w.succ) := by
        simp only [val, neg_mul, mul_neg, ← mul_assoc]
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      have hrearr :
          R.linearRowConst i₀ +
              ((u : F) * val +
                ∑ w ∈ Finset.univ.erase v₀, R.linearRowVarCoeff i₀ w * x' w.succ) =
            (u : F) * val +
              (R.linearRowConst i₀ +
                ∑ w ∈ Finset.univ.erase v₀, R.linearRowVarCoeff i₀ w * x' w.succ) := by
        ring
      rw [hrearr, hcancel, neg_add_cancel]
    refine ⟨x, (R1CS.satisfies_iff).mpr ⟨hx0, fun i ↦ ?_⟩, fun t ↦ ?_⟩
    · by_cases hi : i = i₀
      · subst hi
        exact (R.satisfiesRow_iff_linear hlin₀ hx0).mpr hrow₀_lin
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        by_cases hj : R.IsLinearRow (i₀.succAbove j)
        · obtain ⟨hlin', hconst', hcoeff'⟩ := hR'_lin_row j hj
          have hrowj' : R'.linearRowConst j +
              ∑ w : Fin n, R'.linearRowVarCoeff j w * x' w.succ = 0 :=
            (R'.satisfiesRow_iff_linear hlin' hx0').mp (hrows' j)
          have hsum_eq :
              ∑ w : Fin n, R'.linearRowVarCoeff j w * x w.succ =
                ∑ w : Fin n, R'.linearRowVarCoeff j w * x' w.succ := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            by_cases hw : w = v₀
            · rw [hw, hcoeff' v₀, hα_cancel (i₀.succAbove j), zero_mul, zero_mul]
            · rw [hx_ne w hw]
          have hrowj_x : R'.linearRowConst j +
              ∑ w : Fin n, R'.linearRowVarCoeff j w * x w.succ = 0 := by
            rw [hsum_eq]
            exact hrowj'
          rw [hconst'] at hrowj_x
          simp_rw [hcoeff'] at hrowj_x
          have hsum_split :
              ∑ w : Fin n,
                  (R.linearRowVarCoeff (i₀.succAbove j) w -
                    α (i₀.succAbove j) * R.linearRowVarCoeff i₀ w) * x w.succ =
                (∑ w : Fin n, R.linearRowVarCoeff (i₀.succAbove j) w * x w.succ) -
                  α (i₀.succAbove j) * (∑ w : Fin n, R.linearRowVarCoeff i₀ w * x w.succ) := by
            simp_rw [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hsum_split] at hrowj_x
          rw [R.satisfiesRow_iff_linear hj hx0]
          have hcombine :
              R.linearRowConst (i₀.succAbove j) +
                  ∑ w : Fin n, R.linearRowVarCoeff (i₀.succAbove j) w * x w.succ =
                (R.linearRowConst (i₀.succAbove j) - α (i₀.succAbove j) * R.linearRowConst i₀ +
                    ((∑ w : Fin n, R.linearRowVarCoeff (i₀.succAbove j) w * x w.succ) -
                      α (i₀.succAbove j) *
                        (∑ w : Fin n, R.linearRowVarCoeff i₀ w * x w.succ))) +
                  α (i₀.succAbove j) *
                    (R.linearRowConst i₀ + ∑ w : Fin n, R.linearRowVarCoeff i₀ w * x w.succ) := by
            ring
          rw [hcombine, hrowj_x, hrow₀_lin, mul_zero, add_zero]
        · have hnov : ¬ R.VarInRow (i₀.succAbove j) v₀ := fun hvar ↦
            hnotquad ((R1CS.varInQuadRow_iff).mpr ⟨i₀.succAbove j, hj, hvar⟩)
          rw [R1CS.varInRow_iff] at hnov
          simp only [not_or, not_not] at hnov
          rcases hnov with ⟨hA0, hB0, hC0⟩
          have hdot_eq : ∀ u : Fin (n + 1) → F, u v₀.succ = 0 → u ⬝ᵥ x = u ⬝ᵥ x' := by
            intro u hu0
            simp only [dotProduct]
            refine Finset.sum_congr rfl fun idx _ ↦ ?_
            by_cases hidx : idx = v₀.succ
            · subst hidx
              simp [hu0]
            · simp [x, Function.update_of_ne hidx]
          have hrowj' := hrows' j
          obtain ⟨hA, hB, hC⟩ := hR'_quad_row j hj
          rw [R1CS.satisfiesRow_iff] at hrowj' ⊢
          rw [hA, hB, hC] at hrowj'
          rw [hdot_eq _ hA0, hdot_eq _ hB0, hdot_eq _ hC0]
          exact hrowj'
    · have hne : ι t ≠ v₀ := fun h ↦ hv₀_ext ⟨t, h⟩
      rw [hx_ne (ι t) hne]
      exact hy' t

/-- Terminating linear intermediate variable elimination (Requirement 2 of Definition 2.5,
`main.tex:181, 196-199`): every R1CS satisfying Requirement 1 can be reduced (without increasing
the constraint count or adding variables) to a semantically equivalent R1CS satisfying both
Requirement 1 and Requirement 2 on the designated interface variables `Set.range ι`. -/
theorem exists_req1_req2_equivalent {m n k : ℕ} (R : R1CS F m n) (ι : Fin k ↪ Fin n)
    (hreq1 : R.SatisfiesReq1) :
    ∃ (m' : ℕ) (R' : R1CS F m' n),
      m' ≤ m ∧ R'.SatisfiesReq1 ∧ R'.SatisfiesReq2 (Set.range ι) ∧
      R.SemanticallyEquivOn R' ι ι := by
  induction m with
  | zero =>
    refine ⟨0, R, le_rfl, hreq1, (R1CS.satisfiesReq2_iff).mpr ?_, R.semanticallyEquivOn_refl ι⟩
    intro i
    exact Fin.elim0 i
  | succ m ih =>
    by_cases hreq2 : R.SatisfiesReq2 (Set.range ι)
    · exact ⟨m + 1, R, le_rfl, hreq1, hreq2, R.semanticallyEquivOn_refl ι⟩
    · rw [R1CS.satisfiesReq2_iff] at hreq2
      push Not at hreq2
      rcases hreq2 with ⟨i₀, _, _, v₀, hv₀_ext, hdef, _, _⟩
      obtain ⟨R₁, hreq1₁, hequiv₁⟩ :=
        eliminateLinearVarStep R ι i₀ v₀ hreq1 hv₀_ext hdef
      obtain ⟨m', R', hm', hreq1', hreq2', hequiv₂⟩ := ih R₁ hreq1₁
      exact ⟨m', R', Nat.le_succ_of_le hm', hreq1', hreq2', hequiv₁.trans hequiv₂⟩

end Stage2LinearElimination

/-! ### Stage 3: Variable Keys, Canonical Sorting, Paradigm Existence, and Uniqueness -/

section Stage3SortingAndCanonicality

/-- Maximum quadratic constraint weight among all non-linear rows in which variable `v` appears
(Section 4.5 rule 1, `main.tex:558`). Returns `⊥` if `v` appears in no non-linear row. -/
noncomputable def maxQuadRowWeight {F : Type*} [Zero F] {m n : ℕ} (R : R1CS F m n)
    (rowWeight : Fin m → ℝ) (v : Fin n) : WithBot ℝ := by
  classical
  exact (Finset.univ.filter fun i : Fin m ↦ ¬ R.IsLinearRow i ∧ R.VarInRow i v).sup
    fun i ↦ (rowWeight i : WithBot ℝ)

/-- Lexicographic sorting key `(maxQuadRowWeight v, pageRankScore v)` for variables appearing in
quadratic constraints (Section 4.5 rules 1–2, `main.tex:558-560`). -/
noncomputable def quadVarKey {F : Type*} [Zero F] {m n : ℕ} (R : R1CS F m n)
    (rowWeight : Fin m → ℝ) (pageRankScore : Fin n → ℝ) (v : Fin n) : WithBot ℝ ×ₗ ℝ :=
  toLex (maxQuadRowWeight R rowWeight v, pageRankScore v)

/-- Weight assigned to a newly introduced variable `v` in linear tile `home` (Eq. 9,
`main.tex:604`): `∑_{l ≠ home} |coeff l v * tileWeight l|`. -/
noncomputable def newLinearVarWeight {L V : Type*} [Fintype L] [DecidableEq L]
    (coeff : L → V → ℝ) (tileWeight : L → ℝ) (home : L) (v : V) : ℝ :=
  ∑ l ∈ Finset.univ.erase home, |coeff l v * tileWeight l|

/-- Equation for `newLinearVarWeight`. -/
theorem newLinearVarWeight_eq {L V : Type*} [Fintype L] [DecidableEq L]
    (coeff : L → V → ℝ) (tileWeight : L → ℝ) (home : L) (v : V) :
    newLinearVarWeight coeff tileWeight home v =
      ∑ l ∈ Finset.univ.erase home, |coeff l v * tileWeight l| := by
  rw [newLinearVarWeight]

/-- Lexicographic sorting key `(newLinearVarWeight, coeff home v)` for newly introduced
variables in linear tile `home` (Section 4.6, `main.tex:604-607`). -/
noncomputable def newLinearVarKey {L V : Type*} [Fintype L] [DecidableEq L]
    (coeff : L → V → ℝ) (tileWeight : L → ℝ) (home : L) (v : V) : ℝ ×ₗ ℝ :=
  toLex (newLinearVarWeight coeff tileWeight home v, coeff home v)

/-- Equation for `newLinearVarKey`. -/
theorem newLinearVarKey_eq {L V : Type*} [Fintype L] [DecidableEq L]
    (coeff : L → V → ℝ) (tileWeight : L → ℝ) (home : L) (v : V) :
    newLinearVarKey coeff tileWeight home v =
      toLex (newLinearVarWeight coeff tileWeight home v, coeff home v) := by
  rw [newLinearVarKey]

/-- Every newly introduced linear variable weight is nonnegative. -/
theorem newLinearVarWeight_nonneg {L V : Type*} [Fintype L] [DecidableEq L]
    (coeff : L → V → ℝ) (tileWeight : L → ℝ) (home : L) (v : V) :
    0 ≤ newLinearVarWeight coeff tileWeight home v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- If a newly introduced linear variable appears only in its home linear tile, its weight is
`0`, so `newLinearVarKey` compares variables solely by their coefficients in `home`
(`main.tex:607`). -/
theorem newLinearVarWeight_eq_zero_of_unique_tile {L V : Type*} [Fintype L] [DecidableEq L]
    (coeff : L → V → ℝ) (tileWeight : L → ℝ) (home : L) (v : V)
    (honly : ∀ l : L, l ≠ home → coeff l v = 0) :
    newLinearVarWeight coeff tileWeight home v = 0 := by
  unfold newLinearVarWeight
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  rw [honly l (Finset.ne_of_mem_erase hl), zero_mul, abs_zero]

/-- Reordering the linear tiles by any permutation `e : Equiv.Perm L` leaves
`newLinearVarWeight` invariant. -/
theorem newLinearVarWeight_perm_invariant {L V : Type*} [Fintype L] [DecidableEq L]
    (coeff : L → V → ℝ) (tileWeight : L → ℝ) (e : Equiv.Perm L) (home : L) (v : V) :
    newLinearVarWeight (fun l ↦ coeff (e l)) (tileWeight ∘ e) (e.symm home) v =
      newLinearVarWeight coeff tileWeight home v := by
  unfold newLinearVarWeight
  refine Finset.sum_bij (fun l _ ↦ e l) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_erase] at hl ⊢
    exact ⟨fun h ↦ hl.1 (e.symm_apply_eq.mpr h.symm).symm, Finset.mem_univ _⟩
  · intro l₁ _ l₂ _ h
    exact e.injective h
  · intro l hl
    rw [Finset.mem_erase] at hl
    refine ⟨e.symm l, ?_, e.apply_symm_apply l⟩
    rw [Finset.mem_erase]
    exact ⟨fun h ↦ hl.1 (by simpa using congrArg e h), Finset.mem_univ _⟩
  · intro l _
    rfl

section CanonicalSorting

variable {F : Type*} {κ : Type*} [LinearOrder κ] {m n : ℕ}

/-- Combined descending row key `(isPureQuadratic, rowWeight)` placing all quadratic rows
(`true`) strictly ahead of all linear rows (`false`) (`×` before `+`, `main.tex:182, 541`). -/
noncomputable def rowSortKey [Zero F] [One F] (R : R1CS F m n) (rowWeight : Fin m → ℝ)
    (i : Fin m) : Bool ×ₗ ℝ := by
  classical
  exact toLex (decide (R.IsPureQuadraticRow i), rowWeight i)

/-- Canonical descending row permutation sorting quadratic rows ahead of linear rows and sorting
by descending `rowWeight` within each class. -/
noncomputable def sortRowsPerm [Zero F] [One F] (R : R1CS F m n) (rowWeight : Fin m → ℝ) :
    Equiv.Perm (Fin m) :=
  Tuple.sortDesc (rowSortKey R rowWeight)

/-- Canonical descending variable permutation sorting variables by descending `varKey`. -/
noncomputable def sortVarsPerm (varKey : Fin n → κ) : Equiv.Perm (Fin n) :=
  Tuple.sortDesc varKey

/-- Predicate deciding whether pure quadratic row `i` should swap its `A` and `B` factors so
that the higher-key variable is placed in matrix `A` (`main.tex:554, 560`). -/
noncomputable def quadOrientationMask [Zero F] [One F] (R : R1CS F m n) (varKey : Fin n → κ) :
    Fin m → Bool := by
  classical
  exact fun i ↦ decide (∃ a b c : Fin n,
    R.A i = Pi.single a.succ 1 ∧
    R.B i = Pi.single b.succ 1 ∧
    R.C i = Pi.single c.succ 1 ∧
    varKey a < varKey b)

/-- Orient every pure quadratic row `x_a * x_b = x_c` so that `varKey b ≤ varKey a`. -/
noncomputable def orientQuadRows [Zero F] [One F] (R : R1CS F m n) (varKey : Fin n → κ) :
    R1CS F m n :=
  R.swapRowAB (quadOrientationMask R varKey)

/-- Canonical sorting operator (Stage 3, Sections 4.5–4.6): orient quadratic `A`/`B` factors by
`varKey`, sort rows with quadratic rows ahead of linear rows in descending `rowWeight`, and
permute variables in descending `varKey`. -/
noncomputable def canonicalizeR1CS [Zero F] [One F] (R : R1CS F m n)
    (rowWeight : Fin m → ℝ) (varKey : Fin n → κ) : R1CS F m n :=
  ((orientQuadRows R varKey).permuteRows (sortRowsPerm R rowWeight)).permuteVars
    (sortVarsPerm varKey)

private theorem single_succ_injective [Zero F] [One F] [NeZero (1 : F)] {a a' : Fin n}
    (h : (Pi.single a.succ (1 : F) : Fin (n + 1) → F) = Pi.single a'.succ 1) : a = a' := by
  by_contra hne
  have h0 := congrFun h a.succ
  rw [Pi.single_eq_same, Pi.single_eq_of_ne ((Fin.succ_injective n).ne hne)] at h0
  exact one_ne_zero h0

private theorem single_succ_comp_liftPerm [Zero F] [One F] (a : Fin n) (σ : Equiv.Perm (Fin n)) :
    (Pi.single a.succ (1 : F) : Fin (n + 1) → F) ∘ liftPerm σ =
      Pi.single (σ.symm a).succ (1 : F) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [Fin.succ_ne_zero]
  · intro k
    simp only [Function.comp_apply, liftPerm_succ]
    by_cases h : k = σ.symm a
    · subst h
      simp
    · have hne : σ k ≠ a := fun heq ↦ h (by simpa using congrArg σ.symm heq)
      rw [Pi.single_eq_of_ne ((Fin.succ_injective n).ne hne),
        Pi.single_eq_of_ne ((Fin.succ_injective n).ne h)]

private theorem comp_liftPerm_cancel [Zero F] [One F] {v : Fin (n + 1) → F}
    {σ : Equiv.Perm (Fin n)} {a : Fin n} (h : v ∘ liftPerm σ = Pi.single a.succ (1 : F)) :
    v = Pi.single (σ a).succ (1 : F) := by
  have h' := congrArg (fun f ↦ f ∘ liftPerm σ.symm) h
  have hc : (v ∘ liftPerm σ) ∘ liftPerm σ.symm = v := by
    funext j
    simp only [Function.comp_apply, ← liftPerm_symm, Equiv.apply_symm_apply]
  rw [hc] at h'
  simpa [single_succ_comp_liftPerm] using h'

private theorem isPureQuadraticRow_swapRowAB [Zero F] [One F]
    (R : R1CS F m n) (s : Fin m → Bool) (i : Fin m) :
    (R.swapRowAB s).IsPureQuadraticRow i ↔ R.IsPureQuadraticRow i := by
  rw [R1CS.isPureQuadraticRow_iff, R1CS.isPureQuadraticRow_iff]
  cases h : s i
  · simp [h]
  · constructor
    · rintro ⟨a, b, c, hA, hB, hC⟩
      refine ⟨b, a, c, ?_, ?_, hC⟩
      · simpa [h] using hB
      · simpa [h] using hA
    · rintro ⟨a, b, c, hA, hB, hC⟩
      refine ⟨b, a, c, ?_, ?_, hC⟩
      · simp [h, hB]
      · simp [h, hA]

private theorem isLinearRow_swapRowAB [Zero F] (R : R1CS F m n) (s : Fin m → Bool) (i : Fin m) :
    (R.swapRowAB s).IsLinearRow i ↔ R.IsLinearRow i := by
  rw [R1CS.isLinearRow_iff, R1CS.isLinearRow_iff]
  cases h : s i
  · simp [h]
  · simp [h, or_comm]

private theorem isPureQuadraticRow_permuteRows [Zero F] [One F]
    (R : R1CS F m n) (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    (R.permuteRows τ).IsPureQuadraticRow i ↔ R.IsPureQuadraticRow (τ i) := by
  rw [R1CS.isPureQuadraticRow_iff, R1CS.isPureQuadraticRow_iff]
  simp

private theorem isLinearRow_permuteRows [Zero F]
    (R : R1CS F m n) (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    (R.permuteRows τ).IsLinearRow i ↔ R.IsLinearRow (τ i) := by
  rw [R1CS.isLinearRow_iff, R1CS.isLinearRow_iff]
  simp

private theorem isPureQuadraticRow_permuteVars [Zero F] [One F]
    (R : R1CS F m n) (σ : Equiv.Perm (Fin n)) (i : Fin m) :
    (R.permuteVars σ).IsPureQuadraticRow i ↔ R.IsPureQuadraticRow i := by
  rw [R1CS.isPureQuadraticRow_iff, R1CS.isPureQuadraticRow_iff]
  simp only [R1CS.permuteVars_A_row, R1CS.permuteVars_B_row, R1CS.permuteVars_C_row]
  constructor
  · rintro ⟨a, b, c, hA, hB, hC⟩
    exact ⟨σ a, σ b, σ c, comp_liftPerm_cancel hA, comp_liftPerm_cancel hB,
      comp_liftPerm_cancel hC⟩
  · rintro ⟨a, b, c, hA, hB, hC⟩
    refine ⟨σ.symm a, σ.symm b, σ.symm c, ?_, ?_, ?_⟩
    · rw [hA, single_succ_comp_liftPerm]
    · rw [hB, single_succ_comp_liftPerm]
    · rw [hC, single_succ_comp_liftPerm]

private theorem isLinearRow_permuteVars [Zero F]
    (R : R1CS F m n) (σ : Equiv.Perm (Fin n)) (i : Fin m) :
    (R.permuteVars σ).IsLinearRow i ↔ R.IsLinearRow i := by
  rw [R1CS.isLinearRow_iff, R1CS.isLinearRow_iff]
  have hconst : ∀ v : Fin (n + 1) → F,
      R1CS.IsConstVec (v ∘ liftPerm σ) ↔ R1CS.IsConstVec v := by
    intro v
    rw [R1CS.isConstVec_iff, R1CS.isConstVec_iff]
    constructor
    · intro h j
      simpa using h (σ.symm j)
    · intro h j
      simpa using h (σ j)
  exact or_congr (hconst (R.A i)) (hconst (R.B i))

private theorem quadOrientationMask_only_quad [Zero F] [One F] (R : R1CS F m n)
    (varKey : Fin n → κ) (i : Fin m) (h : quadOrientationMask R varKey i = true) :
    R.IsPureQuadraticRow i := by
  classical
  simp only [quadOrientationMask, decide_eq_true_eq] at h
  rcases h with ⟨a, b, c, hA, hB, hC, _⟩
  exact (R1CS.isPureQuadraticRow_iff).mpr ⟨a, b, c, hA, hB, hC⟩

/-- `canonicalizeR1CS` preserves satisfiability up to the variable permutation
`sortVarsPerm varKey`. -/
theorem canonicalizeR1CS_varPermEquiv [CommSemiring F] (R : R1CS F m n)
    (rowWeight : Fin m → ℝ) (varKey : Fin n → κ) :
    R.VarPermEquiv (canonicalizeR1CS R rowWeight varKey) (sortVarsPerm varKey) := by
  rw [R1CS.varPermEquiv_iff]
  intro x
  rw [canonicalizeR1CS, R1CS.permuteVars_satisfies_iff, R1CS.permuteRows_satisfies_iff,
    orientQuadRows, R1CS.swapRowAB_satisfies_iff]
  have hcomp :
      (x ∘ liftPerm (sortVarsPerm varKey)) ∘ (liftPerm (sortVarsPerm varKey)).symm = x := by
    funext i
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rw [hcomp]

/-- `canonicalizeR1CS` preserves Requirement 1 (`SatisfiesReq1`). -/
theorem canonicalizeR1CS_satisfiesReq1 [Zero F] [One F] {R : R1CS F m n}
    (hreq1 : R.SatisfiesReq1) (rowWeight : Fin m → ℝ) (varKey : Fin n → κ) :
    (canonicalizeR1CS R rowWeight varKey).SatisfiesReq1 := by
  rw [R1CS.satisfiesReq1_iff] at hreq1 ⊢
  intro i
  rw [canonicalizeR1CS, isPureQuadraticRow_permuteVars, isLinearRow_permuteVars,
    isPureQuadraticRow_permuteRows, isLinearRow_permuteRows, orientQuadRows,
    isPureQuadraticRow_swapRowAB, isLinearRow_swapRowAB]
  exact hreq1 (sortRowsPerm R rowWeight i)

/-- `canonicalizeR1CS` establishes Requirement 3 (`SatisfiesReq3`) for every R1CS satisfying
Requirement 1 over a nontrivial scalar ring (`1 ≠ 0`). -/
theorem canonicalizeR1CS_satisfiesReq3 [Zero F] [One F] [NeZero (1 : F)] {R : R1CS F m n}
    (rowWeight : Fin m → ℝ) (varKey : Fin n → κ) :
    (canonicalizeR1CS R rowWeight varKey).SatisfiesReq3
      (rowWeight ∘ sortRowsPerm R rowWeight) (varKey ∘ sortVarsPerm varKey) := by
  classical
  rw [R1CS.satisfiesReq3_iff]
  set τ := sortRowsPerm R rowWeight
  set σ := sortVarsPerm varKey
  have hanti_rows : Antitone (rowSortKey R rowWeight ∘ τ) := Tuple.antitone_sortDesc _
  have hanti_vars : Antitone (varKey ∘ σ) := Tuple.antitone_sortDesc _
  have hquad_iff : ∀ i : Fin m,
      (canonicalizeR1CS R rowWeight varKey).IsPureQuadraticRow i ↔
        R.IsPureQuadraticRow (τ i) := by
    intro i
    rw [canonicalizeR1CS, isPureQuadraticRow_permuteVars, isPureQuadraticRow_permuteRows,
      orientQuadRows, isPureQuadraticRow_swapRowAB]
  have hlin_iff : ∀ i : Fin m,
      (canonicalizeR1CS R rowWeight varKey).IsLinearRow i ↔ R.IsLinearRow (τ i) := by
    intro i
    rw [canonicalizeR1CS, isLinearRow_permuteVars, isLinearRow_permuteRows,
      orientQuadRows, isLinearRow_swapRowAB]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hi hj
    rw [hquad_iff] at hi
    rw [hlin_iff] at hj
    have hnotq : ¬ R.IsPureQuadraticRow (τ j) := fun hq ↦ hq.not_isLinearRow hj
    by_contra hle
    have hji : j ≤ i := le_of_not_gt hle
    have hkey := hanti_rows hji
    simp only [Function.comp_apply, rowSortKey, decide_eq_true hi, decide_eq_false hnotq,
      Prod.Lex.toLex_le_toLex] at hkey
    rcases hkey with hlt | ⟨heq, _⟩
    · exact absurd hlt (by decide)
    · exact Bool.noConfusion heq
  · intro i j hij hsame
    have hkey := hanti_rows hij
    simp only [Function.comp_apply, rowSortKey, Prod.Lex.toLex_le_toLex] at hkey
    rcases hsame with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [hquad_iff] at hi hj
      simp only [decide_eq_true hi, decide_eq_true hj, lt_self_iff_false, false_or,
        true_and] at hkey
      exact hkey
    · rw [hlin_iff] at hi hj
      have hni : ¬ R.IsPureQuadraticRow (τ i) := fun hq ↦ hq.not_isLinearRow hi
      have hnj : ¬ R.IsPureQuadraticRow (τ j) := fun hq ↦ hq.not_isLinearRow hj
      simp only [decide_eq_false hni, decide_eq_false hnj, lt_self_iff_false, false_or,
        true_and] at hkey
      exact hkey
  · intro i a b c hA hB hC
    simp only [canonicalizeR1CS, R1CS.permuteVars_A_row, R1CS.permuteVars_B_row,
      R1CS.permuteVars_C_row, R1CS.permuteRows_A_row, R1CS.permuteRows_B_row,
      R1CS.permuteRows_C_row] at hA hB hC
    have hA' : (orientQuadRows R varKey).A (τ i) = Pi.single (σ a).succ 1 :=
      comp_liftPerm_cancel hA
    have hB' : (orientQuadRows R varKey).B (τ i) = Pi.single (σ b).succ 1 :=
      comp_liftPerm_cancel hB
    have hC' : (orientQuadRows R varKey).C (τ i) = Pi.single (σ c).succ 1 :=
      comp_liftPerm_cancel hC
    cases hmask : quadOrientationMask R varKey (τ i)
    · have hA0 : R.A (τ i) = Pi.single (σ a).succ 1 := by
        simpa [orientQuadRows, hmask] using hA'
      have hB0 : R.B (τ i) = Pi.single (σ b).succ 1 := by
        simpa [orientQuadRows, hmask] using hB'
      have hC0 : R.C (τ i) = Pi.single (σ c).succ 1 := by
        simpa [orientQuadRows, hmask] using hC'
      simp only [quadOrientationMask, decide_eq_false_iff_not] at hmask
      by_contra hlt
      exact hmask ⟨σ a, σ b, σ c, hA0, hB0, hC0, lt_of_not_ge hlt⟩
    · have hB0 : R.B (τ i) = Pi.single (σ a).succ 1 := by
        simpa [orientQuadRows, hmask] using hA'
      have hA0 : R.A (τ i) = Pi.single (σ b).succ 1 := by
        simpa [orientQuadRows, hmask] using hB'
      simp only [quadOrientationMask, decide_eq_true_eq] at hmask
      rcases hmask with ⟨a₀, b₀, _, hAa, hBb, _, hlt⟩
      have ha_eq : a₀ = σ b := single_succ_injective (hAa.symm.trans hA0)
      have hb_eq : b₀ = σ a := single_succ_injective (hBb.symm.trans hB0)
      subst ha_eq hb_eq
      exact le_of_lt hlt
  · intro u v huv
    exact hanti_vars huv

/-- `canonicalizeR1CS` preserves Requirement 2 (`SatisfiesReq2`) under the induced variable
reindexing `σ.symm '' extVars`. -/
theorem canonicalizeR1CS_satisfiesReq2 [CommRing F] [NeZero (1 : F)] {R : R1CS F m n}
    {extVars : Set (Fin n)} (hreq2 : R.SatisfiesReq2 extVars)
    (rowWeight : Fin m → ℝ) (varKey : Fin n → κ) :
    (canonicalizeR1CS R rowWeight varKey).SatisfiesReq2
      ((sortVarsPerm varKey).symm '' extVars) := by
  rw [R1CS.satisfiesReq2_iff] at hreq2 ⊢
  set τ := sortRowsPerm R rowWeight
  set σ := sortVarsPerm varKey
  have hlin_unchanged : ∀ i : Fin m, R.IsLinearRow i →
      (orientQuadRows R varKey).A i = R.A i ∧
      (orientQuadRows R varKey).B i = R.B i ∧
      (orientQuadRows R varKey).C i = R.C i := by
    intro i hlin
    have hmask : quadOrientationMask R varKey i = false := by
      cases hm : quadOrientationMask R varKey i
      · rfl
      · exact absurd hlin (quadOrientationMask_only_quad R varKey i hm).not_isLinearRow
    refine ⟨?_, ?_, rfl⟩
    · simp [orientQuadRows, hmask]
    · simp [orientQuadRows, hmask]
  have hcoeff_eq : ∀ (i : Fin m) (v : Fin n), R.IsLinearRow (τ i) →
      (canonicalizeR1CS R rowWeight varKey).linearRowVarCoeff i v =
        R.linearRowVarCoeff (τ i) (σ v) := by
    intro i v hlin
    obtain ⟨hA, hB, hC⟩ := hlin_unchanged (τ i) hlin
    rw [R1CS.linearRowVarCoeff_eq, R1CS.linearRowVarCoeff_eq]
    simp only [canonicalizeR1CS, R1CS.permuteVars_A_row, R1CS.permuteVars_B_row,
      R1CS.permuteVars_C_row, R1CS.permuteRows_A_row, R1CS.permuteRows_B_row,
      R1CS.permuteRows_C_row, Function.comp_apply, liftPerm_zero, liftPerm_succ]
    change (orientQuadRows R varKey).A (τ i) (σ v).succ * (orientQuadRows R varKey).B (τ i) 0 +
        (orientQuadRows R varKey).A (τ i) 0 * (orientQuadRows R varKey).B (τ i) (σ v).succ -
        (orientQuadRows R varKey).C (τ i) (σ v).succ = _
    rw [hA, hB, hC]
  have hnotquad_eq : ∀ v : Fin n,
      ¬ (canonicalizeR1CS R rowWeight varKey).VarInQuadRow v → ¬ R.VarInQuadRow (σ v) := by
    intro v hnq hq
    rw [R1CS.varInQuadRow_iff] at hq
    rcases hq with ⟨i, hnl, hvar⟩
    apply hnq
    rw [R1CS.varInQuadRow_iff]
    refine ⟨τ.symm i, ?_, ?_⟩
    · rw [canonicalizeR1CS, isLinearRow_permuteVars, isLinearRow_permuteRows,
        orientQuadRows, isLinearRow_swapRowAB]
      change ¬ R.IsLinearRow (τ (τ.symm i))
      simpa using hnl
    · have hswap : (orientQuadRows R varKey).VarInRow i (σ v) := by
        rw [R1CS.varInRow_iff] at hvar ⊢
        cases hm : quadOrientationMask R varKey i
        · simpa [orientQuadRows, hm] using hvar
        · simp only [orientQuadRows, R1CS.swapRowAB_A_row, R1CS.swapRowAB_B_row,
            R1CS.swapRowAB_C_row, hm, ite_true]
          rcases hvar with hA | hB | hC
          · exact Or.inr (Or.inl hA)
          · exact Or.inl hB
          · exact Or.inr (Or.inr hC)
      rw [R1CS.varInRow_iff] at hswap ⊢
      simp only [canonicalizeR1CS, R1CS.permuteVars_A_row, R1CS.permuteVars_B_row,
        R1CS.permuteVars_C_row, R1CS.permuteRows_A_row, R1CS.permuteRows_B_row,
        R1CS.permuteRows_C_row, Function.comp_apply, liftPerm_succ]
      change (orientQuadRows R varKey).A (τ (τ.symm i)) (σ v).succ ≠ 0 ∨
        (orientQuadRows R varKey).B (τ (τ.symm i)) (σ v).succ ≠ 0 ∨
        (orientQuadRows R varKey).C (τ (τ.symm i)) (σ v).succ ≠ 0
      simpa using hswap
  intro i j hij v hv_ext hdef_i hlin_j
  rw [R1CS.isLinearDefinerOf_iff] at hdef_i
  rcases hdef_i with ⟨hlin_i, hnq_v, hunit_i⟩
  have hlin_τi : R.IsLinearRow (τ i) := by
    rwa [canonicalizeR1CS, isLinearRow_permuteVars, isLinearRow_permuteRows,
      orientQuadRows, isLinearRow_swapRowAB] at hlin_i
  have hlin_τj : R.IsLinearRow (τ j) := by
    rwa [canonicalizeR1CS, isLinearRow_permuteVars, isLinearRow_permuteRows,
      orientQuadRows, isLinearRow_swapRowAB] at hlin_j
  have hσv_ext : σ v ∉ extVars := fun hmem ↦ hv_ext ⟨σ v, hmem, σ.symm_apply_apply v⟩
  rw [hcoeff_eq i v hlin_τi] at hunit_i
  rw [hcoeff_eq j v hlin_τj]
  exact hreq2 (τ i) (τ j) (τ.injective.ne hij) (σ v) hσv_ext
    ((R1CS.isLinearDefinerOf_iff).mpr ⟨hlin_τi, hnotquad_eq v hnq_v, hunit_i⟩) hlin_τj

/-- **End-to-End R1CS Paradigm Existence and Soundness Theorem**: every R1CS `R` over a nontrivial
commutative ring `F` can be reduced to an intermediate Req. 1 + Req. 2 R1CS `R₂` (with at most
`4 * m` constraints and `n + 3 * m` variables) such that for **every** choice of row weights `rw₀`
and variable keys `vk₀`, `canonicalizeR1CS R₂ rw₀ vk₀` satisfies all three requirements of
Definition 2.5 (`IsParadigm`, `main.tex:177-184`) with respect to the permuted weights
`rw₀ ∘ sortRowsPerm R₂ rw₀` and `vk₀ ∘ sortVarsPerm vk₀`, while remaining semantically equivalent
to `R` on the designated interface variables. -/
theorem exists_r1cs_paradigm [CommRing F] [NeZero (1 : F)] {k : ℕ}
    (R : R1CS F m n) (ι : Fin k ↪ Fin n) :
    ∃ (m' : ℕ) (R₂ : R1CS F m' (n + m * 3)) (ι₁ : Fin k ↪ Fin (n + m * 3)),
      m' ≤ m * 4 ∧
      ∀ (rw₀ : Fin m' → ℝ) (vk₀ : Fin (n + m * 3) → κ),
        let R' := canonicalizeR1CS R₂ rw₀ vk₀
        let τ := sortRowsPerm R₂ rw₀
        let σ := sortVarsPerm vk₀
        let ι' := ι₁.trans σ.symm.toEmbedding
        R'.IsParadigm (Set.range ι') (rw₀ ∘ τ) (vk₀ ∘ σ) ∧
        R.SemanticallyEquivOn R' ι ι' := by
  let R₁ := decomposeR1CS R
  have hreq1₁ : R₁.SatisfiesReq1 := decomposeR1CS_satisfiesReq1 R
  let ι₁ : Fin k ↪ Fin (n + m * 3) := ι.trans (Fin.castAddEmb (m * 3))
  have hequiv₁ : R.SemanticallyEquivOn R₁ ι ι₁ := by
    have hall := (R1CS.semanticallyEquivOn_iff).mp (decomposeR1CS_semanticallyEquivOn R)
    rw [R1CS.semanticallyEquivOn_iff]
    intro y
    constructor
    · rintro ⟨x, hsat, hy⟩
      obtain ⟨x', hsat', hy'⟩ := (hall (fun j : Fin n ↦ x j.succ)).mp ⟨x, hsat, fun _ ↦ rfl⟩
      refine ⟨x', hsat', fun t ↦ ?_⟩
      simpa [ι₁] using (hy' (ι t)).trans (hy t)
    · rintro ⟨x', hsat', hy'⟩
      obtain ⟨x, hsat, hy⟩ :=
        (hall (fun j : Fin n ↦ x' (Fin.castAdd (m * 3) j).succ)).mpr ⟨x', hsat', fun _ ↦ rfl⟩
      refine ⟨x, hsat, fun t ↦ ?_⟩
      simpa [ι₁] using (hy (ι t)).trans (hy' t)
  obtain ⟨m', R₂, hm', hreq1₂, hreq2₂, hequiv₂⟩ := exists_req1_req2_equivalent R₁ ι₁ hreq1₁
  refine ⟨m', R₂, ι₁, hm', fun rw₀ vk₀ ↦ ?_⟩
  let R' := canonicalizeR1CS R₂ rw₀ vk₀
  let σ := sortVarsPerm vk₀
  let ι' : Fin k ↪ Fin (n + m * 3) := ι₁.trans σ.symm.toEmbedding
  have hrange : Set.range ι' = σ.symm '' Set.range ι₁ := by
    ext v
    simp only [ι', Set.mem_range, Set.mem_image, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨ι₁ t, ⟨t, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, rfl⟩
  have hequiv₃ : R₂.SemanticallyEquivOn R' ι₁ ι' := by
    have hperm := (R1CS.varPermEquiv_iff).mp (canonicalizeR1CS_varPermEquiv R₂ rw₀ vk₀)
    rw [R1CS.semanticallyEquivOn_iff]
    intro y
    constructor
    · rintro ⟨x, hsat, hy⟩
      refine ⟨x ∘ liftPerm σ, (hperm x).mp hsat, fun t ↦ ?_⟩
      simpa [ι'] using hy t
    · rintro ⟨x', hsat', hy'⟩
      refine ⟨x' ∘ liftPerm σ.symm, ?_, fun t ↦ ?_⟩
      · have hcomp : (x' ∘ liftPerm σ.symm) ∘ liftPerm σ = x' := by
          funext j
          simp only [Function.comp_apply, ← liftPerm_symm, Equiv.symm_apply_apply]
        exact (hperm (x' ∘ liftPerm σ.symm)).mpr (by rwa [hcomp])
      · simpa [ι'] using hy' t
  exact ⟨(R1CS.isParadigm_iff).mpr
      ⟨canonicalizeR1CS_satisfiesReq1 hreq1₂ rw₀ vk₀,
        by rw [hrange]; exact canonicalizeR1CS_satisfiesReq2 hreq2₂ rw₀ vk₀,
        canonicalizeR1CS_satisfiesReq3 rw₀ vk₀⟩,
    (hequiv₁.trans hequiv₂).trans hequiv₃⟩

/-- Helper: when a key function `f` is injective, `Tuple.sortDesc` transforms equivariantly under
any permutation `σ`. -/
private theorem sortDesc_comp_perm_of_injective {α : Type*} [LinearOrder α] {k : ℕ}
    {f : Fin k → α} (hf : Function.Injective f) (σ : Equiv.Perm (Fin k)) :
    (Tuple.sortDesc (f ∘ σ)).trans σ = Tuple.sortDesc f := by
  have hcomp : (f ∘ σ) ∘ Tuple.sortDesc (f ∘ σ) = f ∘ Tuple.sortDesc f :=
    Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc
  exact Equiv.ext fun i ↦ hf (congrFun hcomp i)

/-- **Canonical Uniqueness Theorem under Tie-Free Keys (Sections 4.5–4.6, `main.tex:53, 540-608`)**:
if `R₂` is obtained from a Requirement-1 R1CS `R₁` by any constraint reordering `τ`, any variable
permutation `σ`, and any quadratic `A ↔ B` operand swaps `s`, and the equivariant row weights
and variable keys are injective (tie-free), then `canonicalizeR1CS` produces the **strictly
identical** normal-form R1CS `(A, B, C)`. -/
theorem canonicalizeR1CS_unique_of_injective [Zero F] [One F] [NeZero (1 : F)]
    {R₁ : R1CS F m n} (s : Fin m → Bool)
    (hs : ∀ i, s i = true → R₁.IsPureQuadraticRow i)
    (τ : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin n))
    (rowWeight₁ : Fin m → ℝ) (varKey₁ : Fin n → κ)
    (hrow_inj : Function.Injective rowWeight₁)
    (hvar_inj : Function.Injective varKey₁) :
    canonicalizeR1CS (((R₁.swapRowAB s).permuteRows τ).permuteVars σ)
        (rowWeight₁ ∘ τ) (varKey₁ ∘ σ) =
      canonicalizeR1CS R₁ rowWeight₁ varKey₁ := by
  let R₂ := ((R₁.swapRowAB s).permuteRows τ).permuteVars σ
  have hrowKey₂ : rowSortKey R₂ (rowWeight₁ ∘ τ) = rowSortKey R₁ rowWeight₁ ∘ τ := by
    funext i
    classical
    simp only [rowSortKey, Function.comp_apply, R₂]
    have hq : (((R₁.swapRowAB s).permuteRows τ).permuteVars σ).IsPureQuadraticRow i ↔
        R₁.IsPureQuadraticRow (τ i) := by
      rw [isPureQuadraticRow_permuteVars, isPureQuadraticRow_permuteRows,
        isPureQuadraticRow_swapRowAB]
    simp [hq]
  have hrowKey_inj : Function.Injective (rowSortKey R₁ rowWeight₁) := by
    intro i j hij
    have h2 : (ofLex (rowSortKey R₁ rowWeight₁ i)).2 =
        (ofLex (rowSortKey R₁ rowWeight₁ j)).2 := congrArg (fun x ↦ (ofLex x).2) hij
    exact hrow_inj h2
  have hτ_eq : (sortRowsPerm R₂ (rowWeight₁ ∘ τ)).trans τ = sortRowsPerm R₁ rowWeight₁ := by
    unfold sortRowsPerm
    rw [hrowKey₂]
    exact sortDesc_comp_perm_of_injective hrowKey_inj τ
  have hσ_eq : (sortVarsPerm (varKey₁ ∘ σ)).trans σ = sortVarsPerm varKey₁ :=
    sortDesc_comp_perm_of_injective hvar_inj σ
  have horient_step :
      orientQuadRows R₂ (varKey₁ ∘ σ) =
        ((orientQuadRows R₁ varKey₁).permuteRows τ).permuteVars σ := by
    have hbase : orientQuadRows (R₁.swapRowAB s) varKey₁ = orientQuadRows R₁ varKey₁ := by
      have hrow_eq : ∀ i : Fin m,
          (orientQuadRows (R₁.swapRowAB s) varKey₁).A i = (orientQuadRows R₁ varKey₁).A i ∧
          (orientQuadRows (R₁.swapRowAB s) varKey₁).B i = (orientQuadRows R₁ varKey₁).B i := by
        intro i
        cases hsi : s i
        · have hm : quadOrientationMask (R₁.swapRowAB s) varKey₁ i =
              quadOrientationMask R₁ varKey₁ i := by
            classical
            simp [quadOrientationMask, hsi]
          cases hm' : quadOrientationMask R₁ varKey₁ i <;>
            simp [orientQuadRows, hm, hm', hsi]
        · obtain ⟨a, b, c, hA, hB, hC⟩ := (R1CS.isPureQuadraticRow_iff).mp (hs i hsi)
          by_cases hab : a = b
          · subst hab
            have hAB : R₁.A i = R₁.B i := hA.trans hB.symm
            cases hm₁ : quadOrientationMask (R₁.swapRowAB s) varKey₁ i <;>
              cases hm₂ : quadOrientationMask R₁ varKey₁ i <;>
              simp [orientQuadRows, hsi, hm₁, hm₂, hAB]
          · have hne : varKey₁ a ≠ varKey₁ b := hvar_inj.ne hab
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hm1 : quadOrientationMask R₁ varKey₁ i = true := by
                classical
                simp only [quadOrientationMask, decide_eq_true_eq]
                exact ⟨a, b, c, hA, hB, hC, hlt⟩
              have hm2 : quadOrientationMask (R₁.swapRowAB s) varKey₁ i = false := by
                classical
                simp only [quadOrientationMask, decide_eq_false_iff_not]
                rintro ⟨a', b', _, hA', hB', _, hlt'⟩
                have hA1 : R₁.B i = Pi.single a'.succ 1 := by simpa [hsi] using hA'
                have hB1 : R₁.A i = Pi.single b'.succ 1 := by simpa [hsi] using hB'
                have ha' : a' = b := single_succ_injective (hA1.symm.trans hB)
                have hb' : b' = a := single_succ_injective (hB1.symm.trans hA)
                subst ha' hb'
                exact lt_asymm hlt hlt'
              simp [orientQuadRows, hsi, hm1, hm2]
            · have hm1 : quadOrientationMask R₁ varKey₁ i = false := by
                classical
                simp only [quadOrientationMask, decide_eq_false_iff_not]
                rintro ⟨a', b', _, hA', hB', _, hlt'⟩
                have ha' : a' = a := single_succ_injective (hA'.symm.trans hA)
                have hb' : b' = b := single_succ_injective (hB'.symm.trans hB)
                subst ha' hb'
                exact lt_asymm hgt hlt'
              have hm2 : quadOrientationMask (R₁.swapRowAB s) varKey₁ i = true := by
                classical
                simp only [quadOrientationMask, decide_eq_true_eq]
                refine ⟨b, a, c, ?_, ?_, hC, hgt⟩
                · simp [hsi, hB]
                · simp [hsi, hA]
              simp [orientQuadRows, hsi, hm1, hm2]
      ext i j
      · exact congrFun (hrow_eq i).1 j
      · exact congrFun (hrow_eq i).2 j
      · simp [orientQuadRows]
    have hmask_perm :
        quadOrientationMask R₂ (varKey₁ ∘ σ) =
          quadOrientationMask (R₁.swapRowAB s) varKey₁ ∘ τ := by
      funext i
      classical
      simp only [quadOrientationMask, Function.comp_apply, R₂, R1CS.permuteVars_A_row,
        R1CS.permuteVars_B_row, R1CS.permuteVars_C_row, R1CS.permuteRows_A_row,
        R1CS.permuteRows_B_row, R1CS.permuteRows_C_row]
      congr 1
      rw [propext_iff]
      constructor
      · rintro ⟨a, b, c, hA, hB, hC, hlt⟩
        exact ⟨σ a, σ b, σ c, comp_liftPerm_cancel hA, comp_liftPerm_cancel hB,
          comp_liftPerm_cancel hC, hlt⟩
      · rintro ⟨a, b, c, hA, hB, hC, hlt⟩
        refine ⟨σ.symm a, σ.symm b, σ.symm c, ?_, ?_, ?_, by simpa using hlt⟩
        · rw [hA, single_succ_comp_liftPerm]
        · rw [hB, single_succ_comp_liftPerm]
        · rw [hC, single_succ_comp_liftPerm]
    calc
      orientQuadRows R₂ (varKey₁ ∘ σ)
          = (((R₁.swapRowAB s).permuteRows τ).permuteVars σ).swapRowAB
              (quadOrientationMask (R₁.swapRowAB s) varKey₁ ∘ τ) := by
        rw [orientQuadRows, hmask_perm]
      _ = (((R₁.swapRowAB s).swapRowAB
              (quadOrientationMask (R₁.swapRowAB s) varKey₁)).permuteRows τ).permuteVars σ := by
        rw [← R1CS.swapRowAB_permuteVars_comm, ← R1CS.swapRowAB_permuteRows]
      _ = ((orientQuadRows R₁ varKey₁).permuteRows τ).permuteVars σ := by
        rw [← orientQuadRows, hbase]
  calc
    canonicalizeR1CS R₂ (rowWeight₁ ∘ τ) (varKey₁ ∘ σ)
        = ((((orientQuadRows R₁ varKey₁).permuteRows τ).permuteVars σ).permuteRows
            (sortRowsPerm R₂ (rowWeight₁ ∘ τ))).permuteVars (sortVarsPerm (varKey₁ ∘ σ)) := by
      rw [canonicalizeR1CS, horient_step]
    _ = (((orientQuadRows R₁ varKey₁).permuteRows τ).permuteRows
            (sortRowsPerm R₂ (rowWeight₁ ∘ τ))).permuteVars
            ((sortVarsPerm (varKey₁ ∘ σ)).trans σ) := by
      rw [← R1CS.permuteRows_permuteVars_comm, R1CS.permuteVars_permuteVars]
    _ = ((orientQuadRows R₁ varKey₁).permuteRows
            ((sortRowsPerm R₂ (rowWeight₁ ∘ τ)).trans τ)).permuteVars
            ((sortVarsPerm (varKey₁ ∘ σ)).trans σ) := by
      rw [R1CS.permuteRows_permuteRows]
    _ = canonicalizeR1CS R₁ rowWeight₁ varKey₁ := by
      rw [hτ_eq, hσ_eq, canonicalizeR1CS]

end CanonicalSorting

/-! ### Sharpness / Symmetry Obstruction Theorem (`main.tex:53, 510, 558-560, 607`) -/

/-- **Automorphism Obstruction to Universal Tie-Free Uniqueness**: on the single-constraint R1CS
`x₀ * x₁ = x₂` over `PrimeField 7`, swapping `x₀ ↔ x₁` together with swapping `A ↔ B` leaves the
R1CS strictly invariant, induces a digraph automorphism of its data flow graph swapping vertices
`0` and `1`, forces both Xing–Ghorbani Weighted PageRank (`weightedPRVec`) and every `quadVarKey`
using an isomorphism-invariant node score to assign identical keys to `x₀` and `x₁`, and
similarly the linear tile `x₀ + x₁ - x₂ = 0` yields tied `newLinearVarKey` values for `x₀` and
`x₁`. Thus the tie-free hypothesis in `canonicalizeR1CS_unique_of_injective` is sharp. -/
theorem exists_automorphic_r1cs_tied_scores :
    ∃ (R : R1CS (PrimeField 7) 1 3) (G : Digraph (Fin 3)) (_ : DecidableRel G.Adj),
      R.SatisfiesReq1 ∧
      ((R.swapRowAB (fun _ ↦ true)).permuteVars (Equiv.swap 0 1) = R) ∧
      (∀ u v : Fin 3, G.Adj (Equiv.swap 0 1 u) (Equiv.swap 0 1 v) ↔ G.Adj u v) ∧
      (∀ (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1),
        weightedPRVec G hd0 hd1 0 = weightedPRVec G hd0 hd1 1 ∧
        quadVarKey R (fun _ ↦ 1) (weightedPRVec G hd0 hd1) 0 =
          quadVarKey R (fun _ ↦ 1) (weightedPRVec G hd0 hd1) 1) ∧
      (newLinearVarKey (L := Fin 1) (V := Fin 3)
        (fun _ v ↦ if v = 2 then -1 else 1) (fun _ ↦ 1) 0 0 =
        newLinearVarKey (L := Fin 1) (V := Fin 3)
          (fun _ v ↦ if v = 2 then -1 else 1) (fun _ ↦ 1) 0 1) := by
  let R : R1CS (PrimeField 7) 1 3 :=
    { A := Matrix.of fun _ ↦ Pi.single (1 : Fin 4) 1
      B := Matrix.of fun _ ↦ Pi.single (2 : Fin 4) 1
      C := Matrix.of fun _ ↦ Pi.single (3 : Fin 4) 1 }
  let G : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∨ u = 1) ∧ v = 2⟩
  let _instDec : DecidableRel G.Adj := fun u v ↦
    inferInstanceAs (Decidable ((u = 0 ∨ u = 1) ∧ v = 2))
  have hreq1 : R.SatisfiesReq1 := by
    rw [R1CS.satisfiesReq1_iff]
    intro i
    left
    rw [R1CS.isPureQuadraticRow_iff]
    refine ⟨0, 1, 2, rfl, rfl, rfl⟩
  have hsymR : (R.swapRowAB (fun _ ↦ true)).permuteVars (Equiv.swap 0 1) = R := by
    ext i j
    · fin_cases i; fin_cases j <;> decide
    · fin_cases i; fin_cases j <;> decide
    · fin_cases i; fin_cases j <;> decide
  have hsymG : ∀ u v : Fin 3, G.Adj (Equiv.swap 0 1 u) (Equiv.swap 0 1 v) ↔ G.Adj u v := by
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  refine ⟨R, G, inferInstance, hreq1, hsymR, hsymG, ?_, ?_⟩
  · intro d hd0 hd1
    have hpr : weightedPRVec G hd0 hd1 0 = weightedPRVec G hd0 hd1 1 := by
      have h := weightedPRVec_automorphism_invariant G (Equiv.swap 0 1) hsymG hd0 hd1 1
      simpa using h
    refine ⟨hpr, ?_⟩
    have hvar0 : R.VarInRow 0 0 := (R1CS.varInRow_iff).mpr (Or.inl (by decide))
    have hvar1 : R.VarInRow 0 1 := (R1CS.varInRow_iff).mpr (Or.inr (Or.inl (by decide)))
    have hq0 : R.IsPureQuadraticRow 0 := (R1CS.isPureQuadraticRow_iff).mpr ⟨0, 1, 2, rfl, rfl, rfl⟩
    let _instNZ : NeZero (1 : PrimeField 7) := ⟨by decide⟩
    have hnl : ¬ R.IsLinearRow 0 := hq0.not_isLinearRow
    have hmax0 : maxQuadRowWeight R (fun _ ↦ 1) 0 = (1 : ℝ) := by
      classical
      unfold maxQuadRowWeight
      have hfilt : (Finset.univ.filter fun i : Fin 1 ↦ ¬ R.IsLinearRow i ∧ R.VarInRow i 0) =
          {0} := by
        ext i
        fin_cases i
        simp [hnl, hvar0]
      rw [hfilt, Finset.sup_singleton]
    have hmax1 : maxQuadRowWeight R (fun _ ↦ 1) 1 = (1 : ℝ) := by
      classical
      unfold maxQuadRowWeight
      have hfilt : (Finset.univ.filter fun i : Fin 1 ↦ ¬ R.IsLinearRow i ∧ R.VarInRow i 1) =
          {0} := by
        ext i
        fin_cases i
        simp [hnl, hvar1]
      rw [hfilt, Finset.sup_singleton]
    simp [quadVarKey, hmax0, hmax1, hpr]
  · simp [newLinearVarKey, newLinearVarWeight]

end Stage3SortingAndCanonicality

end Papers.arxiv_2309_04274
