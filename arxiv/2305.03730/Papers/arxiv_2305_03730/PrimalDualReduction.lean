module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaan Übi, Evald Übi, "A version of the
   simplex method for solving linear systems of inequalities and linear programming problems",
   arXiv:2305.03730 (v1), https://arxiv.org/abs/2305.03730. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03730.DualFeasibility

/-!
# Primal–Dual Reduction to a Single Linear Inequality System

Formalization of the primal–dual linear programming reduction in Section 4 (equations `(4)`–`(9)`,
`main.tex:466-497`) of Jaan Übi and Evald Übi, *A version of the simplex method for solving linear
systems of inequalities and linear programming problems* (`arXiv:2305.03730v1`), verified under
standard Lean axioms.

## Main declarations

- `IsCombinedPrimalDualIneq`: combined primal–dual inequality system `(6)`–`(9)` consisting of
  `c ⬝ᵥ x ≤ b ⬝ᵥ y`, `A *ᵥ x ≥ b`, `Aᵀ *ᵥ y ≤ c`, `0 ≤ x`, and `0 ≤ y`.
- `combinedMatrix`, `combinedRhs`, `isCombinedPrimalDualIneq_iff_isIneqPrimalFeasible`: explicit
  block-matrix encoding `(M z ≥ d, z ≥ 0)` of `(6)`–`(9)` in the form `(1)` of Section 2.
- `isCombinedPrimalDualIneq_iff_optimal`: over any ordered commutative ring, `(x, y)` solves
  `(6)`–`(9)` iff `x` is primal optimal for `(4)`, `y` is dual optimal for `(5)`, and
  `c ⬝ᵥ x = b ⬝ᵥ y`.
- `exists_isCombinedPrimalDualIneq_iff`, `exists_combined_isIneqPrimalFeasible_iff`: over any
  linearly ordered field, solvability of the combined system `(6)`–`(9)` is equivalent to joint
  feasibility of the primal LP `(4)` and dual LP `(5)`.
- `pdEx32A`, `pdEx32b`, `pdEx32c`, `pdEx32Sol`, `pdEx32DualSol`,
  `pdEx32_isCombinedPrimalDualIneq`, `pdEx32_optimal`: verification on Example 3.2
  (`main.tex:496`) with `x = (0, 2, 0, 2)ᵀ`, `y = (0, 0, 1)`, and optimal value `18`.
- `pdEx32Tableau0`, `pdEx32Tableau1`, `pdEx32Tableau2`, `pdEx32Tableau3`, `pdEx32SlackCols`,
  `pdEx32Tableau0_lexMinPivot`, `pdEx32Tableau1_lexMinPivot`, `pdEx32Tableau2_lexMinPivot`,
  `isBasicTableau_pdEx32Tableau3`, `pdEx32Tableau3_wRow_nonpos`,
  `pdEx32Tableau3_extractedPrimal`, `pdEx32_isCombinedPrimalDualIneq_of_three_pivots`:
  explicit 3-step simplex solution of the combined system `(6)`–`(9)` for Example 3.2
  (`main.tex:496`), verifying lexicographic leaving-row selection at each step and extracting
  `x = (0, 2, 0, 2)ᵀ`, `y = (0, 0, 1)` from the final `w`-row.

## Source correspondence

- `main.tex`, Section 4 (`main.tex:466-497`), equations `(4)`–`(9)`,
  and Example 3.2 (`main.tex:189-195`, `main.tex:496`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_03730

open scoped Matrix

/-! ### Combined primal–dual inequality system (equations (6)–(9)) -/

section CombinedDefs
variable {m n R : Type*}

/-- The combined primal–dual linear inequality system `(6)`–`(9)` (`main.tex:483-494`) for the
primal LP `(4)` (`min c ⬝ᵥ x` s.t. `A *ᵥ x ≥ b, x ≥ 0`) and dual LP `(5)` (`max b ⬝ᵥ y` s.t.
`Aᵀ *ᵥ y ≤ c, y ≥ 0`):
- `(6)`: `-(c, x) + (y, b) ≥ 0`, written `c ⬝ᵥ x ≤ b ⬝ᵥ y`;
- `(7)`: `A *ᵥ x ≥ b`;
- `(8)`: `-y A ≥ -c`, written `Aᵀ *ᵥ y ≤ c`;
- `(9)`: `0 ≤ x` and `0 ≤ y`. -/
def IsCombinedPrimalDualIneq [Fintype m] [Fintype n] [CommSemiring R] [PartialOrder R]
    (A : Matrix m n R) (b : m → R) (c : n → R) (x : n → R) (y : m → R) : Prop :=
  c ⬝ᵥ x ≤ b ⬝ᵥ y ∧
    (∀ i, b i ≤ (A *ᵥ x) i) ∧ (∀ j, (Aᵀ *ᵥ y) j ≤ c j) ∧ (∀ j, 0 ≤ x j) ∧ (∀ i, 0 ≤ y i)

lemma isCombinedPrimalDualIneq_def [Fintype m] [Fintype n] [CommSemiring R] [PartialOrder R]
    (A : Matrix m n R) (b : m → R) (c : n → R) (x : n → R) (y : m → R) :
    IsCombinedPrimalDualIneq A b c x y =
      (c ⬝ᵥ x ≤ b ⬝ᵥ y ∧
        (∀ i, b i ≤ (A *ᵥ x) i) ∧ (∀ j, (Aᵀ *ᵥ y) j ≤ c j) ∧ (∀ j, 0 ≤ x j) ∧ (∀ i, 0 ≤ y i)) := by
  rw [IsCombinedPrimalDualIneq]

@[simp] lemma isCombinedPrimalDualIneq_iff [Fintype m] [Fintype n] [CommSemiring R] [PartialOrder R]
    {A : Matrix m n R} {b : m → R} {c : n → R} {x : n → R} {y : m → R} :
    IsCombinedPrimalDualIneq A b c x y ↔
      c ⬝ᵥ x ≤ b ⬝ᵥ y ∧
        (∀ i, b i ≤ (A *ᵥ x) i) ∧ (∀ j, (Aᵀ *ᵥ y) j ≤ c j) ∧ (∀ j, 0 ≤ x j) ∧ (∀ i, 0 ≤ y i) :=
  .rfl

/-- Characterization of `(6)`–`(9)` as joint primal feasibility `(7),(9)`, dual feasibility
`(8),(9)`, and the reverse weak-duality inequality `(6)`. -/
theorem isCombinedPrimalDualIneq_iff_feasible [Fintype m] [Fintype n] [CommSemiring R]
    [PartialOrder R] {A : Matrix m n R} {b : m → R} {c : n → R} {x : n → R} {y : m → R} :
    IsCombinedPrimalDualIneq A b c x y ↔
      c ⬝ᵥ x ≤ b ⬝ᵥ y ∧
        LinearProgramming.IsIneqPrimalFeasible A b x ∧
        LinearProgramming.IsIneqDualFeasible A c y := by
  simp only [isCombinedPrimalDualIneq_iff, LinearProgramming.isIneqPrimalFeasible_iff,
    LinearProgramming.isIneqDualFeasible_iff]
  tauto

/-- Block coefficient matrix `M` of dimensions `(1 + m + n) × (n + m)` representing equations
`(6)`–`(8)` in the standard inequality form `M z ≥ d` of Section 2 (`(1)`), where
`z = Sum.elim x y`. -/
def combinedMatrix [Neg R] [Zero R] (A : Matrix m n R) (b : m → R) (c : n → R) :
    Matrix (Unit ⊕ (m ⊕ n)) (n ⊕ m) R :=
  Matrix.of fun row col ↦
    match row, col with
    | .inl (), .inl j => -c j
    | .inl (), .inr i => b i
    | .inr (.inl i), .inl j => A i j
    | .inr (.inl _), .inr _ => 0
    | .inr (.inr _), .inl _ => 0
    | .inr (.inr j), .inr i => -A i j

@[simp] lemma combinedMatrix_apply_inl_inl [Neg R] [Zero R]
    (A : Matrix m n R) (b : m → R) (c : n → R) (j : n) :
    combinedMatrix A b c (.inl ()) (.inl j) = -c j := by
  rw [combinedMatrix]; rfl

@[simp] lemma combinedMatrix_apply_inl_inr [Neg R] [Zero R]
    (A : Matrix m n R) (b : m → R) (c : n → R) (i : m) :
    combinedMatrix A b c (.inl ()) (.inr i) = b i := by
  rw [combinedMatrix]; rfl

@[simp] lemma combinedMatrix_apply_inr_inl_inl [Neg R] [Zero R]
    (A : Matrix m n R) (b : m → R) (c : n → R) (i : m) (j : n) :
    combinedMatrix A b c (.inr (.inl i)) (.inl j) = A i j := by
  rw [combinedMatrix]; rfl

@[simp] lemma combinedMatrix_apply_inr_inl_inr [Neg R] [Zero R]
    (A : Matrix m n R) (b : m → R) (c : n → R) (i i' : m) :
    combinedMatrix A b c (.inr (.inl i)) (.inr i') = 0 := by
  rw [combinedMatrix]; rfl

@[simp] lemma combinedMatrix_apply_inr_inr_inl [Neg R] [Zero R]
    (A : Matrix m n R) (b : m → R) (c : n → R) (j j' : n) :
    combinedMatrix A b c (.inr (.inr j)) (.inl j') = 0 := by
  rw [combinedMatrix]; rfl

@[simp] lemma combinedMatrix_apply_inr_inr_inr [Neg R] [Zero R]
    (A : Matrix m n R) (b : m → R) (c : n → R) (j : n) (i : m) :
    combinedMatrix A b c (.inr (.inr j)) (.inr i) = -A i j := by
  rw [combinedMatrix]; rfl

/-- Block right-hand side vector `d = (0, b, -c)` of equations `(6)`–`(8)` in the standard
inequality form `M z ≥ d` of Section 2 (`(1)`). -/
def combinedRhs [Neg R] [Zero R] (b : m → R) (c : n → R) : Unit ⊕ (m ⊕ n) → R :=
  Sum.elim (fun _ ↦ 0) (Sum.elim b (fun j ↦ -c j))

@[simp] lemma combinedRhs_inl [Neg R] [Zero R] (b : m → R) (c : n → R) :
    combinedRhs b c (.inl ()) = 0 := by
  rw [combinedRhs]; rfl

@[simp] lemma combinedRhs_inr_inl [Neg R] [Zero R] (b : m → R) (c : n → R) (i : m) :
    combinedRhs b c (.inr (.inl i)) = b i := by
  rw [combinedRhs]; rfl

@[simp] lemma combinedRhs_inr_inr [Neg R] [Zero R] (b : m → R) (c : n → R) (j : n) :
    combinedRhs b c (.inr (.inr j)) = -c j := by
  rw [combinedRhs]; rfl

end CombinedDefs

/-! ### Block-matrix reduction and primal–dual optimality equivalence -/

section CombinedMulVec
variable {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]

private lemma combinedMatrix_mulVec_inl (A : Matrix m n R) (b : m → R) (c : n → R)
    (x : n → R) (y : m → R) :
    (combinedMatrix A b c *ᵥ Sum.elim x y) (.inl ()) = -(c ⬝ᵥ x) + b ⬝ᵥ y := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, combinedMatrix_apply_inl_inl,
    combinedMatrix_apply_inl_inr, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]

private lemma combinedMatrix_mulVec_inr_inl (A : Matrix m n R) (b : m → R) (c : n → R)
    (x : n → R) (y : m → R) (i : m) :
    (combinedMatrix A b c *ᵥ Sum.elim x y) (.inr (.inl i)) = (A *ᵥ x) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma combinedMatrix_mulVec_inr_inr (A : Matrix m n R) (b : m → R) (c : n → R)
    (x : n → R) (y : m → R) (j : n) :
    (combinedMatrix A b c *ᵥ Sum.elim x y) (.inr (.inr j)) = -((Aᵀ *ᵥ y) j) := by
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fintype.sum_sum_type,
    combinedMatrix_apply_inr_inr_inl, combinedMatrix_apply_inr_inr_inr, Sum.elim_inl,
    Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib]

end CombinedMulVec

section CombinedRing
variable {m n R : Type*} [Fintype m] [Fintype n] [CommRing R] [PartialOrder R] [IsOrderedRing R]

/-- **Block-matrix equivalence for `(6)`–`(9)`**: `(x, y)` satisfies the combined primal–dual
system `(6)`–`(9)` iff `z = Sum.elim x y` is a feasible solution to the linear inequality system
`combinedMatrix A b c *ᵥ z ≥ combinedRhs b c, z ≥ 0` of the form `(1)`. -/
theorem isCombinedPrimalDualIneq_iff_isIneqPrimalFeasible
    {A : Matrix m n R} {b : m → R} {c : n → R} {x : n → R} {y : m → R} :
    IsCombinedPrimalDualIneq A b c x y ↔
      LinearProgramming.IsIneqPrimalFeasible
        (combinedMatrix A b c) (combinedRhs b c) (Sum.elim x y) := by
  rw [isCombinedPrimalDualIneq_iff, LinearProgramming.isIneqPrimalFeasible_iff]
  simp only [Sum.forall, Unique.forall_iff, PUnit.default_eq_unit, combinedRhs_inl,
    combinedRhs_inr_inl, combinedRhs_inr_inr, combinedMatrix_mulVec_inl,
    combinedMatrix_mulVec_inr_inl, combinedMatrix_mulVec_inr_inr, Sum.elim_inl, Sum.elim_inr,
    neg_add_eq_sub, sub_nonneg, neg_le_neg_iff]
  tauto

/-- **Primal–dual optimality equivalence (`main.tex:466-494`)**: over any ordered commutative ring,
`(x, y)` solves the combined linear inequality system `(6)`–`(9)` iff `x` is an optimal solution
to the primal LP `(4)`, `y` is an optimal solution to the dual LP `(5)`, and their objective values
coincide (`c ⬝ᵥ x = b ⬝ᵥ y`). -/
theorem isCombinedPrimalDualIneq_iff_optimal
    {A : Matrix m n R} {b : m → R} {c : n → R} {x : n → R} {y : m → R} :
    IsCombinedPrimalDualIneq A b c x y ↔
      LinearProgramming.IsIneqPrimalOptimal A b c x ∧
        LinearProgramming.IsIneqDualOptimal A b c y ∧
        c ⬝ᵥ x = b ⬝ᵥ y := by
  refine ⟨fun h ↦ ?_, fun ⟨hxOpt, hyOpt, heq⟩ ↦ ?_⟩
  · obtain ⟨hcxby, hx, hy⟩ := isCombinedPrimalDualIneq_iff_feasible.mp h
    have hweak := LinearProgramming.ineq_weak_duality hx hy
    have heq : c ⬝ᵥ x = b ⬝ᵥ y := le_antisymm hcxby hweak
    refine ⟨⟨hx, fun x' hx' ↦ ?_⟩, ⟨hy, fun y' hy' ↦ ?_⟩, heq⟩
    · rw [heq]
      exact LinearProgramming.ineq_weak_duality hx' hy
    · rw [← heq]
      exact LinearProgramming.ineq_weak_duality hx hy'
  · exact isCombinedPrimalDualIneq_iff_feasible.mpr
      ⟨le_of_eq heq, hxOpt.isIneqPrimalFeasible, hyOpt.isIneqDualFeasible⟩

end CombinedRing

/-! ### Strong duality solvability equivalence over ordered fields -/

section CombinedField
variable {m n K : Type*} [Fintype m] [Fintype n] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Strong duality equivalence for `(6)`–`(9)`**: over any linearly ordered field `K`, the
combined inequality system `(6)`–`(9)` has a solution `(x, y)` iff both the primal LP `(4)` and
the dual LP `(5)` are feasible. -/
theorem exists_isCombinedPrimalDualIneq_iff (A : Matrix m n K) (b : m → K) (c : n → K) :
    (∃ x y, IsCombinedPrimalDualIneq A b c x y) ↔
      (∃ x, LinearProgramming.IsIneqPrimalFeasible A b x) ∧
        (∃ y, LinearProgramming.IsIneqDualFeasible A c y) := by
  refine ⟨fun ⟨x, y, h⟩ ↦ ?_, fun ⟨hP, hD⟩ ↦ ?_⟩
  · obtain ⟨_, hx, hy⟩ := isCombinedPrimalDualIneq_iff_feasible.mp h
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · obtain ⟨x, y, hxOpt, hyOpt, heq⟩ :=
      LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
    exact ⟨x, y, isCombinedPrimalDualIneq_iff_optimal.mpr ⟨hxOpt, hyOpt, heq⟩⟩

/-- Feasibility of the combined block system `combinedMatrix A b c *ᵥ z ≥ combinedRhs b c, z ≥ 0`
in the form `(1)` is equivalent to joint feasibility of the primal LP `(4)` and dual LP `(5)`. -/
theorem exists_combined_isIneqPrimalFeasible_iff (A : Matrix m n K) (b : m → K) (c : n → K) :
    (∃ z : n ⊕ m → K,
      LinearProgramming.IsIneqPrimalFeasible (combinedMatrix A b c) (combinedRhs b c) z) ↔
      (∃ x, LinearProgramming.IsIneqPrimalFeasible A b x) ∧
        (∃ y, LinearProgramming.IsIneqDualFeasible A c y) := by
  rw [← exists_isCombinedPrimalDualIneq_iff]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z ∘ Sum.inl, z ∘ Sum.inr, ?_⟩, fun ⟨x, y, hxy⟩ ↦ ⟨Sum.elim x y, ?_⟩⟩
  · have hz' : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
      ext col
      cases col <;> rfl
    exact isCombinedPrimalDualIneq_iff_isIneqPrimalFeasible.mpr (hz'.symm ▸ hz)
  · exact isCombinedPrimalDualIneq_iff_isIneqPrimalFeasible.mp hxy

end CombinedField

/-! ### Verification on Example 3.2 (`main.tex:496`) -/

section Example32

/-- Constraint matrix `A` from Example 3.2 (`main.tex:192-194`). -/
def pdEx32A : Matrix (Fin 3) (Fin 4) ℚ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 2
    | 0, 1 => 9
    | 0, 2 => -1
    | 0, 3 => -9
    | 1, 0 => -1 / 3
    | 1, 1 => -1
    | 1, 2 => 1 / 3
    | 1, 3 => 2
    | 2, 0 => -2
    | 2, 1 => -3
    | 2, 2 => 1
    | 2, 3 => 12

/-- Right-hand side vector `b` from Example 3.2 (`main.tex:192-194`). -/
def pdEx32b : Fin 3 → ℚ := ![0, 0, 18]

/-- Objective cost vector `c` from Example 3.2 (`main.tex:191`). -/
def pdEx32c : Fin 4 → ℚ := ![-2, -3, 1, 12]

/-- Optimal primal solution `x = (0, 2, 0, 2)ᵀ` reported in Section 4 (`main.tex:496`). -/
def pdEx32Sol : Fin 4 → ℚ := ![0, 2, 0, 2]

/-- Optimal dual solution `y = (0, 0, 1)` reported in Section 4 (`main.tex:496`). -/
def pdEx32DualSol : Fin 3 → ℚ := ![0, 0, 1]

/-- Verification that `(pdEx32Sol, pdEx32DualSol)` solves the combined primal–dual inequality
system `(6)`–`(9)` for Example 3.2 (`main.tex:496`). -/
theorem pdEx32_isCombinedPrimalDualIneq :
    IsCombinedPrimalDualIneq pdEx32A pdEx32b pdEx32c pdEx32Sol pdEx32DualSol := by
  simp only [isCombinedPrimalDualIneq_iff, Fin.forall_fin_succ, Fin.sum_univ_three,
    Fin.sum_univ_four, Matrix.mulVec, Matrix.transpose_apply, dotProduct, pdEx32A, pdEx32b,
    pdEx32c, pdEx32Sol, pdEx32DualSol, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  norm_num

/-- Verification that `Sum.elim pdEx32Sol pdEx32DualSol` solves the block inequality system `(1)`
for Example 3.2. -/
theorem pdEx32_isIneqPrimalFeasible_combined :
    LinearProgramming.IsIneqPrimalFeasible
      (combinedMatrix pdEx32A pdEx32b pdEx32c)
      (combinedRhs pdEx32b pdEx32c)
      (Sum.elim pdEx32Sol pdEx32DualSol) :=
  isCombinedPrimalDualIneq_iff_isIneqPrimalFeasible.mp pdEx32_isCombinedPrimalDualIneq

/-- Simultaneous optimality of `x = (0, 2, 0, 2)ᵀ` and `y = (0, 0, 1)` for Example 3.2 with
common primal–dual optimal objective value `18`. -/
theorem pdEx32_optimal :
    LinearProgramming.IsIneqPrimalOptimal pdEx32A pdEx32b pdEx32c pdEx32Sol ∧
      LinearProgramming.IsIneqDualOptimal pdEx32A pdEx32b pdEx32c pdEx32DualSol ∧
      pdEx32c ⬝ᵥ pdEx32Sol = 18 := by
  obtain ⟨hxOpt, hyOpt, _⟩ :=
    isCombinedPrimalDualIneq_iff_optimal.mp pdEx32_isCombinedPrimalDualIneq
  refine ⟨hxOpt, hyOpt, ?_⟩
  simp only [Fin.sum_univ_four, dotProduct, pdEx32c, pdEx32Sol,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  norm_num

/-! #### Three-step simplex solution of `(6)`–`(9)` (`main.tex:496`) -/

/-- Initial simplex tableau for the combined primal–dual inequality system `(6)`–`(9)` of
Example 3.2 (`main.tex:496`). -/
def pdEx32Tableau0 : SimplexTableau (Unit ⊕ (Fin 3 ⊕ Fin 4)) (Fin 4 ⊕ Fin 3) ℚ :=
  initialTableau (combinedMatrix pdEx32A pdEx32b pdEx32c) (combinedRhs pdEx32b pdEx32c)

/-- Step 1 tableau obtained by pivoting on row `x₄` (`.inl 3`) and the third primal constraint
column (`.inl (.inr (.inl 2))`). -/
def pdEx32Tableau1 : SimplexTableau (Unit ⊕ (Fin 3 ⊕ Fin 4)) (Fin 4 ⊕ Fin 3) ℚ :=
  pdEx32Tableau0.pivotStep (.inl 3) (.inl (.inr (.inl 2)))

/-- Step 2 tableau obtained by pivoting on row `y₃` (`.inr 2`) and the duality-gap constraint
column (`.inl (.inl ())`). -/
def pdEx32Tableau2 : SimplexTableau (Unit ⊕ (Fin 3 ⊕ Fin 4)) (Fin 4 ⊕ Fin 3) ℚ :=
  pdEx32Tableau1.pivotStep (.inr 2) (.inl (.inl ()))

/-- Step 3 (final) tableau obtained by pivoting on row `x₂` (`.inl 1`) and the first primal
constraint column (`.inl (.inr (.inl 0))`). -/
def pdEx32Tableau3 : SimplexTableau (Unit ⊕ (Fin 3 ⊕ Fin 4)) (Fin 4 ⊕ Fin 3) ℚ :=
  pdEx32Tableau2.pivotStep (.inl 1) (.inl (.inr (.inl 0)))

/-- Slack-column ordering for lexicographic leaving-row selection in the combined primal–dual
tableau of Example 3.2. -/
def pdEx32SlackCols : List ((Unit ⊕ (Fin 3 ⊕ Fin 4)) ⊕ (Fin 4 ⊕ Fin 3)) :=
  (List.finRange 4).map (.inr ∘ .inl) ++ (List.finRange 3).map (.inr ∘ .inr)

lemma pdEx32SlackCols_def :
    pdEx32SlackCols =
      (List.finRange 4).map (.inr ∘ .inl) ++ (List.finRange 3).map (.inr ∘ .inr) := by
  rw [pdEx32SlackCols]

private lemma pdEx32SlackCols_eq :
    pdEx32SlackCols =
      [.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3),
        .inr (.inr 0), .inr (.inr 1), .inr (.inr 2)] := by
  rw [pdEx32SlackCols]; decide

/-- The first pivot entry `pdEx32Tableau0.mat (.inl 3) (.inl (.inr (.inl 2))) = 12` is nonzero. -/
theorem pdEx32Tableau0_pivot_ne_zero :
    pdEx32Tableau0.mat (.inl 3) (.inl (.inr (.inl 2))) ≠ 0 := by
  norm_num [pdEx32Tableau0, pdEx32A]

/-- The second pivot entry `pdEx32Tableau1.mat (.inr 2) (.inl (.inl ())) = 18` is nonzero. -/
theorem pdEx32Tableau1_pivot_ne_zero :
    pdEx32Tableau1.mat (.inr 2) (.inl (.inl ())) ≠ 0 := by
  norm_num [pdEx32Tableau1, pdEx32Tableau0, pdEx32A, pdEx32b, pdEx32c]

/-- The third pivot entry `pdEx32Tableau2.mat (.inl 1) (.inl (.inr (.inl 0))) = 27 / 4` is nonzero.
-/
theorem pdEx32Tableau2_pivot_ne_zero :
    pdEx32Tableau2.mat (.inl 1) (.inl (.inr (.inl 0))) ≠ 0 := by
  norm_num [pdEx32Tableau2, pdEx32Tableau1, pdEx32Tableau0, pdEx32A, pdEx32b, pdEx32c]

/-- In `pdEx32Tableau0`, row `x₄` (`.inl 3`) is the lexicographically minimal leaving row over
the slack columns for pivot column `.inl (.inr (.inl 2))`. -/
theorem pdEx32Tableau0_lexMinPivot :
    IsLexMinPivotRow pdEx32Tableau0 pdEx32SlackCols (.inl (.inr (.inl 2))) (.inl 3) := by
  rw [isLexMinPivotRow_iff]
  refine ⟨by norm_num [pdEx32Tableau0, pdEx32A], fun r' hr' hne ↦ ?_⟩
  rcases r' with j | i
  · fin_cases j
    · norm_num [pdEx32Tableau0, pdEx32A] at hr'
    · norm_num [pdEx32Tableau0, pdEx32A] at hr'
    · simp only [pdEx32SlackCols_eq, List.map_cons, List.map_nil]
      norm_num [pdEx32Tableau0, pdEx32A]
      exact List.Lex.rel (by norm_num)
    · exact absurd rfl hne
  · fin_cases i <;> norm_num [pdEx32Tableau0, pdEx32A] at hr'

/-- In `pdEx32Tableau1`, row `y₃` (`.inr 2`) is the unique positive (hence lexicographically
minimal) leaving row over the slack columns for pivot column `.inl (.inl ())`. -/
theorem pdEx32Tableau1_lexMinPivot :
    IsLexMinPivotRow pdEx32Tableau1 pdEx32SlackCols (.inl (.inl ())) (.inr 2) := by
  rw [isLexMinPivotRow_iff]
  refine ⟨by norm_num [pdEx32Tableau1, pdEx32Tableau0, pdEx32A, pdEx32b, pdEx32c],
    fun r' hr' hne ↦ ?_⟩
  rcases r' with j | i
  · fin_cases j <;> norm_num [pdEx32Tableau1, pdEx32Tableau0, pdEx32A, pdEx32b, pdEx32c] at hr'
  · fin_cases i
    · norm_num [pdEx32Tableau1, pdEx32Tableau0, pdEx32A, pdEx32b, pdEx32c] at hr'
    · norm_num [pdEx32Tableau1, pdEx32Tableau0, pdEx32A, pdEx32b, pdEx32c] at hr'
    · exact absurd rfl hne

/-- In `pdEx32Tableau2`, row `x₂` (`.inl 1`) is the lexicographically minimal leaving row over
the slack columns for pivot column `.inl (.inr (.inl 0))`. -/
theorem pdEx32Tableau2_lexMinPivot :
    IsLexMinPivotRow pdEx32Tableau2 pdEx32SlackCols (.inl (.inr (.inl 0))) (.inl 1) := by
  rw [isLexMinPivotRow_iff]
  refine ⟨by norm_num [pdEx32Tableau2, pdEx32Tableau1, pdEx32Tableau0, pdEx32A, pdEx32b, pdEx32c],
    fun r' hr' hne ↦ ?_⟩
  rcases r' with j | i
  · fin_cases j
    · simp only [pdEx32SlackCols_eq, List.map_cons, List.map_nil]
      norm_num [pdEx32Tableau2, pdEx32Tableau1, pdEx32Tableau0, pdEx32A, pdEx32b, pdEx32c]
      exact List.Lex.rel (by norm_num)
    · exact absurd rfl hne
    · norm_num [pdEx32Tableau2, pdEx32Tableau1, pdEx32Tableau0, pdEx32A, pdEx32b, pdEx32c] at hr'
    · norm_num [pdEx32Tableau2, pdEx32Tableau1, pdEx32Tableau0, pdEx32A, pdEx32b, pdEx32c] at hr'
  · fin_cases i <;>
      norm_num [pdEx32Tableau2, pdEx32Tableau1, pdEx32Tableau0, pdEx32A, pdEx32b, pdEx32c] at hr'

/-- After three simplex pivots, `pdEx32Tableau3` is a valid basic tableau for the combined
primal–dual system `(6)`–`(9)` of Example 3.2. -/
theorem isBasicTableau_pdEx32Tableau3 :
    IsBasicTableau (combinedMatrix pdEx32A pdEx32b pdEx32c) (combinedRhs pdEx32b pdEx32c)
      pdEx32Tableau3
      (Function.update
        (Function.update (Function.update Sum.inr (.inl 3) (.inl (.inr (.inl 2))))
          (.inr 2) (.inl (.inl ())))
        (.inl 1) (.inl (.inr (.inl 0)))) :=
  (((isBasicTableau_initialTableau
      (combinedMatrix pdEx32A pdEx32b pdEx32c) (combinedRhs pdEx32b pdEx32c)).pivotStep
        pdEx32Tableau0_pivot_ne_zero).pivotStep
      pdEx32Tableau1_pivot_ne_zero).pivotStep pdEx32Tableau2_pivot_ne_zero

/-- The `w`-row of the final tableau `pdEx32Tableau3` is entrywise non-positive. -/
theorem pdEx32Tableau3_wRow_nonpos : ∀ col, pdEx32Tableau3.wRow col ≤ 0 := by
  rintro ((u | (i | j)) | (j | i))
  · cases u
    norm_num [pdEx32Tableau3, pdEx32Tableau2, pdEx32Tableau1, pdEx32Tableau0,
      initialTableau_wRow_apply, pdEx32A, pdEx32b, pdEx32c]
  · fin_cases i <;> norm_num [pdEx32Tableau3, pdEx32Tableau2, pdEx32Tableau1, pdEx32Tableau0,
      initialTableau_wRow_apply, pdEx32A, pdEx32b, pdEx32c]
  · fin_cases j <;> norm_num [pdEx32Tableau3, pdEx32Tableau2, pdEx32Tableau1, pdEx32Tableau0,
      initialTableau_wRow_apply, pdEx32A, pdEx32b, pdEx32c]
  · fin_cases j <;> norm_num [pdEx32Tableau3, pdEx32Tableau2, pdEx32Tableau1, pdEx32Tableau0,
      initialTableau_wRow_apply, pdEx32A, pdEx32b, pdEx32c]
  · fin_cases i <;> norm_num [pdEx32Tableau3, pdEx32Tableau2, pdEx32Tableau1, pdEx32Tableau0,
      initialTableau_wRow_apply, pdEx32A, pdEx32b, pdEx32c]

/-- The primal–dual vector extracted from `pdEx32Tableau3` equals
`Sum.elim pdEx32Sol pdEx32DualSol`, i.e. `x = (0, 2, 0, 2)ᵀ` and `y = (0, 0, 1)`. -/
theorem pdEx32Tableau3_extractedPrimal :
    pdEx32Tableau3.extractedPrimal = Sum.elim pdEx32Sol pdEx32DualSol := by
  ext r
  rcases r with j | i
  · fin_cases j <;> norm_num [SimplexTableau.extractedPrimal_def, pdEx32Tableau3, pdEx32Tableau2,
      pdEx32Tableau1, pdEx32Tableau0, initialTableau_wRow_apply, pdEx32A, pdEx32b, pdEx32c,
      pdEx32Sol]
  · fin_cases i <;> norm_num [SimplexTableau.extractedPrimal_def, pdEx32Tableau3, pdEx32Tableau2,
      pdEx32Tableau1, pdEx32Tableau0, initialTableau_wRow_apply, pdEx32A, pdEx32b, pdEx32c,
      pdEx32DualSol]

/-- Derivation of `IsCombinedPrimalDualIneq pdEx32A pdEx32b pdEx32c pdEx32Sol pdEx32DualSol`
directly from the three-step simplex solution of `(6)`–`(9)` (`main.tex:496`). -/
theorem pdEx32_isCombinedPrimalDualIneq_of_three_pivots :
    IsCombinedPrimalDualIneq pdEx32A pdEx32b pdEx32c pdEx32Sol pdEx32DualSol := by
  have hfeas : LinearProgramming.IsIneqPrimalFeasible
      (combinedMatrix pdEx32A pdEx32b pdEx32c) (combinedRhs pdEx32b pdEx32c)
      pdEx32Tableau3.extractedPrimal :=
    isBasicTableau_pdEx32Tableau3.isIneqPrimalFeasible_extractedPrimal_iff.mp
      pdEx32Tableau3_wRow_nonpos
  rw [pdEx32Tableau3_extractedPrimal] at hfeas
  exact isCombinedPrimalDualIneq_iff_isIneqPrimalFeasible.mpr hfeas

end Example32

end Papers.arxiv_2305_03730
