module

/-
Source paper attribution (adapted work):
Authors: Mark Turner, Timo Berthold, Mathieu Besançon, and Thorsten Koch.
Title: "Branching via Cutting Plane Selection: Improving Hybrid Branching",
arXiv:2306.06050 (v2), https://arxiv.org/abs/2306.06050v2.
Copyright © 2023 Mark Turner, Timo Berthold, Mathieu Besançon, and Thorsten Koch.
Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode; disclaimer of warranties in
Section 5). This Lean 4 file is an AI-generated formalization adapted from the source
preprint; the source authors do not endorse this adaptation (no endorsement).
-/

public import PaperLib.Optimization.GomoryCut.Disjunction
public import PaperLib.Optimization.GomoryCut.Inequality
public import PaperLib.Optimization.GomoryCut.SimplexTableau

/-!
# Notation Discrepancy Witnesses and Repaired Formulations (`arXiv:2306.06050v2`)

Formal verification of two minor notation discrepancies in Mark Turner, Timo Berthold,
Mathieu Besançon, and Thorsten Koch, *"Branching via Cutting Plane Selection: Improving Hybrid
Branching"* (`arXiv:2306.06050v2`, `main.tex`), together with
general characterization theorems, non-degenerate mixed-integer linear programming (MILP)
counterexamples, and sharp repaired formulations:

1. **Continuous-variable entries of $\boldsymbol{\pi}^G$ in Subsection 3.4**:
   `paperLiteralGmiSplitVec` models the verbatim case-split display for
   $\boldsymbol{\pi}^G \in \mathbb{Z}^n$ in Subsection 3.4 (`main.tex` lines 771–778), which
   rounds every nonbasic tableau entry $\bar{a}_{ji}$ without restricting to the integer-constrained
   coordinate set $\mathcal{J}$. While coinciding with `SimplexBasis.gmiSplitVec` in pure integer
   programming ($\mathcal{J} = \mathrm{univ}$, `paperLiteralGmiSplitVec_eq_gmiSplitVec_univ`), on
   the compact standard-form MILP $x_0 + 2 x_1 = \tfrac{3}{2}$, $x \ge 0$, $x_0 \in \mathbb{Z}$,
   $x_1 \in \mathbb{R}$ (`discrepancyMilpMatrix`) at its unique LP-optimal basic solution
   $\bar{x} = (\tfrac{3}{2}, 0)$ for basis $\mathcal{B} = \{0\}$ (`discrepancyMilpBasis`), the
   literal formula yields $\boldsymbol{\pi}^G_{\mathrm{lit}} = (1, 2)$, which:
   - fails `IsSplitVector discrepancyMilpIntVars` (`not_isSplitVector_paperLiteralGmiSplitVec`),
   - places the MILP-feasible solution $(1, \tfrac{1}{4})$ strictly inside the open split slab
     (`discrepancyMilpFeasiblePt_mem_splitOpenSet_paperLiteralGmiSplitVec`), and
   - yields the vacuous zero intersection-cut normal $(0, 0)$ instead of the GMI cut vector
     $(0, 4)$ (`intersectionCutVec_paperLiteralGmiSplitVec_ne_gmiCutVec`).
   Restricting nonbasic rounding to $i \in \mathcal{J}$ via `SimplexBasis.gmiSplitVec` yields
   $(1, 0)$, preserves all MILP-feasible points, and recovers $(0, 4)$
   (`repairedGmiSplitVec_discrepancyMilp_spec`).
2. **Inline child-subproblem set-builder notation in Section 1**:
   In Section 1 (`main.tex` line 101), the two child LP feasible regions created by branching on
   variable $x_j$ with fractional LP value $x^{\mathrm{LP}}_j \notin \mathbb{Z}$ are written as
   $P \cap \{x^{\mathrm{LP}}_j \le \lfloor x^{\mathrm{LP}}_j \rfloor\}$ and
   $P \cap \{x^{\mathrm{LP}}_j \le \lceil x^{\mathrm{LP}}_j \rceil\}$. In full generality for any
   `P : Set (n → ℝ)` and `xLP : n → ℝ`:
   - `literalLeftSubproblem_eq_empty_of_not_int` shows that whenever
     `xLP j ∉ Set.range (Int.cast : ℤ → ℝ)`, the constant predicate
     `xLP j ≤ (⌊xLP j⌋ : ℝ)` makes `{x ∈ P | xLP j ≤ (⌊xLP j⌋ : ℝ)} = ∅`,
   - `self_mem_literalUpperLeSubproblem` shows that whenever `xLP ∈ P`, `xLP` remains feasible in
     both `{x ∈ P | xLP j ≤ (⌈xLP j⌉ : ℝ)}` and `P ∩ {x | x j ≤ (⌈xLP j⌉ : ℝ)}`, and
   - `literalUpperLeSubproblem_eq_self` shows that `{x ∈ P | xLP j ≤ (⌈xLP j⌉ : ℝ)} = P`.
   Concrete counterexamples and the repaired elementary split partition on
   `discrepancyMilpMatrix` are established in `literalLeftSubproblem_eq_empty`,
   `literalUpperLeSubproblem_eq_self_discrepancyMilp`, `basicSol_mem_literalUpperLeSubproblem`,
   and `repairedBranchingSubproblems_spec`.

## Main declarations

- `Papers.arxiv_2306_06050.paperLiteralGmiSplitVec`,
  `Papers.arxiv_2306_06050.paperLiteralGmiSplitVec_def`,
  `Papers.arxiv_2306_06050.paperLiteralGmiSplitVec_self`,
  `Papers.arxiv_2306_06050.paperLiteralGmiSplitVec_eq_gmiSplitVec_univ`.
- `Papers.arxiv_2306_06050.discrepancyMilpMatrix`,
  `Papers.arxiv_2306_06050.discrepancyMilpRhs`,
  `Papers.arxiv_2306_06050.discrepancyMilpIntVars`,
  `Papers.arxiv_2306_06050.discrepancyMilpObj`,
  `Papers.arxiv_2306_06050.discrepancyMilpBasis`,
  `Papers.arxiv_2306_06050.discrepancyMilpBasis_basicSol`,
  `Papers.arxiv_2306_06050.isCompact_discrepancyMilpLP`,
  `Papers.arxiv_2306_06050.isPrimalOptimal_discrepancyMilpBasis`,
  `Papers.arxiv_2306_06050.discrepancyMilpFeasiblePt_mem`.
- `Papers.arxiv_2306_06050.not_isSplitVector_paperLiteralGmiSplitVec`,
  `Papers.arxiv_2306_06050.discrepancyMilpFeasiblePt_mem_splitOpenSet_paperLiteralGmiSplitVec`,
  `Papers.arxiv_2306_06050.intersectionCutVec_paperLiteralGmiSplitVec_ne_gmiCutVec`,
  `Papers.arxiv_2306_06050.repairedGmiSplitVec_discrepancyMilp_spec`.
- `Papers.arxiv_2306_06050.literalLeftSubproblem_eq_empty_of_not_int`,
  `Papers.arxiv_2306_06050.self_mem_literalUpperLeSubproblem`,
  `Papers.arxiv_2306_06050.literalUpperLeSubproblem_eq_self`,
  `Papers.arxiv_2306_06050.literalLeftSubproblem_eq_empty`,
  `Papers.arxiv_2306_06050.literalUpperLeSubproblem_eq_self_discrepancyMilp`,
  `Papers.arxiv_2306_06050.basicSol_mem_literalUpperLeSubproblem`,
  `Papers.arxiv_2306_06050.repairedBranchingSubproblems_spec`.
-/

public section
open Set Optimization
open scoped Matrix

namespace Papers.arxiv_2306_06050

/-! ### 1. Discrepancy 1: continuous-variable entries of the GMI split vector -/

section DiscrepancyGmiSplitVec

/-- Verbatim case-split formula for $\boldsymbol{\pi}^G \in \mathbb{Z}^n$ on a simplex basis `B`,
rounding every nonbasic entry `B.tableauCoeff j i` without restricting to `i ∈ J`. -/
noncomputable def paperLiteralGmiSplitVec {m n : Type*} {A : Matrix m n ℝ}
    (B : SimplexBasis A) (j : n) (b : m → ℝ) (i : n) : ℤ := by
  classical
  exact if i = j then 1 else if i ∈ B.carrier then 0 else
    if Int.fract (B.tableauCoeff j i) ≤ Int.fract (B.basicSol b j) then
      ⌊B.tableauCoeff j i⌋
    else ⌈B.tableauCoeff j i⌉

/-- Coordinatewise piecewise formula for `paperLiteralGmiSplitVec B j b i`. -/
theorem paperLiteralGmiSplitVec_def {m n : Type*} [DecidableEq n] {A : Matrix m n ℝ}
    (B : SimplexBasis A) (j : n) (b : m → ℝ) (i : n) :
    paperLiteralGmiSplitVec B j b i =
      if i = j then 1 else if i ∈ B.carrier then 0 else
        if Int.fract (B.tableauCoeff j i) ≤ Int.fract (B.basicSol b j) then
          ⌊B.tableauCoeff j i⌋
        else ⌈B.tableauCoeff j i⌉ := by
  by_cases hij : i = j
  · simp only [paperLiteralGmiSplitVec, hij, ↓reduceIte]
  · by_cases hiB : i ∈ B.carrier
    · simp only [paperLiteralGmiSplitVec, hij, hiB, ↓reduceIte]
    · simp only [paperLiteralGmiSplitVec, hij, hiB, ↓reduceIte]

/-- At the branching row index `j`, `paperLiteralGmiSplitVec B j b j` equals `1`. -/
@[simp, grind =]
theorem paperLiteralGmiSplitVec_self {m n : Type*} {A : Matrix m n ℝ}
    (B : SimplexBasis A) (j : n) (b : m → ℝ) :
    paperLiteralGmiSplitVec B j b j = 1 := by
  classical
  rw [paperLiteralGmiSplitVec_def]
  simp

/-- In pure integer programming (`J = Set.univ`), `paperLiteralGmiSplitVec` agrees with the
`J`-supported `SimplexBasis.gmiSplitVec`. -/
theorem paperLiteralGmiSplitVec_eq_gmiSplitVec_univ {m n : Type*} {A : Matrix m n ℝ}
    (B : SimplexBasis A) (j : n) (b : m → ℝ) :
    paperLiteralGmiSplitVec B j b = B.gmiSplitVec univ j b := by
  classical
  ext i
  rw [paperLiteralGmiSplitVec_def, B.gmiSplitVec_def]
  simp

/-- Constraint matrix `[1, 2]` of the planar standard-form MILP $x_0 + 2 x_1 = \tfrac{3}{2}$,
$x \ge 0$, $x_0 \in \mathbb{Z}$, $x_1 \in \mathbb{R}$. -/
def discrepancyMilpMatrix : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]

/-- Explicit matrix entry presentation of `discrepancyMilpMatrix`. -/
theorem discrepancyMilpMatrix_def : discrepancyMilpMatrix = Matrix.of ![![1, 2]] := by
  unfold discrepancyMilpMatrix
  rfl

/-- Right-hand side vector `![3 / 2]` of the planar standard-form MILP. -/
noncomputable def discrepancyMilpRhs : Fin 1 → ℝ := ![3 / 2]

/-- Explicit vector presentation of `discrepancyMilpRhs`. -/
theorem discrepancyMilpRhs_def : discrepancyMilpRhs = ![3 / 2] := by
  unfold discrepancyMilpRhs
  rfl

/-- Integer-constrained coordinate set `{0}` (`x_0` integral, `x_1` continuous). -/
def discrepancyMilpIntVars : Set (Fin 2) := {0}

/-- Explicit set presentation of `discrepancyMilpIntVars`. -/
theorem discrepancyMilpIntVars_def : discrepancyMilpIntVars = {0} := by
  unfold discrepancyMilpIntVars
  rfl

/-- Membership characterization for `discrepancyMilpIntVars`. -/
@[simp, grind =]
theorem mem_discrepancyMilpIntVars_iff {i : Fin 2} : i ∈ discrepancyMilpIntVars ↔ i = 0 := by
  rw [discrepancyMilpIntVars_def]
  exact Iff.rfl

/-- Objective vector `![-1, 0]` (minimizing `-x_0`, equivalently maximizing `x_0`). -/
def discrepancyMilpObj : Fin 2 → ℝ := ![-1, 0]

/-- Explicit vector presentation of `discrepancyMilpObj`. -/
theorem discrepancyMilpObj_def : discrepancyMilpObj = ![-1, 0] := by
  unfold discrepancyMilpObj
  rfl

/-- Simplex basis `carrier = {0}` of `discrepancyMilpMatrix`. -/
def discrepancyMilpBasis : SimplexBasis discrepancyMilpMatrix :=
  SimplexBasis.mkOfLinearInv ({0} : Finset (Fin 2))
    { toFun := fun y _ ↦ y 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (fun v ⟨j, hj⟩ ↦ by
      have hj0 := Finset.mem_singleton.mp hj
      subst hj0
      simp [discrepancyMilpMatrix_def]
      congr)
    (fun y r ↦ by
      fin_cases r
      simp [discrepancyMilpMatrix_def])

/-- Basic index set `discrepancyMilpBasis.carrier = {0}`. -/
@[simp, grind =]
theorem discrepancyMilpBasis_carrier : discrepancyMilpBasis.carrier = {0} := by
  unfold discrepancyMilpBasis
  rfl

private lemma isPrimalFeasible_discrepancyMilp_iff (x : Fin 2 → ℝ) :
    LinearProgramming.IsPrimalFeasible discrepancyMilpMatrix discrepancyMilpRhs x ↔
      x 0 + 2 * x 1 = 3 / 2 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  rw [LinearProgramming.isPrimalFeasible_iff]
  refine ⟨fun ⟨heq, hnn⟩ ↦ ?_,
    fun ⟨heq, h0, h1⟩ ↦ ⟨?_, fun j ↦ by fin_cases j <;> assumption⟩⟩
  · exact ⟨by simpa [discrepancyMilpMatrix_def, discrepancyMilpRhs_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] using congrFun heq 0, hnn 0, hnn 1⟩
  · ext r
    fin_cases r
    simpa [discrepancyMilpMatrix_def, discrepancyMilpRhs_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] using heq

/-- Basic solution `discrepancyMilpBasis.basicSol discrepancyMilpRhs = ![3 / 2, 0]`. -/
theorem discrepancyMilpBasis_basicSol :
    discrepancyMilpBasis.basicSol discrepancyMilpRhs = ![3 / 2, 0] :=
  (discrepancyMilpBasis.eq_basicSol_of_mulVec_eq
    ((isPrimalFeasible_discrepancyMilp_iff ![3 / 2, 0]).mpr (by norm_num)).1 fun i hi ↦ by
      fin_cases i
      · exact (hi (by simp)).elim
      · rfl).symm

/-- Nonemptiness and compactness of the standard-form LP feasible region of
`discrepancyMilpMatrix`. -/
theorem isCompact_discrepancyMilpLP :
    {x | LinearProgramming.IsPrimalFeasible discrepancyMilpMatrix discrepancyMilpRhs x}.Nonempty ∧
      IsCompact
        {x | LinearProgramming.IsPrimalFeasible discrepancyMilpMatrix discrepancyMilpRhs x} := by
  refine ⟨⟨![3 / 2, 0], (isPrimalFeasible_discrepancyMilp_iff _).mpr (by norm_num)⟩, ?_⟩
  refine (isCompact_Icc (a := (0 : Fin 2 → ℝ)) (b := ![3 / 2, 3 / 2])).of_isClosed_subset
    (isConvexPolyhedron_setOf_isPrimalFeasible discrepancyMilpMatrix discrepancyMilpRhs).isClosed ?_
  intro x hx
  rcases (isPrimalFeasible_discrepancyMilp_iff x).mp hx with ⟨heq, hx0, hx1⟩
  refine ⟨fun i ↦ by fin_cases i <;> assumption, fun i ↦ ?_⟩
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    (change x _ ≤ 3 / 2; linarith)

private lemma fract_three_halves : Int.fract (3 / 2 : ℝ) = 1 / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + (1 : ℤ) by norm_num, Int.fract_add_intCast]
  exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩

/-- `discrepancyMilpBasis.basicSol discrepancyMilpRhs` is the unique LP-optimal solution for
`discrepancyMilpObj`, with basic integer variable `0` taking fractional value `3 / 2`
(`Int.fract = 1 / 2 > 0`). -/
theorem isPrimalOptimal_discrepancyMilpBasis :
    LinearProgramming.IsPrimalOptimal discrepancyMilpMatrix discrepancyMilpRhs discrepancyMilpObj
        (discrepancyMilpBasis.basicSol discrepancyMilpRhs) ∧
      (∀ x, LinearProgramming.IsPrimalOptimal
          discrepancyMilpMatrix discrepancyMilpRhs discrepancyMilpObj x →
        x = discrepancyMilpBasis.basicSol discrepancyMilpRhs) ∧
      (0 : Fin 2) ∈ discrepancyMilpBasis.carrier ∧
      (0 : Fin 2) ∈ discrepancyMilpIntVars ∧
      0 < Int.fract (discrepancyMilpBasis.basicSol discrepancyMilpRhs 0) := by
  have hopt : LinearProgramming.IsPrimalOptimal
      discrepancyMilpMatrix discrepancyMilpRhs discrepancyMilpObj ![3 / 2, 0] := by
    rw [LinearProgramming.isPrimalOptimal_iff]
    refine ⟨(isPrimalFeasible_discrepancyMilp_iff _).mpr (by norm_num), fun x hx ↦ ?_⟩
    rcases (isPrimalFeasible_discrepancyMilp_iff x).mp hx with ⟨heq, _, hx1⟩
    simp only [discrepancyMilpObj_def, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith
  refine ⟨discrepancyMilpBasis_basicSol.symm ▸ hopt, fun x hx ↦ ?_, by simp, by simp, ?_⟩
  · rw [discrepancyMilpBasis_basicSol]
    rcases LinearProgramming.isPrimalOptimal_iff.mp hx with ⟨hx_feas, hx_le⟩
    have hle := hx_le ![3 / 2, 0] ((isPrimalFeasible_discrepancyMilp_iff _).mpr (by norm_num))
    rcases (isPrimalFeasible_discrepancyMilp_iff x).mp hx_feas with ⟨heq, _, hx1⟩
    simp only [discrepancyMilpObj_def, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hle
    ext i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · change x 0 = 3 / 2; linarith
    · change x 1 = 0; linarith
  · rw [discrepancyMilpBasis_basicSol]
    simp [fract_three_halves]

/-- Both `(1, 1/4)` and `(0, 3/4)` belong to `milpStdFeasibleSet` of the planar MILP. -/
theorem discrepancyMilpFeasiblePt_mem :
    (![1, 1 / 4] : Fin 2 → ℝ) ∈
        milpStdFeasibleSet discrepancyMilpMatrix discrepancyMilpRhs discrepancyMilpIntVars ∧
      (![0, 3 / 4] : Fin 2 → ℝ) ∈
        milpStdFeasibleSet discrepancyMilpMatrix discrepancyMilpRhs discrepancyMilpIntVars := by
  refine ⟨mem_milpStdFeasibleSet_iff.mpr
      ⟨(isPrimalFeasible_discrepancyMilp_iff _).mpr (by norm_num), ?_⟩,
    mem_milpStdFeasibleSet_iff.mpr
      ⟨(isPrimalFeasible_discrepancyMilp_iff _).mpr (by norm_num), ?_⟩⟩
  · rw [mem_mixedIntPoints_iff]
    intro i hi
    rw [mem_discrepancyMilpIntVars_iff.mp hi]
    exact ⟨1, by norm_num⟩
  · rw [mem_mixedIntPoints_iff]
    intro i hi
    rw [mem_discrepancyMilpIntVars_iff.mp hi]
    exact ⟨0, by norm_num⟩

private lemma discrepancyMilpBasis_tableauRowVec_zero :
    discrepancyMilpBasis.tableauRowVec 0 = ![1, 2] := by
  have hjB : (0 : Fin 2) ∈ discrepancyMilpBasis.carrier := by simp
  have h0 := discrepancyMilpBasis.tableauRowVec_self hjB
  have hdot := discrepancyMilpBasis.tableauRowVec_dotProduct_eq_basicSol (b := discrepancyMilpRhs)
    (x := ![0, 3 / 4]) ((isPrimalFeasible_discrepancyMilp_iff ![0, 3 / 4]).mpr (by norm_num)).1 hjB
  rw [discrepancyMilpBasis_basicSol] at hdot
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
    zero_add] at hdot
  ext i
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · exact h0
  · change discrepancyMilpBasis.tableauRowVec 0 1 = 2
    linarith

private lemma discrepancyMilpBasis_tableauCoeff_zero_one :
    discrepancyMilpBasis.tableauCoeff 0 1 = 2 := by
  have hjB : (0 : Fin 2) ∈ discrepancyMilpBasis.carrier := by simp
  have hiB : (1 : Fin 2) ∉ discrepancyMilpBasis.carrier := by simp
  rw [← discrepancyMilpBasis.tableauRowVec_of_notMem hjB hiB,
    discrepancyMilpBasis_tableauRowVec_zero]
  rfl

private lemma discrepancyMilpBasis_paperLiteralGmiSplitVec :
    paperLiteralGmiSplitVec discrepancyMilpBasis 0 discrepancyMilpRhs = ![1, 2] := by
  ext i
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · exact paperLiteralGmiSplitVec_self discrepancyMilpBasis 0 discrepancyMilpRhs
  · rw [paperLiteralGmiSplitVec_def, discrepancyMilpBasis_tableauCoeff_zero_one]
    simp [Int.fract_nonneg]

/-- Counterexample 1a: `paperLiteralGmiSplitVec` fails `IsSplitVector` on `discrepancyMilpIntVars`
because continuous coordinate `1 ∉ discrepancyMilpIntVars` receives nonzero coefficient `2`. -/
theorem not_isSplitVector_paperLiteralGmiSplitVec :
    ¬ IsSplitVector discrepancyMilpIntVars
      (paperLiteralGmiSplitVec discrepancyMilpBasis 0 discrepancyMilpRhs) := by
  rw [discrepancyMilpBasis_paperLiteralGmiSplitVec, isSplitVector_iff]
  intro h
  have h1 := h 1 (by simp)
  norm_num at h1

/-- Counterexample 1b: the MILP-feasible point `(1, 1/4)` lies strictly inside `splitOpenSet` of
`paperLiteralGmiSplitVec`, so the unguarded split disjunction cuts off a feasible MILP solution. -/
theorem discrepancyMilpFeasiblePt_mem_splitOpenSet_paperLiteralGmiSplitVec :
    (![1, 1 / 4] : Fin 2 → ℝ) ∈
      splitOpenSet (paperLiteralGmiSplitVec discrepancyMilpBasis 0 discrepancyMilpRhs)
        ⌊discrepancyMilpBasis.basicSol discrepancyMilpRhs 0⌋ := by
  have hfloor : ⌊discrepancyMilpBasis.basicSol discrepancyMilpRhs 0⌋ = 1 := by
    rw [discrepancyMilpBasis_basicSol]
    norm_num
  rw [discrepancyMilpBasis_paperLiteralGmiSplitVec, hfloor, mem_splitOpenSet_iff]
  norm_num [dotProduct, Fin.sum_univ_two]

/-- Counterexample 1c: the Minkowski-gauge intersection cut of `paperLiteralGmiSplitVec` vanishes
identically (`0 ≥ 1`), whereas the GMI cut vector of tableau row `0` is `(0, 4)` (`4 x_1 ≥ 1`). -/
theorem intersectionCutVec_paperLiteralGmiSplitVec_ne_gmiCutVec :
    discrepancyMilpBasis.intersectionCutVec discrepancyMilpRhs
        (splitClosedSlab (paperLiteralGmiSplitVec discrepancyMilpBasis 0 discrepancyMilpRhs)
          ⌊discrepancyMilpBasis.basicSol discrepancyMilpRhs 0⌋) = 0 ∧
      gmiCutVec discrepancyMilpIntVars (discrepancyMilpBasis.tableauRowVec 0)
        (discrepancyMilpBasis.basicSol discrepancyMilpRhs 0) = ![0, 4] := by
  have hfloor : ⌊discrepancyMilpBasis.basicSol discrepancyMilpRhs 0⌋ = 1 := by
    rw [discrepancyMilpBasis_basicSol]
    norm_num
  have hxbar : discrepancyMilpBasis.basicSol discrepancyMilpRhs ∈
      splitOpenSet ![1, 2] 1 := by
    rw [discrepancyMilpBasis_basicSol, mem_splitOpenSet_iff]
    norm_num [dotProduct, Fin.sum_univ_two]
  have hray1 : discrepancyMilpBasis.cornerRay 1 = ![-2, 1] := by
    ext k
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · rw [discrepancyMilpBasis.cornerRay_apply_of_mem (by simp) (by simp),
        discrepancyMilpBasis_tableauCoeff_zero_one]
      rfl
    · exact discrepancyMilpBasis.cornerRay_self (by simp)
  refine ⟨?_, ?_⟩
  · rw [discrepancyMilpBasis_paperLiteralGmiSplitVec, hfloor]
    ext i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [discrepancyMilpBasis.intersectionCutVec_apply,
        discrepancyMilpBasis.intersectionCutCoeff_of_mem _ _ (by simp)]
      rfl
    · rw [discrepancyMilpBasis.intersectionCutVec_apply,
        discrepancyMilpBasis.intersectionCutCoeff_of_notMem _ _ (by simp),
        gauge_preimage_add_splitClosedSlab hxbar, hray1, discrepancyMilpBasis_basicSol]
      norm_num [dotProduct, Fin.sum_univ_two]
  · rw [discrepancyMilpBasis_tableauRowVec_zero, discrepancyMilpBasis_basicSol]
    ext i
    fin_cases i
    · rw [gmiCutVec_apply]
      exact gmiCoeff_eq_zero_of_mem_of_intCast (by simp) (z := 1) (by norm_num)
    · rw [gmiCutVec_apply, gmiCoeff_of_notMem_of_nonneg (by simp) (by norm_num)]
      simp only [Matrix.cons_val_zero, fract_three_halves]
      norm_num

/-- Repaired formulation on the same MILP: `discrepancyMilpBasis.gmiSplitVec` equals `(1, 0)`,
satisfies `IsSplitVector`, covers `milpStdFeasibleSet` by `splitLeft ∪ splitRight`, and
reproduces the valid GMI cut vector `(0, 4)` via `intersectionCutVec`. -/
theorem repairedGmiSplitVec_discrepancyMilp_spec :
    discrepancyMilpBasis.gmiSplitVec discrepancyMilpIntVars 0 discrepancyMilpRhs = ![1, 0] ∧
      IsSplitVector discrepancyMilpIntVars
        (discrepancyMilpBasis.gmiSplitVec discrepancyMilpIntVars 0 discrepancyMilpRhs) ∧
      milpStdFeasibleSet discrepancyMilpMatrix discrepancyMilpRhs discrepancyMilpIntVars ⊆
        splitLeft
            {x | LinearProgramming.IsPrimalFeasible discrepancyMilpMatrix discrepancyMilpRhs x}
            (discrepancyMilpBasis.gmiSplitVec discrepancyMilpIntVars 0 discrepancyMilpRhs)
            ⌊discrepancyMilpBasis.basicSol discrepancyMilpRhs 0⌋ ∪
          splitRight
            {x | LinearProgramming.IsPrimalFeasible discrepancyMilpMatrix discrepancyMilpRhs x}
            (discrepancyMilpBasis.gmiSplitVec discrepancyMilpIntVars 0 discrepancyMilpRhs)
            ⌊discrepancyMilpBasis.basicSol discrepancyMilpRhs 0⌋ ∧
      discrepancyMilpBasis.intersectionCutVec discrepancyMilpRhs
          (splitClosedSlab
            (discrepancyMilpBasis.gmiSplitVec discrepancyMilpIntVars 0 discrepancyMilpRhs)
            ⌊discrepancyMilpBasis.basicSol discrepancyMilpRhs 0⌋) = ![0, 4] := by
  have hjB : (0 : Fin 2) ∈ discrepancyMilpBasis.carrier := by simp
  have hjJ : (0 : Fin 2) ∈ discrepancyMilpIntVars := by simp
  have hsp : IsSplitVector discrepancyMilpIntVars
      (discrepancyMilpBasis.gmiSplitVec discrepancyMilpIntVars 0 discrepancyMilpRhs) :=
    discrepancyMilpBasis.isSplitVector_gmiSplitVec discrepancyMilpRhs hjJ
  refine ⟨?_, hsp, ?_, ?_⟩
  · ext i
    fin_cases i
    · exact discrepancyMilpBasis.gmiSplitVec_self discrepancyMilpIntVars 0 discrepancyMilpRhs
    · exact discrepancyMilpBasis.gmiSplitVec_of_notMem_J discrepancyMilpRhs hjJ (by simp)
  · intro x hx
    exact hsp.inter_mixedIntPoints_subset_splitLeft_union_splitRight _ _
      (mem_milpStdFeasibleSet_iff.mp hx)
  · rw [discrepancyMilpBasis.intersectionCutVec_splitClosedSlab_gmiSplitVec hjB hjJ
      isPrimalOptimal_discrepancyMilpBasis.2.2.2.2]
    exact intersectionCutVec_paperLiteralGmiSplitVec_ne_gmiCutVec.2

end DiscrepancyGmiSplitVec

/-! ### 2. Discrepancy 2: inline child-subproblem set-builder notation -/

section DiscrepancyBranchingNotation

/-- General characterization of the literal left branching set-builder expression
`{x ∈ P | xLP j ≤ (⌊xLP j⌋ : ℝ)}`: whenever `xLP j` is non-integral, the constant predicate
is false and the child region collapses to `∅`. -/
theorem literalLeftSubproblem_eq_empty_of_not_int {n : Type*} (P : Set (n → ℝ)) (j : n)
    (xLP : n → ℝ) (hx : xLP j ∉ range (Int.cast : ℤ → ℝ)) :
    {x ∈ P | xLP j ≤ (⌊xLP j⌋ : ℝ)} = ∅ := by
  ext x
  simp only [mem_sep_iff, mem_empty_iff_false, iff_false, not_and]
  intro _ hle
  exact hx ⟨⌊xLP j⌋, le_antisymm (Int.floor_le (xLP j)) hle⟩

/-- General characterization of the literal right branching expressions: whenever `xLP ∈ P`,
`xLP` belongs both to `{x ∈ P | xLP j ≤ (⌈xLP j⌉ : ℝ)}` and to
`P ∩ {x | x j ≤ (⌈xLP j⌉ : ℝ)}`. -/
theorem self_mem_literalUpperLeSubproblem {n : Type*} (P : Set (n → ℝ)) (j : n)
    (xLP : n → ℝ) (hxP : xLP ∈ P) :
    xLP ∈ {x ∈ P | xLP j ≤ (⌈xLP j⌉ : ℝ)} ∧
      xLP ∈ P ∩ {x | x j ≤ (⌈xLP j⌉ : ℝ)} :=
  ⟨⟨hxP, Int.le_ceil (xLP j)⟩, ⟨hxP, Int.le_ceil (xLP j)⟩⟩

/-- General collapse of the constant-predicate upper-bounded branching subproblem: since
`xLP j ≤ ⌈xLP j⌉` holds unconditionally, `{x ∈ P | xLP j ≤ (⌈xLP j⌉ : ℝ)} = P`. -/
theorem literalUpperLeSubproblem_eq_self {n : Type*} (P : Set (n → ℝ)) (j : n)
    (xLP : n → ℝ) :
    {x ∈ P | xLP j ≤ (⌈xLP j⌉ : ℝ)} = P := by
  ext x
  simp only [mem_sep_iff, and_iff_left_iff_imp]
  intro _
  exact Int.le_ceil (xLP j)

/-- Counterexample 2a: writing the constant predicate `xLP 0 ≤ ⌊xLP 0⌋` instead of `x 0 ≤ ⌊xLP 0⌋`
makes the left child subproblem empty even though `(1, 1/4)` is MILP-feasible with `x 0 ≤ 1`. -/
theorem literalLeftSubproblem_eq_empty :
    {x ∈ {x | LinearProgramming.IsPrimalFeasible discrepancyMilpMatrix discrepancyMilpRhs x} |
        discrepancyMilpBasis.basicSol discrepancyMilpRhs 0 ≤
          (⌊discrepancyMilpBasis.basicSol discrepancyMilpRhs 0⌋ : ℝ)} = ∅ :=
  literalLeftSubproblem_eq_empty_of_not_int
    {x | LinearProgramming.IsPrimalFeasible discrepancyMilpMatrix discrepancyMilpRhs x} 0
    (discrepancyMilpBasis.basicSol discrepancyMilpRhs)
    (fract_pos_iff_notMem_range_intCast.mp isPrimalOptimal_discrepancyMilpBasis.2.2.2.2)

/-- Counterexample 2b: writing `x 0 ≤ ⌈xLP 0⌉` instead of `⌈xLP 0⌉ ≤ x 0` leaves the fractional LP
optimum `xLP = (3/2, 0)` feasible in the right child subproblem. -/
theorem basicSol_mem_literalUpperLeSubproblem :
    discrepancyMilpBasis.basicSol discrepancyMilpRhs ∈
      {x | LinearProgramming.IsPrimalFeasible discrepancyMilpMatrix discrepancyMilpRhs x} ∩
        {x | x 0 ≤ (⌈discrepancyMilpBasis.basicSol discrepancyMilpRhs 0⌉ : ℝ)} :=
  (self_mem_literalUpperLeSubproblem
    {x | LinearProgramming.IsPrimalFeasible discrepancyMilpMatrix discrepancyMilpRhs x} 0
    (discrepancyMilpBasis.basicSol discrepancyMilpRhs)
    isPrimalOptimal_discrepancyMilpBasis.1.isPrimalFeasible).2

/-- Counterexample 2b (constant predicate): the literal right subproblem
`{x ∈ P | xLP 0 ≤ (⌈xLP 0⌉ : ℝ)}` equals `P` and still contains `xLP = (3/2, 0)`. -/
theorem literalUpperLeSubproblem_eq_self_discrepancyMilp :
    let P := {x | LinearProgramming.IsPrimalFeasible discrepancyMilpMatrix discrepancyMilpRhs x}
    let xLP := discrepancyMilpBasis.basicSol discrepancyMilpRhs
    {x ∈ P | xLP 0 ≤ (⌈xLP 0⌉ : ℝ)} = P ∧ xLP ∈ {x ∈ P | xLP 0 ≤ (⌈xLP 0⌉ : ℝ)} :=
  ⟨literalUpperLeSubproblem_eq_self _ 0 _,
    (self_mem_literalUpperLeSubproblem _ 0 _
      isPrimalOptimal_discrepancyMilpBasis.1.isPrimalFeasible).1⟩

/-- Repaired elementary branching subproblems on `P`: `splitLeft P (elemSplitVec 0) ⌊xLP 0⌋` and
`splitRight P (elemSplitVec 0) ⌊xLP 0⌋` cut out `x 0 ≤ ⌊xLP 0⌋` and `⌈xLP 0⌉ ≤ x 0`, retain the
MILP-feasible point `(1, 1/4)` in the left child, exclude `xLP`, are mutually disjoint, and cover
`milpStdFeasibleSet`. -/
theorem repairedBranchingSubproblems_spec :
    let P := {x | LinearProgramming.IsPrimalFeasible discrepancyMilpMatrix discrepancyMilpRhs x}
    let xLP := discrepancyMilpBasis.basicSol discrepancyMilpRhs
    splitLeft P (elemSplitVec 0) ⌊xLP 0⌋ = P ∩ {x | x 0 ≤ (⌊xLP 0⌋ : ℝ)} ∧
      splitRight P (elemSplitVec 0) ⌊xLP 0⌋ = P ∩ {x | (⌈xLP 0⌉ : ℝ) ≤ x 0} ∧
      (![1, 1 / 4] : Fin 2 → ℝ) ∈ splitLeft P (elemSplitVec 0) ⌊xLP 0⌋ ∧
      xLP ∉ splitLeft P (elemSplitVec 0) ⌊xLP 0⌋ ∧
      xLP ∉ splitRight P (elemSplitVec 0) ⌊xLP 0⌋ ∧
      Disjoint (splitLeft P (elemSplitVec 0) ⌊xLP 0⌋)
        (splitRight P (elemSplitVec 0) ⌊xLP 0⌋) ∧
      milpStdFeasibleSet discrepancyMilpMatrix discrepancyMilpRhs discrepancyMilpIntVars ⊆
        splitLeft P (elemSplitVec 0) ⌊xLP 0⌋ ∪
          splitRight P (elemSplitVec 0) ⌊xLP 0⌋ := by
  intro P xLP
  have hnotInt : xLP 0 ∉ range (Int.cast : ℤ → ℝ) :=
    fract_pos_iff_notMem_range_intCast.mp isPrimalOptimal_discrepancyMilpBasis.2.2.2.2
  have hnotMem := notMem_splitLeft_and_notMem_splitRight_elemSplitVec_floor P hnotInt
  have hfloor : ⌊xLP 0⌋ = 1 := by
    dsimp [xLP]; rw [discrepancyMilpBasis_basicSol]; norm_num
  refine ⟨splitLeft_elemSplitVec P 0 ⌊xLP 0⌋, splitRight_elemSplitVec_floor_eq_ceil P hnotInt,
    ?_, hnotMem.1, hnotMem.2, ?_, ?_⟩
  · rw [splitLeft_elemSplitVec, hfloor]
    exact ⟨(mem_milpStdFeasibleSet_iff.mp discrepancyMilpFeasiblePt_mem.1).1, by norm_num⟩
  · rw [splitLeft_elemSplitVec, splitRight_elemSplitVec, disjoint_left]
    intro x hxL hxR
    have hL' : x 0 ≤ (⌊xLP 0⌋ : ℝ) := hxL.2
    have hR' : (⌊xLP 0⌋ + 1 : ℝ) ≤ x 0 := hxR.2
    linarith
  · intro x hx
    exact (isSplitVector_elemSplitVec (J := discrepancyMilpIntVars) (j := 0) (by simp))
      |>.inter_mixedIntPoints_subset_splitLeft_union_splitRight P ⌊xLP 0⌋
        (mem_milpStdFeasibleSet_iff.mp hx)

end DiscrepancyBranchingNotation

end Papers.arxiv_2306_06050
end
