module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Lamothe, Alain Haït, Emmanuel
   Rachelson, Claudio Contardo, Bernard Gendron, "On the integration of Dantzig-Wolfe and
   Fenchel decompositions via directional normalizations", arXiv:2303.15573,
   https://arxiv.org/abs/2303.15573. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.CutSelection
public import PaperLib.Optimization.LinearProgramming.DantzigWolfe.ExtremeHull
public import PaperLib.Optimization.LinearProgramming.DantzigWolfe
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions for Dantzig–Wolfe and Fenchel Decompositions via Directional Normalizations

This module defines the mixed-integer linear programming decomposition framework, inner and outer
polyhedral approximations, Fenchel separation subproblems under classical normalizations, and the
soft-capacity unsplittable flow problem (UFP) used throughout the formalization of Lamothe, Haït,
Rachelson, Contardo, and Gendron (arXiv:2303.15573). All theorems in this file are proved under
standard Lean axioms.

## Source correspondence

- **Section 2 (Context)**: `MILPDecomp`, `MILPDecomp.lr1`, `MILPDecomp.lr2`,
  `MILPDecomp.integerSubPts`, `MILPDecomp.q2`, `MILPDecomp.feasibleSet`,
  `MILPDecomp.IsOracleOptimal`, `MILPDecomp.forall_dotProduct_le_q2_iff`,
  `MILPDecomp.isOracleOptimal_le_of_mem_q2`, and `exists_strict_q2_gap_fin2`.
- **Section 3.1 (Dantzig–Wolfe decomposition)**: `innerApprox`,
  `MILPDecomp.IsDWMasterFeasible`, `MILPDecomp.IsDWMasterOptimal`,
  `MILPDecomp.IsDWDualFeasible`, `MILPDecomp.dwDualObj`, `MILPDecomp.IsDWDualOptimal`, and
  `MILPDecomp.mem_lr1_inter_innerApprox_iff_exists_dw`.
- **Section 3.2 (Fenchel decomposition)**: `outerApprox`, `IsValidOuterApprox`,
  `MILPDecomp.IsFenchelMasterFeasible`, `MILPDecomp.IsFenchelMasterOptimal`, and
  `subset_outerApprox_of_isValidOuterApprox`.
- **Section 4 (Separation subproblem and normalizations)**: `IsSepCutFeasible`, `sepObj`,
  `smul_mem_isSepCutFeasible`, `IsNormCutFeasible`, `IsInterceptNormCutFeasible`,
  `IsDirNormCutFeasible`, `IsInterceptDualFeasible`, `IsDirDualFeasible`, and
  `exists_isDirDualFeasible_iff_mem_of_convex`.
- **Section 7 and Appendix B (Unsplittable flow problem)**: `SoftUFPInstance`,
  `SoftUFPInstance.IsUFPFeasible`, `ufpObj`, `ufpArcCapBinary`, `ufpArcCapPoly`,
  `IsUFPNatDualFeasible`, `IsUFPNatSepFeasibleRepaired`, `IsUFPNatSepFeasibleLiteral`,
  `ufpNatSepObj`, `IsUFPKnapsackFeasible`, `ufpKnapsackObj`, and `exists_softUFP_witness`.
-/

public section

namespace Papers.arxiv_2303_15573

open scoped Matrix

/-! ### 1. General MILP decomposition and polyhedra -/

section MILPDecompAPI

/-- A mixed-integer linear program partitioned into master linear constraints `A₁ *ᵥ x ≤ b₁`
and subproblem linear constraints `A₂ *ᵥ x ≤ b₂`, with maximization objective `obj` and integer
variable index set `intVars`. -/
@[ext]
structure MILPDecomp (m₁ m₂ n : Type*) where
  /-- Linear maximization objective vector `c : n → ℝ`. -/
  obj : n → ℝ
  /-- Master constraint matrix `A₁ : Matrix m₁ n ℝ`. -/
  A₁ : Matrix m₁ n ℝ
  /-- Master constraint right-hand side `b₁ : m₁ → ℝ`. -/
  b₁ : m₁ → ℝ
  /-- Subproblem constraint matrix `A₂ : Matrix m₂ n ℝ`. -/
  A₂ : Matrix m₂ n ℝ
  /-- Subproblem constraint right-hand side `b₂ : m₂ → ℝ`. -/
  b₂ : m₂ → ℝ
  /-- Coordinate indices required to take integer values. -/
  intVars : Set n

variable {m₁ m₂ n : Type*} [Fintype n]

/-- The linear relaxation polyhedron `{x | A₁ *ᵥ x ≤ b₁}` of the master constraints. -/
def MILPDecomp.lr1 (P : MILPDecomp m₁ m₂ n) : Set (n → ℝ) := P.A₁.halfspacePolyhedron P.b₁
lemma MILPDecomp.lr1_def (P : MILPDecomp m₁ m₂ n) :
    P.lr1 = P.A₁.halfspacePolyhedron P.b₁ := by rfl
@[simp, grind =] lemma MILPDecomp.mem_lr1_iff {P : MILPDecomp m₁ m₂ n} {x : n → ℝ} :
    x ∈ P.lr1 ↔ P.A₁ *ᵥ x ≤ P.b₁ := by rfl

/-- The linear relaxation polyhedron `{x | A₂ *ᵥ x ≤ b₂}` of the subproblem constraints. -/
def MILPDecomp.lr2 (P : MILPDecomp m₁ m₂ n) : Set (n → ℝ) := P.A₂.halfspacePolyhedron P.b₂
lemma MILPDecomp.lr2_def (P : MILPDecomp m₁ m₂ n) :
    P.lr2 = P.A₂.halfspacePolyhedron P.b₂ := by rfl
@[simp, grind =] lemma MILPDecomp.mem_lr2_iff {P : MILPDecomp m₁ m₂ n} {x : n → ℝ} :
    x ∈ P.lr2 ↔ P.A₂ *ᵥ x ≤ P.b₂ := by rfl

/-- The mixed-integer feasible set `{x ∈ LR₂ | ∀ i ∈ intVars, x i ∈ ℤ}` of the subproblem. -/
def MILPDecomp.integerSubPts (P : MILPDecomp m₁ m₂ n) : Set (n → ℝ) :=
  P.lr2 ∩ mixedIntPoints P.intVars
lemma MILPDecomp.integerSubPts_def (P : MILPDecomp m₁ m₂ n) :
    P.integerSubPts = P.lr2 ∩ mixedIntPoints P.intVars := by rfl
@[simp, grind =] lemma MILPDecomp.mem_integerSubPts_iff {P : MILPDecomp m₁ m₂ n} {x : n → ℝ} :
    x ∈ P.integerSubPts ↔ x ∈ P.lr2 ∧ x ∈ mixedIntPoints P.intVars := by rfl

/-- The mixed-integer convex hull `conv(LR₂ ∩ X)` of the subproblem feasible set. -/
def MILPDecomp.q2 (P : MILPDecomp m₁ m₂ n) : Set (n → ℝ) := mixedIntegerHull P.intVars P.lr2
lemma MILPDecomp.q2_def (P : MILPDecomp m₁ m₂ n) :
    P.q2 = mixedIntegerHull P.intVars P.lr2 := by rfl
lemma MILPDecomp.q2_eq_convexHull (P : MILPDecomp m₁ m₂ n) :
    P.q2 = convexHull ℝ P.integerSubPts := by rfl

/-- The mixed-integer feasible set `LR₁ ∩ (LR₂ ∩ X)` of the full MILP. -/
def MILPDecomp.feasibleSet (P : MILPDecomp m₁ m₂ n) : Set (n → ℝ) := P.lr1 ∩ P.integerSubPts
lemma MILPDecomp.feasibleSet_def (P : MILPDecomp m₁ m₂ n) :
    P.feasibleSet = P.lr1 ∩ P.integerSubPts := by rfl
@[simp, grind =] lemma MILPDecomp.mem_feasibleSet_iff {P : MILPDecomp m₁ m₂ n} {x : n → ℝ} :
    x ∈ P.feasibleSet ↔ x ∈ P.lr1 ∧ x ∈ P.integerSubPts := by rfl

/-- A point `x` is optimal for the linear optimization oracle in direction `π` when it lies in
`P.integerSubPts` and maximizes `π ⬝ᵥ y` over `P.integerSubPts`. -/
def MILPDecomp.IsOracleOptimal (P : MILPDecomp m₁ m₂ n) (π x : n → ℝ) : Prop :=
  x ∈ P.integerSubPts ∧ ∀ y ∈ P.integerSubPts, π ⬝ᵥ y ≤ π ⬝ᵥ x
lemma MILPDecomp.isOracleOptimal_def (P : MILPDecomp m₁ m₂ n) (π x : n → ℝ) :
    P.IsOracleOptimal π x =
      (x ∈ P.integerSubPts ∧ ∀ y ∈ P.integerSubPts, π ⬝ᵥ y ≤ π ⬝ᵥ x) := by rfl
@[simp, grind =] lemma MILPDecomp.isOracleOptimal_iff {P : MILPDecomp m₁ m₂ n} {π x : n → ℝ} :
    P.IsOracleOptimal π x ↔
      x ∈ P.integerSubPts ∧ ∀ y ∈ P.integerSubPts, π ⬝ᵥ y ≤ π ⬝ᵥ x := by rfl

/-- The master polyhedron `P.lr1` is convex. -/
theorem MILPDecomp.convex_lr1 (P : MILPDecomp m₁ m₂ n) : Convex ℝ P.lr1 :=
  P.A₁.convex_halfspacePolyhedron P.b₁

/-- The subproblem linear relaxation `P.lr2` is convex. -/
theorem MILPDecomp.convex_lr2 (P : MILPDecomp m₁ m₂ n) : Convex ℝ P.lr2 :=
  P.A₂.convex_halfspacePolyhedron P.b₂

/-- The subproblem mixed-integer hull `P.q2` is convex. -/
theorem MILPDecomp.convex_q2 (P : MILPDecomp m₁ m₂ n) : Convex ℝ P.q2 :=
  convex_mixedIntegerHull P.intVars P.lr2

/-- The master polyhedron `P.lr1` is closed in `n → ℝ`. -/
theorem MILPDecomp.isClosed_lr1 (P : MILPDecomp m₁ m₂ n) : IsClosed P.lr1 :=
  P.A₁.isClosed_halfspacePolyhedron P.b₁

/-- The subproblem linear relaxation `P.lr2` is closed in `n → ℝ`. -/
theorem MILPDecomp.isClosed_lr2 (P : MILPDecomp m₁ m₂ n) : IsClosed P.lr2 :=
  P.A₂.isClosed_halfspacePolyhedron P.b₂

/-- Every subproblem mixed-integer point lies in `P.q2`. -/
theorem MILPDecomp.integerSubPts_subset_q2 (P : MILPDecomp m₁ m₂ n) : P.integerSubPts ⊆ P.q2 :=
  inter_mixedIntPoints_subset_mixedIntegerHull P.intVars P.lr2

/-- The subproblem mixed-integer hull `P.q2` is contained in the linear relaxation `P.lr2`. -/
theorem MILPDecomp.q2_subset_lr2 (P : MILPDecomp m₁ m₂ n) : P.q2 ⊆ P.lr2 :=
  mixedIntegerHull_subset_of_convex P.convex_lr2

/-- Every MILP feasible solution lies in the convexified relaxation `P.lr1 ∩ P.q2`. -/
theorem MILPDecomp.feasibleSet_subset_lr1_inter_q2 (P : MILPDecomp m₁ m₂ n) :
    P.feasibleSet ⊆ P.lr1 ∩ P.q2 :=
  Set.inter_subset_inter_right P.lr1 P.integerSubPts_subset_q2

/-- The convexified relaxation `P.lr1 ∩ P.q2` is contained in `P.lr1 ∩ P.lr2`. -/
theorem MILPDecomp.lr1_inter_q2_subset_lr1_inter_lr2 (P : MILPDecomp m₁ m₂ n) :
    P.lr1 ∩ P.q2 ⊆ P.lr1 ∩ P.lr2 :=
  Set.inter_subset_inter_right P.lr1 P.q2_subset_lr2

/-- A linear inequality `π ⬝ᵥ x ≤ π₀` is valid on the convex hull `P.q2` if and only if it is
valid on the mixed-integer subproblem points `P.integerSubPts`. -/
theorem MILPDecomp.forall_dotProduct_le_q2_iff (P : MILPDecomp m₁ m₂ n) (π : n → ℝ) (π₀ : ℝ) :
    (∀ x ∈ P.q2, π ⬝ᵥ x ≤ π₀) ↔ ∀ x ∈ P.integerSubPts, π ⬝ᵥ x ≤ π₀ := by
  refine ⟨fun h x hx ↦ h x (P.integerSubPts_subset_q2 hx), fun h x hx ↦ ?_⟩
  let cut : Optimization.LinearCut n := ⟨π, π₀⟩
  have hvalid : cut.ValidFor P.integerSubPts := Optimization.LinearCut.validFor_iff.mpr h
  exact Optimization.LinearCut.validFor_iff.mp hvalid.convexHull x hx

/-- Any oracle-optimal solution `x` in direction `π` maximizes `π ⬝ᵥ y` over the full
mixed-integer hull `P.q2`. -/
theorem MILPDecomp.isOracleOptimal_le_of_mem_q2 {P : MILPDecomp m₁ m₂ n} {π x y : n → ℝ}
    (hx : P.IsOracleOptimal π x) (hy : y ∈ P.q2) : π ⬝ᵥ y ≤ π ⬝ᵥ x :=
  (P.forall_dotProduct_le_q2_iff π (π ⬝ᵥ x)).mpr hx.2 y hy

/-- Concrete two-dimensional `MILPDecomp` witness exhibiting a nonempty convex relaxation
`P.lr1 ∩ P.q2`, strict inclusion `P.q2 ⊂ P.lr2`, and a strictly tighter objective supremum over
`P.lr1 ∩ P.q2` than over the linear relaxation `P.lr1 ∩ P.lr2`. -/
theorem exists_strict_q2_gap_fin2 :
    ∃ P : MILPDecomp (Fin 1) (Fin 5) (Fin 2),
      P.feasibleSet.Nonempty ∧
      (P.lr1 ∩ P.q2).Nonempty ∧
      Convex ℝ (P.lr1 ∩ P.q2) ∧
      P.q2 ⊂ P.lr2 ∧
      sSup ((fun x ↦ P.obj ⬝ᵥ x) '' (P.lr1 ∩ P.q2)) <
        sSup ((fun x ↦ P.obj ⬝ᵥ x) '' (P.lr1 ∩ P.lr2)) := by
  let P : MILPDecomp (Fin 1) (Fin 5) (Fin 2) :=
    { obj := ![1, 1]
      A₁ := Matrix.of ![![-1, -1]]
      b₁ := ![-(1 / 2 : ℝ)]
      A₂ := Matrix.of ![![-1, 0], ![0, -1], ![1, 0], ![0, 1], ![1, 1]]
      b₂ := ![0, 0, 1, 1, (3 : ℝ) / 2]
      intVars := Set.univ }
  have hobj (x : Fin 2 → ℝ) : P.obj ⬝ᵥ x = x 0 + x 1 := by simp [P, dotProduct, Fin.sum_univ_two]
  have hlr1 (x : Fin 2 → ℝ) : x ∈ P.lr1 ↔ (1 : ℝ) / 2 ≤ x 0 + x 1 := by
    rw [MILPDecomp.mem_lr1_iff, Pi.le_def]
    simp only [Fin.forall_fin_one, P, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      neg_mul, one_mul]
    constructor <;> intro h <;> linarith
  have hlr2 (x : Fin 2 → ℝ) :
      x ∈ P.lr2 ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ x 0 + x 1 ≤ (3 : ℝ) / 2 := by
    rw [MILPDecomp.mem_lr2_iff, Pi.le_def]
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, P,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_succ, neg_mul, one_mul, zero_mul, add_zero, zero_add]
    exact ⟨fun ⟨h0, h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, h2, h3, h4⟩,
      fun ⟨h0, h1, h2, h3, h4⟩ ↦ ⟨by linarith, by linarith, h2, h3, h4⟩⟩
  have hIntBound : ∀ x ∈ P.integerSubPts, P.obj ⬝ᵥ x ≤ 1 := by
    intro x hx
    rw [MILPDecomp.mem_integerSubPts_iff, hlr2, mem_mixedIntPoints_iff] at hx
    obtain ⟨⟨hx0_lo, hx1_lo, hx0_hi, hx1_hi, hsum⟩, hint⟩ := hx
    obtain ⟨z0, hz0⟩ := hint 0 (Set.mem_univ 0)
    obtain ⟨z1, hz1⟩ := hint 1 (Set.mem_univ 1)
    have h0 : x 0 = 0 ∨ x 0 = 1 := by
      have hz0_lo : (0 : ℤ) ≤ z0 := by exact_mod_cast (hz0.symm ▸ hx0_lo : (0 : ℝ) ≤ (z0 : ℝ))
      have hz0_hi : z0 ≤ 1 := by exact_mod_cast (hz0.symm ▸ hx0_hi : (z0 : ℝ) ≤ (1 : ℝ))
      have : z0 = 0 ∨ z0 = 1 := by omega
      rcases this with rfl | rfl <;> [left; right] <;> simp [← hz0]
    have h1 : x 1 = 0 ∨ x 1 = 1 := by
      have hz1_lo : (0 : ℤ) ≤ z1 := by exact_mod_cast (hz1.symm ▸ hx1_lo : (0 : ℝ) ≤ (z1 : ℝ))
      have hz1_hi : z1 ≤ 1 := by exact_mod_cast (hz1.symm ▸ hx1_hi : (z1 : ℝ) ≤ (1 : ℝ))
      have : z1 = 0 ∨ z1 = 1 := by omega
      rcases this with rfl | rfl <;> [left; right] <;> simp [← hz1]
    rw [hobj]
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> linarith
  have hq2Bound : ∀ x ∈ P.q2, P.obj ⬝ᵥ x ≤ 1 :=
    (P.forall_dotProduct_le_q2_iff P.obj 1).mpr hIntBound
  let xQ : Fin 2 → ℝ := ![1, 0]
  have hxQ_feas : xQ ∈ P.feasibleSet := by
    rw [MILPDecomp.mem_feasibleSet_iff, MILPDecomp.mem_integerSubPts_iff, hlr1, hlr2,
      mem_mixedIntPoints_iff]
    refine ⟨by simp [xQ]; norm_num, by simp [xQ]; norm_num, fun i _ ↦ ?_⟩
    fin_cases i
    · exact ⟨1, by simp [xQ]⟩
    · exact ⟨0, by simp [xQ]⟩
  have hxQ_q2 : xQ ∈ P.lr1 ∩ P.q2 := P.feasibleSet_subset_lr1_inter_q2 hxQ_feas
  let xLR : Fin 2 → ℝ := ![(3 : ℝ) / 4, (3 : ℝ) / 4]
  have hxLR_lr1 : xLR ∈ P.lr1 := by rw [hlr1]; simp [xLR]; norm_num
  have hxLR_lr2 : xLR ∈ P.lr2 := by rw [hlr2]; simp [xLR]; norm_num
  have hxLR_obj : P.obj ⬝ᵥ xLR = (3 : ℝ) / 2 := by rw [hobj]; simp [xLR]; norm_num
  have hxLR_not_q2 : xLR ∉ P.q2 := fun h ↦ by linarith [hq2Bound xLR h]
  have hSupQ2 : sSup ((fun x ↦ P.obj ⬝ᵥ x) '' (P.lr1 ∩ P.q2)) = 1 :=
    IsGreatest.csSup_eq ⟨⟨xQ, hxQ_q2, by dsimp only; rw [hobj]; simp [xQ]⟩,
      fun _ ⟨x, ⟨_, hxq2⟩, hx⟩ ↦ hx ▸ hq2Bound x hxq2⟩
  have hSupLR2 : sSup ((fun x ↦ P.obj ⬝ᵥ x) '' (P.lr1 ∩ P.lr2)) = (3 : ℝ) / 2 := by
    refine IsGreatest.csSup_eq ⟨⟨xLR, ⟨hxLR_lr1, hxLR_lr2⟩, hxLR_obj⟩, ?_⟩
    rintro _ ⟨x, ⟨_, hxlr2⟩, rfl⟩
    dsimp only; rw [hobj]; exact ((hlr2 x).mp hxlr2).2.2.2.2
  refine ⟨P, ⟨xQ, hxQ_feas⟩, ⟨xQ, hxQ_q2⟩, P.convex_lr1.inter P.convex_q2,
    Set.ssubset_iff_subset_ne.mpr ⟨P.q2_subset_lr2, fun heq ↦ hxLR_not_q2 (heq ▸ hxLR_lr2)⟩, ?_⟩
  rw [hSupQ2, hSupLR2]; norm_num

end MILPDecompAPI

/-! ### 2. Dantzig–Wolfe decomposition -/

section DantzigWolfeAPI

/-- The inner approximation `conv({pts i | i : I})` generated by a family of subproblem points. -/
def innerApprox {n I : Type*} (pts : I → (n → ℝ)) : Set (n → ℝ) := convexHull ℝ (Set.range pts)
lemma innerApprox_def {n I : Type*} (pts : I → (n → ℝ)) :
    innerApprox pts = convexHull ℝ (Set.range pts) := by rfl

/-- Every inner approximation is convex. -/
theorem convex_innerApprox {n I : Type*} (pts : I → (n → ℝ)) : Convex ℝ (innerApprox pts) :=
  convex_convexHull ℝ (Set.range pts)

/-- Every generator point `pts i` lies in `innerApprox pts`. -/
lemma apply_mem_innerApprox {n I : Type*} (pts : I → (n → ℝ)) (i : I) :
    pts i ∈ innerApprox pts :=
  subset_convexHull ℝ (Set.range pts) ⟨i, rfl⟩

/-- If every generator `pts i` belongs to a convex set `S`, then `innerApprox pts ⊆ S`. -/
theorem innerApprox_subset_of_convex {n I : Type*} {pts : I → (n → ℝ)} {S : Set (n → ℝ)}
    (hS : Convex ℝ S) (hpts : ∀ i, pts i ∈ S) : innerApprox pts ⊆ S :=
  convexHull_min (Set.range_subset_iff.mpr hpts) hS

/-- For a finite generator index type `[Fintype I]`, membership in `innerApprox pts` is equivalent
to admitting nonnegative convex-combination weights `lam : I → ℝ`. -/
theorem mem_innerApprox_iff_exists_weights {n I : Type*} [Fintype I]
    {pts : I → (n → ℝ)} {x : n → ℝ} :
    x ∈ innerApprox pts ↔
      ∃ lam : I → ℝ, x = ∑ i, lam i • pts i ∧ ∑ i, lam i = 1 ∧ ∀ i, 0 ≤ lam i := by
  classical
  constructor
  · intro hx
    let S : Finset (n → ℝ) := Finset.univ.image pts
    have hrange : Set.range pts = (S : Set (n → ℝ)) := by ext y; simp [S]
    rw [innerApprox_def, hrange, PaperLib.LinearProgramming.mem_convexHull_finset_iff] at hx
    obtain ⟨p, hp0, hp1, hpx⟩ := hx
    have hrep : ∀ y : S, ∃ i : I, pts i = y.1 := fun y ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp y.2; exact ⟨i, hi⟩
    choose rep hrep using hrep
    let lam : I → ℝ := fun i ↦ ∑ y : S, if rep y = i then p y else 0
    refine ⟨lam, ?_, ?_, fun i ↦ Finset.sum_nonneg fun y _ ↦ by split_ifs <;> [exact hp0 y; rfl]⟩
    · calc
        x = ∑ y : S, p y • (y : n → ℝ) := hpx.symm
        _ = ∑ y : S, p y • pts (rep y) := Finset.sum_congr rfl fun y _ ↦ by rw [hrep y]
        _ = ∑ y : S, ∑ i : I, (if rep y = i then p y else 0) • pts i :=
          Finset.sum_congr rfl fun y _ ↦ by simp
        _ = ∑ i : I, ∑ y : S, (if rep y = i then p y else 0) • pts i := Finset.sum_comm
        _ = ∑ i : I, lam i • pts i := Finset.sum_congr rfl fun i _ ↦ by
          simp [lam, Finset.sum_smul]
    · calc
        ∑ i : I, lam i = ∑ y : S, ∑ i : I, (if rep y = i then p y else 0) := Finset.sum_comm
        _ = ∑ y : S, p y := Finset.sum_congr rfl fun y _ ↦ by simp
        _ = 1 := hp1
  · rintro ⟨lam, hx, hsum, hnonneg⟩
    exact mem_convexHull_of_exists_fintype lam pts hnonneg hsum
      (fun i ↦ Set.mem_range_self i) hx.symm

/-- Dual objective value `u ⬝ᵥ P.b₁ + π₀` of the Dantzig–Wolfe master dual problem. -/
def MILPDecomp.dwDualObj {m₁ m₂ n : Type*} [Fintype m₁] (P : MILPDecomp m₁ m₂ n)
    (u : m₁ → ℝ) (π₀ : ℝ) : ℝ := u ⬝ᵥ P.b₁ + π₀
lemma MILPDecomp.dwDualObj_def {m₁ m₂ n : Type*} [Fintype m₁] (P : MILPDecomp m₁ m₂ n)
    (u : m₁ → ℝ) (π₀ : ℝ) : P.dwDualObj u π₀ = u ⬝ᵥ P.b₁ + π₀ := by rfl
@[simp, grind =] lemma MILPDecomp.dwDualObj_apply {m₁ m₂ n : Type*} [Fintype m₁]
    (P : MILPDecomp m₁ m₂ n) (u : m₁ → ℝ) (π₀ : ℝ) :
    P.dwDualObj u π₀ = u ⬝ᵥ P.b₁ + π₀ := by rfl

variable {m₁ m₂ n : Type*} [Fintype n]

/-- Feasibility of `(x, lam)` for the Dantzig–Wolfe master linear program over generator points
`pts : I → (n → ℝ)`. -/
def MILPDecomp.IsDWMasterFeasible (P : MILPDecomp m₁ m₂ n) {I : Type*} [Fintype I]
    (pts : I → (n → ℝ)) (x : n → ℝ) (lam : I → ℝ) : Prop :=
  P.A₁ *ᵥ x ≤ P.b₁ ∧ x = ∑ i, lam i • pts i ∧ ∑ i, lam i = 1 ∧ ∀ i, 0 ≤ lam i
lemma MILPDecomp.isDWMasterFeasible_def (P : MILPDecomp m₁ m₂ n) {I : Type*} [Fintype I]
    (pts : I → (n → ℝ)) (x : n → ℝ) (lam : I → ℝ) :
    P.IsDWMasterFeasible pts x lam =
      (P.A₁ *ᵥ x ≤ P.b₁ ∧ x = ∑ i, lam i • pts i ∧ ∑ i, lam i = 1 ∧ ∀ i, 0 ≤ lam i) := by rfl
@[simp, grind =] lemma MILPDecomp.isDWMasterFeasible_iff {P : MILPDecomp m₁ m₂ n}
    {I : Type*} [Fintype I] {pts : I → (n → ℝ)} {x : n → ℝ} {lam : I → ℝ} :
    P.IsDWMasterFeasible pts x lam ↔
      P.A₁ *ᵥ x ≤ P.b₁ ∧ x = ∑ i, lam i • pts i ∧ ∑ i, lam i = 1 ∧ ∀ i, 0 ≤ lam i := by rfl

/-- Optimality of `(x, lam)` for the Dantzig–Wolfe master LP maximizing `P.obj ⬝ᵥ x`. -/
def MILPDecomp.IsDWMasterOptimal (P : MILPDecomp m₁ m₂ n) {I : Type*} [Fintype I]
    (pts : I → (n → ℝ)) (x : n → ℝ) (lam : I → ℝ) : Prop :=
  P.IsDWMasterFeasible pts x lam ∧
    ∀ x' lam', P.IsDWMasterFeasible pts x' lam' → P.obj ⬝ᵥ x' ≤ P.obj ⬝ᵥ x
lemma MILPDecomp.isDWMasterOptimal_def (P : MILPDecomp m₁ m₂ n) {I : Type*} [Fintype I]
    (pts : I → (n → ℝ)) (x : n → ℝ) (lam : I → ℝ) :
    P.IsDWMasterOptimal pts x lam =
      (P.IsDWMasterFeasible pts x lam ∧
        ∀ x' lam', P.IsDWMasterFeasible pts x' lam' → P.obj ⬝ᵥ x' ≤ P.obj ⬝ᵥ x) := by rfl
@[simp, grind =] lemma MILPDecomp.isDWMasterOptimal_iff {P : MILPDecomp m₁ m₂ n}
    {I : Type*} [Fintype I] {pts : I → (n → ℝ)} {x : n → ℝ} {lam : I → ℝ} :
    P.IsDWMasterOptimal pts x lam ↔
      P.IsDWMasterFeasible pts x lam ∧
        ∀ x' lam', P.IsDWMasterFeasible pts x' lam' → P.obj ⬝ᵥ x' ≤ P.obj ⬝ᵥ x := by rfl

/-- Dual feasibility of `(u, π, π₀)` for the Dantzig–Wolfe master linear program: `u ≥ 0`,
`A₁ᵀ *ᵥ u + π = c`, and `π ⬝ᵥ pts i ≤ π₀` for all generators `i`. -/
def MILPDecomp.IsDWDualFeasible (P : MILPDecomp m₁ m₂ n) {I : Type*} [Fintype m₁]
    (pts : I → (n → ℝ)) (u : m₁ → ℝ) (π : n → ℝ) (π₀ : ℝ) : Prop :=
  (∀ k, 0 ≤ u k) ∧ P.A₁ᵀ *ᵥ u + π = P.obj ∧ ∀ i, π ⬝ᵥ pts i ≤ π₀
lemma MILPDecomp.isDWDualFeasible_def (P : MILPDecomp m₁ m₂ n) {I : Type*} [Fintype m₁]
    (pts : I → (n → ℝ)) (u : m₁ → ℝ) (π : n → ℝ) (π₀ : ℝ) :
    P.IsDWDualFeasible pts u π π₀ =
      ((∀ k, 0 ≤ u k) ∧ P.A₁ᵀ *ᵥ u + π = P.obj ∧ ∀ i, π ⬝ᵥ pts i ≤ π₀) := by rfl
@[simp, grind =] lemma MILPDecomp.isDWDualFeasible_iff {P : MILPDecomp m₁ m₂ n}
    {I : Type*} [Fintype m₁] {pts : I → (n → ℝ)} {u : m₁ → ℝ} {π : n → ℝ} {π₀ : ℝ} :
    P.IsDWDualFeasible pts u π π₀ ↔
      (∀ k, 0 ≤ u k) ∧ P.A₁ᵀ *ᵥ u + π = P.obj ∧ ∀ i, π ⬝ᵥ pts i ≤ π₀ := by rfl

/-- Dual optimality of `(u, π, π₀)` minimizing `u ⬝ᵥ P.b₁ + π₀` over all Dantzig–Wolfe dual
feasible solutions. -/
def MILPDecomp.IsDWDualOptimal (P : MILPDecomp m₁ m₂ n) {I : Type*} [Fintype m₁]
    (pts : I → (n → ℝ)) (u : m₁ → ℝ) (π : n → ℝ) (π₀ : ℝ) : Prop :=
  P.IsDWDualFeasible pts u π π₀ ∧
    ∀ u' π' π₀', P.IsDWDualFeasible pts u' π' π₀' → u ⬝ᵥ P.b₁ + π₀ ≤ u' ⬝ᵥ P.b₁ + π₀'
lemma MILPDecomp.isDWDualOptimal_def (P : MILPDecomp m₁ m₂ n) {I : Type*} [Fintype m₁]
    (pts : I → (n → ℝ)) (u : m₁ → ℝ) (π : n → ℝ) (π₀ : ℝ) :
    P.IsDWDualOptimal pts u π π₀ =
      (P.IsDWDualFeasible pts u π π₀ ∧
        ∀ u' π' π₀', P.IsDWDualFeasible pts u' π' π₀' →
          u ⬝ᵥ P.b₁ + π₀ ≤ u' ⬝ᵥ P.b₁ + π₀') := by rfl
@[simp, grind =] lemma MILPDecomp.isDWDualOptimal_iff {P : MILPDecomp m₁ m₂ n}
    {I : Type*} [Fintype m₁] {pts : I → (n → ℝ)} {u : m₁ → ℝ} {π : n → ℝ} {π₀ : ℝ} :
    P.IsDWDualOptimal pts u π π₀ ↔
      P.IsDWDualFeasible pts u π π₀ ∧
        ∀ u' π' π₀', P.IsDWDualFeasible pts u' π' π₀' →
          u ⬝ᵥ P.b₁ + π₀ ≤ u' ⬝ᵥ P.b₁ + π₀' := by rfl

/-- A vector `x` lies in `P.lr1 ∩ innerApprox pts` if and only if there exist convex-combination
weights `lam` making `(x, lam)` feasible for the Dantzig–Wolfe master problem. -/
theorem MILPDecomp.mem_lr1_inter_innerApprox_iff_exists_dw (P : MILPDecomp m₁ m₂ n)
    {I : Type*} [Fintype I] (pts : I → (n → ℝ)) (x : n → ℝ) :
    x ∈ P.lr1 ∩ innerApprox pts ↔ ∃ lam, P.IsDWMasterFeasible pts x lam := by
  rw [Set.mem_inter_iff, MILPDecomp.mem_lr1_iff, mem_innerApprox_iff_exists_weights]
  exact ⟨fun ⟨h1, lam, h2, h3, h4⟩ ↦ ⟨lam, h1, h2, h3, h4⟩,
    fun ⟨lam, h1, h2, h3, h4⟩ ↦ ⟨h1, lam, h2, h3, h4⟩⟩

end DantzigWolfeAPI

/-! ### 3. Fenchel decomposition -/

section FenchelAPI

variable {m₁ m₂ n : Type*} [Fintype n]

/-- The outer approximation `⋂ c ∈ C, c.halfspace` cut out by a family `C` of linear cuts. -/
def outerApprox (C : Set (Optimization.LinearCut n)) : Set (n → ℝ) := ⋂ c ∈ C, c.halfspace
lemma outerApprox_def (C : Set (Optimization.LinearCut n)) :
    outerApprox C = ⋂ c ∈ C, c.halfspace := by rfl
@[simp, grind =] lemma mem_outerApprox_iff {C : Set (Optimization.LinearCut n)} {x : n → ℝ} :
    x ∈ outerApprox C ↔ ∀ c ∈ C, c.coeff ⬝ᵥ x ≤ c.rhs := by simp [outerApprox_def]

/-- Every outer approximation `outerApprox C` is convex. -/
theorem convex_outerApprox (C : Set (Optimization.LinearCut n)) : Convex ℝ (outerApprox C) :=
  convex_iInter fun c ↦ convex_iInter fun _ ↦ c.convex_halfspace

/-- Every outer approximation `outerApprox C` is closed in `n → ℝ`. -/
theorem isClosed_outerApprox (C : Set (Optimization.LinearCut n)) : IsClosed (outerApprox C) :=
  isClosed_biInter fun c _ ↦ c.isClosed_halfspace

/-- Adding cuts to `C` shrinks the outer approximation `outerApprox C`. -/
lemma outerApprox_anti {C₁ C₂ : Set (Optimization.LinearCut n)} (h : C₁ ⊆ C₂) :
    outerApprox C₂ ⊆ outerApprox C₁ :=
  fun _ hx ↦ mem_outerApprox_iff.mpr fun c hc ↦ mem_outerApprox_iff.mp hx c (h hc)

/-- A family of linear cuts `C` forms a valid outer approximation of `Q₂` if every cut in `C` is
valid for `Q₂`. -/
def IsValidOuterApprox (Q₂ : Set (n → ℝ)) (C : Set (Optimization.LinearCut n)) : Prop :=
  ∀ c ∈ C, c.ValidFor Q₂
lemma isValidOuterApprox_def (Q₂ : Set (n → ℝ)) (C : Set (Optimization.LinearCut n)) :
    IsValidOuterApprox Q₂ C = (∀ c ∈ C, c.ValidFor Q₂) := by rfl
@[simp, grind =] lemma isValidOuterApprox_iff {Q₂ : Set (n → ℝ)}
    {C : Set (Optimization.LinearCut n)} :
    IsValidOuterApprox Q₂ C ↔ ∀ c ∈ C, ∀ x ∈ Q₂, c.coeff ⬝ᵥ x ≤ c.rhs := by
  simp [isValidOuterApprox_def]

/-- If every cut in `C` is valid for `Q₂`, then `Q₂ ⊆ outerApprox C`. -/
theorem subset_outerApprox_of_isValidOuterApprox {Q₂ : Set (n → ℝ)}
    {C : Set (Optimization.LinearCut n)} (hC : IsValidOuterApprox Q₂ C) : Q₂ ⊆ outerApprox C :=
  fun x hx ↦ mem_outerApprox_iff.mpr fun c hc ↦ isValidOuterApprox_iff.mp hC c hc x hx

/-- Feasibility of `x` for the Fenchel master linear program over `P.lr1 ∩ outerApprox C`. -/
def MILPDecomp.IsFenchelMasterFeasible (P : MILPDecomp m₁ m₂ n)
    (C : Set (Optimization.LinearCut n)) (x : n → ℝ) : Prop :=
  x ∈ P.lr1 ∩ outerApprox C
lemma MILPDecomp.isFenchelMasterFeasible_def (P : MILPDecomp m₁ m₂ n)
    (C : Set (Optimization.LinearCut n)) (x : n → ℝ) :
    P.IsFenchelMasterFeasible C x = (x ∈ P.lr1 ∩ outerApprox C) := by rfl
@[simp, grind =] lemma MILPDecomp.isFenchelMasterFeasible_iff {P : MILPDecomp m₁ m₂ n}
    {C : Set (Optimization.LinearCut n)} {x : n → ℝ} :
    P.IsFenchelMasterFeasible C x ↔ P.A₁ *ᵥ x ≤ P.b₁ ∧ ∀ c ∈ C, c.coeff ⬝ᵥ x ≤ c.rhs := by
  simp [MILPDecomp.isFenchelMasterFeasible_def]

/-- Optimality of `x` for the Fenchel master linear program maximizing `P.obj ⬝ᵥ y` over
`P.lr1 ∩ outerApprox C`. -/
def MILPDecomp.IsFenchelMasterOptimal (P : MILPDecomp m₁ m₂ n)
    (C : Set (Optimization.LinearCut n)) (x : n → ℝ) : Prop :=
  P.IsFenchelMasterFeasible C x ∧
    ∀ y, P.IsFenchelMasterFeasible C y → P.obj ⬝ᵥ y ≤ P.obj ⬝ᵥ x
lemma MILPDecomp.isFenchelMasterOptimal_def (P : MILPDecomp m₁ m₂ n)
    (C : Set (Optimization.LinearCut n)) (x : n → ℝ) :
    P.IsFenchelMasterOptimal C x =
      (P.IsFenchelMasterFeasible C x ∧
        ∀ y, P.IsFenchelMasterFeasible C y → P.obj ⬝ᵥ y ≤ P.obj ⬝ᵥ x) := by rfl
@[simp, grind =] lemma MILPDecomp.isFenchelMasterOptimal_iff {P : MILPDecomp m₁ m₂ n}
    {C : Set (Optimization.LinearCut n)} {x : n → ℝ} :
    P.IsFenchelMasterOptimal C x ↔
      P.IsFenchelMasterFeasible C x ∧
        ∀ y, P.IsFenchelMasterFeasible C y → P.obj ⬝ᵥ y ≤ P.obj ⬝ᵥ x := by rfl

end FenchelAPI

/-! ### 4. Separation subproblem and normalizations -/

section SeparationAPI

variable {n : Type*} [Fintype n]

/-- Feasibility of a linear cut in the unnormalized Fenchel separation subproblem for `Q₂`. -/
def IsSepCutFeasible (Q₂ : Set (n → ℝ)) (cut : Optimization.LinearCut n) : Prop :=
  cut.ValidFor Q₂
lemma isSepCutFeasible_def (Q₂ : Set (n → ℝ)) (cut : Optimization.LinearCut n) :
    IsSepCutFeasible Q₂ cut = cut.ValidFor Q₂ := by rfl
@[simp, grind =] lemma isSepCutFeasible_iff {Q₂ : Set (n → ℝ)} {cut : Optimization.LinearCut n} :
    IsSepCutFeasible Q₂ cut ↔ ∀ x ∈ Q₂, cut.coeff ⬝ᵥ x ≤ cut.rhs := by simp [isSepCutFeasible_def]

/-- Objective `cut.coeff ⬝ᵥ xCheck - cut.rhs` of the separation subproblem at `xCheck`. -/
def sepObj (xCheck : n → ℝ) (cut : Optimization.LinearCut n) : ℝ := cut.violation xCheck
lemma sepObj_def (xCheck : n → ℝ) (cut : Optimization.LinearCut n) :
    sepObj xCheck cut = cut.violation xCheck := by rfl
@[simp, grind =] lemma sepObj_apply (xCheck : n → ℝ) (cut : Optimization.LinearCut n) :
    sepObj xCheck cut = cut.coeff ⬝ᵥ xCheck - cut.rhs := by
  rw [sepObj_def, Optimization.LinearCut.violation_def]

/-- Positive homogeneity of `sepObj` under simultaneous scaling of `(cut.coeff, cut.rhs)`. -/
lemma sepObj_smul (xCheck : n → ℝ) (cut : Optimization.LinearCut n) (α : ℝ) :
    sepObj xCheck ⟨α • cut.coeff, α * cut.rhs⟩ = α * sepObj xCheck cut := by
  rw [sepObj_apply, sepObj_apply, smul_dotProduct, smul_eq_mul, mul_sub]

/-- Cone scaling property of the separation feasible region: nonnegative scalar multiples of a
valid cut remain valid. -/
theorem smul_mem_isSepCutFeasible {Q₂ : Set (n → ℝ)} {cut : Optimization.LinearCut n} {α : ℝ}
    (hα : 0 ≤ α) (hcut : IsSepCutFeasible Q₂ cut) :
    IsSepCutFeasible Q₂ ⟨α • cut.coeff, α * cut.rhs⟩ := by
  rw [isSepCutFeasible_iff] at hcut ⊢
  intro x hx
  rw [smul_dotProduct, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hcut x hx) hα

/-- Closure of the separation cone under addition of valid cuts. -/
theorem add_mem_isSepCutFeasible {Q₂ : Set (n → ℝ)} {c₁ c₂ : Optimization.LinearCut n}
    (h₁ : IsSepCutFeasible Q₂ c₁) (h₂ : IsSepCutFeasible Q₂ c₂) :
    IsSepCutFeasible Q₂ ⟨c₁.coeff + c₂.coeff, c₁.rhs + c₂.rhs⟩ := by
  rw [isSepCutFeasible_iff] at h₁ h₂ ⊢
  intro x hx
  rw [add_dotProduct]
  exact add_le_add (h₁ x hx) (h₂ x hx)

/-- Feasibility in the seminorm-normalized separation subproblem: `cut` is valid for `Q₂` and
satisfies `p cut.coeff ≤ 1`. -/
def IsNormCutFeasible (Q₂ : Set (n → ℝ)) (p : Seminorm ℝ (n → ℝ))
    (cut : Optimization.LinearCut n) : Prop :=
  cut.ValidFor Q₂ ∧ p cut.coeff ≤ 1
lemma isNormCutFeasible_def (Q₂ : Set (n → ℝ)) (p : Seminorm ℝ (n → ℝ))
    (cut : Optimization.LinearCut n) :
    IsNormCutFeasible Q₂ p cut = (cut.ValidFor Q₂ ∧ p cut.coeff ≤ 1) := by rfl
@[simp, grind =] lemma isNormCutFeasible_iff {Q₂ : Set (n → ℝ)} {p : Seminorm ℝ (n → ℝ)}
    {cut : Optimization.LinearCut n} :
    IsNormCutFeasible Q₂ p cut ↔ (∀ x ∈ Q₂, cut.coeff ⬝ᵥ x ≤ cut.rhs) ∧ p cut.coeff ≤ 1 := by
  simp [isNormCutFeasible_def]

/-- Feasibility in the intercept-normalized separation subproblem: `cut` is valid for `Q₂` and
satisfies `|cut.rhs| ≤ 1`. -/
def IsInterceptNormCutFeasible (Q₂ : Set (n → ℝ)) (cut : Optimization.LinearCut n) : Prop :=
  cut.ValidFor Q₂ ∧ |cut.rhs| ≤ 1
lemma isInterceptNormCutFeasible_def (Q₂ : Set (n → ℝ)) (cut : Optimization.LinearCut n) :
    IsInterceptNormCutFeasible Q₂ cut = (cut.ValidFor Q₂ ∧ |cut.rhs| ≤ 1) := by rfl
@[simp, grind =] lemma isInterceptNormCutFeasible_iff {Q₂ : Set (n → ℝ)}
    {cut : Optimization.LinearCut n} :
    IsInterceptNormCutFeasible Q₂ cut ↔
      (∀ x ∈ Q₂, cut.coeff ⬝ᵥ x ≤ cut.rhs) ∧ |cut.rhs| ≤ 1 := by
  simp [isInterceptNormCutFeasible_def]

/-- Feasibility in the directionally normalized separation subproblem toward `xHat` from `xCheck`:
`cut` is valid for `Q₂` and satisfies `|(xHat - xCheck) ⬝ᵥ cut.coeff| ≤ 1`. -/
def IsDirNormCutFeasible (Q₂ : Set (n → ℝ)) (xHat xCheck : n → ℝ)
    (cut : Optimization.LinearCut n) : Prop :=
  cut.ValidFor Q₂ ∧ |(xHat - xCheck) ⬝ᵥ cut.coeff| ≤ 1
lemma isDirNormCutFeasible_def (Q₂ : Set (n → ℝ)) (xHat xCheck : n → ℝ)
    (cut : Optimization.LinearCut n) :
    IsDirNormCutFeasible Q₂ xHat xCheck cut =
      (cut.ValidFor Q₂ ∧ |(xHat - xCheck) ⬝ᵥ cut.coeff| ≤ 1) := by rfl
@[simp, grind =] lemma isDirNormCutFeasible_iff {Q₂ : Set (n → ℝ)} {xHat xCheck : n → ℝ}
    {cut : Optimization.LinearCut n} :
    IsDirNormCutFeasible Q₂ xHat xCheck cut ↔
      (∀ x ∈ Q₂, cut.coeff ⬝ᵥ x ≤ cut.rhs) ∧ |(xHat - xCheck) ⬝ᵥ cut.coeff| ≤ 1 := by
  simp [isDirNormCutFeasible_def]

end SeparationAPI

section SeparationDualAPI

variable {n : Type*}

/-- Dual feasibility for the intercept-normalized separation subproblem: nonnegative weights
`lam` on points `pts` in `Q₂` representing `xCheck` with total weight `1 + z`. -/
def IsInterceptDualFeasible (Q₂ : Set (n → ℝ)) (xCheck : n → ℝ)
    {I : Type*} [Fintype I] (pts : I → (n → ℝ)) (lam : I → ℝ) (z : ℝ) : Prop :=
  (∀ i, pts i ∈ Q₂) ∧ (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i • pts i = xCheck) ∧ (∑ i, lam i = 1 + z)
lemma isInterceptDualFeasible_def (Q₂ : Set (n → ℝ)) (xCheck : n → ℝ)
    {I : Type*} [Fintype I] (pts : I → (n → ℝ)) (lam : I → ℝ) (z : ℝ) :
    IsInterceptDualFeasible Q₂ xCheck pts lam z =
      ((∀ i, pts i ∈ Q₂) ∧ (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i • pts i = xCheck) ∧
        (∑ i, lam i = 1 + z)) := by rfl
@[simp, grind =] lemma isInterceptDualFeasible_iff {Q₂ : Set (n → ℝ)} {xCheck : n → ℝ}
    {I : Type*} [Fintype I] {pts : I → (n → ℝ)} {lam : I → ℝ} {z : ℝ} :
    IsInterceptDualFeasible Q₂ xCheck pts lam z ↔
      (∀ i, pts i ∈ Q₂) ∧ (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i • pts i = xCheck) ∧
        (∑ i, lam i = 1 + z) := by rfl

/-- Dual feasibility for the directionally normalized separation subproblem: a convex combination
of points `pts` in `Q₂` equaling the affine line point `z • xHat + (1 - z) • xCheck`. -/
def IsDirDualFeasible (Q₂ : Set (n → ℝ)) (xHat xCheck : n → ℝ)
    {I : Type*} [Fintype I] (pts : I → (n → ℝ)) (lam : I → ℝ) (z : ℝ) : Prop :=
  (∀ i, pts i ∈ Q₂) ∧ (∀ i, 0 ≤ lam i) ∧
    (∑ i, lam i • pts i = z • xHat + (1 - z) • xCheck) ∧ (∑ i, lam i = 1)
lemma isDirDualFeasible_def (Q₂ : Set (n → ℝ)) (xHat xCheck : n → ℝ)
    {I : Type*} [Fintype I] (pts : I → (n → ℝ)) (lam : I → ℝ) (z : ℝ) :
    IsDirDualFeasible Q₂ xHat xCheck pts lam z =
      ((∀ i, pts i ∈ Q₂) ∧ (∀ i, 0 ≤ lam i) ∧
        (∑ i, lam i • pts i = z • xHat + (1 - z) • xCheck) ∧ (∑ i, lam i = 1)) := by rfl
@[simp, grind =] lemma isDirDualFeasible_iff {Q₂ : Set (n → ℝ)} {xHat xCheck : n → ℝ}
    {I : Type*} [Fintype I] {pts : I → (n → ℝ)} {lam : I → ℝ} {z : ℝ} :
    IsDirDualFeasible Q₂ xHat xCheck pts lam z ↔
      (∀ i, pts i ∈ Q₂) ∧ (∀ i, 0 ≤ lam i) ∧
        (∑ i, lam i • pts i = z • xHat + (1 - z) • xCheck) ∧ (∑ i, lam i = 1) := by rfl

/-- Whenever `Q₂` is convex, any directionally normalized dual feasible solution places
`z • xHat + (1 - z) • xCheck` inside `Q₂`. -/
theorem dirDual_point_mem_of_convex {Q₂ : Set (n → ℝ)} (hQ₂ : Convex ℝ Q₂)
    {xHat xCheck : n → ℝ} {I : Type*} [Fintype I] {pts : I → (n → ℝ)} {lam : I → ℝ} {z : ℝ}
    (h : IsDirDualFeasible Q₂ xHat xCheck pts lam z) : z • xHat + (1 - z) • xCheck ∈ Q₂ := by
  obtain ⟨hpts, hnonneg, heq, hsum⟩ := isDirDualFeasible_iff.mp h
  rw [← heq]
  exact hQ₂.sum_mem (fun i _ ↦ hnonneg i) hsum (fun i _ ↦ hpts i)

/-- For a convex set `Q₂`, there exists a finite directionally normalized dual feasible solution
at parameter `z` if and only if the line point `z • xHat + (1 - z) • xCheck` belongs to `Q₂`. -/
theorem exists_isDirDualFeasible_iff_mem_of_convex {Q₂ : Set (n → ℝ)} (hQ₂ : Convex ℝ Q₂)
    {xHat xCheck : n → ℝ} {z : ℝ} :
    (∃ (k : ℕ) (pts : Fin k → (n → ℝ)) (lam : Fin k → ℝ),
      IsDirDualFeasible Q₂ xHat xCheck pts lam z) ↔ z • xHat + (1 - z) • xCheck ∈ Q₂ := by
  constructor
  · rintro ⟨_, _, _, h⟩; exact dirDual_point_mem_of_convex hQ₂ h
  · intro hmem; refine ⟨1, fun _ ↦ z • xHat + (1 - z) • xCheck, fun _ ↦ 1, ?_⟩; simp [hmem]

/-- For a finitely generated convex hull `innerApprox pts`, there exist weights `lam` making
`(pts, lam, z)` directionally dual feasible if and only if `z • xHat + (1 - z) • xCheck` lies in
`innerApprox pts`. -/
theorem exists_isDirDualFeasible_pts_iff_mem_innerApprox {I : Type*} [Fintype I]
    {pts : I → (n → ℝ)} {xHat xCheck : n → ℝ} {z : ℝ} :
    (∃ lam : I → ℝ, IsDirDualFeasible (innerApprox pts) xHat xCheck pts lam z) ↔
      z • xHat + (1 - z) • xCheck ∈ innerApprox pts := by
  rw [mem_innerApprox_iff_exists_weights]
  exact ⟨fun ⟨lam, h⟩ ↦ let ⟨_, hn, he, hs⟩ := isDirDualFeasible_iff.mp h; ⟨lam, he.symm, hs, hn⟩,
    fun ⟨lam, he, hs, hn⟩ ↦ ⟨lam, fun i ↦ apply_mem_innerApprox pts i, hn, he.symm, hs⟩⟩

end SeparationDualAPI

/-! ### 5. Soft-capacity unsplittable flow problem (UFP) -/

section SoftUFPInstanceAPI

/-- An instance of the soft-capacity unsplittable flow problem in arc-path form: arcs `A`,
commodities `K`, commodity path sets `Paths k`, commodity demands `demand`, arc capacities `cap`,
and path-arc incidence `usesArc`. -/
@[ext]
structure SoftUFPInstance (A K : Type*) (Paths : K → Type*) where
  /-- Traffic demand `D_k` of each commodity `k ∈ K`. -/
  demand : K → ℝ
  /-- Capacity `c_a` of each arc `a ∈ A`. -/
  cap : A → ℝ
  /-- Incidence indicator recording whether path `p ∈ Paths k` traverses arc `a ∈ A`. -/
  usesArc : ∀ k, Paths k → A → Bool

/-- Feasibility of binary path-selection variables `x` and nonnegative arc overflow variables `Δ`
for the soft-capacity unsplittable flow problem. -/
def SoftUFPInstance.IsUFPFeasible {A K : Type*} {Paths : K → Type*}
    [Fintype K] [∀ k, Fintype (Paths k)]
    (U : SoftUFPInstance A K Paths) (x : ∀ k, Paths k → ℝ) (Δ : A → ℝ) : Prop :=
  (∀ k p, x k p = 0 ∨ x k p = 1) ∧ (∀ k, ∑ p : Paths k, x k p = 1) ∧ (∀ a, 0 ≤ Δ a) ∧
  (∀ a, (∑ k : K, ∑ p ∈ Finset.univ.filter (fun p ↦ U.usesArc k p a = true),
    x k p * U.demand k) ≤ U.cap a + Δ a)
lemma SoftUFPInstance.isUFPFeasible_def {A K : Type*} {Paths : K → Type*}
    [Fintype K] [∀ k, Fintype (Paths k)]
    (U : SoftUFPInstance A K Paths) (x : ∀ k, Paths k → ℝ) (Δ : A → ℝ) :
    U.IsUFPFeasible x Δ =
      ((∀ k p, x k p = 0 ∨ x k p = 1) ∧ (∀ k, ∑ p : Paths k, x k p = 1) ∧ (∀ a, 0 ≤ Δ a) ∧
       (∀ a, (∑ k : K, ∑ p ∈ Finset.univ.filter (fun p ↦ U.usesArc k p a = true),
         x k p * U.demand k) ≤ U.cap a + Δ a)) := by rfl
@[simp, grind =] lemma SoftUFPInstance.isUFPFeasible_iff {A K : Type*} {Paths : K → Type*}
    [Fintype K] [∀ k, Fintype (Paths k)]
    {U : SoftUFPInstance A K Paths} {x : ∀ k, Paths k → ℝ} {Δ : A → ℝ} :
    U.IsUFPFeasible x Δ ↔
      (∀ k p, x k p = 0 ∨ x k p = 1) ∧ (∀ k, ∑ p : Paths k, x k p = 1) ∧ (∀ a, 0 ≤ Δ a) ∧
      (∀ a, (∑ k : K, ∑ p ∈ Finset.univ.filter (fun p ↦ U.usesArc k p a = true),
        x k p * U.demand k) ≤ U.cap a + Δ a) := by rfl

/-- Total arc capacity overflow objective `∑ a, Δ a` for the soft-capacity UFP. -/
def ufpObj {A : Type*} [Fintype A] (Δ : A → ℝ) : ℝ := ∑ a, Δ a
lemma ufpObj_def {A : Type*} [Fintype A] (Δ : A → ℝ) : ufpObj Δ = ∑ a, Δ a := by rfl
@[simp, grind =] lemma ufpObj_apply {A : Type*} [Fintype A] (Δ : A → ℝ) :
    ufpObj Δ = ∑ a, Δ a := by rfl

/-- Dual feasibility for the natural normalization on a single UFP arc: decomposing a flow
vector `fCheck` into a convex combination of arc patterns in `Q₂` with overflow `oCheck + z`
for `z ≥ 0`. -/
def IsUFPNatDualFeasible {K G : Type*} [Fintype G] (Q₂ : Set ((K → ℝ) × ℝ))
    (fCheck : K → ℝ) (oCheck : ℝ) (pts : G → (K → ℝ) × ℝ) (lam : G → ℝ) (z : ℝ) : Prop :=
  (∀ g, pts g ∈ Q₂) ∧ (∀ g, 0 ≤ lam g) ∧ 0 ≤ z ∧
    (∑ g, lam g • (pts g).1 = fCheck) ∧ (∑ g, lam g * (pts g).2 = oCheck + z) ∧
    (∑ g, lam g = 1)
lemma isUFPNatDualFeasible_def {K G : Type*} [Fintype G] (Q₂ : Set ((K → ℝ) × ℝ))
    (fCheck : K → ℝ) (oCheck : ℝ) (pts : G → (K → ℝ) × ℝ) (lam : G → ℝ) (z : ℝ) :
    IsUFPNatDualFeasible Q₂ fCheck oCheck pts lam z =
      ((∀ g, pts g ∈ Q₂) ∧ (∀ g, 0 ≤ lam g) ∧ 0 ≤ z ∧
        (∑ g, lam g • (pts g).1 = fCheck) ∧ (∑ g, lam g * (pts g).2 = oCheck + z) ∧
        (∑ g, lam g = 1)) := by rfl
@[simp, grind =] lemma isUFPNatDualFeasible_iff {K G : Type*} [Fintype G]
    {Q₂ : Set ((K → ℝ) × ℝ)} {fCheck : K → ℝ} {oCheck : ℝ} {pts : G → (K → ℝ) × ℝ}
    {lam : G → ℝ} {z : ℝ} :
    IsUFPNatDualFeasible Q₂ fCheck oCheck pts lam z ↔
      (∀ g, pts g ∈ Q₂) ∧ (∀ g, 0 ≤ lam g) ∧ 0 ≤ z ∧
        (∑ g, lam g • (pts g).1 = fCheck) ∧ (∑ g, lam g * (pts g).2 = oCheck + z) ∧
        (∑ g, lam g = 1) := by rfl

end SoftUFPInstanceAPI

section SoftUFPArcAPI

variable {K : Type*} [Fintype K]

/-- The mixed-binary single-arc capacity feasible set
`{(f, o) | f ∈ {0, 1}^K ∧ 0 ≤ o ∧ ∑ k, f k * D k ≤ ca + o}`. -/
def ufpArcCapBinary (D : K → ℝ) (ca : ℝ) : Set ((K → ℝ) × ℝ) :=
  {p | (∀ k, p.1 k = 0 ∨ p.1 k = 1) ∧ 0 ≤ p.2 ∧ (∑ k, p.1 k * D k) ≤ ca + p.2}
lemma ufpArcCapBinary_def (D : K → ℝ) (ca : ℝ) :
    ufpArcCapBinary D ca =
      {p | (∀ k, p.1 k = 0 ∨ p.1 k = 1) ∧ 0 ≤ p.2 ∧ (∑ k, p.1 k * D k) ≤ ca + p.2} := by rfl
@[simp, grind =] lemma mem_ufpArcCapBinary_iff {D : K → ℝ} {ca : ℝ} {p : (K → ℝ) × ℝ} :
    p ∈ ufpArcCapBinary D ca ↔
      (∀ k, p.1 k = 0 ∨ p.1 k = 1) ∧ 0 ≤ p.2 ∧ (∑ k, p.1 k * D k) ≤ ca + p.2 := by rfl

/-- `ufpArcCapBinary D ca` is always nonempty, witnessed by `(0, max 0 (-ca))`. -/
theorem ufpArcCapBinary_nonempty (D : K → ℝ) (ca : ℝ) : (ufpArcCapBinary D ca).Nonempty := by
  refine ⟨(0, max 0 (-ca)), mem_ufpArcCapBinary_iff.mpr ⟨fun _ ↦ Or.inl rfl, le_max_left 0 (-ca),
    ?_⟩⟩
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  linarith [le_max_right (0 : ℝ) (-ca)]

/-- The single-arc UFP capacity polyhedron `conv(ufpArcCapBinary D ca)`. -/
def ufpArcCapPoly (D : K → ℝ) (ca : ℝ) : Set ((K → ℝ) × ℝ) := convexHull ℝ (ufpArcCapBinary D ca)
lemma ufpArcCapPoly_def (D : K → ℝ) (ca : ℝ) :
    ufpArcCapPoly D ca = convexHull ℝ (ufpArcCapBinary D ca) := by rfl

/-- The single-arc UFP capacity polyhedron `ufpArcCapPoly D ca` is convex. -/
theorem convex_ufpArcCapPoly (D : K → ℝ) (ca : ℝ) : Convex ℝ (ufpArcCapPoly D ca) :=
  convex_convexHull ℝ (ufpArcCapBinary D ca)

/-- Every mixed-binary arc-capacity point lies in `ufpArcCapPoly D ca`. -/
theorem ufpArcCapBinary_subset_ufpArcCapPoly (D : K → ℝ) (ca : ℝ) :
    ufpArcCapBinary D ca ⊆ ufpArcCapPoly D ca :=
  subset_convexHull ℝ (ufpArcCapBinary D ca)

/-- Objective `π ⬝ᵥ fCheck + πo * oCheck - π0` of the UFP natural-normalization separation
subproblem. -/
def ufpNatSepObj (fCheck : K → ℝ) (oCheck : ℝ) (π : K → ℝ) (πo π0 : ℝ) : ℝ :=
  π ⬝ᵥ fCheck + πo * oCheck - π0
lemma ufpNatSepObj_def (fCheck : K → ℝ) (oCheck : ℝ) (π : K → ℝ) (πo π0 : ℝ) :
    ufpNatSepObj fCheck oCheck π πo π0 = π ⬝ᵥ fCheck + πo * oCheck - π0 := by rfl
@[simp, grind =] lemma ufpNatSepObj_apply (fCheck : K → ℝ) (oCheck : ℝ)
    (π : K → ℝ) (πo π0 : ℝ) :
    ufpNatSepObj fCheck oCheck π πo π0 = π ⬝ᵥ fCheck + πo * oCheck - π0 := by rfl

/-- Repaired feasibility for the UFP natural-normalization separation subproblem, enforcing
validity `π ⬝ᵥ f + πo * o ≤ π0` on `Q₂` together with the dual-consistent bound `-1 ≤ πo`. -/
def IsUFPNatSepFeasibleRepaired (Q₂ : Set ((K → ℝ) × ℝ)) (π : K → ℝ) (πo π0 : ℝ) : Prop :=
  (∀ p ∈ Q₂, π ⬝ᵥ p.1 + πo * p.2 ≤ π0) ∧ -1 ≤ πo
lemma isUFPNatSepFeasibleRepaired_def (Q₂ : Set ((K → ℝ) × ℝ)) (π : K → ℝ) (πo π0 : ℝ) :
    IsUFPNatSepFeasibleRepaired Q₂ π πo π0 =
      ((∀ p ∈ Q₂, π ⬝ᵥ p.1 + πo * p.2 ≤ π0) ∧ -1 ≤ πo) := by rfl
@[simp, grind =] lemma isUFPNatSepFeasibleRepaired_iff {Q₂ : Set ((K → ℝ) × ℝ)}
    {π : K → ℝ} {πo π0 : ℝ} :
    IsUFPNatSepFeasibleRepaired Q₂ π πo π0 ↔
      (∀ p ∈ Q₂, π ⬝ᵥ p.1 + πo * p.2 ≤ π0) ∧ -1 ≤ πo := by rfl

/-- Literal feasibility for the UFP natural-normalization separation subproblem as written with
the reversed inequality `πo ≤ -1`. -/
def IsUFPNatSepFeasibleLiteral (Q₂ : Set ((K → ℝ) × ℝ)) (π : K → ℝ) (πo π0 : ℝ) : Prop :=
  (∀ p ∈ Q₂, π ⬝ᵥ p.1 + πo * p.2 ≤ π0) ∧ πo ≤ -1
lemma isUFPNatSepFeasibleLiteral_def (Q₂ : Set ((K → ℝ) × ℝ)) (π : K → ℝ) (πo π0 : ℝ) :
    IsUFPNatSepFeasibleLiteral Q₂ π πo π0 =
      ((∀ p ∈ Q₂, π ⬝ᵥ p.1 + πo * p.2 ≤ π0) ∧ πo ≤ -1) := by rfl
@[simp, grind =] lemma isUFPNatSepFeasibleLiteral_iff {Q₂ : Set ((K → ℝ) × ℝ)}
    {π : K → ℝ} {πo π0 : ℝ} :
    IsUFPNatSepFeasibleLiteral Q₂ π πo π0 ↔
      (∀ p ∈ Q₂, π ⬝ᵥ p.1 + πo * p.2 ≤ π0) ∧ πo ≤ -1 := by rfl

/-- Feasibility of `(f, o)` for the single-arc UFP knapsack oracle subproblem. -/
def IsUFPKnapsackFeasible (D : K → ℝ) (ca : ℝ) (f : K → ℝ) (o : ℝ) : Prop :=
  (f, o) ∈ ufpArcCapBinary D ca
lemma isUFPKnapsackFeasible_def (D : K → ℝ) (ca : ℝ) (f : K → ℝ) (o : ℝ) :
    IsUFPKnapsackFeasible D ca f o = ((f, o) ∈ ufpArcCapBinary D ca) := by rfl
@[simp, grind =] lemma isUFPKnapsackFeasible_iff {D : K → ℝ} {ca : ℝ} {f : K → ℝ} {o : ℝ} :
    IsUFPKnapsackFeasible D ca f o ↔
      (∀ k, f k = 0 ∨ f k = 1) ∧ 0 ≤ o ∧ (∑ k, f k * D k) ≤ ca + o := by rfl

/-- Objective `π ⬝ᵥ f - πo * o` maximized by the single-arc UFP knapsack oracle subproblem. -/
def ufpKnapsackObj (π : K → ℝ) (πo : ℝ) (f : K → ℝ) (o : ℝ) : ℝ := π ⬝ᵥ f - πo * o
lemma ufpKnapsackObj_def (π : K → ℝ) (πo : ℝ) (f : K → ℝ) (o : ℝ) :
    ufpKnapsackObj π πo f o = π ⬝ᵥ f - πo * o := by rfl
@[simp, grind =] lemma ufpKnapsackObj_apply (π : K → ℝ) (πo : ℝ) (f : K → ℝ) (o : ℝ) :
    ufpKnapsackObj π πo f o = π ⬝ᵥ f - πo * o := by rfl

end SoftUFPArcAPI

/-- Concrete non-vacuity witness for the soft-capacity unsplittable flow problem on two arcs and
two commodities (each with two single-arc paths): exhibits both a zero-overflow feasible routing
and a positive-overflow feasible routing, together with a fractional point feasible for the arc
linear relaxation that lies outside `ufpArcCapPoly`. -/
theorem exists_softUFP_witness :
    ∃ (U : SoftUFPInstance (Fin 2) (Fin 2) (fun _ ↦ Fin 2))
      (x₀ x₁ : Fin 2 → Fin 2 → ℝ) (Δ₀ Δ₁ : Fin 2 → ℝ),
      U.IsUFPFeasible x₀ Δ₀ ∧ ufpObj Δ₀ = 0 ∧
      U.IsUFPFeasible x₁ Δ₁ ∧ ufpObj Δ₁ = 2 ∧
      ((![(2 : ℝ) / 3, (2 : ℝ) / 3], (0 : ℝ)) ∉ ufpArcCapPoly U.demand (U.cap 0)) := by
  let U : SoftUFPInstance (Fin 2) (Fin 2) (fun _ ↦ Fin 2) :=
    { demand := ![3, 3]
      cap := ![4, 4]
      usesArc := fun _ p a ↦ decide (p = a) }
  let x₀ : Fin 2 → Fin 2 → ℝ := fun k ↦ if k = 0 then ![1, 0] else ![0, 1]
  let Δ₀ : Fin 2 → ℝ := ![0, 0]
  let x₁ : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  let Δ₁ : Fin 2 → ℝ := ![2, 0]
  have hfeas0 : U.IsUFPFeasible x₀ Δ₀ := by
    rw [SoftUFPInstance.isUFPFeasible_iff]
    refine ⟨fun k p ↦ ?_, fun k ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
    · fin_cases k <;> fin_cases p <;> simp [x₀]
    · fin_cases k <;> simp [x₀, Fin.sum_univ_two]
    · fin_cases a <;> simp [Δ₀]
    · fin_cases a
      · simp [U, x₀, Δ₀, Fin.sum_univ_two, Finset.sum_filter]; norm_num
      · simp [U, x₀, Δ₀, Fin.sum_univ_two, Finset.sum_filter]; norm_num
  have hfeas1 : U.IsUFPFeasible x₁ Δ₁ := by
    rw [SoftUFPInstance.isUFPFeasible_iff]
    refine ⟨fun k p ↦ ?_, fun k ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
    · fin_cases k <;> fin_cases p <;> simp [x₁]
    · fin_cases k <;> simp [x₁, Fin.sum_univ_two]
    · fin_cases a <;> simp [Δ₁]
    · fin_cases a
      · simp [U, x₁, Δ₁, Fin.sum_univ_two, Finset.sum_filter]; norm_num
      · simp [U, x₁, Δ₁, Finset.sum_filter]
  have hnotmem : (![(2 : ℝ) / 3, (2 : ℝ) / 3], (0 : ℝ)) ∉ ufpArcCapPoly U.demand (U.cap 0) := by
    let S : Set ((Fin 2 → ℝ) × ℝ) := {p | 2 * (p.1 0 + p.1 1) - p.2 ≤ 2}
    have hSconv : Convex ℝ S := by
      intro p hp q hq a b ha hb hab
      rw [Set.mem_ofPred_eq] at hp hq ⊢
      simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    have hSub : ufpArcCapPoly U.demand (U.cap 0) ⊆ S := by
      refine convexHull_min (fun p hp ↦ ?_) hSconv
      rw [mem_ufpArcCapBinary_iff] at hp
      obtain ⟨hbin, ho, hcap⟩ := hp
      simp only [U, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hcap
      rw [Set.mem_ofPred_eq]
      rcases hbin 0 with h0 | h0 <;> rcases hbin 1 with h1 | h1 <;> linarith
    intro hmem
    have hle := hSub hmem
    rw [Set.mem_ofPred_eq] at hle
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    norm_num at hle
  refine ⟨U, x₀, x₁, Δ₀, Δ₁, hfeas0, by simp [Δ₀, Fin.sum_univ_two],
    hfeas1, by simp [Δ₁, Fin.sum_univ_two], hnotmem⟩

end Papers.arxiv_2303_15573
