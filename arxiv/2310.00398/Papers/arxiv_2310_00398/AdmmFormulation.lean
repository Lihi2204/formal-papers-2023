module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gyubin Park, Jiwoo Choi, Da Hoon Jeong, and
   Jong-Han Kim, "Optimal Impact Angle Guidance via First-Order Optimization under Nonconvex
   Constraints", arXiv:2310.00398 (2023-09-30), https://arxiv.org/abs/2310.00398.
   Original paper copyright (c) 2023 Gyubin Park, Jiwoo Choi, Da Hoon Jeong, and Jong-Han Kim,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2310_00398.GuidanceProblem

/-!
# ADMM Splitting Formulation, Subproblem Projections, Residuals, and Classical OGL

Formalization of Section 2.2 (`\eqref{eq4}`, `\eqref{eq5}`), Section 2.3
(`\eqref{eq7}`–`\eqref{eq17}`), and the classical optimal guidance law (`\eqref{eq29}`) and ADMM
primal/dual residual termination identities (`\eqref{eq30}`) of Section 4 of Gyubin Park, Jiwoo
Choi, Da Hoon Jeong, and Jong-Han Kim,
*"Optimal Impact Angle Guidance via First-Order Optimization under Nonconvex Constraints"*
(`arXiv:2310.00398`, `large-divert.tex`).

## Main declarations

- **Indicator splitting (`\eqref{eq4}`–`\eqref{eq5}`)**: `OptimalGuidance.setIndicator`,
  `OptimalGuidance.setIndicator_inter`, `OptimalGuidance.isConstrainedMin_iff_isSplitIndicatorMin`,
  `OptimalGuidance.isConstrainedMin_coe_iff_isSplitIndicatorMin`.
- **Feasible sets and split problem (`\eqref{eq7}`–`\eqref{eq9}`)**:
  `OptimalGuidance.controlBoundSet`, `OptimalGuidance.convex_controlBoundSet`,
  `OptimalGuidance.terminalVelYNonnegSet`, `OptimalGuidance.convex_terminalVelYNonnegSet`,
  `OptimalGuidance.terminalVelYPosSet`, `OptimalGuidance.orthoPairSet`,
  `OptimalGuidance.not_convex_orthoPairSet`, `OptimalGuidance.IsFeasibleSplitEq9Weak`,
  `OptimalGuidance.IsFeasibleSplitEq9`,
  `OptimalGuidance.exists_isFeasibleSplitEq9Weak_iff_isFeasibleEq2Weak`,
  `OptimalGuidance.exists_isFeasibleSplitEq9_iff_isFeasibleEq2`,
  `OptimalGuidance.exists_isFeasibleSplitEq9_iff_isFeasibleEq1`,
  `OptimalGuidance.guidanceSplitObj`,
  `OptimalGuidance.isMin_guidanceSplitObj_iff_isMin_controlEnergy`.
- **Stacked operators and augmented Lagrangian (`\eqref{eq10}`)**: `OptimalGuidance.AdmmRow`,
  `OptimalGuidance.admmStackLinearEquiv`, `OptimalGuidance.norm_sq_admmStackLinearEquiv`,
  `OptimalGuidance.stackedLinOp`, `OptimalGuidance.stackedMatrix`, `OptimalGuidance.stackedOffset`,
  `OptimalGuidance.admmZLift`, `OptimalGuidance.admmLiftedFeasibleSet`,
  `OptimalGuidance.setIndicator_admmLiftedFeasibleSet_admmZLift`, `OptimalGuidance.guidanceAugLag`,
  `OptimalGuidance.guidanceAugLag_eq_sum_subproblems`.
- **ADMM updates (`\eqref{eq11}`–`\eqref{eq17}`) and residuals (`\eqref{eq30}`)**:
  `OptimalGuidance.admmNormalMatrix`, `OptimalGuidance.admmNormalMatrix_posDef`,
  `OptimalGuidance.isUnit_admmNormalMatrix`, `OptimalGuidance.admmUUpdateVec`,
  `OptimalGuidance.admmUUpdate`, `OptimalGuidance.isMin_uSubproblem_iff_eq_admmUUpdate`,
  `OptimalGuidance.isMin_guidanceAugLag_u_iff_eq_admmUUpdate`, `OptimalGuidance.projControlBound`,
  `OptimalGuidance.projControlBound_eq_piecewise`,
  `OptimalGuidance.isMin_z1Subproblem_iff_eq_projControlBound`, `OptimalGuidance.projNonnegPart`,
  `OptimalGuidance.isMin_z2Subproblem_iff_eq_projNonnegPart`, `OptimalGuidance.z3SubproblemObj`,
  `OptimalGuidance.isMin_z3Subproblem_iff_stagewise`, `OptimalGuidance.primalResidual`,
  `OptimalGuidance.admmWUpdate`, `OptimalGuidance.dualResidual`,
  `OptimalGuidance.two_smul_uNext_add_rho_mulVec_wNext_eq_dualResidual`,
  `OptimalGuidance.fixed_point_kkt_of_residuals_eq_zero`.
- **Classical OGL (`\eqref{eq29}`) and intended-domain witness**: `OptimalGuidance.classicalOGL`,
  `OptimalGuidance.classicalOGL_eq_zero_iff`,
  `OptimalGuidance.uUb_lt_abs_classicalOGL_of_large_divert`,
  `OptimalGuidance.witness_admm_largeDivert_headOn`.

## Source correspondence

In `large-divert.tex` (`arXiv:2310.00398`):
- `\eqref{eq4}`, `\eqref{eq5}`: `OptimalGuidance.setIndicator`,
  `OptimalGuidance.isConstrainedMin_iff_isSplitIndicatorMin`,
  `OptimalGuidance.isConstrainedMin_coe_iff_isSplitIndicatorMin`.
- `\eqref{eq7}`, `\label{eq7a}`–`\label{eq7c}`, `\eqref{eq8}`, `\label{eq8a}`–`\label{eq8c}`:
  `OptimalGuidance.controlBoundSet`, `OptimalGuidance.terminalVelYNonnegSet`,
  `OptimalGuidance.terminalVelYPosSet`, `OptimalGuidance.orthoPairSet`,
  `OptimalGuidance.convex_controlBoundSet`, `OptimalGuidance.convex_terminalVelYNonnegSet`,
  `OptimalGuidance.not_convex_orthoPairSet`.
- `\eqref{eq9}`: `OptimalGuidance.IsFeasibleSplitEq9Weak`, `OptimalGuidance.IsFeasibleSplitEq9`,
  `OptimalGuidance.exists_isFeasibleSplitEq9Weak_iff_isFeasibleEq2Weak`,
  `OptimalGuidance.exists_isFeasibleSplitEq9_iff_isFeasibleEq2`,
  `OptimalGuidance.exists_isFeasibleSplitEq9_iff_isFeasibleEq1`,
  `OptimalGuidance.guidanceSplitObj`,
  `OptimalGuidance.isMin_guidanceSplitObj_iff_isMin_controlEnergy`.
- `\eqref{eq10}`: `OptimalGuidance.AdmmRow`, `OptimalGuidance.admmStackLinearEquiv`,
  `OptimalGuidance.stackedLinOp`, `OptimalGuidance.stackedMatrix`, `OptimalGuidance.stackedOffset`,
  `OptimalGuidance.admmZLift`, `OptimalGuidance.admmLiftedFeasibleSet`,
  `OptimalGuidance.setIndicator_admmLiftedFeasibleSet_admmZLift`, `OptimalGuidance.guidanceAugLag`,
  `OptimalGuidance.guidanceAugLag_eq_sum_subproblems`.
- `\eqref{eq11}`: `OptimalGuidance.admmNormalMatrix`, `OptimalGuidance.admmNormalMatrix_posDef`,
  `OptimalGuidance.admmUUpdateVec`, `OptimalGuidance.admmUUpdate`,
  `OptimalGuidance.isMin_uSubproblem_iff_eq_admmUUpdate`,
  `OptimalGuidance.isMin_guidanceAugLag_u_iff_eq_admmUUpdate`.
- `\eqref{eq12}`, `\eqref{eq16}`: `OptimalGuidance.projControlBound`,
  `OptimalGuidance.projControlBound_eq_piecewise`, `OptimalGuidance.z1SubproblemObj`,
  `OptimalGuidance.isMin_z1Subproblem_iff_eq_projControlBound`.
- `\eqref{eq13}`, `\eqref{eq17}`: `OptimalGuidance.projNonnegPart`,
  `OptimalGuidance.z2SubproblemObj`, `OptimalGuidance.isMin_z2Subproblem_iff_eq_projNonnegPart`.
- `\eqref{eq14}`: `OptimalGuidance.z3SubproblemObj`,
  `OptimalGuidance.isMin_z3Subproblem_iff_stagewise`.
- `\eqref{eq15}`, `\eqref{eq30}`: `OptimalGuidance.admmWUpdate`, `OptimalGuidance.primalResidual`,
  `OptimalGuidance.primalResidual_admmZLift_eq_zero_iff`, `OptimalGuidance.dualResidual`,
  `OptimalGuidance.two_smul_uNext_add_rho_mulVec_wNext_eq_dualResidual`,
  `OptimalGuidance.fixed_point_kkt_of_residuals_eq_zero`.
- `\eqref{eq29}`: `OptimalGuidance.classicalOGL`, `OptimalGuidance.classicalOGL_eq_zero_iff`,
  `OptimalGuidance.uUb_lt_abs_classicalOGL_of_large_divert`.

## Formalization Notes

Two formalization notes in Section 2.3 of `large-divert.tex` (`arXiv:2310.00398`):
1. **Unreferenced stage quantifier on scalar `z₂` in `\eqref{eq8b}`**: `\eqref{eq7b}` defines
   `z_2 = v_{y,N} = P u - q` as a scalar terminal vertical velocity, whereas `\eqref{eq8b}` writes
   `\mathcal{C}_2(v) = \{v \mid v_{y,N} \ge 0, \forall t\}` with a vacuous quantifier `\forall t`.
   We model `\mathcal{C}_2` directly on `ℝ` (`OptimalGuidance.terminalVelYNonnegSet = Set.Ici 0`),
   matching `\eqref{eq13}` and `\eqref{eq17}` (`(P u^{(k+1)} - q + w_2^{(k)})_+`).
2. **Closed halfspace `0 ≤ v_{y,N}` in `\eqref{eq8b}` and `\eqref{eq17}` vs strict `0 < v_{y,N}`**:
   Euclidean projection in `\eqref{eq13}`–`\eqref{eq17}` requires the closed halfspace `Set.Ici 0`,
   which admits the boundary `v_N = 0` (`OptimalGuidance.IsFeasibleSplitEq9Weak`), whereas strict
   terminal heading `∠v_N = θ_f` in `\eqref{eq1e}` requires `0 < v_{y,N}`
   (`OptimalGuidance.terminalVelYPosSet`, `OptimalGuidance.IsFeasibleSplitEq9`). Both split
   feasibility predicates and their exact equivalences with `\eqref{eq2}` and `\eqref{eq1}` are
   formalized explicitly.
-/

namespace Papers.arxiv_2310_00398

namespace OptimalGuidance

@[expose] public section

open Matrix
open scoped RealInnerProductSpace

/-! ### Extended-real indicator function and general ADMM variable splitting `(4)`–`(5)` -/

section IndicatorSplitting

/-- Extended-real indicator `I_C(x)` equal to `0` on `C` and `⊤` outside `C` (`\eqref{eq5}`). -/
noncomputable def setIndicator {E : Type*} (C : Set E) (x : E) : EReal := by
  classical exact if x ∈ C then 0 else ⊤
theorem setIndicator_def {E : Type*} (C : Set E) [DecidablePred (· ∈ C)] (x : E) :
    setIndicator C x = if x ∈ C then 0 else ⊤ := by dsimp only [setIndicator]; split_ifs <;> rfl
@[simp, grind =] lemma setIndicator_of_mem {E : Type*} {C : Set E} {x : E} (hx : x ∈ C) :
    setIndicator C x = 0 := by classical simp [setIndicator_def, hx]
@[simp, grind =] lemma setIndicator_of_notMem {E : Type*} {C : Set E} {x : E} (hx : x ∉ C) :
    setIndicator C x = ⊤ := by classical simp [setIndicator_def, hx]
@[simp] lemma setIndicator_ne_bot {E : Type*} (C : Set E) (x : E) : setIndicator C x ≠ ⊥ := by
  by_cases hx : x ∈ C <;> simp [hx]
@[simp, grind =] lemma setIndicator_eq_zero_iff {E : Type*} {C : Set E} {x : E} :
    setIndicator C x = 0 ↔ x ∈ C := by by_cases hx : x ∈ C <;> simp [hx]
@[simp, grind =] lemma setIndicator_ne_top_iff {E : Type*} {C : Set E} {x : E} :
    setIndicator C x ≠ ⊤ ↔ x ∈ C := by by_cases hx : x ∈ C <;> simp [hx]
@[simp] lemma setIndicator_preimage {α β : Type*} (f : α → β) (C : Set β) (x : α) :
    setIndicator (f ⁻¹' C) x = setIndicator C (f x) := by by_cases hx : f x ∈ C <;> simp [hx]
/-- Nonnegativity `0 ≤ setIndicator C x` for every `x`. -/
theorem setIndicator_nonneg {E : Type*} (C : Set E) (x : E) : 0 ≤ setIndicator C x := by
  by_cases hx : x ∈ C <;> simp [hx]
/-- Indicator of an intersection equals the sum of indicators (`I_{C₁ ∩ C₂} = I_{C₁} + I_{C₂}`). -/
@[simp] theorem setIndicator_inter {E : Type*} (C₁ C₂ : Set E) (x : E) :
    setIndicator (C₁ ∩ C₂) x = setIndicator C₁ x + setIndicator C₂ x := by
  by_cases hx1 : x ∈ C₁ <;> by_cases hx2 : x ∈ C₂ <;> simp [hx1, hx2]
/-- **Equivalence of constrained minimization `(4)` and ADMM indicator splitting `(5)`**: for any
`⊥`-free extended-real objective `f : E → EReal` taking a finite value at some feasible point in
`C`, `x` solves `\min_{x ∈ C} f(x)` (`\eqref{eq4}`) iff there exists `z` with `x = z` solving
`\min_{x = z} (f(x) + I_C(z))` (`\eqref{eq5}`). -/
theorem isConstrainedMin_iff_isSplitIndicatorMin {E : Type*} {f : E → EReal} {C : Set E}
    (hbot : ∀ y : E, f y ≠ ⊥) (hfin : ∃ y ∈ C, f y ≠ ⊤) (x : E) :
    (x ∈ C ∧ ∀ y ∈ C, f x ≤ f y) ↔ ∃ z : E, x = z ∧
        ∀ x' z' : E, x' = z' → f x + setIndicator C z ≤ f x' + setIndicator C z' := by
  refine ⟨fun ⟨hxC, hmin⟩ ↦ ⟨x, rfl, fun x' z' hxz' ↦ ?_⟩, fun ⟨z, hxz, hsplit⟩ ↦ ?_⟩
  · subst hxz'; by_cases hx' : x' ∈ C
    · simpa [hxC, hx'] using hmin x' hx'
    · rw [setIndicator_of_notMem hx', EReal.add_top_of_ne_bot (hbot x')]; exact le_top
  · obtain ⟨y₀, hy₀C, hy₀top⟩ := hfin
    have hle₀ : f x + setIndicator C z ≤ f y₀ := by simpa [hy₀C] using hsplit y₀ y₀ rfl
    have hzC : z ∈ C := by
      by_contra hznot
      rw [setIndicator_of_notMem hznot, EReal.add_top_of_ne_bot (hbot x), top_le_iff] at hle₀
      exact hy₀top hle₀
    subst hxz; exact ⟨hzC, fun y hyC ↦ by simpa [hzC, hyC] using hsplit y y rfl⟩
/-- Specialization of `OptimalGuidance.isConstrainedMin_iff_isSplitIndicatorMin` to `f : E → ℝ`
over any nonempty feasible set `C`. -/
theorem isConstrainedMin_coe_iff_isSplitIndicatorMin {E : Type*} (f : E → ℝ) {C : Set E}
    (hC : C.Nonempty) (x : E) : (x ∈ C ∧ ∀ y ∈ C, f x ≤ f y) ↔ ∃ z : E, x = z ∧ ∀ x' z' : E,
      x' = z' → (f x : EReal) + setIndicator C z ≤ (f x' : EReal) + setIndicator C z' := by
  obtain ⟨y₀, hy₀⟩ := hC
  simpa only [EReal.coe_le_coe_iff] using isConstrainedMin_iff_isSplitIndicatorMin
    (f := fun y ↦ (f y : EReal)) (fun y ↦ EReal.coe_ne_bot (f y)) ⟨y₀, hy₀, EReal.coe_ne_top _⟩ x

end IndicatorSplitting

/-! ### Primal feasible sets `C₁, C₂, C₃` `(7)`–`(8)` and ADMM split problem `(9)` -/

section FeasibleSets

/-- Stagewise acceleration norm-bound feasible set `\mathcal{C}_1` (`\eqref{eq8a}`). -/
def controlBoundSet (N : ℕ) (uUb : ℝ) : Set (Fin N → EuclideanSpace ℝ (Fin 2)) :=
  {u | ∀ t : Fin N, ‖u t‖ ≤ uUb}
theorem controlBoundSet_def (N : ℕ) (uUb : ℝ) :
    controlBoundSet N uUb = {u | ∀ t : Fin N, ‖u t‖ ≤ uUb} := rfl
@[simp, grind =] lemma mem_controlBoundSet_iff {N : ℕ} {uUb : ℝ}
    {u : Fin N → EuclideanSpace ℝ (Fin 2)} : u ∈ controlBoundSet N uUb ↔ ∀ t, ‖u t‖ ≤ uUb := Iff.rfl
/-- Convexity of the stagewise ball constraint set `\mathcal{C}_1` (`\eqref{eq8a}`). -/
theorem convex_controlBoundSet (N : ℕ) (uUb : ℝ) : Convex ℝ (controlBoundSet N uUb) := by
  intro u hu v hv a b ha hb hab t
  calc ‖(a • u + b • v) t‖ ≤ ‖a • u t‖ + ‖b • v t‖ := norm_add_le _ _
    _ = a * ‖u t‖ + b * ‖v t‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * uUb + b * uUb :=
      add_le_add (mul_le_mul_of_nonneg_left (hu t) ha) (mul_le_mul_of_nonneg_left (hv t) hb)
    _ = uUb := by linear_combination uUb * hab
/-- Closed nonnegative terminal vertical-velocity halfspace `\mathcal{C}_2` (`\eqref{eq8b}`). -/
def terminalVelYNonnegSet : Set ℝ := Set.Ici 0
theorem terminalVelYNonnegSet_def : terminalVelYNonnegSet = Set.Ici 0 := rfl
@[simp, grind =] lemma mem_terminalVelYNonnegSet_iff {v : ℝ} : v ∈ terminalVelYNonnegSet ↔ 0 ≤ v :=
  Iff.rfl
/-- Convexity of `\mathcal{C}_2 = [0, ∞)` (`\eqref{eq8b}`). -/
theorem convex_terminalVelYNonnegSet : Convex ℝ terminalVelYNonnegSet := convex_Ici 0
/-- Strict positive terminal vertical-velocity halfspace `(0, ∞)` matching `\eqref{eq1e}`. -/
def terminalVelYPosSet : Set ℝ := Set.Ioi 0
theorem terminalVelYPosSet_def : terminalVelYPosSet = Set.Ioi 0 := rfl
@[simp, grind =] lemma mem_terminalVelYPosSet_iff {v : ℝ} : v ∈ terminalVelYPosSet ↔ 0 < v :=
  Iff.rfl
/-- Convexity of the strict positive halfspace `(0, ∞)`. -/
theorem convex_terminalVelYPosSet : Convex ℝ terminalVelYPosSet := convex_Ioi 0
/-- Stagewise orthogonality set `\mathcal{C}_3` (`\eqref{eq8c}`): `∠ (u_t, l_t) = π / 2`. -/
def orthoPairSet (N : ℕ) :
    Set ((Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) :=
  {p | ∀ t : Fin N, InnerProductGeometry.angle (p.1 t) (p.2 t) = Real.pi / 2}
theorem orthoPairSet_def (N : ℕ) : orthoPairSet N =
    {p | ∀ t : Fin N, InnerProductGeometry.angle (p.1 t) (p.2 t) = Real.pi / 2} := rfl
@[simp, grind =] lemma mem_orthoPairSet_iff {N : ℕ}
    {p : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))} :
    p ∈ orthoPairSet N ↔ ∀ t, InnerProductGeometry.angle (p.1 t) (p.2 t) = Real.pi / 2 := Iff.rfl
/-- Inner-product characterization `p ∈ orthoPairSet N ↔ ∀ t : Fin N, ⟪p.1 t, p.2 t⟫ = 0`. -/
theorem mem_orthoPairSet_iff_inner {N : ℕ}
    {p : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))} :
    p ∈ orthoPairSet N ↔ ∀ t : Fin N, ⟪p.1 t, p.2 t⟫ = 0 := by
  simp only [mem_orthoPairSet_iff, InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
lemma zero_mem_orthoPairSet (N : ℕ) : (0, 0) ∈ orthoPairSet N := by
  rw [mem_orthoPairSet_iff_inner]; intro t; simp
/-- Nonconvexity of `\mathcal{C}_3` (`orthoPairSet N`) on any positive horizon `0 < N`. -/
theorem not_convex_orthoPairSet {N : ℕ} (hN : 0 < N) : ¬ Convex ℝ (orthoPairSet N) := by
  intro hconv
  let p : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2)) :=
    (fun _ ↦ !₂[1, 0], fun _ ↦ !₂[0, 1])
  let q : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2)) :=
    (fun _ ↦ !₂[0, 1], fun _ ↦ !₂[1, 0])
  have hp : p ∈ orthoPairSet N := by
    rw [mem_orthoPairSet_iff_inner]; intro t; rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [p]
  have hq : q ∈ orthoPairSet N := by
    rw [mem_orthoPairSet_iff_inner]; intro t; rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [q]
  have hmid := hconv hp hq (a := 1 / 2) (b := 1 / 2) (by positivity) (by positivity) (by norm_num)
  have h0 := (mem_orthoPairSet_iff_inner.mp hmid) ⟨0, hN⟩
  rw [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.add_apply, Prod.smul_fst, Prod.smul_snd,
    Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.smul_apply, PiLp.inner_apply,
    Fin.sum_univ_two] at h0; norm_num [p, q] at h0

end FeasibleSets

section SplitEq9

variable {N : ℕ} (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf uUb : ℝ)
/-- Feasibility predicate for ADMM split problem `(9)` (`\eqref{eq7}`–`\eqref{eq9}`, `0 ≤ z₂`). -/
def IsFeasibleSplitEq9Weak (u z₁ : Fin N → EuclideanSpace ℝ (Fin 2)) (z₂ : ℝ)
    (z₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) : Prop :=
  terminalLinOp N Δt θf u - terminalConst N Δt p₀ v₀ χ₀ ν₀ θf = 0 ∧ u = z₁ ∧
  z₁ ∈ controlBoundSet N uUb ∧ terminalVelYLinOp N Δt u - terminalVelYConst v₀ = z₂ ∧
  z₂ ∈ terminalVelYNonnegSet ∧ losStackLinOp N Δt u - losStackConst N Δt p₀ v₀ χ₀ ν₀ = z₃ ∧
  z₃ ∈ orthoPairSet N
theorem isFeasibleSplitEq9Weak_def (u z₁ : Fin N → EuclideanSpace ℝ (Fin 2)) (z₂ : ℝ)
    (z₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) :
    IsFeasibleSplitEq9Weak Δt p₀ v₀ χ₀ ν₀ θf uUb u z₁ z₂ z₃ =
      (terminalLinOp N Δt θf u - terminalConst N Δt p₀ v₀ χ₀ ν₀ θf = 0 ∧ u = z₁ ∧
        z₁ ∈ controlBoundSet N uUb ∧ terminalVelYLinOp N Δt u - terminalVelYConst v₀ = z₂ ∧
        z₂ ∈ terminalVelYNonnegSet ∧ losStackLinOp N Δt u - losStackConst N Δt p₀ v₀ χ₀ ν₀ = z₃ ∧
        z₃ ∈ orthoPairSet N) := rfl
@[simp, grind =] lemma isFeasibleSplitEq9Weak_iff (u z₁ : Fin N → EuclideanSpace ℝ (Fin 2))
    (z₂ : ℝ) (z₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) :
    IsFeasibleSplitEq9Weak Δt p₀ v₀ χ₀ ν₀ θf uUb u z₁ z₂ z₃ ↔
      terminalLinOp N Δt θf u - terminalConst N Δt p₀ v₀ χ₀ ν₀ θf = 0 ∧ u = z₁ ∧
      z₁ ∈ controlBoundSet N uUb ∧ terminalVelYLinOp N Δt u - terminalVelYConst v₀ = z₂ ∧
      z₂ ∈ terminalVelYNonnegSet ∧ losStackLinOp N Δt u - losStackConst N Δt p₀ v₀ χ₀ ν₀ = z₃ ∧
      z₃ ∈ orthoPairSet N := Iff.rfl
/-- Strict-halfspace feasibility predicate for `(9)` with `0 < z₂` (`z₂ ∈ terminalVelYPosSet`). -/
def IsFeasibleSplitEq9 (u z₁ : Fin N → EuclideanSpace ℝ (Fin 2)) (z₂ : ℝ)
    (z₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) : Prop :=
  terminalLinOp N Δt θf u - terminalConst N Δt p₀ v₀ χ₀ ν₀ θf = 0 ∧ u = z₁ ∧
  z₁ ∈ controlBoundSet N uUb ∧ terminalVelYLinOp N Δt u - terminalVelYConst v₀ = z₂ ∧
  z₂ ∈ terminalVelYPosSet ∧ losStackLinOp N Δt u - losStackConst N Δt p₀ v₀ χ₀ ν₀ = z₃ ∧
  z₃ ∈ orthoPairSet N
theorem isFeasibleSplitEq9_def (u z₁ : Fin N → EuclideanSpace ℝ (Fin 2)) (z₂ : ℝ)
    (z₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) :
    IsFeasibleSplitEq9 Δt p₀ v₀ χ₀ ν₀ θf uUb u z₁ z₂ z₃ =
      (terminalLinOp N Δt θf u - terminalConst N Δt p₀ v₀ χ₀ ν₀ θf = 0 ∧ u = z₁ ∧
        z₁ ∈ controlBoundSet N uUb ∧ terminalVelYLinOp N Δt u - terminalVelYConst v₀ = z₂ ∧
        z₂ ∈ terminalVelYPosSet ∧ losStackLinOp N Δt u - losStackConst N Δt p₀ v₀ χ₀ ν₀ = z₃ ∧
        z₃ ∈ orthoPairSet N) := rfl
@[simp, grind =] lemma isFeasibleSplitEq9_iff (u z₁ : Fin N → EuclideanSpace ℝ (Fin 2)) (z₂ : ℝ)
    (z₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) :
    IsFeasibleSplitEq9 Δt p₀ v₀ χ₀ ν₀ θf uUb u z₁ z₂ z₃ ↔
      terminalLinOp N Δt θf u - terminalConst N Δt p₀ v₀ χ₀ ν₀ θf = 0 ∧ u = z₁ ∧
      z₁ ∈ controlBoundSet N uUb ∧ terminalVelYLinOp N Δt u - terminalVelYConst v₀ = z₂ ∧
      z₂ ∈ terminalVelYPosSet ∧ losStackLinOp N Δt u - losStackConst N Δt p₀ v₀ χ₀ ν₀ = z₃ ∧
      z₃ ∈ orthoPairSet N := Iff.rfl
/-- **Exact equivalence between weak `(9)` and weak `(2)`**. -/
theorem exists_isFeasibleSplitEq9Weak_iff_isFeasibleEq2Weak
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (∃ z₁ z₂ z₃, IsFeasibleSplitEq9Weak Δt p₀ v₀ χ₀ ν₀ θf uUb u z₁ z₂ z₃) ↔
      IsFeasibleEq2Weak Δt p₀ v₀ χ₀ ν₀ θf uUb u := by
  refine ⟨?_, fun ⟨hA, hang, hvy, hub⟩ ↦ ?_⟩
  · rintro ⟨z₁, z₂, z₃, hA, rfl, hz₁, hz₂eq, hz₂, hz₃eq, hz₃⟩
    rw [terminalVelYLinOp_sub_terminalVelYConst (p₀ := p₀)] at hz₂eq
    rw [losStackLinOp_sub_losStackConst] at hz₃eq; subst hz₂eq; subst hz₃eq
    exact ⟨hA, hz₃, hz₂, hz₁⟩
  · exact ⟨u, velTraj Δt p₀ v₀ u N 1, (u, fun t : Fin N ↦ losVec Δt p₀ v₀ χ₀ ν₀ u t),
      hA, rfl, hub, terminalVelYLinOp_sub_terminalVelYConst Δt p₀ v₀ u, hvy,
      losStackLinOp_sub_losStackConst Δt p₀ v₀ χ₀ ν₀ u, hang⟩
/-- **Exact equivalence between strict `(9)` and `(2)`**. -/
theorem exists_isFeasibleSplitEq9_iff_isFeasibleEq2 (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (∃ z₁ z₂ z₃, IsFeasibleSplitEq9 Δt p₀ v₀ χ₀ ν₀ θf uUb u z₁ z₂ z₃) ↔
      IsFeasibleEq2 Δt p₀ v₀ χ₀ ν₀ θf uUb u := by
  refine ⟨?_, fun ⟨hA, hang, hvy, hub⟩ ↦ ?_⟩
  · rintro ⟨z₁, z₂, z₃, hA, rfl, hz₁, hz₂eq, hz₂, hz₃eq, hz₃⟩
    rw [terminalVelYLinOp_sub_terminalVelYConst (p₀ := p₀)] at hz₂eq
    rw [losStackLinOp_sub_losStackConst] at hz₃eq; subst hz₂eq; subst hz₃eq
    exact ⟨hA, hz₃, hz₂, hz₁⟩
  · exact ⟨u, velTraj Δt p₀ v₀ u N 1, (u, fun t : Fin N ↦ losVec Δt p₀ v₀ χ₀ ν₀ u t),
      hA, rfl, hub, terminalVelYLinOp_sub_terminalVelYConst Δt p₀ v₀ u, hvy,
      losStackLinOp_sub_losStackConst Δt p₀ v₀ χ₀ ν₀ u, hang⟩

end SplitEq9

section SplitEq9Obj

/-- **Exact equivalence between strict `(9)` and original kinematics `(1)`** for all
`θf ∈ (0, π)`. -/
theorem exists_isFeasibleSplitEq9_iff_isFeasibleEq1 {N : ℕ} {Δt : ℝ}
    {p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)} {θf uUb : ℝ}
    (hθ : θf ∈ Set.Ioo 0 Real.pi) (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (∃ z₁ z₂ z₃, IsFeasibleSplitEq9 Δt p₀ v₀ χ₀ ν₀ θf uUb u z₁ z₂ z₃) ↔
      IsFeasibleEq1 Δt p₀ v₀ χ₀ ν₀ θf uUb u :=
  (exists_isFeasibleSplitEq9_iff_isFeasibleEq2 Δt p₀ v₀ χ₀ ν₀ θf uUb u).trans
    (isFeasibleEq1_iff_isFeasibleEq2 hθ u).symm
/-- Extended-real ADMM split objective `‖u‖² + I_{C₁}(z₁) + I_{C₂}(z₂) + I_{C₃}(z₃)` of `(9)`
(`\eqref{eq9}`). -/
noncomputable def guidanceSplitObj {N : ℕ} (uUb : ℝ)
    (u z₁ : Fin N → EuclideanSpace ℝ (Fin 2)) (z₂ : ℝ)
    (z₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) : EReal :=
  (controlEnergy u : EReal) + setIndicator (controlBoundSet N uUb) z₁ +
    setIndicator terminalVelYNonnegSet z₂ + setIndicator (orthoPairSet N) z₃
theorem guidanceSplitObj_def {N : ℕ} (uUb : ℝ) (u z₁ : Fin N → EuclideanSpace ℝ (Fin 2))
    (z₂ : ℝ) (z₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) :
    guidanceSplitObj uUb u z₁ z₂ z₃ =
      (controlEnergy u : EReal) + setIndicator (controlBoundSet N uUb) z₁ +
        setIndicator terminalVelYNonnegSet z₂ + setIndicator (orthoPairSet N) z₃ := rfl
/-- On `(z₁, z₂, z₃) ∈ C₁ × C₂ × C₃`, `guidanceSplitObj` reduces to `(controlEnergy u : EReal)`. -/
theorem guidanceSplitObj_eq_coe_of_mem {N : ℕ} {uUb : ℝ} (u : Fin N → EuclideanSpace ℝ (Fin 2))
    {z₁ : Fin N → EuclideanSpace ℝ (Fin 2)} (hz₁ : z₁ ∈ controlBoundSet N uUb)
    {z₂ : ℝ} (hz₂ : z₂ ∈ terminalVelYNonnegSet)
    {z₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))}
    (hz₃ : z₃ ∈ orthoPairSet N) :
    guidanceSplitObj uUb u z₁ z₂ z₃ = (controlEnergy u : EReal) := by
  simp [guidanceSplitObj_def, hz₁, hz₂, hz₃]
/-- **Optimality equivalence between ADMM split problem `(9)` and `(2)`**: `(u, z₁, z₂, z₃)` is a
constrained global minimizer of `(9)` iff `(z₁, z₂, z₃)` are the split copies of a global minimizer
`u` of `controlEnergy` over `IsFeasibleEq2Weak`. -/
theorem isMin_guidanceSplitObj_iff_isMin_controlEnergy {N : ℕ} (Δt : ℝ)
    (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf uUb : ℝ)
    (u z₁ : Fin N → EuclideanSpace ℝ (Fin 2)) (z₂ : ℝ)
    (z₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) :
    (IsFeasibleSplitEq9Weak Δt p₀ v₀ χ₀ ν₀ θf uUb u z₁ z₂ z₃ ∧
      ∀ (u' z₁' : Fin N → EuclideanSpace ℝ (Fin 2)) (z₂' : ℝ)
        (z₃' : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))),
        IsFeasibleSplitEq9Weak Δt p₀ v₀ χ₀ ν₀ θf uUb u' z₁' z₂' z₃' →
          guidanceSplitObj uUb u z₁ z₂ z₃ ≤ guidanceSplitObj uUb u' z₁' z₂' z₃') ↔
      (IsFeasibleSplitEq9Weak Δt p₀ v₀ χ₀ ν₀ θf uUb u z₁ z₂ z₃ ∧
        ∀ u' : Fin N → EuclideanSpace ℝ (Fin 2),
          IsFeasibleEq2Weak Δt p₀ v₀ χ₀ ν₀ θf uUb u' → controlEnergy u ≤ controlEnergy u') := by
  refine and_congr_right fun hfeas ↦ ⟨fun hmin u' hu' ↦ ?_, fun hmin u' z₁' z₂' z₃' hf' ↦ ?_⟩
  · obtain ⟨z₁', z₂', z₃', hf'⟩ :=
      (exists_isFeasibleSplitEq9Weak_iff_isFeasibleEq2Weak Δt p₀ v₀ χ₀ ν₀ θf uUb u').mpr hu'
    have hle := hmin u' z₁' z₂' z₃' hf'
    rwa [guidanceSplitObj_eq_coe_of_mem u hfeas.2.2.1 hfeas.2.2.2.2.1 hfeas.2.2.2.2.2.2,
      guidanceSplitObj_eq_coe_of_mem u' hf'.2.2.1 hf'.2.2.2.2.1 hf'.2.2.2.2.2.2,
      EReal.coe_le_coe_iff] at hle
  · rw [guidanceSplitObj_eq_coe_of_mem u hfeas.2.2.1 hfeas.2.2.2.2.1 hfeas.2.2.2.2.2.2,
      guidanceSplitObj_eq_coe_of_mem u' hf'.2.2.1 hf'.2.2.2.2.1 hf'.2.2.2.2.2.2,
      EReal.coe_le_coe_iff]
    exact hmin u' ((exists_isFeasibleSplitEq9Weak_iff_isFeasibleEq2Weak
      Δt p₀ v₀ χ₀ ν₀ θf uUb u').mp ⟨z₁', z₂', z₃', hf'⟩)

end SplitEq9Obj

/-! ### Stacked Euclidean ADMM carrier, operators `M, n, z, w`, and augmented Lagrangian `(10)` -/

section StackedOperatorsAndAugLag

/-- Block-row index type for the stacked ADMM operator `M = [A; I; P; G]` and vectors `n, z, w`
in `(10)` (`\eqref{eq10}`): terminal constraints (`Fin 3`), control-bound block (`Fin N × Fin 2`),
terminal vertical-velocity scalar (`Unit`), and the two `Fin N × Fin 2` halves `(u, l)` of the
stagewise orthogonality block. -/
abbrev AdmmRow (N : ℕ) : Type :=
  Fin 3 ⊕ (Fin N × Fin 2) ⊕ Unit ⊕ ((Fin N × Fin 2) ⊕ (Fin N × Fin 2))
/-- Linear equivalence stacking a 4-block tuple `(y₀, y₁, y₂, y₃)` into the single Euclidean space
`EuclideanSpace ℝ (AdmmRow N)` of `\eqref{eq10}`. -/
noncomputable def admmStackLinearEquiv (N : ℕ) :
    (EuclideanSpace ℝ (Fin 3) × (Fin N → EuclideanSpace ℝ (Fin 2)) × ℝ ×
      ((Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2)))) ≃ₗ[ℝ]
      EuclideanSpace ℝ (AdmmRow N) where
  toFun b := WithLp.toLp 2 fun r ↦ match r with
    | .inl i => b.1 i
    | .inr (.inl (t, j)) => b.2.1 t j
    | .inr (.inr (.inl ())) => b.2.2.1
    | .inr (.inr (.inr (.inl (t, j)))) => b.2.2.2.1 t j
    | .inr (.inr (.inr (.inr (t, j)))) => b.2.2.2.2 t j
  invFun y :=
    (WithLp.toLp 2 (fun i ↦ y (.inl i)),
      fun t ↦ WithLp.toLp 2 (fun j ↦ y (.inr (.inl (t, j)))),
      y (.inr (.inr (.inl ()))),
      (fun t ↦ WithLp.toLp 2 (fun j ↦ y (.inr (.inr (.inr (.inl (t, j)))))),
        fun t ↦ WithLp.toLp 2 (fun j ↦ y (.inr (.inr (.inr (.inr (t, j))))))))
  left_inv b := by rcases b with ⟨b0, b1, b2, b3a, b3b⟩; ext <;> rfl
  right_inv y := by ext r; rcases r with i | ⟨t, j⟩ | ⟨⟨⟩⟩ | ⟨⟨t, j⟩ | ⟨t, j⟩⟩ <;> rfl
  map_add' a b := by ext r; rcases r with i | ⟨t, j⟩ | ⟨⟨⟩⟩ | ⟨⟨t, j⟩ | ⟨t, j⟩⟩ <;> rfl
  map_smul' c b := by ext r; rcases r with i | ⟨t, j⟩ | ⟨⟨⟩⟩ | ⟨⟨t, j⟩ | ⟨t, j⟩⟩ <;> rfl
/-- Terminal-constraint block `y₀ : EuclideanSpace ℝ (Fin 3)` of a stacked ADMM vector `y`. -/
noncomputable def admmBlockTerm {N : ℕ} (y : EuclideanSpace ℝ (AdmmRow N)) :
    EuclideanSpace ℝ (Fin 3) := ((admmStackLinearEquiv N).symm y).1
/-- Control-bound block `y₁ : Fin N → EuclideanSpace ℝ (Fin 2)` of a stacked ADMM vector `y`. -/
noncomputable def admmBlockCtrl {N : ℕ} (y : EuclideanSpace ℝ (AdmmRow N)) :
    Fin N → EuclideanSpace ℝ (Fin 2) := ((admmStackLinearEquiv N).symm y).2.1
/-- Scalar vertical-velocity block `y₂ : ℝ` of a stacked ADMM vector `y`. -/
noncomputable def admmBlockVelY {N : ℕ} (y : EuclideanSpace ℝ (AdmmRow N)) : ℝ :=
  ((admmStackLinearEquiv N).symm y).2.2.1
/-- Stagewise `(u, l)` block `y₃` of a stacked ADMM vector `y`. -/
noncomputable def admmBlockLos {N : ℕ} (y : EuclideanSpace ℝ (AdmmRow N)) :
    (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2)) :=
  ((admmStackLinearEquiv N).symm y).2.2.2
@[simp] lemma admmBlockTerm_stack {N : ℕ} (y₀ : EuclideanSpace ℝ (Fin 3))
    (y₁ : Fin N → EuclideanSpace ℝ (Fin 2)) (y₂ : ℝ)
    (y₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) :
    admmBlockTerm (admmStackLinearEquiv N (y₀, y₁, y₂, y₃)) = y₀ := by simp [admmBlockTerm]
@[simp] lemma admmBlockCtrl_stack {N : ℕ} (y₀ : EuclideanSpace ℝ (Fin 3))
    (y₁ : Fin N → EuclideanSpace ℝ (Fin 2)) (y₂ : ℝ)
    (y₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) :
    admmBlockCtrl (admmStackLinearEquiv N (y₀, y₁, y₂, y₃)) = y₁ := by simp [admmBlockCtrl]
@[simp] lemma admmBlockVelY_stack {N : ℕ} (y₀ : EuclideanSpace ℝ (Fin 3))
    (y₁ : Fin N → EuclideanSpace ℝ (Fin 2)) (y₂ : ℝ)
    (y₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) :
    admmBlockVelY (admmStackLinearEquiv N (y₀, y₁, y₂, y₃)) = y₂ := by simp [admmBlockVelY]
@[simp] lemma admmBlockLos_stack {N : ℕ} (y₀ : EuclideanSpace ℝ (Fin 3))
    (y₁ : Fin N → EuclideanSpace ℝ (Fin 2)) (y₂ : ℝ)
    (y₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) :
    admmBlockLos (admmStackLinearEquiv N (y₀, y₁, y₂, y₃)) = y₃ := by simp [admmBlockLos]
@[simp] lemma admmStackLinearEquiv_blocks {N : ℕ} (y : EuclideanSpace ℝ (AdmmRow N)) :
    admmStackLinearEquiv N (admmBlockTerm y, admmBlockCtrl y, admmBlockVelY y, admmBlockLos y) =
      y := (admmStackLinearEquiv N).apply_symm_apply y
/-- Orthogonal squared-norm decomposition across the four ADMM blocks of `admmStackLinearEquiv`. -/
theorem norm_sq_admmStackLinearEquiv {N : ℕ} (b₀ : EuclideanSpace ℝ (Fin 3))
    (b₁ : Fin N → EuclideanSpace ℝ (Fin 2)) (b₂ : ℝ)
    (b₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) :
    ‖admmStackLinearEquiv N (b₀, b₁, b₂, b₃)‖ ^ 2 =
      ‖b₀‖ ^ 2 + controlEnergy b₁ + b₂ ^ 2 + ∑ t : Fin N, (‖b₃.1 t‖ ^ 2 + ‖b₃.2 t‖ ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fintype.sum_unique (ι := Unit)]
  have hb₀ : ‖b₀‖ ^ 2 = ∑ i : Fin 3, (b₀ i) ^ 2 := EuclideanSpace.real_norm_sq_eq b₀
  have hb₁ : controlEnergy b₁ = ∑ x : Fin N, ∑ y : Fin 2, (b₁ x y) ^ 2 :=
    (controlEnergy_def b₁).trans (Finset.sum_congr rfl fun t _ ↦ EuclideanSpace.real_norm_sq_eq _)
  have hb₃ : ∑ t : Fin N, (‖b₃.1 t‖ ^ 2 + ‖b₃.2 t‖ ^ 2) =
      (∑ x : Fin N, ∑ y : Fin 2, (b₃.1 x y) ^ 2) + ∑ x : Fin N, ∑ y : Fin 2, (b₃.2 x y) ^ 2 := by
    rw [Finset.sum_add_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun t _ ↦ EuclideanSpace.real_norm_sq_eq _
  rw [hb₀, hb₁, hb₃]; dsimp only [admmStackLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, WithLp.ofLp_toLp]; ring
/-- Stacked linear operator `M = [A; I; P; G]` in `(10)` (`\eqref{eq10}`). -/
noncomputable def stackedLinOp (N : ℕ) (Δt θf : ℝ) :
    EuclideanSpace ℝ (Fin N × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (AdmmRow N) :=
  (admmStackLinearEquiv N).toLinearMap.comp
    ((terminalLinOp N Δt θf).prod
      ((LinearMap.id).prod ((terminalVelYLinOp N Δt).prod (losStackLinOp N Δt))) ∘ₗ
      stackControlLinearEquiv.symm.toLinearMap)
/-- Block characterization of `OptimalGuidance.stackedLinOp` on `stackControlLinearEquiv u`. -/
theorem stackedLinOp_stackControlLinearEquiv {N : ℕ} (Δt θf : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) : stackedLinOp N Δt θf (stackControlLinearEquiv u) =
      admmStackLinearEquiv N
        (terminalLinOp N Δt θf u, u, terminalVelYLinOp N Δt u, losStackLinOp N Δt u) := by
  simp [stackedLinOp]
/-- Explicit matrix representation `M` of `OptimalGuidance.stackedLinOp` (`\eqref{eq10}`). -/
noncomputable def stackedMatrix (N : ℕ) (Δt θf : ℝ) : Matrix (AdmmRow N) (Fin N × Fin 2) ℝ :=
  Matrix.toEuclideanLin.symm (stackedLinOp N Δt θf)
theorem stackedMatrix_def (N : ℕ) (Δt θf : ℝ) :
    stackedMatrix N Δt θf = Matrix.toEuclideanLin.symm (stackedLinOp N Δt θf) := rfl
@[simp] lemma toEuclideanLin_stackedMatrix (N : ℕ) (Δt θf : ℝ) :
    Matrix.toEuclideanLin (stackedMatrix N Δt θf) = stackedLinOp N Δt θf :=
  Matrix.toEuclideanLin.apply_symm_apply _
/-- Matrix-vector product `stackedMatrix N Δt θf *ᵥ x.ofLp = (stackedLinOp N Δt θf x).ofLp`. -/
theorem stackedMatrix_mulVec {N : ℕ} (Δt θf : ℝ) (x : EuclideanSpace ℝ (Fin N × Fin 2)) :
    stackedMatrix N Δt θf *ᵥ x.ofLp = (stackedLinOp N Δt θf x).ofLp := by
  have h := Matrix.toLpLin_apply 2 2 (stackedMatrix N Δt θf) x
  rw [show Matrix.toLpLin 2 2 (stackedMatrix N Δt θf) = stackedLinOp N Δt θf from
    toEuclideanLin_stackedMatrix N Δt θf] at h; exact (congrArg WithLp.ofLp h).symm
/-- Stacked offset vector `n = [b; 0; q; h]` in `(10)` (`\eqref{eq10}`). -/
noncomputable def stackedOffset (N : ℕ) (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2))
    (θf : ℝ) : EuclideanSpace ℝ (AdmmRow N) :=
  admmStackLinearEquiv N
    (terminalConst N Δt p₀ v₀ χ₀ ν₀ θf, 0, terminalVelYConst v₀, losStackConst N Δt p₀ v₀ χ₀ ν₀)
theorem stackedOffset_def (N : ℕ) (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf : ℝ) :
    stackedOffset N Δt p₀ v₀ χ₀ ν₀ θf =
      admmStackLinearEquiv N (terminalConst N Δt p₀ v₀ χ₀ ν₀ θf, 0, terminalVelYConst v₀,
        losStackConst N Δt p₀ v₀ χ₀ ν₀) := rfl
/-- Lifted split primal vector `z = [0; z₁; z₂; z₃]` in `(10)` (`\eqref{eq10}`). -/
noncomputable def admmZLift {N : ℕ} (z₁ : Fin N → EuclideanSpace ℝ (Fin 2)) (z₂ : ℝ)
    (z₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (AdmmRow N) := admmStackLinearEquiv N (0, z₁, z₂, z₃)
theorem admmZLift_def {N : ℕ} (z₁ : Fin N → EuclideanSpace ℝ (Fin 2)) (z₂ : ℝ)
    (z₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) :
    admmZLift z₁ z₂ z₃ = admmStackLinearEquiv N (0, z₁, z₂, z₃) := rfl
/-- Lifted feasible set `\mathcal{C}` (`\eqref{eq10}`). -/
noncomputable def admmLiftedFeasibleSet (N : ℕ) (uUb : ℝ) : Set (EuclideanSpace ℝ (AdmmRow N)) :=
  (admmBlockCtrl ⁻¹' controlBoundSet N uUb) ∩
    (admmBlockVelY ⁻¹' terminalVelYNonnegSet) ∩ (admmBlockLos ⁻¹' orthoPairSet N)
theorem admmLiftedFeasibleSet_def (N : ℕ) (uUb : ℝ) : admmLiftedFeasibleSet N uUb =
    (admmBlockCtrl ⁻¹' controlBoundSet N uUb) ∩
      (admmBlockVelY ⁻¹' terminalVelYNonnegSet) ∩ (admmBlockLos ⁻¹' orthoPairSet N) := rfl
/-- Indicator of `\mathcal{C}` on `admmZLift` splits as `I_{C₁}(z₁) + I_{C₂}(z₂) + I_{C₃}(z₃)`. -/
theorem setIndicator_admmLiftedFeasibleSet_admmZLift {N : ℕ} (uUb : ℝ)
    (z₁ : Fin N → EuclideanSpace ℝ (Fin 2)) (z₂ : ℝ)
    (z₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) :
    setIndicator (admmLiftedFeasibleSet N uUb) (admmZLift z₁ z₂ z₃) =
      setIndicator (controlBoundSet N uUb) z₁ + setIndicator terminalVelYNonnegSet z₂ +
        setIndicator (orthoPairSet N) z₃ := by simp [admmLiftedFeasibleSet_def, admmZLift_def]
/-- Exact 4-block decomposition of `M u - n - z` in `\eqref{eq10}`. -/
theorem stackedLinOp_sub_stackedOffset_sub_admmZLift {N : ℕ} (Δt : ℝ)
    (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf : ℝ)
    (u z₁ : Fin N → EuclideanSpace ℝ (Fin 2)) (z₂ : ℝ)
    (z₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) :
    stackedLinOp N Δt θf (stackControlLinearEquiv u) -
        stackedOffset N Δt p₀ v₀ χ₀ ν₀ θf - admmZLift z₁ z₂ z₃ =
      admmStackLinearEquiv N
        (terminalLinOp N Δt θf u - terminalConst N Δt p₀ v₀ χ₀ ν₀ θf, u - z₁,
          terminalVelYLinOp N Δt u - terminalVelYConst v₀ - z₂,
          losStackLinOp N Δt u - losStackConst N Δt p₀ v₀ χ₀ ν₀ - z₃) := by
  rw [stackedLinOp_stackControlLinearEquiv, stackedOffset_def, admmZLift_def, ← map_sub, ← map_sub]
  congr 1; ext <;> simp
/-- Scaled-form ADMM augmented Lagrangian `L_ρ(u, z, w)` (`\eqref{eq10}`). -/
noncomputable def guidanceAugLag {N : ℕ} (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2))
    (θf uUb ρ : ℝ) (u z₁ : Fin N → EuclideanSpace ℝ (Fin 2)) (z₂ : ℝ)
    (z₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2)))
    (w : EuclideanSpace ℝ (AdmmRow N)) : EReal :=
  (controlEnergy u : EReal) + setIndicator (admmLiftedFeasibleSet N uUb) (admmZLift z₁ z₂ z₃) +
    (((ρ / 2) * ‖stackedLinOp N Δt θf (stackControlLinearEquiv u) -
      stackedOffset N Δt p₀ v₀ χ₀ ν₀ θf - admmZLift z₁ z₂ z₃ + w‖ ^ 2 : ℝ) : EReal)
theorem guidanceAugLag_def {N : ℕ} (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2))
    (θf uUb ρ : ℝ) (u z₁ : Fin N → EuclideanSpace ℝ (Fin 2)) (z₂ : ℝ)
    (z₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2)))
    (w : EuclideanSpace ℝ (AdmmRow N)) :
    guidanceAugLag Δt p₀ v₀ χ₀ ν₀ θf uUb ρ u z₁ z₂ z₃ w =
      (controlEnergy u : EReal) + setIndicator (admmLiftedFeasibleSet N uUb) (admmZLift z₁ z₂ z₃) +
        (((ρ / 2) * ‖stackedLinOp N Δt θf (stackControlLinearEquiv u) -
          stackedOffset N Δt p₀ v₀ χ₀ ν₀ θf - admmZLift z₁ z₂ z₃ + w‖ ^ 2 : ℝ) : EReal) := rfl

end StackedOperatorsAndAugLag

/-! ### ADMM subproblems `(11)`–`(17)` and primal/dual residuals `(30)` -/

section AdmmHelpers

private lemma norm_sq_euclid_eq_dot {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = dotProduct x.ofLp x.ofLp := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
private lemma dot_add_self {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    dotProduct (u + v) (u + v) = dotProduct u u + 2 * dotProduct u v + dotProduct v v := by
  simp only [dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma dot_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (u : m → ℝ) (v : n → ℝ) : dotProduct (Aᵀ *ᵥ u) v = dotProduct u (A *ᵥ v) := by
  rw [mulVec_transpose, dotProduct_mulVec]
private lemma setIndicator_eq_zero_or_top {E : Type*} (C : Set E) (x : E) :
    setIndicator C x = 0 ∨ setIndicator C x = ⊤ := by
  by_cases hx : x ∈ C; · exact Or.inl (setIndicator_of_mem hx)
  · exact Or.inr (setIndicator_of_notMem hx)
private lemma ereal_decouple_aux (c0 cA c1 c2 c3 : ℝ) {i1 i2 i3 : EReal}
    (h1 : i1 = 0 ∨ i1 = ⊤) (h2 : i2 = 0 ∨ i2 = ⊤) (h3 : i3 = 0 ∨ i3 = ⊤) :
    (c0 : EReal) + (i1 + i2 + i3) + ((cA + c1 + c2 + c3 : ℝ) : EReal) =
      ((c0 + cA : ℝ) : EReal) + (i1 + (c1 : EReal)) + (i2 + (c2 : EReal)) +
        (i3 + (c3 : EReal)) := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
  · simp only [add_zero, zero_add, ← EReal.coe_add]; congr 1; ring
  all_goals simp [← EReal.coe_add]
/-- Time-invariant normal-equation matrix `I + (ρ / 2) Mᵀ M` (`\eqref{eq11}`). -/
noncomputable def admmNormalMatrix (N : ℕ) (Δt θf ρ : ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  1 + (ρ / 2) • ((stackedMatrix N Δt θf)ᵀ * stackedMatrix N Δt θf)
theorem admmNormalMatrix_def (N : ℕ) (Δt θf ρ : ℝ) : admmNormalMatrix N Δt θf ρ =
    1 + (ρ / 2) • ((stackedMatrix N Δt θf)ᵀ * stackedMatrix N Δt θf) := rfl
/-- Symmetry (`Matrix.IsHermitian`) of `admmNormalMatrix N Δt θf ρ`. -/
theorem admmNormalMatrix_isHermitian (N : ℕ) (Δt θf ρ : ℝ) :
    (admmNormalMatrix N Δt θf ρ).IsHermitian := by
  rw [admmNormalMatrix_def, IsHermitian, conjTranspose_add, conjTranspose_one,
    conjTranspose_eq_transpose_of_trivial, transpose_smul, transpose_mul, transpose_transpose]
/-- Strict positive-definiteness of `I + (ρ / 2) Mᵀ M` for every `0 ≤ ρ`, guaranteeing
invertibility of the `u`-update matrix without additional rank assumptions on `M`. -/
theorem admmNormalMatrix_posDef (N : ℕ) (Δt θf : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (admmNormalMatrix N Δt θf ρ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨admmNormalMatrix_isHermitian N Δt θf ρ, fun x hx ↦ ?_⟩
  let M := stackedMatrix N Δt θf
  rw [star_trivial, admmNormalMatrix_def, add_mulVec, one_mulVec, smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, dotProduct_comm x (Mᵀ *ᵥ (M *ᵥ x)),
    dot_transpose_mulVec]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have hx_pos : 0 < dotProduct x x := lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i))
  have hM_nn : 0 ≤ dotProduct (M *ᵥ x) (M *ᵥ x) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  nlinarith [div_nonneg hρ zero_le_two]
/-- Invertibility (`IsUnit`) of `admmNormalMatrix N Δt θf ρ` for every `0 ≤ ρ`. -/
theorem isUnit_admmNormalMatrix (N : ℕ) (Δt θf : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsUnit (admmNormalMatrix N Δt θf ρ) := (admmNormalMatrix_posDef N Δt θf hρ).isUnit

section USubproblemDefs

variable {N : ℕ} (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf ρ : ℝ)
/-- Closed-form stacked `u`-update `(ρ / 2) (I + (ρ / 2) Mᵀ M)⁻¹ Mᵀ (n + z - w)` in
`EuclideanSpace ℝ (Fin N × Fin 2)` (`\eqref{eq11}`). -/
noncomputable def admmUUpdateVec (z w : EuclideanSpace ℝ (AdmmRow N)) :
    EuclideanSpace ℝ (Fin N × Fin 2) :=
  (ρ / 2) • WithLp.toLp 2 ((admmNormalMatrix N Δt θf ρ)⁻¹ *ᵥ
    ((stackedMatrix N Δt θf)ᵀ *ᵥ (stackedOffset N Δt p₀ v₀ χ₀ ν₀ θf + z - w).ofLp))
theorem admmUUpdateVec_def (z w : EuclideanSpace ℝ (AdmmRow N)) :
    admmUUpdateVec Δt p₀ v₀ χ₀ ν₀ θf ρ z w =
      (ρ / 2) • WithLp.toLp 2 ((admmNormalMatrix N Δt θf ρ)⁻¹ *ᵥ
        ((stackedMatrix N Δt θf)ᵀ *ᵥ (stackedOffset N Δt p₀ v₀ χ₀ ν₀ θf + z - w).ofLp)) := rfl
/-- Trajectory-valued ADMM `u`-update `Fin N → EuclideanSpace ℝ (Fin 2)` unstacked from
`OptimalGuidance.admmUUpdateVec` (`\eqref{eq11}`). -/
noncomputable def admmUUpdate (z w : EuclideanSpace ℝ (AdmmRow N)) :
    Fin N → EuclideanSpace ℝ (Fin 2) :=
  stackControlLinearEquiv.symm (admmUUpdateVec Δt p₀ v₀ χ₀ ν₀ θf ρ z w)
theorem admmUUpdate_def (z w : EuclideanSpace ℝ (AdmmRow N)) :
    admmUUpdate Δt p₀ v₀ χ₀ ν₀ θf ρ z w =
      stackControlLinearEquiv.symm (admmUUpdateVec Δt p₀ v₀ χ₀ ν₀ θf ρ z w) := rfl
@[simp] lemma stackControlLinearEquiv_admmUUpdate (z w : EuclideanSpace ℝ (AdmmRow N)) :
    stackControlLinearEquiv (admmUUpdate Δt p₀ v₀ χ₀ ν₀ θf ρ z w) =
      admmUUpdateVec Δt p₀ v₀ χ₀ ν₀ θf ρ z w := stackControlLinearEquiv.apply_symm_apply _
/-- Real-valued multi-objective weighted least-squares objective
`‖u‖² + (ρ / 2) ‖M u - n - z + w‖²` of the `u`-update `(11)` (`\eqref{eq11}`). -/
noncomputable def uSubproblemObj (z w : EuclideanSpace ℝ (AdmmRow N))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  controlEnergy u + (ρ / 2) * ‖stackedLinOp N Δt θf (stackControlLinearEquiv u) -
    stackedOffset N Δt p₀ v₀ χ₀ ν₀ θf - z + w‖ ^ 2
theorem uSubproblemObj_def (z w : EuclideanSpace ℝ (AdmmRow N))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    uSubproblemObj Δt p₀ v₀ χ₀ ν₀ θf ρ z w u =
      controlEnergy u + (ρ / 2) * ‖stackedLinOp N Δt θf (stackControlLinearEquiv u) -
        stackedOffset N Δt p₀ v₀ χ₀ ν₀ θf - z + w‖ ^ 2 := rfl

end USubproblemDefs

section USubproblemOpt

variable {N : ℕ} (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf : ℝ)
/-- Normal equation `(I + (ρ / 2) Mᵀ M) u^{(k+1)} = (ρ / 2) Mᵀ (n + z - w)` satisfied by
`admmUUpdateVec` for `0 ≤ ρ`. -/
theorem admmNormalMatrix_mulVec_admmUUpdateVec {ρ : ℝ} (hρ : 0 ≤ ρ)
    (z w : EuclideanSpace ℝ (AdmmRow N)) :
    admmNormalMatrix N Δt θf ρ *ᵥ (admmUUpdateVec Δt p₀ v₀ χ₀ ν₀ θf ρ z w).ofLp =
      (ρ / 2) • ((stackedMatrix N Δt θf)ᵀ *ᵥ
        (stackedOffset N Δt p₀ v₀ χ₀ ν₀ θf + z - w).ofLp) := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_admmNormalMatrix N Δt θf hρ)
  rw [admmUUpdateVec_def, WithLp.ofLp_smul, WithLp.ofLp_toLp, mulVec_smul, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hu, one_mulVec]
/-- Exact quadratic excess identity around `admmUUpdate` for `0 ≤ ρ`:
`uSubproblemObj u - uSubproblemObj uStar = (u - uStar)ᵀ (I + (ρ / 2) Mᵀ M) (u - uStar)`. -/
theorem uSubproblemObj_sub_admmUUpdate {ρ : ℝ} (hρ : 0 ≤ ρ)
    (z w : EuclideanSpace ℝ (AdmmRow N)) (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    let uStar := admmUUpdate Δt p₀ v₀ χ₀ ν₀ θf ρ z w
    let δ := (stackControlLinearEquiv (u - uStar)).ofLp
    uSubproblemObj Δt p₀ v₀ χ₀ ν₀ θf ρ z w u - uSubproblemObj Δt p₀ v₀ χ₀ ν₀ θf ρ z w uStar =
      dotProduct δ (admmNormalMatrix N Δt θf ρ *ᵥ δ) := by
  intro uStar δ; let M := stackedMatrix N Δt θf
  let d := stackedOffset N Δt p₀ v₀ χ₀ ν₀ θf + z - w
  let xStar := admmUUpdateVec Δt p₀ v₀ χ₀ ν₀ θf ρ z w
  have hx : (stackControlLinearEquiv u).ofLp = xStar.ofLp + δ := by
    dsimp only [δ, xStar]; rw [map_sub, stackControlLinearEquiv_admmUUpdate, WithLp.ofLp_sub]; abel
  have hshift : ∀ v : Fin N → EuclideanSpace ℝ (Fin 2),
      stackedLinOp N Δt θf (stackControlLinearEquiv v) -
        stackedOffset N Δt p₀ v₀ χ₀ ν₀ θf - z + w =
        stackedLinOp N Δt θf (stackControlLinearEquiv v) - d := fun v ↦ by dsimp only [d]; abel
  have hMu : (stackedLinOp N Δt θf (stackControlLinearEquiv u) - d).ofLp =
      (M *ᵥ xStar.ofLp - d.ofLp) + M *ᵥ δ := by
    rw [WithLp.ofLp_sub, ← stackedMatrix_mulVec, hx, mulVec_add]; dsimp only [M]; abel
  have hMuStar : (stackedLinOp N Δt θf (stackControlLinearEquiv uStar) - d).ofLp =
      M *ᵥ xStar.ofLp - d.ofLp := by
    rw [WithLp.ofLp_sub, ← stackedMatrix_mulVec, stackControlLinearEquiv_admmUUpdate]
  have hnorm_eq := admmNormalMatrix_mulVec_admmUUpdateVec Δt p₀ v₀ χ₀ ν₀ θf hρ z w
  rw [admmNormalMatrix_def, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec] at hnorm_eq
  have hlin :
      dotProduct xStar.ofLp δ + (ρ / 2) * dotProduct (M *ᵥ xStar.ofLp - d.ofLp) (M *ᵥ δ) = 0 := by
    have hgrad : xStar.ofLp + (ρ / 2) • (Mᵀ *ᵥ (M *ᵥ xStar.ofLp - d.ofLp)) = 0 := by
      ext i; have hi := congr_fun hnorm_eq i
      simp only [M, d, xStar, Pi.add_apply, Pi.smul_apply, mulVec_sub, Pi.sub_apply, smul_eq_mul,
        Pi.zero_apply] at hi ⊢; linarith
    simpa only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct,
      dot_transpose_mulVec] using congrArg (fun v ↦ dotProduct v δ) hgrad
  have hquad : dotProduct δ (admmNormalMatrix N Δt θf ρ *ᵥ δ) =
      dotProduct δ δ + (ρ / 2) * dotProduct (M *ᵥ δ) (M *ᵥ δ) := by
    rw [admmNormalMatrix_def, add_mulVec, one_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, dotProduct_comm δ (Mᵀ *ᵥ (M *ᵥ δ)),
      dot_transpose_mulVec]
  rw [uSubproblemObj_def, uSubproblemObj_def, hshift, hshift,
    controlEnergy_eq_norm_sq_stackControlLinearEquiv,
    controlEnergy_eq_norm_sq_stackControlLinearEquiv, norm_sq_euclid_eq_dot, norm_sq_euclid_eq_dot,
    norm_sq_euclid_eq_dot, norm_sq_euclid_eq_dot, hx, hMu, hMuStar,
    stackControlLinearEquiv_admmUUpdate, dot_add_self, dot_add_self, hquad]; linarith
/-- **Unique global optimality of `admmUUpdate` for the least-squares `u`-subproblem `(11)`**:
for every `0 ≤ ρ`, `u'` globally minimizes `uSubproblemObj` iff `u' = admmUUpdate ...`. -/
theorem isMin_uSubproblem_iff_eq_admmUUpdate {ρ : ℝ} (hρ : 0 ≤ ρ)
    (z w : EuclideanSpace ℝ (AdmmRow N)) (u' : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (∀ u, uSubproblemObj Δt p₀ v₀ χ₀ ν₀ θf ρ z w u' ≤ uSubproblemObj Δt p₀ v₀ χ₀ ν₀ θf ρ z w u) ↔
      u' = admmUUpdate Δt p₀ v₀ χ₀ ν₀ θf ρ z w := by
  let uStar := admmUUpdate Δt p₀ v₀ χ₀ ν₀ θf ρ z w
  have hpos := admmNormalMatrix_posDef N Δt θf hρ
  refine ⟨fun hmin ↦ ?_, fun heq u ↦ ?_⟩
  · have hle := hmin uStar; have hex := uSubproblemObj_sub_admmUUpdate Δt p₀ v₀ χ₀ ν₀ θf hρ z w u'
    by_contra hne
    have hδ : (stackControlLinearEquiv (u' - uStar)).ofLp ≠ 0 := fun h0 ↦
      hne (sub_eq_zero.mp (stackControlLinearEquiv.map_eq_zero_iff.mp (WithLp.ofLp_injective 2 h0)))
    have hgt := hpos.dotProduct_mulVec_pos hδ; rw [star_trivial] at hgt; linarith
  · rw [heq]; have hex := uSubproblemObj_sub_admmUUpdate Δt p₀ v₀ χ₀ ν₀ θf hρ z w u
    by_cases hu : u = uStar; · exact hu ▸ le_rfl
    · have hδ : (stackControlLinearEquiv (u - uStar)).ofLp ≠ 0 := fun h0 ↦ hu (sub_eq_zero.mp
        (stackControlLinearEquiv.map_eq_zero_iff.mp (WithLp.ofLp_injective 2 h0)))
      have hgt := hpos.dotProduct_mulVec_pos hδ; rw [star_trivial] at hgt; linarith

end USubproblemOpt

/-- On feasible split variables `z = [0; z₁; z₂; z₃] ∈ C`, `admmUUpdate` is the unique global
minimizer of the extended-real augmented Lagrangian `guidanceAugLag` `(10)` with respect to `u`. -/
theorem isMin_guidanceAugLag_u_iff_eq_admmUUpdate {N : ℕ} (Δt : ℝ)
    (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf uUb : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {z₁ : Fin N → EuclideanSpace ℝ (Fin 2)} (hz₁ : z₁ ∈ controlBoundSet N uUb)
    {z₂ : ℝ} (hz₂ : z₂ ∈ terminalVelYNonnegSet)
    {z₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))}
    (hz₃ : z₃ ∈ orthoPairSet N) (w : EuclideanSpace ℝ (AdmmRow N))
    (u' : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (∀ u, guidanceAugLag Δt p₀ v₀ χ₀ ν₀ θf uUb ρ u' z₁ z₂ z₃ w ≤
      guidanceAugLag Δt p₀ v₀ χ₀ ν₀ θf uUb ρ u z₁ z₂ z₃ w) ↔
      u' = admmUUpdate Δt p₀ v₀ χ₀ ν₀ θf ρ (admmZLift z₁ z₂ z₃) w := by
  have heq : ∀ u, guidanceAugLag Δt p₀ v₀ χ₀ ν₀ θf uUb ρ u z₁ z₂ z₃ w =
      (uSubproblemObj Δt p₀ v₀ χ₀ ν₀ θf ρ (admmZLift z₁ z₂ z₃) w u : EReal) := fun u ↦ by
    rw [guidanceAugLag_def, setIndicator_admmLiftedFeasibleSet_admmZLift,
      setIndicator_of_mem hz₁, setIndicator_of_mem hz₂, setIndicator_of_mem hz₃,
      add_zero, add_zero, add_zero, ← EReal.coe_add, uSubproblemObj_def]
  simp only [heq, EReal.coe_le_coe_iff]
  exact isMin_uSubproblem_iff_eq_admmUUpdate Δt p₀ v₀ χ₀ ν₀ θf hρ (admmZLift z₁ z₂ z₃) w u'
/-- Stagewise Euclidean closed-ball projection `\Pi_{\mathcal{C}_1}` onto `controlBoundSet N uUb`
(`\eqref{eq12}`, `\eqref{eq16}`), built from `TauCeti.projClosedBall`. -/
noncomputable def projControlBound {N : ℕ} (uUb : ℝ)
    (v : Fin N → EuclideanSpace ℝ (Fin 2)) (t : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  TauCeti.projClosedBall 0 uUb (v t)
theorem projControlBound_def {N : ℕ} (uUb : ℝ) (v : Fin N → EuclideanSpace ℝ (Fin 2)) :
    projControlBound uUb v = fun t ↦ TauCeti.projClosedBall 0 uUb (v t) := rfl
/-- Closed-form piecewise shrinkage formula `\eqref{eq16}` for `\Pi_{\mathcal{C}_1}`. -/
theorem projControlBound_eq_piecewise {N : ℕ} (uUb : ℝ)
    (v : Fin N → EuclideanSpace ℝ (Fin 2)) (t : Fin N) :
    projControlBound uUb v t = if ‖v t‖ ≤ uUb then v t else (uUb / ‖v t‖) • v t := by
  rw [projControlBound, TauCeti.projClosedBall_def, sub_zero, zero_add]
/-- Range membership `projControlBound uUb v ∈ controlBoundSet N uUb` for `0 ≤ uUb`. -/
theorem projControlBound_mem_controlBoundSet {N : ℕ} {uUb : ℝ} (hu : 0 ≤ uUb)
    (v : Fin N → EuclideanSpace ℝ (Fin 2)) : projControlBound uUb v ∈ controlBoundSet N uUb :=
  fun t ↦ by simpa [projControlBound] using
    TauCeti.norm_projClosedBall_sub_le (c := (0 : EuclideanSpace ℝ (Fin 2))) hu (v t)
/-- Fixed-point characterization of `projControlBound` for `0 ≤ uUb`. -/
theorem projControlBound_eq_self_iff {N : ℕ} {uUb : ℝ} (hu : 0 ≤ uUb)
    {v : Fin N → EuclideanSpace ℝ (Fin 2)} :
    projControlBound uUb v = v ↔ v ∈ controlBoundSet N uUb :=
  ⟨fun h ↦ h ▸ projControlBound_mem_controlBoundSet hu v,
    fun hv ↦ funext fun t ↦ TauCeti.projClosedBall_of_norm_sub_le (by simpa using hv t)⟩
/-- Extended-real `z₁`-subproblem objective `I_{C₁}(z₁) + (ρ / 2) ∑_t ‖q_t - z_{1,t}‖²`. -/
noncomputable def z1SubproblemObj {N : ℕ} (uUb ρ : ℝ) (q z₁ : Fin N → EuclideanSpace ℝ (Fin 2)) :
    EReal :=
  setIndicator (controlBoundSet N uUb) z₁ + (((ρ / 2) * controlEnergy (q - z₁) : ℝ) : EReal)
theorem z1SubproblemObj_def {N : ℕ} (uUb ρ : ℝ) (q z₁ : Fin N → EuclideanSpace ℝ (Fin 2)) :
    z1SubproblemObj uUb ρ q z₁ = setIndicator (controlBoundSet N uUb) z₁ +
      (((ρ / 2) * controlEnergy (q - z₁) : ℝ) : EReal) := rfl
/-- **Unique global optimality of `projControlBound` for the `z₁`-subproblem `(12)`**: for
`0 ≤ uUb` and `0 < ρ`, `z₁'` globally minimizes `z1SubproblemObj uUb ρ q` iff
`z₁' = projControlBound uUb q`. -/
theorem isMin_z1Subproblem_iff_eq_projControlBound {N : ℕ} {uUb ρ : ℝ}
    (hu : 0 ≤ uUb) (hρ : 0 < ρ) (q z₁' : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (∀ z₁, z1SubproblemObj uUb ρ q z₁' ≤ z1SubproblemObj uUb ρ q z₁) ↔
      z₁' = projControlBound uUb q := by
  let p := projControlBound uUb q
  have hp_mem : p ∈ controlBoundSet N uUb := projControlBound_mem_controlBoundSet hu q
  have hpyth : ∀ z₁ ∈ controlBoundSet N uUb,
      controlEnergy (p - z₁) + controlEnergy (q - p) ≤ controlEnergy (q - z₁) := fun z₁ hz₁ ↦ by
    rw [controlEnergy_def, controlEnergy_def, controlEnergy_def, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ ↦ by
      simpa [p, projControlBound] using
        TauCeti.norm_projClosedBall_sub_sq_add_norm_sq_le 0 uUb (q t)
          (show z₁ t ∈ Metric.closedBall 0 uUb by simpa using hz₁ t)
  refine ⟨fun hmin ↦ ?_, fun heq z₁ ↦ ?_⟩
  · have hle_p := hmin p
    have hz₁'_mem : z₁' ∈ controlBoundSet N uUb := by
      by_contra hnot
      rw [z1SubproblemObj_def, setIndicator_of_notMem hnot, EReal.top_add_coe, z1SubproblemObj_def,
        setIndicator_of_mem hp_mem, zero_add, top_le_iff] at hle_p
      exact EReal.coe_ne_top _ hle_p
    rw [z1SubproblemObj_def, setIndicator_of_mem hz₁'_mem, zero_add, z1SubproblemObj_def,
      setIndicator_of_mem hp_mem, zero_add, EReal.coe_le_coe_iff] at hle_p
    have hzero : controlEnergy (p - z₁') = 0 := by
      nlinarith [hpyth z₁' hz₁'_mem, controlEnergy_nonneg (p - z₁')]
    exact (sub_eq_zero.mp ((controlEnergy_eq_zero_iff (p - z₁')).mp hzero)).symm
  · rw [heq]; by_cases hz₁ : z₁ ∈ controlBoundSet N uUb
    · rw [z1SubproblemObj_def, setIndicator_of_mem hp_mem, zero_add, z1SubproblemObj_def,
        setIndicator_of_mem hz₁, zero_add, EReal.coe_le_coe_iff]
      nlinarith [hpyth z₁ hz₁, controlEnergy_nonneg (p - z₁)]
    · rw [z1SubproblemObj_def, z1SubproblemObj_def, setIndicator_of_notMem hz₁, EReal.top_add_coe]
      exact le_top
/-- Nonnegative-part projection `(x)_+ = max 0 x` onto `\mathcal{C}_2 = [0, ∞)` (`\eqref{eq17}`). -/
def projNonnegPart (x : ℝ) : ℝ := max 0 x
theorem projNonnegPart_def (x : ℝ) : projNonnegPart x = max 0 x := rfl
@[simp] lemma projNonnegPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : projNonnegPart x = x :=
  max_eq_right hx
@[simp] lemma projNonnegPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : projNonnegPart x = 0 := max_eq_left hx
/-- Range membership `projNonnegPart x ∈ terminalVelYNonnegSet`. -/
theorem projNonnegPart_mem_terminalVelYNonnegSet (x : ℝ) :
    projNonnegPart x ∈ terminalVelYNonnegSet := le_max_left 0 x
/-- Fixed-point characterization of `projNonnegPart`. -/
theorem projNonnegPart_eq_self_iff {x : ℝ} : projNonnegPart x = x ↔ x ∈ terminalVelYNonnegSet :=
  ⟨fun h ↦ h ▸ projNonnegPart_mem_terminalVelYNonnegSet x, projNonnegPart_of_nonneg⟩
/-- Extended-real `z₂`-subproblem objective `I_{C₂}(z₂) + (ρ / 2) (q - z₂)²` (`\eqref{eq13}`). -/
noncomputable def z2SubproblemObj (ρ q z₂ : ℝ) : EReal :=
  setIndicator terminalVelYNonnegSet z₂ + (((ρ / 2) * (q - z₂) ^ 2 : ℝ) : EReal)
theorem z2SubproblemObj_def (ρ q z₂ : ℝ) : z2SubproblemObj ρ q z₂ =
    setIndicator terminalVelYNonnegSet z₂ + (((ρ / 2) * (q - z₂) ^ 2 : ℝ) : EReal) := rfl
/-- **Unique global optimality of `projNonnegPart` for the `z₂`-subproblem `(13)`**: for `0 < ρ`,
`z₂'` globally minimizes `z2SubproblemObj ρ q` iff `z₂' = projNonnegPart q`. -/
theorem isMin_z2Subproblem_iff_eq_projNonnegPart {ρ : ℝ} (hρ : 0 < ρ) (q z₂' : ℝ) :
    (∀ z₂, z2SubproblemObj ρ q z₂' ≤ z2SubproblemObj ρ q z₂) ↔ z₂' = projNonnegPart q := by
  let p := projNonnegPart q
  have hp_mem : p ∈ terminalVelYNonnegSet := projNonnegPart_mem_terminalVelYNonnegSet q
  have hpyth : ∀ z₂ ∈ terminalVelYNonnegSet, (p - z₂) ^ 2 + (q - p) ^ 2 ≤ (q - z₂) ^ 2 := by
    intro z₂ hz₂; rw [mem_terminalVelYNonnegSet_iff] at hz₂; by_cases hq : 0 ≤ q
    · rw [show p = q from projNonnegPart_of_nonneg hq]; nlinarith
    · rw [show p = 0 from projNonnegPart_of_nonpos (le_of_not_ge hq)]; nlinarith
  refine ⟨fun hmin ↦ ?_, fun heq z₂ ↦ ?_⟩
  · have hle_p := hmin p
    have hz₂'_mem : z₂' ∈ terminalVelYNonnegSet := by
      by_contra hnot
      rw [z2SubproblemObj_def, setIndicator_of_notMem hnot, EReal.top_add_coe, z2SubproblemObj_def,
        setIndicator_of_mem hp_mem, zero_add, top_le_iff] at hle_p
      exact EReal.coe_ne_top _ hle_p
    rw [z2SubproblemObj_def, setIndicator_of_mem hz₂'_mem, zero_add, z2SubproblemObj_def,
      setIndicator_of_mem hp_mem, zero_add, EReal.coe_le_coe_iff] at hle_p
    have hsq : (p - z₂') ^ 2 = 0 := by nlinarith [hpyth z₂' hz₂'_mem, sq_nonneg (p - z₂')]
    linarith [sq_eq_zero_iff.mp hsq]
  · rw [heq]; by_cases hz₂ : z₂ ∈ terminalVelYNonnegSet
    · rw [z2SubproblemObj_def, setIndicator_of_mem hp_mem, zero_add, z2SubproblemObj_def,
        setIndicator_of_mem hz₂, zero_add, EReal.coe_le_coe_iff]
      nlinarith [hpyth z₂ hz₂, sq_nonneg (p - z₂)]
    · rw [z2SubproblemObj_def, z2SubproblemObj_def, setIndicator_of_notMem hz₂, EReal.top_add_coe]
      exact le_top
/-- Extended-real `z₃`-subproblem objective (`\eqref{eq14}`, `η = G u^{(k+1)} - h + w_3^{(k)}`). -/
noncomputable def z3SubproblemObj {N : ℕ} (ρ : ℝ)
    (η z₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) : EReal :=
  setIndicator (orthoPairSet N) z₃ +
    (((ρ / 2) * ∑ t : Fin N, (‖η.1 t - z₃.1 t‖ ^ 2 + ‖η.2 t - z₃.2 t‖ ^ 2) : ℝ) : EReal)
theorem z3SubproblemObj_def {N : ℕ} (ρ : ℝ)
    (η z₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) :
    z3SubproblemObj ρ η z₃ = setIndicator (orthoPairSet N) z₃ +
      (((ρ / 2) * ∑ t : Fin N, (‖η.1 t - z₃.1 t‖ ^ 2 + ‖η.2 t - z₃.2 t‖ ^ 2) : ℝ) : EReal) := rfl
/-- **Decoupling of `guidanceAugLag` `(10)` into the `(12)`, `(13)`, `(14)` `z`-subproblems**:
for fixed `u` and `w = (w₀, w₁, w₂, w₃)`, `L_ρ(u, z₁, z₂, z₃, w)` equals the `z`-independent term
`‖u‖² + (ρ / 2) ‖A u - b + w₀‖²` plus the sum of `z1SubproblemObj`, `z2SubproblemObj`, and
`z3SubproblemObj`. -/
theorem guidanceAugLag_eq_sum_subproblems {N : ℕ} (Δt : ℝ)
    (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf uUb ρ : ℝ)
    (u z₁ : Fin N → EuclideanSpace ℝ (Fin 2)) (z₂ : ℝ)
    (z₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2)))
    (w : EuclideanSpace ℝ (AdmmRow N)) :
    guidanceAugLag Δt p₀ v₀ χ₀ ν₀ θf uUb ρ u z₁ z₂ z₃ w =
      ((controlEnergy u + (ρ / 2) * ‖terminalLinOp N Δt θf u -
          terminalConst N Δt p₀ v₀ χ₀ ν₀ θf + admmBlockTerm w‖ ^ 2 : ℝ) : EReal) +
        z1SubproblemObj uUb ρ (u + admmBlockCtrl w) z₁ +
        z2SubproblemObj ρ
          (terminalVelYLinOp N Δt u - terminalVelYConst v₀ + admmBlockVelY w) z₂ +
        z3SubproblemObj ρ
          (losStackLinOp N Δt u - losStackConst N Δt p₀ v₀ χ₀ ν₀ + admmBlockLos w) z₃ := by
  have hw := (admmStackLinearEquiv_blocks w).symm
  have hstack :
      stackedLinOp N Δt θf (stackControlLinearEquiv u) -
          stackedOffset N Δt p₀ v₀ χ₀ ν₀ θf - admmZLift z₁ z₂ z₃ + w =
        admmStackLinearEquiv N
          (terminalLinOp N Δt θf u - terminalConst N Δt p₀ v₀ χ₀ ν₀ θf + admmBlockTerm w,
            (u + admmBlockCtrl w) - z₁,
            (terminalVelYLinOp N Δt u - terminalVelYConst v₀ + admmBlockVelY w) - z₂,
            (losStackLinOp N Δt u - losStackConst N Δt p₀ v₀ χ₀ ν₀ + admmBlockLos w) - z₃) := by
    conv_lhs => rw [hw]
    rw [stackedLinOp_sub_stackedOffset_sub_admmZLift, ← map_add,
      Prod.mk_add_mk, Prod.mk_add_mk, Prod.mk_add_mk]
    exact congrArg (admmStackLinearEquiv N) (Prod.ext rfl (Prod.ext (sub_add_eq_add_sub _ _ _)
      (Prod.ext (sub_add_eq_add_sub _ _ _) (sub_add_eq_add_sub _ _ _))))
  set η := losStackLinOp N Δt u - losStackConst N Δt p₀ v₀ χ₀ ν₀ + admmBlockLos w
  have hlos_sum : (∑ t : Fin N, (‖(η - z₃).1 t‖ ^ 2 + ‖(η - z₃).2 t‖ ^ 2)) =
      ∑ t : Fin N, (‖η.1 t - z₃.1 t‖ ^ 2 + ‖η.2 t - z₃.2 t‖ ^ 2) := rfl
  rw [guidanceAugLag_def, setIndicator_admmLiftedFeasibleSet_admmZLift, hstack,
    norm_sq_admmStackLinearEquiv, hlos_sum, z1SubproblemObj_def, z2SubproblemObj_def,
    z3SubproblemObj_def]
  have hmul :
      (ρ / 2) * (‖terminalLinOp N Δt θf u - terminalConst N Δt p₀ v₀ χ₀ ν₀ θf +
          admmBlockTerm w‖ ^ 2 + controlEnergy (u + admmBlockCtrl w - z₁) +
          (terminalVelYLinOp N Δt u - terminalVelYConst v₀ + admmBlockVelY w - z₂) ^ 2 +
          ∑ t : Fin N, (‖η.1 t - z₃.1 t‖ ^ 2 + ‖η.2 t - z₃.2 t‖ ^ 2)) =
        (ρ / 2) * ‖terminalLinOp N Δt θf u - terminalConst N Δt p₀ v₀ χ₀ ν₀ θf +
            admmBlockTerm w‖ ^ 2 +
          (ρ / 2) * controlEnergy (u + admmBlockCtrl w - z₁) +
          (ρ / 2) * (terminalVelYLinOp N Δt u - terminalVelYConst v₀ + admmBlockVelY w - z₂) ^ 2 +
          (ρ / 2) * ∑ t : Fin N, (‖η.1 t - z₃.1 t‖ ^ 2 + ‖η.2 t - z₃.2 t‖ ^ 2) := by ring
  rw [hmul]
  exact ereal_decouple_aux _ _ _ _ _ (setIndicator_eq_zero_or_top _ _)
    (setIndicator_eq_zero_or_top _ _) (setIndicator_eq_zero_or_top _ _)
/-- **Stagewise decoupling equivalence for the nonconvex `z₃`-subproblem `(14)`**: for `0 < ρ`
and any query `η = (α, β)` (`G u^{(k+1)} - h + w_3^{(k)}`), `z₃` globally minimizes
`z3SubproblemObj ρ η` if and only if at every stage `t : Fin N` the pair `(z₃.1 t, z₃.2 t)` is
orthogonal (`∠ = π / 2`) and minimizes the planar squared Euclidean distance
`‖α_t - z_α‖² + ‖β_t - z_β‖²` over all orthogonal planar pairs `(z_α, z_β)`. -/
theorem isMin_z3Subproblem_iff_stagewise {N : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (η z₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) :
    (∀ z₃', z3SubproblemObj ρ η z₃ ≤ z3SubproblemObj ρ η z₃') ↔
      ∀ t : Fin N, InnerProductGeometry.angle (z₃.1 t) (z₃.2 t) = Real.pi / 2 ∧
        ∀ zα zβ : EuclideanSpace ℝ (Fin 2), InnerProductGeometry.angle zα zβ = Real.pi / 2 →
          ‖η.1 t - z₃.1 t‖ ^ 2 + ‖η.2 t - z₃.2 t‖ ^ 2 ≤ ‖η.1 t - zα‖ ^ 2 + ‖η.2 t - zβ‖ ^ 2 := by
  classical
  refine ⟨fun hmin t ↦ ?_, fun hstage z₃' ↦ ?_⟩
  · have hz₃_mem : z₃ ∈ orthoPairSet N := by
      by_contra hnot
      have h0 := hmin (0, 0)
      rw [z3SubproblemObj_def, setIndicator_of_notMem hnot, EReal.top_add_coe, z3SubproblemObj_def,
        setIndicator_of_mem (zero_mem_orthoPairSet N), zero_add, top_le_iff] at h0
      exact EReal.coe_ne_top _ h0
    refine ⟨hz₃_mem t, fun zα zβ hang ↦ ?_⟩
    let z₃' : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2)) :=
      (Function.update z₃.1 t zα, Function.update z₃.2 t zβ)
    have hz₃'_mem : z₃' ∈ orthoPairSet N := fun s ↦ by
      by_cases hst : s = t
      · subst hst; simpa [z₃'] using hang
      · simpa [z₃', hst] using hz₃_mem s
    have hle := hmin z₃'
    rw [z3SubproblemObj_def, setIndicator_of_mem hz₃_mem, zero_add, z3SubproblemObj_def,
      setIndicator_of_mem hz₃'_mem, zero_add, EReal.coe_le_coe_iff] at hle
    have hsum_le := le_of_mul_le_mul_left hle (half_pos hρ)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at hsum_le
    have herase : ∑ s ∈ Finset.univ.erase t, (‖η.1 s - z₃'.1 s‖ ^ 2 + ‖η.2 s - z₃'.2 s‖ ^ 2) =
        ∑ s ∈ Finset.univ.erase t, (‖η.1 s - z₃.1 s‖ ^ 2 + ‖η.2 s - z₃.2 s‖ ^ 2) :=
      Finset.sum_congr rfl fun s hs ↦ by simp [z₃', Finset.ne_of_mem_erase hs]
    rw [herase] at hsum_le; simpa [z₃'] using (add_le_add_iff_right _).mp hsum_le
  · have hz₃_mem : z₃ ∈ orthoPairSet N := fun t ↦ (hstage t).1
    by_cases hz₃' : z₃' ∈ orthoPairSet N
    · rw [z3SubproblemObj_def, setIndicator_of_mem hz₃_mem, zero_add, z3SubproblemObj_def,
        setIndicator_of_mem hz₃', zero_add, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun t _ ↦ (hstage t).2 (z₃'.1 t) (z₃'.2 t) (hz₃' t)) (half_pos hρ).le
    · rw [z3SubproblemObj_def, z3SubproblemObj_def, setIndicator_of_notMem hz₃', EReal.top_add_coe]
      exact le_top

section ResidualsAndDual

variable {N : ℕ} (Δt : ℝ) (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf : ℝ)
/-- ADMM primal residual `r^{(k+1)} = M u^{(k+1)} - z^{(k+1)} - n` (`\eqref{eq30}`). -/
noncomputable def primalResidual (uNext : Fin N → EuclideanSpace ℝ (Fin 2))
    (zNext : EuclideanSpace ℝ (AdmmRow N)) : EuclideanSpace ℝ (AdmmRow N) :=
  stackedLinOp N Δt θf (stackControlLinearEquiv uNext) - zNext - stackedOffset N Δt p₀ v₀ χ₀ ν₀ θf
theorem primalResidual_def (uNext : Fin N → EuclideanSpace ℝ (Fin 2))
    (zNext : EuclideanSpace ℝ (AdmmRow N)) : primalResidual Δt p₀ v₀ χ₀ ν₀ θf uNext zNext =
      stackedLinOp N Δt θf (stackControlLinearEquiv uNext) - zNext -
        stackedOffset N Δt p₀ v₀ χ₀ ν₀ θf := rfl
/-- Vanishing of `primalResidual` on `admmZLift` is equivalent to all four equalities of `(9)`. -/
theorem primalResidual_admmZLift_eq_zero_iff (u z₁ : Fin N → EuclideanSpace ℝ (Fin 2)) (z₂ : ℝ)
    (z₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) :
    primalResidual Δt p₀ v₀ χ₀ ν₀ θf u (admmZLift z₁ z₂ z₃) = 0 ↔
      terminalLinOp N Δt θf u - terminalConst N Δt p₀ v₀ χ₀ ν₀ θf = 0 ∧ u = z₁ ∧
      terminalVelYLinOp N Δt u - terminalVelYConst v₀ = z₂ ∧
      losStackLinOp N Δt u - losStackConst N Δt p₀ v₀ χ₀ ν₀ = z₃ := by
  have hsub : primalResidual Δt p₀ v₀ χ₀ ν₀ θf u (admmZLift z₁ z₂ z₃) =
      stackedLinOp N Δt θf (stackControlLinearEquiv u) -
        stackedOffset N Δt p₀ v₀ χ₀ ν₀ θf - admmZLift z₁ z₂ z₃ := by rw [primalResidual_def]; abel
  rw [hsub, stackedLinOp_sub_stackedOffset_sub_admmZLift, (admmStackLinearEquiv N).map_eq_zero_iff]
  simp [Prod.ext_iff, sub_eq_zero]
/-- ADMM scaled dual ascent `w^{(k+1)} = w^{(k)} + M u^{(k+1)} - n - z^{(k+1)}` (`\eqref{eq15}`). -/
noncomputable def admmWUpdate (uNext : Fin N → EuclideanSpace ℝ (Fin 2))
    (zNext wPrev : EuclideanSpace ℝ (AdmmRow N)) : EuclideanSpace ℝ (AdmmRow N) :=
  wPrev + stackedLinOp N Δt θf (stackControlLinearEquiv uNext) -
    stackedOffset N Δt p₀ v₀ χ₀ ν₀ θf - zNext
theorem admmWUpdate_def (uNext : Fin N → EuclideanSpace ℝ (Fin 2))
    (zNext wPrev : EuclideanSpace ℝ (AdmmRow N)) : admmWUpdate Δt p₀ v₀ χ₀ ν₀ θf uNext zNext wPrev =
      wPrev + stackedLinOp N Δt θf (stackControlLinearEquiv uNext) -
        stackedOffset N Δt p₀ v₀ χ₀ ν₀ θf - zNext := rfl
/-- Dual update `w^{(k+1)}` equals `w^{(k)} + r^{(k+1)}` (`\eqref{eq15}` and `\eqref{eq30}`). -/
theorem admmWUpdate_eq_add_primalResidual (uNext : Fin N → EuclideanSpace ℝ (Fin 2))
    (zNext wPrev : EuclideanSpace ℝ (AdmmRow N)) : admmWUpdate Δt p₀ v₀ χ₀ ν₀ θf uNext zNext wPrev =
      wPrev + primalResidual Δt p₀ v₀ χ₀ ν₀ θf uNext zNext := by
  rw [admmWUpdate_def, primalResidual_def]; abel

end ResidualsAndDual

/-- ADMM dual residual `s^{(k+1)} = ρ Mᵀ (z^{(k)} - z^{(k+1)})` (`\eqref{eq30}`). -/
noncomputable def dualResidual {N : ℕ} (Δt θf ρ : ℝ)
    (zPrev zNext : EuclideanSpace ℝ (AdmmRow N)) : EuclideanSpace ℝ (Fin N × Fin 2) :=
  ρ • WithLp.toLp 2 ((stackedMatrix N Δt θf)ᵀ *ᵥ (zPrev - zNext).ofLp)
theorem dualResidual_def {N : ℕ} (Δt θf ρ : ℝ) (zPrev zNext : EuclideanSpace ℝ (AdmmRow N)) :
    dualResidual Δt θf ρ zPrev zNext =
      ρ • WithLp.toLp 2 ((stackedMatrix N Δt θf)ᵀ *ᵥ (zPrev - zNext).ofLp) := rfl
@[simp] lemma dualResidual_self {N : ℕ} (Δt θf ρ : ℝ) (z : EuclideanSpace ℝ (AdmmRow N)) :
    dualResidual Δt θf ρ z z = 0 := by simp [dualResidual_def]
/-- **Exact KKT stationarity identity for the ADMM dual residual `s^{(k+1)}`**: along `u^{(k+1)}`
from `(11)` and `w^{(k+1)}` from `(15)` with `0 ≤ ρ`, the Lagrangian `u`-gradient satisfies
`2 u^{(k+1)} + ρ Mᵀ w^{(k+1)} = ρ Mᵀ (z^{(k)} - z^{(k+1)}) = s^{(k+1)}` (`\eqref{eq30}`). -/
theorem two_smul_uNext_add_rho_mulVec_wNext_eq_dualResidual {N : ℕ} (Δt : ℝ)
    (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (zPrev zNext wPrev : EuclideanSpace ℝ (AdmmRow N)) :
    let uNext := admmUUpdate Δt p₀ v₀ χ₀ ν₀ θf ρ zPrev wPrev
    let wNext := admmWUpdate Δt p₀ v₀ χ₀ ν₀ θf uNext zNext wPrev
    (2 : ℝ) • stackControlLinearEquiv uNext +
        ρ • WithLp.toLp 2 ((stackedMatrix N Δt θf)ᵀ *ᵥ wNext.ofLp) =
      dualResidual Δt θf ρ zPrev zNext := by
  intro uNext wNext; let M := stackedMatrix N Δt θf; let n := stackedOffset N Δt p₀ v₀ χ₀ ν₀ θf
  let xNext := admmUUpdateVec Δt p₀ v₀ χ₀ ν₀ θf ρ zPrev wPrev
  have hnorm := admmNormalMatrix_mulVec_admmUUpdateVec Δt p₀ v₀ χ₀ ν₀ θf hρ zPrev wPrev
  rw [admmNormalMatrix_def, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec] at hnorm
  have hMx : M *ᵥ xNext.ofLp = (stackedLinOp N Δt θf (stackControlLinearEquiv uNext)).ofLp := by
    rw [stackedMatrix_mulVec, stackControlLinearEquiv_admmUUpdate]
  have hw_eq : (M *ᵥ xNext.ofLp) - (n + zPrev - wPrev).ofLp =
      wNext.ofLp - (zPrev - zNext).ofLp := by
    rw [hMx]; dsimp only [wNext, admmWUpdate, n]; ext r
    simp only [Pi.sub_apply, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.add_apply]; ring
  apply WithLp.ofLp_injective 2; rw [stackControlLinearEquiv_admmUUpdate, dualResidual_def]; ext i
  have hi := congr_fun hnorm i; have hwi := congr_fun (congrArg (Mᵀ *ᵥ ·) hw_eq) i
  rw [mulVec_sub, mulVec_sub] at hwi
  simp only [M, n, xNext, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul] at hi hwi ⊢
  linear_combination 2 * hi - ρ * hwi
/-- Vanishing of both ADMM termination residuals `r^{(k+1)} = 0` and `s^{(k+1)} = 0`
(`\eqref{eq30}`) yields exact primal feasibility `M u^{(k+1)} - n = z^{(k+1)}`, multiplier
stationarity `w^{(k+1)} = w^{(k)}`, and first-order `u`-Lagrangian stationarity
`2 u^{(k+1)} + ρ Mᵀ w^{(k+1)} = 0`. -/
theorem fixed_point_kkt_of_residuals_eq_zero {N : ℕ} (Δt : ℝ)
    (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (zPrev zNext wPrev : EuclideanSpace ℝ (AdmmRow N))
    (hpri : primalResidual Δt p₀ v₀ χ₀ ν₀ θf
      (admmUUpdate Δt p₀ v₀ χ₀ ν₀ θf ρ zPrev wPrev) zNext = 0)
    (hdual : dualResidual Δt θf ρ zPrev zNext = 0) :
    let uNext := admmUUpdate Δt p₀ v₀ χ₀ ν₀ θf ρ zPrev wPrev
    let wNext := admmWUpdate Δt p₀ v₀ χ₀ ν₀ θf uNext zNext wPrev
    stackedLinOp N Δt θf (stackControlLinearEquiv uNext) -
        stackedOffset N Δt p₀ v₀ χ₀ ν₀ θf = zNext ∧ wNext = wPrev ∧
      (2 : ℝ) • stackControlLinearEquiv uNext +
        ρ • WithLp.toLp 2 ((stackedMatrix N Δt θf)ᵀ *ᵥ wNext.ofLp) = 0 := by
  intro uNext wNext; refine ⟨?_, ?_, ?_⟩
  · rw [primalResidual_def] at hpri
    exact sub_eq_zero.mp (by rw [show stackedLinOp N Δt θf (stackControlLinearEquiv uNext) -
      stackedOffset N Δt p₀ v₀ χ₀ ν₀ θf - zNext =
      stackedLinOp N Δt θf (stackControlLinearEquiv uNext) - zNext -
      stackedOffset N Δt p₀ v₀ χ₀ ν₀ θf by abel]; exact hpri)
  · dsimp only [wNext]; rw [admmWUpdate_eq_add_primalResidual, hpri, add_zero]
  · rw [two_smul_uNext_add_rho_mulVec_wNext_eq_dualResidual Δt p₀ v₀ χ₀ ν₀ θf hρ zPrev zNext wPrev,
      hdual]

end AdmmHelpers

/-! ### Classical impact angle guidance law (OGL) `(29)` -/

section ClassicalOGL

/-- Classical impact angle guidance law `a_OGL` (`\eqref{eq29}`). -/
noncomputable def classicalOGL (Vc sigma sigmaDot thetaF tGo : ℝ) : ℝ :=
  Vc * (4 * sigmaDot + 2 * (sigma - thetaF) / tGo)
theorem classicalOGL_def (Vc sigma sigmaDot thetaF tGo : ℝ) :
    classicalOGL Vc sigma sigmaDot thetaF tGo =
      Vc * (4 * sigmaDot + 2 * (sigma - thetaF) / tGo) := rfl
/-- On an aligned zero-rate collision course (`σ = θ_f`, `σ̇ = 0`), `classicalOGL = 0`. -/
@[simp] theorem classicalOGL_aligned (Vc thetaF tGo : ℝ) :
    classicalOGL Vc thetaF 0 thetaF tGo = 0 := by simp [classicalOGL_def]
/-- Linear homogeneity of `classicalOGL` in the closing velocity `Vc`. -/
theorem classicalOGL_mul_closingVel (c Vc sigma sigmaDot thetaF tGo : ℝ) :
    classicalOGL (c * Vc) sigma sigmaDot thetaF tGo =
      c * classicalOGL Vc sigma sigmaDot thetaF tGo := by
  rw [classicalOGL_def, classicalOGL_def]; ring
/-- Positivity of `classicalOGL` when `0 < Vc`, `0 < tGo`, `0 ≤ sigmaDot`, `thetaF < sigma`. -/
theorem classicalOGL_pos_of_lt {Vc sigma sigmaDot thetaF tGo : ℝ}
    (hVc : 0 < Vc) (htGo : 0 < tGo) (hrate : 0 ≤ sigmaDot) (herr : thetaF < sigma) :
    0 < classicalOGL Vc sigma sigmaDot thetaF tGo := by
  rw [classicalOGL_def]; have hdiv : 0 < 2 * (sigma - thetaF) / tGo := div_pos (by linarith) htGo
  exact mul_pos hVc (by linarith)
/-- For `Vc ≠ 0` and `tGo ≠ 0`, `classicalOGL = 0 ↔ 2 * tGo * sigmaDot + (sigma - thetaF) = 0`. -/
theorem classicalOGL_eq_zero_iff {Vc sigma sigmaDot thetaF tGo : ℝ}
    (hVc : Vc ≠ 0) (htGo : tGo ≠ 0) : classicalOGL Vc sigma sigmaDot thetaF tGo = 0 ↔
      2 * tGo * sigmaDot + (sigma - thetaF) = 0 := by
  rw [classicalOGL_def, mul_eq_zero, or_iff_right hVc]; field_simp [htGo]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Large-divert / short-time-to-go saturation bound for `classicalOGL` (Section 4.2): whenever
`0 < Vc`, `0 < tGo`, `0 ≤ uUb`, `0 ≤ sigmaDot * (sigma - thetaF)`, and
`uUb * tGo < 2 * Vc * |sigma - thetaF|`, `uUb < |classicalOGL ...|`. -/
theorem uUb_lt_abs_classicalOGL_of_large_divert {Vc sigma sigmaDot thetaF tGo uUb : ℝ}
    (hVc : 0 < Vc) (htGo : 0 < tGo) (huUb : 0 ≤ uUb) (hrate : 0 ≤ sigmaDot * (sigma - thetaF))
    (hdiv : uUb * tGo < 2 * Vc * |sigma - thetaF|) :
    uUb < |classicalOGL Vc sigma sigmaDot thetaF tGo| := by
  set Δ := sigma - thetaF
  have hΔ_pos : 0 < |Δ| := by
    by_contra hle; have h0 : |Δ| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg Δ)
    rw [h0, mul_zero] at hdiv; nlinarith
  have hprod : 2 * |Δ| ^ 2 / tGo ≤ (4 * sigmaDot + 2 * Δ / tGo) * Δ := by
    rw [sq_abs]
    have h1 : (4 * sigmaDot + 2 * Δ / tGo) * Δ = 4 * (sigmaDot * Δ) + 2 * Δ ^ 2 / tGo := by ring
    linarith
  have habs_prod : 2 * |Δ| ^ 2 / tGo ≤ |4 * sigmaDot + 2 * Δ / tGo| * |Δ| := by
    rw [← abs_mul]; exact hprod.trans (le_abs_self _)
  have habs_term : 2 * |Δ| / tGo ≤ |4 * sigmaDot + 2 * Δ / tGo| := by
    have hmul : (2 * |Δ| / tGo) * |Δ| ≤ |4 * sigmaDot + 2 * Δ / tGo| * |Δ| := by
      linarith [show (2 * |Δ| / tGo) * |Δ| = 2 * |Δ| ^ 2 / tGo by ring, habs_prod]
    exact le_of_mul_le_mul_right hmul hΔ_pos
  have hcmd : 2 * Vc * |Δ| / tGo ≤ |classicalOGL Vc sigma sigmaDot thetaF tGo| := by
    have hmul := mul_le_mul_of_nonneg_left habs_term hVc.le
    rw [classicalOGL_def, abs_mul, abs_of_pos hVc]
    linarith [show Vc * (2 * |Δ| / tGo) = 2 * Vc * |Δ| / tGo by ring]
  exact ((lt_div_iff₀ htGo).mpr hdiv).trans_le hcmd

end ClassicalOGL

/-! ### Intended-domain non-vacuity check on the `N = 2, θf = π / 2` head-on engagement -/

section NonVacuityWitness

/-- **Joint intended-domain non-vacuity witness** instantiating the ADMM split formulation `(9)`,
augmented Lagrangian `(10)`, closed-form projections `(16)`–`(17)`, primal residual `(30)`, and
positive-definite normal matrix `(11)` (`ρ = 1`) on the `N = 2`, `Δt = 1`, `θf = π / 2`, `uUb = 2`
head-on intercept trajectory of `OptimalGuidance.witness_largeDivert_headOn_feasible`. -/
theorem witness_admm_largeDivert_headOn :
    let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, -2]
    let χ₀ : EuclideanSpace ℝ (Fin 2) := !₂[3, 1]
    let ν₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]
    let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 2], !₂[-1, 1]]
    let z₂ : ℝ := terminalVelYLinOp 2 1 u - terminalVelYConst v₀
    let z₃ := losStackLinOp 2 1 u - losStackConst 2 1 p₀ v₀ χ₀ ν₀
    let z := admmZLift u z₂ z₃
    IsFeasibleSplitEq9 (1 : ℝ) p₀ v₀ χ₀ ν₀ (Real.pi / 2) 2 u u z₂ z₃ ∧
      IsFeasibleSplitEq9Weak (1 : ℝ) p₀ v₀ χ₀ ν₀ (Real.pi / 2) 2 u u z₂ z₃ ∧
      guidanceSplitObj 2 u u z₂ z₃ = (6 : EReal) ∧
      guidanceAugLag (1 : ℝ) p₀ v₀ χ₀ ν₀ (Real.pi / 2) 2 1 u u z₂ z₃ 0 = (6 : EReal) ∧
      primalResidual (1 : ℝ) p₀ v₀ χ₀ ν₀ (Real.pi / 2) u z = 0 ∧
      admmWUpdate (1 : ℝ) p₀ v₀ χ₀ ν₀ (Real.pi / 2) u z 0 = 0 ∧
      projControlBound 2 u = u ∧
      projNonnegPart z₂ = 1 ∧
      (admmNormalMatrix 2 (1 : ℝ) (Real.pi / 2) 1).PosDef := by
  intro p₀ v₀ χ₀ ν₀ u z₂ z₃ z
  obtain ⟨-, -, -, -, -, hv2, henergy, -, hA, hang, -, hub⟩ := witness_largeDivert_headOn_feasible
  have hz₂_val : z₂ = 1 := by
    dsimp only [z₂]; rw [terminalVelYLinOp_sub_terminalVelYConst (p₀ := p₀), hv2]; norm_num
  have hz₃_mem : z₃ ∈ orthoPairSet 2 := by
    rw [show z₃ = (u, fun t : Fin 2 ↦ losVec (1 : ℝ) p₀ v₀ χ₀ ν₀ u t) from
      losStackLinOp_sub_losStackConst (1 : ℝ) p₀ v₀ χ₀ ν₀ u]; exact hang
  have hsplit_strict : IsFeasibleSplitEq9 (1 : ℝ) p₀ v₀ χ₀ ν₀ (Real.pi / 2) 2 u u z₂ z₃ :=
    ⟨hA, rfl, hub, rfl, by rw [mem_terminalVelYPosSet_iff, hz₂_val]; norm_num, rfl, hz₃_mem⟩
  have hsplit_weak : IsFeasibleSplitEq9Weak (1 : ℝ) p₀ v₀ χ₀ ν₀ (Real.pi / 2) 2 u u z₂ z₃ :=
    ⟨hA, rfl, hub, rfl, by rw [mem_terminalVelYNonnegSet_iff, hz₂_val]; norm_num, rfl, hz₃_mem⟩
  have hpri : primalResidual (1 : ℝ) p₀ v₀ χ₀ ν₀ (Real.pi / 2) u z = 0 :=
    (primalResidual_admmZLift_eq_zero_iff (1 : ℝ) p₀ v₀ χ₀ ν₀ (Real.pi / 2) u u z₂ z₃).mpr
      ⟨hA, rfl, rfl, rfl⟩
  have haug : guidanceAugLag (1 : ℝ) p₀ v₀ χ₀ ν₀ (Real.pi / 2) 2 1 u u z₂ z₃ 0 = (6 : EReal) := by
    have hres : stackedLinOp 2 (1 : ℝ) (Real.pi / 2) (stackControlLinearEquiv u) -
        stackedOffset 2 (1 : ℝ) p₀ v₀ χ₀ ν₀ (Real.pi / 2) - z + 0 = 0 := by
      rw [add_zero, show stackedLinOp 2 (1 : ℝ) (Real.pi / 2) (stackControlLinearEquiv u) -
        stackedOffset 2 (1 : ℝ) p₀ v₀ χ₀ ν₀ (Real.pi / 2) - z =
        primalResidual (1 : ℝ) p₀ v₀ χ₀ ν₀ (Real.pi / 2) u z by rw [primalResidual_def]; abel]
      exact hpri
    rw [guidanceAugLag_def, setIndicator_admmLiftedFeasibleSet_admmZLift, setIndicator_of_mem hub,
      setIndicator_of_mem hsplit_weak.2.2.2.2.1, setIndicator_of_mem hz₃_mem]
    change (controlEnergy u : EReal) + (0 + 0 + 0) +
      (((1 / 2) * ‖stackedLinOp 2 (1 : ℝ) (Real.pi / 2) (stackControlLinearEquiv u) -
        stackedOffset 2 (1 : ℝ) p₀ v₀ χ₀ ν₀ (Real.pi / 2) - z + 0‖ ^ 2 : ℝ) : EReal) = 6
    rw [hres, henergy]; simp; rfl
  refine ⟨hsplit_strict, hsplit_weak, ?_, haug, hpri, ?_, ?_, ?_,
    admmNormalMatrix_posDef 2 (1 : ℝ) (Real.pi / 2) zero_le_one⟩
  · rw [guidanceSplitObj_eq_coe_of_mem u hub hsplit_weak.2.2.2.2.1 hz₃_mem, henergy]; rfl
  · rw [admmWUpdate_eq_add_primalResidual, hpri, add_zero]
  · exact (projControlBound_eq_self_iff (by norm_num : (0 : ℝ) ≤ 2)).mpr hub
  · rw [hz₂_val, projNonnegPart_of_nonneg zero_le_one]

end NonVacuityWitness

end

end OptimalGuidance

end Papers.arxiv_2310_00398
