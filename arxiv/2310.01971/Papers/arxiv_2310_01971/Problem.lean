module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen H. Fukuda, Kosuke Okabe, "A
   second-order sequential optimality condition for nonlinear second-order cone programming
   problems", arXiv:2310.01971, https://arxiv.org/abs/2310.01971, DOI:
   https://doi.org/10.1007/s10589-025-00649-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.LorentzProjection
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import PaperLib.Optimization.VariationalAnalysis.GeneralizedHessian
public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Nonlinear Second-Order Cone Programs: Problem Data, Active Sets, and Classical Optimality

Core mathematical formulation for nonlinear second-order cone programming (SOCP) over Euclidean
Lorentz cones `ProperCone.euclideanLorentz (d i) ⊆ EuclideanSpace ℝ (Fin (d i + 1))` (covering
both scalar inequalities at `d i = 0` and genuine Lorentz cones at `1 ≤ d i`):

1. **SOCP problem & active partition**: `SocpProblem`, `IsC2`, `IsFeasible`, `IsLocalMin`,
   active index sets `zeroActiveSet` ($I_0$), `bdPosActiveSet` ($I_B$), and `intActiveSet` ($I_I$),
   disjointness/partition lemmas, and local persistence.
2. **Lagrangian, derivatives, $\sigma$-term, and feasibility measure $Q$**:
   `lagrangian`, `lagrangianGrad`, `lagrangianHessian`, `jacobianMatrix`, `sigmaTermAt`,
   and `feasibilityMeasure`, with continuity and exact gradient formulas.
3. **Classical optimality conditions & WCR**: `IsKKTPoint`, `HasRobinsonCQ`,
   `criticalCone`, `criticalSubspace`, `IsBSONC`, `IsWSONC`, `HasWCR`, `parametricSubspace`,
   characterization `S(x^*) = C(x^*) ∩ -C(x^*)` at KKT points, and the WCR–inner-semicontinuity
   equivalence with direct sequential approximation (Lemma 4.2).

## Main declarations

In `Papers.arxiv_2310_01971`:
- `SocpProblem`, `SocpProblem.IsC2`, `SocpProblem.IsFeasible`, `SocpProblem.IsLocalMin`,
  `SocpProblem.zeroActiveSet`, `SocpProblem.bdPosActiveSet`, `SocpProblem.intActiveSet`.
- `SocpProblem.lagrangian`, `SocpProblem.lagrangianGrad`, `SocpProblem.lagrangianHessian`,
  `jacobianMatrix`, `SocpProblem.sigmaTermAt`, `SocpProblem.feasibilityMeasure`,
  `SocpProblem.hasGradientAt_feasibilityMeasure`.
- `SocpProblem.IsKKTPoint`, `SocpProblem.HasRobinsonCQ`, `SocpProblem.criticalCone`,
  `SocpProblem.criticalSubspace`, `SocpProblem.IsBSONC`, `SocpProblem.IsWSONC`,
  `SocpProblem.HasWCR`, `SocpProblem.parametricSubspace`,
  `SocpProblem.isInnerSemicontinuousAt_parametricSubspace_iff_hasWCR`,
  `SocpProblem.exists_tendsto_mem_parametricSubspace`.

## Source correspondence

Anchored to `main.tex`:
- Section 1 (`(SOCP)`): `SocpProblem`, `IsC2`, `IsFeasible`, `IsLocalMin`.
- Section 2: `zeroActiveSet` ($I_0$), `bdPosActiveSet` ($I_B$),
  `intActiveSet` ($I_I$), `jacobianMatrix`.
- Section 3: `IsKKTPoint`, `HasRobinsonCQ`, `HasWCR` (Definition 3.5),
  `sigmaTermAt` (Eq. (3.4)), `IsBSONC`, `IsWSONC` (Definition 3.7),
  `criticalSubspace_eq_criticalCone_inter_neg`.
- Section 4 (Lemma 4.2, Lemma 4.5 Eq. (4.1)): `feasibilityMeasure`,
  `hasGradientAt_feasibilityMeasure`, `parametricSubspace`,
  `isInnerSemicontinuousAt_parametricSubspace_iff_hasWCR`,
  `exists_tendsto_mem_parametricSubspace`.

## Formalization notes

None (Sections 1–3; tangent cone scaling in `T_{\mathcal{K}_i}` uses the standard positive
step convention `0 < \alpha_k`).
-/

@[expose] public section

namespace Papers.arxiv_2310_01971

open Filter Set Matrix Optimization ProperCone VariationalAnalysis
open scoped Topology BigOperators InnerProductSpace Gradient Pointwise

/-- Jacobian matrix `D F(x) = euclideanCLMToMatrix n m (fderiv ℝ F x)` of a map
`F : ℝ^n → ℝ^m`. -/
noncomputable def jacobianMatrix {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  euclideanCLMToMatrix n m (fderiv ℝ F x)

lemma jacobianMatrix_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix F x = euclideanCLMToMatrix n m (fderiv ℝ F x) := rfl

theorem jacobianMatrix_mulVec {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix F x *ᵥ v.ofLp = (fderiv ℝ F x v).ofLp := by
  have h : ((euclideanCLMToMatrix n m).symm (jacobianMatrix F x) v).ofLp =
      jacobianMatrix F x *ᵥ v.ofLp := ofLp_euclideanCLMToMatrix_symm_apply _ _
  rw [← h, jacobianMatrix_def, LinearEquiv.symm_apply_apply]

theorem continuous_jacobianMatrix {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : ContDiff ℝ 2 F) :
    Continuous (jacobianMatrix F) := by
  have hcont : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
  exact ((euclideanCLMToMatrix n m).toLinearMap.continuous_of_finiteDimensional).comp hcont

/-- A nonlinear second-order cone programming problem on `EuclideanSpace ℝ (Fin n)` with
equality constraints `eqCon x = 0` (`EuclideanSpace ℝ (Fin p)`) and conic constraints
`socCon i x ∈ ProperCone.euclideanLorentz (d i)` for `i : Fin r`. -/
@[ext]
structure SocpProblem (n p r : ℕ) (d : Fin r → ℕ) where
  /-- Objective function `f : ℝ^n → ℝ`. -/
  obj : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Equality constraint mapping `h : ℝ^n → ℝ^p`. -/
  eqCon : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)
  /-- Second-order cone constraint mappings `g_i : ℝ^n → ℝ^{d_i + 1}`. -/
  socCon : (i : Fin r) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (d i + 1))

namespace SocpProblem

section FeasibilityAndActiveSets

variable {n p r : ℕ} {d : Fin r → ℕ} (P : SocpProblem n p r d)

/-- Twice continuous differentiability ($C^2$) of all problem functions of `P`. -/
def IsC2 : Prop :=
  ContDiff ℝ 2 P.obj ∧ ContDiff ℝ 2 P.eqCon ∧ ∀ i, ContDiff ℝ 2 (P.socCon i)

/-- Definitional unfolding of `SocpProblem.IsC2`. -/
theorem isC2_def :
    P.IsC2 = (ContDiff ℝ 2 P.obj ∧ ContDiff ℝ 2 P.eqCon ∧ ∀ i, ContDiff ℝ 2 (P.socCon i)) := rfl

@[simp, grind =] theorem isC2_iff :
    P.IsC2 ↔ ContDiff ℝ 2 P.obj ∧ ContDiff ℝ 2 P.eqCon ∧ ∀ i, ContDiff ℝ 2 (P.socCon i) :=
  Iff.rfl

/-- Feasibility of `x` for `P`: `eqCon x = 0` and `socCon i x ∈ euclideanLorentz (d i)` for all
`i`. -/
def IsFeasible (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.eqCon x = 0 ∧ ∀ i, P.socCon i x ∈ euclideanLorentz (d i)

/-- Definitional unfolding of `SocpProblem.IsFeasible`. -/
theorem isFeasible_def (x : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasible x = (P.eqCon x = 0 ∧ ∀ i, P.socCon i x ∈ euclideanLorentz (d i)) := rfl

@[simp, grind =] theorem isFeasible_iff (x : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasible x ↔ P.eqCon x = 0 ∧ ∀ i, P.socCon i x ∈ euclideanLorentz (d i) := Iff.rfl

/-- Feasible set `{x | P.IsFeasible x}` of `P`. -/
def feasibleSet : Set (EuclideanSpace ℝ (Fin n)) := {x | P.IsFeasible x}

/-- Definitional unfolding of `SocpProblem.feasibleSet`. -/
theorem feasibleSet_def : P.feasibleSet = {x | P.IsFeasible x} := rfl

@[simp, grind =] theorem mem_feasibleSet_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.feasibleSet ↔ P.IsFeasible x := Iff.rfl

/-- Local minimizer of `P`: `x` is feasible and locally minimizes `P.obj` over `P.feasibleSet`. -/
def IsLocalMin (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsFeasible x ∧ IsLocalMinOn P.obj P.feasibleSet x

/-- Definitional unfolding of `SocpProblem.IsLocalMin`. -/
theorem isLocalMin_def (x : EuclideanSpace ℝ (Fin n)) :
    P.IsLocalMin x = (P.IsFeasible x ∧ IsLocalMinOn P.obj P.feasibleSet x) := rfl

@[simp, grind =] theorem isLocalMin_iff (x : EuclideanSpace ℝ (Fin n)) :
    P.IsLocalMin x ↔ P.IsFeasible x ∧ IsLocalMinOn P.obj P.feasibleSet x := Iff.rfl

/-- Index set `I_0(x) = {i | g_i(x) = 0}` where the conic constraint hits the origin. -/
def zeroActiveSet (x : EuclideanSpace ℝ (Fin n)) : Set (Fin r) :=
  {i | P.socCon i x = 0}

/-- Index set `I_B(x) = {i | g_i(x) ∈ bd⁺(K_i)}` of nonzero boundary constraints. -/
def bdPosActiveSet (x : EuclideanSpace ℝ (Fin n)) : Set (Fin r) :=
  {i | P.socCon i x ∈ (euclideanLorentz (d i)).boundaryPos}

/-- Index set `I_I(x) = {i | g_i(x) ∈ int(K_i)}` of strictly interior constraints. -/
def intActiveSet (x : EuclideanSpace ℝ (Fin n)) : Set (Fin r) :=
  {i | P.socCon i x ∈ interior (euclideanLorentz (d i) : Set _)}

@[simp, grind =] theorem mem_zeroActiveSet_iff {x : EuclideanSpace ℝ (Fin n)} {i : Fin r} :
    i ∈ P.zeroActiveSet x ↔ P.socCon i x = 0 := Iff.rfl

@[simp, grind =] theorem mem_bdPosActiveSet_iff {x : EuclideanSpace ℝ (Fin n)} {i : Fin r} :
    i ∈ P.bdPosActiveSet x ↔ P.socCon i x ∈ (euclideanLorentz (d i)).boundaryPos := Iff.rfl

@[simp, grind =] theorem mem_intActiveSet_iff {x : EuclideanSpace ℝ (Fin n)} {i : Fin r} :
    i ∈ P.intActiveSet x ↔ P.socCon i x ∈ interior (euclideanLorentz (d i) : Set _) := Iff.rfl

theorem zeroActiveSet_disjoint_bdPosActiveSet (x : EuclideanSpace ℝ (Fin n)) :
    Disjoint (P.zeroActiveSet x) (P.bdPosActiveSet x) := by
  rw [Set.disjoint_left]
  intro i hi0 hiB
  exact (mem_boundaryPos_iff.mp hiB).2.1 hi0

theorem zeroActiveSet_disjoint_intActiveSet (x : EuclideanSpace ℝ (Fin n)) :
    Disjoint (P.zeroActiveSet x) (P.intActiveSet x) := by
  rw [Set.disjoint_left]
  intro i hi0 hiI
  have hlt := mem_interior_euclideanLorentz_iff.mp hiI
  rw [hi0, PiLp.zero_apply] at hlt
  exact (norm_nonneg _).not_gt hlt

theorem bdPosActiveSet_disjoint_intActiveSet (x : EuclideanSpace ℝ (Fin n)) :
    Disjoint (P.bdPosActiveSet x) (P.intActiveSet x) := by
  rw [Set.disjoint_left]
  intro i hiB hiI
  exact (mem_boundaryPos_iff.mp hiB).2.2 hiI

/-- At a feasible point `x`, `{I_0(x), I_B(x), I_I(x)}` covers every constraint index `i`. -/
theorem mem_activeSets_of_isFeasible {x : EuclideanSpace ℝ (Fin n)} (hx : P.IsFeasible x)
    (i : Fin r) :
    i ∈ P.zeroActiveSet x ∨ i ∈ P.bdPosActiveSet x ∨ i ∈ P.intActiveSet x := by
  by_cases hi0 : P.socCon i x = 0
  · exact Or.inl hi0
  · by_cases hiI : P.socCon i x ∈ interior (euclideanLorentz (d i) : Set _)
    · exact Or.inr (Or.inr hiI)
    · exact Or.inr (Or.inl (mem_boundaryPos_iff.mpr ⟨hx.2 i, hi0, hiI⟩))

/-- Whenever `i ∈ I_B(x)`, the cone dimension satisfies `1 ≤ d i` and both `g_i(x)_0` and
`‖\overline{g_i(x)}‖` are strictly positive and equal. -/
theorem pos_head_and_norm_tail_of_mem_bdPosActiveSet {x : EuclideanSpace ℝ (Fin n)} {i : Fin r}
    (hi : i ∈ P.bdPosActiveSet x) :
    1 ≤ d i ∧ 0 < (P.socCon i x) 0 ∧ 0 < ‖WithLp.toLp 2 (socTail (P.socCon i x).ofLp)‖ ∧
      ‖WithLp.toLp 2 (socTail (P.socCon i x).ofLp)‖ = (P.socCon i x) 0 := by
  have hi' : P.socCon i x ∈ (euclideanLorentz (d i)).boundaryPos := hi
  obtain ⟨heq, _⟩ := mem_boundaryPos_euclideanLorentz_iff.mp hi'
  obtain ⟨hr_pos, htail_ne⟩ := socTail_ne_zero_of_mem_boundaryPos hi'
  have hd : 1 ≤ d i := by
    by_contra h0
    have hdz : d i = 0 := by omega
    apply htail_ne
    ext j
    exact Fin.elim0 (hdz ▸ j)
  exact ⟨hd, heq ▸ hr_pos, hr_pos, heq⟩

/-- Persistence of `I_I(x^*)`: if `x^k → x^*` and `i ∈ I_I(x^*)`, then eventually
`g_i(x^k) ∈ int(K_i)`. -/
theorem eventually_mem_interior_of_mem_intActiveSet {xStar : EuclideanSpace ℝ (Fin n)}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hx : Tendsto xSeq atTop (𝓝 xStar))
    {i : Fin r} (hi : i ∈ P.intActiveSet xStar) (hcont : ContinuousAt (P.socCon i) xStar) :
    ∀ᶠ k in atTop, P.socCon i (xSeq k) ∈ interior (euclideanLorentz (d i) : Set _) :=
  (hcont.tendsto.comp hx).eventually (isOpen_interior.mem_nhds hi)

/-- Persistence of positivity near `I_B(x^*)`: if `x^k → x^*` and `i ∈ I_B(x^*)`, then eventually
`0 < [g_i(x^k)]_0` and `0 < ‖\overline{g_i(x^k)}‖`. -/
theorem eventually_pos_of_mem_bdPosActiveSet {xStar : EuclideanSpace ℝ (Fin n)}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hx : Tendsto xSeq atTop (𝓝 xStar))
    {i : Fin r} (hi : i ∈ P.bdPosActiveSet xStar) (hcont : ContinuousAt (P.socCon i) xStar) :
    ∀ᶠ k in atTop, 0 < (P.socCon i (xSeq k)) 0 ∧
      0 < ‖WithLp.toLp 2 (socTail (P.socCon i (xSeq k)).ofLp)‖ := by
  obtain ⟨_, h0, hr, _⟩ := P.pos_head_and_norm_tail_of_mem_bdPosActiveSet hi
  have hg : Tendsto (fun k ↦ P.socCon i (xSeq k)) atTop (𝓝 (P.socCon i xStar)) :=
    hcont.tendsto.comp hx
  have hhead : Tendsto (fun k ↦ (P.socCon i (xSeq k)) 0) atTop (𝓝 ((P.socCon i xStar) 0)) :=
    ((PiLp.continuous_apply 2 _ 0).tendsto _).comp hg
  have htail : Tendsto (fun k ↦ ‖WithLp.toLp 2 (socTail (P.socCon i (xSeq k)).ofLp)‖) atTop
      (𝓝 ‖WithLp.toLp 2 (socTail (P.socCon i xStar).ofLp)‖) := by
    have hsub : Continuous (fun z : EuclideanSpace ℝ (Fin (d i + 1)) ↦
        ‖WithLp.toLp 2 (socTail z.ofLp)‖) := by
      refine continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_))
      exact PiLp.continuous_apply 2 _ j.succ
    exact (hsub.tendsto _).comp hg
  exact (hhead.eventually (Ioi_mem_nhds h0)).and (htail.eventually (Ioi_mem_nhds hr))

end FeasibilityAndActiveSets

section CalculusObjects

section IsC2Helpers
variable {n p r : ℕ} {d : Fin r → ℕ} {P : SocpProblem n p r d}

lemma IsC2.differentiable_obj (hP : P.IsC2) : Differentiable ℝ P.obj :=
  hP.1.differentiable (by decide)

lemma IsC2.differentiable_eqCon (hP : P.IsC2) : Differentiable ℝ P.eqCon :=
  hP.2.1.differentiable (by decide)

lemma IsC2.differentiable_socCon (hP : P.IsC2) (i : Fin r) : Differentiable ℝ (P.socCon i) :=
  (hP.2.2 i).differentiable (by decide)

lemma IsC2.continuous_obj (hP : P.IsC2) : Continuous P.obj :=
  hP.1.continuous

lemma IsC2.continuous_eqCon (hP : P.IsC2) : Continuous P.eqCon :=
  hP.2.1.continuous

lemma IsC2.continuous_socCon (hP : P.IsC2) (i : Fin r) : Continuous (P.socCon i) :=
  (hP.2.2 i).continuous

end IsC2Helpers

variable {n p r : ℕ} {d : Fin r → ℕ} (P : SocpProblem n p r d)

/-- The SOCP Lagrangian `L(x, μ, ω) = f(x) + ⟪h(x), μ⟫ - ∑ i, ⟪g_i(x), ω_i⟫`. -/
noncomputable def lagrangian (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) : ℝ :=
  P.obj x + ⟪P.eqCon x, μ⟫_ℝ - ∑ i : Fin r, ⟪P.socCon i x, ω i⟫_ℝ

lemma lagrangian_def (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    P.lagrangian x μ ω = P.obj x + ⟪P.eqCon x, μ⟫_ℝ - ∑ i : Fin r, ⟪P.socCon i x, ω i⟫_ℝ := rfl

@[simp, grind =] theorem lagrangian_apply (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    P.lagrangian x μ ω = P.obj x + ⟪P.eqCon x, μ⟫_ℝ - ∑ i : Fin r, ⟪P.socCon i x, ω i⟫_ℝ := rfl

theorem contDiff_lagrangian (hP : P.IsC2) (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    ContDiff ℝ 2 (fun x ↦ P.lagrangian x μ ω) := by
  have heq : (fun x ↦ P.lagrangian x μ ω) =
      fun x ↦ P.obj x + (innerSL ℝ μ) (P.eqCon x) -
        ∑ i : Fin r, (innerSL ℝ (ω i)) (P.socCon i x) := by
    ext x
    simp [lagrangian_apply, innerSL_apply_apply, real_inner_comm]
  rw [heq]
  exact (hP.1.add ((innerSL ℝ μ).contDiff.comp hP.2.1)).sub
    (ContDiff.sum fun i _ ↦ (innerSL ℝ (ω i)).contDiff.comp (hP.2.2 i))

theorem hasFDerivAt_lagrangian (hP : P.IsC2) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    HasFDerivAt (fun z ↦ P.lagrangian z μ ω)
      (fderiv ℝ P.obj x + (innerSL ℝ μ).comp (fderiv ℝ P.eqCon x) -
        ∑ i : Fin r, (innerSL ℝ (ω i)).comp (fderiv ℝ (P.socCon i) x)) x := by
  have heq : (fun z ↦ P.lagrangian z μ ω) =
      fun z ↦ P.obj z + (innerSL ℝ μ) (P.eqCon z) -
        ∑ i : Fin r, (innerSL ℝ (ω i)) (P.socCon i z) := by
    ext z
    simp [lagrangian_apply, innerSL_apply_apply, real_inner_comm]
  rw [heq]
  have h1 := (hP.differentiable_obj x).hasFDerivAt
  have h2 := ((innerSL ℝ μ).hasFDerivAt).comp x (hP.differentiable_eqCon x).hasFDerivAt
  have h3 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    ((innerSL ℝ (ω i)).hasFDerivAt).comp x (hP.differentiable_socCon i x).hasFDerivAt
  exact (h1.add h2).sub h3

/-- Gradient `∇_x L(x, μ, ω)` of the Lagrangian with respect to `x`. -/
noncomputable def lagrangianGrad (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    EuclideanSpace ℝ (Fin n) :=
  gradient (fun z ↦ P.lagrangian z μ ω) x

lemma lagrangianGrad_def (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    P.lagrangianGrad x μ ω = gradient (fun z ↦ P.lagrangian z μ ω) x := rfl

theorem lagrangianGrad_eq (hP : P.IsC2) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    P.lagrangianGrad x μ ω =
      gradient P.obj x + (fderiv ℝ P.eqCon x).adjoint μ -
        ∑ i : Fin r, (fderiv ℝ (P.socCon i) x).adjoint (ω i) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [lagrangianGrad_def, inner_gradient_left, (P.hasFDerivAt_lagrangian hP x μ ω).fderiv]
  simp only [sub_apply, add_apply, sum_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, inner_sub_left, inner_add_left, sum_inner, inner_gradient_left,
    ← ContinuousLinearMap.adjoint_inner_left]

theorem lagrangianGrad_ofLp_eq (hP : P.IsC2) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    (P.lagrangianGrad x μ ω).ofLp =
      (gradient P.obj x).ofLp + (jacobianMatrix P.eqCon x)ᵀ *ᵥ μ.ofLp -
        ∑ i : Fin r, (jacobianMatrix (P.socCon i) x)ᵀ *ᵥ (ω i).ofLp := by
  rw [P.lagrangianGrad_eq hP]
  have hAdj : ∀ {m : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
      (y : EuclideanSpace ℝ (Fin m)),
      ((fderiv ℝ F x).adjoint y).ofLp = (jacobianMatrix F x)ᵀ *ᵥ y.ofLp := fun {m} F y ↦ by
    have hMat : euclideanCLMToMatrix m n (fderiv ℝ F x).adjoint = (jacobianMatrix F x)ᵀ := by
      rw [euclideanCLMToMatrix_adjoint, jacobianMatrix_def]
    calc ((fderiv ℝ F x).adjoint y).ofLp
        = (((euclideanCLMToMatrix m n).symm
            (euclideanCLMToMatrix m n (fderiv ℝ F x).adjoint)) y).ofLp := by
            rw [LinearEquiv.symm_apply_apply]
      _ = euclideanCLMToMatrix m n (fderiv ℝ F x).adjoint *ᵥ y.ofLp :=
          ofLp_euclideanCLMToMatrix_symm_apply _ _
      _ = (jacobianMatrix F x)ᵀ *ᵥ y.ofLp := by rw [hMat]
  ext j
  simp only [WithLp.ofLp_sub, WithLp.ofLp_add, Pi.sub_apply, Pi.add_apply, WithLp.ofLp_sum,
    Finset.sum_apply, hAdj]

theorem continuous_lagrangianGrad (hP : P.IsC2) :
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ×
        ((i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) ↦
      P.lagrangianGrad q.1 q.2.1 q.2.2) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ×
        ((i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) ↦
      P.lagrangianGrad q.1 q.2.1 q.2.2) =
      fun q ↦ gradient P.obj q.1 + (fderiv ℝ P.eqCon q.1).adjoint q.2.1 -
        ∑ i : Fin r, (fderiv ℝ (P.socCon i) q.1).adjoint (q.2.2 i) := by
    ext ⟨x, μ, ω⟩; simp [P.lagrangianGrad_eq hP x μ ω]
  rw [heq]
  have hgradObj : Continuous (gradient P.obj) := by
    have he : gradient P.obj = fun x ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ P.obj x) := by
      ext x v; rfl
    rw [he]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hP.1.continuous_fderiv (by norm_num))
  have hAdjEq : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ×
        ((i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) ↦
      (fderiv ℝ P.eqCon q.1).adjoint q.2.1) := by
    let ev : (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
        EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) := fun p ↦ p.1 p.2
    have hev : Continuous ev := isBoundedBilinearMap_apply.continuous
    exact hev.comp ((ContinuousLinearMap.adjoint.continuous.comp
      ((hP.2.1.continuous_fderiv (by norm_num)).comp continuous_fst)).prodMk
      (continuous_fst.comp continuous_snd))
  have hAdjSoc : ∀ i : Fin r, Continuous (fun q : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin p) × ((i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) ↦
      (fderiv ℝ (P.socCon i) q.1).adjoint (q.2.2 i)) := fun i ↦ by
    let ev : (EuclideanSpace ℝ (Fin (d i + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
        EuclideanSpace ℝ (Fin (d i + 1)) → EuclideanSpace ℝ (Fin n) := fun p ↦ p.1 p.2
    have hev : Continuous ev := isBoundedBilinearMap_apply.continuous
    exact hev.comp ((ContinuousLinearMap.adjoint.continuous.comp
      (((hP.2.2 i).continuous_fderiv (by norm_num)).comp continuous_fst)).prodMk
      ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))
  exact ((hgradObj.comp continuous_fst).add hAdjEq).sub
    (continuous_finsetSum _ fun i _ ↦ hAdjSoc i)

/-- Second derivative Hessian matrix `∇²_x L(x, μ, ω)` of the Lagrangian with respect to `x`. -/
noncomputable def lagrangianHessian (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    Matrix (Fin n) (Fin n) ℝ :=
  Optimization.hessianMatrix (fun z ↦ P.lagrangian z μ ω) x

lemma lagrangianHessian_def (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    P.lagrangianHessian x μ ω = Optimization.hessianMatrix (fun z ↦ P.lagrangian z μ ω) x := rfl

theorem isSymm_lagrangianHessian (hP : P.IsC2) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    (P.lagrangianHessian x μ ω).IsSymm :=
  Optimization.hessianMatrix_isSymm
    ((P.contDiff_lagrangian hP μ ω).contDiffAt)

theorem lagrangianHessian_eq (hP : P.IsC2) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    P.lagrangianHessian x μ ω =
      Optimization.hessianMatrix P.obj x +
        ∑ j : Fin p, μ j • Optimization.hessianMatrix (fun z ↦ P.eqCon z j) x -
        ∑ i : Fin r, ∑ ℓ : Fin (d i + 1),
          ω i ℓ • Optimization.hessianMatrix (fun z ↦ P.socCon i z ℓ) x := by
  have heq : (fun z ↦ P.lagrangian z μ ω) =
      fun z ↦ P.obj z + ∑ j : Fin p, μ j * P.eqCon z j -
        ∑ i : Fin r, ∑ ℓ : Fin (d i + 1), ω i ℓ * P.socCon i z ℓ := by
    ext z
    simp only [lagrangian_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hcEq : ∀ j : Fin p, ContDiff ℝ 2 (fun z ↦ P.eqCon z j) := fun j ↦ by
    have hcomp : (fun z ↦ P.eqCon z j) =
        (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) ∘ P.eqCon := by
      ext z; simp [real_inner_comm, EuclideanSpace.inner_single_right]
    rw [hcomp]
    exact (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp hP.2.1
  have hcSoc : ∀ i ℓ, ContDiff ℝ 2 (fun z ↦ P.socCon i z ℓ) := fun i ℓ ↦ by
    have hcomp : (fun z ↦ P.socCon i z ℓ) =
        (innerSL ℝ (EuclideanSpace.single ℓ (1 : ℝ))) ∘ P.socCon i := by
      ext z; simp [real_inner_comm, EuclideanSpace.inner_single_right]
    rw [hcomp]
    exact (innerSL ℝ (EuclideanSpace.single ℓ (1 : ℝ))).contDiff.comp (hP.2.2 i)
  have hf2 : ∀ {φ : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ 2 φ →
      DifferentiableAt ℝ (fderiv ℝ φ) x := fun {φ} hφ ↦
    (hφ.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hf1 : ∀ {φ : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ 2 φ →
      ∀ z, DifferentiableAt ℝ φ z := fun {φ} hφ z ↦
    (hφ.differentiable (by decide) z)
  have h1 : ∀ z, fderiv ℝ (fun y ↦ P.lagrangian y μ ω) z =
      fderiv ℝ P.obj z + ∑ j : Fin p, μ j • fderiv ℝ (fun y ↦ P.eqCon y j) z -
        ∑ i : Fin r, ∑ ℓ : Fin (d i + 1), ω i ℓ • fderiv ℝ (fun y ↦ P.socCon i y ℓ) z := by
    intro z
    rw [heq]
    have hA := (hf1 hP.1 z).hasFDerivAt
    have hB := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      ((hf1 (hcEq j) z).hasFDerivAt).const_mul (μ j)
    have hC := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      HasFDerivAt.fun_sum (u := Finset.univ) fun ℓ _ ↦
        ((hf1 (hcSoc i ℓ) z).hasFDerivAt).const_mul (ω i ℓ)
    exact ((hA.add hB).sub hC).fderiv
  have hfun : fderiv ℝ (fun y ↦ P.lagrangian y μ ω) =
      fun z ↦ fderiv ℝ P.obj z + ∑ j : Fin p, μ j • fderiv ℝ (fun y ↦ P.eqCon y j) z -
        ∑ i : Fin r, ∑ ℓ : Fin (d i + 1), ω i ℓ • fderiv ℝ (fun y ↦ P.socCon i y ℓ) z :=
    funext h1
  have hfd2 : fderiv ℝ (fderiv ℝ (fun y ↦ P.lagrangian y μ ω)) x =
      fderiv ℝ (fderiv ℝ P.obj) x +
        ∑ j : Fin p, μ j • fderiv ℝ (fderiv ℝ (fun y ↦ P.eqCon y j)) x -
        ∑ i : Fin r, ∑ ℓ : Fin (d i + 1),
          ω i ℓ • fderiv ℝ (fderiv ℝ (fun y ↦ P.socCon i y ℓ)) x := by
    rw [hfun]
    have hA := (hf2 hP.1).hasFDerivAt
    have hB := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      ((hf2 (hcEq j)).hasFDerivAt).const_smul (μ j)
    have hC := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      HasFDerivAt.fun_sum (u := Finset.univ) fun ℓ _ ↦
        ((hf2 (hcSoc i ℓ)).hasFDerivAt).const_smul (ω i ℓ)
    exact ((hA.add hB).sub hC).fderiv
  ext a b
  simp only [lagrangianHessian_def, Optimization.hessianMatrix_apply, hfd2,
    sub_apply, add_apply, sum_apply, smul_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply]

theorem continuous_lagrangianHessian (hP : P.IsC2) :
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ×
        ((i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) ↦
      P.lagrangianHessian q.1 q.2.1 q.2.2) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ×
        ((i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) ↦
      P.lagrangianHessian q.1 q.2.1 q.2.2) =
      fun q ↦ Optimization.hessianMatrix P.obj q.1 +
        ∑ j : Fin p, q.2.1 j • Optimization.hessianMatrix (fun z ↦ P.eqCon z j) q.1 -
        ∑ i : Fin r, ∑ ℓ : Fin (d i + 1),
          q.2.2 i ℓ • Optimization.hessianMatrix (fun z ↦ P.socCon i z ℓ) q.1 := by
    ext ⟨x, μ, ω⟩ a b; simp [P.lagrangianHessian_eq hP x μ ω]
  rw [heq]
  have hHessCont : ∀ {φ : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ 2 φ →
      Continuous (Optimization.hessianMatrix φ) := fun {φ} hφ ↦ by
    refine continuous_matrix fun a b ↦ ?_
    have h2 : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ φ) x) :=
      (hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
    have hclm := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).continuous.comp
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (EuclideanSpace.single a (1 : ℝ))).continuous.comp h2)
    simp only [Optimization.hessianMatrix_apply]
    exact hclm
  have hcEq : ∀ j : Fin p, ContDiff ℝ 2 (fun z ↦ P.eqCon z j) := fun j ↦ by
    have hcomp : (fun z ↦ P.eqCon z j) =
        (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) ∘ P.eqCon := by
      ext z; simp [real_inner_comm, EuclideanSpace.inner_single_right]
    rw [hcomp]
    exact (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp hP.2.1
  have hcSoc : ∀ i ℓ, ContDiff ℝ 2 (fun z ↦ P.socCon i z ℓ) := fun i ℓ ↦ by
    have hcomp : (fun z ↦ P.socCon i z ℓ) =
        (innerSL ℝ (EuclideanSpace.single ℓ (1 : ℝ))) ∘ P.socCon i := by
      ext z; simp [real_inner_comm, EuclideanSpace.inner_single_right]
    rw [hcomp]
    exact (innerSL ℝ (EuclideanSpace.single ℓ (1 : ℝ))).contDiff.comp (hP.2.2 i)
  refine (((hHessCont hP.1).comp continuous_fst).add ?_).sub ?_
  · exact continuous_finsetSum _ fun j _ ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).comp
        (continuous_fst.comp continuous_snd)).smul ((hHessCont (hcEq j)).comp continuous_fst)
  · exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun ℓ _ ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin (d i + 1) ↦ ℝ) ℓ).comp
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd))).smul
        ((hHessCont (hcSoc i ℓ)).comp continuous_fst)

/-- Curvature sigma-term `σ(x, ω) = - ∑_{i ∈ I_B(x^*)} ([ω_i]_0 / [g_i(x)]_0) Dg_i(x)ᵀ Γ_i Dg_i(x)`
associated to the base point `xStar`. -/
noncomputable def sigmaTermAt (xStar x : EuclideanSpace ℝ (Fin n))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact - ∑ i : Fin r, if i ∈ P.bdPosActiveSet xStar then
    (ω i 0 / P.socCon i x 0) •
      ((jacobianMatrix (P.socCon i) x)ᵀ *
        Matrix.lorentzSignature (d i) *
        jacobianMatrix (P.socCon i) x)
  else 0

theorem sigmaTermAt_eq (xStar x : EuclideanSpace ℝ (Fin n))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)))
    [DecidablePred (· ∈ P.bdPosActiveSet xStar)] :
    P.sigmaTermAt xStar x ω =
      - ∑ i : Fin r, if i ∈ P.bdPosActiveSet xStar then
        (ω i 0 / P.socCon i x 0) •
          ((jacobianMatrix (P.socCon i) x)ᵀ *
            Matrix.lorentzSignature (d i) *
            jacobianMatrix (P.socCon i) x)
      else 0 := by
  dsimp only [sigmaTermAt]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ P.bdPosActiveSet xStar <;> simp [hi]

theorem isSymm_sigmaTermAt (xStar x : EuclideanSpace ℝ (Fin n))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    (P.sigmaTermAt xStar x ω).IsSymm := by
  classical
  rw [P.sigmaTermAt_eq, Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs
  · rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.lorentzSignature_transpose, Matrix.mul_assoc]
  · simp

theorem continuousAt_sigmaTermAt (hP : P.IsC2) (xStar : EuclideanSpace ℝ (Fin n))
    (ωStar : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) ×
        ((i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) ↦ P.sigmaTermAt xStar q.1 q.2)
      (xStar, ωStar) := by
  classical
  have heq : (fun q : EuclideanSpace ℝ (Fin n) ×
        ((i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) ↦ P.sigmaTermAt xStar q.1 q.2) =
      fun q ↦ - ∑ i : Fin r, if i ∈ P.bdPosActiveSet xStar then
        (q.2 i 0 / P.socCon i q.1 0) •
          ((jacobianMatrix (P.socCon i) q.1)ᵀ *
            Matrix.lorentzSignature (d i) *
            jacobianMatrix (P.socCon i) q.1) else 0 :=
    funext fun q ↦ P.sigmaTermAt_eq xStar q.1 q.2
  rw [heq]
  refine ContinuousAt.neg (tendsto_finsetSum Finset.univ fun i _ ↦ ?_)
  by_cases hiB : i ∈ P.bdPosActiveSet xStar
  · simp only [hiB, ↓reduceIte]
    have hpos : P.socCon i xStar 0 ≠ 0 :=
      (P.pos_head_and_norm_tail_of_mem_bdPosActiveSet hiB).2.1.ne'
    have hnum : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) ×
        ((i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) ↦ q.2 i 0) (xStar, ωStar) :=
      ((PiLp.continuous_apply 2 _ 0).comp ((continuous_apply i).comp continuous_snd)).continuousAt
    have hden : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) ×
        ((i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) ↦ P.socCon i q.1 0) (xStar, ωStar) :=
      ((PiLp.continuous_apply 2 _ 0).comp
        ((hP.continuous_socCon i).comp continuous_fst)).continuousAt
    have hmat : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) ×
        ((i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) ↦
        (jacobianMatrix (P.socCon i) q.1)ᵀ *
          Matrix.lorentzSignature (d i) * jacobianMatrix (P.socCon i) q.1) (xStar, ωStar) :=
      ((((continuous_jacobianMatrix (hP.2.2 i)).matrix_transpose.matrix_mul
        continuous_const).matrix_mul (continuous_jacobianMatrix (hP.2.2 i))).comp
        continuous_fst).continuousAt
    exact (hnum.div hden hpos).smul hmat
  · simp only [hiB, ↓reduceIte]; exact continuousAt_const

/-- Feasibility measure `Q(x) = (1/2) ‖h(x)‖² + (1/2) ∑_i ‖Π_{K_i}(-g_i(x))‖²`. -/
noncomputable def feasibilityMeasure (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖P.eqCon x‖ ^ 2 +
    (1 / 2 : ℝ) * ∑ i : Fin r, ‖(euclideanLorentz (d i)).proj (-(P.socCon i x))‖ ^ 2

lemma feasibilityMeasure_def (x : EuclideanSpace ℝ (Fin n)) :
    P.feasibilityMeasure x = (1 / 2 : ℝ) * ‖P.eqCon x‖ ^ 2 +
      (1 / 2 : ℝ) * ∑ i : Fin r, ‖(euclideanLorentz (d i)).proj (-(P.socCon i x))‖ ^ 2 := rfl

theorem feasibilityMeasure_nonneg (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ P.feasibilityMeasure x := by
  rw [feasibilityMeasure_def]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖P.eqCon x‖ ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin r,
      ‖(euclideanLorentz (d i)).proj (-(P.socCon i x))‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact add_nonneg h1 h2

theorem feasibilityMeasure_eq_zero_iff_isFeasible (x : EuclideanSpace ℝ (Fin n)) :
    P.feasibilityMeasure x = 0 ↔ P.IsFeasible x := by
  rw [feasibilityMeasure_def, isFeasible_iff]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖P.eqCon x‖ ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin r,
      ‖(euclideanLorentz (d i)).proj (-(P.socCon i x))‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  constructor
  · intro hz
    have ha : (1 / 2 : ℝ) * ‖P.eqCon x‖ ^ 2 = 0 := by linarith
    have hb : (1 / 2 : ℝ) * ∑ i : Fin r,
        ‖(euclideanLorentz (d i)).proj (-(P.socCon i x))‖ ^ 2 = 0 := by linarith
    have heq0 : P.eqCon x = 0 := by
      have : ‖P.eqCon x‖ ^ 2 = 0 := by linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    have hsum0 : ∑ i : Fin r, ‖(euclideanLorentz (d i)).proj (-(P.socCon i x))‖ ^ 2 = 0 := by
      linarith
    have hi0 : ∀ i : Fin r, (euclideanLorentz (d i)).proj (-(P.socCon i x)) = 0 := fun i ↦ by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum0 i
        (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hterm)
    refine ⟨heq0, fun i ↦ ?_⟩
    have hpol := (euclideanLorentz (d i)).proj_eq_zero_iff.mp (hi0 i)
    rw [ProperCone.mem_polar_iff_neg_mem_innerDual,
      (isSelfDual_euclideanLorentz (d i)).innerDual_eq, neg_neg] at hpol
    exact hpol
  · rintro ⟨heq0, hg⟩
    have hsum0 : ∑ i : Fin r, ‖(euclideanLorentz (d i)).proj (-(P.socCon i x))‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hpol : -(P.socCon i x) ∈ (euclideanLorentz (d i)).polar := by
        rw [ProperCone.mem_polar_iff_neg_mem_innerDual,
          (isSelfDual_euclideanLorentz (d i)).innerDual_eq, neg_neg]
        exact hg i
      rw [(euclideanLorentz (d i)).proj_eq_zero_iff.mpr hpol, norm_zero, sq, mul_zero]
    rw [heq0, norm_zero, sq, mul_zero, mul_zero, hsum0, mul_zero, add_zero]

/-- Exact gradient of the feasibility measure `Q`:
`∇Q(x) = Dh(x)ᵀ h(x) - ∑_i Dg_i(x)ᵀ Π_{K_i}(-g_i(x))`. -/
theorem hasGradientAt_feasibilityMeasure (hP : P.IsC2) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt P.feasibilityMeasure
      ((fderiv ℝ P.eqCon x).adjoint (P.eqCon x) -
        ∑ i : Fin r, (fderiv ℝ (P.socCon i) x).adjoint
          ((euclideanLorentz (d i)).proj (-(P.socCon i x)))) x := by
  have heq : P.feasibilityMeasure = fun z ↦
      (1 / 2 : ℝ) * ‖P.eqCon z‖ ^ 2 +
        ∑ i : Fin r, (1 / 2 : ℝ) * ‖(euclideanLorentz (d i)).proj (-(P.socCon i z))‖ ^ 2 := by
    ext z; simp [feasibilityMeasure_def, Finset.mul_sum]
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  have hEq : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ‖P.eqCon z‖ ^ 2)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
        ((fderiv ℝ P.eqCon x).adjoint (P.eqCon x))) x := by
    have hns : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ⟪P.eqCon z, P.eqCon z⟫_ℝ)
        ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (P.eqCon x, P.eqCon x)).comp
          ((fderiv ℝ P.eqCon x).prod (fderiv ℝ P.eqCon x)))) x :=
      ((hP.differentiable_eqCon x).hasFDerivAt.inner ℝ
        (hP.differentiable_eqCon x).hasFDerivAt).const_mul (1 / 2 : ℝ)
    have hns' : (fun z ↦ (1 / 2 : ℝ) * ⟪P.eqCon z, P.eqCon z⟫_ℝ) =
        fun z ↦ (1 / 2 : ℝ) * ‖P.eqCon z‖ ^ 2 := by
      ext z; rw [real_inner_self_eq_norm_sq]
    rw [← hns']
    refine hns.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm (fderiv ℝ P.eqCon x v) (P.eqCon x)]
    ring
  have hSoc : ∀ i : Fin r, HasFDerivAt
      (fun z ↦ (1 / 2 : ℝ) * ‖(euclideanLorentz (d i)).proj (-(P.socCon i z))‖ ^ 2)
      (-((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
        ((fderiv ℝ (P.socCon i) x).adjoint ((euclideanLorentz (d i)).proj (-(P.socCon i x))))))
      x := fun i ↦ by
    have hproj := (hasGradientAt_halfNormProjSq_neg (isSelfDual_euclideanLorentz (d i))
      (P.socCon i x)).hasFDerivAt
    have hcomp := hproj.comp x (hP.differentiable_socCon i x).hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext v
    change ⟪-((euclideanLorentz (d i)).proj (-(P.socCon i x))),
        fderiv ℝ (P.socCon i) x v⟫_ℝ =
      -(⟪(fderiv ℝ (P.socCon i) x).adjoint ((euclideanLorentz (d i)).proj (-(P.socCon i x))),
        v⟫_ℝ)
    rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  have hSum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hSoc i
  have hTot := hEq.add hSum
  refine hTot.congr_fderiv ?_
  ext v
  simp only [add_apply, sum_apply, neg_apply, map_add, map_neg, map_sum,
    Finset.sum_neg_distrib, sub_eq_add_neg]

theorem continuous_gradient_feasibilityMeasure (hP : P.IsC2) :
    Continuous (gradient P.feasibilityMeasure) := by
  have heq : gradient P.feasibilityMeasure = fun x ↦
      (fderiv ℝ P.eqCon x).adjoint (P.eqCon x) -
        ∑ i : Fin r, (fderiv ℝ (P.socCon i) x).adjoint
          ((euclideanLorentz (d i)).proj (-(P.socCon i x))) :=
    funext fun x ↦ (P.hasGradientAt_feasibilityMeasure hP x).gradient
  rw [heq]
  have hAdjEq : Continuous (fun x ↦ (fderiv ℝ P.eqCon x).adjoint (P.eqCon x)) := by
    exact isBoundedBilinearMap_apply.continuous.comp
      ((ContinuousLinearMap.adjoint.continuous.comp
        (hP.2.1.continuous_fderiv (by norm_num))).prodMk hP.continuous_eqCon)
  have hAdjSoc : ∀ i : Fin r, Continuous (fun x ↦ (fderiv ℝ (P.socCon i) x).adjoint
      ((euclideanLorentz (d i)).proj (-(P.socCon i x)))) := fun i ↦ by
    have hproj : Continuous (fun x ↦ (euclideanLorentz (d i)).proj (-(P.socCon i x))) :=
      ((euclideanLorentz (d i)).lipschitzWith_one_proj.continuous).comp
        ((hP.continuous_socCon i).neg)
    exact isBoundedBilinearMap_apply.continuous.comp
      ((ContinuousLinearMap.adjoint.continuous.comp
        ((hP.2.2 i).continuous_fderiv (by norm_num))).prodMk hproj)
  exact hAdjEq.sub (continuous_finsetSum _ fun i _ ↦ hAdjSoc i)

end CalculusObjects

section OptimalityAndWCR

variable {n p r : ℕ} {d : Fin r → ℕ} (P : SocpProblem n p r d)

/-- Karush–Kuhn–Tucker (KKT) condition for `P` at `(x, μ, ω)`. -/
def IsKKTPoint (x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) : Prop :=
  P.IsFeasible x ∧ (∀ i, ω i ∈ euclideanLorentz (d i)) ∧
    P.lagrangianGrad x μ ω = 0 ∧ ∀ i, ⟪P.socCon i x, ω i⟫_ℝ = 0

lemma isKKTPoint_def (x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    P.IsKKTPoint x μ ω = (P.IsFeasible x ∧ (∀ i, ω i ∈ euclideanLorentz (d i)) ∧
      P.lagrangianGrad x μ ω = 0 ∧ ∀ i, ⟪P.socCon i x, ω i⟫_ℝ = 0) := rfl

@[simp, grind =] theorem isKKTPoint_iff (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    P.IsKKTPoint x μ ω ↔ P.IsFeasible x ∧ (∀ i, ω i ∈ euclideanLorentz (d i)) ∧
      P.lagrangianGrad x μ ω = 0 ∧ ∀ i, ⟪P.socCon i x, ω i⟫_ℝ = 0 := Iff.rfl

/-- Robinson Constraint Qualification at a feasible point `x`: `Dh(x)` has full row rank
(surjective) and there exists a direction `dVec` with `Dh(x) dVec = 0` and
`g_i(x) + Dg_i(x) dVec ∈ int(K_i)` for every `i`. -/
def HasRobinsonCQ (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsFeasible x ∧ Function.Surjective (fderiv ℝ P.eqCon x) ∧
    ∃ dVec : EuclideanSpace ℝ (Fin n),
      fderiv ℝ P.eqCon x dVec = 0 ∧
      ∀ i, P.socCon i x + fderiv ℝ (P.socCon i) x dVec ∈
        interior (euclideanLorentz (d i) : Set _)

lemma hasRobinsonCQ_def (x : EuclideanSpace ℝ (Fin n)) :
    P.HasRobinsonCQ x = (P.IsFeasible x ∧ Function.Surjective (fderiv ℝ P.eqCon x) ∧
      ∃ dVec : EuclideanSpace ℝ (Fin n),
        fderiv ℝ P.eqCon x dVec = 0 ∧
        ∀ i, P.socCon i x + fderiv ℝ (P.socCon i) x dVec ∈
          interior (euclideanLorentz (d i) : Set _)) := rfl

/-- Exact positive tangent cone of `euclideanLorentz m` at `0`: `posTangentConeAt K 0 = K`. -/
theorem posTangentConeAt_euclideanLorentz_zero (m : ℕ) :
    posTangentConeAt (euclideanLorentz m : Set (EuclideanSpace ℝ (Fin (m + 1)))) 0 =
      (euclideanLorentz m : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
  simpa using posTangentConeAt_cone_eq (euclideanLorentz m).isClosed (fun _ ht _ hx ↦
    (euclideanLorentz m).smul_mem hx ht) 0

/-- Exact positive tangent cone of `euclideanLorentz m` at an interior point `y ∈ int(K_m)`:
`posTangentConeAt K y = Set.univ`. -/
theorem posTangentConeAt_euclideanLorentz_of_mem_interior {m : ℕ}
    {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y ∈ interior (euclideanLorentz m : Set (EuclideanSpace ℝ (Fin (m + 1))))) :
    posTangentConeAt (euclideanLorentz m : Set (EuclideanSpace ℝ (Fin (m + 1)))) y = Set.univ := by
  ext v
  simp only [mem_univ, iff_true]
  rw [mem_posTangentConeAt_iff_exists_seq_pos]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  by_cases hv0 : v = 0
  · subst hv0
    refine ⟨fun k ↦ ((k : ℝ) + 1)⁻¹, fun _ ↦ 0, fun _ ↦ by positivity, ?_,
      tendsto_const_nhds, fun _ ↦ ?_⟩
    · simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    · simpa using interior_subset hy
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let c : ℝ := r / (2 * ‖v‖)
    have hc : 0 < c := by positivity
    refine ⟨fun k ↦ c / ((k : ℝ) + 1), fun _ ↦ v, fun _ ↦ by positivity, ?_,
      tendsto_const_nhds, fun k ↦ ?_⟩
    · have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := c)).mul h1
    · apply interior_subset
      apply hball
      dsimp only
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have hdiv : c / ((k : ℝ) + 1) ≤ c := div_le_self hc.le (by linarith)
      calc (c / ((k : ℝ) + 1)) * ‖v‖ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right hdiv hv_pos.le
        _ = r / 2 := by dsimp [c]; field_simp [hv_pos.ne']
        _ < r := half_lt_self hr

/-- Exact positive tangent cone of `euclideanLorentz m` at `y ∈ bd⁺(K_m)`:
`v ∈ T_K(y) ↔ 0 ≤ y ⬝ᵥ (Γ *ᵥ v)` (equivalently `⟪y, Γ v⟫ ≥ 0`). -/
theorem mem_posTangentConeAt_euclideanLorentz_of_mem_boundaryPos {m : ℕ}
    {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y ∈ (euclideanLorentz m).boundaryPos) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    v ∈ posTangentConeAt (euclideanLorentz m : Set (EuclideanSpace ℝ (Fin (m + 1)))) y ↔
      0 ≤ y.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ v.ofLp) := by
  have hy_eq : ‖WithLp.toLp 2 (socTail y.ofLp)‖ = y 0 :=
    (mem_boundaryPos_euclideanLorentz_iff.mp hy).1
  have hy0 : 0 < y 0 := by rw [← hy_eq]; exact (socTail_ne_zero_of_mem_boundaryPos hy).1
  have hy_sq : y.ofLp 0 ^ 2 = socTail y.ofLp ⬝ᵥ socTail y.ofLp := by
    rw [← norm_toLp_socTail_sq, hy_eq]
  have hlor : ∀ a b : EuclideanSpace ℝ (Fin (m + 1)),
      a.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ b.ofLp) =
        a 0 * b 0 - socTail a.ofLp ⬝ᵥ socTail b.ofLp := fun a b ↦ by
    rw [dotProduct_eq_head_add_socTail, lorentzSignature_mulVec_zero]
    have htail : socTail (Matrix.lorentzSignature m *ᵥ b.ofLp) = -socTail b.ofLp := by
      ext j; simp [socTail_apply]
    rw [htail, dotProduct_neg]; ring
  have hbilin := hlor y v
  constructor
  · intro hv
    rw [mem_posTangentConeAt_iff_exists_seq_pos] at hv
    obtain ⟨αSeq, vSeq, hα_pos, hα_lim, hv_lim, hmem⟩ := hv
    have hineq : ∀ k, 0 ≤ y.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ (vSeq k).ofLp) +
        (1 / 2 : ℝ) * αSeq k * (vSeq k).ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ (vSeq k).ofLp) := by
      intro k
      have hk := mem_euclideanLorentz_iff.mp (hmem k)
      have hsq : ‖WithLp.toLp 2 (socTail (y + αSeq k • vSeq k).ofLp)‖ ^ 2 ≤
          ((y + αSeq k • vSeq k) 0) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hk 2
      rw [norm_toLp_socTail_sq] at hsq
      have htail_add : socTail (y + αSeq k • vSeq k).ofLp =
          socTail y.ofLp + αSeq k • socTail (vSeq k).ofLp := by ext j; simp [socTail_apply]
      rw [htail_add] at hsq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, dotProduct_comm (socTail (vSeq k).ofLp) (socTail y.ofLp)]
        at hsq
      have hdiff : 2 * αSeq k * (y 0 * vSeq k 0 - socTail y.ofLp ⬝ᵥ socTail (vSeq k).ofLp) +
          αSeq k ^ 2 * (vSeq k 0 ^ 2 - socTail (vSeq k).ofLp ⬝ᵥ socTail (vSeq k).ofLp) ≥ 0 := by
        linarith [hy_sq]
      have hdiv := div_nonneg hdiff (by linarith [hα_pos k] : 0 ≤ 2 * αSeq k)
      rw [hlor y (vSeq k), hlor (vSeq k) (vSeq k)]
      have ha_ne : αSeq k ≠ 0 := (hα_pos k).ne'
      calc 0 ≤ (2 * αSeq k * (y 0 * vSeq k 0 - socTail y.ofLp ⬝ᵥ socTail (vSeq k).ofLp) +
            αSeq k ^ 2 * (vSeq k 0 ^ 2 - socTail (vSeq k).ofLp ⬝ᵥ socTail (vSeq k).ofLp)) /
            (2 * αSeq k) := hdiv
        _ = y 0 * vSeq k 0 - socTail y.ofLp ⬝ᵥ socTail (vSeq k).ofLp + (1 / 2 : ℝ) * αSeq k *
            (vSeq k 0 * vSeq k 0 - socTail (vSeq k).ofLp ⬝ᵥ socTail (vSeq k).ofLp) := by
            rw [← sq]; field_simp [ha_ne]
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin (m + 1)) ↦
        w.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ w.ofLp)) := by
      have h_eq : (fun w : EuclideanSpace ℝ (Fin (m + 1)) ↦
          w.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ w.ofLp)) =
          fun w ↦ w 0 ^ 2 - ‖WithLp.toLp 2 (socTail w.ofLp)‖ ^ 2 := by
        ext w; rw [hlor w w, norm_toLp_socTail_sq, sq]
      rw [h_eq]
      exact ((PiLp.continuous_apply 2 _ 0).pow 2).sub
        ((continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
          PiLp.continuous_apply 2 _ j.succ))).pow 2)
    have hcontL : Continuous (fun w : EuclideanSpace ℝ (Fin (m + 1)) ↦
        y.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ w.ofLp)) := by
      have h_eq : (fun w : EuclideanSpace ℝ (Fin (m + 1)) ↦
          y.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ w.ofLp)) =
          fun w ↦ y 0 * w 0 - ∑ j : Fin m, y j.succ * w j.succ := by
        ext w; rw [hlor y w, dotProduct]; simp [socTail_apply]
      rw [h_eq]
      exact (continuous_const.mul (PiLp.continuous_apply 2 _ 0)).sub
        (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (PiLp.continuous_apply 2 _ j.succ))
    have hlim : Tendsto (fun k ↦ y.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ (vSeq k).ofLp) +
        (1 / 2 : ℝ) * αSeq k * (vSeq k).ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ (vSeq k).ofLp))
        atTop (𝓝 (y.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ v.ofLp))) := by
      have h1 := (hcontL.tendsto v).comp hv_lim
      have h2 := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hα_lim).mul
        ((hcont.tendsto v).comp hv_lim)
      simpa using h1.add h2
    exact ge_of_tendsto hlim (.of_forall hineq)
  · intro hnn
    rw [mem_posTangentConeAt_iff_exists_seq_pos]
    let e0 : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 (1 : ℝ)
    let wSeq : ℕ → EuclideanSpace ℝ (Fin (m + 1)) := fun k ↦ v + ((k : ℝ) + 1)⁻¹ • e0
    have hw_lim : Tendsto wSeq atTop (𝓝 v) := by
      simpa [wSeq] using tendsto_const_nhds.add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const e0)
    have hpos_dir : ∀ k, 0 < y.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ (wSeq k).ofLp) := fun k ↦ by
      have hk0 : wSeq k 0 = v 0 + ((k : ℝ) + 1)⁻¹ := by simp [wSeq, e0]
      have hktail : socTail (wSeq k).ofLp = socTail v.ofLp := by
        ext j; simp [wSeq, e0, socTail_apply]
      rw [hlor y (wSeq k), hktail, hk0]
      have hposk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      nlinarith [hbilin]
    let α0 : ℕ → ℝ := fun k ↦
      min (y 0 / (2 * (‖wSeq k‖ + 1)))
        (min ((y.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ (wSeq k).ofLp)) /
            ((wSeq k).ofLp ⬝ᵥ (wSeq k).ofLp + 1))
          ((k : ℝ) + 1)⁻¹)
    have hα_pos : ∀ k, 0 < α0 k := fun k ↦ by
      refine lt_min (div_pos hy0 (by positivity)) (lt_min ?_ (by positivity))
      have hden : 0 < (wSeq k).ofLp ⬝ᵥ (wSeq k).ofLp + 1 := by
        have hdot : 0 ≤ (wSeq k).ofLp ⬝ᵥ (wSeq k).ofLp :=
          Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
        linarith
      exact div_pos (hpos_dir k) hden
    have hα_lim : Tendsto α0 atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ (hα_pos k).le)
        (fun k ↦ (min_le_right _ _).trans (min_le_right _ _))
        (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine ⟨α0, wSeq, hα_pos, hα_lim, hw_lim, fun k ↦ ?_⟩
    rw [SetLike.mem_coe, mem_euclideanLorentz_iff]
    have hα_bd1 : α0 k ≤ y 0 / (2 * (‖wSeq k‖ + 1)) := min_le_left _ _
    have hα_bd2 : α0 k ≤ (y.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ (wSeq k).ofLp)) /
        ((wSeq k).ofLp ⬝ᵥ (wSeq k).ofLp + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have hhead_nn : 0 ≤ (y + α0 k • wSeq k) 0 := by
      change 0 ≤ y 0 + α0 k * wSeq k 0
      have hw0 : |wSeq k 0| ≤ ‖wSeq k‖ := PiLp.norm_apply_le (wSeq k) 0
      have hmul : α0 k * |wSeq k 0| ≤ y 0 / 2 := by
        calc α0 k * |wSeq k 0|
            ≤ (y 0 / (2 * (‖wSeq k‖ + 1))) * ‖wSeq k‖ :=
                mul_le_mul hα_bd1 hw0 (abs_nonneg _) (by positivity)
          _ ≤ (y 0 / (2 * (‖wSeq k‖ + 1))) * (‖wSeq k‖ + 1) := by gcongr; linarith
          _ = y 0 / 2 := by field_simp
      have hneg : -(α0 k * |wSeq k 0|) ≤ α0 k * wSeq k 0 := by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) (hα_pos k).le
      linarith
    have hsq : ‖WithLp.toLp 2 (socTail (y + α0 k • wSeq k).ofLp)‖ ^ 2 ≤
        ((y + α0 k • wSeq k) 0) ^ 2 := by
      rw [norm_toLp_socTail_sq]
      have htail_add : socTail (y + α0 k • wSeq k).ofLp =
          socTail y.ofLp + α0 k • socTail (wSeq k).ofLp := by ext j; simp [socTail_apply]
      rw [htail_add]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, dotProduct_comm (socTail (wSeq k).ofLp) (socTail y.ofLp)]
      have hlin1 := hlor y (wSeq k)
      have hdom : α0 k * ((wSeq k).ofLp ⬝ᵥ (wSeq k).ofLp + 1) ≤
          y.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ (wSeq k).ofLp) := by
        have hden : 0 < (wSeq k).ofLp ⬝ᵥ (wSeq k).ofLp + 1 := by
          have : 0 ≤ (wSeq k).ofLp ⬝ᵥ (wSeq k).ofLp :=
            Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
          linarith
        exact (le_div_iff₀ hden).mp hα_bd2
      have hquad_le : -(wSeq k 0 ^ 2 - socTail (wSeq k).ofLp ⬝ᵥ socTail (wSeq k).ofLp) ≤
          (wSeq k).ofLp ⬝ᵥ (wSeq k).ofLp + 1 := by
        rw [dotProduct_eq_head_add_socTail]
        have h1 : 0 ≤ wSeq k 0 ^ 2 := sq_nonneg _
        have h2 : 0 ≤ socTail (wSeq k).ofLp ⬝ᵥ socTail (wSeq k).ofLp := by
          rw [← norm_toLp_socTail_sq]; exact sq_nonneg _
        nlinarith
      have hmul_le : α0 k * -(wSeq k 0 ^ 2 - socTail (wSeq k).ofLp ⬝ᵥ socTail (wSeq k).ofLp) ≤
          y 0 * wSeq k 0 - socTail y.ofLp ⬝ᵥ socTail (wSeq k).ofLp :=
        (mul_le_mul_of_nonneg_left hquad_le (hα_pos k).le).trans (hlin1 ▸ hdom)
      have h1 : 0 ≤ α0 k * (y 0 * wSeq k 0 - socTail y.ofLp ⬝ᵥ socTail (wSeq k).ofLp) := by
        have hpos_m := hpos_dir k; rw [hlin1] at hpos_m; exact mul_nonneg (hα_pos k).le hpos_m.le
      have h2 : α0 k ^ 2 * -(wSeq k 0 ^ 2 - socTail (wSeq k).ofLp ⬝ᵥ socTail (wSeq k).ofLp) ≤
          α0 k * (y 0 * wSeq k 0 - socTail y.ofLp ⬝ᵥ socTail (wSeq k).ofLp) := by
        rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left hmul_le (hα_pos k).le
      have hdiff_eq : (y 0 + α0 k * wSeq k 0) ^ 2 - (socTail y.ofLp ⬝ᵥ socTail y.ofLp +
          2 * (α0 k * (socTail y.ofLp ⬝ᵥ socTail (wSeq k).ofLp)) +
          α0 k * (α0 k * (socTail (wSeq k).ofLp ⬝ᵥ socTail (wSeq k).ofLp))) =
          (y 0 ^ 2 - socTail y.ofLp ⬝ᵥ socTail y.ofLp) +
            (2 * α0 k * (y 0 * wSeq k 0 - socTail y.ofLp ⬝ᵥ socTail (wSeq k).ofLp) +
              α0 k ^ 2 * (wSeq k 0 ^ 2 - socTail (wSeq k).ofLp ⬝ᵥ socTail (wSeq k).ofLp)) := by
        ring
      have hy0_diff : 0 ≤ y 0 ^ 2 - socTail y.ofLp ⬝ᵥ socTail y.ofLp := by
        rw [← hy_sq]; ring_nf; rfl
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) hhead_nn).mp hsq

/-- Critical cone `C(x)` of `P` at `x`: directions `dVec` with `⟪∇f(x), dVec⟫ = 0`,
`Dh(x) dVec = 0`, and `Dg_i(x) dVec ∈ posTangentConeAt K_i (g_i(x))` for every `i`. -/
def criticalCone (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {dVec | ⟪gradient P.obj x, dVec⟫_ℝ = 0 ∧ fderiv ℝ P.eqCon x dVec = 0 ∧
    ∀ i, fderiv ℝ (P.socCon i) x dVec ∈
      posTangentConeAt (euclideanLorentz (d i) : Set _) (P.socCon i x)}

@[simp, grind =] theorem mem_criticalCone_iff {x dVec : EuclideanSpace ℝ (Fin n)} :
    dVec ∈ P.criticalCone x ↔
      ⟪gradient P.obj x, dVec⟫_ℝ = 0 ∧ fderiv ℝ P.eqCon x dVec = 0 ∧
        ∀ i, fderiv ℝ (P.socCon i) x dVec ∈
          posTangentConeAt (euclideanLorentz (d i) : Set _) (P.socCon i x) := Iff.rfl

/-- Basic Second-Order Necessary Condition (BSONC) at a feasible point `x`. -/
def IsBSONC (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsFeasible x ∧ ∀ dVec ∈ P.criticalCone x,
    ∃ (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))),
      P.IsKKTPoint x μ ω ∧
      0 ≤ dVec.ofLp ⬝ᵥ ((P.lagrangianHessian x μ ω + P.sigmaTermAt x x ω) *ᵥ dVec.ofLp)

@[simp, grind =] theorem isBSONC_iff (x : EuclideanSpace ℝ (Fin n)) :
    P.IsBSONC x ↔ P.IsFeasible x ∧ ∀ dVec ∈ P.criticalCone x,
      ∃ (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))),
        P.IsKKTPoint x μ ω ∧
        0 ≤ dVec.ofLp ⬝ᵥ ((P.lagrangianHessian x μ ω + P.sigmaTermAt x x ω) *ᵥ dVec.ofLp) :=
  Iff.rfl

/-- Critical subspace `S(x)` of `P` at `x`: `Dh(x) dVec = 0`, `Dg_i(x) dVec = 0` for `i ∈ I_0(x)`,
and `g_i(x)ᵀ Γ_i Dg_i(x) dVec = 0` for `i ∈ I_B(x)`. -/
noncomputable def criticalSubspace (x : EuclideanSpace ℝ (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {dVec | fderiv ℝ P.eqCon x dVec = 0 ∧
    (∀ i ∈ P.zeroActiveSet x, fderiv ℝ (P.socCon i) x dVec = 0) ∧
    (∀ i ∈ P.bdPosActiveSet x,
      (P.socCon i x).ofLp ⬝ᵥ (Matrix.lorentzSignature (d i) *ᵥ
        (fderiv ℝ (P.socCon i) x dVec).ofLp) = 0)}
  add_mem' {a b} ha hb := by
    refine ⟨by simp [ha.1, hb.1], fun i hi ↦ by simp [ha.2.1 i hi, hb.2.1 i hi], fun i hi ↦ ?_⟩
    simp only [map_add, WithLp.ofLp_add, Matrix.mulVec_add, dotProduct_add,
      ha.2.2 i hi, hb.2.2 i hi, add_zero]
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    refine ⟨by simp [ha.1], fun i hi ↦ by simp [ha.2.1 i hi], fun i hi ↦ ?_⟩
    simp only [map_smul, WithLp.ofLp_smul, Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul, ha.2.2 i hi, mul_zero]

@[simp, grind =] theorem mem_criticalSubspace_iff {x dVec : EuclideanSpace ℝ (Fin n)} :
    dVec ∈ P.criticalSubspace x ↔
      fderiv ℝ P.eqCon x dVec = 0 ∧
      (∀ i ∈ P.zeroActiveSet x, fderiv ℝ (P.socCon i) x dVec = 0) ∧
      (∀ i ∈ P.bdPosActiveSet x,
        (P.socCon i x).ofLp ⬝ᵥ (Matrix.lorentzSignature (d i) *ᵥ
          (fderiv ℝ (P.socCon i) x dVec).ofLp) = 0) := Iff.rfl

/-- At any KKT point `(x, μ, ω)`, the critical subspace `S(x)` equals `C(x) ∩ -C(x)`. -/
theorem criticalSubspace_eq_criticalCone_inter_neg (hP : P.IsC2)
    {x : EuclideanSpace ℝ (Fin n)} {μ : EuclideanSpace ℝ (Fin p)}
    {ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    (hkkt : P.IsKKTPoint x μ ω) :
    (P.criticalSubspace x : Set (EuclideanSpace ℝ (Fin n))) =
      P.criticalCone x ∩ -(P.criticalCone x) := by
  ext dVec
  rw [SetLike.mem_coe, mem_criticalSubspace_iff, mem_inter_iff, Set.mem_neg,
    mem_criticalCone_iff, mem_criticalCone_iff]
  constructor
  · rintro ⟨hd_eq, hd_0, hd_B⟩
    have hgrad0 : ⟪gradient P.obj x, dVec⟫_ℝ = 0 := by
      have hL : ⟪P.lagrangianGrad x μ ω, dVec⟫_ℝ = 0 := by rw [hkkt.2.2.1, inner_zero_left]
      rw [P.lagrangianGrad_eq hP] at hL
      simp only [inner_sub_left, inner_add_left, sum_inner,
        ContinuousLinearMap.adjoint_inner_left] at hL
      have heq0 : ⟪μ, fderiv ℝ P.eqCon x dVec⟫_ℝ = 0 := by rw [hd_eq, inner_zero_right]
      have hsoc0 : ∀ i : Fin r, ⟪ω i, fderiv ℝ (P.socCon i) x dVec⟫_ℝ = 0 := fun i ↦ by
        rcases P.mem_activeSets_of_isFeasible hkkt.1 i with hi0 | hiB | hiI
        · rw [hd_0 i hi0, inner_zero_right]
        · have hcompl : ⟪P.socCon i x, ω i⟫_ℝ = 0 := hkkt.2.2.2 i
          have hgi := P.pos_head_and_norm_tail_of_mem_bdPosActiveSet hiB
          have hω_mem := mem_euclideanLorentz_iff.mp (hkkt.2.1 i)
          have hinner_exp : P.socCon i x 0 * ω i 0 +
              socTail (P.socCon i x).ofLp ⬝ᵥ socTail (ω i).ofLp = 0 := by
            rw [← dotProduct_eq_head_add_socTail]
            simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using
              hcompl
          have hcs := abs_real_inner_le_norm (WithLp.toLp 2 (socTail (P.socCon i x).ofLp))
            (WithLp.toLp 2 (socTail (ω i).ofLp))
          have hcs' : |socTail (P.socCon i x).ofLp ⬝ᵥ socTail (ω i).ofLp| ≤
              ‖WithLp.toLp 2 (socTail (P.socCon i x).ofLp)‖ *
              ‖WithLp.toLp 2 (socTail (ω i).ofLp)‖ := by
            simpa [PiLp.inner_apply, dotProduct, mul_comm] using hcs
          have htail_eq : -(socTail (P.socCon i x).ofLp ⬝ᵥ socTail (ω i).ofLp) =
              P.socCon i x 0 * ω i 0 := by linarith
          have hnorm_eq : ‖WithLp.toLp 2 (socTail (ω i).ofLp)‖ = ω i 0 := by
            have h1 : P.socCon i x 0 * ω i 0 ≤
                P.socCon i x 0 * ‖WithLp.toLp 2 (socTail (ω i).ofLp)‖ := by
              rw [← htail_eq, ← hgi.2.2.2]
              exact (abs_le.mp hcs').2 |> fun _ ↦ by
                linarith [neg_le_abs (socTail (P.socCon i x).ofLp ⬝ᵥ socTail (ω i).ofLp)]
            exact le_antisymm hω_mem (le_of_mul_le_mul_left h1 hgi.2.1)
          have hcol : ω i 0 • socTail (P.socCon i x).ofLp +
              P.socCon i x 0 • socTail (ω i).ofLp = 0 := by
            have hnorm_sq : ‖ω i 0 • WithLp.toLp 2 (socTail (P.socCon i x).ofLp) +
                P.socCon i x 0 • WithLp.toLp 2 (socTail (ω i).ofLp)‖ ^ 2 = 0 := by
              rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
                real_inner_smul_right, Real.norm_of_nonneg ((norm_nonneg _).trans hω_mem),
                Real.norm_of_nonneg hgi.2.1.le, hgi.2.2.2, hnorm_eq]
              have hin : ⟪WithLp.toLp 2 (socTail (P.socCon i x).ofLp),
                  WithLp.toLp 2 (socTail (ω i).ofLp)⟫_ℝ = -(P.socCon i x 0 * ω i 0) := by
                have hin_dot : ⟪WithLp.toLp 2 (socTail (P.socCon i x).ofLp),
                    WithLp.toLp 2 (socTail (ω i).ofLp)⟫_ℝ =
                    socTail (P.socCon i x).ofLp ⬝ᵥ socTail (ω i).ofLp := by
                  simp [PiLp.inner_apply, dotProduct, mul_comm]
                linarith [htail_eq, hin_dot]
              rw [hin]
              ring
            have h0 : ω i 0 • WithLp.toLp 2 (socTail (P.socCon i x).ofLp) +
                P.socCon i x 0 • WithLp.toLp 2 (socTail (ω i).ofLp) = 0 :=
              norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
            ext j
            exact congrArg (fun v : EuclideanSpace ℝ (Fin (d i)) ↦ v j) h0
          have hω_scale : (P.socCon i x 0) • (ω i).ofLp =
              (ω i 0) • (Matrix.lorentzSignature (d i) *ᵥ (P.socCon i x).ofLp) := by
            ext j
            refine Fin.cases ?_ (fun ℓ ↦ ?_) j
            · simp [Matrix.lorentzSignature_mulVec_zero]; ring
            · have hℓ := congrFun hcol ℓ
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
                socTail_apply] at hℓ
              simp only [Pi.smul_apply, smul_eq_mul, lorentzSignature_mulVec_succ]
              linarith
          have hdB := hd_B i hiB
          have hmul : (P.socCon i x 0) * ⟪ω i, fderiv ℝ (P.socCon i) x dVec⟫_ℝ = 0 := by
            have h1 : ⟪ω i, fderiv ℝ (P.socCon i) x dVec⟫_ℝ =
                (ω i).ofLp ⬝ᵥ (fderiv ℝ (P.socCon i) x dVec).ofLp := by
              simp [PiLp.inner_apply, dotProduct, mul_comm]
            have hsym : (Matrix.lorentzSignature (d i) *ᵥ (P.socCon i x).ofLp) ⬝ᵥ
                (fderiv ℝ (P.socCon i) x dVec).ofLp =
                (P.socCon i x).ofLp ⬝ᵥ
                  (Matrix.lorentzSignature (d i) *ᵥ (fderiv ℝ (P.socCon i) x dVec).ofLp) := by
              rw [← Matrix.lorentzSignature_transpose (d i), Matrix.mulVec_transpose,
                ← Matrix.dotProduct_mulVec, Matrix.lorentzSignature_transpose]
            rw [h1, ← smul_eq_mul, ← smul_dotProduct, hω_scale, smul_dotProduct, hsym, hdB,
              smul_zero]
          exact (mul_eq_zero.mp hmul).resolve_left hgi.2.1.ne'
        · have hpol : ω i = 0 := by
            have hcompl : ⟪P.socCon i x, ω i⟫_ℝ = 0 := hkkt.2.2.2 i
            have hint := mem_interior_euclideanLorentz_iff.mp hiI
            have hω_mem := mem_euclideanLorentz_iff.mp (hkkt.2.1 i)
            have hcs := abs_real_inner_le_norm (WithLp.toLp 2 (socTail (P.socCon i x).ofLp))
              (WithLp.toLp 2 (socTail (ω i).ofLp))
            have hcs' : |socTail (P.socCon i x).ofLp ⬝ᵥ socTail (ω i).ofLp| ≤
                ‖WithLp.toLp 2 (socTail (P.socCon i x).ofLp)‖ *
                ‖WithLp.toLp 2 (socTail (ω i).ofLp)‖ := by
              simpa [PiLp.inner_apply, dotProduct, mul_comm] using hcs
            have hinner_exp : P.socCon i x 0 * ω i 0 +
                socTail (P.socCon i x).ofLp ⬝ᵥ socTail (ω i).ofLp = 0 := by
              rw [← dotProduct_eq_head_add_socTail]
              simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using
                hcompl
            have hω0_le : ω i 0 = 0 := by
              by_contra hne
              have hω_pos : 0 < ω i 0 := lt_of_le_of_ne ((norm_nonneg _).trans hω_mem) (Ne.symm hne)
              have h1 : ‖WithLp.toLp 2 (socTail (P.socCon i x).ofLp)‖ *
                  ‖WithLp.toLp 2 (socTail (ω i).ofLp)‖ < P.socCon i x 0 * ω i 0 := by
                have ha := mul_lt_mul_of_pos_right hint hω_pos
                exact (mul_le_mul_of_nonneg_left hω_mem (norm_nonneg _)).trans_lt ha
              linarith [(abs_le.mp hcs').1]
            have htail0 : socTail (ω i).ofLp = 0 := by
              have hn0 : ‖WithLp.toLp 2 (socTail (ω i).ofLp)‖ = 0 :=
                le_antisymm (hω0_le ▸ hω_mem) (norm_nonneg _)
              ext j
              exact congrArg (fun v : EuclideanSpace ℝ (Fin (d i)) ↦ v j) (norm_eq_zero.mp hn0)
            ext j
            refine Fin.cases hω0_le (fun ℓ ↦ congrFun htail0 ℓ) j
          rw [hpol, inner_zero_left]
      simp only [heq0, hsoc0, Finset.sum_const_zero, add_zero, sub_zero] at hL
      exact hL
    have htan : ∀ (s : ℝ), s = 1 ∨ s = -1 → ∀ i,
        fderiv ℝ (P.socCon i) x (s • dVec) ∈
          posTangentConeAt (euclideanLorentz (d i) : Set _) (P.socCon i x) := fun s _ i ↦ by
      rcases P.mem_activeSets_of_isFeasible hkkt.1 i with hi0 | hiB | hiI
      · have h0 : fderiv ℝ (P.socCon i) x (s • dVec) = 0 := by rw [map_smul, hd_0 i hi0, smul_zero]
        rw [hi0, posTangentConeAt_euclideanLorentz_zero, h0, SetLike.mem_coe]
        exact (euclideanLorentz (d i)).zero_mem
      · rw [mem_posTangentConeAt_euclideanLorentz_of_mem_boundaryPos hiB, map_smul,
          WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hd_B i hiB, mul_zero]
      · rw [posTangentConeAt_euclideanLorentz_of_mem_interior hiI]
        exact mem_univ _
    refine ⟨⟨hgrad0, hd_eq, by simpa using htan 1 (Or.inl rfl)⟩,
      ⟨by rw [inner_neg_right, hgrad0, neg_zero], by rw [map_neg, hd_eq, neg_zero],
        by simpa using htan (-1) (Or.inr rfl)⟩⟩
  · rintro ⟨⟨_, hd_eq, htan_pos⟩, ⟨_, _, htan_neg⟩⟩
    refine ⟨hd_eq, fun i hi0 ↦ ?_, fun i hiB ↦ ?_⟩
    · have hp := htan_pos i
      have hn := htan_neg i
      rw [hi0, posTangentConeAt_euclideanLorentz_zero, SetLike.mem_coe] at hp hn
      rw [map_neg] at hn
      exact (isSalient_euclideanLorentz (d i)) hp hn
    · have hp := htan_pos i
      have hn := htan_neg i
      rw [mem_posTangentConeAt_euclideanLorentz_of_mem_boundaryPos hiB] at hp hn
      rw [map_neg, WithLp.ofLp_neg, Matrix.mulVec_neg, dotProduct_neg] at hn
      linarith

/-- Weak Second-Order Necessary Condition (WSONC) at a KKT triple `(x, μ, ω)`. -/
def IsWSONC (x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) : Prop :=
  P.IsKKTPoint x μ ω ∧ ∀ dVec ∈ P.criticalSubspace x,
    0 ≤ dVec.ofLp ⬝ᵥ ((P.lagrangianHessian x μ ω + P.sigmaTermAt x x ω) *ᵥ dVec.ofLp)

lemma isWSONC_def (x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    P.IsWSONC x μ ω = (P.IsKKTPoint x μ ω ∧ ∀ dVec ∈ P.criticalSubspace x,
      0 ≤ dVec.ofLp ⬝ᵥ ((P.lagrangianHessian x μ ω + P.sigmaTermAt x x ω) *ᵥ dVec.ofLp)) := rfl

@[simp, grind =] theorem isWSONC_iff (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin p)) (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    P.IsWSONC x μ ω ↔ P.IsKKTPoint x μ ω ∧ ∀ dVec ∈ P.criticalSubspace x,
      0 ≤ dVec.ofLp ⬝ᵥ ((P.lagrangianHessian x μ ω + P.sigmaTermAt x x ω) *ᵥ dVec.ofLp) :=
  Iff.rfl

/-- Row-index type for the WCR matrix, combining `Fin p` (equalities), `Fin r` conic blocks,
and `Fin r` boundary-normal rows (with inactive indices zero-padded in `wcrMatrix`). -/
abbrev WcrRowIndex (p r : ℕ) (d : Fin r → ℕ) : Type :=
  Fin p ⊕ (Σ i : Fin r, Fin (d i + 1)) ⊕ Fin r

/-- Stacked constraint-Jacobian matrix at `x` relative to the active sets of `xStar`, whose
row-span rank is locally constant iff WCR holds at `xStar` (zero-padded on inactive indices). -/
noncomputable def wcrMatrix (xStar x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin (Fintype.card (WcrRowIndex p r d))) (Fin n) ℝ := by
  classical
  let e : WcrRowIndex p r d ≃ Fin (Fintype.card (WcrRowIndex p r d)) := Fintype.equivFin _
  exact Matrix.of fun k j ↦
    match e.symm k with
    | Sum.inl row => jacobianMatrix P.eqCon x row j
    | Sum.inr (Sum.inl ⟨i, row⟩) =>
        if i ∈ P.zeroActiveSet xStar then jacobianMatrix (P.socCon i) x row j else 0
    | Sum.inr (Sum.inr i) =>
        if i ∈ P.bdPosActiveSet xStar then
          ((jacobianMatrix (P.socCon i) x)ᵀ *ᵥ
            (Matrix.lorentzSignature (d i) *ᵥ socBoundaryTilde (P.socCon i x).ofLp)) j
        else 0

private lemma wcrMatrix_apply_eq (xStar x : EuclideanSpace ℝ (Fin n))
    (k : Fin (Fintype.card (WcrRowIndex p r d))) (j : Fin n)
    [DecidablePred (· ∈ P.zeroActiveSet xStar)] [DecidablePred (· ∈ P.bdPosActiveSet xStar)] :
    P.wcrMatrix xStar x k j =
      match (Fintype.equivFin (WcrRowIndex p r d)).symm k with
      | Sum.inl row => jacobianMatrix P.eqCon x row j
      | Sum.inr (Sum.inl ⟨i, row⟩) =>
          if i ∈ P.zeroActiveSet xStar then jacobianMatrix (P.socCon i) x row j else 0
      | Sum.inr (Sum.inr i) =>
          if i ∈ P.bdPosActiveSet xStar then
            ((jacobianMatrix (P.socCon i) x)ᵀ *ᵥ
              (Matrix.lorentzSignature (d i) *ᵥ socBoundaryTilde (P.socCon i x).ofLp)) j
          else 0 := by
  dsimp only [wcrMatrix, Matrix.of_apply]
  cases (Fintype.equivFin (WcrRowIndex p r d)).symm k with
  | inl row => rfl
  | inr rest =>
    cases rest with
    | inl pair => exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
    | inr i => exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Weak Constant Rank (WCR) property at `xStar`: the rank of `wcrMatrix P xStar x` is constant on
a neighborhood of `xStar`. -/
def HasWCR (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsFeasible xStar ∧
    ∀ᶠ x in 𝓝 xStar, Matrix.rank (P.wcrMatrix xStar x) = Matrix.rank (P.wcrMatrix xStar xStar)

lemma hasWCR_def (xStar : EuclideanSpace ℝ (Fin n)) :
    P.HasWCR xStar = (P.IsFeasible xStar ∧
      ∀ᶠ x in 𝓝 xStar,
        Matrix.rank (P.wcrMatrix xStar x) = Matrix.rank (P.wcrMatrix xStar xStar)) := rfl

@[simp, grind =] theorem hasWCR_iff (xStar : EuclideanSpace ℝ (Fin n)) :
    P.HasWCR xStar ↔ P.IsFeasible xStar ∧
      ∀ᶠ x in 𝓝 xStar,
        Matrix.rank (P.wcrMatrix xStar x) = Matrix.rank (P.wcrMatrix xStar xStar) := Iff.rfl

/-- Parametric kernel subspace `S(x, x^*)` from Lemma 4.2. -/
def parametricSubspace (xStar x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {dVec | fderiv ℝ P.eqCon x dVec = 0 ∧
    (∀ i ∈ P.zeroActiveSet xStar, fderiv ℝ (P.socCon i) x dVec = 0) ∧
    (∀ i ∈ P.bdPosActiveSet xStar,
      (socBoundaryTilde (P.socCon i x).ofLp) ⬝ᵥ (Matrix.lorentzSignature (d i) *ᵥ
        (fderiv ℝ (P.socCon i) x dVec).ofLp) = 0)}

@[simp, grind =] theorem mem_parametricSubspace_iff
    {xStar x dVec : EuclideanSpace ℝ (Fin n)} :
    dVec ∈ P.parametricSubspace xStar x ↔
      fderiv ℝ P.eqCon x dVec = 0 ∧
      (∀ i ∈ P.zeroActiveSet xStar, fderiv ℝ (P.socCon i) x dVec = 0) ∧
      (∀ i ∈ P.bdPosActiveSet xStar,
        (socBoundaryTilde (P.socCon i x).ofLp) ⬝ᵥ (Matrix.lorentzSignature (d i) *ᵥ
          (fderiv ℝ (P.socCon i) x dVec).ofLp) = 0) := Iff.rfl

theorem parametricSubspace_self_eq (xStar : EuclideanSpace ℝ (Fin n)) :
    P.parametricSubspace xStar xStar =
      (P.criticalSubspace xStar : Set (EuclideanSpace ℝ (Fin n))) := by
  ext dVec
  rw [mem_parametricSubspace_iff, SetLike.mem_coe, mem_criticalSubspace_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun i hiB ↦ ?_
  have htilde : socBoundaryTilde (P.socCon i xStar).ofLp = (P.socCon i xStar).ofLp := by
    have heq := (P.pos_head_and_norm_tail_of_mem_bdPosActiveSet hiB).2.2.2
    ext j
    refine Fin.cases ?_ (fun _ ↦ rfl) j
    simpa [socBoundaryTilde_zero] using heq
  rw [htilde]

theorem parametricSubspace_eq_ker_wcrMatrix (xStar x : EuclideanSpace ℝ (Fin n)) :
    P.parametricSubspace xStar x =
      {dVec : EuclideanSpace ℝ (Fin n) | P.wcrMatrix xStar x *ᵥ dVec.ofLp = 0} := by
  classical
  ext dVec
  rw [mem_parametricSubspace_iff, Set.mem_ofPred_eq]
  let e : WcrRowIndex p r d ≃ Fin (Fintype.card (WcrRowIndex p r d)) := Fintype.equivFin _
  have hrow_dot : ∀ idx, (P.wcrMatrix xStar x).row idx ⬝ᵥ dVec.ofLp =
      match e.symm idx with
      | Sum.inl row => (fderiv ℝ P.eqCon x dVec).ofLp row
      | Sum.inr (Sum.inl ⟨i, row⟩) =>
          if i ∈ P.zeroActiveSet xStar then (fderiv ℝ (P.socCon i) x dVec).ofLp row else 0
      | Sum.inr (Sum.inr i) =>
          if i ∈ P.bdPosActiveSet xStar then
            (socBoundaryTilde (P.socCon i x).ofLp) ⬝ᵥ (Matrix.lorentzSignature (d i) *ᵥ
              (fderiv ℝ (P.socCon i) x dVec).ofLp)
          else 0 := fun idx ↦ by
    have hvec : (P.wcrMatrix xStar x).row idx = fun j ↦ P.wcrMatrix xStar x idx j := rfl
    simp only [hvec, P.wcrMatrix_apply_eq]
    cases hsym : e.symm idx with
    | inl row =>
        simp [← jacobianMatrix_mulVec P.eqCon x dVec, Matrix.mulVec]
    | inr rest =>
      cases rest with
      | inl pair =>
        rcases pair with ⟨i, row⟩
        by_cases hi : i ∈ P.zeroActiveSet xStar
        · simp only [hi, ↓reduceIte]
          simp [← jacobianMatrix_mulVec (P.socCon i) x dVec, Matrix.mulVec]
        · simp only [hi, ↓reduceIte, dotProduct, zero_mul, Finset.sum_const_zero]
      | inr i =>
        by_cases hi : i ∈ P.bdPosActiveSet xStar
        · simp only [hi, ↓reduceIte]
          rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
            ← jacobianMatrix_mulVec (P.socCon i) x dVec,
            ← Matrix.lorentzSignature_transpose (d i), Matrix.mulVec_transpose,
            ← Matrix.dotProduct_mulVec, Matrix.lorentzSignature_transpose]
        · simp only [hi, ↓reduceIte, dotProduct, zero_mul, Finset.sum_const_zero]
  have hmul : P.wcrMatrix xStar x *ᵥ dVec.ofLp = 0 ↔
      ∀ k : WcrRowIndex p r d,
        match k with
        | Sum.inl row => (fderiv ℝ P.eqCon x dVec).ofLp row = 0
        | Sum.inr (Sum.inl ⟨i, row⟩) =>
            i ∈ P.zeroActiveSet xStar → (fderiv ℝ (P.socCon i) x dVec).ofLp row = 0
        | Sum.inr (Sum.inr i) =>
            i ∈ P.bdPosActiveSet xStar →
              (socBoundaryTilde (P.socCon i x).ofLp) ⬝ᵥ (Matrix.lorentzSignature (d i) *ᵥ
                (fderiv ℝ (P.socCon i) x dVec).ofLp) = 0 := by
    rw [funext_iff]
    refine ⟨fun h k ↦ ?_, fun h idx ↦ ?_⟩
    · have hk := h (e k)
      change (P.wcrMatrix xStar x).row (e k) ⬝ᵥ dVec.ofLp = 0 at hk
      rw [hrow_dot (e k), show e.symm (e k) = k from e.symm_apply_apply k] at hk
      rcases k with row | ⟨i, row⟩ | i
      · exact hk
      · intro hi; simpa [hi] using hk
      · intro hi; simpa [hi] using hk
    · change (P.wcrMatrix xStar x).row idx ⬝ᵥ dVec.ofLp = 0
      rw [hrow_dot idx]
      have hk := h (e.symm idx)
      cases hsym : e.symm idx with
      | inl row => rw [hsym] at hk; exact hk
      | inr rest =>
        cases rest with
        | inl pair =>
          rcases pair with ⟨i, row⟩
          rw [hsym] at hk
          by_cases hi : i ∈ P.zeroActiveSet xStar <;> simp [hi, hk]
        | inr i =>
          rw [hsym] at hk
          by_cases hi : i ∈ P.bdPosActiveSet xStar <;> simp [hi, hk]
  rw [hmul]
  constructor
  · rintro ⟨h1, h2, h3⟩ (row | ⟨i, row⟩ | i)
    · exact congrFun (congrArg WithLp.ofLp h1) row
    · exact fun hi ↦ congrFun (congrArg WithLp.ofLp (h2 i hi)) row
    · exact fun hi ↦ h3 i hi
  · intro h
    refine ⟨WithLp.ofLp_injective 2 (funext fun row ↦ h (Sum.inl row)),
      fun i hi ↦ WithLp.ofLp_injective 2 (funext fun row ↦ h (Sum.inr (Sum.inl ⟨i, row⟩)) hi),
      fun i hi ↦ h (Sum.inr (Sum.inr i)) hi⟩

theorem continuous_wcrMatrix (hP : P.IsC2) (xStar : EuclideanSpace ℝ (Fin n)) :
    Continuous (P.wcrMatrix xStar) := by
  classical
  refine continuous_matrix fun k j ↦ ?_
  have heq : (fun x ↦ P.wcrMatrix xStar x k j) = fun x ↦
      match (Fintype.equivFin (WcrRowIndex p r d)).symm k with
      | Sum.inl row => jacobianMatrix P.eqCon x row j
      | Sum.inr (Sum.inl ⟨i, row⟩) =>
          if i ∈ P.zeroActiveSet xStar then jacobianMatrix (P.socCon i) x row j else 0
      | Sum.inr (Sum.inr i) =>
          if i ∈ P.bdPosActiveSet xStar then
            ((jacobianMatrix (P.socCon i) x)ᵀ *ᵥ
              (Matrix.lorentzSignature (d i) *ᵥ socBoundaryTilde (P.socCon i x).ofLp)) j
          else 0 :=
    funext fun x ↦ P.wcrMatrix_apply_eq xStar x k j
  rw [heq]
  cases (Fintype.equivFin (WcrRowIndex p r d)).symm k with
  | inl row =>
      exact (continuous_apply j).comp
        ((continuous_apply row).comp (continuous_jacobianMatrix hP.2.1))
  | inr rest =>
    cases rest with
    | inl pair =>
      rcases pair with ⟨i, row⟩
      by_cases hi : i ∈ P.zeroActiveSet xStar
      · simp only [hi, ↓reduceIte]
        exact (continuous_apply j).comp ((continuous_apply row).comp
          (continuous_jacobianMatrix (hP.2.2 i)))
      · simp only [hi, ↓reduceIte]; exact continuous_const
    | inr i =>
      by_cases hi : i ∈ P.bdPosActiveSet xStar
      · simp only [hi, ↓reduceIte]
        have htilde : Continuous (fun x ↦ socBoundaryTilde (P.socCon i x).ofLp) := by
          refine continuous_pi fun ℓ ↦ ?_
          refine Fin.cases ?_ (fun m ↦ ?_) ℓ
          · simp only [socBoundaryTilde_zero]
            refine continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun s ↦ ?_))
            exact (PiLp.continuous_apply 2 _ s.succ).comp (hP.continuous_socCon i)
          · simp only [socBoundaryTilde_succ]
            exact (PiLp.continuous_apply 2 _ m.succ).comp (hP.continuous_socCon i)
        have hvec : Continuous (fun x ↦
            Matrix.lorentzSignature (d i) *ᵥ socBoundaryTilde (P.socCon i x).ofLp) := by
          refine continuous_pi fun ℓ ↦ ?_
          simp only [Matrix.mulVec, dotProduct]
          exact continuous_finsetSum Finset.univ fun m _ ↦
            continuous_const.mul ((continuous_apply m).comp htilde)
        have hjacT : Continuous (fun x ↦ (jacobianMatrix (P.socCon i) x)ᵀ) :=
          (continuous_jacobianMatrix (hP.2.2 i)).matrix_transpose
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum Finset.univ fun m _ ↦
          ((continuous_apply m).comp ((continuous_apply j).comp hjacT)).mul
            ((continuous_apply m).comp hvec)
      · simp only [hi, ↓reduceIte]; exact continuous_const

/-- **WCR–inner semicontinuity equivalence (`[EL20]` Lemma 1 / Lemma 4.2)**:
at a feasible point `xStar`, `x ↦ S(x, xStar)` is inner semicontinuous at `xStar` iff WCR holds
at `xStar`. -/
theorem isInnerSemicontinuousAt_parametricSubspace_iff_hasWCR (hP : P.IsC2)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : P.IsFeasible xStar) :
    IsInnerSemicontinuousAt (P.parametricSubspace xStar) xStar ↔ P.HasWCR xStar := by
  have heq : P.parametricSubspace xStar =
      fun x ↦ {dVec : EuclideanSpace ℝ (Fin n) | P.wcrMatrix xStar x *ᵥ dVec.ofLp = 0} :=
    funext fun x ↦ P.parametricSubspace_eq_ker_wcrMatrix xStar x
  rw [heq, isInnerSemicontinuousAt_ker_iff_constantRank
    (P.continuous_wcrMatrix hP xStar).continuousAt, hasWCR_def]
  exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩

/-- **Direct sequential selection (Lemma 4.2)**:
if `x ↦ S(x, xStar)` is inner semicontinuous at `xStar`, `xSeq → xStar`, and `dVec ∈ S(xStar)`,
then there exists `dSeq` with `dSeq k ∈ S(xSeq k, xStar)` (eventually, and indeed for all `k`
by picking `0 ∈ S(xSeq k, xStar)` elsewhere) converging to `dVec`. -/
theorem exists_tendsto_mem_parametricSubspace (xStar : EuclideanSpace ℝ (Fin n))
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hx : Tendsto xSeq atTop (𝓝 xStar))
    (hIsc : IsInnerSemicontinuousAt (P.parametricSubspace xStar) xStar)
    {dVec : EuclideanSpace ℝ (Fin n)} (hd : dVec ∈ P.criticalSubspace xStar) :
    ∃ dSeq : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ k, dSeq k ∈ P.parametricSubspace xStar (xSeq k)) ∧ Tendsto dSeq atTop (𝓝 dVec) := by
  have hne : ∀ y, (P.parametricSubspace xStar y).Nonempty := fun y ↦
    ⟨0, by simp [mem_parametricSubspace_iff]⟩
  have hd_mem : dVec ∈ P.parametricSubspace xStar xStar := by
    rwa [parametricSubspace_self_eq]
  obtain ⟨sSeq, hs_ev, hs_lim⟩ :=
    hIsc.exists_tendsto_mem (Eventually.of_forall hne) hx hd_mem
  classical
  let dSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    if sSeq k ∈ P.parametricSubspace xStar (xSeq k) then sSeq k else 0
  refine ⟨dSeq, fun k ↦ ?_, hs_lim.congr' (hs_ev.mono fun k hk ↦ ?_)⟩
  · dsimp only [dSeq]
    split_ifs with h
    · exact h
    · exact by simp [mem_parametricSubspace_iff]
  · dsimp only [dSeq]; simp only [hk, ↓reduceIte]

end OptimalityAndWCR

end SocpProblem

end Papers.arxiv_2310_01971
