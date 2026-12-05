module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Wang, Cosmin G. Petra, "Local
   convergence of a sequential quadratic programming method for a class of nonsmooth nonconvex
   objectives", arXiv:2310.19286, https://arxiv.org/abs/2310.19286. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19286.UpperC2
public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import PaperLib.Optimization.NonlinearProgramming.MeritFunction
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Problem Setup, Potential Function, SQP Iteration, and Assumptions (`arXiv:2310.19286`)

Defines the Hilbert product carrier `PotentialSpace`, linearized constraint map
`linearApproxCon` and feasible region `linearApproxSet`, potential function `upperC2Potential`,
quadratic subproblem models `quadApprox`/`relQuadApprox`, nonsmooth KKT and relaxed QP KKT
conditions, `ℓ₁` constraint violation and merit function, consistent/inconsistent constraint
partitions, `SQPIteration`, and problem assumptions (`HasUpperC2Objective`,
`HasLipschitzConstraintGradients`, `HasBoundedSQPIterates`, `AsspAffine`, `AsspKL`, `AsspBkC`).
-/

namespace Papers.arxiv_2310_19286

@[expose] public section

open Filter Set Optimization VariationalAnalysis
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

/-! ### 1. Potential Space, Linearized Constraints, and Potential Function `L` -/

section Potential

/-- Hilbert product carrier `E × E × E` with Euclidean `L²` norm for `(x, y, w)`. -/
abbrev PotentialSpace (E : Type*) := WithLp 2 (E × WithLp 2 (E × E))

/-- Construct a point `(x, y, w)` in `PotentialSpace E`. -/
def mkPotential {E : Type*} (x y w : E) : PotentialSpace E :=
  WithLp.toLp 2 (x, WithLp.toLp 2 (y, w))

lemma mkPotential_def {E : Type*} (x y w : E) :
    mkPotential x y w = WithLp.toLp 2 (x, WithLp.toLp 2 (y, w)) := rfl

@[simp, grind =]
lemma mkPotential_fst {E : Type*} (x y w : E) : (mkPotential x y w).fst = x := rfl

@[simp, grind =]
lemma mkPotential_snd_fst {E : Type*} (x y w : E) : (mkPotential x y w).snd.fst = y := rfl

@[simp, grind =]
lemma mkPotential_snd_snd {E : Type*} (x y w : E) : (mkPotential x y w).snd.snd = w := rfl

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Linearized constraint function `c̄(x, w) = c(w) + ⟨∇ c(w), x - w⟩`
(`Algorithm_local.tex:20`). -/
noncomputable def linearApproxCon (c : E → ℝ) (x w : E) : ℝ :=
  c w + ⟪∇ c w, x - w⟫_ℝ

lemma linearApproxCon_def (c : E → ℝ) (x w : E) :
    linearApproxCon c x w = c w + ⟪∇ c w, x - w⟫_ℝ := rfl

@[simp, grind =]
lemma linearApproxCon_apply (c : E → ℝ) (x w : E) :
    linearApproxCon c x w = c w + ⟪∇ c w, x - w⟫_ℝ := rfl

/-- Approximated feasible region `C̄` (`eqn:linear-feasible-region`). -/
def linearApproxSet (P : NonlinearProgram E ιEq ιIneq) : Set (WithLp 2 (E × E)) :=
  {p | (∀ i : ιEq, linearApproxCon (P.eqCon i) p.fst p.snd = 0) ∧
    (∀ j : ιIneq, 0 ≤ linearApproxCon (P.ineqCon j) p.fst p.snd)}

lemma linearApproxSet_def (P : NonlinearProgram E ιEq ιIneq) :
    linearApproxSet P = {p : WithLp 2 (E × E) |
      (∀ i : ιEq, linearApproxCon (P.eqCon i) p.fst p.snd = 0) ∧
      (∀ j : ιIneq, 0 ≤ linearApproxCon (P.ineqCon j) p.fst p.snd)} := rfl

@[simp, grind =]
theorem mem_linearApproxSet_iff {P : NonlinearProgram E ιEq ιIneq} {p : WithLp 2 (E × E)} :
    p ∈ linearApproxSet P ↔
      (∀ i : ιEq, linearApproxCon (P.eqCon i) p.fst p.snd = 0) ∧
      (∀ j : ιIneq, 0 ≤ linearApproxCon (P.ineqCon j) p.fst p.snd) := Iff.rfl

theorem isClosed_linearApproxSet {P : NonlinearProgram E ιEq ιIneq}
    (hEq : ∀ i, ContDiff ℝ 1 (P.eqCon i)) (hIneq : ∀ j, ContDiff ℝ 1 (P.ineqCon j)) :
    IsClosed (linearApproxSet P) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E E
  have hfst : Continuous (fun p : WithLp 2 (E × E) ↦ p.fst) := continuous_fst.comp e.continuous
  have hsnd : Continuous (fun p : WithLp 2 (E × E) ↦ p.snd) := continuous_snd.comp e.continuous
  have heq_cont : ∀ i : ιEq,
      Continuous (fun p : WithLp 2 (E × E) ↦ linearApproxCon (P.eqCon i) p.fst p.snd) := fun i ↦
    ((hEq i).continuous.comp hsnd).add <|
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (((hEq i).continuous_fderiv one_ne_zero).comp hsnd)).inner (hfst.sub hsnd)
  have hineq_cont : ∀ j : ιIneq,
      Continuous (fun p : WithLp 2 (E × E) ↦ linearApproxCon (P.ineqCon j) p.fst p.snd) :=
    fun j ↦ ((hIneq j).continuous.comp hsnd).add <|
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (((hIneq j).continuous_fderiv one_ne_zero).comp hsnd)).inner (hfst.sub hsnd)
  have hset : linearApproxSet P =
      (⋂ i : ιEq, {p : WithLp 2 (E × E) | linearApproxCon (P.eqCon i) p.fst p.snd = 0}) ∩
      (⋂ j : ιIneq, {p : WithLp 2 (E × E) | 0 ≤ linearApproxCon (P.ineqCon j) p.fst p.snd}) := by
    ext p; simp [linearApproxSet]
  rw [hset]
  exact (isClosed_iInter fun i ↦ isClosed_eq (heq_cont i) continuous_const).inter
    (isClosed_iInter fun j ↦ isClosed_le continuous_const (hineq_cont j))

/-- Potential function `L(x, y, w)` (`eqn:opt1-KLfunction`). -/
noncomputable def upperC2Potential (P : NonlinearProgram E ιEq ιIneq) (D : Set E)
    (σ l : ℝ) (z : PotentialSpace E) : EReal :=
  ((-⟪z.snd.fst, z.fst⟫_ℝ + (σ / 2) * ‖z.fst‖ ^ 2 + (l / 2) * ‖z.fst - z.snd.snd‖ ^ 2 : ℝ) :
      EReal) +
    TauCeti.fenchelConjugate (innerₗ E) (upperC2ConvReg P.obj D σ) z.snd.fst +
    charIndicator (linearApproxSet P) (WithLp.toLp 2 (z.fst, z.snd.snd))

lemma upperC2Potential_def (P : NonlinearProgram E ιEq ιIneq) (D : Set E) (σ l : ℝ)
    (z : PotentialSpace E) :
    upperC2Potential P D σ l z =
      ((-⟪z.snd.fst, z.fst⟫_ℝ + (σ / 2) * ‖z.fst‖ ^ 2 + (l / 2) * ‖z.fst - z.snd.snd‖ ^ 2 : ℝ) :
          EReal) +
        TauCeti.fenchelConjugate (innerₗ E) (upperC2ConvReg P.obj D σ) z.snd.fst +
        charIndicator (linearApproxSet P) (WithLp.toLp 2 (z.fst, z.snd.snd)) := rfl

theorem upperC2Potential_ne_bot (P : NonlinearProgram E ιEq ιIneq) (D : Set E) (σ l : ℝ)
    {x₀ : E} (hx₀ : x₀ ∈ D) (z : PotentialSpace E) :
    upperC2Potential P D σ l z ≠ ⊥ := by
  have hne : upperC2ConvReg P.obj D σ x₀ ≠ ⊤ := by
    rw [upperC2ConvReg_of_mem hx₀]; exact EReal.coe_ne_top _
  have hbot₁ : TauCeti.fenchelConjugate (innerₗ E) (upperC2ConvReg P.obj D σ) z.snd.fst ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ E) hne z.snd.fst
  have hbot₂ : charIndicator (linearApproxSet P) (WithLp.toLp 2 (z.fst, z.snd.snd)) ≠ ⊥ :=
    charIndicator_ne_bot _ _
  exact EReal.add_ne_bot_iff.2 ⟨EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hbot₁⟩, hbot₂⟩

theorem lowerSemicontinuous_upperC2Potential (P : NonlinearProgram E ιEq ιIneq) (D : Set E)
    (hD : D.Nonempty) (σ l : ℝ) (hEq : ∀ i, ContDiff ℝ 1 (P.eqCon i))
    (hIneq : ∀ j, ContDiff ℝ 1 (P.ineqCon j)) :
    LowerSemicontinuous (upperC2Potential P D σ l) := by
  let e₁ := WithLp.prodContinuousLinearEquiv 2 ℝ E (WithLp 2 (E × E))
  let e₂ := WithLp.prodContinuousLinearEquiv 2 ℝ E E
  have hfst : Continuous (fun z : PotentialSpace E ↦ z.fst) := continuous_fst.comp e₁.continuous
  have hsnd₁ : Continuous (fun z : PotentialSpace E ↦ z.snd.fst) :=
    (continuous_fst.comp e₂.continuous).comp (continuous_snd.comp e₁.continuous)
  have hsnd₂ : Continuous (fun z : PotentialSpace E ↦ z.snd.snd) :=
    (continuous_snd.comp e₂.continuous).comp (continuous_snd.comp e₁.continuous)
  let q : PotentialSpace E → ℝ := fun z ↦
    -⟪z.snd.fst, z.fst⟫_ℝ + (σ / 2) * ‖z.fst‖ ^ 2 + (l / 2) * ‖z.fst - z.snd.snd‖ ^ 2
  have hq_cont : Continuous q :=
    (((hsnd₁.inner hfst).neg).add (continuous_const.mul (hfst.norm.pow 2))).add
      (continuous_const.mul ((hfst.sub hsnd₂).norm.pow 2))
  have hq_lsc : LowerSemicontinuous (fun z : PotentialSpace E ↦ ((q z : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.comp hq_cont).lowerSemicontinuous
  have hF_lsc : LowerSemicontinuous (fun z : PotentialSpace E ↦
      TauCeti.fenchelConjugate (innerₗ E) (upperC2ConvReg P.obj D σ) z.snd.fst) :=
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _).comp hsnd₁
  have hne : upperC2ConvReg P.obj D σ hD.some ≠ ⊤ := by
    rw [upperC2ConvReg_of_mem hD.some_mem]; exact EReal.coe_ne_top _
  have hne₂ : ∀ z : PotentialSpace E,
      TauCeti.fenchelConjugate (innerₗ E) (upperC2ConvReg P.obj D σ) z.snd.fst ≠ ⊥ := fun z ↦
    TauCeti.fenchelConjugate_ne_bot (innerₗ E) hne z.snd.fst
  have h12 : LowerSemicontinuous (fun z : PotentialSpace E ↦
      ((q z : ℝ) : EReal) +
        TauCeti.fenchelConjugate (innerₗ E) (upperC2ConvReg P.obj D σ) z.snd.fst) :=
    hq_lsc.add' hF_lsc fun z ↦
      EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))
  let proj : PotentialSpace E → WithLp 2 (E × E) := fun z ↦ WithLp.toLp 2 (z.fst, z.snd.snd)
  have hproj_cont : Continuous proj := e₂.symm.continuous.comp (hfst.prodMk hsnd₂)
  have hC_lsc : LowerSemicontinuous (fun z : PotentialSpace E ↦
      charIndicator (linearApproxSet P) (proj z)) :=
    (lowerSemicontinuous_charIndicator_iff.2 (isClosed_linearApproxSet hEq hIneq)).comp hproj_cont
  exact h12.add' hC_lsc fun z ↦ EReal.continuousAt_add
    (Or.inr (charIndicator_ne_bot _ _))
    (Or.inl (EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hne₂ z⟩))

/-- Lower bound `f(x) + (l / 2)‖x - w‖² ≤ L(x, y, w)` whenever `x ∈ D` and `(x, w) ∈ C̄`
(`eqn:aux-bound-1`). -/
theorem upperC2Potential_ge (P : NonlinearProgram E ιEq ιIneq) {D : Set E} {σ l : ℝ}
    {x y w : E} (hx : x ∈ D) (hc : WithLp.toLp 2 (x, w) ∈ linearApproxSet P) :
    ((P.obj x + (l / 2) * ‖x - w‖ ^ 2 : ℝ) : EReal) ≤
      upperC2Potential P D σ l (mkPotential x y w) := by
  have hfy : ((⟪x, y⟫_ℝ : ℝ) : EReal) - upperC2ConvReg P.obj D σ x ≤
      TauCeti.fenchelConjugate (innerₗ E) (upperC2ConvReg P.obj D σ) y :=
    TauCeti.sub_le_fenchelConjugate (innerₗ E) (upperC2ConvReg P.obj D σ) x y
  rw [upperC2ConvReg_of_mem hx, ← EReal.coe_sub] at hfy
  rw [upperC2Potential_def]
  simp only [mkPotential_fst, mkPotential_snd_fst, mkPotential_snd_snd,
    charIndicator_of_mem hc, add_zero]
  have hcomb := add_le_add_left hfy
    ((-⟪y, x⟫_ℝ + (σ / 2) * ‖x‖ ^ 2 + (l / 2) * ‖x - w‖ ^ 2 : ℝ) : EReal)
  rw [← EReal.coe_add, add_comm (TauCeti.fenchelConjugate _ _ _)] at hcomb
  refine le_trans (le_of_eq ?_) hcomb
  congr 1
  rw [real_inner_comm x y]
  ring

end Potential

/-! ### 2. KKT Conditions, Merit Function, Constraint Partitions, and SQP Algorithm -/

section OptimizationDefs

section QuadModels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic model `m_k(x)` in the decision variable `x` (`eqn:opt-appx-x`). -/
noncomputable def quadApprox (f : E → ℝ) (x_k g_k : E) (B_k : E →L[ℝ] E) (x : E) : ℝ :=
  f x_k + ⟪g_k, x - x_k⟫_ℝ + (1 / 2) * ⟪x - x_k, B_k (x - x_k)⟫_ℝ

lemma quadApprox_def (f : E → ℝ) (x_k g_k : E) (B_k : E →L[ℝ] E) (x : E) :
    quadApprox f x_k g_k B_k x =
      f x_k + ⟪g_k, x - x_k⟫_ℝ + (1 / 2) * ⟪x - x_k, B_k (x - x_k)⟫_ℝ := rfl

/-- Relative quadratic model `M_k(d)` (`eqn:opt-rc-appx`). -/
noncomputable def relQuadApprox (f : E → ℝ) (x_k g_k : E) (B_k : E →L[ℝ] E) (d : E) : ℝ :=
  f x_k + ⟪g_k, d⟫_ℝ + (1 / 2) * ⟪d, B_k d⟫_ℝ

lemma relQuadApprox_def (f : E → ℝ) (x_k g_k : E) (B_k : E →L[ℝ] E) (d : E) :
    relQuadApprox f x_k g_k B_k d = f x_k + ⟪g_k, d⟫_ℝ + (1 / 2) * ⟪d, B_k d⟫_ℝ := rfl

@[simp]
lemma relQuadApprox_eq_quadApprox (f : E → ℝ) (x_k g_k : E) (B_k : E →L[ℝ] E) (d : E) :
    relQuadApprox f x_k g_k B_k d = quadApprox f x_k g_k B_k (x_k + d) := by
  simp [relQuadApprox, quadApprox, add_sub_cancel_left]

end QuadModels

section KKTAndRelaxedQP

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Nonsmooth KKT optimality condition (`eqn:opt0-KKT`) using Clarke generalized gradient
`clarkeGradSubdiff`. -/
def IsNonsmoothKKTPoint (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (lamEq : ιEq → ℝ) (lamIneq : ιIneq → ℝ) : Prop :=
  (∃ g ∈ clarkeGradSubdiff P.obj x,
    g - (∑ i : ιEq, lamEq i • ∇ (P.eqCon i) x) -
      (∑ j : ιIneq, lamIneq j • ∇ (P.ineqCon j) x) = 0) ∧
  P.IsFeasible x ∧
  (∀ j : ιIneq, lamIneq j * P.ineqCon j x = 0) ∧
  (∀ j : ιIneq, 0 ≤ lamIneq j)

lemma isNonsmoothKKTPoint_def (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (lamEq : ιEq → ℝ) (lamIneq : ιIneq → ℝ) :
    IsNonsmoothKKTPoint P x lamEq lamIneq =
      ((∃ g ∈ clarkeGradSubdiff P.obj x,
        g - (∑ i : ιEq, lamEq i • ∇ (P.eqCon i) x) -
          (∑ j : ιIneq, lamIneq j • ∇ (P.ineqCon j) x) = 0) ∧
      P.IsFeasible x ∧
      (∀ j : ιIneq, lamIneq j * P.ineqCon j x = 0) ∧
      (∀ j : ιIneq, 0 ≤ lamIneq j)) := rfl

@[simp, grind =]
theorem isNonsmoothKKTPoint_iff {P : NonlinearProgram E ιEq ιIneq} {x : E}
    {lamEq : ιEq → ℝ} {lamIneq : ιIneq → ℝ} :
    IsNonsmoothKKTPoint P x lamEq lamIneq ↔
      (∃ g ∈ clarkeGradSubdiff P.obj x,
        g - (∑ i : ιEq, lamEq i • ∇ (P.eqCon i) x) -
          (∑ j : ιIneq, lamIneq j • ∇ (P.ineqCon j) x) = 0) ∧
      P.IsFeasible x ∧
      (∀ j : ιIneq, lamIneq j * P.ineqCon j x = 0) ∧
      (∀ j : ιIneq, 0 ≤ lamIneq j) := Iff.rfl

/-- First-order optimality conditions (`eqn:sqp-penal-KKT-1` and `eqn:sqp-penal-KKT-2`) for the
relaxed QP subproblem (`eqn:opt-sqp-penal`). -/
def IsRelaxedQPKKT (P : NonlinearProgram E ιEq ιIneq) (x g : E) (B : E →L[ℝ] E) (theta : ℝ)
    (d : E) (v w : ιEq → ℝ) (t : ιIneq → ℝ)
    (lamEq : ιEq → ℝ) (lamIneq : ιIneq → ℝ)
    (p q : ιEq → ℝ) (r : ιIneq → ℝ) : Prop :=
  g + B d - (∑ i : ιEq, lamEq i • ∇ (P.eqCon i) x) -
      (∑ j : ιIneq, lamIneq j • ∇ (P.ineqCon j) x) = 0 ∧
  (∀ i : ιEq, P.eqCon i x + ⟪∇ (P.eqCon i) x, d⟫_ℝ - v i + w i = 0) ∧
  (∀ j : ιIneq, lamIneq j * (P.ineqCon j x + ⟪∇ (P.ineqCon j) x, d⟫_ℝ + t j) = 0) ∧
  (∀ j : ιIneq, 0 ≤ lamIneq j ∧ 0 ≤ P.ineqCon j x + ⟪∇ (P.ineqCon j) x, d⟫_ℝ + t j) ∧
  (∀ i : ιEq, theta + lamEq i - p i = 0 ∧ theta - lamEq i - q i = 0) ∧
  (∀ j : ιIneq, theta - lamIneq j - r j = 0) ∧
  (∀ i : ιEq, p i * v i = 0 ∧ q i * w i = 0) ∧
  (∀ j : ιIneq, r j * t j = 0) ∧
  (∀ i : ιEq, 0 ≤ v i ∧ 0 ≤ w i ∧ 0 ≤ p i ∧ 0 ≤ q i) ∧
  (∀ j : ιIneq, 0 ≤ t j ∧ 0 ≤ r j)

/-- Any KKT tuple of (`eqn:opt-sqp-penal`) globally minimizes the relaxed QP objective over the
linearized feasible region `Ω_k` when `B` is symmetric positive semidefinite. -/
theorem isMin_relaxedQP_of_isRelaxedQPKKT {P : NonlinearProgram E ιEq ιIneq}
    {x g : E} {B : E →L[ℝ] E} (hB_symm : ∀ u v, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ)
    (hB_psd : ∀ u, 0 ≤ ⟪u, B u⟫_ℝ) {theta : ℝ} {d : E} {v w : ιEq → ℝ} {t : ιIneq → ℝ}
    {lamEq : ιEq → ℝ} {lamIneq : ιIneq → ℝ} {p q : ιEq → ℝ} {r : ιIneq → ℝ}
    (hkkt : IsRelaxedQPKKT P x g B theta d v w t lamEq lamIneq p q r)
    {d' : E} {v' w' : ιEq → ℝ} {t' : ιIneq → ℝ}
    (heq' : ∀ i : ιEq, P.eqCon i x + ⟪∇ (P.eqCon i) x, d'⟫_ℝ = v' i - w' i)
    (hineq' : ∀ j : ιIneq, -t' j ≤ P.ineqCon j x + ⟪∇ (P.ineqCon j) x, d'⟫_ℝ)
    (hv' : ∀ i, 0 ≤ v' i) (hw' : ∀ i, 0 ≤ w' i) (ht' : ∀ j, 0 ≤ t' j) :
    relQuadApprox P.obj x g B d + theta * (∑ i, (v i + w i)) + theta * (∑ j, t j) ≤
      relQuadApprox P.obj x g B d' + theta * (∑ i, (v' i + w' i)) + theta * (∑ j, t' j) := by
  rcases hkkt with ⟨hstat, heq, hcomp_ineq, hnn_ineq, hpq, hr_eq, hcomp_eq, hcomp_t, hnn_eq,
    hnn_t⟩
  have hB_diff : (1 / 2 : ℝ) * ⟪d', B d'⟫_ℝ - (1 / 2) * ⟪d, B d⟫_ℝ =
      ⟪B d, d' - d⟫_ℝ + (1 / 2) * ⟪d' - d, B (d' - d)⟫_ℝ := by
    have h1 : ⟪d' - d, B (d' - d)⟫_ℝ = ⟪d', B d'⟫_ℝ - 2 * ⟪B d, d'⟫_ℝ + ⟪d, B d⟫_ℝ := by
      rw [inner_sub_left, map_sub, inner_sub_right, inner_sub_right, ← hB_symm d d',
        real_inner_comm d' (B d)]
      ring
    have h2 : ⟪B d, d' - d⟫_ℝ = ⟪B d, d'⟫_ℝ - ⟪d, B d⟫_ℝ := by
      rw [inner_sub_right, real_inner_comm d (B d)]
    linarith
  have hstat_inner : ⟪g + B d, d' - d⟫_ℝ =
      ∑ i, lamEq i * ⟪∇ (P.eqCon i) x, d' - d⟫_ℝ +
        ∑ j, lamIneq j * ⟪∇ (P.ineqCon j) x, d' - d⟫_ℝ := by
    have h0 : g + B d = (∑ i, lamEq i • ∇ (P.eqCon i) x) +
        (∑ j, lamIneq j • ∇ (P.ineqCon j) x) := by
      rw [sub_sub] at hstat; exact sub_eq_zero.1 hstat
    rw [h0, inner_add_left, sum_inner, sum_inner]
    simp only [real_inner_smul_left]
  have heq_diff : ∀ i : ιEq, lamEq i * ⟪∇ (P.eqCon i) x, d' - d⟫_ℝ =
      lamEq i * ((v' i - v i) - (w' i - w i)) := fun i ↦ by
    have h1 := heq i
    have h2 := heq' i
    have h3 : ⟪∇ (P.eqCon i) x, d'⟫_ℝ - ⟪∇ (P.eqCon i) x, d⟫_ℝ =
        (v' i - v i) - (w' i - w i) := by linarith
    rw [inner_sub_right, h3]
  have heq_sum : ∑ i, lamEq i * ⟪∇ (P.eqCon i) x, d' - d⟫_ℝ +
      theta * ∑ i, (v' i - v i + (w' i - w i)) =
      ∑ i, (p i * v' i + q i * w' i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [heq_diff i]
    have hp_i := (hpq i).1
    have hq_i := (hpq i).2
    have hcp := (hcomp_eq i).1
    have hcq := (hcomp_eq i).2
    linear_combination (v' i - v i) * hp_i + (w' i - w i) * hq_i - hcp - hcq
  have hineq_sum : ∑ j, lamIneq j * ⟪∇ (P.ineqCon j) x, d' - d⟫_ℝ +
      theta * ∑ j, (t' j - t j) ≥ ∑ j, r j * t' j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hc := hcomp_ineq j
    have h1 := hineq' j
    have hlam_nn := (hnn_ineq j).1
    have hr_j := hr_eq j
    have hct := hcomp_t j
    have hmul : 0 ≤ lamIneq j * (P.ineqCon j x + ⟪∇ (P.ineqCon j) x, d'⟫_ℝ + t' j) :=
      mul_nonneg hlam_nn (by linarith)
    rw [inner_sub_right]
    have hid : lamIneq j * (⟪∇ (P.ineqCon j) x, d'⟫_ℝ - ⟪∇ (P.ineqCon j) x, d⟫_ℝ) +
        theta * (t' j - t j) - r j * t' j =
        lamIneq j * (P.ineqCon j x + ⟪∇ (P.ineqCon j) x, d'⟫_ℝ + t' j) := by
      linear_combination -hc + (t' j - t j) * hr_j - hct
    linarith
  have hnonneg_eq : 0 ≤ ∑ i, (p i * v' i + q i * w' i) :=
    Finset.sum_nonneg fun i _ ↦
      add_nonneg (mul_nonneg (hnn_eq i).2.2.1 (hv' i)) (mul_nonneg (hnn_eq i).2.2.2 (hw' i))
  have hnonneg_ineq : 0 ≤ ∑ j, r j * t' j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnn_t j).2 (ht' j)
  have hdiff_obj : relQuadApprox P.obj x g B d' - relQuadApprox P.obj x g B d =
      ⟪g + B d, d' - d⟫_ℝ + (1 / 2) * ⟪d' - d, B (d' - d)⟫_ℝ := by
    dsimp [relQuadApprox]
    linarith [hB_diff, inner_sub_right (𝕜 := ℝ) g d' d, inner_add_left (𝕜 := ℝ) g (B d) (d' - d)]
  have hsum_v_diff : ∑ i, (v' i + w' i) - ∑ i, (v i + w i) =
      ∑ i, (v' i - v i + (w' i - w i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_t_diff : ∑ j, t' j - ∑ j, t j = ∑ j, (t' j - t j) := by
    rw [← Finset.sum_sub_distrib]
  have hθ_eq : theta * ∑ i, (v' i + w' i) - theta * ∑ i, (v i + w i) =
      theta * ∑ i, (v' i - v i + (w' i - w i)) := by rw [← mul_sub, hsum_v_diff]
  have hθ_ineq : theta * ∑ j, t' j - theta * ∑ j, t j =
      theta * ∑ j, (t' j - t j) := by rw [← mul_sub, hsum_t_diff]
  linarith [hB_psd (d' - d)]

end KKTAndRelaxedQP

section Merit

variable {E ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]

/-- Exact `ℓ₁` constraint violation `v(x) = ∑_{i ∈ E} |c_i(x)| + ∑_{j ∈ I} max 0 (-c_j(x))`
(`eqn:sqp-cons-violation`). -/
def constraintViolation (P : NonlinearProgram E ιEq ιIneq) (x : E) : ℝ :=
  (∑ i : ιEq, |P.eqCon i x|) + ∑ j : ιIneq, max 0 (-P.ineqCon j x)

lemma constraintViolation_def (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    constraintViolation P x =
      (∑ i : ιEq, |P.eqCon i x|) + ∑ j : ιIneq, max 0 (-P.ineqCon j x) := rfl

theorem constraintViolation_eq_l1Violation (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    constraintViolation P x = Optimization.l1Violation P.eqCon (fun j y ↦ -P.ineqCon j y) x := by
  rw [constraintViolation_def, Optimization.l1Violation_apply]
  simp only [max_comm (0 : ℝ)]

theorem constraintViolation_nonneg (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    0 ≤ constraintViolation P x := by
  rw [constraintViolation_eq_l1Violation]
  exact Optimization.l1Violation_nonneg P.eqCon _ x

@[simp]
theorem constraintViolation_eq_zero_iff (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    constraintViolation P x = 0 ↔ P.IsFeasible x := by
  rw [constraintViolation_eq_l1Violation, Optimization.l1Violation_eq_zero_iff, P.isFeasible_iff]
  simp only [neg_nonpos]

/-- Exact `ℓ₁` merit function `φ(x, θ) = f(x) + θ * v(x)` (`eqn:opt-sqp-merit`). -/
def meritFun (P : NonlinearProgram E ιEq ιIneq) (x : E) (theta : ℝ) : ℝ :=
  P.obj x + theta * constraintViolation P x

lemma meritFun_def (P : NonlinearProgram E ιEq ιIneq) (x : E) (theta : ℝ) :
    meritFun P x theta = P.obj x + theta * constraintViolation P x := rfl

@[simp, grind =]
lemma meritFun_apply (P : NonlinearProgram E ιEq ιIneq) (x : E) (theta : ℝ) :
    meritFun P x theta = P.obj x + theta * constraintViolation P x := rfl

theorem meritFun_eq_l1Merit (P : NonlinearProgram E ιEq ιIneq) (x : E) (theta : ℝ) :
    meritFun P x theta =
      Optimization.l1Merit P.obj P.eqCon (fun j y ↦ -P.ineqCon j y) theta x := by
  rw [meritFun_def, Optimization.l1Merit_apply, constraintViolation_eq_l1Violation]

end Merit

section Signs

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Equality constraint linearization sign `σ_i(d) ∈ {-1, 0, 1}` (`eqn:opt-sqp-sign`). -/
noncomputable def eqConstraintSign (P : NonlinearProgram E ιEq ιIneq) (x : E) (i : ιEq) (d : E) :
    ℝ :=
  if P.eqCon i x + ⟪∇ (P.eqCon i) x, d⟫_ℝ < 0 then -1
  else if P.eqCon i x + ⟪∇ (P.eqCon i) x, d⟫_ℝ = 0 then 0 else 1

@[simp]
lemma eqConstraintSign_eq_neg_one_iff {P : NonlinearProgram E ιEq ιIneq} {x : E} {i : ιEq}
    {d : E} : eqConstraintSign P x i d = -1 ↔ P.eqCon i x + ⟪∇ (P.eqCon i) x, d⟫_ℝ < 0 := by
  dsimp [eqConstraintSign]; split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h h1⟩
  · exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h h1⟩

@[simp]
lemma eqConstraintSign_eq_zero_iff {P : NonlinearProgram E ιEq ιIneq} {x : E} {i : ιEq} {d : E} :
    eqConstraintSign P x i d = 0 ↔ P.eqCon i x + ⟪∇ (P.eqCon i) x, d⟫_ℝ = 0 := by
  dsimp [eqConstraintSign]; split_ifs with h1 h2
  · exact ⟨fun h ↦ by norm_num at h, fun h ↦ by linarith⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h h2⟩

@[simp]
lemma eqConstraintSign_eq_one_iff {P : NonlinearProgram E ιEq ιIneq} {x : E} {i : ιEq} {d : E} :
    eqConstraintSign P x i d = 1 ↔ 0 < P.eqCon i x + ⟪∇ (P.eqCon i) x, d⟫_ℝ := by
  dsimp [eqConstraintSign]; split_ifs with h1 h2
  · exact ⟨fun h ↦ by norm_num at h, fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ by norm_num at h, fun h ↦ by linarith⟩
  · exact ⟨fun _ ↦ lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2), fun _ ↦ rfl⟩

lemma eqConstraintSign_mul_eq_abs (P : NonlinearProgram E ιEq ιIneq) (x : E) (i : ιEq) (d : E) :
    eqConstraintSign P x i d * (P.eqCon i x + ⟪∇ (P.eqCon i) x, d⟫_ℝ) =
      |P.eqCon i x + ⟪∇ (P.eqCon i) x, d⟫_ℝ| := by
  dsimp [eqConstraintSign]; split_ifs with h1 h2
  · rw [abs_of_neg h1]; ring
  · rw [h2, abs_zero, mul_zero]
  · have hpos : 0 < P.eqCon i x + ⟪∇ (P.eqCon i) x, d⟫_ℝ :=
      lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)
    rw [abs_of_pos hpos, one_mul]

lemma eqConstraintSign_mul_le_abs (P : NonlinearProgram E ιEq ιIneq) (x : E) (i : ιEq) (d : E)
    (y : ℝ) : eqConstraintSign P x i d * y ≤ |y| := by
  dsimp [eqConstraintSign]; split_ifs
  · simpa [neg_mul] using neg_le_abs y
  · simp [abs_nonneg y]
  · simpa using le_abs_self y

end Signs

section PartitionsAndNorms

variable {ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]

/-- Consistent linearized equality constraint set `A_k^e = {i ∈ E | v_i = w_i = 0}`
(`eqn:opt-sqp-fea-A`). -/
noncomputable def consistentEq (v w : ιEq → ℝ) : Finset ιEq := by
  classical exact Finset.univ.filter fun i ↦ v i = 0 ∧ w i = 0

/-- Consistent linearized inequality constraint set `A_k^i = {j ∈ I | t_j = 0}`
(`eqn:opt-sqp-fea-A`). -/
noncomputable def consistentIneq (t : ιIneq → ℝ) : Finset ιIneq := by
  classical exact Finset.univ.filter fun j ↦ t j = 0

/-- Repaired inconsistent linearized equality constraint set `V_k^e = {i ∈ E | v_i ≠ 0 ∨ w_i ≠ 0}`
(correcting `eqn:opt-sqp-fea-I`, where `v_i * w_i ≠ 0` is always empty by complementarity). -/
noncomputable def inconsistentEq (v w : ιEq → ℝ) : Finset ιEq := by
  classical exact Finset.univ.filter fun i ↦ v i ≠ 0 ∨ w i ≠ 0

/-- Inconsistent linearized inequality constraint set `V_k^i = {j ∈ I | t_j > 0}`
(`eqn:opt-sqp-fea-I`). -/
noncomputable def inconsistentIneq (t : ιIneq → ℝ) : Finset ιIneq := by
  classical exact Finset.univ.filter fun j ↦ 0 < t j

@[simp]
lemma mem_consistentEq {v w : ιEq → ℝ} {i : ιEq} :
    i ∈ consistentEq v w ↔ v i = 0 ∧ w i = 0 := by simp [consistentEq]

@[simp]
lemma mem_consistentIneq {t : ιIneq → ℝ} {j : ιIneq} :
    j ∈ consistentIneq t ↔ t j = 0 := by simp [consistentIneq]

@[simp]
lemma mem_inconsistentEq {v w : ιEq → ℝ} {i : ιEq} :
    i ∈ inconsistentEq v w ↔ v i ≠ 0 ∨ w i ≠ 0 := by simp [inconsistentEq]

@[simp]
lemma mem_inconsistentIneq {t : ιIneq → ℝ} {j : ιIneq} :
    j ∈ inconsistentIneq t ↔ 0 < t j := by simp [inconsistentIneq]

lemma disjoint_consistentEq_inconsistentEq (v w : ιEq → ℝ) :
    Disjoint (consistentEq v w) (inconsistentEq v w) :=
  Finset.disjoint_filter.2 fun _ _ ⟨hv, hw⟩ hne ↦ hne.elim (· hv) (· hw)

lemma union_consistentEq_inconsistentEq [DecidableEq ιEq] (v w : ιEq → ℝ) :
    consistentEq v w ∪ inconsistentEq v w = Finset.univ := by
  ext i; simp only [Finset.mem_union, mem_consistentEq, mem_inconsistentEq, Finset.mem_univ,
    iff_true]; tauto

lemma disjoint_consistentIneq_inconsistentIneq (t : ιIneq → ℝ) :
    Disjoint (consistentIneq t) (inconsistentIneq t) :=
  Finset.disjoint_filter.2 fun _ _ ht0 htpos ↦ htpos.ne' ht0

lemma union_consistentIneq_inconsistentIneq [DecidableEq ιIneq] {t : ιIneq → ℝ}
    (ht : ∀ j, 0 ≤ t j) :
    consistentIneq t ∪ inconsistentIneq t = Finset.univ := by
  ext j; simp only [Finset.mem_union, mem_consistentIneq, mem_inconsistentIneq, Finset.mem_univ,
    iff_true]
  exact eq_or_lt_of_le (ht j) |>.imp_left Eq.symm

/-- Supremum norm `‖λ‖_∞` over equality and inequality multipliers. -/
noncomputable def multSupNorm (lamEq : ιEq → ℝ) (lamIneq : ιIneq → ℝ) : ℝ :=
  max ((Finset.univ.sup (fun i ↦ ‖lamEq i‖₊) : ℝ≥0) : ℝ)
    ((Finset.univ.sup (fun j ↦ ‖lamIneq j‖₊) : ℝ≥0) : ℝ)

lemma multSupNorm_def (lamEq : ιEq → ℝ) (lamIneq : ιIneq → ℝ) :
    multSupNorm lamEq lamIneq =
      max ((Finset.univ.sup (fun i ↦ ‖lamEq i‖₊) : ℝ≥0) : ℝ)
        ((Finset.univ.sup (fun j ↦ ‖lamIneq j‖₊) : ℝ≥0) : ℝ) := rfl

lemma abs_lamEq_le_multSupNorm (lamEq : ιEq → ℝ) (lamIneq : ιIneq → ℝ) (i : ιEq) :
    |lamEq i| ≤ multSupNorm lamEq lamIneq := by
  refine le_trans ?_ (le_max_left _ _)
  exact_mod_cast (Finset.le_sup (f := fun k ↦ ‖lamEq k‖₊) (Finset.mem_univ i))

lemma abs_lamIneq_le_multSupNorm (lamEq : ιEq → ℝ) (lamIneq : ιIneq → ℝ) (j : ιIneq) :
    |lamIneq j| ≤ multSupNorm lamEq lamIneq := by
  refine le_trans ?_ (le_max_right _ _)
  exact_mod_cast (Finset.le_sup (f := fun k ↦ ‖lamIneq k‖₊) (Finset.mem_univ j))

lemma multSupNorm_nonneg (lamEq : ιEq → ℝ) (lamIneq : ιIneq → ℝ) :
    0 ≤ multSupNorm lamEq lamIneq :=
  le_trans (NNReal.coe_nonneg _) (le_max_left _ _)

end PartitionsAndNorms

section Algorithm

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Armijo line-search sufficient-decrease predicate (`eqn:line-search-cond`) at candidate step
size `α`. -/
def LineSearchCondAt (P : NonlinearProgram E ιEq ιIneq) (B : ℕ → E →L[ℝ] E)
    (theta : ℕ → ℝ) (x d : ℕ → E) (eta : ℝ) (k : ℕ) (α : ℝ) : Prop :=
  eta * α * (1 / 2) * ⟪d k, B k (d k)⟫_ℝ ≤
    meritFun P (x k) (theta k) - meritFun P (x k + α • d k) (theta k)

omit [CompleteSpace E] in
lemma lineSearchCondAt_def (P : NonlinearProgram E ιEq ιIneq) (B : ℕ → E →L[ℝ] E)
    (theta : ℕ → ℝ) (x d : ℕ → E) (eta : ℝ) (k : ℕ) (α : ℝ) :
    LineSearchCondAt P B theta x d eta k α =
      (eta * α * (1 / 2) * ⟪d k, B k (d k)⟫_ℝ ≤
        meritFun P (x k) (theta k) - meritFun P (x k + α • d k) (theta k)) := rfl

omit [CompleteSpace E] in
lemma lineSearchCondAt_iff {P : NonlinearProgram E ιEq ιIneq} {B : ℕ → E →L[ℝ] E}
    {theta : ℕ → ℝ} {x d : ℕ → E} {eta : ℝ} {k : ℕ} {α : ℝ} :
    LineSearchCondAt P B theta x d eta k α ↔
      eta * α * (1 / 2) * ⟪d k, B k (d k)⟫_ℝ ≤
        meritFun P (x k) (theta k) - meritFun P (x k + α • d k) (theta k) := Iff.rfl

/-- An infinite execution trace of Algorithm 3.1 (`alg:sqp`, without finite-termination stop). -/
structure SQPIteration (P : NonlinearProgram E ιEq ιIneq) where
  /-- Decision iterate sequence `x_k`. -/
  x : ℕ → E
  /-- Selected Clarke subgradient sequence `g_k ∈ clarkeGradSubdiff P.obj (x k)`. -/
  g : ℕ → E
  /-- Symmetric positive-definite QP Hessian approximation operators `B_k`. -/
  B : ℕ → E →L[ℝ] E
  /-- Exact-penalty parameter sequence `θ_k > 0`. -/
  theta : ℕ → ℝ
  /-- Search direction sequence `d_k`. -/
  d : ℕ → E
  /-- Positive equality relaxation slack variables `v^k`. -/
  v : ℕ → ιEq → ℝ
  /-- Negative equality relaxation slack variables `w^k`. -/
  w : ℕ → ιEq → ℝ
  /-- Inequality relaxation slack variables `t^k`. -/
  t : ℕ → ιIneq → ℝ
  /-- Equality Lagrange multipliers `λ^{k+1}_E`. -/
  lamEq : ℕ → ιEq → ℝ
  /-- Inequality Lagrange multipliers `λ^{k+1}_I`. -/
  lamIneq : ℕ → ιIneq → ℝ
  /-- Bound multipliers `p^{k+1}` for `v^k ≥ 0`. -/
  p : ℕ → ιEq → ℝ
  /-- Bound multipliers `q^{k+1}` for `w^k ≥ 0`. -/
  q : ℕ → ιEq → ℝ
  /-- Bound multipliers `r^{k+1}` for `t^k ≥ 0`. -/
  r : ℕ → ιIneq → ℝ
  /-- Backtracking Armijo step size sequence `α_k`. -/
  alpha : ℕ → ℝ
  /-- Armijo sufficient-decrease coefficient `η ∈ (0, 1)`. -/
  eta : ℝ
  /-- Backtracking contraction ratio `τ_α ∈ (0, 1)`. -/
  tauAlpha : ℝ
  /-- Penalty margin parameter `γ > 0`. -/
  gamma : ℝ
  eta_mem : eta ∈ Set.Ioo (0 : ℝ) 1
  tauAlpha_mem : tauAlpha ∈ Set.Ioo (0 : ℝ) 1
  gamma_pos : 0 < gamma
  theta_pos : ∀ k, 0 < theta k
  g_mem : ∀ k, g k ∈ clarkeGradSubdiff P.obj (x k)
  kkt : ∀ k, IsRelaxedQPKKT P (x k) (g k) (B k) (theta k)
    (d k) (v k) (w k) (t k) (lamEq k) (lamIneq k) (p k) (q k) (r k)
  /-- Number of backtracking reductions `m_k` at iteration `k`. -/
  step_exp : ℕ → ℕ
  alpha_eq : ∀ k, alpha k = tauAlpha ^ step_exp k
  lineSearch_ok : ∀ k, LineSearchCondAt P B theta x d eta k (alpha k)
  lineSearch_min : ∀ k (m : ℕ), m < step_exp k →
    ¬ LineSearchCondAt P B theta x d eta k (tauAlpha ^ m)
  x_succ : ∀ k, x (k + 1) = x k + alpha k • d k

lemma SQPIteration.alpha_pos {P : NonlinearProgram E ιEq ιIneq} (S : SQPIteration P) (k : ℕ) :
    0 < S.alpha k := by
  rw [S.alpha_eq k]
  exact pow_pos S.tauAlpha_mem.1 _

lemma SQPIteration.alpha_le_one {P : NonlinearProgram E ιEq ιIneq} (S : SQPIteration P) (k : ℕ) :
    S.alpha k ≤ 1 := by
  rw [S.alpha_eq k]
  exact pow_le_one₀ S.tauAlpha_mem.1.le S.tauAlpha_mem.2.le

theorem SQPIteration.alpha_eq_one_of_lineSearch {P : NonlinearProgram E ιEq ιIneq}
    (S : SQPIteration P) {k : ℕ}
    (h1 : LineSearchCondAt P S.B S.theta S.x S.d S.eta k 1) : S.alpha k = 1 := by
  rw [S.alpha_eq k]
  have hzero : S.step_exp k = 0 := by
    by_contra hne
    have hpos : 0 < S.step_exp k := Nat.pos_of_ne_zero hne
    exact S.lineSearch_min k 0 hpos (by simpa using h1)
  rw [hzero, pow_zero]

/-- Literal Step 6 penalty update (`alg:sqp` line 7):
`θ_{k+1} = max θ_k (‖λ^{k+1}‖_∞ + γ)`. -/
def HasPaperPenaltyUpdate {P : NonlinearProgram E ιEq ιIneq} (S : SQPIteration P) : Prop :=
  ∀ k, S.theta (k + 1) = max (S.theta k) (multSupNorm (S.lamEq k) (S.lamIneq k) + S.gamma)

lemma hasPaperPenaltyUpdate_def {P : NonlinearProgram E ιEq ιIneq} (S : SQPIteration P) :
    HasPaperPenaltyUpdate S =
      (∀ k, S.theta (k + 1) = max (S.theta k) (multSupNorm (S.lamEq k) (S.lamIneq k) + S.gamma)) :=
  rfl

lemma hasPaperPenaltyUpdate_iff {P : NonlinearProgram E ιEq ιIneq} {S : SQPIteration P} :
    HasPaperPenaltyUpdate S ↔
      ∀ k, S.theta (k + 1) = max (S.theta k) (multSupNorm (S.lamEq k) (S.lamIneq k) + S.gamma) :=
  Iff.rfl

/-- Repaired hysteresis penalty update guaranteeing finite penalty stabilization when `{λ^{k+1}}`
is bounded: increases only when `θ_k < ‖λ^{k+1}‖_∞ + γ`, jumping to `‖λ^{k+1}‖_∞ + 2 * γ`. -/
def HasHysteresisPenaltyUpdate {P : NonlinearProgram E ιEq ιIneq} (S : SQPIteration P) : Prop :=
  ∀ k, S.theta (k + 1) =
    if S.theta k < multSupNorm (S.lamEq k) (S.lamIneq k) + S.gamma
    then multSupNorm (S.lamEq k) (S.lamIneq k) + 2 * S.gamma
    else S.theta k

lemma hasHysteresisPenaltyUpdate_def {P : NonlinearProgram E ιEq ιIneq} (S : SQPIteration P) :
    HasHysteresisPenaltyUpdate S =
      (∀ k, S.theta (k + 1) =
        if S.theta k < multSupNorm (S.lamEq k) (S.lamIneq k) + S.gamma
        then multSupNorm (S.lamEq k) (S.lamIneq k) + 2 * S.gamma
        else S.theta k) := rfl

lemma hasHysteresisPenaltyUpdate_iff {P : NonlinearProgram E ιEq ιIneq} {S : SQPIteration P} :
    HasHysteresisPenaltyUpdate S ↔
      ∀ k, S.theta (k + 1) =
        if S.theta k < multSupNorm (S.lamEq k) (S.lamIneq k) + S.gamma
        then multSupNorm (S.lamEq k) (S.lamIneq k) + 2 * S.gamma
        else S.theta k := Iff.rfl

end Algorithm

end OptimizationDefs

/-! ### 3. Paper Assumptions (`Assp 3.1–3.3`, `Assp 5.2, 5.13, 5.14`) -/

section Assumptions

section ObjAndConAssumptions

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Assumption 3.1 (`assp:upperC2`) together with a convex compact bounding domain `D ⊆ O`:
`P.obj` is locally Lipschitz and upper-`C²` on open `O`, with uniform parameter `ρ > 0` on an open
convex `U` containing `D`. -/
structure HasUpperC2Objective (P : NonlinearProgram E ιEq ιIneq) (O D : Set E) where
  isOpen_O : IsOpen O
  nonempty_D : D.Nonempty
  isConvex_D : Convex ℝ D
  isCompact_D : IsCompact D
  D_subset_O : D ⊆ O
  locallyLipschitz_obj : ∀ x ∈ O, IsLocallyLipschitzAt P.obj x
  upperC2_obj : IsUpperC2On P.obj O
  /-- Open convex neighborhood `U` with `D ⊆ U ⊆ O`. -/
  U : Set E
  isOpen_U : IsOpen U
  isConvex_U : Convex ℝ U
  D_subset_U : D ⊆ U
  U_subset_O : U ⊆ O
  /-- Uniform upper-`C²` quadratic convexity parameter `ρ > 0` on `U`. -/
  rho : ℝ
  rho_pos : 0 < rho
  convexOn_reg : ConvexOn ℝ U (fun x ↦ -P.obj x + (rho / 2) * ‖x‖ ^ 2)

/-- Construct `HasUpperC2Objective` from `IsUpperC2On` alone via
`exists_uniform_rho_of_isUpperC2On`. -/
noncomputable def HasUpperC2Objective.ofIsUpperC2On (P : NonlinearProgram E ιEq ιIneq)
    {O D : Set E} (hO : IsOpen O) (hD_ne : D.Nonempty) (hD_conv : Convex ℝ D)
    (hD_comp : IsCompact D) (hDO : D ⊆ O)
    (hlip : ∀ x ∈ O, IsLocallyLipschitzAt P.obj x) (hc2 : IsUpperC2On P.obj O) :
    HasUpperC2Objective P O D := by
  classical
  have hex := exists_uniform_rho_of_isUpperC2On hO hD_ne hD_conv hD_comp hDO
    (fun x hx ↦ (hlip x hx).continuousAt) hc2
  exact
    { isOpen_O := hO
      nonempty_D := hD_ne
      isConvex_D := hD_conv
      isCompact_D := hD_comp
      D_subset_O := hDO
      locallyLipschitz_obj := hlip
      upperC2_obj := hc2
      U := hex.choose
      isOpen_U := hex.choose_spec.1
      isConvex_U := hex.choose_spec.2.1
      D_subset_U := hex.choose_spec.2.2.1
      U_subset_O := hex.choose_spec.2.2.2.1
      rho := hex.choose_spec.2.2.2.2.choose
      rho_pos := hex.choose_spec.2.2.2.2.choose_spec.1
      convexOn_reg := hex.choose_spec.2.2.2.2.choose_spec.2 }

theorem HasUpperC2Objective.subgradient_bound {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (h : HasUpperC2Objective P O D) {x y g : E} (hx : x ∈ D) (hy : y ∈ D)
    (hg : g ∈ clarkeGradSubdiff P.obj x) :
    P.obj y - P.obj x - ⟪g, y - x⟫_ℝ ≤ (h.rho / 2) * ‖y - x‖ ^ 2 :=
  upperC2_subgradient_bound h.isOpen_U h.isConvex_U
    (fun z hz ↦ h.locallyLipschitz_obj z (h.U_subset_O hz)) h.convexOn_reg
    x (h.D_subset_U hx) y (h.D_subset_U hy) g hg

omit [CompleteSpace E] in
/-- Uniform bound on Clarke subgradients `clarkeGradSubdiff P.obj x` over compact `D`. -/
theorem HasUpperC2Objective.exists_subgradient_bound {P : NonlinearProgram E ιEq ιIneq}
    {O D : Set E} (h : HasUpperC2Objective P O D) :
    ∃ K ≥ (0 : ℝ), ∀ x ∈ D, ∀ g ∈ clarkeGradSubdiff P.obj x, ‖g‖ ≤ K := by
  have hpt : ∀ x : D, ∃ (r K : ℝ), 0 < r ∧ 0 ≤ K ∧
      ∀ y ∈ Metric.ball x.1 r, IsLocallyLipschitzWithAt K P.obj y := by
    intro x
    obtain ⟨K, hK_nn, V, hV, hlip⟩ := h.locallyLipschitz_obj x.1 (h.D_subset_O x.2)
    obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.1 hV
    refine ⟨s / 2, K, half_pos hs, hK_nn, fun y hy ↦ ⟨hK_nn, Metric.ball x.1 s,
      Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (half_le_self hs.le) hy),
      fun a ha b hb ↦ hlip a (hball ha) b (hball hb)⟩⟩
  choose r K hr_pos hK_nn hloc using hpt
  have hcover : D ⊆ ⋃ x : D, Metric.ball x.1 (r x) := fun x hx ↦
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩
  obtain ⟨S, hS_cov⟩ := h.isCompact_D.elim_finite_subcover
    (fun x : D ↦ Metric.ball x.1 (r x)) (fun _ ↦ Metric.isOpen_ball) hcover
  have hS_ne : S.Nonempty := by
    obtain ⟨d₀, hd₀⟩ := h.nonempty_D
    obtain ⟨u, hu, _⟩ := Set.mem_iUnion₂.1 (hS_cov hd₀)
    exact ⟨u, hu⟩
  refine ⟨S.sup' hS_ne K, (hK_nn hS_ne.choose).trans (Finset.le_sup' K hS_ne.choose_spec),
    fun x hx g hg ↦ ?_⟩
  obtain ⟨u, huS, hxu⟩ := Set.mem_iUnion₂.1 (hS_cov hx)
  exact ((hloc u x hxu).norm_le_of_mem_clarkeGradSubdiff hg).trans (Finset.le_sup' K huS)

/-- Assumption 3.2 (`assp:boundedHc`): constraints are `C¹` with `H`-Lipschitz gradients. -/
structure HasLipschitzConstraintGradients (P : NonlinearProgram E ιEq ιIneq) where
  eqCon_c1 : ∀ i, ContDiff ℝ 1 (P.eqCon i)
  ineqCon_c1 : ∀ j, ContDiff ℝ 1 (P.ineqCon j)
  /-- Common Lipschitz constant `H ≥ 0` for all constraint gradients. -/
  H : ℝ
  H_nonneg : 0 ≤ H
  eqCon_grad_lip : ∀ i x y, ‖∇ (P.eqCon i) x - ∇ (P.eqCon i) y‖ ≤ H * ‖x - y‖
  ineqCon_grad_lip : ∀ j x y, ‖∇ (P.ineqCon j) x - ∇ (P.ineqCon j) y‖ ≤ H * ‖x - y‖

theorem HasLipschitzConstraintGradients.eqCon_taylor_bound
    {P : NonlinearProgram E ιEq ιIneq} (hc : HasLipschitzConstraintGradients P)
    (i : ιEq) (x d : E) {α : ℝ} (hα : 0 ≤ α) :
    |P.eqCon i (x + α • d) - P.eqCon i x - α * ⟪∇ (P.eqCon i) x, d⟫_ℝ| ≤
      (hc.H / 2) * α ^ 2 * ‖d‖ ^ 2 :=
  abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment (S := Set.univ) hα
    (fun _ _ ↦ Set.mem_univ _)
    (fun z _ ↦ (hc.eqCon_c1 i).differentiable one_ne_zero z)
    (fun y _ z _ ↦ hc.eqCon_grad_lip i y z)

theorem HasLipschitzConstraintGradients.ineqCon_taylor_bound
    {P : NonlinearProgram E ιEq ιIneq} (hc : HasLipschitzConstraintGradients P)
    (j : ιIneq) (x d : E) {α : ℝ} (hα : 0 ≤ α) :
    |P.ineqCon j (x + α • d) - P.ineqCon j x - α * ⟪∇ (P.ineqCon j) x, d⟫_ℝ| ≤
      (hc.H / 2) * α ^ 2 * ‖d‖ ^ 2 :=
  abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment (S := Set.univ) hα
    (fun _ _ ↦ Set.mem_univ _)
    (fun z _ ↦ (hc.ineqCon_c1 j).differentiable one_ne_zero z)
    (fun y _ z _ ↦ hc.ineqCon_grad_lip j y z)

end ObjAndConAssumptions

section IterateAndKLAssumptions

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Assumption 3.3 (`assp:Bk`): `Ω, Ω_k ⊆ D` (bounded convex compact `D`), and `B_k` are
uniformly bounded, symmetric, and uniformly positive definite (`dᵀ B_k d ≥ b‖d‖²`). -/
structure HasBoundedSQPIterates (P : NonlinearProgram E ιEq ιIneq) (D : Set E)
    (S : SQPIteration P) where
  feasible_subset : P.feasibleSet ⊆ D
  x_mem : ∀ k, S.x k ∈ D
  x_add_d_mem : ∀ k, S.x k + S.d k ∈ D
  B_symm : ∀ k u v, ⟪S.B k u, v⟫_ℝ = ⟪u, S.B k v⟫_ℝ
  /-- Uniform positive-definiteness coercivity lower bound `b > 0`. -/
  b : ℝ
  b_pos : 0 < b
  B_coercive : ∀ k d, b * ‖d‖ ^ 2 ≤ ⟪d, S.B k d⟫_ℝ
  /-- Uniform operator-norm upper bound `M_B ≥ 0` on `B_k`. -/
  M_B : ℝ
  M_B_nonneg : 0 ≤ M_B
  B_bounded : ∀ k, ‖S.B k‖ ≤ M_B

theorem HasBoundedSQPIterates.x_add_smul_d_mem {P : NonlinearProgram E ιEq ιIneq} {D : Set E}
    {S : SQPIteration P} (hD_conv : Convex ℝ D) (hb : HasBoundedSQPIterates P D S)
    (k : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : S.x k + α • S.d k ∈ D := by
  have hmem := hD_conv (hb.x_mem k) (hb.x_add_d_mem k) (sub_nonneg.2 hα1) hα0 (sub_add_cancel 1 α)
  have heq : (1 - α) • S.x k + α • (S.x k + S.d k) = S.x k + α • S.d k := by module
  rwa [heq] at hmem

/-- Assumption 5.2 (`assp:affine`): affine constraints and KL potential `L`. -/
structure AsspAffine (P : NonlinearProgram E ιEq ιIneq) (D : Set E) (σ l : ℝ) where
  eqCon_affine : ∀ i : ιEq, ∃ (a : E) (β : ℝ), ∀ x : E, P.eqCon i x = ⟪a, x⟫_ℝ + β
  ineqCon_affine : ∀ j : ιIneq, ∃ (a : E) (β : ℝ), ∀ x : E, P.ineqCon j x = ⟪a, x⟫_ℝ + β
  potential_KL : IsSubdiffKLFun (upperC2Potential P D σ l)

/-- Assumption 5.13 (`assp:KL`): KL potential `L` and `C²` constraints. -/
structure AsspKL (P : NonlinearProgram E ιEq ιIneq) (D : Set E) (σ l : ℝ) where
  potential_KL : IsSubdiffKLFun (upperC2Potential P D σ l)
  eqCon_c2 : ∀ i, ContDiff ℝ 2 (P.eqCon i)
  ineqCon_c2 : ∀ j, ContDiff ℝ 2 (P.ineqCon j)

/-- Assumption 5.14 (`assp:Bk-c`): eventual relation `c_b * b ≥ θ̄ * c_h` (`c_b ∈ (0, 1)`). -/
structure AsspBkC (P : NonlinearProgram E ιEq ιIneq) (D : Set E) (S : SQPIteration P)
    (hc : HasLipschitzConstraintGradients P) (hb : HasBoundedSQPIterates P D S)
    (thetaBar : ℝ) where
  /-- Curvature-balance factor `c_b ∈ (0, 1)`. -/
  c_b : ℝ
  c_b_mem : c_b ∈ Set.Ioo (0 : ℝ) 1
  /-- Threshold index `k_stabilize` from which `θ_k = θ̄`. -/
  k_stabilize : ℕ
  theta_eq : ∀ k ≥ k_stabilize, S.theta k = thetaBar
  c_b_bound : thetaBar * (((Fintype.card ιEq + Fintype.card ιIneq : ℕ) : ℝ) * hc.H) ≤ c_b * hb.b

end IterateAndKLAssumptions

end Assumptions

end

end Papers.arxiv_2310_19286
