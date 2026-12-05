module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwang Li, Housheng Su, "Decentralized
   Constraint-Coupled Optimization with Inexact Oracle", arXiv:2309.06330,
   https://arxiv.org/abs/2309.06330. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06330.Prelims
public import PaperLib.Optimization.AffinelyConstrained.DualFastGradient

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.Minimax.DanskinEnvelope

/-!
# Problem `(P1)-(P3)`, `Assumption 1`, Dual Regularity (`dual_property`), and Optimizers

Formalizes the primal-dual optimization setup `(P1)`–`(P3)`, `Assumption 1 (convex)`, Fenchel dual
smoothness and column-space strong concavity (`Lemma dual_property`), and the unique column-space
dual optimum `λ^*_c` (`Remark` after `dual_property`) together with primal optimality `x^*`.

## Main declarations

* `totalCost`, `totalGrad`, `IsCoupledProblemFeasible`, `AgentSmoothStrongConvex`, `muMin`, `lMax`.
* `dualObj`, `localDualObj`, `primalBlockOpt`, `primalFullOpt`, `primalOptOfLam`, `dualGrad`.
* `dual_property`, `dualOptCol`, `primalOpt`, `starProjection_eq_dualOptCol`.
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace
open Filter Set

namespace Papers.arxiv_2309_06330

/-! ### 1. Problem Formulation `(P1)`–`(P2)` and `Assumption 1 (convex)` -/

section ProblemAndAssumption

/-- Global separable objective `f(x) = ∑ i, f_i(x_i)` on `StackedX d` (`iDDGT.tex:513, 568`). -/
def totalCost {n : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ) (x : StackedX d) : ℝ :=
  ∑ i : Fin n, f i (x i)

theorem totalCost_def {n : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ) (x : StackedX d) :
    totalCost f x = ∑ i : Fin n, f i (x i) := by
  unfold totalCost; rfl

/-- Stacked gradient `∇f(x) = (g_0(x_0), ..., g_{n-1}(x_{n-1}))` on `StackedX d`. -/
def totalGrad {n : ℕ} {d : Fin n → ℕ}
    (g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i)))
    (x : StackedX d) : StackedX d :=
  WithLp.toLp 2 fun i : Fin n ↦ g i (x i)

theorem totalGrad_def {n : ℕ} {d : Fin n → ℕ}
    (g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i)))
    (x : StackedX d) :
    totalGrad g x = WithLp.toLp 2 fun i : Fin n ↦ g i (x i) := by
  unfold totalGrad; rfl

@[simp]
theorem totalGrad_apply {n : ℕ} {d : Fin n → ℕ}
    (g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i)))
    (x : StackedX d) (i : Fin n) :
    totalGrad g x i = g i (x i) := by
  unfold totalGrad; rfl

/-- Feasibility of the coupled equality constraint `∑ i, A_i x_i = b` (`iDDGT.tex:514, 517`). -/
def IsCoupledProblemFeasible {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∃ x : StackedX d, globalCouplingCLM A x = b

theorem isCoupledProblemFeasible_def {n p : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin p)) :
    IsCoupledProblemFeasible A b ↔ ∃ x : StackedX d, globalCouplingCLM A x = b := by
  unfold IsCoupledProblemFeasible; rfl

/-- **Assumption 1 (`convex`)** (`iDDGT.tex:569-571`): each local cost `f_i` is `μ_i`-strongly
convex and `l_i`-smooth over `ℝ^{d_i}` with positive constants `μ_i, l_i > 0`. -/
structure AgentSmoothStrongConvex {n : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i)))
    (μ l : Fin n → ℝ) : Prop where
  mu_pos : ∀ i : Fin n, 0 < μ i
  l_pos : ∀ i : Fin n, 0 < l i
  strongConvex : ∀ i : Fin n, StrongConvexOn Set.univ (μ i) (f i)
  lipschitzGrad : ∀ i : Fin n, TauCeti.HasLipschitzGrad (l i) (f i) (g i)

/-- Global strong convexity constant `μ = min_i μ_i` (`iDDGT.tex:588`). -/
def muMin {n : ℕ} [NeZero n] (μ : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty μ

theorem muMin_def {n : ℕ} [NeZero n] (μ : Fin n → ℝ) :
    muMin μ = Finset.univ.inf' Finset.univ_nonempty μ := by
  unfold muMin; rfl

/-- Global smoothness constant `l = max_i l_i` (`iDDGT.tex:588`). -/
def lMax {n : ℕ} [NeZero n] (l : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty l

theorem lMax_def {n : ℕ} [NeZero n] (l : Fin n → ℝ) :
    lMax l = Finset.univ.sup' Finset.univ_nonempty l := by
  unfold lMax; rfl

theorem muMin_le {n : ℕ} [NeZero n] (μ : Fin n → ℝ) (i : Fin n) : muMin μ ≤ μ i := by
  rw [muMin_def]; exact Finset.inf'_le μ (Finset.mem_univ i)

theorem le_lMax {n : ℕ} [NeZero n] (l : Fin n → ℝ) (i : Fin n) : l i ≤ lMax l := by
  rw [lMax_def]; exact Finset.le_sup' l (Finset.mem_univ i)

theorem muMin_pos {n : ℕ} [NeZero n] {d : Fin n → ℕ}
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i))}
    {μ l : Fin n → ℝ} (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l) :
    0 < muMin μ := by
  rw [muMin_def, Finset.lt_inf'_iff]; exact fun i _ ↦ h.mu_pos i

theorem lMax_pos {n : ℕ} [NeZero n] {d : Fin n → ℕ}
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i))}
    {μ l : Fin n → ℝ} (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l) :
    0 < lMax l := by
  have i0 : Fin n := 0
  exact (h.l_pos i0).trans_le (le_lMax l i0)

theorem mu_le_l_of_neZero {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i))}
    {μ l : Fin n → ℝ} (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l) (i : Fin n) :
    μ i ≤ l i := by
  let e : EuclideanSpace ℝ (Fin (d i)) := WithLp.toLp 2 (Pi.single (0 : Fin (d i)) (1 : ℝ))
  have he : e ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun u : EuclideanSpace ℝ (Fin (d i)) ↦ u 0) h0
    simp [e] at hv
  have : Nontrivial (EuclideanSpace ℝ (Fin (d i))) := ⟨⟨e, 0, he⟩⟩
  exact StrongConvexOn.le_of_hasLipschitzGrad (h.strongConvex i) (h.lipschitzGrad i)

theorem muMin_le_lMax {n : ℕ} [NeZero n] {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i))}
    {μ l : Fin n → ℝ} (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l) :
    muMin μ ≤ lMax l :=
  (muMin_le μ 0).trans ((mu_le_l_of_neZero h 0).trans (le_lMax l 0))

theorem strongConvexOn_totalCost {n : ℕ} [NeZero n] {d : Fin n → ℕ}
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i))}
    {μ l : Fin n → ℝ} (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l) :
    StrongConvexOn Set.univ (muMin μ) (totalCost f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcoord : ∀ i : Fin n, f i (a • x i + b • y i) ≤
      a * f i (x i) + b * f i (y i) - a * b * (muMin μ / 2 * ‖x i - y i‖ ^ 2) := fun i ↦ by
    have hi := (h.strongConvex i).2 (mem_univ (x i)) (mem_univ (y i)) ha hb hab
    simp only [smul_eq_mul] at hi
    have hmi : muMin μ / 2 * ‖x i - y i‖ ^ 2 ≤ μ i / 2 * ‖x i - y i‖ ^ 2 := by
      gcongr; exact muMin_le μ i
    nlinarith [mul_nonneg ha hb]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ ↦ hcoord i
  simp only [totalCost_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum ⊢
  simpa only [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply] using hsum

theorem hasLipschitzGrad_totalCost {n : ℕ} [NeZero n] {d : Fin n → ℕ}
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i))}
    {μ l : Fin n → ℝ} (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l) :
    TauCeti.HasLipschitzGrad (lMax l) (totalCost f) (totalGrad g) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨(lMax_pos h).le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · let proj : ∀ i : Fin n, StackedX d →L[ℝ] EuclideanSpace ℝ (Fin (d i)) :=
      fun i ↦ PiLp.proj 2 (fun j ↦ EuclideanSpace ℝ (Fin (d j))) i
    have hterm : ∀ i : Fin n, HasFDerivAt (fun z : StackedX d ↦ f i (z i))
        ((innerSL ℝ (g i (x i))).comp (proj i)) x := fun i ↦
      ((h.lipschitzGrad i).hasFDerivAt (x i)).comp x (proj i).hasFDerivAt
    have hsum_raw := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin n))) fun i _ ↦ hterm i
    have hsum : HasFDerivAt (totalCost f)
        (∑ i : Fin n, (innerSL ℝ (g i (x i))).comp (proj i)) x := by
      convert hsum_raw using 1
      ext z
      simp [totalCost_def]
    have hclm : (∑ i : Fin n, (innerSL ℝ (g i (x i))).comp (proj i)) =
        innerSL ℝ (totalGrad g x) := by
      ext v
      simp [PiLp.inner_apply, proj, PiLp.proj_apply]
    rwa [hclm] at hsum
  · refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (lMax_pos h).le (norm_nonneg _))).mp ?_
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : ‖g i (x i) - g i (y i)‖ ≤ lMax l * ‖x i - y i‖ :=
      ((h.lipschitzGrad i).lipschitz (x i) (y i)).trans
        (mul_le_mul_of_nonneg_right (le_lMax l i) (norm_nonneg _))
    rw [PiLp.sub_apply, PiLp.sub_apply, totalGrad_apply, totalGrad_apply, ← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (lMax_pos h).le (norm_nonneg _))).mpr hi

end ProblemAndAssumption

/-! ### 2. Dual Function `(P3)`, Primal Recovery, and `Lemma dual_property` -/

section DualProblem

/-- Global Lagrange dual objective `φ(λ) = inf_x { f(x) + ⟪λ, Ax - b⟫ }` (`iDDGT.tex:575`). -/
def dualObj {n p : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b lam : EuclideanSpace ℝ (Fin p)) : ℝ :=
  sInf (Set.range fun x : StackedX d ↦ totalCost f x + ⟪lam, globalCouplingCLM A x - b⟫_ℝ)

theorem dualObj_def {n p : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b lam : EuclideanSpace ℝ (Fin p)) :
    dualObj f A b lam =
      sInf (Set.range fun x : StackedX d ↦ totalCost f x + ⟪lam, globalCouplingCLM A x - b⟫_ℝ) := by
  unfold dualObj; rfl

/-- Per-agent dual component `φ_i(λ) = inf_{x_i} { f_i(x_i) + ⟪λ, A_i x_i - (1/n) b⟫ }`
(`iDDGT.tex:576-577`). -/
def localDualObj {n p : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b lam : EuclideanSpace ℝ (Fin p)) (i : Fin n) : ℝ :=
  sInf (Set.range fun xi : EuclideanSpace ℝ (Fin (d i)) ↦
    f i xi + ⟪lam, localCLM A i xi - ((n : ℝ)⁻¹ • b)⟫_ℝ)

theorem localDualObj_def {n p : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b lam : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    localDualObj f A b lam i = sInf (Set.range fun xi : EuclideanSpace ℝ (Fin (d i)) ↦
      f i xi + ⟪lam, localCLM A i xi - ((n : ℝ)⁻¹ • b)⟫_ℝ) := by
  unfold localDualObj; rfl

/-- Agent-`i` subproblem exact minimizer `x_i^*(λ_i) = argmin (f_i(x_i) + ⟪λ_i, A_i x_i⟫)`. -/
def primalBlockOpt {n p : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (lam : EuclideanSpace ℝ (Fin p)) (i : Fin n) : EuclideanSpace ℝ (Fin (d i)) :=
  Optimization.dualPrimalMap (f i) (-((localCLM A i).adjoint lam))

theorem primalBlockOpt_def {n p : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (lam : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    primalBlockOpt f A lam i =
      Optimization.dualPrimalMap (f i) (-((localCLM A i).adjoint lam)) := by
  unfold primalBlockOpt; rfl

/-- Stacked exact minimizer `x^*(z)` with `i`-th block `x_i^*(z_i)` (`iDDGT.tex:681`). -/
def primalFullOpt {n p : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (z : StackedZ n p) : StackedX d :=
  WithLp.toLp 2 fun i : Fin n ↦ primalBlockOpt f A (z i) i

theorem primalFullOpt_def {n p : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (z : StackedZ n p) :
    primalFullOpt f A z = WithLp.toLp 2 fun i : Fin n ↦ primalBlockOpt f A (z i) i := by
  unfold primalFullOpt; rfl

@[simp]
theorem primalFullOpt_apply {n p : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (z : StackedZ n p) (i : Fin n) :
    primalFullOpt f A z i = primalBlockOpt f A (z i) i := by
  unfold primalFullOpt; rfl

/-- Consensus-multiplier exact primal recovery `x^*(λ) = x^*(1 ⊗ λ)` (`iDDGT.tex:588`). -/
def primalOptOfLam {n p : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (lam : EuclideanSpace ℝ (Fin p)) : StackedX d :=
  primalFullOpt f A (replicateZ n lam)

theorem primalOptOfLam_def {n p : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (lam : EuclideanSpace ℝ (Fin p)) :
    primalOptOfLam f A lam = primalFullOpt f A (replicateZ n lam) := by
  unfold primalOptOfLam; rfl

@[simp]
theorem primalOptOfLam_apply {n p : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (lam : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    primalOptOfLam f A lam i = primalBlockOpt f A lam i := by
  rw [primalOptOfLam_def, primalFullOpt_apply, replicateZ_apply]

/-- Dual gradient `∇φ(λ) = A x^*(λ) - b` (`iDDGT.tex:586`). -/
def dualGrad {n p : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b lam : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  globalCouplingCLM A (primalOptOfLam f A lam) - b

theorem dualGrad_def {n p : ℕ} {d : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b lam : EuclideanSpace ℝ (Fin p)) :
    dualGrad f A b lam = globalCouplingCLM A (primalOptOfLam f A lam) - b := by
  unfold dualGrad; rfl

section DualRegularityProofs

variable {n p : ℕ} {d : Fin n → ℕ}
  {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
  {g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i))}
  {μ l : Fin n → ℝ}

theorem grad_primalBlockOpt (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (lam : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    g i (primalBlockOpt f A lam i) = -((localCLM A i).adjoint lam) := by
  rw [primalBlockOpt_def]
  exact Optimization.grad_dualPrimalMap (h.mu_pos i) (h.strongConvex i)
    (h.lipschitzGrad i) (-((localCLM A i).adjoint lam))

theorem primalBlockOpt_isMinOn (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b lam : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    IsMinOn (fun xi : EuclideanSpace ℝ (Fin (d i)) ↦
      f i xi + ⟪lam, localCLM A i xi - ((n : ℝ)⁻¹ • b)⟫_ℝ) Set.univ
      (primalBlockOpt f A lam i) := by
  intro xi _
  have hmax := Optimization.isMaxOn_dualPrimalMap (h.mu_pos i) (h.strongConvex i)
    (h.lipschitzGrad i) (-((localCLM A i).adjoint lam)) (mem_univ xi)
  rw [← primalBlockOpt_def] at hmax
  change ⟪-((localCLM A i).adjoint lam), xi⟫_ℝ - f i xi ≤
    ⟪-((localCLM A i).adjoint lam), primalBlockOpt f A lam i⟫_ℝ -
      f i (primalBlockOpt f A lam i) at hmax
  change f i (primalBlockOpt f A lam i) +
      ⟪lam, localCLM A i (primalBlockOpt f A lam i) - ((n : ℝ)⁻¹ • b)⟫_ℝ ≤
    f i xi + ⟪lam, localCLM A i xi - ((n : ℝ)⁻¹ • b)⟫_ℝ
  rw [inner_neg_left, inner_neg_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left] at hmax
  rw [inner_sub_right, inner_sub_right]
  linarith

theorem totalGrad_primalFullOpt (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (z : StackedZ n p) :
    totalGrad g (primalFullOpt f A z) = -((blockDiagCLM A).adjoint z) := by
  ext i k
  rw [PiLp.neg_apply, totalGrad_apply, primalFullOpt_apply, grad_primalBlockOpt h A (z i) i,
    blockDiagCLM_adjoint_apply, PiLp.neg_apply]

theorem totalGrad_primalOptOfLam (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (lam : EuclideanSpace ℝ (Fin p)) :
    totalGrad g (primalOptOfLam f A lam) = -((globalCouplingCLM A).adjoint lam) := by
  rw [primalOptOfLam_def, totalGrad_primalFullOpt h A (replicateZ n lam),
    blockDiagCLM_adjoint_replicateZ]

variable [NeZero n]

theorem primalFullOpt_eq_dualPrimalMap (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (z : StackedZ n p) :
    primalFullOpt f A z =
      Optimization.dualPrimalMap (totalCost f) (-((blockDiagCLM A).adjoint z)) := by
  rw [← totalGrad_primalFullOpt h A z]
  exact (Optimization.dualPrimalMap_grad (muMin_pos h) (strongConvexOn_totalCost h)
    (hasLipschitzGrad_totalCost h) (primalFullOpt f A z)).symm

theorem primalOptOfLam_eq_dualPrimalMap (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (lam : EuclideanSpace ℝ (Fin p)) :
    primalOptOfLam f A lam =
      Optimization.dualPrimalMap (totalCost f) (-((globalCouplingCLM A).adjoint lam)) := by
  rw [primalOptOfLam_def, primalFullOpt_eq_dualPrimalMap h A (replicateZ n lam),
    blockDiagCLM_adjoint_replicateZ]

theorem primalFullOpt_lipschitz (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (z₁ z₂ : StackedZ n p) :
    ‖primalFullOpt f A z₁ - primalFullOpt f A z₂‖ ≤
      (sigmaMaxBoldA A / muMin μ) * ‖z₁ - z₂‖ := by
  have hcoerc := convex_property (strongConvexOn_totalCost h)
    (hasLipschitzGrad_totalCost h).hasFDerivAt (primalFullOpt f A z₁) (primalFullOpt f A z₂)
  rw [totalGrad_primalFullOpt h A z₁, totalGrad_primalFullOpt h A z₂, neg_sub_neg,
    ← map_sub] at hcoerc
  have hadj := (norm_blockDiagCLM_adjoint_le A (z₂ - z₁)).trans_eq (by rw [norm_sub_rev])
  have hle : muMin μ * ‖primalFullOpt f A z₁ - primalFullOpt f A z₂‖ ≤
      sigmaMaxBoldA A * ‖z₁ - z₂‖ := hcoerc.trans hadj
  exact ((le_div_iff₀' (muMin_pos h)).mpr hle).trans_eq (mul_div_right_comm _ _ _)

theorem primalOptOfLam_lipschitz (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (lam₁ lam₂ : EuclideanSpace ℝ (Fin p)) :
    ‖primalOptOfLam f A lam₁ - primalOptOfLam f A lam₂‖ ≤
      (sigmaMaxA A / muMin μ) * ‖lam₁ - lam₂‖ := by
  have hcoerc := convex_property (strongConvexOn_totalCost h)
    (hasLipschitzGrad_totalCost h).hasFDerivAt (primalOptOfLam f A lam₁)
    (primalOptOfLam f A lam₂)
  rw [totalGrad_primalOptOfLam h A lam₁, totalGrad_primalOptOfLam h A lam₂, neg_sub_neg,
    ← map_sub] at hcoerc
  have hadj := (norm_globalCouplingCLM_adjoint_le A (lam₂ - lam₁)).trans_eq (by rw [norm_sub_rev])
  have hle : muMin μ * ‖primalOptOfLam f A lam₁ - primalOptOfLam f A lam₂‖ ≤
      sigmaMaxA A * ‖lam₁ - lam₂‖ := hcoerc.trans hadj
  exact ((le_div_iff₀' (muMin_pos h)).mpr hle).trans_eq (mul_div_right_comm _ _ _)

private lemma sum_localInner_eq_global {p : ℕ} (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b lam : EuclideanSpace ℝ (Fin p)) (u : StackedX d) :
    ∑ i : Fin n, ⟪lam, localCLM A i (u i) - ((n : ℝ)⁻¹ • b)⟫_ℝ =
      ⟪lam, globalCouplingCLM A u - b⟫_ℝ := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [← inner_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn, one_smul,
    ← globalCouplingCLM_apply]

theorem primalOptOfLam_isMinOn (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (b lam : EuclideanSpace ℝ (Fin p)) :
    IsMinOn (fun x : StackedX d ↦ totalCost f x + ⟪lam, globalCouplingCLM A x - b⟫_ℝ) Set.univ
      (primalOptOfLam f A lam) := by
  intro x _
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ ↦
    primalBlockOpt_isMinOn h A b lam i (mem_univ (x i))
  simp only [Finset.sum_add_distrib] at hsum
  simp_rw [← primalOptOfLam_apply f A lam] at hsum
  change (∑ i : Fin n, f i (primalOptOfLam f A lam i)) +
      ∑ i : Fin n, ⟪lam, localCLM A i (primalOptOfLam f A lam i) - ((n : ℝ)⁻¹ • b)⟫_ℝ ≤
    (∑ i : Fin n, f i (x i)) + ∑ i : Fin n, ⟪lam, localCLM A i (x i) - ((n : ℝ)⁻¹ • b)⟫_ℝ at hsum
  rw [← totalCost_def, ← totalCost_def, sum_localInner_eq_global, sum_localInner_eq_global] at hsum
  exact hsum

private lemma csInf_range_eq_of_isMinOn {α : Type*} [Nonempty α] (φ : α → ℝ) {xStar : α}
    (hmin : IsMinOn φ Set.univ xStar) : sInf (Set.range φ) = φ xStar :=
  le_antisymm (csInf_le ⟨φ xStar, Set.forall_mem_range.mpr fun x ↦ hmin (mem_univ x)⟩
    (mem_range_self xStar)) (le_csInf (range_nonempty _) (Set.forall_mem_range.mpr
      fun x ↦ hmin (mem_univ x)))

theorem dualObj_eq_eval (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (b lam : EuclideanSpace ℝ (Fin p)) :
    dualObj f A b lam =
      totalCost f (primalOptOfLam f A lam) +
        ⟪lam, globalCouplingCLM A (primalOptOfLam f A lam) - b⟫_ℝ := by
  rw [dualObj_def]
  exact csInf_range_eq_of_isMinOn _ (primalOptOfLam_isMinOn h A b lam)

theorem dualObj_eq_sum_localDualObj (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (b lam : EuclideanSpace ℝ (Fin p)) :
    dualObj f A b lam = ∑ i : Fin n, localDualObj f A b lam i := by
  rw [dualObj_eq_eval h A b lam]
  have hterm : ∀ i : Fin n, localDualObj f A b lam i =
      f i (primalBlockOpt f A lam i) +
        ⟪lam, localCLM A i (primalBlockOpt f A lam i) - ((n : ℝ)⁻¹ • b)⟫_ℝ := fun i ↦ by
    rw [localDualObj_def]
    exact csInf_range_eq_of_isMinOn _ (primalBlockOpt_isMinOn h A b lam i)
  simp_rw [hterm, Finset.sum_add_distrib, totalCost_def, primalOptOfLam_apply]
  congr 1
  have hsum := (sum_localInner_eq_global A b lam (primalOptOfLam f A lam)).symm
  simpa only [primalOptOfLam_apply] using hsum

theorem dualObj_eq_neg_compositeDualObj (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (b lam : EuclideanSpace ℝ (Fin p)) :
    dualObj f A b lam =
      -Optimization.compositeDualObj (totalCost f) (globalCouplingCLM A).adjoint (-lam) -
        ⟪lam, b⟫_ℝ := by
  rw [dualObj_eq_eval h A b lam, Optimization.compositeDualObj_def, map_neg,
    Optimization.fenchelConjReal_eq_eval_dualPrimalMap (muMin_pos h)
      (strongConvexOn_totalCost h) (hasLipschitzGrad_totalCost h),
    ← primalOptOfLam_eq_dualPrimalMap h A lam, inner_neg_left,
    ContinuousLinearMap.adjoint_inner_left, inner_sub_right]
  ring

omit [NeZero n] in
private lemma globalCouplingCLM_adjoint_eq (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) :
    ∀ (x : StackedX d) (y : EuclideanSpace ℝ (Fin p)),
      ⟪globalCouplingCLM A x, y⟫_ℝ = ⟪x, (globalCouplingCLM A).adjoint y⟫_ℝ :=
  fun x y ↦ (ContinuousLinearMap.adjoint_inner_right (globalCouplingCLM A) x y).symm

omit [NeZero n] in
private lemma norm_globalCouplingCLM_sq_le (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) :
    ∀ x : StackedX d, ‖globalCouplingCLM A x‖ ^ 2 ≤ sigmaMaxA A ^ 2 * ‖x‖ ^ 2 := fun x ↦ by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_globalCouplingCLM_le A x) 2

theorem hasFDerivAt_dualObj (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (b lam : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (dualObj f A b) (innerSL ℝ (dualGrad f A b lam)) lam := by
  have heq : dualObj f A b = fun z ↦
      -Optimization.compositeDualObj (totalCost f) (globalCouplingCLM A).adjoint (-z) -
        ⟪z, b⟫_ℝ := funext (dualObj_eq_neg_compositeDualObj h A b)
  rw [heq]
  have hcomp := Optimization.hasLipschitzGrad_compositeDualObj (muMin_pos h)
    (sq_nonneg (sigmaMaxA A)) (strongConvexOn_totalCost h) (hasLipschitzGrad_totalCost h)
    (globalCouplingCLM_adjoint_eq A) (norm_globalCouplingCLM_sq_le A)
  have hd1 := ((hcomp.hasFDerivAt (-lam)).comp lam (hasFDerivAt_id lam).neg).neg
  have hd2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪z, b⟫_ℝ) (innerSL ℝ b) lam := by
    have heq2 : (fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪z, b⟫_ℝ) = innerSL ℝ b := by
      ext z; simp only [innerSL_apply_apply]; exact real_inner_comm b z
    rw [heq2]
    exact (innerSL ℝ b).hasFDerivAt
  refine (hd1.sub hd2).congr_fderiv ?_
  ext v
  simp only [sub_apply, neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, neg_neg, Optimization.compositeDualGrad_def, map_neg,
    ← primalOptOfLam_eq_dualPrimalMap h A lam, dualGrad_def, inner_sub_left]

theorem dualGrad_lipschitz (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (b lam₁ lam₂ : EuclideanSpace ℝ (Fin p)) :
    ‖dualGrad f A b lam₁ - dualGrad f A b lam₂‖ ≤
      (sigmaMaxA A ^ 2 / muMin μ) * ‖lam₁ - lam₂‖ := by
  have hcomp := Optimization.hasLipschitzGrad_compositeDualObj (muMin_pos h)
    (sq_nonneg (sigmaMaxA A)) (strongConvexOn_totalCost h) (hasLipschitzGrad_totalCost h)
    (globalCouplingCLM_adjoint_eq A) (norm_globalCouplingCLM_sq_le A)
  have hlip := hcomp.lipschitz (-lam₁) (-lam₂)
  have hdiff : Optimization.compositeDualGrad (totalCost f) (globalCouplingCLM A)
      (globalCouplingCLM A).adjoint (-lam₁) -
      Optimization.compositeDualGrad (totalCost f) (globalCouplingCLM A)
      (globalCouplingCLM A).adjoint (-lam₂) = dualGrad f A b lam₁ - dualGrad f A b lam₂ := by
    simp only [Optimization.compositeDualGrad_def, map_neg,
      ← primalOptOfLam_eq_dualPrimalMap h A _, dualGrad_def]
    abel
  rw [hdiff, neg_sub_neg, norm_sub_rev lam₂ lam₁] at hlip
  exact hlip

theorem strongConcaveOn_dualObj_colSpace [∀ i, NeZero (d i)]
    (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin p)) :
    StrongConcaveOn (colSpace A : Set (EuclideanSpace ℝ (Fin p)))
      (sigmaMinA A ^ 2 / lMax l) (dualObj f A b) := by
  have hμA : ∀ v ∈ colSpace A,
      sigmaMinA A ^ 2 * ‖v‖ ^ 2 ≤ ‖(globalCouplingCLM A).adjoint v‖ ^ 2 := fun v hv ↦ by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (sigmaMinA_nonneg A) (norm_nonneg v))
      (sigmaMinA_mul_norm_le_adjoint A hv) 2
  have hsc := Optimization.strongConvexOn_compositeDualObj (muMin_pos h) (muMin_le_lMax h)
    (strongConvexOn_totalCost h) (hasLipschitzGrad_totalCost h) hμA
  rw [Optimization.strongConcaveOn_iff_strongConvexOn_neg]
  refine ⟨(colSpace A).convex, fun y₁ hy₁ y₂ hy₂ a b_ ha hb hab ↦ ?_⟩
  have hstep := hsc.2 (neg_mem hy₁) (neg_mem hy₂) ha hb hab
  have heq : ∀ z : EuclideanSpace ℝ (Fin p), (-dualObj f A b) z =
      Optimization.compositeDualObj (totalCost f) (globalCouplingCLM A).adjoint (-z) +
        ⟪z, b⟫_ℝ := fun z ↦ by
    change -dualObj f A b z = _
    rw [dualObj_eq_neg_compositeDualObj h A b z]
    ring
  simp only [heq, neg_add, ← smul_neg, smul_eq_mul] at hstep ⊢
  rw [neg_sub_neg, norm_sub_rev] at hstep
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linarith

/-- **Lemma `dual_property`** (`iDDGT.tex:589-591`):
Under `Assumption 1 (convex)`, `φ` is `(σ_max(A)^2 / μ)`-smooth on `ℝ^p` (in gradient-Lipschitz
convex sense on `-φ`) and `(σ_min(A)^2 / l)`-strongly concave on `Col(A)`. -/
theorem dual_property [∀ i, NeZero (d i)]
    (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin p)) :
    TauCeti.HasLipschitzGrad (sigmaMaxA A ^ 2 / muMin μ)
        (fun lam ↦ -dualObj f A b lam) (fun lam ↦ -dualGrad f A b lam) ∧
      StrongConcaveOn (colSpace A : Set (EuclideanSpace ℝ (Fin p)))
        (sigmaMinA A ^ 2 / lMax l) (dualObj f A b) :=
  ⟨⟨div_nonneg (sq_nonneg _) (muMin_pos h).le,
      fun lam ↦ ((hasFDerivAt_dualObj h A b lam).neg).congr_fderiv (by ext v; simp),
      fun lam₁ lam₂ ↦ by
        change ‖-dualGrad f A b lam₁ - (-dualGrad f A b lam₂)‖ ≤ _
        rw [neg_sub_neg, norm_sub_rev]
        simpa [norm_sub_rev] using dualGrad_lipschitz h A b lam₁ lam₂⟩,
    strongConcaveOn_dualObj_colSpace h A b⟩

end DualRegularityProofs

end DualProblem

/-! ### 3. Unique Column-Space Dual Optimum `λ^*_c` and Primal Optimum `x^*` -/

section OptimalPair

variable {n p : ℕ} [NeZero n] {d : Fin n → ℕ}
  {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
  {g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i))}
  {μ l : Fin n → ℝ}

private def shiftedCost (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (xFeas : StackedX d) (y : StackedX d) : ℝ :=
  totalCost f (y + xFeas)

private def shiftedGrad
    (g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i)))
    (xFeas : StackedX d) (y : StackedX d) : StackedX d :=
  totalGrad g (y + xFeas)

private lemma strongConvexOn_shiftedCost
    (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l) (xFeas : StackedX d) :
    StrongConvexOn Set.univ (muMin μ) (shiftedCost f xFeas) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  have hcomb : (a • y₁ + b • y₂) + xFeas = a • (y₁ + xFeas) + b • (y₂ + xFeas) := by
    rw [smul_add, smul_add]
    have h1 : a • xFeas + b • xFeas = xFeas := by rw [← add_smul, hab, one_smul]
    calc a • y₁ + b • y₂ + xFeas
        = a • y₁ + b • y₂ + (a • xFeas + b • xFeas) := by rw [h1]
      _ = (a • y₁ + a • xFeas) + (b • y₂ + b • xFeas) := by abel
  have hsc := (strongConvexOn_totalCost h).2 (mem_univ (y₁ + xFeas)) (mem_univ (y₂ + xFeas))
    ha hb hab
  simp only [shiftedCost, hcomb, smul_eq_mul, add_sub_add_right_eq_sub] at hsc ⊢
  exact hsc

private lemma hasLipschitzGrad_comp_add_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : TauCeti.HasLipschitzGrad L f g) (c : E) :
    TauCeti.HasLipschitzGrad L (fun w ↦ f (w + c)) (fun w ↦ g (w + c)) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hf.nonneg, fun y ↦ ?_, fun y₁ y₂ ↦ by
    simpa [add_sub_add_right_eq_sub] using hf.lipschitz (y₁ + c) (y₂ + c)⟩
  have hadd : HasFDerivAt (fun w : E ↦ w + c) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).add_const c
  have hd := (hf.hasFDerivAt (y + c)).comp y hadd
  simpa [Function.comp_def] using hd

private lemma hasLipschitzGrad_shiftedCost
    (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l) (xFeas : StackedX d) :
    TauCeti.HasLipschitzGrad (lMax l) (shiftedCost f xFeas) (shiftedGrad g xFeas) :=
  hasLipschitzGrad_comp_add_const (hasLipschitzGrad_totalCost h) xFeas

private lemma compositeDualObj_shiftedCost_eq
    (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    {b : EuclideanSpace ℝ (Fin p)} {xFeas : StackedX d} (hfeas : globalCouplingCLM A xFeas = b)
    (lam : EuclideanSpace ℝ (Fin p)) :
    Optimization.compositeDualObj (shiftedCost f xFeas) (globalCouplingCLM A).adjoint (-lam) =
      -dualObj f A b lam := by
  rw [Optimization.compositeDualObj_eq_sSup (shiftedCost f xFeas) (globalCouplingCLM_adjoint_eq A)]
  have heq : (Set.range fun y : StackedX d ↦
      -shiftedCost f xFeas y + ⟪-lam, globalCouplingCLM A y⟫_ℝ) =
      (Set.range fun x : StackedX d ↦
        -(totalCost f x + ⟪lam, globalCouplingCLM A x - b⟫_ℝ)) := by
    ext r
    simp only [Set.mem_range, shiftedCost]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y + xFeas, ?_⟩
      rw [map_add, hfeas, add_sub_cancel_right, inner_neg_left]
      ring
    · rintro ⟨x, rfl⟩
      refine ⟨x - xFeas, ?_⟩
      rw [sub_add_cancel, map_sub, hfeas, inner_neg_left]
      ring
  rw [heq, dualObj_eq_eval h A b lam]
  have hmax : IsMaxOn (fun x : StackedX d ↦ -(totalCost f x + ⟪lam, globalCouplingCLM A x - b⟫_ℝ))
      Set.univ (primalOptOfLam f A lam) := fun x _ ↦
    neg_le_neg (primalOptOfLam_isMinOn h A b lam (mem_univ x))
  exact le_antisymm
    (csSup_le (range_nonempty _) (Set.forall_mem_range.mpr fun x ↦ hmax (mem_univ x)))
    (le_csSup ⟨_, Set.forall_mem_range.mpr fun x ↦ hmax (mem_univ x)⟩ (mem_range_self _))

private lemma dualPrimalMap_shiftedCost_eq
    (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (xFeas : StackedX d)
    (lam : EuclideanSpace ℝ (Fin p)) :
    Optimization.dualPrimalMap (shiftedCost f xFeas) ((globalCouplingCLM A).adjoint (-lam)) =
      primalOptOfLam f A lam - xFeas := by
  have hsc := strongConvexOn_shiftedCost h xFeas
  have hsm := hasLipschitzGrad_shiftedCost h xFeas
  symm
  rw [← Optimization.isMaxOn_iff_eq_dualPrimalMap (muMin_pos h) hsc hsm]
  intro y _
  have hmin := primalOptOfLam_isMinOn h A (globalCouplingCLM A xFeas) lam (mem_univ (y + xFeas))
  simp only [Set.mem_ofPred_eq, shiftedCost, map_add, add_sub_cancel_right] at hmin ⊢
  simp_rw [map_neg, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  rw [sub_add_cancel, map_sub, inner_sub_right]
  rw [inner_sub_right] at hmin
  linarith

variable [∀ i, NeZero (d i)]

private lemma existsUnique_dualOptCol
    (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (hA : globalCouplingCLM A ≠ 0)
    (hfeas : IsCoupledProblemFeasible A b) :
    ∃! lamStar : EuclideanSpace ℝ (Fin p),
      lamStar ∈ colSpace A ∧ IsMaxOn (dualObj f A b) (colSpace A : Set _) lamStar := by
  obtain ⟨xFeas, hxFeas⟩ := hfeas
  have hσ_pos : 0 < sigmaMinA A ^ 2 := sq_pos_of_pos ((sigmaMinA_pos_iff A).mpr hA)
  have hσ_le : sigmaMinA A ^ 2 ≤ sigmaMaxA A ^ 2 :=
    pow_le_pow_left₀ (sigmaMinA_nonneg A) (sigmaMinA_le_sigmaMaxA A) 2
  have hμA : ∀ y ∈ colSpace A,
      sigmaMinA A ^ 2 * ‖y‖ ^ 2 ≤ ‖(globalCouplingCLM A).adjoint y‖ ^ 2 := fun y hy ↦ by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (sigmaMinA_nonneg A) (norm_nonneg y))
      (sigmaMinA_mul_norm_le_adjoint A hy) 2
  obtain ⟨yStar, ⟨hyStar_mem, hyStar_min⟩, hyStar_uniq⟩ :=
    Optimization.existsUnique_isMinOn_compositeDualObj (muMin_pos h) (muMin_le_lMax h) hσ_pos
      hσ_le (strongConvexOn_shiftedCost h xFeas) (hasLipschitzGrad_shiftedCost h xFeas)
      (globalCouplingCLM_adjoint_eq A) (norm_globalCouplingCLM_sq_le A) (isClosed_colSpace A) hμA
  refine ⟨-yStar, ⟨neg_mem hyStar_mem, fun z hz ↦ ?_⟩, fun z ⟨hz_mem, hz_max⟩ ↦ ?_⟩
  · have hm : Optimization.compositeDualObj (shiftedCost f xFeas) (globalCouplingCLM A).adjoint
        (-(-yStar)) ≤
        Optimization.compositeDualObj (shiftedCost f xFeas) (globalCouplingCLM A).adjoint (-z) := by
      rw [neg_neg]; exact hyStar_min (neg_mem hz)
    rw [compositeDualObj_shiftedCost_eq h A hxFeas (-yStar),
      compositeDualObj_shiftedCost_eq h A hxFeas z] at hm
    exact neg_le_neg_iff.mp hm
  · have hmin_neg : IsMinOn (Optimization.compositeDualObj (shiftedCost f xFeas)
        (globalCouplingCLM A).adjoint) (colSpace A : Set _) (-z) := fun w hw ↦ by
      have hm : dualObj f A b (-w) ≤ dualObj f A b z := hz_max (neg_mem hw)
      have hm_neg : -dualObj f A b z ≤ -dualObj f A b (-w) := neg_le_neg hm
      rw [← compositeDualObj_shiftedCost_eq h A hxFeas z,
        ← compositeDualObj_shiftedCost_eq h A hxFeas (-w), neg_neg] at hm_neg
      exact hm_neg
    have hneg_eq : -z = yStar := hyStar_uniq (-z) ⟨neg_mem hz_mem, hmin_neg⟩
    rw [← neg_neg z, hneg_eq]

/-- Unique column-space dual solution `λ^*_c ∈ Col(A)` (`iDDGT.tex:595`). -/
def dualOptCol (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) := by
  classical
  exact if h : ∃ lam : EuclideanSpace ℝ (Fin p),
      lam ∈ colSpace A ∧ IsMaxOn (dualObj f A b) (colSpace A : Set _) lam
    then Classical.choose h else 0

omit [NeZero n] [∀ i, NeZero (d i)] in
theorem dualOptCol_def (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin p)) :
    dualOptCol f A b = (by
      classical
      exact if h : ∃ lam : EuclideanSpace ℝ (Fin p),
          lam ∈ colSpace A ∧ IsMaxOn (dualObj f A b) (colSpace A : Set _) lam
        then Classical.choose h else 0) := by
  unfold dualOptCol; rfl

/-- Unique primal optimal solution `x^* = x^*(λ^*_c)` of `(P1)/(P2)` (`iDDGT.tex:1051-1056`). -/
def primalOpt (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin p)) :
    StackedX d :=
  primalOptOfLam f A (dualOptCol f A b)

omit [NeZero n] [∀ i, NeZero (d i)] in
theorem primalOpt_def (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin p)) :
    primalOpt f A b = primalOptOfLam f A (dualOptCol f A b) := by
  unfold primalOpt; rfl

theorem dualOptCol_spec (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (hA : globalCouplingCLM A ≠ 0)
    (hfeas : IsCoupledProblemFeasible A b) :
    dualOptCol f A b ∈ colSpace A ∧
      IsMaxOn (dualObj f A b) (colSpace A : Set _) (dualOptCol f A b) := by
  classical
  obtain ⟨lamStar, hlam, _⟩ := existsUnique_dualOptCol h A b hA hfeas
  have hex : ∃ lam : EuclideanSpace ℝ (Fin p),
      lam ∈ colSpace A ∧ IsMaxOn (dualObj f A b) (colSpace A : Set _) lam := ⟨lamStar, hlam⟩
  simp only [dualOptCol_def, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

theorem dualOptCol_mem_colSpace (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (hA : globalCouplingCLM A ≠ 0)
    (hfeas : IsCoupledProblemFeasible A b) :
    dualOptCol f A b ∈ colSpace A :=
  (dualOptCol_spec h A b hA hfeas).1

theorem dualGrad_dualOptCol (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (hA : globalCouplingCLM A ≠ 0)
    (hfeas : IsCoupledProblemFeasible A b) :
    dualGrad f A b (dualOptCol f A b) = 0 := by
  obtain ⟨xFeas, hxFeas⟩ := hfeas
  obtain ⟨hmem, hmax⟩ := dualOptCol_spec h A b hA ⟨xFeas, hxFeas⟩
  have hmin : IsMinOn (Optimization.compositeDualObj (shiftedCost f xFeas)
      (globalCouplingCLM A).adjoint) (colSpace A : Set _) (-dualOptCol f A b) := fun w hw ↦ by
    have hm : dualObj f A b (-w) ≤ dualObj f A b (dualOptCol f A b) := hmax (neg_mem hw)
    have hm_neg : -dualObj f A b (dualOptCol f A b) ≤ -dualObj f A b (-w) := neg_le_neg hm
    rw [← compositeDualObj_shiftedCost_eq h A hxFeas (dualOptCol f A b),
      ← compositeDualObj_shiftedCost_eq h A hxFeas (-w), neg_neg] at hm_neg
    exact hm_neg
  have hrange : LinearMap.range (globalCouplingCLM A).toLinearMap ≤ colSpace A := by
    rw [colSpace_def]
  have hgrad0 := Optimization.compositeDualGrad_eq_zero_of_isMinOn (muMin_pos h)
    (sq_nonneg (sigmaMaxA A)) (strongConvexOn_shiftedCost h xFeas)
    (hasLipschitzGrad_shiftedCost h xFeas) (globalCouplingCLM_adjoint_eq A)
    (norm_globalCouplingCLM_sq_le A) hrange (neg_mem hmem) hmin
  rw [Optimization.compositeDualGrad_def, dualPrimalMap_shiftedCost_eq h A xFeas (dualOptCol f A b),
    map_sub, hxFeas] at hgrad0
  simpa only [dualGrad_def] using hgrad0

theorem dualOptCol_isMaxOn_univ (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (hA : globalCouplingCLM A ≠ 0)
    (hfeas : IsCoupledProblemFeasible A b) :
    IsMaxOn (dualObj f A b) Set.univ (dualOptCol f A b) := by
  obtain ⟨xFeas, hxFeas⟩ := hfeas
  have hgrad0 : Optimization.compositeDualGrad (shiftedCost f xFeas) (globalCouplingCLM A)
      (globalCouplingCLM A).adjoint (-dualOptCol f A b) = 0 := by
    rw [Optimization.compositeDualGrad_def,
      dualPrimalMap_shiftedCost_eq h A xFeas (dualOptCol f A b), map_sub, hxFeas]
    exact dualGrad_dualOptCol h A b hA ⟨xFeas, hxFeas⟩
  have hmin := Optimization.isMinOn_univ_compositeDualObj (muMin_pos h) (muMin_le_lMax h)
    (sq_nonneg (sigmaMaxA A)) (strongConvexOn_shiftedCost h xFeas)
    (hasLipschitzGrad_shiftedCost h xFeas) (globalCouplingCLM_adjoint_eq A)
    (norm_globalCouplingCLM_sq_le A) hgrad0
  intro lam _
  have hm := hmin (mem_univ (-lam))
  change Optimization.compositeDualObj (shiftedCost f xFeas) (globalCouplingCLM A).adjoint
      (-dualOptCol f A b) ≤
      Optimization.compositeDualObj (shiftedCost f xFeas) (globalCouplingCLM A).adjoint (-lam) at hm
  rw [compositeDualObj_shiftedCost_eq h A hxFeas (dualOptCol f A b),
    compositeDualObj_shiftedCost_eq h A hxFeas lam] at hm
  exact neg_le_neg_iff.mp hm

theorem primalOpt_feasible (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (hA : globalCouplingCLM A ≠ 0)
    (hfeas : IsCoupledProblemFeasible A b) :
    globalCouplingCLM A (primalOpt f A b) = b := by
  have hg := dualGrad_dualOptCol h A b hA hfeas
  rw [dualGrad_def, ← primalOpt_def] at hg
  exact sub_eq_zero.mp hg

theorem primalOpt_isMinOn (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (hA : globalCouplingCLM A ≠ 0)
    (hfeas : IsCoupledProblemFeasible A b) :
    IsMinOn (totalCost f) {x : StackedX d | globalCouplingCLM A x = b} (primalOpt f A b) := by
  intro x hx
  have hmin := primalOptOfLam_isMinOn h A b (dualOptCol f A b) (mem_univ x)
  have hx0 : globalCouplingCLM A x - b = 0 := sub_eq_zero.mpr hx
  have hxstar0 : globalCouplingCLM A (primalOpt f A b) - b = 0 :=
    sub_eq_zero.mpr (primalOpt_feasible h A b hA hfeas)
  change totalCost f (primalOptOfLam f A (dualOptCol f A b)) +
      ⟪dualOptCol f A b, globalCouplingCLM A (primalOptOfLam f A (dualOptCol f A b)) - b⟫_ℝ ≤
    totalCost f x + ⟪dualOptCol f A b, globalCouplingCLM A x - b⟫_ℝ at hmin
  simp only [← primalOpt_def, hx0, hxstar0, inner_zero_right, add_zero] at hmin
  exact hmin

theorem primalOpt_unique (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (hA : globalCouplingCLM A ≠ 0)
    (hfeas : IsCoupledProblemFeasible A b) {x : StackedX d}
    (hx_feas : globalCouplingCLM A x = b)
    (hx_min : IsMinOn (totalCost f) {y : StackedX d | globalCouplingCLM A y = b} x) :
    x = primalOpt f A b := by
  have hopt_feas := primalOpt_feasible h A b hA hfeas
  have hx_le : totalCost f x ≤ totalCost f (primalOpt f A b) := hx_min hopt_feas
  have htan := (strongConvexOn_totalCost h).add_inner_add_half_le_of_hasFDerivAt
    ((hasLipschitzGrad_totalCost h).hasFDerivAt (primalOpt f A b)) x
  rw [primalOpt_def, totalGrad_primalOptOfLam h A (dualOptCol f A b), inner_neg_left,
    ContinuousLinearMap.adjoint_inner_left, map_sub, ← primalOpt_def, hx_feas, hopt_feas,
    sub_self, inner_zero_right, neg_zero, add_zero] at htan
  have hsq : ‖x - primalOpt f A b‖ ^ 2 ≤ 0 := by nlinarith [muMin_pos h]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- **Remark (`iDDGT.tex:594-596`)**: Any global optimal dual multiplier `λ^*` projects orthogonally
onto `Col(A)` to `λ^*_c` (`(colSpace A).starProjection λ^* = λ^*_c`), and induces the same
primal optimizer `x^*(λ^*) = x^*`. -/
theorem starProjection_eq_dualOptCol (h : AgentSmoothStrongConvex (n := n) (d := d) f g μ l)
    (A : ∀ i : Fin n, Matrix (Fin p) (Fin (d i)) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (hA : globalCouplingCLM A ≠ 0)
    (hfeas : IsCoupledProblemFeasible A b) {lamStar : EuclideanSpace ℝ (Fin p)}
    (hmax : IsMaxOn (dualObj f A b) Set.univ lamStar) :
    (colSpace A).starProjection lamStar = dualOptCol f A b ∧
      (globalCouplingCLM A).adjoint lamStar = (globalCouplingCLM A).adjoint (dualOptCol f A b) ∧
      primalOptOfLam f A lamStar = primalOpt f A b := by
  have hmin_neg : IsMinOn (fun lam ↦ -dualObj f A b lam) Set.univ lamStar :=
    fun z _ ↦ neg_le_neg (hmax (mem_univ z))
  have hgrad_neg0 := (dual_property h A b).1.grad_eq_zero_of_isMin hmin_neg
  have hgrad0 : dualGrad f A b lamStar = 0 := neg_eq_zero.mp hgrad_neg0
  have hfeas_lam : globalCouplingCLM A (primalOptOfLam f A lamStar) = b := by
    rw [dualGrad_def] at hgrad0; exact sub_eq_zero.mp hgrad0
  have hmin_lam : IsMinOn (totalCost f) {y : StackedX d | globalCouplingCLM A y = b}
      (primalOptOfLam f A lamStar) := fun y hy ↦ by
    have hm := primalOptOfLam_isMinOn h A b lamStar (mem_univ y)
    have hy0 : globalCouplingCLM A y - b = 0 := sub_eq_zero.mpr hy
    have hs0 : globalCouplingCLM A (primalOptOfLam f A lamStar) - b = 0 := sub_eq_zero.mpr hfeas_lam
    simp only [Set.mem_ofPred_eq, hy0, hs0, inner_zero_right, add_zero] at hm ⊢
    exact hm
  have hx_eq : primalOptOfLam f A lamStar = primalOpt f A b :=
    primalOpt_unique h A b hA hfeas hfeas_lam hmin_lam
  have hadj_eq : (globalCouplingCLM A).adjoint lamStar =
      (globalCouplingCLM A).adjoint (dualOptCol f A b) := by
    have h1 := totalGrad_primalOptOfLam h A lamStar
    have h2 := totalGrad_primalOptOfLam h A (dualOptCol f A b)
    rw [hx_eq] at h1
    rw [← primalOpt_def] at h2
    exact neg_inj.mp (h1.symm.trans h2)
  have hdiff_ker : (globalCouplingCLM A).adjoint (lamStar - dualOptCol f A b) = 0 := by
    rw [map_sub, hadj_eq, sub_self]
  have hdiff_orth : lamStar - dualOptCol f A b ∈ (colSpace A)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨x, hx⟩ := (mem_colSpace_iff A u).mp hu
    rw [← hx, ← ContinuousLinearMap.adjoint_inner_right, hdiff_ker, inner_zero_right]
  have hproj : (colSpace A).starProjection lamStar = dualOptCol f A b := by
    have hdiff_proj : (colSpace A).starProjection (lamStar - dualOptCol f A b) = 0 := by
      have h1 := Submodule.starProjection_orthogonal_val (K := colSpace A)
        (lamStar - dualOptCol f A b)
      rw [Submodule.starProjection_eq_self_iff.mpr hdiff_orth] at h1
      exact sub_eq_self.mp h1.symm
    rw [map_sub, Submodule.starProjection_eq_self_iff.mpr
      (dualOptCol_mem_colSpace h A b hA hfeas), sub_eq_zero] at hdiff_proj
    exact hdiff_proj
  exact ⟨hproj, hadj_eq, hx_eq⟩

end OptimalPair

end Papers.arxiv_2309_06330

end
