module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Yuxiao Chen, Heng Yang,
   Marco Pavone, "Verification and Synthesis of Robust Control Barrier Functions: Multilevel
   Polynomial Optimization and Semidefinite Relaxation", arXiv:2303.10081,
   https://arxiv.org/abs/2303.10081. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Optimization.Control.ControlBarrier
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Control-Affine Uncertain Systems, Robust CBFs, and Hierarchical Verification & Synthesis

Formalization of the problem formulation for verification and synthesis of robust control
barrier functions (CBFs) under bounded additive uncertainty (`arXiv:2303.10081`,
`sections/formulation.tex`):

1. **Control-affine systems with additive uncertainty and standing assumptions**:
   `ControlAffineUncertainSystem` ($\dot{x} = f(x) + g(x) u + J(x) \epsilon$),
   `IsPolynomialDynamics` (polynomial entries for $f, g, J$),
   `ConvexPolyControlConstraint` (compact convex polynomial inequality constraints with Slater
   interior point), and `disturbanceBall`
   ($\{\epsilon \in \mathbb{R}^d \mid \|\epsilon\| \le M_\epsilon\}$).
2. **Safe sets, barrier rates, and robust CBFs**:
   `safeSet` ($\mathcal{C} = \{x \mid 0 \le b(x)\}$), `zeroLevelSet`
   ($\partial\mathcal{C} = \{x \mid b(x) = 0\}$), `barrierRate` ($\dot{b}(x)$),
   `maxMinBarrierRate` ($\sup_{u \in \mathbb{U}} \inf_{\|\epsilon\| \le M_\epsilon} \dot{b}(x)$),
   and `IsRobustCBF`.
3. **Nagumo boundary characterization and forward invariance**:
   `isRobustCBF_iff_forall_zeroLevel_ge_zero` (constructive integral class-$\mathcal{K}$ witness
   establishing equivalence between the global class-$\mathcal{K}$ inequality on $\mathcal{C}$ and
   nonnegativity on $\partial\mathcal{C}$) and `mem_safeSet_of_isRobustCBF` (trajectory forward
   invariance of $\mathcal{C}$).
4. **Verification and synthesis optimization problems**:
   `verificationValue` ($V(\theta)$), `isRobustCBF_of_verificationValue_nonneg`,
   `not_isRobustCBF_of_zeroLevel_lt_zero`, `synthesisValue` ($V^\star$), `IsSynthesisMaximizer`,
   and `exists_isRobustCBF_of_synthesisValue_nonneg`.

## Main declarations

* `ControlAffineUncertainSystem`, `ControlAffineUncertainSystem.rhs`,
  `IsPolynomialDynamics`, `ConvexPolyControlConstraint`,
  `ConvexPolyControlConstraint.controlSet`, `disturbanceBall`.
* `safeSet`, `zeroLevelSet`, `barrierRate`, `maxMinBarrierRate`, `IsRobustCBF`.
* `isRobustCBF_iff_forall_zeroLevel_ge_zero`, `mem_safeSet_of_isRobustCBF`.
* `verificationValue`, `isRobustCBF_of_verificationValue_nonneg`,
  `not_isRobustCBF_of_zeroLevel_lt_zero`, `synthesisValue`, `IsSynthesisMaximizer`,
  `exists_isRobustCBF_of_synthesisValue_nonneg`.

## Source correspondence

* `sections/formulation.tex`:
  - `\label{eq:system}`: `ControlAffineUncertainSystem`, `ControlAffineUncertainSystem.rhs`.
  - `\label{assume:dynamics}`: `IsPolynomialDynamics`.
  - `\label{assume:control}`: `ConvexPolyControlConstraint`,
    `ConvexPolyControlConstraint.controlSet`.
  - `\label{assume:epsilon}`: `disturbanceBall`.
  - `\label{def:robustcbf}`, `\label{eq:rcbforg}`: `safeSet`, `zeroLevelSet`, `barrierRate`,
    `maxMinBarrierRate`, `IsRobustCBF`, `isRobustCBF_iff_forall_zeroLevel_ge_zero`,
    `mem_safeSet_of_isRobustCBF`.
  - `\label{prob:cbfverification}`, `\label{eq:verifyvaluefun}`: `verificationValue`,
    `isRobustCBF_of_verificationValue_nonneg`, `not_isRobustCBF_of_zeroLevel_lt_zero`.
  - `\label{prob:cbfsynthesis}`, `\label{eq:cbfsynthesis}`: `synthesisValue`,
    `IsSynthesisMaximizer`, `exists_isRobustCBF_of_synthesisValue_nonneg`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2303_10081

/-! ## 1. Control-Affine Uncertain Systems and Standing Assumptions -/

section SystemAndAssumptions

/-- Control-affine dynamical system with additive uncertainty
$\dot{x} = f(x) + g(x) u + J(x) \epsilon$ on $\mathbb{R}^n$ with control input
$u \in \mathbb{R}^m$ and disturbance $\epsilon \in \mathbb{R}^d$. -/
@[ext]
structure ControlAffineUncertainSystem (n m d : ℕ) where
  /-- Drift vector field $f : \mathbb{R}^n \to \mathbb{R}^n$. -/
  drift : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Control input matrix field $g : \mathbb{R}^n \to \mathbb{R}^{n \times m}$. -/
  controlMat : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ
  /-- Disturbance input matrix field $J : \mathbb{R}^n \to \mathbb{R}^{n \times d}$. -/
  disturbMat : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ

/-- Right-hand side $f(x) + g(x) u + J(x) \epsilon$ of the control-affine uncertain system. -/
@[expose] def ControlAffineUncertainSystem.rhs {n m d : ℕ}
    (sys : ControlAffineUncertainSystem n m d) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (ε : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n) :=
  sys.drift x + WithLp.toLp 2 (Matrix.mulVec (sys.controlMat x) (WithLp.ofLp u)) +
    WithLp.toLp 2 (Matrix.mulVec (sys.disturbMat x) (WithLp.ofLp ε))

/-- Definitional unfolding of `ControlAffineUncertainSystem.rhs`. -/
theorem ControlAffineUncertainSystem.rhs_def {n m d : ℕ}
    (sys : ControlAffineUncertainSystem n m d) :
    sys.rhs = fun x u ε ↦
      sys.drift x + WithLp.toLp 2 (Matrix.mulVec (sys.controlMat x) (WithLp.ofLp u)) +
        WithLp.toLp 2 (Matrix.mulVec (sys.disturbMat x) (WithLp.ofLp ε)) :=
  rfl

/-- Pointwise evaluation of `ControlAffineUncertainSystem.rhs`. -/
@[simp, grind =]
theorem ControlAffineUncertainSystem.rhs_apply {n m d : ℕ}
    (sys : ControlAffineUncertainSystem n m d) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (ε : EuclideanSpace ℝ (Fin d)) :
    sys.rhs x u ε =
      sys.drift x + WithLp.toLp 2 (Matrix.mulVec (sys.controlMat x) (WithLp.ofLp u)) +
        WithLp.toLp 2 (Matrix.mulVec (sys.disturbMat x) (WithLp.ofLp ε)) :=
  rfl

private lemma continuous_toLp_mulVec {n k : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin k) ℝ} (hM : Continuous M) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
      WithLp.toLp 2 (Matrix.mulVec (M p.1) (WithLp.ofLp p.2))) := by
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  simp only [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin k,
      Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
        M p.1 i j * WithLp.ofLp p.2 j) := fun j ↦ by
    have hMij : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
        M p.1 i j) :=
      ((continuous_apply j).comp (continuous_apply i)).comp (hM.comp continuous_fst)
    have hvj : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
        WithLp.ofLp p.2 j) :=
      (continuous_apply j).comp ((EuclideanSpace.equiv (Fin k) ℝ).continuous.comp continuous_snd)
    exact hMij.mul hvj
  fun_prop

/-- Joint continuity of `ControlAffineUncertainSystem.rhs` when `drift`, `controlMat`, and
`disturbMat` are continuous. -/
theorem ControlAffineUncertainSystem.continuous_rhs {n m d : ℕ}
    {sys : ControlAffineUncertainSystem n m d}
    (hf : Continuous sys.drift) (hg : Continuous sys.controlMat) (hJ : Continuous sys.disturbMat) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin d) ↦ sys.rhs p.1 p.2.1 p.2.2) := by
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin d) ↦ sys.drift p.1) := hf.comp continuous_fst
  have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin d) ↦
        WithLp.toLp 2 (Matrix.mulVec (sys.controlMat p.1) (WithLp.ofLp p.2.1))) :=
    (continuous_toLp_mulVec hg).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h3 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin d) ↦
        WithLp.toLp 2 (Matrix.mulVec (sys.disturbMat p.1) (WithLp.ofLp p.2.2))) :=
    (continuous_toLp_mulVec hJ).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  exact (h1.add h2).add h3

/-- Polynomial dynamics predicate: every entry of $f(x)$, $g(x)$, and $J(x)$ is given by
evaluating a multivariate polynomial in `MvPolynomial (Fin n) ℝ` at the coordinates of $x$. -/
@[expose] def IsPolynomialDynamics {n m d : ℕ} (sys : ControlAffineUncertainSystem n m d) : Prop :=
  (∀ i : Fin n, ∃ p : MvPolynomial (Fin n) ℝ,
      ∀ x : EuclideanSpace ℝ (Fin n),
        WithLp.ofLp (sys.drift x) i = MvPolynomial.eval (WithLp.ofLp x) p) ∧
  (∀ (i : Fin n) (j : Fin m), ∃ p : MvPolynomial (Fin n) ℝ,
      ∀ x : EuclideanSpace ℝ (Fin n),
        sys.controlMat x i j = MvPolynomial.eval (WithLp.ofLp x) p) ∧
  (∀ (i : Fin n) (j : Fin d), ∃ p : MvPolynomial (Fin n) ℝ,
      ∀ x : EuclideanSpace ℝ (Fin n),
        sys.disturbMat x i j = MvPolynomial.eval (WithLp.ofLp x) p)

/-- Definitional unfolding of `IsPolynomialDynamics`. -/
theorem isPolynomialDynamics_def {n m d : ℕ} (sys : ControlAffineUncertainSystem n m d) :
    IsPolynomialDynamics sys =
      ((∀ i : Fin n, ∃ p : MvPolynomial (Fin n) ℝ,
          ∀ x : EuclideanSpace ℝ (Fin n),
            WithLp.ofLp (sys.drift x) i = MvPolynomial.eval (WithLp.ofLp x) p) ∧
       (∀ (i : Fin n) (j : Fin m), ∃ p : MvPolynomial (Fin n) ℝ,
          ∀ x : EuclideanSpace ℝ (Fin n),
            sys.controlMat x i j = MvPolynomial.eval (WithLp.ofLp x) p) ∧
       (∀ (i : Fin n) (j : Fin d), ∃ p : MvPolynomial (Fin n) ℝ,
          ∀ x : EuclideanSpace ℝ (Fin n),
            sys.disturbMat x i j = MvPolynomial.eval (WithLp.ofLp x) p)) :=
  rfl

/-- Characterization of `IsPolynomialDynamics`. -/
@[simp, grind =]
theorem isPolynomialDynamics_iff {n m d : ℕ} {sys : ControlAffineUncertainSystem n m d} :
    IsPolynomialDynamics sys ↔
      (∀ i : Fin n, ∃ p : MvPolynomial (Fin n) ℝ,
          ∀ x : EuclideanSpace ℝ (Fin n),
            WithLp.ofLp (sys.drift x) i = MvPolynomial.eval (WithLp.ofLp x) p) ∧
      (∀ (i : Fin n) (j : Fin m), ∃ p : MvPolynomial (Fin n) ℝ,
          ∀ x : EuclideanSpace ℝ (Fin n),
            sys.controlMat x i j = MvPolynomial.eval (WithLp.ofLp x) p) ∧
      (∀ (i : Fin n) (j : Fin d), ∃ p : MvPolynomial (Fin n) ℝ,
          ∀ x : EuclideanSpace ℝ (Fin n),
            sys.disturbMat x i j = MvPolynomial.eval (WithLp.ofLp x) p) :=
  Iff.rfl

private lemma continuous_eval_euclidean {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (WithLp.ofLp x) p) :=
  (MvPolynomial.continuous_eval (p := p)).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous

/-- Polynomial drift is continuous. -/
theorem IsPolynomialDynamics.continuous_drift {n m d : ℕ}
    {sys : ControlAffineUncertainSystem n m d} (h : IsPolynomialDynamics sys) :
    Continuous sys.drift := by
  have hof : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.ofLp (sys.drift x)) := by
    refine continuous_pi fun i ↦ ?_
    obtain ⟨p, hp⟩ := h.1 i
    simpa only [funext hp] using continuous_eval_euclidean p
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp hof

/-- Polynomial control input matrix is continuous. -/
theorem IsPolynomialDynamics.continuous_controlMat {n m d : ℕ}
    {sys : ControlAffineUncertainSystem n m d} (h : IsPolynomialDynamics sys) :
    Continuous sys.controlMat := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  obtain ⟨p, hp⟩ := h.2.1 i j
  simpa only [funext hp] using continuous_eval_euclidean p

/-- Polynomial disturbance input matrix is continuous. -/
theorem IsPolynomialDynamics.continuous_disturbMat {n m d : ℕ}
    {sys : ControlAffineUncertainSystem n m d} (h : IsPolynomialDynamics sys) :
    Continuous sys.disturbMat := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  obtain ⟨p, hp⟩ := h.2.2 i j
  simpa only [funext hp] using continuous_eval_euclidean p

/-- Polynomial dynamics imply joint continuity of `ControlAffineUncertainSystem.rhs`. -/
theorem IsPolynomialDynamics.continuous_rhs {n m d : ℕ}
    {sys : ControlAffineUncertainSystem n m d} (h : IsPolynomialDynamics sys) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin d) ↦ sys.rhs p.1 p.2.1 p.2.2) :=
  ControlAffineUncertainSystem.continuous_rhs
    h.continuous_drift h.continuous_controlMat h.continuous_disturbMat

/-- Convex polynomial control constraint specification:
$\mathbb{U} = \{u \in \mathbb{R}^m \mid c_{u,i}(u) \le 0, \; i = 1, \dots, l_u\}$,
where each $c_{u,i}$ is a convex polynomial, $\mathbb{U}$ is compact, and there exists a
strictly feasible Slater point $u_0$ with $c_{u,i}(u_0) < 0$ for all $i$. -/
@[ext]
structure ConvexPolyControlConstraint (m l_u : ℕ) where
  /-- Inequality constraint polynomials $\{c_{u,i}\}_{i=1}^{l_u}$. -/
  conPoly : Fin l_u → MvPolynomial (Fin m) ℝ
  /-- Compactness of the feasible control set $\mathbb{U}$. -/
  isCompact : IsCompact {u : EuclideanSpace ℝ (Fin m) |
    ∀ i : Fin l_u, MvPolynomial.eval (WithLp.ofLp u) (conPoly i) ≤ 0}
  /-- Convexity of each constraint polynomial $c_{u,i}$ on $\mathbb{R}^m$. -/
  isConvex : ∀ i : Fin l_u, ConvexOn ℝ Set.univ
    (fun u : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval (WithLp.ofLp u) (conPoly i))
  /-- Strict feasibility (Slater's condition): $\exists u_0, \forall i, c_{u,i}(u_0) < 0$. -/
  exists_slater : ∃ u₀ : EuclideanSpace ℝ (Fin m),
    ∀ i : Fin l_u, MvPolynomial.eval (WithLp.ofLp u₀) (conPoly i) < 0

/-- Admissible control set $\mathbb{U} = \{u \in \mathbb{R}^m \mid \forall i, c_{u,i}(u) \le 0\}$
induced by a convex polynomial control constraint specification. -/
@[expose] def ConvexPolyControlConstraint.controlSet {m l_u : ℕ}
    (C : ConvexPolyControlConstraint m l_u) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u | ∀ i : Fin l_u, MvPolynomial.eval (WithLp.ofLp u) (C.conPoly i) ≤ 0}

/-- Definitional unfolding of `ConvexPolyControlConstraint.controlSet`. -/
theorem ConvexPolyControlConstraint.controlSet_def {m l_u : ℕ}
    (C : ConvexPolyControlConstraint m l_u) :
    C.controlSet = {u | ∀ i : Fin l_u, MvPolynomial.eval (WithLp.ofLp u) (C.conPoly i) ≤ 0} :=
  rfl

/-- Membership characterization for `ConvexPolyControlConstraint.controlSet`. -/
@[simp, grind =]
theorem ConvexPolyControlConstraint.mem_controlSet_iff {m l_u : ℕ}
    (C : ConvexPolyControlConstraint m l_u) (u : EuclideanSpace ℝ (Fin m)) :
    u ∈ C.controlSet ↔ ∀ i : Fin l_u, MvPolynomial.eval (WithLp.ofLp u) (C.conPoly i) ≤ 0 :=
  Iff.rfl

/-- The control set induced by `ConvexPolyControlConstraint` is compact. -/
theorem ConvexPolyControlConstraint.isCompact_controlSet {m l_u : ℕ}
    (C : ConvexPolyControlConstraint m l_u) : IsCompact C.controlSet :=
  C.isCompact

/-- The control set induced by `ConvexPolyControlConstraint` is convex. -/
theorem ConvexPolyControlConstraint.convex_controlSet {m l_u : ℕ}
    (C : ConvexPolyControlConstraint m l_u) : Convex ℝ C.controlSet := by
  have heq : C.controlSet = ⋂ i : Fin l_u,
      {u : EuclideanSpace ℝ (Fin m) | MvPolynomial.eval (WithLp.ofLp u) (C.conPoly i) ≤ 0} := by
    ext u; simp
  rw [heq]
  exact convex_iInter fun i ↦ by simpa using (C.isConvex i).convex_le 0

/-- The control set induced by `ConvexPolyControlConstraint` is nonempty (via its Slater point). -/
theorem ConvexPolyControlConstraint.nonempty_controlSet {m l_u : ℕ}
    (C : ConvexPolyControlConstraint m l_u) : C.controlSet.Nonempty := by
  obtain ⟨u₀, hu₀⟩ := C.exists_slater
  exact ⟨u₀, fun i ↦ (hu₀ i).le⟩

/-- Bounded uncertainty ball $\{\epsilon \in \mathbb{R}^d \mid \|\epsilon\| \le M_\epsilon\}$. -/
@[expose] def disturbanceBall (d : ℕ) (M_ε : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ε | ‖ε‖ ≤ M_ε}

/-- Definitional unfolding of `disturbanceBall`. -/
theorem disturbanceBall_def (d : ℕ) (M_ε : ℝ) :
    disturbanceBall d M_ε = {ε | ‖ε‖ ≤ M_ε} :=
  rfl

/-- Membership characterization for `disturbanceBall`. -/
@[simp, grind =]
theorem mem_disturbanceBall_iff {d : ℕ} {M_ε : ℝ} {ε : EuclideanSpace ℝ (Fin d)} :
    ε ∈ disturbanceBall d M_ε ↔ ‖ε‖ ≤ M_ε :=
  Iff.rfl

/-- `disturbanceBall d M_ε` coincides with `Metric.closedBall 0 M_ε`. -/
theorem disturbanceBall_eq_closedBall (d : ℕ) (M_ε : ℝ) :
    disturbanceBall d M_ε = closedBall 0 M_ε := by
  ext ε; simp

/-- `disturbanceBall d M_ε` is compact in $\mathbb{R}^d$. -/
theorem isCompact_disturbanceBall (d : ℕ) (M_ε : ℝ) :
    IsCompact (disturbanceBall d M_ε) := by
  rw [disturbanceBall_eq_closedBall]
  exact isCompact_closedBall 0 M_ε

/-- `disturbanceBall d M_ε` is convex in $\mathbb{R}^d$. -/
theorem convex_disturbanceBall (d : ℕ) (M_ε : ℝ) :
    Convex ℝ (disturbanceBall d M_ε) := by
  rw [disturbanceBall_eq_closedBall]
  exact convex_closedBall 0 M_ε

/-- `disturbanceBall d M_ε` is nonempty whenever `0 ≤ M_ε`. -/
theorem nonempty_disturbanceBall {d : ℕ} {M_ε : ℝ} (hM : 0 ≤ M_ε) :
    (disturbanceBall d M_ε).Nonempty :=
  ⟨0, by simp [hM]⟩

end SystemAndAssumptions

/-! ## 2. Safe Sets, Barrier Derivatives, and Robust Control Barrier Functions -/

section RobustCBFDefs

/-- Safe superlevel set $\mathcal{C} = \{x \in \mathbb{R}^n \mid 0 \le b(x)\}$. -/
@[expose] def safeSet {n : ℕ} (b : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 ≤ b x}

/-- Definitional unfolding of `safeSet`. -/
theorem safeSet_def {n : ℕ} (b : EuclideanSpace ℝ (Fin n) → ℝ) :
    safeSet b = {x | 0 ≤ b x} :=
  rfl

/-- Membership characterization for `safeSet`. -/
@[simp, grind =]
theorem mem_safeSet_iff {n : ℕ} (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : x ∈ safeSet b ↔ 0 ≤ b x :=
  Iff.rfl

/-- `safeSet b` is closed when `b` is continuous. -/
theorem isClosed_safeSet {n : ℕ} {b : EuclideanSpace ℝ (Fin n) → ℝ} (hb : Continuous b) :
    IsClosed (safeSet b) :=
  isClosed_Ici.preimage hb

/-- Zero-level set $\partial\mathcal{C} = \{x \in \mathbb{R}^n \mid b(x) = 0\}$ representing
the barrier boundary in Definition 1. -/
@[expose] def zeroLevelSet {n : ℕ} (b : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | b x = 0}

/-- Definitional unfolding of `zeroLevelSet`. -/
theorem zeroLevelSet_def {n : ℕ} (b : EuclideanSpace ℝ (Fin n) → ℝ) :
    zeroLevelSet b = {x | b x = 0} :=
  rfl

/-- Membership characterization for `zeroLevelSet`. -/
@[simp, grind =]
theorem mem_zeroLevelSet_iff {n : ℕ} (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : x ∈ zeroLevelSet b ↔ b x = 0 :=
  Iff.rfl

/-- `zeroLevelSet b` is contained in `safeSet b`. -/
theorem zeroLevelSet_subset_safeSet {n : ℕ} (b : EuclideanSpace ℝ (Fin n) → ℝ) :
    zeroLevelSet b ⊆ safeSet b :=
  fun _ hx ↦ le_of_eq hx.symm

/-- `zeroLevelSet b` is closed when `b` is continuous. -/
theorem isClosed_zeroLevelSet {n : ℕ} {b : EuclideanSpace ℝ (Fin n) → ℝ} (hb : Continuous b) :
    IsClosed (zeroLevelSet b) :=
  isClosed_singleton.preimage hb

/-- `zeroLevelSet b` is compact whenever `safeSet b` is compact and `b` is continuous. -/
theorem isCompact_zeroLevelSet {n : ℕ} {b : EuclideanSpace ℝ (Fin n) → ℝ}
    (hC : IsCompact (safeSet b)) (hb : Continuous b) :
    IsCompact (zeroLevelSet b) :=
  hC.of_isClosed_subset (isClosed_zeroLevelSet hb) (zeroLevelSet_subset_safeSet b)

/-- Directional derivative $\dot{b}(x) = Db(x)(f(x) + g(x) u + J(x) \epsilon)$ along the
uncertain control-affine dynamics at state $x$, control $u$, and disturbance $\epsilon$. -/
@[expose] noncomputable def barrierRate {n m d : ℕ} (sys : ControlAffineUncertainSystem n m d)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (ε : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ b x (sys.rhs x u ε)

/-- Definitional unfolding of `barrierRate`. -/
theorem barrierRate_def {n m d : ℕ} (sys : ControlAffineUncertainSystem n m d)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) :
    barrierRate sys b = fun x u ε ↦ fderiv ℝ b x (sys.rhs x u ε) :=
  rfl

/-- Pointwise evaluation of `barrierRate`. -/
@[simp, grind =]
theorem barrierRate_apply {n m d : ℕ} (sys : ControlAffineUncertainSystem n m d)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (ε : EuclideanSpace ℝ (Fin d)) :
    barrierRate sys b x u ε = fderiv ℝ b x (sys.rhs x u ε) :=
  rfl

/-- Worst-case controlled barrier derivative
$\sup_{u \in \mathbb{U}} \inf_{\|\epsilon\| \le M_\epsilon} \dot{b}(x)$. -/
@[expose] noncomputable def maxMinBarrierRate {n m d : ℕ}
    (sys : ControlAffineUncertainSystem n m d) (U : Set (EuclideanSpace ℝ (Fin m)))
    (M_ε : ℝ) (b : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun u ↦ sInf ((fun ε ↦ barrierRate sys b x u ε) '' disturbanceBall d M_ε)) '' U)

/-- Definitional unfolding of `maxMinBarrierRate`. -/
theorem maxMinBarrierRate_def {n m d : ℕ} (sys : ControlAffineUncertainSystem n m d)
    (U : Set (EuclideanSpace ℝ (Fin m))) (M_ε : ℝ) (b : EuclideanSpace ℝ (Fin n) → ℝ) :
    maxMinBarrierRate sys U M_ε b =
      fun x ↦ sSup ((fun u ↦ sInf ((fun ε ↦ barrierRate sys b x u ε) ''
        disturbanceBall d M_ε)) '' U) :=
  rfl

/-- Pointwise evaluation of `maxMinBarrierRate`. -/
@[simp, grind =]
theorem maxMinBarrierRate_apply {n m d : ℕ} (sys : ControlAffineUncertainSystem n m d)
    (U : Set (EuclideanSpace ℝ (Fin m))) (M_ε : ℝ) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    maxMinBarrierRate sys U M_ε b x =
      sSup ((fun u ↦ sInf ((fun ε ↦ barrierRate sys b x u ε) '' disturbanceBall d M_ε)) '' U) :=
  rfl

private lemma abs_sInf_image_sub_le {α : Type*} {K : Set α} (hKne : K.Nonempty)
    {f₁ f₂ : α → ℝ} (hbdd₁ : BddBelow (f₁ '' K)) (hbdd₂ : BddBelow (f₂ '' K))
    {C : ℝ} (hC : ∀ z ∈ K, |f₁ z - f₂ z| ≤ C) :
    |sInf (f₁ '' K) - sInf (f₂ '' K)| ≤ C := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have hle : sInf (f₁ '' K) - C ≤ sInf (f₂ '' K) := by
      refine le_csInf (hKne.image f₂) ?_
      rintro _ ⟨z, hz, rfl⟩
      have h1 : sInf (f₁ '' K) ≤ f₁ z := csInf_le hbdd₁ ⟨z, hz, rfl⟩
      have h2 : f₁ z - f₂ z ≤ C := (abs_sub_le_iff.mp (hC z hz)).1
      linarith
    linarith
  · have hle : sInf (f₂ '' K) - C ≤ sInf (f₁ '' K) := by
      refine le_csInf (hKne.image f₁) ?_
      rintro _ ⟨z, hz, rfl⟩
      have h1 : sInf (f₂ '' K) ≤ f₂ z := csInf_le hbdd₂ ⟨z, hz, rfl⟩
      have h2 : f₂ z - f₁ z ≤ C := (abs_sub_le_iff.mp (hC z hz)).2
      linarith
    linarith

private lemma abs_sSup_image_sub_le {α : Type*} {K : Set α} (hKne : K.Nonempty)
    {f₁ f₂ : α → ℝ} (hbdd₁ : BddAbove (f₁ '' K)) (hbdd₂ : BddAbove (f₂ '' K))
    {C : ℝ} (hC : ∀ z ∈ K, |f₁ z - f₂ z| ≤ C) :
    |sSup (f₁ '' K) - sSup (f₂ '' K)| ≤ C := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have hle : sSup (f₁ '' K) ≤ sSup (f₂ '' K) + C := by
      refine csSup_le (hKne.image f₁) ?_
      rintro _ ⟨z, hz, rfl⟩
      have h1 : f₂ z ≤ sSup (f₂ '' K) := le_csSup hbdd₂ ⟨z, hz, rfl⟩
      have h2 : f₁ z - f₂ z ≤ C := (abs_sub_le_iff.mp (hC z hz)).1
      linarith
    linarith
  · have hle : sSup (f₂ '' K) ≤ sSup (f₁ '' K) + C := by
      refine csSup_le (hKne.image f₂) ?_
      rintro _ ⟨z, hz, rfl⟩
      have h1 : f₁ z ≤ sSup (f₁ '' K) := le_csSup hbdd₁ ⟨z, hz, rfl⟩
      have h2 : f₂ z - f₁ z ≤ C := (abs_sub_le_iff.mp (hC z hz)).2
      linarith
    linarith

private lemma continuous_barrierRate {n m d : ℕ} {sys : ControlAffineUncertainSystem n m d}
    {b : EuclideanSpace ℝ (Fin n) → ℝ} (hb : ContDiff ℝ 1 b)
    (hsys : Continuous sys.drift ∧ Continuous sys.controlMat ∧ Continuous sys.disturbMat) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin d) ↦ barrierRate sys b p.1 p.2.1 p.2.2) := by
  have hfderiv : Continuous (fderiv ℝ b) := hb.continuous_fderiv one_ne_zero
  have hrhs := ControlAffineUncertainSystem.continuous_rhs hsys.1 hsys.2.1 hsys.2.2
  exact (hfderiv.comp continuous_fst).clm_apply hrhs

private lemma bddBelow_barrierRate_disturbanceBall {n m d : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {b : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsys : Continuous sys.drift ∧ Continuous sys.controlMat ∧ Continuous sys.disturbMat)
    (M_ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    BddBelow ((fun ε ↦ barrierRate sys b x u ε) '' disturbanceBall d M_ε) := by
  have hrhs : Continuous (fun ε ↦ sys.rhs x u ε) :=
    (ControlAffineUncertainSystem.continuous_rhs hsys.1 hsys.2.1 hsys.2.2).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hcont : Continuous (fun ε ↦ barrierRate sys b x u ε) :=
    (fderiv ℝ b x).continuous.comp hrhs
  exact ((isCompact_disturbanceBall d M_ε).image hcont).bddBelow

private lemma continuous_infDisturb_barrierRate {n m d : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {b : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsys : Continuous sys.drift ∧ Continuous sys.controlMat ∧ Continuous sys.disturbMat)
    (M_ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun u ↦ sInf ((fun ε ↦ barrierRate sys b x u ε) '' disturbanceBall d M_ε)) := by
  by_cases hM : 0 ≤ M_ε
  · refine Metric.continuous_iff.mpr fun u₀ δ hδ ↦ ?_
    have hgu : Continuous (fun u : EuclideanSpace ℝ (Fin m) ↦
        fderiv ℝ b x (WithLp.toLp 2 (Matrix.mulVec (sys.controlMat x) (WithLp.ofLp u)))) := by
      refine (fderiv ℝ b x).continuous.comp ?_
      exact (continuous_toLp_mulVec hsys.2.1).comp (continuous_const.prodMk continuous_id)
    obtain ⟨η, hη, hball⟩ := Metric.continuous_iff.mp hgu u₀ δ hδ
    refine ⟨η, hη, fun u hu ↦ ?_⟩
    have hdiff_pt : ∀ ε ∈ disturbanceBall d M_ε,
        |barrierRate sys b x u ε - barrierRate sys b x u₀ ε| ≤
          dist (fderiv ℝ b x (WithLp.toLp 2 (Matrix.mulVec (sys.controlMat x) (WithLp.ofLp u))))
            (fderiv ℝ b x (WithLp.toLp 2 (Matrix.mulVec (sys.controlMat x) (WithLp.ofLp u₀)))) := by
      intro ε _
      simp only [barrierRate_apply, ControlAffineUncertainSystem.rhs_apply, map_add, Real.dist_eq]
      have hsub : (fderiv ℝ b x (sys.drift x) +
            fderiv ℝ b x (WithLp.toLp 2 (Matrix.mulVec (sys.controlMat x) (WithLp.ofLp u))) +
            fderiv ℝ b x (WithLp.toLp 2 (Matrix.mulVec (sys.disturbMat x) (WithLp.ofLp ε)))) -
          (fderiv ℝ b x (sys.drift x) +
            fderiv ℝ b x (WithLp.toLp 2 (Matrix.mulVec (sys.controlMat x) (WithLp.ofLp u₀))) +
            fderiv ℝ b x (WithLp.toLp 2 (Matrix.mulVec (sys.disturbMat x) (WithLp.ofLp ε)))) =
          fderiv ℝ b x (WithLp.toLp 2 (Matrix.mulVec (sys.controlMat x) (WithLp.ofLp u))) -
            fderiv ℝ b x (WithLp.toLp 2 (Matrix.mulVec (sys.controlMat x) (WithLp.ofLp u₀))) := by
        ring
      rw [hsub]
    rw [Real.dist_eq]
    exact (abs_sInf_image_sub_le (nonempty_disturbanceBall hM)
      (bddBelow_barrierRate_disturbanceBall hsys M_ε x u)
      (bddBelow_barrierRate_disturbanceBall hsys M_ε x u₀) hdiff_pt).trans_lt (hball u hu)
  · have hemp : disturbanceBall d M_ε = ∅ := by
      ext ε
      simp only [mem_disturbanceBall_iff, mem_empty_iff_false, iff_false, not_le]
      exact (not_le.mp hM).trans_le (norm_nonneg ε)
    simp [hemp, continuous_const]

/-- Continuity of `maxMinBarrierRate sys U M_ε b` when `b` is $C^1$, `sys` has continuous
coefficients, `U` is compact and nonempty, and `0 ≤ M_ε`. -/
theorem continuous_maxMinBarrierRate {n m d : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {U : Set (EuclideanSpace ℝ (Fin m))}
    {M_ε : ℝ} {b : EuclideanSpace ℝ (Fin n) → ℝ}
    (hb : ContDiff ℝ 1 b)
    (hsys : Continuous sys.drift ∧ Continuous sys.controlMat ∧ Continuous sys.disturbMat)
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty) (hM : 0 ≤ M_ε) :
    Continuous (maxMinBarrierRate sys U M_ε b) := by
  have hrate_cont := continuous_barrierRate hb hsys
  refine Metric.continuous_iff.mpr fun x₀ δ hδ ↦ ?_
  have hcomp_prod : IsCompact ((closedBall x₀ 1) ×ˢ (U ×ˢ disturbanceBall d M_ε)) :=
    (isCompact_closedBall x₀ 1).prod (hU_comp.prod (isCompact_disturbanceBall d M_ε))
  obtain ⟨r₁, hr₁, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (hcomp_prod.uniformContinuousOn_of_continuous hrate_cont.continuousOn) (δ / 2) (by positivity)
  refine ⟨min 1 r₁, lt_min zero_lt_one hr₁, fun x hx ↦ ?_⟩
  have hx_cb : x ∈ closedBall x₀ 1 :=
    mem_closedBall.mpr (lt_min_iff.mp hx).1.le
  have hx₀_cb : x₀ ∈ closedBall x₀ 1 := mem_closedBall_self zero_le_one
  have hpt : ∀ u ∈ U, ∀ ε ∈ disturbanceBall d M_ε,
      |barrierRate sys b x u ε - barrierRate sys b x₀ u ε| ≤ δ / 2 := by
    intro u hu ε hε
    have hp1 : (x, u, ε) ∈ (closedBall x₀ 1) ×ˢ (U ×ˢ disturbanceBall d M_ε) :=
      ⟨hx_cb, hu, hε⟩
    have hp2 : (x₀, u, ε) ∈ (closedBall x₀ 1) ×ˢ (U ×ˢ disturbanceBall d M_ε) :=
      ⟨hx₀_cb, hu, hε⟩
    have hdist : dist (x, u, ε) (x₀, u, ε) < r₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact (lt_min_iff.mp hx).2
    have hlt := hunif (x, u, ε) hp1 (x₀, u, ε) hp2 hdist
    rw [Real.dist_eq] at hlt
    exact hlt.le
  have hinf_pt : ∀ u ∈ U,
      |sInf ((fun ε ↦ barrierRate sys b x u ε) '' disturbanceBall d M_ε) -
       sInf ((fun ε ↦ barrierRate sys b x₀ u ε) '' disturbanceBall d M_ε)| ≤ δ / 2 := fun u hu ↦
    abs_sInf_image_sub_le (nonempty_disturbanceBall hM)
      (bddBelow_barrierRate_disturbanceBall hsys M_ε x u)
      (bddBelow_barrierRate_disturbanceBall hsys M_ε x₀ u) (hpt u hu)
  have hbdd_sup_x : BddAbove ((fun u ↦ sInf ((fun ε ↦ barrierRate sys b x u ε) ''
      disturbanceBall d M_ε)) '' U) :=
    (hU_comp.image (continuous_infDisturb_barrierRate hsys M_ε x)).bddAbove
  have hbdd_sup_x₀ : BddAbove ((fun u ↦ sInf ((fun ε ↦ barrierRate sys b x₀ u ε) ''
      disturbanceBall d M_ε)) '' U) :=
    (hU_comp.image (continuous_infDisturb_barrierRate hsys M_ε x₀)).bddAbove
  rw [Real.dist_eq, maxMinBarrierRate_apply, maxMinBarrierRate_apply]
  exact (abs_sSup_image_sub_le hU_ne hbdd_sup_x hbdd_sup_x₀ hinf_pt).trans_lt
    (by linarith)

/-- Definition 1 (Robust CBF): $b : \mathbb{R}^n \to \mathbb{R}$ is a robust control barrier
function for system (1) with control set $\mathbb{U}$ and disturbance bound $M_\epsilon$ if there
exists a class-$\mathcal{K}$ function $\alpha$ such that
$-\alpha(b(x)) \le \sup_{u \in \mathbb{U}} \inf_{\|\epsilon\| \le M_\epsilon} \dot{b}(x)$
for all $x \in \mathcal{C} = \{x \mid 0 \le b(x)\}$. -/
@[expose] def IsRobustCBF {n m d : ℕ} (sys : ControlAffineUncertainSystem n m d)
    (U : Set (EuclideanSpace ℝ (Fin m))) (M_ε : ℝ) (b : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ α : ℝ → ℝ, ODE.IsClassK α ∧ ∀ x ∈ safeSet b, -α (b x) ≤ maxMinBarrierRate sys U M_ε b x

/-- Definitional unfolding of `IsRobustCBF`. -/
theorem isRobustCBF_def {n m d : ℕ} (sys : ControlAffineUncertainSystem n m d)
    (U : Set (EuclideanSpace ℝ (Fin m))) (M_ε : ℝ) (b : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsRobustCBF sys U M_ε b =
      (∃ α : ℝ → ℝ, ODE.IsClassK α ∧ ∀ x ∈ safeSet b, -α (b x) ≤ maxMinBarrierRate sys U M_ε b x) :=
  rfl

/-- Characterization of `IsRobustCBF`. -/
@[simp, grind =]
theorem isRobustCBF_iff {n m d : ℕ} {sys : ControlAffineUncertainSystem n m d}
    {U : Set (EuclideanSpace ℝ (Fin m))} {M_ε : ℝ} {b : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsRobustCBF sys U M_ε b ↔
      ∃ α : ℝ → ℝ, ODE.IsClassK α ∧ ∀ x ∈ safeSet b, -α (b x) ≤ maxMinBarrierRate sys U M_ε b x :=
  Iff.rfl

/-- Any robust CBF satisfies $0 \le \max_{u \in \mathbb{U}} \min_{\|\epsilon\| \le M_\epsilon}
\dot{b}(x)$ at every point $x$ of the zero-level set $\partial\mathcal{C}$. -/
theorem IsRobustCBF.zeroLevel_nonneg {n m d : ℕ} {sys : ControlAffineUncertainSystem n m d}
    {U : Set (EuclideanSpace ℝ (Fin m))} {M_ε : ℝ} {b : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcbf : IsRobustCBF sys U M_ε b) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ zeroLevelSet b) :
    0 ≤ maxMinBarrierRate sys U M_ε b x := by
  obtain ⟨α, hα, hbound⟩ := hcbf
  have h1 := hbound x (zeroLevelSet_subset_safeSet b hx)
  rw [(mem_zeroLevelSet_iff b x).mp hx, hα.map_zero, neg_zero] at h1
  exact h1

end RobustCBFDefs

/-! ## 3. Nagumo Boundary Equivalence and Trajectory Forward Invariance -/

section NagumoAndInvariance

private noncomputable def negRateExcess {n m d : ℕ} (sys : ControlAffineUncertainSystem n m d)
    (U : Set (EuclideanSpace ℝ (Fin m))) (M_ε : ℝ) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max 0 (-maxMinBarrierRate sys U M_ε b x)

private noncomputable def sublevelSupExcess {n m d : ℕ} (sys : ControlAffineUncertainSystem n m d)
    (U : Set (EuclideanSpace ℝ (Fin m))) (M_ε : ℝ) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (r : ℝ) : ℝ :=
  sSup (insert 0 ((negRateExcess sys U M_ε b) '' {x ∈ safeSet b | b x ≤ r}))

private lemma bddAbove_sublevelSupExcess_set {n m d : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {U : Set (EuclideanSpace ℝ (Fin m))}
    {M_ε : ℝ} {b : EuclideanSpace ℝ (Fin n) → ℝ}
    (hC : IsCompact (safeSet b)) (hΦ : Continuous (maxMinBarrierRate sys U M_ε b)) (r : ℝ) :
    BddAbove (insert 0 ((negRateExcess sys U M_ε b) '' {x ∈ safeSet b | b x ≤ r})) := by
  have hg : Continuous (negRateExcess sys U M_ε b) := continuous_const.max hΦ.neg
  obtain ⟨M, hM⟩ := (hC.image hg).bddAbove
  refine ⟨max 0 M, ?_⟩
  rintro y (rfl | ⟨x, hx, rfl⟩)
  · exact le_max_left 0 M
  · exact (hM ⟨x, hx.1, rfl⟩).trans (le_max_right 0 M)

private lemma sublevelSupExcess_nonneg {n m d : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {U : Set (EuclideanSpace ℝ (Fin m))}
    {M_ε : ℝ} {b : EuclideanSpace ℝ (Fin n) → ℝ}
    (hC : IsCompact (safeSet b)) (hΦ : Continuous (maxMinBarrierRate sys U M_ε b)) (r : ℝ) :
    0 ≤ sublevelSupExcess sys U M_ε b r :=
  le_csSup (bddAbove_sublevelSupExcess_set hC hΦ r) (mem_insert 0 _)

private lemma sublevelSupExcess_zero {n m d : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {U : Set (EuclideanSpace ℝ (Fin m))}
    {M_ε : ℝ} {b : EuclideanSpace ℝ (Fin n) → ℝ}
    (hC : IsCompact (safeSet b)) (hΦ : Continuous (maxMinBarrierRate sys U M_ε b))
    (hzero : ∀ x ∈ zeroLevelSet b, 0 ≤ maxMinBarrierRate sys U M_ε b x) :
    sublevelSupExcess sys U M_ε b 0 = 0 := by
  refine le_antisymm ?_ (sublevelSupExcess_nonneg hC hΦ 0)
  refine csSup_le (insert_nonempty 0 _) ?_
  rintro y (rfl | ⟨x, hx, rfl⟩)
  · exact le_rfl
  · have hbx0 : x ∈ zeroLevelSet b := le_antisymm hx.2 hx.1
    simp only [negRateExcess, max_le_iff, le_refl, neg_nonpos, true_and]
    exact hzero x hbx0

private lemma sublevelSupExcess_monotone {n m d : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {U : Set (EuclideanSpace ℝ (Fin m))}
    {M_ε : ℝ} {b : EuclideanSpace ℝ (Fin n) → ℝ}
    (hC : IsCompact (safeSet b)) (hΦ : Continuous (maxMinBarrierRate sys U M_ε b)) :
    Monotone (sublevelSupExcess sys U M_ε b) := by
  intro r₁ r₂ hr
  refine csSup_le_csSup (bddAbove_sublevelSupExcess_set hC hΦ r₂) (insert_nonempty 0 _) ?_
  refine insert_subset_insert (image_mono ?_)
  exact fun _ hx ↦ ⟨hx.1, hx.2.trans hr⟩

private lemma sublevelSupExcess_tendsto_nhdsWithin_Ici_zero {n m d : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {U : Set (EuclideanSpace ℝ (Fin m))}
    {M_ε : ℝ} {b : EuclideanSpace ℝ (Fin n) → ℝ}
    (hb : ContDiff ℝ 1 b) (hC : IsCompact (safeSet b))
    (hΦ : Continuous (maxMinBarrierRate sys U M_ε b))
    (hzero : ∀ x ∈ zeroLevelSet b, 0 ≤ maxMinBarrierRate sys U M_ε b x) :
    Tendsto (sublevelSupExcess sys U M_ε b) (𝓝[Ici 0] 0) (𝓝 0) := by
  have hIoi : Tendsto (sublevelSupExcess sys U M_ε b) (𝓝[Ioi 0] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    by_contra hnot
    push Not at hnot
    have hex : ∀ k : ℕ, ∃ r : ℝ, 0 < r ∧ r < 1 / ((k : ℝ) + 1) ∧
        ε ≤ sublevelSupExcess sys U M_ε b r := fun k ↦ by
      obtain ⟨r, hr_mem, hr_dist, hr_ge⟩ := hnot (1 / ((k : ℝ) + 1)) (by positivity)
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_mem] at hr_dist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sublevelSupExcess_nonneg hC hΦ r)] at hr_ge
      exact ⟨r, hr_mem, hr_dist, hr_ge⟩
    choose r hr_pos hr_lt hr_ge using hex
    have hex_x : ∀ k : ℕ, ∃ x ∈ safeSet b, b x ≤ r k ∧
        ε / 2 ≤ negRateExcess sys U M_ε b x := fun k ↦ by
      by_contra hnone
      push Not at hnone
      have hle : sublevelSupExcess sys U M_ε b (r k) ≤ ε / 2 := by
        refine csSup_le (insert_nonempty 0 _) ?_
        rintro y (rfl | ⟨x, hx, rfl⟩)
        · linarith
        · exact (hnone x hx.1 hx.2).le
      linarith [hr_ge k]
    choose x hxC hbx hxg using hex_x
    obtain ⟨xStar, hxStarC, φ, hφ_mono, hxφ⟩ := hC.tendsto_subseq hxC
    have hbxStar : b xStar = 0 := by
      have hlim_b : Tendsto (fun k ↦ b (x (φ k))) atTop (𝓝 (b xStar)) :=
        (hb.continuous.tendsto xStar).comp hxφ
      have hlim_r : Tendsto (fun k ↦ 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
        have hnat : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)) atTop atTop :=
          tendsto_atTop_add_const_right atTop 1
            (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
        exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnat
      have hle_0 : b xStar ≤ 0 := le_of_tendsto_of_tendsto hlim_b hlim_r
        (Eventually.of_forall fun k ↦ (hbx (φ k)).trans (hr_lt (φ k)).le)
      exact le_antisymm hle_0 hxStarC
    have hg_cont : Continuous (negRateExcess sys U M_ε b) := continuous_const.max hΦ.neg
    have hlim_g : Tendsto (fun k ↦ negRateExcess sys U M_ε b (x (φ k))) atTop
        (𝓝 (negRateExcess sys U M_ε b xStar)) :=
      (hg_cont.tendsto xStar).comp hxφ
    have hg_xStar : negRateExcess sys U M_ε b xStar = 0 := by
      simp only [negRateExcess, max_eq_left_iff, neg_nonpos]
      exact hzero xStar hbxStar
    have hle_half : ε / 2 ≤ 0 := by
      rw [← hg_xStar]
      exact ge_of_tendsto' hlim_g fun k ↦ hxg (φ k)
    linarith
  have hIci_eq : (Ici (0 : ℝ)) = insert 0 (Ioi 0) := insert_Ioi.symm
  rw [hIci_eq, nhdsWithin_insert, tendsto_sup]
  refine ⟨?_, hIoi⟩
  rw [tendsto_pure_left]
  intro s hs
  rw [sublevelSupExcess_zero hC hΦ hzero]
  exact mem_of_mem_nhds hs

private noncomputable def integralClassKWitness (h : ℝ → ℝ) (r : ℝ) : ℝ :=
  r + ∫ u in (1 : ℝ)..2, h (r * u)

private lemma integralClassKWitness_zero {h : ℝ → ℝ} (hh0 : h 0 = 0) :
    integralClassKWitness h 0 = 0 := by
  simp [integralClassKWitness, hh0]

private lemma integralClassKWitness_strictMonoOn {h : ℝ → ℝ} (hh_mono : Monotone h) :
    StrictMonoOn (integralClassKWitness h) (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hle_int : ∫ u in (1 : ℝ)..2, h (r₁ * u) ≤ ∫ u in (1 : ℝ)..2, h (r₂ * u) := by
    refine intervalIntegral.integral_mono_on one_le_two
      ((hh_mono.comp (monotone_id.const_mul hr₁)).intervalIntegrable)
      ((hh_mono.comp (monotone_id.const_mul hr₂)).intervalIntegrable) fun u hu ↦ ?_
    exact hh_mono (mul_le_mul_of_nonneg_right hlt.le (zero_le_one.trans hu.1))
  dsimp only [integralClassKWitness]
  linarith

private lemma integralClassKWitness_continuousOn {h : ℝ → ℝ}
    (hh_mono : Monotone h) (hh_nonneg : ∀ r, 0 ≤ h r)
    (hh0 : h 0 = 0) (hh_tendsto : Tendsto h (𝓝[Ici 0] 0) (𝓝 0)) :
    ContinuousOn (integralClassKWitness h) (Ici 0) := by
  refine continuousOn_id.add ?_
  intro r hr
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hzero : (∫ u in (1 : ℝ)..2, h (0 * u)) = 0 := by simp [hh0]
    rw [ContinuousWithinAt, hzero]
    have hlow : ∀ᶠ s in 𝓝[Ici (0 : ℝ)] 0, (0 : ℝ) ≤ ∫ u in (1 : ℝ)..2, h (s * u) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact intervalIntegral.integral_nonneg one_le_two fun u _ ↦ hh_nonneg (s * u)
    have hup : ∀ᶠ s in 𝓝[Ici (0 : ℝ)] 0,
        (∫ u in (1 : ℝ)..2, h (s * u)) ≤ h (2 * s) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : 0 ≤ s := hs
      have hmono_u : Monotone (fun u ↦ h (s * u)) := hh_mono.comp (monotone_id.const_mul hs0)
      have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ h (2 * s)) MeasureTheory.volume 1 2 :=
        intervalIntegrable_const
      have hle := intervalIntegral.integral_mono_on one_le_two hmono_u.intervalIntegrable
        hconst_int fun u hu ↦ by
          have hmul : s * u ≤ 2 * s := by nlinarith [hu.2, hs0]
          exact hh_mono hmul
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith
    have ht2 : Tendsto (fun s : ℝ ↦ h (2 * s)) (𝓝[Ici 0] 0) (𝓝 0) := by
      have hm : Tendsto (fun s : ℝ ↦ 2 * s) (𝓝[Ici 0] 0) (𝓝[Ici 0] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hid : Tendsto (fun s : ℝ ↦ s) (𝓝 0) (𝓝 0) := tendsto_id
          simpa using (hid.const_mul (2 : ℝ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact mul_nonneg zero_le_two hs
      exact hh_tendsto.comp hm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht2 hlow hup
  · have hprim : Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, h s) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hh_mono.intervalIntegrable) 0
    have hformula : ∀ s ∈ Ioi (0 : ℝ),
        (∫ u in (1 : ℝ)..2, h (s * u)) =
          s⁻¹ * ((∫ t in (0 : ℝ)..(s * 2), h t) - (∫ t in (0 : ℝ)..(s * 1), h t)) := by
      intro s hs
      have h1 := intervalIntegral.integral_comp_mul_left (fun t ↦ h t) hs.ne'
        (a := (1 : ℝ)) (b := 2)
      rw [smul_eq_mul] at h1
      rw [h1]
      congr 1
      rw [mul_one, ← intervalIntegral.integral_add_adjacent_intervals
        hh_mono.intervalIntegrable hh_mono.intervalIntegrable,
        intervalIntegral.integral_symm 0 s]
      ring
    have hcont_pos : ContinuousOn (fun s : ℝ ↦
        s⁻¹ * ((∫ t in (0 : ℝ)..(s * 2), h t) - (∫ t in (0 : ℝ)..(s * 1), h t))) (Ioi 0) := by
      refine (continuousOn_inv₀.mono fun s hs ↦ ne_of_gt hs).mul ?_
      exact ((hprim.comp (continuous_id.mul continuous_const)).sub
        (hprim.comp (continuous_id.mul continuous_const))).continuousOn
    exact (((hcont_pos.congr hformula) r hr_pos).continuousAt
      (Ioi_mem_nhds hr_pos)).continuousWithinAt

private lemma le_integralClassKWitness {h : ℝ → ℝ} (hh_mono : Monotone h)
    {r : ℝ} (hr : 0 ≤ r) : h r ≤ integralClassKWitness h r := by
  have hmono_u : Monotone (fun u ↦ h (r * u)) := hh_mono.comp (monotone_id.const_mul hr)
  have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ h r) MeasureTheory.volume 1 2 :=
    intervalIntegrable_const
  have hle := intervalIntegral.integral_mono_on one_le_two hconst_int
    hmono_u.intervalIntegrable fun u hu ↦ by
      have hmul : r ≤ r * u := by nlinarith [hu.1]
      exact hh_mono hmul
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  dsimp only [integralClassKWitness]
  linarith

/-- Nagumo boundary characterization of robust CBFs: under $C^1$ regularity of $b$,
compactness of the safe set $\mathcal{C} = \{x \mid 0 \le b(x)\}$, continuity of $(f, g, J)$,
compact nonempty control set $\mathbb{U}$, and $0 \le M_\epsilon$, $b$ is a robust CBF if and
only if $\sup_{u \in \mathbb{U}} \inf_{\|\epsilon\| \le M_\epsilon} \dot{b}(x) \ge 0$ for all
$x \in \partial\mathcal{C} = \{x \mid b(x) = 0\}$. -/
theorem isRobustCBF_iff_forall_zeroLevel_ge_zero {n m d : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {U : Set (EuclideanSpace ℝ (Fin m))}
    {M_ε : ℝ} {b : EuclideanSpace ℝ (Fin n) → ℝ}
    (hb : ContDiff ℝ 1 b) (hC : IsCompact (safeSet b))
    (hsys : Continuous sys.drift ∧ Continuous sys.controlMat ∧ Continuous sys.disturbMat)
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty) (hM : 0 ≤ M_ε) :
    IsRobustCBF sys U M_ε b ↔ ∀ x ∈ zeroLevelSet b, 0 ≤ maxMinBarrierRate sys U M_ε b x := by
  refine ⟨fun hcbf _ hx ↦ hcbf.zeroLevel_nonneg hx, fun hzero ↦ ?_⟩
  have hΦ := continuous_maxMinBarrierRate hb hsys hU_comp hU_ne hM
  let h := sublevelSupExcess sys U M_ε b
  have hh_mono : Monotone h := sublevelSupExcess_monotone hC hΦ
  have hh_nonneg : ∀ r, 0 ≤ h r := sublevelSupExcess_nonneg hC hΦ
  have hh0 : h 0 = 0 := sublevelSupExcess_zero hC hΦ hzero
  have hh_tendsto : Tendsto h (𝓝[Ici 0] 0) (𝓝 0) :=
    sublevelSupExcess_tendsto_nhdsWithin_Ici_zero hb hC hΦ hzero
  refine ⟨integralClassKWitness h, ?_, ?_⟩
  · exact ⟨integralClassKWitness_continuousOn hh_mono hh_nonneg hh0 hh_tendsto,
      integralClassKWitness_zero hh0, integralClassKWitness_strictMonoOn hh_mono⟩
  · intro x hx
    have hmem : negRateExcess sys U M_ε b x ∈
        insert 0 ((negRateExcess sys U M_ε b) '' {y ∈ safeSet b | b y ≤ b x}) :=
      mem_insert_of_mem 0 ⟨x, ⟨hx, le_rfl⟩, rfl⟩
    have hle1 : -maxMinBarrierRate sys U M_ε b x ≤ h (b x) :=
      (le_max_right 0 _).trans (le_csSup (bddAbove_sublevelSupExcess_set hC hΦ (b x)) hmem)
    have hle2 : h (b x) ≤ integralClassKWitness h (b x) :=
      le_integralClassKWitness hh_mono hx
    linarith

/-- Nagumo boundary characterization specialized to polynomial dynamics (`IsPolynomialDynamics`). -/
theorem isRobustCBF_iff_forall_zeroLevel_ge_zero_of_poly {n m d : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {U : Set (EuclideanSpace ℝ (Fin m))}
    {M_ε : ℝ} {b : EuclideanSpace ℝ (Fin n) → ℝ}
    (hb : ContDiff ℝ 1 b) (hC : IsCompact (safeSet b))
    (hpoly : IsPolynomialDynamics sys)
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty) (hM : 0 ≤ M_ε) :
    IsRobustCBF sys U M_ε b ↔ ∀ x ∈ zeroLevelSet b, 0 ≤ maxMinBarrierRate sys U M_ε b x :=
  isRobustCBF_iff_forall_zeroLevel_ge_zero hb hC
    ⟨hpoly.continuous_drift, hpoly.continuous_controlMat, hpoly.continuous_disturbMat⟩
    hU_comp hU_ne hM

private noncomputable def extendClassK (α : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 ≤ r then α r else r

private lemma isExtendedClassK_extendClassK {α : ℝ → ℝ} (hα : ODE.IsClassK α) :
    Dynamics.IsExtendedClassK (extendClassK α) := by
  refine ⟨by simp [extendClassK, hα.map_zero], fun r₁ r₂ hlt ↦ ?_⟩
  by_cases hr₁ : 0 ≤ r₁
  · have hr₂ : 0 ≤ r₂ := hr₁.trans hlt.le
    simp only [extendClassK, hr₁, hr₂, ↓reduceIte]
    exact hα.strictMonoOn hr₁ hr₂ hlt
  · by_cases hr₂ : 0 ≤ r₂
    · simp only [extendClassK, hr₁, hr₂, ↓reduceIte]
      have h0 : 0 ≤ α r₂ := hα.nonneg hr₂
      linarith [not_le.mp hr₁]
    · simp only [extendClassK, hr₁, hr₂, ↓reduceIte]
      exact hlt

/-- Trajectory forward invariance of `safeSet b` under an extended class-$\mathcal{K}$ barrier
rate bound along a trajectory segment $[a, T]$, proved via
`Dynamics.nonneg_of_hasDerivAt_ge_neg_classK`. -/
theorem mem_safeSet_of_extendedClassK_barrierRate_ge {n m d : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {b : EuclideanSpace ℝ (Fin n) → ℝ}
    (hb : ContDiff ℝ 1 b) {a T : ℝ} (haT : a ≤ T)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {ε : ℝ → EuclideanSpace ℝ (Fin d)}
    (hxCont : ContinuousOn x (Icc a T))
    (hxa : x a ∈ safeSet b)
    (hxDeriv : ∀ t ∈ Ioo a T, HasDerivAt x (sys.rhs (x t) (u t) (ε t)) t)
    {α : ℝ → ℝ} (hα : Dynamics.IsExtendedClassK α)
    (hcbf : ∀ t ∈ Ioo a T, -α (b (x t)) ≤ barrierRate sys b (x t) (u t) (ε t)) :
    ∀ t ∈ Icc a T, x t ∈ safeSet b := by
  have hcompCont : ContinuousOn (fun t ↦ b (x t)) (Icc a T) :=
    hb.continuous.comp_continuousOn hxCont
  have hcompDeriv : ∀ t ∈ Ioo a T,
      HasDerivAt (fun s ↦ b (x s)) (barrierRate sys b (x t) (u t) (ε t)) t := by
    intro t ht
    have hdiff : DifferentiableAt ℝ b (x t) := (hb.differentiable one_ne_zero) (x t)
    simpa only [Function.comp_def, barrierRate_apply] using
      hdiff.hasFDerivAt.comp_hasDerivAt t (hxDeriv t ht)
  exact Dynamics.nonneg_of_hasDerivAt_ge_neg_classK haT hα hcompCont hxa hcompDeriv hcbf

/-- Trajectory forward invariance of `safeSet b` for a robust CBF with class-$\mathcal{K}$
function $\alpha$ (extended linearly below zero), whenever the controller $u(t) \in \mathbb{U}$
attains the worst-case disturbance infimum
$\sup_{u \in \mathbb{U}} \inf_{\|\epsilon\| \le M_\epsilon} \dot{b}(x(t))$ and
$\|\epsilon(t)\| \le M_\epsilon$ for all $t \in (a, T)$. -/
theorem mem_safeSet_of_isRobustCBF {n m d : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {U : Set (EuclideanSpace ℝ (Fin m))}
    {M_ε : ℝ} {b : EuclideanSpace ℝ (Fin n) → ℝ}
    (hb : ContDiff ℝ 1 b)
    (hsys : Continuous sys.drift ∧ Continuous sys.controlMat ∧ Continuous sys.disturbMat)
    {a T : ℝ} (haT : a ≤ T)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {ε : ℝ → EuclideanSpace ℝ (Fin d)}
    (hxCont : ContinuousOn x (Icc a T))
    (hxa : x a ∈ safeSet b)
    (hxDeriv : ∀ t ∈ Ioo a T, HasDerivAt x (sys.rhs (x t) (u t) (ε t)) t)
    {α : ℝ → ℝ} (hα : ODE.IsClassK α)
    (hcbf_traj : ∀ t ∈ Ioo a T,
      -(if 0 ≤ b (x t) then α (b (x t)) else b (x t)) ≤ maxMinBarrierRate sys U M_ε b (x t))
    (hu_opt : ∀ t ∈ Ioo a T, u t ∈ U ∧
      sInf ((fun e ↦ barrierRate sys b (x t) (u t) e) '' disturbanceBall d M_ε) =
        maxMinBarrierRate sys U M_ε b (x t))
    (hε : ∀ t ∈ Ioo a T, ε t ∈ disturbanceBall d M_ε) :
    ∀ t ∈ Icc a T, x t ∈ safeSet b := by
  refine mem_safeSet_of_extendedClassK_barrierRate_ge hb haT hxCont hxa hxDeriv
    (isExtendedClassK_extendClassK hα) fun t ht ↦ ?_
  have h1 : -(extendClassK α (b (x t))) ≤ maxMinBarrierRate sys U M_ε b (x t) :=
    hcbf_traj t ht
  have h2 : maxMinBarrierRate sys U M_ε b (x t) ≤ barrierRate sys b (x t) (u t) (ε t) := by
    rw [← (hu_opt t ht).2]
    exact csInf_le (bddBelow_barrierRate_disturbanceBall hsys M_ε (x t) (u t))
      ⟨ε t, hε t ht, rfl⟩
  exact h1.trans h2

end NagumoAndInvariance

/-! ## 4. Verification and Synthesis Optimization Problems -/

section VerificationAndSynthesis

/-- Problem 1 (Verification value function):
$V(\theta) := \inf_{x \in \partial\mathcal{C}(\theta)} \sup_{u \in \mathbb{U}}
\inf_{\|\epsilon\| \le M_\epsilon} \dot{b}(x, \theta)$. -/
@[expose] noncomputable def verificationValue {n m d k : ℕ}
    (sys : ControlAffineUncertainSystem n m d) (U : Set (EuclideanSpace ℝ (Fin m)))
    (M_ε : ℝ) (bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin k)) : ℝ :=
  sInf ((maxMinBarrierRate sys U M_ε (bParam θ)) '' zeroLevelSet (bParam θ))

/-- Definitional unfolding of `verificationValue`. -/
theorem verificationValue_def {n m d k : ℕ} (sys : ControlAffineUncertainSystem n m d)
    (U : Set (EuclideanSpace ℝ (Fin m))) (M_ε : ℝ)
    (bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ) :
    verificationValue sys U M_ε bParam =
      fun θ ↦ sInf ((maxMinBarrierRate sys U M_ε (bParam θ)) '' zeroLevelSet (bParam θ)) :=
  rfl

/-- Pointwise evaluation of `verificationValue`. -/
@[simp, grind =]
theorem verificationValue_apply {n m d k : ℕ} (sys : ControlAffineUncertainSystem n m d)
    (U : Set (EuclideanSpace ℝ (Fin m))) (M_ε : ℝ)
    (bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin k)) :
    verificationValue sys U M_ε bParam θ =
      sInf ((maxMinBarrierRate sys U M_ε (bParam θ)) '' zeroLevelSet (bParam θ)) :=
  rfl

/-- Problem 1 soundness: if $V(\theta) \ge 0$ under the standing regularity assumptions at
parameter $\theta$, then $b(\cdot, \theta)$ is a robust CBF. -/
theorem isRobustCBF_of_verificationValue_nonneg {n m d k : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {U : Set (EuclideanSpace ℝ (Fin m))}
    {M_ε : ℝ} {bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin k)}
    (hb : ContDiff ℝ 1 (bParam θ)) (hC : IsCompact (safeSet (bParam θ)))
    (hsys : Continuous sys.drift ∧ Continuous sys.controlMat ∧ Continuous sys.disturbMat)
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty) (hM : 0 ≤ M_ε)
    (hV : 0 ≤ verificationValue sys U M_ε bParam θ) :
    IsRobustCBF sys U M_ε (bParam θ) := by
  refine (isRobustCBF_iff_forall_zeroLevel_ge_zero hb hC hsys hU_comp hU_ne hM).mpr
    fun x hx ↦ ?_
  have hΦ := continuous_maxMinBarrierRate hb hsys hU_comp hU_ne hM
  have hzero_comp : IsCompact (zeroLevelSet (bParam θ)) :=
    isCompact_zeroLevelSet hC hb.continuous
  have hbdd : BddBelow ((maxMinBarrierRate sys U M_ε (bParam θ)) '' zeroLevelSet (bParam θ)) :=
    (hzero_comp.image hΦ).bddBelow
  exact hV.trans (csInf_le hbdd ⟨x, hx, rfl⟩)

/-- Any boundary point $x \in \partial\mathcal{C}$ with
$\sup_{u \in \mathbb{U}} \inf_{\|\epsilon\| \le M_\epsilon} \dot{b}(x) < 0$ refutes
`IsRobustCBF`. -/
theorem not_isRobustCBF_of_zeroLevel_lt_zero {n m d : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {U : Set (EuclideanSpace ℝ (Fin m))}
    {M_ε : ℝ} {b : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ zeroLevelSet b)
    (hlt : maxMinBarrierRate sys U M_ε b x < 0) :
    ¬ IsRobustCBF sys U M_ε b :=
  fun hcbf ↦ not_le_of_gt hlt (hcbf.zeroLevel_nonneg hx)

/-- If $\partial\mathcal{C}(\theta)$ is nonempty and $V(\theta) < 0$, then $b(\cdot, \theta)$
is not a robust CBF. -/
theorem not_isRobustCBF_of_verificationValue_lt_zero {n m d k : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {U : Set (EuclideanSpace ℝ (Fin m))}
    {M_ε : ℝ} {bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin k)}
    (hne : (zeroLevelSet (bParam θ)).Nonempty)
    (hV : verificationValue sys U M_ε bParam θ < 0) :
    ¬ IsRobustCBF sys U M_ε (bParam θ) := by
  intro hcbf
  have hle : 0 ≤ verificationValue sys U M_ε bParam θ := by
    rw [verificationValue_apply]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hcbf.zeroLevel_nonneg hx
  linarith

/-- When $\partial\mathcal{C}(\theta)$ is nonempty and $V(\theta) < 0$ under the standing
regularity assumptions, there exists a global minimizer $x^\star \in \partial\mathcal{C}(\theta)$
witnessing $V(\theta) < 0$. -/
theorem exists_zeroLevel_minimizer_of_verificationValue_lt_zero {n m d k : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {U : Set (EuclideanSpace ℝ (Fin m))}
    {M_ε : ℝ} {bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin k)}
    (hb : ContDiff ℝ 1 (bParam θ)) (hC : IsCompact (safeSet (bParam θ)))
    (hne : (zeroLevelSet (bParam θ)).Nonempty)
    (hsys : Continuous sys.drift ∧ Continuous sys.controlMat ∧ Continuous sys.disturbMat)
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty) (hM : 0 ≤ M_ε)
    (hV : verificationValue sys U M_ε bParam θ < 0) :
    ∃ xStar ∈ zeroLevelSet (bParam θ),
      maxMinBarrierRate sys U M_ε (bParam θ) xStar = verificationValue sys U M_ε bParam θ ∧
      maxMinBarrierRate sys U M_ε (bParam θ) xStar < 0 := by
  have hΦ := continuous_maxMinBarrierRate hb hsys hU_comp hU_ne hM
  have hzero_comp : IsCompact (zeroLevelSet (bParam θ)) :=
    isCompact_zeroLevelSet hC hb.continuous
  obtain ⟨xStar, hxStar, hmin⟩ := hzero_comp.exists_isMinOn hne hΦ.continuousOn
  have hbdd : BddBelow ((maxMinBarrierRate sys U M_ε (bParam θ)) '' zeroLevelSet (bParam θ)) :=
    (hzero_comp.image hΦ).bddBelow
  have heq : maxMinBarrierRate sys U M_ε (bParam θ) xStar =
      verificationValue sys U M_ε bParam θ := by
    rw [verificationValue_apply]
    refine le_antisymm ?_ (csInf_le hbdd ⟨xStar, hxStar, rfl⟩)
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmin hx
  exact ⟨xStar, hxStar, heq, heq.symm ▸ hV⟩

/-- Problem 2 (Synthesis optimal value):
$V^\star := \sup_{\theta \in \Theta} V(\theta)$. -/
@[expose] noncomputable def synthesisValue {n m d k : ℕ}
    (sys : ControlAffineUncertainSystem n m d) (U : Set (EuclideanSpace ℝ (Fin m)))
    (M_ε : ℝ) (bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin k))) : ℝ :=
  sSup ((verificationValue sys U M_ε bParam) '' Θ)

/-- Definitional unfolding of `synthesisValue`. -/
theorem synthesisValue_def {n m d k : ℕ} (sys : ControlAffineUncertainSystem n m d)
    (U : Set (EuclideanSpace ℝ (Fin m))) (M_ε : ℝ)
    (bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin k))) :
    synthesisValue sys U M_ε bParam Θ =
      sSup ((verificationValue sys U M_ε bParam) '' Θ) :=
  rfl

/-- Pointwise evaluation of `synthesisValue`. -/
@[simp, grind =]
theorem synthesisValue_apply {n m d k : ℕ} (sys : ControlAffineUncertainSystem n m d)
    (U : Set (EuclideanSpace ℝ (Fin m))) (M_ε : ℝ)
    (bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin k))) :
    synthesisValue sys U M_ε bParam Θ =
      sSup ((verificationValue sys U M_ε bParam) '' Θ) :=
  rfl

/-- Global maximizer predicate $\theta^\star \in \arg\max_{\theta \in \Theta} V(\theta)$ for
Problem 2. -/
@[expose] def IsSynthesisMaximizer {n m d k : ℕ} (sys : ControlAffineUncertainSystem n m d)
    (U : Set (EuclideanSpace ℝ (Fin m))) (M_ε : ℝ)
    (bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin k))) (θStar : EuclideanSpace ℝ (Fin k)) : Prop :=
  θStar ∈ Θ ∧
    ∀ θ ∈ Θ, verificationValue sys U M_ε bParam θ ≤ verificationValue sys U M_ε bParam θStar

/-- Definitional unfolding of `IsSynthesisMaximizer`. -/
theorem isSynthesisMaximizer_def {n m d k : ℕ} (sys : ControlAffineUncertainSystem n m d)
    (U : Set (EuclideanSpace ℝ (Fin m))) (M_ε : ℝ)
    (bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin k))) (θStar : EuclideanSpace ℝ (Fin k)) :
    IsSynthesisMaximizer sys U M_ε bParam Θ θStar =
      (θStar ∈ Θ ∧
        ∀ θ ∈ Θ, verificationValue sys U M_ε bParam θ ≤ verificationValue sys U M_ε bParam θStar) :=
  rfl

/-- Characterization of `IsSynthesisMaximizer`. -/
@[simp, grind =]
theorem isSynthesisMaximizer_iff {n m d k : ℕ} {sys : ControlAffineUncertainSystem n m d}
    {U : Set (EuclideanSpace ℝ (Fin m))} {M_ε : ℝ}
    {bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin k))} {θStar : EuclideanSpace ℝ (Fin k)} :
    IsSynthesisMaximizer sys U M_ε bParam Θ θStar ↔
      θStar ∈ Θ ∧
        ∀ θ ∈ Θ, verificationValue sys U M_ε bParam θ ≤ verificationValue sys U M_ε bParam θStar :=
  Iff.rfl

/-- At any synthesis maximizer $\theta^\star \in \arg\max_{\theta \in \Theta} V(\theta)$,
$V(\theta^\star) = V^\star$. -/
theorem IsSynthesisMaximizer.verificationValue_eq_synthesisValue {n m d k : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {U : Set (EuclideanSpace ℝ (Fin m))}
    {M_ε : ℝ} {bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin k))} {θStar : EuclideanSpace ℝ (Fin k)}
    (hmax : IsSynthesisMaximizer sys U M_ε bParam Θ θStar) :
    verificationValue sys U M_ε bParam θStar = synthesisValue sys U M_ε bParam Θ := by
  have hbdd : BddAbove ((verificationValue sys U M_ε bParam) '' Θ) := by
    refine ⟨verificationValue sys U M_ε bParam θStar, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    exact hmax.2 θ hθ
  have hΘne : Θ.Nonempty := ⟨θStar, hmax.1⟩
  refine le_antisymm (le_csSup hbdd ⟨θStar, hmax.1, rfl⟩) ?_
  refine csSup_le (hΘne.image _) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  exact hmax.2 θ hθ

/-- If $\theta^\star$ is a synthesis maximizer and $V^\star \ge 0$, then $b(\cdot, \theta^\star)$
is a robust CBF. -/
theorem isRobustCBF_of_isSynthesisMaximizer {n m d k : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {U : Set (EuclideanSpace ℝ (Fin m))}
    {M_ε : ℝ} {bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin k))} {θStar : EuclideanSpace ℝ (Fin k)}
    (hmax : IsSynthesisMaximizer sys U M_ε bParam Θ θStar)
    (hb : ContDiff ℝ 1 (bParam θStar)) (hC : IsCompact (safeSet (bParam θStar)))
    (hsys : Continuous sys.drift ∧ Continuous sys.controlMat ∧ Continuous sys.disturbMat)
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty) (hM : 0 ≤ M_ε)
    (hVstar : 0 ≤ synthesisValue sys U M_ε bParam Θ) :
    IsRobustCBF sys U M_ε (bParam θStar) := by
  have hVθ : 0 ≤ verificationValue sys U M_ε bParam θStar := by
    rwa [hmax.verificationValue_eq_synthesisValue]
  exact isRobustCBF_of_verificationValue_nonneg hb hC hsys hU_comp hU_ne hM hVθ

/-- Problem 2 existence soundness: if $V^\star \ge 0$ and the synthesis maximum is attained on
$\Theta$, then there exists $\theta^\star \in \Theta$ such that $b(\cdot, \theta^\star)$ is a
robust CBF. -/
theorem exists_isRobustCBF_of_synthesisValue_nonneg {n m d k : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {U : Set (EuclideanSpace ℝ (Fin m))}
    {M_ε : ℝ} {bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin k))}
    (hb : ∀ θ ∈ Θ, ContDiff ℝ 1 (bParam θ))
    (hC : ∀ θ ∈ Θ, IsCompact (safeSet (bParam θ)))
    (hsys : Continuous sys.drift ∧ Continuous sys.controlMat ∧ Continuous sys.disturbMat)
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty) (hM : 0 ≤ M_ε)
    (hex : ∃ θStar, IsSynthesisMaximizer sys U M_ε bParam Θ θStar)
    (hVstar : 0 ≤ synthesisValue sys U M_ε bParam Θ) :
    ∃ θStar ∈ Θ, IsRobustCBF sys U M_ε (bParam θStar) := by
  obtain ⟨θStar, hmax⟩ := hex
  exact ⟨θStar, hmax.1, isRobustCBF_of_isSynthesisMaximizer hmax
    (hb θStar hmax.1) (hC θStar hmax.1) hsys hU_comp hU_ne hM hVstar⟩

/-- Problem 2 infeasibility: if $V^\star < 0$ (with $V$ bounded above on $\Theta$) and
$\partial\mathcal{C}(\theta)$ is nonempty for every $\theta \in \Theta$, then no parameter
$\theta \in \Theta$ yields a robust CBF. -/
theorem not_exists_isRobustCBF_of_synthesisValue_lt_zero {n m d k : ℕ}
    {sys : ControlAffineUncertainSystem n m d} {U : Set (EuclideanSpace ℝ (Fin m))}
    {M_ε : ℝ} {bParam : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin k))}
    (hbdd : BddAbove ((verificationValue sys U M_ε bParam) '' Θ))
    (hne : ∀ θ ∈ Θ, (zeroLevelSet (bParam θ)).Nonempty)
    (hVstar : synthesisValue sys U M_ε bParam Θ < 0) :
    ¬ ∃ θ ∈ Θ, IsRobustCBF sys U M_ε (bParam θ) := by
  rintro ⟨θ, hθ, hcbf⟩
  have hle : verificationValue sys U M_ε bParam θ ≤ synthesisValue sys U M_ε bParam Θ :=
    le_csSup hbdd ⟨θ, hθ, rfl⟩
  exact not_isRobustCBF_of_verificationValue_lt_zero (hne θ hθ) (hle.trans_lt hVstar) hcbf

end VerificationAndSynthesis

end Papers.arxiv_2303_10081
