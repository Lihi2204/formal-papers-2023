module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Khanduri, Chengyin Li, Rafi Ibn
   Sultan, Yao Qiang, Joerg Kliewer, Dongxiao Zhu, "FedDRO: Federated Compositional Optimization
   for Distributionally Robust Learning", arXiv:2311.12652 (v1),
   https://arxiv.org/abs/2311.12652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2311_12652.Smoothness
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Vanilla FedAvg for Non-Convex Compositional Optimization and Counterexample Instance

This module formalizes Vanilla FedAvg for federated non-convex compositional optimization
(Section 4.1, Algorithm 1, Equation 6), proves that Case II of Vanilla FedAvg converges to
stationarity under suitably chosen strictly positive time-varying step sizes $0 < \eta^t < C_\eta$
on every smooth Lipschitz bounded-below instance (clarifying the step-size quantification of
Theorem 4.1 and Theorem D.1), and constructs the two-client counterexample of Appendix D
(Equation 10) together with Assumptions 1–3 of arXiv:2311.12652v1 under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_12652.detLocalGrad`, `norm_detLocalGrad_le`: deterministic local
  compositional gradient $\nabla \Phi_k(x_k) = (\mathrm{D}g_k(x_k))^\dagger \nabla f(y_k)$ and its
  $B_f B_g$ norm bound.
* `Papers.arxiv_2311_12652.VanillaFedAvgIterates`, `vanillaFedAvgInit`, `vanillaFedAvgInitCaseI`,
  `vanillaFedAvgStepCaseI`, `vanillaFedAvgStepCaseIPreSync`, `vanillaFedAvgStepCaseII`,
  `vanillaFedAvgIterCaseI`, `vanillaFedAvgIterCaseIPreSync`, `vanillaFedAvgIterCaseII`: per-client
  iterates, initializations, step operators, equation lemmas, and multi-step trajectories.
* `Papers.arxiv_2311_12652.caseII_converges_for_timeVarying_eta`: universal convergence of Case II
  of Vanilla FedAvg to stationarity under suitably chosen time-varying step sizes
  $0 < \eta^t < C_\eta$ on any smooth Lipschitz bounded-below problem instance.
* `Papers.arxiv_2311_12652.counterexampleH`, `counterexampleF`, `counterexampleG`,
  `lipAssump_counterexample`, `stochLipAssump_counterexample`, `boundedVarAssump_counterexample`,
  `boundedHeteroAssump_counterexample`: two-client counterexample ($g_1(x) = 4x - 4$,
  $g_2(x) = -2x + 4$, $f(y) = \sqrt{y^2 + 4}$, $\Phi(x) = \sqrt{x^2 + 4}$) satisfying Assumptions
  1–3, with unique stationary point $x^* = 0$ and $\|\nabla \Phi(x)\|^2 \ge 1/17$ on
  $[1/2, \infty)$.

## Source correspondence

* Section 4.1, Algorithm 1 & Eq. (6):
  `detLocalGrad`, `VanillaFedAvgIterates`, `vanillaFedAvgInit`, `vanillaFedAvgInitCaseI`,
  `vanillaFedAvgStepCaseI`, `vanillaFedAvgStepCaseIPreSync`, `vanillaFedAvgStepCaseII`,
  `vanillaFedAvgIterCaseI`, `vanillaFedAvgIterCaseIPreSync`, `vanillaFedAvgIterCaseII`
* Section 4.1, Theorem 4.1 & Appendix D, Theorem D.1 step-size quantifier analysis:
  `caseII_converges_for_timeVarying_eta`
* Appendix D, Eq. (10) & Claim (line 750):
  `counterexampleH`, `counterexampleF`, `counterexampleG`, `globalInnerObj_counterexampleG`,
  `fedCompositeObj_counterexample`, `lipAssump_counterexample`, `stochLipAssump_counterexample`,
  `boundedVarAssump_counterexample`, `boundedHeteroAssump_counterexample`,
  `gradient_fedCompositeObj_counterexample_eq_zero`, `fedCompositeObj_counterexample_min`,
  `norm_gradient_fedCompositeObj_counterexample_sq_ge`

## Formalization Notes

* Theorem 4.1 and Theorem D.1 state
  non-convergence "for any $0 < \eta^t < C_\eta$" under both Cases I and II, whereas Appendix D's
  proof restricts to a constant step size $0 < \eta < C_\eta$. For Case II, allowing arbitrary
  time-varying step sizes $0 < \eta^t < C_\eta$ permits taking $\eta^{sI} = \eta_0$ on the first
  (exact-gradient) step of each round and summably small $\eta^t$ on the remaining $I - 1$ steps,
  driving $\min_{s < S} \|\nabla \Phi(\bar{x}^{sI})\|^2 \to 0$ on every bounded-below instance
  (`caseII_converges_for_timeVarying_eta`).
-/

public section

open MeasureTheory
open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2311_12652

/-! ## Section 1: Deterministic Compositional Local Gradient and Vanilla FedAvg Algorithm -/

/-- Deterministic local compositional gradient estimator
$\nabla \Phi_k(x_k) = (\mathrm{D}g_k(x_k))^\dagger \nabla f(y_k)$ at client $k$ when $h(x) = 0$. -/
noncomputable def detLocalGrad {d d_g : ℕ} (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g_k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (x_k : EuclideanSpace ℝ (Fin d)) (y_k : EuclideanSpace ℝ (Fin d_g)) :
    EuclideanSpace ℝ (Fin d) := adjointJacobian g_k x_k (gradient f y_k)

theorem detLocalGrad_def {d d_g : ℕ} (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g_k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (x_k : EuclideanSpace ℝ (Fin d)) (y_k : EuclideanSpace ℝ (Fin d_g)) :
    detLocalGrad f g_k x_k y_k = adjointJacobian g_k x_k (gradient f y_k) := by rfl

/-- When $y_k = g_k(x_k)$ and $g_k, f$ are differentiable, `detLocalGrad` coincides with the exact
gradient of the local composition $f \circ g_k$ at $x_k$. -/
theorem detLocalGrad_eq_gradient_comp {d d_g : ℕ} (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g_k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)) (x_k : EuclideanSpace ℝ (Fin d))
    (hg : DifferentiableAt ℝ g_k x_k) (hf : DifferentiableAt ℝ f (g_k x_k)) :
    detLocalGrad f g_k x_k (g_k x_k) = gradient (f ∘ g_k) x_k :=
  (gradient_comp_eq_adjointJacobian f g_k x_k hg hf).symm

/-- When $f$ is $B_f$-Lipschitz and $g_k$ is $B_g$-Lipschitz, the norm of
`detLocalGrad f g_k x_k y_k` is bounded above by $B_f B_g$. -/
theorem norm_detLocalGrad_le {d d_g : ℕ} {f : EuclideanSpace ℝ (Fin d_g) → ℝ}
    {g_k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)} {B_f B_g : ℝ}
    (hf : IsLipschitzFun f B_f) (hg : IsLipschitzFun g_k B_g)
    (x_k : EuclideanSpace ℝ (Fin d)) (y_k : EuclideanSpace ℝ (Fin d_g)) :
    ‖detLocalGrad f g_k x_k y_k‖ ≤ B_f * B_g := by
  rw [detLocalGrad_def]
  exact (norm_adjointJacobian_apply_le_of_lipschitz g_k B_g hg.1.le hg.2 x_k _).trans
    ((mul_le_mul_of_nonneg_left (norm_gradient_le_of_lipschitz f B_f hf.1.le hf.2 y_k)
      hg.1.le).trans_eq (mul_comm B_g B_f))

/-- Per-client parameter and inner-embedding iterates $(x_k^t, y_k^t)_{k \in \mathrm{Fin}\,K}$ of
Vanilla FedAvg for federated compositional optimization. -/
@[ext]
structure VanillaFedAvgIterates (K d d_g : ℕ) where
  /-- Local model parameter $x_k^t \in \mathbb{R}^d$ at each client $k$. -/
  x : Fin K → EuclideanSpace ℝ (Fin d)
  /-- Local inner function estimate $y_k^t \in \mathbb{R}^{d_g}$ at each client $k$. -/
  y : Fin K → EuclideanSpace ℝ (Fin d_g)

/-- Server-aggregated model parameter $\bar{x}^t = \frac{1}{K} \sum_{k=1}^K x_k^t$. -/
noncomputable def VanillaFedAvgIterates.barX {K d d_g : ℕ}
    (s : VanillaFedAvgIterates K d d_g) : EuclideanSpace ℝ (Fin d) := clientAverage s.x

/-- Server-aggregated inner embedding estimate $\bar{y}^t = \frac{1}{K} \sum_{k=1}^K y_k^t$. -/
noncomputable def VanillaFedAvgIterates.barY {K d d_g : ℕ}
    (s : VanillaFedAvgIterates K d d_g) : EuclideanSpace ℝ (Fin d_g) := clientAverage s.y

theorem VanillaFedAvgIterates.barX_def {K d d_g : ℕ} (s : VanillaFedAvgIterates K d d_g) :
    s.barX = clientAverage s.x := by rfl

theorem VanillaFedAvgIterates.barY_def {K d d_g : ℕ} (s : VanillaFedAvgIterates K d d_g) :
    s.barY = clientAverage s.y := by rfl

/-- Synchronized initialization $x_k^0 = \bar{x}^0$, $y_k^0 = \bar{y}^0$ across all $K$ clients. -/
@[expose] def vanillaFedAvgInit {K d d_g : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d_g)) : VanillaFedAvgIterates K d d_g := ⟨fun _ ↦ x₀, fun _ ↦ y₀⟩

/-- Local-embedding initialization $x_k^0 = \bar{x}^0$, $y_k^0 = g_k(\bar{x}^0)$ for Case I. -/
@[expose] def vanillaFedAvgInitCaseI {K d d_g : ℕ}
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (x₀ : EuclideanSpace ℝ (Fin d)) : VanillaFedAvgIterates K d d_g := ⟨fun _ ↦ x₀, fun k ↦ g k x₀⟩

section InitSimp
variable {K d d_g : ℕ} (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
  (x₀ : EuclideanSpace ℝ (Fin d)) (y₀ : EuclideanSpace ℝ (Fin d_g))

@[simp] theorem vanillaFedAvgInit_x : (vanillaFedAvgInit (K := K) x₀ y₀).x = fun _ ↦ x₀ := by rfl
@[simp] theorem vanillaFedAvgInit_y : (vanillaFedAvgInit (K := K) x₀ y₀).y = fun _ ↦ y₀ := by rfl
@[simp] theorem vanillaFedAvgInitCaseI_x : (vanillaFedAvgInitCaseI g x₀).x = fun _ ↦ x₀ := by rfl
@[simp] theorem vanillaFedAvgInitCaseI_y :
    (vanillaFedAvgInitCaseI g x₀).y = fun k ↦ g k x₀ := by rfl
end InitSimp

@[simp] theorem barX_vanillaFedAvgInit {K d d_g : ℕ} (hK : 0 < K) (x₀ : EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d_g)) : (vanillaFedAvgInit (K := K) x₀ y₀).barX = x₀ :=
  clientAverage_const hK x₀

@[simp] theorem barY_vanillaFedAvgInit {K d d_g : ℕ} (hK : 0 < K) (x₀ : EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d_g)) : (vanillaFedAvgInit (K := K) x₀ y₀).barY = y₀ :=
  clientAverage_const hK y₀

@[simp] theorem barX_vanillaFedAvgInitCaseI {K d d_g : ℕ} (hK : 0 < K)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (x₀ : EuclideanSpace ℝ (Fin d)) : (vanillaFedAvgInitCaseI g x₀).barX = x₀ :=
  clientAverage_const hK x₀

section StepAndTrajectory

variable {K d d_g : ℕ} (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
  (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))

/-- Single iteration of Vanilla FedAvg under Case I (parameter sharing every $I$ steps with local
inner evaluation $y_k^{t+1} = g_k(x_k^{t+1})$). -/
noncomputable def vanillaFedAvgStepCaseI (I : ℕ) (η : ℝ) (t : ℕ)
    (s : VanillaFedAvgIterates K d d_g) : VanillaFedAvgIterates K d d_g :=
  let xNext := fun k ↦ s.x k - η • detLocalGrad f (g k) (s.x k) (s.y k)
  let xSync := if (t + 1) % I = 0 then fun _ ↦ clientAverage xNext else xNext
  ⟨xSync, fun k ↦ g k (xSync k)⟩

theorem vanillaFedAvgStepCaseI_sync {I : ℕ} (η : ℝ) {t : ℕ} (hsync : (t + 1) % I = 0)
    (s : VanillaFedAvgIterates K d d_g) : vanillaFedAvgStepCaseI f g I η t s =
      vanillaFedAvgInitCaseI g
        (clientAverage (fun k ↦ s.x k - η • detLocalGrad f (g k) (s.x k) (s.y k))) := by
  unfold vanillaFedAvgStepCaseI vanillaFedAvgInitCaseI; simp [hsync]

theorem vanillaFedAvgStepCaseI_not_sync {I : ℕ} (η : ℝ) {t : ℕ} (hnsync : (t + 1) % I ≠ 0)
    (s : VanillaFedAvgIterates K d d_g) : vanillaFedAvgStepCaseI f g I η t s =
      let xNext := fun k ↦ s.x k - η • detLocalGrad f (g k) (s.x k) (s.y k)
      ⟨xNext, fun k ↦ g k (xNext k)⟩ := by
  unfold vanillaFedAvgStepCaseI; simp [hnsync]

/-- Variant of a single iteration of Case I in which $y_k^{t+1}$ is evaluated at the
pre-synchronization local iterate $x_{\mathrm{next}, k}$. -/
noncomputable def vanillaFedAvgStepCaseIPreSync (I : ℕ) (η : ℝ) (t : ℕ)
    (s : VanillaFedAvgIterates K d d_g) : VanillaFedAvgIterates K d d_g :=
  let xNext := fun k ↦ s.x k - η • detLocalGrad f (g k) (s.x k) (s.y k)
  let xSync := if (t + 1) % I = 0 then fun _ ↦ clientAverage xNext else xNext
  ⟨xSync, fun k ↦ g k (xNext k)⟩

theorem vanillaFedAvgStepCaseIPreSync_sync {I : ℕ} (η : ℝ) {t : ℕ} (hsync : (t + 1) % I = 0)
    (s : VanillaFedAvgIterates K d d_g) : vanillaFedAvgStepCaseIPreSync f g I η t s =
      let xNext := fun k ↦ s.x k - η • detLocalGrad f (g k) (s.x k) (s.y k)
      ⟨fun _ ↦ clientAverage xNext, fun k ↦ g k (xNext k)⟩ := by
  unfold vanillaFedAvgStepCaseIPreSync; simp [hsync]

theorem vanillaFedAvgStepCaseIPreSync_not_sync {I : ℕ} (η : ℝ) {t : ℕ} (hnsync : (t + 1) % I ≠ 0)
    (s : VanillaFedAvgIterates K d d_g) : vanillaFedAvgStepCaseIPreSync f g I η t s =
      let xNext := fun k ↦ s.x k - η • detLocalGrad f (g k) (s.x k) (s.y k)
      ⟨xNext, fun k ↦ g k (xNext k)⟩ := by
  unfold vanillaFedAvgStepCaseIPreSync; simp [hnsync]

/-- Single iteration of Vanilla FedAvg under Case II (sharing both $x_k^{t+1} = \bar{x}^{t+1}$ and
$y_k^{t+1} = \frac{1}{K}\sum_{m=1}^K g_m(\bar{x}^{t+1})$ every $I$ steps). -/
noncomputable def vanillaFedAvgStepCaseII (I : ℕ) (η : ℝ) (t : ℕ)
    (s : VanillaFedAvgIterates K d d_g) : VanillaFedAvgIterates K d d_g :=
  let xNext := fun k ↦ s.x k - η • detLocalGrad f (g k) (s.x k) (s.y k)
  if (t + 1) % I = 0 then
    let barXNext := clientAverage xNext
    ⟨fun _ ↦ barXNext, fun _ ↦ globalInnerObj g barXNext⟩
  else ⟨xNext, fun k ↦ g k (xNext k)⟩

theorem vanillaFedAvgStepCaseII_sync {I : ℕ} (η : ℝ) {t : ℕ} (hsync : (t + 1) % I = 0)
    (s : VanillaFedAvgIterates K d d_g) : vanillaFedAvgStepCaseII f g I η t s =
      let barXNext := clientAverage (fun k ↦ s.x k - η • detLocalGrad f (g k) (s.x k) (s.y k))
      vanillaFedAvgInit barXNext (globalInnerObj g barXNext) := by
  unfold vanillaFedAvgStepCaseII vanillaFedAvgInit; simp [hsync]

theorem vanillaFedAvgStepCaseII_not_sync {I : ℕ} (η : ℝ) {t : ℕ} (hnsync : (t + 1) % I ≠ 0)
    (s : VanillaFedAvgIterates K d d_g) : vanillaFedAvgStepCaseII f g I η t s =
      let xNext := fun k ↦ s.x k - η • detLocalGrad f (g k) (s.x k) (s.y k)
      ⟨xNext, fun k ↦ g k (xNext k)⟩ := by
  unfold vanillaFedAvgStepCaseII; simp [hnsync]

/-- Multi-step trajectory of Vanilla FedAvg under Case I. -/
noncomputable def vanillaFedAvgIterCaseI (I : ℕ) (η : ℕ → ℝ) (s₀ : VanillaFedAvgIterates K d d_g) :
    ℕ → VanillaFedAvgIterates K d d_g
  | 0 => s₀
  | t + 1 => vanillaFedAvgStepCaseI f g I (η t) t (vanillaFedAvgIterCaseI I η s₀ t)

@[simp] theorem vanillaFedAvgIterCaseI_zero (I : ℕ) (η : ℕ → ℝ)
    (s₀ : VanillaFedAvgIterates K d d_g) : vanillaFedAvgIterCaseI f g I η s₀ 0 = s₀ := by rfl

@[simp] theorem vanillaFedAvgIterCaseI_succ (I : ℕ) (η : ℕ → ℝ)
    (s₀ : VanillaFedAvgIterates K d d_g) (t : ℕ) : vanillaFedAvgIterCaseI f g I η s₀ (t + 1) =
      vanillaFedAvgStepCaseI f g I (η t) t (vanillaFedAvgIterCaseI f g I η s₀ t) := by rfl

/-- Multi-step trajectory of Vanilla FedAvg under the pre-synchronization Case I variant. -/
noncomputable def vanillaFedAvgIterCaseIPreSync (I : ℕ) (η : ℕ → ℝ)
    (s₀ : VanillaFedAvgIterates K d d_g) : ℕ → VanillaFedAvgIterates K d d_g
  | 0 => s₀
  | t + 1 => vanillaFedAvgStepCaseIPreSync f g I (η t) t (vanillaFedAvgIterCaseIPreSync I η s₀ t)

@[simp] theorem vanillaFedAvgIterCaseIPreSync_zero (I : ℕ) (η : ℕ → ℝ)
    (s₀ : VanillaFedAvgIterates K d d_g) : vanillaFedAvgIterCaseIPreSync f g I η s₀ 0 = s₀ := by rfl

@[simp] theorem vanillaFedAvgIterCaseIPreSync_succ (I : ℕ) (η : ℕ → ℝ)
    (s₀ : VanillaFedAvgIterates K d d_g) (t : ℕ) :
    vanillaFedAvgIterCaseIPreSync f g I η s₀ (t + 1) =
      vanillaFedAvgStepCaseIPreSync f g I (η t) t (vanillaFedAvgIterCaseIPreSync f g I η s₀ t) := by
  rfl

/-- Multi-step trajectory of Vanilla FedAvg under Case II. -/
noncomputable def vanillaFedAvgIterCaseII (I : ℕ) (η : ℕ → ℝ) (s₀ : VanillaFedAvgIterates K d d_g) :
    ℕ → VanillaFedAvgIterates K d d_g
  | 0 => s₀
  | t + 1 => vanillaFedAvgStepCaseII f g I (η t) t (vanillaFedAvgIterCaseII I η s₀ t)

@[simp] theorem vanillaFedAvgIterCaseII_zero (I : ℕ) (η : ℕ → ℝ)
    (s₀ : VanillaFedAvgIterates K d d_g) : vanillaFedAvgIterCaseII f g I η s₀ 0 = s₀ := by rfl

@[simp] theorem vanillaFedAvgIterCaseII_succ (I : ℕ) (η : ℕ → ℝ)
    (s₀ : VanillaFedAvgIterates K d d_g) (t : ℕ) : vanillaFedAvgIterCaseII f g I η s₀ (t + 1) =
      vanillaFedAvgStepCaseII f g I (η t) t (vanillaFedAvgIterCaseII f g I η s₀ t) := by rfl

end StepAndTrajectory

/-- Server-average update identity for a single iteration of Case II when $K > 0$. -/
theorem barX_vanillaFedAvgStepCaseII {K d d_g : ℕ} (hK : 0 < K)
    (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (I : ℕ) (η : ℝ) (t : ℕ) (s : VanillaFedAvgIterates K d d_g) :
    (vanillaFedAvgStepCaseII f g I η t s).barX =
      clientAverage (fun k ↦ s.x k - η • detLocalGrad f (g k) (s.x k) (s.y k)) := by
  unfold vanillaFedAvgStepCaseII VanillaFedAvgIterates.barX; split_ifs with hsync
  · exact clientAverage_const hK _
  · rfl

/-! ## Section 2: Convergence of Case II under Suitable Time-Varying Step Sizes -/

private lemma barX_stepCaseII_sync_eq {K d d_g : ℕ} (hK : 0 < K)
    {f : EuclideanSpace ℝ (Fin d_g) → ℝ}
    {g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)}
    {L_f L_h L_g B_f B_g : ℝ} (hLip : LipAssump (fun _ _ ↦ 0) f g L_f L_h L_g B_f B_g)
    (I t : ℕ) (η : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    (vanillaFedAvgStepCaseII f g I η t (vanillaFedAvgInit u (globalInnerObj g u))).barX =
      u - η • gradient (fedCompositeObj (fun _ _ ↦ 0) f g) u := by
  let hZ : Fin K → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 0
  rw [barX_vanillaFedAvgStepCaseII hK]
  simp only [vanillaFedAvgInit_x, vanillaFedAvgInit_y]
  rw [clientAverage_sub, clientAverage_const hK, clientAverage_smul]
  have hgrad := gradient_fedCompositeObj hZ f g u (fun _ ↦ differentiableAt_const 0)
    (fun k ↦ (hLip.smooth_g k).1 u) (hLip.smooth_f.1 (globalInnerObj g u))
  have hzero : ∀ k : Fin K, gradient (hZ k) u = 0 := fun _ ↦ by simp [hZ]
  simp_rw [hzero, zero_add, ← detLocalGrad_def] at hgrad
  rw [hgrad]

private lemma norm_barX_stepCaseII_sub_le {K d d_g : ℕ} (hK : 0 < K)
    {f : EuclideanSpace ℝ (Fin d_g) → ℝ}
    {g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)} {B_f B_g η : ℝ}
    (hf : IsLipschitzFun f B_f) (hg : ∀ k : Fin K, IsLipschitzFun (g k) B_g) (hη : 0 ≤ η)
    (I t : ℕ) (s : VanillaFedAvgIterates K d d_g) :
    ‖(vanillaFedAvgStepCaseII f g I η t s).barX - s.barX‖ ≤ η * (B_f * B_g) := by
  rw [barX_vanillaFedAvgStepCaseII hK, VanillaFedAvgIterates.barX_def, ← clientAverage_sub]
  refine norm_clientAverage_le_of_forall_le hK _ fun k ↦ ?_
  rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
  exact mul_le_mul_of_nonneg_left (norm_detLocalGrad_le hf (hg k) _ _) hη

private lemma caseII_sync_at_commRound {K d d_g : ℕ} (hK : 0 < K) {I : ℕ} (hI : 1 < I)
    (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (η : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (s : ℕ) :
    let s₀ := vanillaFedAvgInit (K := K) x₀ (globalInnerObj g x₀)
    vanillaFedAvgIterCaseII f g I η s₀ (s * I) =
      vanillaFedAvgInit ((vanillaFedAvgIterCaseII f g I η s₀ (s * I)).barX)
        (globalInnerObj g ((vanillaFedAvgIterCaseII f g I η s₀ (s * I)).barX)) := by
  intro s₀
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [s₀, barX_vanillaFedAvgInit hK]
  · have ht : s * I = (s * I - 1) + 1 := (Nat.sub_add_cancel (Nat.mul_pos hs (by omega))).symm
    have hsync : ((s * I - 1) + 1) % I = 0 := by rw [← ht, Nat.mul_mod_left]
    rw [ht, vanillaFedAvgIterCaseII_succ, vanillaFedAvgStepCaseII_sync _ _ _ hsync,
      barX_vanillaFedAvgInit hK]

private lemma norm_barX_iterCaseII_drift_le {K d d_g : ℕ} (hK : 0 < K)
    {f : EuclideanSpace ℝ (Fin d_g) → ℝ}
    {g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)} {B_f B_g : ℝ}
    (hf : IsLipschitzFun f B_f) (hg : ∀ k : Fin K, IsLipschitzFun (g k) B_g)
    (I : ℕ) (η : ℕ → ℝ) (s₀ : VanillaFedAvgIterates K d d_g) (t₀ : ℕ) {δ : ℝ} :
    ∀ m : ℕ, (∀ j : ℕ, j < m → 0 ≤ η (t₀ + j) ∧ η (t₀ + j) ≤ δ) →
      ‖(vanillaFedAvgIterCaseII f g I η s₀ (t₀ + m)).barX -
        (vanillaFedAvgIterCaseII f g I η s₀ t₀).barX‖ ≤ (m : ℝ) * (δ * (B_f * B_g))
  | 0, _ => by simp
  | m + 1, hηm => by
    have ih := norm_barX_iterCaseII_drift_le hK hf hg I η s₀ t₀ m (fun j hj ↦ hηm j (by omega))
    have hm := hηm m (Nat.lt_succ_self m)
    have hstep :
        ‖(vanillaFedAvgIterCaseII f g I η s₀ (t₀ + (m + 1))).barX -
          (vanillaFedAvgIterCaseII f g I η s₀ (t₀ + m)).barX‖ ≤ δ * (B_f * B_g) := by
      rw [← Nat.add_assoc, vanillaFedAvgIterCaseII_succ]
      exact (norm_barX_stepCaseII_sub_le hK hf hg hm.1 I (t₀ + m) _).trans
        (mul_le_mul_of_nonneg_right hm.2 (mul_pos hf.1 (hg ⟨0, hK⟩).1).le)
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hstep ih).trans_eq ?_)
    push_cast; ring

/-- On every federated compositional optimization instance $(f, g)$ with $h = 0$, $K > 0$, local
period $I > 1$, and step-size bound $C_\eta > 0$ satisfying `LipAssump` whose composite objective
$\Phi(x) = f(\frac{1}{K}\sum_k g_k(x))$ is bounded below, for any synchronized initialization
$s_0 = (\bar{x}^0, g(\bar{x}^0))$, there exists a strictly positive time-varying step-size sequence
$0 < \eta^t < C_\eta$ under which the server iterates $\bar{x}^{sI}$ of Case II of Vanilla FedAvg
achieve arbitrarily small squared gradient norm $\|\nabla \Phi(\bar{x}^{sI})\|^2 \le \varepsilon$.
-/
theorem caseII_converges_for_timeVarying_eta {K d d_g : ℕ} (hK : 0 < K)
    {I : ℕ} (hI : 1 < I) {C_η : ℝ} (hC : 0 < C_η)
    {f : EuclideanSpace ℝ (Fin d_g) → ℝ}
    {g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)}
    {L_f L_h L_g B_f B_g : ℝ} (hLip : LipAssump (fun _ _ ↦ 0) f g L_f L_h L_g B_f B_g)
    (hBdd : ∃ Φ_low : ℝ, ∀ x, Φ_low ≤ fedCompositeObj (fun _ _ ↦ 0) f g x)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ η : ℕ → ℝ, (∀ t : ℕ, 0 < η t ∧ η t < C_η) ∧
      ∀ ε : ℝ, 0 < ε → ∃ s : ℕ,
        ‖gradient (fedCompositeObj (fun _ _ ↦ 0) f g)
          ((vanillaFedAvgIterCaseII f g I η
            (vanillaFedAvgInit x₀ (globalInnerObj g x₀)) (s * I)).barX)‖ ^ 2 ≤ ε := by
  rcases hBdd with ⟨Φ_low, hΦ_low⟩
  let Φ := fedCompositeObj (fun _ _ ↦ (0 : ℝ)) f g
  have hSmoothΦ := isLipschitzSmoothScalar_fedCompositeObj hK hLip
  let L_Φ := phiSmoothConst L_h B_f L_g B_g L_f
  have hLΦ_pos : 0 < L_Φ := hSmoothΦ.2.1
  have hBB_pos : 0 < B_f * B_g := mul_pos hLip.lip_f.1 (hLip.lip_g ⟨0, hK⟩).1
  have hLipΦ : IsLipschitzFun Φ (B_f * B_g) := by
    have hEq : Φ = f ∘ globalInnerObj g := by ext x; simp [Φ, fedCompositeObj_def]
    exact hEq ▸ hLip.lip_f.comp (isLipschitzFun_globalInnerObj hK g B_g hLip.lip_g)
  let η₀ : ℝ := min (C_η / 2) (1 / (2 * L_Φ))
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
  have hη₀_lt : η₀ < C_η := (min_le_left _ _).trans_lt (by linarith)
  have hη₀_le : L_Φ * η₀ ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (C_η / 2) (1 / (2 * L_Φ))) hLΦ_pos.le
    rwa [show L_Φ * (1 / (2 * L_Φ)) = 1 / 2 by field_simp [hLΦ_pos.ne']] at h
  let δ : ℕ → ℝ := fun s ↦ 1 / ((I : ℝ) * (B_f * B_g + 1) * (2 : ℝ) ^ (s + 2))
  have hδ_pos : ∀ s : ℕ, 0 < δ s := fun s ↦ by
    have : (0 : ℝ) < I := Nat.cast_pos.mpr (by omega)
    dsimp [δ]; positivity
  let η : ℕ → ℝ := fun t ↦ if t % I = 0 then η₀ else min (C_η / 2) (δ (t / I))
  have hη_bounds : ∀ t : ℕ, 0 < η t ∧ η t < C_η := fun t ↦ by
    dsimp [η]; split_ifs
    · exact ⟨hη₀_pos, hη₀_lt⟩
    · exact ⟨lt_min (by positivity) (hδ_pos _), (min_le_left _ _).trans_lt (by linarith)⟩
  refine ⟨η, hη_bounds, fun ε hε ↦ ?_⟩
  let s₀ := vanillaFedAvgInit (K := K) x₀ (globalInnerObj g x₀)
  let u : ℕ → EuclideanSpace ℝ (Fin d) := fun s ↦
    (vanillaFedAvgIterCaseII f g I η s₀ (s * I)).barX
  have hround : ∀ s : ℕ,
      (η₀ / 2) * ‖gradient Φ (u s)‖ ^ 2 ≤
        Φ (u s) - Φ (u (s + 1)) + (B_f * B_g) * (1 / 2 : ℝ) ^ (s + 2) := fun s ↦ by
    let w := (vanillaFedAvgIterCaseII f g I η s₀ (s * I + 1)).barX
    have hw : w = u s - η₀ • gradient Φ (u s) := by
      change (vanillaFedAvgStepCaseII f g I (η (s * I)) (s * I)
        (vanillaFedAvgIterCaseII f g I η s₀ (s * I))).barX = u s - η₀ • gradient Φ (u s)
      rw [caseII_sync_at_commRound hK hI f g η x₀ s,
        show η (s * I) = η₀ by simp [η, Nat.mul_mod_left]]
      exact barX_stepCaseII_sync_eq hK hLip I (s * I) η₀ (u s)
    have hdesc : Φ w - Φ (u s) ≤ -(η₀ / 2) * ‖gradient Φ (u s)‖ ^ 2 := by
      have hq : Φ w - Φ (u s) ≤
          inner ℝ (gradient Φ (u s)) (w - u s) + (L_Φ / 2) * ‖w - u s‖ ^ 2 :=
        hSmoothΦ.sub_le_inner_gradient_add_half_mul_norm_sq (u s) w
      have hdiff : w - u s = -(η₀ • gradient Φ (u s)) := by rw [hw]; abel
      rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη₀_pos, mul_pow] at hq
      have hcoef : (L_Φ / 2) * η₀ ^ 2 ≤ η₀ / 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖gradient Φ (u s)‖)
      linarith
    have hdrift_sub : ∀ j : ℕ, j < I - 1 →
        0 ≤ η ((s * I + 1) + j) ∧ η ((s * I + 1) + j) ≤ δ s := fun j hj ↦ by
      have hmod : ((s * I + 1) + j) % I ≠ 0 := by
        rw [Nat.add_assoc, Nat.add_comm (s * I) (1 + j), Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega)]
        omega
      have hdiv : ((s * I + 1) + j) / I = s := by
        rw [Nat.add_assoc, Nat.add_comm (s * I) (1 + j),
          Nat.add_mul_div_right (1 + j) s (by omega),
          Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), Nat.zero_add]
      exact ⟨(hη_bounds _).1.le, by simp [η, hmod, hdiv]⟩
    have hdrift := norm_barX_iterCaseII_drift_le hK hLip.lip_f hLip.lip_g I η s₀
      (s * I + 1) (I - 1) hdrift_sub
    rw [show (s * I + 1) + (I - 1) = (s + 1) * I by rw [Nat.succ_mul]; omega] at hdrift
    have hnorm_u : ‖u (s + 1) - w‖ ≤ (1 / 2 : ℝ) ^ (s + 2) := by
      have hIm1 : ((I - 1 : ℕ) : ℝ) ≤ (I : ℝ) := by exact_mod_cast Nat.sub_le I 1
      have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr (by omega)
      have h1 := mul_le_mul_of_nonneg_right hIm1 (mul_nonneg (hδ_pos s).le hBB_pos.le)
      have h2 : (I : ℝ) * (δ s * (B_f * B_g)) ≤ (1 / 2 : ℝ) ^ (s + 2) := by
        dsimp [δ]
        have hden : 0 < (I : ℝ) * (B_f * B_g + 1) * (2 : ℝ) ^ (s + 2) := by positivity
        rw [show (I : ℝ) * (1 / ((I : ℝ) * (B_f * B_g + 1) * (2 : ℝ) ^ (s + 2)) * (B_f * B_g)) =
          ((I : ℝ) * (B_f * B_g)) / ((I : ℝ) * (B_f * B_g + 1) * (2 : ℝ) ^ (s + 2)) by ring,
          div_le_iff₀ hden, one_div, inv_pow, inv_mul_eq_div,
          le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (s + 2))]
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (s + 2) by positivity]
      exact hdrift.trans (h1.trans h2)
    have hlip_inc : Φ (u (s + 1)) - Φ w ≤ (B_f * B_g) * (1 / 2 : ℝ) ^ (s + 2) :=
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hLipΦ.2 (u (s + 1)) w)).trans
        (mul_le_mul_of_nonneg_left hnorm_u hBB_pos.le)
    linarith
  have htele : ∀ S : ℕ,
      (η₀ / 2) * (∑ s ∈ Finset.range S, ‖gradient Φ (u s)‖ ^ 2) +
        Φ (u S) + (B_f * B_g) * (1 / 2 : ℝ) ^ (S + 1) ≤
      Φ (u 0) + (B_f * B_g) * (1 / 2 : ℝ) := by
    intro S; induction S with
    | zero => simp
    | succ S ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hpow : (1 / 2 : ℝ) ^ (S + 2) + (1 / 2 : ℝ) ^ (S + 2) = (1 / 2 : ℝ) ^ (S + 1) := by ring
      nlinarith [hround S]
  by_contra! hgt
  let M : ℝ := Φ (u 0) - Φ_low + (B_f * B_g) * (1 / 2 : ℝ)
  obtain ⟨S, hS⟩ := exists_nat_gt (M / ((η₀ / 2) * ε))
  have hsum_ge : (S : ℝ) * ε ≤ ∑ s ∈ Finset.range S, ‖gradient Φ (u s)‖ ^ 2 := by
    simpa using Finset.sum_le_sum (s := Finset.range S) fun s _ ↦ (hgt s).le
  have hpow_nn : 0 ≤ (B_f * B_g) * (1 / 2 : ℝ) ^ (S + 1) := by positivity
  have hsum_le : (η₀ / 2) * (∑ s ∈ Finset.range S, ‖gradient Φ (u s)‖ ^ 2) ≤ M := by
    dsimp [M]; linarith [htele S, hΦ_low (u S)]
  have hmul : (S : ℝ) * ((η₀ / 2) * ε) ≤ M := by
    nlinarith [mul_le_mul_of_nonneg_left hsum_ge (show 0 ≤ η₀ / 2 by positivity)]
  linarith [(div_lt_iff₀ (by positivity : 0 < (η₀ / 2) * ε)).mp hS]

/-! ## Section 3: One-Dimensional Euclidean Space Helpers and Counterexample Instance -/

/-- Extraction of the single real coordinate of a vector in `EuclideanSpace ℝ (Fin 1)`. -/
def toReal1 (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0

/-- Embedding of a real scalar into `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] noncomputable def ofReal1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ r)

@[simp] theorem toReal1_apply (x : EuclideanSpace ℝ (Fin 1)) : toReal1 x = x 0 := by rfl
@[simp] theorem ofReal1_apply (r : ℝ) (i : Fin 1) : ofReal1 r i = r := by rfl
theorem toReal1_ofReal1 (r : ℝ) : toReal1 (ofReal1 r) = r := by rfl

@[simp] theorem ofReal1_toReal1 (x : EuclideanSpace ℝ (Fin 1)) : ofReal1 (x 0) = x := by
  ext i; rw [Fin.eq_zero i]; rfl

private lemma ext_fin1 {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 = y 0) : x = y := by
  ext i; rw [Fin.eq_zero i]; exact h

@[simp] private lemma ofReal1_sub (a b : ℝ) : ofReal1 (a - b) = ofReal1 a - ofReal1 b := by
  ext i; rfl

private lemma inner_fin1 (x y : EuclideanSpace ℝ (Fin 1)) : inner ℝ x y = x 0 * y 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]

private lemma norm_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by rw [← real_inner_self_eq_norm_sq, inner_fin1, sq_abs, sq]
  exact (sq_eq_sq₀ (norm_nonneg x) (abs_nonneg (x 0))).mp hsq

private lemma norm_ofReal1 (r : ℝ) : ‖ofReal1 r‖ = |r| := by rw [norm_fin1, ofReal1_apply]

/-- Coordinate evaluation of `clientAverage` for $K = 2$ clients in $\mathbb{R}^1$. -/
theorem clientAverage_fin2_apply (v : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    (clientAverage v) 0 = (v 0 0 + v 1 0) / 2 := by
  simp [clientAverage_def, Fin.sum_univ_two]; ring

private lemma hasFDerivAt_fin1_of_hasDerivAt {φ : ℝ → ℝ} {d : ℝ}
    (x : EuclideanSpace ℝ (Fin 1)) (hφ : HasDerivAt φ d (x 0)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0))
      (d • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
  hφ.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt

private lemma gradient_fin1_of_hasDerivAt {φ : ℝ → ℝ} {d : ℝ}
    (x : EuclideanSpace ℝ (Fin 1)) (hφ : HasDerivAt φ d (x 0)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) x = ofReal1 d := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [inner_gradient_left, (hasFDerivAt_fin1_of_hasDerivAt x hφ).fderiv, inner_fin1]; simp

private lemma hasFDerivAt_vec_fin1_of_hasDerivAt {ψ : ℝ → ℝ} {c : ℝ}
    (x : EuclideanSpace ℝ (Fin 1)) (hψ : HasDerivAt ψ c (x 0)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ ofReal1 (ψ (y 0)))
      (((ContinuousLinearMap.id ℝ ℝ).smulRight (ofReal1 1)).comp
        (c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) x := by
  convert ((ContinuousLinearMap.id ℝ ℝ).smulRight (ofReal1 1)).hasFDerivAt.comp x
    (hasFDerivAt_fin1_of_hasDerivAt x hψ) using 1
  ext y i; simp

private lemma adjointJacobian_fin1_of_hasDerivAt {ψ : ℝ → ℝ} {c : ℝ}
    (x v : EuclideanSpace ℝ (Fin 1)) (hψ : HasDerivAt ψ c (x 0)) :
    adjointJacobian (fun y : EuclideanSpace ℝ (Fin 1) ↦ ofReal1 (ψ (y 0))) x v =
      ofReal1 (c * v 0) := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [inner_adjointJacobian_left, (hasFDerivAt_vec_fin1_of_hasDerivAt x hψ).fderiv,
    inner_fin1, inner_fin1]
  simp [ContinuousLinearMap.smulRight_apply]; ring

/-- Zero non-compositional local functions $h_k(x) = 0$ for the two-client counterexample. -/
@[expose] def counterexampleH : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0

/-- Outer compositional objective $f(y) = \sqrt{y_0^2 + 4}$ on $\mathbb{R}^1$. -/
@[expose] noncomputable def counterexampleF (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.sqrt ((y 0) ^ 2 + 4)

/-- Local inner mappings $g_1(x) = 4 x - 4$ and $g_2(x) = -2 x + 4$ on $\mathbb{R}^1$. -/
@[expose] noncomputable def counterexampleG (k : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  if k = 0 then ofReal1 (4 * x 0 - 4) else ofReal1 (-2 * x 0 + 4)

@[simp] theorem counterexampleG_zero (x : EuclideanSpace ℝ (Fin 1)) :
    counterexampleG 0 x = ofReal1 (4 * x 0 - 4) := by rfl

@[simp] theorem counterexampleG_one (x : EuclideanSpace ℝ (Fin 1)) :
    counterexampleG 1 x = ofReal1 (-2 * x 0 + 4) := by rfl

/-- The global inner embedding $g(x) = \frac{1}{2}(g_1(x) + g_2(x))$ equals the identity map. -/
@[simp] theorem globalInnerObj_counterexampleG (x : EuclideanSpace ℝ (Fin 1)) :
    globalInnerObj counterexampleG x = x := by
  refine ext_fin1 ?_; rw [globalInnerObj_def, clientAverage_fin2_apply]; simp; ring

/-- The global non-compositional objective $h(x)$ vanishes identically for `counterexampleH`. -/
@[simp] theorem globalNonCompObj_counterexampleH (x : EuclideanSpace ℝ (Fin 1)) :
    globalNonCompObj counterexampleH x = 0 := globalNonCompObj_zero x

/-- The federated compositional objective $\Phi(x) = h(x) + f(g(x))$ simplifies to
$\Phi(x) = \sqrt{x_0^2 + 4}$. -/
theorem fedCompositeObj_counterexample (x : EuclideanSpace ℝ (Fin 1)) :
    fedCompositeObj counterexampleH counterexampleF counterexampleG x =
      Real.sqrt ((x 0) ^ 2 + 4) := by simp [fedCompositeObj_def, counterexampleF]

private lemma sq_add_four_pos (r : ℝ) : 0 < r ^ 2 + 4 := by positivity

private lemma two_le_sqrt_sq_add_four (r : ℝ) : 2 ≤ Real.sqrt (r ^ 2 + 4) := by
  have h4 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg r])

private lemma sqrt_sq_add_four_pos (r : ℝ) : 0 < Real.sqrt (r ^ 2 + 4) :=
  lt_of_lt_of_le (by norm_num) (two_le_sqrt_sq_add_four r)

private lemma hasDerivAt_sqrt_sq_add_four (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 4)) (r / Real.sqrt (r ^ 2 + 4)) r := by
  have hpoly : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 4) (2 * r) r := by
    convert (hasDerivAt_pow 2 r).add_const (4 : ℝ) using 1; push_cast; ring
  convert hpoly.sqrt (sq_add_four_pos r).ne' using 1
  field_simp [(sqrt_sq_add_four_pos r).ne']

/-- Explicit gradient formula $\nabla f(y) = \frac{y_0}{\sqrt{y_0^2 + 4}}$ for `counterexampleF`. -/
theorem gradient_counterexampleF (y : EuclideanSpace ℝ (Fin 1)) :
    gradient counterexampleF y = ofReal1 (y 0 / Real.sqrt ((y 0) ^ 2 + 4)) :=
  gradient_fin1_of_hasDerivAt y (hasDerivAt_sqrt_sq_add_four (y 0))

/-- Explicit adjoint Jacobian $(\mathrm{D}g_1(x))^\dagger v = 4 v$ for client $0$. -/
theorem adjointJacobian_counterexampleG_0 (x v : EuclideanSpace ℝ (Fin 1)) :
    adjointJacobian (counterexampleG 0) x v = ofReal1 (4 * v 0) := by
  have hderiv : HasDerivAt (fun r : ℝ ↦ 4 * r - 4) 4 (x 0) := by
    simpa using ((hasDerivAt_id (x 0)).const_mul (4 : ℝ)).sub_const (4 : ℝ)
  exact adjointJacobian_fin1_of_hasDerivAt x v hderiv

/-- Explicit adjoint Jacobian $(\mathrm{D}g_2(x))^\dagger v = -2 v$ for client $1$. -/
theorem adjointJacobian_counterexampleG_1 (x v : EuclideanSpace ℝ (Fin 1)) :
    adjointJacobian (counterexampleG 1) x v = ofReal1 (-2 * v 0) := by
  have hderiv : HasDerivAt (fun r : ℝ ↦ -2 * r + 4) (-2) (x 0) := by
    simpa using ((hasDerivAt_id (x 0)).const_mul (-2 : ℝ)).add_const (4 : ℝ)
  exact adjointJacobian_fin1_of_hasDerivAt x v hderiv

/-- Explicit coordinate formula for client $0$'s local compositional gradient estimator. -/
theorem detLocalGrad_counterexample_node0 (x y : EuclideanSpace ℝ (Fin 1)) :
    (detLocalGrad counterexampleF (counterexampleG 0) x y) 0 =
      4 * (y 0 / Real.sqrt ((y 0) ^ 2 + 4)) := by
  rw [detLocalGrad_def, adjointJacobian_counterexampleG_0, gradient_counterexampleF]; simp

/-- Explicit coordinate formula for client $1$'s local compositional gradient estimator. -/
theorem detLocalGrad_counterexample_node1 (x y : EuclideanSpace ℝ (Fin 1)) :
    (detLocalGrad counterexampleF (counterexampleG 1) x y) 0 =
      -2 * (y 0 / Real.sqrt ((y 0) ^ 2 + 4)) := by
  rw [detLocalGrad_def, adjointJacobian_counterexampleG_1, gradient_counterexampleF]; simp

/-- Explicit gradient $\nabla \Phi(x) = \frac{x_0}{\sqrt{x_0^2 + 4}}$ of the federated
compositional objective for the two-client counterexample. -/
theorem gradient_fedCompositeObj_counterexample (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (fedCompositeObj counterexampleH counterexampleF counterexampleG) x =
      ofReal1 (x 0 / Real.sqrt ((x 0) ^ 2 + 4)) := by
  rw [show fedCompositeObj counterexampleH counterexampleF counterexampleG = counterexampleF
    from funext fedCompositeObj_counterexample, gradient_counterexampleF]

/-! ## Section 4: Assumptions 1–3, Unique Stationary Point, and Gradient Lower Bound -/

private lemma abs_div_sqrt_sq_add_four_le_one (r : ℝ) : |r / Real.sqrt (r ^ 2 + 4)| ≤ 1 := by
  rw [abs_div, abs_of_pos (sqrt_sq_add_four_pos r), div_le_iff₀ (sqrt_sq_add_four_pos r), one_mul,
    ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma hasDerivAt_div_sqrt_sq_add_four (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t / Real.sqrt (t ^ 2 + 4))
      (4 / ((r ^ 2 + 4) * Real.sqrt (r ^ 2 + 4))) r := by
  have h := (hasDerivAt_id' r).fun_div (hasDerivAt_sqrt_sq_add_four r) (sqrt_sq_add_four_pos r).ne'
  have hsq : Real.sqrt (r ^ 2 + 4) ^ 2 = r ^ 2 + 4 := Real.sq_sqrt (sq_add_four_pos r).le
  have hne : Real.sqrt (r ^ 2 + 4) ≠ 0 := (sqrt_sq_add_four_pos r).ne'
  have hpos : r ^ 2 + 4 ≠ 0 := (sq_add_four_pos r).ne'
  convert h using 1; field_simp [hne, hpos]; rw [hsq]; ring

private lemma norm_deriv_div_sqrt_sq_add_four_le_half (r : ℝ) :
    ‖4 / ((r ^ 2 + 4) * Real.sqrt (r ^ 2 + 4))‖ ≤ (1 / 2 : ℝ) := by
  have hpos := mul_pos (sq_add_four_pos r) (sqrt_sq_add_four_pos r)
  have hge8 : 8 ≤ (r ^ 2 + 4) * Real.sqrt (r ^ 2 + 4) := (show (8 : ℝ) = 4 * 2 by norm_num).trans_le
    (mul_le_mul (by linarith [sq_nonneg r]) (two_le_sqrt_sq_add_four r)
      (by norm_num) (sq_add_four_pos r).le)
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hpos), div_le_iff₀ hpos]; linarith

/-- The outer objective `counterexampleF` is $(1/2)$-Lipschitz smooth. -/
theorem isLipschitzSmoothScalar_counterexampleF :
    IsLipschitzSmoothScalar counterexampleF (1 / 2) := by
  refine ⟨fun y ↦
    (hasFDerivAt_fin1_of_hasDerivAt y (hasDerivAt_sqrt_sq_add_four (y 0))).differentiableAt,
    by norm_num, fun y₁ y₂ ↦ ?_⟩
  rw [gradient_counterexampleF, gradient_counterexampleF, ← ofReal1_sub, norm_ofReal1, norm_fin1]
  have hlip := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ t / Real.sqrt (t ^ 2 + 4))
    (fun r _ ↦ (hasDerivAt_div_sqrt_sq_add_four r).hasDerivWithinAt)
    (fun r _ ↦ norm_deriv_div_sqrt_sq_add_four_le_half r) (Set.mem_univ (y₂ 0))
    (Set.mem_univ (y₁ 0))
  simpa [Real.norm_eq_abs] using hlip

/-- The outer objective `counterexampleF` is $1$-Lipschitz. -/
theorem isLipschitzFun_counterexampleF : IsLipschitzFun counterexampleF 1 := by
  refine ⟨by norm_num, fun y₁ y₂ ↦ ?_⟩
  rw [Real.norm_eq_abs, norm_fin1]
  have hlip := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ Real.sqrt (t ^ 2 + 4))
    (fun r _ ↦ (hasDerivAt_sqrt_sq_add_four r).hasDerivWithinAt)
    (fun r _ ↦ by rw [Real.norm_eq_abs]; exact abs_div_sqrt_sq_add_four_le_one r)
    (Set.mem_univ (y₂ 0)) (Set.mem_univ (y₁ 0))
  simpa [counterexampleF, Real.norm_eq_abs] using hlip

private lemma isLipschitzSmoothVec_affine_fin1 (a b : ℝ) :
    IsLipschitzSmoothVec (fun x : EuclideanSpace ℝ (Fin 1) ↦ ofReal1 (a * x 0 + b)) 1 := by
  have hd : ∀ x : EuclideanSpace ℝ (Fin 1), HasDerivAt (fun r : ℝ ↦ a * r + b) a (x 0) :=
    fun x ↦ by simpa using ((hasDerivAt_id (x 0)).const_mul a).add_const b
  refine ⟨fun x ↦ (hasFDerivAt_vec_fin1_of_hasDerivAt x (hd x)).differentiableAt,
    by norm_num, fun x₁ x₂ ↦ ?_⟩
  have heq : adjointJacobian (fun x : EuclideanSpace ℝ (Fin 1) ↦ ofReal1 (a * x 0 + b)) x₁ =
      adjointJacobian (fun x : EuclideanSpace ℝ (Fin 1) ↦ ofReal1 (a * x 0 + b)) x₂ := by
    ext v i; rw [adjointJacobian_fin1_of_hasDerivAt x₁ v (hd x₁),
      adjointJacobian_fin1_of_hasDerivAt x₂ v (hd x₂)]
  simp [heq, norm_nonneg]

private lemma isLipschitzFun_affine_fin1 (a b B : ℝ) (hB : 0 < B) (ha : |a| ≤ B) :
    IsLipschitzFun (fun x : EuclideanSpace ℝ (Fin 1) ↦ ofReal1 (a * x 0 + b)) B := by
  refine ⟨hB, fun x₁ x₂ ↦ ?_⟩
  rw [← ofReal1_sub, norm_ofReal1, norm_fin1, PiLp.sub_apply,
    show (a * x₁ 0 + b) - (a * x₂ 0 + b) = a * (x₁ 0 - x₂ 0) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)

/-- The two-client counterexample satisfies `LipAssump` with $L_f = 1/2$, $L_h = 1$, $L_g = 1$,
$B_f = 1$, and $B_g = 4$. -/
theorem lipAssump_counterexample :
    LipAssump counterexampleH counterexampleF counterexampleG (1 / 2) 1 1 1 4 := by
  have hg0 : counterexampleG 0 = fun x ↦ ofReal1 (4 * x 0 + (-4)) := by
    ext x i; simp [sub_eq_add_neg]
  refine ⟨isLipschitzSmoothScalar_counterexampleF, fun k ↦ ⟨differentiable_const 0, by norm_num,
    fun x₁ x₂ ↦ by
      have hzero : ∀ x, gradient (counterexampleH k) x = 0 := fun x ↦ by
        change gradient (fun _ ↦ (0 : ℝ)) x = 0; simp
      simp [hzero, norm_nonneg]⟩, fun k ↦ ?_, isLipschitzFun_counterexampleF, fun k ↦ ?_⟩
  · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · rw [hg0]; exact isLipschitzSmoothVec_affine_fin1 4 (-4)
    · exact isLipschitzSmoothVec_affine_fin1 (-2) 4
  · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · rw [hg0]; exact isLipschitzFun_affine_fin1 4 (-4) 4 (by norm_num) (by norm_num)
    · exact isLipschitzFun_affine_fin1 (-2) 4 4 (by norm_num) (by norm_num)

/-- The two-client counterexample satisfies `StochLipAssump` on a Dirac probability space. -/
theorem stochLipAssump_counterexample :
    StochLipAssump (fun _ : Fin 2 ↦ Measure.dirac ()) counterexampleH counterexampleF
      counterexampleG (fun k x _ ↦ counterexampleG k x) (1 / 2) 1 1 1 4 :=
  lipAssump_counterexample.toStochLipAssump_dirac

/-- The two-client counterexample satisfies `BoundedVarAssump` on a Dirac probability space. -/
theorem boundedVarAssump_counterexample {σ_h σ_g : ℝ} (hσ_h : 0 < σ_h) (hσ_g : 0 < σ_g) :
    BoundedVarAssump (fun _ : Fin 2 ↦ Measure.dirac ()) (fun _ : Fin 2 ↦ Measure.dirac ())
      counterexampleH counterexampleG (fun k x _ ↦ gradient (counterexampleH k) x)
      (fun k x _ ↦ counterexampleG k x) (fun k x _ ↦ adjointJacobian (counterexampleG k) x)
      σ_h σ_g :=
  lipAssump_counterexample.boundedVarAssump_dirac hσ_h hσ_g

/-- The two-client counterexample satisfies `BoundedHeteroAssump` with $\Delta_h = 1$,
$\Delta_g = 3$. -/
theorem boundedHeteroAssump_counterexample :
    BoundedHeteroAssump counterexampleH counterexampleG 1 3 := by
  have hAdjGlobal : ∀ x v : EuclideanSpace ℝ (Fin 1),
      adjointJacobian (globalInnerObj counterexampleG) x v = v := fun x v ↦ by
    have hfun : globalInnerObj counterexampleG = fun y ↦ ofReal1 (id (y 0)) := by ext y i; simp
    rw [hfun, adjointJacobian_fin1_of_hasDerivAt x v (hasDerivAt_id (x 0)), one_mul,
      ofReal1_toReal1]
  refine ⟨by norm_num, by norm_num, fun k x ↦ ?_, fun k x ↦ ?_⟩
  · have h1 : gradient (counterexampleH k) x = 0 := by
      change gradient (fun _ ↦ (0 : ℝ)) x = 0; simp
    have h2 : gradient (globalNonCompObj counterexampleH) x = 0 := by
      rw [show globalNonCompObj counterexampleH = fun _ ↦ (0 : ℝ) from
        funext globalNonCompObj_counterexampleH]; simp
    simp [h1, h2]
  · refine pow_le_pow_left₀ (norm_nonneg _)
      (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_) 2
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · rw [sub_apply, adjointJacobian_counterexampleG_0, hAdjGlobal, norm_fin1, norm_fin1,
        PiLp.sub_apply, ofReal1_apply, show 4 * v 0 - v 0 = (3 : ℝ) * v 0 by ring, abs_mul]
      norm_num
    · rw [sub_apply, adjointJacobian_counterexampleG_1, hAdjGlobal, norm_fin1, norm_fin1,
        PiLp.sub_apply, ofReal1_apply, show -2 * v 0 - v 0 = (-3 : ℝ) * v 0 by ring, abs_mul]
      norm_num

/-- The unique stationary point of $\Phi(x) = \sqrt{x_0^2 + 4}$ is $x^* = 0$. -/
theorem gradient_fedCompositeObj_counterexample_eq_zero (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (fedCompositeObj counterexampleH counterexampleF counterexampleG) x = 0 ↔ x = 0 := by
  rw [gradient_fedCompositeObj_counterexample]
  refine ⟨fun h ↦ ?_, by rintro rfl; ext i; simp⟩
  have h0 : x 0 / Real.sqrt ((x 0) ^ 2 + 4) = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  exact ext_fin1 ((div_eq_zero_iff.mp h0).resolve_right (sqrt_sq_add_four_pos (x 0)).ne')

/-- The point $x^* = 0$ is the unique global minimizer of $\Phi(x) = \sqrt{x_0^2 + 4}$. -/
theorem fedCompositeObj_counterexample_min (x : EuclideanSpace ℝ (Fin 1)) :
    fedCompositeObj counterexampleH counterexampleF counterexampleG 0 ≤
      fedCompositeObj counterexampleH counterexampleF counterexampleG x ∧
    (fedCompositeObj counterexampleH counterexampleF counterexampleG x =
      fedCompositeObj counterexampleH counterexampleF counterexampleG 0 ↔ x = 0) := by
  rw [fedCompositeObj_counterexample, fedCompositeObj_counterexample,
    show ((0 : EuclideanSpace ℝ (Fin 1)) 0) ^ 2 + 4 = 4 by simp]
  refine ⟨Real.sqrt_le_sqrt (by linarith [sq_nonneg (x 0)]),
    ⟨fun h ↦ ext_fin1 (sq_eq_zero_iff.mp
      (by linarith [(Real.sqrt_inj (sq_add_four_pos (x 0)).le (by norm_num)).mp h])),
     by rintro rfl; simp⟩⟩

/-- For any vector $x \in \mathbb{R}^1$ with $x_0 \ge 1/2$, its distance to $x^* = 0$ is at least
$1/2$ and its squared gradient norm satisfies $\|\nabla \Phi(x)\|^2 \ge 1 / 17 > 0$. -/
theorem norm_gradient_fedCompositeObj_counterexample_sq_ge
    {x : EuclideanSpace ℝ (Fin 1)} (hx : 1 / 2 ≤ x 0) :
    1 / 2 ≤ ‖x - 0‖ ∧
      1 / 17 ≤ ‖gradient (fedCompositeObj counterexampleH counterexampleF counterexampleG) x‖ ^ 2 :=
  ⟨by rw [sub_zero, norm_fin1, abs_of_nonneg (by linarith)]; exact hx, by
    rw [gradient_fedCompositeObj_counterexample, norm_ofReal1, sq_abs, div_pow,
      Real.sq_sqrt (sq_add_four_pos (x 0)).le, div_le_div_iff₀ (by norm_num) (sq_add_four_pos _)]
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hx 2]⟩

end Papers.arxiv_2311_12652
