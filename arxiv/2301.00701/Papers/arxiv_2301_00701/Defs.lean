module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hedy Attouch, Radu Ioan Bot, and Dang-Khoa Nguyen, "Fast convex optimization via closed-loop time
scaling of gradient dynamics", arXiv:2301.00701 (v1), https://arxiv.org/abs/2301.00701. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2301_00701/README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Foundations for Closed-Loop Time Scaling of Gradient Dynamics

Core definitions and foundational analytic lemmas for closed-loop time scaling of continuous
steepest descent, damped inertial gradient dynamics, and adaptive proximal algorithms in real
Hilbert spaces.

This module defines the standing regularity assumption `IsAdmissibleObjective`, bridges the smooth
Hilbert-space proximal operator `proxOp` directly to `VariationalAnalysis.proximalOp`, proves
discrete and continuous-time versions of Opial's weak convergence lemma in complete real inner
product spaces, and introduces the system predicates `IsSteepestDescent`,
`IsPerturbedSteepestDescent`, and `IsClosedLoopTimeScale` together with their calculus APIs and
concrete intended-domain witnesses.

## Main declarations

- `Papers.arxiv_2301_00701.IsAdmissibleObjective`: standing hypothesis on a convex $C^1$
  objective $f : H \to \mathbb{R}$ with nonempty global minimizer set and gradient Lipschitz
  continuous on every bounded subset, with unfolding API, subgradient inequality, gradient
  monotonicity, weak sequential lower semicontinuity, and concrete positive and negative quadratic
  witnesses (`isAdmissibleObjective_half_norm_sq`, `not_isAdmissibleObjective_neg_norm_sq`).
- `Papers.arxiv_2301_00701.proxOp`: real-valued Hilbert-space proximal operator
  $\mathrm{prox}_{\lambda f}$ defined via `VariationalAnalysis.proximalOp`, with resolvent
  characterization `eq_proxOp_iff`, Euler–Lagrange identity `proxOp_spec`, fixed-point equivalence
  `proxOp_eq_self_iff_gradient_eq_zero`, and closed-form quadratic evaluation
  `proxOp_half_norm_sq`.
- `Papers.arxiv_2301_00701.opial_discrete`,
  `Papers.arxiv_2301_00701.opial_discrete_unique`,
  `Papers.arxiv_2301_00701.opial_continuous`,
  `Papers.arxiv_2301_00701.opial_continuous_unique`: discrete and continuous-time Opial
  lemmas in complete real inner product spaces.
- `Papers.arxiv_2301_00701.IsSteepestDescent`,
  `Papers.arxiv_2301_00701.IsPerturbedSteepestDescent`: solution predicates for the
  unperturbed and perturbed continuous steepest descent systems, with regularity and derivative
  APIs and the exponential decay witness `isSteepestDescent_half_norm_sq_exp`.
- `Papers.arxiv_2301_00701.IsClosedLoopTimeScale`: closed-loop time scale relation
  $\tau(t) = q^{-q}(t_0 + \int_{t_0}^{t} \lambda(r)^{1/q}\,dr)^q$, with strict positivity,
  strict monotonicity, continuous differentiability, derivative identity
  `IsClosedLoopTimeScale.hasDerivWithinAt_timeScale`, and the open-loop specialization
  `isClosedLoopTimeScale_openLoop`.

## Source correspondence

Anchored to `ABN-closed-loop-january-2-2023.tex`
(`arXiv:2301.00701v1`):

- `\label{eq:basic_hypo}`: `IsAdmissibleObjective`, `isAdmissibleObjective_def`,
  `isAdmissibleObjective_iff`, and its calculus/variational API.
- `\label{SD}`, `\label{pert SD}`: `IsSteepestDescent`,
  `IsPerturbedSteepestDescent`.
- `\label{defi lambda-vel_b_general}`, `\label{time-scale-1}`: `IsClosedLoopTimeScale`,
  `IsClosedLoopTimeScale.hasDerivWithinAt_timeScale`, `isClosedLoopTimeScale_openLoop`.
- `\label{im 1e}`, `\label{im prox}`: `proxOp`, `proxOp_spec`, `eq_proxOp_iff`,
  `proxOp_eq_self_iff_gradient_eq_zero`.
- `\label{Opial}`: `opial_discrete`, `opial_discrete_unique`, `opial_continuous`,
  `opial_continuous_unique`.

## Formalization Notes

In the formulation of the closed-loop time scale function (`\label{defi lambda-vel_b_general}` and
`\label{time-scale-1}`), the source preprint writes $t_0 \ge 0$ while stating that
$\tau : [t_0, +\infty) \to \mathbb{R}_{++}$ takes strictly positive values and satisfies
$\dot{\tau}(t) = \tau(t)^{(q-1)/q} \lambda(t)^{1/q} > 0$ for all $t \ge t_0$. At $t = t_0 = 0$
one instead has $\tau(0) = 0$, and the right-hand derivative formula requires $t > 0$ when
$q \neq 1$. Accordingly, `IsClosedLoopTimeScale.pos` and
`IsClosedLoopTimeScale.hasDerivWithinAt_timeScale` require $0 < t_0$ on the closed half-line
$[t_0, +\infty)$, while `IsClosedLoopTimeScale.pos_of_gt` and
`IsClosedLoopTimeScale.hasDerivAt_timeScale_of_gt` hold on the open half-line $(t_0, +\infty)$
for any $t_0 \ge 0$.
-/

public section

namespace Papers.arxiv_2301_00701

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace NNReal

/-! ### Standing assumption on the objective functional -/

section AdmissibleObjective

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Standing assumption $(\mathcal{A})$: $f : H \to \mathbb{R}$ is convex, of class $C^1$, has a
nonempty set of global minimizers $S = \mathrm{argmin}_H f$, and has gradient $\nabla f$
Lipschitz continuous on every bounded subset of $H$. -/
def IsAdmissibleObjective (f : H → ℝ) : Prop :=
  ConvexOn ℝ Set.univ f ∧
    ContDiff ℝ 1 f ∧
    {x : H | IsMinOn f Set.univ x}.Nonempty ∧
    ∀ s : Set H, Bornology.IsBounded s → ∃ K : NNReal, LipschitzOnWith K (gradient f) s

/-- Definitional unfolding of `IsAdmissibleObjective`. -/
theorem isAdmissibleObjective_def (f : H → ℝ) :
    IsAdmissibleObjective f =
      (ConvexOn ℝ Set.univ f ∧
        ContDiff ℝ 1 f ∧
        {x : H | IsMinOn f Set.univ x}.Nonempty ∧
        ∀ s : Set H, Bornology.IsBounded s → ∃ K : NNReal, LipschitzOnWith K (gradient f) s) := by
  rfl

/-- Characterization of `IsAdmissibleObjective`. -/
@[simp, grind =]
theorem isAdmissibleObjective_iff {f : H → ℝ} :
    IsAdmissibleObjective f ↔
      ConvexOn ℝ Set.univ f ∧
        ContDiff ℝ 1 f ∧
        {x : H | IsMinOn f Set.univ x}.Nonempty ∧
        ∀ s : Set H, Bornology.IsBounded s → ∃ K : NNReal, LipschitzOnWith K (gradient f) s :=
  Iff.rfl

/-- An admissible objective is globally convex. -/
theorem IsAdmissibleObjective.convexOn {f : H → ℝ} (hf : IsAdmissibleObjective f) :
    ConvexOn ℝ Set.univ f :=
  hf.1

/-- An admissible objective is continuously differentiable ($C^1$). -/
theorem IsAdmissibleObjective.contDiff {f : H → ℝ} (hf : IsAdmissibleObjective f) :
    ContDiff ℝ 1 f :=
  hf.2.1

/-- An admissible objective is continuous. -/
theorem IsAdmissibleObjective.continuous {f : H → ℝ} (hf : IsAdmissibleObjective f) :
    Continuous f :=
  hf.contDiff.continuous

/-- An admissible objective is everywhere Fréchet differentiable. -/
theorem IsAdmissibleObjective.differentiable {f : H → ℝ} (hf : IsAdmissibleObjective f) :
    Differentiable ℝ f :=
  hf.contDiff.differentiable one_ne_zero

/-- At every point $x \in H$, an admissible objective admits its gradient $\nabla f(x)$. -/
theorem IsAdmissibleObjective.hasGradientAt {f : H → ℝ} (hf : IsAdmissibleObjective f) (x : H) :
    HasGradientAt f (gradient f x) x :=
  (hf.differentiable x).hasGradientAt

/-- The gradient of an admissible objective is continuous on $H$. -/
theorem IsAdmissibleObjective.continuous_gradient {f : H → ℝ} (hf : IsAdmissibleObjective f) :
    Continuous (gradient f) := by
  change Continuous (fun x ↦ (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f x))
  exact (InnerProductSpace.toDual ℝ H).symm.continuous.comp
    (hf.contDiff.continuous_fderiv one_ne_zero)

/-- An admissible objective attains its global minimum at some point of $H$. -/
theorem IsAdmissibleObjective.minimizers_nonempty {f : H → ℝ} (hf : IsAdmissibleObjective f) :
    {x : H | IsMinOn f Set.univ x}.Nonempty :=
  hf.2.2.1

/-- The gradient of an admissible objective is Lipschitz continuous on every bounded subset. -/
theorem IsAdmissibleObjective.lipschitzOnWith_gradient {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {s : Set H} (hs : Bornology.IsBounded s) :
    ∃ K : NNReal, LipschitzOnWith K (gradient f) s :=
  hf.2.2.2 s hs

/-- The range of an admissible objective is bounded below. -/
theorem IsAdmissibleObjective.bddBelow_range {f : H → ℝ} (hf : IsAdmissibleObjective f) :
    BddBelow (Set.range f) := by
  obtain ⟨x₀, hx₀⟩ := hf.minimizers_nonempty
  refine ⟨f x₀, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact hx₀ (Set.mem_univ y)

/-- The global infimum of an admissible objective is at most every function value. -/
theorem IsAdmissibleObjective.iInf_le {f : H → ℝ} (hf : IsAdmissibleObjective f) (x : H) :
    (⨅ z, f z) ≤ f x :=
  ciInf_le hf.bddBelow_range x

/-- Every function value of an admissible objective lies at or above its global infimum. -/
theorem IsAdmissibleObjective.apply_sub_iInf_nonneg {f : H → ℝ} (hf : IsAdmissibleObjective f)
    (x : H) : 0 ≤ f x - ⨅ z, f z :=
  sub_nonneg.mpr (hf.iInf_le x)

/-- A point globally minimizes an admissible objective if and only if its value equals the
global infimum $\inf_H f$. -/
theorem IsAdmissibleObjective.isMinOn_iff_eq_iInf {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {x : H} : IsMinOn f Set.univ x ↔ f x = ⨅ z, f z := by
  constructor
  · intro hmin
    exact le_antisymm (le_ciInf fun y ↦ hmin (Set.mem_univ y)) (hf.iInf_le x)
  · intro heq
    rw [isMinOn_univ_iff]
    intro y
    rw [heq]
    exact hf.iInf_le y

/-- First-order convexity (subgradient) inequality for an admissible objective:
$f(x) + \langle \nabla f(x), y - x \rangle \le f(y)$. -/
theorem IsAdmissibleObjective.subgradient_ineq {f : H → ℝ} (hf : IsAdmissibleObjective f)
    (x y : H) : f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y := by
  have h := hf.convexOn.inner_gradient_sub_le (hf.differentiable x) y
  linarith

/-- Monotonicity of the gradient of an admissible objective:
$0 \le \langle \nabla f(x) - \nabla f(y), x - y \rangle$. -/
theorem IsAdmissibleObjective.monotone_gradient {f : H → ℝ} (hf : IsAdmissibleObjective f)
    (x y : H) : 0 ≤ ⟪gradient f x - gradient f y, x - y⟫_ℝ := by
  have h1 := hf.subgradient_ineq x y
  have h2 := hf.subgradient_ineq y x
  have hneg : ⟪gradient f x, y - x⟫_ℝ = -⟪gradient f x, x - y⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  rw [inner_sub_left]
  linarith

/-- First-order global optimality condition for an admissible objective: $x$ is a global minimizer
if and only if $\nabla f(x) = 0$. -/
theorem IsAdmissibleObjective.isMinOn_iff_gradient_eq_zero {f : H → ℝ}
    (hf : IsAdmissibleObjective f) {x : H} :
    IsMinOn f Set.univ x ↔ gradient f x = 0 := by
  constructor
  · intro hmin
    have hloc : IsLocalMin f x := hmin.isLocalMin Filter.univ_mem
    have hfderiv : fderiv ℝ f x = 0 := hloc.fderiv_eq_zero
    change (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f x) = 0
    rw [hfderiv, map_zero]
  · intro hgrad
    rw [isMinOn_univ_iff]
    intro y
    have h := hf.subgradient_ineq x y
    rw [hgrad, inner_zero_left, add_zero] at h
    exact h

/-- For an admissible objective $f$, the extended-real subdifferential of $z \mapsto (f(z) :
\overline{\mathbb{R}})$ at $y$ is the singleton $\{\nabla f(y)\}$. -/
theorem IsAdmissibleObjective.mem_subdifferential_iff {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {y v : H} :
    v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y ↔ v = gradient f y := by
  constructor
  · intro hv
    have hd : DifferentiableAt ℝ (fun z ↦ ((f z : EReal)).toReal) y := by
      simpa only [EReal.toReal_coe] using hf.differentiable y
    have hgrad := TauCeti.gradient_toReal_eq_of_mem_subdifferential hv
      (Filter.Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) hd
    simpa only [EReal.toReal_coe] using hgrad.symm
  · rintro rfl
    have hepi : Convex ℝ {p : H × ℝ | (f p.1 : EReal) ≤ p.2} := by
      simpa only [Set.mem_univ, ite_true] using
        TauCeti.convexOn_iff_convex_epigraph_ite.1 hf.convexOn
    have hd : DifferentiableAt ℝ (fun z ↦ ((f z : EReal)).toReal) y := by
      simpa only [EReal.toReal_coe] using hf.differentiable y
    have hmem := TauCeti.gradient_toReal_mem_subdifferential hepi
      (fun z ↦ EReal.coe_ne_bot (f z)) (EReal.coe_ne_top (f y)) hd
    simpa only [EReal.toReal_coe] using hmem

/-- An admissible objective is bounded above on every bounded subset of $H$. -/
theorem IsAdmissibleObjective.bddAbove_image_of_isBounded {f : H → ℝ}
    (hf : IsAdmissibleObjective f) {s : Set H} (hs : Bornology.IsBounded s) :
    BddAbove (f '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp only [image_empty, bddAbove_empty]
  obtain ⟨K, hK⟩ := hf.lipschitzOnWith_gradient hs
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hs
  set R : ℝ := max 0 C + ‖x₀‖
  have hR_nonneg : 0 ≤ R := by positivity
  refine ⟨f x₀ + ((K : ℝ) * R + ‖gradient f x₀‖) * R, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hdist : ‖y - x₀‖ ≤ R := by
    have hyC : ‖y‖ ≤ C := hC y hy
    have htri : ‖y - x₀‖ ≤ ‖y‖ + ‖x₀‖ := norm_sub_le y x₀
    have hCmax : C ≤ max 0 C := le_max_right 0 C
    linarith
  have hlip : ‖gradient f y - gradient f x₀‖ ≤ (K : ℝ) * ‖y - x₀‖ := by
    have := hK.dist_le_mul y hy x₀ hx₀
    simpa only [dist_eq_norm] using this
  have hgrad_le : ‖gradient f y‖ ≤ (K : ℝ) * R + ‖gradient f x₀‖ := by
    have htri : ‖gradient f y‖ ≤ ‖gradient f y - gradient f x₀‖ + ‖gradient f x₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (gradient f y - gradient f x₀) (gradient f x₀)
    have hmul : (K : ℝ) * ‖y - x₀‖ ≤ (K : ℝ) * R :=
      mul_le_mul_of_nonneg_left hdist K.coe_nonneg
    linarith
  have hsub := hf.subgradient_ineq y x₀
  have hinner : ⟪gradient f y, y - x₀⟫_ℝ ≤ ‖gradient f y‖ * ‖y - x₀‖ :=
    real_inner_le_norm (gradient f y) (y - x₀)
  have hneg : ⟪gradient f y, x₀ - y⟫_ℝ = -⟪gradient f y, y - x₀⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  have hprod : ‖gradient f y‖ * ‖y - x₀‖ ≤ ((K : ℝ) * R + ‖gradient f x₀‖) * R :=
    mul_le_mul hgrad_le hdist (norm_nonneg _) (by positivity)
  linarith

/-- Weak sequential lower semicontinuity of an admissible objective: if $x_n \rightharpoonup x^*$
weakly in $H$, then $f(x^*) \le \liminf_{n \to \infty} f(x_n)$. -/
theorem IsAdmissibleObjective.weakly_lowerSemicontinuous {f : H → ℝ}
    (hf : IsAdmissibleObjective f) {x : ℕ → H} {xStar : H}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xStar))) :
    f xStar ≤ liminf (fun n ↦ f (x n)) atTop := by
  have hbdd : Bornology.IsBounded (Set.range x) := hx.isBounded_range_of_toWeakSpace
  obtain ⟨M, hM⟩ := hf.bddAbove_image_of_isBounded hbdd
  have hfx_le : ∀ n : ℕ, f (x n) ≤ M := fun n ↦ hM ⟨x n, Set.mem_range_self n, rfl⟩
  have heval : Tendsto (fun n ↦ ⟪gradient f xStar, x n⟫_ℝ) atTop
      (𝓝 ⟪gradient f xStar, xStar⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx) (innerSL ℝ (gradient f xStar))
  have haff :
      Tendsto (fun n ↦ f xStar + ⟪gradient f xStar, x n - xStar⟫_ℝ) atTop (𝓝 (f xStar)) := by
    have hsub := heval.sub_const ⟪gradient f xStar, xStar⟫_ℝ
    rw [sub_self] at hsub
    have hadd := hsub.const_add (f xStar)
    rw [add_zero] at hadd
    refine hadd.congr fun n ↦ ?_
    rw [inner_sub_right]
  have hliminf_eq : liminf (fun n ↦ f xStar + ⟪gradient f xStar, x n - xStar⟫_ℝ) atTop = f xStar :=
    haff.liminf_eq
  have hbdd_aff : IsBoundedUnder (· ≥ ·) atTop
      (fun n ↦ f xStar + ⟪gradient f xStar, x n - xStar⟫_ℝ) :=
    haff.isBoundedUnder_ge
  have hcobdd_fx : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ f (x n)) :=
    isCoboundedUnder_ge_of_le atTop hfx_le
  have hle : liminf (fun n ↦ f xStar + ⟪gradient f xStar, x n - xStar⟫_ℝ) atTop ≤
      liminf (fun n ↦ f (x n)) atTop :=
    liminf_le_liminf (Eventually.of_forall fun n ↦ hf.subgradient_ineq xStar (x n))
      hbdd_aff hcobdd_fx
  linarith

/-- If a sequence $x_n$ converges weakly to $x^*$ and satisfies $f(x_n) \to \inf_H f$, then
$x^*$ is a global minimizer of the admissible objective $f$. -/
theorem IsAdmissibleObjective.mem_minimizers_of_tendsto_toWeakSpace_of_tendsto_iInf
    {f : H → ℝ} (hf : IsAdmissibleObjective f) {x : ℕ → H} {xStar : H}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xStar)))
    (hval : Tendsto (fun n ↦ f (x n)) atTop (𝓝 (⨅ z, f z))) :
    IsMinOn f Set.univ xStar := by
  have hlsc := hf.weakly_lowerSemicontinuous hx
  rw [hval.liminf_eq] at hlsc
  exact hf.isMinOn_iff_eq_iInf.mpr (le_antisymm hlsc (hf.iInf_le xStar))

/-! ### Concrete quadratic witnesses for `IsAdmissibleObjective` -/

/-- The half squared norm $x \mapsto \frac{1}{2} \|x\|^2$ has gradient $x$ at every $x \in H$. -/
theorem hasGradientAt_half_norm_sq (x : H) :
    HasGradientAt (fun y : H ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hnorm : HasFDerivAt (fun y : H ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
    have hdiff : DifferentiableAt ℝ (fun y : H ↦ ‖y‖ ^ 2) x := by
      have heq : (fun y : H ↦ ‖y‖ ^ 2) = (fun y : H ↦ ⟪y, y⟫_ℝ) :=
        funext fun y ↦ (real_inner_self_eq_norm_sq y).symm
      rw [heq]
      exact differentiableAt_id.inner ℝ differentiableAt_id
    simpa only [fderiv_norm_sq_apply] using hdiff.hasFDerivAt
  have hscaled := hnorm.const_mul (1 / 2 : ℝ)
  convert hscaled using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, smul_eq_mul]
  ring

/-- The gradient of $x \mapsto \frac{1}{2} \|x\|^2$ is the identity map on $H$. -/
theorem gradient_half_norm_sq :
    gradient (fun y : H ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) = id :=
  gradient_eq hasGradientAt_half_norm_sq

end AdmissibleObjective

section MinimizersHalfNormSq

variable {H : Type*} [NormedAddCommGroup H]

/-- The global minimizer set of $x \mapsto \frac{1}{2} \|x\|^2$ is $\{0\}$. -/
theorem minimizers_half_norm_sq :
    {x : H | IsMinOn (fun y : H ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) Set.univ x} = {0} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isMinOn_univ_iff]
  constructor
  · intro hmin
    have h0 := hmin 0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h0
    have hsq : ‖x‖ ^ 2 ≤ 0 := by linarith
    exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg x])
  · rintro rfl y
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity

end MinimizersHalfNormSq

section AdmissibleObjectiveWitnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Positive intended-domain witness: $x \mapsto \frac{1}{2} \|x\|^2$ satisfies
`IsAdmissibleObjective` on any real Hilbert space $H$. -/
theorem isAdmissibleObjective_half_norm_sq :
    IsAdmissibleObjective (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
          a * b * (‖x‖ - ‖y‖) ^ 2 := by
        linear_combination (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * hab.symm
      nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]
    linarith
  · have heq : (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) = fun x : H ↦ (1 / 2 : ℝ) * ⟪x, x⟫_ℝ :=
      funext fun x ↦ by rw [real_inner_self_eq_norm_sq]
    rw [heq]
    exact (contDiff_const.mul (contDiff_id.inner ℝ contDiff_id))
  · rw [minimizers_half_norm_sq]
    exact Set.singleton_nonempty 0
  · intro s _
    rw [gradient_half_norm_sq]
    exact ⟨1, LipschitzWith.id.lipschitzOnWith⟩

/-- Negative witness: on any nontrivial real Hilbert space $H$, $x \mapsto -\|x\|^2$ does not
satisfy `IsAdmissibleObjective`. -/
theorem not_isAdmissibleObjective_neg_norm_sq [Nontrivial H] :
    ¬ IsAdmissibleObjective (fun x : H ↦ -(‖x‖ ^ 2)) := by
  intro hf
  obtain ⟨x₀, hx₀⟩ := hf.minimizers_nonempty
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set c : ℝ := ‖x₀‖ + 1
  have hc_pos : 0 < c := by positivity
  set y : H := (c / ‖v‖) • v
  have hy_norm : ‖y‖ = c := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hc_pos.le hv_pos.le),
      div_mul_cancel₀ c hv_pos.ne']
  have hle : -(‖x₀‖ ^ 2) ≤ -(‖y‖ ^ 2) := hx₀ (Set.mem_univ y)
  rw [hy_norm] at hle
  have hlt : ‖x₀‖ ^ 2 < c ^ 2 := by
    dsimp only [c]
    nlinarith [norm_nonneg x₀]
  linarith

end AdmissibleObjectiveWitnesses

/-! ### Proximal operator for smooth convex objectives -/

section ProximalOperatorDef

variable {H : Type*} [PseudoEMetricSpace H]

/-- The proximal operator $\mathrm{prox}_{\lambda f}(x) = \mathrm{argmin}_{y \in H}
\{ f(y) + \frac{1}{2\lambda} \|y - x\|^2 \}$ for $\lambda > 0$, realized via
`VariationalAnalysis.proximalOp` on the extended-real lift `fun z ↦ (f z : EReal)`. -/
noncomputable def proxOp (f : H → ℝ) (lam : ℝ) (x : H) : H :=
  VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) lam.toNNReal x

/-- Definitional unfolding of `proxOp`. -/
theorem proxOp_def (f : H → ℝ) (lam : ℝ) (x : H) :
    proxOp f lam x = VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) lam.toNNReal x := by
  rfl

end ProximalOperatorDef

section ProximalOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma convex_epigraph_coe {f : H → ℝ} (hf : IsAdmissibleObjective f) :
    Convex ℝ {q : H × ℝ | (f q.1 : EReal) ≤ q.2} := by
  simpa only [Set.mem_univ, ite_true] using
    TauCeti.convexOn_iff_convex_epigraph_ite.1 hf.convexOn

private lemma lowerSemicontinuous_coe {f : H → ℝ} (hf : IsAdmissibleObjective f) :
    LowerSemicontinuous (fun z ↦ (f z : EReal)) :=
  (continuous_coe_real_ereal.comp hf.continuous).lowerSemicontinuous

/-- Implicit Euler–Lagrange characterization of `proxOp`: for an admissible objective $f$ and
$\lambda > 0$, $y = \mathrm{prox}_{\lambda f}(x)$ if and only if
$y - x + \lambda \nabla f(y) = 0$. -/
theorem eq_proxOp_iff {f : H → ℝ} (hf : IsAdmissibleObjective f) {lam : ℝ} (hlam : 0 < lam)
    {x y : H} :
    y = proxOp f lam x ↔ y - x + lam • gradient f y = 0 := by
  rw [proxOp_def,
    VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
      (⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩ :
        VariationalAnalysis.IsProperPotential (fun z ↦ (f z : EReal)))
      (convex_epigraph_coe hf) (lowerSemicontinuous_coe hf) (Real.toNNReal_pos.mpr hlam),
    Real.coe_toNNReal lam hlam.le, hf.mem_subdifferential_iff]
  constructor
  · intro h
    have hsmul : lam • gradient f y = x - y := by
      rw [← h, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
    rw [hsmul]
    abel
  · intro h
    have hsmul : lam • gradient f y = x - y := by
      calc lam • gradient f y = (y - x + lam • gradient f y) + (x - y) := by abel
        _ = 0 + (x - y) := by rw [h]
        _ = x - y := zero_add _
    rw [← hsmul, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]

/-- Implicit optimality equation satisfied by the proximal point:
$\mathrm{prox}_{\lambda f}(x) - x + \lambda \nabla f(\mathrm{prox}_{\lambda f}(x)) = 0$. -/
theorem proxOp_spec {f : H → ℝ} (hf : IsAdmissibleObjective f) {lam : ℝ} (hlam : 0 < lam)
    (x : H) :
    proxOp f lam x - x + lam • gradient f (proxOp f lam x) = 0 :=
  (eq_proxOp_iff hf hlam).mp rfl

/-- Explicit gradient identity at a proximal point:
$\nabla f(\mathrm{prox}_{\lambda f}(x)) = \lambda^{-1}(x - \mathrm{prox}_{\lambda f}(x))$. -/
theorem gradient_proxOp {f : H → ℝ} (hf : IsAdmissibleObjective f) {lam : ℝ} (hlam : 0 < lam)
    (x : H) :
    gradient f (proxOp f lam x) = lam⁻¹ • (x - proxOp f lam x) := by
  have hspec := proxOp_spec hf hlam x
  have hsmul : lam • gradient f (proxOp f lam x) = x - proxOp f lam x := by
    calc lam • gradient f (proxOp f lam x)
        = (proxOp f lam x - x + lam • gradient f (proxOp f lam x)) + (x - proxOp f lam x) := by
          abel
      _ = 0 + (x - proxOp f lam x) := by rw [hspec]
      _ = x - proxOp f lam x := zero_add _
  rw [← hsmul, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]

/-- Fixed-point characterization of `proxOp`: for an admissible objective $f$ and $\lambda > 0$,
$\mathrm{prox}_{\lambda f}(x) = x$ if and only if $\nabla f(x) = 0$. -/
theorem proxOp_eq_self_iff_gradient_eq_zero {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {lam : ℝ} (hlam : 0 < lam) {x : H} :
    proxOp f lam x = x ↔ gradient f x = 0 := by
  rw [eq_comm, eq_proxOp_iff hf hlam, sub_self, zero_add, smul_eq_zero]
  exact or_iff_right hlam.ne'

/-- Fixed points of `proxOp` coincide with global minimizers of an admissible objective. -/
theorem proxOp_eq_self_iff_isMinOn {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {lam : ℝ} (hlam : 0 < lam) {x : H} :
    proxOp f lam x = x ↔ IsMinOn f Set.univ x :=
  (proxOp_eq_self_iff_gradient_eq_zero hf hlam).trans hf.isMinOn_iff_gradient_eq_zero.symm

/-- Closed-form proximal operator of the half squared norm:
$\mathrm{prox}_{\lambda (\frac{1}{2} \|\cdot\|^2)}(x) = (1 + \lambda)^{-1} x$ for $\lambda > 0$. -/
theorem proxOp_half_norm_sq {lam : ℝ} (hlam : 0 < lam) (x : H) :
    proxOp (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) lam x = (1 + lam)⁻¹ • x := by
  symm
  rw [eq_proxOp_iff isAdmissibleObjective_half_norm_sq hlam, gradient_half_norm_sq, id_eq]
  have hne : (1 + lam : ℝ) ≠ 0 := by linarith
  have hcomb : (1 + lam)⁻¹ • x - x + lam • ((1 + lam)⁻¹ • x) =
      ((1 + lam)⁻¹ - 1 + lam * (1 + lam)⁻¹) • x := by
    rw [smul_smul]
    module
  rw [hcomb]
  have hcoef : (1 + lam)⁻¹ - 1 + lam * (1 + lam)⁻¹ = 0 := by
    field_simp
    ring
  rw [hcoef, zero_smul]

end ProximalOperator

/-! ### Discrete and continuous-time Opial lemmas -/

section OpialHelper

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma eq_of_tendsto_toWeakSpace_of_exists_tendsto_norm {ι : Type*} [Preorder ι]
    {S : Set H} {x : ι → H}
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l))
    {φ ψ : ℕ → ι} (hφ : Tendsto φ atTop atTop) (hψ : Tendsto ψ atTop atTop)
    {z₁ z₂ : H} (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S)
    (hlim₁ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z₁)))
    (hlim₂ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (ψ k))) atTop (𝓝 (toWeakSpace ℝ H z₂))) :
    z₁ = z₂ := by
  obtain ⟨l₁, hl₁⟩ := hlim z₁ hz₁
  obtain ⟨l₂, hl₂⟩ := hlim z₂ hz₂
  have hdiff : Tendsto (fun t ↦ ‖x t - z₁‖ ^ 2 - ‖x t - z₂‖ ^ 2) atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    (hl₁.pow 2).sub (hl₂.pow 2)
  have hid (w : H) : ‖w - z₁‖ ^ 2 - ‖w - z₂‖ ^ 2 =
      ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, w⟫_ℝ := by
    rw [norm_sub_sq_real w z₁, norm_sub_sq_real w z₂]
    have hinner : ⟪w, z₁⟫_ℝ - ⟪w, z₂⟫_ℝ = ⟪z₁ - z₂, w⟫_ℝ := by
      rw [← inner_sub_right, real_inner_comm]
    linarith
  have hφ_diff : Tendsto (fun k ↦ ‖x (φ k) - z₁‖ ^ 2 - ‖x (φ k) - z₂‖ ^ 2)
      atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    hdiff.comp hφ
  have hψ_diff : Tendsto (fun k ↦ ‖x (ψ k) - z₁‖ ^ 2 - ‖x (ψ k) - z₂‖ ^ 2)
      atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    hdiff.comp hψ
  have hφ_inner : Tendsto (fun k ↦ ⟪z₁ - z₂, x (φ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₁⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (z₁ - z₂))
  have hψ_inner : Tendsto (fun k ↦ ⟪z₁ - z₂, x (ψ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₂⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (z₁ - z₂))
  have hφ_rhs : Tendsto (fun k ↦ ‖x (φ k) - z₁‖ ^ 2 - ‖x (φ k) - z₂‖ ^ 2)
      atTop (𝓝 (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ)) :=
    (tendsto_const_nhds.sub (hφ_inner.const_mul 2)).congr fun k ↦ (hid (x (φ k))).symm
  have hψ_rhs : Tendsto (fun k ↦ ‖x (ψ k) - z₁‖ ^ 2 - ‖x (ψ k) - z₂‖ ^ 2)
      atTop (𝓝 (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ)) :=
    (tendsto_const_nhds.sub (hψ_inner.const_mul 2)).congr fun k ↦ (hid (x (ψ k))).symm
  have heq₁ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ :=
    tendsto_nhds_unique hφ_diff hφ_rhs
  have heq₂ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ :=
    tendsto_nhds_unique hψ_diff hψ_rhs
  have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by
    rw [inner_sub_right]
    linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

end OpialHelper

section Opial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Discrete Opial's lemma (unique limit form): in a complete real inner product space $H$, if
$S \subseteq H$ is nonempty, $\lim_{k \to \infty} \|x_k - z\|$ exists for every $z \in S$, and
every weak sequential cluster point of $(x_k)$ belongs to $S$, then $(x_k)$ converges weakly to
a unique limit $x^* \in S$. -/
theorem opial_discrete_unique {S : Set H} {x : ℕ → H} (hS : S.Nonempty)
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k - z‖) atTop (𝓝 l))
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S) :
    ∃! xStar : H, xStar ∈ S ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨z₀, hz₀⟩ := hS
  obtain ⟨l₀, hl₀⟩ := hlim z₀ hz₀
  have hbdd : Bornology.IsBounded (Set.range x) := by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hl₀)
    refine isBounded_iff_forall_norm_le.mpr ⟨M + ‖z₀‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hk : ‖x k - z₀‖ ≤ M := by
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hM (‖x k - z₀‖) (Set.mem_range_self k)
    have htri : ‖x k‖ ≤ ‖x k - z₀‖ + ‖z₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x k - z₀) z₀
    linarith
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨xStar, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun k ↦ Set.mem_range_self k
  have hxStar_mem : xStar ∈ S := hcluster φ₀ hφ₀ xStar hlim₀
  have hfull : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z, τ, hτ, hlim_z⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ x (ν (σ k))) fun k ↦ Set.mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hz_mem : z ∈ S := hcluster (fun k ↦ ν (σ (τ k))) hψ z hlim_z
    have hz_eq : z = xStar :=
      eq_of_tendsto_toWeakSpace_of_exists_tendsto_norm hlim hψ.tendsto_atTop hφ₀.tendsto_atTop
        hz_mem hxStar_mem hlim_z hlim₀
    exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩
  refine ⟨xStar, ⟨hxStar_mem, hfull⟩, ?_⟩
  rintro y ⟨-, hy_lim⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy_lim hfull)

/-- Discrete Opial's lemma: in a complete real inner product space $H$, if $S \subseteq H$ is
nonempty, $\lim_{k \to \infty} \|x_k - z\|$ exists for every $z \in S$, and every weak
sequential cluster point of $(x_k)$ belongs to $S$, then $(x_k)$ converges weakly to a point
$x^* \in S$. -/
theorem opial_discrete {S : Set H} {x : ℕ → H} (hS : S.Nonempty)
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k - z‖) atTop (𝓝 l))
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S) :
    ∃ xStar ∈ S, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨xStar, ⟨hxStar, hfull⟩, -⟩ := opial_discrete_unique hS hlim hcluster
  exact ⟨xStar, hxStar, hfull⟩

/-- Continuous-time Opial's lemma (unique limit form): in a complete real inner product space $H$,
if $S \subseteq H$ is nonempty, $\lim_{t \to +\infty} \|x(t) - z\|$ exists for every $z \in S$,
and every weak sequential limit along diverging sequences $s_k \to +\infty$ belongs to $S$, then
$x(t)$ converges weakly as $t \to +\infty$ to a unique limit $x^* \in S$. -/
theorem opial_continuous_unique {S : Set H} {x : ℝ → H} (hS : S.Nonempty)
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l))
    (hcluster : ∀ s : ℕ → ℝ, Tendsto s atTop atTop → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (s k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S) :
    ∃! xStar : H, xStar ∈ S ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨z₀, hz₀⟩ := hS
  obtain ⟨l₀, hl₀⟩ := hlim z₀ hz₀
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp hl₀).2 (l₀ + 1) (by linarith))
  set K : Set H := x '' Set.Ici T₀
  have hbdd : Bornology.IsBounded K := by
    refine isBounded_iff_forall_norm_le.mpr ⟨l₀ + 1 + ‖z₀‖, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hlt : ‖x t - z₀‖ < l₀ + 1 := hT₀ t ht
    have htri : ‖x t‖ ≤ ‖x t - z₀‖ + ‖z₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x t - z₀) z₀
    linarith
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' K)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  let s₀ : ℕ → ℝ := fun k ↦ T₀ + (k : ℝ)
  have hs₀_top : Tendsto s₀ atTop atTop :=
    tendsto_atTop_add_const_left atTop T₀ tendsto_natCast_atTop_atTop
  obtain ⟨xStar, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp (u := fun k ↦ x (s₀ k))
      fun k ↦ ⟨s₀ k, le_add_of_nonneg_right (Nat.cast_nonneg k), rfl⟩
  have hψ₀_top : Tendsto (fun k ↦ s₀ (φ₀ k)) atTop atTop := hs₀_top.comp hφ₀.tendsto_atTop
  have hxStar_mem : xStar ∈ S := hcluster (fun k ↦ s₀ (φ₀ k)) hψ₀_top xStar hlim₀
  have hfull : Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro ℓ
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    choose s hs_ge hs_dist using fun k : ℕ ↦ hbad (max T₀ (k : ℝ))
    have hs_T₀ : ∀ k : ℕ, T₀ ≤ s k := fun k ↦ (le_max_left T₀ (k : ℝ)).trans (hs_ge k)
    have hs_top : Tendsto s atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (le_max_right T₀ (k : ℝ)).trans (hs_ge k))
        tendsto_natCast_atTop_atTop
    obtain ⟨z, φ, hφ, hlim_z⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp (u := fun k ↦ x (s k))
        fun k ↦ ⟨s k, hs_T₀ k, rfl⟩
    have hψ_top : Tendsto (fun k ↦ s (φ k)) atTop atTop := hs_top.comp hφ.tendsto_atTop
    have hz_mem : z ∈ S := hcluster (fun k ↦ s (φ k)) hψ_top z hlim_z
    have hz_eq : z = xStar :=
      eq_of_tendsto_toWeakSpace_of_exists_tendsto_norm hlim hψ_top hψ₀_top
        hz_mem hxStar_mem hlim_z hlim₀
    have hℓ_lim : Tendsto (fun k ↦ ℓ (x (s (φ k)))) atTop (𝓝 (ℓ xStar)) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hz_eq ▸ hlim_z)) ℓ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hℓ_lim ε hε
    linarith [hN N le_rfl, hs_dist (φ N)]
  refine ⟨xStar, ⟨hxStar_mem, hfull⟩, ?_⟩
  rintro y ⟨-, hy_lim⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy_lim hfull)

/-- Continuous-time Opial's lemma: in a complete real inner product space $H$, if $S \subseteq H$
is nonempty, $\lim_{t \to +\infty} \|x(t) - z\|$ exists for every $z \in S$, and every weak
sequential limit along diverging sequences $s_k \to +\infty$ belongs to $S$, then $x(t)$
converges weakly as $t \to +\infty$ to a point $x^* \in S$. -/
theorem opial_continuous {S : Set H} {x : ℝ → H} (hS : S.Nonempty)
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l))
    (hcluster : ∀ s : ℕ → ℝ, Tendsto s atTop atTop → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (s k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S) :
    ∃ xStar ∈ S, Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨xStar, ⟨hxStar, hfull⟩, -⟩ := opial_continuous_unique hS hlim hcluster
  exact ⟨xStar, hxStar, hfull⟩

end Opial

/-! ### Continuous steepest descent and perturbed steepest descent predicates -/

section SteepestDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Solution trajectory $z : [t_0, +\infty) \to H$ of the perturbed continuous steepest descent
system $\dot{z}(t) + \nabla f(z(t)) = g(t)$ on $[t_0, +\infty)$. -/
def IsPerturbedSteepestDescent (f : H → ℝ) (g : ℝ → H) (t₀ : ℝ) (z : ℝ → H) : Prop :=
  ∀ t ≥ t₀, HasDerivWithinAt z (g t - gradient f (z t)) (Set.Ici t₀) t

/-- Definitional unfolding of `IsPerturbedSteepestDescent`. -/
theorem isPerturbedSteepestDescent_def (f : H → ℝ) (g : ℝ → H) (t₀ : ℝ) (z : ℝ → H) :
    IsPerturbedSteepestDescent f g t₀ z =
      ∀ t ≥ t₀, HasDerivWithinAt z (g t - gradient f (z t)) (Set.Ici t₀) t := by
  rfl

/-- Characterization of `IsPerturbedSteepestDescent`. -/
@[simp, grind =]
theorem isPerturbedSteepestDescent_iff {f : H → ℝ} {g : ℝ → H} {t₀ : ℝ} {z : ℝ → H} :
    IsPerturbedSteepestDescent f g t₀ z ↔
      ∀ t ≥ t₀, HasDerivWithinAt z (g t - gradient f (z t)) (Set.Ici t₀) t :=
  Iff.rfl

/-- Derivative within $[t_0, +\infty)$ along a perturbed steepest descent trajectory. -/
theorem IsPerturbedSteepestDescent.hasDerivWithinAt {f : H → ℝ} {g : ℝ → H} {t₀ : ℝ} {z : ℝ → H}
    (hz : IsPerturbedSteepestDescent f g t₀ z) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt z (g t - gradient f (z t)) (Set.Ici t₀) t :=
  hz t ht

/-- Two-sided derivative at interior times $t > t_0$ along a perturbed steepest descent
trajectory. -/
theorem IsPerturbedSteepestDescent.hasDerivAt {f : H → ℝ} {g : ℝ → H} {t₀ : ℝ} {z : ℝ → H}
    (hz : IsPerturbedSteepestDescent f g t₀ z) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt z (g t - gradient f (z t)) t :=
  (hz t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Formula for `derivWithin` on $[t_0, +\infty)$ along a perturbed steepest descent trajectory. -/
theorem IsPerturbedSteepestDescent.derivWithin_eq {f : H → ℝ} {g : ℝ → H} {t₀ : ℝ} {z : ℝ → H}
    (hz : IsPerturbedSteepestDescent f g t₀ z) {t : ℝ} (ht : t₀ ≤ t) :
    derivWithin z (Set.Ici t₀) t = g t - gradient f (z t) :=
  (hz t ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)

/-- Formula for `deriv` at interior times $t > t_0$ along a perturbed steepest descent
trajectory. -/
theorem IsPerturbedSteepestDescent.deriv_eq {f : H → ℝ} {g : ℝ → H} {t₀ : ℝ} {z : ℝ → H}
    (hz : IsPerturbedSteepestDescent f g t₀ z) {t : ℝ} (ht : t₀ < t) :
    deriv z t = g t - gradient f (z t) :=
  (hz.hasDerivAt ht).deriv

/-- Every perturbed steepest descent trajectory is continuous on $[t_0, +\infty)$. -/
theorem IsPerturbedSteepestDescent.continuousOn {f : H → ℝ} {g : ℝ → H} {t₀ : ℝ} {z : ℝ → H}
    (hz : IsPerturbedSteepestDescent f g t₀ z) :
    ContinuousOn z (Set.Ici t₀) :=
  fun t ht ↦ (hz t ht).continuousWithinAt

/-- Under an admissible objective $f$ and continuous perturbation $g$, a perturbed steepest
descent trajectory is of class $C^1$ on $[t_0, +\infty)$. -/
theorem IsPerturbedSteepestDescent.contDiffOn {f : H → ℝ} {g : ℝ → H} {t₀ : ℝ} {z : ℝ → H}
    (hz : IsPerturbedSteepestDescent f g t₀ z) (hf : IsAdmissibleObjective f)
    (hg : ContinuousOn g (Set.Ici t₀)) :
    ContDiffOn ℝ 1 z (Set.Ici t₀) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici t₀)]
  refine ⟨fun t ht ↦ (hz t ht).differentiableWithinAt, ?_⟩
  have hcont : ContinuousOn (fun t ↦ g t - gradient f (z t)) (Set.Ici t₀) :=
    hg.sub (hf.continuous_gradient.comp_continuousOn hz.continuousOn)
  exact hcont.congr fun t ht ↦ hz.derivWithin_eq ht

/-- Solution trajectory $z : [t_0, +\infty) \to H$ of the continuous steepest descent system
$\dot{z}(t) + \nabla f(z(t)) = 0$ on $[t_0, +\infty)$. -/
def IsSteepestDescent (f : H → ℝ) (t₀ : ℝ) (z : ℝ → H) : Prop :=
  ∀ t ≥ t₀, HasDerivWithinAt z (-gradient f (z t)) (Set.Ici t₀) t

/-- Definitional unfolding of `IsSteepestDescent`. -/
theorem isSteepestDescent_def (f : H → ℝ) (t₀ : ℝ) (z : ℝ → H) :
    IsSteepestDescent f t₀ z =
      ∀ t ≥ t₀, HasDerivWithinAt z (-gradient f (z t)) (Set.Ici t₀) t := by
  rfl

/-- Characterization of `IsSteepestDescent`. -/
@[simp, grind =]
theorem isSteepestDescent_iff {f : H → ℝ} {t₀ : ℝ} {z : ℝ → H} :
    IsSteepestDescent f t₀ z ↔
      ∀ t ≥ t₀, HasDerivWithinAt z (-gradient f (z t)) (Set.Ici t₀) t :=
  Iff.rfl

/-- Unperturbed steepest descent coincides with perturbed steepest descent with $g \equiv 0$. -/
theorem isPerturbedSteepestDescent_zero_iff {f : H → ℝ} {t₀ : ℝ} {z : ℝ → H} :
    IsPerturbedSteepestDescent f 0 t₀ z ↔ IsSteepestDescent f t₀ z := by
  simp only [isPerturbedSteepestDescent_iff, isSteepestDescent_iff, Pi.zero_apply, zero_sub]

/-- Every unperturbed steepest descent trajectory solves the perturbed system with $g \equiv 0$. -/
theorem IsSteepestDescent.isPerturbedSteepestDescent {f : H → ℝ} {t₀ : ℝ} {z : ℝ → H}
    (hz : IsSteepestDescent f t₀ z) :
    IsPerturbedSteepestDescent f 0 t₀ z :=
  isPerturbedSteepestDescent_zero_iff.mpr hz

/-- Derivative within $[t_0, +\infty)$ along an unperturbed steepest descent trajectory. -/
theorem IsSteepestDescent.hasDerivWithinAt {f : H → ℝ} {t₀ : ℝ} {z : ℝ → H}
    (hz : IsSteepestDescent f t₀ z) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt z (-gradient f (z t)) (Set.Ici t₀) t :=
  hz t ht

/-- Two-sided derivative at interior times $t > t_0$ along an unperturbed steepest descent
trajectory. -/
theorem IsSteepestDescent.hasDerivAt {f : H → ℝ} {t₀ : ℝ} {z : ℝ → H}
    (hz : IsSteepestDescent f t₀ z) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt z (-gradient f (z t)) t :=
  (hz t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Formula for `derivWithin` on $[t_0, +\infty)$ along an unperturbed steepest descent
trajectory. -/
theorem IsSteepestDescent.derivWithin_eq {f : H → ℝ} {t₀ : ℝ} {z : ℝ → H}
    (hz : IsSteepestDescent f t₀ z) {t : ℝ} (ht : t₀ ≤ t) :
    derivWithin z (Set.Ici t₀) t = -gradient f (z t) :=
  (hz t ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)

/-- Formula for `deriv` at interior times $t > t_0$ along an unperturbed steepest descent
trajectory. -/
theorem IsSteepestDescent.deriv_eq {f : H → ℝ} {t₀ : ℝ} {z : ℝ → H}
    (hz : IsSteepestDescent f t₀ z) {t : ℝ} (ht : t₀ < t) :
    deriv z t = -gradient f (z t) :=
  (hz.hasDerivAt ht).deriv

/-- Every unperturbed steepest descent trajectory is continuous on $[t_0, +\infty)$. -/
theorem IsSteepestDescent.continuousOn {f : H → ℝ} {t₀ : ℝ} {z : ℝ → H}
    (hz : IsSteepestDescent f t₀ z) :
    ContinuousOn z (Set.Ici t₀) :=
  fun t ht ↦ (hz t ht).continuousWithinAt

/-- Under an admissible objective $f$, every unperturbed steepest descent trajectory is of class
$C^1$ on $[t_0, +\infty)$. -/
theorem IsSteepestDescent.contDiffOn {f : H → ℝ} {t₀ : ℝ} {z : ℝ → H}
    (hz : IsSteepestDescent f t₀ z) (hf : IsAdmissibleObjective f) :
    ContDiffOn ℝ 1 z (Set.Ici t₀) :=
  hz.isPerturbedSteepestDescent.contDiffOn hf continuousOn_const

/-- Intended-domain witness for `IsSteepestDescent`: $z(t) = e^{-t} z_0$ solves the continuous
steepest descent equation for $f(x) = \frac{1}{2}\|x\|^2$ on $[t_0, +\infty)$. -/
theorem isSteepestDescent_half_norm_sq_exp (t₀ : ℝ) (z₀ : H) :
    IsSteepestDescent (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) t₀ (fun t ↦ Real.exp (-t) • z₀) := by
  intro t _
  rw [gradient_half_norm_sq, id_eq]
  have hscalar : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa only [id_eq, mul_neg_one] using (hasDerivAt_id t).fun_neg.exp
  have hvec : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) • z₀) (-(Real.exp (-t) • z₀)) t := by
    simpa only [neg_smul] using hscalar.smul_const z₀
  exact hvec.hasDerivWithinAt

end SteepestDescent

/-! ### Closed-loop time scale predicate and derivative identity -/

section ClosedLoopTimeScale

/-- Closed-loop time scale relation on $[t_0, +\infty)$ with parameter $q > 0$: $\lambda$ is
continuous and strictly positive on $[t_0, +\infty)$, and
$\tau(t) = q^{-q} \left(t_0 + \int_{t_0}^{t} \lambda(r)^{1/q}\,dr\right)^q$ for every
$t \ge t_0$. -/
def IsClosedLoopTimeScale (t₀ q : ℝ) (lam τ : ℝ → ℝ) : Prop :=
  ContinuousOn lam (Set.Ici t₀) ∧
    (∀ t ≥ t₀, 0 < lam t) ∧
    ∀ t ≥ t₀, τ t = (1 / q ^ q) * (t₀ + ∫ r in t₀..t, (lam r) ^ (1 / q)) ^ q

/-- Definitional unfolding of `IsClosedLoopTimeScale`. -/
theorem isClosedLoopTimeScale_def (t₀ q : ℝ) (lam τ : ℝ → ℝ) :
    IsClosedLoopTimeScale t₀ q lam τ =
      (ContinuousOn lam (Set.Ici t₀) ∧
        (∀ t ≥ t₀, 0 < lam t) ∧
        ∀ t ≥ t₀, τ t = (1 / q ^ q) * (t₀ + ∫ r in t₀..t, (lam r) ^ (1 / q)) ^ q) := by
  rfl

/-- Characterization of `IsClosedLoopTimeScale`. -/
@[simp, grind =]
theorem isClosedLoopTimeScale_iff {t₀ q : ℝ} {lam τ : ℝ → ℝ} :
    IsClosedLoopTimeScale t₀ q lam τ ↔
      ContinuousOn lam (Set.Ici t₀) ∧
        (∀ t ≥ t₀, 0 < lam t) ∧
        ∀ t ≥ t₀, τ t = (1 / q ^ q) * (t₀ + ∫ r in t₀..t, (lam r) ^ (1 / q)) ^ q :=
  Iff.rfl

/-- Continuity of the feedback weight $\lambda$ on $[t_0, +\infty)$. -/
theorem IsClosedLoopTimeScale.continuousOn_lam {t₀ q : ℝ} {lam τ : ℝ → ℝ}
    (h : IsClosedLoopTimeScale t₀ q lam τ) :
    ContinuousOn lam (Set.Ici t₀) :=
  h.1

/-- Strict positivity of the feedback weight $\lambda$ on $[t_0, +\infty)$. -/
theorem IsClosedLoopTimeScale.lam_pos {t₀ q : ℝ} {lam τ : ℝ → ℝ}
    (h : IsClosedLoopTimeScale t₀ q lam τ) {t : ℝ} (ht : t₀ ≤ t) :
    0 < lam t :=
  h.2.1 t ht

/-- Integral representation formula for $\tau(t)$ when $t \ge t_0$. -/
theorem IsClosedLoopTimeScale.apply_eq {t₀ q : ℝ} {lam τ : ℝ → ℝ}
    (h : IsClosedLoopTimeScale t₀ q lam τ) {t : ℝ} (ht : t₀ ≤ t) :
    τ t = (1 / q ^ q) * (t₀ + ∫ r in t₀..t, (lam r) ^ (1 / q)) ^ q :=
  h.2.2 t ht

private lemma IsClosedLoopTimeScale.continuousOn_integrand {t₀ q : ℝ} {lam τ : ℝ → ℝ}
    (h : IsClosedLoopTimeScale t₀ q lam τ) :
    ContinuousOn (fun r ↦ (lam r) ^ (1 / q)) (Set.Ici t₀) :=
  h.continuousOn_lam.rpow_const fun _ hr ↦ Or.inl (h.lam_pos hr).ne'

private lemma IsClosedLoopTimeScale.intervalIntegrable_integrand {t₀ q : ℝ} {lam τ : ℝ → ℝ}
    (h : IsClosedLoopTimeScale t₀ q lam τ) {a b : ℝ} (ha : t₀ ≤ a) (hb : t₀ ≤ b) :
    IntervalIntegrable (fun r ↦ (lam r) ^ (1 / q)) volume a b := by
  refine (h.continuousOn_integrand.mono ?_).intervalIntegrable
  intro r hr
  simp only [Set.mem_uIcc] at hr
  rcases hr with ⟨har, -⟩ | ⟨hbr, -⟩
  · exact ha.trans har
  · exact hb.trans hbr

private lemma IsClosedLoopTimeScale.strictMonoOn_inner {t₀ q : ℝ} {lam τ : ℝ → ℝ}
    (h : IsClosedLoopTimeScale t₀ q lam τ) :
    StrictMonoOn (fun t ↦ t₀ + ∫ r in t₀..t, (lam r) ^ (1 / q)) (Set.Ici t₀) := by
  intro a ha b hb hab
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable_integrand le_rfl ha) (h.intervalIntegrable_integrand ha hb)
  have hpos : 0 < ∫ r in a..b, (lam r) ^ (1 / q) :=
    intervalIntegral.integral_pos hab
      (h.continuousOn_integrand.mono fun r hr ↦ ha.trans hr.1)
      (fun r hr ↦ (Real.rpow_pos_of_pos (h.lam_pos (ha.trans hr.1.le)) _).le)
      ⟨a, Set.left_mem_Icc.mpr hab.le, Real.rpow_pos_of_pos (h.lam_pos ha) _⟩
  linarith

private lemma IsClosedLoopTimeScale.inner_nonneg {t₀ q : ℝ} {lam τ : ℝ → ℝ}
    (h : IsClosedLoopTimeScale t₀ q lam τ) (ht₀ : 0 ≤ t₀) {t : ℝ} (ht : t₀ ≤ t) :
    0 ≤ t₀ + ∫ r in t₀..t, (lam r) ^ (1 / q) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp only [intervalIntegral.integral_same, add_zero]
    exact ht₀
  · have hlt' := h.strictMonoOn_inner le_rfl ht hlt
    simp only [intervalIntegral.integral_same, add_zero] at hlt'
    linarith

private lemma IsClosedLoopTimeScale.inner_pos_of_gt {t₀ q : ℝ} {lam τ : ℝ → ℝ}
    (h : IsClosedLoopTimeScale t₀ q lam τ) (ht₀ : 0 ≤ t₀) {t : ℝ} (ht : t₀ < t) :
    0 < t₀ + ∫ r in t₀..t, (lam r) ^ (1 / q) := by
  have hlt' := h.strictMonoOn_inner le_rfl ht.le ht
  simp only [intervalIntegral.integral_same, add_zero] at hlt'
  linarith

private lemma IsClosedLoopTimeScale.inner_pos {t₀ q : ℝ} {lam τ : ℝ → ℝ}
    (h : IsClosedLoopTimeScale t₀ q lam τ) (ht₀ : 0 < t₀) {t : ℝ} (ht : t₀ ≤ t) :
    0 < t₀ + ∫ r in t₀..t, (lam r) ^ (1 / q) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp only [intervalIntegral.integral_same, add_zero]
    exact ht₀
  · exact h.inner_pos_of_gt ht₀.le hlt

private lemma IsClosedLoopTimeScale.hasDerivWithinAt_inner {t₀ q : ℝ} {lam τ : ℝ → ℝ}
    (h : IsClosedLoopTimeScale t₀ q lam τ) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt (fun u ↦ t₀ + ∫ r in t₀..u, (lam r) ^ (1 / q))
      ((lam t) ^ (1 / q)) (Set.Ici t₀) t := by
  have hint : IntervalIntegrable (fun r ↦ (lam r) ^ (1 / q)) volume t₀ t :=
    h.intervalIntegrable_integrand le_rfl ht
  have hI : HasDerivWithinAt (fun u ↦ ∫ r in t₀..u, (lam r) ^ (1 / q))
      ((lam t) ^ (1 / q)) (Set.Ici t₀) t := by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · have hmeas : StronglyMeasurableAtFilter (fun r ↦ (lam r) ^ (1 / q)) (𝓝[>] t₀) volume := by
        have hcontIoi := h.continuousOn_integrand.mono Set.Ioi_subset_Ici_self
        exact hcontIoi.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi t₀
      have hcont : ContinuousWithinAt (fun r ↦ (lam r) ^ (1 / q)) (Set.Ioi t₀) t₀ :=
        (h.continuousOn_integrand t₀ le_rfl).mono Set.Ioi_subset_Ici_self
      exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hcont
    · have hmeas : StronglyMeasurableAtFilter (fun r ↦ (lam r) ^ (1 / q)) (𝓝 t) volume :=
        (h.continuousOn_integrand.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter
          isOpen_Ioi t hlt
      have hcont : ContinuousAt (fun r ↦ (lam r) ^ (1 / q)) t :=
        h.continuousOn_integrand.continuousAt (Ici_mem_nhds hlt)
      exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont).hasDerivWithinAt
  simpa only [zero_add] using hI.const_add t₀

private lemma closedLoopTimeScale_deriv_algebra {q I lam_val : ℝ} (hq : 0 < q) (hI : 0 < I) :
    (1 / q ^ q) * (lam_val * q * I ^ (q - 1)) =
      ((1 / q ^ q) * I ^ q) ^ ((q - 1) / q) * lam_val := by
  have hq_ne : q ≠ 0 := hq.ne'
  have hqp : 0 < q ^ q := Real.rpow_pos_of_pos hq q
  have hIp : 0 < I ^ q := Real.rpow_pos_of_pos hI q
  have h1 : ((1 / q ^ q) * I ^ q) ^ ((q - 1) / q) =
      (1 / q ^ q) ^ ((q - 1) / q) * (I ^ q) ^ ((q - 1) / q) :=
    Real.mul_rpow (by positivity) hIp.le
  have h2 : (I ^ q) ^ ((q - 1) / q) = I ^ (q - 1) := by
    rw [← Real.rpow_mul hI.le, mul_div_cancel₀ _ hq_ne]
  have h3 : (1 / q ^ q) ^ ((q - 1) / q) = (1 / q ^ q) * q := by
    rw [one_div, ← Real.rpow_neg hq.le, ← Real.rpow_mul hq.le]
    have hexp : -q * ((q - 1) / q) = 1 - q := by field_simp; ring
    rw [hexp, sub_eq_add_neg, Real.rpow_add hq, Real.rpow_one, Real.rpow_neg hq.le]
    ring
  rw [h1, h2, h3]
  ring

/-- Initial value of the time scale function: $\tau(t_0) = (t_0 / q)^q$ for $t_0 \ge 0$ and
$q > 0$. -/
theorem IsClosedLoopTimeScale.eval_t0 {t₀ q : ℝ} {lam τ : ℝ → ℝ}
    (h : IsClosedLoopTimeScale t₀ q lam τ) (ht₀ : 0 ≤ t₀) (hq : 0 < q) :
    τ t₀ = (t₀ / q) ^ q := by
  rw [h.apply_eq le_rfl, intervalIntegral.integral_same, add_zero, Real.div_rpow ht₀ hq.le]
  ring

/-- Strict positivity of $\tau(t)$ on the open half-line $(t_0, +\infty)$ for $t_0 \ge 0$ and
$q > 0$. -/
theorem IsClosedLoopTimeScale.pos_of_gt {t₀ q : ℝ} {lam τ : ℝ → ℝ}
    (h : IsClosedLoopTimeScale t₀ q lam τ) (ht₀ : 0 ≤ t₀) (hq : 0 < q) {t : ℝ} (ht : t₀ < t) :
    0 < τ t := by
  rw [h.apply_eq ht.le]
  have hq_pos : 0 < q ^ q := Real.rpow_pos_of_pos hq q
  have hI_pos : 0 < (t₀ + ∫ r in t₀..t, (lam r) ^ (1 / q)) ^ q :=
    Real.rpow_pos_of_pos (h.inner_pos_of_gt ht₀ ht) q
  positivity

/-- Strict positivity of $\tau(t)$ on $[t_0, +\infty)$ for $t_0 > 0$ and $q > 0$. -/
theorem IsClosedLoopTimeScale.pos {t₀ q : ℝ} {lam τ : ℝ → ℝ}
    (h : IsClosedLoopTimeScale t₀ q lam τ) (ht₀ : 0 < t₀) (hq : 0 < q) {t : ℝ} (ht : t₀ ≤ t) :
    0 < τ t := by
  rw [h.apply_eq ht]
  have hq_pos : 0 < q ^ q := Real.rpow_pos_of_pos hq q
  have hI_pos : 0 < (t₀ + ∫ r in t₀..t, (lam r) ^ (1 / q)) ^ q :=
    Real.rpow_pos_of_pos (h.inner_pos ht₀ ht) q
  positivity

/-- Strict monotonicity of the closed-loop time scale $\tau$ on $[t_0, +\infty)$ for $t_0 \ge 0$
and $q > 0$. -/
theorem IsClosedLoopTimeScale.strictMonoOn {t₀ q : ℝ} {lam τ : ℝ → ℝ}
    (h : IsClosedLoopTimeScale t₀ q lam τ) (ht₀ : 0 ≤ t₀) (hq : 0 < q) :
    StrictMonoOn τ (Set.Ici t₀) := by
  intro a ha b hb hab
  rw [h.apply_eq ha, h.apply_eq hb]
  have hinv_pos : 0 < 1 / q ^ q := one_div_pos.mpr (Real.rpow_pos_of_pos hq q)
  have hlt : t₀ + ∫ r in t₀..a, (lam r) ^ (1 / q) < t₀ + ∫ r in t₀..b, (lam r) ^ (1 / q) :=
    h.strictMonoOn_inner ha hb hab
  have hpow : (t₀ + ∫ r in t₀..a, (lam r) ^ (1 / q)) ^ q <
      (t₀ + ∫ r in t₀..b, (lam r) ^ (1 / q)) ^ q :=
    Real.rpow_lt_rpow (h.inner_nonneg ht₀ ha) hlt hq
  exact mul_lt_mul_of_pos_left hpow hinv_pos

/-- Continuity of the closed-loop time scale $\tau$ on $[t_0, +\infty)$ for $t_0 \ge 0$ and
$q > 0$. -/
theorem IsClosedLoopTimeScale.continuousOn {t₀ q : ℝ} {lam τ : ℝ → ℝ}
    (h : IsClosedLoopTimeScale t₀ q lam τ) (hq : 0 < q) :
    ContinuousOn τ (Set.Ici t₀) := by
  have hI_cont : ContinuousOn (fun t ↦ t₀ + ∫ r in t₀..t, (lam r) ^ (1 / q)) (Set.Ici t₀) :=
    fun t ht ↦ (h.hasDerivWithinAt_inner ht).continuousWithinAt
  have hpow_cont :
      ContinuousOn (fun t ↦ (1 / q ^ q) * (t₀ + ∫ r in t₀..t, (lam r) ^ (1 / q)) ^ q)
        (Set.Ici t₀) :=
    continuousOn_const.mul (hI_cont.rpow_const fun _ _ ↦ Or.inr hq.le)
  exact hpow_cont.congr fun t ht ↦ h.apply_eq ht

/-- Derivative identity for the closed-loop time scale at interior points $t > t_0$ when
$t_0 \ge 0$ and $q > 0$: $\dot{\tau}(t) = \tau(t)^{(q-1)/q} \lambda(t)^{1/q}$. -/
theorem IsClosedLoopTimeScale.hasDerivAt_timeScale_of_gt {t₀ q : ℝ} {lam τ : ℝ → ℝ}
    (h : IsClosedLoopTimeScale t₀ q lam τ) (ht₀ : 0 ≤ t₀) (hq : 0 < q) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt τ ((τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q)) t := by
  have hI_pos := h.inner_pos_of_gt ht₀ ht
  have hI_deriv : HasDerivAt (fun u ↦ t₀ + ∫ r in t₀..u, (lam r) ^ (1 / q))
      ((lam t) ^ (1 / q)) t :=
    (h.hasDerivWithinAt_inner ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hpow := hI_deriv.rpow_const (p := q) (Or.inl hI_pos.ne')
  have hmul := hpow.const_mul (1 / q ^ q)
  rw [closedLoopTimeScale_deriv_algebra hq hI_pos, ← h.apply_eq ht.le] at hmul
  exact hmul.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ici_mem_nhds ht) fun u hu ↦ h.apply_eq hu)

/-- Closed-loop time scale derivative identity on $[t_0, +\infty)$ for $t_0 > 0$ and $q > 0$:
$\dot{\tau}(t) = \tau(t)^{(q-1)/q} \lambda(t)^{1/q}$. -/
theorem IsClosedLoopTimeScale.hasDerivWithinAt_timeScale {t₀ q : ℝ} {lam τ : ℝ → ℝ}
    (h : IsClosedLoopTimeScale t₀ q lam τ) (ht₀ : 0 < t₀) (hq : 0 < q) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt τ ((τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q)) (Set.Ici t₀) t := by
  have hI_pos := h.inner_pos ht₀ ht
  have hI_deriv := h.hasDerivWithinAt_inner ht
  have hpow := hI_deriv.rpow_const (p := q) (Or.inl hI_pos.ne')
  have hmul := hpow.const_mul (1 / q ^ q)
  rw [closedLoopTimeScale_deriv_algebra hq hI_pos, ← h.apply_eq ht] at hmul
  exact hmul.congr (fun u hu ↦ h.apply_eq hu) (h.apply_eq ht)

/-- Strict positivity of the time scale derivative $\tau(t)^{(q-1)/q} \lambda(t)^{1/q}$ on
$[t_0, +\infty)$ for $t_0 > 0$ and $q > 0$. -/
theorem IsClosedLoopTimeScale.deriv_timeScale_pos {t₀ q : ℝ} {lam τ : ℝ → ℝ}
    (h : IsClosedLoopTimeScale t₀ q lam τ) (ht₀ : 0 < t₀) (hq : 0 < q) {t : ℝ} (ht : t₀ ≤ t) :
    0 < (τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q) :=
  mul_pos (Real.rpow_pos_of_pos (h.pos ht₀ hq ht) _) (Real.rpow_pos_of_pos (h.lam_pos ht) _)

/-- Explicit `derivWithin` formula for the closed-loop time scale on $[t_0, +\infty)$ for
$t_0 > 0$ and $q > 0$. -/
theorem IsClosedLoopTimeScale.derivWithin_eq {t₀ q : ℝ} {lam τ : ℝ → ℝ}
    (h : IsClosedLoopTimeScale t₀ q lam τ) (ht₀ : 0 < t₀) (hq : 0 < q) {t : ℝ} (ht : t₀ ≤ t) :
    derivWithin τ (Set.Ici t₀) t = (τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q) :=
  (h.hasDerivWithinAt_timeScale ht₀ hq ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)

/-- Continuous differentiability ($C^1$) of the closed-loop time scale $\tau$ on $[t_0, +\infty)$
for $t_0 > 0$ and $q > 0$. -/
theorem IsClosedLoopTimeScale.contDiffOn {t₀ q : ℝ} {lam τ : ℝ → ℝ}
    (h : IsClosedLoopTimeScale t₀ q lam τ) (ht₀ : 0 < t₀) (hq : 0 < q) :
    ContDiffOn ℝ 1 τ (Set.Ici t₀) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici t₀)]
  refine ⟨fun t ht ↦ (h.hasDerivWithinAt_timeScale ht₀ hq ht).differentiableWithinAt, ?_⟩
  have hcont : ContinuousOn (fun t ↦ (τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q)) (Set.Ici t₀) :=
    ((h.continuousOn hq).rpow_const fun t ht ↦ Or.inl (h.pos ht₀ hq ht).ne').mul
      h.continuousOn_integrand
  exact hcont.congr fun t ht ↦ h.derivWithin_eq ht₀ hq ht

/-- Open-loop specialization: when $\lambda \equiv 1$, the time scale $\tau(t) = (t / q)^q$
satisfies `IsClosedLoopTimeScale` for any $t_0 \ge 0$ and $q > 0$. -/
theorem isClosedLoopTimeScale_openLoop {t₀ q : ℝ} (ht₀ : 0 ≤ t₀) (hq : 0 < q) :
    IsClosedLoopTimeScale t₀ q (fun _ ↦ 1) (fun t ↦ (t / q) ^ q) := by
  refine ⟨continuousOn_const, fun _ _ ↦ zero_lt_one, fun t ht ↦ ?_⟩
  have h1 : (fun _ : ℝ ↦ (1 : ℝ) ^ (1 / q)) = fun _ ↦ 1 :=
    funext fun _ ↦ Real.one_rpow (1 / q)
  dsimp only
  rw [h1, intervalIntegral.integral_const, smul_eq_mul, mul_one, add_sub_cancel,
    Real.div_rpow (ht₀.trans ht) hq.le]
  ring

end ClosedLoopTimeScale

end Papers.arxiv_2301_00701
