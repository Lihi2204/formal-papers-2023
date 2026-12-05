module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, "Implicit augmented
   Lagrangian and generalized optimization", arXiv:2302.00363, https://arxiv.org/abs/2302.00363v1,
   DOI: https://doi.org/10.23952/jano.6.2024.2.08. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HighOrderMoreau
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Generalized Programming Problem Setting and Stationarity Definitions

This module defines the composite nonconvex generalized programming problem
$$\min_{x \in E}\; \varphi(x) := f(x) + g(c(x))$$
on real inner product spaces $E$ and $F$, its standing regularity assumptions, attentive
convergence, and the first-order stationarity hierarchy (M-stationarity, approximate
M-stationarity, KKT-stationarity, approximate KKT-stationarity, asymptotic KKT-stationarity, and
AKKT-regularity).

## Main declarations

- `Papers.arxiv_2302_00363.GeneralizedProgram`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.obj`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.effDom`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.IsFeasible`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.IsGlobalMin`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.IsLocalMin`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.StandingAssumptions`.
- `Papers.arxiv_2302_00363.AttentiveTendsto`,
  `Papers.arxiv_2302_00363.IsMStationary`,
  `Papers.arxiv_2302_00363.IsApproxMStationary`,
  `Papers.arxiv_2302_00363.isApproxMStationary_zero_iff`.
- `Papers.arxiv_2302_00363.GeneralizedProgram.IsKKTStationary`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.IsKKTStationary.isFeasible`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.IsApproxKKTStationary`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.isApproxKKTStationary_zero_iff`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.IsAKKTStationary`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.IsAKKTStationaryLiteral`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.calM`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.IsAKKTRegular`,
  `Papers.arxiv_2302_00363.GeneralizedProgram.IsAKKTRegular.isKKTStationary`.

## Source correspondence

Anchored to `arXiv:2302.00363v1` (`TeX/Text/Introduction.tex`, `TeX/Text/Preliminaries.tex`, and
`TeX/Text/StationarityConcepts.tex`):

- : `GeneralizedProgram`, `GeneralizedProgram.obj`, `GeneralizedProgram.effDom`,
  `GeneralizedProgram.IsFeasible`, `GeneralizedProgram.IsGlobalMin`,
  `GeneralizedProgram.IsLocalMin`.
- : `GeneralizedProgram.StandingAssumptions`.
- : `GeneralizedProgram.IsKKTStationary`,
  `GeneralizedProgram.IsKKTStationary.isFeasible`.
- : `GeneralizedProgram.IsApproxKKTStationary`,
  `GeneralizedProgram.isApproxKKTStationary_zero_iff`.
- : `GeneralizedProgram.IsAKKTStationary`,
  `GeneralizedProgram.IsAKKTStationaryLiteral`.
- , :
  `GeneralizedProgram.calM`, `GeneralizedProgram.IsAKKTRegular`,
  `GeneralizedProgram.IsAKKTRegular.isKKTStationary`.

## Formalization Notes

- In  (`TeX/Text/StationarityConcepts.tex`), the literal definition omits
  primal convergence $x^k \to x^\ast$ (and writes $c(x)^k - z^k \to 0$ for $c(x^k) - z^k \to 0$).
  We define the repaired predicate with $x^k \to x^\ast$ as `GeneralizedProgram.IsAKKTStationary`
  and the literal version without $x^k \to x^\ast$ as `GeneralizedProgram.IsAKKTStationaryLiteral`
  (the counterexample is proved in `Stationarity.lean`).
-/

public section

namespace Papers.arxiv_2302_00363

open Filter Set VariationalAnalysis
open scoped Topology RealInnerProductSpace

/-! ### Generalized Programming Problem and Standing Assumptions -/

section ProblemSetting

/-- A composite generalized optimization problem
$\min_{x \in E}\; f(x) + g(c(x))$ with smooth objective $f : E \to \mathbb{R}$, smooth mapping
$c : E \to F$, and extended-real-valued cost $g : F \to \overline{\mathbb{R}}$. -/
@[ext]
structure GeneralizedProgram (E F : Type*) where
  /-- Smooth objective term $f : E \to \mathbb{R}$. -/
  f : E → ℝ
  /-- Smooth constraint/inner mapping $c : E \to F$. -/
  c : E → F
  /-- Extended-real-valued nonsmooth outer cost $g : F \to \overline{\mathbb{R}}$. -/
  g : F → EReal

namespace GeneralizedProgram

/-- The composite objective $\varphi(x) := f(x) + g(c(x)) \in \overline{\mathbb{R}}$. -/
noncomputable def obj {E F : Type*} (P : GeneralizedProgram E F) (x : E) : EReal :=
  (P.f x : EReal) + P.g (P.c x)

/-- Definitional unfolding of `GeneralizedProgram.obj`. -/
theorem obj_def {E F : Type*} (P : GeneralizedProgram E F) :
    P.obj = fun x ↦ (P.f x : EReal) + P.g (P.c x) := by rfl

@[simp, grind =]
theorem obj_apply {E F : Type*} (P : GeneralizedProgram E F) (x : E) :
    P.obj x = (P.f x : EReal) + P.g (P.c x) := by rfl

/-- The effective domain $\mathrm{dom}\,\varphi = \{x \in E \mid \varphi(x) < \infty\}$. -/
def effDom {E F : Type*} (P : GeneralizedProgram E F) : Set E :=
  {x : E | P.obj x < ⊤}

/-- Definitional unfolding of `GeneralizedProgram.effDom`. -/
theorem effDom_def {E F : Type*} (P : GeneralizedProgram E F) :
    P.effDom = {x : E | P.obj x < ⊤} := by rfl

@[simp, grind =]
theorem mem_effDom_iff {E F : Type*} {P : GeneralizedProgram E F} {x : E} :
    x ∈ P.effDom ↔ P.obj x < ⊤ := by rfl

/-- A point $x \in E$ is *feasible* for $P$ if $x \in \mathrm{dom}\,\varphi$, equivalently
$g(c(x)) < \infty$. -/
def IsFeasible {E F : Type*} (P : GeneralizedProgram E F) (x : E) : Prop :=
  x ∈ P.effDom

/-- Definitional unfolding of `GeneralizedProgram.IsFeasible`. -/
theorem isFeasible_def {E F : Type*} (P : GeneralizedProgram E F) (x : E) :
    P.IsFeasible x = (x ∈ P.effDom) := by rfl

@[simp, grind =]
theorem isFeasible_iff {E F : Type*} {P : GeneralizedProgram E F} {x : E} :
    P.IsFeasible x ↔ P.obj x < ⊤ := by rfl

/-- Feasibility of $x$ is equivalent to $g(c(x)) \neq \top$. -/
theorem isFeasible_iff_g_ne_top {E F : Type*} {P : GeneralizedProgram E F} {x : E} :
    P.IsFeasible x ↔ P.g (P.c x) ≠ ⊤ := by
  rw [isFeasible_iff, obj_apply, lt_top_iff_ne_top]
  exact ⟨fun h htop ↦ h (by rw [htop, EReal.coe_add_top]),
    fun h ↦ EReal.add_ne_top (EReal.coe_ne_top _) h⟩

/-- Feasibility of $x$ is equivalent to $g(c(x)) < \top$. -/
theorem isFeasible_iff_g_lt_top {E F : Type*} {P : GeneralizedProgram E F} {x : E} :
    P.IsFeasible x ↔ P.g (P.c x) < ⊤ := by
  rw [isFeasible_iff_g_ne_top, lt_top_iff_ne_top]

/-- A point $x^\ast \in E$ is a *global minimizer* of $P$ if $x^\ast$ is feasible and
$\varphi(x^\ast) \le \varphi(x)$ for all $x \in E$. -/
def IsGlobalMin {E F : Type*} (P : GeneralizedProgram E F) (xStar : E) : Prop :=
  P.IsFeasible xStar ∧ ∀ x : E, P.obj xStar ≤ P.obj x

/-- Definitional unfolding of `GeneralizedProgram.IsGlobalMin`. -/
theorem isGlobalMin_def {E F : Type*} (P : GeneralizedProgram E F) (xStar : E) :
    P.IsGlobalMin xStar = (P.IsFeasible xStar ∧ ∀ x : E, P.obj xStar ≤ P.obj x) := by rfl

@[simp, grind =]
theorem isGlobalMin_iff {E F : Type*} {P : GeneralizedProgram E F} {xStar : E} :
    P.IsGlobalMin xStar ↔ P.IsFeasible xStar ∧ ∀ x : E, P.obj xStar ≤ P.obj x := by rfl

/-- Global optimality is equivalent to feasibility together with $\varphi(x^\ast) \le \varphi(x)$
for all feasible $x \in E$. -/
theorem isGlobalMin_iff_forall_isFeasible {E F : Type*} {P : GeneralizedProgram E F} {xStar : E} :
    P.IsGlobalMin xStar ↔
      P.IsFeasible xStar ∧ ∀ x : E, P.IsFeasible x → P.obj xStar ≤ P.obj x := by
  refine ⟨fun ⟨hf, hmin⟩ ↦ ⟨hf, fun x _ ↦ hmin x⟩, fun ⟨hf, hmin⟩ ↦ ⟨hf, fun x ↦ ?_⟩⟩
  by_cases hx : P.IsFeasible x
  · exact hmin x hx
  · rw [isFeasible_iff, not_lt, top_le_iff] at hx
    rw [hx]; exact le_top

section MetricSetting

variable {E F : Type*} [PseudoMetricSpace E]

/-- A point $x^\ast \in E$ is a *local minimizer* of $P$ if $x^\ast$ is feasible and there exists
$\delta > 0$ such that $\varphi(x^\ast) \le \varphi(x)$ for all
$x \in \overline{B}_\delta(x^\ast)$. -/
def IsLocalMin (P : GeneralizedProgram E F) (xStar : E) : Prop :=
  P.IsFeasible xStar ∧ ∃ δ > (0 : ℝ), ∀ x ∈ Metric.closedBall xStar δ, P.obj xStar ≤ P.obj x

/-- Definitional unfolding of `GeneralizedProgram.IsLocalMin`. -/
theorem isLocalMin_def (P : GeneralizedProgram E F) (xStar : E) :
    P.IsLocalMin xStar =
      (P.IsFeasible xStar ∧ ∃ δ > (0 : ℝ),
        ∀ x ∈ Metric.closedBall xStar δ, P.obj xStar ≤ P.obj x) := by rfl

@[simp, grind =]
theorem isLocalMin_iff {P : GeneralizedProgram E F} {xStar : E} :
    P.IsLocalMin xStar ↔
      P.IsFeasible xStar ∧ ∃ δ > (0 : ℝ),
        ∀ x ∈ Metric.closedBall xStar δ, P.obj xStar ≤ P.obj x := by rfl

/-- Local optimality is equivalent to feasibility together with $\varphi(x^\ast) \le \varphi(x)$
for all feasible $x \in \overline{B}_\delta(x^\ast)$ for some $\delta > 0$. -/
theorem isLocalMin_iff_forall_isFeasible {P : GeneralizedProgram E F} {xStar : E} :
    P.IsLocalMin xStar ↔
      P.IsFeasible xStar ∧ ∃ δ > (0 : ℝ),
        ∀ x ∈ Metric.closedBall xStar δ, P.IsFeasible x → P.obj xStar ≤ P.obj x := by
  refine ⟨fun ⟨hf, δ, hδ, hmin⟩ ↦ ⟨hf, δ, hδ, fun x hx _ ↦ hmin x hx⟩,
    fun ⟨hf, δ, hδ, hmin⟩ ↦ ⟨hf, δ, hδ, fun x hx ↦ ?_⟩⟩
  by_cases hfx : P.IsFeasible x
  · exact hmin x hx hfx
  · rw [isFeasible_iff, not_lt, top_le_iff] at hfx
    rw [hfx]; exact le_top

/-- Every global minimizer is a local minimizer. -/
theorem IsGlobalMin.isLocalMin {P : GeneralizedProgram E F} {xStar : E}
    (h : P.IsGlobalMin xStar) : P.IsLocalMin xStar := by
  rw [isGlobalMin_iff] at h
  rw [isLocalMin_iff]
  exact ⟨h.1, 1, zero_lt_one, fun x _ ↦ h.2 x⟩

end MetricSetting

section StandingAssumptionsSection

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Standing regularity assumptions on a generalized program $P$:
(i) $f : E \to \mathbb{R}$ and $c : E \to F$ are continuously differentiable;
(ii) $g : F \to \overline{\mathbb{R}}$ is proper, lower semicontinuous, and prox-bounded of
order $2$;
(iii) $\inf_{x \in E} \varphi(x) \in \mathbb{R}$, i.e., $\bot < \inf_x \varphi(x) < \top$. -/
structure StandingAssumptions (P : GeneralizedProgram E F) : Prop where
  /-- Continuous differentiability of the smooth objective $f$. -/
  contDiff_f : ContDiff ℝ 1 P.f
  /-- Continuous differentiability of the inner mapping $c$. -/
  contDiff_c : ContDiff ℝ 1 P.c
  /-- Properness of the outer nonsmooth cost $g$. -/
  proper_g : IsProperPotential P.g
  /-- Lower semicontinuity of the outer nonsmooth cost $g$. -/
  lsc_g : LowerSemicontinuous P.g
  /-- Quadratic prox-boundedness of $g$. -/
  proxBounded_g : IsHighOrderProxBounded P.g 2
  /-- The composite objective $\varphi$ is bounded below ($\bot < \inf \varphi$). -/
  inf_obj_gt_bot : (⊥ : EReal) < ⨅ x : E, P.obj x
  /-- The composite problem has nonempty feasible domain ($\inf \varphi < \top$). -/
  inf_obj_lt_top : (⨅ x : E, P.obj x) < ⊤

/-- Under `StandingAssumptions`, the generalized program admits at least one feasible point. -/
theorem StandingAssumptions.exists_isFeasible {P : GeneralizedProgram E F}
    (hP : P.StandingAssumptions) : ∃ x : E, P.IsFeasible x := by
  by_contra hno
  push Not at hno
  have hall : ∀ x : E, P.obj x = ⊤ := fun x ↦ by
    have hx := hno x
    rwa [isFeasible_iff, not_lt, top_le_iff] at hx
  have htop : (⨅ x : E, P.obj x) = ⊤ := iInf_eq_top.mpr fun x ↦ hall x
  exact (ne_of_lt hP.inf_obj_lt_top) htop

/-- Under `StandingAssumptions`, the composite objective never attains $-\infty$. -/
theorem StandingAssumptions.obj_ne_bot {P : GeneralizedProgram E F}
    (hP : P.StandingAssumptions) (x : E) : P.obj x ≠ ⊥ :=
  ne_of_gt (hP.inf_obj_gt_bot.trans_le (iInf_le P.obj x))

end StandingAssumptionsSection

end GeneralizedProgram

end ProblemSetting

/-! ### Attentive Convergence and M-Stationarity -/

section AttentiveConvergence

variable {E : Type*} [TopologicalSpace E]

/-- A sequence $u : \mathbb{N} \to E$ converges $h$-*attentively* to $x \in E$
(written $u_k \to_h x$) if $h(x)$ is finite, $u_k \to x$, eventually $h(u_k)$ is finite, and
$(h(u_k)).\mathrm{toReal} \to (h(x)).\mathrm{toReal}$. -/
def AttentiveTendsto (h : E → EReal) (u : ℕ → E) (x : E) : Prop :=
  h x ≠ ⊥ ∧ h x ≠ ⊤ ∧ Tendsto u atTop (𝓝 x) ∧
    (∀ᶠ k in atTop, h (u k) ≠ ⊥ ∧ h (u k) ≠ ⊤) ∧
    Tendsto (fun k ↦ (h (u k)).toReal) atTop (𝓝 (h x).toReal)

/-- Definitional unfolding of `AttentiveTendsto`. -/
theorem attentiveTendsto_def (h : E → EReal) (u : ℕ → E) (x : E) :
    AttentiveTendsto h u x =
      (h x ≠ ⊥ ∧ h x ≠ ⊤ ∧ Tendsto u atTop (𝓝 x) ∧
        (∀ᶠ k in atTop, h (u k) ≠ ⊥ ∧ h (u k) ≠ ⊤) ∧
        Tendsto (fun k ↦ (h (u k)).toReal) atTop (𝓝 (h x).toReal)) := by rfl

@[simp, grind =]
theorem attentiveTendsto_iff {h : E → EReal} {u : ℕ → E} {x : E} :
    AttentiveTendsto h u x ↔
      h x ≠ ⊥ ∧ h x ≠ ⊤ ∧ Tendsto u atTop (𝓝 x) ∧
        (∀ᶠ k in atTop, h (u k) ≠ ⊥ ∧ h (u k) ≠ ⊤) ∧
        Tendsto (fun k ↦ (h (u k)).toReal) atTop (𝓝 (h x).toReal) := by rfl

/-- Constant sequences at points where $h(x)$ is finite converge $h$-attentively. -/
theorem attentiveTendsto_const {h : E → EReal} {x : E} (hbot : h x ≠ ⊥) (htop : h x ≠ ⊤) :
    AttentiveTendsto h (fun _ ↦ x) x :=
  ⟨hbot, htop, tendsto_const_nhds, Eventually.of_forall fun _ ↦ ⟨hbot, htop⟩, tendsto_const_nhds⟩

/-- Attentive convergence is preserved under extracting subsequences via `StrictMono`. -/
theorem AttentiveTendsto.comp_strictMono {h : E → EReal} {u : ℕ → E} {x : E}
    (hu : AttentiveTendsto h u x) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    AttentiveTendsto h (u ∘ φ) x :=
  ⟨hu.1, hu.2.1, hu.2.2.1.comp hφ.tendsto_atTop,
    hφ.tendsto_atTop.eventually hu.2.2.2.1,
    hu.2.2.2.2.comp hφ.tendsto_atTop⟩

/-- For a continuous real-valued function coerced to `EReal`, ordinary convergence implies
attentive convergence. -/
theorem attentiveTendsto_coe_of_continuousAt {h : E → ℝ} {u : ℕ → E} {x : E}
    (hcont : ContinuousAt h x) (hu : Tendsto u atTop (𝓝 x)) :
    AttentiveTendsto (fun y ↦ (h y : EReal)) u x :=
  ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, hu,
    Eventually.of_forall fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
    (hcont.tendsto.comp hu).congr fun _ ↦ (EReal.toReal_coe _).symm⟩

end AttentiveConvergence

section MStationarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A point $x \in E$ is *M-stationary* for $h : E \to \overline{\mathbb{R}}$ if
$0 \in \partial h(x)$ (in the primal inner-product limiting subdifferential). -/
def IsMStationary (h : E → EReal) (x : E) : Prop :=
  (0 : E) ∈ innerLimitingSubdiff h x

/-- Definitional unfolding of `IsMStationary`. -/
theorem isMStationary_def (h : E → EReal) (x : E) :
    IsMStationary h x = ((0 : E) ∈ innerLimitingSubdiff h x) := by rfl

@[simp, grind =]
theorem isMStationary_iff {h : E → EReal} {x : E} :
    IsMStationary h x ↔ (0 : E) ∈ innerLimitingSubdiff h x := by rfl

/-- A point $x \in E$ is *$\varepsilon$-M-stationary* for $h : E \to \overline{\mathbb{R}}$ if
$\partial h(x)$ is nonempty and $\mathrm{dist}(0, \partial h(x)) \le \varepsilon$. The
nonemptiness guard avoids Mathlib's convention `Metric.infDist 0 ∅ = 0`. -/
def IsApproxMStationary (h : E → EReal) (ε : ℝ) (x : E) : Prop :=
  (innerLimitingSubdiff h x).Nonempty ∧ Metric.infDist (0 : E) (innerLimitingSubdiff h x) ≤ ε

/-- Definitional unfolding of `IsApproxMStationary`. -/
theorem isApproxMStationary_def (h : E → EReal) (ε : ℝ) (x : E) :
    IsApproxMStationary h ε x =
      ((innerLimitingSubdiff h x).Nonempty ∧
        Metric.infDist (0 : E) (innerLimitingSubdiff h x) ≤ ε) := by rfl

@[simp, grind =]
theorem isApproxMStationary_iff {h : E → EReal} {ε : ℝ} {x : E} :
    IsApproxMStationary h ε x ↔
      (innerLimitingSubdiff h x).Nonempty ∧
        Metric.infDist (0 : E) (innerLimitingSubdiff h x) ≤ ε := by rfl

/-- $0$-M-stationarity coincides with M-stationarity, by closedness of the limiting
subdifferential. -/
theorem isApproxMStationary_zero_iff {h : E → EReal} {x : E} :
    IsApproxMStationary h 0 x ↔ IsMStationary h x := by
  rw [isApproxMStationary_iff, isMStationary_iff]
  refine ⟨fun ⟨hne, hle⟩ ↦ ?_, fun h0 ↦ ⟨⟨0, h0⟩, by simp [Metric.infDist_zero_of_mem h0]⟩⟩
  have hzero : Metric.infDist (0 : E) (innerLimitingSubdiff h x) = 0 :=
    le_antisymm hle Metric.infDist_nonneg
  exact ((isClosed_innerLimitingSubdiff h x).mem_iff_infDist_zero hne).2 hzero

end MStationarity

/-! ### KKT-, Approximate KKT-, Asymptotic KKT-Stationarity, and AKKT-Regularity -/

section KKTAndAKKT

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

namespace GeneralizedProgram

/-- A point $x^\ast \in E$ is *KKT-stationary* for $P$ if there exists a multiplier $y^\ast \in F$
such that $\nabla f(x^\ast) + c'(x^\ast)^\top y^\ast = 0$ and
$y^\ast \in \partial g(c(x^\ast))$. -/
def IsKKTStationary (P : GeneralizedProgram E F) (xStar : E) : Prop :=
  ∃ yStar : F,
    gradient P.f xStar + (fderiv ℝ P.c xStar).adjoint yStar = 0 ∧
    yStar ∈ innerLimitingSubdiff P.g (P.c xStar)

/-- Definitional unfolding of `GeneralizedProgram.IsKKTStationary`. -/
theorem isKKTStationary_def (P : GeneralizedProgram E F) (xStar : E) :
    P.IsKKTStationary xStar =
      (∃ yStar : F,
        gradient P.f xStar + (fderiv ℝ P.c xStar).adjoint yStar = 0 ∧
        yStar ∈ innerLimitingSubdiff P.g (P.c xStar)) := by rfl

@[simp, grind =]
theorem isKKTStationary_iff {P : GeneralizedProgram E F} {xStar : E} :
    P.IsKKTStationary xStar ↔
      ∃ yStar : F,
        gradient P.f xStar + (fderiv ℝ P.c xStar).adjoint yStar = 0 ∧
        yStar ∈ innerLimitingSubdiff P.g (P.c xStar) := by rfl

/-- Every KKT-stationary point is feasible. -/
theorem IsKKTStationary.isFeasible {P : GeneralizedProgram E F} {xStar : E}
    (h : P.IsKKTStationary xStar) : P.IsFeasible xStar := by
  rw [isKKTStationary_iff] at h
  rcases h with ⟨_, -, hy⟩
  rw [isFeasible_iff_g_ne_top]
  exact ne_top_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.1 hy)

/-- Given tolerance $\varepsilon \in \mathbb{R}$, a point $x^\ast \in E$ is
*$\varepsilon$-KKT-stationary* for $P$ if there exist $z^\ast \in \mathrm{dom}\,g$ and
$y^\ast \in F$ such that $\partial g(z^\ast)$ is nonempty and
$\|\nabla f(x^\ast) + c'(x^\ast)^\top y^\ast\| \le \varepsilon$,
$\mathrm{dist}(y^\ast, \partial g(z^\ast)) \le \varepsilon$, and
$\|c(x^\ast) - z^\ast\| \le \varepsilon$. -/
def IsApproxKKTStationary (P : GeneralizedProgram E F) (ε : ℝ) (xStar : E) : Prop :=
  ∃ (zStar yStar : F),
    P.g zStar < ⊤ ∧
    (innerLimitingSubdiff P.g zStar).Nonempty ∧
    ‖gradient P.f xStar + (fderiv ℝ P.c xStar).adjoint yStar‖ ≤ ε ∧
    Metric.infDist yStar (innerLimitingSubdiff P.g zStar) ≤ ε ∧
    ‖P.c xStar - zStar‖ ≤ ε

/-- Definitional unfolding of `GeneralizedProgram.IsApproxKKTStationary`. -/
theorem isApproxKKTStationary_def (P : GeneralizedProgram E F) (ε : ℝ) (xStar : E) :
    P.IsApproxKKTStationary ε xStar =
      (∃ (zStar yStar : F),
        P.g zStar < ⊤ ∧
        (innerLimitingSubdiff P.g zStar).Nonempty ∧
        ‖gradient P.f xStar + (fderiv ℝ P.c xStar).adjoint yStar‖ ≤ ε ∧
        Metric.infDist yStar (innerLimitingSubdiff P.g zStar) ≤ ε ∧
        ‖P.c xStar - zStar‖ ≤ ε) := by rfl

@[simp, grind =]
theorem isApproxKKTStationary_iff {P : GeneralizedProgram E F} {ε : ℝ} {xStar : E} :
    P.IsApproxKKTStationary ε xStar ↔
      ∃ (zStar yStar : F),
        P.g zStar < ⊤ ∧
        (innerLimitingSubdiff P.g zStar).Nonempty ∧
        ‖gradient P.f xStar + (fderiv ℝ P.c xStar).adjoint yStar‖ ≤ ε ∧
        Metric.infDist yStar (innerLimitingSubdiff P.g zStar) ≤ ε ∧
        ‖P.c xStar - zStar‖ ≤ ε := by rfl

/-- $0$-KKT-stationarity coincides with KKT-stationarity, by closedness of $\partial g(z^\ast)$. -/
theorem isApproxKKTStationary_zero_iff {P : GeneralizedProgram E F} {xStar : E} :
    P.IsApproxKKTStationary 0 xStar ↔ P.IsKKTStationary xStar := by
  rw [isApproxKKTStationary_iff, isKKTStationary_iff]
  constructor
  · rintro ⟨zStar, yStar, -, hne, hgrad, hdist, hfeas⟩
    have hcz : P.c xStar = zStar := sub_eq_zero.1 (norm_le_zero_iff.1 hfeas)
    have h0 : gradient P.f xStar + (fderiv ℝ P.c xStar).adjoint yStar = 0 :=
      norm_le_zero_iff.1 hgrad
    have hy_mem : yStar ∈ innerLimitingSubdiff P.g zStar :=
      ((isClosed_innerLimitingSubdiff P.g zStar).mem_iff_infDist_zero hne).2
        (le_antisymm hdist Metric.infDist_nonneg)
    exact ⟨yStar, h0, hcz ▸ hy_mem⟩
  · rintro ⟨yStar, h0, hy⟩
    have hlt : P.g (P.c xStar) < ⊤ :=
      lt_top_iff_ne_top.2 (ne_top_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.1 hy))
    refine ⟨P.c xStar, yStar, hlt, ⟨yStar, hy⟩, ?_, ?_, ?_⟩
    · simp [h0]
    · simp [Metric.infDist_zero_of_mem hy]
    · simp

/-- A feasible point $x^\ast \in E$ is *asymptotically KKT-stationary* (AKKT-stationary) for $P$
if there exist sequences $x : \mathbb{N} \to E$ and $y, z : \mathbb{N} \to F$ such that
$x_k \to x^\ast$, $z_k \to_g c(x^\ast)$,
$\nabla f(x_k) + c'(x_k)^\top y_k \to 0$,
$y_k \in \partial g(z_k)$ for all $k$, and $c(x_k) - z_k \to 0$. -/
def IsAKKTStationary (P : GeneralizedProgram E F) (xStar : E) : Prop :=
  P.IsFeasible xStar ∧
    ∃ (x : ℕ → E) (y z : ℕ → F),
      Tendsto x atTop (𝓝 xStar) ∧
      AttentiveTendsto P.g z (P.c xStar) ∧
      Tendsto (fun k ↦ gradient P.f (x k) + (fderiv ℝ P.c (x k)).adjoint (y k)) atTop (𝓝 0) ∧
      (∀ k, y k ∈ innerLimitingSubdiff P.g (z k)) ∧
      Tendsto (fun k ↦ P.c (x k) - z k) atTop (𝓝 0)

/-- Definitional unfolding of `GeneralizedProgram.IsAKKTStationary`. -/
theorem isAKKTStationary_def (P : GeneralizedProgram E F) (xStar : E) :
    P.IsAKKTStationary xStar =
      (P.IsFeasible xStar ∧
        ∃ (x : ℕ → E) (y z : ℕ → F),
          Tendsto x atTop (𝓝 xStar) ∧
          AttentiveTendsto P.g z (P.c xStar) ∧
          Tendsto (fun k ↦ gradient P.f (x k) + (fderiv ℝ P.c (x k)).adjoint (y k)) atTop (𝓝 0) ∧
          (∀ k, y k ∈ innerLimitingSubdiff P.g (z k)) ∧
          Tendsto (fun k ↦ P.c (x k) - z k) atTop (𝓝 0)) := by rfl

@[simp, grind =]
theorem isAKKTStationary_iff {P : GeneralizedProgram E F} {xStar : E} :
    P.IsAKKTStationary xStar ↔
      P.IsFeasible xStar ∧
        ∃ (x : ℕ → E) (y z : ℕ → F),
          Tendsto x atTop (𝓝 xStar) ∧
          AttentiveTendsto P.g z (P.c xStar) ∧
          Tendsto (fun k ↦ gradient P.f (x k) + (fderiv ℝ P.c (x k)).adjoint (y k)) atTop (𝓝 0) ∧
          (∀ k, y k ∈ innerLimitingSubdiff P.g (z k)) ∧
          Tendsto (fun k ↦ P.c (x k) - z k) atTop (𝓝 0) := by rfl

/-- Every KKT-stationary point is AKKT-stationary (via constant sequences). -/
theorem IsKKTStationary.isAKKTStationary {P : GeneralizedProgram E F} {xStar : E}
    (h : P.IsKKTStationary xStar) : P.IsAKKTStationary xStar := by
  have hfeas := h.isFeasible
  rw [isKKTStationary_iff] at h
  rcases h with ⟨yStar, h0, hy⟩
  have hlim := mem_innerLimitingSubdiff_iff.1 hy
  rw [isAKKTStationary_iff]
  refine ⟨hfeas, fun _ ↦ xStar, fun _ ↦ yStar, fun _ ↦ P.c xStar,
    tendsto_const_nhds,
    attentiveTendsto_const
      (ne_bot_of_mem_limitingSubdiff hlim) (ne_top_of_mem_limitingSubdiff hlim),
    ?_, fun _ ↦ hy, ?_⟩
  · simp [h0]
  · simp

/-- Literal version of AKKT-stationarity omitting the primal convergence condition
$x_k \to x^\ast$, recorded to document the statement discrepancy in the source definition. -/
def IsAKKTStationaryLiteral (P : GeneralizedProgram E F) (xStar : E) : Prop :=
  P.IsFeasible xStar ∧
    ∃ (x : ℕ → E) (y z : ℕ → F),
      AttentiveTendsto P.g z (P.c xStar) ∧
      Tendsto (fun k ↦ gradient P.f (x k) + (fderiv ℝ P.c (x k)).adjoint (y k)) atTop (𝓝 0) ∧
      (∀ k, y k ∈ innerLimitingSubdiff P.g (z k)) ∧
      Tendsto (fun k ↦ P.c (x k) - z k) atTop (𝓝 0)

/-- Definitional unfolding of `GeneralizedProgram.IsAKKTStationaryLiteral`. -/
theorem isAKKTStationaryLiteral_def (P : GeneralizedProgram E F) (xStar : E) :
    P.IsAKKTStationaryLiteral xStar =
      (P.IsFeasible xStar ∧
        ∃ (x : ℕ → E) (y z : ℕ → F),
          AttentiveTendsto P.g z (P.c xStar) ∧
          Tendsto (fun k ↦ gradient P.f (x k) + (fderiv ℝ P.c (x k)).adjoint (y k)) atTop (𝓝 0) ∧
          (∀ k, y k ∈ innerLimitingSubdiff P.g (z k)) ∧
          Tendsto (fun k ↦ P.c (x k) - z k) atTop (𝓝 0)) := by rfl

@[simp, grind =]
theorem isAKKTStationaryLiteral_iff {P : GeneralizedProgram E F} {xStar : E} :
    P.IsAKKTStationaryLiteral xStar ↔
      P.IsFeasible xStar ∧
        ∃ (x : ℕ → E) (y z : ℕ → F),
          AttentiveTendsto P.g z (P.c xStar) ∧
          Tendsto (fun k ↦ gradient P.f (x k) + (fderiv ℝ P.c (x k)).adjoint (y k)) atTop (𝓝 0) ∧
          (∀ k, y k ∈ innerLimitingSubdiff P.g (z k)) ∧
          Tendsto (fun k ↦ P.c (x k) - z k) atTop (𝓝 0) := by rfl

/-- `IsAKKTStationary` implies `IsAKKTStationaryLiteral`. -/
theorem IsAKKTStationary.isAKKTStationaryLiteral {P : GeneralizedProgram E F} {xStar : E}
    (h : P.IsAKKTStationary xStar) : P.IsAKKTStationaryLiteral xStar := by
  rw [isAKKTStationary_iff] at h
  rw [isAKKTStationaryLiteral_iff]
  rcases h with ⟨hf, x, y, z, -, hz, hgrad, hy, hcz⟩
  exact ⟨hf, x, y, z, hz, hgrad, hy, hcz⟩

/-- The set-valued multiplier image mapping $\mathcal{M}(x, z) := c'(x)^\top \partial g(z)$
used to define AKKT-regularity. -/
noncomputable def calM (P : GeneralizedProgram E F) (x : E) (z : F) : Set E :=
  (fderiv ℝ P.c x).adjoint '' innerLimitingSubdiff P.g z

/-- Definitional unfolding of `GeneralizedProgram.calM`. -/
theorem calM_def (P : GeneralizedProgram E F) (x : E) (z : F) :
    P.calM x z = (fderiv ℝ P.c x).adjoint '' innerLimitingSubdiff P.g z := by rfl

@[simp, grind =]
theorem mem_calM_iff {P : GeneralizedProgram E F} {x : E} {z : F} {w : E} :
    w ∈ P.calM x z ↔
      ∃ y ∈ innerLimitingSubdiff P.g z, (fderiv ℝ P.c x).adjoint y = w := by rfl

/-- A feasible point $\bar{x} \in E$ is *AKKT-regular* for $P$ if the sequential
Painlevé–Kuratowski outer limit of $\mathcal{M}(x, z)$ as $x \to \bar{x}$ and
$z \to_g c(\bar{x})$ is contained in $\mathcal{M}(\bar{x}, c(\bar{x}))$. -/
def IsAKKTRegular (P : GeneralizedProgram E F) (xBar : E) : Prop :=
  P.IsFeasible xBar ∧
    ∀ (x : ℕ → E) (z : ℕ → F) (w : ℕ → E) (wLim : E),
      Tendsto x atTop (𝓝 xBar) →
      AttentiveTendsto P.g z (P.c xBar) →
      (∀ k, w k ∈ P.calM (x k) (z k)) →
      Tendsto w atTop (𝓝 wLim) →
      wLim ∈ P.calM xBar (P.c xBar)

/-- Definitional unfolding of `GeneralizedProgram.IsAKKTRegular`. -/
theorem isAKKTRegular_def (P : GeneralizedProgram E F) (xBar : E) :
    P.IsAKKTRegular xBar =
      (P.IsFeasible xBar ∧
        ∀ (x : ℕ → E) (z : ℕ → F) (w : ℕ → E) (wLim : E),
          Tendsto x atTop (𝓝 xBar) →
          AttentiveTendsto P.g z (P.c xBar) →
          (∀ k, w k ∈ P.calM (x k) (z k)) →
          Tendsto w atTop (𝓝 wLim) →
          wLim ∈ P.calM xBar (P.c xBar)) := by rfl

@[simp, grind =]
theorem isAKKTRegular_iff {P : GeneralizedProgram E F} {xBar : E} :
    P.IsAKKTRegular xBar ↔
      P.IsFeasible xBar ∧
        ∀ (x : ℕ → E) (z : ℕ → F) (w : ℕ → E) (wLim : E),
          Tendsto x atTop (𝓝 xBar) →
          AttentiveTendsto P.g z (P.c xBar) →
          (∀ k, w k ∈ P.calM (x k) (z k)) →
          Tendsto w atTop (𝓝 wLim) →
          wLim ∈ P.calM xBar (P.c xBar) := by rfl

/-- Every AKKT-regular, AKKT-stationary point of a generalized program with $C^1$ objective $f$
is KKT-stationary. -/
theorem IsAKKTRegular.isKKTStationary {P : GeneralizedProgram E F} {xStar : E}
    (hf : ContDiff ℝ 1 P.f)
    (hreg : P.IsAKKTRegular xStar) (hakkt : P.IsAKKTStationary xStar) :
    P.IsKKTStationary xStar := by
  rw [isAKKTRegular_iff] at hreg
  rw [isAKKTStationary_iff] at hakkt
  rcases hakkt with ⟨-, x, y, z, hx, hz, hgrad_sum, hy_sub, -⟩
  have hcont_grad : Continuous (gradient P.f) := by
    have hfd : Continuous (fderiv ℝ P.f) := hf.continuous_fderiv one_ne_zero
    have heq : gradient P.f = fun u ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ P.f u) := by
      ext u; rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp hfd
  have hgrad_tend : Tendsto (fun k ↦ gradient P.f (x k)) atTop (𝓝 (gradient P.f xStar)) :=
    (hcont_grad.tendsto xStar).comp hx
  let w : ℕ → E := fun k ↦ (fderiv ℝ P.c (x k)).adjoint (y k)
  have hw_tend : Tendsto w atTop (𝓝 (-gradient P.f xStar)) := by
    have hsub := hgrad_sum.sub hgrad_tend
    simpa [w] using hsub
  have hw_mem : ∀ k, w k ∈ P.calM (x k) (z k) := fun k ↦
    mem_calM_iff.2 ⟨y k, hy_sub k, rfl⟩
  have hlim_mem : -gradient P.f xStar ∈ P.calM xStar (P.c xStar) :=
    hreg.2 x z w (-gradient P.f xStar) hx hz hw_mem hw_tend
  rw [mem_calM_iff] at hlim_mem
  rcases hlim_mem with ⟨yStar, hyStar, hy_eq⟩
  rw [isKKTStationary_iff]
  exact ⟨yStar, by rw [hy_eq, add_neg_cancel], hyStar⟩

end GeneralizedProgram

end KKTAndAKKT

end Papers.arxiv_2302_00363
