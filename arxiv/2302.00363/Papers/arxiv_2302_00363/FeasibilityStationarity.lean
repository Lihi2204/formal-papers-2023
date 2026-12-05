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

public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Papers.arxiv_2302_00363.ImplicitLagrangian

import PaperLib.Optimization.VariationalAnalysis.AsplundEnvelope
import PaperLib.Optimization.VariationalAnalysis.ForwardBackwardEnvelope
import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Feasibility Stationarity of Safeguarded Augmented Lagrangian Iterates

This module formalizes the infeasibility stationarity properties of primal accumulation points of
the safeguarded implicit augmented Lagrangian method with bounded inner tolerances
$\{\varepsilon_k\}$ for $\min_{x \in E} \varphi(x) := f(x) + g(c(x))$:

1. **Infeasibility objective and lifted model**: `GeneralizedProgram.feasDistSq` and
   `GeneralizedProgram.liftedFeasObj` ($\|c(x) - z\|^2 + \delta_{\mathrm{dom}\,g}(z)$), with
   `paramValue P.liftedFeasObj x = (P.feasDistSq x : EReal)` when $g$ is proper.
2. **Unconditional feasibility stationarity**: under `StandingAssumptions`, closed
   $\mathrm{dom}\,g$, bounded $\{\varepsilon_k\}$, and $x_{\varphi(j)} \to x^\ast$ in finite
   dimensions, there exists a metric projection $z^\ast \in \mathrm{dom}\,g$ of $c(x^\ast)$ with
   $c'(x^\ast)^\top (c(x^\ast) - z^\ast) = 0$,
   $c(x^\ast) - z^\ast \in \hat{N}_{\mathrm{dom}\,g}(z^\ast) \subseteq N_{\mathrm{dom}\,g}(z^\ast)$,
   and $(c(x^\ast) - z^\ast, 0) \in N_{\mathrm{epi}\,g}(z^\ast, g(z^\ast))$, certifying
   `IsUpsilonPair`, `IsUpsilonStationary`, joint M-stationarity of `liftedFeasObj`,
   $0 \in \hat{\partial}(-\mathrm{feasDistSq})(x^\ast)$,
   $0 \in \partial_{\mathrm{C}} \mathrm{feasDistSq}(x^\ast)$, and M-stationarity of `feasDistSq`
   when $\{\mu_k\}$ is bounded away from zero.
3. **Convex-domain repair**: when $\mathrm{dom}\,g$ is also convex,
   $\nabla \mathrm{feasDistSq}(x^\ast) = 0$ and $x^\ast$ is M-stationary for `feasDistSq`.
4. **Counterexample and infeasible convex witness**: on $E = \mathbb{R}$, $F = \mathbb{R}^2$ with
   $D = \{(1, 0), (-1, 0), (0, 1)\}$, $f = 0$, $c(x) = (x, 0)$, and $g = \delta_D$, all assumptions
   hold with $\varepsilon_k = 0$ and $x_k = 0$, yet $\mathrm{feasDistSq}(x) = (|x| - 1)^2$ fails
   M-stationarity at $0$ (`exists_almSequence_not_mStationary_feasibility`); a companion witness
   (`exists_infeasible_convex_almSequence_mStationary`) exhibits a strictly infeasible convex-domain
   M-stationary limit.

## Main declarations

- `GeneralizedProgram.feasDistSq`, `GeneralizedProgram.liftedFeasObj`,
  `GeneralizedProgram.paramValue_liftedFeasObj_eq_coe_feasDistSq`,
  `GeneralizedProgram.mem_paramArgmin_liftedFeasObj_iff`,
  `GeneralizedProgram.IsFeasible.isMStationary_feasDistSq`,
  `GeneralizedProgram.upsilonFiber_liftedFeasObj_eq_singleton`,
  `GeneralizedProgram.isUpsilonPair_liftedFeasObj_of_adjoint_eq_zero`,
  `GeneralizedProgram.zero_mem_innerFrechetSubdiff_neg_feasDistSq`,
  `GeneralizedProgram.zero_mem_clarkeGradSubdiff_feasDistSq`,
  `GeneralizedProgram.hasGradientAt_feasDistSq_of_convex`.
- `GeneralizedProgram.ALMSequence.exists_feasibility_stationary_pair`,
  `GeneralizedProgram.ALMSequence.exists_isUpsilonPair_liftedFeasObj`,
  `GeneralizedProgram.ALMSequence.isUpsilonStationary_liftedFeasObj`,
  `GeneralizedProgram.ALMSequence.hasGradientAt_feasDistSq_zero_of_convex`,
  `GeneralizedProgram.ALMSequence.isMStationary_feasDistSq_of_convex`.
- `exists_almSequence_not_mStationary_feasibility`,
  `exists_infeasible_convex_almSequence_mStationary`.

## Source correspondence

Anchored to `arXiv:2302.00363v1` (`TeX/Text/ALM/Convergence.tex`):

- , , ,
  , : `GeneralizedProgram.feasDistSq`,
  `GeneralizedProgram.liftedFeasObj`,
  `GeneralizedProgram.paramValue_liftedFeasObj_eq_coe_feasDistSq`,
  `GeneralizedProgram.comp_fst_mem_limitingNormalCone_epigraph_of_mem_paramArgmin`,
  `GeneralizedProgram.ALMSequence.exists_feasibility_stationary_pair`,
  `GeneralizedProgram.ALMSequence.exists_isUpsilonPair_liftedFeasObj`,
  `GeneralizedProgram.ALMSequence.isUpsilonStationary_liftedFeasObj`,
  `GeneralizedProgram.ALMSequence.zero_mem_innerFrechetSubdiff_neg_feasDistSq`,
  `GeneralizedProgram.ALMSequence.zero_mem_clarkeGradSubdiff_feasDistSq`,
  `GeneralizedProgram.ALMSequence.isMStationary_feasDistSq_of_μ_bddBelow`,
  `GeneralizedProgram.ALMSequence.hasGradientAt_feasDistSq_zero_of_convex`,
  `GeneralizedProgram.ALMSequence.isMStationary_feasDistSq_of_convex`.

## Formalization Notes

- In  (`TeX/Text/ALM/Convergence.tex`), the statement claims M-stationarity
  ($0 \in \partial p(x^\ast)$) of $p(x) := \mathrm{dist}^2(c(x), \mathrm{dom}\,g)$ for every primal
  accumulation point $x^\ast$ of  with bounded $\{\varepsilon_k\}$ and closed
  $\mathrm{dom}\,g$. When $\mu_k \to 0$, the proof establishes stationarity of a lifted pair
  $(x^\ast, z^\ast)$, certifying $0 \in \Upsilon(x^\ast)$, joint M-stationarity of `liftedFeasObj`,
  $0 \in \hat{\partial}(-p)(x^\ast)$, and $0 \in \partial_{\mathrm{C}} p(x^\ast)$, whereas
  $\partial p(x^\ast) \subseteq \Upsilon(x^\ast)$. Nonconvex
  $\mathrm{dom}\,g$ allows $0 \notin \partial p(x^\ast)$
  (`exists_almSequence_not_mStationary_feasibility`); convex $\mathrm{dom}\,g$ yields
  $\nabla p(x^\ast) = 0$ and $0 \in \partial p(x^\ast)$
  (`ALMSequence.isMStationary_feasDistSq_of_convex`).
-/

public section
namespace Papers.arxiv_2302_00363
open Filter Set VariationalAnalysis
open scoped Topology ENNReal NNReal InnerProductSpace

namespace GeneralizedProgram
/-! ### Infeasibility Objective and Lifted Feasibility Model -/
section InfeasibilityMetric
variable {E F : Type*}
/-- Squared distance from $c(x)$ to $\mathrm{dom}\,g = \{z \in F \mid g(z) < \top\}$. -/
noncomputable def feasDistSq [PseudoMetricSpace F] (P : GeneralizedProgram E F) (x : E) : ℝ :=
  Metric.infDist (P.c x) {z : F | P.g z < ⊤} ^ 2
/-- Definitional unfolding of `GeneralizedProgram.feasDistSq`. -/
theorem feasDistSq_def [PseudoMetricSpace F] (P : GeneralizedProgram E F) :
    P.feasDistSq = fun x ↦ Metric.infDist (P.c x) {z : F | P.g z < ⊤} ^ 2 := by rfl
@[simp, grind =] theorem feasDistSq_apply [PseudoMetricSpace F] (P : GeneralizedProgram E F)
    (x : E) : P.feasDistSq x = Metric.infDist (P.c x) {z : F | P.g z < ⊤} ^ 2 := by rfl
/-- Nonnegativity of `GeneralizedProgram.feasDistSq`. -/
theorem feasDistSq_nonneg [PseudoMetricSpace F] (P : GeneralizedProgram E F) (x : E) :
    0 ≤ P.feasDistSq x := sq_nonneg _
/-- Pointwise bound $\mathrm{feasDistSq}(x) \le \|c(x) - z\|^2$ for $z \in \mathrm{dom}\,g$. -/
theorem feasDistSq_le_norm_sub_sq [SeminormedAddCommGroup F] (P : GeneralizedProgram E F) (x : E)
    {z : F} (hz : P.g z < ⊤) : P.feasDistSq x ≤ ‖P.c x - z‖ ^ 2 := by
  rw [feasDistSq_apply, ← dist_eq_norm]
  exact pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem hz) 2
/-- Every feasible point of $P$ has zero squared infeasibility `feasDistSq x = 0`. -/
theorem feasDistSq_eq_zero_of_isFeasible [PseudoMetricSpace F] {P : GeneralizedProgram E F}
    {x : E} (hx : P.IsFeasible x) : P.feasDistSq x = 0 := by
  rw [feasDistSq_apply, Metric.infDist_zero_of_mem
    (show P.c x ∈ {z : F | P.g z < ⊤} from isFeasible_iff_g_lt_top.1 hx), zero_pow two_ne_zero]
/-- When $g$ is proper and $\mathrm{dom}\,g$ is closed, feasibility is `P.feasDistSq x = 0`. -/
theorem isFeasible_iff_feasDistSq_eq_zero [MetricSpace F] {P : GeneralizedProgram E F}
    (hg : IsProperPotential P.g) (hclosed : IsClosed {z : F | P.g z < ⊤}) {x : E} :
    P.IsFeasible x ↔ P.feasDistSq x = 0 := by
  refine ⟨feasDistSq_eq_zero_of_isFeasible, fun h0 ↦ ?_⟩
  obtain ⟨z₀, hz₀⟩ := hg.exists_ne_top; rw [feasDistSq_apply, sq_eq_zero_iff] at h0
  exact isFeasible_iff_g_lt_top.2
    ((hclosed.mem_iff_infDist_zero ⟨z₀, lt_top_iff_ne_top.2 hz₀⟩).2 h0)
private lemma mem_innerFrechetSubdiff_coe_of_hasFDerivAt [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {h : E → ℝ} {x d : E} (hd : HasFDerivAt h (innerSL ℝ d) x) :
    d ∈ innerFrechetSubdiff (fun y ↦ (h y : EReal)) x := by
  rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_coe_iff]
  intro ε hε; filter_upwards [hd.isLittleO.bound hε] with y hy
  rw [Real.norm_eq_abs] at hy; linarith [(abs_le.1 hy).1]
/-- Every feasible point $x^\ast$ globally minimizes `feasDistSq` and is M-stationary for it. -/
theorem IsFeasible.isMStationary_feasDistSq [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [PseudoMetricSpace F] {P : GeneralizedProgram E F} {xStar : E} (hx : P.IsFeasible xStar) :
    IsMStationary (fun x ↦ (P.feasDistSq x : EReal)) xStar := by
  rw [isMStationary_iff, mem_innerLimitingSubdiff_iff, map_zero]
  refine zero_mem_limitingSubdiff_of_isMinOn (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
    Filter.univ_mem (isMinOn_univ_iff.2 fun x ↦ ?_)
  rw [feasDistSq_eq_zero_of_isFeasible hx]; exact EReal.coe_le_coe_iff.2 (P.feasDistSq_nonneg x)
end InfeasibilityMetric

section LiftedFeasibilityModel
variable {E F : Type*} [SeminormedAddCommGroup F]
/-- Lifted bivariate feasibility objective $\|c(x) - z\|^2 + \delta_{\mathrm{dom}\,g}(z)$. -/
noncomputable def liftedFeasObj (P : GeneralizedProgram E F) (q : E × F) : EReal :=
  ((‖P.c q.1 - q.2‖ ^ 2 : ℝ) : EReal) + charIndicator {z : F | P.g z < ⊤} q.2
/-- Definitional unfolding of `GeneralizedProgram.liftedFeasObj`. -/
theorem liftedFeasObj_def (P : GeneralizedProgram E F) : P.liftedFeasObj = fun q : E × F ↦
    ((‖P.c q.1 - q.2‖ ^ 2 : ℝ) : EReal) + charIndicator {z : F | P.g z < ⊤} q.2 := by rfl
@[simp, grind =] theorem liftedFeasObj_apply (P : GeneralizedProgram E F) (q : E × F) :
    P.liftedFeasObj q =
      ((‖P.c q.1 - q.2‖ ^ 2 : ℝ) : EReal) + charIndicator {z : F | P.g z < ⊤} q.2 := by rfl
private lemma liftedFeasObj_eq_highOrderProxObj (P : GeneralizedProgram E F) (x : E) (z : F) :
    P.liftedFeasObj (x, z) =
      highOrderProxObj (charIndicator {w : F | P.g w < ⊤}) 2 (1 / 2) (P.c x) z := by
  rw [liftedFeasObj_apply, highOrderProxObj_apply, Real.rpow_two,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, div_one, add_comm]
private lemma paramValue_liftedFeasObj_eq_moreau (P : GeneralizedProgram E F) (x : E) :
    paramValue P.liftedFeasObj x =
      highOrderMoreauEnv (charIndicator {w : F | P.g w < ⊤}) 2 (1 / 2) (P.c x) := by
  rw [paramValue_eq_iInf, highOrderMoreauEnv_eq_iInf]
  exact iInf_congr (liftedFeasObj_eq_highOrderProxObj P x)
private lemma paramArgmin_liftedFeasObj_eq_highOrderProxOp (P : GeneralizedProgram E F) (x : E) :
    paramArgmin P.liftedFeasObj x =
      highOrderProxOp (charIndicator {w : F | P.g w < ⊤}) 2 (1 / 2) (P.c x) := by
  ext z; simp only [mem_paramArgmin_iff, mem_highOrderProxOp_iff,
    paramValue_liftedFeasObj_eq_moreau P x, liftedFeasObj_eq_highOrderProxObj P x z]
/-- When $g$ is proper, `paramValue P.liftedFeasObj x` equals `(P.feasDistSq x : EReal)`. -/
theorem paramValue_liftedFeasObj_eq_coe_feasDistSq {P : GeneralizedProgram E F}
    (hg : IsProperPotential P.g) (x : E) :
    paramValue P.liftedFeasObj x = (P.feasDistSq x : EReal) := by
  obtain ⟨z₀, hz₀⟩ := hg.exists_ne_top
  rw [paramValue_liftedFeasObj_eq_moreau,
    highOrderMoreauEnv_charIndicator ⟨z₀, lt_top_iff_ne_top.2 hz₀⟩ (by norm_num : (0 : ℝ) < 1 / 2),
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, div_one, feasDistSq_apply]
/-- Metric-projection characterization of `paramArgmin P.liftedFeasObj x`. -/
theorem mem_paramArgmin_liftedFeasObj_iff {P : GeneralizedProgram E F} {x : E} {z : F} :
    z ∈ paramArgmin P.liftedFeasObj x ↔
      P.g z < ⊤ ∧ ∀ w : F, P.g w < ⊤ → ‖P.c x - z‖ ≤ ‖P.c x - w‖ := by
  rw [paramArgmin_liftedFeasObj_eq_highOrderProxOp,
    mem_highOrderProxOp_charIndicator_two_iff (by norm_num : (0 : ℝ) < 1 / 2)]; rfl
/-- Any $z \in \mathrm{paramArgmin}\,P.\mathrm{liftedFeasObj}\,x$ attains
$\|c(x) - z\| = \mathrm{dist}(c(x), \mathrm{dom}\,g)$. -/
theorem norm_sub_eq_infDist_of_mem_paramArgmin_liftedFeasObj {P : GeneralizedProgram E F} {x : E}
    {z : F} (hz : z ∈ paramArgmin P.liftedFeasObj x) :
    ‖P.c x - z‖ = Metric.infDist (P.c x) {w : F | P.g w < ⊤} := by
  have hzD : z ∈ {w : F | P.g w < ⊤} := (mem_paramArgmin_liftedFeasObj_iff.1 hz).1
  rw [paramArgmin_liftedFeasObj_eq_highOrderProxOp,
    highOrderProxOp_charIndicator ⟨z, hzD⟩ (by norm_num : (0 : ℝ) < 1 / 2) (P.c x)] at hz
  rw [← dist_eq_norm]; exact hz.2
/-- Evaluating $\|c(x) - z\|^2$ on `paramArgmin` recovers `P.feasDistSq x`. -/
theorem feasDistSq_eq_of_mem_paramArgmin_liftedFeasObj {P : GeneralizedProgram E F} {x : E} {z : F}
    (hz : z ∈ paramArgmin P.liftedFeasObj x) : P.feasDistSq x = ‖P.c x - z‖ ^ 2 := by
  rw [feasDistSq_apply, norm_sub_eq_infDist_of_mem_paramArgmin_liftedFeasObj hz]
end LiftedFeasibilityModel

/-! ### Variational Calculus for Metric-Projection Stationary Pairs -/

section NormalConeProjection
variable {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {P : GeneralizedProgram E F}
/-- Any $z \in \mathrm{paramArgmin}\,P.\mathrm{liftedFeasObj}\,x$ satisfies
$c(x) - z \in \hat{N}_{\mathrm{dom}\,g}(z)$. -/
theorem sub_mem_innerFrechetNormalCone_of_mem_paramArgmin {x : E} {z : F}
    (hz : z ∈ paramArgmin P.liftedFeasObj x) :
    P.c x - z ∈ innerFrechetNormalCone {w : F | P.g w < ⊤} z :=
  let ⟨hzD, hmin⟩ := mem_paramArgmin_liftedFeasObj_iff.1 hz
  sub_mem_innerFrechetNormalCone_of_isMinOn_norm hzD hmin
/-- Any $z \in \mathrm{paramArgmin}\,P.\mathrm{liftedFeasObj}\,x$ satisfies
$c(x) - z \in N_{\mathrm{dom}\,g}(z)$. -/
theorem sub_mem_innerLimitingNormalCone_of_mem_paramArgmin {x : E} {z : F}
    (hz : z ∈ paramArgmin P.liftedFeasObj x) :
    P.c x - z ∈ innerLimitingNormalCone {w : F | P.g w < ⊤} z :=
  innerFrechetNormalCone_subset_innerLimitingNormalCone _ _
    (sub_mem_innerFrechetNormalCone_of_mem_paramArgmin hz)
/-- Horizontal epigraph regular normal inclusion $(c(x) - z, 0) \in \hat{N}_{\mathrm{epi}\,g}$
for $z \in \mathrm{paramArgmin}\,P.\mathrm{liftedFeasObj}\,x$ with $g(z) \ne \bot$. -/
theorem comp_fst_mem_frechetNormalCone_epigraph_of_mem_paramArgmin {x : E} {z : F}
    (hbot : P.g z ≠ ⊥) (hz : z ∈ paramArgmin P.liftedFeasObj x) :
    (innerSL ℝ (P.c x - z)).comp (ContinuousLinearMap.fst ℝ F ℝ) ∈
      frechetNormalCone (epigraph P.g) (z, (P.g z).toReal) := by
  have hzD : P.g z < ⊤ := (mem_paramArgmin_liftedFeasObj_iff.1 hz).1
  have hn := (mem_frechetNormalCone_iff_exists_pos.1
    (mem_innerFrechetNormalCone_iff.1 (sub_mem_innerFrechetNormalCone_of_mem_paramArgmin hz))).2
  refine mem_frechetNormalCone_iff_exists_pos.2
    ⟨mem_epigraph_iff.2 (EReal.coe_toReal hzD.ne hbot).ge, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := hn ε hε; refine ⟨δ, hδ, fun p hp hp_lt ↦ ?_⟩
  have hpD : P.g p.1 < ⊤ := (mem_epigraph_iff.1 hp).trans_lt (EReal.coe_lt_top p.2)
  have hfst_le : ‖p.1 - z‖ ≤ ‖p - (z, (P.g z).toReal)‖ := norm_fst_le (p - (z, (P.g z).toReal))
  exact (hball p.1 hpD (hfst_le.trans_lt hp_lt)).trans (mul_le_mul_of_nonneg_left hfst_le hε.le)
/-- Horizontal epigraph limiting normal inclusion $(c(x) - z, 0) \in N_{\mathrm{epi}\,g}(z, g(z))$
for $z \in \mathrm{paramArgmin}\,P.\mathrm{liftedFeasObj}\,x$ with $g(z) \ne \bot$. -/
theorem comp_fst_mem_limitingNormalCone_epigraph_of_mem_paramArgmin {x : E} {z : F}
    (hbot : P.g z ≠ ⊥) (hz : z ∈ paramArgmin P.liftedFeasObj x) :
    (innerSL ℝ (P.c x - z)).comp (ContinuousLinearMap.fst ℝ F ℝ) ∈
      limitingNormalCone (epigraph P.g) (z, (P.g z).toReal) :=
  frechetNormalCone_subset_limitingNormalCone _ _
    (comp_fst_mem_frechetNormalCone_epigraph_of_mem_paramArgmin hbot hz)
/-- Zero Fréchet gradient of `P.feasDistSq` at $x^\ast$ implies M-stationarity of $x^\ast$. -/
theorem isMStationary_feasDistSq_of_hasGradientAt_zero
    {E₁ F₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [PseudoMetricSpace F₁] {P₁ : GeneralizedProgram E₁ F₁} {xStar : E₁}
    (hg : HasGradientAt P₁.feasDistSq 0 xStar) :
    IsMStationary (fun x ↦ (P₁.feasDistSq x : EReal)) xStar :=
  isMStationary_iff.2 <| innerFrechetSubdiff_subset_innerLimitingSubdiff _ _
    (mem_innerFrechetSubdiff_coe_of_hasFDerivAt (hasGradientAt_iff_hasFDerivAt.1 hg))
end NormalConeProjection

section HilbertFeasibilityCalculus
private lemma contDiff_norm_c_sub_sq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {P : GeneralizedProgram E F}
    (hc : ContDiff ℝ 1 P.c) : ContDiff ℝ 1 (fun q : E × F ↦ ‖P.c q.1 - q.2‖ ^ 2) := by
  have hsq : ContDiff ℝ 1 (fun v : F ↦ ‖v‖ ^ 2) := by
    convert contDiff_norm_rpow (E := F) (p := (2 : ℝ)) one_lt_two using 1
    ext v; exact (Real.rpow_two ‖v‖).symm
  exact hsq.comp ((hc.comp contDiff_fst).sub contDiff_snd)
private lemma hasFDerivAt_norm_c_sub_sq_snd {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (v z : F) :
    HasFDerivAt (fun w ↦ ‖v - w‖ ^ 2) (-innerSL ℝ ((2 : ℝ) • (v - z))) z := by
  convert hasFDerivAt_rpow_norm_sub_div_right v z one_lt_two (by norm_num : (0 : ℝ) < 1 / 2) using 1
  · ext w; rw [Real.rpow_two, show (2 : ℝ) * (1 / 2) = 1 by norm_num, div_one]
  · ext w; change -⟪(2 : ℝ) • (v - z), w⟫_ℝ =
      -((1 / (1 / 2 : ℝ) * ‖v - z‖ ^ ((2 : ℝ) - 2)) * ⟪v - z, w⟫_ℝ)
    rw [real_inner_smul_left, sub_self, Real.rpow_zero]; ring
private lemma convex_epigraph_charIndicator {F : Type*} [AddCommMonoid F] [Module ℝ F]
    {D : Set F} (hconv : Convex ℝ D) :
    Convex ℝ {q : F × ℝ | charIndicator D q.1 ≤ (q.2 : EReal)} := by
  have hmem (q : F × ℝ) (hq : charIndicator D q.1 ≤ (q.2 : EReal)) : q.1 ∈ D ∧ 0 ≤ q.2 := by
    by_cases hm : q.1 ∈ D
    · rw [charIndicator_of_mem hm] at hq; exact ⟨hm, EReal.coe_nonneg.1 hq⟩
    · rw [charIndicator_of_notMem hm, top_le_iff] at hq; exact False.elim (EReal.coe_ne_top _ hq)
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  obtain ⟨h₁D, h₁nn⟩ := hmem q₁ hq₁; obtain ⟨h₂D, h₂nn⟩ := hmem q₂ hq₂
  change charIndicator D (a • q₁.1 + b • q₂.1) ≤ ((a * q₁.2 + b * q₂.2 : ℝ) : EReal)
  rw [charIndicator_of_mem (hconv h₁D h₂D ha hb hab)]
  exact EReal.coe_nonneg.2 (add_nonneg (mul_nonneg ha h₁nn) (mul_nonneg hb h₂nn))

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {P : GeneralizedProgram E F}

private lemma hasFDerivAt_norm_c_sub_sq_fst (hc : ContDiff ℝ 1 P.c) (x : E) (z : F) :
    HasFDerivAt (fun u ↦ ‖P.c u - z‖ ^ 2)
      (innerSL ℝ ((2 : ℝ) • (fderiv ℝ P.c x).adjoint (P.c x - z))) x := by
  convert (hasFDerivAt_rpow_norm_sub_div_left (P.c x) z one_lt_two
    (by norm_num : (0 : ℝ) < 1 / 2)).comp x (hc.differentiable one_ne_zero x).hasFDerivAt using 1
  · ext u; dsimp only [Function.comp_def]
    rw [Real.rpow_two, show (2 : ℝ) * (1 / 2) = 1 by norm_num, div_one]
  · ext d; change ⟪(2 : ℝ) • (fderiv ℝ P.c x).adjoint (P.c x - z), d⟫_ℝ =
      (1 / (1 / 2 : ℝ) * ‖P.c x - z‖ ^ ((2 : ℝ) - 2)) * ⟪P.c x - z, fderiv ℝ P.c x d⟫_ℝ
    rw [real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, sub_self, Real.rpow_zero]
    ring
/-- When $c$ is $C^1$ and $z \in \mathrm{paramArgmin}\,P.\mathrm{liftedFeasObj}\,x$, the fiber
`upsilonFiber P.liftedFeasObj x z` equals $\{2\,c'(x)^\top (c(x) - z)\}$. -/
theorem upsilonFiber_liftedFeasObj_eq_singleton (hc : ContDiff ℝ 1 P.c) {x : E} {z : F}
    (hz : z ∈ paramArgmin P.liftedFeasObj x) :
    upsilonFiber P.liftedFeasObj x z = {(2 : ℝ) • (fderiv ℝ P.c x).adjoint (P.c x - z)} := by
  ext v; rw [mem_upsilonFiber_iff, liftedFeasObj_def,
    mem_limitingSubdiff_add_snd_iff (contDiff_norm_c_sub_sq hc).contDiffAt, Set.mem_singleton_iff,
    (hasFDerivAt_norm_c_sub_sq_fst hc x z).fderiv, (hasFDerivAt_norm_c_sub_sq_snd (P.c x) z).fderiv,
    neg_neg, mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone
      (mem_paramArgmin_liftedFeasObj_iff.1 hz).1, ← mem_innerLimitingNormalCone_iff]
  exact ⟨fun h ↦ (InnerProductSpace.toDual ℝ E).injective (by ext u; exact congrArg (· u) h.1),
    fun hv ↦ ⟨by rw [hv], smul_mem_innerLimitingNormalCone (by norm_num : (0 : ℝ) ≤ 2)
      (sub_mem_innerLimitingNormalCone_of_mem_paramArgmin hz)⟩⟩
/-- When $c$ is $C^1$, any $z^\ast \in \mathrm{paramArgmin}\,P.\mathrm{liftedFeasObj}\,x^\ast$ with
$c'(x^\ast)^\top (c(x^\ast) - z^\ast) = 0$ forms an exact $\Upsilon$-stationary pair. -/
theorem isUpsilonPair_liftedFeasObj_of_adjoint_eq_zero (hc : ContDiff ℝ 1 P.c)
    {xStar : E} {zStar : F} (hz : zStar ∈ paramArgmin P.liftedFeasObj xStar)
    (hadj : (fderiv ℝ P.c xStar).adjoint (P.c xStar - zStar) = 0) :
    IsUpsilonPair P.liftedFeasObj xStar zStar := by
  rw [isUpsilonPair_iff, upsilonFiber_liftedFeasObj_eq_singleton hc hz, hadj, smul_zero]
  exact ⟨hz, Set.mem_singleton 0⟩
/-- Concave-side regular stationarity $0 \in \hat{\partial}(-\mathrm{feasDistSq})(x^\ast)$ from a
metric-projection stationary pair $(x^\ast, z^\ast)$. -/
theorem zero_mem_innerFrechetSubdiff_neg_feasDistSq (hc : ContDiff ℝ 1 P.c)
    {xStar : E} {zStar : F} (hz : zStar ∈ paramArgmin P.liftedFeasObj xStar)
    (hadj : (fderiv ℝ P.c xStar).adjoint (P.c xStar - zStar) = 0) :
    (0 : E) ∈ innerFrechetSubdiff (fun x ↦ (-P.feasDistSq x : EReal)) xStar := by
  have hzD : P.g zStar < ⊤ := (mem_paramArgmin_liftedFeasObj_iff.1 hz).1
  have hfd : HasFDerivAt (fun x : E ↦ -‖P.c x - zStar‖ ^ 2) (innerSL ℝ (0 : E)) xStar := by
    have h0 := (hasFDerivAt_norm_c_sub_sq_fst hc xStar zStar).neg
    rwa [hadj, smul_zero, map_zero, neg_zero, ← map_zero (innerSL ℝ)] at h0
  refine (mem_innerFrechetSubdiff_iff_exists_contDiff
    (f := fun x : E ↦ (-P.feasDistSq x : EReal)) (EReal.coe_ne_bot _) (EReal.coe_ne_top _)).2
    ⟨Set.univ, fun x : E ↦ -‖P.c x - zStar‖ ^ 2, Filter.univ_mem,
      ((contDiff_norm_c_sub_sq hc).comp (contDiff_id.prodMk contDiff_const)).neg,
      by rw [← EReal.coe_neg, EReal.toReal_coe, feasDistSq_eq_of_mem_paramArgmin_liftedFeasObj hz],
      hasGradientAt_iff_hasFDerivAt.2 hfd,
      fun v _ ↦ EReal.coe_le_coe_iff.2 (neg_le_neg (P.feasDistSq_le_norm_sub_sq v hzD))⟩
/-- Clarke stationarity $0 \in \partial_{\mathrm{C}} \mathrm{feasDistSq}(x^\ast)$ from a
metric-projection stationary pair $(x^\ast, z^\ast)$. -/
theorem zero_mem_clarkeGradSubdiff_feasDistSq (hc : ContDiff ℝ 1 P.c) {xStar : E} {zStar : F}
    (hz : zStar ∈ paramArgmin P.liftedFeasObj xStar)
    (hadj : (fderiv ℝ P.c xStar).adjoint (P.c xStar - zStar) = 0) :
    (0 : E) ∈ clarkeGradSubdiff P.feasDistSq xStar := by
  have hcl_neg : (0 : E) ∈ clarkeGradSubdiff (-P.feasDistSq) xStar :=
    frechetSubdiff_coe_subset_clarkeSubdiff (-P.feasDistSq) xStar
      (mem_innerFrechetSubdiff_iff.1 (zero_mem_innerFrechetSubdiff_neg_feasDistSq hc hz hadj))
  rwa [clarkeGradSubdiff_neg, Set.mem_neg, neg_zero] at hcl_neg
/-- Convex-domain Fréchet gradient formula: when $\mathrm{dom}\,g$ is closed and convex and $c$ is
$C^1$, for $z \in \mathrm{paramArgmin}\,P.\mathrm{liftedFeasObj}\,x$ the infeasibility
`P.feasDistSq` has Fréchet gradient $2\,c'(x)^\top (c(x) - z)$ at $x$. -/
theorem hasGradientAt_feasDistSq_of_convex (hclosed : IsClosed {z : F | P.g z < ⊤})
    (hconv : Convex ℝ {z : F | P.g z < ⊤}) (hc : ContDiff ℝ 1 P.c) {x : E} {z : F}
    (hz : z ∈ paramArgmin P.liftedFeasObj x) :
    HasGradientAt P.feasDistSq ((2 : ℝ) • (fderiv ℝ P.c x).adjoint (P.c x - z)) x := by
  let D : Set F := {w : F | P.g w < ⊤}
  have hzD : z ∈ D := (mem_paramArgmin_liftedFeasObj_iff.1 hz).1
  let ψ : F → EReal := charIndicator D
  have hψ_prop : IsProperPotential ψ := ⟨charIndicator_ne_bot D, z, by
    dsimp [ψ]; rw [charIndicator_of_mem hzD]; exact EReal.coe_ne_top 0⟩
  have hψ_conv := convex_epigraph_charIndicator hconv
  have hψ_lsc : LowerSemicontinuous ψ := lowerSemicontinuous_charIndicator_iff.2 hclosed
  have hlam : (0 : ℝ) < 1 / 2 := by norm_num
  have hm : z ∈ highOrderProxOp ψ 2 (1 / 2) (P.c x) := by
    rwa [← paramArgmin_liftedFeasObj_eq_highOrderProxOp]
  rw [highOrderProxOp_two_eq_singleton_proximalOp hψ_prop hψ_conv hψ_lsc hlam (P.c x),
    Set.mem_singleton_iff] at hm
  have hgrad_M := hasGradientAt_toReal_moreauYosida hψ_prop hψ_conv hψ_lsc
    (Real.toNNReal_pos.2 hlam) (P.c x)
  rw [Real.coe_toNNReal (1 / 2) hlam.le, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, ← hm,
    hasGradientAt_iff_hasFDerivAt] at hgrad_M
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hgrad_M.comp x (hc.differentiable one_ne_zero x).hasFDerivAt using 1
  · ext u; change P.feasDistSq u = (TauCeti.moreauYosida ψ (1 / 2 : ℝ).toNNReal (P.c u)).toReal
    rw [← highOrderMoreauEnv_two_eq_moreauYosida ψ hlam (P.c u),
      toReal_highOrderMoreauEnv_charIndicator ⟨z, hzD⟩ hlam (P.c u),
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, div_one, feasDistSq_apply]
  · ext d; change ⟪(2 : ℝ) • (fderiv ℝ P.c x).adjoint (P.c x - z), d⟫_ℝ =
      ⟪(2 : ℝ) • (P.c x - z), fderiv ℝ P.c x d⟫_ℝ
    rw [real_inner_smul_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
end HilbertFeasibilityCalculus

/-! ### Unconditional and Convex-Domain Feasibility Stationarity of ALM Iterates -/

namespace ALMSequence

section PenaltyFloorFeasibility
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {P : GeneralizedProgram E F}
/-- When $\{\mu_k\}$ is bounded away from zero and $\mathrm{dom}\,g$ is closed, any accumulation
point $x^\ast$ of $\{x_k\}$ with $c$ continuous is feasible and M-stationary for `feasDistSq`
without convexity of $\mathrm{dom}\,g$. -/
theorem isMStationary_feasDistSq_of_μ_bddBelow (hc : Continuous P.c)
    (hclosed : IsClosed {z : F | P.g z < ⊤}) (seq : P.ALMSequence)
    (hμ_min : ∃ μ_min > (0 : ℝ), ∀ k, μ_min ≤ seq.μ k) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {xStar : E} (hx : Tendsto (seq.x ∘ φ) atTop (𝓝 xStar)) :
    P.IsFeasible xStar ∧ IsMStationary (fun x ↦ (P.feasDistSq x : EReal)) xStar := by
  have hc_sub : Tendsto (fun j ↦ P.c (seq.x (φ j))) atTop (𝓝 (P.c xStar)) :=
    (hc.tendsto xStar).comp hx
  have hV_sub : Tendsto (fun j ↦ ‖P.c (seq.x (φ j)) - seq.z (φ j)‖) atTop (𝓝 0) :=
    ((seq.tendsto_V_zero_of_bddBelow hμ_min).comp hφ.tendsto_atTop).congr fun j ↦ seq.V_apply (φ j)
  have hz_tend : Tendsto (fun j ↦ seq.z (φ j)) atTop (𝓝 (P.c xStar)) := by
    simpa using hc_sub.sub (tendsto_zero_iff_norm_tendsto_zero.2 hV_sub)
  have hfeas : P.IsFeasible xStar := isFeasible_iff_g_lt_top.2
    (hclosed.mem_of_tendsto hz_tend (Eventually.of_forall fun j ↦ seq.g_z_lt_top (φ j)))
  exact ⟨hfeas, hfeas.isMStationary_feasDistSq⟩
end PenaltyFloorFeasibility
section FeasibilityConvergence
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {P : GeneralizedProgram E F}
private lemma continuous_gradient_of_contDiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ H).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
private lemma isBounded_range_of_tendsto {α : Type*} [SeminormedAddCommGroup α]
    {u : ℕ → α} {a : α} (hu : Tendsto u atTop (𝓝 a)) : Bornology.IsBounded (Set.range u) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (Metric.ball_mem_nhds a zero_lt_one))
  refine ((Set.finite_lt_nat N).image u |>.isBounded.union
    (Metric.isBounded_ball (x := a) (r := 1))).subset fun _ ⟨k, hk_eq⟩ ↦ hk_eq ▸
      if hk : k < N then Or.inl ⟨k, hk, rfl⟩ else Or.inr (hN k (not_lt.1 hk))
private lemma exists_norm_le_of_isBounded {α ι : Type*} [SeminormedAddCommGroup α] {u : ι → α}
    (hb : Bornology.IsBounded (Set.range u)) : ∃ B : ℝ, ∀ i, ‖u i‖ ≤ B := by
  obtain ⟨M, hM⟩ := hb.subset_closedBall (0 : α)
  refine ⟨max M 0, fun i ↦ le_trans ?_ (le_max_left M 0)⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hM (Set.mem_range_self i)
private lemma tendsto_smul_zero_of_norm_le {α : Type*} [SeminormedAddCommGroup α] [NormedSpace ℝ α]
    {μ : ℕ → ℝ} {u : ℕ → α} {B : ℝ} (hμ_nn : ∀ n, 0 ≤ μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (hu : ∀ n, ‖u n‖ ≤ B) : Tendsto (fun n ↦ μ n • u n) atTop (𝓝 (0 : α)) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using hμ.mul_const B))
  rw [norm_smul, Real.norm_of_nonneg (hμ_nn n)]; exact mul_le_mul_of_nonneg_left (hu n) (hμ_nn n)

/-- Unconditional repaired feasibility stationarity: under `StandingAssumptions`, closed
$\mathrm{dom}\,g$, and bounded $\{\varepsilon_k\}$, every accumulation point $x^\ast$ along
$x_{\varphi(j)} \to x^\ast$ admits a metric projection $z^\ast \in \mathrm{dom}\,g$ of $c(x^\ast)$
with $c'(x^\ast)^\top (c(x^\ast) - z^\ast) = 0$,
$c(x^\ast) - z^\ast \in \hat{N}_{\mathrm{dom}\,g}(z^\ast) \subseteq N_{\mathrm{dom}\,g}(z^\ast)$,
and $(c(x^\ast) - z^\ast, 0) \in N_{\mathrm{epi}\,g}(z^\ast, g(z^\ast))$. -/
theorem exists_feasibility_stationary_pair
    (hP : P.StandingAssumptions) (hclosed : IsClosed {z : F | P.g z < ⊤})
    (seq : P.ALMSequence) (hε_bdd : Bornology.IsBounded (Set.range seq.ε))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : E} (hx : Tendsto (seq.x ∘ φ) atTop (𝓝 xStar)) :
    ∃ zStar : F, P.g zStar < ⊤ ∧ (∀ w : F, P.g w < ⊤ → ‖P.c xStar - zStar‖ ≤ ‖P.c xStar - w‖) ∧
      zStar ∈ paramArgmin P.liftedFeasObj xStar ∧
      (fderiv ℝ P.c xStar).adjoint (P.c xStar - zStar) = 0 ∧
      P.c xStar - zStar ∈ innerFrechetNormalCone {z : F | P.g z < ⊤} zStar ∧
      P.c xStar - zStar ∈ innerLimitingNormalCone {z : F | P.g z < ⊤} zStar ∧
      (innerSL ℝ (P.c xStar - zStar)).comp (ContinuousLinearMap.fst ℝ F ℝ) ∈
        limitingNormalCone (epigraph P.g) (zStar, (P.g zStar).toReal) := by
  have hc_sub : Tendsto (fun j ↦ P.c (seq.x (φ j))) atTop (𝓝 (P.c xStar)) :=
    (hP.contDiff_c.continuous.tendsto xStar).comp hx
  rcases seq.bddBelow_pos_or_tendsto_zero with hμ_min | hμ_zero
  · obtain ⟨hfeas, -⟩ :=
      seq.isMStationary_feasDistSq_of_μ_bddBelow hP.contDiff_c.continuous hclosed hμ_min hφ hx
    have hzStar_dom : P.g (P.c xStar) < ⊤ := isFeasible_iff_g_lt_top.1 hfeas
    have hmin (w : F) (_ : P.g w < ⊤) : ‖P.c xStar - P.c xStar‖ ≤ ‖P.c xStar - w‖ := by
      rw [sub_self, norm_zero]; exact norm_nonneg _
    have harg := mem_paramArgmin_liftedFeasObj_iff.2 ⟨hzStar_dom, hmin⟩
    exact ⟨P.c xStar, hzStar_dom, hmin, harg, by rw [sub_self, map_zero],
      sub_mem_innerFrechetNormalCone_of_mem_paramArgmin harg,
      sub_mem_innerLimitingNormalCone_of_mem_paramArgmin harg,
      comp_fst_mem_limitingNormalCone_epigraph_of_mem_paramArgmin (hP.proper_g.ne_bot _) harg⟩
  · have hμ_sub : Tendsto (fun j ↦ seq.μ (φ j)) atTop (𝓝 0) := hμ_zero.comp hφ.tendsto_atTop
    obtain ⟨B_y, hyHat_le⟩ := exists_norm_le_of_isBounded
      (seq.hY_bdd.subset (by rintro _ ⟨k, rfl⟩; exact seq.hyHat_mem k))
    have hμyHat_zero := tendsto_smul_zero_of_norm_le (fun j ↦ (seq.μ_pos (φ j)).le) hμ_sub
      (fun j ↦ hyHat_le (φ j))
    let v : ℕ → F := fun j ↦ P.c (seq.x (φ j)) + seq.μ (φ j) • seq.yHat (φ j)
    have hv_tend : Tendsto v atTop (𝓝 (P.c xStar)) := by simpa [v] using hc_sub.add hμyHat_zero
    have hz_prox (j : ℕ) : seq.z (φ j) ∈ highOrderProxOp P.g 2 (seq.μ (φ j)) (v j) := by
      rw [← P.alOracle_eq_highOrderProxOp (seq.μ_pos (φ j)) (seq.x (φ j)) (seq.yHat (φ j))]
      exact seq.z_mem_alOracle (φ j)
    have hz_bdd : Bornology.IsBounded (Set.range (fun j ↦ seq.z (φ j))) :=
      isBounded_of_mem_highOrderProxOp_two_tendsto_zero hP.proper_g hP.proxBounded_g
        (fun j ↦ seq.μ_pos (φ j)) hμ_sub (isBounded_range_of_tendsto hv_tend) hz_prox
    obtain ⟨zStar, -, ψ, hψ, hz_n⟩ :=
      tendsto_subseq_of_bounded hz_bdd (fun j ↦ Set.mem_range_self j)
    have hn : StrictMono (φ ∘ ψ) := hφ.comp hψ
    have hzStar_dom : P.g zStar < ⊤ :=
      hclosed.mem_of_tendsto hz_n (Eventually.of_forall fun m ↦ seq.g_z_lt_top (φ (ψ m)))
    obtain ⟨c_pb, hc_nn, b_pb, hpb_min⟩ :=
      (isHighOrderProxBounded_iff_exists_rpow_lower_bound one_lt_two).1 hP.proxBounded_g
    obtain ⟨R, hz_norm⟩ := exists_norm_le_of_isBounded hz_bdd
    have hmin (w : F) (hw : P.g w < ⊤) : ‖P.c xStar - zStar‖ ≤ ‖P.c xStar - w‖ := by
      let K_w : ℝ := (P.g w).toReal - (b_pb - c_pb * R ^ 2)
      have hsq_le (m : ℕ) : ‖v (ψ m) - seq.z (φ (ψ m))‖ ^ 2 ≤
          ‖v (ψ m) - w‖ ^ 2 + 2 * seq.μ (φ (ψ m)) * K_w := by
        have hprox_m := hz_prox (ψ m)
        have hopt := isMinOn_univ_iff.1 (isMinOn_highOrderProxObj_of_mem_highOrderProxOp hprox_m) w
        have hzb := apply_ne_bot_of_mem_highOrderProxOp hprox_m
        have hzt := apply_ne_top_of_mem_highOrderProxOp hprox_m
        rw [highOrderProxObj_apply, highOrderProxObj_apply, ← EReal.coe_toReal hzt hzb,
          ← EReal.coe_toReal hw.ne (hP.proper_g.ne_bot w), ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff, Real.rpow_two, Real.rpow_two] at hopt
        have hlb_z : b_pb - c_pb * R ^ 2 ≤ (P.g (seq.z (φ (ψ m)))).toReal := by
          have h1 := hpb_min (seq.z (φ (ψ m)))
          rw [← EReal.coe_toReal hzt hzb, EReal.coe_le_coe_iff, Real.rpow_two] at h1
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hz_norm (ψ m)) 2]
        have h2μ : 0 < 2 * seq.μ (φ (ψ m)) := by linarith [seq.μ_pos (φ (ψ m))]
        have hmul := mul_le_mul_of_nonneg_left ((add_le_add hlb_z le_rfl).trans hopt) h2μ.le
        rw [mul_add, mul_add, mul_div_cancel₀ _ h2μ.ne', mul_div_cancel₀ _ h2μ.ne'] at hmul
        dsimp only [K_w]; linarith
      have hv_m : Tendsto (fun m ↦ v (ψ m)) atTop (𝓝 (P.c xStar)) := hv_tend.comp hψ.tendsto_atTop
      have hlhs := (((hv_m.sub hz_n).norm).pow 2 :
        Tendsto (fun m ↦ ‖v (ψ m) - seq.z (φ (ψ m))‖ ^ 2) atTop (𝓝 (‖P.c xStar - zStar‖ ^ 2)))
      have hrhs : Tendsto (fun m ↦ ‖v (ψ m) - w‖ ^ 2 + 2 * seq.μ (φ (ψ m)) * K_w) atTop
          (𝓝 (‖P.c xStar - w‖ ^ 2)) := by
        simpa using (((hv_m.sub tendsto_const_nhds).norm).pow 2).add
          ((tendsto_const_nhds.mul (hμ_zero.comp hn.tendsto_atTop)).mul_const K_w)
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
        (le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hsq_le))
    have harg := mem_paramArgmin_liftedFeasObj_iff.2 ⟨hzStar_dom, hmin⟩
    obtain ⟨B_ε, hε_norm⟩ := exists_norm_le_of_isBounded hε_bdd
    let η : ℕ → E := fun k ↦ gradient P.f (seq.x k) + (fderiv ℝ P.c (seq.x k)).adjoint (seq.y k)
    have hμ_m : Tendsto (fun m ↦ seq.μ (φ (ψ m))) atTop (𝓝 0) := hμ_zero.comp hn.tendsto_atTop
    have hμη_zero := tendsto_smul_zero_of_norm_le (u := fun m ↦ η (φ (ψ m)))
      (fun m ↦ (seq.μ_pos (φ (ψ m))).le) hμ_m fun m ↦
      (seq.dual_residual_le hP.contDiff_f hP.contDiff_c (φ (ψ m))).trans
        ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hε_norm (φ (ψ m))))
    have hx_n : Tendsto (fun m ↦ seq.x (φ (ψ m))) atTop (𝓝 xStar) := hx.comp hψ.tendsto_atTop
    have hμgrad_zero :
        Tendsto (fun m ↦ seq.μ (φ (ψ m)) • gradient P.f (seq.x (φ (ψ m)))) atTop (𝓝 (0 : E)) := by
      simpa using hμ_m.smul
        ((continuous_gradient_of_contDiff hP.contDiff_f).tendsto xStar |>.comp hx_n)
    have hadj_zero : Tendsto
        (fun m ↦ (fderiv ℝ P.c (seq.x (φ (ψ m)))).adjoint (seq.μ (φ (ψ m)) • seq.y (φ (ψ m))))
        atTop (𝓝 (0 : E)) := by
      have hsub := hμη_zero.sub hμgrad_zero; rw [sub_zero] at hsub
      exact hsub.congr fun m ↦ by dsimp only [η]; rw [smul_add, add_sub_cancel_left, map_smul]
    have hμy_tend :
        Tendsto (fun m ↦ seq.μ (φ (ψ m)) • seq.y (φ (ψ m))) atTop (𝓝 (P.c xStar - zStar)) :=
      ((hv_tend.comp hψ.tendsto_atTop).sub hz_n).congr fun m ↦ by
        rw [seq.y_apply, smul_add, smul_smul, mul_inv_cancel₀ (seq.μ_pos (φ (ψ m))).ne', one_smul]
        dsimp only [v, Function.comp_apply]; abel
    have hadj_lim : Tendsto
        (fun m ↦ (fderiv ℝ P.c (seq.x (φ (ψ m)))).adjoint (seq.μ (φ (ψ m)) • seq.y (φ (ψ m))))
        atTop (𝓝 ((fderiv ℝ P.c xStar).adjoint (P.c xStar - zStar))) :=
      isBoundedBilinearMap_apply.continuous.tendsto
        ((fderiv ℝ P.c xStar).adjoint, P.c xStar - zStar) |>.comp
        ((((ContinuousLinearMap.adjoint.continuous.comp
          (hP.contDiff_c.continuous_fderiv one_ne_zero)).tendsto xStar).comp hx_n).prodMk_nhds
          hμy_tend)
    exact ⟨zStar, hzStar_dom, hmin, harg, tendsto_nhds_unique hadj_lim hadj_zero,
      sub_mem_innerFrechetNormalCone_of_mem_paramArgmin harg,
      sub_mem_innerLimitingNormalCone_of_mem_paramArgmin harg,
      comp_fst_mem_limitingNormalCone_epigraph_of_mem_paramArgmin (hP.proper_g.ne_bot _) harg⟩
/-- Existence of $z^\ast$ forming an exact $\Upsilon$-stationary pair and joint M-stationary point
for `P.liftedFeasObj` at any accumulation point $x^\ast$. -/
theorem exists_isUpsilonPair_liftedFeasObj
    (hP : P.StandingAssumptions) (hclosed : IsClosed {z : F | P.g z < ⊤}) (seq : P.ALMSequence)
    (hε_bdd : Bornology.IsBounded (Set.range seq.ε)) {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : E}
    (hx : Tendsto (seq.x ∘ φ) atTop (𝓝 xStar)) :
    ∃ zStar : F, IsUpsilonPair P.liftedFeasObj xStar zStar ∧
      IsMStationary (fun q : WithLp 2 (E × F) ↦ P.liftedFeasObj q.ofLp)
        (WithLp.toLp 2 (xStar, zStar)) := by
  obtain ⟨zStar, -, -, harg, hadj, -, -, -⟩ :=
    seq.exists_feasibility_stationary_pair hP hclosed hε_bdd hφ hx
  have hpair := isUpsilonPair_liftedFeasObj_of_adjoint_eq_zero hP.contDiff_c harg hadj
  exact ⟨zStar, hpair, hpair.isMStationary⟩
/-- Parametric $\Upsilon$-stationarity of any accumulation point $x^\ast$ for `P.liftedFeasObj`. -/
theorem isUpsilonStationary_liftedFeasObj
    (hP : P.StandingAssumptions) (hclosed : IsClosed {z : F | P.g z < ⊤}) (seq : P.ALMSequence)
    (hε_bdd : Bornology.IsBounded (Set.range seq.ε)) {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : E}
    (hx : Tendsto (seq.x ∘ φ) atTop (𝓝 xStar)) : IsUpsilonStationary P.liftedFeasObj xStar :=
  (seq.exists_isUpsilonPair_liftedFeasObj hP hclosed hε_bdd hφ hx).choose_spec.1.isUpsilonStationary
/-- Concave-side regular stationarity $0 \in \hat{\partial}(-\mathrm{feasDistSq})(x^\ast)$ at any
accumulation point $x^\ast$. -/
theorem zero_mem_innerFrechetSubdiff_neg_feasDistSq
    (hP : P.StandingAssumptions) (hclosed : IsClosed {z : F | P.g z < ⊤}) (seq : P.ALMSequence)
    (hε_bdd : Bornology.IsBounded (Set.range seq.ε)) {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : E}
    (hx : Tendsto (seq.x ∘ φ) atTop (𝓝 xStar)) :
    (0 : E) ∈ innerFrechetSubdiff (fun x ↦ (-P.feasDistSq x : EReal)) xStar :=
  let ⟨_, _, _, harg, hadj, _, _, _⟩ :=
    seq.exists_feasibility_stationary_pair hP hclosed hε_bdd hφ hx
  GeneralizedProgram.zero_mem_innerFrechetSubdiff_neg_feasDistSq hP.contDiff_c harg hadj
/-- Clarke stationarity $0 \in \partial_{\mathrm{C}} \mathrm{feasDistSq}(x^\ast)$ at any
accumulation point $x^\ast$. -/
theorem zero_mem_clarkeGradSubdiff_feasDistSq
    (hP : P.StandingAssumptions) (hclosed : IsClosed {z : F | P.g z < ⊤}) (seq : P.ALMSequence)
    (hε_bdd : Bornology.IsBounded (Set.range seq.ε)) {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : E}
    (hx : Tendsto (seq.x ∘ φ) atTop (𝓝 xStar)) : (0 : E) ∈ clarkeGradSubdiff P.feasDistSq xStar :=
  let ⟨_, _, _, harg, hadj, _, _, _⟩ :=
    seq.exists_feasibility_stationary_pair hP hclosed hε_bdd hφ hx
  GeneralizedProgram.zero_mem_clarkeGradSubdiff_feasDistSq hP.contDiff_c harg hadj
/-- Convex-domain Fréchet stationarity repair: when $\mathrm{dom}\,g$ is also convex,
`P.feasDistSq` has Fréchet gradient $0$ at every accumulation point $x^\ast$. -/
theorem hasGradientAt_feasDistSq_zero_of_convex
    (hP : P.StandingAssumptions) (hclosed : IsClosed {z : F | P.g z < ⊤})
    (hconv : Convex ℝ {z : F | P.g z < ⊤}) (seq : P.ALMSequence)
    (hε_bdd : Bornology.IsBounded (Set.range seq.ε)) {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : E}
    (hx : Tendsto (seq.x ∘ φ) atTop (𝓝 xStar)) : HasGradientAt P.feasDistSq 0 xStar := by
  obtain ⟨zStar, -, -, harg, hadj, -, -, -⟩ :=
    seq.exists_feasibility_stationary_pair hP hclosed hε_bdd hφ hx
  have hgrad := hasGradientAt_feasDistSq_of_convex hclosed hconv hP.contDiff_c harg
  rwa [hadj, smul_zero] at hgrad
/-- Convex-domain M-stationarity repair: when $\mathrm{dom}\,g$ is also convex, every accumulation
point $x^\ast$ is M-stationary for `fun x ↦ (P.feasDistSq x : EReal)`. -/
theorem isMStationary_feasDistSq_of_convex
    (hP : P.StandingAssumptions) (hclosed : IsClosed {z : F | P.g z < ⊤})
    (hconv : Convex ℝ {z : F | P.g z < ⊤}) (seq : P.ALMSequence)
    (hε_bdd : Bornology.IsBounded (Set.range seq.ε)) {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : E}
    (hx : Tendsto (seq.x ∘ φ) atTop (𝓝 xStar)) :
    IsMStationary (fun x ↦ (P.feasDistSq x : EReal)) xStar :=
  isMStationary_feasDistSq_of_hasGradientAt_zero
    (seq.hasGradientAt_feasDistSq_zero_of_convex hP hclosed hconv hε_bdd hφ hx)
end FeasibilityConvergence
end ALMSequence
end GeneralizedProgram

/-! ### Nonconvex Feasibility M-Stationarity Counterexample and Convex Infeasible Witness -/
section CounterexampleAndWitness
private noncomputable abbrev vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
private lemma norm_sq_vec2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    ‖vec2 a₁ b₁ - vec2 a₂ b₂‖ ^ 2 = (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [vec2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
private lemma exists_const_zero_tol_almSequence_charIndicator
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {c : E → F} (hc : ContDiff ℝ 1 c) {D : Set F} (hD_cl : IsClosed D)
    {xFeas x₀ : E} (hfeas : c xFeas ∈ D) {z₀ : F} (hz₀ : z₀ ∈ D)
    (hmin : ∀ w ∈ D, ‖c x₀ - z₀‖ ≤ ‖c x₀ - w‖) (hnorm : ‖c x₀ - z₀‖ = 1)
    (hadj : (fderiv ℝ c x₀).adjoint (c x₀ - z₀) = 0) :
    let P : GeneralizedProgram E F := { f := 0, c := c, g := charIndicator D }
    P.StandingAssumptions ∧ {z : F | P.g z < ⊤} = D ∧ IsClosed {z : F | P.g z < ⊤} ∧
      ∃ seq : P.ALMSequence, seq.ε = 0 ∧ Bornology.IsBounded (Set.range seq.ε) ∧
        seq.x = (fun _ ↦ x₀) ∧ Tendsto seq.x atTop (𝓝 x₀) := by
  intro P
  have hdom_eq : {z : F | P.g z < ⊤} = D := by
    ext z; simp [P, lt_top_iff_ne_top, charIndicator_eq_top_iff]
  have hP : P.StandingAssumptions :=
    { contDiff_f := contDiff_const, contDiff_c := hc
      proper_g := ⟨charIndicator_ne_bot D, z₀, by dsimp [P]; rw [charIndicator_of_mem hz₀]; simp⟩
      lsc_g := lowerSemicontinuous_charIndicator_iff.2 hD_cl
      proxBounded_g := isHighOrderProxBounded_iff_pos_threshold.2
        (by dsimp [P]; rw [highOrderProxThreshold_charIndicator]; exact ENNReal.zero_lt_top)
      inf_obj_gt_bot := (EReal.bot_lt_coe 0).trans_le (le_iInf fun x ↦ by
        simp [GeneralizedProgram.obj_apply, P, charIndicator_nonneg])
      inf_obj_lt_top := (iInf_le _ xFeas).trans_lt (by
        rw [GeneralizedProgram.obj_apply]; dsimp [P]; rw [charIndicator_of_mem hfeas]; simp) }
  let μSeq : ℕ → ℝ | 0 => 1 | k + 1 => (1 / 2 : ℝ) ^ k
  have hμ_pos : ∀ k, 0 < μSeq k | 0 => zero_lt_one | _ + 1 => by dsimp [μSeq]; positivity
  have hgrad_f : gradient P.f x₀ = 0 := (hasGradientAt_const x₀ (0 : ℝ)).gradient
  have hsubprob (k : ℕ) :
      IsApproxUpsilonPair (fun q : E × F ↦ P.explicitAL (μSeq k) q.1 q.2 0) 0 x₀ z₀ := by
    rw [GeneralizedProgram.isApproxUpsilonPair_explicitAL_iff hP.contDiff_f hP.contDiff_c
      (hμ_pos k), P.alOracle_eq_highOrderProxOp (hμ_pos k) x₀ 0, smul_zero, add_zero]
    refine ⟨(mem_highOrderProxOp_charIndicator_two_iff (hμ_pos k)).2 ⟨hz₀, hmin⟩, ?_⟩
    dsimp only [P] at hgrad_f ⊢
    rw [hgrad_f, zero_add, zero_add, map_smul, hadj, smul_zero, norm_zero]
  let seq : P.ALMSequence :=
    { μ₀ := 1, hμ₀ := zero_lt_one, θ := 1 / 2, hθ_pos := by norm_num, hθ_lt_one := by norm_num
      κ := 1 / 2, hκ_pos := by norm_num, hκ_lt_one := by norm_num
      Y := {0}, hY_nonempty := Set.singleton_nonempty 0, hY_bdd := Bornology.isBounded_singleton
      yHat := 0, hyHat_mem := fun _ ↦ Set.mem_singleton 0, ε := 0, hε_nonneg := fun _ ↦ le_rfl
      x := fun _ ↦ x₀, z := fun _ ↦ z₀, μ := μSeq
      subproblem := hsubprob, μ_zero := rfl, μ_one := by simp [μSeq]
      μ_succ := fun k ↦ by
        change μSeq (k + 2) =
          if ‖c x₀ - z₀‖ ≤ (1 / 2 : ℝ) * ‖c x₀ - z₀‖ then μSeq (k + 1) else (1 / 2) * μSeq (k + 1)
        rw [hnorm]; split_ifs with hcond <;> [norm_num at hcond; (dsimp [μSeq]; ring)] }
  exact ⟨hP, hdom_eq, hdom_eq ▸ hD_cl, seq, rfl,
    Bornology.isBounded_singleton.subset (by rintro _ ⟨_, rfl⟩; exact Set.mem_singleton (0 : ℝ)),
    rfl, tendsto_const_nhds⟩
private lemma half_le_abs_of_mem_innerFrechetSubdiff_abs_sub_one_sq {a g : ℝ} (ha : |a| < 1 / 2)
    (hg : g ∈ innerFrechetSubdiff (fun x : ℝ ↦ (((|x| - 1) ^ 2 : ℝ) : EReal)) a) :
    1 / 2 ≤ |g| := by
  obtain ⟨δ, hδ, hloc⟩ := (mem_innerFrechetSubdiff_iff_exists_pos.1 hg).2.2 (1 / 4) (by norm_num)
  let s : ℝ := min (δ / 2) (1 / 4)
  have hs_pos : 0 < s := lt_min (half_pos hδ) (by norm_num)
  have hs_le : s ≤ 1 / 4 := min_le_right _ _
  have hs_lt : s < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hstep (x : ℝ) (hx : |x - a| < δ) :
      -(1 / 4) * |x - a| ≤ (|x| - 1) ^ 2 - (|a| - 1) ^ 2 - g * (x - a) := by
    have h := EReal.coe_le_coe_iff.1 (hloc x (by rwa [Real.norm_eq_abs]))
    rw [EReal.toReal_coe, Real.norm_eq_abs, show ⟪g, x - a⟫_ℝ = g * (x - a) by simp [mul_comm]] at h
    linarith
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · have h := hstep (a - s) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hs_pos]; exact hs_lt)
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos hs_pos, abs_of_neg ha_neg,
      abs_of_neg (by linarith : a - s < 0)] at h
    exact (by nlinarith [(abs_lt.1 ha).1] : 1 / 2 ≤ g).trans (le_abs_self g)
  · have hp := hstep s (by rw [sub_zero, abs_of_pos hs_pos]; exact hs_lt)
    have hn := hstep (-s) (by rw [sub_zero, abs_neg, abs_of_pos hs_pos]; exact hs_lt)
    rw [abs_zero, sub_zero, abs_of_pos hs_pos] at hp
    rw [abs_zero, sub_zero, abs_neg, abs_of_pos hs_pos] at hn; nlinarith
  · have h := hstep (a + s) (by rw [add_sub_cancel_left, abs_of_pos hs_pos]; exact hs_lt)
    rw [add_sub_cancel_left, abs_of_pos hs_pos, abs_of_pos ha_pos,
      abs_of_pos (by linarith : 0 < a + s)] at h
    exact (by nlinarith [(abs_lt.1 ha).2] : 1 / 2 ≤ -g).trans (neg_le_abs g)
private lemma zero_notMem_innerLimitingSubdiff_abs_sub_one_sq :
    (0 : ℝ) ∉ innerLimitingSubdiff (fun x : ℝ ↦ (((|x| - 1) ^ 2 : ℝ) : EReal)) 0 := by
  intro h0; obtain ⟨-, -, u, d, hmem, hu, -, hd⟩ := mem_innerLimitingSubdiff_iff_exists_seq.1 h0
  have hb := Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨n, hun, hdn⟩ := ((hu.eventually hb).and (hd.eventually hb)).exists
  rw [dist_zero_right, Real.norm_eq_abs] at hun hdn
  linarith [half_le_abs_of_mem_innerFrechetSubdiff_abs_sub_one_sq hun (hmem n)]
/-- Counterexample showing that without convexity of $\mathrm{dom}\,g$, `StandingAssumptions`,
closedness of $\mathrm{dom}\,g$, bounded inner tolerances $\varepsilon_k = 0$, and primal
convergence $x_k \to 0$ do not imply M-stationarity of $0$ for `P.feasDistSq`. -/
theorem exists_almSequence_not_mStationary_feasibility :
    ∃ (P : GeneralizedProgram ℝ (EuclideanSpace ℝ (Fin 2))) (seq : P.ALMSequence),
      P.StandingAssumptions ∧ IsClosed {z : EuclideanSpace ℝ (Fin 2) | P.g z < ⊤} ∧
      seq.ε = 0 ∧ Bornology.IsBounded (Set.range seq.ε) ∧ Tendsto seq.x atTop (𝓝 (0 : ℝ)) ∧
      ¬ IsMStationary (fun x : ℝ ↦ (P.feasDistSq x : EReal)) 0 := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let e₀ : E2 := vec2 1 0; let e₁ : E2 := vec2 0 1; let D : Set E2 := {e₀, vec2 (-1) 0, e₁}
  let Lc : ℝ →L[ℝ] E2 := (ContinuousLinearMap.id ℝ ℝ).smulRight e₀
  have hLc (x : ℝ) : Lc x = vec2 x 0 := by
    ext i; fin_cases i <;> simp [Lc, e₀, vec2, WithLp.ofLp_smul 2]
  have hD_cl : IsClosed D := ((Set.finite_singleton e₁).insert (vec2 (-1) 0) |>.insert e₀).isClosed
  have he₀ : e₀ ∈ D := Set.mem_insert _ _
  have he₁ : e₁ ∈ D := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hv0 : ‖Lc 0 - e₁‖ = 1 := by
    have hsq : ‖Lc 0 - e₁‖ ^ 2 = 1 := by rw [hLc 0]; dsimp [e₁]; rw [norm_sq_vec2_sub]; norm_num
    nlinarith [norm_nonneg (Lc 0 - e₁)]
  have hmin0 (w : E2) (hw : w ∈ D) : ‖Lc 0 - e₁‖ ≤ ‖Lc 0 - w‖ := by
    have hw_sq : ‖Lc 0 - w‖ ^ 2 = 1 := by
      rw [hLc 0]
      rcases hw with rfl | rfl | rfl <;> (try dsimp [e₀, e₁]) <;> rw [norm_sq_vec2_sub] <;> norm_num
    rw [hv0, show ‖Lc 0 - w‖ = 1 by nlinarith [norm_nonneg (Lc 0 - w)]]
  have hadj0 : (fderiv ℝ Lc 0).adjoint (Lc 0 - e₁) = 0 := by
    rw [Lc.fderiv]; refine ext_inner_right ℝ fun s : ℝ ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left, hLc 0, hLc s, PiLp.inner_apply]
    simp [Fin.sum_univ_two, e₁, vec2, WithLp.ofLp_sub 2]
  obtain ⟨hP, hdom_eq, hclosed, seq, hε0, hε_bdd, -, hx_tend⟩ :=
    exists_const_zero_tol_almSequence_charIndicator Lc.contDiff hD_cl (xFeas := 1)
      (by rw [hLc 1]; exact he₀) he₁ hmin0 hv0 hadj0
  let P : GeneralizedProgram ℝ E2 := { f := 0, c := Lc, g := charIndicator D }
  have hfeas_eq : P.feasDistSq = fun x : ℝ ↦ (|x| - 1) ^ 2 := by
    ext x; let zx : E2 := if 0 ≤ x then e₀ else vec2 (-1) 0
    have hzx_dom : P.g zx < ⊤ := by
      change zx ∈ {z : E2 | P.g z < ⊤}; rw [hdom_eq]; dsimp [zx]
      split_ifs <;> [exact he₀; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)]
    have hzx_sq : ‖P.c x - zx‖ ^ 2 = (|x| - 1) ^ 2 := by
      change ‖Lc x - zx‖ ^ 2 = _; rw [hLc x]; dsimp [zx]; split_ifs with hx
      · dsimp [e₀]; rw [norm_sq_vec2_sub, abs_of_nonneg hx]; ring
      · rw [norm_sq_vec2_sub, abs_of_neg (not_le.1 hx)]; ring
    have hexp : (|x| - 1) ^ 2 = x ^ 2 - 2 * |x| + 1 := by rw [← sq_abs x]; ring
    have hmin_x (w : E2) (hw : P.g w < ⊤) : ‖P.c x - zx‖ ≤ ‖P.c x - w‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [hzx_sq]; change _ ≤ ‖Lc x - w‖ ^ 2; rw [hLc x]
      rcases (hdom_eq ▸ hw : w ∈ D) with rfl | rfl | rfl <;> (try dsimp [e₀, e₁]) <;>
        rw [norm_sq_vec2_sub] <;> nlinarith [le_abs_self x, neg_le_abs x, abs_nonneg x]
    rw [P.feasDistSq_eq_of_mem_paramArgmin_liftedFeasObj
      (GeneralizedProgram.mem_paramArgmin_liftedFeasObj_iff.2 ⟨hzx_dom, hmin_x⟩), hzx_sq]
  refine ⟨P, seq, hP, hclosed, hε0, hε_bdd, hx_tend, ?_⟩
  rw [isMStationary_iff, hfeas_eq]; exact zero_notMem_innerLimitingSubdiff_abs_sub_one_sq
/-- Non-vacuity witness for the convex-domain M-stationarity repair: a globally feasible program on
$\mathbb{R}$ with closed convex $\mathrm{dom}\,g = [3, \infty)$ and $c(x) = x^3 - 3x$ admitting an
`ALMSequence` converging to the strictly infeasible point $x^\ast = -1$. -/
theorem exists_infeasible_convex_almSequence_mStationary :
    ∃ (P : GeneralizedProgram ℝ ℝ) (seq : P.ALMSequence) (xStar : ℝ),
      P.StandingAssumptions ∧ IsClosed {z : ℝ | P.g z < ⊤} ∧ Convex ℝ {z : ℝ | P.g z < ⊤} ∧
      Bornology.IsBounded (Set.range seq.ε) ∧ Tendsto seq.x atTop (𝓝 xStar) ∧
      ¬ P.IsFeasible xStar ∧ HasGradientAt P.feasDistSq 0 xStar ∧
      IsMStationary (fun x : ℝ ↦ (P.feasDistSq x : EReal)) xStar := by
  let c : ℝ → ℝ := fun x ↦ x ^ 3 - 3 * x; let D : Set ℝ := Set.Ici (3 : ℝ)
  have hc : ContDiff ℝ 1 c := (contDiff_id.pow 3).sub (contDiff_const.mul contDiff_id)
  have hmin (w : ℝ) (hw : w ∈ D) : ‖c (-1) - (3 : ℝ)‖ ≤ ‖c (-1) - w‖ := by
    have hw_ge : 3 ≤ w := hw; rw [Real.norm_eq_abs, Real.norm_eq_abs]; dsimp [c]
    rw [abs_of_neg (by norm_num), abs_of_neg (by linarith)]; linarith
  have hd : HasDerivAt c 0 (-1) := by
    convert (hasDerivAt_pow 3 (-1 : ℝ)).sub ((hasDerivAt_id (-1 : ℝ)).const_mul 3) using 1 <;>
      [(ext x; simp [c]); norm_num]
  have hadj : (fderiv ℝ c (-1)).adjoint (c (-1) - 3) = 0 := by
    rw [show fderiv ℝ c (-1) = 0 by rw [hd.hasFDerivAt.fderiv]; ext; simp, map_zero, zero_apply]
  obtain ⟨hP, hdom_eq, hclosed, seq, -, hε_bdd, -, hx_tend⟩ :=
    exists_const_zero_tol_almSequence_charIndicator hc isClosed_Ici (xFeas := 3)
      (by dsimp [c, D]; norm_num) (show (3 : ℝ) ∈ D from le_rfl) hmin
      (by dsimp [c]; norm_num) hadj
  let P : GeneralizedProgram ℝ ℝ := { f := 0, c := c, g := charIndicator D }
  have hconv : Convex ℝ {z : ℝ | P.g z < ⊤} := hdom_eq ▸ convex_Ici (3 : ℝ)
  have hinfeas : ¬ P.IsFeasible (-1) := fun h ↦ by
    have hm : P.c (-1) ∈ {z : ℝ | P.g z < ⊤} := GeneralizedProgram.isFeasible_iff_g_lt_top.1 h
    rw [hdom_eq] at hm; dsimp [P, c, D] at hm; norm_num at hm
  exact ⟨P, seq, -1, hP, hclosed, hconv, hε_bdd, hx_tend, hinfeas,
    seq.hasGradientAt_feasDistSq_zero_of_convex hP hclosed hconv hε_bdd strictMono_id hx_tend,
    seq.isMStationary_feasDistSq_of_convex hP hclosed hconv hε_bdd strictMono_id hx_tend⟩
end CounterexampleAndWitness

end Papers.arxiv_2302_00363
