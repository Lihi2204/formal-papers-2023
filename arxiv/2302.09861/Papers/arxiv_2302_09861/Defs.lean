module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Sun, Jin Xu, Junjie Zhou, "Effort
   Discrimination and Curvature of Contest Technology in Conflict Networks", arXiv:2302.09861
   (v1), https://arxiv.org/abs/2302.09861. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Contest Technologies, Conflict Structures, and Semi-Symmetric Networks

This module formalizes the foundational definitions and analytic preliminaries for semi-symmetric
conflict networks in Lean with standard axioms, covering contest production functions, the inverse
semi-elasticity $h = f / f'$, convex cost functions, semi-regular conflict structures, logit
contest success functions, and the discriminatory-effort (DE) and uniform-effort (UE) games.

## Main declarations

- **Contest production functions and inverse semi-elasticity**: `IsWeakContestProdFn`,
  `IsContestProdFn`, `IsContestProdFn.toIsWeakContestProdFn`,
  `continuousOn_Ici_of_isWeakContestProdFn`, `strictMonoOn_Ici_of_isWeakContestProdFn`,
  `pos_of_pos_of_isWeakContestProdFn`, `eq_zero_iff_eq_zero_of_isWeakContestProdFn`,
  `mul_deriv_le_of_isWeakContestProdFn`, `concaveOn_Ici_of_isWeakContestProdFn`, `invSemiElast`,
  `invSemiElast_pos`, `self_le_invSemiElast`, `strictMonoOn_invSemiElast`,
  `tendsto_invSemiElast_nhdsWithin_zero`, `tendsto_invSemiElast_atTop`, `continuousOn_invSemiElast`,
  `surjOn_invSemiElast`, `existsUnique_invSemiElast_eq`, `differentiableAt_invSemiElast`,
  `one_le_deriv_invSemiElast`, `deriv_invSemiElast_pos`.
- **Cost functions**: `IsCostFn`, `differentiableOn_cost`, `continuousOn_cost`,
  `continuousOn_derivWithin_cost`, `monotoneOn_derivWithin_cost`, `derivWithin_cost_eq_deriv`,
  `deriv_cost_pos`, `derivWithin_cost_nonneg`.
- **Conflict structures and semi-regularity**: `ConflictStructure`,
  `ConflictStructure.participants`, `ConflictStructure.battleSize`,
  `ConflictStructure.playerBattles`, `ConflictStructure.playerBattleCount`,
  `ConflictStructure.playerSizeCount`, `ConflictStructure.battleSizes`, `ConflictStructure.deg`,
  `IsSemiRegular`, `nonempty_players`, `nonempty_battles`, `playerSizeCount_eq_deg`,
  `battleSizes_nonempty`, `two_le_of_mem_battleSizes`, `mem_battleSizes_iff_deg_pos`,
  `sum_deg_eq_playerBattleCount`, `one_le_sum_deg`, `sum_battles_participants_eq`,
  `sum_playerBattles_size`.
- **Semi-symmetric conflict networks and equilibria**: `SemiSymmetricNetwork`,
  `SemiSymmetricNetwork.ofCommon`, `IsWeakSemiSymmetricNetwork`, `IsSemiSymmetricNetwork`,
  `IsSemiSymmetricNetwork.toIsWeakSemiSymmetricNetwork`, `DEStrategy`, `DEProfile`,
  `deStrategySet`, `IsSemiSymmetricProfile`, `semiSymmProfile`, `deBattleSum`, `csf`,
  `deTotalEffort`, `dePayoff`, `ueEmbed`, `uePayoff`, `IsDENashEquilibrium`,
  `IsUENashEquilibrium`, `csf_semiSymmProfile_of_pos`, `deTotalEffort_semiSymmProfile`,
  `dePayoff_semiSymmProfile_of_pos`, `uePayoff_const_of_pos`.

## Source correspondence

Anchored to `2023_0219_DeUe.tex` (`arXiv:2302.09861v1`):

- `\label{sec:model}`: `IsWeakContestProdFn`, `IsContestProdFn`, `IsCostFn`, `ConflictStructure`,
  `IsSemiRegular`, `SemiSymmetricNetwork`, `IsWeakSemiSymmetricNetwork`, `IsSemiSymmetricNetwork`,
  `deBattleSum`, `csf`, `dePayoff`, `uePayoff`.
- `\label{sec:eqm}`: `DEStrategy`, `DEProfile`, `deStrategySet`, `IsSemiSymmetricProfile`,
  `semiSymmProfile`, `deTotalEffort`, `ueEmbed`, `IsDENashEquilibrium`, `IsUENashEquilibrium`,
  `csf_semiSymmProfile_of_pos`, `deTotalEffort_semiSymmProfile`, `dePayoff_semiSymmProfile_of_pos`,
  `uePayoff_const_of_pos`.
- `\label{lem:h}`: `invSemiElast`, `invSemiElast_pos`, `self_le_invSemiElast`,
  `strictMonoOn_invSemiElast`, `tendsto_invSemiElast_nhdsWithin_zero`, `tendsto_invSemiElast_atTop`,
  `continuousOn_invSemiElast`, `surjOn_invSemiElast`, `existsUnique_invSemiElast_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_09861

section ContestProdFn

/-- Weak contest production function: $f : \mathbb{R} \to \mathbb{R}$ vanishes at $0$, is
right-continuous at $0$, is $C^1$ on $(0, \infty)$ with strictly positive antitone derivative.
This covers piecewise $C^1$ concave production functions as well as $C^2$ ones. -/
class IsWeakContestProdFn (f : ℝ → ℝ) : Prop where
  /-- Value at zero effort is zero: $f(0) = 0$. -/
  map_zero : f 0 = 0
  /-- Right continuity of $f$ at $0$. -/
  continuousWithinAt_zero : ContinuousWithinAt f (Set.Ici 0) 0
  /-- Differentiability of $f$ on $(0, \infty)$. -/
  differentiableAt_pos : ∀ ⦃x : ℝ⦄, 0 < x → DifferentiableAt ℝ f x
  /-- Continuity of $f'$ on $(0, \infty)$. -/
  continuousOn_deriv : ContinuousOn (deriv f) (Set.Ioi 0)
  /-- Positivity of marginal product $f'(x) > 0$ for $x > 0$. -/
  deriv_pos : ∀ ⦃x : ℝ⦄, 0 < x → 0 < deriv f x
  /-- Antitonicity (decreasing marginal product) of $f'$ on $(0, \infty)$. -/
  antitoneOn_deriv : AntitoneOn (deriv f) (Set.Ioi 0)

/-- Contest production function: $f(0) = 0$, right-continuous at $0$, twice differentiable on
$(0, \infty)$ with $f'(x) > 0$ and $f''(x) \le 0$ for all $x > 0$. -/
class IsContestProdFn (f : ℝ → ℝ) : Prop where
  /-- Value at zero effort is zero: $f(0) = 0$. -/
  map_zero : f 0 = 0
  /-- Right continuity of $f$ at $0$. -/
  continuousWithinAt_zero : ContinuousWithinAt f (Set.Ici 0) 0
  /-- Differentiability of $f$ on $(0, \infty)$. -/
  differentiableAt_pos : ∀ ⦃x : ℝ⦄, 0 < x → DifferentiableAt ℝ f x
  /-- Positivity of marginal product $f'(x) > 0$ for $x > 0$. -/
  deriv_pos : ∀ ⦃x : ℝ⦄, 0 < x → 0 < deriv f x
  /-- Differentiability of $f'$ on $(0, \infty)$. -/
  differentiableAt_deriv_pos : ∀ ⦃x : ℝ⦄, 0 < x → DifferentiableAt ℝ (deriv f) x
  /-- Concavity condition $f''(x) \le 0$ for all $x > 0$. -/
  deriv_deriv_nonpos : ∀ ⦃x : ℝ⦄, 0 < x → deriv (deriv f) x ≤ 0

/-- Every contest production function is a weak contest production function. -/
instance IsContestProdFn.toIsWeakContestProdFn {f : ℝ → ℝ} [hf : IsContestProdFn f] :
    IsWeakContestProdFn f where
  map_zero := hf.map_zero
  continuousWithinAt_zero := hf.continuousWithinAt_zero
  differentiableAt_pos := hf.differentiableAt_pos
  continuousOn_deriv x hx := (hf.differentiableAt_deriv_pos hx).continuousAt.continuousWithinAt
  deriv_pos := hf.deriv_pos
  antitoneOn_deriv := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun x hx ↦ (hf.differentiableAt_deriv_pos hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hf.differentiableAt_deriv_pos (interior_subset hx)).differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ioi] at hx
    exact hf.deriv_deriv_nonpos hx

section WeakContestProdFnProps

variable {f : ℝ → ℝ} [hf : IsWeakContestProdFn f]

/-- A weak contest production function is continuous on $[0, \infty)$. -/
theorem continuousOn_Ici_of_isWeakContestProdFn : ContinuousOn f (Set.Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hxpos
  · exact hf.continuousWithinAt_zero
  · exact (hf.differentiableAt_pos hxpos).continuousAt.continuousWithinAt

/-- A weak contest production function is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_Ici_of_isWeakContestProdFn : StrictMonoOn f (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) continuousOn_Ici_of_isWeakContestProdFn ?_
  intro x hx
  rw [interior_Ici] at hx
  exact hf.deriv_pos hx

/-- A weak contest production function is strictly positive on $(0, \infty)$. -/
theorem pos_of_pos_of_isWeakContestProdFn ⦃x : ℝ⦄ (hx : 0 < x) : 0 < f x := by
  have hlt : f 0 < f x :=
    strictMonoOn_Ici_of_isWeakContestProdFn (Set.mem_Ici.mpr le_rfl) hx.le hx
  simpa only [hf.map_zero] using hlt

/-- For $x \ge 0$, a weak contest production function vanishes at $x$ if and only if $x = 0$. -/
theorem eq_zero_iff_eq_zero_of_isWeakContestProdFn ⦃x : ℝ⦄ (hx : 0 ≤ x) :
    f x = 0 ↔ x = 0 := by
  refine ⟨fun hfx ↦ ?_, fun h0 ↦ h0 ▸ hf.map_zero⟩
  by_contra hne
  have hpos : 0 < f x := pos_of_pos_of_isWeakContestProdFn (lt_of_le_of_ne hx (Ne.symm hne))
  linarith

/-- A weak contest production function is concave on $[0, \infty)$. -/
theorem concaveOn_Ici_of_isWeakContestProdFn : ConcaveOn ℝ (Set.Ici 0) f := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) continuousOn_Ici_of_isWeakContestProdFn
    (fun x hx ↦ ?_) ?_
  · rw [interior_Ici] at hx
    exact (hf.differentiableAt_pos hx).differentiableWithinAt
  · rw [interior_Ici]
    exact hf.antitoneOn_deriv

/-- Concavity and $f(0) = 0$ yield $x f'(x) \le f(x)$ for every $x > 0$. -/
theorem mul_deriv_le_of_isWeakContestProdFn ⦃x : ℝ⦄ (hx : 0 < x) :
    x * deriv f x ≤ f x := by
  have hslope : deriv f x ≤ slope f 0 x :=
    concaveOn_Ici_of_isWeakContestProdFn.deriv_le_slope (Set.mem_Ici.mpr le_rfl) hx.le hx
      (hf.differentiableAt_pos hx)
  rw [slope_def_field, hf.map_zero, sub_zero, sub_zero, le_div_iff₀ hx] at hslope
  linarith

/-- The inverse semi-elasticity $h(x) = f(x) / f'(x)$ of a contest production function. -/
noncomputable def invSemiElast (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x / deriv f x

/-- Definitional equality for `invSemiElast`. -/
theorem invSemiElast_def (f : ℝ → ℝ) (x : ℝ) :
    invSemiElast f x = f x / deriv f x :=
  rfl

/-- Evaluation lemma for `invSemiElast`. -/
@[simp, grind =]
theorem invSemiElast_apply {f : ℝ → ℝ} {x : ℝ} :
    invSemiElast f x = f x / deriv f x :=
  rfl

/-- Positivity of $h(x) = f(x) / f'(x)$ for $x > 0$. -/
theorem invSemiElast_pos ⦃x : ℝ⦄ (hx : 0 < x) : 0 < invSemiElast f x :=
  div_pos (pos_of_pos_of_isWeakContestProdFn hx) (hf.deriv_pos hx)

/-- Lower linear bound $x \le h(x)$ for $x > 0$. -/
theorem self_le_invSemiElast ⦃x : ℝ⦄ (hx : 0 < x) : x ≤ invSemiElast f x := by
  rw [invSemiElast_apply, le_div_iff₀ (hf.deriv_pos hx)]
  exact mul_deriv_le_of_isWeakContestProdFn hx

/-- Strict monotonicity of $h(x) = f(x) / f'(x)$ on $(0, \infty)$. -/
theorem strictMonoOn_invSemiElast : StrictMonoOn (invSemiElast f) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hfx_pos : 0 < f x := pos_of_pos_of_isWeakContestProdFn hx
  have hf_lt : f x < f y :=
    strictMonoOn_Ici_of_isWeakContestProdFn (Set.Ioi_subset_Ici_self hx)
      (Set.Ioi_subset_Ici_self hy) hxy
  have hfx'_pos : 0 < deriv f x := hf.deriv_pos hx
  have hfy'_pos : 0 < deriv f y := hf.deriv_pos hy
  have hf'_anti : deriv f y ≤ deriv f x := hf.antitoneOn_deriv hx hy hxy.le
  calc
    invSemiElast f x = f x / deriv f x := invSemiElast_apply
    _ < f y / deriv f x := div_lt_div_of_pos_right hf_lt hfx'_pos
    _ ≤ f y / deriv f y := div_le_div_of_nonneg_left (hfx_pos.trans hf_lt).le hfy'_pos hf'_anti
    _ = invSemiElast f y := invSemiElast_apply.symm

/-- Right-hand limit $\lim_{x \to 0^+} h(x) = 0$. -/
theorem tendsto_invSemiElast_nhdsWithin_zero :
    Filter.Tendsto (invSemiElast f) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hcont : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : Filter.Tendsto f (nhdsWithin 0 (Set.Ici 0)) (nhds (f 0)) :=
      hf.continuousWithinAt_zero
    rw [hf.map_zero] at h0
    exact h0.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  have hupper : Filter.Tendsto (fun x ↦ f x / deriv f 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [zero_div] using hcont.div_const (deriv f 1)
  have hlower_ev : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ invSemiElast f x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (invSemiElast_pos hx).le
  have hupper_ev : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      invSemiElast f x ≤ f x / deriv f 1 := by
    have hIio : Set.Iio (1 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hIio] with x hx hx1
    have hfx_nonneg : 0 ≤ f x := (pos_of_pos_of_isWeakContestProdFn hx).le
    have h1_pos : 0 < deriv f 1 := hf.deriv_pos zero_lt_one
    have hf'_le : deriv f 1 ≤ deriv f x :=
      hf.antitoneOn_deriv hx (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Iio.mp hx1).le
    rw [invSemiElast_apply]
    exact div_le_div_of_nonneg_left hfx_nonneg h1_pos hf'_le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper hlower_ev hupper_ev

/-- Divergence $\lim_{x \to +\infty} h(x) = +\infty$. -/
theorem tendsto_invSemiElast_atTop :
    Filter.Tendsto (invSemiElast f) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ Filter.tendsto_id
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  exact self_le_invSemiElast hx

/-- Continuity of $h$ on $(0, \infty)$. -/
theorem continuousOn_invSemiElast : ContinuousOn (invSemiElast f) (Set.Ioi 0) := by
  have hcont_f : ContinuousOn f (Set.Ioi 0) :=
    continuousOn_Ici_of_isWeakContestProdFn.mono Set.Ioi_subset_Ici_self
  have hdiv : ContinuousOn (fun x ↦ f x / deriv f x) (Set.Ioi 0) :=
    hcont_f.div hf.continuousOn_deriv fun x hx ↦ (hf.deriv_pos hx).ne'
  exact hdiv.congr fun x _ ↦ invSemiElast_apply

/-- Surjectivity of $h : (0, \infty) \to (0, \infty)$. -/
theorem surjOn_invSemiElast : Set.SurjOn (invSemiElast f) (Set.Ioi 0) (Set.Ioi 0) := by
  have hl1 : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ Filter.principal (Set.Ioi 0) :=
    Filter.le_principal_iff.mpr self_mem_nhdsWithin
  have hl2 : Filter.atTop ≤ Filter.principal (Set.Ioi (0 : ℝ)) :=
    Filter.le_principal_iff.mpr (Filter.Ioi_mem_atTop 0)
  exact isPreconnected_Ioi.intermediate_value_Ioi hl1 hl2
    continuousOn_invSemiElast tendsto_invSemiElast_nhdsWithin_zero tendsto_invSemiElast_atTop

/-- Bijectivity in equation form: for every $y > 0$, there is a unique $x > 0$ with
$h(x) = y$. -/
theorem existsUnique_invSemiElast_eq ⦃y : ℝ⦄ (hy : 0 < y) :
    ∃! x : ℝ, 0 < x ∧ invSemiElast f x = y := by
  obtain ⟨x, hx, hxy⟩ := surjOn_invSemiElast (f := f) hy
  refine ⟨x, ⟨hx, hxy⟩, fun z ⟨hz, hzy⟩ ↦ ?_⟩
  exact strictMonoOn_invSemiElast.injOn hz hx (hzy.trans hxy.symm)

end WeakContestProdFnProps

section ContestProdFnProps

variable {f : ℝ → ℝ} [hf : IsContestProdFn f]

/-- Differentiability of $h = f / f'$ at every $x > 0$ when $f$ is twice differentiable on
$(0, \infty)$. -/
theorem differentiableAt_invSemiElast ⦃x : ℝ⦄ (hx : 0 < x) :
    DifferentiableAt ℝ (invSemiElast f) x := by
  have heq : invSemiElast f = fun t ↦ f t / deriv f t := rfl
  rw [heq]
  exact (hf.differentiableAt_pos hx).div (hf.differentiableAt_deriv_pos hx)
    (hf.deriv_pos hx).ne'

/-- Quantitative derivative bound $h'(x) \ge 1$ for every $x > 0$. -/
theorem one_le_deriv_invSemiElast ⦃x : ℝ⦄ (hx : 0 < x) :
    1 ≤ deriv (invSemiElast f) x := by
  have heq : invSemiElast f = fun t ↦ f t / deriv f t := rfl
  have hdiv : deriv (invSemiElast f) x =
      (deriv f x * deriv f x - f x * deriv (deriv f) x) / (deriv f x) ^ 2 := by
    rw [heq]
    exact deriv_div (hf.differentiableAt_pos hx) (hf.differentiableAt_deriv_pos hx)
      (hf.deriv_pos hx).ne'
  have hfx_pos : 0 < f x := pos_of_pos_of_isWeakContestProdFn hx
  have hfx'_pos : 0 < deriv f x := hf.deriv_pos hx
  have hfx''_nonpos : deriv (deriv f) x ≤ 0 := hf.deriv_deriv_nonpos hx
  have hsq_pos : 0 < (deriv f x) ^ 2 := sq_pos_of_pos hfx'_pos
  rw [hdiv, le_div_iff₀ hsq_pos, one_mul]
  nlinarith

/-- Strict positivity $h'(x) > 0$ for every $x > 0$. -/
theorem deriv_invSemiElast_pos ⦃x : ℝ⦄ (hx : 0 < x) :
    0 < deriv (invSemiElast f) x :=
  zero_lt_one.trans_le (one_le_deriv_invSemiElast hx)

end ContestProdFnProps

end ContestProdFn

section CostFn

/-- Cost function $C : \mathbb{R}_+ \to \mathbb{R}_+$ that is nonnegative, twice continuously
differentiable, strictly increasing, and convex on $[0, \infty)$. -/
class IsCostFn (C : ℝ → ℝ) : Prop where
  /-- Nonnegativity on $[0, \infty)$. -/
  nonneg : ∀ ⦃x : ℝ⦄, 0 ≤ x → 0 ≤ C x
  /-- Twice continuous differentiability on $[0, \infty)$. -/
  contDiffOn_two : ContDiffOn ℝ 2 C (Set.Ici 0)
  /-- Strict monotonicity on $[0, \infty)$. -/
  strictMonoOn : StrictMonoOn C (Set.Ici 0)
  /-- Convexity on $[0, \infty)$. -/
  convexOn : ConvexOn ℝ (Set.Ici 0) C

/-- On the interior $(0, \infty)$, the within-domain derivative of $C$ agrees with `deriv C`. -/
theorem derivWithin_cost_eq_deriv {C : ℝ → ℝ} ⦃x : ℝ⦄ (hx : 0 < x) :
    derivWithin C (Set.Ici 0) x = deriv C x :=
  derivWithin_of_mem_nhds (Ici_mem_nhds hx)

section CostFnProps

variable {C : ℝ → ℝ} [hC : IsCostFn C]

/-- Differentiability of a cost function on $[0, \infty)$. -/
theorem differentiableOn_cost : DifferentiableOn ℝ C (Set.Ici 0) :=
  hC.contDiffOn_two.differentiableOn (by decide)

/-- Continuity of a cost function on $[0, \infty)$. -/
theorem continuousOn_cost : ContinuousOn C (Set.Ici 0) :=
  differentiableOn_cost.continuousOn

/-- Continuity of the within-domain derivative of a cost function on $[0, \infty)$. -/
theorem continuousOn_derivWithin_cost :
    ContinuousOn (derivWithin C (Set.Ici 0)) (Set.Ici 0) :=
  hC.contDiffOn_two.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by decide)

/-- Monotonicity of the within-domain derivative of a convex cost function on $[0, \infty)$. -/
theorem monotoneOn_derivWithin_cost :
    MonotoneOn (derivWithin C (Set.Ici 0)) (Set.Ici 0) :=
  hC.convexOn.monotoneOn_derivWithin differentiableOn_cost

/-- Strict positivity of marginal cost $C'(x) > 0$ for all $x > 0$. -/
theorem deriv_cost_pos ⦃x : ℝ⦄ (hx : 0 < x) : 0 < deriv C x := by
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hlt : C 0 < C x := hC.strictMonoOn h0 hx.le hx
  have hslope_pos : 0 < slope C 0 x := by
    rw [slope_def_field]
    exact div_pos (sub_pos.mpr hlt) (sub_pos.mpr hx)
  have hle : slope C 0 x ≤ derivWithin C (Set.Ici 0) x :=
    hC.convexOn.slope_le_derivWithin h0 hx.le hx (differentiableOn_cost x hx.le)
  rw [derivWithin_cost_eq_deriv hx] at hle
  exact hslope_pos.trans_le hle

/-- Nonnegativity of marginal cost within $[0, \infty)$ for every $x \ge 0$. -/
theorem derivWithin_cost_nonneg ⦃x : ℝ⦄ (hx : 0 ≤ x) :
    0 ≤ derivWithin C (Set.Ici 0) x := by
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hcont : Filter.Tendsto (derivWithin C (Set.Ici 0)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (derivWithin C (Set.Ici 0) 0)) :=
    (continuousOn_derivWithin_cost 0 h0_mem).mono_left
      (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  have h0 : 0 ≤ derivWithin C (Set.Ici 0) 0 := by
    refine ge_of_tendsto hcont ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [derivWithin_cost_eq_deriv hy]
    exact (deriv_cost_pos hy).le
  exact h0.trans (monotoneOn_derivWithin_cost h0_mem hx hx)

end CostFnProps

end CostFn

section ConflictStructureSection

/-- A finite conflict structure specifying which players $\iota$ participate in which battles
$\tau$ via the incidence matrix $\gamma_i^t \in \{\mathrm{false}, \mathrm{true}\}$. -/
@[ext]
structure ConflictStructure (ι τ : Type*) where
  /-- Incidence indicator: `true` if player `i` participates in battle `t`. -/
  participates : ι → τ → Bool

namespace ConflictStructure

section BasicDefs

variable {ι τ : Type*}

/-- The finset $\mathcal{N}^t = \{i \in \mathcal{N} \mid \gamma_i^t = 1\}$ of participants in
battle $t$. -/
def participants [Fintype ι] (cs : ConflictStructure ι τ) (t : τ) : Finset ι :=
  Finset.univ.filter fun i ↦ cs.participates i t = true

/-- Definitional equality for `ConflictStructure.participants`. -/
theorem participants_def [Fintype ι] (cs : ConflictStructure ι τ) (t : τ) :
    cs.participants t = Finset.univ.filter fun i ↦ cs.participates i t = true :=
  rfl

/-- Membership characterization for `ConflictStructure.participants`. -/
@[simp, grind =]
theorem mem_participants_iff [Fintype ι] {cs : ConflictStructure ι τ} {t : τ} {i : ι} :
    i ∈ cs.participants t ↔ cs.participates i t = true := by
  simp only [participants_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The size $n^t = |\mathcal{N}^t|$ of battle $t$. -/
def battleSize [Fintype ι] (cs : ConflictStructure ι τ) (t : τ) : ℕ :=
  (cs.participants t).card

/-- Definitional equality for `ConflictStructure.battleSize`. -/
theorem battleSize_def [Fintype ι] (cs : ConflictStructure ι τ) (t : τ) :
    cs.battleSize t = (cs.participants t).card :=
  rfl

/-- Evaluation lemma for `ConflictStructure.battleSize`. -/
@[simp, grind =]
theorem battleSize_apply [Fintype ι] {cs : ConflictStructure ι τ} {t : τ} :
    cs.battleSize t = (cs.participants t).card :=
  rfl

/-- The finset $\mathcal{T}_i = \{t \in \mathcal{T} \mid \gamma_i^t = 1\}$ of battles in which
player $i$ participates. -/
def playerBattles [Fintype τ] (cs : ConflictStructure ι τ) (i : ι) : Finset τ :=
  Finset.univ.filter fun t ↦ cs.participates i t = true

/-- Definitional equality for `ConflictStructure.playerBattles`. -/
theorem playerBattles_def [Fintype τ] (cs : ConflictStructure ι τ) (i : ι) :
    cs.playerBattles i = Finset.univ.filter fun t ↦ cs.participates i t = true :=
  rfl

/-- Membership characterization for `ConflictStructure.playerBattles`. -/
@[simp, grind =]
theorem mem_playerBattles_iff [Fintype τ] {cs : ConflictStructure ι τ} {i : ι} {t : τ} :
    t ∈ cs.playerBattles i ↔ cs.participates i t = true := by
  simp only [playerBattles_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The number $t_i = |\mathcal{T}_i|$ of battles attended by player $i$. -/
def playerBattleCount [Fintype τ] (cs : ConflictStructure ι τ) (i : ι) : ℕ :=
  (cs.playerBattles i).card

/-- Definitional equality for `ConflictStructure.playerBattleCount`. -/
theorem playerBattleCount_def [Fintype τ] (cs : ConflictStructure ι τ) (i : ι) :
    cs.playerBattleCount i = (cs.playerBattles i).card :=
  rfl

/-- Evaluation lemma for `ConflictStructure.playerBattleCount`. -/
@[simp, grind =]
theorem playerBattleCount_apply [Fintype τ] {cs : ConflictStructure ι τ} {i : ι} :
    cs.playerBattleCount i = (cs.playerBattles i).card :=
  rfl

/-- The number $|\{t \in \mathcal{T}_i \mid n^t = k\}|$ of size-$k$ battles in which player $i$
participates. -/
def playerSizeCount [Fintype ι] [Fintype τ] (cs : ConflictStructure ι τ) (i : ι) (k : ℕ) : ℕ :=
  ((cs.playerBattles i).filter fun t ↦ cs.battleSize t = k).card

/-- Definitional equality for `ConflictStructure.playerSizeCount`. -/
theorem playerSizeCount_def [Fintype ι] [Fintype τ]
    (cs : ConflictStructure ι τ) (i : ι) (k : ℕ) :
    cs.playerSizeCount i k = ((cs.playerBattles i).filter fun t ↦ cs.battleSize t = k).card :=
  rfl

/-- Evaluation lemma for `ConflictStructure.playerSizeCount`. -/
@[simp, grind =]
theorem playerSizeCount_apply [Fintype ι] [Fintype τ]
    {cs : ConflictStructure ι τ} {i : ι} {k : ℕ} :
    cs.playerSizeCount i k = ((cs.playerBattles i).filter fun t ↦ cs.battleSize t = k).card :=
  rfl

/-- The finset $\mathcal{K} = \{n^t \mid t \in \mathcal{T}\}$ of all realized battle sizes. -/
def battleSizes [Fintype ι] [Fintype τ] (cs : ConflictStructure ι τ) : Finset ℕ :=
  Finset.univ.image cs.battleSize

/-- Definitional equality for `ConflictStructure.battleSizes`. -/
theorem battleSizes_def [Fintype ι] [Fintype τ] (cs : ConflictStructure ι τ) :
    cs.battleSizes = Finset.univ.image cs.battleSize :=
  rfl

/-- Membership characterization for `ConflictStructure.battleSizes`. -/
@[simp, grind =]
theorem mem_battleSizes_iff [Fintype ι] [Fintype τ] {cs : ConflictStructure ι τ} {k : ℕ} :
    k ∈ cs.battleSizes ↔ ∃ t : τ, cs.battleSize t = k := by
  simp only [battleSizes_def, Finset.mem_image, Finset.mem_univ, true_and]

/-- The common degree $d_k$ of size-$k$ battles per player, averaged symmetrically across players
so that for any semi-regular conflict structure $d_k = |\{t \in \mathcal{T}_i \mid n^t = k\}|$.
-/
def deg [Fintype ι] [Fintype τ] (cs : ConflictStructure ι τ) (k : ℕ) : ℕ :=
  (∑ i : ι, cs.playerSizeCount i k) / Fintype.card ι

/-- Definitional equality for `ConflictStructure.deg`. -/
theorem deg_def [Fintype ι] [Fintype τ] (cs : ConflictStructure ι τ) (k : ℕ) :
    cs.deg k = (∑ i : ι, cs.playerSizeCount i k) / Fintype.card ι :=
  rfl

/-- Evaluation lemma for `ConflictStructure.deg`. -/
@[simp, grind =]
theorem deg_apply [Fintype ι] [Fintype τ] {cs : ConflictStructure ι τ} {k : ℕ} :
    cs.deg k = (∑ i : ι, cs.playerSizeCount i k) / Fintype.card ι :=
  rfl

end BasicDefs

end ConflictStructure

/-- Semi-regularity of a conflict structure: there are at least $2$ players and $1$ battle,
every battle has at least $2$ participants, every player attends at least $1$ battle, and the
count of size-$k$ battles attended is independent of the player. -/
class IsSemiRegular {ι τ : Type*} [Fintype ι] [Fintype τ] (cs : ConflictStructure ι τ) : Prop where
  /-- At least two players: $N \ge 2$. -/
  two_le_card_players : 2 ≤ Fintype.card ι
  /-- At least one battle: $T \ge 1$. -/
  one_le_card_battles : 1 ≤ Fintype.card τ
  /-- No dummy battles: $n^t \ge 2$ for every $t \in \mathcal{T}$. -/
  two_le_battleSize : ∀ t : τ, 2 ≤ cs.battleSize t
  /-- No dummy players: $t_i \ge 1$ for every $i \in \mathcal{N}$. -/
  one_le_playerBattleCount : ∀ i : ι, 1 ≤ cs.playerBattleCount i
  /-- Player-invariance of size-$k$ battle counts. -/
  playerSizeCount_const : ∀ (i j : ι) (k : ℕ), cs.playerSizeCount i k = cs.playerSizeCount j k

section SemiRegularProps

variable {ι τ : Type*} [Fintype ι] [Fintype τ]

/-- In a semi-regular conflict structure, the player index type $\iota$ is nonempty. -/
theorem nonempty_players (cs : ConflictStructure ι τ) [hcs : IsSemiRegular cs] : Nonempty ι :=
  Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) hcs.two_le_card_players)

/-- In a semi-regular conflict structure, the battle index type $\tau$ is nonempty. -/
theorem nonempty_battles (cs : ConflictStructure ι τ) [hcs : IsSemiRegular cs] : Nonempty τ :=
  Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) hcs.one_le_card_battles)

/-- For a semi-regular conflict structure, each player's count of size-$k$ battles equals
`cs.deg k`. -/
theorem playerSizeCount_eq_deg {cs : ConflictStructure ι τ} [hcs : IsSemiRegular cs]
    (i : ι) (k : ℕ) : cs.playerSizeCount i k = cs.deg k := by
  have hsum : ∑ j : ι, cs.playerSizeCount j k = Fintype.card ι * cs.playerSizeCount i k := by
    calc
      ∑ j : ι, cs.playerSizeCount j k = ∑ _j : ι, cs.playerSizeCount i k :=
        Finset.sum_congr rfl fun j _ ↦ hcs.playerSizeCount_const j i k
      _ = Fintype.card ι * cs.playerSizeCount i k := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcard : 0 < Fintype.card ι := lt_of_lt_of_le (by decide) hcs.two_le_card_players
  rw [ConflictStructure.deg_apply, hsum, Nat.mul_div_cancel_left _ hcard]

/-- The set of realized battle sizes $\mathcal{K}$ of a semi-regular conflict structure is
nonempty. -/
theorem battleSizes_nonempty {cs : ConflictStructure ι τ} [IsSemiRegular cs] :
    cs.battleSizes.Nonempty := by
  obtain ⟨t⟩ := nonempty_battles cs
  exact ⟨cs.battleSize t, ConflictStructure.mem_battleSizes_iff.mpr ⟨t, rfl⟩⟩

/-- Every realized battle size $k \in \mathcal{K}$ of a semi-regular conflict structure satisfies
$k \ge 2$. -/
theorem two_le_of_mem_battleSizes {cs : ConflictStructure ι τ} [hcs : IsSemiRegular cs]
    ⦃k : ℕ⦄ (hk : k ∈ cs.battleSizes) : 2 ≤ k := by
  obtain ⟨t, rfl⟩ := ConflictStructure.mem_battleSizes_iff.mp hk
  exact hcs.two_le_battleSize t

/-- In a semi-regular conflict structure, $k \in \mathcal{K}$ if and only if $d_k \ge 1$. -/
theorem mem_battleSizes_iff_deg_pos {cs : ConflictStructure ι τ} [hcs : IsSemiRegular cs]
    {k : ℕ} : k ∈ cs.battleSizes ↔ 1 ≤ cs.deg k := by
  constructor
  · intro hk
    obtain ⟨t, ht⟩ := ConflictStructure.mem_battleSizes_iff.mp hk
    have hcard_pos : 0 < (cs.participants t).card := by
      have h2 : 2 ≤ cs.battleSize t := hcs.two_le_battleSize t
      rw [ConflictStructure.battleSize_apply] at h2
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard_pos
    have hit : t ∈ cs.playerBattles i :=
      ConflictStructure.mem_playerBattles_iff.mpr (ConflictStructure.mem_participants_iff.mp hi)
    have hmem : t ∈ (cs.playerBattles i).filter fun s ↦ cs.battleSize s = k :=
      Finset.mem_filter.mpr ⟨hit, ht⟩
    rw [← playerSizeCount_eq_deg i k, ConflictStructure.playerSizeCount_apply]
    exact Finset.card_pos.mpr ⟨t, hmem⟩
  · intro hdeg
    obtain ⟨i⟩ := nonempty_players cs
    rw [← playerSizeCount_eq_deg i k, ConflictStructure.playerSizeCount_apply] at hdeg
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hdeg
    exact ConflictStructure.mem_battleSizes_iff.mpr ⟨t, (Finset.mem_filter.mp ht).2⟩

/-- Summing $d_k$ over $k \in \mathcal{K}$ equals player $i$'s total number of battles. -/
theorem sum_deg_eq_playerBattleCount {cs : ConflictStructure ι τ} [IsSemiRegular cs] (i : ι) :
    ∑ k ∈ cs.battleSizes, cs.deg k = cs.playerBattleCount i := by
  have hmaps : ((cs.playerBattles i : Set τ)).MapsTo cs.battleSize cs.battleSizes := fun t _ ↦
    ConflictStructure.mem_battleSizes_iff.mpr ⟨t, rfl⟩
  calc
    ∑ k ∈ cs.battleSizes, cs.deg k = ∑ k ∈ cs.battleSizes, cs.playerSizeCount i k :=
      Finset.sum_congr rfl fun k _ ↦ (playerSizeCount_eq_deg i k).symm
    _ = ∑ k ∈ cs.battleSizes, ((cs.playerBattles i).filter fun t ↦ cs.battleSize t = k).card :=
      rfl
    _ = (cs.playerBattles i).card := (Finset.card_eq_sum_card_fiberwise hmaps).symm
    _ = cs.playerBattleCount i := rfl

/-- Total degree $\sum_{k \in \mathcal{K}} d_k$ is at least $1$ for any semi-regular conflict
structure. -/
theorem one_le_sum_deg {cs : ConflictStructure ι τ} [hcs : IsSemiRegular cs] :
    1 ≤ ∑ k ∈ cs.battleSizes, cs.deg k := by
  obtain ⟨i⟩ := nonempty_players cs
  rw [sum_deg_eq_playerBattleCount i]
  exact hcs.one_le_playerBattleCount i

/-- Double-counting identity exchanging sums over battle participants and player battles. -/
theorem sum_battles_participants_eq {cs : ConflictStructure ι τ} (g : ι → τ → ℝ) :
    (∑ t : τ, ∑ i ∈ cs.participants t, g i t) = ∑ i : ι, ∑ t ∈ cs.playerBattles i, g i t := by
  have hL : (∑ t : τ, ∑ i ∈ cs.participants t, g i t) =
      ∑ t : τ, ∑ i : ι, if cs.participates i t = true then g i t else 0 := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [ConflictStructure.participants_def, Finset.sum_filter]
  have hR : (∑ i : ι, ∑ t ∈ cs.playerBattles i, g i t) =
      ∑ i : ι, ∑ t : τ, if cs.participates i t = true then g i t else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ConflictStructure.playerBattles_def, Finset.sum_filter]
  rw [hL, hR, Finset.sum_comm]

/-- Grouping a size-dependent sum over a player's battles by realized battle sizes $k \in
\mathcal{K}$. -/
theorem sum_playerBattles_size {cs : ConflictStructure ι τ} [IsSemiRegular cs]
    (i : ι) (g : ℕ → ℝ) :
    (∑ t ∈ cs.playerBattles i, g (cs.battleSize t)) =
      ∑ k ∈ cs.battleSizes, (cs.deg k : ℝ) * g k := by
  have hmaps : ∀ t ∈ cs.playerBattles i, cs.battleSize t ∈ cs.battleSizes := fun t _ ↦
    ConflictStructure.mem_battleSizes_iff.mpr ⟨t, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to' hmaps g]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← playerSizeCount_eq_deg i k,
    ConflictStructure.playerSizeCount_apply]

end SemiRegularProps

end ConflictStructureSection

section SemiSymmetricNetworkSection

/-- A semi-symmetric conflict network data record specifying the underlying conflict structure,
size-indexed contest production functions $(f_k)$, size-indexed prizes $(v_k)$, and effort cost
function $C$. -/
@[ext]
structure SemiSymmetricNetwork (ι τ : Type*) where
  /-- Underlying conflict structure $\bm{\Gamma}$. -/
  toConflictStructure : ConflictStructure ι τ
  /-- Contest production function $f_k$ for battles of size $k$. -/
  prodFn : ℕ → ℝ → ℝ
  /-- Battle valuation (prize) $v_k$ for battles of size $k$. -/
  prize : ℕ → ℝ
  /-- Total effort cost function $C$. -/
  cost : ℝ → ℝ

/-- Construct a semi-symmetric conflict network with a common contest production function $f$
across all battle sizes. -/
def SemiSymmetricNetwork.ofCommon {ι τ : Type*} (cs : ConflictStructure ι τ)
    (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ) : SemiSymmetricNetwork ι τ :=
  ⟨cs, fun _ ↦ f, v, C⟩

/-- Definitional equality for `SemiSymmetricNetwork.ofCommon`. -/
theorem SemiSymmetricNetwork.ofCommon_def {ι τ : Type*} (cs : ConflictStructure ι τ)
    (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ) :
    SemiSymmetricNetwork.ofCommon cs f v C = ⟨cs, fun _ ↦ f, v, C⟩ :=
  rfl

/-- Underlying conflict structure of `SemiSymmetricNetwork.ofCommon`. -/
@[simp, grind =]
theorem SemiSymmetricNetwork.ofCommon_toConflictStructure {ι τ : Type*}
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ) :
    (SemiSymmetricNetwork.ofCommon cs f v C).toConflictStructure = cs :=
  rfl

/-- Production function family of `SemiSymmetricNetwork.ofCommon`. -/
@[simp, grind =]
theorem SemiSymmetricNetwork.ofCommon_prodFn {ι τ : Type*}
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ) :
    (SemiSymmetricNetwork.ofCommon cs f v C).prodFn = fun _ ↦ f :=
  rfl

/-- Prize vector of `SemiSymmetricNetwork.ofCommon`. -/
@[simp, grind =]
theorem SemiSymmetricNetwork.ofCommon_prize {ι τ : Type*}
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ) :
    (SemiSymmetricNetwork.ofCommon cs f v C).prize = v :=
  rfl

/-- Cost function of `SemiSymmetricNetwork.ofCommon`. -/
@[simp, grind =]
theorem SemiSymmetricNetwork.ofCommon_cost {ι τ : Type*}
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ) :
    (SemiSymmetricNetwork.ofCommon cs f v C).cost = C :=
  rfl

/-- Validity of a weak semi-symmetric conflict network (allowing piecewise $C^1$ concave production
functions on realized battle sizes). -/
class IsWeakSemiSymmetricNetwork {ι τ : Type*} [Fintype ι] [Fintype τ]
    (net : SemiSymmetricNetwork ι τ) : Prop where
  /-- The conflict structure is semi-regular. -/
  semiRegular : IsSemiRegular net.toConflictStructure
  /-- Each realized size-$k$ production function is a weak contest production function. -/
  prodFn_weak : ∀ k ∈ net.toConflictStructure.battleSizes, IsWeakContestProdFn (net.prodFn k)
  /-- Each realized size-$k$ battle prize is strictly positive. -/
  prize_pos : ∀ k ∈ net.toConflictStructure.battleSizes, 0 < net.prize k
  /-- The cost function satisfies `IsCostFn`. -/
  cost_valid : IsCostFn net.cost

/-- Validity of a semi-symmetric conflict network ($C^2$ contest production functions on realized
battle sizes, strictly positive prizes, and valid cost function). -/
class IsSemiSymmetricNetwork {ι τ : Type*} [Fintype ι] [Fintype τ]
    (net : SemiSymmetricNetwork ι τ) : Prop extends IsWeakSemiSymmetricNetwork net where
  /-- Each realized size-$k$ production function satisfies `IsContestProdFn`. -/
  prodFn_valid : ∀ k ∈ net.toConflictStructure.battleSizes, IsContestProdFn (net.prodFn k)
  prodFn_weak k hk := (prodFn_valid k hk).toIsWeakContestProdFn

section StrategiesAndPayoffs

variable {ι τ : Type*}

/-- Discriminatory-effort strategy type for player $i$: nonnegative-valued efforts indexed by
battles in which $i$ participates. -/
abbrev DEStrategy (cs : ConflictStructure ι τ) (i : ι) : Type _ :=
  {t : τ // cs.participates i t = true} → ℝ

/-- Discriminatory-effort strategy profile assigning a strategy to every player. -/
abbrev DEProfile (cs : ConflictStructure ι τ) : Type _ :=
  ∀ i : ι, DEStrategy cs i

/-- Feasible discriminatory-effort strategy set $\mathbb{R}_+^{t_i}$ for player $i$. -/
def deStrategySet (cs : ConflictStructure ι τ) (i : ι) : Set (DEStrategy cs i) :=
  {xi | ∀ t, 0 ≤ xi t}

/-- Definitional equality for `deStrategySet`. -/
theorem deStrategySet_def (cs : ConflictStructure ι τ) (i : ι) :
    deStrategySet cs i = {xi | ∀ t, 0 ≤ xi t} :=
  rfl

/-- Membership characterization for `deStrategySet`. -/
@[simp, grind =]
theorem mem_deStrategySet_iff {cs : ConflictStructure ι τ} {i : ι} {xi : DEStrategy cs i} :
    xi ∈ deStrategySet cs i ↔ ∀ t, 0 ≤ xi t :=
  Iff.rfl

/-- A discriminatory-effort profile $\bm{x}$ is semi-symmetric if efforts depend only on battle
size: there exists $(v_k)$ such that $x_i^t = v_{n^t}$ whenever $\gamma_i^t = 1$. -/
def IsSemiSymmetricProfile [Fintype ι] (cs : ConflictStructure ι τ) (x : DEProfile cs) : Prop :=
  ∃ v : ℕ → ℝ, ∀ (i : ι) (t : {t : τ // cs.participates i t = true}),
    x i t = v (cs.battleSize t.1)

/-- Definitional equality for `IsSemiSymmetricProfile`. -/
theorem isSemiSymmetricProfile_def [Fintype ι] (cs : ConflictStructure ι τ) (x : DEProfile cs) :
    IsSemiSymmetricProfile cs x =
      (∃ v : ℕ → ℝ, ∀ (i : ι) (t : {t : τ // cs.participates i t = true}),
        x i t = v (cs.battleSize t.1)) :=
  rfl

/-- Logical characterization of `IsSemiSymmetricProfile`. -/
@[simp, grind =]
theorem isSemiSymmetricProfile_iff [Fintype ι] {cs : ConflictStructure ι τ} {x : DEProfile cs} :
    IsSemiSymmetricProfile cs x ↔
      ∃ v : ℕ → ℝ, ∀ (i : ι) (t : {t : τ // cs.participates i t = true}),
        x i t = v (cs.battleSize t.1) :=
  Iff.rfl

/-- Construct the semi-symmetric discriminatory-effort profile induced by size-indexed efforts
$v : \mathbb{N} \to \mathbb{R}$. -/
def semiSymmProfile [Fintype ι] (cs : ConflictStructure ι τ) (v : ℕ → ℝ) : DEProfile cs :=
  fun _ t ↦ v (cs.battleSize t.1)

/-- Definitional equality for `semiSymmProfile`. -/
theorem semiSymmProfile_def [Fintype ι] (cs : ConflictStructure ι τ) (v : ℕ → ℝ) :
    semiSymmProfile cs v = fun _ t ↦ v (cs.battleSize t.1) :=
  rfl

/-- Pointwise evaluation of `semiSymmProfile`. -/
@[simp, grind =]
theorem semiSymmProfile_apply [Fintype ι] {cs : ConflictStructure ι τ} {v : ℕ → ℝ}
    {i : ι} {t : {t : τ // cs.participates i t = true}} :
    semiSymmProfile cs v i t = v (cs.battleSize t.1) :=
  rfl

/-- Total contest production $\sum_{j \in \mathcal{N}^t} f_{n^t}(x_j^t)$ in battle $t$. -/
noncomputable def deBattleSum [Fintype ι] (net : SemiSymmetricNetwork ι τ)
    (x : DEProfile net.toConflictStructure) (t : τ) : ℝ :=
  ∑ i : ι, if h : net.toConflictStructure.participates i t = true then
    net.prodFn (net.toConflictStructure.battleSize t) (x i ⟨t, h⟩) else 0

/-- Definitional equality for `deBattleSum`. -/
theorem deBattleSum_def [Fintype ι] (net : SemiSymmetricNetwork ι τ)
    (x : DEProfile net.toConflictStructure) (t : τ) :
    deBattleSum net x t =
      ∑ i : ι, if h : net.toConflictStructure.participates i t = true then
        net.prodFn (net.toConflictStructure.battleSize t) (x i ⟨t, h⟩) else 0 :=
  rfl

/-- Evaluation lemma for `deBattleSum`. -/
@[simp, grind =]
theorem deBattleSum_apply [Fintype ι] {net : SemiSymmetricNetwork ι τ}
    {x : DEProfile net.toConflictStructure} {t : τ} :
    deBattleSum net x t =
      ∑ i : ι, if h : net.toConflictStructure.participates i t = true then
        net.prodFn (net.toConflictStructure.battleSize t) (x i ⟨t, h⟩) else 0 :=
  rfl

/-- Logit contest success function $p_i^t(\bm{x}^t)$ giving player $i$'s winning probability in
battle $t$, defaulting to $1 / n^t$ when the aggregate contest production in battle $t$ is $0$. -/
noncomputable def csf [Fintype ι] (net : SemiSymmetricNetwork ι τ)
    (x : DEProfile net.toConflictStructure) (i : ι) (t : τ)
    (ht : net.toConflictStructure.participates i t = true) : ℝ :=
  let s := deBattleSum net x t
  if s = 0 then (net.toConflictStructure.battleSize t : ℝ)⁻¹
  else net.prodFn (net.toConflictStructure.battleSize t) (x i ⟨t, ht⟩) / s

/-- Definitional equality for `csf`. -/
theorem csf_def [Fintype ι] (net : SemiSymmetricNetwork ι τ)
    (x : DEProfile net.toConflictStructure) (i : ι) (t : τ)
    (ht : net.toConflictStructure.participates i t = true) :
    csf net x i t ht =
      let s := deBattleSum net x t
      if s = 0 then (net.toConflictStructure.battleSize t : ℝ)⁻¹
      else net.prodFn (net.toConflictStructure.battleSize t) (x i ⟨t, ht⟩) / s :=
  rfl

/-- Evaluation lemma for `csf`. -/
@[simp, grind =]
theorem csf_apply [Fintype ι] {net : SemiSymmetricNetwork ι τ}
    {x : DEProfile net.toConflictStructure} {i : ι} {t : τ}
    {ht : net.toConflictStructure.participates i t = true} :
    csf net x i t ht =
      if deBattleSum net x t = 0 then (net.toConflictStructure.battleSize t : ℝ)⁻¹
      else net.prodFn (net.toConflictStructure.battleSize t) (x i ⟨t, ht⟩) /
        deBattleSum net x t :=
  rfl

/-- Evaluation of `csf` when the aggregate battle production vanishes. -/
theorem csf_of_deBattleSum_eq_zero [Fintype ι] {net : SemiSymmetricNetwork ι τ}
    {x : DEProfile net.toConflictStructure} {i : ι} {t : τ}
    (ht : net.toConflictStructure.participates i t = true) (hs : deBattleSum net x t = 0) :
    csf net x i t ht = (net.toConflictStructure.battleSize t : ℝ)⁻¹ := by
  simp only [csf_apply, hs, ↓reduceIte]

/-- Evaluation of `csf` when the aggregate battle production is nonzero. -/
theorem csf_of_deBattleSum_ne_zero [Fintype ι] {net : SemiSymmetricNetwork ι τ}
    {x : DEProfile net.toConflictStructure} {i : ι} {t : τ}
    (ht : net.toConflictStructure.participates i t = true) (hs : deBattleSum net x t ≠ 0) :
    csf net x i t ht =
      net.prodFn (net.toConflictStructure.battleSize t) (x i ⟨t, ht⟩) / deBattleSum net x t := by
  simp only [csf_apply, hs, ↓reduceIte]

/-- Total effort $X_i = \sum_{t \in \mathcal{T}_i} x_i^t$ exerted by player $i$ under a
discriminatory-effort profile. -/
noncomputable def deTotalEffort [Fintype τ] (cs : ConflictStructure ι τ)
    (x : DEProfile cs) (i : ι) : ℝ :=
  ∑ t : {t : τ // cs.participates i t = true}, x i t

/-- Definitional equality for `deTotalEffort`. -/
theorem deTotalEffort_def [Fintype τ] (cs : ConflictStructure ι τ)
    (x : DEProfile cs) (i : ι) :
    deTotalEffort cs x i = ∑ t : {t : τ // cs.participates i t = true}, x i t :=
  rfl

/-- Evaluation lemma for `deTotalEffort`. -/
@[simp, grind =]
theorem deTotalEffort_apply [Fintype τ] {cs : ConflictStructure ι τ}
    {x : DEProfile cs} {i : ι} :
    deTotalEffort cs x i = ∑ t : {t : τ // cs.participates i t = true}, x i t :=
  rfl

/-- Expected payoff $\Pi_i(\bm{x})$ of player $i$ under discriminatory effort. -/
noncomputable def dePayoff [Fintype ι] [Fintype τ] (net : SemiSymmetricNetwork ι τ)
    (i : ι) (x : DEProfile net.toConflictStructure) : ℝ :=
  (∑ t : {t : τ // net.toConflictStructure.participates i t = true},
    net.prize (net.toConflictStructure.battleSize t.1) * csf net x i t.1 t.2) -
      net.cost (deTotalEffort net.toConflictStructure x i)

/-- Definitional equality for `dePayoff`. -/
theorem dePayoff_def [Fintype ι] [Fintype τ] (net : SemiSymmetricNetwork ι τ)
    (i : ι) (x : DEProfile net.toConflictStructure) :
    dePayoff net i x =
      (∑ t : {t : τ // net.toConflictStructure.participates i t = true},
        net.prize (net.toConflictStructure.battleSize t.1) * csf net x i t.1 t.2) -
          net.cost (deTotalEffort net.toConflictStructure x i) :=
  rfl

/-- Evaluation lemma for `dePayoff`. -/
@[simp, grind =]
theorem dePayoff_apply [Fintype ι] [Fintype τ] {net : SemiSymmetricNetwork ι τ}
    {i : ι} {x : DEProfile net.toConflictStructure} :
    dePayoff net i x =
      (∑ t : {t : τ // net.toConflictStructure.participates i t = true},
        net.prize (net.toConflictStructure.battleSize t.1) * csf net x i t.1 t.2) -
          net.cost (deTotalEffort net.toConflictStructure x i) :=
  rfl

/-- Embed a uniform-effort profile $x : \iota \to \mathbb{R}$ as a discriminatory-effort profile
by setting $x_i^t = x_i$ across all participating battles $t \in \mathcal{T}_i$. -/
def ueEmbed (cs : ConflictStructure ι τ) (x : ι → ℝ) : DEProfile cs :=
  fun i _ ↦ x i

/-- Definitional equality for `ueEmbed`. -/
theorem ueEmbed_def (cs : ConflictStructure ι τ) (x : ι → ℝ) :
    ueEmbed cs x = fun i _ ↦ x i :=
  rfl

/-- Pointwise evaluation of `ueEmbed`. -/
@[simp, grind =]
theorem ueEmbed_apply {cs : ConflictStructure ι τ} {x : ι → ℝ} {i : ι}
    {t : {t : τ // cs.participates i t = true}} :
    ueEmbed cs x i t = x i :=
  rfl

/-- Expected payoff $\Pi_i^u(x_i, x_{-i})$ of player $i$ under uniform effort. -/
noncomputable def uePayoff [Fintype ι] [Fintype τ] (net : SemiSymmetricNetwork ι τ)
    (i : ι) (x : ι → ℝ) : ℝ :=
  dePayoff net i (ueEmbed net.toConflictStructure x)

/-- Definitional equality for `uePayoff`. -/
theorem uePayoff_def [Fintype ι] [Fintype τ] (net : SemiSymmetricNetwork ι τ)
    (i : ι) (x : ι → ℝ) :
    uePayoff net i x = dePayoff net i (ueEmbed net.toConflictStructure x) :=
  rfl

/-- Evaluation lemma for `uePayoff`. -/
@[simp, grind =]
theorem uePayoff_apply [Fintype ι] [Fintype τ] {net : SemiSymmetricNetwork ι τ}
    {i : ι} {x : ι → ℝ} :
    uePayoff net i x = dePayoff net i (ueEmbed net.toConflictStructure x) :=
  rfl

/-- Nash equilibrium under discriminatory effort (DE) on nonnegative per-battle effort sets. -/
def IsDENashEquilibrium [Fintype ι] [Fintype τ] [DecidableEq ι]
    (net : SemiSymmetricNetwork ι τ) (x : DEProfile net.toConflictStructure) : Prop :=
  GameTheory.IsNashEquilibriumOn (deStrategySet net.toConflictStructure) (dePayoff net) x

/-- Definitional equality for `IsDENashEquilibrium`. -/
theorem isDENashEquilibrium_def [Fintype ι] [Fintype τ] [DecidableEq ι]
    (net : SemiSymmetricNetwork ι τ) (x : DEProfile net.toConflictStructure) :
    IsDENashEquilibrium net x =
      GameTheory.IsNashEquilibriumOn (deStrategySet net.toConflictStructure) (dePayoff net) x :=
  rfl

/-- Logical characterization of `IsDENashEquilibrium`. -/
@[simp, grind =]
theorem isDENashEquilibrium_iff [Fintype ι] [Fintype τ] [DecidableEq ι]
    {net : SemiSymmetricNetwork ι τ} {x : DEProfile net.toConflictStructure} :
    IsDENashEquilibrium net x ↔
      GameTheory.IsNashEquilibriumOn (deStrategySet net.toConflictStructure) (dePayoff net) x :=
  Iff.rfl

/-- Nash equilibrium under uniform effort (UE) on nonnegative scalar effort sets $[0, \infty)$. -/
def IsUENashEquilibrium [Fintype ι] [Fintype τ] [DecidableEq ι]
    (net : SemiSymmetricNetwork ι τ) (x : ι → ℝ) : Prop :=
  GameTheory.IsNashEquilibriumOn (fun _ : ι ↦ Set.Ici (0 : ℝ)) (uePayoff net) x

/-- Definitional equality for `IsUENashEquilibrium`. -/
theorem isUENashEquilibrium_def [Fintype ι] [Fintype τ] [DecidableEq ι]
    (net : SemiSymmetricNetwork ι τ) (x : ι → ℝ) :
    IsUENashEquilibrium net x =
      GameTheory.IsNashEquilibriumOn (fun _ : ι ↦ Set.Ici (0 : ℝ)) (uePayoff net) x :=
  rfl

/-- Logical characterization of `IsUENashEquilibrium`. -/
@[simp, grind =]
theorem isUENashEquilibrium_iff [Fintype ι] [Fintype τ] [DecidableEq ι]
    {net : SemiSymmetricNetwork ι τ} {x : ι → ℝ} :
    IsUENashEquilibrium net x ↔
      GameTheory.IsNashEquilibriumOn (fun _ : ι ↦ Set.Ici (0 : ℝ)) (uePayoff net) x :=
  Iff.rfl

/-- Total contest production in battle $t$ under a semi-symmetric profile `semiSymmProfile cs v`
equals $n^t f_{n^t}(v_{n^t})$. -/
theorem deBattleSum_semiSymmProfile [Fintype ι] (net : SemiSymmetricNetwork ι τ)
    (v : ℕ → ℝ) (t : τ) :
    deBattleSum net (semiSymmProfile net.toConflictStructure v) t =
      (net.toConflictStructure.battleSize t : ℝ) *
        net.prodFn (net.toConflictStructure.battleSize t)
          (v (net.toConflictStructure.battleSize t)) := by
  rw [deBattleSum_apply]
  calc
    ∑ i : ι, (if h : net.toConflictStructure.participates i t = true then
        net.prodFn (net.toConflictStructure.battleSize t)
          (semiSymmProfile net.toConflictStructure v i ⟨t, h⟩) else 0)
      = ∑ i : ι, (if net.toConflictStructure.participates i t = true then
          net.prodFn (net.toConflictStructure.battleSize t)
            (v (net.toConflictStructure.battleSize t)) else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs with h <;> simp only [semiSymmProfile_apply]
    _ = ∑ _i ∈ net.toConflictStructure.participants t,
          net.prodFn (net.toConflictStructure.battleSize t)
            (v (net.toConflictStructure.battleSize t)) := by
          rw [ConflictStructure.participants_def, Finset.sum_filter]
    _ = (net.toConflictStructure.battleSize t : ℝ) *
          net.prodFn (net.toConflictStructure.battleSize t)
            (v (net.toConflictStructure.battleSize t)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ConflictStructure.battleSize_apply]

private lemma sum_subtype_playerBattles [Fintype τ] (cs : ConflictStructure ι τ) (i : ι)
    (g : τ → ℝ) :
    (∑ t : {t : τ // cs.participates i t = true}, g t.1) =
      ∑ t ∈ cs.playerBattles i, g t := by
  exact (Finset.sum_subtype (cs.playerBattles i)
    (fun _ ↦ ConflictStructure.mem_playerBattles_iff) g).symm

section SemiSymmEvaluation

variable [Fintype ι] [Fintype τ]

/-- Under a positive semi-symmetric effort profile, every participant in battle $t$ wins with
equal probability $1 / n^t$. -/
theorem csf_semiSymmProfile_of_pos (net : SemiSymmetricNetwork ι τ)
    [hnet : IsWeakSemiSymmetricNetwork net] {v : ℕ → ℝ} {i : ι} {t : τ}
    (ht : net.toConflictStructure.participates i t = true)
    (hv : 0 < v (net.toConflictStructure.battleSize t)) :
    csf net (semiSymmProfile net.toConflictStructure v) i t ht =
      (net.toConflictStructure.battleSize t : ℝ)⁻¹ := by
  have hk_mem : net.toConflictStructure.battleSize t ∈ net.toConflictStructure.battleSizes :=
    ConflictStructure.mem_battleSizes_iff.mpr ⟨t, rfl⟩
  have hf := hnet.prodFn_weak _ hk_mem
  have hf_pos :
      0 < net.prodFn (net.toConflictStructure.battleSize t)
        (v (net.toConflictStructure.battleSize t)) :=
    @pos_of_pos_of_isWeakContestProdFn _ hf _ hv
  have hsemi := hnet.semiRegular
  have h2 : 2 ≤ net.toConflictStructure.battleSize t :=
    two_le_of_mem_battleSizes hk_mem
  have hn_pos : (0 : ℝ) < (net.toConflictStructure.battleSize t : ℝ) := by positivity
  have hsum : deBattleSum net (semiSymmProfile net.toConflictStructure v) t =
      (net.toConflictStructure.battleSize t : ℝ) *
        net.prodFn (net.toConflictStructure.battleSize t)
          (v (net.toConflictStructure.battleSize t)) :=
    deBattleSum_semiSymmProfile net v t
  have hsum_ne : deBattleSum net (semiSymmProfile net.toConflictStructure v) t ≠ 0 := by
    rw [hsum]
    exact (mul_pos hn_pos hf_pos).ne'
  rw [csf_of_deBattleSum_ne_zero ht hsum_ne, hsum, semiSymmProfile_apply]
  have hf_ne :
      net.prodFn (net.toConflictStructure.battleSize t)
        (v (net.toConflictStructure.battleSize t)) ≠ 0 := hf_pos.ne'
  field_simp

/-- Total effort of player $i$ under a semi-symmetric profile `semiSymmProfile cs v` equals
$\sum_{k \in \mathcal{K}} d_k v_k$. -/
theorem deTotalEffort_semiSymmProfile {cs : ConflictStructure ι τ} [IsSemiRegular cs]
    (v : ℕ → ℝ) (i : ι) :
    deTotalEffort cs (semiSymmProfile cs v) i =
      ∑ k ∈ cs.battleSizes, (cs.deg k : ℝ) * v k := by
  rw [deTotalEffort_apply]
  have hsub :
      (∑ t : {t : τ // cs.participates i t = true}, semiSymmProfile cs v i t) =
        ∑ t ∈ cs.playerBattles i, v (cs.battleSize t) := by
    simp_rw [semiSymmProfile_apply]
    exact sum_subtype_playerBattles cs i fun t ↦ v (cs.battleSize t)
  rw [hsub]
  exact sum_playerBattles_size i v

/-- Payoff of player $i$ under a positive semi-symmetric profile `semiSymmProfile cs v` equals
$\sum_{k \in \mathcal{K}} d_k \cdot \mathrm{prize}(k) / k - C(\sum_{k \in \mathcal{K}} d_k v_k)$.
-/
theorem dePayoff_semiSymmProfile_of_pos (net : SemiSymmetricNetwork ι τ)
    [hnet : IsWeakSemiSymmetricNetwork net] {v : ℕ → ℝ}
    (hv : ∀ k ∈ net.toConflictStructure.battleSizes, 0 < v k) (i : ι) :
    dePayoff net i (semiSymmProfile net.toConflictStructure v) =
      (∑ k ∈ net.toConflictStructure.battleSizes,
        (net.toConflictStructure.deg k : ℝ) * net.prize k / k) -
          net.cost (∑ k ∈ net.toConflictStructure.battleSizes,
            (net.toConflictStructure.deg k : ℝ) * v k) := by
  have hsemi := hnet.semiRegular
  rw [dePayoff_apply, deTotalEffort_semiSymmProfile v i]
  congr 1
  have hterm :
      (∑ t : {t : τ // net.toConflictStructure.participates i t = true},
        net.prize (net.toConflictStructure.battleSize t.1) *
          csf net (semiSymmProfile net.toConflictStructure v) i t.1 t.2) =
        ∑ t : {t : τ // net.toConflictStructure.participates i t = true},
          net.prize (net.toConflictStructure.battleSize t.1) /
            (net.toConflictStructure.battleSize t.1 : ℝ) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hkt : net.toConflictStructure.battleSize t.1 ∈ net.toConflictStructure.battleSizes :=
      ConflictStructure.mem_battleSizes_iff.mpr ⟨t.1, rfl⟩
    rw [csf_semiSymmProfile_of_pos net t.2 (hv _ hkt), div_eq_mul_inv]
  rw [hterm]
  rw [sum_subtype_playerBattles net.toConflictStructure i fun t ↦
    net.prize (net.toConflictStructure.battleSize t) /
      (net.toConflictStructure.battleSize t : ℝ)]
  rw [sum_playerBattles_size i (fun k ↦ net.prize k / (k : ℝ))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_div_assoc']

/-- Payoff of player $i$ under a positive constant uniform-effort profile $(u, \dots, u)$. -/
theorem uePayoff_const_of_pos (net : SemiSymmetricNetwork ι τ)
    [hnet : IsWeakSemiSymmetricNetwork net] (i : ι) {u : ℝ} (hu : 0 < u) :
    uePayoff net i (fun _ ↦ u) =
      (∑ k ∈ net.toConflictStructure.battleSizes,
        (net.toConflictStructure.deg k : ℝ) * net.prize k / k) -
          net.cost ((∑ k ∈ net.toConflictStructure.battleSizes,
            (net.toConflictStructure.deg k : ℝ)) * u) := by
  have heq : ueEmbed net.toConflictStructure (fun _ ↦ u) =
      semiSymmProfile net.toConflictStructure (fun _ ↦ u) := rfl
  rw [uePayoff_apply, heq, dePayoff_semiSymmProfile_of_pos net (fun _ _ ↦ hu) i, Finset.sum_mul]

end SemiSymmEvaluation

end StrategiesAndPayoffs

end SemiSymmetricNetworkSection

end Papers.arxiv_2302_09861
