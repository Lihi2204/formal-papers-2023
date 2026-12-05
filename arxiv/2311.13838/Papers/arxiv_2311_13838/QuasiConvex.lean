module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Nesterov, "Primal subgradient methods
   with predefined stepsizes", arXiv:2311.13838 (v1), https://arxiv.org/abs/2311.13838v1. Original
   paper copyright (c) 2023 Yurii Nesterov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2311_13838.DualStep
public import Papers.arxiv_2311_13838.DivergenceDelay
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Topology.Algebra.Module.Multilinear.Topology

/-!
# Primal Subgradient Method for Constrained Quasi-Convex Optimization

Section 2 of Yurii Nesterov, *Primal subgradient methods with predefined stepsizes*
(`arXiv:2311.13838v1`), formalized under standard Lean axioms. Covers the quasi-convex directional
oracle, extended-real and real growth moduli, unit and recession directions, directional proximity
measure, growth-modulus upper bound, the indirectly controlled basic subgradient method, cumulative
directional-proximity bounds, unconditional best-iterate guarantees, smooth higher-order Taylor
growth and constant-step rates, and concrete counterexamples and witnesses.

## Main declarations

- `Papers.arxiv_2311_13838.IsQuasiGradOracle`: nonzero linear functional `g : StrongDual ℝ E`
  satisfying `∀ y ∈ dom_f0, 0 ≤ g (y - x) → f0 x ≤ f0 y`, bridged to convex subgradients and
  Fréchet derivatives of convex and quasi-convex objectives.
- `Papers.arxiv_2311_13838.growthModulus`, `Papers.arxiv_2311_13838.growthModulusReal`:
  extended-real growth modulus taking `⊤` outside `dom_f0` together with its real supremum form
  and local finiteness near `0`.
- `Papers.arxiv_2311_13838.IsUnitDir`, `Papers.arxiv_2311_13838.IsRecessionDir`,
  `Papers.arxiv_2311_13838.dirProximity`: unit directions, recession directions, directional
  proximity `g (x - xStar) / g d`, and growth-modulus bound `sub_le_growthModulus_dirProximity`.
- `Papers.arxiv_2311_13838.IsBasicSubgradTraj`, `Papers.arxiv_2311_13838.iterStepDir`:
  indirectly controlled basic subgradient trajectory, normalized displacement recession direction,
  one-step Bregman recurrence `nesterovBregman_succ_le_sub_dirProximity`, cumulative rate
  `sum_mul_dirProximity_le`, and unconditional best-iterate bound `exists_le_N_dirProximity_le`.
- `Papers.arxiv_2311_13838.SelfAdjointPosDefOp.multilinearNorm`,
  `Papers.arxiv_2311_13838.sub_le_taylor_of_contDiff_multilinearNorm_lip`,
  `Papers.arxiv_2311_13838.exists_le_N_sub_le_taylor_const_step`: `B`-induced multilinear norm,
  higher-order Taylor growth bound, constant-step convergence rate, and 2D Euclidean witness
  `exists_euclideanSpace_two_quasiConvex_rate_witness`.

## Source correspondence

- `main.tex`, Section 2 (`\label{sc-Quasi}`, lines 247–476):
  - `\label{prob-Quasi}` `(2.1)`, `\label{eq-XInter}` `(2.2)`, `\label{def-Grad}` `(2.3)`:
    `IsQuasiGradOracle`, `isQuasiGradOracle_iff_ereal`, `IsQuasiGradOracle.apply_sub_pos_of_lt`,
    `IsSubgradOn.isQuasiGradOracle`, `IsSubgradOn.apply_sub_nonneg_of_isMinOn`,
    `isQuasiGradOracle_of_convexOn_hasFDerivWithinAt`,
    `isQuasiGradOracle_of_quasiconvexOn_hasFDerivAt`.
  - `\label{def-Grow}` `(2.4)`, `\label{def-PM}` `(2.5)`: `growthModulus`, `growthModulusReal`,
    `growthModulus_eq_top_of_notMem`, `growthModulus_eq_coe_growthModulusReal`,
    `exists_pos_growthModulus_lt_top`, `IsUnitDir`, `IsRecessionDir`, `dirProximity`,
    `dirProximity_nonneg`.
  - `\label{lm-PM}`, `\label{eq-PM}` (Lemma 1, `(2.6)`): `sub_le_growthModulus_dirProximity`,
    `sub_le_growthModulusReal_dirProximity`,
    `exists_quasiGradOracle_dirProximity_neg_counterexample`.
  - `\label{met-SGM}` `(2.9)`, `\label{eq-Diverge}` `(2.12)`, `\label{eq-Cond}` `(2.13)`,
    `\label{eq-RNext}` (Lemma 3, `(2.16)`–`(2.17)`):
    `IsBasicSubgradTraj`, `iterStepDir`, `IsBasicSubgradTraj.isRecessionDir_iterStepDir`,
    `nesterovBregman_succ_le_sub_dirProximity`, `sum_mul_dirProximity_le`,
    `exists_le_N_dirProximity_le`, `exists_basicSubgradTraj_sum_gt_counterexample`.
  - `\label{eq-MuGrow}` `(2.18)`, `\label{eq-SSize}` `(2.19)`, `\label{eq-FRate}` `(2.20)`:
    `SelfAdjointPosDefOp.multilinearNorm`, `sub_le_taylor_of_contDiff_multilinearNorm_lip`,
    `growthModulus_univ_le_taylor_ofHilbert`, `exists_le_N_sub_le_taylor_const_step`,
    `exists_euclideanSpace_two_quasiConvex_rate_witness`.

## Formalization Notes

- In `\label{def-PM}` `(2.5)`, `\label{lm-PM}` (Lemma 1), and `\label{lm-Sum}` (Lemma 3), the sign
  inequality `⟨f_0'(x), x - x^*⟩ ≥ 0` (hence `δ_d(x) ≥ 0`) holds automatically whenever
  `f_0(x) > f_0(x^*)` (`IsQuasiGradOracle.apply_sub_pos_of_lt`), whenever `f_0'(x)` is a convex
  subgradient (`IsSubgradOn.apply_sub_nonneg_of_isMinOn`), and whenever `f_0` is quasi-convex and
  differentiable at `x` (`nonneg_apply_sub_of_quasiconvexOn_hasFDerivWithinAt`). At a flat-bottom
  optimal point `f_0(x) = f_0(x^*)`, however, condition `\label{def-Grad}` `(2.3)` alone allows a
  nonzero functional pointing away from `x^*`, making `δ_d(x) < 0` and violating `(2.6)` and the
  raw sum `(2.16)` (`exists_quasiGradOracle_dirProximity_neg_counterexample` and
  `exists_basicSubgradTraj_sum_gt_counterexample`), while the best-iterate directional proximity
  and function-value convergence bounds (`exists_le_N_dirProximity_le` and
  `exists_le_N_sub_le_taylor_const_step`) hold unconditionally.
-/

public section

namespace Papers.arxiv_2311_13838

open Filter Finset Optimization Set
open scoped InnerProductSpace Topology

/-! ### Quasi-convex directional oracle -/

section QuasiOracle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional quasi-gradient oracle condition at `x` for `f0 : E → ℝ` on domain `dom_f0`:
`g ≠ 0` and `0 ≤ g (y - x) → f0 x ≤ f0 y` for every `y ∈ dom_f0`. -/
def IsQuasiGradOracle (dom_f0 : Set E) (f0 : E → ℝ) (g : StrongDual ℝ E) (x : E) : Prop :=
  g ≠ 0 ∧ ∀ y ∈ dom_f0, 0 ≤ g (y - x) → f0 x ≤ f0 y

/-- Definitional unfolding of `IsQuasiGradOracle`. -/
theorem isQuasiGradOracle_def (dom_f0 : Set E) (f0 : E → ℝ) (g : StrongDual ℝ E) (x : E) :
    IsQuasiGradOracle dom_f0 f0 g x =
      (g ≠ 0 ∧ ∀ y ∈ dom_f0, 0 ≤ g (y - x) → f0 x ≤ f0 y) := by rfl

@[simp, grind =]
theorem isQuasiGradOracle_iff {dom_f0 : Set E} {f0 : E → ℝ} {g : StrongDual ℝ E} {x : E} :
    IsQuasiGradOracle dom_f0 f0 g x ↔
      g ≠ 0 ∧ ∀ y ∈ dom_f0, 0 ≤ g (y - x) → f0 x ≤ f0 y := by rfl

/-- Extended-real formulation of `IsQuasiGradOracle` assigning `⊤` outside `dom_f0`. -/
theorem isQuasiGradOracle_iff_ereal {dom_f0 : Set E} [DecidablePred (· ∈ dom_f0)] {f0 : E → ℝ}
    {g : StrongDual ℝ E} {x : E} :
    IsQuasiGradOracle dom_f0 f0 g x ↔
      g ≠ 0 ∧ ∀ y : E, 0 ≤ g (y - x) →
        ((f0 x : ℝ) : EReal) ≤ if y ∈ dom_f0 then ((f0 y : ℝ) : EReal) else ⊤ := by
  rw [isQuasiGradOracle_iff]
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h y hy_mem hy ↦ ?_⟩
  · split_ifs with hy_mem
    · exact EReal.coe_le_coe_iff.mpr (h y hy_mem hy)
    · exact le_top
  · have hle := h y hy
    rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hy_mem).elim] at hle
    exact EReal.coe_le_coe_iff.mp hle

/-- Non-vanishing of `g` under `IsQuasiGradOracle`. -/
theorem IsQuasiGradOracle.ne_zero {dom_f0 : Set E} {f0 : E → ℝ} {g : StrongDual ℝ E} {x : E}
    (hg : IsQuasiGradOracle dom_f0 f0 g x) : g ≠ 0 := hg.1

/-- Strict positivity `0 < g (x - y)` whenever `y ∈ dom_f0` has strictly smaller objective value
`f0 y < f0 x`. -/
theorem IsQuasiGradOracle.apply_sub_pos_of_lt {dom_f0 : Set E} {f0 : E → ℝ} {g : StrongDual ℝ E}
    {x y : E} (hg : IsQuasiGradOracle dom_f0 f0 g x) (hy : y ∈ dom_f0) (hlt : f0 y < f0 x) :
    0 < g (x - y) := by
  by_contra! hle
  have hge : 0 ≤ g (y - x) := by rw [← neg_sub x y, map_neg]; linarith
  exact (hg.2 y hy hge).not_gt hlt

/-- Every nonzero convex subgradient on `dom_f0` satisfies `IsQuasiGradOracle`. -/
theorem IsSubgradOn.isQuasiGradOracle {dom_f0 : Set E} {f0 : E → ℝ} {g : StrongDual ℝ E} {x : E}
    (hsub : IsSubgradOn dom_f0 f0 g x) (hg : g ≠ 0) :
    IsQuasiGradOracle dom_f0 f0 g x :=
  ⟨hg, fun y hy hnn ↦ by linarith [isSubgradOn_iff.mp hsub y hy]⟩

/-- Any convex subgradient at `x ∈ Q` satisfies `0 ≤ g (x - xStar)` relative to a minimizer
`xStar ∈ Q` on `Q ⊆ dom_f0`. -/
theorem IsSubgradOn.apply_sub_nonneg_of_isMinOn {dom_f0 Q : Set E} {f0 : E → ℝ}
    {g : StrongDual ℝ E} {x xStar : E} (hsub : IsSubgradOn dom_f0 f0 g x) (hQ : Q ⊆ dom_f0)
    (hx : x ∈ Q) (hxStar : xStar ∈ Q) (hmin : IsMinOn f0 Q xStar) :
    0 ≤ g (x - xStar) := by
  have hineq := isSubgradOn_iff.mp hsub xStar (hQ hxStar)
  have hneg : g (xStar - x) = -g (x - xStar) := by rw [← map_neg, neg_sub]
  have hle : f0 xStar ≤ f0 x := hmin hx
  linarith

/-- For convex `f0` on `dom_f0`, any nonzero Fréchet derivative within `dom_f0` at `x ∈ dom_f0`
satisfies `IsQuasiGradOracle`. -/
theorem isQuasiGradOracle_of_convexOn_hasFDerivWithinAt {dom_f0 : Set E} {f0 : E → ℝ}
    {g : StrongDual ℝ E} {x : E} (hf : ConvexOn ℝ dom_f0 f0) (hx : x ∈ dom_f0)
    (hg : HasFDerivWithinAt f0 g dom_f0 x) (hne : g ≠ 0) :
    IsQuasiGradOracle dom_f0 f0 g x :=
  (isSubgradOn_of_convexOn_hasFDerivWithinAt hf hx hg).isQuasiGradOracle hne

/-- For convex `f0` on `dom_f0`, any nonzero Fréchet derivative at `x ∈ dom_f0` satisfies
`IsQuasiGradOracle`. -/
theorem isQuasiGradOracle_of_convexOn_hasFDerivAt {dom_f0 : Set E} {f0 : E → ℝ}
    {g : StrongDual ℝ E} {x : E} (hf : ConvexOn ℝ dom_f0 f0) (hx : x ∈ dom_f0)
    (hg : HasFDerivAt f0 g x) (hne : g ≠ 0) :
    IsQuasiGradOracle dom_f0 f0 g x :=
  isQuasiGradOracle_of_convexOn_hasFDerivWithinAt hf hx hg.hasFDerivWithinAt hne

/-- For quasi-convex `f0` on `dom_f0`, any Fréchet derivative within `dom_f0` at `x ∈ dom_f0`
satisfies `0 ≤ g (x - z)` whenever `z ∈ dom_f0` and `f0 z ≤ f0 x`. -/
theorem nonneg_apply_sub_of_quasiconvexOn_hasFDerivWithinAt {dom_f0 : Set E} {f0 : E → ℝ}
    {g : StrongDual ℝ E} {x z : E} (hf : QuasiconvexOn ℝ dom_f0 f0) (hx : x ∈ dom_f0)
    (hz : z ∈ dom_f0) (hfz : f0 z ≤ f0 x) (hg : HasFDerivWithinAt f0 g dom_f0 x) :
    0 ≤ g (x - z) := by
  by_contra! hneg
  have hpos : 0 < g (z - x) := by rw [← neg_sub x z, map_neg]; linarith
  have hnorm_pos : 0 < ‖z - x‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hpos
  rw [hasFDerivWithinAt_iff_isLittleO] at hg
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hg.bound (div_pos hpos (by positivity : 0 < 2 * ‖z - x‖))))
  let t : ℝ := min (1 / 2) (δ / (2 * ‖z - x‖))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((min_le_left _ _).trans (by norm_num))
  let w : E := (1 - t) • x + t • z
  have hw_mem : w ∈ dom_f0 := (quasiconvexOn_iff_le_max.mp hf).1 hx hz ht1 ht_pos.le (by ring)
  have hwx : w - x = t • (z - x) := by dsimp only [w]; module
  have hw_dist : dist w x < δ := by
    rw [dist_eq_norm, hwx, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    calc
      t * ‖z - x‖ ≤ δ / (2 * ‖z - x‖) * ‖z - x‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  have hb := hball hw_dist hw_mem
  rw [hwx, map_smul, smul_eq_mul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht_pos] at hb
  have hlow := neg_le_of_abs_le hb
  rw [show g (z - x) / (2 * ‖z - x‖) * (t * ‖z - x‖) = t * g (z - x) / 2 by field_simp] at hlow
  have hw_le : f0 w ≤ f0 x :=
    ((quasiconvexOn_iff_le_max.mp hf).2 hx hz ht1 ht_pos.le (by ring)).trans (max_eq_left hfz).le
  linarith [mul_pos ht_pos hpos]

/-- Arrow–Enthoven property: for continuous quasi-convex `f0` on an open domain `dom_f0`, any
nonzero Fréchet derivative at `x ∈ dom_f0` satisfies `IsQuasiGradOracle`. -/
theorem isQuasiGradOracle_of_quasiconvexOn_hasFDerivAt {dom_f0 : Set E} {f0 : E → ℝ}
    {g : StrongDual ℝ E} {x : E} (hf : QuasiconvexOn ℝ dom_f0 f0) (hopen : IsOpen dom_f0)
    (hcont : ContinuousOn f0 dom_f0) (hx : x ∈ dom_f0) (hg : HasFDerivAt f0 g x) (hne : g ≠ 0) :
    IsQuasiGradOracle dom_f0 f0 g x := by
  refine ⟨hne, fun y hy hgy ↦ ?_⟩
  by_contra! hlt
  have hex_u : ∃ u : E, 0 < g u := by
    have hnot : ¬ ∀ v : E, g v = 0 := fun hall ↦ hne (by ext v; exact hall v)
    push Not at hnot
    obtain ⟨v, hv⟩ := hnot
    exact hv.lt_or_gt.elim (fun hn ↦ ⟨-v, by rw [map_neg]; linarith⟩) fun hp ↦ ⟨v, hp⟩
  obtain ⟨u, hu⟩ := hex_u
  have hmap : Continuous (fun s : ℝ ↦ y + s • u) := by fun_prop
  have hev_mem : ∀ᶠ s : ℝ in 𝓝 0, y + s • u ∈ dom_f0 :=
    hmap.continuousAt.eventually (by simpa using hopen.mem_nhds hy)
  have hev_lt : ∀ᶠ s : ℝ in 𝓝 0, f0 (y + s • u) < f0 x :=
    (ContinuousAt.comp (by simpa using hcont.continuousAt (hopen.mem_nhds hy))
      hmap.continuousAt).eventually (gt_mem_nhds (by simpa using hlt))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hev_mem.and hev_lt)
  let s : ℝ := δ / 2
  have hs_pos : 0 < s := half_pos hδ
  obtain ⟨hys_mem, hys_lt⟩ := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; exact half_lt_self hδ)
  have hle := nonneg_apply_sub_of_quasiconvexOn_hasFDerivWithinAt hf hx hys_mem hys_lt.le
    hg.hasFDerivWithinAt
  have hlin : g (x - (y + s • u)) = -g (y - x) - s * g u := by
    rw [show x - (y + s • u) = -(y - x) - s • u by abel, map_sub, map_neg, map_smul, smul_eq_mul]
  linarith [mul_pos hs_pos hu]

end QuasiOracle

/-! ### Growth modulus, recession directions, and directional proximity -/

section GrowthModulus

variable {E : Type*} [NormedAddCommGroup E]

/-- Extended-real growth modulus of `f0` on `dom_f0` around `xStar` at radius `r`:
`⨆ x, ⨆ (_ : ‖x - xStar‖ ≤ r), if x ∈ dom_f0 then ((f0 x - f0 xStar : ℝ) : EReal) else ⊤`. -/
noncomputable def growthModulus (dom_f0 : Set E) (f0 : E → ℝ) (xStar : E) (r : ℝ) : EReal := by
  classical
  exact ⨆ x : E, ⨆ (_ : ‖x - xStar‖ ≤ r),
    if x ∈ dom_f0 then ((f0 x - f0 xStar : ℝ) : EReal) else ⊤

/-- Unapplied definitional unfolding of `growthModulus`. -/
theorem growthModulus_def (dom_f0 : Set E) [DecidablePred (· ∈ dom_f0)] (f0 : E → ℝ) (xStar : E) :
    growthModulus dom_f0 f0 xStar = fun r ↦
      ⨆ x : E, ⨆ (_ : ‖x - xStar‖ ≤ r),
        if x ∈ dom_f0 then ((f0 x - f0 xStar : ℝ) : EReal) else ⊤ := by
  ext r
  change (⨆ x : E, ⨆ (_ : ‖x - xStar‖ ≤ r),
    @ite _ (x ∈ dom_f0) (Classical.propDecidable _) _ _) = _
  congr!

/-- Pointwise evaluation of `growthModulus`. -/
theorem growthModulus_apply (dom_f0 : Set E) [DecidablePred (· ∈ dom_f0)] (f0 : E → ℝ)
    (xStar : E) (r : ℝ) :
    growthModulus dom_f0 f0 xStar r =
      ⨆ x : E, ⨆ (_ : ‖x - xStar‖ ≤ r),
        if x ∈ dom_f0 then ((f0 x - f0 xStar : ℝ) : EReal) else ⊤ := by
  rw [growthModulus_def]

/-- Real-valued growth modulus `sSup ((fun x ↦ f0 x - f0 xStar) '' Metric.closedBall xStar r)`. -/
noncomputable def growthModulusReal (f0 : E → ℝ) (xStar : E) (r : ℝ) : ℝ :=
  sSup ((fun x ↦ f0 x - f0 xStar) '' Metric.closedBall xStar r)

/-- Pointwise evaluation of `growthModulusReal`. -/
theorem growthModulusReal_def (f0 : E → ℝ) (xStar : E) (r : ℝ) :
    growthModulusReal f0 xStar r =
      sSup ((fun x ↦ f0 x - f0 xStar) '' Metric.closedBall xStar r) := by rfl

/-- Monotonicity of `growthModulus` in the radius `r`. -/
theorem growthModulus_mono {dom_f0 : Set E} {f0 : E → ℝ} {xStar : E} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    growthModulus dom_f0 f0 xStar r₁ ≤ growthModulus dom_f0 f0 xStar r₂ := by
  classical
  rw [growthModulus_apply, growthModulus_apply]
  exact iSup_mono fun x ↦ iSup_mono' fun hx ↦ ⟨hx.trans hr, le_rfl⟩

/-- Nonnegativity `(0 : EReal) ≤ growthModulus dom_f0 f0 xStar r` for `0 ≤ r`. -/
theorem growthModulus_nonneg {dom_f0 : Set E} {f0 : E → ℝ} {xStar : E} {r : ℝ} (hr : 0 ≤ r) :
    (0 : EReal) ≤ growthModulus dom_f0 f0 xStar r := by
  classical
  rw [growthModulus_apply]
  refine le_iSup₂_of_le xStar (by simpa using hr) ?_
  split_ifs <;> simp

/-- If `y ∉ dom_f0` satisfies `‖y - xStar‖ ≤ r`, then `growthModulus dom_f0 f0 xStar r = ⊤`. -/
theorem growthModulus_eq_top_of_notMem {dom_f0 : Set E} {f0 : E → ℝ} {xStar y : E} {r : ℝ}
    (hy : y ∉ dom_f0) (hr : ‖y - xStar‖ ≤ r) :
    growthModulus dom_f0 f0 xStar r = ⊤ := by
  classical
  rw [growthModulus_apply, eq_top_iff]
  exact le_iSup₂_of_le y hr (by simp [hy])

/-- Coincidence `growthModulus dom_f0 f0 xStar r = (growthModulusReal f0 xStar r : EReal)` when
`0 ≤ r`, `Metric.closedBall xStar r ⊆ dom_f0`, and the shifted values are bounded above on the
closed ball. -/
theorem growthModulus_eq_coe_growthModulusReal {dom_f0 : Set E} {f0 : E → ℝ} {xStar : E} {r : ℝ}
    (hr : 0 ≤ r) (hsub : Metric.closedBall xStar r ⊆ dom_f0)
    (hbdd : BddAbove ((fun x ↦ f0 x - f0 xStar) '' Metric.closedBall xStar r)) :
    growthModulus dom_f0 f0 xStar r = ((growthModulusReal f0 xStar r : ℝ) : EReal) := by
  classical
  let S : Set ℝ := (fun x ↦ f0 x - f0 xStar) '' Metric.closedBall xStar r
  have hle : growthModulus dom_f0 f0 xStar r ≤ ((sSup S : ℝ) : EReal) := by
    rw [growthModulus_apply]
    refine iSup₂_le fun x hx ↦ ?_
    have hball : x ∈ Metric.closedBall xStar r := by rwa [Metric.mem_closedBall, dist_eq_norm]
    rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot (hsub hball)).elim]
    exact EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨x, hball, rfl⟩)
  have hnn : (0 : EReal) ≤ growthModulus dom_f0 f0 xStar r := growthModulus_nonneg hr
  rw [growthModulusReal_def]
  refine le_antisymm hle ?_
  lift growthModulus dom_f0 f0 xStar r to ℝ using
    ⟨(hle.trans_lt (EReal.coe_lt_top _)).ne, ((EReal.bot_lt_coe 0).trans_le hnn).ne'⟩ with m hm
  rw [EReal.coe_le_coe_iff]
  refine csSup_le ⟨0, xStar, Metric.mem_closedBall_self hr, sub_self _⟩ ?_
  rintro _ ⟨x, hx_ball, rfl⟩
  have hx_norm : ‖x - xStar‖ ≤ r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hx_ball
  have hterm : ((f0 x - f0 xStar : ℝ) : EReal) ≤ (m : EReal) := by
    rw [hm, growthModulus_apply]
    exact le_iSup₂_of_le x hx_norm (by simp [hsub hx_ball])
  exact EReal.coe_le_coe_iff.mp hterm

/-- Local finiteness of `growthModulus` near `0` when `xStar ∈ interior dom_f0` and `f0` is locally
bounded above at `xStar`. -/
theorem exists_pos_growthModulus_lt_top {dom_f0 : Set E} {f0 : E → ℝ} {xStar : E}
    (hxStar : xStar ∈ interior dom_f0) (hbdd : ∃ U ∈ 𝓝 xStar, BddAbove (f0 '' U)) :
    ∃ r₀ > 0, ∀ r ≤ r₀, growthModulus dom_f0 f0 xStar r < ⊤ := by
  classical
  obtain ⟨U, hU_nhds, C, hC⟩ := hbdd
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (mem_interior_iff_mem_nhds.mp hxStar) hU_nhds)
  refine ⟨δ / 2, half_pos hδ, fun r hr ↦ (growthModulus_mono hr).trans_lt ?_⟩
  refine (?_ : growthModulus dom_f0 f0 xStar (δ / 2) ≤ ((C - f0 xStar : ℝ) : EReal)).trans_lt
    (EReal.coe_lt_top _)
  rw [growthModulus_apply]
  refine iSup₂_le fun x hx ↦ ?_
  obtain ⟨hx_dom, hx_U⟩ := hball
    (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hx.trans_lt (half_lt_self hδ)))
  rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hx_dom).elim, EReal.coe_le_coe_iff]
  linarith [hC ⟨x, hx_U, rfl⟩]

/-- Unit-norm direction predicate `‖d‖ = 1`. -/
def IsUnitDir (d : E) : Prop := ‖d‖ = 1

/-- Definitional unfolding of `IsUnitDir`. -/
theorem isUnitDir_def (d : E) : IsUnitDir d = (‖d‖ = 1) := by rfl

@[simp, grind =]
theorem isUnitDir_iff {d : E} : IsUnitDir d ↔ ‖d‖ = 1 := by rfl

end GrowthModulus

section DirectionalProximity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Recession direction predicate `‖d‖ = 1 ∧ 0 < g d` with respect to `g : StrongDual ℝ E`. -/
def IsRecessionDir (g : StrongDual ℝ E) (d : E) : Prop := ‖d‖ = 1 ∧ 0 < g d

/-- Definitional unfolding of `IsRecessionDir`. -/
theorem isRecessionDir_def (g : StrongDual ℝ E) (d : E) :
    IsRecessionDir g d = (‖d‖ = 1 ∧ 0 < g d) := by rfl

@[simp, grind =]
theorem isRecessionDir_iff {g : StrongDual ℝ E} {d : E} :
    IsRecessionDir g d ↔ ‖d‖ = 1 ∧ 0 < g d := by rfl

/-- Every recession direction is a unit direction. -/
theorem IsRecessionDir.isUnitDir {g : StrongDual ℝ E} {d : E} (hd : IsRecessionDir g d) :
    IsUnitDir d := hd.1

/-- Directional proximity measure `δ_d(x) = g (x - xStar) / g d`. -/
noncomputable def dirProximity (g : StrongDual ℝ E) (xStar x d : E) : ℝ :=
  g (x - xStar) / g d

/-- Pointwise evaluation of `dirProximity`. -/
theorem dirProximity_def (g : StrongDual ℝ E) (xStar x d : E) :
    dirProximity g xStar x d = g (x - xStar) / g d := by rfl

@[simp, grind =]
theorem dirProximity_self (g : StrongDual ℝ E) (xStar d : E) :
    dirProximity g xStar xStar d = 0 := by simp [dirProximity_def]

/-- Nonnegativity of `dirProximity` when `0 < g d` and `0 ≤ g (x - xStar)`. -/
theorem dirProximity_nonneg {g : StrongDual ℝ E} {xStar x d : E}
    (hd : 0 < g d) (hnn : 0 ≤ g (x - xStar)) :
    0 ≤ dirProximity g xStar x d :=
  div_nonneg hnn hd.le

/-- Strict positivity of `dirProximity` at any non-optimal point `f0 xStar < f0 x` under
`IsQuasiGradOracle`. -/
theorem dirProximity_pos_of_lt {dom_f0 : Set E} {f0 : E → ℝ} {g : StrongDual ℝ E}
    {xStar x d : E} (hg : IsQuasiGradOracle dom_f0 f0 g x) (hd : IsRecessionDir g d)
    (hxStar : xStar ∈ dom_f0) (hlt : f0 xStar < f0 x) :
    0 < dirProximity g xStar x d :=
  div_pos (hg.apply_sub_pos_of_lt hxStar hlt) hd.2

/-- **Growth-modulus upper bound** in terms of directional proximity: for any recession direction
`d` and quasi-gradient oracle `g` at `x` with `0 ≤ g (x - xStar)`,
`((f0 x - f0 xStar : ℝ) : EReal) ≤ growthModulus dom_f0 f0 xStar (dirProximity g xStar x d)`. -/
theorem sub_le_growthModulus_dirProximity {dom_f0 : Set E} {f0 : E → ℝ} {g : StrongDual ℝ E}
    {xStar x d : E} (hg : IsQuasiGradOracle dom_f0 f0 g x) (hd : IsRecessionDir g d)
    (hnn : 0 ≤ g (x - xStar)) :
    ((f0 x - f0 xStar : ℝ) : EReal) ≤
      growthModulus dom_f0 f0 xStar (dirProximity g xStar x d) := by
  classical
  let δ := dirProximity g xStar x d
  have hδ_nn : 0 ≤ δ := dirProximity_nonneg hd.2 hnn
  let y : E := xStar + δ • d
  have hgy : g (y - x) = 0 := by
    rw [show y - x = δ • d - (x - xStar) by dsimp only [y]; abel, map_sub, map_smul, smul_eq_mul]
    dsimp only [δ]
    rw [dirProximity_def, div_mul_cancel₀ _ hd.2.ne', sub_self]
  have hy_norm : ‖y - xStar‖ ≤ δ := by
    rw [show y - xStar = δ • d by dsimp only [y]; abel, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hδ_nn, hd.1, mul_one]
  rw [growthModulus_apply]
  refine le_iSup₂_of_le y hy_norm ?_
  split_ifs with hy_dom
  · exact EReal.coe_le_coe_iff.mpr (by linarith [hg.2 y hy_dom hgy.symm.le])
  · exact le_top

/-- Growth-modulus upper bound at any non-optimal point `f0 xStar < f0 x` (`xStar ∈ dom_f0`)
without a separate sign hypothesis. -/
theorem sub_le_growthModulus_dirProximity_of_lt {dom_f0 : Set E} {f0 : E → ℝ} {g : StrongDual ℝ E}
    {xStar x d : E} (hg : IsQuasiGradOracle dom_f0 f0 g x) (hd : IsRecessionDir g d)
    (hxStar : xStar ∈ dom_f0) (hlt : f0 xStar < f0 x) :
    ((f0 x - f0 xStar : ℝ) : EReal) ≤
      growthModulus dom_f0 f0 xStar (dirProximity g xStar x d) :=
  sub_le_growthModulus_dirProximity hg hd (hg.apply_sub_pos_of_lt hxStar hlt).le

/-- Real-valued growth-modulus upper bound when the closed ball of radius
`dirProximity g xStar x d` around `xStar` lies inside `dom_f0` and `f0` is bounded above on it. -/
theorem sub_le_growthModulusReal_dirProximity {dom_f0 : Set E} {f0 : E → ℝ} {g : StrongDual ℝ E}
    {xStar x d : E} (hg : IsQuasiGradOracle dom_f0 f0 g x) (hd : IsRecessionDir g d)
    (hnn : 0 ≤ g (x - xStar))
    (hsub : Metric.closedBall xStar (dirProximity g xStar x d) ⊆ dom_f0)
    (hbdd : BddAbove ((fun z ↦ f0 z - f0 xStar) ''
      Metric.closedBall xStar (dirProximity g xStar x d))) :
    f0 x - f0 xStar ≤ growthModulusReal f0 xStar (dirProximity g xStar x d) := by
  have hereal := sub_le_growthModulus_dirProximity hg hd hnn
  rw [growthModulus_eq_coe_growthModulusReal (dirProximity_nonneg hd.2 hnn) hsub hbdd] at hereal
  exact EReal.coe_le_coe_iff.mp hereal

private lemma quasiconvexOn_max_zero_abs_sub (R : ℝ) :
    QuasiconvexOn ℝ Set.univ (fun y : ℝ ↦ max 0 (|y| - R)) := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine max_le (le_trans (le_max_left 0 (|x| - R)) (le_max_left _ _)) ?_
  have habs : |a * x + b * y| ≤ max |x| |y| := by
    calc
      |a * x + b * y| ≤ a * |x| + b * |y| := by
        simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x) (b * y)
      _ ≤ a * max |x| |y| + b * max |x| |y| := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = max |x| |y| := by rw [← add_mul, hab, one_mul]
  rcases max_choice |x| |y| with hxy | hxy <;> rw [hxy] at habs
  · exact (sub_le_sub_right habs R).trans ((le_max_right 0 _).trans (le_max_left _ _))
  · exact (sub_le_sub_right habs R).trans ((le_max_right 0 _).trans (le_max_right _ _))

/-- Concrete real-line counterexample showing that at a flat-bottom optimal point `x ∈ Q` where
`f0 x = f0 xStar`, `IsQuasiGradOracle` and `IsRecessionDir` alone allow `dirProximity < 0` and
`growthModulus < f0 x - f0 xStar`. -/
theorem exists_quasiGradOracle_dirProximity_neg_counterexample :
    ∃ (Q dom_f0 : Set ℝ) (f0 : ℝ → ℝ) (xStar x d : ℝ) (g : StrongDual ℝ ℝ),
      IsClosed Q ∧ Convex ℝ Q ∧ Q ⊆ dom_f0 ∧
      Continuous f0 ∧ QuasiconvexOn ℝ dom_f0 f0 ∧
      xStar ∈ Q ∧ xStar ∈ interior dom_f0 ∧ IsMinOn f0 Q xStar ∧
      x ∈ Q ∧ IsQuasiGradOracle dom_f0 f0 g x ∧ IsRecessionDir g d ∧
      dirProximity g xStar x d < 0 ∧
      growthModulus dom_f0 f0 xStar (dirProximity g xStar x d) <
        ((f0 x - f0 xStar : ℝ) : EReal) := by
  classical
  let Q : Set ℝ := Set.Icc (-2 : ℝ) 2
  let f0 : ℝ → ℝ := fun y ↦ max 0 (|y| - 1)
  let g : StrongDual ℝ ℝ := -ContinuousLinearMap.id ℝ ℝ
  refine ⟨Q, Set.univ, f0, 0, 1 / 2, -1, g, isClosed_Icc, convex_Icc _ _, subset_univ _,
    by dsimp only [f0]; fun_prop, quasiconvexOn_max_zero_abs_sub 1, by norm_num [Q], by simp,
    fun y _ ↦ by change max 0 (|(0 : ℝ)| - 1) ≤ f0 y; norm_num [f0], by norm_num [Q], ?_,
    ⟨by norm_num, by change 0 < -((-1 : ℝ)); norm_num⟩,
    by rw [dirProximity_def]; change -(1 / 2 - (0 : ℝ)) / -(-1 : ℝ) < 0; norm_num, ?_⟩
  · refine ⟨fun h0 ↦ by have := DFunLike.congr_fun h0 1; norm_num [g] at this, fun y _ _ ↦ ?_⟩
    have hx0 : f0 (1 / 2) = 0 := by dsimp only [f0]; norm_num
    rw [hx0]; exact le_max_left 0 _
  · have hprox : dirProximity g 0 (1 / 2) (-1) = -1 / 2 := by
      rw [dirProximity_def]; change -(1 / 2 - (0 : ℝ)) / -(-1 : ℝ) = -1 / 2; norm_num
    have hgm : growthModulus Set.univ f0 0 (-1 / 2) = ⊥ := by
      rw [growthModulus_apply, eq_bot_iff]
      exact iSup₂_le fun z hz ↦ False.elim (by linarith [norm_nonneg (z - 0)])
    have hdiff0 : f0 (1 / 2) - f0 0 = 0 := by dsimp only [f0]; norm_num
    rw [hprox, hgm, hdiff0]
    exact EReal.bot_lt_coe 0

end DirectionalProximity

/-! ### Basic subgradient method with indirect dual step control -/

section BasicSubgradMethod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Trajectory predicate for the basic subgradient method with indirectly controlled dual step
sizes solving `dualStepVal Q d (g k) (x k) (lam k) = (1 / 2) * (h k) ^ 2`. -/
def IsBasicSubgradTraj (Q : Set E) (d : E → ℝ) (g : ℕ → StrongDual ℝ E) (h lam : ℕ → ℝ)
    (x : ℕ → E) : Prop :=
  x 0 ∈ Q ∧
    ∀ k : ℕ, 0 < h k ∧ 0 ≤ lam k ∧
      (∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam k • g k) 1 (x k)) Q z) ∧
      x (k + 1) = dualStepPoint Q d (g k) (x k) (lam k) ∧
      dualStepVal Q d (g k) (x k) (lam k) = (1 / 2 : ℝ) * (h k) ^ 2

/-- Definitional unfolding of `IsBasicSubgradTraj`. -/
theorem isBasicSubgradTraj_def (Q : Set E) (d : E → ℝ) (g : ℕ → StrongDual ℝ E) (h lam : ℕ → ℝ)
    (x : ℕ → E) :
    IsBasicSubgradTraj Q d g h lam x =
      (x 0 ∈ Q ∧
        ∀ k : ℕ, 0 < h k ∧ 0 ≤ lam k ∧
          (∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam k • g k) 1 (x k)) Q z) ∧
          x (k + 1) = dualStepPoint Q d (g k) (x k) (lam k) ∧
          dualStepVal Q d (g k) (x k) (lam k) = (1 / 2 : ℝ) * (h k) ^ 2) := by rfl

@[simp, grind =]
theorem isBasicSubgradTraj_iff {Q : Set E} {d : E → ℝ} {g : ℕ → StrongDual ℝ E} {h lam : ℕ → ℝ}
    {x : ℕ → E} :
    IsBasicSubgradTraj Q d g h lam x ↔
      x 0 ∈ Q ∧
        ∀ k : ℕ, 0 < h k ∧ 0 ≤ lam k ∧
          (∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam k • g k) 1 (x k)) Q z) ∧
          x (k + 1) = dualStepPoint Q d (g k) (x k) (lam k) ∧
          dualStepVal Q d (g k) (x k) (lam k) = (1 / 2 : ℝ) * (h k) ^ 2 := by rfl

/-- Normalized primal displacement direction `d_k = ‖x k - x (k + 1)‖⁻¹ • (x k - x (k + 1))`. -/
noncomputable def iterStepDir (x : ℕ → E) (k : ℕ) : E :=
  ‖x k - x (k + 1)‖⁻¹ • (x k - x (k + 1))

/-- Pointwise evaluation of `iterStepDir`. -/
theorem iterStepDir_def (x : ℕ → E) (k : ℕ) :
    iterStepDir x k = ‖x k - x (k + 1)‖⁻¹ • (x k - x (k + 1)) := by rfl

/-- Every iterate `x k` of `IsBasicSubgradTraj` belongs to `Q`. -/
theorem IsBasicSubgradTraj.mem {Q : Set E} {d : E → ℝ} {g : ℕ → StrongDual ℝ E} {h lam : ℕ → ℝ}
    {x : ℕ → E} (htraj : IsBasicSubgradTraj Q d g h lam x) (k : ℕ) :
    x k ∈ Q := by
  induction k with
  | zero => exact htraj.1
  | succ n _ =>
      obtain ⟨-, -, hex, hsucc, -⟩ := htraj.2 n
      exact hsucc ▸ dualStepPoint_mem_of_exists hex

/-- Primal step size positivity `0 < h k`. -/
theorem IsBasicSubgradTraj.step_pos {Q : Set E} {d : E → ℝ} {g : ℕ → StrongDual ℝ E}
    {h lam : ℕ → ℝ} {x : ℕ → E} (htraj : IsBasicSubgradTraj Q d g h lam x) (k : ℕ) :
    0 < h k := (htraj.2 k).1

/-- Non-stationarity `x k ≠ x (k + 1)` at every step of `IsBasicSubgradTraj`. -/
theorem IsBasicSubgradTraj.step_ne {Q : Set E} {d : E → ℝ} {g : ℕ → StrongDual ℝ E}
    {h lam : ℕ → ℝ} {x : ℕ → E} (htraj : IsBasicSubgradTraj Q d g h lam x) (k : ℕ) :
    x k ≠ x (k + 1) := by
  obtain ⟨hh, -, -, hsucc, hval⟩ := htraj.2 k
  exact hsucc ▸ (dualStepPoint_ne_of_dualStepVal_eq_pos (by positivity) hval).symm

/-- Strict positivity `0 < lam k` of the dual step size when `d` is `1`-strongly convex and
differentiable on `Q`. -/
theorem IsBasicSubgradTraj.lam_pos {Q : Set E} {d : E → ℝ} {g : ℕ → StrongDual ℝ E}
    {h lam : ℕ → ℝ} {x : ℕ → E} (hd : StrongConvexOn Q 1 d)
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z) (htraj : IsBasicSubgradTraj Q d g h lam x) (k : ℕ) :
    0 < lam k := by
  obtain ⟨hh, hlam, -, -, hval⟩ := htraj.2 k
  exact pos_of_dualStepVal_eq_pos hd (htraj.mem k) (hdiff _ (htraj.mem k)) hlam (by positivity)
    hval

/-- Primal step-length bound `‖x k - x (k + 1)‖ ≤ h k` under `1`-strong convexity of `d`. -/
theorem IsBasicSubgradTraj.norm_step_le {Q : Set E} {d : E → ℝ} {g : ℕ → StrongDual ℝ E}
    {h lam : ℕ → ℝ} {x : ℕ → E} (hd : StrongConvexOn Q 1 d)
    (htraj : IsBasicSubgradTraj Q d g h lam x) (k : ℕ) :
    ‖x k - x (k + 1)‖ ≤ h k := by
  obtain ⟨hh, -, hex, hsucc, hval⟩ := htraj.2 k
  exact hsucc ▸ norm_sub_dualStepPoint_le_of_eq_half_sq hd (htraj.mem k) hex hh.le hval

/-- At every iteration `k`, `iterStepDir x k` is a recession direction for `g k`. -/
theorem IsBasicSubgradTraj.isRecessionDir_iterStepDir {Q : Set E} {d : E → ℝ}
    {g : ℕ → StrongDual ℝ E} {h lam : ℕ → ℝ} {x : ℕ → E} (hd : StrongConvexOn Q 1 d)
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z) (htraj : IsBasicSubgradTraj Q d g h lam x) (k : ℕ) :
    IsRecessionDir (g k) (iterStepDir x k) := by
  obtain ⟨hh, hlam, hex, hsucc, hval⟩ := htraj.2 k
  have hnorm_pos : 0 < ‖x k - x (k + 1)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (htraj.step_ne k))
  have hg_pos : 0 < (g k) (x k - x (k + 1)) := hsucc ▸ apply_sub_dualStepPoint_pos hd
    (htraj.mem k) (hdiff _ (htraj.mem k)) hex hlam (by positivity) hval
  rw [isRecessionDir_iff, iterStepDir_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne', map_smul, smul_eq_mul]
  exact ⟨rfl, mul_pos (inv_pos.mpr hnorm_pos) hg_pos⟩

private lemma step_le_lam_mul_apply_iterStepDir {Q : Set E} {d : E → ℝ}
    {g : ℕ → StrongDual ℝ E} {h lam : ℕ → ℝ} {x : ℕ → E} (hd : StrongConvexOn Q 1 d)
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z) (htraj : IsBasicSubgradTraj Q d g h lam x) (k : ℕ) :
    h k ≤ lam k * (g k) (iterStepDir x k) := by
  obtain ⟨hh, -, hex, hsucc, hval⟩ := htraj.2 k
  have hnorm_pos : 0 < ‖x k - x (k + 1)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (htraj.step_ne k))
  have hlow := sqrt_two_mul_mul_norm_le_mul_apply hd (htraj.mem k) (hdiff _ (htraj.mem k)) hex
    (by positivity) hval
  rw [← hsucc, show 2 * ((1 / 2 : ℝ) * (h k) ^ 2) = (h k) ^ 2 by ring, Real.sqrt_sq hh.le] at hlow
  have hmul := mul_le_mul_of_nonneg_right hlow (inv_pos.mpr hnorm_pos).le
  rw [mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', mul_one] at hmul
  exact hmul.trans_eq (by rw [iterStepDir_def, map_smul, smul_eq_mul]; ring)

/-- **One-step Bregman recurrence** for `IsBasicSubgradTraj` whenever `0 ≤ (g k) (x k - xStar)`. -/
theorem nesterovBregman_succ_le_sub_dirProximity {Q : Set E} {d : E → ℝ}
    {g : ℕ → StrongDual ℝ E} {h lam : ℕ → ℝ} {x : ℕ → E} {xStar : E}
    (hd : StrongConvexOn Q 1 d) (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (htraj : IsBasicSubgradTraj Q d g h lam x) (hxStar : xStar ∈ Q) {k : ℕ}
    (hnn : 0 ≤ (g k) (x k - xStar)) :
    nesterovBregman d (x (k + 1)) xStar ≤
      nesterovBregman d (x k) xStar -
        h k * dirProximity (g k) xStar (x k) (iterStepDir x k) + (1 / 2 : ℝ) * (h k) ^ 2 := by
  obtain ⟨-, -, hex, hsucc, hval⟩ := htraj.2 k
  have hconv : ConvexOn ℝ Q d := strongConvexOn_zero.mp (hd.mono zero_le_one)
  have hstep := nesterovBregman_dualStepPoint_le_of_exists hconv hex
    (hsucc ▸ hdiff _ (htraj.mem (k + 1))) hxStar
  rw [← hsucc, hval] at hstep
  have hdiv : h k / (g k) (iterStepDir x k) ≤ lam k :=
    (div_le_iff₀ (htraj.isRecessionDir_iterStepDir hd hdiff k).2).mpr
      (step_le_lam_mul_apply_iterStepDir hd hdiff htraj k)
  have hprod : h k * dirProximity (g k) xStar (x k) (iterStepDir x k) ≤
      lam k * (g k) (x k - xStar) := by
    rw [dirProximity_def, ← mul_div_assoc]
    simpa only [mul_div_right_comm] using mul_le_mul_of_nonneg_right hdiv hnn
  linarith

/-- **Cumulative directional proximity rate** over `0 ≤ k ≤ N` when
`∀ k ≤ N, 0 ≤ (g k) (x k - xStar)`. -/
theorem sum_mul_dirProximity_le {Q : Set E} {d : E → ℝ} {g : ℕ → StrongDual ℝ E}
    {h lam : ℕ → ℝ} {x : ℕ → E} {xStar : E} (hd : StrongConvexOn Q 1 d)
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z) (htraj : IsBasicSubgradTraj Q d g h lam x)
    (hxStar : xStar ∈ Q) {N : ℕ} (hnn : ∀ k ≤ N, 0 ≤ (g k) (x k - xStar)) :
    ∑ k ∈ Finset.range (N + 1), h k * dirProximity (g k) xStar (x k) (iterStepDir x k) ≤
      nesterovBregman d (x 0) xStar +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range (N + 1), (h k) ^ 2 := by
  have htel : nesterovBregman d (x (N + 1)) xStar +
      ∑ k ∈ Finset.range (N + 1), h k * dirProximity (g k) xStar (x k) (iterStepDir x k) ≤
      nesterovBregman d (x 0) xStar +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range (N + 1), (h k) ^ 2 := by
    induction N with
    | zero =>
        rw [Finset.sum_range_one, Finset.sum_range_one]
        linarith [nesterovBregman_succ_le_sub_dirProximity hd hdiff htraj hxStar (hnn 0 le_rfl)]
    | succ m ih =>
        have hih := ih fun k hk ↦ hnn k (Nat.le_succ_of_le hk)
        have hm := nesterovBregman_succ_le_sub_dirProximity hd hdiff htraj hxStar
          (hnn (m + 1) le_rfl)
        rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ (m + 1), mul_add]
        linarith
  have hconv : ConvexOn ℝ Q d := strongConvexOn_zero.mp (hd.mono zero_le_one)
  linarith [nesterovBregman_nonneg hconv (htraj.mem (N + 1)) hxStar (hdiff _ (htraj.mem (N + 1)))]

/-- **Unconditional best-iterate directional proximity bound**: without any sign assumption on
`(g k) (x k - xStar)`, at least one iterate `k ≤ N` achieves the ergodic directional proximity
bound. -/
theorem exists_le_N_dirProximity_le {Q : Set E} {d : E → ℝ} {g : ℕ → StrongDual ℝ E}
    {h lam : ℕ → ℝ} {x : ℕ → E} {xStar : E} (hd : StrongConvexOn Q 1 d)
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z) (htraj : IsBasicSubgradTraj Q d g h lam x)
    (hxStar : xStar ∈ Q) (N : ℕ) :
    ∃ k ≤ N, dirProximity (g k) xStar (x k) (iterStepDir x k) ≤
      (nesterovBregman d (x 0) xStar +
        (1 / 2 : ℝ) * ∑ i ∈ Finset.range (N + 1), (h i) ^ 2) /
        ∑ i ∈ Finset.range (N + 1), h i := by
  let num : ℝ := nesterovBregman d (x 0) xStar +
    (1 / 2 : ℝ) * ∑ i ∈ Finset.range (N + 1), (h i) ^ 2
  let den : ℝ := ∑ i ∈ Finset.range (N + 1), h i
  have hden_pos : 0 < den := Finset.sum_pos (fun i _ ↦ htraj.step_pos i)
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  have hconv : ConvexOn ℝ Q d := strongConvexOn_zero.mp (hd.mono zero_le_one)
  have hR_nn : 0 ≤ num / den := div_nonneg (add_nonneg
    (nesterovBregman_nonneg hconv (htraj.mem 0) hxStar (hdiff _ (htraj.mem 0)))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (h i)))) hden_pos.le
  by_contra! hgt
  have hnn : ∀ k ≤ N, 0 ≤ (g k) (x k - xStar) := fun k hk ↦ by
    have hδ_pos := hR_nn.trans_lt (hgt k hk)
    rw [dirProximity_def] at hδ_pos
    exact ((div_pos_iff_of_pos_right (htraj.isRecessionDir_iterStepDir hd hdiff k).2).mp hδ_pos).le
  have hsum_le := sum_mul_dirProximity_le hd hdiff htraj hxStar hnn
  have hstrict := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    fun k hk ↦ mul_lt_mul_of_pos_left (hgt k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      (htraj.step_pos k)
  rw [← Finset.sum_mul] at hstrict
  change den * (num / den) <
    ∑ k ∈ Finset.range (N + 1), h k * dirProximity (g k) xStar (x k) (iterStepDir x k) at hstrict
  rw [mul_div_cancel₀ num hden_pos.ne'] at hstrict
  dsimp only [num] at hstrict
  linarith

/-- Unconditional best-iterate growth-modulus rate for `IsBasicSubgradTraj` under
`IsQuasiGradOracle`. -/
theorem exists_le_N_sub_le_growthModulus {dom_f0 Q : Set E} {f0 d : E → ℝ}
    {g : ℕ → StrongDual ℝ E} {h lam : ℕ → ℝ} {x : ℕ → E} {xStar : E}
    (hQ : Q ⊆ dom_f0) (hd : StrongConvexOn Q 1 d)
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z) (htraj : IsBasicSubgradTraj Q d g h lam x)
    (hxStar : xStar ∈ Q) (N : ℕ)
    (horacle : ∀ k ≤ N, IsQuasiGradOracle dom_f0 f0 (g k) (x k)) :
    ∃ k ≤ N, ((f0 (x k) - f0 xStar : ℝ) : EReal) ≤
      growthModulus dom_f0 f0 xStar
        ((nesterovBregman d (x 0) xStar +
          (1 / 2 : ℝ) * ∑ i ∈ Finset.range (N + 1), (h i) ^ 2) /
          ∑ i ∈ Finset.range (N + 1), h i) := by
  let R : ℝ := (nesterovBregman d (x 0) xStar +
    (1 / 2 : ℝ) * ∑ i ∈ Finset.range (N + 1), (h i) ^ 2) / ∑ i ∈ Finset.range (N + 1), h i
  have hden_pos : 0 < ∑ i ∈ Finset.range (N + 1), h i :=
    Finset.sum_pos (fun i _ ↦ htraj.step_pos i) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  have hconv : ConvexOn ℝ Q d := strongConvexOn_zero.mp (hd.mono zero_le_one)
  have hR_nn : 0 ≤ R := div_nonneg (add_nonneg
    (nesterovBregman_nonneg hconv (htraj.mem 0) hxStar (hdiff _ (htraj.mem 0)))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (h i)))) hden_pos.le
  by_cases hex_opt : ∃ k ≤ N, f0 (x k) ≤ f0 xStar
  · obtain ⟨k, hk, hle⟩ := hex_opt
    exact ⟨k, hk,
      (EReal.coe_le_coe_iff.mpr (sub_nonpos.mpr hle)).trans (growthModulus_nonneg hR_nn)⟩
  · push Not at hex_opt
    obtain ⟨k, hk, hδ_le⟩ := exists_le_N_dirProximity_le hd hdiff htraj hxStar N
    exact ⟨k, hk, (sub_le_growthModulus_dirProximity_of_lt (horacle k hk)
      (htraj.isRecessionDir_iterStepDir hd hdiff k) (hQ hxStar) (hex_opt k hk)).trans
      (growthModulus_mono hδ_le)⟩

private lemma hasDerivAt_max_zero_sq (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ max 0 t ^ 2) (2 * max 0 z) z := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦
    Metric.eventually_nhds_iff.mpr ⟨c, hc, fun u hu ↦ ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs] at hu
  simp only [smul_eq_mul, Real.norm_eq_abs]
  have hbound : |max 0 (z + u) ^ 2 - max 0 z ^ 2 - u * (2 * max 0 z)| ≤ u ^ 2 := by
    rcases le_total (z + u) 0 with hzu0 | hzu0 <;> rcases le_total z 0 with hz0 | hz0
    · simp [max_eq_left hzu0, max_eq_left hz0, sq_nonneg]
    · rw [max_eq_left hzu0, max_eq_right hz0, abs_of_nonneg (by nlinarith)]
      nlinarith [sq_nonneg (z + u)]
    · rw [max_eq_right hzu0, max_eq_left hz0, abs_of_nonneg (by nlinarith)]; nlinarith
    · rw [max_eq_right hzu0, max_eq_right hz0,
        show (z + u) ^ 2 - z ^ 2 - u * (2 * z) = u ^ 2 by ring, abs_of_nonneg (sq_nonneg u)]
  exact hbound.trans ((by rw [← sq_abs u, sq] : u ^ 2 = |u| * |u|) ▸
    mul_le_mul_of_nonneg_right hu.le (abs_nonneg u))

private lemma convexOn_max_zero_sq : ConvexOn ℝ Set.univ (fun z : ℝ ↦ max 0 z ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h2 : max 0 (a * x + b * y) ≤ a * max 0 x + b * max 0 y := max_le (by positivity)
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 x) ha)
      (mul_le_mul_of_nonneg_left (le_max_right 0 y) hb))
  have hsq := pow_le_pow_left₀ (le_max_left 0 _) h2 2
  have hdiff : a * max 0 x ^ 2 + b * max 0 y ^ 2 - (a * max 0 x + b * max 0 y) ^ 2 =
      a * b * (max 0 x - max 0 y) ^ 2 := by rw [show b = 1 - a by linarith]; ring
  have hnn : 0 ≤ a * b * (max 0 x - max 0 y) ^ 2 := by positivity
  linarith

private lemma sum_range_two_mul_pair (M : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (2 * M), f k = ∑ j ∈ Finset.range M, (f (2 * j) + f (2 * j + 1)) := by
  induction M with
  | zero => simp
  | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

/-- Concrete real-line counterexample showing that if the sign condition
`0 ≤ (g k) (x k - xStar)` is dropped on a flat-bottom objective, the cumulative sum of
`h k * dirProximity` in `IsBasicSubgradTraj` can strictly exceed
`nesterovBregman d (x 0) xStar + (1 / 2) * ∑ (h k) ^ 2`. -/
theorem exists_basicSubgradTraj_sum_gt_counterexample :
    ∃ (Q dom_f0 : Set ℝ) (f0 d : ℝ → ℝ) (g : ℕ → StrongDual ℝ ℝ) (h lam x : ℕ → ℝ)
      (xStar : ℝ) (N : ℕ),
      IsClosed Q ∧ Convex ℝ Q ∧ Q ⊆ dom_f0 ∧
      Continuous f0 ∧ QuasiconvexOn ℝ dom_f0 f0 ∧
      xStar ∈ Q ∧ xStar ∈ interior dom_f0 ∧ IsMinOn f0 Q xStar ∧
      StrongConvexOn Q 1 d ∧ (∀ z ∈ Q, DifferentiableAt ℝ d z) ∧
      IsBasicSubgradTraj Q d g h lam x ∧
      (∀ k : ℕ, IsQuasiGradOracle dom_f0 f0 (g k) (x k)) ∧
      nesterovBregman d (x 0) xStar + (1 / 2 : ℝ) * ∑ k ∈ Finset.range (N + 1), (h k) ^ 2 <
        ∑ k ∈ Finset.range (N + 1), h k * dirProximity (g k) xStar (x k) (iterStepDir x k) := by
  let f0 : ℝ → ℝ := fun y ↦ max 0 (|y| - 100)
  let d : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 + 27 * max 0 z ^ 2
  let g : ℕ → StrongDual ℝ ℝ := fun k ↦
    if k % 2 = 0 then -ContinuousLinearMap.id ℝ ℝ else ContinuousLinearMap.id ℝ ℝ
  let h : ℕ → ℝ := fun k ↦ if k % 2 = 0 then 21 else 15
  let lam : ℕ → ℝ := fun _ ↦ 111
  let x : ℕ → ℝ := fun k ↦ if k % 2 = 0 then -1 else 2
  let xStar : ℝ := 50; let N : ℕ := 2 * 4000 - 1
  have hd_val : ∀ z : ℝ, d z = (1 / 2 : ℝ) * z ^ 2 + 27 * max 0 z ^ 2 := fun z ↦ by
    simp [d, Real.norm_eq_abs, sq_abs]
  have hd_fderiv : ∀ z : ℝ,
      HasFDerivAt d (ContinuousLinearMap.toSpanSingleton ℝ (z + 54 * max 0 z)) z := fun z ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖t‖ ^ 2) z z := by
      have heq : (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖t‖ ^ 2) = fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 := by
        ext t; simp [Real.norm_eq_abs, sq_abs]
      rw [heq]; simpa using ((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ))
    have h2 : HasDerivAt (fun t : ℝ ↦ 27 * max 0 t ^ 2) (54 * max 0 z) z := by
      convert (hasDerivAt_max_zero_sq z).const_mul (27 : ℝ) using 1; ring
    exact (h1.add h2).hasFDerivAt
  have hd_sc : StrongConvexOn Set.univ 1 d := by
    have hhalf := strongConvexOn_half_norm_sq (H := ℝ) (X := Set.univ) convex_univ
    have hpen : ConvexOn ℝ Set.univ (fun z : ℝ ↦ 27 * max 0 z ^ 2) :=
      convexOn_max_zero_sq.smul (by norm_num)
    refine ⟨convex_univ, fun u hu v hv a b ha hb hab ↦ ?_⟩
    have hsc1 := hhalf.2 hu hv ha hb hab; have hc2 := hpen.2 hu hv ha hb hab
    simp only [d, smul_eq_mul] at hsc1 hc2 ⊢; linarith
  have hd_conv : ConvexOn ℝ Set.univ d := strongConvexOn_zero.mp (hd_sc.mono zero_le_one)
  have hmax0 : max (0 : ℝ) (-1) = 0 := by norm_num
  have hmax2 : max (0 : ℝ) 2 = 2 := by norm_num
  have hmin_step : ∀ k : ℕ, IsMinOn (bregmanProxObj d (lam k • g k) 1 (x k)) Set.univ
      (x (k + 1)) := fun k ↦ by
    rw [isMinOn_bregmanProxObj_iff_variational hd_conv zero_le_one (mem_univ _)
      (hd_fderiv (x (k + 1))).hasFDerivWithinAt]
    intro y _; rw [(hd_fderiv (x k)).fderiv]
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · have hk1' : (k + 1) % 2 = 1 := by omega
      simp only [lam, g, x, hk0, hk1', ite_true, show (1 : ℕ) = 0 ↔ False by decide, ite_false,
        FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_neg, ContinuousLinearMap.id_apply,
        Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul, hmax0, hmax2]; linarith
    · have hk0' : (k + 1) % 2 = 0 := by omega
      simp only [lam, g, x, hk1, hk0', ite_true, show (1 : ℕ) = 0 ↔ False by decide, ite_false,
        FunLike.coe_smul, FunLike.coe_sub, ContinuousLinearMap.id_apply, Pi.smul_apply,
        Pi.sub_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hmax0, hmax2]
      linarith
  have hsucc_eq : ∀ k : ℕ, x (k + 1) = dualStepPoint Set.univ d (g k) (x k) (lam k) :=
    fun k ↦ (dualStepPoint_eq_of_isMinOn hd_sc (mem_univ _) (hmin_step k)).symm
  have htraj : IsBasicSubgradTraj Set.univ d g h lam x := by
    refine ⟨mem_univ _, fun k ↦ ⟨by rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
      simp [h, hk], by norm_num [lam], ⟨x (k + 1), mem_univ _, hmin_step k⟩, hsucc_eq k, ?_⟩⟩
    rw [dualStepVal_def, ← hsucc_eq k, nesterovBregman_eq_of_hasFDerivAt (hd_fderiv (x k))]
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · have hk1' : (k + 1) % 2 = 1 := by omega
      simp only [lam, g, x, h, hk0, hk1', ite_true, show (1 : ℕ) = 0 ↔ False by decide,
        ite_false, hd_val, FunLike.coe_neg, ContinuousLinearMap.id_apply, Pi.neg_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; norm_num
    · have hk0' : (k + 1) % 2 = 0 := by omega
      simp only [lam, g, x, h, hk1, hk0', ite_true, show (1 : ℕ) = 0 ↔ False by decide,
        ite_false, hd_val, ContinuousLinearMap.id_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul]; norm_num
  refine ⟨Set.univ, Set.univ, f0, d, g, h, lam, x, xStar, N, isClosed_univ, convex_univ,
    subset_univ _, by dsimp only [f0]; fun_prop, quasiconvexOn_max_zero_abs_sub 100, mem_univ _,
    by simp, fun y _ ↦ ?_, hd_sc, fun z _ ↦ (hd_fderiv z).differentiableAt, htraj, ?_, ?_⟩
  · rw [show f0 xStar = 0 by dsimp only [f0, xStar]; norm_num]; exact le_max_left 0 _
  · intro k; refine ⟨fun h0 ↦ ?_, fun y _ _ ↦ ?_⟩
    · have h1 := DFunLike.congr_fun h0 1
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [g, hk] at h1
    · have hxk0 : f0 (x k) = 0 := by
        rcases Nat.mod_two_eq_zero_or_one k with hk | hk
        · simp only [x, f0, hk, ite_true]; norm_num
        · simp only [x, f0, hk, show (1 : ℕ) = 0 ↔ False by decide, ite_false]; norm_num
      rw [hxk0]; exact le_max_left 0 _
  · have hN1 : N + 1 = 2 * 4000 := rfl
    rw [hN1, sum_range_two_mul_pair 4000 (fun k ↦ (h k) ^ 2),
      sum_range_two_mul_pair 4000 (fun k ↦ h k * dirProximity (g k) xStar (x k) (iterStepDir x k))]
    have hbreg0 : nesterovBregman d (x 0) xStar = 137601 / 2 := by
      rw [show x 0 = -1 by simp [x], nesterovBregman_eq_of_hasFDerivAt (hd_fderiv (-1)),
        hd_val, hd_val, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; norm_num [xStar]
    have hsq_pair : ∀ j : ℕ, (h (2 * j)) ^ 2 + (h (2 * j + 1)) ^ 2 = 666 := fun j ↦ by
      have he : (2 * j) % 2 = 0 := by omega
      have ho : (2 * j + 1) % 2 = 1 := by omega
      simp only [h, he, ho, ite_true, show (1 : ℕ) = 0 ↔ False by decide, ite_false]; norm_num
    have hprox_pair : ∀ j : ℕ,
        h (2 * j) * dirProximity (g (2 * j)) xStar (x (2 * j)) (iterStepDir x (2 * j)) +
          h (2 * j + 1) * dirProximity (g (2 * j + 1)) xStar (x (2 * j + 1))
            (iterStepDir x (2 * j + 1)) = 351 := fun j ↦ by
      have he : (2 * j) % 2 = 0 := by omega
      have ho : (2 * j + 1) % 2 = 1 := by omega
      have he2 : (2 * j + 1 + 1) % 2 = 0 := by omega
      have hd_e : iterStepDir x (2 * j) = -1 := by
        rw [iterStepDir_def]
        simp only [x, he, ho, ite_true, show (1 : ℕ) = 0 ↔ False by decide, ite_false]; norm_num
      have hd_o : iterStepDir x (2 * j + 1) = 1 := by
        rw [iterStepDir_def]
        simp only [x, ho, he2, ite_true, show (1 : ℕ) = 0 ↔ False by decide, ite_false]; norm_num
      rw [hd_e, hd_o, dirProximity_def, dirProximity_def]
      simp only [h, g, x, xStar, he, ho, ite_true, show (1 : ℕ) = 0 ↔ False by decide, ite_false,
        FunLike.coe_neg, ContinuousLinearMap.id_apply, Pi.neg_apply]; norm_num
    simp only [hbreg0, hsq_pair, hprox_pair, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num

/-- Unconstrained `B`-Euclidean trajectory constructor for `IsBasicSubgradTraj`: for any sequence
of nonzero functionals `g : ℕ → StrongDual ℝ E` and positive primal steps `h : ℕ → ℝ`, setting
`lam k = h k / B.dualNorm (g k)` satisfies `IsBasicSubgradTraj Set.univ B.quadProx`. -/
theorem isBasicSubgradTraj_univ_quadProx (B : SelfAdjointPosDefOp E) {g : ℕ → StrongDual ℝ E}
    {h : ℕ → ℝ} {x : ℕ → E} (hg : ∀ k, g k ≠ 0) (hh : ∀ k, 0 < h k)
    (hstep : ∀ k, x (k + 1) = x k - (h k / B.dualNorm (g k)) • B.equiv.symm (g k)) :
    IsBasicSubgradTraj Set.univ B.quadProx g h (fun k ↦ h k / B.dualNorm (g k)) x := by
  refine ⟨mem_univ _, fun k ↦ ?_⟩
  have hlam_nn : 0 ≤ h k / B.dualNorm (g k) :=
    div_nonneg (hh k).le (B.dualNorm_pos_iff.mpr (hg k)).le
  exact ⟨hh k, hlam_nn, ⟨_, mem_univ _, isMinOn_bregmanProxObj_quadProx_univ B (g k) (x k) _⟩,
    by rw [hstep k, dualStepPoint_univ_quadProx],
    (dualStepVal_univ_quadProx_eq_half_sq_iff B (x k) (hg k) (hh k).le hlam_nn).mpr rfl⟩

end BasicSubgradMethod

/-! ### Smooth higher-order Taylor growth bound and constant-step convergence rate -/

namespace SelfAdjointPosDefOp

section MultilinearNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : SelfAdjointPosDefOp E)

/-- `B`-induced operator norm of a continuous `i`-multilinear functional `M : E [×i]→L[ℝ] ℝ`:
`sSup ((fun v ↦ |M v|) '' {v | ∀ j, B.norm (v j) ≤ 1})`. -/
noncomputable def multilinearNorm {i : ℕ} (M : E [×i]→L[ℝ] ℝ) : ℝ :=
  sSup ((fun v : Fin i → E ↦ |M v|) '' {v | ∀ j, B.norm (v j) ≤ 1})

/-- Unapplied definitional unfolding of `SelfAdjointPosDefOp.multilinearNorm`. -/
theorem multilinearNorm_def {i : ℕ} :
    B.multilinearNorm (i := i) =
      fun M ↦ sSup ((fun v : Fin i → E ↦ |M v|) '' {v | ∀ j, B.norm (v j) ≤ 1}) := by rfl

/-- Pointwise evaluation of `SelfAdjointPosDefOp.multilinearNorm`. -/
theorem multilinearNorm_apply {i : ℕ} (M : E [×i]→L[ℝ] ℝ) :
    B.multilinearNorm M =
      sSup ((fun v : Fin i → E ↦ |M v|) '' {v | ∀ j, B.norm (v j) ≤ 1}) := by rfl

private lemma ambient_norm_le_mul_norm (x : E) :
    ‖x‖ ≤ (‖B.equiv.symm.toContinuousLinearMap‖ *
      Real.sqrt ‖B.equiv.toContinuousLinearMap‖) * B.norm x := by
  let K : ℝ := ‖B.equiv.toContinuousLinearMap‖
  have hK : 0 ≤ K := _root_.norm_nonneg _
  have hBnorm_le : ∀ y : E, B.norm y ≤ Real.sqrt K * ‖y‖ := fun y ↦ by
    have hquad : B.equiv y y ≤ K * ‖y‖ ^ 2 :=
      calc
        B.equiv y y ≤ ‖B.equiv y‖ * ‖y‖ :=
          (le_abs_self _).trans <| (Real.norm_eq_abs _).symm ▸ (B.equiv y).le_opNorm y
        _ ≤ (K * ‖y‖) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (B.equiv.toContinuousLinearMap.le_opNorm y)
            (_root_.norm_nonneg y)
        _ = K * ‖y‖ ^ 2 := by ring
    rw [B.norm_apply]
    exact (Real.sqrt_le_sqrt hquad).trans_eq
      (by rw [Real.sqrt_mul hK, Real.sqrt_sq (_root_.norm_nonneg y)])
  have hop : ‖B.equiv x‖ ≤ B.norm x * Real.sqrt K :=
    (B.equiv x).opNorm_le_bound (mul_nonneg (B.norm_nonneg x) (Real.sqrt_nonneg K)) fun y ↦ by
      rw [Real.norm_eq_abs]
      exact (B.abs_equiv_apply_le x y).trans
        ((mul_le_mul_of_nonneg_left (hBnorm_le y) (B.norm_nonneg x)).trans_eq (by ring))
  calc
    ‖x‖ = ‖B.equiv.symm (B.equiv x)‖ := by rw [B.equiv.symm_apply_apply]
    _ ≤ ‖B.equiv.symm.toContinuousLinearMap‖ * ‖B.equiv x‖ :=
      B.equiv.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖B.equiv.symm.toContinuousLinearMap‖ * (B.norm x * Real.sqrt K) :=
      mul_le_mul_of_nonneg_left hop (_root_.norm_nonneg _)
    _ = (‖B.equiv.symm.toContinuousLinearMap‖ * Real.sqrt K) * B.norm x := by ring

private lemma bddAbove_multilinearNorm_image {i : ℕ} (M : E [×i]→L[ℝ] ℝ) :
    BddAbove ((fun v : Fin i → E ↦ |M v|) '' {v | ∀ j, B.norm (v j) ≤ 1}) := by
  let C : ℝ := ‖B.equiv.symm.toContinuousLinearMap‖ * Real.sqrt ‖B.equiv.toContinuousLinearMap‖
  have hC : 0 ≤ C := by positivity
  refine ⟨‖M‖ * C ^ i, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hvC : ∀ j : Fin i, ‖v j‖ ≤ C := fun j ↦
    (B.ambient_norm_le_mul_norm (v j)).trans (mul_le_of_le_one_right hC (hv j))
  have hprod : ∏ j : Fin i, ‖v j‖ ≤ ∏ _ : Fin i, C :=
    Finset.prod_le_prod₀ (fun j _ ↦ _root_.norm_nonneg (v j)) (fun j _ ↦ hvC j)
  calc
    |M v| = ‖M v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖M‖ * ∏ j : Fin i, ‖v j‖ := M.le_opNorm v
    _ ≤ ‖M‖ * ∏ _ : Fin i, C := mul_le_mul_of_nonneg_left hprod (_root_.norm_nonneg M)
    _ = ‖M‖ * C ^ i := by simp

/-- Nonnegativity `0 ≤ B.multilinearNorm M`. -/
theorem multilinearNorm_nonneg {i : ℕ} (M : E [×i]→L[ℝ] ℝ) : 0 ≤ B.multilinearNorm M := by
  rw [multilinearNorm_apply]
  exact (abs_nonneg (M 0)).trans <|
    le_csSup (B.bddAbove_multilinearNorm_image M) ⟨0, fun _ ↦ by simp, rfl⟩

/-- Diagonal evaluation bound `|M (fun _ ↦ v)| ≤ B.multilinearNorm M * B.norm v ^ i`. -/
theorem abs_apply_const_le_multilinearNorm {i : ℕ} (M : E [×i]→L[ℝ] ℝ) (v : E) :
    |M (fun _ ↦ v)| ≤ B.multilinearNorm M * B.norm v ^ i := by
  cases i with
  | zero =>
      rw [pow_zero, mul_one, multilinearNorm_apply]
      exact le_csSup (B.bddAbove_multilinearNorm_image M) ⟨fun _ ↦ v, fun j ↦ Fin.elim0 j, rfl⟩
  | succ k =>
      by_cases hv : v = 0
      · subst hv
        have h0 : M (fun _ : Fin (k + 1) ↦ (0 : E)) = 0 := M.map_coord_zero 0 rfl
        simp [h0]
      · have hv_pos : 0 < B.norm v := B.norm_pos_iff.mpr hv
        let u : E := (B.norm v)⁻¹ • v
        have hu_norm : B.norm u ≤ 1 := by
          rw [B.norm_smul, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
        have hu_le : |M (fun _ ↦ u)| ≤ B.multilinearNorm M := by
          rw [multilinearNorm_apply]
          exact le_csSup (B.bddAbove_multilinearNorm_image M) ⟨fun _ ↦ u, fun _ ↦ hu_norm, rfl⟩
        have hv_eq : (fun _ : Fin (k + 1) ↦ v) = fun _ : Fin (k + 1) ↦ B.norm v • u := by
          ext _; exact (smul_inv_smul₀ hv_pos.ne' v).symm
        have hhom : M (fun _ ↦ v) = B.norm v ^ (k + 1) * M (fun _ ↦ u) := by
          rw [hv_eq, M.map_smul_univ]; simp [smul_eq_mul]
        rw [hhom, abs_mul, abs_of_pos (pow_pos hv_pos (k + 1)), mul_comm]
        exact mul_le_mul_of_nonneg_right hu_le (pow_nonneg hv_pos.le (k + 1))

end MultilinearNorm

end SelfAdjointPosDefOp

section SmoothTaylorRate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def taylorPolyZero (g : ℝ → ℝ) (p : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (p + 1), (iteratedDeriv i g 0 / (Nat.factorial i : ℝ)) * s ^ i

private lemma hasDerivAt_real_pow_succ (j : ℕ) (u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ (j + 1)) (((j : ℝ) + 1) * u ^ j) u := by
  simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (j + 1) u

private lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ)
    (u : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) u) :
    HasDerivAt (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const u (0 : ℝ)
  | insert a t hat ih =>
      have h1 := hf a (Finset.mem_insert_self a t)
      have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
        funext fun _ ↦ Finset.sum_insert hat
      rw [heq, Finset.sum_insert hat]
      exact h1.add h2

private lemma hasDerivAt_taylorPolyZero_succ (g : ℝ → ℝ) (q : ℕ) (u : ℝ) :
    HasDerivAt (taylorPolyZero g (q + 1)) (taylorPolyZero (deriv g) q u) u := by
  have heq : taylorPolyZero g (q + 1) = fun s ↦
      (∑ j ∈ Finset.range (q + 1),
        (iteratedDeriv (j + 1) g 0 / (Nat.factorial (j + 1) : ℝ)) * s ^ (j + 1)) +
        iteratedDeriv 0 g 0 := by
    ext s; rw [taylorPolyZero, Finset.sum_range_succ']; simp
  rw [heq, taylorPolyZero]
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ j ∈ Finset.range (q + 1),
        (iteratedDeriv (j + 1) g 0 / (Nat.factorial (j + 1) : ℝ)) * s ^ (j + 1))
      (∑ j ∈ Finset.range (q + 1),
        (iteratedDeriv j (deriv g) 0 / (Nat.factorial j : ℝ)) * u ^ j) u := by
    refine hasDerivAt_finset_sum _ _ _ u fun j _ ↦ ?_
    convert (hasDerivAt_real_pow_succ j u).const_mul
      (iteratedDeriv (j + 1) g 0 / (Nat.factorial (j + 1) : ℝ)) using 1
    rw [iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hjf : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp
  simpa using hsum.add_const (iteratedDeriv 0 g 0)

private lemma abs_sub_taylorPolyZero_le {p : ℕ} {g : ℝ → ℝ} {M : ℝ} (hg : ContDiff ℝ p g)
    (hlip : ∀ t ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv p g t - iteratedDeriv p g 0| ≤ M * t)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |g s - taylorPolyZero g p s| ≤ (M / (Nat.factorial (p + 1) : ℝ)) * s ^ (p + 1) := by
  induction p generalizing g s with
  | zero =>
      simp only [taylorPolyZero, Finset.sum_range_one, iteratedDeriv_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_zero, mul_one, zero_add, Nat.factorial_one, pow_one]
      simpa using hlip s hs
  | succ q ih =>
      have hg_diff : Differentiable ℝ g := hg.differentiable (by simp)
      have hderiv_cd : ContDiff ℝ q (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
      have hlip' : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          |iteratedDeriv q (deriv g) t - iteratedDeriv q (deriv g) 0| ≤ M * t :=
        fun t ht ↦ by simpa only [← iteratedDeriv_succ'] using hlip t ht
      let Bnd : ℝ → ℝ := fun u ↦ (M / (Nat.factorial (q + 2) : ℝ)) * u ^ (q + 2)
      let Rem : ℝ → ℝ := fun u ↦ g u - taylorPolyZero g (q + 1) u
      have hBnd_deriv : ∀ u : ℝ,
          HasDerivAt Bnd ((M / (Nat.factorial (q + 1) : ℝ)) * u ^ (q + 1)) u := fun u ↦ by
        convert (hasDerivAt_real_pow_succ (q + 1) u).const_mul
          (M / (Nat.factorial (q + 2) : ℝ)) using 1
        rw [Nat.factorial_succ (q + 1), Nat.cast_mul,
          show ((q + 1 + 1 : ℕ) : ℝ) = ((q + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
        have hq2 : (((q + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        have hqf : (Nat.factorial (q + 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp
      have hRem_deriv : ∀ u : ℝ,
          HasDerivAt Rem (deriv g u - taylorPolyZero (deriv g) q u) u :=
        fun u ↦ (hg_diff u).hasDerivAt.sub (hasDerivAt_taylorPolyZero_succ g q u)
      have hRem0 : Rem 0 = 0 := by
        dsimp only [Rem, taylorPolyZero]
        rw [Finset.sum_range_succ']; simp [zero_pow (Nat.succ_ne_zero _)]
      have hBnd0 : Bnd 0 = 0 := by simp [Bnd]
      have hphi_pos : AntitoneOn (fun u ↦ Rem u - Bnd u) (Set.Icc 0 1) := by
        have hd_all : ∀ u : ℝ, HasDerivAt (fun t ↦ Rem t - Bnd t)
            ((deriv g u - taylorPolyZero (deriv g) q u) -
              (M / (Nat.factorial (q + 1) : ℝ)) * u ^ (q + 1)) u :=
          fun u ↦ (hRem_deriv u).sub (hBnd_deriv u)
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
          (fun u _ ↦ (hd_all u).continuousAt.continuousWithinAt)
          (fun u _ ↦ (hd_all u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
        rw [(hd_all u).deriv]
        linarith [(le_abs_self _).trans (ih hderiv_cd hlip' (interior_subset hu))]
      have hphi_neg : AntitoneOn (fun u ↦ -Rem u - Bnd u) (Set.Icc 0 1) := by
        have hd_all : ∀ u : ℝ, HasDerivAt (fun t ↦ -Rem t - Bnd t)
            (-(deriv g u - taylorPolyZero (deriv g) q u) -
              (M / (Nat.factorial (q + 1) : ℝ)) * u ^ (q + 1)) u :=
          fun u ↦ (hRem_deriv u).neg.sub (hBnd_deriv u)
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
          (fun u _ ↦ (hd_all u).continuousAt.continuousWithinAt)
          (fun u _ ↦ (hd_all u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
        rw [(hd_all u).deriv]
        linarith [neg_le_of_abs_le (ih hderiv_cd hlip' (interior_subset hu))]
      have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
      have hupp := hphi_pos h0_mem hs hs.1
      have hlow := hphi_neg h0_mem hs hs.1
      simp only [hRem0, hBnd0, sub_zero, neg_zero] at hupp hlow
      exact abs_le.mpr ⟨by dsimp only [Rem, Bnd] at hlow ⊢; linarith,
        by dsimp only [Rem, Bnd] at hupp ⊢; linarith⟩

private lemma iteratedDeriv_ray {p : ℕ} {f0 : E → ℝ} (hf : ContDiff ℝ p f0) (xStar v : E) :
    ∀ i ≤ p, ∀ t : ℝ,
      iteratedDeriv i (fun s : ℝ ↦ f0 (xStar + s • v)) t =
        iteratedFDeriv ℝ i f0 (xStar + t • v) (fun _ ↦ v) := by
  intro i hi
  induction i with
  | zero => intro t; simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
      intro t
      have hdiff_it : Differentiable ℝ (iteratedFDeriv ℝ j f0) :=
        hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_of_succ_le hi)
      rw [iteratedDeriv_succ, funext (ih (Nat.le_of_succ_le hi))]
      let evalCLM : (E [×j]→L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ E) ℝ (fun _ ↦ v)
      have hray : HasDerivAt (fun s : ℝ ↦ xStar + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add xStar
      have hcomp : HasDerivAt
          (fun x : ℝ ↦ (iteratedFDeriv ℝ j f0 (xStar + x • v)) (fun _ ↦ v))
          (((fderiv ℝ (iteratedFDeriv ℝ j f0) (xStar + t • v)) v) (fun _ ↦ v)) t :=
        evalCLM.hasFDerivAt.comp_hasDerivAt t
          ((hdiff_it (xStar + t • v)).hasFDerivAt.comp_hasDerivAt t hray)
      rw [hcomp.deriv]
      have htail : Fin.tail (fun _ : Fin (j + 1) ↦ v) = fun _ : Fin j ↦ v := rfl
      rw [← htail, ← iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := f0) (x := xStar + t • v)
        (fun _ : Fin (j + 1) ↦ v)]

/-- **Higher-order Taylor growth bound** under `B`-Euclidean Lipschitz continuity of the `p`-th
Fréchet derivative: for `ContDiff ℝ p f0` and `B.norm (x - xStar) ≤ r`,
`f0 x - f0 xStar` is bounded by the degree-`p` `B.multilinearNorm` Taylor polynomial plus
`(L_p / (p + 1)!) * r ^ (p + 1)`. -/
theorem sub_le_taylor_of_contDiff_multilinearNorm_lip (B : SelfAdjointPosDefOp E) {p : ℕ}
    {f0 : E → ℝ} {L_p : ℝ} (hf : ContDiff ℝ p f0) (hLp : 0 ≤ L_p)
    (hlip : ∀ x y : E,
      B.multilinearNorm (iteratedFDeriv ℝ p f0 x - iteratedFDeriv ℝ p f0 y) ≤
        L_p * B.norm (x - y))
    (xStar : E) {x : E} {r : ℝ} (hx : B.norm (x - xStar) ≤ r) :
    f0 x - f0 xStar ≤
      ∑ i ∈ Finset.Icc 1 p,
        (r ^ i / (Nat.factorial i : ℝ)) * B.multilinearNorm (iteratedFDeriv ℝ i f0 xStar) +
        (L_p / (Nat.factorial (p + 1) : ℝ)) * r ^ (p + 1) := by
  let v : E := x - xStar
  let g : ℝ → ℝ := fun t ↦ f0 (xStar + t • v)
  have hray_cd : ContDiff ℝ p (fun t : ℝ ↦ xStar + t • v) :=
    (contDiff_const : ContDiff ℝ p fun _ : ℝ ↦ xStar).add (contDiff_id.smul contDiff_const)
  have hg_cd : ContDiff ℝ p g := hf.comp hray_cd
  let M : ℝ := L_p * r ^ (p + 1)
  have hglip : ∀ t ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv p g t - iteratedDeriv p g 0| ≤ M * t := by
    intro t ht
    rw [iteratedDeriv_ray hf xStar v p le_rfl t, iteratedDeriv_ray hf xStar v p le_rfl 0,
      zero_smul, add_zero]
    calc
      |(iteratedFDeriv ℝ p f0 (xStar + t • v) - iteratedFDeriv ℝ p f0 xStar) (fun _ ↦ v)|
          ≤ B.multilinearNorm
              (iteratedFDeriv ℝ p f0 (xStar + t • v) - iteratedFDeriv ℝ p f0 xStar) *
              B.norm v ^ p := B.abs_apply_const_le_multilinearNorm _ v
      _ ≤ (L_p * B.norm ((xStar + t • v) - xStar)) * B.norm v ^ p :=
        mul_le_mul_of_nonneg_right (hlip _ _) (pow_nonneg (B.norm_nonneg v) p)
      _ = (L_p * B.norm v ^ (p + 1)) * t := by
        rw [show (xStar + t • v) - xStar = t • v by abel, B.norm_smul, abs_of_nonneg ht.1]; ring
      _ ≤ M * t := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (B.norm_nonneg v) hx (p + 1)) hLp) ht.1
  have h1 := (le_abs_self _).trans
    (abs_sub_taylorPolyZero_le hg_cd hglip (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1))
  have hsplit : Finset.range (p + 1) = insert 0 (Finset.Icc 1 p) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have htay1 : taylorPolyZero g p 1 =
      f0 xStar + ∑ i ∈ Finset.Icc 1 p, iteratedDeriv i g 0 / (Nat.factorial i : ℝ) := by
    rw [taylorPolyZero, hsplit, Finset.sum_insert (by simp)]; simp [g]
  rw [show g 1 = f0 x by simp [g, v], htay1, one_pow, mul_one] at h1
  have hsum_le : ∑ i ∈ Finset.Icc 1 p, iteratedDeriv i g 0 / (Nat.factorial i : ℝ) ≤
      ∑ i ∈ Finset.Icc 1 p,
        (r ^ i / (Nat.factorial i : ℝ)) * B.multilinearNorm (iteratedFDeriv ℝ i f0 xStar) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have h0_eval := iteratedDeriv_ray hf xStar v i (Finset.mem_Icc.mp hi).2 0
    rw [zero_smul, add_zero] at h0_eval
    have hterm : iteratedDeriv i g 0 ≤ B.multilinearNorm (iteratedFDeriv ℝ i f0 xStar) * r ^ i :=
      h0_eval ▸ (le_abs_self _).trans ((B.abs_apply_const_le_multilinearNorm _ v).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (B.norm_nonneg v) hx i)
          (B.multilinearNorm_nonneg _)))
    exact (div_le_div_of_nonneg_right hterm (by positivity)).trans_eq (by ring)
  have hM_div : M / (Nat.factorial (p + 1) : ℝ) =
      (L_p / (Nat.factorial (p + 1) : ℝ)) * r ^ (p + 1) := by dsimp only [M]; ring
  linarith

/-- Extended-real growth-modulus bound on a real Hilbert space (`B = SelfAdjointPosDefOp.ofHilbert`)
for `ContDiff ℝ p f0` with `L_p`-Lipschitz `p`-th derivative. -/
theorem growthModulus_univ_le_taylor_ofHilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {p : ℕ} {f0 : H → ℝ} {L_p : ℝ}
    (hf : ContDiff ℝ p f0) (hLp : 0 ≤ L_p)
    (hlip : ∀ x y : H,
      (SelfAdjointPosDefOp.ofHilbert H).multilinearNorm
        (iteratedFDeriv ℝ p f0 x - iteratedFDeriv ℝ p f0 y) ≤
        L_p * (SelfAdjointPosDefOp.ofHilbert H).norm (x - y))
    (xStar : H) (r : ℝ) :
    growthModulus Set.univ f0 xStar r ≤
      ((∑ i ∈ Finset.Icc 1 p,
          (r ^ i / (Nat.factorial i : ℝ)) *
            (SelfAdjointPosDefOp.ofHilbert H).multilinearNorm (iteratedFDeriv ℝ i f0 xStar) +
          (L_p / (Nat.factorial (p + 1) : ℝ)) * r ^ (p + 1) : ℝ) : EReal) := by
  classical
  rw [growthModulus_apply]
  refine iSup₂_le fun x hx ↦ ?_
  rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot (mem_univ x)).elim, EReal.coe_le_coe_iff]
  exact sub_le_taylor_of_contDiff_multilinearNorm_lip (SelfAdjointPosDefOp.ofHilbert H) hf hLp
    hlip xStar (by rwa [SelfAdjointPosDefOp.ofHilbert_norm])

/-- **Constant-step quasi-convex convergence rate** for `B.quadProx` and `ContDiff ℝ p f0` with
`L_p`-Lipschitz `p`-th derivative: for `B.norm (x 0 - xStar) ≤ R_0` and
`h k = R_0 / √(N + 1)` on `0 ≤ k ≤ N`, at least one iterate `k ≤ N` achieves the degree-`p`
Taylor rate in `R_0 / √(N + 1)`. -/
theorem exists_le_N_sub_le_taylor_const_step (B : SelfAdjointPosDefOp E) {Q : Set E} {p N : ℕ}
    {f0 : E → ℝ} {L_p R_0 : ℝ} {g : ℕ → StrongDual ℝ E} {h lam : ℕ → ℝ} {x : ℕ → E} {xStar : E}
    (hQ : Convex ℝ Q) (hxStar : xStar ∈ Q) (hf : ContDiff ℝ p f0) (hLp : 0 ≤ L_p)
    (hlip : ∀ u v : E,
      B.multilinearNorm (iteratedFDeriv ℝ p f0 u - iteratedFDeriv ℝ p f0 v) ≤
        L_p * B.norm (u - v))
    (htraj : IsBasicSubgradTraj Q B.quadProx g h lam x)
    (horacle : ∀ k ≤ N, IsQuasiGradOracle Set.univ f0 (g k) (x k))
    (hR0 : B.norm (x 0 - xStar) ≤ R_0)
    (hh : ∀ k ≤ N, h k = R_0 / Real.sqrt ((N : ℝ) + 1)) :
    ∃ k ≤ N, f0 (x k) ≤ f0 xStar +
      ∑ i ∈ Finset.Icc 1 p,
        (1 / (Nat.factorial i : ℝ)) * B.multilinearNorm (iteratedFDeriv ℝ i f0 xStar) *
          (R_0 / Real.sqrt ((N : ℝ) + 1)) ^ i +
        (L_p / (Nat.factorial (p + 1) : ℝ)) * (R_0 / Real.sqrt ((N : ℝ) + 1)) ^ (p + 1) := by
  let step : ℝ := R_0 / Real.sqrt ((N : ℝ) + 1)
  have hstep_pos : 0 < step := by
    have h0 := htraj.step_pos 0
    rwa [hh 0 (Nat.zero_le N)] at h0
  by_cases hex_opt : ∃ k ≤ N, f0 (x k) ≤ f0 xStar
  · obtain ⟨k, hk, hle⟩ := hex_opt
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 p,
        (1 / (Nat.factorial i : ℝ)) * B.multilinearNorm (iteratedFDeriv ℝ i f0 xStar) *
          step ^ i := Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (mul_nonneg (by positivity) (B.multilinearNorm_nonneg _)) (pow_nonneg hstep_pos.le i)
    have hrem_nn : 0 ≤ (L_p / (Nat.factorial (p + 1) : ℝ)) * step ^ (p + 1) :=
      mul_nonneg (div_nonneg hLp (by positivity)) (pow_nonneg hstep_pos.le (p + 1))
    dsimp only [step] at hsum_nn hrem_nn
    exact ⟨k, hk, by linarith⟩
  · push Not at hex_opt
    let dB : ℕ → E := fun k ↦ (B.norm (x k - x (k + 1)))⁻¹ • (x k - x (k + 1))
    have hdB_pos : ∀ k : ℕ, 0 < (g k) (dB k) ∧ h k ≤ lam k * (g k) (dB k) := fun k ↦ by
      obtain ⟨hhk, hlamk, -, hsucck, hvalk⟩ := htraj.2 k
      have hBn_pos : 0 < B.norm (x k - x (k + 1)) :=
        B.norm_pos_iff.mpr (sub_ne_zero.mpr (htraj.step_ne k))
      have hlam_pos : 0 < lam k := by
        rcases eq_or_lt_of_le hlamk with h0 | hpos
        · rw [← h0, dualStepVal_zero_of_convexOn (g k) (B.convexOn_quadProx hQ) (htraj.mem k)
            (B.differentiable_quadProx _)] at hvalk
          linarith [show (0 : ℝ) < (1 / 2 : ℝ) * (h k) ^ 2 by positivity]
        · exact hpos
      rw [dualStepVal_def, ← hsucck, B.nesterovBregman_quadProx] at hvalk
      have hprod : h k * B.norm (x k - x (k + 1)) ≤ lam k * (g k) (x k - x (k + 1)) := by
        nlinarith [sq_nonneg (B.norm (x k - x (k + 1)) - h k)]
      have hg_sub_pos : 0 < (g k) (x k - x (k + 1)) :=
        pos_of_mul_pos_right ((mul_pos hhk hBn_pos).trans_le hprod) hlam_pos.le
      have hdB_apply : (g k) (dB k) = (B.norm (x k - x (k + 1)))⁻¹ * (g k) (x k - x (k + 1)) := by
        simp [dB]
      have hmul := mul_le_mul_of_nonneg_right hprod (inv_pos.mpr hBn_pos).le
      rw [mul_assoc, mul_inv_cancel₀ hBn_pos.ne', mul_one] at hmul
      exact ⟨by rw [hdB_apply]; positivity, hmul.trans_eq (by rw [hdB_apply]; ring)⟩
    have hrec_step : ∀ k ≤ N,
        nesterovBregman B.quadProx (x (k + 1)) xStar ≤
          nesterovBregman B.quadProx (x k) xStar -
            h k * dirProximity (g k) xStar (x k) (dB k) + (1 / 2 : ℝ) * (h k) ^ 2 := by
      intro k hk
      obtain ⟨-, -, hexk, hsucck, hvalk⟩ := htraj.2 k
      have h1 := nesterovBregman_dualStepPoint_le_of_exists (B.convexOn_quadProx hQ) hexk
        (B.differentiable_quadProx _) hxStar
      rw [← hsucck, hvalk] at h1
      have hnn_k := ((horacle k hk).apply_sub_pos_of_lt (mem_univ xStar) (hex_opt k hk)).le
      have hdiv := (div_le_iff₀ (hdB_pos k).1).mpr (hdB_pos k).2
      have hle_mul : h k * dirProximity (g k) xStar (x k) (dB k) ≤ lam k * (g k) (x k - xStar) := by
        rw [dirProximity_def, ← mul_div_assoc]
        simpa only [mul_div_right_comm] using mul_le_mul_of_nonneg_right hdiv hnn_k
      linarith
    have hstep_sum_sq : ((N + 1 : ℕ) : ℝ) * step ^ 2 = R_0 ^ 2 := by
      dsimp only [step]
      rw [div_pow, Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one]
      have hN_ne : ((N : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    have hsum_le : ∑ k ∈ Finset.range (N + 1), h k * dirProximity (g k) xStar (x k) (dB k) ≤
        R_0 ^ 2 := by
      have htel_m : ∀ m ≤ N, nesterovBregman B.quadProx (x (m + 1)) xStar +
          ∑ k ∈ Finset.range (m + 1), h k * dirProximity (g k) xStar (x k) (dB k) ≤
          nesterovBregman B.quadProx (x 0) xStar +
            (1 / 2 : ℝ) * ∑ k ∈ Finset.range (m + 1), (h k) ^ 2 := by
        intro m hmN
        induction m with
        | zero =>
            rw [Finset.sum_range_one, Finset.sum_range_one]
            linarith [hrec_step 0 (Nat.zero_le N)]
        | succ m ih =>
            rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ (m + 1), mul_add]
            linarith [ih (Nat.le_of_succ_le hmN), hrec_step (m + 1) hmN]
      have htel := htel_m N le_rfl
      have h0_le : nesterovBregman B.quadProx (x 0) xStar ≤ (1 / 2 : ℝ) * R_0 ^ 2 := by
        rw [B.nesterovBregman_quadProx]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (B.norm_nonneg _) hR0 2) (by positivity)
      have hN1_nn : 0 ≤ nesterovBregman B.quadProx (x (N + 1)) xStar := by
        rw [B.nesterovBregman_quadProx]; positivity
      have hsum_sq : ∑ k ∈ Finset.range (N + 1), (h k) ^ 2 = R_0 ^ 2 := by
        rw [Finset.sum_congr rfl fun k hk ↦ by
          rw [hh k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))],
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, hstep_sum_sq]
      linarith
    have hex_k : ∃ k ≤ N, dirProximity (g k) xStar (x k) (dB k) ≤ step := by
      by_contra! hgt
      have hstrict : ∑ _k ∈ Finset.range (N + 1), step * step <
          ∑ k ∈ Finset.range (N + 1), h k * dirProximity (g k) xStar (x k) (dB k) :=
        Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
          fun k hk ↦ by
            have hkN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [hh k hkN]
            exact mul_lt_mul_of_pos_left (hgt k hkN) hstep_pos
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, show step * step = step ^ 2 by ring,
        hstep_sum_sq] at hstrict
      linarith
    obtain ⟨k, hk, hδ_le⟩ := hex_k
    let δ := dirProximity (g k) xStar (x k) (dB k)
    have hgd_pos := (hdB_pos k).1
    have hδ_nn : 0 ≤ δ :=
      div_nonneg ((horacle k hk).apply_sub_pos_of_lt (mem_univ xStar) (hex_opt k hk)).le hgd_pos.le
    let y : E := xStar + δ • dB k
    have hgy : (g k) (y - x k) = 0 := by
      rw [show y - x k = δ • dB k - (x k - xStar) by dsimp only [y]; abel, map_sub, map_smul,
        smul_eq_mul]
      dsimp only [δ]; rw [dirProximity_def, div_mul_cancel₀ _ hgd_pos.ne', sub_self]
    have hfx_le_fy : f0 (x k) ≤ f0 y := (horacle k hk).2 y (mem_univ y) hgy.symm.le
    have hy_Bnorm : B.norm (y - xStar) ≤ step := by
      have hBn_pos : 0 < B.norm (x k - x (k + 1)) :=
        B.norm_pos_iff.mpr (sub_ne_zero.mpr (htraj.step_ne k))
      have hdB_norm : B.norm (dB k) = 1 := by
        dsimp only [dB]
        rw [B.norm_smul, abs_of_pos (inv_pos.mpr hBn_pos), inv_mul_cancel₀ hBn_pos.ne']
      rw [show y - xStar = δ • dB k by dsimp only [y]; abel, B.norm_smul, abs_of_nonneg hδ_nn,
        hdB_norm, mul_one]
      exact hδ_le
    have htay := sub_le_taylor_of_contDiff_multilinearNorm_lip B hf hLp hlip xStar hy_Bnorm
    have hsum_eq : ∑ i ∈ Finset.Icc 1 p,
        (step ^ i / (Nat.factorial i : ℝ)) * B.multilinearNorm (iteratedFDeriv ℝ i f0 xStar) =
        ∑ i ∈ Finset.Icc 1 p,
          (1 / (Nat.factorial i : ℝ)) * B.multilinearNorm (iteratedFDeriv ℝ i f0 xStar) *
            (R_0 / Real.sqrt ((N : ℝ) + 1)) ^ i :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [step]; ring
    rw [hsum_eq] at htay
    dsimp only [step] at htay
    exact ⟨k, hk, by linarith⟩

/-- Concrete non-degenerate 2D instantiation on `EuclideanSpace ℝ (Fin 2)` witnessing all
hypotheses and the constant-step convergence bound for `f0 x = (1 / 2) * ‖x‖ ^ 2` (`p = 1`,
`L_1 = 1`) starting from `x_0 = (3, 4)` (`R_0 = 5`, `xStar = 0`, `N = 15`). -/
theorem exists_euclideanSpace_two_quasiConvex_rate_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let B := SelfAdjointPosDefOp.ofHilbert E
    let f0 : E → ℝ := B.quadProx
    let xStar : E := 0
    let x0 : E := WithLp.toLp 2 ![3, 4]
    ∃ (g : ℕ → StrongDual ℝ E) (h lam : ℕ → ℝ) (x : ℕ → E),
      x 0 = x0 ∧ f0 xStar < f0 (x 0) ∧
      QuasiconvexOn ℝ Set.univ f0 ∧ ContDiff ℝ 1 f0 ∧
      IsMinOn f0 Set.univ xStar ∧ B.norm (x 0 - xStar) = 5 ∧
      IsBasicSubgradTraj Set.univ B.quadProx g h lam x ∧
      (∀ k ≤ 15, IsQuasiGradOracle Set.univ f0 (g k) (x k)) ∧
      (∃ k ≤ 15, f0 (x k) ≤ f0 xStar +
        ∑ i ∈ Finset.Icc 1 1,
          (1 / (Nat.factorial i : ℝ)) * B.multilinearNorm (iteratedFDeriv ℝ i f0 xStar) *
            (5 / Real.sqrt ((15 : ℝ) + 1)) ^ i +
          (1 / (Nat.factorial 2 : ℝ)) * (5 / Real.sqrt ((15 : ℝ) + 1)) ^ 2) := by
  classical
  let E := EuclideanSpace ℝ (Fin 2); let B := SelfAdjointPosDefOp.ofHilbert E
  let f0 : E → ℝ := B.quadProx; let xStar : E := 0
  let x0 : E := WithLp.toLp 2 ![3, 4]; let e1 : E := WithLp.toLp 2 ![1, 0]
  have he1_ne : innerSL ℝ e1 ≠ 0 := fun h0 ↦ by
    have h1 := DFunLike.congr_fun h0 e1
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, EuclideanSpace.norm_eq,
      Fin.sum_univ_two] at h1
    simp [e1] at h1
  let G : E → StrongDual ℝ E := fun z ↦ if z = 0 then innerSL ℝ e1 else B.equiv z
  have hG_ne : ∀ z : E, G z ≠ 0 := fun z ↦ by
    dsimp only [G]; split_ifs with hz
    · exact he1_ne
    · exact fun h0 ↦ hz (B.equiv.map_eq_zero_iff.mp h0)
  let step : ℝ := 5 / Real.sqrt ((15 : ℝ) + 1)
  have hstep_pos : 0 < step := by positivity
  let h : ℕ → ℝ := fun _ ↦ step
  let x : ℕ → E := Nat.rec x0 fun _ xk ↦ xk - (step / B.dualNorm (G xk)) • B.equiv.symm (G xk)
  let g : ℕ → StrongDual ℝ E := fun k ↦ G (x k)
  let lam : ℕ → ℝ := fun k ↦ h k / B.dualNorm (g k)
  have htraj : IsBasicSubgradTraj Set.univ B.quadProx g h lam x :=
    isBasicSubgradTraj_univ_quadProx B (fun k ↦ hG_ne (x k)) (fun _ ↦ hstep_pos) (fun _ ↦ rfl)
  have hf_cd : ContDiff ℝ 1 f0 := contDiff_one_iff_fderiv.mpr ⟨B.differentiable_quadProx, by
    rw [show fderiv ℝ f0 = B.equiv.toContinuousLinearMap from funext B.fderiv_quadProx]
    exact B.equiv.continuous⟩
  have hlip : ∀ u v : E,
      B.multilinearNorm (iteratedFDeriv ℝ 1 f0 u - iteratedFDeriv ℝ 1 f0 v) ≤
        1 * B.norm (u - v) := fun u v ↦ by
    rw [one_mul, SelfAdjointPosDefOp.multilinearNorm_apply]
    have h0_mem : (0 : ℝ) ∈
        (fun w : Fin 1 → E ↦ |(iteratedFDeriv ℝ 1 f0 u - iteratedFDeriv ℝ 1 f0 v) w|) ''
          {w | ∀ j, B.norm (w j) ≤ 1} := ⟨0, fun _ ↦ by simp, by simp⟩
    refine csSup_le ⟨0, h0_mem⟩ ?_
    rintro _ ⟨w, hw, rfl⟩; dsimp only
    have hdiff_w : (iteratedFDeriv ℝ 1 f0 u - iteratedFDeriv ℝ 1 f0 v) w =
        B.equiv (u - v) (w 0) := by
      change iteratedFDeriv ℝ 1 f0 u w - iteratedFDeriv ℝ 1 f0 v w = _
      rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply, B.fderiv_quadProx,
        B.fderiv_quadProx, map_sub, sub_apply]
    rw [hdiff_w]
    exact (B.abs_equiv_apply_le (u - v) (w 0)).trans
      (mul_le_of_le_one_right (B.norm_nonneg _) (hw 0))
  have horacle : ∀ k : ℕ, IsQuasiGradOracle Set.univ f0 (g k) (x k) := fun k ↦ by
    by_cases hxk : x k = 0
    · rw [show g k = innerSL ℝ e1 by simp [g, G, hxk], hxk, isQuasiGradOracle_iff]
      exact ⟨he1_ne, fun y _ _ ↦ by
        change B.quadProx 0 ≤ B.quadProx y; rw [B.quadProx_zero]; exact B.quadProx_nonneg y⟩
    · rw [show g k = B.equiv (x k) by simp [g, G, hxk]]
      exact isQuasiGradOracle_of_convexOn_hasFDerivAt (B.convexOn_quadProx convex_univ)
        (mem_univ _) (B.hasFDerivAt_quadProx (x k)) (fun h0 ↦ hxk (B.equiv.map_eq_zero_iff.mp h0))
  have hx0_norm_val : B.norm x0 = 5 := by
    change (SelfAdjointPosDefOp.ofHilbert E).norm x0 = 5
    rw [SelfAdjointPosDefOp.ofHilbert_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [x0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs]
    rw [show (|(3 : ℝ)| ^ 2 + |(4 : ℝ)| ^ 2) = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by positivity)
  have hx0_norm : B.norm (x 0 - xStar) = 5 := by change B.norm (x0 - 0) = 5; rwa [sub_zero]
  refine ⟨g, h, lam, x, rfl, ?_, (B.convexOn_quadProx convex_univ).quasiconvexOn, hf_cd,
    fun y _ ↦ by
      change B.quadProx 0 ≤ B.quadProx y; rw [B.quadProx_zero]; exact B.quadProx_nonneg y,
    hx0_norm, htraj, fun k _ ↦ horacle k,
    exists_le_N_sub_le_taylor_const_step B convex_univ (mem_univ xStar) hf_cd zero_le_one
      hlip htraj (fun k _ ↦ horacle k) hx0_norm.le (fun _ _ ↦ rfl)⟩
  change B.quadProx 0 < B.quadProx x0
  rw [B.quadProx_zero, B.quadProx_eq_half_norm_sq, hx0_norm_val]; norm_num

end SmoothTaylorRate

end Papers.arxiv_2311_13838
