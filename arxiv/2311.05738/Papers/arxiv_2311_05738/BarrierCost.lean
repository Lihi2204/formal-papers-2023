module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra Smirnova, Xiaojing Ye, "On
   Optimal Control at the Onset of a New Viral Outbreak", arXiv:2311.05738,
   https://arxiv.org/abs/2311.05738. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Barrier Cost Functions, Inverse Marginal Cost, and Calibration

This module formalizes under standard Lean axioms the running-cost assumptions, convex barrier
calculus, inverse marginal cost operator, concrete logarithmic and quadratic cost families,
weighted $L^2$ scale calibration, and midrange dominance inequalities studied by Smirnova and Ye
(arXiv:2311.05738).

## Main declarations

* `Papers.arxiv_2311_05738.IsNonnegMarginalBarrierCost`: barrier cost predicate on an open
  convex domain $D \supseteq [0, 1)$ requiring $C^2$ regularity, $c'' > 0$ on $D$, $c(0) = 0$,
  $c'(0) \ge 0$, and $\lim_{u \to 1^-} c(u) = +\infty$.
* `Papers.arxiv_2311_05738.IsBarrierCost`: two-sided minimum barrier cost predicate sharpening
  `IsNonnegMarginalBarrierCost` with $c'(0) = 0$, $c'(u) > 0$ for $u > 0$, and $c'(u) < 0$ for
  $u < 0$ on $D$.
* `Papers.arxiv_2311_05738.IsLiteralPaperCost`,
  `Papers.arxiv_2311_05738.not_isLiteralPaperCost`: literal transcription of the combined sign
  condition $c'(u) > 0$ for $u \ge 0$ and $c'(u) < 0$ for $u < 0$ on an open domain containing
  $[0, 1)$, together with the proof that no $C^2$ function satisfies it.
* `Papers.arxiv_2311_05738.invMarginalCost` and penalized convex minimization / KKT theorems
  (`isLeast_penalizedCost_Ico`, `penalizedCost_uniqueMin`, `kkt_invMarginalCost`,
  `kkt_iff_eq_invMarginalCost`, `hasDerivAt_invMarginalCost_of_gt`,
  `hasDerivWithinAt_invMarginalCost_Ici`): global continuous left-truncated inverse of $c'$ onto
  $[0, 1)$, one-sided and two-sided inverse-function derivatives, and unique constrained minimizer
  of $\lambda c(u) - \psi u$ over $u \in [0, 1)$.
* `Papers.arxiv_2311_05738.costC1`, `costC2`, `costC3`, `costC4` and
  `scaledCostC1`, `scaledCostC2`, `scaledCostC3`, `scaledCostC4`: the logarithmic barrier costs
  $c_1(u) = -\ln(1 - u^2)$, $c_2(u) = -u \ln(1 - u)$, $c_3(u) = -(u + \ln(1 - u))$, the quadratic
  comparison cost $c_4(u) = u^2$, and their calibrated versions.
* `Papers.arxiv_2311_05738.costWeight`, `weightedCostDistSq`, `optimalCostScale`: semicircle
  weight $w(z) = \sqrt{1 - z^2}$, weighted squared $L^2(0, 1)$ distance to $c_3$, interval
  integrability across the logarithmic singularity at $z = 1$, and strict positivity and uniqueness
  of the global calibration minimizer $\alpha_{\mathrm{opt}}$.
* `Papers.arxiv_2311_05738.scaledCostC1_lt_scaledCostC4`,
  `Papers.arxiv_2311_05738.scaledCostC2_lt_scaledCostC4`,
  `Papers.arxiv_2311_05738.scaledCostC3_lt_scaledCostC4`: strict dominance of the calibrated
  quadratic cost $c_4$ over $c_1, c_2, c_3$ on $(0, 4/5]$ and in particular on $[1/5, 4/5]$.

## Source correspondence

* Section 2 (`control_revised.tex`, lines 141–152) and Section 3 (`control_revised.tex`,
  lines 158–160, 178): barrier cost assumptions, concrete families $c_1, c_2, c_3, c_4$,
  penalized KKT stationarity $\lambda c'(u) - q = \psi$, and implicit-function differentiation.
* Section 5 (`control_revised.tex`, lines 280–290, 382): calibrated cost functions, weighted
  $L^2$ minimization with $w(z) = \sqrt{1 - z^2}$, and strict inequality $c_i(u) < c_4(u)$ for
  $i \in \{1, 2, 3\}$ over $u \in [0.2, 0.8]$.

## Formalization Notes

* In `control_revised.tex` (Section 2, line 144, and Section 3, Theorem 3.1, line 159), the cost
  assumptions on an open domain containing $[0, 1)$ list $c \in C^2$, $c'(u) > 0$ for $u \ge 0$,
  and $c'(u) < 0$ for $u < 0$ simultaneously. Because $0$ lies in the open domain and $c'$ is
  continuous at $0$, taking the left-hand limit along $u \to 0^-$ forces $c'(0) \le 0$, which
  contradicts $c'(0) > 0$ (`not_isLiteralPaperCost`). Moreover, the paper's own barrier examples
  satisfy $c_1'(0) = c_2'(0) = c_3'(0) = 0$, and line 178 of the proof of Theorem 3.1 explicitly
  uses that $c'(u(t)) = 0$ implies $u(t) = 0$. `IsBarrierCost` records the intended condition
  $c'(0) = 0$ with $c'(u) > 0$ for $u > 0$ and $c'(u) < 0$ for $u < 0$, while
  `IsNonnegMarginalBarrierCost` relaxes $c'(0) = 0$ to $c'(0) \ge 0$.
-/

public section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace Papers.arxiv_2311_05738

/-! ### Section 1: Barrier Cost Predicates and Sign Consistency at Zero -/

/-- Barrier cost assumptions on an open convex domain $D \supseteq [0, 1)$ with nonnegative
marginal cost at $u = 0$: $c$ is $C^2$ on $D$, strictly convex in the strong sense $c'' > 0$ on
$D$, normalized by $c(0) = 0$ with $c'(0) \ge 0$, and blows up to $+\infty$ as $u \to 1^-$. -/
def IsNonnegMarginalBarrierCost (c : ℝ → ℝ) (D : Set ℝ) : Prop :=
  IsOpen D ∧ Convex ℝ D ∧ Ico (0 : ℝ) 1 ⊆ D ∧ ContDiffOn ℝ 2 c D ∧
    (∀ u ∈ D, 0 < deriv (deriv c) u) ∧ c 0 = 0 ∧ 0 ≤ deriv c 0 ∧
    Tendsto c (𝓝[<] 1) atTop

theorem isNonnegMarginalBarrierCost_def (c : ℝ → ℝ) (D : Set ℝ) :
    IsNonnegMarginalBarrierCost c D ↔
      IsOpen D ∧ Convex ℝ D ∧ Ico (0 : ℝ) 1 ⊆ D ∧ ContDiffOn ℝ 2 c D ∧
        (∀ u ∈ D, 0 < deriv (deriv c) u) ∧ c 0 = 0 ∧ 0 ≤ deriv c 0 ∧
        Tendsto c (𝓝[<] 1) atTop := by
  rfl

@[simp, grind =]
theorem isNonnegMarginalBarrierCost_iff {c : ℝ → ℝ} {D : Set ℝ} :
    IsNonnegMarginalBarrierCost c D ↔
      IsOpen D ∧ Convex ℝ D ∧ Ico (0 : ℝ) 1 ⊆ D ∧ ContDiffOn ℝ 2 c D ∧
        (∀ u ∈ D, 0 < deriv (deriv c) u) ∧ c 0 = 0 ∧ 0 ≤ deriv c 0 ∧
        Tendsto c (𝓝[<] 1) atTop := by
  rfl

/-- Two-sided barrier cost assumptions on an open convex domain $D \supseteq [0, 1)$ with
vanishing marginal cost at $u = 0$, $c'(u) > 0$ for $u > 0$, $c'(u) < 0$ for $u < 0$, and infinite
barrier penalty as $u \to 1^-$. -/
def IsBarrierCost (c : ℝ → ℝ) (D : Set ℝ) : Prop :=
  IsOpen D ∧ Convex ℝ D ∧ Ico (0 : ℝ) 1 ⊆ D ∧ ContDiffOn ℝ 2 c D ∧
    (∀ u ∈ D, 0 < deriv (deriv c) u) ∧ c 0 = 0 ∧ deriv c 0 = 0 ∧
    (∀ u ∈ D, 0 < u → 0 < deriv c u) ∧ (∀ u ∈ D, u < 0 → deriv c u < 0) ∧
    Tendsto c (𝓝[<] 1) atTop

theorem isBarrierCost_def (c : ℝ → ℝ) (D : Set ℝ) :
    IsBarrierCost c D ↔
      IsOpen D ∧ Convex ℝ D ∧ Ico (0 : ℝ) 1 ⊆ D ∧ ContDiffOn ℝ 2 c D ∧
        (∀ u ∈ D, 0 < deriv (deriv c) u) ∧ c 0 = 0 ∧ deriv c 0 = 0 ∧
        (∀ u ∈ D, 0 < u → 0 < deriv c u) ∧ (∀ u ∈ D, u < 0 → deriv c u < 0) ∧
        Tendsto c (𝓝[<] 1) atTop := by
  rfl

@[simp, grind =]
theorem isBarrierCost_iff {c : ℝ → ℝ} {D : Set ℝ} :
    IsBarrierCost c D ↔
      IsOpen D ∧ Convex ℝ D ∧ Ico (0 : ℝ) 1 ⊆ D ∧ ContDiffOn ℝ 2 c D ∧
        (∀ u ∈ D, 0 < deriv (deriv c) u) ∧ c 0 = 0 ∧ deriv c 0 = 0 ∧
        (∀ u ∈ D, 0 < u → 0 < deriv c u) ∧ (∀ u ∈ D, u < 0 → deriv c u < 0) ∧
        Tendsto c (𝓝[<] 1) atTop := by
  rfl

/-- Literal transcription of the cost assumptions demanding $c'(u) > 0$ for all $u \ge 0$ and
$c'(u) < 0$ for all $u < 0$ simultaneously on an open convex domain $D \supseteq [0, 1)$. -/
def IsLiteralPaperCost (c : ℝ → ℝ) (D : Set ℝ) : Prop :=
  IsOpen D ∧ Convex ℝ D ∧ Ico (0 : ℝ) 1 ⊆ D ∧ ContDiffOn ℝ 2 c D ∧
    (∀ u ∈ D, 0 < deriv (deriv c) u) ∧ c 0 = 0 ∧
    (∀ u ∈ D, 0 ≤ u → 0 < deriv c u) ∧ (∀ u ∈ D, u < 0 → deriv c u < 0) ∧
    Tendsto c (𝓝[<] 1) atTop

theorem isLiteralPaperCost_def (c : ℝ → ℝ) (D : Set ℝ) :
    IsLiteralPaperCost c D ↔
      IsOpen D ∧ Convex ℝ D ∧ Ico (0 : ℝ) 1 ⊆ D ∧ ContDiffOn ℝ 2 c D ∧
        (∀ u ∈ D, 0 < deriv (deriv c) u) ∧ c 0 = 0 ∧
        (∀ u ∈ D, 0 ≤ u → 0 < deriv c u) ∧ (∀ u ∈ D, u < 0 → deriv c u < 0) ∧
        Tendsto c (𝓝[<] 1) atTop := by
  rfl

@[simp, grind =]
theorem isLiteralPaperCost_iff {c : ℝ → ℝ} {D : Set ℝ} :
    IsLiteralPaperCost c D ↔
      IsOpen D ∧ Convex ℝ D ∧ Ico (0 : ℝ) 1 ⊆ D ∧ ContDiffOn ℝ 2 c D ∧
        (∀ u ∈ D, 0 < deriv (deriv c) u) ∧ c 0 = 0 ∧
        (∀ u ∈ D, 0 ≤ u → 0 < deriv c u) ∧ (∀ u ∈ D, u < 0 → deriv c u < 0) ∧
        Tendsto c (𝓝[<] 1) atTop := by
  rfl

/-- If $D$ contains a negative point, no function satisfies `IsLiteralPaperCost c D`, since
continuity of $c'$ at $0$ forces $c'(0) \le 0$ from $c'(u) < 0$ on $(u_0, 0) \subseteq D$,
contradicting $c'(0) > 0$. -/
theorem not_isLiteralPaperCost_of_exists_neg {c : ℝ → ℝ} {D : Set ℝ}
    (hneg : ∃ u₀ ∈ D, u₀ < 0) : ¬ IsLiteralPaperCost c D := by
  rintro ⟨hOpen, hConv, hSub, hDiff, -, -, hPos, hNeg, -⟩
  rcases hneg with ⟨u₀, hu₀D, hu₀⟩
  have h0D : (0 : ℝ) ∈ D := hSub (left_mem_Ico.mpr zero_lt_one)
  have hContAt0 : ContinuousAt (deriv c) 0 :=
    (hDiff.deriv_of_isOpen hOpen (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn.continuousAt
      (hOpen.mem_nhds h0D)
  have hIoo : Ioo u₀ 0 ⊆ D :=
    Ioo_subset_Icc_self.trans (hConv.ordConnected.out hu₀D h0D)
  have hEv : ∀ᶠ u in 𝓝[<] (0 : ℝ), deriv c u ≤ 0 :=
    mem_of_superset (Ioo_mem_nhdsLT hu₀) fun u hu => (hNeg u (hIoo hu) hu.2).le
  have hle0 : deriv c 0 ≤ 0 :=
    le_of_tendsto (hContAt0.tendsto.mono_left nhdsWithin_le_nhds) hEv
  linarith [hPos 0 h0D le_rfl]

/-- Unconditional impossibility of `IsLiteralPaperCost`: every open set $D$ containing $[0, 1)$
automatically contains negative numbers near $0$, so no function satisfies `IsLiteralPaperCost c D`
for any $c$ and $D$. -/
theorem not_isLiteralPaperCost (c : ℝ → ℝ) (D : Set ℝ) : ¬ IsLiteralPaperCost c D := by
  intro h
  have h0D : (0 : ℝ) ∈ D := h.2.2.1 (left_mem_Ico.mpr zero_lt_one)
  rcases Metric.isOpen_iff.mp h.1 0 h0D with ⟨ε, hε, hBall⟩
  refine not_isLiteralPaperCost_of_exists_neg ⟨-ε / 2, hBall ?_, by linarith⟩ h
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (by linarith)]
  linarith

/-! ### Section 2: Convexity, Monotonicity, and Inverse Marginal Cost -/

namespace IsNonnegMarginalBarrierCost

variable {c : ℝ → ℝ} {D : Set ℝ}

theorem isOpen (hc : IsNonnegMarginalBarrierCost c D) : IsOpen D := hc.1
theorem convex (hc : IsNonnegMarginalBarrierCost c D) : Convex ℝ D := hc.2.1
theorem Ico_subset (hc : IsNonnegMarginalBarrierCost c D) : Ico (0 : ℝ) 1 ⊆ D := hc.2.2.1
theorem contDiffOn (hc : IsNonnegMarginalBarrierCost c D) : ContDiffOn ℝ 2 c D := hc.2.2.2.1
theorem deriv2_pos (hc : IsNonnegMarginalBarrierCost c D) {u : ℝ} (hu : u ∈ D) :
    0 < deriv (deriv c) u := hc.2.2.2.2.1 u hu
theorem map_zero (hc : IsNonnegMarginalBarrierCost c D) : c 0 = 0 := hc.2.2.2.2.2.1
theorem deriv_zero_nonneg (hc : IsNonnegMarginalBarrierCost c D) : 0 ≤ deriv c 0 :=
  hc.2.2.2.2.2.2.1
theorem tendsto_one (hc : IsNonnegMarginalBarrierCost c D) : Tendsto c (𝓝[<] 1) atTop :=
  hc.2.2.2.2.2.2.2

theorem zero_mem (hc : IsNonnegMarginalBarrierCost c D) : (0 : ℝ) ∈ D :=
  hc.Ico_subset (left_mem_Ico.mpr zero_lt_one)

theorem differentiableAt_of_mem (hc : IsNonnegMarginalBarrierCost c D) {u : ℝ} (hu : u ∈ D) :
    DifferentiableAt ℝ c u :=
  (hc.contDiffOn.contDiffAt (hc.isOpen.mem_nhds hu)).differentiableAt (by decide)

theorem contDiffOn_deriv (hc : IsNonnegMarginalBarrierCost c D) :
    ContDiffOn ℝ 1 (deriv c) D :=
  hc.contDiffOn.deriv_of_isOpen hc.isOpen (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)

theorem differentiableAt_deriv_of_mem (hc : IsNonnegMarginalBarrierCost c D) {u : ℝ}
    (hu : u ∈ D) : DifferentiableAt ℝ (deriv c) u :=
  (hc.contDiffOn_deriv.contDiffAt (hc.isOpen.mem_nhds hu)).differentiableAt one_ne_zero

theorem continuousOn (hc : IsNonnegMarginalBarrierCost c D) : ContinuousOn c D :=
  hc.contDiffOn.continuousOn

theorem continuousOn_deriv (hc : IsNonnegMarginalBarrierCost c D) :
    ContinuousOn (deriv c) D :=
  hc.contDiffOn_deriv.continuousOn

theorem continuousOn_deriv2 (hc : IsNonnegMarginalBarrierCost c D) :
    ContinuousOn (deriv (deriv c)) D :=
  (hc.contDiffOn_deriv.deriv_of_isOpen hc.isOpen
    (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn

/-- The marginal cost $c'$ is strictly increasing on the entire domain $D$. -/
theorem strictMonoOn_deriv (hc : IsNonnegMarginalBarrierCost c D) :
    StrictMonoOn (deriv c) D :=
  strictMonoOn_of_deriv_pos hc.convex hc.continuousOn_deriv fun _ hu =>
    hc.deriv2_pos (interior_subset hu)

/-- The running cost $c$ is strictly convex on $D$. -/
theorem strictConvexOn (hc : IsNonnegMarginalBarrierCost c D) :
    StrictConvexOn ℝ D c :=
  hc.strictMonoOn_deriv.mono interior_subset |>.strictConvexOn_of_deriv hc.convex hc.continuousOn

/-- The running cost $c$ is convex on the admissible control interval $[0, 1)$. -/
theorem convexOn_Ico (hc : IsNonnegMarginalBarrierCost c D) :
    ConvexOn ℝ (Ico (0 : ℝ) 1) c :=
  (hc.strictConvexOn.subset hc.Ico_subset (convex_Ico 0 1)).convexOn

/-- Positive marginal cost for all strictly positive $u \in D$. -/
theorem deriv_pos_of_pos (hc : IsNonnegMarginalBarrierCost c D) {u : ℝ} (hu : u ∈ D)
    (hpos : 0 < u) : 0 < deriv c u :=
  hc.deriv_zero_nonneg.trans_lt (hc.strictMonoOn_deriv hc.zero_mem hu hpos)

/-- Nonnegative marginal cost for all nonnegative $u \in D$. -/
theorem deriv_nonneg_of_nonneg (hc : IsNonnegMarginalBarrierCost c D) {u : ℝ} (hu : u ∈ D)
    (hnonneg : 0 ≤ u) : 0 ≤ deriv c u :=
  hc.deriv_zero_nonneg.trans (hc.strictMonoOn_deriv.monotoneOn hc.zero_mem hu hnonneg)

/-- Strict first-order convexity inequality on $D$: $c'(u)(v - u) < c(v) - c(u)$ for distinct
$u, v \in D$. -/
theorem deriv_mul_sub_lt_sub (hc : IsNonnegMarginalBarrierCost c D) {u v : ℝ}
    (hu : u ∈ D) (hv : v ∈ D) (hne : u ≠ v) :
    deriv c u * (v - u) < c v - c u := by
  rcases hne.lt_or_gt with huv | hvu
  · have hIcc : Icc u v ⊆ D := hc.convex.ordConnected.out hu hv
    have hd : DifferentiableOn ℝ c (Ioo u v) := fun x hx =>
      (hc.differentiableAt_of_mem (hIcc (Ioo_subset_Icc_self hx))).differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope c huv (hc.continuousOn.mono hIcc) hd
    have hlt : deriv c u < deriv c ξ :=
      hc.strictMonoOn_deriv hu (hIcc (Ioo_subset_Icc_self hξ)) hξ.1
    have hsub : 0 < v - u := sub_pos.mpr huv
    have heq : c v - c u = deriv c ξ * (v - u) := by
      rw [hslope, div_mul_cancel₀ _ hsub.ne']
    nlinarith
  · have hIcc : Icc v u ⊆ D := hc.convex.ordConnected.out hv hu
    have hd : DifferentiableOn ℝ c (Ioo v u) := fun x hx =>
      (hc.differentiableAt_of_mem (hIcc (Ioo_subset_Icc_self hx))).differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope c hvu (hc.continuousOn.mono hIcc) hd
    have hlt : deriv c ξ < deriv c u :=
      hc.strictMonoOn_deriv (hIcc (Ioo_subset_Icc_self hξ)) hu hξ.2
    have hsub : 0 < u - v := sub_pos.mpr hvu
    have heq : c u - c v = deriv c ξ * (u - v) := by
      rw [hslope, div_mul_cancel₀ _ hsub.ne']
    nlinarith

/-- The running cost $c$ is strictly increasing on $[0, 1)$. -/
theorem strictMonoOn_Ico (hc : IsNonnegMarginalBarrierCost c D) :
    StrictMonoOn c (Ico (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) (hc.continuousOn.mono hc.Ico_subset) ?_
  intro u hu
  rw [interior_Ico] at hu
  exact hc.deriv_pos_of_pos (hc.Ico_subset (Ioo_subset_Ico_self hu)) hu.1

/-- The running cost $c$ is nonnegative on $[0, 1)$. -/
theorem nonneg_of_mem_Ico (hc : IsNonnegMarginalBarrierCost c D) {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) 1) : 0 ≤ c u := by
  rw [← hc.map_zero]
  exact hc.strictMonoOn_Ico.monotoneOn (left_mem_Ico.mpr zero_lt_one) hu hu.1

/-- The running cost $c$ is strictly positive on $(0, 1)$. -/
theorem pos_of_mem_Ioo (hc : IsNonnegMarginalBarrierCost c D) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < c u := by
  rw [← hc.map_zero]
  exact hc.strictMonoOn_Ico (left_mem_Ico.mpr zero_lt_one) (Ioo_subset_Ico_self hu) hu.1

/-- On $[0, 1)$, $u = 0$ if and only if $c(u) = 0$. -/
theorem eq_zero_iff_cost_eq_zero_of_mem_Ico (hc : IsNonnegMarginalBarrierCost c D) {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) 1) : u = 0 ↔ c u = 0 := by
  constructor
  · rintro rfl
    exact hc.map_zero
  · intro hcu
    by_contra hne
    have hpos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hne)
    exact (hc.pos_of_mem_Ioo ⟨hpos, hu.2⟩).ne' hcu

theorem cost_eq_zero_iff_of_mem_Ico (hc : IsNonnegMarginalBarrierCost c D) {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) 1) : c u = 0 ↔ u = 0 :=
  (hc.eq_zero_iff_cost_eq_zero_of_mem_Ico hu).symm

/-- Coercivity of marginal cost at the barrier: $\lim_{u \to 1^-} c'(u) = +\infty$. -/
theorem tendsto_deriv_nhdsLT_one_atTop (hc : IsNonnegMarginalBarrierCost c D) :
    Tendsto (deriv c) (𝓝[<] 1) atTop := by
  refine tendsto_atTop_mono' _ ?_ hc.tendsto_one
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
  have hIcc : Icc 0 u ⊆ D := (Icc_subset_Ico_right hu.2).trans hc.Ico_subset
  have hd : DifferentiableOn ℝ c (Ioo 0 u) := fun x hx =>
    (hc.differentiableAt_of_mem (hIcc (Ioo_subset_Icc_self hx))).differentiableWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope c hu.1 (hc.continuousOn.mono hIcc) hd
  have hξD : ξ ∈ D := hIcc (Ioo_subset_Icc_self hξ)
  have huD : u ∈ D := hc.Ico_subset (Ioo_subset_Ico_self hu)
  have hξ_pos : 0 < deriv c ξ := hc.deriv_pos_of_pos hξD hξ.1
  have hξ_le : deriv c ξ ≤ deriv c u := hc.strictMonoOn_deriv.monotoneOn hξD huD hξ.2.le
  have hcu : c u = deriv c ξ * u := by
    have := congrArg (· * u) hslope
    simpa [hc.map_zero, div_mul_cancel₀ _ hu.1.ne'] using this.symm
  nlinarith [hu.2]

/-- The image of $(0, 1)$ under $c'$ is $(c'(0), +\infty)$. -/
theorem image_deriv_Ioo (hc : IsNonnegMarginalBarrierCost c D) :
    deriv c '' Ioo (0 : ℝ) 1 = Ioi (deriv c 0) := by
  apply Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    exact hc.strictMonoOn_deriv hc.zero_mem (hc.Ico_subset (Ioo_subset_Ico_self hu)) hu.1
  · have h0 : NeBot (𝓝[Ioo (0 : ℝ) 1] 0) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by simp [closure_Ioo zero_ne_one])
    have h1 : NeBot (𝓝[Ioo (0 : ℝ) 1] 1) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by simp [closure_Ioo zero_ne_one])
    have ht0 : Tendsto (deriv c) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (deriv c 0)) :=
      (hc.continuousOn_deriv.continuousAt (hc.isOpen.mem_nhds hc.zero_mem)).tendsto.mono_left
        nhdsWithin_le_nhds
    have ht1 : Tendsto (deriv c) (𝓝[Ioo (0 : ℝ) 1] 1) atTop :=
      hc.tendsto_deriv_nhdsLT_one_atTop.mono_left (nhdsWithin_mono _ fun _ hx => hx.2)
    have hCont : ContinuousOn (deriv c) (Ioo (0 : ℝ) 1) :=
      hc.continuousOn_deriv.mono (Ioo_subset_Ico_self.trans hc.Ico_subset)
    exact isPreconnected_Ioo.intermediate_value_Ioi (l₁ := 𝓝[Ioo (0 : ℝ) 1] 0)
      (l₂ := 𝓝[Ioo (0 : ℝ) 1] 1) inf_le_right inf_le_right hCont ht0 ht1

/-- The image of $[0, 1)$ under $c'$ is $[c'(0), +\infty)$. -/
theorem image_deriv_Ico (hc : IsNonnegMarginalBarrierCost c D) :
    deriv c '' Ico (0 : ℝ) 1 = Ici (deriv c 0) := by
  have hIco : Ico (0 : ℝ) 1 = insert 0 (Ioo (0 : ℝ) 1) := by
    ext x
    simp only [mem_Ico, mem_insert_iff, mem_Ioo]
    exact ⟨fun ⟨h0, h1⟩ => h0.eq_or_lt.imp Eq.symm fun hp => ⟨hp, h1⟩,
      fun h => h.elim (fun hx => ⟨hx.ge, hx ▸ zero_lt_one⟩) fun ⟨hp, h1⟩ => ⟨hp.le, h1⟩⟩
  rw [hIco, image_insert_eq, hc.image_deriv_Ioo]
  ext y
  simp only [mem_insert_iff, mem_Ioi, mem_Ici]
  exact ⟨fun h => h.elim Eq.ge le_of_lt, fun h => h.eq_or_lt.imp Eq.symm id⟩

/-- Scaling a barrier cost with nonnegative marginal cost at $0$ by $\alpha > 0$ preserves
`IsNonnegMarginalBarrierCost`. -/
theorem const_mul (hc : IsNonnegMarginalBarrierCost c D) {α : ℝ} (hα : 0 < α) :
    IsNonnegMarginalBarrierCost (fun u => α * c u) D := by
  refine ⟨hc.isOpen, hc.convex, hc.Ico_subset, contDiffOn_const.mul hc.contDiffOn, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have hderiv1 : deriv (fun x => α * c x) = α • deriv c := by
      ext x; simp [deriv_const_mul_field]
    rw [hderiv1, Pi.smul_def]
    have hderiv2 : deriv (fun x => α * deriv c x) u = α * deriv (deriv c) u :=
      deriv_const_mul α (hc.differentiableAt_deriv_of_mem hu)
    rw [show (fun x => α • deriv c x) = fun x => α * deriv c x by rfl, hderiv2]
    exact mul_pos hα (hc.deriv2_pos hu)
  · simp [hc.map_zero]
  · rw [deriv_const_mul_field]
    exact mul_nonneg hα.le hc.deriv_zero_nonneg
  · exact Tendsto.const_mul_atTop hα hc.tendsto_one

end IsNonnegMarginalBarrierCost

namespace IsBarrierCost

variable {c : ℝ → ℝ} {D : Set ℝ}

theorem isOpen (hc : IsBarrierCost c D) : IsOpen D := hc.1
theorem convex (hc : IsBarrierCost c D) : Convex ℝ D := hc.2.1
theorem Ico_subset (hc : IsBarrierCost c D) : Ico (0 : ℝ) 1 ⊆ D := hc.2.2.1
theorem contDiffOn (hc : IsBarrierCost c D) : ContDiffOn ℝ 2 c D := hc.2.2.2.1
theorem deriv2_pos (hc : IsBarrierCost c D) {u : ℝ} (hu : u ∈ D) :
    0 < deriv (deriv c) u := hc.2.2.2.2.1 u hu
theorem map_zero (hc : IsBarrierCost c D) : c 0 = 0 := hc.2.2.2.2.2.1
theorem deriv_zero (hc : IsBarrierCost c D) : deriv c 0 = 0 := hc.2.2.2.2.2.2.1
theorem deriv_pos_of_pos (hc : IsBarrierCost c D) {u : ℝ} (hu : u ∈ D) (hpos : 0 < u) :
    0 < deriv c u := hc.2.2.2.2.2.2.2.1 u hu hpos
theorem deriv_neg_of_neg (hc : IsBarrierCost c D) {u : ℝ} (hu : u ∈ D) (hneg : u < 0) :
    deriv c u < 0 := hc.2.2.2.2.2.2.2.2.1 u hu hneg
theorem tendsto_one (hc : IsBarrierCost c D) : Tendsto c (𝓝[<] 1) atTop :=
  hc.2.2.2.2.2.2.2.2.2

/-- Every `IsBarrierCost` satisfies `IsNonnegMarginalBarrierCost`. -/
theorem isNonnegMarginalBarrierCost (hc : IsBarrierCost c D) :
    IsNonnegMarginalBarrierCost c D :=
  ⟨hc.isOpen, hc.convex, hc.Ico_subset, hc.contDiffOn, fun _ hu => hc.deriv2_pos hu, hc.map_zero,
    hc.deriv_zero.symm.le, hc.tendsto_one⟩

/-- Constructor for `IsBarrierCost`: on an open convex domain $D \supseteq [0, 1)$, $c'' > 0$ and
$c'(0) = 0$ automatically entail $c'(u) > 0$ for $u > 0$ and $c'(u) < 0$ for $u < 0$ on $D$. -/
theorem of_deriv_zero (hOpen : IsOpen D) (hConv : Convex ℝ D) (hSub : Ico (0 : ℝ) 1 ⊆ D)
    (hDiff : ContDiffOn ℝ 2 c D) (hDeriv2 : ∀ u ∈ D, 0 < deriv (deriv c) u)
    (hc0 : c 0 = 0) (hdc0 : deriv c 0 = 0) (hLim : Tendsto c (𝓝[<] 1) atTop) :
    IsBarrierCost c D := by
  have hBase : IsNonnegMarginalBarrierCost c D :=
    ⟨hOpen, hConv, hSub, hDiff, hDeriv2, hc0, hdc0.symm.le, hLim⟩
  refine ⟨hOpen, hConv, hSub, hDiff, hDeriv2, hc0, hdc0,
    fun _ hu hpos => hBase.deriv_pos_of_pos hu hpos, ?_, hLim⟩
  intro u hu hneg
  have hlt := hBase.strictMonoOn_deriv hu hBase.zero_mem hneg
  rwa [hdc0] at hlt

/-- Under `IsBarrierCost`, $c(u) > 0$ for every nonzero $u \in D$. -/
theorem pos_of_mem_of_ne_zero (hc : IsBarrierCost c D) {u : ℝ} (hu : u ∈ D) (hne : u ≠ 0) :
    0 < c u := by
  have hBase := hc.isNonnegMarginalBarrierCost
  simpa [hc.deriv_zero, hc.map_zero] using hBase.deriv_mul_sub_lt_sub hBase.zero_mem hu hne.symm

/-- Under `IsBarrierCost`, $c(u) \ge 0$ for every $u \in D$. -/
theorem nonneg_of_mem (hc : IsBarrierCost c D) {u : ℝ} (hu : u ∈ D) : 0 ≤ c u := by
  rcases eq_or_ne u 0 with rfl | hne
  · exact hc.map_zero.symm.le
  · exact (hc.pos_of_mem_of_ne_zero hu hne).le

/-- Under `IsBarrierCost`, $c(u) = 0 \iff u = 0$ on all of $D$. -/
theorem cost_eq_zero_iff (hc : IsBarrierCost c D) {u : ℝ} (hu : u ∈ D) :
    c u = 0 ↔ u = 0 :=
  ⟨fun hcu => by_contra fun hne => (hc.pos_of_mem_of_ne_zero hu hne).ne' hcu,
    fun h => h ▸ hc.map_zero⟩

/-- Under `IsBarrierCost`, $c'(u) = 0 \iff u = 0$ on all of $D$. -/
theorem deriv_eq_zero_iff (hc : IsBarrierCost c D) {u : ℝ} (hu : u ∈ D) :
    deriv c u = 0 ↔ u = 0 := by
  constructor
  · intro hdu
    rcases lt_trichotomy u 0 with hneg | rfl | hpos
    · exact absurd hdu (hc.deriv_neg_of_neg hu hneg).ne
    · rfl
    · exact absurd hdu (hc.deriv_pos_of_pos hu hpos).ne'
  · rintro rfl
    exact hc.deriv_zero

/-- Scaling an `IsBarrierCost` function by $\alpha > 0$ preserves `IsBarrierCost`. -/
theorem const_mul (hc : IsBarrierCost c D) {α : ℝ} (hα : 0 < α) :
    IsBarrierCost (fun u => α * c u) D := by
  have hBase := hc.isNonnegMarginalBarrierCost.const_mul hα
  refine of_deriv_zero hBase.isOpen hBase.convex hBase.Ico_subset hBase.contDiffOn
    (fun _ hu => hBase.deriv2_pos hu) hBase.map_zero ?_ hBase.tendsto_one
  rw [deriv_const_mul_field, hc.deriv_zero, mul_zero]

end IsBarrierCost

/-! #### Left-Truncated Inverse Marginal Cost and Constrained Minimization -/

/-- Left-truncated inverse marginal cost $(c')^{-1}_+ : \mathbb{R} \to [0, 1)$, equal to the unique
$u \in (0, 1)$ solving $c'(u) = y$ when $y > c'(0)$ (and such a solution exists), and $0$ when
$y \le c'(0)$. -/
noncomputable def invMarginalCost (c : ℝ → ℝ) (y : ℝ) : ℝ :=
  @dite ℝ (deriv c 0 < y ∧ ∃ u ∈ Ioo (0 : ℝ) 1, deriv c u = y) (Classical.dec _)
    (fun h => h.2.choose) (fun _ => 0)

theorem invMarginalCost_def (c : ℝ → ℝ) (y : ℝ) :
    invMarginalCost c y =
      @dite ℝ (deriv c 0 < y ∧ ∃ u ∈ Ioo (0 : ℝ) 1, deriv c u = y) (Classical.dec _)
        (fun h => h.2.choose) (fun _ => 0) := by
  rfl

/-- Below the threshold $c'(0)$, the truncated inverse marginal cost vanishes. -/
theorem invMarginalCost_of_le {c : ℝ → ℝ} {y : ℝ} (hy : y ≤ deriv c 0) :
    invMarginalCost c y = 0 := by
  rw [invMarginalCost_def]
  split_ifs with h
  · exact absurd h.1 (not_lt_of_ge hy)
  · rfl

private lemma exists_Ioo_deriv_eq_of_gt {c : ℝ → ℝ} {D : Set ℝ}
    (hc : IsNonnegMarginalBarrierCost c D) {y : ℝ} (hy : deriv c 0 < y) :
    ∃ u ∈ Ioo (0 : ℝ) 1, deriv c u = y := by
  have hy_mem : y ∈ deriv c '' Ioo (0 : ℝ) 1 := hc.image_deriv_Ioo.symm ▸ hy
  rcases hy_mem with ⟨u, hu, rfl⟩
  exact ⟨u, hu, rfl⟩

/-- The truncated inverse marginal cost always maps into the admissible interval $[0, 1)$. -/
theorem invMarginalCost_mem_Ico (c : ℝ → ℝ) (y : ℝ) :
    invMarginalCost c y ∈ Ico (0 : ℝ) 1 := by
  rw [invMarginalCost_def]
  split_ifs with h
  · exact Ioo_subset_Ico_self h.2.choose_spec.1
  · exact left_mem_Ico.mpr zero_lt_one

/-- Under `IsNonnegMarginalBarrierCost c D`, `invMarginalCost c y` belongs to $D$. -/
theorem IsNonnegMarginalBarrierCost.invMarginalCost_mem {c : ℝ → ℝ} {D : Set ℝ}
    (hc : IsNonnegMarginalBarrierCost c D) (y : ℝ) :
    invMarginalCost c y ∈ D :=
  hc.Ico_subset (invMarginalCost_mem_Ico c y)

/-- For $y > c'(0)$, `invMarginalCost c y` lies strictly inside $(0, 1)$. -/
theorem invMarginalCost_mem_Ioo_of_gt {c : ℝ → ℝ} {D : Set ℝ}
    (hc : IsNonnegMarginalBarrierCost c D) {y : ℝ} (hy : deriv c 0 < y) :
    invMarginalCost c y ∈ Ioo (0 : ℝ) 1 := by
  have hex : deriv c 0 < y ∧ ∃ u ∈ Ioo (0 : ℝ) 1, deriv c u = y :=
    ⟨hy, exists_Ioo_deriv_eq_of_gt hc hy⟩
  rw [invMarginalCost_def]
  split_ifs
  exact hex.2.choose_spec.1

/-- Characterization of interior values: `invMarginalCost c y ∈ (0, 1) ↔ c'(0) < y`. -/
theorem invMarginalCost_mem_Ioo_iff {c : ℝ → ℝ} {D : Set ℝ}
    (hc : IsNonnegMarginalBarrierCost c D) {y : ℝ} :
    invMarginalCost c y ∈ Ioo (0 : ℝ) 1 ↔ deriv c 0 < y :=
  ⟨fun hmem => by_contra fun hle => hmem.1.ne' (invMarginalCost_of_le (le_of_not_gt hle)),
    invMarginalCost_mem_Ioo_of_gt hc⟩

/-- Characterization of boundary vanishing: `invMarginalCost c y = 0 ↔ y ≤ c'(0)`. -/
theorem invMarginalCost_eq_zero_iff {c : ℝ → ℝ} {D : Set ℝ}
    (hc : IsNonnegMarginalBarrierCost c D) {y : ℝ} :
    invMarginalCost c y = 0 ↔ y ≤ deriv c 0 :=
  ⟨fun hz => by_contra fun hnl => (invMarginalCost_mem_Ioo_of_gt hc (lt_of_not_ge hnl)).1.ne' hz,
    invMarginalCost_of_le⟩

/-- Strict positivity characterization: `0 < invMarginalCost c y ↔ c'(0) < y`. -/
theorem invMarginalCost_pos_iff {c : ℝ → ℝ} {D : Set ℝ}
    (hc : IsNonnegMarginalBarrierCost c D) {y : ℝ} :
    0 < invMarginalCost c y ↔ deriv c 0 < y := by
  rw [← invMarginalCost_mem_Ioo_iff hc]
  exact ⟨fun h => ⟨h, (invMarginalCost_mem_Ico c y).2⟩, fun h => h.1⟩

/-- Right-inverse identity on $[c'(0), +\infty)$: $c'((c')^{-1}_+(y)) = y$. -/
theorem deriv_invMarginalCost_of_ge {c : ℝ → ℝ} {D : Set ℝ}
    (hc : IsNonnegMarginalBarrierCost c D) {y : ℝ} (hy : deriv c 0 ≤ y) :
    deriv c (invMarginalCost c y) = y := by
  rcases hy.eq_or_lt with rfl | hgt
  · rw [invMarginalCost_of_le le_rfl]
  · have hex : deriv c 0 < y ∧ ∃ u ∈ Ioo (0 : ℝ) 1, deriv c u = y :=
      ⟨hgt, exists_Ioo_deriv_eq_of_gt hc hgt⟩
    rw [invMarginalCost_def]
    split_ifs
    exact hex.2.choose_spec.2

/-- Left-inverse identity on $[0, 1)$: $(c')^{-1}_+(c'(u)) = u$. -/
theorem invMarginalCost_deriv_of_mem_Ico {c : ℝ → ℝ} {D : Set ℝ}
    (hc : IsNonnegMarginalBarrierCost c D) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    invMarginalCost c (deriv c u) = u := by
  have hy : deriv c 0 ≤ deriv c u :=
    hc.strictMonoOn_deriv.monotoneOn hc.zero_mem (hc.Ico_subset hu) hu.1
  exact hc.strictMonoOn_deriv.injOn (hc.invMarginalCost_mem (deriv c u))
    (hc.Ico_subset hu) (deriv_invMarginalCost_of_ge hc hy)

/-- The inverse marginal cost is strictly increasing on $[c'(0), +\infty)$. -/
theorem strictMonoOn_invMarginalCost {c : ℝ → ℝ} {D : Set ℝ}
    (hc : IsNonnegMarginalBarrierCost c D) :
    StrictMonoOn (invMarginalCost c) (Ici (deriv c 0)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hnotlt
  have hdle := hc.strictMonoOn_deriv.monotoneOn
    (hc.invMarginalCost_mem y₂) (hc.invMarginalCost_mem y₁) (le_of_not_gt hnotlt)
  rw [deriv_invMarginalCost_of_ge hc hy₁, deriv_invMarginalCost_of_ge hc hy₂] at hdle
  exact hlt.not_ge hdle

/-- The inverse marginal cost is globally monotone on $\mathbb{R}$. -/
theorem monotone_invMarginalCost {c : ℝ → ℝ} {D : Set ℝ}
    (hc : IsNonnegMarginalBarrierCost c D) :
    Monotone (invMarginalCost c) := by
  intro y₁ y₂ hle
  by_cases hy₁ : y₁ ≤ deriv c 0
  · rw [invMarginalCost_of_le hy₁]
    exact (invMarginalCost_mem_Ico c y₂).1
  · have hge₁ : deriv c 0 ≤ y₁ := le_of_not_ge hy₁
    exact (strictMonoOn_invMarginalCost hc).monotoneOn hge₁ (hge₁.trans hle) hle

/-- Global continuity of the truncated inverse marginal cost on $\mathbb{R}$. -/
theorem continuous_invMarginalCost {c : ℝ → ℝ} {D : Set ℝ}
    (hc : IsNonnegMarginalBarrierCost c D) :
    Continuous (invMarginalCost c) := by
  let e : Ici (deriv c 0) ≃o Ico (0 : ℝ) 1 :=
    { toFun := fun y => ⟨invMarginalCost c y.1, invMarginalCost_mem_Ico c y.1⟩
      invFun := fun u =>
        ⟨deriv c u.1, hc.strictMonoOn_deriv.monotoneOn hc.zero_mem (hc.Ico_subset u.2) u.2.1⟩
      left_inv := fun y => Subtype.ext (deriv_invMarginalCost_of_ge hc y.2)
      right_inv := fun u => Subtype.ext (invMarginalCost_deriv_of_mem_Ico hc u.2)
      map_rel_iff' := fun {y₁ y₂} => by
        change invMarginalCost c y₁.1 ≤ invMarginalCost c y₂.1 ↔ y₁.1 ≤ y₂.1
        exact (strictMonoOn_invMarginalCost hc).le_iff_le y₁.2 y₂.2 }
  have hContIci : ContinuousOn (invMarginalCost c) (Ici (deriv c 0)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp e.continuous
  have hContIic : ContinuousOn (invMarginalCost c) (Iic (deriv c 0)) :=
    continuousOn_const.congr fun y hy => invMarginalCost_of_le hy
  rw [continuous_iff_continuousAt]
  intro y
  rcases lt_trichotomy y (deriv c 0) with hlt | rfl | hgt
  · exact (hContIic y hlt.le).continuousAt (Iic_mem_nhds hlt)
  · exact continuousAt_iff_continuous_left_right.mpr
      ⟨hContIic (deriv c 0) le_rfl, hContIci (deriv c 0) le_rfl⟩
  · exact (hContIci y hgt.le).continuousAt (Ici_mem_nhds hgt)

/-- Right-sided inverse-function derivative of `invMarginalCost c` on $[c'(0), +\infty)$, covering
both interior points $y > c'(0)$ and the right-hand derivative at the threshold $y = c'(0)$. -/
theorem hasDerivWithinAt_invMarginalCost_Ici {c : ℝ → ℝ} {D : Set ℝ}
    (hc : IsNonnegMarginalBarrierCost c D) {y : ℝ} (hy : deriv c 0 ≤ y) :
    HasDerivWithinAt (invMarginalCost c) (1 / deriv (deriv c) (invMarginalCost c y))
      (Ici (deriv c 0)) y := by
  set u := invMarginalCost c y
  have huD : u ∈ D := hc.invMarginalCost_mem y
  set f' := deriv (deriv c) u
  have hf'_pos : 0 < f' := hc.deriv2_pos huD
  have hst : Tendsto (invMarginalCost c) (𝓝[Ici (deriv c 0)] y) (𝓝[Ico (0 : ℝ) 1] u) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_invMarginalCost hc).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Eventually.of_forall (invMarginalCost_mem_Ico c))
  have hf : HasFDerivWithinAt (deriv c) (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f')
      (Ico (0 : ℝ) 1) u :=
    (hc.differentiableAt_deriv_of_mem huD).hasDerivAt.hasDerivWithinAt.hasFDerivWithinAt
  have hh : HasFDerivWithinAt id (ContinuousLinearMap.id ℝ ℝ) (Ici (deriv c 0)) y :=
    hasFDerivWithinAt_id y (Ici (deriv c 0))
  have hcomp : deriv c ∘ invMarginalCost c =ᶠ[𝓝[Ici (deriv c 0)] y] id :=
    eventually_nhdsWithin_of_forall fun z hz => deriv_invMarginalCost_of_ge hc hz
  have hlinv : Function.LeftInverse (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f'⁻¹)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f') := fun x => by
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
    rw [mul_assoc, mul_inv_cancel₀ hf'_pos.ne', mul_one]
  have hfd := HasFDerivWithinAt.of_comp_of_leftInverse hst hf hh hcomp hlinv hy
  simpa [one_div] using hfd.hasDerivWithinAt

/-- Classical two-sided inverse-function derivative of `invMarginalCost c` at any $y > c'(0)$. -/
theorem hasDerivAt_invMarginalCost_of_gt {c : ℝ → ℝ} {D : Set ℝ}
    (hc : IsNonnegMarginalBarrierCost c D) {y : ℝ} (hy : deriv c 0 < y) :
    HasDerivAt (invMarginalCost c) (1 / deriv (deriv c) (invMarginalCost c y)) y :=
  (hasDerivWithinAt_invMarginalCost_Ici hc hy.le).hasDerivAt (Ici_mem_nhds hy)

/-- Karush–Kuhn–Tucker complementarity conditions for $u^* = (c')^{-1}_+(\psi / \lambda)$ and
multiplier $q = \lambda c'(u^*) - \psi$. -/
theorem kkt_invMarginalCost {c : ℝ → ℝ} {D : Set ℝ}
    (hc : IsNonnegMarginalBarrierCost c D) {lam : ℝ} (hlam : 0 < lam) (ψ : ℝ) :
    let uStar := invMarginalCost c (ψ / lam)
    let q := lam * deriv c uStar - ψ
    0 ≤ q ∧ 0 ≤ uStar ∧ q * uStar = 0 := by
  dsimp only
  have hu0 : 0 ≤ invMarginalCost c (ψ / lam) := (invMarginalCost_mem_Ico c (ψ / lam)).1
  by_cases hle : ψ / lam ≤ deriv c 0
  · rw [invMarginalCost_of_le hle]
    have hψ : ψ ≤ lam * deriv c 0 := by
      have := mul_le_mul_of_nonneg_left hle hlam.le
      rwa [mul_div_cancel₀ _ hlam.ne'] at this
    exact ⟨by linarith, le_rfl, mul_zero _⟩
  · have hdu := deriv_invMarginalCost_of_ge hc (le_of_not_ge hle)
    have hq0 : lam * deriv c (invMarginalCost c (ψ / lam)) - ψ = 0 := by
      rw [hdu, mul_div_cancel₀ _ hlam.ne', sub_self]
    rw [hq0]
    exact ⟨le_rfl, hu0, zero_mul _⟩

/-- Strict global optimality of $u^* = (c')^{-1}_+(\psi / \lambda)$ for the penalized convex
objective $v \mapsto \lambda c(v) - \psi v$ on $[0, 1)$. -/
theorem penalizedCost_lt_of_ne {c : ℝ → ℝ} {D : Set ℝ}
    (hc : IsNonnegMarginalBarrierCost c D) {lam : ℝ} (hlam : 0 < lam) (ψ : ℝ)
    {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) (hne : v ≠ invMarginalCost c (ψ / lam)) :
    lam * c (invMarginalCost c (ψ / lam)) - ψ * invMarginalCost c (ψ / lam) <
      lam * c v - ψ * v := by
  set uStar := invMarginalCost c (ψ / lam)
  set q := lam * deriv c uStar - ψ
  obtain ⟨hq_nonneg, -, hqu⟩ := kkt_invMarginalCost hc hlam ψ
  have hconv := hc.deriv_mul_sub_lt_sub (hc.invMarginalCost_mem (ψ / lam))
    (hc.Ico_subset hv) hne.symm
  have hmul : lam * (deriv c uStar * (v - uStar)) < lam * (c v - c uStar) :=
    mul_lt_mul_of_pos_left hconv hlam
  have hqv_nonneg : 0 ≤ q * v := mul_nonneg hq_nonneg hv.1
  have hqv_eq : q * (v - uStar) = q * v := by rw [mul_sub, hqu, sub_zero]
  have hdiff : q * (v - uStar) < (lam * c v - ψ * v) - (lam * c uStar - ψ * uStar) := by
    dsimp [q]; linarith
  linarith

/-- Non-strict optimality inequality for $u^* = (c')^{-1}_+(\psi / \lambda)$ on $[0, 1)$. -/
theorem penalizedCost_le {c : ℝ → ℝ} {D : Set ℝ}
    (hc : IsNonnegMarginalBarrierCost c D) {lam : ℝ} (hlam : 0 < lam) (ψ : ℝ)
    {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) :
    lam * c (invMarginalCost c (ψ / lam)) - ψ * invMarginalCost c (ψ / lam) ≤
      lam * c v - ψ * v := by
  rcases eq_or_ne v (invMarginalCost c (ψ / lam)) with rfl | hne
  · exact le_rfl
  · exact (penalizedCost_lt_of_ne hc hlam ψ hv hne).le

/-- `IsLeast` formulation of penalized convex cost minimization on $[0, 1)$. -/
theorem isLeast_penalizedCost_Ico {c : ℝ → ℝ} {D : Set ℝ}
    (hc : IsNonnegMarginalBarrierCost c D) {lam : ℝ} (hlam : 0 < lam) (ψ : ℝ) :
    IsLeast ((fun v => lam * c v - ψ * v) '' Ico (0 : ℝ) 1)
      (lam * c (invMarginalCost c (ψ / lam)) - ψ * invMarginalCost c (ψ / lam)) :=
  ⟨⟨invMarginalCost c (ψ / lam), invMarginalCost_mem_Ico c (ψ / lam), rfl⟩,
    by rintro _ ⟨v, hv, rfl⟩; exact penalizedCost_le hc hlam ψ hv⟩

/-- Unique constrained minimizer characterization of $u^* = (c')^{-1}_+(\psi / \lambda)$ on
$[0, 1)$. -/
theorem penalizedCost_uniqueMin {c : ℝ → ℝ} {D : Set ℝ}
    (hc : IsNonnegMarginalBarrierCost c D) {lam : ℝ} (hlam : 0 < lam) (ψ : ℝ) {u : ℝ} :
    ((∀ v ∈ Ico (0 : ℝ) 1, lam * c u - ψ * u ≤ lam * c v - ψ * v) ∧ u ∈ Ico (0 : ℝ) 1) ↔
      u = invMarginalCost c (ψ / lam) := by
  constructor
  · rintro ⟨hmin, hu⟩
    by_contra hne
    exact (penalizedCost_lt_of_ne hc hlam ψ hu hne).not_ge
      (hmin _ (invMarginalCost_mem_Ico c (ψ / lam)))
  · rintro rfl
    exact ⟨fun _ hv => penalizedCost_le hc hlam ψ hv, invMarginalCost_mem_Ico c (ψ / lam)⟩

/-- Equivalence between the pointwise KKT conditions on $[0, 1)$ and the closed-form formula
$u = (c')^{-1}_+(\psi / \lambda)$. -/
theorem kkt_iff_eq_invMarginalCost {c : ℝ → ℝ} {D : Set ℝ}
    (hc : IsNonnegMarginalBarrierCost c D) {lam : ℝ} (hlam : 0 < lam) {ψ u q : ℝ}
    (hu : u ∈ Ico (0 : ℝ) 1) :
    (lam * deriv c u - ψ = q ∧ 0 ≤ q ∧ q * u = 0) ↔
      u = invMarginalCost c (ψ / lam) ∧
        q = lam * deriv c (invMarginalCost c (ψ / lam)) - ψ := by
  constructor
  · rintro ⟨hq_eq, hq_nonneg, hqu⟩
    suffices hu_eq : u = invMarginalCost c (ψ / lam) from ⟨hu_eq, by rw [← hu_eq, hq_eq]⟩
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · exact (invMarginalCost_of_le ((div_le_iff₀ hlam).mpr (by linarith))).symm
    · have hq0 : q = 0 := (mul_eq_zero.mp hqu).resolve_right hu_pos.ne'
      have hdu : deriv c u = ψ / lam := by rw [eq_div_iff hlam.ne']; linarith
      rw [← hdu, invMarginalCost_deriv_of_mem_Ico hc hu]
  · rintro ⟨rfl, rfl⟩
    obtain ⟨hq_nonneg, -, hqu⟩ := kkt_invMarginalCost hc hlam ψ
    exact ⟨rfl, hq_nonneg, hqu⟩

/-! ### Section 3: Concrete Cost Families $c_1, c_2, c_3, c_4$ and Scaled Versions -/

/-- Logarithmic barrier cost $c_1(u) = -\ln(1 - u^2)$. -/
noncomputable def costC1 (u : ℝ) : ℝ := -Real.log (1 - u ^ 2)

/-- Logarithmic barrier cost $c_2(u) = -u \ln(1 - u)$. -/
noncomputable def costC2 (u : ℝ) : ℝ := -u * Real.log (1 - u)

/-- Logarithmic barrier cost $c_3(u) = -(u + \ln(1 - u))$. -/
noncomputable def costC3 (u : ℝ) : ℝ := -(u + Real.log (1 - u))

/-- Quadratic comparison cost $c_4(u) = u^2$. -/
def costC4 (u : ℝ) : ℝ := u ^ 2

/-- Calibrated barrier cost $0.830071 \, c_1(u)$. -/
noncomputable def scaledCostC1 (u : ℝ) : ℝ := (830071 / 1000000 : ℝ) * costC1 u

/-- Calibrated barrier cost $0.672850 \, c_2(u)$. -/
noncomputable def scaledCostC2 (u : ℝ) : ℝ := (672850 / 1000000 : ℝ) * costC2 u

/-- Calibrated reference barrier cost $c_3(u)$. -/
noncomputable def scaledCostC3 (u : ℝ) : ℝ := costC3 u

/-- Calibrated quadratic comparison cost $1.424546 \, c_4(u)$. -/
noncomputable def scaledCostC4 (u : ℝ) : ℝ := (1424546 / 1000000 : ℝ) * costC4 u

theorem costC1_def (u : ℝ) : costC1 u = -Real.log (1 - u ^ 2) := by rfl
theorem costC2_def (u : ℝ) : costC2 u = -u * Real.log (1 - u) := by rfl
theorem costC3_def (u : ℝ) : costC3 u = -(u + Real.log (1 - u)) := by rfl
theorem costC4_def (u : ℝ) : costC4 u = u ^ 2 := by rfl

theorem scaledCostC1_def (u : ℝ) : scaledCostC1 u = (830071 / 1000000 : ℝ) * costC1 u := by rfl
theorem scaledCostC2_def (u : ℝ) : scaledCostC2 u = (672850 / 1000000 : ℝ) * costC2 u := by rfl
theorem scaledCostC3_def (u : ℝ) : scaledCostC3 u = costC3 u := by rfl
theorem scaledCostC4_def (u : ℝ) : scaledCostC4 u = (1424546 / 1000000 : ℝ) * costC4 u := by rfl

@[simp, grind =] theorem costC1_zero : costC1 0 = 0 := by simp [costC1]
@[simp, grind =] theorem costC2_zero : costC2 0 = 0 := by simp [costC2]
@[simp, grind =] theorem costC3_zero : costC3 0 = 0 := by simp [costC3]
@[simp, grind =] theorem costC4_zero : costC4 0 = 0 := by simp [costC4]

@[simp, grind =] theorem scaledCostC1_zero : scaledCostC1 0 = 0 := by simp [scaledCostC1]
@[simp, grind =] theorem scaledCostC2_zero : scaledCostC2 0 = 0 := by simp [scaledCostC2]
@[simp, grind =] theorem scaledCostC3_zero : scaledCostC3 0 = 0 := by simp [scaledCostC3]
@[simp, grind =] theorem scaledCostC4_zero : scaledCostC4 0 = 0 := by simp [scaledCostC4]

private lemma one_sub_sq_pos_of_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - u ^ 2 := by
  nlinarith [hu.1, hu.2]

private lemma hasDerivAt_one_sub (u : ℝ) : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
  have h := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
  rw [zero_sub] at h
  exact h

private lemma hasDerivAt_one_sub_sq (u : ℝ) : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * u) u := by
  have h := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u)
  exact h.congr_deriv (by ring)

private lemma tendsto_one_sub_nhdsLT_one :
    Tendsto (fun u : ℝ => 1 - u) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hc : Continuous fun x : ℝ => 1 - x := continuous_const.sub continuous_id
    have h0 : 𝓝 (0 : ℝ) = 𝓝 (1 - (1 : ℝ)) := by norm_num
    rw [h0]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u (hu : u < 1)
    exact sub_pos.mpr hu

private lemma tendsto_neg_log_one_sub_nhdsLT_one :
    Tendsto (fun u : ℝ => -Real.log (1 - u)) (𝓝[<] 1) atTop :=
  tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp tendsto_one_sub_nhdsLT_one)

/-! #### Calculus and Barrier Verification for $c_1$ -/

theorem contDiffOn_costC1 : ContDiffOn ℝ 2 costC1 (Ioo (-1 : ℝ) 1) :=
  ((contDiffOn_const.sub (contDiffOn_id.pow 2)).log fun _ hu =>
    (one_sub_sq_pos_of_mem_Ioo hu).ne').neg

theorem hasDerivAt_costC1 {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt costC1 (2 * u / (1 - u ^ 2)) u := by
  have hpos := one_sub_sq_pos_of_mem_Ioo hu
  have h := ((hasDerivAt_one_sub_sq u).log hpos.ne').neg
  exact h.congr_deriv (by ring)

theorem deriv_costC1 {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    deriv costC1 u = 2 * u / (1 - u ^ 2) :=
  (hasDerivAt_costC1 hu).deriv

@[simp, grind =]
theorem deriv_costC1_zero : deriv costC1 0 = 0 := by
  rw [deriv_costC1 ⟨by norm_num, by norm_num⟩]; norm_num

theorem deriv2_costC1 {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    deriv (deriv costC1) u = 2 * (1 + u ^ 2) / (1 - u ^ 2) ^ 2 := by
  have hpos := one_sub_sq_pos_of_mem_Ioo hu
  have heq : deriv costC1 =ᶠ[𝓝 u] fun x => 2 * x / (1 - x ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx using deriv_costC1 hx
  rw [heq.deriv_eq]
  have hnum : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
    have h := (hasDerivAt_id u).const_mul (2 : ℝ)
    exact h.congr_deriv (by ring)
  exact (((hnum.div (hasDerivAt_one_sub_sq u) hpos.ne')).congr_deriv (by ring)).deriv

theorem tendsto_costC1_nhdsLT_one : Tendsto costC1 (𝓝[<] 1) atTop := by
  have hsub : Tendsto (fun u : ℝ => 1 - u ^ 2) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun x : ℝ => 1 - x ^ 2 := continuous_const.sub (continuous_pow 2)
      have h0 : 𝓝 (0 : ℝ) = 𝓝 (1 - (1 : ℝ) ^ 2) := by norm_num
      rw [h0]
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with u hu
      exact one_sub_sq_pos_of_mem_Ioo hu
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub)

/-- $c_1(u) = -\ln(1 - u^2)$ satisfies `IsBarrierCost` on $(-1, 1)$. -/
theorem isBarrierCost_costC1 : IsBarrierCost costC1 (Ioo (-1 : ℝ) 1) := by
  refine IsBarrierCost.of_deriv_zero isOpen_Ioo (convex_Ioo (-1) 1)
    (fun u hu => ⟨by linarith [hu.1], hu.2⟩) contDiffOn_costC1 ?_ costC1_zero deriv_costC1_zero
    tendsto_costC1_nhdsLT_one
  intro u hu
  rw [deriv2_costC1 hu]
  have hpos := one_sub_sq_pos_of_mem_Ioo hu
  positivity

/-- The calibrated cost `scaledCostC1` satisfies `IsBarrierCost` on $(-1, 1)$. -/
theorem isBarrierCost_scaledCostC1 : IsBarrierCost scaledCostC1 (Ioo (-1 : ℝ) 1) :=
  isBarrierCost_costC1.const_mul (by norm_num)

/-! #### Calculus and Barrier Verification for $c_2$ -/

theorem contDiffOn_costC2 : ContDiffOn ℝ 2 costC2 (Iio (1 : ℝ)) :=
  contDiffOn_id.neg.mul
    ((contDiffOn_const.sub contDiffOn_id).log fun _ (hu : _ < 1) => (sub_pos.mpr hu).ne')

theorem hasDerivAt_costC2 {u : ℝ} (hu : u < 1) :
    HasDerivAt costC2 (-Real.log (1 - u) + u / (1 - u)) u := by
  have hpos : 0 < 1 - u := sub_pos.mpr hu
  have h1 : HasDerivAt (fun x : ℝ => -x) (-1) u := (hasDerivAt_id u).neg
  have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - u)) u :=
    (hasDerivAt_one_sub u).log hpos.ne'
  have hm : HasDerivAt (fun x : ℝ => -x * Real.log (1 - x))
      ((-1) * Real.log (1 - u) + (-u) * (-1 / (1 - u))) u := h1.mul h2
  exact hm.congr_deriv (by field_simp [hpos.ne'])

theorem deriv_costC2 {u : ℝ} (hu : u < 1) :
    deriv costC2 u = -Real.log (1 - u) + u / (1 - u) :=
  (hasDerivAt_costC2 hu).deriv

@[simp, grind =]
theorem deriv_costC2_zero : deriv costC2 0 = 0 := by
  rw [deriv_costC2 zero_lt_one]; simp

theorem deriv2_costC2 {u : ℝ} (hu : u < 1) :
    deriv (deriv costC2) u = (2 - u) / (1 - u) ^ 2 := by
  have hpos : 0 < 1 - u := sub_pos.mpr hu
  have heq : deriv costC2 =ᶠ[𝓝 u] fun x => -Real.log (1 - x) + x / (1 - x) := by
    filter_upwards [isOpen_Iio.mem_nhds hu] with x hx using deriv_costC2 hx
  rw [heq.deriv_eq]
  have hlog : HasDerivAt (fun x : ℝ => -Real.log (1 - x)) (1 / (1 - u)) u :=
    (((hasDerivAt_one_sub u).log hpos.ne').neg).congr_deriv (by ring)
  have hquo : HasDerivAt (fun x : ℝ => x / (1 - x)) (1 / (1 - u) ^ 2) u := by
    have hd := (hasDerivAt_id u).div (hasDerivAt_one_sub u) hpos.ne'
    exact hd.congr_deriv (by simp [id])
  exact ((hlog.add hquo).congr_deriv (by field_simp [hpos.ne']; ring)).deriv

theorem tendsto_costC2_nhdsLT_one : Tendsto costC2 (𝓝[<] 1) atTop := by
  have hid : Tendsto (fun u : ℝ => u) (𝓝[<] 1) (𝓝 1) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact (Filter.Tendsto.pos_mul_atTop zero_lt_one hid tendsto_neg_log_one_sub_nhdsLT_one).congr
    fun u => by simp [costC2]

/-- $c_2(u) = -u \ln(1 - u)$ satisfies `IsBarrierCost` on $(-\infty, 1)$. -/
theorem isBarrierCost_costC2 : IsBarrierCost costC2 (Iio (1 : ℝ)) := by
  refine IsBarrierCost.of_deriv_zero isOpen_Iio (convex_Iio 1) (fun _ hu => hu.2)
    contDiffOn_costC2 ?_ costC2_zero deriv_costC2_zero tendsto_costC2_nhdsLT_one
  intro u (hu : u < 1)
  rw [deriv2_costC2 hu]
  have h1 : 0 < 1 - u := sub_pos.mpr hu
  have h2 : 0 < 2 - u := by linarith
  positivity

/-- The calibrated cost `scaledCostC2` satisfies `IsBarrierCost` on $(-\infty, 1)$. -/
theorem isBarrierCost_scaledCostC2 : IsBarrierCost scaledCostC2 (Iio (1 : ℝ)) :=
  isBarrierCost_costC2.const_mul (by norm_num)

/-! #### Calculus and Barrier Verification for $c_3$ -/

theorem contDiffOn_costC3 : ContDiffOn ℝ 2 costC3 (Iio (1 : ℝ)) :=
  (contDiffOn_id.add
    ((contDiffOn_const.sub contDiffOn_id).log fun _ (hu : _ < 1) => (sub_pos.mpr hu).ne')).neg

theorem hasDerivAt_costC3 {u : ℝ} (hu : u < 1) :
    HasDerivAt costC3 (u / (1 - u)) u := by
  have hpos : 0 < 1 - u := sub_pos.mpr hu
  have hs : HasDerivAt (fun x : ℝ => x + Real.log (1 - x)) (1 + -1 / (1 - u)) u :=
    (hasDerivAt_id u).add ((hasDerivAt_one_sub u).log hpos.ne')
  exact hs.neg.congr_deriv (by field_simp [hpos.ne']; ring)

theorem deriv_costC3 {u : ℝ} (hu : u < 1) :
    deriv costC3 u = u / (1 - u) :=
  (hasDerivAt_costC3 hu).deriv

@[simp, grind =]
theorem deriv_costC3_zero : deriv costC3 0 = 0 := by
  rw [deriv_costC3 zero_lt_one]; norm_num

theorem deriv2_costC3 {u : ℝ} (hu : u < 1) :
    deriv (deriv costC3) u = 1 / (1 - u) ^ 2 := by
  have hpos : 0 < 1 - u := sub_pos.mpr hu
  have heq : deriv costC3 =ᶠ[𝓝 u] fun x => x / (1 - x) := by
    filter_upwards [isOpen_Iio.mem_nhds hu] with x hx using deriv_costC3 hx
  rw [heq.deriv_eq]
  have hd := (hasDerivAt_id u).div (hasDerivAt_one_sub u) hpos.ne'
  exact (hd.congr_deriv (by simp [id])).deriv

theorem tendsto_costC3_nhdsLT_one : Tendsto costC3 (𝓝[<] 1) atTop := by
  have hneg : Tendsto (fun u : ℝ => -u) (𝓝[<] 1) (𝓝 (-1)) :=
    continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact (Filter.Tendsto.add_atTop hneg tendsto_neg_log_one_sub_nhdsLT_one).congr
    fun u => by rw [costC3_def]; ring

/-- $c_3(u) = -(u + \ln(1 - u))$ satisfies `IsBarrierCost` on $(-\infty, 1)$. -/
theorem isBarrierCost_costC3 : IsBarrierCost costC3 (Iio (1 : ℝ)) := by
  refine IsBarrierCost.of_deriv_zero isOpen_Iio (convex_Iio 1) (fun _ hu => hu.2)
    contDiffOn_costC3 ?_ costC3_zero deriv_costC3_zero tendsto_costC3_nhdsLT_one
  intro u (hu : u < 1)
  rw [deriv2_costC3 hu]
  have h1 : 0 < 1 - u := sub_pos.mpr hu
  positivity

/-- The calibrated cost `scaledCostC3` satisfies `IsBarrierCost` on $(-\infty, 1)$. -/
theorem isBarrierCost_scaledCostC3 : IsBarrierCost scaledCostC3 (Iio (1 : ℝ)) :=
  isBarrierCost_costC3

/-! #### Calculus and Finite Boundary Limit for Quadratic Cost $c_4$ -/

theorem contDiff_costC4 : ContDiff ℝ 2 costC4 :=
  contDiff_id.pow 2

theorem contDiffOn_costC4 (D : Set ℝ) : ContDiffOn ℝ 2 costC4 D :=
  contDiff_costC4.contDiffOn

theorem hasDerivAt_costC4 (u : ℝ) : HasDerivAt costC4 (2 * u) u := by
  change HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u
  exact (hasDerivAt_pow 2 u).congr_deriv (by ring)

theorem deriv_costC4 (u : ℝ) : deriv costC4 u = 2 * u :=
  (hasDerivAt_costC4 u).deriv

@[simp, grind =]
theorem deriv_costC4_zero : deriv costC4 0 = 0 := by
  simp [deriv_costC4]

theorem deriv2_costC4 (u : ℝ) : deriv (deriv costC4) u = 2 := by
  have heq : deriv costC4 = fun x => 2 * x := funext deriv_costC4
  rw [heq]
  have h := (hasDerivAt_id u).const_mul (2 : ℝ)
  exact (h.congr_deriv (by ring)).deriv

/-- Unlike the barrier costs $c_1, c_2, c_3$, the quadratic cost $c_4(u) = u^2$ approaches the
finite value $1$ as $u \to 1^-$. -/
theorem tendsto_costC4_nhdsLT_one : Tendsto costC4 (𝓝[<] 1) (𝓝 1) := by
  have hc : Continuous costC4 := continuous_pow 2
  have h1 : 𝓝 (1 : ℝ) = 𝓝 (costC4 1) := by simp [costC4]
  rw [h1]
  exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- The quadratic cost $c_4(u) = u^2$ does not diverge to $+\infty$ at $u = 1$. -/
theorem not_tendsto_costC4_nhdsLT_one_atTop : ¬ Tendsto costC4 (𝓝[<] 1) atTop := by
  intro htop
  have hnb : NeBot (𝓝[<] (1 : ℝ)) := nhdsLT_neBot (1 : ℝ)
  exact not_tendsto_nhds_of_tendsto_atTop htop 1 tendsto_costC4_nhdsLT_one

/-- The quadratic cost $c_4$ fails `IsNonnegMarginalBarrierCost` on every domain $D$. -/
theorem not_isNonnegMarginalBarrierCost_costC4 (D : Set ℝ) :
    ¬ IsNonnegMarginalBarrierCost costC4 D := fun hc =>
  not_tendsto_costC4_nhdsLT_one_atTop hc.tendsto_one

/-- The quadratic cost $c_4$ fails `IsBarrierCost` on every domain $D$. -/
theorem not_isBarrierCost_costC4 (D : Set ℝ) : ¬ IsBarrierCost costC4 D := fun hc =>
  not_isNonnegMarginalBarrierCost_costC4 D hc.isNonnegMarginalBarrierCost

/-! ### Section 4: Weighted $L^2$ Calibration and Midrange Quadratic Dominance -/

/-- Semicircle weight $w(z) = \sqrt{1 - z^2}$ used for $L^2(0, 1)$ cost calibration. -/
noncomputable def costWeight (z : ℝ) : ℝ := Real.sqrt (1 - z ^ 2)

/-- Weighted squared $L^2(0, 1)$ distance $\int_0^1 w(z)(\alpha \varphi(z) - c_3(z))^2 \, dz$
between $\alpha \varphi$ and the reference cost $c_3$. -/
noncomputable def weightedCostDistSq (φ : ℝ → ℝ) (α : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, costWeight z * (α * φ z - costC3 z) ^ 2

/-- Closed-form weighted $L^2$ projection scale
$\alpha_{\mathrm{opt}}(\varphi) = \frac{\int_0^1 w(z) \varphi(z) c_3(z) \, dz}
{\int_0^1 w(z) \varphi(z)^2 \, dz}$. -/
noncomputable def optimalCostScale (φ : ℝ → ℝ) : ℝ :=
  (∫ z in (0 : ℝ)..1, costWeight z * φ z * costC3 z) /
    (∫ z in (0 : ℝ)..1, costWeight z * (φ z) ^ 2)

theorem costWeight_def (z : ℝ) : costWeight z = Real.sqrt (1 - z ^ 2) := by rfl

theorem weightedCostDistSq_def (φ : ℝ → ℝ) (α : ℝ) :
    weightedCostDistSq φ α = ∫ z in (0 : ℝ)..1, costWeight z * (α * φ z - costC3 z) ^ 2 := by
  rfl

theorem optimalCostScale_def (φ : ℝ → ℝ) :
    optimalCostScale φ =
      (∫ z in (0 : ℝ)..1, costWeight z * φ z * costC3 z) /
        (∫ z in (0 : ℝ)..1, costWeight z * (φ z) ^ 2) := by
  rfl

@[simp, grind =] theorem costWeight_zero : costWeight 0 = 1 := by simp [costWeight]
@[simp, grind =] theorem costWeight_one : costWeight 1 = 0 := by simp [costWeight]

theorem costWeight_nonneg (z : ℝ) : 0 ≤ costWeight z := Real.sqrt_nonneg _

theorem costWeight_pos_of_mem_Ioo {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : 0 < costWeight z :=
  Real.sqrt_pos.mpr (by nlinarith [hz.1, hz.2])

/-! #### Endpoint Decay and Interval Integrability across $z = 1$ -/

private def HasWeightedL2Decay (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Ico (0 : ℝ) 1) ∧
    Tendsto (fun z : ℝ => (1 - z) ^ (1 / 4 : ℝ) * φ z) (𝓝[<] 1) (𝓝 0)

private lemma tendsto_rpow_quarter_mul_log_nhdsLT_one :
    Tendsto (fun z : ℝ => (1 - z) ^ (1 / 4 : ℝ) * Real.log (1 - z)) (𝓝[<] 1) (𝓝 0) := by
  have hlog :=
    (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_one_sub_nhdsLT_one
  exact hlog.congr fun z => by simp [Function.comp_apply, mul_comm]

private lemma tendsto_rpow_quarter_nhdsLT_one :
    Tendsto (fun z : ℝ => (1 - z) ^ (1 / 4 : ℝ)) (𝓝[<] 1) (𝓝 0) := by
  have hcont : Continuous fun z : ℝ => (1 - z) ^ (1 / 4 : ℝ) :=
    (continuous_const.sub continuous_id).rpow_const fun _ => Or.inr (by norm_num)
  have h0 : 𝓝 (0 : ℝ) = 𝓝 (((1 : ℝ) - 1) ^ (1 / 4 : ℝ)) := by norm_num
  rw [h0]
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma hasWeightedL2Decay_costC1 : HasWeightedL2Decay costC1 := by
  refine ⟨contDiffOn_costC1.continuousOn.mono fun u hu => ⟨by linarith [hu.1], hu.2⟩, ?_⟩
  have h1 : Tendsto (fun z : ℝ => (1 - z) ^ (1 / 4 : ℝ) * (-Real.log (1 + z)))
      (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℝ => -Real.log (1 + z)) 1 :=
      (continuousAt_const.add continuousAt_id |>.log (by norm_num)).neg
    simpa using tendsto_rpow_quarter_nhdsLT_one.mul (hc.tendsto.mono_left nhdsWithin_le_nhds)
  have h2 : Tendsto (fun z : ℝ => (1 - z) ^ (1 / 4 : ℝ) * (-Real.log (1 - z)))
      (𝓝[<] 1) (𝓝 0) := by
    simpa [mul_neg] using tendsto_rpow_quarter_mul_log_nhdsLT_one.neg
  have hsum : Tendsto (fun z : ℝ => (1 - z) ^ (1 / 4 : ℝ) * (-Real.log (1 + z)) +
      (1 - z) ^ (1 / 4 : ℝ) * (-Real.log (1 - z))) (𝓝[<] 1) (𝓝 0) := by
    simpa using h1.add h2
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
  have hp1 : 0 < 1 + z := by linarith [hz.1]
  have hp2 : 0 < 1 - z := sub_pos.mpr hz.2
  have hfac : 1 - z ^ 2 = (1 + z) * (1 - z) := by ring
  rw [costC1_def, hfac, Real.log_mul hp1.ne' hp2.ne']
  ring

private lemma hasWeightedL2Decay_costC2 : HasWeightedL2Decay costC2 := by
  refine ⟨contDiffOn_costC2.continuousOn.mono fun _ hu => hu.2, ?_⟩
  have hneg : Tendsto (fun z : ℝ => -z) (𝓝[<] 1) (𝓝 (-1)) :=
    continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun z : ℝ => (-z) * ((1 - z) ^ (1 / 4 : ℝ) * Real.log (1 - z)))
      (𝓝[<] 1) (𝓝 0) := by
    simpa using hneg.mul tendsto_rpow_quarter_mul_log_nhdsLT_one
  exact hmul.congr fun z => by simp [costC2_def]; ring

private lemma hasWeightedL2Decay_costC3 : HasWeightedL2Decay costC3 := by
  refine ⟨contDiffOn_costC3.continuousOn.mono fun _ hu => hu.2, ?_⟩
  have hneg : Tendsto (fun z : ℝ => (1 - z) ^ (1 / 4 : ℝ) * (-z)) (𝓝[<] 1) (𝓝 0) := by
    simpa using tendsto_rpow_quarter_nhdsLT_one.mul
      (continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hlog : Tendsto (fun z : ℝ => (1 - z) ^ (1 / 4 : ℝ) * (-Real.log (1 - z)))
      (𝓝[<] 1) (𝓝 0) := by
    simpa [mul_neg] using tendsto_rpow_quarter_mul_log_nhdsLT_one.neg
  have hsum : Tendsto (fun z : ℝ => (1 - z) ^ (1 / 4 : ℝ) * (-z) +
      (1 - z) ^ (1 / 4 : ℝ) * (-Real.log (1 - z))) (𝓝[<] 1) (𝓝 0) := by
    simpa using hneg.add hlog
  exact hsum.congr fun z => by simp [costC3_def]; ring

private lemma hasWeightedL2Decay_costC4 : HasWeightedL2Decay costC4 := by
  refine ⟨(contDiffOn_costC4 _).continuousOn, ?_⟩
  have hc : Continuous costC4 := continuous_pow 2
  have hlim : Tendsto costC4 (𝓝[<] 1) (𝓝 (costC4 1)) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa using tendsto_rpow_quarter_nhdsLT_one.mul hlim

private lemma continuousOn_costWeight_mul_mul {φ ψ : ℝ → ℝ}
    (hφ : HasWeightedL2Decay φ) (hψ : HasWeightedL2Decay ψ) :
    ContinuousOn (fun z => costWeight z * φ z * ψ z) (Icc (0 : ℝ) 1) := by
  have hContW : Continuous costWeight := (continuous_const.sub (continuous_pow 2)).sqrt
  intro z hz
  rcases hz.2.lt_or_eq with hz_lt | rfl
  · have hIco : z ∈ Ico (0 : ℝ) 1 := ⟨hz.1, hz_lt⟩
    have hOnIco : ContinuousOn (fun x => costWeight x * φ x * ψ x) (Ico (0 : ℝ) 1) :=
      (hContW.continuousOn.mul hφ.1).mul hψ.1
    have hEq : Icc (0 : ℝ) 1 ∩ Iio 1 = Ico (0 : ℝ) 1 :=
      ext fun x => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩
    exact (continuousWithinAt_inter (Iio_mem_nhds hz_lt)).mp (hEq.symm ▸ hOnIco z hIco)
  · have hval1 : costWeight 1 * φ 1 * ψ 1 = 0 := by simp
    have hlimLT : Tendsto (fun x => costWeight x * φ x * ψ x) (𝓝[<] 1) (𝓝 0) := by
      have hsqrt : Tendsto (fun x : ℝ => Real.sqrt (1 + x)) (𝓝[<] 1) (𝓝 (Real.sqrt 2)) := by
        have hc : Continuous fun x : ℝ => Real.sqrt (1 + x) :=
          (continuous_const.add continuous_id).sqrt
        have h2 : 𝓝 (Real.sqrt 2) = 𝓝 (Real.sqrt (1 + (1 : ℝ))) := by norm_num
        rw [h2]
        exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hprod : Tendsto (fun x : ℝ => Real.sqrt (1 + x) *
          ((1 - x) ^ (1 / 4 : ℝ) * φ x) * ((1 - x) ^ (1 / 4 : ℝ) * ψ x)) (𝓝[<] 1) (𝓝 0) := by
        simpa using (hsqrt.mul hφ.2).mul hψ.2
      refine hprod.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      have hp1 : 0 ≤ 1 + x := by linarith [hx.1]
      have hp2 : 0 ≤ 1 - x := (sub_pos.mpr hx.2).le
      have hfac : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
      have hrpow : ((1 - x) ^ (1 / 4 : ℝ)) * ((1 - x) ^ (1 / 4 : ℝ)) = Real.sqrt (1 - x) := by
        rw [← Real.rpow_add_of_nonneg hp2 (by norm_num) (by norm_num),
          show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
      calc
        Real.sqrt (1 + x) * ((1 - x) ^ (1 / 4 : ℝ) * φ x) * ((1 - x) ^ (1 / 4 : ℝ) * ψ x)
            = Real.sqrt (1 + x) * (((1 - x) ^ (1 / 4 : ℝ)) * ((1 - x) ^ (1 / 4 : ℝ))) *
                φ x * ψ x := by ring
        _ = Real.sqrt (1 + x) * Real.sqrt (1 - x) * φ x * ψ x := by rw [hrpow]
        _ = costWeight x * φ x * ψ x := by rw [costWeight_def, hfac, Real.sqrt_mul hp1]
    have hIicSet : Iic (1 : ℝ) = Iio 1 ∪ {1} :=
      ext fun x => ⟨fun h => h.lt_or_eq.imp id id,
        fun h => h.elim le_of_lt fun hx => hx.le⟩
    have hIic : ContinuousWithinAt (fun x => costWeight x * φ x * ψ x) (Iic 1) 1 := by
      rw [ContinuousWithinAt, hval1, hIicSet, nhdsWithin_union, nhdsWithin_singleton, tendsto_sup]
      exact ⟨hlimLT, by simpa [hval1] using tendsto_pure_nhds (fun x => costWeight x * φ x * ψ x) 1⟩
    exact hIic.mono Icc_subset_Iic_self

private lemma intervalIntegrable_sq_of_decay {φ : ℝ → ℝ} (hφ : HasWeightedL2Decay φ) :
    IntervalIntegrable (fun z => costWeight z * (φ z) ^ 2) volume 0 1 := by
  have hCont := continuousOn_costWeight_mul_mul hφ hφ
  have hEq : (fun z => costWeight z * (φ z) ^ 2) = fun z => costWeight z * φ z * φ z := by
    ext z; ring
  rw [hEq]
  exact hCont.intervalIntegrable_of_Icc zero_le_one

private lemma intervalIntegrable_mul_costC3_of_decay {φ : ℝ → ℝ} (hφ : HasWeightedL2Decay φ) :
    IntervalIntegrable (fun z => costWeight z * φ z * costC3 z) volume 0 1 :=
  (continuousOn_costWeight_mul_mul hφ hasWeightedL2Decay_costC3).intervalIntegrable_of_Icc
    zero_le_one

theorem intervalIntegrable_costWeight_mul_sq_costC1 :
    IntervalIntegrable (fun z => costWeight z * (costC1 z) ^ 2) volume 0 1 :=
  intervalIntegrable_sq_of_decay hasWeightedL2Decay_costC1

theorem intervalIntegrable_costWeight_mul_sq_costC2 :
    IntervalIntegrable (fun z => costWeight z * (costC2 z) ^ 2) volume 0 1 :=
  intervalIntegrable_sq_of_decay hasWeightedL2Decay_costC2

theorem intervalIntegrable_costWeight_mul_sq_costC3 :
    IntervalIntegrable (fun z => costWeight z * (costC3 z) ^ 2) volume 0 1 :=
  intervalIntegrable_sq_of_decay hasWeightedL2Decay_costC3

theorem intervalIntegrable_costWeight_mul_sq_costC4 :
    IntervalIntegrable (fun z => costWeight z * (costC4 z) ^ 2) volume 0 1 :=
  intervalIntegrable_sq_of_decay hasWeightedL2Decay_costC4

theorem intervalIntegrable_costWeight_mul_costC1_mul_costC3 :
    IntervalIntegrable (fun z => costWeight z * costC1 z * costC3 z) volume 0 1 :=
  intervalIntegrable_mul_costC3_of_decay hasWeightedL2Decay_costC1

theorem intervalIntegrable_costWeight_mul_costC2_mul_costC3 :
    IntervalIntegrable (fun z => costWeight z * costC2 z * costC3 z) volume 0 1 :=
  intervalIntegrable_mul_costC3_of_decay hasWeightedL2Decay_costC2

theorem intervalIntegrable_costWeight_mul_costC3_mul_costC3 :
    IntervalIntegrable (fun z => costWeight z * costC3 z * costC3 z) volume 0 1 :=
  intervalIntegrable_mul_costC3_of_decay hasWeightedL2Decay_costC3

theorem intervalIntegrable_costWeight_mul_costC4_mul_costC3 :
    IntervalIntegrable (fun z => costWeight z * costC4 z * costC3 z) volume 0 1 :=
  intervalIntegrable_mul_costC3_of_decay hasWeightedL2Decay_costC4

/-! #### Positivity and Global Uniqueness of the Weighted $L^2$ Minimizer -/

/-- Exact quadratic decomposition and unique global minimizer of `weightedCostDistSq φ` for any
integrable basis cost $\varphi$ strictly positive on $(0, 1)$. -/
theorem weightedCostDistSq_calibration_of_pos_on {φ : ℝ → ℝ}
    (hIntSq : IntervalIntegrable (fun z => costWeight z * (φ z) ^ 2) volume 0 1)
    (hIntCross : IntervalIntegrable (fun z => costWeight z * φ z * costC3 z) volume 0 1)
    (hPos : ∀ z ∈ Ioo (0 : ℝ) 1, 0 < φ z) :
    0 < optimalCostScale φ ∧
      (∀ α : ℝ,
        weightedCostDistSq φ α - weightedCostDistSq φ (optimalCostScale φ) =
          (∫ z in (0 : ℝ)..1, costWeight z * (φ z) ^ 2) * (α - optimalCostScale φ) ^ 2) ∧
      ∀ α : ℝ,
        (∀ β : ℝ, weightedCostDistSq φ α ≤ weightedCostDistSq φ β) ↔
          α = optimalCostScale φ := by
  set A := ∫ z in (0 : ℝ)..1, costWeight z * (φ z) ^ 2
  set B := ∫ z in (0 : ℝ)..1, costWeight z * φ z * costC3 z
  set C := ∫ z in (0 : ℝ)..1, costWeight z * (costC3 z) ^ 2
  have hA_pos : 0 < A :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hIntSq
      (fun z hz => mul_pos (costWeight_pos_of_mem_Ioo hz) (sq_pos_of_pos (hPos z hz))) zero_lt_one
  have hB_pos : 0 < B :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hIntCross
      (fun z hz => mul_pos (mul_pos (costWeight_pos_of_mem_Ioo hz) (hPos z hz))
        (isBarrierCost_costC3.isNonnegMarginalBarrierCost.pos_of_mem_Ioo hz)) zero_lt_one
  have hQuad : ∀ α : ℝ, weightedCostDistSq φ α = A * α ^ 2 - 2 * α * B + C := by
    intro α
    have hTerm1 := hIntSq.const_mul (α ^ 2)
    have hTerm2 := hIntCross.const_mul (2 * α)
    have hExpand : (fun z => costWeight z * (α * φ z - costC3 z) ^ 2) =
        fun z => (α ^ 2 * (costWeight z * (φ z) ^ 2) -
          (2 * α) * (costWeight z * φ z * costC3 z)) + costWeight z * (costC3 z) ^ 2 := by
      ext z; ring
    rw [weightedCostDistSq_def, hExpand,
      intervalIntegral.integral_add (hTerm1.sub hTerm2) intervalIntegrable_costWeight_mul_sq_costC3,
      intervalIntegral.integral_sub hTerm1 hTerm2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    dsimp [A, B, C]; ring
  have hDiff : ∀ α : ℝ,
      weightedCostDistSq φ α - weightedCostDistSq φ (optimalCostScale φ) =
        A * (α - optimalCostScale φ) ^ 2 := by
    intro α
    rw [hQuad α, hQuad (optimalCostScale φ), optimalCostScale_def]
    change (A * α ^ 2 - 2 * α * B + C) - (A * (B / A) ^ 2 - 2 * (B / A) * B + C) =
      A * (α - B / A) ^ 2
    field_simp [hA_pos.ne']; ring
  refine ⟨div_pos hB_pos hA_pos, hDiff, fun α => ?_⟩
  constructor
  · intro hmin
    have hnonpos : A * (α - optimalCostScale φ) ^ 2 ≤ 0 := by
      linarith [hmin (optimalCostScale φ), hDiff α]
    have hsq0 : (α - optimalCostScale φ) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hnonpos hA_pos
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
  · rintro rfl β
    linarith [mul_nonneg hA_pos.le (sq_nonneg (β - optimalCostScale φ)), hDiff β]

theorem optimalCostScale_costC1_pos : 0 < optimalCostScale costC1 :=
  (weightedCostDistSq_calibration_of_pos_on intervalIntegrable_costWeight_mul_sq_costC1
    intervalIntegrable_costWeight_mul_costC1_mul_costC3 fun _ hz =>
      isBarrierCost_costC1.isNonnegMarginalBarrierCost.pos_of_mem_Ioo hz).1

theorem weightedCostDistSq_uniqueMin_costC1 {α : ℝ} :
    (∀ β : ℝ, weightedCostDistSq costC1 α ≤ weightedCostDistSq costC1 β) ↔
      α = optimalCostScale costC1 :=
  (weightedCostDistSq_calibration_of_pos_on intervalIntegrable_costWeight_mul_sq_costC1
    intervalIntegrable_costWeight_mul_costC1_mul_costC3 fun _ hz =>
      isBarrierCost_costC1.isNonnegMarginalBarrierCost.pos_of_mem_Ioo hz).2.2 α

theorem optimalCostScale_costC2_pos : 0 < optimalCostScale costC2 :=
  (weightedCostDistSq_calibration_of_pos_on intervalIntegrable_costWeight_mul_sq_costC2
    intervalIntegrable_costWeight_mul_costC2_mul_costC3 fun _ hz =>
      isBarrierCost_costC2.isNonnegMarginalBarrierCost.pos_of_mem_Ioo hz).1

theorem weightedCostDistSq_uniqueMin_costC2 {α : ℝ} :
    (∀ β : ℝ, weightedCostDistSq costC2 α ≤ weightedCostDistSq costC2 β) ↔
      α = optimalCostScale costC2 :=
  (weightedCostDistSq_calibration_of_pos_on intervalIntegrable_costWeight_mul_sq_costC2
    intervalIntegrable_costWeight_mul_costC2_mul_costC3 fun _ hz =>
      isBarrierCost_costC2.isNonnegMarginalBarrierCost.pos_of_mem_Ioo hz).2.2 α

theorem optimalCostScale_costC4_pos : 0 < optimalCostScale costC4 :=
  (weightedCostDistSq_calibration_of_pos_on intervalIntegrable_costWeight_mul_sq_costC4
    intervalIntegrable_costWeight_mul_costC4_mul_costC3 fun _ hz => sq_pos_of_pos hz.1).1

theorem weightedCostDistSq_uniqueMin_costC4 {α : ℝ} :
    (∀ β : ℝ, weightedCostDistSq costC4 α ≤ weightedCostDistSq costC4 β) ↔
      α = optimalCostScale costC4 :=
  (weightedCostDistSq_calibration_of_pos_on intervalIntegrable_costWeight_mul_sq_costC4
    intervalIntegrable_costWeight_mul_costC4_mul_costC3 fun _ hz => sq_pos_of_pos hz.1).2.2 α

@[simp, grind =]
theorem optimalCostScale_costC3 : optimalCostScale costC3 = 1 := by
  have hpos : 0 < ∫ z in (0 : ℝ)..1, costWeight z * (costC3 z) ^ 2 :=
    intervalIntegral.intervalIntegral_pos_of_pos_on intervalIntegrable_costWeight_mul_sq_costC3
      (fun z hz => mul_pos (costWeight_pos_of_mem_Ioo hz)
        (sq_pos_of_pos (isBarrierCost_costC3.isNonnegMarginalBarrierCost.pos_of_mem_Ioo hz)))
      zero_lt_one
  have hEq : (fun z => costWeight z * costC3 z * costC3 z) =
      fun z => costWeight z * (costC3 z) ^ 2 := by ext z; ring
  rw [optimalCostScale_def, hEq, div_self hpos.ne']

/-! #### Midrange Dominance of Calibrated Quadratic Cost $c_4$ over $c_1, c_2, c_3$ -/

private lemma convexOn_neg_log_one_sub :
    ConvexOn ℝ (Ico (0 : ℝ) 1) (fun s => -Real.log (1 - s)) := by
  have hEq : (fun s : ℝ => -Real.log (1 - s)) = fun s => costC3 s + s := by
    ext s; simp [costC3_def]
  rw [hEq]
  exact isBarrierCost_costC3.isNonnegMarginalBarrierCost.convexOn_Ico.add
    (convexOn_id (convex_Ico 0 1))

private lemma sqrt_lt_one_of_lt_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) : Real.sqrt s < 1 := by
  simpa using Real.sqrt_lt_sqrt hs0 hs1

private lemma convexOn_costC3_sqrt :
    ConvexOn ℝ (Ico (0 : ℝ) 1) (fun s => costC3 (Real.sqrt s)) := by
  have hMapIco : MapsTo Real.sqrt (Ico (0 : ℝ) 1) (Ico (0 : ℝ) 1) :=
    fun s hs => ⟨Real.sqrt_nonneg s, sqrt_lt_one_of_lt_one hs.1 hs.2⟩
  have hCont : ContinuousOn (fun s => costC3 (Real.sqrt s)) (Ico (0 : ℝ) 1) :=
    (contDiffOn_costC3.continuousOn.mono fun (_ : ℝ) (hu : _ ∈ Ico (0 : ℝ) 1) => hu.2).comp
      Real.continuous_sqrt.continuousOn hMapIco
  have hDeriv : ∀ s ∈ Ioo (0 : ℝ) 1,
      deriv (fun x => costC3 (Real.sqrt x)) s = 1 / (2 * (1 - Real.sqrt s)) := by
    intro s hs
    have hsqrt_lt : Real.sqrt s < 1 := sqrt_lt_one_of_lt_one hs.1.le hs.2
    have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs.1
    have hpos : 0 < 1 - Real.sqrt s := sub_pos.mpr hsqrt_lt
    have hd1 := hasDerivAt_costC3 hsqrt_lt
    have hd2 := Real.hasDerivAt_sqrt hs.1.ne'
    exact ((hd1.comp s hd2).congr_deriv (by field_simp [hsqrt_pos.ne', hpos.ne'])).deriv
  have hStrict :
      StrictMonoOn (deriv fun x => costC3 (Real.sqrt x)) (interior (Ico (0 : ℝ) 1)) := by
    rw [interior_Ico]
    intro s₁ hs₁ s₂ hs₂ hlt
    rw [hDeriv s₁ hs₁, hDeriv s₂ hs₂]
    have hrt_lt : Real.sqrt s₁ < Real.sqrt s₂ := Real.sqrt_lt_sqrt hs₁.1.le hlt
    have hp2 : 0 < 2 * (1 - Real.sqrt s₂) := by
      have := sqrt_lt_one_of_lt_one hs₂.1.le hs₂.2
      linarith
    exact one_div_lt_one_div_of_lt hp2 (by linarith)
  exact (hStrict.strictConvexOn_of_deriv (convex_Ico 0 1) hCont).convexOn

private lemma log_five_div_three_lt : Real.log (5 / 3 : ℝ) < 52 / 100 := by
  have h5 := Real.log_five_lt_d9
  have h3 := Real.log_three_gt_d9
  rw [Real.log_div (by norm_num) (by norm_num)]
  linarith

/-- On $(0, 4/5]$, the calibrated cost `scaledCostC1` is strictly smaller than `scaledCostC4`. -/
theorem scaledCostC1_lt_scaledCostC4_of_mem_Ioc {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) (4 / 5)) :
    scaledCostC1 u < scaledCostC4 u := by
  have hu_pos : 0 < u := hu.1
  have hu2_pos : 0 < u ^ 2 := sq_pos_of_pos hu_pos
  have hu2_le : u ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := sq_le_sq' (by linarith) hu.2
  have hsec := convexOn_neg_log_one_sub.secant_mono (a := 0) (x := u ^ 2) (y := (4 / 5 : ℝ) ^ 2)
    (by norm_num) ⟨hu2_pos.le, by nlinarith [hu.2]⟩ (by norm_num)
    hu2_pos.ne' (by norm_num) hu2_le
  simp only [sub_zero, Real.log_one, neg_zero] at hsec
  have hlog45 : -Real.log (1 - (4 / 5 : ℝ) ^ 2) = 2 * Real.log (5 / 3 : ℝ) := by
    have h1 : (1 : ℝ) - (4 / 5 : ℝ) ^ 2 = ((5 / 3 : ℝ) ^ 2)⁻¹ := by norm_num
    rw [h1, Real.log_inv, neg_neg, Real.log_pow]
    ring
  have hval45 : -Real.log (1 - (4 / 5 : ℝ) ^ 2) / (4 / 5 : ℝ) ^ 2 < 65 / 40 := by
    rw [hlog45, show (4 / 5 : ℝ) ^ 2 = 16 / 25 by norm_num]
    linarith [log_five_div_three_lt]
  have hdiv : costC1 u / u ^ 2 < 65 / 40 :=
    lt_of_le_of_lt (by simpa [costC1_def] using hsec) hval45
  have hcu : costC1 u < 65 / 40 * u ^ 2 := (div_lt_iff₀ hu2_pos).mp hdiv
  rw [scaledCostC1_def, scaledCostC4_def, costC4_def]
  nlinarith

/-- On $(0, 4/5]$, the calibrated cost `scaledCostC2` is strictly smaller than `scaledCostC4`. -/
theorem scaledCostC2_lt_scaledCostC4_of_mem_Ioc {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) (4 / 5)) :
    scaledCostC2 u < scaledCostC4 u := by
  have hu_pos : 0 < u := hu.1
  have hu2_pos : 0 < u ^ 2 := sq_pos_of_pos hu_pos
  have hsec := convexOn_neg_log_one_sub.secant_mono (a := 0) (x := u) (y := (4 / 5 : ℝ))
    (by norm_num) ⟨hu_pos.le, by linarith [hu.2]⟩ (by norm_num)
    hu_pos.ne' (by norm_num) hu.2
  simp only [sub_zero, Real.log_one, neg_zero] at hsec
  have hlog45 : -Real.log (1 - (4 / 5 : ℝ)) = Real.log 5 := by
    rw [show (1 : ℝ) - 4 / 5 = (5 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  have hval45 : -Real.log (1 - (4 / 5 : ℝ)) / (4 / 5 : ℝ) < 202 / 100 := by
    rw [hlog45]
    linarith [Real.log_five_lt_d9]
  have hquot : costC2 u / u ^ 2 = -Real.log (1 - u) / u := by
    rw [costC2_def]; field_simp [hu_pos.ne']
  have hcu : costC2 u < 202 / 100 * u ^ 2 :=
    (div_lt_iff₀ hu2_pos).mp (hquot ▸ lt_of_le_of_lt hsec hval45)
  rw [scaledCostC2_def, scaledCostC4_def, costC4_def]
  nlinarith

/-- On $(0, 4/5]$, the calibrated cost `scaledCostC3` is strictly smaller than `scaledCostC4`. -/
theorem scaledCostC3_lt_scaledCostC4_of_mem_Ioc {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) (4 / 5)) :
    scaledCostC3 u < scaledCostC4 u := by
  have hu_pos : 0 < u := hu.1
  have hu2_pos : 0 < u ^ 2 := sq_pos_of_pos hu_pos
  have hu2_le : u ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := sq_le_sq' (by linarith) hu.2
  have hsec := convexOn_costC3_sqrt.secant_mono (a := 0) (x := u ^ 2) (y := (4 / 5 : ℝ) ^ 2)
    (by norm_num) ⟨hu2_pos.le, by nlinarith [hu.2]⟩ (by norm_num)
    hu2_pos.ne' (by norm_num) hu2_le
  simp only [sub_zero, Real.sqrt_zero, costC3_zero] at hsec
  rw [Real.sqrt_sq hu_pos.le, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)] at hsec
  have hc3_45 : costC3 (4 / 5 : ℝ) = Real.log 5 - 4 / 5 := by
    rw [costC3_def, show (1 : ℝ) - 4 / 5 = (5 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  have hval45 : costC3 (4 / 5 : ℝ) / (4 / 5 : ℝ) ^ 2 < 127 / 100 := by
    rw [hc3_45, show (4 / 5 : ℝ) ^ 2 = 16 / 25 by norm_num]
    linarith [Real.log_five_lt_d9]
  have hcu : costC3 u < 127 / 100 * u ^ 2 :=
    (div_lt_iff₀ hu2_pos).mp (lt_of_le_of_lt hsec hval45)
  rw [scaledCostC3_def, scaledCostC4_def, costC4_def]
  nlinarith

/-- On the midrange interval $[0.2, 0.8] = [1/5, 4/5]$, `scaledCostC1 u < scaledCostC4 u`. -/
theorem scaledCostC1_lt_scaledCostC4 {u : ℝ} (hu : u ∈ Icc (1 / 5 : ℝ) (4 / 5)) :
    scaledCostC1 u < scaledCostC4 u :=
  scaledCostC1_lt_scaledCostC4_of_mem_Ioc ⟨by linarith [hu.1], hu.2⟩

/-- On the midrange interval $[0.2, 0.8] = [1/5, 4/5]$, `scaledCostC2 u < scaledCostC4 u`. -/
theorem scaledCostC2_lt_scaledCostC4 {u : ℝ} (hu : u ∈ Icc (1 / 5 : ℝ) (4 / 5)) :
    scaledCostC2 u < scaledCostC4 u :=
  scaledCostC2_lt_scaledCostC4_of_mem_Ioc ⟨by linarith [hu.1], hu.2⟩

/-- On the midrange interval $[0.2, 0.8] = [1/5, 4/5]$, `scaledCostC3 u < scaledCostC4 u`. -/
theorem scaledCostC3_lt_scaledCostC4 {u : ℝ} (hu : u ∈ Icc (1 / 5 : ℝ) (4 / 5)) :
    scaledCostC3 u < scaledCostC4 u :=
  scaledCostC3_lt_scaledCostC4_of_mem_Ioc ⟨by linarith [hu.1], hu.2⟩

end Papers.arxiv_2311_05738
