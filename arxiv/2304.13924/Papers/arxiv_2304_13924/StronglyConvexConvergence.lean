module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxuan Liu, Zhihai Zhang, "Solving
   Data-Driven Newsvendor Pricing Problems with Decision-Dependent Effect", arXiv:2304.13924
   (v1), https://arxiv.org/abs/2304.13924. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13924.NewsvendorModel
public import Papers.arxiv_2304_13924.WassersteinSensitivity
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import PaperLib.Optimization.Performative.Stability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strongly Convex Convergence, Performative Stable Points, and Price-Adjustment Model

This module formalizes the strongly convex convergence analysis of Approximate Gradient Descent
(AGD) under `ε`-sensitive decision-dependent distributions, including performative stable points
(reusing canonical `Performative.IsPerformativeStableOn`), self-contained proofs of the
Mendler-Dünner et al. (2020) Proposition 2.3 expected-gradient bounds, repaired distance bounds to
stable points (`theo::strconv-dist-stable`), a self-contained proof of the Perdomo et al. (2020)
Theorem 4.3 stable-to-optimal distance bound (`lem::stable-opt-distance`), the combined optimality
distance bound (`coro::dist-opt`), and the repaired convergence guarantee for the price-adjustment
cost newsvendor model (`coro::price-adj-converge`).

## Main declarations

- `expectedGrad`, `IsStablePoint`, `expectedGrad_eq_zero_of_isStablePoint_univ`,
  `inner_expectedGrad_nonneg_of_isStablePoint`: performative stable points (`eq::stable-point`,
  reusing `Performative.IsPerformativeStableOn`) and their first-order optimality conditions.
- `inner_expectedGrad_sub_ge`, `norm_expectedGrad_le`, `norm_expectedGrad_sq_le`,
  `norm_expectedGrad_sq_le_unified`: self-contained Mendler-Dünner et al. (2020) Proposition 2.3
  coercivity and quadratic growth bounds for the expected gradient.
- `strconv_dist_stable_projected`, `strconv_dist_stable_general`, `strconv_dist_stable`,
  `strconv_dist_stable_asymp`: repaired contraction bounds to a performative stable point
  (`theo::strconv-dist-stable`).
- `stable_opt_distance`: self-contained proof of `‖xStar - xPS‖ ≤ 2 * L_v * ε / γ`
  (`lem::stable-opt-distance`, Perdomo et al. 2020 Theorem 4.3).
- `dist_opt_bound_general`, `dist_opt_bound`: triangle-inequality optimality distance bounds
  (`coro::dist-opt`).
- `price_adj_convergence`, `price_adj_convergence_unified`: repaired convergence bounds for the
  price-adjustment cost newsvendor model (`coro::price-adj-converge`).

## Source correspondence

Formalizes `eq::stable-point` (`analysis.tex:174-182`), `assum::conv-lip-grad`
(`analysis.tex:185-191`), Theorem `theo::strconv-dist-stable` (`analysis.tex:235-261`,
`appendix.tex:448-542`), Lemma `lem::stable-opt-distance` (`analysis.tex:271-277`), Corollary
`coro::dist-opt` (`analysis.tex:281-287`, `appendix.tex:458-460`), and Corollary
`coro::price-adj-converge` (`analysis.tex:289-298`, `appendix.tex:544-546`) of `arXiv:2304.13924v1`.

## Formalization notes

In `theo::strconv-dist-stable` (`analysis.tex:235-261`, `appendix.tex:448-542`), the condition
`A ≥ 2 * B` and quadratic step equation `4 * B ^ 2 * η ^ 2 - 2 * A * η + 1 = 0` are unsatisfiable
on any nontrivial space because `γ ≤ L_x` forces `A ≤ B` (and Case 2 `1 - 2 * η * A + 2 * η ^ 2 *
B ^ 2 ≤ 0` cannot occur); the contraction bound is repaired via the triangle inequality under
`0 < A` and `0 < η < A / B ^ 2`, with initial distance `‖x 0 - xPS‖`. In
`coro::price-adj-converge` (`analysis.tex:289-298`, `appendix.tex:544-546`), the constants are
repaired to sharp strong convexity `2 * γ`, gradient Lipschitz constants `(L_x, L_g) = (2 * γ, 1)`
(or unified `max (2 * γ) 1`), and demand Lipschitz constant `pStar - s`.
-/

public section

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2304_13924

/-! ### 1. Performative Stable Points (`eq::stable-point`) -/

section StablePoint

/-- Expected gradient `E_{v ∼ D(x)}[gradL(x, v)]` under the decision-dependent distribution
`D x`. -/
noncomputable def expectedGrad {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace V] (D : E → Measure V) (gradL : E → V → E) (x : E) : E :=
  ∫ v, gradL x v ∂(D x)

/-- Definitional unfolding of `expectedGrad`. -/
lemma expectedGrad_def {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace V] (D : E → Measure V) (gradL : E → V → E) :
    expectedGrad D gradL = fun x ↦ ∫ v, gradL x v ∂(D x) := by rfl

@[simp]
lemma expectedGrad_apply {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace V] (D : E → Measure V) (gradL : E → V → E) (x : E) :
    expectedGrad D gradL x = ∫ v, gradL x v ∂(D x) := by rfl

/-- Performative stable point (`eq::stable-point`): `xPS ∈ X` minimizes the expected loss
`x ↦ ∫ v, l x v ∂(D xPS)` over `X` with the distribution frozen at `D xPS`, reusing canonical
`Performative.IsPerformativeStableOn`. -/
abbrev IsStablePoint {E V : Type*} [MeasurableSpace V]
    (D : E → Measure V) (l : E → V → ℝ) (X : Set E) (xPS : E) : Prop :=
  Performative.IsPerformativeStableOn X D l xPS

/-- Definitional unfolding of `IsStablePoint`. -/
lemma isStablePoint_def {E V : Type*} [MeasurableSpace V]
    (D : E → Measure V) (l : E → V → ℝ) (X : Set E) (xPS : E) :
    IsStablePoint D l X xPS =
      (xPS ∈ X ∧ IsMinOn (fun x ↦ ∫ v, l x v ∂(D xPS)) X xPS) := by
  simp only [IsStablePoint, Performative.isPerformativeStableOn_iff,
    Performative.decoupledRisk_apply]

/-- Unfolding equivalence for `IsStablePoint`. -/
lemma isStablePoint_iff {E V : Type*} [MeasurableSpace V]
    {D : E → Measure V} {l : E → V → ℝ} {X : Set E} {xPS : E} :
    IsStablePoint D l X xPS ↔
      xPS ∈ X ∧ IsMinOn (fun x ↦ ∫ v, l x v ∂(D xPS)) X xPS := by
  simp only [IsStablePoint, Performative.isPerformativeStableOn_iff,
    Performative.decoupledRisk_apply]

/-- Unconstrained first-order optimality at a performative stable point: if `xPS` is a stable
point on `Set.univ` and `x ↦ ∫ v, l x v ∂(D xPS)` has gradient `g xPS` at `xPS`, then
`g xPS = 0`. -/
theorem expectedGrad_eq_zero_of_isStablePoint_univ
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace V]
    {D : E → Measure V} {l : E → V → ℝ} {g : E → E} {xPS : E}
    (hPS : IsStablePoint D l Set.univ xPS)
    (hdiff : HasFDerivAt (fun x ↦ ∫ v, l x v ∂(D xPS)) (innerSL ℝ (g xPS)) xPS) :
    g xPS = 0 := by
  let φ : ℝ → ℝ := fun t ↦ ∫ v, l (xPS + t • g xPS) v ∂(D xPS)
  have hmin := (isStablePoint_iff.mp hPS).2
  have hloc : IsLocalMin φ 0 :=
    Filter.Eventually.of_forall fun t ↦ by simpa [φ] using hmin (mem_univ (xPS + t • g xPS))
  have hpath : HasDerivAt (fun t : ℝ ↦ xPS + t • g xPS) (g xPS) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (g xPS)).const_add xPS
  have hd : HasDerivAt φ (‖g xPS‖ ^ 2) 0 := by
    have hf0 : HasFDerivAt (fun x ↦ ∫ v, l x v ∂(D xPS)) (innerSL ℝ (g xPS))
        (xPS + (0 : ℝ) • g xPS) := by
      simpa only [zero_smul, add_zero] using hdiff
    have hcomp := hf0.comp_hasDerivAt (0 : ℝ) hpath
    simpa [φ, Function.comp_def, real_inner_self_eq_norm_sq] using hcomp
  have hsq : ‖g xPS‖ ^ 2 = 0 := hloc.hasDerivAt_eq_zero hd
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Constrained first-order variational inequality at a performative stable point on a convex
feasible set `X`: `0 ≤ ⟪g xPS, x - xPS⟫_ℝ` for all `x ∈ X`. -/
theorem inner_expectedGrad_nonneg_of_isStablePoint
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace V]
    {D : E → Measure V} {l : E → V → ℝ} {g : E → E} {X : Set E} {xPS x : E}
    (hX : Convex ℝ X) (hPS : IsStablePoint D l X xPS)
    (hdiff : HasFDerivAt (fun u ↦ ∫ v, l u v ∂(D xPS)) (innerSL ℝ (g xPS)) xPS)
    (hx : x ∈ X) :
    0 ≤ ⟪g xPS, x - xPS⟫_ℝ := by
  obtain ⟨hxPS, hminPS⟩ := isStablePoint_iff.mp hPS
  let φ : ℝ → ℝ := fun t ↦ ∫ v, l (xPS + t • (x - xPS)) v ∂(D xPS)
  have hpath : HasDerivAt (fun t : ℝ ↦ xPS + t • (x - xPS)) (x - xPS) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - xPS)).const_add xPS
  have hd : HasDerivAt φ ⟪g xPS, x - xPS⟫_ℝ 0 := by
    have hf0 : HasFDerivAt (fun u ↦ ∫ v, l u v ∂(D xPS)) (innerSL ℝ (g xPS))
        (xPS + (0 : ℝ) • (x - xPS)) := by
      simpa only [zero_smul, add_zero] using hdiff
    simpa [φ, Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hpath
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (φ (0 + t) - φ 0)) (𝓝[>] 0) (𝓝 ⟪g xPS, x - xPS⟫_ℝ) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsGT_le_nhdsNE 0)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t⁻¹ • (φ (0 + t) - φ 0) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem : xPS + t • (x - xPS) ∈ X := by
      have hrew : xPS + t • (x - xPS) = (1 - t) • xPS + t • x := by module
      rw [hrew]
      exact hX hxPS hx (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hmin : φ 0 ≤ φ t := by simpa [φ] using hminPS hmem
    simp only [zero_add, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr hmin)
  exact ge_of_tendsto htend hev

end StablePoint

/-! ### 2. Mendler-Dünner et al. (2020) Proposition 2.3 Expected-Gradient Bounds -/

section MendlerDunnerBounds

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [PseudoMetricSpace V] [MeasurableSpace V]

/-- **Mendler-Dünner et al. (2020) Proposition 2.3 (coercivity bound)**: under `γ`-strong
convexity of `x ↦ l x v`, `L_v`-Lipschitzness of `v ↦ gradL x v`, `ε`-sensitivity of `D`, and
first-order stationarity `0 ≤ ⟪expectedGrad D gradL xPS, x - xPS⟫_ℝ`,
`(γ - ε * L_v) * ‖x - xPS‖ ^ 2 ≤ ⟪expectedGrad D gradL x, x - xPS⟫_ℝ`. -/
theorem inner_expectedGrad_sub_ge
    {D : E → Measure V} {l : E → V → ℝ} {gradL : E → V → E}
    {γ ε L_v : ℝ} {x xPS : E}
    (hstrong : ∀ v, StrongConvexOn Set.univ γ (fun u ↦ l u v))
    (hdiff : ∀ v u, HasFDerivAt (fun y ↦ l y v) (innerSL ℝ (gradL u v)) u)
    (hD : IsEpsSensitive D ε)
    (hprob : IsProbabilityMeasure (D xPS))
    (hLv : 0 ≤ L_v)
    (hlip_v : ∀ v₁ v₂, ‖gradL x v₁ - gradL x v₂‖ ≤ L_v * dist v₁ v₂)
    (hgrad_xx : Integrable (gradL x) (D x))
    (hgrad_xPS : Integrable (gradL x) (D xPS))
    (hgrad_PS : Integrable (gradL xPS) (D xPS))
    (hvi : 0 ≤ ⟪expectedGrad D gradL xPS, x - xPS⟫_ℝ) :
    (γ - ε * L_v) * ‖x - xPS‖ ^ 2 ≤ ⟪expectedGrad D gradL x, x - xPS⟫_ℝ := by
  set u₁ : E := (∫ v, gradL x v ∂(D x)) - (∫ v, gradL x v ∂(D xPS))
  set u₂ : E := (∫ v, gradL x v ∂(D xPS)) - (∫ v, gradL xPS v ∂(D xPS))
  set u₃ : E := ∫ v, gradL xPS v ∂(D xPS)
  have hdecomp : expectedGrad D gradL x = u₁ + u₂ + u₃ := by
    rw [expectedGrad_apply]
    dsimp only [u₁, u₂, u₃]
    abel
  have hu₁_norm : ‖u₁‖ ≤ L_v * ε * ‖x - xPS‖ := by
    have h := norm_integral_sub_integral_le_of_isEpsSensitive hD hLv hlip_v hgrad_xx hgrad_xPS
    rwa [dist_eq_norm] at h
  have hu₁_in : -(ε * L_v * ‖x - xPS‖ ^ 2) ≤ ⟪u₁, x - xPS⟫_ℝ := by
    have hcs : |⟪u₁, x - xPS⟫_ℝ| ≤ ‖u₁‖ * ‖x - xPS‖ := abs_real_inner_le_norm u₁ (x - xPS)
    have hneg : -(‖u₁‖ * ‖x - xPS‖) ≤ ⟪u₁, x - xPS⟫_ℝ := (abs_le.mp hcs).1
    have hmul : ‖u₁‖ * ‖x - xPS‖ ≤ L_v * ε * ‖x - xPS‖ * ‖x - xPS‖ :=
      mul_le_mul_of_nonneg_right hu₁_norm (norm_nonneg _)
    nlinarith
  have hu₂_in : γ * ‖x - xPS‖ ^ 2 ≤ ⟪u₂, x - xPS⟫_ℝ := by
    have hu₂_eq : u₂ = ∫ v, (gradL x v - gradL xPS v) ∂(D xPS) :=
      (integral_sub hgrad_xPS hgrad_PS).symm
    have hfun : (fun v ↦ (innerSL ℝ (x - xPS)) (gradL x v - gradL xPS v)) =
        fun v ↦ ⟪gradL x v - gradL xPS v, x - xPS⟫_ℝ := by
      ext v
      simp only [innerSL_apply_apply, real_inner_comm]
    have hcomm := ((innerSL ℝ (x - xPS)).integral_comp_comm (hgrad_xPS.sub hgrad_PS)).symm
    have hu₂_in_eq : ⟪u₂, x - xPS⟫_ℝ =
        ∫ v, ⟪gradL x v - gradL xPS v, x - xPS⟫_ℝ ∂(D xPS) := by
      rw [hu₂_eq, real_inner_comm, ← innerSL_apply_apply ℝ (x - xPS)]
      refine hcomm.trans (integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_))
      simp only [innerSL_apply_apply, real_inner_comm, Pi.sub_apply]
    rw [hu₂_in_eq]
    have hint : Integrable (fun v ↦ ⟪gradL x v - gradL xPS v, x - xPS⟫_ℝ) (D xPS) :=
      hfun ▸ (innerSL ℝ (x - xPS)).integrable_comp (hgrad_xPS.sub hgrad_PS)
    have hmono : ∫ _v, (γ * ‖x - xPS‖ ^ 2) ∂(D xPS) ≤
        ∫ v, ⟪gradL x v - gradL xPS v, x - xPS⟫_ℝ ∂(D xPS) :=
      integral_mono (integrable_const _) hint fun v ↦
        TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn (hstrong v) (hdiff v) x xPS
    simpa [integral_const] using hmono
  rw [hdecomp, inner_add_left, inner_add_left]
  have hu₃ : 0 ≤ ⟪u₃, x - xPS⟫_ℝ := by simpa [u₃, expectedGrad_apply] using hvi
  linarith

/-- **Mendler-Dünner et al. (2020) Proposition 2.3 (linear gradient bound)**: when `gradL` is
`L_x`-Lipschitz in `x`, `L_v`-Lipschitz in `v`, `D` is `ε`-sensitive, and
`expectedGrad D gradL xPS = 0`, we have
`‖expectedGrad D gradL x‖ ≤ (L_x + ε * L_v) * ‖x - xPS‖`. -/
theorem norm_expectedGrad_le
    {D : E → Measure V} {gradL : E → V → E}
    {ε L_x L_v : ℝ} {x xPS : E}
    (hD : IsEpsSensitive D ε)
    (hprob : IsProbabilityMeasure (D xPS))
    (hLv : 0 ≤ L_v)
    (hlip_x : ∀ v, ‖gradL x v - gradL xPS v‖ ≤ L_x * ‖x - xPS‖)
    (hlip_v : ∀ v₁ v₂, ‖gradL x v₁ - gradL x v₂‖ ≤ L_v * dist v₁ v₂)
    (hgrad_xx : Integrable (gradL x) (D x))
    (hgrad_xPS : Integrable (gradL x) (D xPS))
    (hgrad_PS : Integrable (gradL xPS) (D xPS))
    (hgPS : expectedGrad D gradL xPS = 0) :
    ‖expectedGrad D gradL x‖ ≤ (L_x + ε * L_v) * ‖x - xPS‖ := by
  set u₁ : E := (∫ v, gradL x v ∂(D x)) - (∫ v, gradL x v ∂(D xPS))
  set u₂ : E := (∫ v, gradL x v ∂(D xPS)) - (∫ v, gradL xPS v ∂(D xPS))
  have hdecomp : expectedGrad D gradL x = u₁ + u₂ := by
    have h0 : ∫ v, gradL xPS v ∂(D xPS) = 0 := by simpa [expectedGrad_apply] using hgPS
    rw [expectedGrad_apply]
    dsimp only [u₁, u₂]
    rw [h0, sub_zero, sub_add_cancel]
  have hu₁ : ‖u₁‖ ≤ L_v * ε * ‖x - xPS‖ := by
    have h := norm_integral_sub_integral_le_of_isEpsSensitive hD hLv hlip_v hgrad_xx hgrad_xPS
    rwa [dist_eq_norm] at h
  have hu₂ : ‖u₂‖ ≤ L_x * ‖x - xPS‖ := by
    have hu₂_eq : u₂ = ∫ v, (gradL x v - gradL xPS v) ∂(D xPS) :=
      (integral_sub hgrad_xPS hgrad_PS).symm
    rw [hu₂_eq]
    calc ‖∫ v, (gradL x v - gradL xPS v) ∂(D xPS)‖
        ≤ ∫ v, ‖gradL x v - gradL xPS v‖ ∂(D xPS) := norm_integral_le_integral_norm _
      _ ≤ ∫ _v, (L_x * ‖x - xPS‖) ∂(D xPS) :=
          integral_mono (hgrad_xPS.sub hgrad_PS).norm (integrable_const _) hlip_x
      _ = L_x * ‖x - xPS‖ := by simp [integral_const]
  calc ‖expectedGrad D gradL x‖
      = ‖u₁ + u₂‖ := by rw [hdecomp]
    _ ≤ ‖u₁‖ + ‖u₂‖ := norm_add_le u₁ u₂
    _ ≤ (L_x + ε * L_v) * ‖x - xPS‖ := by linarith

/-- **Mendler-Dünner et al. (2020) Proposition 2.3 (quadratic gradient bound)**:
`‖expectedGrad D gradL x‖ ^ 2 ≤ 2 * (L_x ^ 2 + ε ^ 2 * L_v ^ 2) * ‖x - xPS‖ ^ 2`. -/
theorem norm_expectedGrad_sq_le
    {D : E → Measure V} {gradL : E → V → E}
    {ε L_x L_v : ℝ} {x xPS : E}
    (hD : IsEpsSensitive D ε)
    (hprob : IsProbabilityMeasure (D xPS))
    (hLv : 0 ≤ L_v)
    (hlip_x : ∀ v, ‖gradL x v - gradL xPS v‖ ≤ L_x * ‖x - xPS‖)
    (hlip_v : ∀ v₁ v₂, ‖gradL x v₁ - gradL x v₂‖ ≤ L_v * dist v₁ v₂)
    (hgrad_xx : Integrable (gradL x) (D x))
    (hgrad_xPS : Integrable (gradL x) (D xPS))
    (hgrad_PS : Integrable (gradL xPS) (D xPS))
    (hgPS : expectedGrad D gradL xPS = 0) :
    ‖expectedGrad D gradL x‖ ^ 2 ≤ 2 * (L_x ^ 2 + ε ^ 2 * L_v ^ 2) * ‖x - xPS‖ ^ 2 := by
  have hlin := norm_expectedGrad_le hD hprob hLv hlip_x hlip_v hgrad_xx hgrad_xPS hgrad_PS hgPS
  have hsq : ‖expectedGrad D gradL x‖ ^ 2 ≤ ((L_x + ε * L_v) * ‖x - xPS‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (expectedGrad D gradL x)]) hlin
  have hcs : (L_x + ε * L_v) ^ 2 ≤ 2 * (L_x ^ 2 + ε ^ 2 * L_v ^ 2) := by
    nlinarith [sq_nonneg (L_x - ε * L_v)]
  calc ‖expectedGrad D gradL x‖ ^ 2
      ≤ (L_x + ε * L_v) ^ 2 * ‖x - xPS‖ ^ 2 := by simpa [mul_pow] using hsq
    _ ≤ 2 * (L_x ^ 2 + ε ^ 2 * L_v ^ 2) * ‖x - xPS‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcs (sq_nonneg _)

/-- Specialization of `norm_expectedGrad_sq_le` to unified Lipschitz constant `L_x = L_v = L₁`:
`‖expectedGrad D gradL x‖ ^ 2 ≤ 2 * (L₁ * Real.sqrt (1 + ε ^ 2)) ^ 2 * ‖x - xPS‖ ^ 2`. -/
theorem norm_expectedGrad_sq_le_unified
    {D : E → Measure V} {gradL : E → V → E}
    {ε L₁ : ℝ} {x xPS : E}
    (hD : IsEpsSensitive D ε)
    (hprob : IsProbabilityMeasure (D xPS))
    (hL₁ : 0 ≤ L₁)
    (hlip_x : ∀ v, ‖gradL x v - gradL xPS v‖ ≤ L₁ * ‖x - xPS‖)
    (hlip_v : ∀ v₁ v₂, ‖gradL x v₁ - gradL x v₂‖ ≤ L₁ * dist v₁ v₂)
    (hgrad_xx : Integrable (gradL x) (D x))
    (hgrad_xPS : Integrable (gradL x) (D xPS))
    (hgrad_PS : Integrable (gradL xPS) (D xPS))
    (hgPS : expectedGrad D gradL xPS = 0) :
    ‖expectedGrad D gradL x‖ ^ 2 ≤ 2 * (L₁ * Real.sqrt (1 + ε ^ 2)) ^ 2 * ‖x - xPS‖ ^ 2 := by
  have h := norm_expectedGrad_sq_le hD hprob hL₁ hlip_x hlip_v hgrad_xx hgrad_xPS hgrad_PS hgPS
  have hsqrt : (L₁ * Real.sqrt (1 + ε ^ 2)) ^ 2 = L₁ ^ 2 + ε ^ 2 * L₁ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + ε ^ 2)]
    ring
  rwa [hsqrt]

end MendlerDunnerBounds

/-! ### 3. Distance to Performative Stable Point (`theo::strconv-dist-stable`, Repaired) -/

section StrconvDistStable

private lemma contraction_radicand_pos_of_le {A B η : ℝ}
    (hA : 0 ≤ A) (hB : 0 < B) (hAB : A ≤ B) :
    0 < 1 - 2 * η * A + 2 * η ^ 2 * B ^ 2 := by
  have hident : 2 * B ^ 2 * (1 - 2 * η * A + 2 * η ^ 2 * B ^ 2) =
      (2 * B ^ 2 * η - A) ^ 2 + (2 * B ^ 2 - A ^ 2) := by ring
  have hA2 : A ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith) hAB
  have hB2_pos : 0 < B ^ 2 := sq_pos_of_pos hB
  have hprod_pos : 0 < 2 * B ^ 2 * (1 - 2 * η * A + 2 * η ^ 2 * B ^ 2) := by
    nlinarith [sq_nonneg (2 * B ^ 2 * η - A)]
  exact pos_of_mul_pos_right hprod_pos (by positivity)

private lemma contraction_factor_lt_one {A B η : ℝ}
    (hB : 0 < B) (hη : 0 < η) (hη_lt : η < A / B ^ 2) :
    Real.sqrt (1 - 2 * η * A + 2 * η ^ 2 * B ^ 2) < 1 := by
  have hB2_pos : 0 < B ^ 2 := sq_pos_of_pos hB
  have hmul : η * B ^ 2 < A := (lt_div_iff₀ hB2_pos).mp hη_lt
  have hrad_lt : 1 - 2 * η * A + 2 * η ^ 2 * B ^ 2 < 1 := by nlinarith
  rw [Real.sqrt_lt' one_pos]
  linarith

private lemma linear_recurrence_le {C δ : ℝ} {a : ℕ → ℝ} {k : ℕ}
    (hC0 : 0 ≤ C) (hC1 : C < 1)
    (hstep : ∀ r ≤ k, a (r + 1) ≤ C * a r + δ) :
    a (k + 1) ≤ C ^ (k + 1) * a 0 + δ * (1 - C ^ (k + 1)) / (1 - C) := by
  have hrec : ∀ n ≤ k + 1, a n ≤ C ^ n * a 0 + δ * (1 - C ^ n) / (1 - C) := by
    intro n hn
    induction n with
    | zero => simp
    | succ m ih =>
      have hm : m ≤ k := Nat.le_of_succ_le_succ hn
      have h1 := hstep m hm
      have h2 := ih (Nat.le_of_succ_le hn)
      have h3 : a (m + 1) ≤ C * (C ^ m * a 0 + δ * (1 - C ^ m) / (1 - C)) + δ := by
        nlinarith
      have hne : 1 - C ≠ 0 := ne_of_gt (sub_pos.mpr hC1)
      have halg : C * (C ^ m * a 0 + δ * (1 - C ^ m) / (1 - C)) + δ =
          C ^ (m + 1) * a 0 + δ * (1 - C ^ (m + 1)) / (1 - C) := by
        field_simp [hne]
        ring
      linarith
  exact hrec (k + 1) le_rfl

private lemma nonempty_of_isProbabilityMeasure {V : Type*} [MeasurableSpace V]
    {μ : Measure V} (hμ : IsProbabilityMeasure μ) : Nonempty V := by
  by_contra h
  have : IsEmpty V := not_nonempty_iff.mp h
  have h0 : μ Set.univ = 0 := by rw [Measure.eq_zero_of_isEmpty μ]; rfl
  have h1 : μ Set.univ = 1 := hμ.measure_univ
  rw [h0] at h1
  exact zero_ne_one h1

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [PseudoMetricSpace V] [MeasurableSpace V]

/-- **Theorem `theo::strconv-dist-stable` (projected general form)**: for projected AGD with
separate Lipschitz constants `(L_x, L_v)`, `A = γ - ε * L_v`, and
`B = Real.sqrt (L_x ^ 2 + ε ^ 2 * L_v ^ 2)`, when `0 < B`, `0 < η < A / B ^ 2`, `xPS ∈ X`,
`expectedGrad D gradL xPS = 0`, and `‖G u - expectedGrad D gradL u‖ ≤ ξ`, the contraction factor
`C = Real.sqrt (1 - 2 * η * A + 2 * η ^ 2 * B ^ 2)` satisfies `C < 1` and
`‖x (k + 1) - xPS‖ ≤ C ^ (k + 1) * ‖x 0 - xPS‖ + ξ * η * (1 - C ^ (k + 1)) / (1 - C)`. -/
theorem strconv_dist_stable_projected
    {X : Set E} {D : E → Measure V} {l : E → V → ℝ} {gradL : E → V → E} {G : E → E}
    {γ ε L_x L_v η ξ : ℝ} {x : ℕ → E} {xPS : E} {k : ℕ}
    (hxPS : xPS ∈ X)
    (hgPS : expectedGrad D gradL xPS = 0)
    (hstrong : ∀ v, StrongConvexOn Set.univ γ (fun u ↦ l u v))
    (hdiff : ∀ v u, HasFDerivAt (fun y ↦ l y v) (innerSL ℝ (gradL u v)) u)
    (hD : IsEpsSensitive D ε)
    (hprob : IsProbabilityMeasure (D xPS))
    (hLv : 0 ≤ L_v)
    (hlip_x : ∀ u v, ‖gradL u v - gradL xPS v‖ ≤ L_x * ‖u - xPS‖)
    (hlip_v : ∀ u v₁ v₂, ‖gradL u v₁ - gradL u v₂‖ ≤ L_v * dist v₁ v₂)
    (hgrad_int : ∀ u, Integrable (gradL u) (D u))
    (hgrad_xPS_int : ∀ u, Integrable (gradL u) (D xPS))
    (hB_pos : 0 < Real.sqrt (L_x ^ 2 + ε ^ 2 * L_v ^ 2))
    (hη_pos : 0 < η)
    (hη_lt : η < (γ - ε * L_v) / (Real.sqrt (L_x ^ 2 + ε ^ 2 * L_v ^ 2)) ^ 2)
    (hG : ∀ u, ‖G u - expectedGrad D gradL u‖ ≤ ξ)
    (hstep : ∀ r ≤ k, x (r + 1) = Optimization.projSubgradStep X η (G (x r)) (x r)) :
    let A := γ - ε * L_v
    let B := Real.sqrt (L_x ^ 2 + ε ^ 2 * L_v ^ 2)
    let C := Real.sqrt (1 - 2 * η * A + 2 * η ^ 2 * B ^ 2)
    C < 1 ∧
      ‖x (k + 1) - xPS‖ ≤
        C ^ (k + 1) * ‖x 0 - xPS‖ + ξ * η * (1 - C ^ (k + 1)) / (1 - C) := by
  intro A B C
  have hC1 : C < 1 := contraction_factor_lt_one hB_pos hη_pos hη_lt
  refine ⟨hC1, ?_⟩
  have hB2 : B ^ 2 = L_x ^ 2 + ε ^ 2 * L_v ^ 2 := Real.sq_sqrt (by positivity)
  have hone : ∀ r ≤ k, ‖x (r + 1) - xPS‖ ≤ C * ‖x r - xPS‖ + ξ * η := by
    intro r hr
    set g : E := expectedGrad D gradL (x r)
    have hproj : ‖x (r + 1) - xPS‖ ≤ ‖x r - η • G (x r) - xPS‖ := by
      rw [hstep r hr]
      exact Optimization.norm_projSubgradStep_sub_le η (G (x r)) (x r) hxPS
    have hsplit : x r - η • G (x r) - xPS =
        ((x r - xPS) - η • g) - η • (G (x r) - g) := by
      rw [smul_sub]
      abel
    have htri : ‖x r - η • G (x r) - xPS‖ ≤
        ‖(x r - xPS) - η • g‖ + η * ‖G (x r) - g‖ := by
      rw [hsplit]
      calc ‖((x r - xPS) - η • g) - η • (G (x r) - g)‖
          ≤ ‖(x r - xPS) - η • g‖ + ‖η • (G (x r) - g)‖ := norm_sub_le _ _
        _ = ‖(x r - xPS) - η • g‖ + η * ‖G (x r) - g‖ := by
            rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
    have herr : η * ‖G (x r) - g‖ ≤ ξ * η := by
      have h := mul_le_mul_of_nonneg_left (hG (x r)) hη_pos.le
      linarith
    have hcoerc : A * ‖x r - xPS‖ ^ 2 ≤ ⟪g, x r - xPS⟫_ℝ :=
      inner_expectedGrad_sub_ge hstrong hdiff hD hprob hLv (hlip_v (x r))
        (hgrad_int (x r)) (hgrad_xPS_int (x r)) (hgrad_xPS_int xPS)
        (by rw [hgPS, inner_zero_left])
    have hgrad_sq : ‖g‖ ^ 2 ≤ 2 * B ^ 2 * ‖x r - xPS‖ ^ 2 := by
      rw [hB2]
      exact norm_expectedGrad_sq_le hD hprob hLv (hlip_x (x r)) (hlip_v (x r))
        (hgrad_int (x r)) (hgrad_xPS_int (x r)) (hgrad_xPS_int xPS) hgPS
    have hexp : ‖(x r - xPS) - η • g‖ ^ 2 ≤
        (1 - 2 * η * A + 2 * η ^ 2 * B ^ 2) * ‖x r - xPS‖ ^ 2 := by
      have hsq : ‖(x r - xPS) - η • g‖ ^ 2 =
          ‖x r - xPS‖ ^ 2 - 2 * η * ⟪g, x r - xPS⟫_ℝ + η ^ 2 * ‖g‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow,
          real_inner_smul_right, real_inner_comm]
        ring
      have h1 : 2 * η * (A * ‖x r - xPS‖ ^ 2) ≤ 2 * η * ⟪g, x r - xPS⟫_ℝ :=
        mul_le_mul_of_nonneg_left hcoerc (by linarith)
      have h2 : η ^ 2 * ‖g‖ ^ 2 ≤ η ^ 2 * (2 * B ^ 2 * ‖x r - xPS‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hgrad_sq (sq_nonneg η)
      linarith
    have hexact : ‖(x r - xPS) - η • g‖ ≤ C * ‖x r - xPS‖ := by
      by_cases hxr : x r = xPS
      · have hg0 : g = 0 := by
          dsimp only [g]
          rw [hxr, hgPS]
        simp [hxr, hg0]
      · have hnorm_pos : 0 < ‖x r - xPS‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxr))
        have hrad_nn : 0 ≤ 1 - 2 * η * A + 2 * η ^ 2 * B ^ 2 := by
          have hnn : 0 ≤ (1 - 2 * η * A + 2 * η ^ 2 * B ^ 2) * ‖x r - xPS‖ ^ 2 :=
            (sq_nonneg _).trans hexp
          exact nonneg_of_mul_nonneg_left hnn hnorm_pos
        have hC_sq : (C * ‖x r - xPS‖) ^ 2 =
            (1 - 2 * η * A + 2 * η ^ 2 * B ^ 2) * ‖x r - xPS‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hrad_nn]
        have hC_nn : 0 ≤ C * ‖x r - xPS‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
        exact (sq_le_sq₀ (norm_nonneg _) hC_nn).mp (hC_sq ▸ hexp)
    linarith
  exact linear_recurrence_le (a := fun r ↦ ‖x r - xPS‖) (Real.sqrt_nonneg _) hC1 hone

/-- **Theorem `theo::strconv-dist-stable` (unconstrained general form)**: unconstrained AGD
descent (`agdDescentStep`) with separate Lipschitz constants `(L_x, L_v)`, deriving stationarity
`expectedGrad D gradL xPS = 0` from `IsStablePoint D l Set.univ xPS`. -/
theorem strconv_dist_stable_general
    {D : E → Measure V} {l : E → V → ℝ} {gradL : E → V → E} {G : E → E}
    {γ ε L_x L_v η ξ : ℝ} {x : ℕ → E} {xPS : E} {k : ℕ}
    (hPS : IsStablePoint D l Set.univ xPS)
    (hdiff_exp : HasFDerivAt (fun u ↦ ∫ v, l u v ∂(D xPS))
      (innerSL ℝ (expectedGrad D gradL xPS)) xPS)
    (hstrong : ∀ v, StrongConvexOn Set.univ γ (fun u ↦ l u v))
    (hdiff : ∀ v u, HasFDerivAt (fun y ↦ l y v) (innerSL ℝ (gradL u v)) u)
    (hD : IsEpsSensitive D ε)
    (hprob : IsProbabilityMeasure (D xPS))
    (hLv : 0 ≤ L_v)
    (hlip_x : ∀ u v, ‖gradL u v - gradL xPS v‖ ≤ L_x * ‖u - xPS‖)
    (hlip_v : ∀ u v₁ v₂, ‖gradL u v₁ - gradL u v₂‖ ≤ L_v * dist v₁ v₂)
    (hgrad_int : ∀ u, Integrable (gradL u) (D u))
    (hgrad_xPS_int : ∀ u, Integrable (gradL u) (D xPS))
    (hB_pos : 0 < Real.sqrt (L_x ^ 2 + ε ^ 2 * L_v ^ 2))
    (hη_pos : 0 < η)
    (hη_lt : η < (γ - ε * L_v) / (Real.sqrt (L_x ^ 2 + ε ^ 2 * L_v ^ 2)) ^ 2)
    (hG : ∀ u, ‖G u - expectedGrad D gradL u‖ ≤ ξ)
    (hstep : ∀ r ≤ k, x (r + 1) = agdDescentStep η (G (x r)) (x r)) :
    let A := γ - ε * L_v
    let B := Real.sqrt (L_x ^ 2 + ε ^ 2 * L_v ^ 2)
    let C := Real.sqrt (1 - 2 * η * A + 2 * η ^ 2 * B ^ 2)
    C < 1 ∧
      ‖x (k + 1) - xPS‖ ≤
        C ^ (k + 1) * ‖x 0 - xPS‖ + ξ * η * (1 - C ^ (k + 1)) / (1 - C) := by
  have hgPS : expectedGrad D gradL xPS = 0 :=
    expectedGrad_eq_zero_of_isStablePoint_univ hPS hdiff_exp
  refine strconv_dist_stable_projected (X := Set.univ) (Set.mem_univ xPS) hgPS
    hstrong hdiff hD hprob hLv hlip_x hlip_v hgrad_int hgrad_xPS_int
    hB_pos hη_pos hη_lt hG fun r hr ↦ ?_
  rw [Optimization.projSubgradStep_univ, ← agdDescentStep_apply]
  exact hstep r hr

/-- **Theorem `theo::strconv-dist-stable` (unified `L₁` specialization, repaired)**: on a
nontrivial real Hilbert space with unified gradient Lipschitz constant `L₁`
(`assum::conv-lip-grad`), `A = γ - ε * L₁ > 0`, and `B = L₁ * Real.sqrt (1 + ε ^ 2)`, strong
convexity and `L₁`-smoothness automatically enforce `γ ≤ L₁` and hence
`0 < 1 - 2 * η * A + 2 * η ^ 2 * B ^ 2` (ruling out Case 2 of the paper), while yielding `C < 1`
and the linear-rate error bound for every step size `0 < η < A / B ^ 2`. -/
theorem strconv_dist_stable [Nontrivial E]
    {D : E → Measure V} {l : E → V → ℝ} {gradL : E → V → E} {G : E → E}
    {γ ε L₁ η ξ : ℝ} {x : ℕ → E} {xPS : E} {k : ℕ}
    (hPS : IsStablePoint D l Set.univ xPS)
    (hdiff_exp : HasFDerivAt (fun u ↦ ∫ v, l u v ∂(D xPS))
      (innerSL ℝ (expectedGrad D gradL xPS)) xPS)
    (hstrong : ∀ v, StrongConvexOn Set.univ γ (fun u ↦ l u v))
    (hdiff : ∀ v u, HasFDerivAt (fun y ↦ l y v) (innerSL ℝ (gradL u v)) u)
    (hD : IsEpsSensitive D ε)
    (hprob : IsProbabilityMeasure (D xPS))
    (hL₁ : 0 ≤ L₁)
    (hlip_x : ∀ u₁ u₂ v, ‖gradL u₁ v - gradL u₂ v‖ ≤ L₁ * ‖u₁ - u₂‖)
    (hlip_v : ∀ u v₁ v₂, ‖gradL u v₁ - gradL u v₂‖ ≤ L₁ * dist v₁ v₂)
    (hgrad_int : ∀ u, Integrable (gradL u) (D u))
    (hgrad_xPS_int : ∀ u, Integrable (gradL u) (D xPS))
    (hA_pos : 0 < γ - ε * L₁)
    (hη_pos : 0 < η)
    (hη_lt : η < (γ - ε * L₁) / (L₁ * Real.sqrt (1 + ε ^ 2)) ^ 2)
    (hG : ∀ u, ‖G u - expectedGrad D gradL u‖ ≤ ξ)
    (hstep : ∀ r ≤ k, x (r + 1) = agdDescentStep η (G (x r)) (x r)) :
    let A := γ - ε * L₁
    let B := L₁ * Real.sqrt (1 + ε ^ 2)
    let C := Real.sqrt (1 - 2 * η * A + 2 * η ^ 2 * B ^ 2)
    0 < 1 - 2 * η * A + 2 * η ^ 2 * B ^ 2 ∧ C < 1 ∧
      ‖x (k + 1) - xPS‖ ≤
        C ^ (k + 1) * ‖x 0 - xPS‖ + ξ * η * (1 - C ^ (k + 1)) / (1 - C) := by
  intro A B C
  obtain ⟨v₀⟩ := nonempty_of_isProbabilityMeasure hprob
  have hsmooth : TauCeti.HasLipschitzGrad L₁ (fun u ↦ l u v₀) (fun u ↦ gradL u v₀) :=
    ⟨hL₁, hdiff v₀, fun u₁ u₂ ↦ hlip_x u₁ u₂ v₀⟩
  have hγL₁ : γ ≤ L₁ := (hstrong v₀).le_of_hasLipschitzGrad hsmooth
  have hL₁_pos : 0 < L₁ := by
    have hεL₁ : 0 ≤ ε * L₁ := mul_nonneg hD.nonneg hL₁
    linarith
  have hBeq : Real.sqrt (L₁ ^ 2 + ε ^ 2 * L₁ ^ 2) = B := by
    have h1 : L₁ ^ 2 + ε ^ 2 * L₁ ^ 2 = L₁ ^ 2 * (1 + ε ^ 2) := by ring
    rw [h1, Real.sqrt_mul (sq_nonneg L₁), Real.sqrt_sq hL₁]
  have hB_pos : 0 < B := mul_pos hL₁_pos (Real.sqrt_pos.mpr (by positivity))
  have hAB : A ≤ B := by
    have h1 : 1 ≤ Real.sqrt (1 + ε ^ 2) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    have hL₁B : L₁ ≤ B := by
      have := mul_le_mul_of_nonneg_left h1 hL₁
      linarith
    have hεL₁ : 0 ≤ ε * L₁ := mul_nonneg hD.nonneg hL₁
    linarith
  have hrad_pos : 0 < 1 - 2 * η * A + 2 * η ^ 2 * B ^ 2 :=
    contraction_radicand_pos_of_le hA_pos.le hB_pos hAB
  have hgen := strconv_dist_stable_general hPS hdiff_exp hstrong hdiff hD hprob hL₁
    (fun u v ↦ hlip_x u xPS v) hlip_v hgrad_int hgrad_xPS_int
    (hBeq.symm ▸ hB_pos) hη_pos (hBeq.symm ▸ hη_lt) hG hstep
  rw [hBeq] at hgen
  exact ⟨hrad_pos, hgen.1, hgen.2⟩

/-- **Theorem `theo::strconv-dist-stable` (asymptotic sample-size form)**: when a family of
approximate gradient maps `G : ℕ → E → E` converges uniformly to `expectedGrad D gradL`, for every
`ξ > 0` there exists `N₀` such that all `N > N₀` and all `k : ℕ` satisfy the contraction bound. -/
theorem strconv_dist_stable_asymp [Nontrivial E]
    {D : E → Measure V} {l : E → V → ℝ} {gradL : E → V → E}
    {G : ℕ → E → E} {x : ℕ → ℕ → E}
    {γ ε L₁ η : ℝ} {xPS : E}
    (hPS : IsStablePoint D l Set.univ xPS)
    (hdiff_exp : HasFDerivAt (fun u ↦ ∫ v, l u v ∂(D xPS))
      (innerSL ℝ (expectedGrad D gradL xPS)) xPS)
    (hstrong : ∀ v, StrongConvexOn Set.univ γ (fun u ↦ l u v))
    (hdiff : ∀ v u, HasFDerivAt (fun y ↦ l y v) (innerSL ℝ (gradL u v)) u)
    (hD : IsEpsSensitive D ε)
    (hprob : IsProbabilityMeasure (D xPS))
    (hL₁ : 0 ≤ L₁)
    (hlip_x : ∀ u₁ u₂ v, ‖gradL u₁ v - gradL u₂ v‖ ≤ L₁ * ‖u₁ - u₂‖)
    (hlip_v : ∀ u v₁ v₂, ‖gradL u v₁ - gradL u v₂‖ ≤ L₁ * dist v₁ v₂)
    (hgrad_int : ∀ u, Integrable (gradL u) (D u))
    (hgrad_xPS_int : ∀ u, Integrable (gradL u) (D xPS))
    (hA_pos : 0 < γ - ε * L₁)
    (hη_pos : 0 < η)
    (hη_lt : η < (γ - ε * L₁) / (L₁ * Real.sqrt (1 + ε ^ 2)) ^ 2)
    (hG_unif : ∀ ξ > 0, ∃ N₀ : ℕ, ∀ N > N₀, ∀ u, ‖G N u - expectedGrad D gradL u‖ ≤ ξ)
    (hstep : ∀ N r, x N (r + 1) = agdDescentStep η (G N (x N r)) (x N r)) :
    let A := γ - ε * L₁
    let B := L₁ * Real.sqrt (1 + ε ^ 2)
    let C := Real.sqrt (1 - 2 * η * A + 2 * η ^ 2 * B ^ 2)
    C < 1 ∧ ∀ ξ > 0, ∃ N₀ : ℕ, ∀ N > N₀, ∀ k : ℕ,
      ‖x N (k + 1) - xPS‖ ≤
        C ^ (k + 1) * ‖x N 0 - xPS‖ + ξ * η * (1 - C ^ (k + 1)) / (1 - C) := by
  intro A B C
  obtain ⟨N₀_one, hN₀_one⟩ := hG_unif 1 one_pos
  have hC1 : C < 1 :=
    (strconv_dist_stable hPS hdiff_exp hstrong hdiff hD hprob hL₁ hlip_x hlip_v
      hgrad_int hgrad_xPS_int hA_pos hη_pos hη_lt (hN₀_one (N₀_one + 1) (Nat.lt_succ_self _))
      (fun r _ ↦ hstep (N₀_one + 1) r) (k := 0)).2.1
  refine ⟨hC1, fun ξ hξ ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := hG_unif ξ hξ
  refine ⟨N₀, fun N hN k ↦ ?_⟩
  exact (strconv_dist_stable hPS hdiff_exp hstrong hdiff hD hprob hL₁ hlip_x hlip_v
    hgrad_int hgrad_xPS_int hA_pos hη_pos hη_lt (hN₀ N hN) (fun r _ ↦ hstep N r) (k := k)).2.2

end StrconvDistStable

/-! ### 4. Stable-to-Optimal Distance (`lem::stable-opt-distance`, `coro::dist-opt`) -/

section StableOptDistance

private lemma half_mul_norm_sub_sq_le_of_isMinOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {f : E → ℝ} {γ : ℝ} {xPS x : E}
    (hf : StrongConvexOn X γ f) (hxPS : xPS ∈ X) (hmin : IsMinOn f X xPS) (hx : x ∈ X) :
    γ / 2 * ‖x - xPS‖ ^ 2 ≤ f x - f xPS := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 - t) * (γ / 2 * ‖x - xPS‖ ^ 2) ≤ f x - f xPS := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconv := hf.2 hxPS hx (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hmem : (1 - t) • xPS + t • x ∈ X :=
      hf.1 hxPS hx (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hmin_y : f xPS ≤ f ((1 - t) • xPS + t • x) := hmin hmem
    simp only [smul_eq_mul, norm_sub_rev xPS x] at hconv
    have hmul : t * ((1 - t) * (γ / 2 * ‖x - xPS‖ ^ 2)) ≤ t * (f x - f xPS) := by linarith
    exact le_of_mul_le_mul_left hmul ht.1
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * (γ / 2 * ‖x - xPS‖ ^ 2)) (𝓝[>] 0)
      (𝓝 ((1 - 0) * (γ / 2 * ‖x - xPS‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  simpa using le_of_tendsto hlim hev

/-- **Lemma `lem::stable-opt-distance`** (Perdomo et al. 2020, Theorem 4.3, proved from scratch):
for any convex feasible set `X`, `γ`-strongly convex `l(·, v)` (`0 < γ`), `ε`-sensitive `D`, and
`L_v`-Lipschitz `l xStar` in `v`, every performative stable point `xPS` and performative optimum
`xStar` satisfy `‖xStar - xPS‖ ≤ 2 * L_v * ε / γ`. -/
theorem stable_opt_distance {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace V] [MeasurableSpace V]
    {X : Set E} {D : E → Measure V} {l : E → V → ℝ}
    {γ ε L_v : ℝ} {xPS xStar : E}
    (hX : Convex ℝ X) (hγ : 0 < γ)
    (hstrong : ∀ v, StrongConvexOn X γ (fun x ↦ l x v))
    (hD : IsEpsSensitive D ε)
    (hprob : IsProbabilityMeasure (D xPS))
    (hLv : 0 ≤ L_v)
    (hlip_v : ∀ v₁ v₂, |l xStar v₁ - l xStar v₂| ≤ L_v * dist v₁ v₂)
    (hl_int : ∀ x ∈ X, Integrable (l x) (D xPS))
    (hlStar_int : Integrable (l xStar) (D xStar))
    (hPS : IsStablePoint D l X xPS)
    (hxStar : xStar ∈ X)
    (hmin : IsMinOn (fun x ↦ ∫ v, l x v ∂(D x)) X xStar) :
    ‖xStar - xPS‖ ≤ 2 * L_v * ε / γ := by
  have hstrong_int : StrongConvexOn X γ (fun x ↦ ∫ v, l x v ∂(D xPS)) :=
    Performative.strongConvexOn_integral hX hstrong hl_int
  obtain ⟨hxPS, hminPS⟩ := isStablePoint_iff.mp hPS
  have hquad : γ / 2 * ‖xStar - xPS‖ ^ 2 ≤
      (∫ v, l xStar v ∂(D xPS)) - (∫ v, l xPS v ∂(D xPS)) :=
    half_mul_norm_sub_sq_le_of_isMinOn hstrong_int hxPS hminPS hxStar
  have hopt : (∫ v, l xStar v ∂(D xStar)) ≤ (∫ v, l xPS v ∂(D xPS)) := hmin hxPS
  have hkr : |(∫ v, l xStar v ∂(D xPS)) - (∫ v, l xStar v ∂(D xStar))| ≤
      L_v * ε * ‖xStar - xPS‖ := by
    have h := abs_integral_sub_integral_le_of_isEpsSensitive hD hLv hlip_v
      (hl_int xStar hxStar) hlStar_int
    rwa [dist_eq_norm, norm_sub_rev] at h
  have hmain : γ / 2 * ‖xStar - xPS‖ ^ 2 ≤ L_v * ε * ‖xStar - xPS‖ := by
    have hkr_le := (le_abs_self _).trans hkr
    linarith
  rcases eq_or_lt_of_le (norm_nonneg (xStar - xPS)) with h0 | hpos
  · rw [← h0]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hLv) hD.nonneg) hγ.le
  · have hcancel : γ / 2 * ‖xStar - xPS‖ ≤ L_v * ε := by
      nlinarith
    rw [le_div_iff₀ hγ]
    linarith

/-- **Corollary `coro::dist-opt` (general form)**: distance bound from the AGD iterate `x (k + 1)`
to a performative optimum `xStar` with separate gradient Lipschitz constants `(L_x, L_g)` and loss
Lipschitz constant `L_v`. -/
theorem dist_opt_bound_general {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [PseudoMetricSpace V] [MeasurableSpace V]
    {D : E → Measure V} {l : E → V → ℝ} {gradL : E → V → E} {G : E → E}
    {γ ε L_x L_g L_v η ξ : ℝ} {x : ℕ → E} {xPS xStar : E} {k : ℕ}
    (hγ : 0 < γ)
    (hPS : IsStablePoint D l Set.univ xPS)
    (hmin : IsMinOn (fun u ↦ ∫ v, l u v ∂(D u)) Set.univ xStar)
    (hdiff_exp : HasFDerivAt (fun u ↦ ∫ v, l u v ∂(D xPS))
      (innerSL ℝ (expectedGrad D gradL xPS)) xPS)
    (hstrong : ∀ v, StrongConvexOn Set.univ γ (fun u ↦ l u v))
    (hdiff : ∀ v u, HasFDerivAt (fun y ↦ l y v) (innerSL ℝ (gradL u v)) u)
    (hD : IsEpsSensitive D ε)
    (hprob : IsProbabilityMeasure (D xPS))
    (hLg : 0 ≤ L_g) (hLv : 0 ≤ L_v)
    (hlip_x : ∀ u v, ‖gradL u v - gradL xPS v‖ ≤ L_x * ‖u - xPS‖)
    (hlip_g : ∀ u v₁ v₂, ‖gradL u v₁ - gradL u v₂‖ ≤ L_g * dist v₁ v₂)
    (hlip_v : ∀ v₁ v₂, |l xStar v₁ - l xStar v₂| ≤ L_v * dist v₁ v₂)
    (hl_int : ∀ u, Integrable (l u) (D xPS))
    (hlStar_int : Integrable (l xStar) (D xStar))
    (hgrad_int : ∀ u, Integrable (gradL u) (D u))
    (hgrad_xPS_int : ∀ u, Integrable (gradL u) (D xPS))
    (hB_pos : 0 < Real.sqrt (L_x ^ 2 + ε ^ 2 * L_g ^ 2))
    (hη_pos : 0 < η)
    (hη_lt : η < (γ - ε * L_g) / (Real.sqrt (L_x ^ 2 + ε ^ 2 * L_g ^ 2)) ^ 2)
    (hG : ∀ u, ‖G u - expectedGrad D gradL u‖ ≤ ξ)
    (hstep : ∀ r ≤ k, x (r + 1) = agdDescentStep η (G (x r)) (x r)) :
    let A := γ - ε * L_g
    let B := Real.sqrt (L_x ^ 2 + ε ^ 2 * L_g ^ 2)
    let C := Real.sqrt (1 - 2 * η * A + 2 * η ^ 2 * B ^ 2)
    C < 1 ∧
      ‖x (k + 1) - xStar‖ ≤
        2 * L_v * ε / γ +
          C ^ (k + 1) * ‖x 0 - xPS‖ + ξ * η * (1 - C ^ (k + 1)) / (1 - C) := by
  have hconv := strconv_dist_stable_general hPS hdiff_exp hstrong hdiff hD hprob hLg
    hlip_x hlip_g hgrad_int hgrad_xPS_int hB_pos hη_pos hη_lt hG hstep
  have hdist := stable_opt_distance convex_univ hγ hstrong hD hprob hLv hlip_v
    (fun u _ ↦ hl_int u) hlStar_int hPS (Set.mem_univ xStar) hmin
  refine ⟨hconv.1, ?_⟩
  have htri : ‖x (k + 1) - xStar‖ ≤ ‖x (k + 1) - xPS‖ + ‖xStar - xPS‖ := by
    calc ‖x (k + 1) - xStar‖
        = ‖(x (k + 1) - xPS) - (xStar - xPS)‖ := by abel_nf
      _ ≤ ‖x (k + 1) - xPS‖ + ‖xStar - xPS‖ := norm_sub_le _ _
  linarith [hconv.2, hdist]

/-- **Corollary `coro::dist-opt` (unified `L₁` form, repaired)**: triangle-inequality combination
of `strconv_dist_stable` and `stable_opt_distance`. -/
theorem dist_opt_bound {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    [PseudoMetricSpace V] [MeasurableSpace V]
    {D : E → Measure V} {l : E → V → ℝ} {gradL : E → V → E} {G : E → E}
    {γ ε L₁ L_v η ξ : ℝ} {x : ℕ → E} {xPS xStar : E} {k : ℕ}
    (hPS : IsStablePoint D l Set.univ xPS)
    (hmin : IsMinOn (fun u ↦ ∫ v, l u v ∂(D u)) Set.univ xStar)
    (hdiff_exp : HasFDerivAt (fun u ↦ ∫ v, l u v ∂(D xPS))
      (innerSL ℝ (expectedGrad D gradL xPS)) xPS)
    (hstrong : ∀ v, StrongConvexOn Set.univ γ (fun u ↦ l u v))
    (hdiff : ∀ v u, HasFDerivAt (fun y ↦ l y v) (innerSL ℝ (gradL u v)) u)
    (hD : IsEpsSensitive D ε)
    (hprob : IsProbabilityMeasure (D xPS))
    (hL₁ : 0 ≤ L₁) (hLv : 0 ≤ L_v)
    (hlip_x : ∀ u₁ u₂ v, ‖gradL u₁ v - gradL u₂ v‖ ≤ L₁ * ‖u₁ - u₂‖)
    (hlip_v_grad : ∀ u v₁ v₂, ‖gradL u v₁ - gradL u v₂‖ ≤ L₁ * dist v₁ v₂)
    (hlip_v : ∀ v₁ v₂, |l xStar v₁ - l xStar v₂| ≤ L_v * dist v₁ v₂)
    (hl_int : ∀ u, Integrable (l u) (D xPS))
    (hlStar_int : Integrable (l xStar) (D xStar))
    (hgrad_int : ∀ u, Integrable (gradL u) (D u))
    (hgrad_xPS_int : ∀ u, Integrable (gradL u) (D xPS))
    (hA_pos : 0 < γ - ε * L₁)
    (hη_pos : 0 < η)
    (hη_lt : η < (γ - ε * L₁) / (L₁ * Real.sqrt (1 + ε ^ 2)) ^ 2)
    (hG : ∀ u, ‖G u - expectedGrad D gradL u‖ ≤ ξ)
    (hstep : ∀ r ≤ k, x (r + 1) = agdDescentStep η (G (x r)) (x r)) :
    let A := γ - ε * L₁
    let B := L₁ * Real.sqrt (1 + ε ^ 2)
    let C := Real.sqrt (1 - 2 * η * A + 2 * η ^ 2 * B ^ 2)
    0 < 1 - 2 * η * A + 2 * η ^ 2 * B ^ 2 ∧ C < 1 ∧
      ‖x (k + 1) - xStar‖ ≤
        2 * L_v * ε / γ +
          C ^ (k + 1) * ‖x 0 - xPS‖ + ξ * η * (1 - C ^ (k + 1)) / (1 - C) := by
  have hγ : 0 < γ := by
    have hεL₁ : 0 ≤ ε * L₁ := mul_nonneg hD.nonneg hL₁
    linarith
  have hconv := strconv_dist_stable hPS hdiff_exp hstrong hdiff hD hprob hL₁ hlip_x hlip_v_grad
    hgrad_int hgrad_xPS_int hA_pos hη_pos hη_lt hG hstep
  have hdist := stable_opt_distance convex_univ hγ hstrong hD hprob hLv hlip_v
    (fun u _ ↦ hl_int u) hlStar_int hPS (Set.mem_univ xStar) hmin
  refine ⟨hconv.1, hconv.2.1, ?_⟩
  have htri : ‖x (k + 1) - xStar‖ ≤ ‖x (k + 1) - xPS‖ + ‖xStar - xPS‖ := by
    calc ‖x (k + 1) - xStar‖
        = ‖(x (k + 1) - xPS) - (xStar - xPS)‖ := by abel_nf
      _ ≤ ‖x (k + 1) - xPS‖ + ‖xStar - xPS‖ := norm_sub_le _ _
  linarith [hconv.2.2, hdist]

end StableOptDistance

/-! ### 5. Price-Adjustment Cost Model (`coro::price-adj-converge`, Repaired) -/

section PriceAdjNewsvendor

private lemma hasFDerivAt_innerSL_real {f : ℝ → ℝ} {g x : ℝ}
    (hf : HasDerivAt f g x) : HasFDerivAt f (innerSL ℝ g) x := by
  refine hf.hasFDerivAt.congr_fderiv ?_
  exact ContinuousLinearMap.ext fun h ↦ by simp [mul_comm]

private lemma integrable_min_of_hasFiniteMoment {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : TauCeti.HasFiniteMoment 1 μ) (q : ℝ) :
    Integrable (fun d : ℝ ↦ min d q) μ := by
  refine hmom.integrable_of_lipschitzWith (K := 1) ?_
  refine LipschitzWith.of_dist_le_mul fun d₁ d₂ ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have h := abs_deriv_neg_priceAdjProfit_p_sub_d 0 0 0 q d₁ d₂
  have hrew : (-(min d₁ q) + 2 * (0 : ℝ) * (0 - 0)) - (-(min d₂ q) + 2 * 0 * (0 - 0)) =
      -(min d₁ q - min d₂ q) := by ring
  rw [hrew, abs_neg] at h
  exact h

private lemma integrable_max_sub_of_hasFiniteMoment {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : TauCeti.HasFiniteMoment 1 μ) (q : ℝ) :
    Integrable (fun d : ℝ ↦ max (q - d) 0) μ := by
  refine hmom.integrable_of_lipschitzWith (K := 1) ?_
  refine LipschitzWith.of_dist_le_mul fun d₁ d₂ ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total (q - d₁) 0 with h₁ | h₁ <;> rcases le_total (q - d₂) 0 with h₂ | h₂
  · rw [max_eq_right h₁, max_eq_right h₂, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [max_eq_right h₁, max_eq_left h₂, zero_sub, abs_neg, abs_of_nonneg h₂]
    linarith [le_abs_self (d₁ - d₂)]
  · rw [max_eq_left h₁, max_eq_right h₂, sub_zero, abs_of_nonneg h₁]
    linarith [neg_le_abs (d₁ - d₂)]
  · rw [max_eq_left h₁, max_eq_left h₂]
    have hrew : q - d₁ - (q - d₂) = -(d₁ - d₂) := by ring
    rw [hrew, abs_neg]

private lemma integrable_neg_priceAdjProfit_of_hasFiniteMoment {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hmom : TauCeti.HasFiniteMoment 1 μ) (c s γ pRef p q : ℝ) :
    Integrable (fun d : ℝ ↦ -priceAdjProfit c s γ pRef p q d) μ := by
  refine hmom.integrable_of_lipschitzWith (K := Real.toNNReal |p - s|) ?_
  refine LipschitzWith.of_dist_le_mul fun d₁ d₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (abs_nonneg _)]
  have hrew : -priceAdjProfit c s γ pRef p q d₁ - -priceAdjProfit c s γ pRef p q d₂ =
      -(priceAdjProfit c s γ pRef p q d₁ - priceAdjProfit c s γ pRef p q d₂) := by ring
  rw [hrew, abs_neg]
  exact abs_priceAdjProfit_sub_le_demand c s γ pRef p q d₁ d₂

private lemma integrable_deriv_neg_priceAdjProfit_of_hasFiniteMoment {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hmom : TauCeti.HasFiniteMoment 1 μ) (γ pRef p q : ℝ) :
    Integrable (fun d : ℝ ↦ -(min d q) + 2 * γ * (p - pRef)) μ :=
  (integrable_min_of_hasFiniteMoment hmom q).neg.add (integrable_const _)

private lemma hasFDerivAt_integral_neg_priceAdjProfit {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmom : TauCeti.HasFiniteMoment 1 μ) (c s γ pRef pPS q : ℝ) :
    HasFDerivAt (fun p' ↦ ∫ d, -priceAdjProfit c s γ pRef p' q d ∂μ)
      (innerSL ℝ (∫ d, (-(min d q) + 2 * γ * (pPS - pRef)) ∂μ)) pPS := by
  have hmin_int : Integrable (fun d : ℝ ↦ min d q) μ :=
    integrable_min_of_hasFiniteMoment hmom q
  have hmax_int : Integrable (fun d : ℝ ↦ max (q - d) 0) μ :=
    integrable_max_sub_of_hasFiniteMoment hmom q
  have hfun_eq : (fun p' : ℝ ↦ ∫ d, -priceAdjProfit c s γ pRef p' q d ∂μ) =
      fun p' : ℝ ↦ -(p' * (∫ d, min d q ∂μ)) +
        (c * q - s * (∫ d, max (q - d) 0 ∂μ)) + γ * (p' - pRef) ^ 2 := by
    ext p'
    have hpt : (fun d : ℝ ↦ -priceAdjProfit c s γ pRef p' q d) =
        fun d : ℝ ↦ -(p' * min d q) + (c * q - s * max (q - d) 0) + γ * (p' - pRef) ^ 2 := by
      ext d
      simp only [priceAdjProfit_apply, newsvendorProfit_apply]
      ring
    rw [hpt]
    have h1 : Integrable (fun d : ℝ ↦ -(p' * min d q)) μ := (hmin_int.const_mul p').neg
    have h2 : Integrable (fun d : ℝ ↦ c * q - s * max (q - d) 0) μ :=
      (integrable_const _).sub (hmax_int.const_mul s)
    have h12 : Integrable (fun d : ℝ ↦ -(p' * min d q) + (c * q - s * max (q - d) 0)) μ :=
      h1.add h2
    have h3 : Integrable (fun _d : ℝ ↦ γ * (p' - pRef) ^ 2) μ := integrable_const _
    have ha1 := integral_add h12 h3
    have ha2 := integral_add h1 h2
    have hsub := integral_sub (integrable_const (c * q)) (hmax_int.const_mul s)
    rw [ha1, ha2, hsub, integral_neg]
    simp [integral_const, integral_const_mul]
  have hderiv_val : (∫ d, (-(min d q) + 2 * γ * (pPS - pRef)) ∂μ) =
      -(∫ d, min d q ∂μ) + 2 * γ * (pPS - pRef) := by
    have hneg_int : Integrable (fun d : ℝ ↦ -(min d q)) μ := hmin_int.neg
    have hadd := integral_add hneg_int (integrable_const (2 * γ * (pPS - pRef)))
    rw [hadd, integral_neg]
    simp [integral_const]
  rw [hfun_eq, hderiv_val]
  refine hasFDerivAt_innerSL_real ?_
  have hd1 : HasDerivAt (fun p' : ℝ ↦ -(p' * (∫ d, min d q ∂μ))) (-(∫ d, min d q ∂μ)) pPS := by
    have h := ((hasDerivAt_id pPS).mul_const (∫ d, min d q ∂μ)).neg
    convert h using 1
    · ext p'
      simp
    · ring
  have hd2 : HasDerivAt (fun p' : ℝ ↦ γ * (p' - pRef) ^ 2) (2 * γ * (pPS - pRef)) pPS := by
    have hsub : HasDerivAt (fun p' : ℝ ↦ p' - pRef) 1 pPS := (hasDerivAt_id pPS).sub_const pRef
    convert (hsub.pow 2).const_mul γ using 1
    ring
  have hsum := (hd1.add_const (c * q - s * (∫ d, max (q - d) 0 ∂μ))).add hd2
  convert hsum using 1

private lemma isStablePoint_neg_priceAdjProfit {c s γ pRef q pPS : ℝ} {D : ℝ → Measure ℝ}
    (hpPS : IsMaxOn (fun p' ↦ ∫ d, priceAdjProfit c s γ pRef p' q d ∂(D pPS)) Set.univ pPS) :
    IsStablePoint D (fun p' d ↦ -priceAdjProfit c s γ pRef p' q d) Set.univ pPS := by
  rw [isStablePoint_iff]
  refine ⟨Set.mem_univ pPS, isMinOn_iff.mpr fun p' hp' ↦ ?_⟩
  have h := isMaxOn_iff.mp hpPS p' hp'
  simp only [integral_neg]
  linarith

private lemma isMinOn_neg_priceAdjProfit {c s γ pRef q pStar : ℝ} {D : ℝ → Measure ℝ}
    (hpStar : IsMaxOn (fun p' ↦ truePriceAdjObj c s γ pRef D p' q) Set.univ pStar) :
    IsMinOn (fun p' ↦ ∫ d, -priceAdjProfit c s γ pRef p' q d ∂(D p')) Set.univ pStar := by
  refine isMinOn_iff.mpr fun p' hp' ↦ ?_
  have h := isMaxOn_iff.mp hpStar p' hp'
  simp only [truePriceAdjObj_apply, integral_neg] at h ⊢
  linarith

private lemma norm_neg_sub_expectedGrad_priceAdj {γ pRef q ξ : ℝ} {D : ℝ → Measure ℝ} {G : ℝ → ℝ}
    (hG : ∀ p', |G p' - ∫ d, (min d q - 2 * γ * (p' - pRef)) ∂(D p')| ≤ ξ) (p' : ℝ) :
    ‖(-G p') - expectedGrad D (fun u d ↦ -(min d q) + 2 * γ * (u - pRef)) p'‖ ≤ ξ := by
  rw [expectedGrad_apply, Real.norm_eq_abs]
  have hint_neg : ∫ d, (-(min d q) + 2 * γ * (p' - pRef)) ∂(D p') =
      -(∫ d, (min d q - 2 * γ * (p' - pRef)) ∂(D p')) := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun d ↦ ?_)
    ring
  rw [hint_neg]
  have hrew : -G p' - -(∫ d, (min d q - 2 * γ * (p' - pRef)) ∂(D p')) =
      -(G p' - ∫ d, (min d q - 2 * γ * (p' - pRef)) ∂(D p')) := by ring
  rw [hrew, abs_neg]
  exact hG p'

/-- **Corollary `coro::price-adj-converge` (repaired with sharp constants)**: for the
price-adjustment cost newsvendor model with strong concavity `2 * γ` (`0 < γ`), gradient Lipschitz
constants `(L_x, L_g) = (2 * γ, 1)`, demand Lipschitz constant `pStar - s` (`s ≤ pStar`),
`A = 2 * γ - ε > 0`, `B = Real.sqrt ((2 * γ) ^ 2 + ε ^ 2)`, and step size `0 < η < A / B ^ 2`,
AGD ascent satisfies
`|p (k + 1) - pStar| ≤ (pStar - s) * ε / γ + C ^ (k + 1) * |p 0 - pPS| +`
`ξ * η * (1 - C ^ (k + 1)) / (1 - C)`. -/
theorem price_adj_convergence
    {c s γ pRef q ε η ξ pStar pPS : ℝ} {D : ℝ → Measure ℝ} {G : ℝ → ℝ} {p : ℕ → ℝ} {k : ℕ}
    (hγ : 0 < γ) (hsp : s ≤ pStar)
    (hD : IsEpsSensitive D ε)
    (hprob : ∀ p', IsProbabilityMeasure (D p'))
    (hmom : ∀ p', TauCeti.HasFiniteMoment 1 (D p'))
    (hA_pos : 0 < 2 * γ - ε)
    (hη_pos : 0 < η)
    (hη_lt : η < (2 * γ - ε) / (Real.sqrt ((2 * γ) ^ 2 + ε ^ 2)) ^ 2)
    (hG : ∀ p', |G p' - ∫ d, (min d q - 2 * γ * (p' - pRef)) ∂(D p')| ≤ ξ)
    (hstep : ∀ r ≤ k, p (r + 1) = agdAscentStep η (G (p r)) (p r))
    (hpStar : IsMaxOn (fun p' ↦ truePriceAdjObj c s γ pRef D p' q) Set.univ pStar)
    (hpPS : IsMaxOn (fun p' ↦ ∫ d, priceAdjProfit c s γ pRef p' q d ∂(D pPS)) Set.univ pPS) :
    let A := 2 * γ - ε
    let B := Real.sqrt ((2 * γ) ^ 2 + ε ^ 2)
    let C := Real.sqrt (1 - 2 * η * A + 2 * η ^ 2 * B ^ 2)
    0 < 1 - 2 * η * A + 2 * η ^ 2 * B ^ 2 ∧ C < 1 ∧
      |p (k + 1) - pStar| ≤
        (pStar - s) * ε / γ +
          C ^ (k + 1) * |p 0 - pPS| + ξ * η * (1 - C ^ (k + 1)) / (1 - C) := by
  intro A B C
  let l : ℝ → ℝ → ℝ := fun p' d ↦ -priceAdjProfit c s γ pRef p' q d
  let gradL : ℝ → ℝ → ℝ := fun p' d ↦ -(min d q) + 2 * γ * (p' - pRef)
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have hAB : A ≤ B := by
    have h1 : 2 * γ ≤ B := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 * γ)]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    linarith [hD.nonneg]
  have hrad_pos : 0 < 1 - 2 * η * A + 2 * η ^ 2 * B ^ 2 :=
    contraction_radicand_pos_of_le hA_pos.le hB_pos hAB
  have hstep_neg : ∀ r ≤ k, p (r + 1) = agdDescentStep η (-G (p r)) (p r) := fun r hr ↦ by
    rw [hstep r hr, agdAscentStep_apply, agdDescentStep_apply, smul_neg, sub_neg_eq_add]
  have hgen := dist_opt_bound_general (E := ℝ) (V := ℝ) (D := D) (l := l) (gradL := gradL)
    (G := fun p' ↦ -G p') (γ := 2 * γ) (ε := ε) (L_x := 2 * γ) (L_g := 1) (L_v := pStar - s)
    (η := η) (ξ := ξ) (x := p) (xPS := pPS) (xStar := pStar) (k := k)
    (by linarith) (isStablePoint_neg_priceAdjProfit hpPS) (isMinOn_neg_priceAdjProfit hpStar)
    (by
      rw [expectedGrad_apply]
      exact @hasFDerivAt_integral_neg_priceAdjProfit (D pPS) (hprob pPS) (hmom pPS)
        c s γ pRef pPS q)
    (fun d ↦ strongConvexOn_neg_priceAdjProfit_p c s γ pRef q d)
    (fun d p' ↦ hasFDerivAt_innerSL_real (hasDerivAt_neg_priceAdjProfit_p c s γ pRef p' q d))
    hD (hprob pPS) zero_le_one (sub_nonneg.mpr hsp)
    (fun p' d ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_deriv_neg_priceAdjProfit_p_sub_p,
        abs_of_pos hγ])
    (fun p' d₁ d₂ ↦ by
      rw [Real.norm_eq_abs, one_mul, Real.dist_eq]
      exact abs_deriv_neg_priceAdjProfit_p_sub_d γ pRef p' q d₁ d₂)
    (fun d₁ d₂ ↦ by
      have hrew : l pStar d₁ - l pStar d₂ =
          -(priceAdjProfit c s γ pRef pStar q d₁ - priceAdjProfit c s γ pRef pStar q d₂) := by
        dsimp only [l]; ring
      rw [hrew, abs_neg, Real.dist_eq]
      have h := abs_priceAdjProfit_sub_le_demand c s γ pRef pStar q d₁ d₂
      rwa [abs_of_nonneg (sub_nonneg.mpr hsp)] at h)
    (fun p' ↦ @integrable_neg_priceAdjProfit_of_hasFiniteMoment (D pPS) (hprob pPS) (hmom pPS)
      c s γ pRef p' q)
    (@integrable_neg_priceAdjProfit_of_hasFiniteMoment (D pStar) (hprob pStar) (hmom pStar)
      c s γ pRef pStar q)
    (fun p' ↦ @integrable_deriv_neg_priceAdjProfit_of_hasFiniteMoment (D p') (hprob p') (hmom p')
      γ pRef p' q)
    (fun p' ↦ @integrable_deriv_neg_priceAdjProfit_of_hasFiniteMoment (D pPS) (hprob pPS) (hmom pPS)
      γ pRef p' q)
    (by simpa [B] using hB_pos) hη_pos (by simpa [A, B] using hη_lt)
    (norm_neg_sub_expectedGrad_priceAdj hG) hstep_neg
  have hdiv_eq : 2 * (pStar - s) * ε / (2 * γ) = (pStar - s) * ε / γ := by
    have hγ0 : γ ≠ 0 := ne_of_gt hγ
    field_simp [hγ0]
  refine ⟨hrad_pos, ?_, ?_⟩
  · simpa [A, B, C] using hgen.1
  · have h2 := hgen.2
    simp only [Real.norm_eq_abs, mul_one, one_pow] at h2
    rwa [hdiv_eq] at h2

/-- **Corollary `coro::price-adj-converge` (unified `L₁ = max (2 * γ) 1` form)**: specialization
using a single gradient Lipschitz constant `L₁ = max (2 * γ) 1` matching the `L_1^c` parameter
structure of `analysis.tex:289-298`. -/
theorem price_adj_convergence_unified
    {c s γ pRef q ε η ξ pStar pPS : ℝ} {D : ℝ → Measure ℝ} {G : ℝ → ℝ} {p : ℕ → ℝ} {k : ℕ}
    (hγ : 0 < γ) (hsp : s ≤ pStar)
    (hD : IsEpsSensitive D ε)
    (hprob : ∀ p', IsProbabilityMeasure (D p'))
    (hmom : ∀ p', TauCeti.HasFiniteMoment 1 (D p'))
    (hA_pos : 0 < 2 * γ - ε * max (2 * γ) 1)
    (hη_pos : 0 < η)
    (hη_lt : η < (2 * γ - ε * max (2 * γ) 1) / (max (2 * γ) 1 * Real.sqrt (1 + ε ^ 2)) ^ 2)
    (hG : ∀ p', |G p' - ∫ d, (min d q - 2 * γ * (p' - pRef)) ∂(D p')| ≤ ξ)
    (hstep : ∀ r ≤ k, p (r + 1) = agdAscentStep η (G (p r)) (p r))
    (hpStar : IsMaxOn (fun p' ↦ truePriceAdjObj c s γ pRef D p' q) Set.univ pStar)
    (hpPS : IsMaxOn (fun p' ↦ ∫ d, priceAdjProfit c s γ pRef p' q d ∂(D pPS)) Set.univ pPS) :
    let L₁ := max (2 * γ) 1
    let A := 2 * γ - ε * L₁
    let B := L₁ * Real.sqrt (1 + ε ^ 2)
    let C := Real.sqrt (1 - 2 * η * A + 2 * η ^ 2 * B ^ 2)
    0 < 1 - 2 * η * A + 2 * η ^ 2 * B ^ 2 ∧ C < 1 ∧
      |p (k + 1) - pStar| ≤
        (pStar - s) * ε / γ +
          C ^ (k + 1) * |p 0 - pPS| + ξ * η * (1 - C ^ (k + 1)) / (1 - C) := by
  intro L₁ A B C
  let l : ℝ → ℝ → ℝ := fun p' d ↦ -priceAdjProfit c s γ pRef p' q d
  let gradL : ℝ → ℝ → ℝ := fun p' d ↦ -(min d q) + 2 * γ * (p' - pRef)
  have hstep_neg : ∀ r ≤ k, p (r + 1) = agdDescentStep η (-G (p r)) (p r) := fun r hr ↦ by
    rw [hstep r hr, agdAscentStep_apply, agdDescentStep_apply, smul_neg, sub_neg_eq_add]
  have hres := dist_opt_bound (E := ℝ) (V := ℝ) (D := D) (l := l) (gradL := gradL)
    (G := fun p' ↦ -G p') (γ := 2 * γ) (ε := ε) (L₁ := L₁) (L_v := pStar - s)
    (η := η) (ξ := ξ) (x := p) (xPS := pPS) (xStar := pStar) (k := k)
    (isStablePoint_neg_priceAdjProfit hpPS) (isMinOn_neg_priceAdjProfit hpStar)
    (by
      rw [expectedGrad_apply]
      exact @hasFDerivAt_integral_neg_priceAdjProfit (D pPS) (hprob pPS) (hmom pPS)
        c s γ pRef pPS q)
    (fun d ↦ strongConvexOn_neg_priceAdjProfit_p c s γ pRef q d)
    (fun d p' ↦ hasFDerivAt_innerSL_real (hasDerivAt_neg_priceAdjProfit_p c s γ pRef p' q d))
    hD (hprob pPS) (le_trans zero_le_one (le_max_right _ _)) (sub_nonneg.mpr hsp)
    (fun p₁ p₂ d ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_deriv_neg_priceAdjProfit_p_sub_p,
        abs_of_pos hγ]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    (fun p' d₁ d₂ ↦ by
      rw [Real.norm_eq_abs, Real.dist_eq]
      exact (abs_deriv_neg_priceAdjProfit_p_sub_d γ pRef p' q d₁ d₂).trans
        (by simpa using mul_le_mul_of_nonneg_right (le_max_right (2 * γ) 1) (abs_nonneg _)))
    (fun d₁ d₂ ↦ by
      have hrew : l pStar d₁ - l pStar d₂ =
          -(priceAdjProfit c s γ pRef pStar q d₁ - priceAdjProfit c s γ pRef pStar q d₂) := by
        dsimp only [l]; ring
      rw [hrew, abs_neg, Real.dist_eq]
      have h := abs_priceAdjProfit_sub_le_demand c s γ pRef pStar q d₁ d₂
      rwa [abs_of_nonneg (sub_nonneg.mpr hsp)] at h)
    (fun p' ↦ @integrable_neg_priceAdjProfit_of_hasFiniteMoment (D pPS) (hprob pPS) (hmom pPS)
      c s γ pRef p' q)
    (@integrable_neg_priceAdjProfit_of_hasFiniteMoment (D pStar) (hprob pStar) (hmom pStar)
      c s γ pRef pStar q)
    (fun p' ↦ @integrable_deriv_neg_priceAdjProfit_of_hasFiniteMoment (D p') (hprob p') (hmom p')
      γ pRef p' q)
    (fun p' ↦ @integrable_deriv_neg_priceAdjProfit_of_hasFiniteMoment (D pPS) (hprob pPS) (hmom pPS)
      γ pRef p' q)
    hA_pos hη_pos hη_lt (norm_neg_sub_expectedGrad_priceAdj hG) hstep_neg
  have hdiv_eq : 2 * (pStar - s) * ε / (2 * γ) = (pStar - s) * ε / γ := by
    have hγ0 : γ ≠ 0 := ne_of_gt hγ
    field_simp [hγ0]
  refine ⟨hres.1, hres.2.1, ?_⟩
  have h2 := hres.2.2
  simp only [Real.norm_eq_abs] at h2
  rwa [hdiv_eq] at h2

end PriceAdjNewsvendor

end Papers.arxiv_2304_13924
