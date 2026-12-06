module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Yannick
   Sire, "Nonlocal degenerate Isaacs operators: H&ouml;lder regularity", arXiv:2310.11111,
   https://arxiv.org/abs/2310.11111, DOI: https://doi.org/10.4310/mrl.260112002107. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundaryGreen.DistanceCollar
public import Papers.arxiv_2310_11111.InteriorRegularity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Topology.MetricSpace.Holder

/-!
# Liouville Theorem and Radial Classical Solutions for Nonlocal Isaacs Operators

This module establishes the Liouville property for bounded entire viscosity solutions of the
homogeneous strongly degenerate nonlocal Isaacs equation $\mathcal{I} u = 0$ in $\mathbb{R}^N$
when $s \in (s_0, 1)$, deduced by dilation rescaling and the quantitative interior $C^{0,\alpha}$
estimate on concentric balls. It also constructs a compactly supported radial $C^3$ bump function
on $\mathbb{R}^N$ whose Isaacs operator is globally bounded and Lipschitz continuous for every
$s \in (0, 1)$, yielding explicit non-constant classical and viscosity solutions of the
homogeneous exterior Dirichlet problem on the unit ball under standard Lean axioms.

## Main declarations

* **Entire viscosity solutions and Liouville property**:
  `IsViscositySolution.continuous_of_univ`, `isViscositySolution_const_zero`,
  `abs_sub_le_div_rpow_of_entire_isViscositySolution`, `eq_of_entire_isViscositySolution`,
  `exists_const_of_entire_isViscositySolution`, `liouville_of_entire_isViscositySolution`.
* **Compactly supported radial $C^3$ Dirichlet solutions**:
  `radialBump`, `radialBump_def`, `radialBump_apply`, `radialBump_zero`,
  `radialBump_eq_zero_of_one_le_norm`, `radialBump_nonneg`, `radialBump_le_one`,
  `isBounded_range_radialBump`, `contDiff_three_radialBump`, `contDiff_two_radialBump`,
  `isBounded_range_isaacsOp_radialBump`, `isLip_isaacsOp_radialBump`,
  `continuous_isaacsOp_radialBump`, `isDirichletViscositySolution_radialBump_unitBall`,
  `exists_nonconstant_dirichlet_solution_unitDisk2D`.

## Source correspondence

Read against `main.tex`:

* `\label{th2Intro}`, `\label{Leq2}`: `IsViscositySolution.continuous_of_univ`,
  `isViscositySolution_const_zero`, `abs_sub_le_div_rpow_of_entire_isViscositySolution`,
  `eq_of_entire_isViscositySolution`, `exists_const_of_entire_isViscositySolution`,
  `liouville_of_entire_isViscositySolution`.
* `\label{eq3}`, `\label{eqDir2}`: `radialBump`, `contDiff_three_radialBump`,
  `isBounded_range_isaacsOp_radialBump`, `continuous_isaacsOp_radialBump`,
  `isDirichletViscositySolution_radialBump_unitBall`,
  `exists_nonconstant_dirichlet_solution_unitDisk2D`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory PaperLib Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2310_11111

/-! ### 1. Liouville theorem for bounded entire viscosity solutions -/

/-- Every entire viscosity solution of $\mathcal{I} u = f$ in $\mathbb{R}^N$ is globally
continuous on $\mathbb{R}^N$. -/
theorem IsViscositySolution.continuous_of_univ {N : ℕ} {s : ℝ}
    {f u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsViscositySolution s Set.univ f u) :
    Continuous u :=
  continuousOn_univ.mp hu.continuousOn

/-- Every constant function on $\mathbb{R}^N$ is an entire viscosity solution of the homogeneous
equation $\mathcal{I} u = 0$ for `0 < s < 1`. -/
theorem isViscositySolution_const_zero {N : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (c : ℝ) :
    IsViscositySolution s Set.univ 0 (fun _ : EuclideanSpace ℝ (Fin N) ↦ c) := by
  refine isViscositySolution_of_classical isOpen_univ hs₀ hs₁ measurable_const ?_
    contDiffOn_const (fun x _ ↦ isaacsOp_const s c x)
  refine (Bornology.isBounded_singleton (x := c)).subset ?_
  rintro _ ⟨_, rfl⟩
  exact Set.mem_singleton c

private lemma supNorm_comp_smul {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u)) {R : ℝ} (hR : 0 < R) :
    MeasureTheory.supNorm (fun y ↦ u (R • y)) = MeasureTheory.supNorm u := by
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hu_bdd
  have hbdd_u : BddAbove (Set.range fun x ↦ |u x|) := ⟨B, by
    rintro _ ⟨x, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hB ⟨x, rfl⟩⟩
  have hbdd_v : BddAbove (Set.range fun y ↦ |u (R • y)|) := ⟨B, by
    rintro _ ⟨y, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hB ⟨R • y, rfl⟩⟩
  refine le_antisymm
    (MeasureTheory.supNorm_le (MeasureTheory.supNorm_nonneg u)
      (fun y ↦ MeasureTheory.abs_le_supNorm hbdd_u (R • y)))
    (MeasureTheory.supNorm_le (MeasureTheory.supNorm_nonneg fun y ↦ u (R • y)) (fun x ↦ ?_))
  simpa only [smul_inv_smul₀ hR.ne'] using MeasureTheory.abs_le_supNorm hbdd_v (R⁻¹ • x)

/-- Quantitative rescaled Hölder estimate on `Metric.ball 0 R` (`R > 0`) for bounded entire
viscosity solutions of $\mathcal{I} u = 0$ in $\mathbb{R}^N$ when `s ∈ (thresholdS0, 1)`:
for all `x, y ∈ Metric.ball 0 R`, `|u x - u y| ≤ (C / R ^ α) * ‖x - y‖ ^ α` where
`α = holderExpOf s` and `C` depends only on `s`, the unit/radius-2 ball separation, and
`MeasureTheory.supNorm u`. -/
theorem abs_sub_le_div_rpow_of_entire_isViscositySolution {N : ℕ} {s : ℝ}
    (hs₀ : thresholdS0 < s) (hs₁ : s < 1) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u)) (hu : IsViscositySolution s Set.univ 0 u)
    {R : ℝ} (hR : 0 < R) {x y : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)
    (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) :
    |u x - u y| ≤
      (interiorHolderConst s
        (Metric.setDist (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
          (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 2)))
        (MeasureTheory.supNorm u) 0 / R ^ holderExpOf s) * ‖x - y‖ ^ holderExpOf s := by
  let v : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ u (R • z)
  have hv : IsViscositySolution s Set.univ 0 v := hu.comp_smul hR
  have hv_bdd : Bornology.IsBounded (Set.range v) :=
    hu_bdd.subset (by rintro _ ⟨z, rfl⟩; exact ⟨R • z, rfl⟩)
  set ω : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 1
  set ω' : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 2
  have hω_sub : closure ω ⊆ ω' :=
    Metric.closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))
  have hω'_cpt : IsCompact (closure ω') :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 2).of_isClosed_subset
      isClosed_closure Metric.closure_ball_subset_closedBall
  obtain ⟨K, hH, _, hsum⟩ := holderOnWith_of_compactlyContained hs₀ hs₁ isOpen_univ
    continuousOn_const hv_bdd hv Metric.isOpen_ball hω_sub hω'_cpt (Set.subset_univ _)
  have hzero_lp : MeasureTheory.eLpNorm (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ))
      ∞ (volume.restrict (Metric.ball 0 2)) = 0 := MeasureTheory.eLpNorm_fun_zero
  change MeasureTheory.supNorm v + (K : ℝ) ≤
      interiorHolderConst s (Metric.setDist ω (frontier (Metric.ball 0 2)))
        (MeasureTheory.supNorm v)
        (MeasureTheory.eLpNorm (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ))
          ∞ (volume.restrict (Metric.ball 0 2))).toReal at hsum
  rw [hzero_lp, ENNReal.toReal_zero, supNorm_comp_smul hu_bdd hR] at hsum
  have hK_le : (K : ℝ) ≤
      interiorHolderConst s (Metric.setDist ω (frontier ω')) (MeasureTheory.supNorm u) 0 := by
    linarith [MeasureTheory.supNorm_nonneg u]
  have hmem_unit : ∀ {z : EuclideanSpace ℝ (Fin N)}, z ∈ Metric.ball 0 R → R⁻¹ • z ∈ ω := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact (inv_mul_lt_iff₀ hR).mpr (by simpa only [mul_one] using hz)
  set α : ℝ := holderExpOf s
  have hα_pos : 0 < α := holderExpOf_pos hs₀ hs₁
  have hdist := holderOnWith_iff_dist_le.mp hH (R⁻¹ • x) (hmem_unit hx) (R⁻¹ • y) (hmem_unit hy)
  have hvx : v (R⁻¹ • x) = u x := by dsimp only [v]; rw [smul_inv_smul₀ hR.ne']
  have hvy : v (R⁻¹ • y) = u y := by dsimp only [v]; rw [smul_inv_smul₀ hR.ne']
  have hα_coe : ((α.toNNReal : ℝ≥0) : ℝ) = α := Real.coe_toNNReal α hα_pos.le
  have hd_eq : dist (R⁻¹ • x) (R⁻¹ • y) = ‖x - y‖ / R := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      inv_mul_eq_div]
  rw [Real.dist_eq, hvx, hvy, hα_coe, hd_eq, Real.div_rpow (norm_nonneg _) hR.le] at hdist
  have hnonneg : 0 ≤ ‖x - y‖ ^ α / R ^ α :=
    div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_pos_of_pos hR _).le
  calc |u x - u y|
      ≤ (K : ℝ) * (‖x - y‖ ^ α / R ^ α) := hdist
    _ ≤ interiorHolderConst s (Metric.setDist ω (frontier ω')) (MeasureTheory.supNorm u) 0 *
          (‖x - y‖ ^ α / R ^ α) := mul_le_mul_of_nonneg_right hK_le hnonneg
    _ = (interiorHolderConst s (Metric.setDist ω (frontier ω')) (MeasureTheory.supNorm u) 0 /
          R ^ α) * ‖x - y‖ ^ α := by ring

/-- Pointwise constancy for bounded entire viscosity solutions of $\mathcal{I} u = 0$ in
$\mathbb{R}^N$ when `s ∈ (thresholdS0, 1)`: `u x = u y` for all `x, y ∈ ℝ^N`. -/
theorem eq_of_entire_isViscositySolution {N : ℕ} {s : ℝ}
    (hs₀ : thresholdS0 < s) (hs₁ : s < 1) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u)) (hu : IsViscositySolution s Set.univ 0 u)
    (x y : EuclideanSpace ℝ (Fin N)) :
    u x = u y := by
  set C : ℝ := interiorHolderConst s
    (Metric.setDist (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
      (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 2)))
    (MeasureTheory.supNorm u) 0
  set α : ℝ := holderExpOf s
  have hα_pos : 0 < α := holderExpOf_pos hs₀ hs₁
  have hlim : Tendsto (fun R : ℝ ↦ (C * ‖x - y‖ ^ α) / R ^ α) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hα_pos)
  have hev : ∀ᶠ R : ℝ in atTop, |u x - u y| ≤ (C * ‖x - y‖ ^ α) / R ^ α := by
    filter_upwards [eventually_gt_atTop (max ‖x‖ ‖y‖)] with R hR_gt
    have hx_lt : ‖x‖ < R := (le_max_left _ _).trans_lt hR_gt
    have hy_lt : ‖y‖ < R := (le_max_right _ _).trans_lt hR_gt
    have hR_pos : 0 < R := (norm_nonneg x).trans_lt hx_lt
    have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R := by
      rwa [Metric.mem_ball, dist_zero_right]
    have hy_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R := by
      rwa [Metric.mem_ball, dist_zero_right]
    have hle := abs_sub_le_div_rpow_of_entire_isViscositySolution hs₀ hs₁ hu_bdd hu hR_pos
      hx_ball hy_ball
    rwa [div_mul_eq_mul_div] at hle
  have hle_zero : |u x - u y| ≤ 0 := ge_of_tendsto hlim hev
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle_zero)

/-- Existential pointwise constancy for bounded entire viscosity solutions of $\mathcal{I} u = 0$
in $\mathbb{R}^N$ when `s ∈ (thresholdS0, 1)`. -/
theorem exists_const_of_entire_isViscositySolution {N : ℕ} {s : ℝ}
    (hs₀ : thresholdS0 < s) (hs₁ : s < 1) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u)) (hu : IsViscositySolution s Set.univ 0 u) :
    ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin N), u x = c :=
  ⟨u 0, fun x ↦ eq_of_entire_isViscositySolution hs₀ hs₁ hu_bdd hu x 0⟩

/-- Liouville theorem for strongly degenerate nonlocal Isaacs equations: if `s ∈ (thresholdS0, 1)`
and `u` is a bounded entire viscosity solution of $\mathcal{I} u = 0$ in $\mathbb{R}^N$, then `u`
is a constant function. -/
theorem liouville_of_entire_isViscositySolution {N : ℕ} {s : ℝ}
    (hs : s ∈ Set.Ioo thresholdS0 1) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u)) (hu : IsViscositySolution s Set.univ 0 u) :
    ∃ c : ℝ, u = Function.const (EuclideanSpace ℝ (Fin N)) c := by
  obtain ⟨c, hc⟩ := exists_const_of_entire_isViscositySolution hs.1 hs.2 hu_bdd hu
  exact ⟨c, funext hc⟩

/-! ### 2. Smooth compactly supported radial classical/viscosity solutions on the unit ball -/

section RadialBump

/-- Compactly supported radial $C^3$ bump function `x ↦ (max (1 - ‖x‖^2) 0)^4` on `ℝ^N`, equal to
`1` at the origin, strictly positive on `Metric.ball 0 1`, and vanishing identically outside
`Metric.ball 0 1`. -/
noncomputable def radialBump {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (max (1 - ‖x‖ ^ 2) 0) ^ 4

/-- Definitional formula for `radialBump`. -/
theorem radialBump_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    radialBump x = (max (1 - ‖x‖ ^ 2) 0) ^ 4 := by
  rfl

/-- Evaluation lemma for `radialBump`. -/
@[simp, grind =]
theorem radialBump_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    radialBump x = (max (1 - ‖x‖ ^ 2) 0) ^ 4 := by
  rfl

/-- At the origin, `radialBump 0 = 1`. -/
theorem radialBump_zero {N : ℕ} : radialBump (0 : EuclideanSpace ℝ (Fin N)) = 1 := by
  simp [radialBump_apply]

/-- Outside the open unit ball (`1 ≤ ‖x‖`), `radialBump x = 0`. -/
theorem radialBump_eq_zero_of_one_le_norm {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : 1 ≤ ‖x‖) : radialBump x = 0 := by
  rw [radialBump_apply]
  have hsq : 1 ≤ ‖x‖ ^ 2 := by nlinarith
  rw [max_eq_right (by linarith), zero_pow (by decide)]

/-- `radialBump` is everywhere nonnegative. -/
theorem radialBump_nonneg {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ radialBump x := by
  rw [radialBump_apply]
  positivity

/-- `radialBump` is bounded above by `1` everywhere on `ℝ^N`. -/
theorem radialBump_le_one {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : radialBump x ≤ 1 := by
  rw [radialBump_apply]
  exact pow_le_one₀ (le_max_right _ _) (max_le (by linarith [sq_nonneg ‖x‖]) zero_le_one)

/-- `radialBump` has bounded range on `ℝ^N`. -/
theorem isBounded_range_radialBump {N : ℕ} : Bornology.IsBounded (Set.range (@radialBump N)) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := 1)).subset ?_
  rintro _ ⟨x, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (radialBump_nonneg x)]
  exact radialBump_le_one x

private def cutoffPow (m : ℕ) (t : ℝ) : ℝ :=
  (max (1 - t) 0) ^ m

private lemma hasDerivAt_cutoffPow_succ {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    HasDerivAt (cutoffPow (k + 1)) (-(↑(k + 1) : ℝ) * cutoffPow k t) t := by
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · have hev : cutoffPow (k + 1) =ᶠ[𝓝 t] fun s : ℝ ↦ (1 - s) ^ (k + 1) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s (hs : s < 1)
      simp only [cutoffPow, max_eq_left (by linarith : 0 ≤ 1 - s)]
    have hd : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (k + 1))
        (-(↑(k + 1) : ℝ) * cutoffPow k t) t := by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow (k + 1)
      have hmax : max (1 - t) 0 = 1 - t := max_eq_left (by linarith)
      refine h1.congr_deriv ?_
      simp only [cutoffPow, hmax, Pi.sub_apply, id_eq, Nat.add_sub_cancel]
      ring
    exact hd.congr_of_eventuallyEq hev
  · have hk0 : k ≠ 0 := by omega
    have hval0 : -(↑(k + 1) : ℝ) * cutoffPow k 1 = 0 := by
      simp [cutoffPow, zero_pow hk0]
    rw [hval0, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hc zero_lt_one)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hh_c : |h| ≤ c := (hh.trans_le (min_le_left _ _)).le
    have hh_1 : |h| ≤ 1 := (hh.trans_le (min_le_right _ _)).le
    have h1 : cutoffPow (k + 1) 1 = 0 := by simp [cutoffPow]
    rw [h1, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
    have hcf : cutoffPow (k + 1) (1 + h) = (max (-h) 0) ^ (k + 1) := by
      simp only [cutoffPow, show 1 - (1 + h) = -h by ring]
    rw [hcf, abs_of_nonneg (by positivity)]
    have hmax_le : max (-h) 0 ≤ |h| := max_le (neg_le_abs h) (abs_nonneg h)
    have hpow_le : (max (-h) 0) ^ (k + 1) ≤ |h| ^ (k + 1) :=
      pow_le_pow_left₀ (le_max_right _ _) hmax_le (k + 1)
    have hsplit : |h| ^ (k + 1) = |h| ^ (k - 1) * |h| * |h| := by
      rw [← pow_succ, ← pow_succ, show k - 1 + 1 = k by omega]
    have hkm1 : |h| ^ (k - 1) ≤ 1 := pow_le_one₀ (abs_nonneg h) hh_1
    have hprod : |h| ^ (k - 1) * |h| ≤ c := by
      calc |h| ^ (k - 1) * |h| ≤ 1 * |h| :=
            mul_le_mul_of_nonneg_right hkm1 (abs_nonneg h)
        _ = |h| := one_mul _
        _ ≤ c := hh_c
    exact hpow_le.trans (by rw [hsplit]; exact mul_le_mul_of_nonneg_right hprod (abs_nonneg h))
  · have hk0 : k ≠ 0 := by omega
    have hev : cutoffPow (k + 1) =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 1 < s)
      simp only [cutoffPow, max_eq_right (by linarith : 1 - s ≤ 0), zero_pow (Nat.succ_ne_zero k)]
    have hval0 : -(↑(k + 1) : ℝ) * cutoffPow k t = 0 := by
      simp only [cutoffPow, max_eq_right (by linarith : 1 - t ≤ 0), zero_pow hk0, mul_zero]
    rw [hval0]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private lemma contDiff_cutoffPow_succ {k n : ℕ} (hk : 1 ≤ k)
    (h : ContDiff ℝ n (cutoffPow k)) : ContDiff ℝ (n + 1 : ℕ) (cutoffPow (k + 1)) := by
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  have hd : ∀ t, HasDerivAt (cutoffPow (k + 1)) (-(↑(k + 1) : ℝ) * cutoffPow k t) t :=
    hasDerivAt_cutoffPow_succ hk
  have hderiv : deriv (cutoffPow (k + 1)) = fun t ↦ -(↑(k + 1) : ℝ) * cutoffPow k t :=
    funext fun t ↦ (hd t).deriv
  refine ⟨fun t ↦ (hd t).differentiableAt, fun hω ↦ by simp at hω, ?_⟩
  rw [hderiv]
  exact contDiff_const.mul h

private lemma contDiff_three_cutoffPow_four : ContDiff ℝ 3 (cutoffPow 4) := by
  have h0 : ContDiff ℝ (0 : ℕ) (cutoffPow 1) := by
    rw [Nat.cast_zero, contDiff_zero]
    have heq : cutoffPow 1 = fun t : ℝ ↦ max (1 - t) 0 := funext fun t ↦ pow_one _
    rw [heq]
    exact (continuous_const.sub continuous_id).max continuous_const
  have h1 := contDiff_cutoffPow_succ (by decide : 1 ≤ 1) h0
  have h2 := contDiff_cutoffPow_succ (by decide : 1 ≤ 2) h1
  exact contDiff_cutoffPow_succ (by decide : 1 ≤ 3) h2

/-- The radial bump function `radialBump` is globally of class $C^3$ on $\mathbb{R}^N$. -/
theorem contDiff_three_radialBump {N : ℕ} : ContDiff ℝ 3 (@radialBump N) := by
  have heq : (@radialBump N) = cutoffPow 4 ∘ fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2 :=
    rfl
  rw [heq]
  exact contDiff_three_cutoffPow_four.comp (contDiff_norm_sq ℝ)

/-- The radial bump function `radialBump` is globally of class $C^2$ on $\mathbb{R}^N$. -/
theorem contDiff_two_radialBump {N : ℕ} : ContDiff ℝ 2 (@radialBump N) :=
  contDiff_three_radialBump.of_le (by norm_num)

private lemma fderiv_eq_zero_of_eq_zero_on_open {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {V : Set E} (hV : IsOpen V)
    {g : E → F} (hg : ∀ x ∈ V, g x = 0) {x : E} (hx : x ∈ V) :
    fderiv ℝ g x = 0 := by
  have heq : g =ᶠ[𝓝 x] Function.const E (0 : F) :=
    Filter.eventuallyEq_of_mem (hV.mem_nhds hx) hg
  rw [heq.fderiv_eq, fderiv_const]
  rfl

private lemma exists_norm_le_of_eq_zero_outside_unitBall {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] {g : EuclideanSpace ℝ (Fin N) → F} (hg : Continuous g)
    (hzero : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, g x = 0) :
    ∃ M ≥ 0, ∀ x : EuclideanSpace ℝ (Fin N), ‖g x‖ ≤ M := by
  obtain ⟨x_max, _, hx_max⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ (continuous_norm.comp hg).continuousOn
  refine ⟨‖g x_max‖, norm_nonneg (g x_max), fun x ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1
  · exact hx_max hx
  · rw [hzero x hx, norm_zero]
    exact norm_nonneg (g x_max)

private lemma radialBump_derivative_bounds {N : ℕ} :
    ∃ M₁ ≥ 0, ∃ M₂ ≥ 0, ∃ M₃ ≥ 0,
      (∀ z h : EuclideanSpace ℝ (Fin N), ‖radialBump (z + h) - radialBump z‖ ≤ M₁ * ‖h‖) ∧
      (∀ z : EuclideanSpace ℝ (Fin N), ‖fderiv ℝ (@radialBump N) z‖ ≤ M₁) ∧
      (∀ z : EuclideanSpace ℝ (Fin N), ‖fderiv ℝ (fderiv ℝ (@radialBump N)) z‖ ≤ M₂) ∧
      (∀ z h : EuclideanSpace ℝ (Fin N),
        ‖fderiv ℝ (fderiv ℝ (@radialBump N)) (z + h) -
          fderiv ℝ (fderiv ℝ (@radialBump N)) z‖ ≤ M₃ * ‖h‖) := by
  set u : EuclideanSpace ℝ (Fin N) → ℝ := @radialBump N
  have hc3 : ContDiff ℝ ((2 : ℕ) + 1) u := contDiff_three_radialBump
  have h1 := (contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := (2 : ℕ))).mp hc3
  have h2 := (contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := (1 : ℕ))).mp h1.2.2
  have h3 := (contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := (0 : ℕ))).mp h2.2.2
  set V : Set (EuclideanSpace ℝ (Fin N)) := (Metric.closedBall 0 1)ᶜ
  have hV : IsOpen V := Metric.isClosed_closedBall.isOpen_compl
  have hu0 : ∀ x ∈ V, u x = 0 := fun x hx ↦ by
    apply radialBump_eq_zero_of_one_le_norm
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.le
  have hd1_0 : ∀ x ∈ V, fderiv ℝ u x = 0 :=
    fun x hx ↦ fderiv_eq_zero_of_eq_zero_on_open hV hu0 hx
  have hd2_0 : ∀ x ∈ V, fderiv ℝ (fderiv ℝ u) x = 0 :=
    fun x hx ↦ fderiv_eq_zero_of_eq_zero_on_open hV hd1_0 hx
  have hd3_0 : ∀ x ∈ V, fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x = 0 :=
    fun x hx ↦ fderiv_eq_zero_of_eq_zero_on_open hV hd2_0 hx
  obtain ⟨M₁, hM₁, hb₁⟩ := exists_norm_le_of_eq_zero_outside_unitBall h1.2.2.continuous hd1_0
  obtain ⟨M₂, hM₂, hb₂⟩ := exists_norm_le_of_eq_zero_outside_unitBall h2.2.2.continuous hd2_0
  obtain ⟨M₃, hM₃, hb₃⟩ := exists_norm_le_of_eq_zero_outside_unitBall h3.2.2.continuous hd3_0
  refine ⟨M₁, hM₁, M₂, hM₂, M₃, hM₃, ?_, hb₁, hb₂, ?_⟩
  · intro z h
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
      (fun x _ ↦ h1.1 x) (fun x _ ↦ hb₁ x) convex_univ (mem_univ z) (mem_univ (z + h))
    simpa only [add_sub_cancel_left] using hmv
  · intro z h
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
      (fun x _ ↦ h3.1 x) (fun x _ ↦ hb₃ x) convex_univ (mem_univ z) (mem_univ (z + h))
    simpa only [add_sub_cancel_left] using hmv

private lemma secondDiff_le_of_global_hessian_bound {N : ℕ}
    {w : EuclideanSpace ℝ (Fin N) → ℝ} {B₂ : ℝ} (hw : ContDiff ℝ 2 w) (hB₂_nn : 0 ≤ B₂)
    (hB₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ w) z‖ ≤ B₂) (y : EuclideanSpace ℝ (Fin N))
    {ξ : EuclideanSpace ℝ (Fin N)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    |secondDiff w y (τ • ξ)| ≤ 2 * B₂ * τ ^ 2 := by
  have hξ_norm : ‖ξ‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using hξ
  have hc2 : ContDiff ℝ ((1 : ℕ) + 1) w := hw
  have h1 := (contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := (1 : ℕ))).mp hc2
  have h2 := (contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := (0 : ℕ))).mp h1.2.2
  have hlip_grad : ∀ a b : EuclideanSpace ℝ (Fin N),
      ‖fderiv ℝ w b - fderiv ℝ w a‖ ≤ B₂ * ‖b - a‖ := fun a b ↦
    Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
      (fun z _ ↦ h2.1 z) (fun z _ ↦ hB₂ z) convex_univ (mem_univ a) (mem_univ b)
  let ϕ : ℝ → ℝ := fun t ↦ w (y + t • ξ) + w (y - t • ξ) - 2 * w y
  have hϕ_deriv : ∀ t : ℝ,
      HasDerivAt ϕ ((fderiv ℝ w (y + t • ξ) - fderiv ℝ w (y - t • ξ)) ξ) t := by
    intro t
    have hl_pos : HasDerivAt (fun u : ℝ ↦ y + u • ξ) ξ t := by
      have h := ((hasDerivAt_id' t).smul_const ξ).const_add y
      rwa [one_smul] at h
    have hl_neg : HasDerivAt (fun u : ℝ ↦ y - u • ξ) (-ξ) t := by
      have h := (hasDerivAt_const t y).sub ((hasDerivAt_id' t).smul_const ξ)
      rwa [one_smul, zero_sub] at h
    have hd_pos := (h1.1 (y + t • ξ)).hasFDerivAt.comp_hasDerivAt t hl_pos
    have hd_neg := (h1.1 (y - t • ξ)).hasFDerivAt.comp_hasDerivAt t hl_neg
    have hsum := (hd_pos.add hd_neg).sub_const (2 * w y)
    refine hsum.congr_deriv ?_
    rw [sub_apply, map_neg]
    ring
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) τ,
      ‖(fderiv ℝ w (y + t • ξ) - fderiv ℝ w (y - t • ξ)) ξ‖ ≤ 2 * B₂ * τ := by
    intro t ht
    calc ‖(fderiv ℝ w (y + t • ξ) - fderiv ℝ w (y - t • ξ)) ξ‖
        ≤ ‖fderiv ℝ w (y + t • ξ) - fderiv ℝ w (y - t • ξ)‖ * ‖ξ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (B₂ * ‖(y + t • ξ) - (y - t • ξ)‖) * 1 := by
          rw [hξ_norm]
          gcongr
          exact hlip_grad (y - t • ξ) (y + t • ξ)
      _ = 2 * B₂ * t := by
          have hvec : (y + t • ξ) - (y - t • ξ) = (2 * t) • ξ := by
            rw [add_sub_sub_cancel, ← add_smul]
            ring_nf
          rw [hvec, norm_smul, Real.norm_of_nonneg (by linarith [ht.1]), hξ_norm, mul_one]
          ring
      _ ≤ 2 * B₂ * τ := by gcongr; exact ht.2
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := ϕ) (f' := fun t ↦ (fderiv ℝ w (y + t • ξ) - fderiv ℝ w (y - t • ξ)) ξ)
    (s := Set.Icc 0 τ) (fun t _ ↦ (hϕ_deriv t).hasDerivWithinAt) hbound
    (convex_Icc 0 τ) ⟨le_rfl, hτ⟩ ⟨hτ, le_rfl⟩
  have hϕ0 : ϕ 0 = 0 := by simp [ϕ]; ring
  have hϕτ : ϕ τ = secondDiff w y (τ • ξ) := by simp [ϕ, secondDiff_apply]
  rw [hϕτ, hϕ0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_of_nonneg hτ] at hmv
  exact hmv.trans_eq (by ring)

private lemma global_c2_directionalFracOp_bound {N : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} {B₀ B₂ : ℝ} (hw : ContDiff ℝ 2 w)
    (_hB₀_nn : 0 ≤ B₀) (hB₀ : ∀ z, |w z| ≤ B₀) (hB₂_nn : 0 ≤ B₂)
    (hB₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ w) z‖ ≤ B₂) (y : EuclideanSpace ℝ (Fin N))
    {ξ : EuclideanSpace ℝ (Fin N)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    IntegrableOn (fun τ : ℝ ↦ secondDiff w y (τ • ξ) / τ ^ (1 + 2 * s)) (Set.Ioi 0) ∧
      |directionalFracOp s ξ w y| ≤
        Real.fracLaplacianConst (2 * s) * (B₂ / (1 - s) + 2 * B₀ / s) := by
  let g : ℝ → ℝ := fun τ ↦
    if τ ≤ 1 then (2 * B₂) * τ ^ (1 - 2 * s) else (4 * B₀) * τ ^ (-(1 + 2 * s))
  have h1 : IntegrableOn (fun τ : ℝ ↦ (2 * B₂) * τ ^ (1 - 2 * s)) (Set.Ioc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - 2 * s))).const_mul (2 * B₂)
  have h2 : IntegrableOn (fun τ : ℝ ↦ (4 * B₀) * τ ^ (-(1 + 2 * s))) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + 2 * s) < -1) zero_lt_one).const_mul (4 * B₀)
  have hg1_eq : EqOn g (fun τ : ℝ ↦ (2 * B₂) * τ ^ (1 - 2 * s)) (Set.Ioc 0 1) :=
    fun τ hτ ↦ by dsimp only [g]; simp only [hτ.2, ↓reduceIte]
  have hg2_eq : EqOn g (fun τ : ℝ ↦ (4 * B₀) * τ ^ (-(1 + 2 * s))) (Set.Ioi 1) :=
    fun τ (hτ : 1 < τ) ↦ by dsimp only [g]; simp only [not_le.mpr hτ, ↓reduceIte]
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact IntegrableOn.union (h1.congr_fun hg1_eq.symm measurableSet_Ioc)
      (h2.congr_fun hg2_eq.symm measurableSet_Ioi)
  have hdom : ∀ τ ∈ Set.Ioi (0 : ℝ),
      ‖secondDiff w y (τ • ξ) / τ ^ (1 + 2 * s)‖ ≤ g τ := by
    intro τ (hτ : 0 < τ)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ _)]
    dsimp only [g]
    split_ifs with hle
    · calc |secondDiff w y (τ • ξ)| / τ ^ (1 + 2 * s)
          ≤ (2 * B₂ * τ ^ 2) / τ ^ (1 + 2 * s) :=
            div_le_div_of_nonneg_right
              (secondDiff_le_of_global_hessian_bound hw hB₂_nn hB₂ y hξ hτ.le)
              (Real.rpow_pos_of_pos hτ _).le
        _ = (2 * B₂) * τ ^ (1 - 2 * s) := by
            rw [mul_div_assoc, ← Real.rpow_two τ, ← Real.rpow_sub hτ]
            congr 2; ring
    · have h4B₀ : |secondDiff w y (τ • ξ)| ≤ 4 * B₀ := by
        rw [secondDiff_apply]
        calc |w (y + τ • ξ) + w (y - τ • ξ) - 2 * w y|
            ≤ |w (y + τ • ξ) + w (y - τ • ξ)| + |2 * w y| := abs_sub _ _
          _ ≤ (|w (y + τ • ξ)| + |w (y - τ • ξ)|) + 2 * |w y| := by
              rw [abs_mul, abs_two]; gcongr; exact abs_add_le _ _
          _ ≤ (B₀ + B₀) + 2 * B₀ := by linarith [hB₀ (y + τ • ξ), hB₀ (y - τ • ξ), hB₀ y]
          _ = 4 * B₀ := by ring
      calc |secondDiff w y (τ • ξ)| / τ ^ (1 + 2 * s)
          ≤ (4 * B₀) / τ ^ (1 + 2 * s) :=
            div_le_div_of_nonneg_right h4B₀ (Real.rpow_pos_of_pos hτ _).le
        _ = (4 * B₀) * τ ^ (-(1 + 2 * s)) := by rw [div_eq_mul_inv, ← Real.rpow_neg hτ.le]
  have hmeas : Measurable (fun τ : ℝ ↦ secondDiff w y (τ • ξ) / τ ^ (1 + 2 * s)) := by
    simp only [secondDiff_apply]
    exact (((hw.continuous.measurable.comp
        (continuous_const.add (continuous_id.smul continuous_const)).measurable).add
      (hw.continuous.measurable.comp
        (continuous_const.sub (continuous_id.smul continuous_const)).measurable)).sub
      measurable_const).div (measurable_id.pow_const _)
  have hint_f : IntegrableOn (fun τ : ℝ ↦ secondDiff w y (τ • ξ) / τ ^ (1 + 2 * s))
      (Set.Ioi 0) := by
    refine hg_int.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ using hdom τ hτ
  have hg_val : ∫ τ in Set.Ioi (0 : ℝ), g τ = B₂ / (1 - s) + 2 * B₀ / s := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hg_int.mono_set Set.Ioc_subset_Ioi_self)
        (hg_int.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
      setIntegral_congr_fun measurableSet_Ioc hg1_eq,
      setIntegral_congr_fun measurableSet_Ioi hg2_eq,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < 1 - 2 * s)),
      show 1 - 2 * s + 1 = 2 * (1 - s) by ring,
      Real.one_rpow, Real.zero_rpow (by linarith : 2 * (1 - s) ≠ 0), sub_zero,
      MeasureTheory.integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith : -(1 + 2 * s) < -1) zero_lt_one,
      show -(1 + 2 * s) + 1 = -2 * s by ring, Real.one_rpow]
    have h1s : 1 - s ≠ 0 := by linarith
    have hsne : s ≠ 0 := hs₀.ne'
    field_simp [h1s, hsne]
    ring
  refine ⟨hint_f, ?_⟩
  have hC_pos : 0 < Real.fracLaplacianConst (2 * s) :=
    Real.fracLaplacianConst_pos (by linarith) (by linarith)
  rw [directionalFracOp_apply, abs_mul, abs_of_pos hC_pos, ← hg_val]
  gcongr
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hg_int ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ using hdom τ hτ

private lemma abs_isaacsOp_le_of_uniform_bound {N : ℕ} {s K : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)} (hK : 0 ≤ K)
    (hb : ∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      |directionalFracOp s ξ u x| ≤ K) :
    |isaacsOp s u x| ≤ 2 * K := by
  rw [isaacsOp_apply]
  set S : Set (EuclideanSpace ℝ (Fin N)) := Metric.sphere 0 1
  rcases S.eq_empty_or_nonempty with hS | hS_ne
  · simp only [hS, image_empty, Real.sInf_empty, Real.sSup_empty, add_zero, abs_zero]
    positivity
  · have hlow : BddBelow ((fun ξ ↦ directionalFracOp s ξ u x) '' S) :=
      ⟨-K, by rintro _ ⟨ξ, hξ, rfl⟩; exact (abs_le.mp (hb ξ hξ)).1⟩
    have hup : BddAbove ((fun ξ ↦ directionalFracOp s ξ u x) '' S) :=
      ⟨K, by rintro _ ⟨ξ, hξ, rfl⟩; exact (abs_le.mp (hb ξ hξ)).2⟩
    obtain ⟨ξ₀, hξ₀⟩ := hS_ne
    have hinf_ge : -K ≤ sInf ((fun ξ ↦ directionalFracOp s ξ u x) '' S) := by
      refine le_csInf ⟨_, ξ₀, hξ₀, rfl⟩ ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      exact (abs_le.mp (hb ξ hξ)).1
    have hinf_le : sInf ((fun ξ ↦ directionalFracOp s ξ u x) '' S) ≤ K :=
      (csInf_le hlow ⟨ξ₀, hξ₀, rfl⟩).trans (abs_le.mp (hb ξ₀ hξ₀)).2
    have hsup_le : sSup ((fun ξ ↦ directionalFracOp s ξ u x) '' S) ≤ K := by
      refine csSup_le ⟨_, ξ₀, hξ₀, rfl⟩ ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      exact (abs_le.mp (hb ξ hξ)).2
    have hsup_ge : -K ≤ sSup ((fun ξ ↦ directionalFracOp s ξ u x) '' S) :=
      (abs_le.mp (hb ξ₀ hξ₀)).1.trans (le_csSup hup ⟨ξ₀, hξ₀, rfl⟩)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For every `0 < s < 1`, `isaacsOp s radialBump` has globally bounded range on `ℝ^N`. -/
theorem isBounded_range_isaacsOp_radialBump {N : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    Bornology.IsBounded (Set.range (isaacsOp s (@radialBump N))) := by
  obtain ⟨_, _, M₂, hM₂, _, _, _, _, hb₂, _⟩ := radialBump_derivative_bounds (N := N)
  set K : ℝ := Real.fracLaplacianConst (2 * s) * (M₂ / (1 - s) + 2 * 1 / s)
  have hC_pos : 0 < Real.fracLaplacianConst (2 * s) :=
    Real.fracLaplacianConst_pos (by linarith) (by linarith)
  have hK_nn : 0 ≤ K := by
    have h1s : 0 < 1 - s := by linarith
    positivity
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := 2 * K)).subset ?_
  rintro _ ⟨x, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  refine abs_isaacsOp_le_of_uniform_bound hK_nn fun ξ hξ ↦ ?_
  exact (global_c2_directionalFracOp_bound hs₀ hs₁ contDiff_two_radialBump zero_le_one
    (fun z ↦ by rw [abs_of_nonneg (radialBump_nonneg z)]; exact radialBump_le_one z)
    hM₂ hb₂ x hξ).2

private lemma fderiv_comp_add_right {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : Differentiable ℝ g)
    (h z : E) : fderiv ℝ (fun w ↦ g (w + h)) z = fderiv ℝ g (z + h) := by
  have htr : HasFDerivAt (fun w : E ↦ w + h) (ContinuousLinearMap.id ℝ E) z :=
    (hasFDerivAt_id z).add_const h
  exact ((hg (z + h)).hasFDerivAt.comp z htr).fderiv

/-- For every `0 < s < 1`, `isaacsOp s radialBump` is globally Lipschitz on `ℝ^N`. -/
theorem isLip_isaacsOp_radialBump {N : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    MeasureTheory.IsLip (isaacsOp s (@radialBump N)) := by
  obtain ⟨M₁, hM₁, M₂, hM₂, M₃, hM₃, hlip₀, _, hb₂, hlip₂⟩ :=
    radialBump_derivative_bounds (N := N)
  have hc2 : ContDiff ℝ ((1 : ℕ) + 1) (@radialBump N) := contDiff_two_radialBump
  have h1 := (contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := (1 : ℕ))).mp hc2
  have h2 := (contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := (0 : ℕ))).mp h1.2.2
  have hC_pos : 0 < Real.fracLaplacianConst (2 * s) :=
    Real.fracLaplacianConst_pos (by linarith) (by linarith)
  have h1s : 0 < 1 - s := by linarith
  set L_dir : ℝ := Real.fracLaplacianConst (2 * s) * (M₃ / (1 - s) + 2 * M₁ / s)
  have hL_dir_nn : 0 ≤ L_dir := by positivity
  rw [MeasureTheory.isLip_iff]
  refine ⟨2 * L_dir, by positivity, fun x y ↦ ?_⟩
  rw [dist_eq_norm]
  set h : EuclideanSpace ℝ (Fin N) := x - y
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ radialBump (z + h) - radialBump z
  have hw_c2 : ContDiff ℝ 2 w :=
    (contDiff_two_radialBump.comp (contDiff_id.add contDiff_const)).sub contDiff_two_radialBump
  have hw_b0 : ∀ z, |w z| ≤ M₁ * ‖h‖ := fun z ↦ by
    rw [ ← Real.norm_eq_abs]
    exact hlip₀ z h
  have hw_fderiv1 : fderiv ℝ w = fun z ↦ fderiv ℝ (@radialBump N) (z + h) -
      fderiv ℝ (@radialBump N) z := by
    ext z v
    have hd_tr : DifferentiableAt ℝ (fun q ↦ radialBump (q + h)) z :=
      (h1.1 (z + h)).comp z (differentiableAt_id.add (differentiableAt_const h))
    rw [show w = (fun q ↦ radialBump (q + h)) - @radialBump N from rfl,
      fderiv_sub hd_tr (h1.1 z), fderiv_comp_add_right h1.1 h z]
  have hw_b2 : ∀ z, ‖fderiv ℝ (fderiv ℝ w) z‖ ≤ M₃ * ‖h‖ := fun z ↦ by
    rw [hw_fderiv1]
    have hd_tr2 : DifferentiableAt ℝ (fun q ↦ fderiv ℝ (@radialBump N) (q + h)) z :=
      (h2.1 (z + h)).comp z (differentiableAt_id.add (differentiableAt_const h))
    have heq2 : (fun q ↦ fderiv ℝ (@radialBump N) (q + h) - fderiv ℝ (@radialBump N) q) =
        (fun q ↦ fderiv ℝ (@radialBump N) (q + h)) - fderiv ℝ (@radialBump N) := rfl
    rw [heq2, fderiv_sub hd_tr2 (h2.1 z), fderiv_comp_add_right h2.1 h z]
    exact hlip₂ z h
  have hdir_diff : ∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      |directionalFracOp s ξ (@radialBump N) x -
        directionalFracOp s ξ (@radialBump N) y| ≤ L_dir * ‖h‖ := by
    intro ξ hξ
    have hint_x := (global_c2_directionalFracOp_bound hs₀ hs₁ contDiff_two_radialBump
      zero_le_one (fun z ↦ by rw [abs_of_nonneg (radialBump_nonneg z)]; exact radialBump_le_one z)
      hM₂ hb₂ x hξ).1
    have hint_y := (global_c2_directionalFracOp_bound hs₀ hs₁ contDiff_two_radialBump
      zero_le_one (fun z ↦ by rw [abs_of_nonneg (radialBump_nonneg z)]; exact radialBump_le_one z)
      hM₂ hb₂ y hξ).1
    have hsub_eq : directionalFracOp s ξ (@radialBump N) x -
        directionalFracOp s ξ (@radialBump N) y = directionalFracOp s ξ w y := by
      rw [directionalFracOp_apply, directionalFracOp_apply, directionalFracOp_apply, ← mul_sub,
        ← integral_sub hint_x hint_y]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
      have hyh : y + h = x := add_sub_cancel y x
      have hypos : y + τ • ξ + h = x + τ • ξ := by rw [← hyh]; abel
      have hyneg : y - τ • ξ + h = x - τ • ξ := by rw [← hyh]; abel
      simp only [secondDiff_apply, w, hyh, hypos, hyneg]
      ring
    rw [hsub_eq]
    have hbw := (global_c2_directionalFracOp_bound hs₀ hs₁ hw_c2 (by positivity) hw_b0
      (by positivity) hw_b2 y hξ).2
    refine hbw.trans_eq ?_
    dsimp only [L_dir]
    ring
  set S : Set (EuclideanSpace ℝ (Fin N)) := Metric.sphere 0 1
  rw [isaacsOp_apply, isaacsOp_apply]
  rcases S.eq_empty_or_nonempty with hS | hS_ne
  · simp only [S] at hS
    simp only [hS, image_empty, Real.sInf_empty, Real.sSup_empty, add_zero, sub_self, abs_zero]
    positivity
  · set K₀ : ℝ := Real.fracLaplacianConst (2 * s) * (M₂ / (1 - s) + 2 * 1 / s)
    have hbx : ∀ ξ ∈ S, |directionalFracOp s ξ (@radialBump N) x| ≤ K₀ := fun ξ hξ ↦
      (global_c2_directionalFracOp_bound hs₀ hs₁ contDiff_two_radialBump zero_le_one
        (fun z ↦ by rw [abs_of_nonneg (radialBump_nonneg z)]; exact radialBump_le_one z)
        hM₂ hb₂ x hξ).2
    have hby : ∀ ξ ∈ S, |directionalFracOp s ξ (@radialBump N) y| ≤ K₀ := fun ξ hξ ↦
      (global_c2_directionalFracOp_bound hs₀ hs₁ contDiff_two_radialBump zero_le_one
        (fun z ↦ by rw [abs_of_nonneg (radialBump_nonneg z)]; exact radialBump_le_one z)
        hM₂ hb₂ y hξ).2
    have hlow_x : BddBelow ((fun ξ ↦ directionalFracOp s ξ (@radialBump N) x) '' S) :=
      ⟨-K₀, by rintro _ ⟨ξ, hξ, rfl⟩; exact (abs_le.mp (hbx ξ hξ)).1⟩
    have hup_x : BddAbove ((fun ξ ↦ directionalFracOp s ξ (@radialBump N) x) '' S) :=
      ⟨K₀, by rintro _ ⟨ξ, hξ, rfl⟩; exact (abs_le.mp (hbx ξ hξ)).2⟩
    have hlow_y : BddBelow ((fun ξ ↦ directionalFracOp s ξ (@radialBump N) y) '' S) :=
      ⟨-K₀, by rintro _ ⟨ξ, hξ, rfl⟩; exact (abs_le.mp (hby ξ hξ)).1⟩
    have hup_y : BddAbove ((fun ξ ↦ directionalFracOp s ξ (@radialBump N) y) '' S) :=
      ⟨K₀, by rintro _ ⟨ξ, hξ, rfl⟩; exact (abs_le.mp (hby ξ hξ)).2⟩
    set D : ℝ := L_dir * ‖h‖
    have hinf_xy : sInf ((fun ξ ↦ directionalFracOp s ξ (@radialBump N) y) '' S) - D ≤
        sInf ((fun ξ ↦ directionalFracOp s ξ (@radialBump N) x) '' S) := by
      refine le_csInf (Set.Nonempty.image _ hS_ne) ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      linarith [csInf_le hlow_y ⟨ξ, hξ, rfl⟩, (abs_le.mp (hdir_diff ξ hξ)).1]
    have hinf_yx : sInf ((fun ξ ↦ directionalFracOp s ξ (@radialBump N) x) '' S) - D ≤
        sInf ((fun ξ ↦ directionalFracOp s ξ (@radialBump N) y) '' S) := by
      refine le_csInf (Set.Nonempty.image _ hS_ne) ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      linarith [csInf_le hlow_x ⟨ξ, hξ, rfl⟩, (abs_le.mp (hdir_diff ξ hξ)).2]
    have hsup_xy : sSup ((fun ξ ↦ directionalFracOp s ξ (@radialBump N) x) '' S) ≤
        sSup ((fun ξ ↦ directionalFracOp s ξ (@radialBump N) y) '' S) + D := by
      refine csSup_le (Set.Nonempty.image _ hS_ne) ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      linarith [le_csSup hup_y ⟨ξ, hξ, rfl⟩, (abs_le.mp (hdir_diff ξ hξ)).2]
    have hsup_yx : sSup ((fun ξ ↦ directionalFracOp s ξ (@radialBump N) y) '' S) ≤
        sSup ((fun ξ ↦ directionalFracOp s ξ (@radialBump N) x) '' S) + D := by
      refine csSup_le (Set.Nonempty.image _ hS_ne) ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      linarith [le_csSup hup_x ⟨ξ, hξ, rfl⟩, (abs_le.mp (hdir_diff ξ hξ)).1]
    have habs : |(sInf ((fun ξ ↦ directionalFracOp s ξ (@radialBump N) x) '' S) +
          sSup ((fun ξ ↦ directionalFracOp s ξ (@radialBump N) x) '' S)) -
        (sInf ((fun ξ ↦ directionalFracOp s ξ (@radialBump N) y) '' S) +
          sSup ((fun ξ ↦ directionalFracOp s ξ (@radialBump N) y) '' S))| ≤ 2 * D :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact habs.trans_eq (by dsimp only [D]; ring)

/-- For every `0 < s < 1`, `isaacsOp s radialBump` is globally continuous on `ℝ^N`. -/
theorem continuous_isaacsOp_radialBump {N : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    Continuous (isaacsOp s (@radialBump N)) :=
  (isLip_isaacsOp_radialBump hs₀ hs₁).continuous

/-- Joint classical and viscosity exterior Dirichlet solution properties of `radialBump` on the
open unit ball `Metric.ball 0 1 ⊆ ℝ^N` (`N ≥ 1`) for `0 < s < 1`: the unit ball is a bounded $C^2$
domain, the forcing `f = isaacsOp s radialBump` is globally continuous and in $L^\infty$, and
`radialBump` is a non-constant exterior Dirichlet viscosity solution taking distinct values in the
interior and on the boundary. -/
theorem isDirichletViscositySolution_radialBump_unitBall {N : ℕ} (hN : 0 < N) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    PDE.IsC2Domain hN (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) ∧
      Continuous (isaacsOp s (@radialBump N)) ∧
      MeasureTheory.MemLp (isaacsOp s (@radialBump N)) ∞
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)) ∧
      IsDirichletViscositySolution s (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
        (isaacsOp s (@radialBump N)) (@radialBump N) ∧
      radialBump (0 : EuclideanSpace ℝ (Fin N)) = 1 ∧
      radialBump (EuclideanSpace.single ⟨0, hN⟩ (1 / 2 : ℝ)) = (3 / 4 : ℝ) ^ 4 ∧
      radialBump (EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)) = 0 := by
  set Ω : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 1
  set f : EuclideanSpace ℝ (Fin N) → ℝ := isaacsOp s (@radialBump N)
  have hf_cont : Continuous f := continuous_isaacsOp_radialBump hs₀ hs₁
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (isBounded_range_isaacsOp_radialBump (N := N) hs₀ hs₁)
  have hf_memLp : MeasureTheory.MemLp f ∞ (volume.restrict Ω) := by
    refine MeasureTheory.memLp_top_of_bound hf_cont.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simpa only [Metric.mem_closedBall, dist_zero_right] using hB ⟨x, rfl⟩
  have hu_dir : IsDirichletViscositySolution s Ω f (@radialBump N) := by
    rw [isDirichletViscositySolution_iff]
    refine ⟨contDiff_three_radialBump.continuous,
      isViscositySolution_of_classical Metric.isOpen_ball hs₀ hs₁
        contDiff_three_radialBump.continuous.measurable isBounded_range_radialBump
        contDiff_two_radialBump.contDiffOn (fun _ _ ↦ rfl),
      fun x hx ↦ radialBump_eq_zero_of_one_le_norm ?_⟩
    simpa only [Ω, Metric.mem_ball, dist_zero_right, not_lt] using hx
  have hnorm_half : ‖(EuclideanSpace.single ⟨0, hN⟩ (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin N))‖ =
      1 / 2 := by
    rw [PiLp.norm_single]
    norm_num
  have hnorm_one : ‖(EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin N))‖ = 1 := by
    rw [PiLp.norm_single]
    norm_num
  refine ⟨PDE.isC2Domain_ball hN 0 one_pos, hf_cont, hf_memLp, hu_dir, radialBump_zero, ?_, ?_⟩
  · rw [radialBump_apply, hnorm_half]
    have hmax : max (1 - (1 / 2 : ℝ) ^ 2) 0 = 3 / 4 := by
      rw [show (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num, max_eq_left (by norm_num)]
    rw [hmax]
  · exact radialBump_eq_zero_of_one_le_norm hnorm_one.ge

/-- Existence of a non-constant bounded exterior Dirichlet viscosity solution on the planar unit
disk `Metric.ball 0 1 ⊆ ℝ²` with concentric compactly contained subdomains
`Metric.ball 0 (1 / 4) ⊂⊂ Metric.ball 0 (1 / 2) ⊂⊂ Metric.ball 0 1` and globally continuous,
essentially bounded right-hand side for every `0 < s < 1`. -/
theorem exists_nonconstant_dirichlet_solution_unitDisk2D {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let ω' : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (1 / 2)
    let ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (1 / 4)
    ∃ f u : EuclideanSpace ℝ (Fin 2) → ℝ,
      PDE.IsC2Domain (by decide : 0 < 2) Ω ∧
      IsOpen ω' ∧ closure ω ⊆ ω' ∧ IsCompact (closure ω') ∧ closure ω' ⊆ Ω ∧
      Continuous f ∧ MeasureTheory.MemLp f ∞ (volume.restrict Ω) ∧
      Bornology.IsBounded (Set.range u) ∧
      IsDirichletViscositySolution s Ω f u ∧
      (∃ x ∈ ω, ∃ y ∈ ω, u x ≠ u y) := by
  dsimp only
  obtain ⟨hC2, hf_cont, hf_lp, hu_dir, hu0, _, _⟩ :=
    isDirichletViscositySolution_radialBump_unitBall (by decide : 0 < 2) hs₀ hs₁
  refine ⟨isaacsOp s (@radialBump 2), @radialBump 2, hC2, Metric.isOpen_ball,
    Metric.closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1 / 2)),
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)).of_isClosed_subset
      isClosed_closure Metric.closure_ball_subset_closedBall,
    Metric.closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1)),
    hf_cont, hf_lp, isBounded_range_radialBump, hu_dir, ?_⟩
  let y₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 8 : ℝ)
  have hy₀_norm : ‖y₀‖ = 1 / 8 := by
    dsimp only [y₀]
    rw [PiLp.norm_single]
    norm_num
  have hy₀_mem : y₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) := by
    rw [Metric.mem_ball, dist_zero_right, hy₀_norm]
    norm_num
  refine ⟨0, Metric.mem_ball_self (by norm_num), y₀, hy₀_mem, ?_⟩
  rw [hu0, radialBump_apply, hy₀_norm]
  norm_num

end RadialBump

end Papers.arxiv_2310_11111
