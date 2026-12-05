module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Bennett, Colin Cooper, Alan Frieze,
   "Rainbow Greedy Matching Algorithms", arXiv:2307.00657, https://arxiv.org/abs/2307.00657.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# MODIFIED GREEDY Rainbow Matching ODE, Convexity, and Chord Upper Bound

This module formalizes the Section 3 differential equation system (`\eqref{M'}`, `\eqref{N'}`,
`\eqref{Nt}`), Section 3.1 convexity lemma, and strict chord upper bound on the asymptotic
matching size `1 - τ₀` of Bennett, Cooper, and Frieze, *Rainbow Greedy Matching Algorithms*
(arXiv:2307.00657).

## Main definitions
* `modGreedyNRHS`: scalar ODE right-hand side `exp(-(c/κ) * N * (N + τ + κ - 1)) - 2`.
* `modGreedySystemF`: 2D ODE right-hand side for `(N, M)` in `\eqref{N'}` and `\eqref{M'}`.
* `modGreedyN`: solution `N(τ)` to the scalar IVP with `N(0) = 1`.
* `modGreedyQ`, `modGreedyM`, `modGreedyF`: derived trajectories `Q = N + τ + κ - 1`,
  `M = (c / (2 * κ)) * N ^ 2 * Q`, and `F = N * Q`.
* `modGreedyTau0`: unique root `τ₀ ∈ (1 / 2, 1)` of `modGreedyN c κ τ = 0`.

## Main results
* `modGreedyQ_pos`: strict positivity `Q(τ) > 0` on `[0, τ₀]` (colors never run out first).
* `modGreedyN_integral_eq` & `modGreedyN_unique`: integral equation `\eqref{Nt}` and uniqueness.
* `hasDerivWithinAt_modGreedySystem`: `(N, M)` solves the 2D system `\eqref{N'}`, `\eqref{M'}`.
* `modGreedyF_strictConvexOn` & `modGreedyF_convexOn`: convexity of `F = N * Q` on `[0, τ₀]`.
* `modGreedyTau0_gt_chord_bound` & `one_sub_modGreedyTau0_lt`: strict chord upper bound.
-/

namespace Papers.arxiv_2307_00657

open Filter Set Topology MeasureTheory

public section

/-- Scalar ODE right-hand side `\eqref{N'}` for MODIFIED GREEDY after substituting `M(τ)`. -/
noncomputable def modGreedyNRHS (c κ τ N : ℝ) : ℝ :=
  Real.exp (-(c / κ) * N * (N + τ + κ - 1)) - 2

@[simp]
lemma modGreedyNRHS_apply (c κ τ N : ℝ) :
    modGreedyNRHS c κ τ N = Real.exp (-(c / κ) * N * (N + τ + κ - 1)) - 2 := by
  rw [modGreedyNRHS]

/-- Two-dimensional ODE right-hand side `\eqref{N'}` and `\eqref{M'}` for `(N, M)`. -/
noncomputable def modGreedySystemF (κ τ N M : ℝ) : Fin 2 → ℝ :=
  ![Real.exp (-(2 * M / N)) - 2,
    (2 * M / N) * (Real.exp (-(2 * M / N)) - 2) -
      M * (1 - Real.exp (-(2 * M / N))) / (N + τ + κ - 1)]

@[simp]
lemma modGreedySystemF_zero (κ τ N M : ℝ) :
    modGreedySystemF κ τ N M 0 = Real.exp (-(2 * M / N)) - 2 := by
  rw [modGreedySystemF]
  rfl

@[simp]
lemma modGreedySystemF_one (κ τ N M : ℝ) :
    modGreedySystemF κ τ N M 1 =
      (2 * M / N) * (Real.exp (-(2 * M / N)) - 2) -
        M * (1 - Real.exp (-(2 * M / N))) / (N + τ + κ - 1) := by
  rw [modGreedySystemF]
  rfl

/-! ### Clamped Picard–Lindelöf construction on `[0, 1]` -/

private noncomputable def clampedModGreedyRHS (c κ τ y : ℝ) : ℝ :=
  Real.exp (-max 0 ((c / κ) * y * (y + τ + κ - 1))) - 2

private lemma abs_exp_neg_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u v]
    exact this hv hu (le_of_not_ge huv)
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun x : ℝ ↦ Real.exp (-x)) (Icc u v) :=
      (Real.continuous_exp.comp continuous_neg).continuousOn
    have hdiff : ∀ x ∈ Ioo u v, HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      intro x _
      convert (hasDerivAt_neg x).exp using 1
      ring
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ Real.exp (-t))
      (fun x ↦ -Real.exp (-x)) hlt hcont (fun x hx ↦ hdiff x hx)
    have hdiff_eq : Real.exp (-v) - Real.exp (-u) = -Real.exp (-ξ) * (v - u) := by
      have hvun : v - u ≠ 0 := by linarith
      rw [eq_div_iff hvun] at hslope
      linarith
    have hξ0 : 0 ≤ ξ := le_trans hu hξ.1.le
    have hexp_le : Real.exp (-ξ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_pos : 0 < Real.exp (-ξ) := Real.exp_pos _
    rw [abs_sub_comm, hdiff_eq, abs_mul, abs_neg, abs_of_pos hexp_pos, abs_sub_comm v u]
    calc Real.exp (-ξ) * |u - v| ≤ 1 * |u - v| :=
          mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
      _ = |u - v| := one_mul _

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

private lemma isPicardLindelof_clampedModGreedyRHS {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    IsPicardLindelof (clampedModGreedyRHS c κ)
      (tmin := (0 : ℝ)) (tmax := 1) ⟨0, by norm_num⟩ (1 : ℝ) 2 0 2
      ⟨(c / κ) * (κ + 8), by positivity⟩ := by
  refine
    { lipschitzOnWith := ?_
      continuousOn := ?_
      norm_le := ?_
      mul_max_le := ?_ }
  · intro τ hτ
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    rw [Metric.mem_closedBall, Real.dist_eq] at hy₁ hy₂
    have hy₁' := abs_le.mp hy₁
    have hy₂' := abs_le.mp hy₂
    norm_num at hy₁' hy₂'
    rw [Real.dist_eq, Real.dist_eq]
    dsimp only [clampedModGreedyRHS, NNReal.coe_mk]
    have hsub : Real.exp (-max 0 ((c / κ) * y₁ * (y₁ + τ + κ - 1))) - 2 -
        (Real.exp (-max 0 ((c / κ) * y₂ * (y₂ + τ + κ - 1))) - 2) =
        Real.exp (-max 0 ((c / κ) * y₁ * (y₁ + τ + κ - 1))) -
          Real.exp (-max 0 ((c / κ) * y₂ * (y₂ + τ + κ - 1))) := by ring
    rw [hsub]
    have h1 := abs_exp_neg_sub_le (le_max_left 0 ((c / κ) * y₁ * (y₁ + τ + κ - 1)))
      (le_max_left 0 ((c / κ) * y₂ * (y₂ + τ + κ - 1)))
    have h2 := abs_max_zero_sub_le ((c / κ) * y₁ * (y₁ + τ + κ - 1))
      ((c / κ) * y₂ * (y₂ + τ + κ - 1))
    have hfac : (c / κ) * y₁ * (y₁ + τ + κ - 1) - (c / κ) * y₂ * (y₂ + τ + κ - 1) =
        (c / κ) * (y₁ + y₂ + τ + κ - 1) * (y₁ - y₂) := by ring
    have hbound : |y₁ + y₂ + τ + κ - 1| ≤ κ + 8 := by
      rw [abs_le]
      constructor <;> linarith [hτ.1, hτ.2]
    have h3 : |(c / κ) * y₁ * (y₁ + τ + κ - 1) - (c / κ) * y₂ * (y₂ + τ + κ - 1)| ≤
        (c / κ) * (κ + 8) * |y₁ - y₂| := by
      rw [hfac, abs_mul, abs_mul, abs_of_pos (div_pos hc hκ)]
      have hck : 0 ≤ c / κ := (div_pos hc hκ).le
      have hmul := mul_le_mul_of_nonneg_left hbound hck
      exact mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
    exact le_trans h1 (le_trans h2 h3)
  · intro y _
    refine Continuous.continuousOn ?_
    unfold clampedModGreedyRHS
    fun_prop
  · intro τ _ y _
    rw [Real.norm_eq_abs]
    dsimp [clampedModGreedyRHS]
    have hpos : 0 < Real.exp (-max 0 ((c / κ) * y * (y + τ + κ - 1))) := Real.exp_pos _
    have hle1 : Real.exp (-max 0 ((c / κ) * y * (y + τ + κ - 1))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _))
    rw [abs_of_neg (by linarith)]
    norm_num
    linarith
  · norm_num

private theorem exists_clampedModGreedyN {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    ∃ N : ℝ → ℝ, N 0 = 1 ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt N (clampedModGreedyRHS c κ τ (N τ)) (Icc 0 1) τ :=
  (isPicardLindelof_clampedModGreedyRHS hc hκ).exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Solution `N(τ)` to the MODIFIED GREEDY scalar initial value problem with `N(0) = 1`
(extended smoothly to `[0, 1]` via the clamped vector field, agreeing identically with the
unclamped ODE `\eqref{N'}` on `[0, modGreedyTau0 c κ]`). -/
noncomputable def modGreedyN (c κ : ℝ) : ℝ → ℝ :=
  if h : 0 < c ∧ 0 < κ then (exists_clampedModGreedyN h.1 h.2).choose else fun _ ↦ 0

/-- Remaining color ratio `Q(τ) = N(τ) + τ + κ - 1`. -/
noncomputable def modGreedyQ (c κ τ : ℝ) : ℝ :=
  modGreedyN c κ τ + τ + κ - 1

/-- Edge density trajectory `M(τ) = (c / (2 * κ)) * N(τ) ^ 2 * Q(τ)`. -/
noncomputable def modGreedyM (c κ τ : ℝ) : ℝ :=
  (c / (2 * κ)) * (modGreedyN c κ τ) ^ 2 * modGreedyQ c κ τ

/-- Exponent product `F(τ) = N(τ) * Q(τ)` from Section 3.1 (`main.tex:696`). -/
noncomputable def modGreedyF (c κ τ : ℝ) : ℝ :=
  modGreedyN c κ τ * modGreedyQ c κ τ

lemma modGreedyQ_def (c κ τ : ℝ) :
    modGreedyQ c κ τ = modGreedyN c κ τ + τ + κ - 1 := by
  rw [modGreedyQ]

lemma modGreedyM_def (c κ τ : ℝ) :
    modGreedyM c κ τ = (c / (2 * κ)) * (modGreedyN c κ τ) ^ 2 * modGreedyQ c κ τ := by
  rw [modGreedyM]

lemma modGreedyF_def (c κ τ : ℝ) :
    modGreedyF c κ τ = modGreedyN c κ τ * modGreedyQ c κ τ := by
  rw [modGreedyF]

private lemma modGreedyN_clamped_spec {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    modGreedyN c κ 0 = 1 ∧
      ∀ τ ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (modGreedyN c κ)
          (clampedModGreedyRHS c κ τ (modGreedyN c κ τ)) (Icc 0 1) τ := by
  have h : 0 < c ∧ 0 < κ := ⟨hc, hκ⟩
  simpa [modGreedyN, h] using (exists_clampedModGreedyN hc hκ).choose_spec

theorem modGreedyN_zero {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    modGreedyN c κ 0 = 1 :=
  (modGreedyN_clamped_spec hc hκ).1

theorem modGreedyQ_zero {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    modGreedyQ c κ 0 = κ := by
  rw [modGreedyQ_def, modGreedyN_zero hc hκ]
  ring

theorem modGreedyM_zero {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    modGreedyM c κ 0 = c / 2 := by
  rw [modGreedyM_def, modGreedyN_zero hc hκ, modGreedyQ_zero hc hκ]
  have hκ0 : κ ≠ 0 := hκ.ne'
  field_simp [hκ0]

theorem modGreedyF_zero {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    modGreedyF c κ 0 = κ := by
  rw [modGreedyF_def, modGreedyN_zero hc hκ, modGreedyQ_zero hc hκ, one_mul]

private lemma continuousOn_modGreedyN_Icc {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    ContinuousOn (modGreedyN c κ) (Icc 0 1) :=
  fun τ hτ ↦ ((modGreedyN_clamped_spec hc hκ).2 τ hτ).continuousWithinAt

private lemma hasDerivAt_modGreedyN_clamped {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (modGreedyN c κ) (clampedModGreedyRHS c κ τ (modGreedyN c κ τ)) τ :=
  ((modGreedyN_clamped_spec hc hκ).2 τ (Ioo_subset_Icc_self hτ)).hasDerivAt
    (Icc_mem_nhds hτ.1 hτ.2)

private lemma modGreedyN_strictAntiOn_Icc {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    StrictAntiOn (modGreedyN c κ) (Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuousOn_modGreedyN_Icc hc hκ) ?_
  intro τ hτ
  rw [interior_Icc] at hτ
  rw [(hasDerivAt_modGreedyN_clamped hc hκ hτ).deriv]
  dsimp [clampedModGreedyRHS]
  have hle1 : Real.exp (-max 0 ((c / κ) * modGreedyN c κ τ *
      (modGreedyN c κ τ + τ + κ - 1))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _))
  linarith

private lemma modGreedyN_half_pos {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    0 < modGreedyN c κ (1 / 2) := by
  set g : ℝ → ℝ := fun τ ↦ modGreedyN c κ τ + 2 * τ
  have hg_mono : StrictMonoOn g (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · exact (continuousOn_modGreedyN_Icc hc hκ).add
        (continuous_const.mul continuous_id).continuousOn
    · intro τ hτ
      rw [interior_Icc] at hτ
      have hd : HasDerivAt g (clampedModGreedyRHS c κ τ (modGreedyN c κ τ) + 2) τ := by
        have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 τ := by
          simpa using (hasDerivAt_id τ).const_mul 2
        exact (hasDerivAt_modGreedyN_clamped hc hκ hτ).add h2
      rw [hd.deriv]
      dsimp [clampedModGreedyRHS]
      have : 0 < Real.exp (-max 0 ((c / κ) * modGreedyN c κ τ *
          (modGreedyN c κ τ + τ + κ - 1))) := Real.exp_pos _
      linarith
  have hlt : g 0 < g (1 / 2) :=
    hg_mono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  dsimp [g] at hlt
  rw [modGreedyN_zero hc hκ] at hlt
  linarith

private lemma modGreedyN_one_neg {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    modGreedyN c κ 1 < 0 := by
  set h : ℝ → ℝ := fun τ ↦ modGreedyN c κ τ + τ
  have hh_anti : AntitoneOn h (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · exact (continuousOn_modGreedyN_Icc hc hκ).add continuousOn_id
    · intro τ hτ
      rw [interior_Icc] at hτ
      have hd : HasDerivAt h (clampedModGreedyRHS c κ τ (modGreedyN c κ τ) + 1) τ :=
        (hasDerivAt_modGreedyN_clamped hc hκ hτ).add (hasDerivAt_id τ)
      exact hd.differentiableAt.differentiableWithinAt
    · intro τ hτ
      rw [interior_Icc] at hτ
      have hd : HasDerivAt h (clampedModGreedyRHS c κ τ (modGreedyN c κ τ) + 1) τ :=
        (hasDerivAt_modGreedyN_clamped hc hκ hτ).add (hasDerivAt_id τ)
      rw [hd.deriv]
      dsimp [clampedModGreedyRHS]
      have hle1 : Real.exp (-max 0 ((c / κ) * modGreedyN c κ τ *
          (modGreedyN c κ τ + τ + κ - 1))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _))
      linarith
  set p : ℝ → ℝ := fun τ ↦ (c / κ) * modGreedyN c κ τ * (modGreedyN c κ τ + τ + κ - 1)
  have hp_cont : ContinuousWithinAt p (Icc 0 1) 0 := by
    have hN : ContinuousWithinAt (modGreedyN c κ) (Icc 0 1) 0 :=
      continuousOn_modGreedyN_Icc hc hκ 0 ⟨le_rfl, by norm_num⟩
    have hQ : ContinuousWithinAt (fun τ ↦ modGreedyN c κ τ + τ + κ - 1) (Icc 0 1) 0 :=
      ((hN.add continuousWithinAt_id).add continuousWithinAt_const).sub continuousWithinAt_const
    exact (continuousWithinAt_const.mul hN).mul hQ
  have hp0 : 0 < p 0 := by
    dsimp [p]
    rw [modGreedyN_zero hc hκ]
    have : (c / κ) * 1 * (1 + 0 + κ - 1) = c := by field_simp [hκ.ne']; ring
    linarith
  have hp_ev : ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] 0, 0 < p τ := hp_cont.eventually (Ioi_mem_nhds hp0)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hp_ev
  obtain ⟨r, hr_pos, hr_spec⟩ := hp_ev
  set δ : ℝ := min (1 / 2) (r / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le1 : δ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hh_strict : StrictAntiOn h (Icc 0 δ) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
    · exact ((continuousOn_modGreedyN_Icc hc hκ).mono
        (Icc_subset_Icc_right hδ_le1)).add continuousOn_id
    · intro τ hτ
      rw [interior_Icc] at hτ
      have hτ01 : τ ∈ Ioo (0 : ℝ) 1 := ⟨hτ.1, lt_of_lt_of_le hτ.2 hδ_le1⟩
      have hd : HasDerivAt h (clampedModGreedyRHS c κ τ (modGreedyN c κ τ) + 1) τ :=
        (hasDerivAt_modGreedyN_clamped hc hκ hτ01).add (hasDerivAt_id τ)
      rw [hd.deriv]
      have hdist : dist τ 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]
        have h1 : δ ≤ r / 2 := min_le_right _ _
        linarith [hτ.2]
      have hp_pos : 0 < p τ := hr_spec hdist ⟨hτ.1.le, le_trans hτ.2.le hδ_le1⟩
      dsimp [clampedModGreedyRHS]
      have hmax : max 0 (p τ) = p τ := max_eq_right hp_pos.le
      rw [hmax]
      have hlt1 : Real.exp (-p τ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
  have h1 : h δ < h 0 := hh_strict ⟨le_rfl, hδ_pos.le⟩ ⟨hδ_pos.le, le_rfl⟩ hδ_pos
  have h2 : h 1 ≤ h δ := hh_anti ⟨hδ_pos.le, hδ_le1⟩ ⟨by norm_num, le_rfl⟩ hδ_le1
  have h0 : h 0 = 1 := by dsimp [h]; rw [modGreedyN_zero hc hκ]; ring
  dsimp [h] at h1 h2
  linarith

/-- Existence and uniqueness of the root `τ₀ ∈ [0, 1]` of `modGreedyN c κ τ = 0`. -/
theorem exists_unique_modGreedyTau0 {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    ∃! τ₀, τ₀ ∈ Icc (0 : ℝ) 1 ∧ modGreedyN c κ τ₀ = 0 := by
  have hcont : ContinuousOn (modGreedyN c κ) (Icc (1 / 2) 1) :=
    (continuousOn_modGreedyN_Icc hc hκ).mono (Icc_subset_Icc_left (by norm_num))
  have hmem0 : (0 : ℝ) ∈ Icc (modGreedyN c κ 1) (modGreedyN c κ (1 / 2)) :=
    ⟨(modGreedyN_one_neg hc hκ).le, (modGreedyN_half_pos hc hκ).le⟩
  obtain ⟨τ₀, hτ₀_mem, hτ₀_eq⟩ := intermediate_value_Icc' (by norm_num) hcont hmem0
  refine ⟨τ₀, ⟨⟨by linarith [hτ₀_mem.1], hτ₀_mem.2⟩, hτ₀_eq⟩, ?_⟩
  rintro τ ⟨hτ_mem, hτ_eq⟩
  exact (modGreedyN_strictAntiOn_Icc hc hκ).injOn hτ_mem
    ⟨by linarith [hτ₀_mem.1], hτ₀_mem.2⟩ (hτ_eq.trans hτ₀_eq.symm)

/-- The unique root `τ₀ ∈ (1 / 2, 1)` of `modGreedyN c κ τ = 0` for `c > 0`, `κ > 0`.
Returns `0` outside the domain `0 < c ∧ 0 < κ`. -/
noncomputable def modGreedyTau0 (c κ : ℝ) : ℝ :=
  if h : 0 < c ∧ 0 < κ then (exists_unique_modGreedyTau0 h.1 h.2).choose else 0

private lemma modGreedyTau0_spec {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    modGreedyTau0 c κ ∈ Icc (0 : ℝ) 1 ∧ modGreedyN c κ (modGreedyTau0 c κ) = 0 := by
  have h : 0 < c ∧ 0 < κ := ⟨hc, hκ⟩
  simpa [modGreedyTau0, h] using (exists_unique_modGreedyTau0 hc hκ).choose_spec.1

theorem modGreedyN_tau0 {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    modGreedyN c κ (modGreedyTau0 c κ) = 0 :=
  (modGreedyTau0_spec hc hκ).2

theorem modGreedyTau0_mem {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    1 / 2 < modGreedyTau0 c κ ∧ modGreedyTau0 c κ < 1 := by
  have hmem := (modGreedyTau0_spec hc hκ).1
  have hzero := modGreedyN_tau0 hc hκ
  have hanti := modGreedyN_strictAntiOn_Icc hc hκ
  constructor
  · by_contra hle
    push Not at hle
    have h1 : modGreedyN c κ (1 / 2) ≤ modGreedyN c κ (modGreedyTau0 c κ) :=
      hanti.antitoneOn hmem ⟨by norm_num, by norm_num⟩ hle
    linarith [modGreedyN_half_pos hc hκ]
  · by_contra hle
    push Not at hle
    have heq : modGreedyTau0 c κ = 1 := le_antisymm hmem.2 hle
    rw [heq] at hzero
    linarith [modGreedyN_one_neg hc hκ]

theorem modGreedyN_pos_of_lt_tau0 {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) {τ : ℝ}
    (h0 : 0 ≤ τ) (hτ : τ < modGreedyTau0 c κ) : 0 < modGreedyN c κ τ := by
  have hmem := (modGreedyTau0_spec hc hκ).1
  rw [← modGreedyN_tau0 hc hκ]
  exact modGreedyN_strictAntiOn_Icc hc hκ ⟨h0, le_trans hτ.le hmem.2⟩ hmem hτ

theorem modGreedyN_nonneg {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) {τ : ℝ}
    (h0 : 0 ≤ τ) (hτ : τ ≤ modGreedyTau0 c κ) : 0 ≤ modGreedyN c κ τ := by
  rcases eq_or_lt_of_le hτ with rfl | hlt
  · exact (modGreedyN_tau0 hc hκ).ge
  · exact (modGreedyN_pos_of_lt_tau0 hc hκ h0 hlt).le

theorem modGreedyN_le_one {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) {τ : ℝ}
    (h0 : 0 ≤ τ) (hτ : τ ≤ modGreedyTau0 c κ) : modGreedyN c κ τ ≤ 1 := by
  have hmem := (modGreedyTau0_spec hc hκ).1
  rw [← modGreedyN_zero hc hκ]
  exact (modGreedyN_strictAntiOn_Icc hc hκ).antitoneOn ⟨le_rfl, by norm_num⟩
    ⟨h0, le_trans hτ hmem.2⟩ h0

theorem modGreedyF_tau0 {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    modGreedyF c κ (modGreedyTau0 c κ) = 0 := by
  rw [modGreedyF_def, modGreedyN_tau0 hc hκ, zero_mul]

/-! ### Strict positivity of `Q(τ)` on `[0, τ₀]` (`main.tex:662-670`) -/

/-- Colors never run out before vertices: `Q(τ) = N(τ) + τ + κ - 1 > 0` for all `τ ∈ [0, τ₀]`
and all `c > 0`, `κ > 0`. -/
theorem modGreedyQ_pos {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) {τ : ℝ}
    (h0 : 0 ≤ τ) (hτ : τ ≤ modGreedyTau0 c κ) : 0 < modGreedyQ c κ τ := by
  set τ₀ := modGreedyTau0 c κ
  have hτ₀_mem := (modGreedyTau0_spec hc hκ).1
  have hQ_cont : ContinuousOn (modGreedyQ c κ) (Icc 0 τ₀) := by
    have hN := (continuousOn_modGreedyN_Icc hc hκ).mono (Icc_subset_Icc_right hτ₀_mem.2)
    have : modGreedyQ c κ = fun t ↦ modGreedyN c κ t + t + κ - 1 := by
      funext t; exact modGreedyQ_def c κ t
    rw [this]
    exact ((hN.add continuousOn_id).add continuousOn_const).sub continuousOn_const
  by_contra hnot
  push Not at hnot
  set S : Set ℝ := {t ∈ Icc 0 τ₀ | modGreedyQ c κ t ≤ 0}
  have hS_ne : S.Nonempty := ⟨τ, ⟨h0, hτ⟩, hnot⟩
  have hS_closed : IsClosed S := by
    have h1 : S = Icc 0 τ₀ ∩ modGreedyQ c κ ⁻¹' Iic 0 := rfl
    rw [h1]
    exact hQ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ hx ↦ hx.1)
  obtain ⟨τ₁, hτ₁_mem, hτ₁_min⟩ := hS_compact.exists_isMinOn hS_ne continuousOn_id
  have hτ₁_pos : 0 < τ₁ := by
    rcases eq_or_lt_of_le hτ₁_mem.1.1 with h0eq | hgt
    · exfalso
      have hQ0 : modGreedyQ c κ τ₁ = κ := by rw [← h0eq]; exact modGreedyQ_zero hc hκ
      linarith [hτ₁_mem.2]
    · exact hgt
  have hQ_pos_lt : ∀ t ∈ Ico 0 τ₁, 0 < modGreedyQ c κ t := by
    intro t ht
    by_contra hle
    push Not at hle
    have htS : t ∈ S := ⟨⟨ht.1, le_trans ht.2.le hτ₁_mem.1.2⟩, hle⟩
    have : τ₁ ≤ t := hτ₁_min htS
    linarith [ht.2]
  -- On `[0, τ₁]`, consider `Φ(t) = Q(t) * exp((c / κ) * ∫ σ in 0..t, N(σ))`.
  set I : ℝ → ℝ := fun t ↦ ∫ σ in (0 : ℝ)..t, modGreedyN c κ σ
  set Φ : ℝ → ℝ := fun t ↦ modGreedyQ c κ t * Real.exp ((c / κ) * I t)
  have hN_cont1 : ContinuousOn (modGreedyN c κ) (Icc 0 τ₁) :=
    (continuousOn_modGreedyN_Icc hc hκ).mono
      (Icc_subset_Icc_right (le_trans hτ₁_mem.1.2 hτ₀_mem.2))
  have hI_cont : ContinuousOn I (Icc 0 τ₁) := by
    have hint : IntegrableOn (modGreedyN c κ) (uIcc 0 τ₁) volume := by
      rw [uIcc_of_le hτ₁_pos.le]
      exact hN_cont1.integrableOn_Icc
    have h1 := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := τ₁)
      (f := modGreedyN c κ) hint
    rwa [uIcc_of_le hτ₁_pos.le] at h1
  have hΦ_cont : ContinuousOn Φ (Icc 0 τ₁) :=
    (hQ_cont.mono (Icc_subset_Icc_right hτ₁_mem.1.2)).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hI_cont))
  have hΦ_deriv : ∀ t ∈ Ioo 0 τ₁,
      HasDerivAt Φ
        ((Real.exp (-(c / κ) * modGreedyN c κ t * modGreedyQ c κ t) - 1 +
            (c / κ) * modGreedyN c κ t * modGreedyQ c κ t) *
          Real.exp ((c / κ) * I t)) t := by
    intro t ht
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_lt_of_le ht.2 (le_trans hτ₁_mem.1.2 hτ₀_mem.2)⟩
    have hNt : 0 ≤ modGreedyN c κ t :=
      modGreedyN_nonneg hc hκ ht.1.le (le_trans ht.2.le hτ₁_mem.1.2)
    have hQt : 0 < modGreedyQ c κ t := hQ_pos_lt t ⟨ht.1.le, ht.2⟩
    have hprod_nn : 0 ≤ (c / κ) * modGreedyN c κ t * (modGreedyN c κ t + t + κ - 1) := by
      have : modGreedyN c κ t + t + κ - 1 = modGreedyQ c κ t := (modGreedyQ_def c κ t).symm
      rw [this]
      positivity
    have hdN : HasDerivAt (modGreedyN c κ)
        (Real.exp (-(c / κ) * modGreedyN c κ t * modGreedyQ c κ t) - 2) t := by
      have h1 := hasDerivAt_modGreedyN_clamped hc hκ ht01
      dsimp [clampedModGreedyRHS] at h1
      rw [max_eq_right hprod_nn] at h1
      convert h1 using 2
      rw [modGreedyQ_def]
      ring_nf
    have hdQ : HasDerivAt (modGreedyQ c κ)
        (Real.exp (-(c / κ) * modGreedyN c κ t * modGreedyQ c κ t) - 1) t := by
      have hfun : modGreedyQ c κ = fun s ↦ modGreedyN c κ s + s + κ - 1 := by
        funext s; exact modGreedyQ_def c κ s
      have hd : HasDerivAt (fun s ↦ modGreedyN c κ s + s + κ - 1)
          (Real.exp (-(c / κ) * modGreedyN c κ t * modGreedyQ c κ t) - 2 + 1) t :=
        ((hdN.add (hasDerivAt_id t)).add_const κ).sub_const 1
      have hval : Real.exp (-(c / κ) * modGreedyN c κ t * modGreedyQ c κ t) - 1 =
          Real.exp (-(c / κ) * modGreedyN c κ t * modGreedyQ c κ t) - 2 + 1 := by ring
      rw [hval, hfun]
      exact hd
    have hdI : HasDerivAt I (modGreedyN c κ t) t := by
      have hint : IntervalIntegrable (modGreedyN c κ) volume 0 t :=
        (hN_cont1.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
      have hcont_at : ContinuousAt (modGreedyN c κ) t := hdN.continuousAt
      have hmeas_ae : AEStronglyMeasurable (modGreedyN c κ) (volume.restrict (Icc 0 τ₁)) :=
        hN_cont1.aestronglyMeasurable measurableSet_Icc
      have hmeas : StronglyMeasurableAtFilter (modGreedyN c κ) (𝓝 t) volume :=
        AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hmeas_ae (Icc_mem_nhds ht.1 ht.2)
      exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at
    have hdExp : HasDerivAt (fun s ↦ Real.exp ((c / κ) * I s))
        (Real.exp ((c / κ) * I t) * ((c / κ) * modGreedyN c κ t)) t :=
      (hdI.const_mul (c / κ)).exp
    convert hdQ.mul hdExp using 1
    ring
  have hΦ_mono : MonotoneOn Φ (Icc 0 τ₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hΦ_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hΦ_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hΦ_deriv t ht).deriv]
      have hexp := Real.add_one_le_exp (-(c / κ) * modGreedyN c κ t * modGreedyQ c κ t)
      have hpos : 0 < Real.exp ((c / κ) * I t) := Real.exp_pos _
      have hnn : 0 ≤ Real.exp (-(c / κ) * modGreedyN c κ t * modGreedyQ c κ t) - 1 +
          (c / κ) * modGreedyN c κ t * modGreedyQ c κ t := by linarith
      exact mul_nonneg hnn hpos.le
  have hle : Φ 0 ≤ Φ τ₁ := hΦ_mono ⟨le_rfl, hτ₁_pos.le⟩ ⟨hτ₁_pos.le, le_rfl⟩ hτ₁_pos.le
  have hΦ0 : Φ 0 = κ := by
    dsimp [Φ, I]
    rw [modGreedyQ_zero hc hκ, intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one]
  have hΦ1_le : Φ τ₁ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hτ₁_mem.2 (Real.exp_pos _).le
  linarith

/-! ### Unclamped ODE, integral equation `\eqref{Nt}`, and uniqueness -/

/-- On `[0, modGreedyTau0 c κ]`, `modGreedyN c κ` satisfies the unclamped ODE `\eqref{N'}`. -/
theorem hasDerivWithinAt_modGreedyN {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) {τ : ℝ}
    (hτ : τ ∈ Icc 0 (modGreedyTau0 c κ)) :
    HasDerivWithinAt (modGreedyN c κ) (modGreedyNRHS c κ τ (modGreedyN c κ τ))
      (Icc 0 (modGreedyTau0 c κ)) τ := by
  have hτ₀_mem := (modGreedyTau0_spec hc hκ).1
  have h1 := ((modGreedyN_clamped_spec hc hκ).2 τ ⟨hτ.1, le_trans hτ.2 hτ₀_mem.2⟩).mono
    (Icc_subset_Icc_right hτ₀_mem.2)
  have hN_nn : 0 ≤ modGreedyN c κ τ := modGreedyN_nonneg hc hκ hτ.1 hτ.2
  have hQ_pos : 0 < modGreedyQ c κ τ := modGreedyQ_pos hc hκ hτ.1 hτ.2
  have hprod_nn : 0 ≤ (c / κ) * modGreedyN c κ τ * (modGreedyN c κ τ + τ + κ - 1) := by
    have : modGreedyN c κ τ + τ + κ - 1 = modGreedyQ c κ τ := (modGreedyQ_def c κ τ).symm
    rw [this]
    positivity
  convert h1 using 1
  dsimp [modGreedyNRHS, clampedModGreedyRHS]
  rw [max_eq_right hprod_nn]
  ring_nf

/-- On `(0, modGreedyTau0 c κ)`, `modGreedyN c κ` has two-sided derivative `\eqref{N'}`. -/
theorem hasDerivAt_modGreedyN {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 (modGreedyTau0 c κ)) :
    HasDerivAt (modGreedyN c κ) (modGreedyNRHS c κ τ (modGreedyN c κ τ)) τ :=
  (hasDerivWithinAt_modGreedyN hc hκ (Ioo_subset_Icc_self hτ)).hasDerivAt
    (Icc_mem_nhds hτ.1 hτ.2)

/-- Integral equation `\eqref{Nt}` (`main.tex:285, 692`) on `[0, modGreedyTau0 c κ]`. -/
theorem modGreedyN_integral_eq {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) {τ : ℝ}
    (h0 : 0 ≤ τ) (hτ : τ ≤ modGreedyTau0 c κ) :
    modGreedyN c κ τ = 1 - 2 * τ +
      ∫ σ in (0 : ℝ)..τ,
        Real.exp (-(c / κ) * modGreedyN c κ σ * (modGreedyN c κ σ + σ + κ - 1)) := by
  have hτ₀_mem := (modGreedyTau0_spec hc hκ).1
  have hN_cont : ContinuousOn (modGreedyN c κ) (Icc 0 τ) :=
    (continuousOn_modGreedyN_Icc hc hκ).mono (Icc_subset_Icc_right (le_trans hτ hτ₀_mem.2))
  have hexp_cont : ContinuousOn
      (fun σ ↦ Real.exp (-(c / κ) * modGreedyN c κ σ * (modGreedyN c κ σ + σ + κ - 1)))
      (Icc 0 τ) := by
    have hQ_cont : ContinuousOn (fun σ ↦ modGreedyN c κ σ + σ + κ - 1) (Icc 0 τ) :=
      ((hN_cont.add continuousOn_id).add continuousOn_const).sub continuousOn_const
    exact Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul hN_cont).mul hQ_cont)
  have hrhs_cont : ContinuousOn (fun σ ↦ modGreedyNRHS c κ σ (modGreedyN c κ σ)) (Icc 0 τ) :=
    hexp_cont.sub continuousOn_const
  have hftc : ∫ σ in (0 : ℝ)..τ, modGreedyNRHS c κ σ (modGreedyN c κ σ) =
      modGreedyN c κ τ - modGreedyN c κ 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0 hN_cont ?_
      (hrhs_cont.intervalIntegrable_of_Icc h0)
    intro σ hσ
    exact hasDerivAt_modGreedyN hc hκ ⟨hσ.1, lt_of_lt_of_le hσ.2 hτ⟩
  have hsplit : ∫ σ in (0 : ℝ)..τ, modGreedyNRHS c κ σ (modGreedyN c κ σ) =
      (∫ σ in (0 : ℝ)..τ,
        Real.exp (-(c / κ) * modGreedyN c κ σ * (modGreedyN c κ σ + σ + κ - 1))) - 2 * τ := by
    have hsub := intervalIntegral.integral_sub (hexp_cont.intervalIntegrable_of_Icc h0)
      (intervalIntegrable_const (μ := volume) (c := (2 : ℝ)))
    simp only [modGreedyNRHS, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hsub ⊢
    linarith
  rw [modGreedyN_zero hc hκ] at hftc
  linarith

private lemma lipschitzOnWith_modGreedyNRHS {c κ T R : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hT : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ K : NNReal, ∀ τ ∈ Icc 0 T,
      LipschitzOnWith K (modGreedyNRHS c κ τ) (Metric.closedBall (0 : ℝ) R) := by
  set M₀ : ℝ := (c / κ) * R * (R + T + κ + 1)
  set L₀ : ℝ := Real.exp M₀ * ((c / κ) * (2 * R + T + κ + 1))
  have hL₀ : 0 ≤ L₀ := by positivity
  refine ⟨⟨L₀, hL₀⟩, fun τ hτ ↦ ?_⟩
  refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_closedBall 0 R)
    (f' := fun y ↦ Real.exp (-(c / κ) * y * (y + τ + κ - 1)) *
      (-(c / κ) * (2 * y + τ + κ - 1)))
    ?_ ?_
  · intro y _
    have hpoly : HasDerivAt (fun x : ℝ ↦ -(c / κ) * x * (x + τ + κ - 1))
        (-(c / κ) * (2 * y + τ + κ - 1)) y := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -(c / κ) * x) (-(c / κ)) y := by
        simpa using (hasDerivAt_id y).const_mul (-(c / κ))
      have h2 : HasDerivAt (fun x : ℝ ↦ x + τ + κ - 1) 1 y := by
        simpa using (((hasDerivAt_id y).add_const τ).add_const κ).sub_const 1
      convert h1.mul h2 using 1
      ring
    exact (hpoly.exp.sub_const 2).hasDerivWithinAt
  · intro y hy
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hy
    have hy' := abs_le.mp hy
    change ‖Real.exp (-(c / κ) * y * (y + τ + κ - 1)) *
        (-(c / κ) * (2 * y + τ + κ - 1))‖ ≤ L₀
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_neg,
      abs_of_pos (div_pos hc hκ)]
    have hexp_arg : -(c / κ) * y * (y + τ + κ - 1) ≤ M₀ := by
      have h1 : |y + τ + κ - 1| ≤ R + T + κ + 1 := by
        rw [abs_le]
        constructor <;> linarith [hτ.1, hτ.2]
      have h2 : |y * (y + τ + κ - 1)| ≤ R * (R + T + κ + 1) := by
        rw [abs_mul]
        exact mul_le_mul hy h1 (abs_nonneg _) hR
      have h3 : -(c / κ) * y * (y + τ + κ - 1) ≤ (c / κ) * |y * (y + τ + κ - 1)| := by
        have hle := neg_le_abs (y * (y + τ + κ - 1))
        have hck : 0 ≤ c / κ := (div_pos hc hκ).le
        calc -(c / κ) * y * (y + τ + κ - 1) = (c / κ) * (-(y * (y + τ + κ - 1))) := by ring
          _ ≤ (c / κ) * |y * (y + τ + κ - 1)| := mul_le_mul_of_nonneg_left hle hck
      dsimp [M₀]
      have hck : 0 ≤ c / κ := (div_pos hc hκ).le
      calc -(c / κ) * y * (y + τ + κ - 1) ≤ (c / κ) * |y * (y + τ + κ - 1)| := h3
        _ ≤ (c / κ) * (R * (R + T + κ + 1)) := mul_le_mul_of_nonneg_left h2 hck
        _ = (c / κ) * R * (R + T + κ + 1) := by ring
    have hexp_le : Real.exp (-(c / κ) * y * (y + τ + κ - 1)) ≤ Real.exp M₀ :=
      Real.exp_le_exp.mpr hexp_arg
    have hlin_le : |2 * y + τ + κ - 1| ≤ 2 * R + T + κ + 1 := by
      rw [abs_le]
      constructor <;> linarith [hτ.1, hτ.2]
    dsimp [L₀]
    exact mul_le_mul hexp_le
      (mul_le_mul_of_nonneg_left hlin_le (div_pos hc hκ).le) (by positivity) (Real.exp_pos _).le

/-- Uniqueness of the solution `(N₁, τ₁)` to the integral equation `\eqref{Nt}` with
`N₁ τ₁ = 0` and `N₁ > 0` on `[0, τ₁)`. -/
theorem modGreedyN_unique {c κ τ₁ : ℝ} {N₁ : ℝ → ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hτ₁ : 0 ≤ τ₁) (hN₁_cont : ContinuousOn N₁ (Icc 0 τ₁))
    (hN₁_eq : ∀ τ ∈ Icc 0 τ₁, N₁ τ = 1 - 2 * τ +
      ∫ σ in (0 : ℝ)..τ, Real.exp (-(c / κ) * N₁ σ * (N₁ σ + σ + κ - 1)))
    (hN₁_zero : N₁ τ₁ = 0) (hN₁_pos : ∀ τ ∈ Ico 0 τ₁, 0 < N₁ τ) :
    τ₁ = modGreedyTau0 c κ ∧ ∀ τ ∈ Icc 0 τ₁, N₁ τ = modGreedyN c κ τ := by
  set τ₀ := modGreedyTau0 c κ
  have hτ₀_pos : 0 < τ₀ := by linarith [(modGreedyTau0_mem hc hκ).1]
  have hN₁_0 : N₁ 0 = 1 := by
    have := hN₁_eq 0 ⟨le_rfl, hτ₁⟩
    simpa using this
  set T : ℝ := min τ₁ τ₀
  have hT_nn : 0 ≤ T := le_min hτ₁ hτ₀_pos.le
  have hT_le₁ : T ≤ τ₁ := min_le_left _ _
  have hT_le₀ : T ≤ τ₀ := min_le_right _ _
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (hN₁_cont.mono (Icc_subset_Icc_right hT_le₁))
  set R : ℝ := max 1 B
  have hR_ge1 : 1 ≤ R := le_max_left 1 B
  have hR_nn : 0 ≤ R := by linarith
  obtain ⟨K, hK⟩ := lipschitzOnWith_modGreedyNRHS hc hκ hT_nn hR_nn
  have hN₁_deriv : ∀ τ ∈ Ico 0 T,
      HasDerivWithinAt N₁ (modGreedyNRHS c κ τ (N₁ τ)) (Ici τ) τ := by
    intro τ hτ
    have hexp_cont : ContinuousOn
        (fun σ ↦ Real.exp (-(c / κ) * N₁ σ * (N₁ σ + σ + κ - 1))) (Icc 0 T) := by
      have hN := hN₁_cont.mono (Icc_subset_Icc_right hT_le₁)
      have hQ : ContinuousOn (fun σ ↦ N₁ σ + σ + κ - 1) (Icc 0 T) :=
        ((hN.add continuousOn_id).add continuousOn_const).sub continuousOn_const
      exact Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul hN).mul hQ)
    have hint : IntervalIntegrable
        (fun σ ↦ Real.exp (-(c / κ) * N₁ σ * (N₁ σ + σ + κ - 1))) volume 0 τ :=
      (hexp_cont.mono (Icc_subset_Icc_right hτ.2.le)).intervalIntegrable_of_Icc hτ.1
    have hnhds : Icc τ T ∈ 𝓝[Ici τ] τ := Icc_mem_nhdsGE hτ.2
    have hnhds_gt : Icc τ T ∈ 𝓝[Ioi τ] τ := nhdsWithin_mono τ Ioi_subset_Ici_self hnhds
    have hsub : Icc τ T ⊆ Icc 0 T := Icc_subset_Icc_left hτ.1
    have hI_deriv : HasDerivWithinAt
        (fun t ↦ ∫ σ in (0 : ℝ)..t, Real.exp (-(c / κ) * N₁ σ * (N₁ σ + σ + κ - 1)))
        (Real.exp (-(c / κ) * N₁ τ * (N₁ τ + τ + κ - 1))) (Ici τ) τ := by
      have hcont_at : ContinuousWithinAt
          (fun σ ↦ Real.exp (-(c / κ) * N₁ σ * (N₁ σ + σ + κ - 1))) (Ioi τ) τ :=
        ((hexp_cont.mono hsub) τ ⟨le_rfl, hτ.2.le⟩).mono_of_mem_nhdsWithin hnhds_gt
      have hmeas_ae : AEStronglyMeasurable
          (fun σ ↦ Real.exp (-(c / κ) * N₁ σ * (N₁ σ + σ + κ - 1))) (volume.restrict (Icc τ T)) :=
        (hexp_cont.mono hsub).aestronglyMeasurable measurableSet_Icc
      have hmeas : StronglyMeasurableAtFilter
          (fun σ ↦ Real.exp (-(c / κ) * N₁ σ * (N₁ σ + σ + κ - 1))) (𝓝[Ioi τ] τ) volume :=
        AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hmeas_ae hnhds_gt
      exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hcont_at
    have hlin : HasDerivWithinAt (fun t : ℝ ↦ 1 - 2 * t) (-2) (Ici τ) τ := by
      have hd : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) τ := by
        simpa using ((hasDerivAt_id τ).const_mul 2).const_sub 1
      exact hd.hasDerivWithinAt
    have hsum : HasDerivWithinAt
        (fun t ↦ 1 - 2 * t +
          ∫ σ in (0 : ℝ)..t, Real.exp (-(c / κ) * N₁ σ * (N₁ σ + σ + κ - 1)))
        (modGreedyNRHS c κ τ (N₁ τ)) (Ici τ) τ := by
      convert hlin.add hI_deriv using 1
      rw [modGreedyNRHS_apply]
      ring
    have hev : N₁ =ᶠ[𝓝[Ici τ] τ]
        fun t ↦ 1 - 2 * t +
          ∫ σ in (0 : ℝ)..t, Real.exp (-(c / κ) * N₁ σ * (N₁ σ + σ + κ - 1)) := by
      filter_upwards [hnhds] with t ht
      exact hN₁_eq t ⟨le_trans hτ.1 ht.1, le_trans ht.2 hT_le₁⟩
    exact hsum.congr_of_eventuallyEq hev (hN₁_eq τ ⟨hτ.1, le_trans hτ.2.le hT_le₁⟩)
  have hN_deriv : ∀ τ ∈ Ico 0 T,
      HasDerivWithinAt (modGreedyN c κ) (modGreedyNRHS c κ τ (modGreedyN c κ τ)) (Ici τ) τ := by
    intro τ hτ
    have h1 := (hasDerivWithinAt_modGreedyN hc hκ ⟨hτ.1, le_trans hτ.2.le hT_le₀⟩).mono
      (Icc_subset_Icc hτ.1 hT_le₀)
    exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hτ.2)
  have hEq : EqOn N₁ (modGreedyN c κ) (Icc 0 T) := by
    refine ODE_solution_unique_of_mem_Icc_right (K := K)
      (s := fun _ ↦ Metric.closedBall (0 : ℝ) R)
      (fun τ hτ ↦ hK τ (Ico_subset_Icc_self hτ))
      (hN₁_cont.mono (Icc_subset_Icc_right hT_le₁))
      hN₁_deriv
      (fun τ hτ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact le_trans (hB τ (Ico_subset_Icc_self hτ)) (le_max_right 1 B))
      ((continuousOn_modGreedyN_Icc hc hκ).mono
        (Icc_subset_Icc_right (le_trans hT_le₀ (modGreedyTau0_spec hc hκ).1.2)))
      hN_deriv
      (fun τ hτ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        have hnn := modGreedyN_nonneg hc hκ hτ.1 (le_trans hτ.2.le hT_le₀)
        have hle := modGreedyN_le_one hc hκ hτ.1 (le_trans hτ.2.le hT_le₀)
        rw [abs_of_nonneg hnn]
        exact le_trans hle hR_ge1)
      (by rw [hN₁_0, modGreedyN_zero hc hκ])
  have hτ_eq : τ₁ = τ₀ := by
    rcases lt_trichotomy τ₁ τ₀ with hlt | heq | hgt
    · exfalso
      have hT : T = τ₁ := min_eq_left hlt.le
      have h1 : N₁ τ₁ = modGreedyN c κ τ₁ := hEq ⟨hτ₁, hT.ge⟩
      have hpos : 0 < modGreedyN c κ τ₁ := modGreedyN_pos_of_lt_tau0 hc hκ hτ₁ hlt
      linarith
    · exact heq
    · exfalso
      have hT : T = τ₀ := min_eq_right hgt.le
      have h1 : N₁ τ₀ = modGreedyN c κ τ₀ := hEq ⟨hτ₀_pos.le, hT.ge⟩
      have hpos : 0 < N₁ τ₀ := hN₁_pos τ₀ ⟨hτ₀_pos.le, hgt⟩
      linarith [modGreedyN_tau0 hc hκ]
  refine ⟨hτ_eq, fun τ hτ ↦ ?_⟩
  have hT : T = τ₁ := min_eq_left hτ_eq.le
  exact hEq (by rwa [hT])

/-! ### 2D ODE system `\eqref{N'}` and `\eqref{M'}` -/

/-- For any `0 ≤ σ < modGreedyTau0 c κ`, the pair `τ ↦ ![modGreedyN c κ τ, modGreedyM c κ τ]`
solves the 2D ODE system `modGreedySystemF κ` (`\eqref{N'}` and `\eqref{M'}`) on `[0, σ]`. -/
theorem hasDerivWithinAt_modGreedySystem {c κ σ : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (_hσ0 : 0 ≤ σ) (hσ : σ < modGreedyTau0 c κ) {τ : ℝ} (hτ : τ ∈ Icc 0 σ) :
    HasDerivWithinAt (fun t ↦ ![modGreedyN c κ t, modGreedyM c κ t])
      (modGreedySystemF κ τ (modGreedyN c κ τ) (modGreedyM c κ τ)) (Icc 0 σ) τ := by
  have hτ_lt : τ < modGreedyTau0 c κ := lt_of_le_of_lt hτ.2 hσ
  have hN_pos : 0 < modGreedyN c κ τ := modGreedyN_pos_of_lt_tau0 hc hκ hτ.1 hτ_lt
  have hQ_pos : 0 < modGreedyQ c κ τ := modGreedyQ_pos hc hκ hτ.1 hτ_lt.le
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hN0 : modGreedyN c κ τ ≠ 0 := hN_pos.ne'
  have hQ0 : modGreedyQ c κ τ ≠ 0 := hQ_pos.ne'
  have hlam : 2 * modGreedyM c κ τ / modGreedyN c κ τ =
      (c / κ) * modGreedyN c κ τ * modGreedyQ c κ τ := by
    rw [modGreedyM_def]
    field_simp [hκ0, hN0]
  have hdN : HasDerivWithinAt (modGreedyN c κ)
      (Real.exp (-(2 * modGreedyM c κ τ / modGreedyN c κ τ)) - 2) (Icc 0 σ) τ := by
    have h1 := (hasDerivWithinAt_modGreedyN hc hκ ⟨hτ.1, hτ_lt.le⟩).mono
      (Icc_subset_Icc_right hσ.le)
    convert h1 using 1
    rw [modGreedyNRHS_apply, hlam, modGreedyQ_def]
    ring_nf
  have hdQ : HasDerivWithinAt (modGreedyQ c κ)
      (Real.exp (-(2 * modGreedyM c κ τ / modGreedyN c κ τ)) - 1) (Icc 0 σ) τ := by
    have hfun : modGreedyQ c κ = fun t ↦ modGreedyN c κ t + t + κ - 1 := by
      funext t; exact modGreedyQ_def c κ t
    have hd : HasDerivWithinAt (fun t ↦ modGreedyN c κ t + t + κ - 1)
        (Real.exp (-(2 * modGreedyM c κ τ / modGreedyN c κ τ)) - 2 + 1) (Icc 0 σ) τ :=
      ((hdN.add (hasDerivWithinAt_id τ (Icc 0 σ))).add_const κ).sub_const 1
    rw [hfun]
    convert hd using 1
    ring
  have hdM : HasDerivWithinAt (modGreedyM c κ)
      ((2 * modGreedyM c κ τ / modGreedyN c κ τ) *
          (Real.exp (-(2 * modGreedyM c κ τ / modGreedyN c κ τ)) - 2) -
        modGreedyM c κ τ * (1 - Real.exp (-(2 * modGreedyM c κ τ / modGreedyN c κ τ))) /
          (modGreedyN c κ τ + τ + κ - 1)) (Icc 0 σ) τ := by
    have hsq : HasDerivWithinAt (fun t ↦ (modGreedyN c κ t) ^ 2)
        (2 * modGreedyN c κ τ * (Real.exp (-(2 * modGreedyM c κ τ / modGreedyN c κ τ)) - 2))
        (Icc 0 σ) τ := by
      have heq :
          (fun t ↦ (modGreedyN c κ t) ^ 2) = fun t ↦ modGreedyN c κ t * modGreedyN c κ t := by
        funext t; ring
      rw [heq]
      convert hdN.mul hdN using 1
      ring
    have hprod :
        HasDerivWithinAt (fun t ↦ (c / (2 * κ)) * (modGreedyN c κ t) ^ 2 * modGreedyQ c κ t)
        ((c / (2 * κ)) * (2 * modGreedyN c κ τ *
            (Real.exp (-(2 * modGreedyM c κ τ / modGreedyN c κ τ)) - 2)) * modGreedyQ c κ τ +
          (c / (2 * κ)) * (modGreedyN c κ τ) ^ 2 *
            (Real.exp (-(2 * modGreedyM c κ τ / modGreedyN c κ τ)) - 1)) (Icc 0 σ) τ :=
      (hsq.const_mul (c / (2 * κ))).mul hdQ
    have hfun :
        modGreedyM c κ = fun t ↦ (c / (2 * κ)) * (modGreedyN c κ t) ^ 2 * modGreedyQ c κ t := by
      funext t; exact modGreedyM_def c κ t
    have hval : (2 * modGreedyM c κ τ / modGreedyN c κ τ) *
          (Real.exp (-(2 * modGreedyM c κ τ / modGreedyN c κ τ)) - 2) -
        modGreedyM c κ τ * (1 - Real.exp (-(2 * modGreedyM c κ τ / modGreedyN c κ τ))) /
          (modGreedyN c κ τ + τ + κ - 1) =
        (c / (2 * κ)) * (2 * modGreedyN c κ τ *
            (Real.exp (-(2 * modGreedyM c κ τ / modGreedyN c κ τ)) - 2)) * modGreedyQ c κ τ +
          (c / (2 * κ)) * (modGreedyN c κ τ) ^ 2 *
            (Real.exp (-(2 * modGreedyM c κ τ / modGreedyN c κ τ)) - 1) := by
      have hQeq : modGreedyN c κ τ + τ + κ - 1 = modGreedyQ c κ τ := (modGreedyQ_def c κ τ).symm
      rw [hQeq, hlam, modGreedyM_def]
      field_simp [hκ0, hQ0]
      ring
    rw [hval, hfun]
    exact hprod
  rw [hasDerivWithinAt_pi]
  intro i
  fin_cases i
  · simpa [modGreedySystemF_zero] using hdN
  · simpa [modGreedySystemF_one] using hdM

/-! ### Section 3.1 Convexity Lemma and Strict Chord Upper Bound (`main.tex:695-741`) -/

/-- Section 3.1 Convexity Lemma (strengthened to strict convexity for all `c > 0`, `κ > 0`):
`F(τ) = N(τ) * (N(τ) + τ + κ - 1)` is strictly convex on `[0, modGreedyTau0 c κ]`. -/
theorem modGreedyF_strictConvexOn {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    StrictConvexOn ℝ (Icc 0 (modGreedyTau0 c κ)) (modGreedyF c κ) := by
  set τ₀ := modGreedyTau0 c κ
  have hτ₀_mem := (modGreedyTau0_spec hc hκ).1
  have hN_cont : ContinuousOn (modGreedyN c κ) (Icc 0 τ₀) :=
    (continuousOn_modGreedyN_Icc hc hκ).mono (Icc_subset_Icc_right hτ₀_mem.2)
  have hQ_cont : ContinuousOn (modGreedyQ c κ) (Icc 0 τ₀) := by
    have : modGreedyQ c κ = fun t ↦ modGreedyN c κ t + t + κ - 1 := by
      funext t; exact modGreedyQ_def c κ t
    rw [this]
    exact ((hN_cont.add continuousOn_id).add continuousOn_const).sub continuousOn_const
  have hF_cont : ContinuousOn (modGreedyF c κ) (Icc 0 τ₀) := by
    have : modGreedyF c κ = fun t ↦ modGreedyN c κ t * modGreedyQ c κ t := by
      funext t; exact modGreedyF_def c κ t
    rw [this]
    exact hN_cont.mul hQ_cont
  set N' : ℝ → ℝ := fun t ↦ Real.exp (-(c / κ) * modGreedyF c κ t) - 2
  set F' : ℝ → ℝ := fun t ↦ N' t * modGreedyQ c κ t + modGreedyN c κ t * (N' t + 1)
  have hdN : ∀ t ∈ Ioo 0 τ₀, HasDerivAt (modGreedyN c κ) (N' t) t := by
    intro t ht
    convert hasDerivAt_modGreedyN hc hκ ht using 1
    dsimp [N', modGreedyNRHS]
    rw [modGreedyF_def, modGreedyQ_def]
    ring_nf
  have hdQ : ∀ t ∈ Ioo 0 τ₀, HasDerivAt (modGreedyQ c κ) (N' t + 1) t := by
    intro t ht
    have hfun : modGreedyQ c κ = fun s ↦ modGreedyN c κ s + s + κ - 1 := by
      funext s; exact modGreedyQ_def c κ s
    rw [hfun]
    exact (((hdN t ht).add (hasDerivAt_id t)).add_const κ).sub_const 1
  have hdF : ∀ t ∈ Ioo 0 τ₀, HasDerivAt (modGreedyF c κ) (F' t) t := by
    intro t ht
    have hfun : modGreedyF c κ = fun s ↦ modGreedyN c κ s * modGreedyQ c κ s := by
      funext s; exact modGreedyF_def c κ s
    rw [hfun]
    exact (hdN t ht).mul (hdQ t ht)
  refine strictConvexOn_of_deriv2_pos (convex_Icc _ _) hF_cont ?_
  intro t ht
  rw [interior_Icc] at ht
  have hN_pos : 0 < modGreedyN c κ t := modGreedyN_pos_of_lt_tau0 hc hκ ht.1.le ht.2
  have hQ_pos : 0 < modGreedyQ c κ t := modGreedyQ_pos hc hκ ht.1.le ht.2.le
  have hF_pos : 0 < modGreedyF c κ t := by
    rw [modGreedyF_def]
    exact mul_pos hN_pos hQ_pos
  have hexp_lt1 : Real.exp (-(c / κ) * modGreedyF c κ t) < 1 := by
    refine Real.exp_lt_one_iff.mpr ?_
    have : 0 < (c / κ) * modGreedyF c κ t := by positivity
    linarith
  have hN'_lt : N' t + 1 < 0 := by dsimp [N']; linarith
  have hN'_neg : N' t < 0 := by linarith
  have hF'_neg : F' t < 0 := by
    dsimp [F']
    have h1 : N' t * modGreedyQ c κ t < 0 := mul_neg_of_neg_of_pos hN'_neg hQ_pos
    have h2 : modGreedyN c κ t * (N' t + 1) < 0 := mul_neg_of_pos_of_neg hN_pos hN'_lt
    linarith
  have hdN' : HasDerivAt N'
      (Real.exp (-(c / κ) * modGreedyF c κ t) * (-(c / κ) * F' t)) t := by
    have h1 : HasDerivAt (fun s ↦ -(c / κ) * modGreedyF c κ s) (-(c / κ) * F' t) t :=
      (hdF t ht).const_mul (-(c / κ))
    exact h1.exp.sub_const 2
  set N'' : ℝ := Real.exp (-(c / κ) * modGreedyF c κ t) * (-(c / κ) * F' t)
  have hN''_pos : 0 < N'' := by
    dsimp [N'']
    have h1 : 0 < Real.exp (-(c / κ) * modGreedyF c κ t) := Real.exp_pos _
    have h2 : 0 < -(c / κ) * F' t := mul_pos_of_neg_of_neg (neg_lt_zero.mpr (div_pos hc hκ)) hF'_neg
    exact mul_pos h1 h2
  have hdF' : HasDerivAt F'
      (N'' * modGreedyQ c κ t + 2 * N' t * (N' t + 1) + modGreedyN c κ t * N'') t := by
    have h1 : HasDerivAt (fun s ↦ N' s * modGreedyQ c κ s)
        (N'' * modGreedyQ c κ t + N' t * (N' t + 1)) t :=
      hdN'.mul (hdQ t ht)
    have h2 : HasDerivAt (fun s ↦ modGreedyN c κ s * (N' s + 1))
        (N' t * (N' t + 1) + modGreedyN c κ t * N'') t :=
      (hdN t ht).mul (hdN'.add_const 1)
    convert h1.add h2 using 1
    ring
  have hev : deriv (modGreedyF c κ) =ᶠ[𝓝 t] F' := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (hdF s hs).deriv
  have hd2 : HasDerivAt (deriv (modGreedyF c κ))
      (N'' * modGreedyQ c κ t + 2 * N' t * (N' t + 1) + modGreedyN c κ t * N'') t :=
    hdF'.congr_of_eventuallyEq hev
  change 0 < deriv (deriv (modGreedyF c κ)) t
  rw [hd2.deriv]
  have hterm1 : 0 < N'' * modGreedyQ c κ t := mul_pos hN''_pos hQ_pos
  have hterm2 : 0 < 2 * N' t * (N' t + 1) := by
    have : 0 < N' t * (N' t + 1) := mul_pos_of_neg_of_neg hN'_neg hN'_lt
    linarith
  have hterm3 : 0 < modGreedyN c κ t * N'' := mul_pos hN_pos hN''_pos
  linarith

/-- Paper statement of Section 3.1 Convexity Lemma (`main.tex:695-697`): assuming `κ ≥ 1 / 2`,
`F(τ) = N(τ) * (N(τ) + τ + κ - 1)` is convex on `[0, modGreedyTau0 c κ]`. -/
theorem modGreedyF_convexOn {c κ : ℝ} (hc : 0 < c) (hκ : 1 / 2 ≤ κ) :
    ConvexOn ℝ (Icc 0 (modGreedyTau0 c κ)) (modGreedyF c κ) :=
  (modGreedyF_strictConvexOn hc (by linarith)).convexOn

/-- Strict chord lower bound on `modGreedyTau0 c κ` (`main.tex:725-737`):
`1 / (2 - (1 - exp (-c)) / c) < modGreedyTau0 c κ` for all `c > 0`, `κ > 0`. -/
theorem modGreedyTau0_gt_chord_bound {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    1 / (2 - (1 - Real.exp (-c)) / c) < modGreedyTau0 c κ := by
  set τ₀ := modGreedyTau0 c κ
  have hτ₀_pos : 0 < τ₀ := by linarith [(modGreedyTau0_mem hc hκ).1]
  have hτ₀_mem := (modGreedyTau0_spec hc hκ).1
  have hstrict := modGreedyF_strictConvexOn hc hκ
  have hchord_le : ∀ σ ∈ Icc 0 τ₀,
      Real.exp (-c + c * σ / τ₀) ≤ Real.exp (-(c / κ) * modGreedyF c κ σ) := by
    intro σ hσ
    have hF_le : modGreedyF c κ σ ≤ κ * (1 - σ / τ₀) := by
      have ha : 0 ≤ 1 - σ / τ₀ := by
        have : σ / τ₀ ≤ 1 := (div_le_one hτ₀_pos).mpr hσ.2
        linarith
      have hb : 0 ≤ σ / τ₀ := div_nonneg hσ.1 hτ₀_pos.le
      have hab : (1 - σ / τ₀) + σ / τ₀ = 1 := by ring
      have hconv := hstrict.convexOn.2 ⟨le_rfl, hτ₀_pos.le⟩ ⟨hτ₀_pos.le, le_rfl⟩ ha hb hab
      have hpt : (1 - σ / τ₀) • (0 : ℝ) + (σ / τ₀) • τ₀ = σ := by
        simp only [smul_eq_mul, mul_zero, zero_add]
        field_simp [hτ₀_pos.ne']
      rw [hpt, modGreedyF_zero hc hκ, modGreedyF_tau0 hc hκ] at hconv
      simpa [smul_eq_mul, mul_comm] using hconv
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonpos_left hF_le (show -(c / κ) ≤ 0 by linarith [div_pos hc hκ])
    have heq : -(c / κ) * (κ * (1 - σ / τ₀)) = -c + c * σ / τ₀ := by
      field_simp [hκ.ne', hτ₀_pos.ne']
      ring
    linarith
  have hchord_lt : ∃ σ ∈ Icc 0 τ₀,
      Real.exp (-c + c * σ / τ₀) < Real.exp (-(c / κ) * modGreedyF c κ σ) := by
    refine ⟨τ₀ / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have hstrict_mid := hstrict.2 ⟨le_rfl, hτ₀_pos.le⟩ ⟨hτ₀_pos.le, le_rfl⟩ hτ₀_pos.ne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hpt : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • τ₀ = τ₀ / 2 := by
      simp only [smul_eq_mul]; ring
    rw [hpt, modGreedyF_zero hc hκ, modGreedyF_tau0 hc hκ] at hstrict_mid
    have hF_lt : modGreedyF c κ (τ₀ / 2) < κ / 2 := by
      simp only [smul_eq_mul, mul_zero, add_zero] at hstrict_mid
      linarith
    refine Real.exp_lt_exp.mpr ?_
    have hmul := mul_lt_mul_of_neg_left hF_lt (show -(c / κ) < 0 by linarith [div_pos hc hκ])
    have heq : -(c / κ) * (κ / 2) = -c + c * (τ₀ / 2) / τ₀ := by
      field_simp [hκ.ne', hτ₀_pos.ne']
      ring
    linarith
  have hcont_lhs : ContinuousOn (fun σ : ℝ ↦ Real.exp (-c + c * σ / τ₀)) (Icc 0 τ₀) := by
    refine Continuous.continuousOn ?_
    fun_prop
  have hcont_rhs :
      ContinuousOn (fun σ : ℝ ↦ Real.exp (-(c / κ) * modGreedyF c κ σ)) (Icc 0 τ₀) := by
    have hN := (continuousOn_modGreedyN_Icc hc hκ).mono (Icc_subset_Icc_right hτ₀_mem.2)
    have hQ : ContinuousOn (modGreedyQ c κ) (Icc 0 τ₀) := by
      have : modGreedyQ c κ = fun t ↦ modGreedyN c κ t + t + κ - 1 := by
        funext t; exact modGreedyQ_def c κ t
      rw [this]
      exact ((hN.add continuousOn_id).add continuousOn_const).sub continuousOn_const
    have hF : ContinuousOn (modGreedyF c κ) (Icc 0 τ₀) := by
      have : modGreedyF c κ = fun t ↦ modGreedyN c κ t * modGreedyQ c κ t := by
        funext t; exact modGreedyF_def c κ t
      rw [this]
      exact hN.mul hQ
    exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hF)
  have hint_lt : ∫ σ in (0 : ℝ)..τ₀, Real.exp (-c + c * σ / τ₀) <
      ∫ σ in (0 : ℝ)..τ₀, Real.exp (-(c / κ) * modGreedyF c κ σ) :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hτ₀_pos
      hcont_lhs hcont_rhs (fun σ hσ ↦ hchord_le σ (Ioc_subset_Icc_self hσ)) hchord_lt
  have hchord_int : ∫ σ in (0 : ℝ)..τ₀, Real.exp (-c + c * σ / τ₀) =
      (τ₀ / c) * (1 - Real.exp (-c)) := by
    have hderiv : ∀ σ ∈ uIcc (0 : ℝ) τ₀,
        HasDerivAt (fun t : ℝ ↦ (τ₀ / c) * Real.exp (-c + c * t / τ₀))
          (Real.exp (-c + c * σ / τ₀)) σ := by
      intro σ _
      have harg : HasDerivAt (fun t : ℝ ↦ -c + c * t / τ₀) (c / τ₀) σ := by
        have h1 : HasDerivAt (fun t : ℝ ↦ c * t / τ₀) (c / τ₀) σ := by
          simpa using ((hasDerivAt_id σ).const_mul c).div_const τ₀
        exact h1.const_add (-c)
      have hexp := harg.exp.const_mul (τ₀ / c)
      convert hexp using 1
      field_simp [hc.ne', hτ₀_pos.ne']
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_lhs.intervalIntegrable_of_Icc hτ₀_pos.le)
    rw [hftc]
    have h1 : -c + c * τ₀ / τ₀ = 0 := by field_simp [hτ₀_pos.ne']; ring
    have h2 : -c + c * 0 / τ₀ = -c := by ring
    rw [h1, h2, Real.exp_zero]
    ring
  have hN0 := modGreedyN_integral_eq hc hκ hτ₀_pos.le le_rfl
  rw [modGreedyN_tau0 hc hκ] at hN0
  have hint_eq : ∫ σ in (0 : ℝ)..τ₀,
      Real.exp (-(c / κ) * modGreedyN c κ σ * (modGreedyN c κ σ + σ + κ - 1)) =
      ∫ σ in (0 : ℝ)..τ₀, Real.exp (-(c / κ) * modGreedyF c κ σ) := by
    congr 1
    funext σ
    rw [modGreedyF_def, modGreedyQ_def]
    ring_nf
  rw [hint_eq] at hN0
  have hineq : 1 < τ₀ * (2 - (1 - Real.exp (-c)) / c) := by
    have h1 : 0 > 1 - 2 * τ₀ + (τ₀ / c) * (1 - Real.exp (-c)) := by linarith
    have h2 : 2 * τ₀ - (τ₀ / c) * (1 - Real.exp (-c)) =
        τ₀ * (2 - (1 - Real.exp (-c)) / c) := by ring
    linarith
  have hden_pos : 0 < 2 - (1 - Real.exp (-c)) / c := by
    have hexp : 1 - c < Real.exp (-c) := by
      have := Real.add_one_lt_exp (neg_ne_zero.mpr hc.ne')
      linarith
    have hfrac : (1 - Real.exp (-c)) / c < 1 := by
      rw [div_lt_one hc]
      linarith
    linarith
  exact (div_lt_iff₀ hden_pos).mpr (by linarith)

/-- Strict upper bound on the asymptotic matching fraction `1 - τ₀` (`main.tex:291, 740`):
`1 - modGreedyTau0 c κ < (c - 1 + exp (-c)) / (2 * c - 1 + exp (-c))` for all `c > 0`, `κ > 0`. -/
theorem one_sub_modGreedyTau0_lt {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    1 - modGreedyTau0 c κ < (c - 1 + Real.exp (-c)) / (2 * c - 1 + Real.exp (-c)) := by
  have hgt := modGreedyTau0_gt_chord_bound hc hκ
  have hexp : 1 - c < Real.exp (-c) := by
    have := Real.add_one_lt_exp (neg_ne_zero.mpr hc.ne')
    linarith
  have hden1 : 0 < 2 * c - 1 + Real.exp (-c) := by linarith
  have h2c : 2 - (1 - Real.exp (-c)) / c = (2 * c - 1 + Real.exp (-c)) / c := by
    field_simp [hc.ne']
    ring
  have halg : 1 - 1 / (2 - (1 - Real.exp (-c)) / c) =
      (c - 1 + Real.exp (-c)) / (2 * c - 1 + Real.exp (-c)) := by
    rw [h2c, one_div_div, sub_eq_iff_eq_add, ← add_div, eq_div_iff hden1.ne']
    ring
  linarith

end

end Papers.arxiv_2307_00657
