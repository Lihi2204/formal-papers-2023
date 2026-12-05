module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Moya, "Vertically invariant minimal
   surfaces in unimodular semidirect products", arXiv:2307.14716 (v1),
   https://arxiv.org/abs/2307.14716. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14716.Geometry
public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Flat `\widetilde{E}(2)` Vertically Invariant Minimal Surfaces (`c = 1`)

This module formalizes Subsections 6.1–6.2 (`\label{sec6}`,
lines 498–616) of David Moya, *Vertically invariant minimal surfaces in unimodular semidirect
products* (`arXiv:2307.14716v1`), under standard Lean axioms (see `E2TypeII.lean` for Theorem 6
item 6 on Type II curves and `E2NonFlatMinimal.lean` for `c > 1`):

* **Flat `\widetilde{E}(2)` (`c = 1`) minimal ODEs**: explicit helicoidal vertical orbit formula,
  equivalence of `IsVerticallyInvariantCmc (e2Matrix 1) 0` with the angle ODE system `(se2)`
  (`IsFlatE2MinimalAngle`) and planar arc-length curvature equation `(se3)`/`(se4)`
  (`IsFlatE2MinimalCurve`), and identification with `EuclideanGeometry.planarSignedCurvature`.
* **Type I solutions**: straight lines through the origin, ODE uniqueness
  (`flatE2Curve_unique_of_initial`), and characterization of any solution touching the origin or
  having a zero of curvature.
* **First integral and exact quadratic radial law**: conservation of
  `\kappa(t)\sqrt{1 + \|\gamma(t)\|^2} = C_0` with `C_0^2 < 1`, the closed-form identity
  `\|\gamma(t)\|^2 = \|\gamma(0)\|^2 + 2\langle \gamma(0), \gamma'(0)\rangle t + (1 - C_0^2) t^2`,
  and the shifted radial expansion `flatE2_rad_sq_expanded`.
* **Theorem 6, Parts (1)–(5)**: sharp curvature bound `|\kappa| \le 1/2`,
  Type I vs. strict convexity dichotomy, global existence on `\mathbb{R}` and `\kappa(t) \to 0`
  as `t \to \pm\infty`, the curvature ODE `\langle \gamma, \gamma'\rangle \kappa +
  (1 + \|\gamma\|^2)\kappa' = 0`, and `SO(2)` rotation invariance.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_14716

open Filter Topology TauCeti
open scoped Real InnerProductSpace EuclideanSpace NNReal

noncomputable section

/-! ### Private Euclidean and ODE helpers -/

section Helpers

private lemma e2_inner_eq (u v : E2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma e2_norm_sq_eq (u : E2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, e2_inner_eq]; ring

private lemma e2_inner_rot90_skew (u v : E2) :
    inner ℝ u (EuclideanGeometry.rot90 v) = -inner ℝ (EuclideanGeometry.rot90 u) v := by
  simp only [e2_inner_eq, EuclideanGeometry.rot90_apply_zero, EuclideanGeometry.rot90_apply_one]
  ring

private lemma aop_e2Matrix_one_eq_rot90CLM :
    SemidirectR2R.Aop (e2Matrix 1) = EuclideanGeometry.rot90CLM := by
  apply ContinuousLinearMap.ext; intro v
  ext i; fin_cases i
  · simp [SemidirectR2R.Aop_apply_zero, EuclideanGeometry.rot90CLM_apply]
  · simp [SemidirectR2R.Aop_apply_one, EuclideanGeometry.rot90CLM_apply]

private lemma expOp_e2Matrix_one_eq_planarRot (s : ℝ) (u : E2) :
    SemidirectR2R.expOp (e2Matrix 1) s u = EuclideanGeometry.planarRot s u := by
  let f : ℝ → E2 := fun t ↦
    SemidirectR2R.expOp (e2Matrix 1) (-t) (EuclideanGeometry.planarRot t u)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f 0 t := by
    intro t
    have hw : HasDerivAt (fun r ↦ EuclideanGeometry.planarRot r u)
        (SemidirectR2R.Aop (e2Matrix 1) (EuclideanGeometry.planarRot t u)) t := by
      rw [aop_e2Matrix_one_eq_rot90CLM, EuclideanGeometry.rot90CLM_apply]
      exact EuclideanGeometry.hasDerivAt_planarRot_apply t u
    have hexp : HasDerivAt (fun r : ℝ ↦ SemidirectR2R.expOp (e2Matrix 1) (-r))
        (-(SemidirectR2R.expOp (e2Matrix 1) (-t) * SemidirectR2R.Aop (e2Matrix 1))) t := by
      have h := (SemidirectR2R.hasDerivAt_expOp (e2Matrix 1) (-t)).scomp t (hasDerivAt_id t).neg
      change HasDerivAt (fun r : ℝ ↦ SemidirectR2R.expOp (e2Matrix 1) (-r)) _ t at h
      convert h using 1
      rw [neg_one_smul]
    have hclm := hexp.clm_apply hw
    change HasDerivAt f _ t at hclm
    convert hclm using 1
    simp
  have hf_const : f s = f 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hf_deriv t).differentiableAt)
      (fun t ↦ (hf_deriv t).deriv) s 0
  have hf0 : f 0 = u := by simp [f]
  rw [hf0] at hf_const
  calc
    SemidirectR2R.expOp (e2Matrix 1) s u
      = SemidirectR2R.expOp (e2Matrix 1) s (f s) := by rw [hf_const]
    _ = EuclideanGeometry.planarRot s u := by simp [f]

private lemma hasDerivAt_unitVec (θ : ℝ → ℝ) {θ' t : ℝ} (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![Real.cos (θ s), Real.sin (θ s)] : E2))
      (θ' • EuclideanGeometry.rot90
        (WithLp.toLp 2 ![Real.cos (θ t), Real.sin (θ t)])) t := by
  let e₀ : E2 := WithLp.toLp 2 ![1, 0]
  let e₁ : E2 := WithLp.toLp 2 ![0, 1]
  have hdecomp : ∀ a b : ℝ, (WithLp.toLp 2 ![a, b] : E2) = a • e₀ + b • e₁ := by
    intro a b; ext i; fin_cases i <;> simp [e₀, e₁]
  have h1 : HasDerivAt (fun s ↦ Real.cos (θ s)) (-Real.sin (θ t) * θ') t := by
    have hc := (Real.hasDerivAt_cos (θ t)).scomp t hθ
    change HasDerivAt (fun s ↦ Real.cos (θ s)) _ t at hc
    simpa [smul_eq_mul, mul_comm] using hc
  have h2 : HasDerivAt (fun s ↦ Real.sin (θ s)) (Real.cos (θ t) * θ') t := by
    have hs := (Real.hasDerivAt_sin (θ t)).scomp t hθ
    change HasDerivAt (fun s ↦ Real.sin (θ s)) _ t at hs
    simpa [smul_eq_mul, mul_comm] using hs
  have hsum := (h1.smul_const e₀).add (h2.smul_const e₁)
  change HasDerivAt (fun s ↦ Real.cos (θ s) • e₀ + Real.sin (θ s) • e₁) _ t at hsum
  rw [show (fun s ↦ Real.cos (θ s) • e₀ + Real.sin (θ s) • e₁) =
      fun s ↦ (WithLp.toLp 2 ![Real.cos (θ s), Real.sin (θ s)] : E2) from
    funext fun s ↦ (hdecomp _ _).symm] at hsum
  convert hsum using 1
  ext i; fin_cases i
  · simp [e₀, e₁, mul_comm]
  · simp [e₀, e₁, mul_comm]

private lemma exists_unitVec_angle {v : E2} (hv : ‖v‖ = 1) :
    ∃ θ₀ : ℝ, WithLp.toLp 2 ![Real.cos θ₀, Real.sin θ₀] = v := by
  let z : ℂ := ⟨v 0, v 1⟩
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h1 : v 0 ^ 2 + v 1 ^ 2 = 1 := by rw [← e2_norm_sq_eq, hv, one_pow]
      linarith
    nlinarith [norm_nonneg z]
  refine ⟨Complex.arg z, ?_⟩
  ext i; fin_cases i
  · have hc := Complex.cos_arg (by intro h0; simp [h0] at hz_norm : z ≠ 0)
    rw [hz_norm, div_one] at hc; exact hc
  · have hs := Complex.sin_arg z
    rw [hz_norm, div_one] at hs; exact hs

private lemma exists_global_of_bounded_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : E → E} (hF_smooth : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hF_bound : ∀ X : E, ‖F X‖ ≤ L) (t₀ : ℝ) (X₀ : E) :
    ∃ α : ℝ → E, α t₀ = X₀ ∧ ∀ t : ℝ, HasDerivAt α (F (α t)) t := by
  suffices h0 : ∃ β : ℝ → E, β 0 = X₀ ∧ ∀ t : ℝ, HasDerivAt β (F (β t)) t by
    obtain ⟨β, hβ0, hβ⟩ := h0
    refine ⟨fun t ↦ β (t - t₀), by simp [hβ0], fun t ↦ ?_⟩
    have h := (hβ (t - t₀)).scomp t ((hasDerivAt_id t).sub_const t₀)
    change HasDerivAt (fun r ↦ β (r - t₀)) (1 • F (β (t - t₀))) t at h
    simpa only [one_smul] using h
  have hlip_ball (T : ℝ) :
      ∃ K : ℝ≥0, LipschitzOnWith K F (Metric.closedBall X₀ ((L : ℝ) * T + 1)) := by
    let r : ℝ := (L : ℝ) * T + 1
    obtain ⟨M, hM⟩ := (isCompact_closedBall X₀ r).exists_bound_of_continuousOn
      ((hF_smooth.continuous_fderiv one_ne_zero).continuousOn)
    refine ⟨(max M 0).toNNReal, ?_⟩
    refine (convex_closedBall X₀ r).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun X _ ↦ hF_smooth.differentiable one_ne_zero X) fun X hX ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hM X hX).trans (le_max_left _ _)
  have hex_ball (n : ℕ) :
      ∃ β : ℝ → E, β 0 = X₀ ∧
        ∀ t ∈ Set.Icc (-(n + 1 : ℝ)) (n + 1 : ℝ),
          HasDerivWithinAt β (F (β t)) (Set.Icc (-(n + 1 : ℝ)) (n + 1 : ℝ)) t := by
    let T : ℝ := n + 1
    let a : ℝ≥0 := ((L : ℝ) * T + 1).toNNReal
    have ha : (a : ℝ) = (L : ℝ) * T + 1 := Real.coe_toNNReal _ (by positivity)
    obtain ⟨K, hlip⟩ := hlip_ball T
    have hT0 : (0 : ℝ) ∈ Set.Icc (-T) T := ⟨by dsimp [T]; linarith, by dsimp [T]; linarith⟩
    have hpl : IsPicardLindelof (fun _ ↦ F) (tmin := -T) (tmax := T) ⟨0, hT0⟩ X₀ a 0 L K := by
      refine IsPicardLindelof.of_time_independent (fun X _ ↦ hF_bound X) (ha ▸ hlip) ?_
      change (L : ℝ) * max (T - 0) (0 - (-T)) ≤ (a : ℝ) - 0
      rw [sub_zero, zero_sub, neg_neg, max_self, ha, sub_zero]
      linarith
    exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose β hβ0 hβd using hex_ball
  have hagree : ∀ (m n : ℕ), m ≤ n → ∀ t ∈ Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ),
      β m t = β n t := by
    intro m n hmn t ht
    let T : ℝ := m + 1
    let a : ℝ≥0 := ((L : ℝ) * T + 1).toNNReal
    have ha : (a : ℝ) = (L : ℝ) * T + 1 := Real.coe_toNNReal _ (by positivity)
    obtain ⟨K, hlip⟩ := hlip_ball T
    have hsub : Set.Icc (-T) T ⊆ Set.Icc (-(n + 1 : ℝ)) (n + 1 : ℝ) := by
      intro s hs
      have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hstay (k : ℕ) (hk : Set.Icc (-T) T ⊆ Set.Icc (-(k + 1 : ℝ)) (k + 1 : ℝ)) :
        ∀ s ∈ Set.Icc (-T) T, β k s ∈ Metric.closedBall X₀ (a : ℝ) := by
      intro s hs
      rw [Metric.mem_closedBall, dist_eq_norm, ← hβ0 k, ha]
      have hT_pos : (0 : ℝ) < T := by dsimp [T]; positivity
      rcases le_total 0 s with hs0 | hs0
      · have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (𝕜 := ℝ) (f := β k) (f' := fun r ↦ F (β k r))
          (fun r (hr : r ∈ Set.Icc 0 s) ↦
            (hβd k r (hk ⟨by linarith [hr.1], hr.2.trans hs.2⟩)).mono
              (fun u (hu : u ∈ Set.Icc 0 s) ↦ hk ⟨by linarith [hu.1], hu.2.trans hs.2⟩))
          (fun r _ ↦ hF_bound (β k r)) (convex_Icc 0 s)
          (Set.left_mem_Icc.mpr hs0) (Set.right_mem_Icc.mpr hs0)
        simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs0] at hmv
        have : (L : ℝ) * s ≤ (L : ℝ) * T := mul_le_mul_of_nonneg_left hs.2 L.coe_nonneg
        linarith
      · have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (𝕜 := ℝ) (f := β k) (f' := fun r ↦ F (β k r))
          (fun r (hr : r ∈ Set.Icc s 0) ↦
            (hβd k r (hk ⟨hs.1.trans hr.1, by linarith [hr.2]⟩)).mono
              (fun u (hu : u ∈ Set.Icc s 0) ↦ hk ⟨hs.1.trans hu.1, by linarith [hu.2]⟩))
          (fun r _ ↦ hF_bound (β k r)) (convex_Icc s 0)
          (Set.left_mem_Icc.mpr hs0) (Set.right_mem_Icc.mpr hs0)
        rw [norm_sub_rev] at hmv
        simp only [Real.norm_eq_abs, zero_sub, abs_neg] at hmv
        rw [abs_of_nonpos hs0] at hmv
        have : (L : ℝ) * (-s) ≤ (L : ℝ) * T :=
          mul_le_mul_of_nonneg_left (by linarith [hs.1]) L.coe_nonneg
        linarith
    exact ODE_solution_unique_of_mem_Icc
      (v := fun _ ↦ F) (s := fun _ ↦ Metric.closedBall X₀ (a : ℝ)) (K := K)
      (a := -T) (b := T) (t₀ := 0) (fun _ _ ↦ by rw [ha]; exact hlip)
      ⟨by dsimp [T]; linarith, by dsimp [T]; linarith⟩
      (fun r hr ↦ (hβd m r hr).continuousWithinAt)
      (fun r hr ↦ (hβd m r (Set.Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
      (fun r hr ↦ hstay m Set.Subset.rfl r (Set.Ioo_subset_Icc_self hr))
      (fun r hr ↦ (hβd n r (hsub hr)).continuousWithinAt.mono hsub)
      (fun r hr ↦ (hβd n r (hsub (Set.Ioo_subset_Icc_self hr))).hasDerivAt
        (Filter.mem_of_superset (Icc_mem_nhds hr.1 hr.2) hsub))
      (fun r hr ↦ hstay n hsub r (Set.Ioo_subset_Icc_self hr))
      (by rw [hβ0 m, hβ0 n]) ht
  let idx : ℝ → ℕ := fun t ↦ Nat.ceil |t|
  refine ⟨fun t ↦ β (idx t) t, by simp [idx, hβ0 0], fun t ↦ ?_⟩
  let N : ℕ := idx t + 1
  have hmem : t ∈ Set.Ioo (-(N + 1 : ℝ)) (N + 1 : ℝ) := by
    have ht_le : |t| ≤ idx t := Nat.le_ceil |t|
    have hN : (idx t : ℝ) < (N : ℝ) := by simp [N]
    exact ⟨by linarith [(abs_le.mp ht_le).1], by linarith [(abs_le.mp ht_le).2]⟩
  have hev : (fun s ↦ β (idx s) s) =ᶠ[𝓝 t] β N := by
    refine Filter.mem_of_superset (Ioo_mem_nhds hmem.1 hmem.2) fun s hs ↦ ?_
    have hs_abs : |s| ≤ ((N + 1 : ℕ) : ℝ) := by
      push_cast; exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hidx_le : idx s ≤ N + 1 := Nat.ceil_le.mpr hs_abs
    exact hagree (idx s) (N + 1) hidx_le s
      ⟨by linarith [abs_le.mp (Nat.le_ceil |s|)],
       by linarith [abs_le.mp (Nat.le_ceil |s|)]⟩ |>.trans
      (hagree N (N + 1) (Nat.le_succ N) s ⟨by linarith [hs.1], by linarith [hs.2]⟩).symm
  have hderiv_N : HasDerivAt (β N) (F (β N t)) t :=
    (hβd N t (Set.Ioo_subset_Icc_self hmem)).hasDerivAt
      (Filter.mem_of_superset (Ioo_mem_nhds hmem.1 hmem.2) Set.Ioo_subset_Icc_self)
  have hval : (fun r ↦ β (idx r) r) t = β N t :=
    hagree (idx t) N (Nat.le_succ _) t
      ⟨by linarith [abs_le.mp (Nat.le_ceil |t|)], by linarith [abs_le.mp (Nat.le_ceil |t|)]⟩
  rw [hval]
  exact hderiv_N.congr_of_eventuallyEq hev

private lemma tendsto_quadratic_atTop {a b c : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ c + b * t + a * t ^ 2) atTop atTop := by
  have hlin : Tendsto (fun t : ℝ ↦ a * t + b) atTop atTop :=
    tendsto_atTop_add_const_right atTop b (tendsto_id.const_mul_atTop ha)
  have hmul : Tendsto (fun t : ℝ ↦ (a * t + b) * t) atTop atTop :=
    hlin.atTop_mul_atTop₀ tendsto_id
  have hshift := tendsto_atTop_add_const_left atTop c hmul
  convert hshift using 1
  ext t; ring

private lemma tendsto_quadratic_atBot {a b c : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ c + b * t + a * t ^ 2) atBot atTop := by
  have hcomp := (tendsto_quadratic_atTop (a := a) (b := -b) (c := c) ha).comp
    tendsto_neg_atBot_atTop
  convert hcomp using 1
  ext t; simp [Function.comp_apply]

end Helpers

/-! ### Section 1: Flat `\widetilde{E}(2)` (`c = 1`) Minimal ODEs and Planar Curvature Bridge -/

section FlatE2Equations

/-- Helicoidal orbit formula `(510)` in flat `\widetilde{E}(2)`: vertical left translation by
`s` sends `(x, y, 0)` to `(x \cos s - y \sin s, x \sin s + y \cos s, s)`. -/
theorem verticalTranslation_e2Matrix_one (x y s : ℝ) :
    verticalTranslation (e2Matrix 1) s (SemidirectR2R.mk (A := e2Matrix 1) x y 0) =
      SemidirectR2R.mk (A := e2Matrix 1)
        (x * Real.cos s - y * Real.sin s) (x * Real.sin s + y * Real.cos s) s := by
  rw [verticalTranslation_apply]
  apply SemidirectR2R.ext
  · rw [← SemidirectR2R.horiz_apply_zero, SemidirectR2R.horiz_mul]
    simp only [SemidirectR2R.vert_mk, SemidirectR2R.horiz_mk, expOp_e2Matrix_one_eq_planarRot]
    simp; ring
  · rw [← SemidirectR2R.horiz_apply_one, SemidirectR2R.horiz_mul]
    simp only [SemidirectR2R.vert_mk, SemidirectR2R.horiz_mk, expOp_e2Matrix_one_eq_planarRot]
    simp; ring
  · simp

/-- Angle-parameterized ODE system `(se2)` for vertically invariant minimal surfaces in flat
`\widetilde{E}(2)` (`c = 1`). -/
def IsFlatE2MinimalAngle (x y θ : ℝ → ℝ) (s : Set ℝ := Set.univ) : Prop :=
  ∀ t ∈ s, HasDerivAt x (Real.cos (θ t)) t ∧ HasDerivAt y (Real.sin (θ t)) t ∧
    HasDerivAt θ ((x t * Real.sin (θ t) - y t * Real.cos (θ t)) /
      (1 + x t ^ 2 + y t ^ 2)) t

/-- Definitional unfolding of `IsFlatE2MinimalAngle`. -/
theorem isFlatE2MinimalAngle_def (x y θ : ℝ → ℝ) (s : Set ℝ) :
    IsFlatE2MinimalAngle x y θ s ↔
      ∀ t ∈ s, HasDerivAt x (Real.cos (θ t)) t ∧ HasDerivAt y (Real.sin (θ t)) t ∧
        HasDerivAt θ ((x t * Real.sin (θ t) - y t * Real.cos (θ t)) /
          (1 + x t ^ 2 + y t ^ 2)) t := by
  unfold IsFlatE2MinimalAngle; rfl

@[simp]
theorem isFlatE2MinimalAngle_iff (x y θ : ℝ → ℝ) (s : Set ℝ) :
    IsFlatE2MinimalAngle x y θ s ↔
      ∀ t ∈ s, HasDerivAt x (Real.cos (θ t)) t ∧ HasDerivAt y (Real.sin (θ t)) t ∧
        HasDerivAt θ ((x t * Real.sin (θ t) - y t * Real.cos (θ t)) /
          (1 + x t ^ 2 + y t ^ 2)) t := by
  unfold IsFlatE2MinimalAngle; rfl

/-- Equivalence between `IsVerticallyInvariantCmc (e2Matrix 1) 0` and `(se2)` (`(e2)`). -/
theorem isVerticallyInvariantCmc_e2Matrix_one_iff (x y θ : ℝ → ℝ) (s : Set ℝ) :
    IsVerticallyInvariantCmc (e2Matrix 1) 0 x y θ s ↔ IsFlatE2MinimalAngle x y θ s := by
  rw [isVerticallyInvariantCmc_iff, isFlatE2MinimalAngle_iff]
  refine forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hden :
      0 < 2 * (1 + (x t * Real.cos (θ t) + y t * Real.sin (θ t)) ^ 2) ^ ((3 : ℝ) / 2) := by
    positivity
  have hquad : (0 : ℝ) < 1 + x t ^ 2 + y t ^ 2 := by positivity
  constructor
  · rintro ⟨θ', hθ', hH⟩
    rw [meanCurvatureValue_e2Matrix_one, div_eq_zero_iff] at hH
    have hnum : x t * Real.sin (θ t) - y t * Real.cos (θ t) - (1 + x t ^ 2 + y t ^ 2) * θ' = 0 :=
      hH.resolve_right hden.ne'
    have hθ'_eq : θ' = (x t * Real.sin (θ t) - y t * Real.cos (θ t)) / (1 + x t ^ 2 + y t ^ 2) := by
      rw [eq_div_iff hquad.ne']; linarith
    rwa [hθ'_eq] at hθ'
  · intro hθ'
    refine ⟨_, hθ', ?_⟩
    rw [meanCurvatureValue_e2Matrix_one, div_eq_zero_iff]
    left
    have hmul : (1 + x t ^ 2 + y t ^ 2) *
        ((x t * Real.sin (θ t) - y t * Real.cos (θ t)) / (1 + x t ^ 2 + y t ^ 2)) =
        x t * Real.sin (θ t) - y t * Real.cos (θ t) :=
      mul_div_cancel₀ _ hquad.ne'
    linarith

/-- Second-order coordinate differential equations `(530)`/`(534)` implied by `(se2)`. -/
theorem hasDerivAt_cos_sin_of_isFlatE2MinimalAngle {x y θ : ℝ → ℝ} {s : Set ℝ}
    (h : IsFlatE2MinimalAngle x y θ s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun r ↦ Real.cos (θ r))
        (-(((x t * Real.sin (θ t) - y t * Real.cos (θ t)) / (1 + x t ^ 2 + y t ^ 2)) *
          Real.sin (θ t))) t ∧
      HasDerivAt (fun r ↦ Real.sin (θ r))
        (((x t * Real.sin (θ t) - y t * Real.cos (θ t)) / (1 + x t ^ 2 + y t ^ 2)) *
          Real.cos (θ t)) t := by
  obtain ⟨_, _, hθ⟩ := h t ht
  refine ⟨?_, ?_⟩
  · have hc := (Real.hasDerivAt_cos (θ t)).scomp t hθ
    change HasDerivAt (fun r ↦ Real.cos (θ r)) _ t at hc
    convert hc using 1; simp [smul_eq_mul]
  · have hs := (Real.hasDerivAt_sin (θ t)).scomp t hθ
    change HasDerivAt (fun r ↦ Real.sin (θ r)) _ t at hs
    convert hs using 1

/-- Arc-length planar curve formulation `(se3)`/`(se4)` of flat `\widetilde{E}(2)` minimal
generating curves. -/
def IsFlatE2MinimalCurve (γ : ℝ → E2) : Prop :=
  ∀ t : ℝ, HasDerivAt γ (deriv γ t) t ∧ ‖deriv γ t‖ = 1 ∧
    HasDerivAt (deriv γ)
      ((inner ℝ (EuclideanGeometry.rot90 (γ t)) (deriv γ t) / (1 + ‖γ t‖ ^ 2)) •
        EuclideanGeometry.rot90 (deriv γ t)) t

/-- Definitional unfolding of `IsFlatE2MinimalCurve`. -/
theorem isFlatE2MinimalCurve_def (γ : ℝ → E2) :
    IsFlatE2MinimalCurve γ ↔
      ∀ t : ℝ, HasDerivAt γ (deriv γ t) t ∧ ‖deriv γ t‖ = 1 ∧
        HasDerivAt (deriv γ)
          ((inner ℝ (EuclideanGeometry.rot90 (γ t)) (deriv γ t) / (1 + ‖γ t‖ ^ 2)) •
            EuclideanGeometry.rot90 (deriv γ t)) t := by
  unfold IsFlatE2MinimalCurve; rfl

@[simp]
theorem isFlatE2MinimalCurve_iff (γ : ℝ → E2) :
    IsFlatE2MinimalCurve γ ↔
      ∀ t : ℝ, HasDerivAt γ (deriv γ t) t ∧ ‖deriv γ t‖ = 1 ∧
        HasDerivAt (deriv γ)
          ((inner ℝ (EuclideanGeometry.rot90 (γ t)) (deriv γ t) / (1 + ‖γ t‖ ^ 2)) •
            EuclideanGeometry.rot90 (deriv γ t)) t := by
  unfold IsFlatE2MinimalCurve; rfl

/-- Signed planar curvature of a flat `\widetilde{E}(2)` minimal curve equals
`\frac{\langle J\gamma(t), \gamma'(t)\rangle}{1 + \|\gamma(t)\|^2}` (`(se4)`). -/
theorem planarSignedCurvature_of_isFlatE2MinimalCurve {γ : ℝ → E2}
    (hγ : IsFlatE2MinimalCurve γ) (t : ℝ) :
    EuclideanGeometry.planarSignedCurvature γ t =
      inner ℝ (EuclideanGeometry.rot90 (γ t)) (deriv γ t) / (1 + ‖γ t‖ ^ 2) := by
  obtain ⟨_, hunit, hγ''⟩ := hγ t
  rw [EuclideanGeometry.planarSignedCurvature_of_norm_deriv_eq_one hunit, hγ''.deriv,
    EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_self_rot90, hunit]
  ring

/-- Every solution `(x, y, \theta)` of `(se2)` on `\mathbb{R}` defines an arc-length solution
`\gamma(t) = (x(t), y(t))` of `(se3)`/`(se4)`. -/
theorem isFlatE2MinimalCurve_of_angle {x y θ : ℝ → ℝ}
    (h : IsFlatE2MinimalAngle x y θ Set.univ) :
    IsFlatE2MinimalCurve (fun t ↦ WithLp.toLp 2 ![x t, y t]) := by
  let γ : ℝ → E2 := fun t ↦ WithLp.toLp 2 ![x t, y t]
  let e₀ : E2 := WithLp.toLp 2 ![1, 0]
  let e₁ : E2 := WithLp.toLp 2 ![0, 1]
  have hdecomp : ∀ a b : ℝ, (WithLp.toLp 2 ![a, b] : E2) = a • e₀ + b • e₁ := by
    intro a b; ext i; fin_cases i <;> simp [e₀, e₁]
  have hγ' : ∀ t : ℝ, HasDerivAt γ (WithLp.toLp 2 ![Real.cos (θ t), Real.sin (θ t)]) t := by
    intro t
    obtain ⟨hx, hy, _⟩ := h t trivial
    have hsum := (hx.smul_const e₀).add (hy.smul_const e₁)
    change HasDerivAt (fun s ↦ x s • e₀ + y s • e₁) _ t at hsum
    rw [show (fun s ↦ x s • e₀ + y s • e₁) = γ from funext fun s ↦ (hdecomp _ _).symm,
      ← hdecomp] at hsum
    exact hsum
  intro t
  have hd : deriv γ t = WithLp.toLp 2 ![Real.cos (θ t), Real.sin (θ t)] := (hγ' t).deriv
  have hunit : ‖deriv γ t‖ = 1 := by
    have hsq : ‖deriv γ t‖ ^ 2 = 1 := by
      rw [hd, e2_norm_sq_eq]; simp [Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (deriv γ t)]
  have hκ : inner ℝ (EuclideanGeometry.rot90 (γ t)) (deriv γ t) / (1 + ‖γ t‖ ^ 2) =
      (x t * Real.sin (θ t) - y t * Real.cos (θ t)) / (1 + x t ^ 2 + y t ^ 2) := by
    rw [hd, e2_inner_eq, e2_norm_sq_eq]
    simp only [γ, EuclideanGeometry.rot90_apply_zero, EuclideanGeometry.rot90_apply_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  refine ⟨hd ▸ hγ' t, hunit, ?_⟩
  obtain ⟨_, _, hθ⟩ := h t trivial
  have heq_fn : deriv γ = fun s ↦ WithLp.toLp 2 ![Real.cos (θ s), Real.sin (θ s)] :=
    funext fun s ↦ (hγ' s).deriv
  rw [hκ, hd, heq_fn]
  exact hasDerivAt_unitVec θ hθ

/-- Every solution `\gamma` of `(se3)`/`(se4)` admits a smooth tangent angle function
`\theta : \mathbb{R} \to \mathbb{R}` such that `(x, y, \theta)` solves `(se2)`. -/
theorem exists_angle_of_isFlatE2MinimalCurve {γ : ℝ → E2} (hγ : IsFlatE2MinimalCurve γ) :
    ∃ θ : ℝ → ℝ,
      IsFlatE2MinimalAngle (fun t ↦ γ t 0) (fun t ↦ γ t 1) θ Set.univ ∧
        ∀ t : ℝ, deriv γ t = WithLp.toLp 2 ![Real.cos (θ t), Real.sin (θ t)] := by
  let κ : ℝ → ℝ := fun t ↦ inner ℝ (EuclideanGeometry.rot90 (γ t)) (deriv γ t) / (1 + ‖γ t‖ ^ 2)
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ t).1.continuousAt
  have hγ'_cont : Continuous (deriv γ) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hγ t).2.2.continuousAt
  have hκ_cont : Continuous κ := by
    refine Continuous.div ?_ ?_ (fun t ↦ by positivity)
    · have hrot_cont : Continuous (fun t ↦ EuclideanGeometry.rot90 (γ t)) := by
        simpa only [Function.comp_def, EuclideanGeometry.rot90CLM_apply] using
          EuclideanGeometry.rot90CLM.continuous.comp hγ_cont
      exact hrot_cont.inner hγ'_cont
    · exact continuous_const.add (hγ_cont.norm.pow 2)
  obtain ⟨θ₀, hθ₀⟩ := exists_unitVec_angle (hγ 0).2.1
  let θ : ℝ → ℝ := fun t ↦ θ₀ + ∫ s in (0 : ℝ)..t, κ s
  have hθ_deriv : ∀ t : ℝ, HasDerivAt θ (κ t) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hκ_cont.intervalIntegrable 0 t)
      (hκ_cont.stronglyMeasurableAtFilter _ _) hκ_cont.continuousAt).const_add θ₀
  let w : ℝ → E2 := fun t ↦ WithLp.toLp 2 ![Real.cos (θ t), Real.sin (θ t)]
  let v : ℝ → E2 → E2 := fun t u ↦ κ t • EuclideanGeometry.rot90CLM u
  have hv_lip : ∀ t : ℝ, LipschitzWith (1 / 2 : ℝ≥0) (v t) := fun t ↦ by
    refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
    simp only [v, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      EuclideanGeometry.rot90CLM_apply]
    have hκ_le : |κ t| ≤ 1 / 2 := by
      have hden : (0 : ℝ) < 1 + ‖γ t‖ ^ 2 := by positivity
      have hcs : |inner ℝ (EuclideanGeometry.rot90 (γ t)) (deriv γ t)| ≤ ‖γ t‖ := by
        simpa [EuclideanGeometry.norm_rot90, (hγ t).2.1] using
          abs_real_inner_le_norm (EuclideanGeometry.rot90 (γ t)) (deriv γ t)
      have hsq : 2 * ‖γ t‖ ≤ 1 + ‖γ t‖ ^ 2 := by nlinarith [sq_nonneg (‖γ t‖ - 1)]
      calc |κ t| = |inner ℝ (EuclideanGeometry.rot90 (γ t)) (deriv γ t)| / (1 + ‖γ t‖ ^ 2) := by
            rw [abs_div, abs_of_pos hden]
        _ ≤ ‖γ t‖ / (1 + ‖γ t‖ ^ 2) := div_le_div_of_nonneg_right hcs hden.le
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hden two_pos]; linarith
    have hrot_sub : ‖EuclideanGeometry.rot90 u₁ - EuclideanGeometry.rot90 u₂‖ = ‖u₁ - u₂‖ := by
      rw [← EuclideanGeometry.rot90CLM_apply, ← EuclideanGeometry.rot90CLM_apply,
        ← map_sub, EuclideanGeometry.rot90CLM_apply, EuclideanGeometry.norm_rot90]
    rw [hrot_sub]
    calc |κ t| * ‖u₁ - u₂‖ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ :=
          mul_le_mul_of_nonneg_right hκ_le (norm_nonneg _)
      _ = ((1 / 2 : ℝ≥0) : ℝ) * ‖u₁ - u₂‖ := by norm_num
  have hw_eq : w = deriv γ :=
    ODE_solution_unique_univ (fun t ↦ (hv_lip t).lipschitzOnWith)
      (fun t ↦ ⟨by
        simpa only [v, EuclideanGeometry.rot90CLM_apply] using hasDerivAt_unitVec θ (hθ_deriv t),
        Set.mem_univ _⟩)
      (fun t ↦ ⟨by
        simpa only [v, EuclideanGeometry.rot90CLM_apply] using (hγ t).2.2,
        Set.mem_univ _⟩)
      (by dsimp only [w, θ]; rw [intervalIntegral.integral_same, add_zero]; exact hθ₀)
  refine ⟨θ, fun t _ ↦ ⟨?_, ?_, ?_⟩, fun t ↦ (congrFun hw_eq t).symm⟩
  · have h0 := (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t (hγ t).1
    rw [← congrFun hw_eq t] at h0; exact h0
  · have h1 := (EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t (hγ t).1
    rw [← congrFun hw_eq t] at h1; exact h1
  · have hκ_eq : κ t = (γ t 0 * Real.sin (θ t) - γ t 1 * Real.cos (θ t)) /
        (1 + γ t 0 ^ 2 + γ t 1 ^ 2) := by
      dsimp only [κ]
      rw [← congrFun hw_eq t, e2_inner_eq, e2_norm_sq_eq]
      simp [w]; ring
    rw [← hκ_eq]
    exact hθ_deriv t

end FlatE2Equations

/-! ### Section 2: Type I Solutions -/

section TypeISolutions

/-- A flat `\widetilde{E}(2)` minimal generating curve `\gamma` is of **Type I**
if it parameterizes an affine line passing through the origin. -/
def IsTypeIFlatE2Minimal (γ : ℝ → E2) : Prop :=
  IsFlatE2MinimalCurve γ ∧ ∃ (t₀ : ℝ) (v : E2), ‖v‖ = 1 ∧ ∀ t : ℝ, γ t = (t - t₀) • v

/-- Definitional unfolding of `IsTypeIFlatE2Minimal`. -/
theorem isTypeIFlatE2Minimal_def (γ : ℝ → E2) :
    IsTypeIFlatE2Minimal γ ↔
      IsFlatE2MinimalCurve γ ∧ ∃ (t₀ : ℝ) (v : E2), ‖v‖ = 1 ∧ ∀ t : ℝ, γ t = (t - t₀) • v := by
  unfold IsTypeIFlatE2Minimal; rfl

@[simp]
theorem isTypeIFlatE2Minimal_iff (γ : ℝ → E2) :
    IsTypeIFlatE2Minimal γ ↔
      IsFlatE2MinimalCurve γ ∧ ∃ (t₀ : ℝ) (v : E2), ‖v‖ = 1 ∧ ∀ t : ℝ, γ t = (t - t₀) • v := by
  unfold IsTypeIFlatE2Minimal; rfl

/-- Every straight line `t \mapsto (t - t_0) v` with `\|v\| = 1` through the origin solves
`IsFlatE2MinimalCurve`. -/
theorem isFlatE2MinimalCurve_line (t₀ : ℝ) {v : E2} (hv : ‖v‖ = 1) :
    IsFlatE2MinimalCurve (fun t ↦ (t - t₀) • v) := by
  let γ : ℝ → E2 := fun t ↦ (t - t₀) • v
  have hγ' : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).sub_const t₀).smul_const v
  intro t
  have hd : deriv γ t = v := (hγ' t).deriv
  have hκ : inner ℝ (EuclideanGeometry.rot90 (γ t)) (deriv γ t) / (1 + ‖γ t‖ ^ 2) = 0 := by
    rw [hd]; simp [γ, EuclideanGeometry.rot90_smul, inner_smul_left]
  rw [hd] at hκ
  dsimp only [γ] at hd hκ
  rw [hd]
  refine ⟨hγ' t, hv, ?_⟩
  rw [hκ, zero_smul, show deriv (fun s ↦ (s - t₀) • v) = fun _ ↦ v from
    funext fun s ↦ (hγ' s).deriv]
  exact hasDerivAt_const t v

/-- Angle-parameterized Type I straight line solving `(se2)`. -/
theorem isFlatE2MinimalAngle_line (θ₀ : ℝ) :
    IsFlatE2MinimalAngle (fun t ↦ t * Real.cos θ₀) (fun t ↦ t * Real.sin θ₀)
      (fun _ ↦ θ₀) Set.univ := by
  intro t _
  refine ⟨?_, ?_, ?_⟩
  · simpa using (hasDerivAt_id t).mul_const (Real.cos θ₀)
  · simpa using (hasDerivAt_id t).mul_const (Real.sin θ₀)
  · have hnum : t * Real.cos θ₀ * Real.sin θ₀ - t * Real.sin θ₀ * Real.cos θ₀ = 0 := by ring
    rw [hnum, zero_div]; exact hasDerivAt_const t θ₀

private def flatE2PhaseRhs (X : E2 × E2) : E2 × E2 :=
  (X.2, (inner ℝ (EuclideanGeometry.rot90 X.1) X.2 / (1 + ‖X.1‖ ^ 2)) •
    EuclideanGeometry.rot90 X.2)

private lemma contDiff_flatE2PhaseRhs : ContDiff ℝ 1 flatE2PhaseRhs := by
  have hfst : ContDiff ℝ 1 (fun X : E2 × E2 ↦ X.1) := contDiff_fst
  have hsnd : ContDiff ℝ 1 (fun X : E2 × E2 ↦ X.2) := contDiff_snd
  have hJ : ContDiff ℝ 1 EuclideanGeometry.rot90 := by
    rw [show EuclideanGeometry.rot90 = ⇑EuclideanGeometry.rot90CLM from
      funext fun v ↦ (EuclideanGeometry.rot90CLM_apply v).symm]
    exact EuclideanGeometry.rot90CLM.contDiff
  refine hsnd.prodMk ?_
  have hcoeff : ContDiff ℝ 1 (fun X : E2 × E2 ↦
      inner ℝ (EuclideanGeometry.rot90 X.1) X.2 / (1 + ‖X.1‖ ^ 2)) := by
    refine ContDiff.div ?_ ?_ (fun X ↦ by positivity)
    · exact ((hJ.comp hfst).inner (𝕜 := ℝ) hsnd)
    · have heq : (fun X : E2 × E2 ↦ 1 + ‖X.1‖ ^ 2) = fun X ↦ 1 + inner ℝ X.1 X.1 :=
        funext fun X ↦ by rw [real_inner_self_eq_norm_sq]
      rw [heq]; exact contDiff_const.add (ContDiff.inner (𝕜 := ℝ) hfst hfst)
  exact hcoeff.smul (hJ.comp hsnd)

/-- Uniqueness of solutions to the second-order flat `\widetilde{E}(2)` minimal ODE `(se3)`
from initial position and velocity `(γ t₀, deriv γ t₀)`. -/
theorem flatE2Curve_unique_of_initial {γ₁ γ₂ : ℝ → E2}
    (hγ₁ : IsFlatE2MinimalCurve γ₁) (hγ₂ : IsFlatE2MinimalCurve γ₂) {t₀ : ℝ}
    (hp : γ₁ t₀ = γ₂ t₀) (hv : deriv γ₁ t₀ = deriv γ₂ t₀) :
    γ₁ = γ₂ := by
  let X₁ : ℝ → E2 × E2 := fun s ↦ (γ₁ s, deriv γ₁ s)
  let X₂ : ℝ → E2 × E2 := fun s ↦ (γ₂ s, deriv γ₂ s)
  have hX₁ : ∀ s : ℝ, HasDerivAt X₁ (flatE2PhaseRhs (X₁ s)) s := fun s ↦
    (hγ₁ s).1.prodMk (hγ₁ s).2.2
  have hX₂ : ∀ s : ℝ, HasDerivAt X₂ (flatE2PhaseRhs (X₂ s)) s := fun s ↦
    (hγ₂ s).1.prodMk (hγ₂ s).2.2
  refine funext fun t ↦ ?_
  let a : ℝ := min (-|t|) (-|t₀|) - 1
  let b : ℝ := max |t| |t₀| + 1
  have hcomp_img : IsCompact ((X₁ '' Set.Icc a b) ∪ (X₂ '' Set.Icc a b)) :=
    (isCompact_Icc.image (continuous_iff_continuousAt.mpr fun s ↦ (hX₁ s).continuousAt)).union
      (isCompact_Icc.image (continuous_iff_continuousAt.mpr fun s ↦ (hX₂ s).continuousAt))
  obtain ⟨R, hR⟩ := hcomp_img.isBounded.subset_closedBall (0 : E2 × E2)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E2 × E2) R).exists_bound_of_continuousOn
    ((contDiff_flatE2PhaseRhs.continuous_fderiv one_ne_zero).continuousOn)
  let K : ℝ≥0 := (max M 0).toNNReal
  have hlip : LipschitzOnWith K flatE2PhaseRhs (Metric.closedBall (0 : E2 × E2) R) := by
    refine (convex_closedBall (0 : E2 × E2) R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun X _ ↦ contDiff_flatE2PhaseRhs.differentiable one_ne_zero X) fun X hX ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hM X hX).trans (le_max_left _ _)
  have ha_t₀ : a < t₀ := by dsimp [a]; linarith [min_le_right (-|t|) (-|t₀|), neg_abs_le t₀]
  have hb_t₀ : t₀ < b := by dsimp [b]; linarith [le_max_right |t| |t₀|, le_abs_self t₀]
  have hu := ODE_solution_unique_of_mem_Icc
    (v := fun _ ↦ flatE2PhaseRhs) (s := fun _ ↦ Metric.closedBall (0 : E2 × E2) R)
    (a := a) (b := b) (t₀ := t₀) (fun _ _ ↦ hlip) ⟨ha_t₀, hb_t₀⟩
    (fun s _ ↦ (hX₁ s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hX₁ s)
    (fun s hs ↦ hR (Or.inl ⟨s, Set.Ioo_subset_Icc_self hs, rfl⟩))
    (fun s _ ↦ (hX₂ s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hX₂ s)
    (fun s hs ↦ hR (Or.inr ⟨s, Set.Ioo_subset_Icc_self hs, rfl⟩))
    (Prod.ext hp hv)
  have ht_mem : t ∈ Set.Icc a b :=
    ⟨by dsimp [a]; linarith [min_le_left (-|t|) (-|t₀|), neg_abs_le t],
     by dsimp [b]; linarith [le_max_left |t| |t₀|, le_abs_self t]⟩
  exact congrArg Prod.fst (hu ht_mem)

/-- Any flat `\widetilde{E}(2)` minimal curve whose signed curvature vanishes at some parameter
`t_0` is a Type I straight line through the origin. -/
theorem eq_line_of_curvature_eq_zero {γ : ℝ → E2} (hγ : IsFlatE2MinimalCurve γ) {t₀ : ℝ}
    (hκ : inner ℝ (EuclideanGeometry.rot90 (γ t₀)) (deriv γ t₀) / (1 + ‖γ t₀‖ ^ 2) = 0) :
    IsTypeIFlatE2Minimal γ := by
  have hden : (1 + ‖γ t₀‖ ^ 2) ≠ 0 := by positivity
  have hinner0 : inner ℝ (EuclideanGeometry.rot90 (γ t₀)) (deriv γ t₀) = 0 :=
    (div_eq_zero_iff.mp hκ).resolve_right hden
  let u : E2 := deriv γ t₀
  have hu : ‖u‖ = 1 := (hγ t₀).2.1
  have horth : inner ℝ (γ t₀) (EuclideanGeometry.rot90 u) = 0 := by
    rw [e2_inner_rot90_skew]; dsimp only [u]; rw [hinner0, neg_zero]
  let s₀ : ℝ := inner ℝ (γ t₀) u
  have hγt₀ : γ t₀ = s₀ • u := by
    have hdecomp := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one hu (γ t₀)
    rw [horth, zero_smul, add_zero] at hdecomp
    exact hdecomp
  let γ_line : ℝ → E2 := fun t ↦ (t - (t₀ - s₀)) • u
  have hline : IsFlatE2MinimalCurve γ_line := isFlatE2MinimalCurve_line (t₀ - s₀) hu
  have hderiv_line : deriv γ_line t₀ = u := by
    have hd : HasDerivAt γ_line u t₀ := by
      simpa [γ_line] using ((hasDerivAt_id t₀).sub_const (t₀ - s₀)).smul_const u
    exact hd.deriv
  have heq : γ = γ_line :=
    flatE2Curve_unique_of_initial hγ hline (by simp [γ_line, hγt₀]) hderiv_line.symm
  exact ⟨hγ, t₀ - s₀, u, hu, fun t ↦ congrFun heq t⟩

/-- Any flat `\widetilde{E}(2)` minimal curve passing through the origin (`\gamma(t_0) = 0`) is a
Type I straight line through the origin. -/
theorem eq_line_of_gamma_eq_zero {γ : ℝ → E2} (hγ : IsFlatE2MinimalCurve γ) {t₀ : ℝ}
    (h0 : γ t₀ = 0) :
    IsTypeIFlatE2Minimal γ := by
  apply eq_line_of_curvature_eq_zero hγ (t₀ := t₀); simp [h0]

end TypeISolutions

/-! ### Section 3: First Integral and Exact Quadratic Radial Law -/

section FirstIntegralAndRadialLaw

/-- Differential identity `(inyect)`:
`\kappa'(t) = -\frac{\langle \gamma(t), \gamma'(t)\rangle \kappa(t)}{1 + \|\gamma(t)\|^2}`. -/
theorem hasDerivAt_flatE2Curvature {γ : ℝ → E2} (hγ : IsFlatE2MinimalCurve γ) (t : ℝ) :
    HasDerivAt
      (fun s ↦ inner ℝ (EuclideanGeometry.rot90 (γ s)) (deriv γ s) / (1 + ‖γ s‖ ^ 2))
      (-(inner ℝ (γ t) (deriv γ t) *
          (inner ℝ (EuclideanGeometry.rot90 (γ t)) (deriv γ t) / (1 + ‖γ t‖ ^ 2)) /
        (1 + ‖γ t‖ ^ 2))) t := by
  let κ : ℝ → ℝ := fun s ↦ inner ℝ (EuclideanGeometry.rot90 (γ s)) (deriv γ s) / (1 + ‖γ s‖ ^ 2)
  have hrotγ : HasDerivAt (fun s ↦ EuclideanGeometry.rot90 (γ s))
      (EuclideanGeometry.rot90 (deriv γ t)) t := by
    simpa [Function.comp_def] using
      EuclideanGeometry.rot90CLM.hasFDerivAt.comp_hasDerivAt t (hγ t).1
  have hnum : HasDerivAt (fun s ↦ inner ℝ (EuclideanGeometry.rot90 (γ s)) (deriv γ s))
      (κ t * inner ℝ (γ t) (deriv γ t)) t := by
    have hi := HasDerivAt.inner (𝕜 := ℝ) hrotγ (hγ t).2.2
    convert hi using 1
    rw [EuclideanGeometry.inner_rot90_self, add_zero, inner_smul_right,
      e2_inner_rot90_skew (EuclideanGeometry.rot90 (γ t)) (deriv γ t),
      EuclideanGeometry.rot90_rot90, inner_neg_left, neg_neg]
  have hden : HasDerivAt (fun s ↦ 1 + ‖γ s‖ ^ 2) (2 * inner ℝ (γ t) (deriv γ t)) t := by
    have heq_norm : (fun s ↦ 1 + ‖γ s‖ ^ 2) = fun s ↦ 1 + inner ℝ (γ s) (γ s) :=
      funext fun s ↦ by rw [real_inner_self_eq_norm_sq]
    rw [heq_norm]
    convert (HasDerivAt.inner (𝕜 := ℝ) (hγ t).1 (hγ t).1).const_add (1 : ℝ) using 1
    rw [real_inner_comm (deriv γ t) (γ t)]; ring
  have hden_ne : 1 + ‖γ t‖ ^ 2 ≠ 0 := by positivity
  dsimp only [κ] at hnum
  convert hnum.div hden hden_ne using 1
  field_simp [hden_ne]; ring

/-- Conserved quantity along any flat `\widetilde{E}(2)` minimal curve:
`\kappa(t)\sqrt{1 + \|\gamma(t)\|^2} = \kappa(0)\sqrt{1 + \|\gamma(0)\|^2}` for all
`t \in \mathbb{R}`. -/
theorem flatE2Curvature_mul_sqrt_eq_const {γ : ℝ → E2} (hγ : IsFlatE2MinimalCurve γ) (t : ℝ) :
    (inner ℝ (EuclideanGeometry.rot90 (γ t)) (deriv γ t) / (1 + ‖γ t‖ ^ 2)) *
        Real.sqrt (1 + ‖γ t‖ ^ 2) =
      (inner ℝ (EuclideanGeometry.rot90 (γ 0)) (deriv γ 0) / (1 + ‖γ 0‖ ^ 2)) *
        Real.sqrt (1 + ‖γ 0‖ ^ 2) := by
  let Φ : ℝ → ℝ := fun s ↦
    (inner ℝ (EuclideanGeometry.rot90 (γ s)) (deriv γ s) / (1 + ‖γ s‖ ^ 2)) *
      Real.sqrt (1 + ‖γ s‖ ^ 2)
  have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ 0 s := fun s ↦ by
    have hnorm_sq : HasDerivAt (fun r ↦ 1 + ‖γ r‖ ^ 2) (2 * inner ℝ (γ s) (deriv γ s)) s := by
      have heq : (fun r ↦ 1 + ‖γ r‖ ^ 2) = fun r ↦ 1 + inner ℝ (γ r) (γ r) :=
        funext fun r ↦ by rw [real_inner_self_eq_norm_sq]
      rw [heq]
      convert (HasDerivAt.inner (𝕜 := ℝ) (hγ s).1 (hγ s).1).const_add (1 : ℝ) using 1
      rw [real_inner_comm (deriv γ s) (γ s)]; ring
    have hpos : 0 < 1 + ‖γ s‖ ^ 2 := by positivity
    have hsqrt : HasDerivAt (fun r ↦ Real.sqrt (1 + ‖γ r‖ ^ 2))
        ((2 * inner ℝ (γ s) (deriv γ s)) / (2 * Real.sqrt (1 + ‖γ s‖ ^ 2))) s :=
      hnorm_sq.sqrt hpos.ne'
    have hprod := (hasDerivAt_flatE2Curvature hγ s).mul hsqrt
    have hsq : Real.sqrt (1 + ‖γ s‖ ^ 2) ^ 2 = 1 + ‖γ s‖ ^ 2 := Real.sq_sqrt hpos.le
    have hsqrt_ne : Real.sqrt (1 + ‖γ s‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    convert hprod using 1
    field_simp [hpos.ne', hsqrt_ne]; rw [hsq]; ring
  exact is_const_of_deriv_eq_zero (fun s ↦ (hΦ_deriv s).differentiableAt)
    (fun s ↦ (hΦ_deriv s).deriv) t 0

/-- Sharp bound `C_0^2 < 1` on the first integral of any flat `\widetilde{E}(2)` minimal curve. -/
theorem flatE2Curvature_const_sq_lt_one {γ : ℝ → E2} (hγ : IsFlatE2MinimalCurve γ) :
    ((inner ℝ (EuclideanGeometry.rot90 (γ 0)) (deriv γ 0) / (1 + ‖γ 0‖ ^ 2)) *
      Real.sqrt (1 + ‖γ 0‖ ^ 2)) ^ 2 < 1 := by
  have hpos : 0 < 1 + ‖γ 0‖ ^ 2 := by positivity
  have hcs : inner ℝ (EuclideanGeometry.rot90 (γ 0)) (deriv γ 0) ^ 2 ≤ ‖γ 0‖ ^ 2 := by
    have habs : |inner ℝ (EuclideanGeometry.rot90 (γ 0)) (deriv γ 0)| ≤ ‖γ 0‖ := by
      simpa [EuclideanGeometry.norm_rot90, (hγ 0).2.1] using
        abs_real_inner_le_norm (EuclideanGeometry.rot90 (γ 0)) (deriv γ 0)
    nlinarith [sq_abs (inner ℝ (EuclideanGeometry.rot90 (γ 0)) (deriv γ 0)),
      mul_self_le_mul_self (abs_nonneg (inner ℝ (EuclideanGeometry.rot90 (γ 0)) (deriv γ 0))) habs]
  have hsq : ((inner ℝ (EuclideanGeometry.rot90 (γ 0)) (deriv γ 0) / (1 + ‖γ 0‖ ^ 2)) *
      Real.sqrt (1 + ‖γ 0‖ ^ 2)) ^ 2 =
      inner ℝ (EuclideanGeometry.rot90 (γ 0)) (deriv γ 0) ^ 2 / (1 + ‖γ 0‖ ^ 2) := by
    rw [mul_pow, div_pow, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']
  rw [hsq, div_lt_one hpos]; linarith

/-- Exact closed-form quadratic radial law along any flat `\widetilde{E}(2)` minimal curve. -/
theorem norm_sq_of_isFlatE2MinimalCurve {γ : ℝ → E2} (hγ : IsFlatE2MinimalCurve γ) (t : ℝ) :
    ‖γ t‖ ^ 2 =
      ‖γ 0‖ ^ 2 + 2 * inner ℝ (γ 0) (deriv γ 0) * t +
        (1 - ((inner ℝ (EuclideanGeometry.rot90 (γ 0)) (deriv γ 0) / (1 + ‖γ 0‖ ^ 2)) *
          Real.sqrt (1 + ‖γ 0‖ ^ 2)) ^ 2) * t ^ 2 := by
  let C₀ : ℝ := (inner ℝ (EuclideanGeometry.rot90 (γ 0)) (deriv γ 0) / (1 + ‖γ 0‖ ^ 2)) *
    Real.sqrt (1 + ‖γ 0‖ ^ 2)
  let w : ℝ → ℝ := fun s ↦ inner ℝ (γ s) (deriv γ s)
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (1 - C₀ ^ 2) s := fun s ↦ by
    have hi := HasDerivAt.inner (𝕜 := ℝ) (hγ s).1 (hγ s).2.2
    have hunit_sq : inner ℝ (deriv γ s) (deriv γ s) = 1 := by
      rw [real_inner_self_eq_norm_sq, (hγ s).2.1, one_pow]
    have hκ_sq :
        (inner ℝ (EuclideanGeometry.rot90 (γ s)) (deriv γ s) / (1 + ‖γ s‖ ^ 2)) *
          inner ℝ (γ s) (EuclideanGeometry.rot90 (deriv γ s)) = -(C₀ ^ 2) := by
      have hpos : 0 < 1 + ‖γ s‖ ^ 2 := by positivity
      have hc := congrArg (fun x ↦ x ^ 2) (flatE2Curvature_mul_sqrt_eq_const hγ s)
      rw [mul_pow, div_pow, Real.sq_sqrt hpos.le] at hc
      have hsimp : inner ℝ (EuclideanGeometry.rot90 (γ s)) (deriv γ s) ^ 2 /
          (1 + ‖γ s‖ ^ 2) = C₀ ^ 2 := by
        dsimp only [C₀]; convert hc using 1; field_simp [hpos.ne']
      rw [e2_inner_rot90_skew (γ s) (deriv γ s)]
      calc (inner ℝ (EuclideanGeometry.rot90 (γ s)) (deriv γ s) / (1 + ‖γ s‖ ^ 2)) *
            (-inner ℝ (EuclideanGeometry.rot90 (γ s)) (deriv γ s))
          = -(inner ℝ (EuclideanGeometry.rot90 (γ s)) (deriv γ s) ^ 2 / (1 + ‖γ s‖ ^ 2)) := by
            ring
        _ = -(C₀ ^ 2) := by rw [hsimp]
    convert hi using 1; rw [hunit_sq, inner_smul_right, hκ_sq]; ring
  have hw_eq : ∀ s : ℝ, w s = w 0 + (1 - C₀ ^ 2) * s := fun s ↦ by
    let g : ℝ → ℝ := fun r ↦ w r - (1 - C₀ ^ 2) * r
    have hg : ∀ r : ℝ, HasDerivAt g 0 r := fun r ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ (1 - C₀ ^ 2) * x) (1 - C₀ ^ 2) r := by
        simpa using (hasDerivAt_id r).const_mul (1 - C₀ ^ 2)
      convert (hw_deriv r).sub hlin using 1; ring
    have h0 := is_const_of_deriv_eq_zero (fun r ↦ (hg r).differentiableAt)
      (fun r ↦ (hg r).deriv) s 0
    dsimp only [g] at h0; linarith
  let u : ℝ → ℝ := fun s ↦ ‖γ s‖ ^ 2
  have hu_deriv : ∀ s : ℝ, HasDerivAt u (2 * w s) s := fun s ↦ by
    have heq : u = fun r ↦ inner ℝ (γ r) (γ r) :=
      funext fun r ↦ (real_inner_self_eq_norm_sq (γ r)).symm
    rw [heq]; convert HasDerivAt.inner (𝕜 := ℝ) (hγ s).1 (hγ s).1 using 1
    dsimp only [w]; rw [real_inner_comm (deriv γ s) (γ s)]; ring
  let q : ℝ → ℝ := fun s ↦ u s - (u 0 + 2 * w 0 * s + (1 - C₀ ^ 2) * s ^ 2)
  have hq_deriv : ∀ s : ℝ, HasDerivAt q 0 s := fun s ↦ by
    have hpoly : HasDerivAt (fun r ↦ u 0 + 2 * w 0 * r + (1 - C₀ ^ 2) * r ^ 2)
        (2 * w s) s := by
      have h1 : HasDerivAt (fun r ↦ u 0 + 2 * w 0 * r) (2 * w 0) s := by
        simpa using ((hasDerivAt_id s).const_mul (2 * w 0)).const_add (u 0)
      have h2 : HasDerivAt (fun r ↦ (1 - C₀ ^ 2) * r ^ 2) ((1 - C₀ ^ 2) * (2 * s)) s := by
        simpa using ((hasDerivAt_pow 2 s).const_mul (1 - C₀ ^ 2))
      convert h1.add h2 using 1; rw [hw_eq s]; ring
    convert (hu_deriv s).sub hpoly using 1; ring
  have hq0 := is_const_of_deriv_eq_zero (fun s ↦ (hq_deriv s).differentiableAt)
    (fun s ↦ (hq_deriv s).deriv) t 0
  dsimp only [q, u, w, C₀] at hq0; linarith

/-- Linear evolution of the radial inner product `\langle \gamma(t), \gamma'(t)\rangle`. -/
theorem flatE2_inner_deriv_eq {γ : ℝ → E2} (hγ : IsFlatE2MinimalCurve γ) (t : ℝ) :
    inner ℝ (γ t) (deriv γ t) =
      inner ℝ (γ 0) (deriv γ 0) +
        (1 - ((inner ℝ (EuclideanGeometry.rot90 (γ 0)) (deriv γ 0) / (1 + ‖γ 0‖ ^ 2)) *
          Real.sqrt (1 + ‖γ 0‖ ^ 2)) ^ 2) * t := by
  let C₀ : ℝ := (inner ℝ (EuclideanGeometry.rot90 (γ 0)) (deriv γ 0) / (1 + ‖γ 0‖ ^ 2)) *
    Real.sqrt (1 + ‖γ 0‖ ^ 2)
  have hu1 : HasDerivAt (fun s ↦ ‖γ s‖ ^ 2) (2 * inner ℝ (γ t) (deriv γ t)) t := by
    have heq : (fun s ↦ ‖γ s‖ ^ 2) = fun s ↦ inner ℝ (γ s) (γ s) :=
      funext fun s ↦ (real_inner_self_eq_norm_sq (γ s)).symm
    rw [heq]; convert HasDerivAt.inner (𝕜 := ℝ) (hγ t).1 (hγ t).1 using 1
    rw [real_inner_comm (deriv γ t) (γ t)]; ring
  have hu2 : HasDerivAt (fun s ↦ ‖γ 0‖ ^ 2 + 2 * inner ℝ (γ 0) (deriv γ 0) * s +
      (1 - C₀ ^ 2) * s ^ 2) (2 * (inner ℝ (γ 0) (deriv γ 0) + (1 - C₀ ^ 2) * t)) t := by
    have ha : HasDerivAt (fun s ↦ ‖γ 0‖ ^ 2 + 2 * inner ℝ (γ 0) (deriv γ 0) * s)
        (2 * inner ℝ (γ 0) (deriv γ 0)) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * inner ℝ (γ 0) (deriv γ 0))).const_add
        (‖γ 0‖ ^ 2)
    have hb : HasDerivAt (fun s ↦ (1 - C₀ ^ 2) * s ^ 2) ((1 - C₀ ^ 2) * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (1 - C₀ ^ 2)
    convert ha.add hb using 1; ring
  rw [show (fun s ↦ ‖γ s‖ ^ 2) = fun s ↦ ‖γ 0‖ ^ 2 + 2 * inner ℝ (γ 0) (deriv γ 0) * s +
    (1 - C₀ ^ 2) * s ^ 2 from funext fun s ↦ norm_sq_of_isFlatE2MinimalCurve hγ s] at hu1
  linarith [hu1.unique hu2]

/-- Exact Taylor expansion of `\|\gamma(t)\|^2 - \|\gamma(t_0)\|^2` centered at any `t_0`. -/
theorem flatE2_rad_sq_expanded {γ : ℝ → E2} (hγ : IsFlatE2MinimalCurve γ) (t t₀ : ℝ) :
    ‖γ t‖ ^ 2 - ‖γ t₀‖ ^ 2 =
      2 * inner ℝ (γ t₀) (deriv γ t₀) * (t - t₀) +
        (1 - ((inner ℝ (EuclideanGeometry.rot90 (γ 0)) (deriv γ 0) / (1 + ‖γ 0‖ ^ 2)) *
          Real.sqrt (1 + ‖γ 0‖ ^ 2)) ^ 2) * (t - t₀) ^ 2 := by
  have ht := norm_sq_of_isFlatE2MinimalCurve hγ t
  have ht₀ := norm_sq_of_isFlatE2MinimalCurve hγ t₀
  have h1 := flatE2_inner_deriv_eq hγ t₀
  linear_combination ht - ht₀ - 2 * (t - t₀) * h1

end FirstIntegralAndRadialLaw

/-! ### Section 4: Theorem 6, Parts (1)–(5) -/

section Theorem6Parts1To5

/-- Theorem 6, Part (1): `|\kappa(t)| \le 1/2` for all `t \in \mathbb{R}`. -/
theorem flatE2MinimalCurve_abs_curvature_le_half {γ : ℝ → E2}
    (hγ : IsFlatE2MinimalCurve γ) (t : ℝ) :
    |EuclideanGeometry.planarSignedCurvature γ t| ≤ 1 / 2 := by
  rw [planarSignedCurvature_of_isFlatE2MinimalCurve hγ t]
  have hden : (0 : ℝ) < 1 + ‖γ t‖ ^ 2 := by positivity
  have hcs : |inner ℝ (EuclideanGeometry.rot90 (γ t)) (deriv γ t)| ≤ ‖γ t‖ := by
    simpa [EuclideanGeometry.norm_rot90, (hγ t).2.1] using
      abs_real_inner_le_norm (EuclideanGeometry.rot90 (γ t)) (deriv γ t)
  have hsq : 2 * ‖γ t‖ ≤ 1 + ‖γ t‖ ^ 2 := by nlinarith [sq_nonneg (‖γ t‖ - 1)]
  calc |inner ℝ (EuclideanGeometry.rot90 (γ t)) (deriv γ t) / (1 + ‖γ t‖ ^ 2)|
      = |inner ℝ (EuclideanGeometry.rot90 (γ t)) (deriv γ t)| / (1 + ‖γ t‖ ^ 2) := by
        rw [abs_div, abs_of_pos hden]
    _ ≤ ‖γ t‖ / (1 + ‖γ t‖ ^ 2) := div_le_div_of_nonneg_right hcs hden.le
    _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hden two_pos]; linarith

/-- Theorem 6, Part (2): `\gamma` intersects `(0, 0)` iff `\gamma` is Type I; otherwise
`\kappa(t) \ne 0` for all `t \in \mathbb{R}` and `\kappa` has constant sign. -/
theorem flatE2MinimalCurve_dichotomy {γ : ℝ → E2} (hγ : IsFlatE2MinimalCurve γ) :
    ((∃ t₀ : ℝ, γ t₀ = 0) ↔ IsTypeIFlatE2Minimal γ) ∧
      ((∀ t : ℝ, γ t ≠ 0) →
        (∀ t : ℝ, EuclideanGeometry.planarSignedCurvature γ t ≠ 0) ∧
          ((∀ t : ℝ, 0 < EuclideanGeometry.planarSignedCurvature γ t) ∨
            (∀ t : ℝ, EuclideanGeometry.planarSignedCurvature γ t < 0))) := by
  refine ⟨⟨fun ⟨t₀, ht₀⟩ ↦ eq_line_of_gamma_eq_zero hγ ht₀, ?_⟩, ?_⟩
  · rintro ⟨_, t₀, v, _, hline⟩; exact ⟨t₀, by simp [hline t₀]⟩
  · intro hne
    have hκ_ne : ∀ t : ℝ, EuclideanGeometry.planarSignedCurvature γ t ≠ 0 := by
      intro t hκ0
      rw [planarSignedCurvature_of_isFlatE2MinimalCurve hγ t] at hκ0
      obtain ⟨_, t₀, _, _, hline⟩ := eq_line_of_curvature_eq_zero hγ hκ0
      exact hne t₀ (by simp [hline t₀])
    refine ⟨hκ_ne, ?_⟩
    rcases lt_or_gt_of_ne (hκ_ne 0) with hneg | hpos
    · right; intro t
      have hc := flatE2Curvature_mul_sqrt_eq_const hγ t
      rw [← planarSignedCurvature_of_isFlatE2MinimalCurve hγ t,
        ← planarSignedCurvature_of_isFlatE2MinimalCurve hγ 0] at hc
      have hs_0 : 0 < Real.sqrt (1 + ‖γ 0‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hmul_neg : EuclideanGeometry.planarSignedCurvature γ 0 *
          Real.sqrt (1 + ‖γ 0‖ ^ 2) < 0 := mul_neg_of_neg_of_pos hneg hs_0
      rw [← hc] at hmul_neg
      exact (mul_neg_iff.mp hmul_neg).resolve_left
        (fun h ↦ by linarith [Real.sqrt_nonneg (1 + ‖γ t‖ ^ 2)]) |>.1
    · left; intro t
      have hc := flatE2Curvature_mul_sqrt_eq_const hγ t
      rw [← planarSignedCurvature_of_isFlatE2MinimalCurve hγ t,
        ← planarSignedCurvature_of_isFlatE2MinimalCurve hγ 0] at hc
      have hs_0 : 0 < Real.sqrt (1 + ‖γ 0‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hmul_pos : 0 < EuclideanGeometry.planarSignedCurvature γ 0 *
          Real.sqrt (1 + ‖γ 0‖ ^ 2) := mul_pos hpos hs_0
      rw [← hc] at hmul_pos
      exact (mul_pos_iff.mp hmul_pos).resolve_right
        (fun h ↦ by linarith [Real.sqrt_nonneg (1 + ‖γ t‖ ^ 2)]) |>.1

/-- Theorem 6, Part (3a): global existence on `\mathbb{R}` for the flat `\widetilde{E}(2)`
minimal ODE `(se3)`. -/
theorem exists_global_flatE2MinimalCurve (t₀ : ℝ) (p₀ v₀ : E2) (hv₀ : ‖v₀‖ = 1) :
    ∃ γ : ℝ → E2, γ t₀ = p₀ ∧ deriv γ t₀ = v₀ ∧ IsFlatE2MinimalCurve γ := by
  let ψ : E2 → E2 := fun v ↦ (2 / (1 + ‖v‖ ^ 2)) • v
  let F_reg : E2 × E2 → E2 × E2 := fun X ↦
    (ψ X.2, (inner ℝ (EuclideanGeometry.rot90 X.1) (ψ X.2) / (1 + ‖X.1‖ ^ 2)) •
      EuclideanGeometry.rot90 (ψ X.2))
  have hψ_smooth : ContDiff ℝ 1 ψ := by
    have hsq_smooth : ContDiff ℝ 1 (fun v : E2 ↦ 1 + ‖v‖ ^ 2) := by
      have heq : (fun v : E2 ↦ 1 + ‖v‖ ^ 2) = fun v ↦ 1 + inner ℝ v v :=
        funext fun v ↦ by rw [real_inner_self_eq_norm_sq]
      rw [heq]; exact contDiff_const.add (ContDiff.inner (𝕜 := ℝ) contDiff_id contDiff_id)
    have hcoeff : ContDiff ℝ 1 (fun v : E2 ↦ 2 / (1 + ‖v‖ ^ 2)) :=
      contDiff_const.div hsq_smooth (fun v ↦ by positivity)
    exact hcoeff.smul contDiff_id
  have hFreg_smooth : ContDiff ℝ 1 F_reg := by
    have hfst : ContDiff ℝ 1 (fun X : E2 × E2 ↦ X.1) := contDiff_fst
    have hsnd : ContDiff ℝ 1 (fun X : E2 × E2 ↦ X.2) := contDiff_snd
    have hJ : ContDiff ℝ 1 EuclideanGeometry.rot90 := by
      rw [show EuclideanGeometry.rot90 = ⇑EuclideanGeometry.rot90CLM from
        funext fun v ↦ (EuclideanGeometry.rot90CLM_apply v).symm]
      exact EuclideanGeometry.rot90CLM.contDiff
    refine (hψ_smooth.comp hsnd).prodMk ?_
    have hcoeff : ContDiff ℝ 1 (fun X : E2 × E2 ↦
        inner ℝ (EuclideanGeometry.rot90 X.1) (ψ X.2) / (1 + ‖X.1‖ ^ 2)) := by
      refine ContDiff.div ?_ ?_ (fun X ↦ by positivity)
      · exact ((hJ.comp hfst).inner (𝕜 := ℝ) (hψ_smooth.comp hsnd))
      · have heq : (fun X : E2 × E2 ↦ 1 + ‖X.1‖ ^ 2) = fun X ↦ 1 + inner ℝ X.1 X.1 :=
          funext fun X ↦ by rw [real_inner_self_eq_norm_sq]
        rw [heq]; exact contDiff_const.add (ContDiff.inner (𝕜 := ℝ) hfst hfst)
    exact hcoeff.smul (hJ.comp (hψ_smooth.comp hsnd))
  have hψ_le : ∀ v : E2, ‖ψ v‖ ≤ 1 := fun v ↦ by
    have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
    have hsq : 2 * ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - 1)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 / (1 + ‖v‖ ^ 2)),
      div_mul_eq_mul_div, div_le_one hpos]
    exact hsq
  have hFreg_bound : ∀ X : E2 × E2, ‖F_reg X‖ ≤ (1 : ℝ≥0) := fun X ↦ by
    rw [Prod.norm_def]
    refine max_le (hψ_le X.2) ?_
    dsimp only [F_reg]; rw [norm_smul, Real.norm_eq_abs, EuclideanGeometry.norm_rot90]
    have hden : (0 : ℝ) < 1 + ‖X.1‖ ^ 2 := by positivity
    have hcs : |inner ℝ (EuclideanGeometry.rot90 X.1) (ψ X.2)| ≤ ‖X.1‖ := by
      calc |inner ℝ (EuclideanGeometry.rot90 X.1) (ψ X.2)|
          ≤ ‖EuclideanGeometry.rot90 X.1‖ * ‖ψ X.2‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖X.1‖ * 1 := mul_le_mul (by rw [EuclideanGeometry.norm_rot90]) (hψ_le X.2)
            (norm_nonneg _) (norm_nonneg _)
        _ = ‖X.1‖ := mul_one _
    calc |inner ℝ (EuclideanGeometry.rot90 X.1) (ψ X.2) / (1 + ‖X.1‖ ^ 2)| * ‖ψ X.2‖
        ≤ (‖X.1‖ / (1 + ‖X.1‖ ^ 2)) * 1 := by
          rw [abs_div, abs_of_pos hden]
          exact mul_le_mul (div_le_div_of_nonneg_right hcs hden.le) (hψ_le X.2)
            (norm_nonneg _) (by positivity)
      _ ≤ 1 := by rw [mul_one, div_le_one hden]; nlinarith [sq_nonneg (‖X.1‖ - 1)]
  obtain ⟨α, hα0, hα⟩ := exists_global_of_bounded_contDiff hFreg_smooth hFreg_bound t₀ (p₀, v₀)
  have hnorm2 : ∀ t : ℝ, ‖(α t).2‖ = 1 := by
    have hderiv_sq : ∀ t : ℝ, HasDerivAt (fun s ↦ ‖(α s).2‖ ^ 2) 0 t := fun t ↦ by
      have heq : (fun s ↦ ‖(α s).2‖ ^ 2) = fun s ↦ inner ℝ (α s).2 (α s).2 :=
        funext fun s ↦ (real_inner_self_eq_norm_sq _).symm
      rw [heq]
      have hd2 : HasDerivAt (fun s ↦ (α s).2) (F_reg (α t)).2 t := (hα t).snd
      convert HasDerivAt.inner (𝕜 := ℝ) hd2 hd2 using 1
      dsimp only [F_reg, ψ]
      simp [EuclideanGeometry.rot90_smul, inner_smul_left, inner_smul_right,
        EuclideanGeometry.inner_rot90_self, EuclideanGeometry.inner_self_rot90]
    intro t
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (hderiv_sq s).differentiableAt)
      (fun s ↦ (hderiv_sq s).deriv) t t₀
    rw [hα0, hv₀, one_pow] at hc; nlinarith [norm_nonneg (α t).2]
  have hψ_unit : ∀ t : ℝ, ψ (α t).2 = (α t).2 := fun t ↦ by
    dsimp only [ψ]; rw [hnorm2 t]; norm_num
  let γ : ℝ → E2 := fun t ↦ (α t).1
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (α t).2 t := fun t ↦ by
    have h1 : HasDerivAt (fun r ↦ (α r).1) (F_reg (α t)).1 t :=
      (ContinuousLinearMap.fst ℝ E2 E2).hasFDerivAt.comp_hasDerivAt t (hα t)
    dsimp only [F_reg] at h1
    rwa [hψ_unit t] at h1
  refine ⟨γ, by simp [γ, hα0], ?_, fun t ↦ ?_⟩
  · simp [(hγ_deriv t₀).deriv, hα0]
  · have hd : deriv γ t = (α t).2 := (hγ_deriv t).deriv
    refine ⟨hd ▸ hγ_deriv t, hd ▸ hnorm2 t, ?_⟩
    have heq_d : deriv γ = fun r ↦ (α r).2 := funext fun r ↦ (hγ_deriv r).deriv
    rw [hd, heq_d]
    have hα2 : HasDerivAt (fun r ↦ (α r).2) (F_reg (α t)).2 t :=
      (ContinuousLinearMap.snd ℝ E2 E2).hasFDerivAt.comp_hasDerivAt t (hα t)
    dsimp only [F_reg] at hα2
    rwa [hψ_unit t] at hα2

/-- Theorem 6, Part (3b): `\kappa(t) \to 0` as `t \to +\infty` and as `t \to -\infty`. -/
theorem flatE2MinimalCurve_tendsto_curvature_zero {γ : ℝ → E2} (hγ : IsFlatE2MinimalCurve γ) :
    Tendsto (EuclideanGeometry.planarSignedCurvature γ) atTop (𝓝 0) ∧
      Tendsto (EuclideanGeometry.planarSignedCurvature γ) atBot (𝓝 0) := by
  let C₀ : ℝ := (inner ℝ (EuclideanGeometry.rot90 (γ 0)) (deriv γ 0) / (1 + ‖γ 0‖ ^ 2)) *
    Real.sqrt (1 + ‖γ 0‖ ^ 2)
  have hlead_pos : 0 < 1 - C₀ ^ 2 := sub_pos.mpr (flatE2Curvature_const_sq_lt_one hγ)
  have hnorm_top : Tendsto (fun t ↦ ‖γ t‖ ^ 2) atTop atTop := by
    rw [show (fun t ↦ ‖γ t‖ ^ 2) =
      fun t ↦ ‖γ 0‖ ^ 2 + 2 * inner ℝ (γ 0) (deriv γ 0) * t + (1 - C₀ ^ 2) * t ^ 2 from
      funext fun t ↦ norm_sq_of_isFlatE2MinimalCurve hγ t]
    exact tendsto_quadratic_atTop hlead_pos
  have hnorm_bot : Tendsto (fun t ↦ ‖γ t‖ ^ 2) atBot atTop := by
    rw [show (fun t ↦ ‖γ t‖ ^ 2) =
      fun t ↦ ‖γ 0‖ ^ 2 + 2 * inner ℝ (γ 0) (deriv γ 0) * t + (1 - C₀ ^ 2) * t ^ 2 from
      funext fun t ↦ norm_sq_of_isFlatE2MinimalCurve hγ t]
    exact tendsto_quadratic_atBot hlead_pos
  have hsq_bound : ∀ t : ℝ, |EuclideanGeometry.planarSignedCurvature γ t| ^ 2 ≤
      1 / (1 + ‖γ t‖ ^ 2) := fun t ↦ by
    rw [sq_abs, planarSignedCurvature_of_isFlatE2MinimalCurve hγ t]
    have hpos : 0 < 1 + ‖γ t‖ ^ 2 := by positivity
    have hcs : inner ℝ (EuclideanGeometry.rot90 (γ t)) (deriv γ t) ^ 2 ≤ ‖γ t‖ ^ 2 := by
      have habs : |inner ℝ (EuclideanGeometry.rot90 (γ t)) (deriv γ t)| ≤ ‖γ t‖ := by
        simpa [EuclideanGeometry.norm_rot90, (hγ t).2.1] using
          abs_real_inner_le_norm (EuclideanGeometry.rot90 (γ t)) (deriv γ t)
      nlinarith [sq_abs (inner ℝ (EuclideanGeometry.rot90 (γ t)) (deriv γ t)),
        mul_self_le_mul_self (abs_nonneg _) habs]
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hpos) hpos]
    nlinarith [sq_nonneg (‖γ t‖ ^ 2)]
  have hconv (l : Filter ℝ) (hl : Tendsto (fun t ↦ ‖γ t‖ ^ 2) l atTop) :
      Tendsto (EuclideanGeometry.planarSignedCurvature γ) l (𝓝 0) := by
    have hinv : Tendsto (fun t ↦ 1 / (1 + ‖γ t‖ ^ 2)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left l 1 hl)
    have hsq_zero : Tendsto (fun t ↦ |EuclideanGeometry.planarSignedCurvature γ t| ^ 2) l (𝓝 0) :=
      squeeze_zero (fun t ↦ sq_nonneg _) hsq_bound hinv
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    have habs_lim : Tendsto (fun t ↦ Real.sqrt (|EuclideanGeometry.planarSignedCurvature γ t| ^ 2))
        l (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_zero
    rw [Real.sqrt_zero] at habs_lim
    convert habs_lim using 1
    ext t; exact (Real.sqrt_sq (abs_nonneg _)).symm
  exact ⟨hconv atTop hnorm_top, hconv atBot hnorm_bot⟩

/-- Theorem 6, Part (4): the curvature satisfies
`\langle \gamma(t), \gamma'(t)\rangle \kappa(t) + (1 + \|\gamma(t)\|^2) \kappa'(t) = 0`. -/
theorem flatE2MinimalCurve_curvature_ode {γ : ℝ → E2}
    (hγ : IsFlatE2MinimalCurve γ) (t : ℝ) :
    inner ℝ (γ t) (deriv γ t) * EuclideanGeometry.planarSignedCurvature γ t +
        (1 + ‖γ t‖ ^ 2) * deriv (EuclideanGeometry.planarSignedCurvature γ) t = 0 := by
  have hκ_eq : EuclideanGeometry.planarSignedCurvature γ =
      fun s ↦ inner ℝ (EuclideanGeometry.rot90 (γ s)) (deriv γ s) / (1 + ‖γ s‖ ^ 2) :=
    funext fun s ↦ planarSignedCurvature_of_isFlatE2MinimalCurve hγ s
  have hden : 1 + ‖γ t‖ ^ 2 ≠ 0 := by positivity
  rw [hκ_eq, (hasDerivAt_flatE2Curvature hγ t).deriv]
  field_simp [hden]
  ring

/-- Theorem 6, Part (5): for any rotation angle `\varphi \in \mathbb{R}`,
`t \mapsto R_\varphi \gamma(t)` is also a solution of `IsFlatE2MinimalCurve`. -/
theorem flatE2MinimalCurve_planarRot {γ : ℝ → E2} (hγ : IsFlatE2MinimalCurve γ) (φ : ℝ) :
    IsFlatE2MinimalCurve (fun t ↦ EuclideanGeometry.planarRot φ (γ t)) := by
  let R : E2 →L[ℝ] E2 := (EuclideanGeometry.planarRot φ).toContinuousLinearMap
  have hderiv1 : ∀ t : ℝ,
      HasDerivAt (fun s ↦ EuclideanGeometry.planarRot φ (γ s))
        (EuclideanGeometry.planarRot φ (deriv γ t)) t := fun t ↦
    R.hasFDerivAt.comp_hasDerivAt t (hγ t).1
  intro t
  have hd : deriv (fun s ↦ EuclideanGeometry.planarRot φ (γ s)) t =
      EuclideanGeometry.planarRot φ (deriv γ t) := (hderiv1 t).deriv
  have hunit : ‖deriv (fun s ↦ EuclideanGeometry.planarRot φ (γ s)) t‖ = 1 := by
    rw [hd, LinearIsometryEquiv.norm_map, (hγ t).2.1]
  have hκ : inner ℝ (EuclideanGeometry.rot90 (EuclideanGeometry.planarRot φ (γ t)))
      (deriv (fun s ↦ EuclideanGeometry.planarRot φ (γ s)) t) /
        (1 + ‖EuclideanGeometry.planarRot φ (γ t)‖ ^ 2) =
      inner ℝ (EuclideanGeometry.rot90 (γ t)) (deriv γ t) / (1 + ‖γ t‖ ^ 2) := by
    rw [hd, ← EuclideanGeometry.planarRot_rot90, LinearIsometryEquiv.inner_map_map,
      LinearIsometryEquiv.norm_map]
  refine ⟨hd ▸ hderiv1 t, hunit, ?_⟩
  have hgoal_eq :
      (inner ℝ (EuclideanGeometry.rot90 (EuclideanGeometry.planarRot φ (γ t)))
          (deriv (fun s ↦ EuclideanGeometry.planarRot φ (γ s)) t) /
        (1 + ‖EuclideanGeometry.planarRot φ (γ t)‖ ^ 2)) •
        EuclideanGeometry.rot90 (deriv (fun s ↦ EuclideanGeometry.planarRot φ (γ s)) t) =
      (inner ℝ (EuclideanGeometry.rot90 (γ t)) (deriv γ t) / (1 + ‖γ t‖ ^ 2)) •
        R (EuclideanGeometry.rot90 (deriv γ t)) := by
    rw [hκ, hd, ← EuclideanGeometry.planarRot_rot90]; rfl
  have heq_d : deriv (fun s ↦ EuclideanGeometry.planarRot φ (γ s)) =
      fun s ↦ R (deriv γ s) := funext fun s ↦ (hderiv1 s).deriv
  rw [hgoal_eq, heq_d]
  have hderiv2 := R.hasFDerivAt.comp_hasDerivAt t (hγ t).2.2
  change HasDerivAt (fun s ↦ R (deriv γ s)) _ t at hderiv2
  rwa [map_smul] at hderiv2

/-- Theorem 6, Part (5): for any `A \in SO(2)`, `t \mapsto A\gamma(t)` is also a solution of
`IsFlatE2MinimalCurve`. -/
theorem flatE2MinimalCurve_of_mem_specialOrthogonalGroup {γ : ℝ → E2}
    (hγ : IsFlatE2MinimalCurve γ) {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    IsFlatE2MinimalCurve (fun t ↦ A.toEuclideanLin (γ t)) := by
  obtain ⟨hdiag, hskew, hdet⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hA
  let z : ℂ := ⟨A 0 0, A 1 0⟩
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h10 : A 1 0 ^ 2 = A 0 1 ^ 2 := by rw [hskew, neg_sq]
      nlinarith
    nlinarith [norm_nonneg z]
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_norm
  let φ : ℝ := Complex.arg z
  have hcos : Real.cos φ = A 0 0 := by
    have hc := Complex.cos_arg hz_ne
    rw [hz_norm, div_one] at hc; exact hc
  have hsin : Real.sin φ = A 1 0 := by
    have hs := Complex.sin_arg z
    rw [hz_norm, div_one] at hs; exact hs
  have hfun : (fun t ↦ A.toEuclideanLin (γ t)) = fun t ↦ EuclideanGeometry.planarRot φ (γ t) := by
    ext t i
    fin_cases i <;> dsimp
    · rw [EuclideanGeometry.planarRot_apply_zero, hcos, hsin]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hskew]; ring
    · rw [EuclideanGeometry.planarRot_apply_one, hcos, hsin]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hdiag]
  rw [hfun]
  exact flatE2MinimalCurve_planarRot hγ φ

end Theorem6Parts1To5

end

end Papers.arxiv_2307_14716
