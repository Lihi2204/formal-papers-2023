module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanyu Bian, "Optimization-Based Deep
   learning methods for Magnetic Resonance Imaging Reconstruction and Synthesis",
   arXiv:2303.01515 (v1), https://arxiv.org/abs/2303.01515v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.ClarkeRegularity
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2303_01515.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smooth ReLU Regularity, Clarke Subdifferential, and Gradient Lipschitz Bounds

Regularity of the smoothed ReLU activation and vanilla bias-free CNNs, the exact Clarke
generalized gradient of the group `ℓ_{2,1}` regularizer and LOA objective (Chapter 4, Lemma 1),
Lipschitz continuity of the smoothed regularizer gradient (Chapter 4, Lemma 2), and the
smoothing-to-Clarke subdifferential convergence bridge shared by Chapters 4 and 5 of Wanyu Bian's
dissertation *Optimization-Based Deep learning methods for Magnetic Resonance Imaging
Reconstruction and Synthesis* (`arXiv:2303.01515v1`).

## Main declarations

- Smooth ReLU and vanilla CNN regularity: `hasDerivAt_smoothRelu`, `smoothReluDeriv_nonneg`,
  `smoothReluDeriv_le_one`, `abs_smoothReluDeriv_sub_le`, `abs_smoothRelu_sub_le`,
  `smoothReluVecDeriv`, `hasFDerivAt_smoothReluVec`, `norm_fderiv_smoothReluVec_le`,
  `norm_fderiv_smoothReluVec_sub_le`, `vanillaCnn_regularity`.
- Clarke calculus for norm compositions and Chapter 4 Lemma 1 (`lem:r_subdiff`):
  `isLocallyLipschitzAt_norm_comp`, `clarkeDirDeriv_norm_comp_zero`,
  `isClarkeRegularAt_norm_comp_zero`, `clarkeGradSubdiff_norm_comp_zero`,
  `starProjection_adjoint_eq`, `image_adjoint_closedBall_eq_starProjection`,
  `hasStrictFDerivAt_norm_comp_ne_zero`, `isClarkeRegularAt_norm_comp_ne_zero`,
  `clarkeGradSubdiff_norm_comp_ne_zero`, `clarkeGradSubdiff_sum_of_isClarkeRegularAt`,
  `isLocallyLipschitzAt_groupL21Reg`, `clarkeGradSubdiff_groupL21Reg_eq_ball`,
  `clarkeGradSubdiff_groupL21Reg`, `clarkeGradSubdiff_groupL21Reg_of_differentiable`,
  `clarkeGradSubdiff_loaObjective`, `clarkeGradSubdiff_loaObjective_eq`.
- Chapter 4 Lemma 2 (`r_lips`) and smoothing-to-Clarke limit bridge:
  `hasFDerivAt_smoothedGroupL21Reg`, `hasGradientAt_smoothedGroupL21Reg`,
  `norm_smoothedUnitVec_sub_le`, `hasLipschitzGrad_smoothedGroupL21Reg`,
  `hasLipschitzGrad_loaSmoothedObjective`, `hasLipschitzGrad_loaSmoothedObjective_of_le_one`,
  `tendsto_infDist_clarkeGradSubdiff_loaObjective`,
  `zero_mem_clarkeGradSubdiff_of_tendsto_loaSmoothedGrad`.

## Source correspondence

- `tex/chapter4.tex` (lines 609–627): smoothed ReLU `(eq:sigma)` and vanilla CNN `(eq:g_chp4)`.
- `tex/chapter4.tex` (lines 1140–1148): Lemma 1 (`lem:r_subdiff`, `eq:r_subdiff`).
- `tex/chapter4.tex` (lines 1149–1195): Lemma 2 (`r_lips`, `eq:h1-h2`).
- `tex/chapter4.tex` (lines 1394–1421): `(eq:d_phi_xhat)` and smoothing-to-Clarke convergence.

## Formalization Notes

See `README.md#formalization-notes`. In the smoothing-to-Clarke convergence proof,
`w_j^{(p)} = smoothedUnitVec (eps p) (g j (u p))` satisfies `‖w_j^{(p)}‖ < 1` for all `j ∈ I₀`
(rather than vanishing identically at `u p ≠ xhat`), yielding a rigorous proof of
`dist(∇ φ_{ε_p}(u_p), ∂ φ(xhat)) → 0` and `0 ∈ ∂ φ(xhat)`.
-/

open Filter Set
open scoped InnerProductSpace Topology

public section

namespace Papers.arxiv_2303_01515

/-! ### Part 1: Smooth ReLU and Vanilla CNN Regularity -/

section SmoothReluAndCnn

private theorem hasDerivAt_smoothReluQuad {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ 2 / (4 * δ) + y / 2 + δ / 4) (x / (2 * δ) + 1 / 2) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / (4 * δ)) ((2 * x) / (4 * δ)) x := by
    simpa [pow_one] using (hasDerivAt_pow 2 x).div_const (4 * δ)
  have h2 : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
  have h3 : HasDerivAt (fun _ : ℝ ↦ δ / 4) 0 x := hasDerivAt_const x (δ / 4)
  convert ((h1.fun_add h2).fun_add h3) using 1
  field_simp [hδ.ne']
  ring

private theorem smoothReluDeriv_eq_clamp {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    smoothReluDeriv δ x = max (min (x / (2 * δ) + 1 / 2) 1) 0 := by
  have h2δ : 0 < 2 * δ := by linarith
  have hval : x / (2 * δ) + 1 / 2 = (x + δ) / (2 * δ) := by field_simp [hδ.ne']
  rw [smoothReluDeriv_def, hval]
  split_ifs with h1 h2
  · have hle : (x + δ) / (2 * δ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h2δ.le
    rw [min_eq_left (by linarith), max_eq_right hle]
  · have hlo : 0 ≤ (x + δ) / (2 * δ) := div_nonneg (by linarith) h2δ.le
    have hhi : (x + δ) / (2 * δ) ≤ 1 := (div_le_one h2δ).mpr (by linarith)
    rw [min_eq_left hhi, max_eq_left hlo]
  · have hhi : 1 ≤ (x + δ) / (2 * δ) := (one_le_div h2δ).mpr (by linarith)
    rw [min_eq_right hhi, max_eq_left zero_le_one]

/-- The smoothed ReLU activation `smoothRelu δ` (`δ > 0`) is everywhere differentiable with
derivative `smoothReluDeriv δ`. -/
theorem hasDerivAt_smoothRelu {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (smoothRelu δ) (smoothReluDeriv δ x) x := by
  have hδ0 : δ ≠ 0 := hδ.ne'
  rcases lt_trichotomy x (-δ) with hxlt | hxneg | hxgt
  · rw [smoothReluDeriv_of_le_neg hxlt.le]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hxlt] with y hy
    exact smoothRelu_of_le_neg hy.le
  · rw [hxneg, smoothReluDeriv_of_le_neg le_rfl]
    have hL : HasDerivWithinAt (smoothRelu δ) 0 (Iic (-δ)) (-δ) :=
      (hasDerivWithinAt_const (-δ) (Iic (-δ)) (0 : ℝ)).congr
        (fun y hy ↦ smoothRelu_of_le_neg hy) (smoothRelu_of_le_neg le_rfl)
    have hq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / (4 * δ) + y / 2 + δ / 4) 0 (-δ) := by
      convert hasDerivAt_smoothReluQuad hδ (-δ) using 1; field_simp [hδ0]; ring
    have hR : HasDerivWithinAt (smoothRelu δ) 0 (Ici (-δ)) (-δ) := by
      refine hq.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by
        rw [smoothRelu_of_le_neg le_rfl]; field_simp [hδ0]; ring)
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : -δ < δ))] with y hy1 hy2
      rcases eq_or_lt_of_le hy1 with rfl | hlt
      · rw [smoothRelu_of_le_neg le_rfl]; field_simp [hδ0]; ring
      · exact smoothRelu_of_mem_Ioo hlt hy2
    simpa [Iic_union_Ici] using hL.union hR
  · rcases lt_trichotomy x δ with hlt | hxpos | hgt
    · rw [smoothReluDeriv_of_mem_Ioo hxgt hlt]
      refine (hasDerivAt_smoothReluQuad hδ x).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hxgt hlt] with y hy
      exact smoothRelu_of_mem_Ioo hy.1 hy.2
    · rw [hxpos, smoothReluDeriv_of_ge hδ le_rfl]
      have hq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / (4 * δ) + y / 2 + δ / 4) 1 δ := by
        convert hasDerivAt_smoothReluQuad hδ δ using 1; field_simp [hδ0]; ring
      have hL : HasDerivWithinAt (smoothRelu δ) 1 (Iic δ) δ := by
        refine hq.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by
          rw [smoothRelu_of_ge hδ le_rfl]; field_simp [hδ0]; ring)
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : -δ < δ))] with y hy1 hy2
        rcases eq_or_lt_of_le hy1 with rfl | hlt
        · rw [smoothRelu_of_ge hδ le_rfl]; field_simp [hδ0]; ring
        · exact smoothRelu_of_mem_Ioo hy2 hlt
      have hR : HasDerivWithinAt (smoothRelu δ) 1 (Ici δ) δ :=
        (hasDerivWithinAt_id δ (Ici δ)).congr
          (fun y hy ↦ smoothRelu_of_ge hδ hy) (smoothRelu_of_ge hδ le_rfl)
      simpa [Iic_union_Ici] using hL.union hR
    · rw [smoothReluDeriv_of_ge hδ hgt.le]
      refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      exact smoothRelu_of_ge hδ hy.le

/-- `smoothReluDeriv δ x ≥ 0` for every `δ > 0` and `x : ℝ`. -/
theorem smoothReluDeriv_nonneg {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 ≤ smoothReluDeriv δ x := by
  rw [smoothReluDeriv_eq_clamp hδ]; exact le_max_right _ _

/-- `smoothReluDeriv δ x ≤ 1` for every `δ > 0` and `x : ℝ`. -/
theorem smoothReluDeriv_le_one {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : smoothReluDeriv δ x ≤ 1 := by
  rw [smoothReluDeriv_eq_clamp hδ]; exact max_le (min_le_right _ _) zero_le_one

/-- Global Lipschitz bound `|φ'(x) - φ'(y)| ≤ (1 / (2 δ)) |x - y|` for `δ > 0`. -/
theorem abs_smoothReluDeriv_sub_le {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    |smoothReluDeriv δ x - smoothReluDeriv δ y| ≤ (1 / (2 * δ)) * |x - y| := by
  rw [smoothReluDeriv_eq_clamp hδ x, smoothReluDeriv_eq_clamp hδ y]
  set a := x / (2 * δ) + 1 / 2
  set b := y / (2 * δ) + 1 / 2
  have h1 := abs_max_sub_max_le_abs (min a 1) (min b 1) (0 : ℝ)
  have hmin_eq (t : ℝ) : min t 1 = -max (-t) (-1) := by
    rcases le_total t 1 with h | h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
  have h2 : |min a 1 - min b 1| ≤ |a - b| := by
    have hmax := abs_max_sub_max_le_abs (-a) (-b) (-1 : ℝ)
    rw [hmin_eq a, hmin_eq b,
      show -max (-a) (-1) - -max (-b) (-1) = -(max (-a) (-1) - max (-b) (-1)) by ring, abs_neg]
    exact hmax.trans_eq (by rw [show -a - -b = -(a - b) by ring, abs_neg])
  have h3 : |a - b| = (1 / (2 * δ)) * |x - y| := by
    rw [show a - b = (1 / (2 * δ)) * (x - y) by dsimp only [a, b]; ring,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * δ))]
  linarith

/-- Global `1`-Lipschitz bound `|φ(x) - φ(y)| ≤ |x - y|` for `δ > 0`. -/
theorem abs_smoothRelu_sub_le {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    |smoothRelu δ x - smoothRelu δ y| ≤ |x - y| := by
  have hbd : ∀ z ∈ (univ : Set ℝ), ‖deriv (smoothRelu δ) z‖ ≤ 1 := fun z _ ↦ by
    rw [(hasDerivAt_smoothRelu hδ z).deriv, Real.norm_eq_abs,
      abs_of_nonneg (smoothReluDeriv_nonneg hδ z)]
    exact smoothReluDeriv_le_one hδ z
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (hasDerivAt_smoothRelu hδ z).differentiableAt)
    hbd convex_univ (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using h

/-- Explicit diagonal Fréchet derivative of `smoothReluVec δ` at `x : EuclideanSpace ℝ ι`. -/
noncomputable def smoothReluVecDeriv {ι : Type*} [Fintype ι] (δ : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ smoothReluDeriv δ (x i) * v i)
      map_add' := fun u v ↦ by ext i; simp [mul_add]
      map_smul' := fun c v ↦ by ext i; simp [mul_left_comm] }

/-- Definitional unfolding of `smoothReluVecDeriv`. -/
theorem smoothReluVecDeriv_def {ι : Type*} [Fintype ι] (δ : ℝ) (x : EuclideanSpace ℝ ι) :
    smoothReluVecDeriv δ x =
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ smoothReluDeriv δ (x i) * v i)
          map_add' := fun u v ↦ by ext i; simp [mul_add]
          map_smul' := fun c v ↦ by ext i; simp [mul_left_comm] } := by
  rfl

/-- Coordinatewise action of `smoothReluVecDeriv δ x`. -/
@[simp]
theorem smoothReluVecDeriv_apply {ι : Type*} [Fintype ι] (δ : ℝ)
    (x v : EuclideanSpace ℝ ι) (i : ι) :
    smoothReluVecDeriv δ x v i = smoothReluDeriv δ (x i) * v i := by
  rfl

/-- `smoothReluVec δ` has diagonal Fréchet derivative `smoothReluVecDeriv δ x` at `x`. -/
theorem hasFDerivAt_smoothReluVec {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (smoothReluVec δ) (smoothReluVecDeriv δ x) x := by
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  let pr : ι → (EuclideanSpace ℝ ι →L[ℝ] ℝ) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp e.toContinuousLinearMap
  have hpi : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ fun i ↦ smoothRelu δ (y i))
      (ContinuousLinearMap.pi fun i ↦
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (smoothReluDeriv δ (x i))).comp (pr i))
      x := by
    rw [hasFDerivAt_pi]
    intro i
    exact (hasDerivAt_smoothRelu hδ (x i)).hasFDerivAt.comp x (pr i).hasFDerivAt
  have hcomp := e.symm.toContinuousLinearMap.hasFDerivAt.comp x hpi
  have hfun : smoothReluVec δ = ⇑e.symm.toContinuousLinearMap ∘
      (fun y : EuclideanSpace ℝ ι ↦ fun i ↦ smoothRelu δ (y i)) := by
    ext y i; rw [smoothReluVec_def]; rfl
  have hder : smoothReluVecDeriv δ x = e.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (smoothReluDeriv δ (x i))).comp (pr i)) := by
    ext v i; simp [e, pr, mul_comm]
  rw [hfun, hder]
  exact hcomp

/-- Operator-norm bound `‖fderiv ℝ (smoothReluVec δ) x‖ ≤ 1` for `δ > 0`. -/
theorem norm_fderiv_smoothReluVec_le {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ (smoothReluVec δ) x‖ ≤ 1 := by
  rw [(hasFDerivAt_smoothReluVec hδ x).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg v)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [smoothReluVecDeriv_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow,
    abs_of_nonneg (smoothReluDeriv_nonneg hδ (x i))]
  have h1 : smoothReluDeriv δ (x i) ^ 2 ≤ 1 := by
    have := smoothReluDeriv_nonneg hδ (x i)
    have := smoothReluDeriv_le_one hδ (x i)
    nlinarith
  nlinarith [sq_nonneg |v i|]

/-- Global Lipschitz bound on the Fréchet derivative of `smoothReluVec δ` for `δ > 0`. -/
theorem norm_fderiv_smoothReluVec_sub_le {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ)
    (x y : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ (smoothReluVec δ) x - fderiv ℝ (smoothReluVec δ) y‖ ≤
      (1 / (2 * δ)) * ‖x - y‖ := by
  rw [(hasFDerivAt_smoothReluVec hδ x).fderiv, (hasFDerivAt_smoothReluVec hδ y).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have happ : (smoothReluVecDeriv δ x - smoothReluVecDeriv δ y) v i =
      (smoothReluDeriv δ (x i) - smoothReluDeriv δ (y i)) * v i := by
    simp [sub_mul]
  rw [happ, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
  have hcoord : |x i - y i| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
  have hlip : |smoothReluDeriv δ (x i) - smoothReluDeriv δ (y i)| ≤ (1 / (2 * δ)) * ‖x - y‖ :=
    (abs_smoothReluDeriv_sub_le hδ (x i) (y i)).trans
      (mul_le_mul_of_nonneg_left hcoord (by positivity))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hlip 2) (sq_nonneg _)

private theorem comp_bounded_lipschitz_fderiv
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Y} {g : Y → Z} {Mf Lf Mg Lg : ℝ}
    (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg) (hLg : 0 ≤ Lg)
    (hf_diff : Differentiable ℝ f) (hf_bd : ∀ x, ‖fderiv ℝ f x‖ ≤ Mf)
    (hf_lip : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ Lf * ‖x - y‖)
    (hg_diff : Differentiable ℝ g) (hg_bd : ∀ y, ‖fderiv ℝ g y‖ ≤ Mg)
    (hg_lip : ∀ y₁ y₂, ‖fderiv ℝ g y₁ - fderiv ℝ g y₂‖ ≤ Lg * ‖y₁ - y₂‖) :
    Differentiable ℝ (g ∘ f) ∧
      (∀ x, ‖fderiv ℝ (g ∘ f) x‖ ≤ Mg * Mf) ∧
      (∀ x y, ‖fderiv ℝ (g ∘ f) x - fderiv ℝ (g ∘ f) y‖ ≤
        (Lg * Mf ^ 2 + Mg * Lf) * ‖x - y‖) := by
  refine ⟨hg_diff.comp hf_diff, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [fderiv_comp x (hg_diff (f x)) (hf_diff x)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hg_bd (f x)) (hf_bd x) (norm_nonneg _) hMg)
  · rw [fderiv_comp x (hg_diff (f x)) (hf_diff x), fderiv_comp y (hg_diff (f y)) (hf_diff y)]
    have hsplit : (fderiv ℝ g (f x)).comp (fderiv ℝ f x) - (fderiv ℝ g (f y)).comp (fderiv ℝ f y) =
        (fderiv ℝ g (f x) - fderiv ℝ g (f y)).comp (fderiv ℝ f x) +
          (fderiv ℝ g (f y)).comp (fderiv ℝ f x - fderiv ℝ f y) := by
      ext v; simp [sub_eq_add_neg]
    have hf_mvt : ‖f x - f y‖ ≤ Mf * ‖x - y‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hf_diff z)
        (fun z _ ↦ hf_bd z) convex_univ (mem_univ y) (mem_univ x)
    have h1 : ‖(fderiv ℝ g (f x) - fderiv ℝ g (f y)).comp (fderiv ℝ f x)‖ ≤
        Lg * Mf ^ 2 * ‖x - y‖ := by
      calc ‖(fderiv ℝ g (f x) - fderiv ℝ g (f y)).comp (fderiv ℝ f x)‖
          ≤ ‖fderiv ℝ g (f x) - fderiv ℝ g (f y)‖ * ‖fderiv ℝ f x‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (Lg * (Mf * ‖x - y‖)) * Mf := mul_le_mul
            ((hg_lip (f x) (f y)).trans (mul_le_mul_of_nonneg_left hf_mvt hLg))
            (hf_bd x) (norm_nonneg _) (by positivity)
        _ = Lg * Mf ^ 2 * ‖x - y‖ := by ring
    have h2 : ‖(fderiv ℝ g (f y)).comp (fderiv ℝ f x - fderiv ℝ f y)‖ ≤ Mg * Lf * ‖x - y‖ := by
      calc ‖(fderiv ℝ g (f y)).comp (fderiv ℝ f x - fderiv ℝ f y)‖
          ≤ ‖fderiv ℝ g (f y)‖ * ‖fderiv ℝ f x - fderiv ℝ f y‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ Mg * (Lf * ‖x - y‖) := mul_le_mul (hg_bd (f y)) (hf_lip x y) (norm_nonneg _) hMg
        _ = Mg * Lf * ‖x - y‖ := by ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)

private theorem cnnHiddenLayers_regularity {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hidden : List (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      Differentiable ℝ (cnnHiddenLayers δ hidden) ∧
      (∀ x, ‖fderiv ℝ (cnnHiddenLayers δ hidden) x‖ ≤ M) ∧
      (∀ x y, ‖fderiv ℝ (cnnHiddenLayers δ hidden) x - fderiv ℝ (cnnHiddenLayers δ hidden) y‖ ≤
        L * ‖x - y‖) := by
  induction hidden with
  | nil =>
    have h : cnnHiddenLayers (d := d) δ [] = id := funext (cnnHiddenLayers_nil (d := d) δ)
    rw [h]
    exact ⟨1, 0, zero_le_one, le_rfl, differentiable_id,
      fun _ ↦ by rw [fderiv_id]; exact ContinuousLinearMap.norm_id_le,
      fun _ _ ↦ by rw [fderiv_id, fderiv_id, sub_self, norm_zero, zero_mul]⟩
  | cons W layers ih =>
    obtain ⟨M, L, hM, hL, hdiff, hbd, hlip⟩ := ih
    have hstep := comp_bounded_lipschitz_fderiv (norm_nonneg W) zero_le_one (by positivity)
      W.differentiable (fun _ ↦ by rw [W.fderiv])
      (fun _ _ ↦ by rw [W.fderiv, W.fderiv]; simp :
        ∀ x y, ‖fderiv ℝ W x - fderiv ℝ W y‖ ≤ 0 * ‖x - y‖)
      (fun z ↦ (hasFDerivAt_smoothReluVec hδ z).differentiableAt)
      (norm_fderiv_smoothReluVec_le hδ) (norm_fderiv_smoothReluVec_sub_le hδ)
    have hcomp := comp_bounded_lipschitz_fderiv (by positivity) hM hL
      hstep.1 hstep.2.1 hstep.2.2 hdiff hbd hlip
    rw [show cnnHiddenLayers δ (W :: layers) = cnnHiddenLayers δ layers ∘ (smoothReluVec δ ∘ W) from
      funext (cnnHiddenLayers_cons δ W layers)]
    exact ⟨_, _, by positivity, by positivity, hcomp⟩

/-- Every bias-free vanilla CNN `vanillaCnn δ W_in hidden W_out` with smoothed ReLU (`δ > 0`)
is everywhere Fréchet differentiable with uniformly bounded and globally Lipschitz Fréchet
derivative (verifying assumptions `(a2)` and `(a3)` of Chapter 4). -/
theorem vanillaCnn_regularity {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (W_in : E →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hidden : List (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (W_out : EuclideanSpace ℝ (Fin d) →L[ℝ] F) :
    ∃ M L : ℝ, 0 < M ∧ 0 ≤ L ∧
      Differentiable ℝ (vanillaCnn δ W_in hidden W_out) ∧
      (∀ x, ‖fderiv ℝ (vanillaCnn δ W_in hidden W_out) x‖ ≤ M) ∧
      (∀ x y, ‖fderiv ℝ (vanillaCnn δ W_in hidden W_out) x -
        fderiv ℝ (vanillaCnn δ W_in hidden W_out) y‖ ≤ L * ‖x - y‖) := by
  obtain ⟨Mh, Lh, hMh, hLh, hh_diff, hh_bd, hh_lip⟩ := cnnHiddenLayers_regularity hδ hidden
  have h1 := comp_bounded_lipschitz_fderiv (norm_nonneg W_in) zero_le_one (by positivity)
    W_in.differentiable (fun _ ↦ by rw [W_in.fderiv])
    (fun _ _ ↦ by rw [W_in.fderiv, W_in.fderiv]; simp :
      ∀ x y, ‖fderiv ℝ W_in x - fderiv ℝ W_in y‖ ≤ 0 * ‖x - y‖)
    (fun z ↦ (hasFDerivAt_smoothReluVec hδ z).differentiableAt)
    (norm_fderiv_smoothReluVec_le hδ) (norm_fderiv_smoothReluVec_sub_le hδ)
  have h2 := comp_bounded_lipschitz_fderiv (by positivity) hMh hLh
    h1.1 h1.2.1 h1.2.2 hh_diff hh_bd hh_lip
  have h3 := comp_bounded_lipschitz_fderiv (by positivity) (norm_nonneg W_out) le_rfl
    h2.1 h2.2.1 h2.2.2 W_out.differentiable (fun _ ↦ by rw [W_out.fderiv])
    (fun _ _ ↦ by rw [W_out.fderiv, W_out.fderiv]; simp :
      ∀ x y, ‖fderiv ℝ W_out x - fderiv ℝ W_out y‖ ≤ 0 * ‖x - y‖)
  rw [show vanillaCnn δ W_in hidden W_out =
      W_out ∘ (cnnHiddenLayers δ hidden ∘ (smoothReluVec δ ∘ W_in)) from
    funext (vanillaCnn_def δ W_in hidden W_out)]
  refine ⟨‖W_out‖ * (Mh * (1 * ‖W_in‖)) + 1, _, by positivity, by positivity,
    h3.1, fun x ↦ (h3.2.1 x).trans (by linarith), h3.2.2⟩

end SmoothReluAndCnn

/-! ### Part 2: Chapter 4 Lemma 1 (`lem:r_subdiff`) and Equation `(eq:d_phi_xhat)` -/

section ClarkeBasicHelpers

private theorem ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private theorem limsup_slice_le_clarkeDirDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (x v : E) :
    Filter.limsup (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) ≤
      VariationalAnalysis.clarkeDirDeriv f x v := by
  rw [VariationalAnalysis.clarkeDirDeriv_def, Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ ha ↦ (tendsto_const_nhds.prodMk tendsto_id).eventually ha

private theorem ereal_le_coe_of_forall_pos_add {a : EReal} {b : ℝ}
    (h : ∀ ε > (0 : ℝ), a ≤ ((b + ε : ℝ) : EReal)) : a ≤ (b : EReal) := by
  cases a using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd (h 1 zero_lt_one) (not_le.mpr (EReal.coe_lt_top (b + 1)))
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    exact le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (h ε hε)

private theorem ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ j ∈ s, f j : ℝ) : EReal) = ∑ j ∈ s, (f j : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private theorem innerSL_comp_eq_adjoint {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] F) (u : F) :
    (innerSL ℝ u).comp A = innerSL ℝ (A.adjoint u) := by
  ext v; simp [ContinuousLinearMap.adjoint_inner_left]

private theorem toDual_eq_innerSL {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (u : E) :
    InnerProductSpace.toDual ℝ E u = innerSL ℝ u := by
  ext v; simp [InnerProductSpace.toDual_apply_apply]

/-- If `h : E → F` is strictly Fréchet differentiable at `x`, then `z ↦ ‖h z‖` is locally
Lipschitz at `x`. -/
theorem isLocallyLipschitzAt_norm_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E → F} {A : E →L[ℝ] F} {x : E} (hh : HasStrictFDerivAt h A x) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ ‖h z‖) x := by
  have hbound : ∀ᶠ p : E × E in 𝓝 (x, x), ‖h p.1 - h p.2 - A (p.1 - p.2)‖ ≤ 1 * ‖p.1 - p.2‖ :=
    (hasStrictFDerivAt_iff_isLittleO.mp hh).bound zero_lt_one
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hbound
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := hbound
  refine ⟨‖A‖ + 1, by positivity, {y | pa y} ∩ {y | pb y},
    Filter.inter_mem hpa hpb, fun y hy z hz ↦ ?_⟩
  have htri : ‖h y - h z‖ ≤ ‖A (y - z)‖ + ‖h y - h z - A (y - z)‖ := by
    simpa [add_sub_cancel] using norm_add_le (A (y - z)) (h y - h z - A (y - z))
  calc |‖h y‖ - ‖h z‖|
      ≤ ‖h y - h z‖ := abs_norm_sub_norm_le (h y) (h z)
    _ ≤ ‖A‖ * ‖y - z‖ + 1 * ‖y - z‖ := htri.trans (add_le_add (A.le_opNorm _) (hpab hy.1 hz.2))
    _ = (‖A‖ + 1) * ‖y - z‖ := by ring

private theorem tendsto_norm_comp_zero_slice {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E → F} {A : E →L[ℝ] F} {x : E} (hh : HasStrictFDerivAt h A x) (hx : h x = 0) (v : E) :
    Tendsto (fun t : ℝ ↦ (((‖h (x + t • v)‖ - ‖h x‖) / t : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 (‖A v‖ : EReal)) := by
  have hgat := (VariationalAnalysis.hasGateauxDerivAt_of_hasFDerivAt hh.hasFDerivAt v).norm
  have hreal : Tendsto (fun t : ℝ ↦ (‖h (x + t • v)‖ - ‖h x‖) / t) (𝓝[>] (0 : ℝ)) (𝓝 ‖A v‖) := by
    refine hgat.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    rw [hx, sub_zero, norm_zero, sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
      div_eq_inv_mul]
  exact (continuous_coe_real_ereal.tendsto ‖A v‖).comp hreal

/-- Clarke directional derivative of `z ↦ ‖h z‖` at a zero `h x = 0` of a strictly
differentiable map `h`: `(‖h ·‖)°(x; v) = ‖A v‖`. -/
theorem clarkeDirDeriv_norm_comp_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E → F} {A : E →L[ℝ] F} {x : E} (hh : HasStrictFDerivAt h A x) (hx : h x = 0) (v : E) :
    VariationalAnalysis.clarkeDirDeriv (fun z ↦ ‖h z‖) x v = (‖A v‖ : EReal) := by
  have hge : (‖A v‖ : EReal) ≤ VariationalAnalysis.clarkeDirDeriv (fun z ↦ ‖h z‖) x v := by
    rw [← (tendsto_norm_comp_zero_slice hh hx v).limsup_eq]
    exact limsup_slice_le_clarkeDirDeriv (fun z ↦ ‖h z‖) x v
  have hle : VariationalAnalysis.clarkeDirDeriv (fun z ↦ ‖h z‖) x v ≤ (‖A v‖ : EReal) := by
    by_cases hv : v = 0
    · subst hv; simp
    refine ereal_le_coe_of_forall_pos_add fun ε hε ↦ ?_
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hbound : ∀ᶠ p : E × E in 𝓝 (x, x),
        ‖h p.1 - h p.2 - A (p.1 - p.2)‖ ≤ (ε / ‖v‖) * ‖p.1 - p.2‖ :=
      (hasStrictFDerivAt_iff_isLittleO.mp hh).bound (div_pos hε hvpos)
    have hmap : Tendsto (fun q : E × ℝ ↦ (q.1 + q.2 • v, q.1))
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (x, x)) := by
      rw [nhds_prod_eq]
      refine Tendsto.prodMk ?_ (tendsto_fst.mono_left (Filter.prod_mono_right _ nhdsWithin_le_nhds))
      have hcont : Continuous (fun q : E × ℝ ↦ q.1 + q.2 • v) :=
        continuous_fst.add (continuous_snd.smul continuous_const)
      have h0 : Tendsto (fun q : E × ℝ ↦ q.1 + q.2 • v) (𝓝 (x, (0 : ℝ))) (𝓝 x) := by
        simpa using hcont.tendsto (x, (0 : ℝ))
      exact h0.mono_left (by rw [nhds_prod_eq]; exact Filter.prod_mono_right _ nhdsWithin_le_nhds)
    rw [VariationalAnalysis.clarkeDirDeriv_def]
    refine ereal_limsup_le_of_eventually_le ?_
    filter_upwards [hmap.eventually hbound,
      tendsto_snd.eventually (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with q hq hqpos
    rw [EReal.coe_le_coe_iff, div_le_iff₀ hqpos]
    rw [add_sub_cancel_left] at hq
    have hsmul_v : ‖q.2 • v‖ = q.2 * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hqpos.le]
    have hsmul_Av : ‖A (q.2 • v)‖ = q.2 * ‖A v‖ := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg hqpos.le]
    have htri : ‖h (q.1 + q.2 • v)‖ - ‖h q.1‖ ≤
        ‖A (q.2 • v)‖ + ‖h (q.1 + q.2 • v) - h q.1 - A (q.2 • v)‖ :=
      (norm_sub_norm_le _ _).trans (by
        simpa [add_sub_cancel] using
          norm_add_le (A (q.2 • v)) (h (q.1 + q.2 • v) - h q.1 - A (q.2 • v)))
    have hεq : (ε / ‖v‖) * ‖q.2 • v‖ = ε * q.2 := by rw [hsmul_v]; field_simp [hvpos.ne']
    linarith [htri, hq, hsmul_Av, hεq]
  exact le_antisymm hle hge

/-- `z ↦ ‖h z‖` is Clarke regular at any zero `h x = 0` of a strictly differentiable map `h`. -/
theorem isClarkeRegularAt_norm_comp_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E → F} {A : E →L[ℝ] F} {x : E} (hh : HasStrictFDerivAt h A x) (hx : h x = 0) :
    VariationalAnalysis.IsClarkeRegularAt (fun z ↦ ‖h z‖) x := by
  rw [VariationalAnalysis.isClarkeRegularAt_iff]
  intro v
  rw [clarkeDirDeriv_norm_comp_zero hh hx v]
  exact tendsto_norm_comp_zero_slice hh hx v

private theorem isLocallyLipschitzAt_add_regular {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f₁ f₂ : E → ℝ} {x : E}
    (hf₁ : VariationalAnalysis.IsLocallyLipschitzAt f₁ x)
    (hf₂ : VariationalAnalysis.IsLocallyLipschitzAt f₂ x)
    (hr₁ : VariationalAnalysis.IsClarkeRegularAt f₁ x)
    (hr₂ : VariationalAnalysis.IsClarkeRegularAt f₂ x) :
    VariationalAnalysis.IsLocallyLipschitzAt (f₁ + f₂) x ∧
      VariationalAnalysis.IsClarkeRegularAt (f₁ + f₂) x ∧
      ∀ v : E, VariationalAnalysis.clarkeDirDeriv (f₁ + f₂) x v =
        VariationalAnalysis.clarkeDirDeriv f₁ x v +
          VariationalAnalysis.clarkeDirDeriv f₂ x v := by
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt (f₁ + f₂) x := hf₁.add hf₂
  obtain ⟨K₁, hK₁⟩ := hf₁
  obtain ⟨K₂, hK₂⟩ := hf₂
  have hdir : ∀ v : E,
      VariationalAnalysis.HasRightDirDerivAt (f₁ + f₂) x v
        ((VariationalAnalysis.clarkeDirDeriv f₁ x v).toReal +
          (VariationalAnalysis.clarkeDirDeriv f₂ x v).toReal) := fun v ↦ by
    have hd₁ := (VariationalAnalysis.isClarkeRegularAt_iff_hasRightDirDerivAt
      hK₁.isLocallyLipschitzAt).mp hr₁ v
    have hd₂ := (VariationalAnalysis.isClarkeRegularAt_iff_hasRightDirDerivAt
      hK₂.isLocallyLipschitzAt).mp hr₂ v
    rw [VariationalAnalysis.hasRightDirDerivAt_iff] at hd₁ hd₂ ⊢
    refine (hd₁.add hd₂).congr fun t ↦ ?_
    change (f₁ (x + t • v) - f₁ x) / t + (f₂ (x + t • v) - f₂ x) / t =
      (f₁ (x + t • v) + f₂ (x + t • v) - (f₁ x + f₂ x)) / t
    ring
  have hsum_dir : ∀ v : E,
      VariationalAnalysis.clarkeDirDeriv (f₁ + f₂) x v =
        VariationalAnalysis.clarkeDirDeriv f₁ x v +
          VariationalAnalysis.clarkeDirDeriv f₂ x v := fun v ↦ by
    have hle := VariationalAnalysis.clarkeDirDeriv_add_le (g := f₂)
      (Or.inl hK₁.isLocallyLipschitzAt) v
    have htend : Tendsto (fun t : ℝ ↦ ((((f₁ + f₂) (x + t • v) - (f₁ + f₂) x) / t : ℝ) : EReal))
        (𝓝[>] (0 : ℝ))
        (𝓝 (((VariationalAnalysis.clarkeDirDeriv f₁ x v).toReal +
          (VariationalAnalysis.clarkeDirDeriv f₂ x v).toReal : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp (hdir v)
    have hcoe : (((VariationalAnalysis.clarkeDirDeriv f₁ x v).toReal +
        (VariationalAnalysis.clarkeDirDeriv f₂ x v).toReal : ℝ) : EReal) =
        VariationalAnalysis.clarkeDirDeriv f₁ x v + VariationalAnalysis.clarkeDirDeriv f₂ x v := by
      rw [EReal.coe_add, hK₁.coe_toReal_clarkeDirDeriv, hK₂.coe_toReal_clarkeDirDeriv]
    exact le_antisymm hle
      (by rw [← hcoe, ← htend.limsup_eq]; exact limsup_slice_le_clarkeDirDeriv _ _ _)
  refine ⟨hlip, ?_, hsum_dir⟩
  rw [VariationalAnalysis.isClarkeRegularAt_iff]
  intro v
  rw [hsum_dir v, ← hK₁.coe_toReal_clarkeDirDeriv v, ← hK₂.coe_toReal_clarkeDirDeriv v,
    ← EReal.coe_add]
  exact (continuous_coe_real_ereal.tendsto _).comp (hdir v)

private theorem isLocallyLipschitzAt_finset_sum {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {φ : ι → E → ℝ} {x : E}
    (hφ : ∀ j ∈ s, VariationalAnalysis.IsLocallyLipschitzAt (φ j) x) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ ∑ j ∈ s, φ j z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, univ, univ_mem, by simp⟩
  | insert a s ha ih =>
    rw [show (fun z ↦ ∑ j ∈ insert a s, φ j z) = φ a + fun z ↦ ∑ j ∈ s, φ j z from
      funext fun z ↦ Finset.sum_insert ha]
    exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj))

/-- `groupL21Reg g` is locally Lipschitz at `x` whenever each `g j` is strictly differentiable
at `x`. -/
theorem isLocallyLipschitzAt_groupL21Reg {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ι → E → F} {x : E}
    (hg : ∀ j : ι, HasStrictFDerivAt (g j) (fderiv ℝ (g j) x) x) :
    VariationalAnalysis.IsLocallyLipschitzAt (groupL21Reg g) x := by
  rw [show groupL21Reg g = fun z ↦ ∑ j : ι, ‖g j z‖ from funext (groupL21Reg_def g)]
  exact isLocallyLipschitzAt_finset_sum Finset.univ fun j _ ↦
    isLocallyLipschitzAt_norm_comp (hg j)

private theorem finset_sum_clarke_regular {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {φ : ι → E → ℝ} {x : E}
    (hφ : ∀ j ∈ s, VariationalAnalysis.IsLocallyLipschitzAt (φ j) x ∧
      VariationalAnalysis.IsClarkeRegularAt (φ j) x) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ ∑ j ∈ s, φ j z) x ∧
      VariationalAnalysis.IsClarkeRegularAt (fun z ↦ ∑ j ∈ s, φ j z) x ∧
      ∀ v : E, VariationalAnalysis.clarkeDirDeriv (fun z ↦ ∑ j ∈ s, φ j z) x v =
        ∑ j ∈ s, VariationalAnalysis.clarkeDirDeriv (φ j) x v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : (fun z : E ↦ ∑ j ∈ (∅ : Finset ι), φ j z) = (0 : E → ℝ) := by ext z; simp
    refine ⟨⟨0, le_rfl, univ, univ_mem, by simp⟩, ?_, fun v ↦ by
      rw [hzero, VariationalAnalysis.clarkeDirDeriv_zero_left, Finset.sum_empty]⟩
    rw [VariationalAnalysis.isClarkeRegularAt_iff]
    intro v
    rw [hzero, VariationalAnalysis.clarkeDirDeriv_zero_left]
    simp
  | insert a s ha ih =>
    have ha' := hφ a (Finset.mem_insert_self a s)
    have hs' := ih fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj)
    have hadd := isLocallyLipschitzAt_add_regular ha'.1 hs'.1 ha'.2 hs'.2.1
    rw [show (fun z ↦ ∑ j ∈ insert a s, φ j z) = φ a + fun z ↦ ∑ j ∈ s, φ j z from
      funext fun z ↦ Finset.sum_insert ha]
    exact ⟨hadd.1, hadd.2.1, fun v ↦ by rw [hadd.2.2 v, hs'.2.2 v, Finset.sum_insert ha]⟩

end ClarkeBasicHelpers

section ClarkeSubdiff

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Clarke generalized gradient of `z ↦ ‖h z‖` at a zero `h x = 0`:
`∂(‖h ·‖)(x) = {A^* w | ‖w‖ ≤ 1}`. -/
theorem clarkeGradSubdiff_norm_comp_zero {h : E → F} {A : E →L[ℝ] F} {x : E}
    (hh : HasStrictFDerivAt h A x) (hx : h x = 0) :
    VariationalAnalysis.clarkeGradSubdiff (fun z ↦ ‖h z‖) x =
      {A.adjoint w | (w : F) (_ : ‖w‖ ≤ 1)} := by
  ext ξ
  constructor
  · intro hξ
    classical
    let S : Set E := {A.adjoint w | (w : F) (_ : ‖w‖ ≤ 1)}
    have hS_eq : S = A.adjoint '' Metric.closedBall (0 : F) 1 := by
      ext z; simp [S, Metric.mem_closedBall, dist_zero_right]
    have hS_conv : Convex ℝ S := by
      rw [hS_eq]; exact (convex_closedBall (0 : F) 1).linear_image A.adjoint.toLinearMap
    have hS_closed : IsClosed S := by
      rw [hS_eq]; exact ((isCompact_closedBall (0 : F) 1).image A.adjoint.continuous).isClosed
    by_contra hξ_notMem
    obtain ⟨L, u, hL_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hS_conv hS_closed hξ_notMem
    let v : E := (InnerProductSpace.toDual ℝ E).symm L
    have hL_eq : ∀ z : E, L z = ⟪z, v⟫_ℝ := fun z ↦ by
      rw [real_inner_comm]
      exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm
    let w : F := if A v = 0 then 0 else (‖A v‖)⁻¹ • A v
    have hw_norm : ‖w‖ ≤ 1 := by
      dsimp only [w]
      split_ifs with hAv
      · simp
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hAv)]
    have hw_inner : ⟪A.adjoint w, v⟫_ℝ = ‖A v‖ := by
      rw [ContinuousLinearMap.adjoint_inner_left]
      dsimp only [w]
      split_ifs with hAv
      · simp [hAv]
      · rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq,
          ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hAv), one_mul]
    have hlt : ‖A v‖ < ⟪ξ, v⟫_ℝ := by
      have h1 := hL_lt (A.adjoint w) ⟨w, hw_norm, rfl⟩
      rw [hL_eq, hw_inner] at h1; rw [hL_eq] at hu_lt; linarith
    have hle : ⟪ξ, v⟫_ℝ ≤ ‖A v‖ := by
      have hdir := (VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le.mp hξ) v
      rwa [clarkeDirDeriv_norm_comp_zero hh hx v, EReal.coe_le_coe_iff] at hdir
    linarith
  · rintro ⟨w, hw, rfl⟩
    rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le]
    intro v
    rw [clarkeDirDeriv_norm_comp_zero hh hx v, EReal.coe_le_coe_iff,
      ContinuousLinearMap.adjoint_inner_left]
    exact (real_inner_le_norm w (A v)).trans
      ((mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans_eq (one_mul _))

/-- Orthogonal projection onto the column space `range A` does not change `A^* w`. -/
theorem starProjection_adjoint_eq (A : E →L[ℝ] F) (w : F) :
    A.adjoint ((LinearMap.range A.toLinearMap).starProjection w) = A.adjoint w := by
  refine ext_inner_right ℝ fun v ↦ ?_
  have hmem : A v ∈ LinearMap.range A.toLinearMap := ⟨v, rfl⟩
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hmem]

/-- Equivalence between unit-ball multipliers `‖w‖ ≤ 1` and column-space-projected multipliers
`‖Π_{range A}(w)‖ ≤ 1` in `A^* w` (matching `eq:r_subdiff` of Chapter 4). -/
theorem image_adjoint_closedBall_eq_starProjection (A : E →L[ℝ] F) :
    {A.adjoint w | (w : F) (_ : ‖w‖ ≤ 1)} =
      {A.adjoint w | (w : F) (_ : ‖(LinearMap.range A.toLinearMap).starProjection w‖ ≤ 1)} := by
  ext z
  exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨w, (Submodule.norm_starProjection_apply_le _ w).trans hw, h⟩,
    fun ⟨w, hw, h⟩ ↦ ⟨(LinearMap.range A.toLinearMap).starProjection w, hw,
      (starProjection_adjoint_eq A w).trans h⟩⟩

/-- Strict Fréchet derivative of `z ↦ ‖h z‖` at a nonzero point `h x ≠ 0`. -/
theorem hasStrictFDerivAt_norm_comp_ne_zero {h : E → F} {A : E →L[ℝ] F} {x : E}
    (hh : HasStrictFDerivAt h A x) (hx : h x ≠ 0) :
    HasStrictFDerivAt (fun z ↦ ‖h z‖) (innerSL ℝ (A.adjoint ((‖h x‖)⁻¹ • h x))) x := by
  have hnorm_pos : 0 < ‖h x‖ := norm_pos_iff.mpr hx
  have hnorm : HasStrictFDerivAt (fun y : F ↦ ‖y‖) (innerSL ℝ ((‖h x‖)⁻¹ • h x)) (h x) := by
    have hcomp := (Real.hasStrictDerivAt_sqrt (sq_pos_of_pos hnorm_pos).ne').comp_hasStrictFDerivAt
      (h x) (hasStrictFDerivAt_norm_sq (h x))
    have heq : ((fun t : ℝ ↦ Real.sqrt t) ∘ fun y : F ↦ ‖y‖ ^ 2) = fun y : F ↦ ‖y‖ :=
      funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
    rw [heq] at hcomp
    convert hcomp using 1
    ext v
    rw [smul_apply, smul_apply, innerSL_apply_apply, innerSL_apply_apply, inner_smul_left,
      RCLike.conj_to_real, Real.sqrt_sq hnorm_pos.le, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hnorm_pos.ne']
  have hcomp := hnorm.comp x hh
  rwa [innerSL_comp_eq_adjoint] at hcomp

/-- `z ↦ ‖h z‖` is Clarke regular at any point with `h x ≠ 0` when `h` is strictly
differentiable at `x`. -/
theorem isClarkeRegularAt_norm_comp_ne_zero {h : E → F} {A : E →L[ℝ] F} {x : E}
    (hh : HasStrictFDerivAt h A x) (hx : h x ≠ 0) :
    VariationalAnalysis.IsClarkeRegularAt (fun z ↦ ‖h z‖) x :=
  (VariationalAnalysis.hasStrongDerivAt_of_hasStrictFDerivAt
    (hasStrictFDerivAt_norm_comp_ne_zero hh hx)).isClarkeRegularAt

/-- Clarke generalized gradient of `z ↦ ‖h z‖` at a nonzero point `h x ≠ 0`:
`∂(‖h ·‖)(x) = {A^* (‖h x‖⁻¹ • h x)}`. -/
theorem clarkeGradSubdiff_norm_comp_ne_zero {h : E → F} {A : E →L[ℝ] F} {x : E}
    (hh : HasStrictFDerivAt h A x) (hx : h x ≠ 0) :
    VariationalAnalysis.clarkeGradSubdiff (fun z ↦ ‖h z‖) x =
      {A.adjoint ((‖h x‖)⁻¹ • h x)} :=
  (hasStrictFDerivAt_norm_comp_ne_zero hh hx).clarkeGradSubdiff_eq_singleton

private theorem clarkeGradSubdiff_finset_sum_subset {ι : Type*} (s : Finset ι)
    {φ : ι → E → ℝ} {x : E}
    (hφ : ∀ j ∈ s, VariationalAnalysis.IsLocallyLipschitzAt (φ j) x) :
    VariationalAnalysis.clarkeGradSubdiff (fun z ↦ ∑ j ∈ s, φ j z) x ⊆
      {v | ∃ u : ι → E, (∀ j ∈ s, u j ∈ VariationalAnalysis.clarkeGradSubdiff (φ j) x) ∧
        v = ∑ j ∈ s, u j} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro v hv
    rw [show (fun z : E ↦ ∑ j ∈ (∅ : Finset ι), φ j z) = (0 : E → ℝ) by ext z; simp,
      VariationalAnalysis.clarkeGradSubdiff_zero] at hv
    exact ⟨fun _ ↦ 0, by simp, by simpa using hv⟩
  | insert a s ha ih =>
    intro v hv
    rw [show (fun z ↦ ∑ j ∈ insert a s, φ j z) = φ a + fun z ↦ ∑ j ∈ s, φ j z from
      funext fun z ↦ Finset.sum_insert ha] at hv
    have hlip_s := isLocallyLipschitzAt_finset_sum s
      fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj)
    rcases Set.mem_add.mp (VariationalAnalysis.clarkeGradSubdiff_add_subset
      (hφ a (Finset.mem_insert_self a s)) hlip_s hv) with ⟨ua, hua, vs, hvs, rfl⟩
    obtain ⟨us, hus, rfl⟩ := ih (fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj)) hvs
    refine ⟨fun j ↦ if j = a then ua else us j, fun j hj ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hj with rfl | hjs
      · simpa using hua
      · have hne : j ≠ a := fun h ↦ ha (h ▸ hjs)
        simpa [hne] using hus j hjs
    · rw [Finset.sum_insert ha]
      simp only [ite_true]
      congr 1
      refine Finset.sum_congr rfl fun j hjs ↦ ?_
      simp [show j ≠ a from fun h ↦ ha (h ▸ hjs)]

/-- Exact finite sum rule for Clarke generalized gradients of Clarke-regular locally Lipschitz
functions on a finite-dimensional Hilbert space. -/
theorem clarkeGradSubdiff_sum_of_isClarkeRegularAt {ι : Type*} [Fintype ι]
    {φ : ι → E → ℝ} {x : E}
    (hφ : ∀ j : ι, VariationalAnalysis.IsLocallyLipschitzAt (φ j) x ∧
      VariationalAnalysis.IsClarkeRegularAt (φ j) x) :
    VariationalAnalysis.clarkeGradSubdiff (fun z ↦ ∑ j : ι, φ j z) x =
      {v | ∃ u : ι → E, (∀ j, u j ∈ VariationalAnalysis.clarkeGradSubdiff (φ j) x) ∧
        v = ∑ j, u j} := by
  refine Set.Subset.antisymm ?_ ?_
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := clarkeGradSubdiff_finset_sum_subset Finset.univ
      (fun j _ ↦ (hφ j).1) hv
    exact ⟨u, fun j ↦ hu j (Finset.mem_univ j), rfl⟩
  · rintro v ⟨u, hu, rfl⟩
    have hreg := finset_sum_clarke_regular Finset.univ (fun j _ ↦ hφ j)
    rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le]
    intro d
    rw [hreg.2.2 d, sum_inner, ereal_coe_sum]
    exact Finset.sum_le_sum fun j _ ↦
      VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le.mp (hu j) d

/-- Chapter 4, Lemma 1 (`lem:r_subdiff`, unit-ball form): explicit Clarke generalized gradient
of `groupL21Reg g` at `x`. -/
theorem clarkeGradSubdiff_groupL21Reg_eq_ball {ι : Type*} [Fintype ι]
    {g : ι → E → F} {x : E} [DecidablePred (fun j ↦ ‖g j x‖ = 0)]
    (hg : ∀ j : ι, HasStrictFDerivAt (g j) (fderiv ℝ (g j) x) x) :
    VariationalAnalysis.clarkeGradSubdiff (groupL21Reg g) x =
      {∑ j ∈ Finset.univ.filter (fun j ↦ ‖g j x‖ = 0), (fderiv ℝ (g j) x).adjoint (w j) +
        ∑ j ∈ Finset.univ.filter (fun j ↦ ‖g j x‖ ≠ 0),
          (fderiv ℝ (g j) x).adjoint ((‖g j x‖)⁻¹ • g j x) |
        (w : ι → F) (_ : ∀ j ∈ Finset.univ.filter (fun j ↦ ‖g j x‖ = 0), ‖w j‖ ≤ 1)} := by
  rw [show groupL21Reg g = fun z ↦ ∑ j : ι, ‖g j z‖ from funext (groupL21Reg_def g),
    clarkeGradSubdiff_sum_of_isClarkeRegularAt]
  · ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hchoice : ∀ j : ι, ∃ w : F,
          (‖g j x‖ = 0 → ‖w‖ ≤ 1 ∧ u j = (fderiv ℝ (g j) x).adjoint w) := fun j ↦ by
        by_cases h0 : ‖g j x‖ = 0
        · have hj := hu j
          rw [clarkeGradSubdiff_norm_comp_zero (hg j) (norm_eq_zero.mp h0)] at hj
          rcases hj with ⟨w, hw, hwu⟩
          exact ⟨w, fun _ ↦ ⟨hw, hwu.symm⟩⟩
        · exact ⟨0, fun h ↦ absurd h h0⟩
      choose w hw using hchoice
      refine ⟨w, fun j hj ↦ (hw j (Finset.mem_filter.mp hj).2).1, ?_⟩
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ ‖g j x‖ = 0) u]
      congr 1
      · exact Finset.sum_congr rfl fun j hj ↦ (hw j (Finset.mem_filter.mp hj).2).2.symm
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hju := hu j
        rw [clarkeGradSubdiff_norm_comp_ne_zero (hg j)
          (norm_ne_zero_iff.mp (Finset.mem_filter.mp hj).2)] at hju
        exact hju.symm
    · rintro ⟨w, hw, rfl⟩
      let u : ι → E := fun j ↦
        if ‖g j x‖ = 0 then (fderiv ℝ (g j) x).adjoint (w j)
        else (fderiv ℝ (g j) x).adjoint ((‖g j x‖)⁻¹ • g j x)
      refine ⟨u, fun j ↦ ?_, ?_⟩
      · dsimp only [u]
        split_ifs with h0
        · rw [clarkeGradSubdiff_norm_comp_zero (hg j) (norm_eq_zero.mp h0)]
          exact ⟨w j, hw j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩), rfl⟩
        · rw [clarkeGradSubdiff_norm_comp_ne_zero (hg j) (norm_ne_zero_iff.mp h0)]; rfl
      · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ ‖g j x‖ = 0) u]
        congr 1
        · exact Finset.sum_congr rfl fun j hj ↦
            (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hj).2 h).symm
        · exact Finset.sum_congr rfl fun j hj ↦
            (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hj).2).symm
  · intro j
    refine ⟨isLocallyLipschitzAt_norm_comp (hg j), ?_⟩
    by_cases h0 : g j x = 0
    · exact isClarkeRegularAt_norm_comp_zero (hg j) h0
    · exact isClarkeRegularAt_norm_comp_ne_zero (hg j) h0

/-- **Chapter 4, Lemma 1 (`lem:r_subdiff`, `eq:r_subdiff`)**: exact Clarke generalized gradient
of `groupL21Reg g` with orthogonal projection onto the column space `range (D g_j(x))`. -/
theorem clarkeGradSubdiff_groupL21Reg {ι : Type*} [Fintype ι]
    {g : ι → E → F} {x : E} [DecidablePred (fun j ↦ ‖g j x‖ = 0)]
    (hg : ∀ j : ι, HasStrictFDerivAt (g j) (fderiv ℝ (g j) x) x) :
    VariationalAnalysis.clarkeGradSubdiff (groupL21Reg g) x =
      {∑ j ∈ Finset.univ.filter (fun j ↦ ‖g j x‖ = 0), (fderiv ℝ (g j) x).adjoint (w j) +
        ∑ j ∈ Finset.univ.filter (fun j ↦ ‖g j x‖ ≠ 0),
          (fderiv ℝ (g j) x).adjoint ((‖g j x‖)⁻¹ • g j x) |
        (w : ι → F) (_ : ∀ j ∈ Finset.univ.filter (fun j ↦ ‖g j x‖ = 0),
          ‖(LinearMap.range (fderiv ℝ (g j) x).toLinearMap).starProjection (w j)‖ ≤ 1)} := by
  rw [clarkeGradSubdiff_groupL21Reg_eq_ball hg]
  ext v
  refine ⟨fun ⟨w, hw, h⟩ ↦ ⟨w, fun j hj ↦
      (Submodule.norm_starProjection_apply_le _ (w j)).trans (hw j hj), h⟩,
    fun ⟨w, hw, h⟩ ↦ ⟨fun j ↦ (LinearMap.range (fderiv ℝ (g j) x).toLinearMap).starProjection (w j),
      fun j hj ↦ hw j hj, ?_⟩⟩
  rw [← h]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ starProjection_adjoint_eq (fderiv ℝ (g j) x) (w j)

/-- Corollary of Chapter 4, Lemma 1 (`lem:r_subdiff`) under global `C¹` regularity of each `g_j`. -/
theorem clarkeGradSubdiff_groupL21Reg_of_differentiable {ι : Type*} [Fintype ι]
    {g : ι → E → F} {x : E} [DecidablePred (fun j ↦ ‖g j x‖ = 0)]
    (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (hg_cont : ∀ j : ι, Continuous (fderiv ℝ (g j))) :
    VariationalAnalysis.clarkeGradSubdiff (groupL21Reg g) x =
      {∑ j ∈ Finset.univ.filter (fun j ↦ ‖g j x‖ = 0), (fderiv ℝ (g j) x).adjoint (w j) +
        ∑ j ∈ Finset.univ.filter (fun j ↦ ‖g j x‖ ≠ 0),
          (fderiv ℝ (g j) x).adjoint ((‖g j x‖)⁻¹ • g j x) |
        (w : ι → F) (_ : ∀ j ∈ Finset.univ.filter (fun j ↦ ‖g j x‖ = 0),
          ‖(LinearMap.range (fderiv ℝ (g j) x).toLinearMap).starProjection (w j)‖ ≤ 1)} :=
  clarkeGradSubdiff_groupL21Reg fun j ↦
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (Filter.Eventually.of_forall fun z ↦ (hg_diff j z).hasFDerivAt)
      (hg_cont j).continuousAt

omit [FiniteDimensional ℝ F] in
/-- Clarke generalized gradient of `loaObjective f g κ = f + κ * groupL21Reg g`. -/
theorem clarkeGradSubdiff_loaObjective {ι : Type*} [Fintype ι]
    {f : E → ℝ} {gf : E} {g : ι → E → F} {κ : ℝ} {x : E}
    (hf : HasStrictFDerivAt f (innerSL ℝ gf) x)
    (hg : ∀ j : ι, HasStrictFDerivAt (g j) (fderiv ℝ (g j) x) x) :
    VariationalAnalysis.clarkeGradSubdiff (loaObjective f g κ) x =
      {gf + κ • ξ | ξ ∈ VariationalAnalysis.clarkeGradSubdiff (groupL21Reg g) x} := by
  have heq : loaObjective f g κ = (κ • groupL21Reg g) + f := by
    ext z; simp [loaObjective_def, add_comm]
  rw [heq, VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hf,
    VariationalAnalysis.clarkeGradSubdiff_smul (isLocallyLipschitzAt_groupL21Reg hg) κ]
  ext v
  constructor
  · rintro ⟨a, ⟨ξ, hξ, rfl⟩, b, hb, rfl⟩
    rw [Set.mem_singleton_iff.mp hb]
    exact ⟨ξ, hξ, add_comm _ _⟩
  · rintro ⟨ξ, hξ, rfl⟩
    exact ⟨κ • ξ, ⟨ξ, hξ, rfl⟩, gf, Set.mem_singleton gf, add_comm _ _⟩

/-- **Chapter 4, Equation `(eq:d_phi_xhat)`**: expanded Clarke generalized gradient of
`loaObjective f g κ` at `x` with orthogonal projection onto `range (D g_j(x))`. -/
theorem clarkeGradSubdiff_loaObjective_eq {ι : Type*} [Fintype ι]
    {f : E → ℝ} {gf : E} {g : ι → E → F} {κ : ℝ} {x : E} [DecidablePred (fun j ↦ ‖g j x‖ = 0)]
    (hf : HasStrictFDerivAt f (innerSL ℝ gf) x)
    (hg : ∀ j : ι, HasStrictFDerivAt (g j) (fderiv ℝ (g j) x) x) :
    VariationalAnalysis.clarkeGradSubdiff (loaObjective f g κ) x =
      {gf + κ • (∑ j ∈ Finset.univ.filter (fun j ↦ ‖g j x‖ = 0), (fderiv ℝ (g j) x).adjoint (w j) +
        ∑ j ∈ Finset.univ.filter (fun j ↦ ‖g j x‖ ≠ 0),
          (fderiv ℝ (g j) x).adjoint ((‖g j x‖)⁻¹ • g j x)) |
        (w : ι → F) (_ : ∀ j ∈ Finset.univ.filter (fun j ↦ ‖g j x‖ = 0),
          ‖(LinearMap.range (fderiv ℝ (g j) x).toLinearMap).starProjection (w j)‖ ≤ 1)} := by
  rw [clarkeGradSubdiff_loaObjective hf hg, clarkeGradSubdiff_groupL21Reg hg]
  ext v
  exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ ⟨w, hw, h⟩, fun ⟨w, hw, h⟩ ↦ ⟨_, ⟨w, hw, rfl⟩, h⟩⟩

end ClarkeSubdiff

/-! ### Part 3: Chapter 4 Lemma 2 (`r_lips`) and Smoothing-to-Clarke Convergence -/

section SmoothedSmoothness

variable {ι E F : Type*} [Fintype ι]

/-- Fréchet derivative of `smoothedGroupL21Reg g ε` (`ε > 0`) at `x`, matching the formula
in Chapter 4, Lemma 2 (line 1156). -/
theorem hasFDerivAt_smoothedGroupL21Reg
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {g : ι → E → F} {ε : ℝ} (hε : 0 < ε) {x : E}
    (hg : ∀ j : ι, DifferentiableAt ℝ (g j) x) :
    HasFDerivAt (smoothedGroupL21Reg g ε) (innerSL ℝ (smoothedRegGrad g ε x)) x := by
  rw [show smoothedGroupL21Reg g ε =
      fun z ↦ ∑ j : ι, (Optimization.smoothedNorm (ε ^ 2) (g j z) - ε) from
    funext (smoothedGroupL21Reg_def g ε), smoothedRegGrad_def, map_sum]
  refine HasFDerivAt.fun_sum fun j _ ↦ ?_
  have hsn := (Optimization.hasFDerivAt_smoothedNorm (sq_pos_of_pos hε) (g j x)).sub_const ε
  have hcomp := hsn.comp x (hg j).hasFDerivAt
  rw [innerSL_comp_eq_adjoint] at hcomp
  simpa only [Function.comp_def, smoothedUnitVec_def, Optimization.smoothedNorm_def] using hcomp

/-- Gradient of `smoothedGroupL21Reg g ε` (`ε > 0`) at `x` (`HasGradientAt`). -/
theorem hasGradientAt_smoothedGroupL21Reg
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {g : ι → E → F} {ε : ℝ} (hε : 0 < ε) {x : E}
    (hg : ∀ j : ι, DifferentiableAt ℝ (g j) x) :
    HasGradientAt (smoothedGroupL21Reg g ε) (smoothedRegGrad g ε x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
  exact hasFDerivAt_smoothedGroupL21Reg hε hg

/-- **Chapter 4, Equation `(eq:h1-h2)`**: Lipschitz bound
`‖h_ε(u) - h_ε(v)‖ ≤ (2 / ε) ‖u - v‖` for `smoothedUnitVec ε` (`ε > 0`). -/
theorem norm_smoothedUnitVec_sub_le [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε : ℝ} (hε : 0 < ε) (u v : F) :
    ‖smoothedUnitVec ε u - smoothedUnitVec ε v‖ ≤ (2 / ε) * ‖u - v‖ := by
  rw [smoothedUnitVec_def, smoothedUnitVec_def]
  set s₁ := Optimization.smoothedNorm (ε ^ 2) u
  set s₂ := Optimization.smoothedNorm (ε ^ 2) v
  have hs₁ : 0 < s₁ := Optimization.smoothedNorm_pos (sq_pos_of_pos hε) u
  have hs₂ : 0 < s₂ := Optimization.smoothedNorm_pos (sq_pos_of_pos hε) v
  have hinv_le : s₂⁻¹ ≤ ε⁻¹ := inv_anti₀ hε (by linarith [smoothedNorm_sub_nonneg hε.le v])
  have hdiff_s : |s₂ - s₁| ≤ ‖u - v‖ := by
    rw [abs_sub_comm]; exact Optimization.abs_smoothedNorm_sub_le (sq_nonneg ε) u v
  have h1 : ‖(s₁⁻¹ - s₂⁻¹) • u‖ ≤ (1 / ε) * ‖u - v‖ := by
    rw [show s₁⁻¹ - s₂⁻¹ = (s₂ - s₁) / (s₁ * s₂) by field_simp [hs₁.ne', hs₂.ne'],
      norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hs₁ hs₂),
      show |s₂ - s₁| / (s₁ * s₂) * ‖u‖ = (‖u‖ / s₁) * (|s₂ - s₁| * s₂⁻¹) by
        field_simp [hs₁.ne', hs₂.ne']]
    calc (‖u‖ / s₁) * (|s₂ - s₁| * s₂⁻¹)
        ≤ 1 * (‖u - v‖ * ε⁻¹) := mul_le_mul ((div_le_one hs₁).mpr (norm_le_smoothedNorm ε u))
          (mul_le_mul hdiff_s hinv_le (inv_nonneg.mpr hs₂.le) (norm_nonneg _))
          (by positivity) zero_le_one
      _ = (1 / ε) * ‖u - v‖ := by ring
  have h2 : ‖s₂⁻¹ • (u - v)‖ ≤ (1 / ε) * ‖u - v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs₂.le)]
    calc s₂⁻¹ * ‖u - v‖ ≤ ε⁻¹ * ‖u - v‖ := mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
      _ = (1 / ε) * ‖u - v‖ := by ring
  rw [show s₁⁻¹ • u - s₂⁻¹ • v = (s₁⁻¹ - s₂⁻¹) • u + s₂⁻¹ • (u - v) by
    rw [sub_smul, smul_sub]; abel]
  calc ‖(s₁⁻¹ - s₂⁻¹) • u + s₂⁻¹ • (u - v)‖
      ≤ ‖(s₁⁻¹ - s₂⁻¹) • u‖ + ‖s₂⁻¹ • (u - v)‖ := norm_add_le _ _
    _ ≤ (1 / ε) * ‖u - v‖ + (1 / ε) * ‖u - v‖ := add_le_add h1 h2
    _ = (2 / ε) * ‖u - v‖ := by ring

/-- **Chapter 4, Lemma 2 (`r_lips`)**: `smoothedGroupL21Reg g ε` has Lipschitz gradient with
constant `|ι| * (Lg + 2 * M ^ 2 / ε)`. -/
theorem hasLipschitzGrad_smoothedGroupL21Reg
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {g : ι → E → F} {ε Lg M : ℝ} (hε : 0 < ε) (hLg : 0 ≤ Lg) (hM : 0 ≤ M)
    (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (hg_lip : ∀ j x y, ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ Lg * ‖x - y‖)
    (hg_bd : ∀ j x, ‖fderiv ℝ (g j) x‖ ≤ M) :
    TauCeti.HasLipschitzGrad ((Fintype.card ι : ℝ) * (Lg + 2 * M ^ 2 / ε))
      (smoothedGroupL21Reg g ε) (smoothedRegGrad g ε) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by positivity, fun x ↦ hasFDerivAt_smoothedGroupL21Reg hε fun j ↦ hg_diff j x,
    fun x y ↦ ?_⟩
  rw [smoothedRegGrad_def, smoothedRegGrad_def, ← Finset.sum_sub_distrib]
  have hterm : ∀ j : ι,
      ‖(fderiv ℝ (g j) x).adjoint (smoothedUnitVec ε (g j x)) -
        (fderiv ℝ (g j) y).adjoint (smoothedUnitVec ε (g j y))‖ ≤
        (Lg + 2 * M ^ 2 / ε) * ‖x - y‖ := fun j ↦ by
    have hsplit : (fderiv ℝ (g j) x).adjoint (smoothedUnitVec ε (g j x)) -
        (fderiv ℝ (g j) y).adjoint (smoothedUnitVec ε (g j y)) =
        (fderiv ℝ (g j) x - fderiv ℝ (g j) y).adjoint (smoothedUnitVec ε (g j x)) +
          (fderiv ℝ (g j) y).adjoint (smoothedUnitVec ε (g j x) - smoothedUnitVec ε (g j y)) := by
      rw [map_sub, sub_apply, map_sub]; abel
    have h1 : ‖(fderiv ℝ (g j) x - fderiv ℝ (g j) y).adjoint (smoothedUnitVec ε (g j x))‖ ≤
        Lg * ‖x - y‖ := by
      calc _ ≤ ‖(fderiv ℝ (g j) x - fderiv ℝ (g j) y).adjoint‖ * ‖smoothedUnitVec ε (g j x)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ * ‖smoothedUnitVec ε (g j x)‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ (Lg * ‖x - y‖) * 1 := mul_le_mul (hg_lip j x y)
            (norm_smoothedUnitVec_le_one hε _) (norm_nonneg _) (by positivity)
        _ = Lg * ‖x - y‖ := mul_one _
    have hmvt : ‖g j x - g j y‖ ≤ M * ‖x - y‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hg_diff j z)
        (fun z _ ↦ hg_bd j z) convex_univ (mem_univ y) (mem_univ x)
    have h2 : ‖(fderiv ℝ (g j) y).adjoint (smoothedUnitVec ε (g j x) -
        smoothedUnitVec ε (g j y))‖ ≤ (2 * M ^ 2 / ε) * ‖x - y‖ := by
      calc _ ≤ ‖(fderiv ℝ (g j) y).adjoint‖ *
              ‖smoothedUnitVec ε (g j x) - smoothedUnitVec ε (g j y)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (g j) y‖ * ‖smoothedUnitVec ε (g j x) - smoothedUnitVec ε (g j y)‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ M * ((2 / ε) * (M * ‖x - y‖)) := mul_le_mul (hg_bd j y)
            ((norm_smoothedUnitVec_sub_le hε _ _).trans
              (mul_le_mul_of_nonneg_left hmvt (by positivity)))
            (norm_nonneg _) hM
        _ = (2 * M ^ 2 / ε) * ‖x - y‖ := by ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  calc ‖∑ j : ι, ((fderiv ℝ (g j) x).adjoint (smoothedUnitVec ε (g j x)) -
          (fderiv ℝ (g j) y).adjoint (smoothedUnitVec ε (g j y)))‖
      ≤ ∑ j : ι, ‖(fderiv ℝ (g j) x).adjoint (smoothedUnitVec ε (g j x)) -
          (fderiv ℝ (g j) y).adjoint (smoothedUnitVec ε (g j y))‖ := norm_sum_le _ _
    _ ≤ ∑ _j : ι, (Lg + 2 * M ^ 2 / ε) * ‖x - y‖ := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (Fintype.card ι : ℝ) * (Lg + 2 * M ^ 2 / ε) * ‖x - y‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- Lipschitz gradient bound for the smoothed LOA objective `φ_ε = f + κ * r_ε` (`κ ≥ 0`). -/
theorem hasLipschitzGrad_loaSmoothedObjective
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F} {Lf κ ε Lg M : ℝ}
    (hf : TauCeti.HasLipschitzGrad Lf f gradf) (hκ : 0 ≤ κ)
    (hε : 0 < ε) (hLg : 0 ≤ Lg) (hM : 0 ≤ M)
    (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (hg_lip : ∀ j x y, ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ Lg * ‖x - y‖)
    (hg_bd : ∀ j x, ‖fderiv ℝ (g j) x‖ ≤ M) :
    TauCeti.HasLipschitzGrad (Lf + κ * (Fintype.card ι : ℝ) * (Lg + 2 * M ^ 2 / ε))
      (loaSmoothedObjective f g κ ε) (loaSmoothedGrad gradf g κ ε) := by
  have hr := hasLipschitzGrad_smoothedGroupL21Reg hε hLg hM hg_diff hg_lip hg_bd
  have hLf : 0 ≤ Lf := hf.nonneg
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [show loaSmoothedObjective f g κ ε = fun z ↦ f z + κ * smoothedGroupL21Reg g ε z from
      funext (loaSmoothedObjective_def f g κ ε), loaSmoothedGrad_def, map_add, map_smul]
    exact (hf.hasFDerivAt x).add ((hr.hasFDerivAt x).const_mul κ)
  · rw [loaSmoothedGrad_def, loaSmoothedGrad_def,
      show gradf x + κ • smoothedRegGrad g ε x - (gradf y + κ • smoothedRegGrad g ε y) =
        (gradf x - gradf y) + κ • (smoothedRegGrad g ε x - smoothedRegGrad g ε y) by
        rw [smul_sub]; abel]
    calc _ ≤ ‖gradf x - gradf y‖ + κ * ‖smoothedRegGrad g ε x - smoothedRegGrad g ε y‖ := by
          simpa [norm_smul, Real.norm_of_nonneg hκ] using
            norm_add_le (gradf x - gradf y) (κ • (smoothedRegGrad g ε x - smoothedRegGrad g ε y))
      _ ≤ Lf * ‖x - y‖ + κ * ((Fintype.card ι : ℝ) * (Lg + 2 * M ^ 2 / ε) * ‖x - y‖) :=
          add_le_add (hf.lipschitz x y) (mul_le_mul_of_nonneg_left (hr.lipschitz x y) hκ)
      _ = (Lf + κ * (Fintype.card ι : ℝ) * (Lg + 2 * M ^ 2 / ε)) * ‖x - y‖ := by ring

/-- Lipschitz gradient bound for `loaSmoothedObjective` when `0 ≤ κ ≤ 1` (e.g. `κ = sigmoid ω`),
matching `L_ε = L_f + m (L_g + 2 M^2 / ε)` in Chapter 4. -/
theorem hasLipschitzGrad_loaSmoothedObjective_of_le_one
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F} {Lf κ ε Lg M : ℝ}
    (hf : TauCeti.HasLipschitzGrad Lf f gradf) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : 0 < ε) (hLg : 0 ≤ Lg) (hM : 0 ≤ M)
    (hg_diff : ∀ j : ι, Differentiable ℝ (g j))
    (hg_lip : ∀ j x y, ‖fderiv ℝ (g j) x - fderiv ℝ (g j) y‖ ≤ Lg * ‖x - y‖)
    (hg_bd : ∀ j x, ‖fderiv ℝ (g j) x‖ ≤ M) :
    TauCeti.HasLipschitzGrad (Lf + (Fintype.card ι : ℝ) * (Lg + 2 * M ^ 2 / ε))
      (loaSmoothedObjective f g κ ε) (loaSmoothedGrad gradf g κ ε) := by
  refine (hasLipschitzGrad_loaSmoothedObjective hf hκ0 hε hLg hM hg_diff hg_lip hg_bd).mono ?_
  have hnonneg : 0 ≤ (Fintype.card ι : ℝ) * (Lg + 2 * M ^ 2 / ε) := by positivity
  nlinarith

end SmoothedSmoothness

section SmoothingToClarke

private theorem tendsto_smoothedUnitVec_of_ne_zero {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : ℕ → F} {v₀ : F} {eps : ℕ → ℝ}
    (hv : Tendsto v atTop (𝓝 v₀)) (hv₀ : ‖v₀‖ ≠ 0)
    (heps : Tendsto eps atTop (𝓝 0)) :
    Tendsto (fun p ↦ smoothedUnitVec (eps p) (v p)) atTop (𝓝 ((‖v₀‖)⁻¹ • v₀)) := by
  have hsq : Tendsto (fun p ↦ Optimization.smoothedNorm (eps p ^ 2) (v p)) atTop (𝓝 ‖v₀‖) := by
    have h2 : Tendsto (fun p ↦ Real.sqrt (eps p ^ 2 + ‖v p‖ ^ 2)) atTop
        (𝓝 (Real.sqrt (0 ^ 2 + ‖v₀‖ ^ 2))) :=
      (Real.continuous_sqrt.tendsto (0 ^ 2 + ‖v₀‖ ^ 2)).comp ((heps.pow 2).add (hv.norm.pow 2))
    simpa [Optimization.smoothedNorm_def, Real.sqrt_sq (norm_nonneg v₀)] using h2
  simpa [smoothedUnitVec_def] using (hsq.inv₀ hv₀).smul hv

private theorem tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {a : ι → ℕ → ℝ}
    (ha : ∀ j ∈ s, Tendsto (a j) atTop (𝓝 0)) :
    Tendsto (fun p ↦ ∑ j ∈ s, a j p) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b t hb ih =>
    simpa [Finset.sum_insert hb] using
      (ha b (Finset.mem_insert_self b t)).add (ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))

variable {ι E F : Type*} [Fintype ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Smoothing-to-Clarke distance convergence** (shared by Chapter 4 Theorem 4.1 and Chapter 5
Theorem 5.1): if `u_p → xhat` and `ε_p → 0⁺`, then
`infDist (∇ φ_{ε_p}(u_p)) (∂ φ(xhat)) → 0`. -/
theorem tendsto_infDist_clarkeGradSubdiff_loaObjective
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F} {κ : ℝ} {xhat : E}
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (hgradf_cont : ContinuousAt gradf xhat)
    (hg_diff : ∀ j z, DifferentiableAt ℝ (g j) z)
    (hg_fderiv_cont : ∀ j, ContinuousAt (fderiv ℝ (g j)) xhat)
    {u : ℕ → E} {eps : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 xhat))
    (heps_pos : ∀ p, 0 < eps p)
    (heps_zero : Tendsto eps atTop (𝓝 0)) :
    Tendsto
      (fun p ↦ Metric.infDist (loaSmoothedGrad gradf g κ (eps p) (u p))
        (VariationalAnalysis.clarkeGradSubdiff (loaObjective f g κ) xhat))
      atTop (𝓝 0) := by
  classical
  have hf_strict : HasStrictFDerivAt f (innerSL ℝ (gradf xhat)) xhat :=
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (Filter.Eventually.of_forall hf)
      ((innerSL ℝ).continuous.continuousAt.comp hgradf_cont)
  have hg_strict : ∀ j : ι, HasStrictFDerivAt (g j) (fderiv ℝ (g j) xhat) xhat := fun j ↦
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (Filter.Eventually.of_forall fun z ↦ (hg_diff j z).hasFDerivAt) (hg_fderiv_cont j)
  let I₀ : Finset ι := Finset.univ.filter (fun j ↦ ‖g j xhat‖ = 0)
  let I₁ : Finset ι := Finset.univ.filter (fun j ↦ ‖g j xhat‖ ≠ 0)
  let w : ℕ → ι → F := fun p j ↦ smoothedUnitVec (eps p) (g j (u p))
  let ξ : ℕ → E := fun p ↦ gradf xhat +
    κ • (∑ j ∈ I₀, (fderiv ℝ (g j) xhat).adjoint (w p j) +
      ∑ j ∈ I₁, (fderiv ℝ (g j) xhat).adjoint ((‖g j xhat‖)⁻¹ • g j xhat))
  have hξ_mem : ∀ p, ξ p ∈ VariationalAnalysis.clarkeGradSubdiff (loaObjective f g κ) xhat := by
    intro p
    rw [clarkeGradSubdiff_loaObjective hf_strict hg_strict,
      clarkeGradSubdiff_groupL21Reg_eq_ball hg_strict]
    exact ⟨_, ⟨w p, fun j _ ↦ norm_smoothedUnitVec_le_one (heps_pos p) _, rfl⟩, rfl⟩
  let term0 : ι → ℕ → E := fun j p ↦ (fderiv ℝ (g j) (u p) - fderiv ℝ (g j) xhat).adjoint (w p j)
  let term1 : ι → ℕ → E := fun j p ↦
    (fderiv ℝ (g j) (u p)).adjoint (w p j) -
      (fderiv ℝ (g j) xhat).adjoint ((‖g j xhat‖)⁻¹ • g j xhat)
  have hgrad_lim : Tendsto (fun p ↦ ‖gradf (u p) - gradf xhat‖) atTop (𝓝 0) := by
    simpa [sub_self, norm_zero] using
      ((hgradf_cont.tendsto.comp hu).sub (tendsto_const_nhds (x := gradf xhat))).norm
  have hI₀_lim : ∀ j ∈ I₀, Tendsto (fun p ↦ ‖term0 j p‖) atTop (𝓝 0) := fun j _ ↦ by
    have hfd : Tendsto (fun p ↦ ‖fderiv ℝ (g j) (u p) - fderiv ℝ (g j) xhat‖) atTop (𝓝 0) := by
      simpa [sub_self, norm_zero] using (((hg_fderiv_cont j).tendsto.comp hu).sub
        (tendsto_const_nhds (x := fderiv ℝ (g j) xhat))).norm
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hfd
    calc ‖term0 j p‖
        ≤ ‖(fderiv ℝ (g j) (u p) - fderiv ℝ (g j) xhat).adjoint‖ * ‖w p j‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (g j) (u p) - fderiv ℝ (g j) xhat‖ * ‖w p j‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ ‖fderiv ℝ (g j) (u p) - fderiv ℝ (g j) xhat‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_smoothedUnitVec_le_one (heps_pos p) _) (norm_nonneg _)
      _ = ‖fderiv ℝ (g j) (u p) - fderiv ℝ (g j) xhat‖ := mul_one _
  have hI₁_lim : ∀ j ∈ I₁, Tendsto (fun p ↦ ‖term1 j p‖) atTop (𝓝 0) := fun j hj ↦ by
    have hunit := tendsto_smoothedUnitVec_of_ne_zero
      (((hg_diff j xhat).continuousAt.tendsto).comp hu) (Finset.mem_filter.mp hj).2 heps_zero
    have hunit_zero : Tendsto (fun p ↦ ‖w p j - (‖g j xhat‖)⁻¹ • g j xhat‖) atTop (𝓝 0) := by
      simpa [w, sub_self, norm_zero] using
        (hunit.sub (tendsto_const_nhds (x := (‖g j xhat‖)⁻¹ • g j xhat))).norm
    have hfd : Tendsto (fun p ↦ ‖fderiv ℝ (g j) (u p) - fderiv ℝ (g j) xhat‖) atTop (𝓝 0) := by
      simpa [sub_self, norm_zero] using (((hg_fderiv_cont j).tendsto.comp hu).sub
        (tendsto_const_nhds (x := fderiv ℝ (g j) xhat))).norm
    have hlim : Tendsto (fun p ↦ ‖fderiv ℝ (g j) (u p) - fderiv ℝ (g j) xhat‖ +
        ‖fderiv ℝ (g j) xhat‖ * ‖w p j - (‖g j xhat‖)⁻¹ • g j xhat‖) atTop (𝓝 0) := by
      simpa using hfd.add ((tendsto_const_nhds (x := ‖fderiv ℝ (g j) xhat‖)).mul hunit_zero)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hlim
    have hsplit : term1 j p = (fderiv ℝ (g j) (u p) - fderiv ℝ (g j) xhat).adjoint (w p j) +
        (fderiv ℝ (g j) xhat).adjoint (w p j - (‖g j xhat‖)⁻¹ • g j xhat) := by
      simp only [term1, map_sub, sub_apply]; abel
    rw [hsplit]
    have ha : ‖(fderiv ℝ (g j) (u p) - fderiv ℝ (g j) xhat).adjoint (w p j)‖ ≤
        ‖fderiv ℝ (g j) (u p) - fderiv ℝ (g j) xhat‖ := by
      calc _ ≤ ‖(fderiv ℝ (g j) (u p) - fderiv ℝ (g j) xhat).adjoint‖ * ‖w p j‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (g j) (u p) - fderiv ℝ (g j) xhat‖ * ‖w p j‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ ‖fderiv ℝ (g j) (u p) - fderiv ℝ (g j) xhat‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_smoothedUnitVec_le_one (heps_pos p) _) (norm_nonneg _)
        _ = ‖fderiv ℝ (g j) (u p) - fderiv ℝ (g j) xhat‖ := mul_one _
    have hb : ‖(fderiv ℝ (g j) xhat).adjoint (w p j - (‖g j xhat‖)⁻¹ • g j xhat)‖ ≤
        ‖fderiv ℝ (g j) xhat‖ * ‖w p j - (‖g j xhat‖)⁻¹ • g j xhat‖ := by
      calc _ ≤ ‖(fderiv ℝ (g j) xhat).adjoint‖ * ‖w p j - (‖g j xhat‖)⁻¹ • g j xhat‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (g j) xhat‖ * ‖w p j - (‖g j xhat‖)⁻¹ • g j xhat‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map]
    exact (norm_add_le _ _).trans (add_le_add ha hb)
  have hsum_lim : Tendsto
      (fun p ↦ ‖gradf (u p) - gradf xhat‖ +
        |κ| * (∑ j ∈ I₀, ‖term0 j p‖ + ∑ j ∈ I₁, ‖term1 j p‖)) atTop (𝓝 0) := by
    have h1 := tendsto_finset_sum_zero I₀ hI₀_lim
    have h2 := tendsto_finset_sum_zero I₁ hI₁_lim
    simpa using hgrad_lim.add ((tendsto_const_nhds (x := |κ|)).mul (h1.add h2))
  have hdiff_zero : Tendsto (fun p ↦ ‖loaSmoothedGrad gradf g κ (eps p) (u p) - ξ p‖)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hsum_lim
    have hdecomp : loaSmoothedGrad gradf g κ (eps p) (u p) - ξ p =
        (gradf (u p) - gradf xhat) + κ • (∑ j ∈ I₀, term0 j p + ∑ j ∈ I₁, term1 j p) := by
      rw [loaSmoothedGrad_def, smoothedRegGrad_def]
      dsimp only [ξ]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ ‖g j xhat‖ = 0)]
      have h0 : ∑ j ∈ I₀, (fderiv ℝ (g j) (u p)).adjoint (w p j) -
          ∑ j ∈ I₀, (fderiv ℝ (g j) xhat).adjoint (w p j) = ∑ j ∈ I₀, term0 j p := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [term0, map_sub, sub_apply]
      have h1 : ∑ j ∈ I₁, (fderiv ℝ (g j) (u p)).adjoint (w p j) -
          ∑ j ∈ I₁, (fderiv ℝ (g j) xhat).adjoint ((‖g j xhat‖)⁻¹ • g j xhat) =
          ∑ j ∈ I₁, term1 j p := (Finset.sum_sub_distrib _ _).symm
      rw [← h0, ← h1]
      simp only [I₀, I₁, w, smul_add, smul_sub]
      abel
    rw [hdecomp]
    calc ‖(gradf (u p) - gradf xhat) + κ • (∑ j ∈ I₀, term0 j p + ∑ j ∈ I₁, term1 j p)‖
        ≤ ‖gradf (u p) - gradf xhat‖ +
            ‖κ • (∑ j ∈ I₀, term0 j p + ∑ j ∈ I₁, term1 j p)‖ := norm_add_le _ _
      _ = ‖gradf (u p) - gradf xhat‖ +
            |κ| * ‖∑ j ∈ I₀, term0 j p + ∑ j ∈ I₁, term1 j p‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖gradf (u p) - gradf xhat‖ +
            |κ| * (∑ j ∈ I₀, ‖term0 j p‖ + ∑ j ∈ I₁, ‖term1 j p‖) := by
          gcongr
          exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
  refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun p ↦ ?_) hdiff_zero
  simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (hξ_mem p)

/-- **Clarke stationarity limit theorem** (shared by Chapter 4 Theorem 4.1 and Chapter 5
Theorem 5.1): if `u_p → xhat`, `ε_p → 0⁺`, and `∇ φ_{ε_p}(u_p) → 0`, then
`0 ∈ ∂ φ(xhat)`. -/
theorem zero_mem_clarkeGradSubdiff_of_tendsto_loaSmoothedGrad
    {f : E → ℝ} {gradf : E → E} {g : ι → E → F} {κ : ℝ} {xhat : E}
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (hgradf_cont : ContinuousAt gradf xhat)
    (hg_diff : ∀ j z, DifferentiableAt ℝ (g j) z)
    (hg_fderiv_cont : ∀ j, ContinuousAt (fderiv ℝ (g j)) xhat)
    {u : ℕ → E} {eps : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 xhat))
    (heps_pos : ∀ p, 0 < eps p)
    (heps_zero : Tendsto eps atTop (𝓝 0))
    (hgrad_zero : Tendsto (fun p ↦ loaSmoothedGrad gradf g κ (eps p) (u p)) atTop (𝓝 0)) :
    (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff (loaObjective f g κ) xhat := by
  classical
  let S : Set E := VariationalAnalysis.clarkeGradSubdiff (loaObjective f g κ) xhat
  have h1 := tendsto_infDist_clarkeGradSubdiff_loaObjective (κ := κ)
    hf hgradf_cont hg_diff hg_fderiv_cont hu heps_pos heps_zero
  have h2 : Tendsto (fun p ↦ Metric.infDist (loaSmoothedGrad gradf g κ (eps p) (u p)) S)
      atTop (𝓝 (Metric.infDist (0 : E) S)) :=
    ((Metric.continuous_infDist_pt S).tendsto (0 : E)).comp hgrad_zero
  have hinf0 : Metric.infDist (0 : E) S = 0 := tendsto_nhds_unique h2 h1
  have hS_closed : IsClosed S := VariationalAnalysis.isClosed_clarkeGradSubdiff _ _
  have hf_strict : HasStrictFDerivAt f (innerSL ℝ (gradf xhat)) xhat :=
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (Filter.Eventually.of_forall hf)
      ((innerSL ℝ).continuous.continuousAt.comp hgradf_cont)
  have hg_strict : ∀ j : ι, HasStrictFDerivAt (g j) (fderiv ℝ (g j) xhat) xhat := fun j ↦
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (Filter.Eventually.of_forall fun z ↦ (hg_diff j z).hasFDerivAt) (hg_fderiv_cont j)
  have hS_ne : S.Nonempty := by
    refine ⟨gradf xhat + κ • (∑ j ∈ Finset.univ.filter (fun j ↦ ‖g j xhat‖ = 0),
        (fderiv ℝ (g j) xhat).adjoint (0 : F) +
      ∑ j ∈ Finset.univ.filter (fun j ↦ ‖g j xhat‖ ≠ 0),
        (fderiv ℝ (g j) xhat).adjoint ((‖g j xhat‖)⁻¹ • g j xhat)), ?_⟩
    dsimp only [S]
    rw [clarkeGradSubdiff_loaObjective hf_strict hg_strict,
      clarkeGradSubdiff_groupL21Reg_eq_ball hg_strict]
    exact ⟨_, ⟨fun _ ↦ 0, fun _ _ ↦ by simp, rfl⟩, rfl⟩
  exact (hS_closed.mem_iff_infDist_zero hS_ne).mpr hinf0

end SmoothingToClarke

end Papers.arxiv_2303_01515
