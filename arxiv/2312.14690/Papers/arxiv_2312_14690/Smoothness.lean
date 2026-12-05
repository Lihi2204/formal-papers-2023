module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youcheng Niu, Jinming Xu, Ying Sun, Yan
   Huang, Li Chai, "Distributed Stochastic Bilevel Optimization: Improved Complexity and
   Heterogeneity Analysis", arXiv:2312.14690, https://arxiv.org/abs/2312.14690. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14690.Problem

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smoothness, Boundedness, Implicit Differentiation, and Hypergradient Heterogeneity

This module establishes the first- and second-order regularity properties of the personalized inner
solutions `θ_i^*(x)`, Hessian-inverse-vector products `v_i^*(x)`, local hypergradients `∇Φ_i(x)`,
and global outer objective `Φ(x) = (1 / m) ∑ i, f_i(x, θ_i^*(x))` under Assumptions 2–4
(`AssOutlevel`, `AssInnerlevel`, `AssHeterogeneity`).

## Main results

* `pr_boundness`: uniform bound `‖v_i^*(x)‖ ≤ M = Cfθ / μg` (`Proposition 2`).
* `thetaStar_lipschitz`, `innerHessInvVec_lipschitz`, `vStar_lipschitz`,
  `surrogateHypergrad_lipschitz`, `localHypergrad_lipschitz`, `globalHypergrad_lipschitz`,
  `pr_smooth`: exact Lipschitz estimates for all bilevel quantities (`Proposition 1`).
* `hasFDerivAt_localObjective`, `hasFDerivAt_globalObjective`, `hasLipschitzGrad_globalObjective`:
  implicit function chain rule establishing that `globalHypergrad hg` is the exact gradient of
  `globalObjective f g` and satisfies `HasLipschitzGrad LPhi`.
* `le_hyper_heterogeneity`: explicit decomposition of global hypergradient heterogeneity into outer
  heterogeneity `bfSq` and inner optimum heterogeneity `bgSq` (`Lemma 1`).
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2312_14690

/-! ### Boundedness of `v_i^*(x)` (`Proposition 2`) -/

section Boundedness

/-- Uniform boundedness property (`Proposition 2`): for every agent `i` and outer parameter `x`,
`‖v_i^*(x)‖ ≤ M = Cfθ / μg`. -/
theorem pr_boundness {m n p : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    ‖vStar (f := f) hIn i x‖ ≤ boundM Cfθ μg := by
  rw [vStar_def, innerHessInvVec_def, boundM_def, div_eq_inv_mul]
  have hInv := norm_innerHessInv_le hIn i x (thetaStar g i x)
  have hGrad : ‖outerGradTheta f i x (thetaStar g i x)‖ ≤ Cfθ :=
    hOut.2.2.2.2 i x (thetaStar g i x) fun η' ↦ thetaStar_isMin hIn i x (mem_univ η')
  calc ‖innerHessInv hIn i x (thetaStar g i x) (outerGradTheta f i x (thetaStar g i x))‖
      ≤ ‖innerHessInv hIn i x (thetaStar g i x)‖ *
          ‖outerGradTheta f i x (thetaStar g i x)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ μg⁻¹ * Cfθ :=
        mul_le_mul hInv hGrad (norm_nonneg _) (inv_nonneg.2 hIn.1.1.le)

end Boundedness

/-! ### Partial mixed-derivative calculus and Lipschitz continuity (`Proposition 1`) -/

section Smoothness

private lemma contDiff_mixedPart {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) :
    ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
      fderiv ℝ (Function.uncurry (g i)) q) :=
  (contDiff_succ_iff_fderiv.1 (hIn.2.1 i)).2.2

private lemma hasFDerivAt_gradient_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} {x : E} (h : DifferentiableAt ℝ φ x) :
    HasFDerivAt φ (innerSL ℝ (gradient φ x)) x := by
  have hf := h.hasFDerivAt
  have heq : innerSL ℝ (gradient φ x) = fderiv ℝ φ x := by
    ext y
    change ⟪gradient φ x, y⟫_ℝ = fderiv ℝ φ x y
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rwa [heq]

/-- Total Fréchet differentiability of `(x, θ) ↦ ∇_θ g_i(x, θ)` with explicit partial derivative
decomposition `D_x(∇_θ g_i)(x, θ) dx + ∇_{θθ}^2 g_i(x, θ) dθ`. -/
theorem hasFDerivAt_innerGradTheta_prod {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦ innerGradTheta g i q.1 q.2)
      ((fderiv ℝ (fun z ↦ innerGradTheta g i z θ) x).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))) +
        (innerHessThetaTheta g i x θ).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))))
      (x, θ) := by
  let inr : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) :=
    ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))
  let dual := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).symm.toContinuousLinearMap
  have hDF : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry (g i))) (x, θ) :=
    (contDiff_mixedPart hIn i).differentiable one_ne_zero (x, θ)
  have hComp : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
        (fderiv ℝ (Function.uncurry (g i)) q).comp inr) (x, θ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin p))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) ℝ).flip inr |>.differentiableAt.comp
      (x, θ) hDF
  have hFull : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦ innerGradTheta g i q.1 q.2)
      (x, θ) := by
    have heq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
        innerGradTheta g i q.1 q.2) =
        fun q ↦ dual ((fderiv ℝ (Function.uncurry (g i)) q).comp inr) := by
      ext q j
      have h1 : innerGradTheta g i q.1 q.2 =
          dual ((fderiv ℝ (Function.uncurry (g i)) q).comp inr) := by
        rw [innerGradTheta_def, gradient]
        have hf : HasFDerivAt (fun η ↦ g i q.1 η)
            ((fderiv ℝ (Function.uncurry (g i)) q).comp inr) q.2 := by
          have hq : HasFDerivAt (Function.uncurry (g i))
              (fderiv ℝ (Function.uncurry (g i)) q) (q.1, q.2) :=
            ((hIn.2.1 i).differentiable (by decide) q).hasFDerivAt
          have hinj : HasFDerivAt (fun η ↦ (q.1, η)) inr q.2 :=
            (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
          exact hq.comp q.2 hinj
        rw [hf.fderiv]
        rfl
      exact congrArg (fun z : EuclideanSpace ℝ (Fin p) ↦ z.ofLp j) h1
    rw [heq]
    exact dual.differentiableAt.comp (x, θ) hComp
  have hF := hFull.hasFDerivAt
  have hDF_eq : fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
      innerGradTheta g i q.1 q.2) (x, θ) =
      ((fderiv ℝ (fun z ↦ innerGradTheta g i z θ) x).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))) +
      (innerHessThetaTheta g i x θ).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p)))) := by
    refine ContinuousLinearMap.ext fun ⟨vx, vθ⟩ ↦ ?_
    have hfx : (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
        innerGradTheta g i q.1 q.2) (x, θ)) (vx, 0) =
        (fderiv ℝ (fun z ↦ innerGradTheta g i z θ) x) vx := by
      have hpath1 : HasFDerivAt (fun z ↦ (z, θ))
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const θ x)
      have hf1 := (hF.comp x hpath1).fderiv
      change fderiv ℝ (fun z ↦ innerGradTheta g i z θ) x =
        (fderiv ℝ (fun q ↦ innerGradTheta g i q.1 q.2) (x, θ)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))) at hf1
      rw [hf1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    have hfθ : (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
        innerGradTheta g i q.1 q.2) (x, θ)) (0, vθ) = innerHessThetaTheta g i x θ vθ := by
      have hpath2 : HasFDerivAt (fun η ↦ (x, η)) inr θ :=
        (hasFDerivAt_const x θ).prodMk (hasFDerivAt_id θ)
      have hf2 := (innerGradTheta_hasFDerivAt hIn i x θ).fderiv.symm.trans (hF.comp θ hpath2).fderiv
      rw [hf2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    have hsplit : (vx, vθ) = (vx, (0 : EuclideanSpace ℝ (Fin p))) + (0, vθ) := by ext <;> simp
    conv_lhs => rw [hsplit, map_add, hfx, hfθ]
    simp
  rw [hDF_eq] at hF
  exact hF

/-- Lipschitz continuity of `x ↦ ∇_θ g_i(x, θ)` with constant `Cgxθ`. -/
theorem norm_innerGradTheta_sub_left_le {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x x' : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    ‖innerGradTheta g i x θ - innerGradTheta g i x' θ‖ ≤ Cgxθ * ‖x - x'‖ := by
  refine convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z ↦ innerGradTheta g i z θ)
    (f' := fun z ↦ fderiv ℝ (fun w ↦ innerGradTheta g i w θ) z)
    (fun z _ ↦ ?_) (fun z _ ↦ ?_) (mem_univ x') (mem_univ x)
  · have hpath : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ (w, θ))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))) z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const θ z)
    have hcomp_deriv : ((fderiv ℝ (fun w ↦ innerGradTheta g i w θ) z).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))) +
        (innerHessThetaTheta g i z θ).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p)))).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))) =
        fderiv ℝ (fun w ↦ innerGradTheta g i w θ) z := by
      ext w j
      simp
    have hderiv := (hasFDerivAt_innerGradTheta_prod hIn i z θ).comp z hpath
    rw [hcomp_deriv] at hderiv
    exact hderiv.hasFDerivWithinAt
  · have hadj : ‖fderiv ℝ (fun w ↦ innerGradTheta g i w θ) z‖ =
        ‖innerHessXTheta g i z θ‖ := by
      rw [innerHessXTheta_def]
      exact (LinearIsometryEquiv.norm_map
        (ContinuousLinearMap.adjoint (𝕜 := ℝ)
          (E := EuclideanSpace ℝ (Fin n)) (F := EuclideanSpace ℝ (Fin p))) _).symm
    rw [hadj]
    exact hIn.2.2.2.2.2.2 i z θ

/-- Error-to-gradient curvature bound: `‖θ - θ_i^*(x)‖ ≤ μg⁻¹ * ‖∇_θ g_i(x, θ)‖`. -/
theorem norm_sub_thetaStar_le_norm_innerGradTheta {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) :
    ‖θ - thetaStar g i x‖ ≤ μg⁻¹ * ‖innerGradTheta g i x θ‖ := by
  by_cases hzero : θ - thetaStar g i x = 0
  · rw [hzero, norm_zero]
    positivity [inv_nonneg.2 hIn.1.1.le]
  · have hpos : 0 < ‖θ - thetaStar g i x‖ := norm_pos_iff.2 hzero
    have hdiff : Differentiable ℝ (fun η ↦ g i x η) :=
      (contDiff_inner hIn i x).differentiable (by decide)
    have h1 := (hIn.2.2.1 i x).add_inner_add_half_le_of_hasFDerivAt
      (hasFDerivAt_gradient_of_differentiableAt (hdiff (thetaStar g i x))) θ
    have h2 := (hIn.2.2.1 i x).add_inner_add_half_le_of_hasFDerivAt
      (hasFDerivAt_gradient_of_differentiableAt (hdiff θ)) (thetaStar g i x)
    have hopt : gradient (fun η ↦ g i x η) (thetaStar g i x) = 0 :=
      innerGradTheta_thetaStar_eq_zero hIn i x
    rw [hopt, inner_zero_left, add_zero] at h1
    have hsub : thetaStar g i x - θ = -(θ - thetaStar g i x) := by abel
    rw [hsub, norm_neg, inner_neg_right] at h2
    have hquad : μg * ‖θ - thetaStar g i x‖ ^ 2 ≤
        ⟪innerGradTheta g i x θ, θ - thetaStar g i x⟫_ℝ := by
      rw [innerGradTheta_def]
      linarith
    have hcs := real_inner_le_norm (innerGradTheta g i x θ) (θ - thetaStar g i x)
    have hmul : (μg * ‖θ - thetaStar g i x‖) * ‖θ - thetaStar g i x‖ ≤
        ‖innerGradTheta g i x θ‖ * ‖θ - thetaStar g i x‖ := by nlinarith
    have hle : μg * ‖θ - thetaStar g i x‖ ≤ ‖innerGradTheta g i x θ‖ :=
      le_of_mul_le_mul_right hmul hpos
    rw [← div_eq_inv_mul, le_div_iff₀ hIn.1.1]
    linarith

/-- Lipschitz continuity of inner-level minimizers (`Proposition 1`):
`‖θ_i^*(x) - θ_i^*(x')‖ ≤ LThetaStar * ‖x - x'‖`. -/
theorem thetaStar_lipschitz {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x x' : EuclideanSpace ℝ (Fin n)) :
    ‖thetaStar g i x - thetaStar g i x'‖ ≤ LThetaStar Cgxθ μg * ‖x - x'‖ := by
  have h1 := norm_sub_thetaStar_le_norm_innerGradTheta hIn i x' (thetaStar g i x)
  have h0 : innerGradTheta g i x (thetaStar g i x) = 0 :=
    innerGradTheta_thetaStar_eq_zero hIn i x
  have h2 := norm_innerGradTheta_sub_left_le hIn i x' x (thetaStar g i x)
  rw [h0, sub_zero] at h2
  rw [norm_sub_rev x' x] at h2
  rw [lThetaStar_def, div_eq_inv_mul, mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hIn.1.1.le))

/-- Lipschitz continuity of inverse Hessian operators:
`‖[∇_{θθ}^2 g_i(x, θ)]⁻¹ - [∇_{θθ}^2 g_i(x', θ')]⁻¹‖ ≤ Lgθθ / μg^2 * (‖x - x'‖ + ‖θ - θ'‖)`. -/
theorem innerHessInv_lipschitz {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p))
    (x' : EuclideanSpace ℝ (Fin n)) (θ' : EuclideanSpace ℝ (Fin p)) :
    ‖innerHessInv hIn i x θ - innerHessInv hIn i x' θ'‖ ≤
      (Lgθθ / μg ^ 2) * (‖x - x'‖ + ‖θ - θ'‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [hIn.1.1.le, hIn.1.2.2.2.1.le])
    fun u ↦ ?_
  have hid : (innerHessInv hIn i x θ - innerHessInv hIn i x' θ') u =
      innerHessInv hIn i x θ
        ((innerHessThetaTheta g i x' θ' - innerHessThetaTheta g i x θ)
          (innerHessInv hIn i x' θ' u)) := by
    simp only [sub_apply, map_sub, innerHessInv_innerHessThetaTheta_apply,
      innerHessThetaTheta_innerHessInv_apply]
  rw [hid]
  have hInv1 := norm_innerHessInv_le hIn i x θ
  have hInv2 := norm_innerHessInv_le hIn i x' θ'
  have hLip := innerHessThetaTheta_sub_le_add hIn i x' θ' x θ
  rw [norm_sub_rev x' x, norm_sub_rev θ' θ] at hLip
  calc ‖innerHessInv hIn i x θ
        ((innerHessThetaTheta g i x' θ' - innerHessThetaTheta g i x θ)
          (innerHessInv hIn i x' θ' u))‖
      ≤ ‖innerHessInv hIn i x θ‖ *
          ‖(innerHessThetaTheta g i x' θ' - innerHessThetaTheta g i x θ)
            (innerHessInv hIn i x' θ' u)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ μg⁻¹ * (‖innerHessThetaTheta g i x' θ' - innerHessThetaTheta g i x θ‖ *
          ‖innerHessInv hIn i x' θ' u‖) := by
        refine mul_le_mul hInv1 (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          (inv_nonneg.2 hIn.1.1.le)
    _ ≤ μg⁻¹ * ((Lgθθ * (‖x - x'‖ + ‖θ - θ'‖)) * (μg⁻¹ * ‖u‖)) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul hLip (ContinuousLinearMap.le_opNorm _ _ |>.trans
            (mul_le_mul_of_nonneg_right hInv2 (norm_nonneg u)))
            (norm_nonneg _) (by positivity [hIn.1.2.2.2.1.le]))
          (inv_nonneg.2 hIn.1.1.le)
    _ = ((Lgθθ / μg ^ 2) * (‖x - x'‖ + ‖θ - θ'‖)) * ‖u‖ := by
        ring

/-- Joint Lipschitz bound for `v_i(x, θ) - v_i(x', θ')` whenever `‖v_i(x', θ')‖ ≤ M`. -/
theorem innerHessInvVec_sub_le_of_norm_le {m n p : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) {x x' : EuclideanSpace ℝ (Fin n)} {θ θ' : EuclideanSpace ℝ (Fin p)}
    (hv' : ‖innerHessInvVec (f := f) hIn i x' θ'‖ ≤ boundM Cfθ μg) :
    ‖innerHessInvVec (f := f) hIn i x θ - innerHessInvVec (f := f) hIn i x' θ'‖ ≤
      Lv Lfθ Cfθ Lgθθ μg * (‖x - x'‖ + ‖θ - θ'‖) := by
  have hid : innerHessInvVec (f := f) hIn i x θ - innerHessInvVec (f := f) hIn i x' θ' =
      innerHessInv hIn i x θ (outerGradTheta f i x θ - outerGradTheta f i x' θ') +
        innerHessInv hIn i x θ
          ((innerHessThetaTheta g i x' θ' - innerHessThetaTheta g i x θ)
            (innerHessInvVec (f := f) hIn i x' θ')) := by
    have hrew : innerHessInvVec (f := f) hIn i x' θ' =
        innerHessInv hIn i x θ
          (innerHessThetaTheta g i x θ (innerHessInvVec (f := f) hIn i x' θ')) :=
      (innerHessInv_innerHessThetaTheta_apply hIn i x θ _).symm
    conv_lhs =>
      rhs
      rw [hrew]
    simp only [innerHessInvVec_def, ← map_sub, ← map_add, sub_apply,
      innerHessThetaTheta_innerHessInv_apply]
    congr 1
    abel
  rw [hid]
  have hInv := norm_innerHessInv_le hIn i x θ
  have hGf := outerGradTheta_sub_le_add hOut i x θ x' θ'
  have hHg := innerHessThetaTheta_sub_le_add hIn i x' θ' x θ
  rw [norm_sub_rev x' x, norm_sub_rev θ' θ] at hHg
  have h1 : ‖innerHessInv hIn i x θ (outerGradTheta f i x θ - outerGradTheta f i x' θ')‖ ≤
      (Lfθ / μg) * (‖x - x'‖ + ‖θ - θ'‖) := by
    calc ‖innerHessInv hIn i x θ (outerGradTheta f i x θ - outerGradTheta f i x' θ')‖
        ≤ ‖innerHessInv hIn i x θ‖ * ‖outerGradTheta f i x θ - outerGradTheta f i x' θ'‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ μg⁻¹ * (Lfθ * (‖x - x'‖ + ‖θ - θ'‖)) :=
          mul_le_mul hInv hGf (norm_nonneg _) (inv_nonneg.2 hIn.1.1.le)
      _ = (Lfθ / μg) * (‖x - x'‖ + ‖θ - θ'‖) := by ring
  have h2 : ‖innerHessInv hIn i x θ
        ((innerHessThetaTheta g i x' θ' - innerHessThetaTheta g i x θ)
          (innerHessInvVec (f := f) hIn i x' θ'))‖ ≤
      (Cfθ * Lgθθ / μg ^ 2) * (‖x - x'‖ + ‖θ - θ'‖) := by
    calc ‖innerHessInv hIn i x θ
          ((innerHessThetaTheta g i x' θ' - innerHessThetaTheta g i x θ)
            (innerHessInvVec (f := f) hIn i x' θ'))‖
        ≤ ‖innerHessInv hIn i x θ‖ *
            (‖innerHessThetaTheta g i x' θ' - innerHessThetaTheta g i x θ‖ *
              ‖innerHessInvVec (f := f) hIn i x' θ'‖) :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ ≤ μg⁻¹ * ((Lgθθ * (‖x - x'‖ + ‖θ - θ'‖)) * boundM Cfθ μg) :=
          mul_le_mul hInv (mul_le_mul hHg hv' (norm_nonneg _) (by positivity [hIn.1.2.2.2.1.le]))
            (by positivity) (inv_nonneg.2 hIn.1.1.le)
      _ = (Cfθ * Lgθθ / μg ^ 2) * (‖x - x'‖ + ‖θ - θ'‖) := by
          rw [boundM_def]
          ring
  rw [lv_def]
  linarith [norm_add_le
    (innerHessInv hIn i x θ (outerGradTheta f i x θ - outerGradTheta f i x' θ'))
    (innerHessInv hIn i x θ
      ((innerHessThetaTheta g i x' θ' - innerHessThetaTheta g i x θ)
        (innerHessInvVec (f := f) hIn i x' θ')))]

/-- Lipschitz continuity of `v_i` evaluated along inner solutions (`Proposition 1`). -/
theorem innerHessInvVec_thetaStar_lipschitz {m n p : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x x' : EuclideanSpace ℝ (Fin n)) :
    ‖innerHessInvVec (f := f) hIn i x (thetaStar g i x) -
        innerHessInvVec (f := f) hIn i x' (thetaStar g i x')‖ ≤
      Lv Lfθ Cfθ Lgθθ μg * (‖x - x'‖ + ‖thetaStar g i x - thetaStar g i x'‖) :=
  innerHessInvVec_sub_le_of_norm_le hOut hIn i (pr_boundness hOut hIn i x')

/-- Lipschitz continuity of `v_i^*` (`Proposition 1`):
`‖v_i^*(x) - v_i^*(x')‖ ≤ LvStar * ‖x - x'‖`. -/
theorem vStar_lipschitz {m n p : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x x' : EuclideanSpace ℝ (Fin n)) :
    ‖vStar (f := f) hIn i x - vStar (f := f) hIn i x'‖ ≤
      LvStar Lfθ Cfθ Lgθθ Cgxθ μg * ‖x - x'‖ := by
  have hv := innerHessInvVec_thetaStar_lipschitz hOut hIn i x x'
  have hθ := thetaStar_lipschitz hIn i x x'
  have hLv0 : 0 ≤ Lv Lfθ Cfθ Lgθθ μg := by
    rw [lv_def]
    positivity [hOut.1.2.1.le, hOut.1.2.2.le, hIn.1.1.le, hIn.1.2.2.2.1.le]
  rw [vStar_def, vStar_def, lvStar_def]
  nlinarith

/-- Joint Lipschitz bound for surrogate hypergradient `∇̄ f_i(x, θ) - ∇̄ f_i(x', θ')` whenever
`‖v_i(x', θ')‖ ≤ M`. -/
theorem surrogateHypergrad_sub_le_of_norm_le {m n p : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) {x x' : EuclideanSpace ℝ (Fin n)} {θ θ' : EuclideanSpace ℝ (Fin p)}
    (hv' : ‖innerHessInvVec (f := f) hIn i x' θ'‖ ≤ boundM Cfθ μg) :
    ‖surrogateHypergrad (f := f) hIn i x θ - surrogateHypergrad (f := f) hIn i x' θ'‖ ≤
      Lf Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg * (‖x - x'‖ + ‖θ - θ'‖) := by
  have hid : surrogateHypergrad (f := f) hIn i x θ - surrogateHypergrad (f := f) hIn i x' θ' =
      (outerGradX f i x θ - outerGradX f i x' θ') -
        (innerHessXTheta g i x θ
            (innerHessInvVec (f := f) hIn i x θ - innerHessInvVec (f := f) hIn i x' θ') +
          (innerHessXTheta g i x θ - innerHessXTheta g i x' θ')
            (innerHessInvVec (f := f) hIn i x' θ')) := by
    simp only [surrogateHypergrad_def, map_sub, sub_apply]
    abel
  rw [hid]
  have h1 := outerGradX_sub_le_add hOut i x θ x' θ'
  have h2 : ‖innerHessXTheta g i x θ
      (innerHessInvVec (f := f) hIn i x θ - innerHessInvVec (f := f) hIn i x' θ')‖ ≤
      (Cgxθ * Lv Lfθ Cfθ Lgθθ μg) * (‖x - x'‖ + ‖θ - θ'‖) := by
    calc ‖innerHessXTheta g i x θ
          (innerHessInvVec (f := f) hIn i x θ - innerHessInvVec (f := f) hIn i x' θ')‖
        ≤ ‖innerHessXTheta g i x θ‖ *
            ‖innerHessInvVec (f := f) hIn i x θ - innerHessInvVec (f := f) hIn i x' θ'‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ Cgxθ * (Lv Lfθ Cfθ Lgθθ μg * (‖x - x'‖ + ‖θ - θ'‖)) :=
          mul_le_mul (hIn.2.2.2.2.2.2 i x θ) (innerHessInvVec_sub_le_of_norm_le hOut hIn i hv')
            (norm_nonneg _) hIn.1.2.2.2.2.le
      _ = (Cgxθ * Lv Lfθ Cfθ Lgθθ μg) * (‖x - x'‖ + ‖θ - θ'‖) := by ring
  have h3 : ‖(innerHessXTheta g i x θ - innerHessXTheta g i x' θ')
      (innerHessInvVec (f := f) hIn i x' θ')‖ ≤
      (Cfθ * Lgxθ / μg) * (‖x - x'‖ + ‖θ - θ'‖) := by
    calc ‖(innerHessXTheta g i x θ - innerHessXTheta g i x' θ')
          (innerHessInvVec (f := f) hIn i x' θ')‖
        ≤ ‖innerHessXTheta g i x θ - innerHessXTheta g i x' θ'‖ *
            ‖innerHessInvVec (f := f) hIn i x' θ'‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (Lgxθ * (‖x - x'‖ + ‖θ - θ'‖)) * boundM Cfθ μg :=
          mul_le_mul (innerHessXTheta_sub_le_add hIn i x θ x' θ') hv' (norm_nonneg _)
            (by positivity [hIn.1.2.2.1.le])
      _ = (Cfθ * Lgxθ / μg) * (‖x - x'‖ + ‖θ - θ'‖) := by
          rw [boundM_def]
          ring
  have hsub_tri := norm_sub_le (outerGradX f i x θ - outerGradX f i x' θ')
    (innerHessXTheta g i x θ
        (innerHessInvVec (f := f) hIn i x θ - innerHessInvVec (f := f) hIn i x' θ') +
      (innerHessXTheta g i x θ - innerHessXTheta g i x' θ')
        (innerHessInvVec (f := f) hIn i x' θ'))
  have hadd_tri := norm_add_le
    (innerHessXTheta g i x θ
        (innerHessInvVec (f := f) hIn i x θ - innerHessInvVec (f := f) hIn i x' θ'))
    ((innerHessXTheta g i x θ - innerHessXTheta g i x' θ')
        (innerHessInvVec (f := f) hIn i x' θ'))
  rw [lf_def]
  linarith

/-- Smoothness property of surrogate hypergradient along inner solutions (`Proposition 1`). -/
theorem surrogateHypergrad_thetaStar_lipschitz {m n p : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x x' : EuclideanSpace ℝ (Fin n)) :
    ‖surrogateHypergrad (f := f) hIn i x (thetaStar g i x) -
        surrogateHypergrad (f := f) hIn i x' (thetaStar g i x')‖ ≤
      Lf Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg *
        (‖x - x'‖ + ‖thetaStar g i x - thetaStar g i x'‖) :=
  surrogateHypergrad_sub_le_of_norm_le hOut hIn i (pr_boundness hOut hIn i x')

/-- Lipschitz continuity of local hypergradients (`Proposition 1`):
`‖∇Φ_i(x) - ∇Φ_i(x')‖ ≤ LPhi * ‖x - x'‖`. -/
theorem localHypergrad_lipschitz {m n p : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x x' : EuclideanSpace ℝ (Fin n)) :
    ‖localHypergrad (f := f) hIn i x - localHypergrad (f := f) hIn i x'‖ ≤
      LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg * ‖x - x'‖ := by
  have hs := surrogateHypergrad_thetaStar_lipschitz hOut hIn i x x'
  have hθ := thetaStar_lipschitz hIn i x x'
  have hLf0 : 0 ≤ Lf Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg := by
    rw [lf_def, lv_def]
    positivity [hOut.1.1.le, hOut.1.2.1.le, hOut.1.2.2.le, hIn.1.1.le, hIn.1.2.2.1.le,
      hIn.1.2.2.2.1.le, hIn.1.2.2.2.2.le]
  rw [localHypergrad_def, localHypergrad_def, lPhi_def]
  nlinarith

/-- Lipschitz continuity of the global hypergradient (`Proposition 1`):
`‖∇Φ(x) - ∇Φ(x')‖ ≤ LPhi * ‖x - x'‖`. -/
theorem globalHypergrad_lipschitz {m n p : ℕ} (hm : 0 < m)
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (x x' : EuclideanSpace ℝ (Fin n)) :
    ‖globalHypergrad (f := f) hIn x - globalHypergrad (f := f) hIn x'‖ ≤
      LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg * ‖x - x'‖ := by
  rw [globalHypergrad_def, globalHypergrad_def, nodeAvg_def, nodeAvg_def, ← smul_sub,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg m))]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  calc (m : ℝ)⁻¹ * ‖∑ i : Fin m, (localHypergrad (f := f) hIn i x -
        localHypergrad (f := f) hIn i x')‖
      ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖localHypergrad (f := f) hIn i x -
          localHypergrad (f := f) hIn i x'‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 (Nat.cast_nonneg m))
    _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg * ‖x - x'‖ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ localHypergrad_lipschitz hOut hIn i x x')
          (inv_nonneg.2 (Nat.cast_nonneg m))
    _ = LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg * ‖x - x'‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hm0, one_mul]

/-- Complete bundle of all five smoothness estimates in `Proposition 1`. -/
theorem pr_smooth {m n p : ℕ} (hm : 0 < m)
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (x x' : EuclideanSpace ℝ (Fin n)) :
    (∀ i, ‖thetaStar g i x - thetaStar g i x'‖ ≤ LThetaStar Cgxθ μg * ‖x - x'‖) ∧
    (∀ i, ‖innerHessInvVec (f := f) hIn i x (thetaStar g i x) -
        innerHessInvVec (f := f) hIn i x' (thetaStar g i x')‖ ≤
      Lv Lfθ Cfθ Lgθθ μg * (‖x - x'‖ + ‖thetaStar g i x - thetaStar g i x'‖)) ∧
    (∀ i, ‖vStar (f := f) hIn i x - vStar (f := f) hIn i x'‖ ≤
      LvStar Lfθ Cfθ Lgθθ Cgxθ μg * ‖x - x'‖) ∧
    (∀ i, ‖surrogateHypergrad (f := f) hIn i x (thetaStar g i x) -
        surrogateHypergrad (f := f) hIn i x' (thetaStar g i x')‖ ≤
      Lf Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg *
        (‖x - x'‖ + ‖thetaStar g i x - thetaStar g i x'‖)) ∧
    ‖globalHypergrad (f := f) hIn x - globalHypergrad (f := f) hIn x'‖ ≤
      LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg * ‖x - x'‖ :=
  ⟨fun i ↦ thetaStar_lipschitz hIn i x x',
   fun i ↦ innerHessInvVec_thetaStar_lipschitz hOut hIn i x x',
   fun i ↦ vStar_lipschitz hOut hIn i x x',
   fun i ↦ surrogateHypergrad_thetaStar_lipschitz hOut hIn i x x',
   globalHypergrad_lipschitz hm hOut hIn x x'⟩

end Smoothness

/-! ### Implicit function theorem for `θ_i^*(x)` and `HasLipschitzGrad` of `Φ(x)` -/

section ImplicitDifferentiation

/-- Fréchet derivative of the inner-level solution map `x ↦ θ_i^*(x)` at `x`:
`D θ_i^*(x) = -[∇_{θθ}^2 g_i(x, θ_i^*(x))]⁻¹ ∘ D_x(∇_θ g_i)(x, θ_i^*(x))`. -/
theorem hasFDerivAt_thetaStar {m n p : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (thetaStar g i)
      (-(innerHessInv hIn i x (thetaStar g i x)).comp
        (fderiv ℝ (fun z ↦ innerGradTheta g i z (thetaStar g i x)) x))
      x := by
  let θx := thetaStar g i x
  let J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    fderiv ℝ (fun z ↦ innerGradTheta g i z θx) x
  let Hinv : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    innerHessInv hIn i x θx
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p) := -Hinv.comp J
  let F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
    fun q ↦ innerGradTheta g i q.1 q.2
  let DF : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    J.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))) +
      (innerHessThetaTheta g i x θx).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p)))
  have hF : HasFDerivAt F DF (x, θx) := hasFDerivAt_innerGradTheta_prod hIn i x θx
  have hFlim := hasFDerivAt_iff_tendsto.1 hF
  rw [Metric.tendsto_nhds_nhds] at hFlim
  rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
  intro ε hε
  have hL0 : 0 ≤ LThetaStar Cgxθ μg :=
    div_nonneg hIn.1.2.2.2.2.le hIn.1.1.le
  let c : ℝ := 1 + LThetaStar Cgxθ μg
  have hcpos : 0 < c := by linarith
  let ε' : ℝ := (ε / 2) * (μg / c)
  have hε' : 0 < ε' := by positivity [hIn.1.1]
  obtain ⟨δ, hδpos, hball⟩ := hFlim ε' hε'
  refine ⟨δ / c, by positivity, fun x' hx' ↦ ?_⟩
  rw [dist_eq_norm] at hx'
  rw [dist_zero_right]
  by_cases hxeq : x' = x
  · subst hxeq
    simpa using hε
  · have hxpos : 0 < ‖x' - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hxeq)
    have hθlip := thetaStar_lipschitz hIn i x' x
    have hpair_dist : dist (x', thetaStar g i x') (x, θx) < δ := by
      have hmax : ‖(x', thetaStar g i x') - (x, θx)‖ ≤ c * ‖x' - x‖ := by
        rw [Prod.norm_def]
        simp only [Prod.fst_sub, Prod.snd_sub]
        refine max_le (by nlinarith [norm_nonneg (x' - x), hL0])
          (by nlinarith [norm_nonneg (x' - x), hL0])
      rw [dist_eq_norm]
      calc ‖(x', thetaStar g i x') - (x, θx)‖
          ≤ c * ‖x' - x‖ := hmax
        _ < c * (δ / c) := mul_lt_mul_of_pos_left hx' hcpos
        _ = δ := mul_div_cancel₀ δ hcpos.ne'
    have hrem : ‖-(F (x', thetaStar g i x') - F (x, θx) -
          DF (x' - x, thetaStar g i x' - θx))‖ ≤
        ε' * ‖(x' - x, thetaStar g i x' - θx)‖ := by
      rcases eq_or_ne (x', thetaStar g i x') (x, θx) with hpeq | hpne
      · exact False.elim (hxeq (congrArg Prod.fst hpeq))
      · have hppos : 0 < ‖(x', thetaStar g i x') - (x, θx)‖ :=
          norm_pos_iff.2 (sub_ne_zero.2 hpne)
        have hlt := hball hpair_dist
        rw [dist_zero_right, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hppos.le),
          norm_norm, ← div_eq_inv_mul, div_lt_iff₀ hppos] at hlt
        rw [norm_neg]
        exact hlt.le
    have hF0 : F (x', thetaStar g i x') - F (x, θx) = 0 := by
      simp [F, θx, innerGradTheta_thetaStar_eq_zero hIn]
    have hdiff_id : thetaStar g i x' - θx - A (x' - x) =
        Hinv (-(F (x', thetaStar g i x') - F (x, θx) -
          DF (x' - x, thetaStar g i x' - θx))) := by
      rw [hF0, zero_sub, neg_neg]
      simp only [A, DF, neg_apply, ContinuousLinearMap.comp_apply,
        add_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', map_add]
      dsimp only [Hinv]
      rw [innerHessInv_innerHessThetaTheta_apply]
      abel
    have hpair_norm : ‖(x' - x, thetaStar g i x' - θx)‖ ≤ c * ‖x' - x‖ := by
      rw [Prod.norm_def]
      refine max_le (by nlinarith [norm_nonneg (x' - x), hL0])
        (by nlinarith [norm_nonneg (x' - x), hL0])
    have hInv := norm_innerHessInv_le hIn i x θx
    have hbound : ‖thetaStar g i x' - θx - A (x' - x)‖ ≤ (ε / 2) * ‖x' - x‖ := by
      rw [hdiff_id]
      calc ‖Hinv (-(F (x', thetaStar g i x') - F (x, θx) -
            DF (x' - x, thetaStar g i x' - θx)))‖
          ≤ ‖Hinv‖ * ‖-(F (x', thetaStar g i x') - F (x, θx) -
              DF (x' - x, thetaStar g i x' - θx))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ μg⁻¹ * (ε' * (c * ‖x' - x‖)) :=
            mul_le_mul hInv (hrem.trans (mul_le_mul_of_nonneg_left hpair_norm hε'.le))
              (norm_nonneg _) (inv_nonneg.2 hIn.1.1.le)
        _ = (ε / 2) * ‖x' - x‖ := by
            simp only [ε']
            field_simp [hIn.1.1.ne', hcpos.ne']
    change ‖‖x' - x‖⁻¹ * ‖thetaStar g i x' - θx - A (x' - x)‖‖ < ε
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hxpos.le), norm_norm, ← div_eq_inv_mul,
      div_lt_iff₀ hxpos]
    nlinarith

/-- Fréchet differentiability of the local outer objective `Φ_i(x) = f_i(x, θ_i^*(x))` with exact
hypergradient `∇Φ_i(x) = ∇_x f_i(x, θ_i^*(x)) - ∇_{xθ}^2 g_i(x, θ_i^*(x)) v_i^*(x)`. -/
theorem hasFDerivAt_localObjective {m n p : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (localObjective f g i) (innerSL ℝ (localHypergrad (f := f) hIn i x)) x := by
  let θx := thetaStar g i x
  let J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    fderiv ℝ (fun z ↦ innerGradTheta g i z θx) x
  let Hinv : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    innerHessInv hIn i x θx
  have hθ := hasFDerivAt_thetaStar hIn i x
  have hfFull : HasFDerivAt (Function.uncurry (f i))
      (fderiv ℝ (Function.uncurry (f i)) (x, θx)) (x, θx) :=
    (hOut.2.1 i (x, θx)).hasFDerivAt
  have hComp := hfFull.comp x ((hasFDerivAt_id x).prodMk hθ)
  have hDeriv_eq : (fderiv ℝ (Function.uncurry (f i)) (x, θx)).comp
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod (-Hinv.comp J)) =
      innerSL ℝ (localHypergrad (f := f) hIn i x) := by
    refine ContinuousLinearMap.ext fun h ↦ ?_
    have hfx : (fderiv ℝ (Function.uncurry (f i)) (x, θx)) (h, 0) =
        ⟪outerGradX f i x θx, h⟫_ℝ := by
      have hpath1 : HasFDerivAt (fun z ↦ (z, θx))
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const θx x)
      have hf1 := (hfFull.comp x hpath1).fderiv
      change fderiv ℝ (fun z ↦ f i z θx) x =
        (fderiv ℝ (Function.uncurry (f i)) (x, θx)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))) at hf1
      rw [outerGradX_def, gradient, InnerProductSpace.toDual_symm_apply, hf1,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    have hfθ : ∀ v : EuclideanSpace ℝ (Fin p),
        (fderiv ℝ (Function.uncurry (f i)) (x, θx)) (0, v) = ⟪outerGradTheta f i x θx, v⟫_ℝ := by
      intro v
      have hpath2 : HasFDerivAt (fun η ↦ (x, η))
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))) θx :=
        (hasFDerivAt_const x θx).prodMk (hasFDerivAt_id θx)
      have hf2 := (hfFull.comp θx hpath2).fderiv
      change fderiv ℝ (fun η ↦ f i x η) θx =
        (fderiv ℝ (Function.uncurry (f i)) (x, θx)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))) at hf2
      rw [outerGradTheta_def, gradient, InnerProductSpace.toDual_symm_apply, hf2,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    have hsplit :
        (h, ((-Hinv.comp J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p))) h) =
          (h, (0 : EuclideanSpace ℝ (Fin p))) + (0, -Hinv (J h)) := by
      ext <;> simp
    have hsa : ⟪outerGradTheta f i x θx, Hinv (J h)⟫_ℝ = ⟪Hinv (outerGradTheta f i x θx), J h⟫_ℝ :=
      ((innerHessInv_isSelfAdjoint hIn i x θx).isSymmetric _ _).symm
    have hadj : ⟪Hinv (outerGradTheta f i x θx), J h⟫_ℝ =
        ⟪J.adjoint (Hinv (outerGradTheta f i x θx)), h⟫_ℝ := by
      simpa [real_inner_comm] using
        (ContinuousLinearMap.adjoint_inner_right J h (Hinv (outerGradTheta f i x θx))).symm
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply]
    rw [hsplit, map_add, hfx, hfθ, inner_neg_right, hsa, hadj]
    dsimp only [θx, J, Hinv]
    simp only [localHypergrad_def, surrogateHypergrad_def, innerHessInvVec_def,
      innerHessXTheta_def, inner_sub_left]
    ring
  rw [hDeriv_eq] at hComp
  exact hComp

/-- Global outer objective `Φ(x) = (1 / m) ∑ i, f_i(x, θ_i^*(x))` has `LPhi`-Lipschitz gradient
equal to `globalHypergrad hg x`. -/
theorem hasLipschitzGrad_globalObjective {m n p : ℕ} (hm : 0 < m)
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ) :
    TauCeti.HasLipschitzGrad (LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg)
      (globalObjective f g) (globalHypergrad (f := f) hIn) := by
  have hLf0 : 0 ≤ Lf Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg := by
    rw [lf_def, lv_def]
    positivity [hOut.1.1.le, hOut.1.2.1.le, hOut.1.2.2.le, hIn.1.1.le, hIn.1.2.2.1.le,
      hIn.1.2.2.2.1.le, hIn.1.2.2.2.2.le]
  have hLPhi0 : 0 ≤ LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg := by
    rw [lPhi_def, lThetaStar_def]
    positivity [hIn.1.2.2.2.2.le, hIn.1.1.le]
  refine ⟨hLPhi0, fun x ↦ ?_, fun x x' ↦ globalHypergrad_lipschitz hm hOut hIn x x'⟩
  have hsum : HasFDerivAt (fun z ↦ ∑ i : Fin m, localObjective f g i z)
      (∑ i : Fin m, innerSL ℝ (localHypergrad (f := f) hIn i x)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_localObjective hOut hIn i x
  have hsmul : HasFDerivAt (globalObjective f g)
      ((m : ℝ)⁻¹ • ∑ i : Fin m, innerSL ℝ (localHypergrad (f := f) hIn i x)) x :=
    hsum.const_smul (m : ℝ)⁻¹
  convert hsmul using 1
  ext h
  simp [globalHypergrad_def, nodeAvg_def, sum_apply]

/-- Smooth quadratic descent inequality for the global objective `Φ`:
`Φ(x') ≤ Φ(x) + ⟪∇Φ(x), x' - x⟫_ℝ + (LPhi / 2) * ‖x' - x‖^2`. -/
theorem globalObjective_descent {m n p : ℕ} (hm : 0 < m)
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (x x' : EuclideanSpace ℝ (Fin n)) :
    globalObjective f g x' ≤ globalObjective f g x +
      ⟪globalHypergrad (f := f) hIn x, x' - x⟫_ℝ +
      LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg / 2 * ‖x' - x‖ ^ 2 :=
  (hasLipschitzGrad_globalObjective hm hOut hIn).apply_le_add_inner_add_div_norm_sq x x'

end ImplicitDifferentiation

/-! ### Cross-node hypergradient heterogeneity decomposition (`Lemma 1`) -/

section Heterogeneity

private lemma norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have h2 : (‖a‖ + ‖b‖) ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  exact h1.trans h2

private lemma norm_sum5_sq_le {E : Type*} [NormedAddCommGroup E] (u₁ u₂ u₃ u₄ u₅ : E) :
    ‖u₁ + u₂ + u₃ + u₄ + u₅‖ ^ 2 ≤
      4 * ‖u₁‖ ^ 2 + 8 * ‖u₂‖ ^ 2 + 4 * ‖u₃‖ ^ 2 + 8 * ‖u₄‖ ^ 2 + 8 * ‖u₅‖ ^ 2 := by
  have heq : u₁ + u₂ + u₃ + u₄ + u₅ = (u₁ + u₃) + (u₂ + (u₄ + u₅)) := by abel
  rw [heq]
  have h1 := norm_add_sq_le_two (u₁ + u₃) (u₂ + (u₄ + u₅))
  have h2 := norm_add_sq_le_two u₁ u₃
  have h3 := norm_add_sq_le_two u₂ (u₄ + u₅)
  have h4 := norm_add_sq_le_two u₄ u₅
  have hnonneg : 0 ≤ ‖u₂‖ ^ 2 := sq_nonneg _
  linarith

/-- Pairwise inner-solution distance bound across nodes:
`(1 / m) ∑ i, ∑ j, ‖θ_j^*(x) - θ_i^*(x)‖^2 ≤ bgSq / μg^2`. -/
theorem avg_sum_norm_thetaStar_sub_sq_le {m n p : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ bfSq bgSq : ℝ}
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ) (hHet : AssHeterogeneity f g bfSq bgSq)
    (x : EuclideanSpace ℝ (Fin n)) :
    (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, ‖thetaStar g j x - thetaStar g i x‖ ^ 2 ≤
      bgSq / μg ^ 2 := by
  have hterm : ∀ i j : Fin m, ‖thetaStar g j x - thetaStar g i x‖ ^ 2 ≤
      (μg ^ 2)⁻¹ * ‖innerGradTheta g i x (thetaStar g j x) -
        innerGradTheta g j x (thetaStar g j x)‖ ^ 2 := by
    intro i j
    have hgrad := norm_sub_thetaStar_le_norm_innerGradTheta hIn i x (thetaStar g j x)
    rw [innerGradTheta_thetaStar_eq_zero hIn j x, sub_zero]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hgrad 2
    rw [mul_pow, inv_pow] at hsq
    exact hsq
  have hhet := hHet.2.2.2.1 x (fun j ↦ thetaStar g j x)
    fun j η' ↦ thetaStar_isMin hIn j x (mem_univ η')
  calc (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, ‖thetaStar g j x - thetaStar g i x‖ ^ 2
      ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, (μg ^ 2)⁻¹ *
          ‖innerGradTheta g i x (thetaStar g j x) -
            innerGradTheta g j x (thetaStar g j x)‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j)
          (inv_nonneg.2 (Nat.cast_nonneg m))
    _ = (μg ^ 2)⁻¹ * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m,
          ‖innerGradTheta g i x (thetaStar g j x) -
            innerGradTheta g j x (thetaStar g j x)‖ ^ 2) := by
        simp only [← Finset.mul_sum]
        ring
    _ ≤ (μg ^ 2)⁻¹ * bgSq :=
        mul_le_mul_of_nonneg_left hhet (inv_nonneg.2 (sq_nonneg μg))
    _ = bgSq / μg ^ 2 := by
        ring

/-- Bounded cross-node heterogeneity on global hypergradients (`Lemma 1`):
`∑ i, ‖∇Φ_i(x) - ∇Φ(x)‖^2 ≤ heterogeneityB2 μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ bfSq bgSq`. -/
theorem le_hyper_heterogeneity {m n p : ℕ} (hm : 0 < m)
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ bfSq bgSq : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hHet : AssHeterogeneity f g bfSq bgSq) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin m, ‖localHypergrad (f := f) hIn i x - globalHypergrad (f := f) hIn x‖ ^ 2 ≤
      heterogeneityB2 μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ bfSq bgSq := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let thetaBar : EuclideanSpace ℝ (Fin p) := nodeAvg (fun j ↦ thetaStar g j x)
  let T : Fin m → EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun i ↦ -(innerHessXTheta g i x (thetaStar g i x)).comp
      (innerHessInv hIn i x (thetaStar g i x))
  let TBar : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n) := nodeAvg T
  let vAvg : EuclideanSpace ℝ (Fin p) :=
    nodeAvg (fun j ↦ outerGradTheta f j x (thetaStar g j x))
  let c : EuclideanSpace ℝ (Fin n) := globalOuterGradX f x thetaBar + TBar vAvg
  have hT_norm : ∀ i, ‖T i‖ ≤ Cgxθ / μg := by
    intro i
    have h1 := hIn.2.2.2.2.2.2 i x (thetaStar g i x)
    have h2 := norm_innerHessInv_le hIn i x (thetaStar g i x)
    calc ‖T i‖
        = ‖(innerHessXTheta g i x (thetaStar g i x)).comp
            (innerHessInv hIn i x (thetaStar g i x))‖ := norm_neg _
      _ ≤ ‖innerHessXTheta g i x (thetaStar g i x)‖ *
            ‖innerHessInv hIn i x (thetaStar g i x)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Cgxθ * μg⁻¹ :=
          mul_le_mul h1 h2 (norm_nonneg _) hIn.1.2.2.2.2.le
      _ = Cgxθ / μg := (div_eq_mul_inv Cgxθ μg).symm
  have hT_opSq : ∀ (i : Fin m) (u : EuclideanSpace ℝ (Fin p)),
      ‖T i u‖ ^ 2 ≤ (Cgxθ ^ 2 / μg ^ 2) * ‖u‖ ^ 2 := by
    intro i u
    have h1 : ‖T i u‖ ≤ (Cgxθ / μg) * ‖u‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hT_norm i) (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, div_pow] at hsq
    exact hsq
  have hT_diff : ∀ i j : Fin m, ‖T j - T i‖ ^ 2 ≤
      4 * (Cgxθ ^ 2 * Lgθθ ^ 2 / μg ^ 4 + Lgxθ ^ 2 / μg ^ 2) *
        ‖thetaStar g i x - thetaStar g j x‖ ^ 2 +
      4 * (Cgxθ ^ 2 / μg ^ 4) *
        ‖innerHessThetaTheta g i x (thetaStar g j x) -
          innerHessThetaTheta g j x (thetaStar g j x)‖ ^ 2 +
      4 * (1 / μg ^ 2) *
        ‖innerHessXTheta g i x (thetaStar g j x) -
          innerHessXTheta g j x (thetaStar g j x)‖ ^ 2 := by
    intro i j
    have hid : T j - T i =
        (innerHessXTheta g j x (thetaStar g j x)).comp
          (innerHessInv hIn i x (thetaStar g i x) -
            innerHessInv hIn j x (thetaStar g j x)) +
        (innerHessXTheta g i x (thetaStar g i x) - innerHessXTheta g j x (thetaStar g j x)).comp
          (innerHessInv hIn i x (thetaStar g i x)) := by
      ext v k
      simp only [T, sub_apply, add_apply, neg_apply, ContinuousLinearMap.comp_apply, map_sub]
      abel_nf
    have hInv1 := norm_innerHessInv_le hIn i x (thetaStar g i x)
    have hInv2 := norm_innerHessInv_le hIn j x (thetaStar g j x)
    have hJ := hIn.2.2.2.2.2.2 j x (thetaStar g j x)
    have hA : ‖(innerHessXTheta g j x (thetaStar g j x)).comp
        (innerHessInv hIn i x (thetaStar g i x) -
          innerHessInv hIn j x (thetaStar g j x))‖ ≤
        (Cgxθ / μg ^ 2) * ‖innerHessThetaTheta g i x (thetaStar g i x) -
          innerHessThetaTheta g j x (thetaStar g j x)‖ := by
      have hn : ‖innerHessInv hIn i x (thetaStar g i x) -
          innerHessInv hIn j x (thetaStar g j x)‖ ≤
          (μg ^ 2)⁻¹ * ‖innerHessThetaTheta g i x (thetaStar g i x) -
            innerHessThetaTheta g j x (thetaStar g j x)‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        have h : (innerHessInv hIn i x (thetaStar g i x) -
            innerHessInv hIn j x (thetaStar g j x)) v =
            innerHessInv hIn j x (thetaStar g j x)
              ((innerHessThetaTheta g j x (thetaStar g j x) -
                innerHessThetaTheta g i x (thetaStar g i x))
                (innerHessInv hIn i x (thetaStar g i x) v)) := by
          simp only [sub_apply, map_sub,
            innerHessInv_innerHessThetaTheta_apply, innerHessThetaTheta_innerHessInv_apply]
        have hnorm_symm : ‖innerHessThetaTheta g j x (thetaStar g j x) -
            innerHessThetaTheta g i x (thetaStar g i x)‖ =
            ‖innerHessThetaTheta g i x (thetaStar g i x) -
              innerHessThetaTheta g j x (thetaStar g j x)‖ :=
          norm_sub_rev _ _
        rw [h]
        calc ‖innerHessInv hIn j x (thetaStar g j x)
              ((innerHessThetaTheta g j x (thetaStar g j x) -
                innerHessThetaTheta g i x (thetaStar g i x))
                (innerHessInv hIn i x (thetaStar g i x) v))‖
            ≤ μg⁻¹ * (‖innerHessThetaTheta g j x (thetaStar g j x) -
                innerHessThetaTheta g i x (thetaStar g i x)‖ * (μg⁻¹ * ‖v‖)) :=
              (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul hInv2 ((ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
                    (mul_le_mul_of_nonneg_right hInv1 (norm_nonneg v))) (norm_nonneg _)))
                  (norm_nonneg _) (inv_nonneg.2 hIn.1.1.le))
          _ = ((μg ^ 2)⁻¹ * ‖innerHessThetaTheta g i x (thetaStar g i x) -
                innerHessThetaTheta g j x (thetaStar g j x)‖) * ‖v‖ := by
              rw [hnorm_symm]
              ring
      calc ‖(innerHessXTheta g j x (thetaStar g j x)).comp
            (innerHessInv hIn i x (thetaStar g i x) -
              innerHessInv hIn j x (thetaStar g j x))‖
          ≤ ‖innerHessXTheta g j x (thetaStar g j x)‖ *
              ‖innerHessInv hIn i x (thetaStar g i x) -
                innerHessInv hIn j x (thetaStar g j x)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ Cgxθ * ((μg ^ 2)⁻¹ * ‖innerHessThetaTheta g i x (thetaStar g i x) -
              innerHessThetaTheta g j x (thetaStar g j x)‖) :=
            mul_le_mul hJ hn (norm_nonneg _) hIn.1.2.2.2.2.le
        _ = (Cgxθ / μg ^ 2) * ‖innerHessThetaTheta g i x (thetaStar g i x) -
              innerHessThetaTheta g j x (thetaStar g j x)‖ := by ring
    have hB : ‖(innerHessXTheta g i x (thetaStar g i x) -
        innerHessXTheta g j x (thetaStar g j x)).comp
        (innerHessInv hIn i x (thetaStar g i x))‖ ≤
        μg⁻¹ * ‖innerHessXTheta g i x (thetaStar g i x) -
          innerHessXTheta g j x (thetaStar g j x)‖ := by
      calc ‖(innerHessXTheta g i x (thetaStar g i x) -
            innerHessXTheta g j x (thetaStar g j x)).comp
            (innerHessInv hIn i x (thetaStar g i x))‖
          ≤ ‖innerHessXTheta g i x (thetaStar g i x) -
              innerHessXTheta g j x (thetaStar g j x)‖ *
              ‖innerHessInv hIn i x (thetaStar g i x)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖innerHessXTheta g i x (thetaStar g i x) -
              innerHessXTheta g j x (thetaStar g j x)‖ * μg⁻¹ :=
            mul_le_mul_of_nonneg_left hInv1 (norm_nonneg _)
        _ = μg⁻¹ * ‖innerHessXTheta g i x (thetaStar g i x) -
              innerHessXTheta g j x (thetaStar g j x)‖ := by ring
    have hsum2 : ‖T j - T i‖ ^ 2 ≤
        2 * (Cgxθ ^ 2 / μg ^ 4) * ‖innerHessThetaTheta g i x (thetaStar g i x) -
          innerHessThetaTheta g j x (thetaStar g j x)‖ ^ 2 +
        2 * (1 / μg ^ 2) * ‖innerHessXTheta g i x (thetaStar g i x) -
          innerHessXTheta g j x (thetaStar g j x)‖ ^ 2 := by
      rw [hid]
      have hn := norm_add_sq_le_two
        ((innerHessXTheta g j x (thetaStar g j x)).comp
          (innerHessInv hIn i x (thetaStar g i x) -
            innerHessInv hIn j x (thetaStar g j x)))
        ((innerHessXTheta g i x (thetaStar g i x) -
          innerHessXTheta g j x (thetaStar g j x)).comp
          (innerHessInv hIn i x (thetaStar g i x)))
      have hA2 : ‖(innerHessXTheta g j x (thetaStar g j x)).comp
          (innerHessInv hIn i x (thetaStar g i x) -
            innerHessInv hIn j x (thetaStar g j x))‖ ^ 2 ≤
          (Cgxθ ^ 2 / μg ^ 4) * ‖innerHessThetaTheta g i x (thetaStar g i x) -
            innerHessThetaTheta g j x (thetaStar g j x)‖ ^ 2 := by
        calc _ ≤ ((Cgxθ / μg ^ 2) * ‖innerHessThetaTheta g i x (thetaStar g i x) -
              innerHessThetaTheta g j x (thetaStar g j x)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hA 2
          _ = _ := by ring
      have hB2 : ‖(innerHessXTheta g i x (thetaStar g i x) -
          innerHessXTheta g j x (thetaStar g j x)).comp
          (innerHessInv hIn i x (thetaStar g i x))‖ ^ 2 ≤
          (1 / μg ^ 2) * ‖innerHessXTheta g i x (thetaStar g i x) -
            innerHessXTheta g j x (thetaStar g j x)‖ ^ 2 := by
        calc _ ≤ (μg⁻¹ * ‖innerHessXTheta g i x (thetaStar g i x) -
              innerHessXTheta g j x (thetaStar g j x)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hB 2
          _ = _ := by ring
      linarith
    have hHg : ‖innerHessThetaTheta g i x (thetaStar g i x) -
        innerHessThetaTheta g j x (thetaStar g j x)‖ ^ 2 ≤
        2 * Lgθθ ^ 2 * ‖thetaStar g i x - thetaStar g j x‖ ^ 2 +
        2 * ‖innerHessThetaTheta g i x (thetaStar g j x) -
          innerHessThetaTheta g j x (thetaStar g j x)‖ ^ 2 := by
      have hsplit : innerHessThetaTheta g i x (thetaStar g i x) -
          innerHessThetaTheta g j x (thetaStar g j x) =
          (innerHessThetaTheta g i x (thetaStar g i x) -
            innerHessThetaTheta g i x (thetaStar g j x)) +
          (innerHessThetaTheta g i x (thetaStar g j x) -
            innerHessThetaTheta g j x (thetaStar g j x)) := by abel
      rw [hsplit]
      have h1 : ‖innerHessThetaTheta g i x (thetaStar g i x) -
          innerHessThetaTheta g i x (thetaStar g j x)‖ ≤
          Lgθθ * ‖thetaStar g i x - thetaStar g j x‖ := by
        simpa using innerHessThetaTheta_sub_le_add hIn i x (thetaStar g i x) x (thetaStar g j x)
      have h1sq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [norm_add_sq_le_two
        (innerHessThetaTheta g i x (thetaStar g i x) - innerHessThetaTheta g i x (thetaStar g j x))
        (innerHessThetaTheta g i x (thetaStar g j x) - innerHessThetaTheta g j x (thetaStar g j x))]
    have hJg : ‖innerHessXTheta g i x (thetaStar g i x) -
        innerHessXTheta g j x (thetaStar g j x)‖ ^ 2 ≤
        2 * Lgxθ ^ 2 * ‖thetaStar g i x - thetaStar g j x‖ ^ 2 +
        2 * ‖innerHessXTheta g i x (thetaStar g j x) -
          innerHessXTheta g j x (thetaStar g j x)‖ ^ 2 := by
      have hsplit : innerHessXTheta g i x (thetaStar g i x) -
          innerHessXTheta g j x (thetaStar g j x) =
          (innerHessXTheta g i x (thetaStar g i x) -
            innerHessXTheta g i x (thetaStar g j x)) +
          (innerHessXTheta g i x (thetaStar g j x) -
            innerHessXTheta g j x (thetaStar g j x)) := by abel
      rw [hsplit]
      have h1 : ‖innerHessXTheta g i x (thetaStar g i x) -
          innerHessXTheta g i x (thetaStar g j x)‖ ≤
          Lgxθ * ‖thetaStar g i x - thetaStar g j x‖ := by
        simpa using innerHessXTheta_sub_le_add hIn i x (thetaStar g i x) x (thetaStar g j x)
      have h1sq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [norm_add_sq_le_two
        (innerHessXTheta g i x (thetaStar g i x) - innerHessXTheta g i x (thetaStar g j x))
        (innerHessXTheta g i x (thetaStar g j x) - innerHessXTheta g j x (thetaStar g j x))]
    have hc1 : 0 ≤ 2 * (Cgxθ ^ 2 / μg ^ 4) := by positivity
    have hc2 : 0 ≤ 2 * (1 / μg ^ 2) := by positivity
    calc ‖T j - T i‖ ^ 2
        ≤ 2 * (Cgxθ ^ 2 / μg ^ 4) *
            (2 * Lgθθ ^ 2 * ‖thetaStar g i x - thetaStar g j x‖ ^ 2 +
              2 * ‖innerHessThetaTheta g i x (thetaStar g j x) -
                innerHessThetaTheta g j x (thetaStar g j x)‖ ^ 2) +
          2 * (1 / μg ^ 2) *
            (2 * Lgxθ ^ 2 * ‖thetaStar g i x - thetaStar g j x‖ ^ 2 +
              2 * ‖innerHessXTheta g i x (thetaStar g j x) -
                innerHessXTheta g j x (thetaStar g j x)‖ ^ 2) := by
          linarith [mul_le_mul_of_nonneg_left hHg hc1, mul_le_mul_of_nonneg_left hJg hc2]
      _ = _ := by ring
  have hθij := avg_sum_norm_thetaStar_sub_sq_le hIn hHet x
  have hThetaBar_sq :
      ∑ i : Fin m, ‖thetaStar g i x - thetaBar‖ ^ 2 ≤ (1 / 2) * (bgSq / μg ^ 2) := by
    rw [sum_norm_sub_nodeAvg_sq_eq_half_avg_sum hm (fun j ↦ thetaStar g j x)]
    have hmul : (2 * (m : ℝ))⁻¹ * ∑ i : Fin m, ∑ j : Fin m,
        ‖thetaStar g j x - thetaStar g i x‖ ^ 2 =
        (1 / 2) * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m,
          ‖thetaStar g j x - thetaStar g i x‖ ^ 2) := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hθij (by norm_num)
  have hHg_het := hHet.2.2.2.2.2 x (fun j ↦ thetaStar g j x)
    fun j η' ↦ thetaStar_isMin hIn j x (mem_univ η')
  have hJg_het := hHet.2.2.2.2.1 x (fun j ↦ thetaStar g j x)
    fun j η' ↦ thetaStar_isMin hIn j x (mem_univ η')
  have hAvgT : (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, ‖T j - T i‖ ^ 2 ≤
      4 * (Cgxθ ^ 2 * Lgθθ ^ 2 / μg ^ 4 + Lgxθ ^ 2 / μg ^ 2) * (bgSq / μg ^ 2) +
      4 * (Cgxθ ^ 2 / μg ^ 4) * bgSq + 4 * (1 / μg ^ 2) * bgSq := by
    calc (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, ‖T j - T i‖ ^ 2
        ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m,
            (4 * (Cgxθ ^ 2 * Lgθθ ^ 2 / μg ^ 4 + Lgxθ ^ 2 / μg ^ 2) *
              ‖thetaStar g j x - thetaStar g i x‖ ^ 2 +
            4 * (Cgxθ ^ 2 / μg ^ 4) *
              ‖innerHessThetaTheta g i x (thetaStar g j x) -
                innerHessThetaTheta g j x (thetaStar g j x)‖ ^ 2 +
            4 * (1 / μg ^ 2) *
              ‖innerHessXTheta g i x (thetaStar g j x) -
                innerHessXTheta g j x (thetaStar g j x)‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
            (inv_nonneg.2 (Nat.cast_nonneg m))
          have hd := hT_diff i j
          rw [norm_sub_rev (thetaStar g j x) (thetaStar g i x)]
          exact hd
      _ = 4 * (Cgxθ ^ 2 * Lgθθ ^ 2 / μg ^ 4 + Lgxθ ^ 2 / μg ^ 2) *
            ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m,
              ‖thetaStar g j x - thetaStar g i x‖ ^ 2) +
          4 * (Cgxθ ^ 2 / μg ^ 4) *
            ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m,
              ‖innerHessThetaTheta g i x (thetaStar g j x) -
                innerHessThetaTheta g j x (thetaStar g j x)‖ ^ 2) +
          4 * (1 / μg ^ 2) *
            ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m,
              ‖innerHessXTheta g i x (thetaStar g j x) -
                innerHessXTheta g j x (thetaStar g j x)‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
          ring
      _ ≤ 4 * (Cgxθ ^ 2 * Lgθθ ^ 2 / μg ^ 4 + Lgxθ ^ 2 / μg ^ 2) * (bgSq / μg ^ 2) +
          4 * (Cgxθ ^ 2 / μg ^ 4) * bgSq + 4 * (1 / μg ^ 2) * bgSq := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_of_nonneg_left hθij (by positivity)
          · exact mul_le_mul_of_nonneg_left hHg_het (by positivity)
          · exact mul_le_mul_of_nonneg_left hJg_het (by positivity)
  let u₁ : Fin m → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ outerGradX f i x thetaBar - globalOuterGradX f x thetaBar
  let u₂ : Fin m → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ outerGradX f i x (thetaStar g i x) - outerGradX f i x thetaBar
  let u₃ : Fin m → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ T i (outerGradTheta f i x thetaBar - globalOuterGradTheta f x thetaBar)
  let δ : Fin m → EuclideanSpace ℝ (Fin p) :=
    fun i ↦ outerGradTheta f i x (thetaStar g i x) - outerGradTheta f i x thetaBar
  let u₄ : Fin m → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ T i (δ i - nodeAvg δ)
  let w : Fin m → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ T i vAvg
  let u₅ : Fin m → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ w i - nodeAvg w
  have hu1_sum : ∑ i : Fin m, ‖u₁ i‖ ^ 2 ≤ bfSq := hHet.2.1 x thetaBar
  have hu2_sum : ∑ i : Fin m, ‖u₂ i‖ ^ 2 ≤ (1 / 2) * (Lfx ^ 2 / μg ^ 2) * bgSq := by
    calc ∑ i : Fin m, ‖u₂ i‖ ^ 2
        ≤ ∑ i : Fin m, Lfx ^ 2 * ‖thetaStar g i x - thetaBar‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h := outerGradX_sub_sq_le hOut i x (thetaStar g i x) x thetaBar
          simpa [u₂] using h
      _ = Lfx ^ 2 * ∑ i : Fin m, ‖thetaStar g i x - thetaBar‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ Lfx ^ 2 * ((1 / 2) * (bgSq / μg ^ 2)) :=
          mul_le_mul_of_nonneg_left hThetaBar_sq (sq_nonneg Lfx)
      _ = (1 / 2) * (Lfx ^ 2 / μg ^ 2) * bgSq := by ring
  have hu3_sum : ∑ i : Fin m, ‖u₃ i‖ ^ 2 ≤ (Cgxθ ^ 2 / μg ^ 2) * bfSq := by
    calc ∑ i : Fin m, ‖u₃ i‖ ^ 2
        ≤ ∑ i : Fin m, (Cgxθ ^ 2 / μg ^ 2) *
            ‖outerGradTheta f i x thetaBar - globalOuterGradTheta f x thetaBar‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hT_opSq i _
      _ = (Cgxθ ^ 2 / μg ^ 2) * ∑ i : Fin m,
            ‖outerGradTheta f i x thetaBar - globalOuterGradTheta f x thetaBar‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (Cgxθ ^ 2 / μg ^ 2) * bfSq :=
          mul_le_mul_of_nonneg_left (hHet.2.2.1 x thetaBar) (by positivity)
  have hu4_sum : ∑ i : Fin m, ‖u₄ i‖ ^ 2 ≤ (1 / 2) * (Lfθ ^ 2 * Cgxθ ^ 2 / μg ^ 4) * bgSq := by
    have hδ_sum : ∑ i : Fin m, ‖δ i‖ ^ 2 ≤ (1 / 2) * (Lfθ ^ 2 / μg ^ 2) * bgSq := by
      calc ∑ i : Fin m, ‖δ i‖ ^ 2
          ≤ ∑ i : Fin m, Lfθ ^ 2 * ‖thetaStar g i x - thetaBar‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h := outerGradTheta_sub_sq_le hOut i x (thetaStar g i x) x thetaBar
            simpa [δ] using h
        _ = Lfθ ^ 2 * ∑ i : Fin m, ‖thetaStar g i x - thetaBar‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ Lfθ ^ 2 * ((1 / 2) * (bgSq / μg ^ 2)) :=
            mul_le_mul_of_nonneg_left hThetaBar_sq (sq_nonneg Lfθ)
        _ = (1 / 2) * (Lfθ ^ 2 / μg ^ 2) * bgSq := by ring
    calc ∑ i : Fin m, ‖u₄ i‖ ^ 2
        ≤ ∑ i : Fin m, (Cgxθ ^ 2 / μg ^ 2) * ‖δ i - nodeAvg δ‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hT_opSq i _
      _ = (Cgxθ ^ 2 / μg ^ 2) * ∑ i : Fin m, ‖δ i - nodeAvg δ‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (Cgxθ ^ 2 / μg ^ 2) * ∑ i : Fin m, ‖δ i‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_norm_sub_nodeAvg_sq_le hm δ) (by positivity)
      _ ≤ (Cgxθ ^ 2 / μg ^ 2) * ((1 / 2) * (Lfθ ^ 2 / μg ^ 2) * bgSq) :=
          mul_le_mul_of_nonneg_left hδ_sum (by positivity)
      _ = (1 / 2) * (Lfθ ^ 2 * Cgxθ ^ 2 / μg ^ 4) * bgSq := by ring
  have hvAvg_norm : ‖vAvg‖ ≤ Cfθ := by
    change ‖nodeAvg (fun j ↦ outerGradTheta f j x (thetaStar g j x))‖ ≤ Cfθ
    rw [nodeAvg_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg m))]
    calc (m : ℝ)⁻¹ * ‖∑ j : Fin m, outerGradTheta f j x (thetaStar g j x)‖
        ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, ‖outerGradTheta f j x (thetaStar g j x)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 (Nat.cast_nonneg m))
      _ ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, Cfθ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦
              hOut.2.2.2.2 j x (thetaStar g j x) fun η' ↦ thetaStar_isMin hIn j x (mem_univ η'))
            (inv_nonneg.2 (Nat.cast_nonneg m))
      _ = Cfθ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hm0, one_mul]
  have hu5_sum : ∑ i : Fin m, ‖u₅ i‖ ^ 2 ≤
      (1 / 2) * Cfθ ^ 2 *
        (4 * (Cgxθ ^ 2 * Lgθθ ^ 2 / μg ^ 4 + Lgxθ ^ 2 / μg ^ 2) * (bgSq / μg ^ 2) +
          4 * (Cgxθ ^ 2 / μg ^ 4) * bgSq + 4 * (1 / μg ^ 2) * bgSq) := by
    rw [sum_norm_sub_nodeAvg_sq_eq_half_avg_sum hm w]
    have hw_diff : ∀ i j : Fin m, ‖w j - w i‖ ^ 2 ≤ Cfθ ^ 2 * ‖T j - T i‖ ^ 2 := by
      intro i j
      have h1 : ‖w j - w i‖ ≤ ‖T j - T i‖ * Cfθ := by
        calc ‖w j - w i‖
            = ‖(T j - T i) vAvg‖ := by simp [w]
          _ ≤ ‖T j - T i‖ * ‖vAvg‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖T j - T i‖ * Cfθ := mul_le_mul_of_nonneg_left hvAvg_norm (norm_nonneg _)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow, mul_comm] at hsq
      exact hsq
    calc (2 * (m : ℝ))⁻¹ * ∑ i : Fin m, ∑ j : Fin m, ‖w j - w i‖ ^ 2
        ≤ (2 * (m : ℝ))⁻¹ * ∑ i : Fin m, ∑ j : Fin m, Cfθ ^ 2 * ‖T j - T i‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hw_diff i j)
            (by positivity)
      _ = (1 / 2) * Cfθ ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, ‖T j - T i‖ ^ 2) := by
          simp only [← Finset.mul_sum]
          ring
      _ ≤ (1 / 2) * Cfθ ^ 2 *
            (4 * (Cgxθ ^ 2 * Lgθθ ^ 2 / μg ^ 4 + Lgxθ ^ 2 / μg ^ 2) * (bgSq / μg ^ 2) +
              4 * (Cgxθ ^ 2 / μg ^ 4) * bgSq + 4 * (1 / μg ^ 2) * bgSq) :=
          mul_le_mul_of_nonneg_left hAvgT (by positivity)
  have hTBar : TBar vAvg = nodeAvg w := by
    simp only [TBar, nodeAvg_def, smul_apply, sum_apply, w]
  have hvAvg_sub : globalOuterGradTheta f x thetaBar - vAvg = -nodeAvg δ := by
    rw [globalOuterGradTheta_def]
    simp only [vAvg, δ, nodeAvg_sub]
    abel
  have hdecomp : ∀ i : Fin m,
      localHypergrad (f := f) hIn i x - c = u₁ i + u₂ i + u₃ i + u₄ i + u₅ i := by
    intro i
    have hPhi : localHypergrad (f := f) hIn i x =
        outerGradX f i x (thetaStar g i x) + T i (outerGradTheta f i x (thetaStar g i x)) := by
      simp [localHypergrad_def, surrogateHypergrad_def, innerHessInvVec_def, T, sub_eq_add_neg]
    have hu12 : u₁ i + u₂ i =
        outerGradX f i x (thetaStar g i x) - globalOuterGradX f x thetaBar := by
      simp only [u₁, u₂]
      abel
    have hu34 : u₃ i + u₄ i =
        T i (outerGradTheta f i x (thetaStar g i x)) - T i vAvg := by
      simp only [u₃, u₄, ← map_add, ← map_sub]
      congr 1
      have harg : (outerGradTheta f i x thetaBar - globalOuterGradTheta f x thetaBar) +
          (δ i - nodeAvg δ) =
          (δ i + outerGradTheta f i x thetaBar) +
            (globalOuterGradTheta f x thetaBar - vAvg - globalOuterGradTheta f x thetaBar) := by
        rw [hvAvg_sub]
        abel
      rw [harg]
      simp [δ, sub_eq_add_neg]
    calc localHypergrad (f := f) hIn i x - c
        = (outerGradX f i x (thetaStar g i x) - globalOuterGradX f x thetaBar) +
            (T i (outerGradTheta f i x (thetaStar g i x)) - T i vAvg) +
            (T i vAvg - nodeAvg w) := by
          rw [hPhi, ← hTBar]
          simp only [c]
          abel
      _ = (u₁ i + u₂ i) + (u₃ i + u₄ i) + u₅ i := by
          rw [hu12, hu34]
      _ = u₁ i + u₂ i + u₃ i + u₄ i + u₅ i := by
          abel
  have hcenter := sum_norm_sub_eq_sum_norm_sub_nodeAvg hm
    (fun i ↦ localHypergrad (f := f) hIn i x) c
  have havg_eq : nodeAvg (fun i ↦ localHypergrad (f := f) hIn i x) =
      globalHypergrad (f := f) hIn x := rfl
  rw [havg_eq] at hcenter
  have hle_c : ∑ i : Fin m,
      ‖localHypergrad (f := f) hIn i x - globalHypergrad (f := f) hIn x‖ ^ 2 ≤
      ∑ i : Fin m, ‖localHypergrad (f := f) hIn i x - c‖ ^ 2 := by
    have hnonneg : 0 ≤ (m : ℝ) * ‖globalHypergrad (f := f) hIn x - c‖ ^ 2 := by positivity
    linarith
  have hsum_c : ∑ i : Fin m, ‖localHypergrad (f := f) hIn i x - c‖ ^ 2 ≤
      4 * ∑ i : Fin m, ‖u₁ i‖ ^ 2 + 8 * ∑ i : Fin m, ‖u₂ i‖ ^ 2 +
      4 * ∑ i : Fin m, ‖u₃ i‖ ^ 2 + 8 * ∑ i : Fin m, ‖u₄ i‖ ^ 2 +
      8 * ∑ i : Fin m, ‖u₅ i‖ ^ 2 := by
    calc ∑ i : Fin m, ‖localHypergrad (f := f) hIn i x - c‖ ^ 2
        = ∑ i : Fin m, ‖u₁ i + u₂ i + u₃ i + u₄ i + u₅ i‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hdecomp i]
      _ ≤ ∑ i : Fin m, (4 * ‖u₁ i‖ ^ 2 + 8 * ‖u₂ i‖ ^ 2 + 4 * ‖u₃ i‖ ^ 2 +
            8 * ‖u₄ i‖ ^ 2 + 8 * ‖u₅ i‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ norm_sum5_sq_le _ _ _ _ _
      _ = 4 * ∑ i : Fin m, ‖u₁ i‖ ^ 2 + 8 * ∑ i : Fin m, ‖u₂ i‖ ^ 2 +
            4 * ∑ i : Fin m, ‖u₃ i‖ ^ 2 + 8 * ∑ i : Fin m, ‖u₄ i‖ ^ 2 +
            8 * ∑ i : Fin m, ‖u₅ i‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hid_B2 : 4 * bfSq + 8 * ((1 / 2) * (Lfx ^ 2 / μg ^ 2) * bgSq) +
      4 * ((Cgxθ ^ 2 / μg ^ 2) * bfSq) +
      8 * ((1 / 2) * (Lfθ ^ 2 * Cgxθ ^ 2 / μg ^ 4) * bgSq) +
      8 * ((1 / 2) * Cfθ ^ 2 *
        (4 * (Cgxθ ^ 2 * Lgθθ ^ 2 / μg ^ 4 + Lgxθ ^ 2 / μg ^ 2) * (bgSq / μg ^ 2) +
          4 * (Cgxθ ^ 2 / μg ^ 4) * bgSq + 4 * (1 / μg ^ 2) * bgSq)) =
      heterogeneityB2 μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ bfSq bgSq := by
    rw [heterogeneityB2_def, heterogeneityC1_def, heterogeneityC2_def]
    ring
  linarith

end Heterogeneity

end Papers.arxiv_2312_14690
