module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Toan Nguyen, "A short proof of
   Lagrange-Good formula using Dirac delta function", arXiv:2311.05654v1,
   https://arxiv.org/abs/2311.05654v1. Original paper copyright (c) 2023 Minh-Toan Nguyen,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05654.FourierIntegral

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# Main Lagrange–Good Formula and Differentiation Under the Fourier Integral Sign

This module completes the proof of Theorem 1.1 (`\label{lhs}`) in Minh-Toan Nguyen's
*A short proof of Lagrange-Good formula using Dirac delta function* (`arXiv:2311.05654v1`):

- Differentiating `lagrangeInnerIntegral F ψ x ξ` with respect to `x` on the compactly
  supported spatial `u`-integral via `hasFDerivAt_integral_of_contDiffOn`.
- Differentiating `lagrangeFourierDerivIntegral F φ α x` under the `ξ`-integral on the
  contraction ball via `hasFDerivAt_integral_of_dominated_of_fderiv_le` and the uniform rapid
  decay estimates from `FourierIntegral`.
- Evaluating all iterated coordinate derivatives of `lagrangeFourierIntegral F φ` at `0` via
  Fourier differentiation, yielding the Lagrange–Good coefficient identity in class `\mathcal{C}`.
- Transferring from real multivariate polynomials (`ClassCFun.cutoffOfMvPolynomial`) to arbitrary
  commutative rings `R` via `lagrangeGood_of_real_poly`, proving Theorem 1.1
  (`lagrangeGood_formula`)
  along with explicit `ℝ` and `ℂ` specializations and a coupled `n = 2` non-vacuity check.

## Main declarations

- `Papers.arxiv_2311_05654.coordinateDeriv_lagrangeFourierIntegral_eqOn`: iterated `x`-derivatives
  of `lagrangeFourierIntegral F φ` on the contraction ball match `lagrangeFourierDerivIntegral`.
- `Papers.arxiv_2311_05654.coordinateDeriv_lagrangeFourierIntegral_zero`: evaluation at `x = 0`.
- `Papers.arxiv_2311_05654.lagrangeGood_classCFun`: Section 3 Lagrange–Good identity in class
  `\mathcal{C}`.
- `Papers.arxiv_2311_05654.lagrangeGood_mvPolynomial_real`: Lagrange–Good for real polynomials.
- `Papers.arxiv_2311_05654.lagrangeGood_formula`: **Theorem 1.1** (`\label{lhs}`) over any
  commutative ring `R`.
- `Papers.arxiv_2311_05654.lagrangeGood_formula_unique`: uniqueness-parameterized statement.
- `Papers.arxiv_2311_05654.lagrangeGood_formula_real` and
  `Papers.arxiv_2311_05654.lagrangeGood_formula_complex`: explicit `ℝ` and `ℂ` versions.

## Source correspondence

- `lagrange-good.tex` (`arXiv:2311.05654v1`):
  - Section 3: differentiation under the Fourier integral sign and evaluation at `x = 0`.
  - Section 1, Theorem 1.1 (Eq. (1), Eq. (2) `\label{lhs}`): full multivariate formal power series
    identity.
-/

public section

namespace Papers.arxiv_2311_05654

open Filter MeasureTheory Metric MvPowerSeries Set TauCeti TopologicalSpace
open scoped ContDiff Distributions NNReal Real RealInnerProductSpace Topology

/-! ### Differentiation under the spatial and Fourier integral signs -/

section ParametricDifferentiation

private noncomputable def fourierIntegrand {n : ℕ} (F : Fin n → ClassCFun n) (φ : ClassCFun n)
    (α : List (Fin n)) (x ξ : CoordinateSpace n) : ℂ :=
  (List.prod (α.map fun j ↦ Complex.I * (ξ j : ℂ))) *
    lagrangeInnerIntegral F (classCFunMulProd F φ α) x ξ

private noncomputable def fourierIntegrandDeriv {n : ℕ} (F : Fin n → ClassCFun n)
    (φ : ClassCFun n) (α : List (Fin n)) (x ξ : CoordinateSpace n) :
    CoordinateSpace n →L[ℝ] ℂ :=
  ∑ j : Fin n, (EuclideanSpace.proj j : CoordinateSpace n →L[ℝ] ℝ).smulRight
    (fourierIntegrand F φ (j :: α) x ξ)

private theorem hasFDerivAt_lagrangeInnerIntegral {n : ℕ} (F : Fin n → ClassCFun n)
    (ψ : ClassCFun n) (x ξ : CoordinateSpace n) :
    HasFDerivAt (fun y : CoordinateSpace n ↦ lagrangeInnerIntegral F ψ y ξ)
      (∑ j : Fin n, (EuclideanSpace.proj j : CoordinateSpace n →L[ℝ] ℝ).smulRight
        ((Complex.I * (ξ j : ℂ)) *
          ∫ u : CoordinateSpace n,
            ((ψ u * F j u : ℝ) : ℂ) * Complex.exp (-(Complex.I * ⟪ξ, lagrangeMap F x u⟫))))
      x := by
  obtain ⟨R₀, hR₀⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_ball (0 : CoordinateSpace n)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsupp_R : tsupport (ψ : CoordinateSpace n → ℝ) ⊆ closedBall (0 : CoordinateSpace n) R :=
    hR₀.trans ((ball_subset_ball (le_max_left R₀ 1)).trans ball_subset_closedBall)
  let G : CoordinateSpace n → CoordinateSpace n → ℂ := fun y u ↦
    (ψ u : ℂ) * Complex.exp (-(Complex.I * ⟪ξ, lagrangeMap F y u⟫))
  have h_eq_set : ∀ y : CoordinateSpace n,
      lagrangeInnerIntegral F ψ y ξ = ∫ u in closedBall (0 : CoordinateSpace n) R, G y u := by
    intro y
    rw [lagrangeInnerIntegral_def]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ ?_).symm
    have hu_not : u ∉ tsupport (ψ : CoordinateSpace n → ℝ) := fun h ↦ hu (hsupp_R h)
    change (ψ u : ℂ) * Complex.exp (-(Complex.I * ⟪ξ, lagrangeMap F y u⟫)) = 0
    rw [image_eq_zero_of_notMem_tsupport hu_not, Complex.ofReal_zero, zero_mul]
  have hG_smooth : ContDiff ℝ 1 (Function.uncurry G) := by
    refine ContDiff.of_le ?_ (by simp : (1 : ℕ∞ω) ≤ ∞)
    have h1 : ContDiff ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦ (ψ p.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (ψ.contDiff.comp contDiff_snd)
    have h2 : ContDiff ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦
        -(Complex.I * (⟪ξ, lagrangeMap F p.1 p.2⟫ : ℂ))) :=
      (contDiff_const.mul
        ((Complex.ofRealCLM.comp (innerSL ℝ ξ)).contDiff.comp (contDiff_lagrangeMap F))).neg
    exact h1.mul ((Complex.contDiff_exp (𝕜 := ℝ)).comp h2)
  have h_param := hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := G) (x₀ := x)
    (u := Set.univ) Filter.univ_mem (k := closedBall 0 R) (s := closedBall 0 R)
    (isCompact_closedBall 0 R) (isCompact_closedBall 0 R).measure_lt_top.ne Subset.rfl
    (hG_smooth.contDiffOn)
  have h_pt : ∀ u : CoordinateSpace n,
      HasFDerivAt (fun y : CoordinateSpace n ↦ G y u)
        (∑ j : Fin n, (EuclideanSpace.proj j : CoordinateSpace n →L[ℝ] ℝ).smulRight
          ((Complex.I * (ξ j : ℂ)) * ((ψ u * F j u : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * ⟪ξ, lagrangeMap F x u⟫)))) x := by
    intro u
    have hmap_eq : (fun y : CoordinateSpace n ↦ lagrangeMap F y u) =
        fun y ↦ u - (diagMulBilin n).flip (fVec F u) y := by
      ext y i
      simp [lagrangeMap_apply, diagMulBilin_apply]
    have hmap : HasFDerivAt (fun y ↦ lagrangeMap F y u)
        (-((diagMulBilin n).flip (fVec F u))) x := by
      have hsub : HasFDerivAt (fun y : CoordinateSpace n ↦ u - (diagMulBilin n).flip (fVec F u) y)
          (0 - ((diagMulBilin n).flip (fVec F u))) x :=
        (hasFDerivAt_const u x).sub ((diagMulBilin n).flip (fVec F u)).hasFDerivAt
      rw [zero_sub] at hsub
      exact hmap_eq ▸ hsub
    have hinn : HasFDerivAt (fun y ↦ ⟪ξ, lagrangeMap F y u⟫)
        ((innerSL ℝ ξ).comp (-((diagMulBilin n).flip (fVec F u)))) x :=
      (innerSL ℝ ξ).hasFDerivAt.comp x hmap
    have hexp_arg : HasFDerivAt (fun y ↦ -(Complex.I * (⟪ξ, lagrangeMap F y u⟫ : ℂ)))
        ((((-Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ ξ))).comp
          (-((diagMulBilin n).flip (fVec F u))))) x := by
      have h1 := Complex.ofRealCLM.hasFDerivAt.comp x hinn
      have h2 := h1.const_mul (-Complex.I)
      have hfn : (fun y ↦ -(Complex.I * (⟪ξ, lagrangeMap F y u⟫ : ℂ))) =
          fun y ↦ -Complex.I * (Complex.ofRealCLM ∘ fun z ↦ ⟪ξ, lagrangeMap F z u⟫) y := by
        ext y
        simp [Function.comp_apply]
      have hclm : (((-Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ ξ))).comp
          (-((diagMulBilin n).flip (fVec F u)))) =
          (-Complex.I • (Complex.ofRealCLM.comp
            ((innerSL ℝ ξ).comp (-((diagMulBilin n).flip (fVec F u)))))) := by
        ext dy
        simp [ContinuousLinearMap.comp_assoc]
      rw [hfn, hclm]
      exact h2
    have hG_deriv := (hexp_arg.cexp).const_mul (ψ u : ℂ)
    refine hG_deriv.congr_fderiv (ContinuousLinearMap.ext fun dy ↦ ?_)
    have hinn_dy : ⟪ξ, diagMul dy (fVec F u)⟫ = ∑ j : Fin n, dy j * (F j u * ξ j) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [diagMul_apply]
      ring
    have hinn_clm : ((innerSL ℝ ξ) ((-⇑((diagMulBilin n).flip (fVec F u))) dy)) =
        -(∑ j : Fin n, dy j * (F j u * ξ j)) := by
      rw [Pi.neg_apply, ContinuousLinearMap.flip_apply, diagMulBilin_apply,
        innerSL_apply_apply, inner_neg_right, hinn_dy]
    simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, FunLike.coe_neg, sum_apply,
      ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, Pi.smul_apply,
      Function.comp_apply, Complex.ofRealCLM_apply, Complex.real_smul, smul_eq_mul]
    rw [hinn_clm]
    push_cast
    rw [neg_mul_neg, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hG_cont_fderiv : Continuous (fun u : CoordinateSpace n ↦
      ∑ j : Fin n, (EuclideanSpace.proj j : CoordinateSpace n →L[ℝ] ℝ).smulRight
        ((Complex.I * (ξ j : ℂ)) * ((ψ u * F j u : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * ⟪ξ, lagrangeMap F x u⟫)))) := by
    refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
    refine (ContinuousLinearMap.smulRightL ℝ (CoordinateSpace n) ℂ
      (EuclideanSpace.proj j : CoordinateSpace n →L[ℝ] ℝ)).continuous.comp ?_
    have hmul : Continuous (fun u : CoordinateSpace n ↦ ((ψ u * F j u : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (ψ.contDiff.continuous.mul (F j).contDiff.continuous)
    have hexp : Continuous (fun u : CoordinateSpace n ↦
        Complex.exp (-(Complex.I * ⟪ξ, lagrangeMap F x u⟫))) := by
      refine Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp ?_)).neg
      exact (innerSL ℝ ξ).continuous.comp
        ((contDiff_lagrangeMap F).continuous.comp (continuous_const.prodMk continuous_id))
    exact (continuous_const.mul hmul).mul hexp
  have h_int_clm : IntegrableOn (fun u : CoordinateSpace n ↦
      ∑ j : Fin n, (EuclideanSpace.proj j : CoordinateSpace n →L[ℝ] ℝ).smulRight
        ((Complex.I * (ξ j : ℂ)) * ((ψ u * F j u : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * ⟪ξ, lagrangeMap F x u⟫))))
      (closedBall (0 : CoordinateSpace n) R) :=
    hG_cont_fderiv.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have h_eq_fun : (fun y ↦ lagrangeInnerIntegral F ψ y ξ) =
      fun y ↦ ∫ u in closedBall (0 : CoordinateSpace n) R, G y u := funext h_eq_set
  rw [h_eq_fun]
  refine h_param.congr_fderiv (ContinuousLinearMap.ext fun dy ↦ ?_)
  have h_fderiv_u : ∀ u, fderiv ℝ (fun y ↦ G y u) x =
      ∑ j : Fin n, (EuclideanSpace.proj j : CoordinateSpace n →L[ℝ] ℝ).smulRight
        ((Complex.I * (ξ j : ℂ)) * ((ψ u * F j u : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * ⟪ξ, lagrangeMap F x u⟫))) :=
    fun u ↦ (h_pt u).fderiv
  simp_rw [h_fderiv_u]
  rw [ContinuousLinearMap.integral_apply h_int_clm]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.coe_proj, Complex.real_smul]
  have h_int_term : ∀ j : Fin n, IntegrableOn (fun u : CoordinateSpace n ↦
      (dy j : ℂ) * ((Complex.I * (ξ j : ℂ)) * ((ψ u * F j u : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * ⟪ξ, lagrangeMap F x u⟫))))
      (closedBall (0 : CoordinateSpace n) R) := fun j ↦ by
    refine Continuous.continuousOn ?_ |>.integrableOn_compact (isCompact_closedBall 0 R)
    have hmul : Continuous (fun u : CoordinateSpace n ↦ ((ψ u * F j u : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (ψ.contDiff.continuous.mul (F j).contDiff.continuous)
    have hexp : Continuous (fun u : CoordinateSpace n ↦
        Complex.exp (-(Complex.I * ⟪ξ, lagrangeMap F x u⟫))) := by
      refine Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp ?_)).neg
      exact (innerSL ℝ ξ).continuous.comp
        ((contDiff_lagrangeMap F).continuous.comp (continuous_const.prodMk continuous_id))
    exact continuous_const.mul ((continuous_const.mul hmul).mul hexp)
  rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ h_int_term j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h_assoc : (fun u : CoordinateSpace n ↦ (dy j : ℂ) * ((Complex.I * (ξ j : ℂ)) *
      ((ψ u * F j u : ℝ) : ℂ) * Complex.exp (-(Complex.I * ⟪ξ, lagrangeMap F x u⟫)))) =
      fun u ↦ ((dy j : ℂ) * (Complex.I * (ξ j : ℂ))) *
        (((ψ u * F j u : ℝ) : ℂ) * Complex.exp (-(Complex.I * ⟪ξ, lagrangeMap F x u⟫))) := by
    ext u; ring
  rw [h_assoc, integral_const_mul, mul_assoc]
  congr 2
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ ?_
  have hu_not : u ∉ tsupport (ψ : CoordinateSpace n → ℝ) := fun h ↦ hu (hsupp_R h)
  simp [image_eq_zero_of_notMem_tsupport hu_not]

private theorem hasFDerivAt_fourierIntegrand {n : ℕ} (F : Fin n → ClassCFun n)
    (φ : ClassCFun n) (α : List (Fin n)) (x ξ : CoordinateSpace n) :
    HasFDerivAt (fun y : CoordinateSpace n ↦ fourierIntegrand F φ α y ξ)
      (fourierIntegrandDeriv F φ α x ξ) x := by
  have h1 := (hasFDerivAt_lagrangeInnerIntegral F (classCFunMulProd F φ α) x ξ).const_mul
    (List.prod (α.map fun j ↦ Complex.I * (ξ j : ℂ)))
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun dy ↦ ?_)
  simp only [fourierIntegrandDeriv, fourierIntegrand, FunLike.coe_smul, Pi.smul_apply,
    sum_apply, ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj,
    Complex.real_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul :
      (∫ u : CoordinateSpace n,
        ((classCFunMulProd F φ α u * F j u : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * ⟪ξ, lagrangeMap F x u⟫))) =
        lagrangeInnerIntegral F (classCFunMulProd F φ (j :: α)) x ξ := by
    rw [lagrangeInnerIntegral_def]
    congr 1 with u
    rw [classCFunMulProd_cons]
  rw [hmul, List.map_cons, List.prod_cons]
  ring

private theorem norm_list_prod_I_mul_le' {n : ℕ} (l : List (Fin n)) (ξ : CoordinateSpace n) :
    ‖List.prod (l.map fun j ↦ Complex.I * (ξ j : ℂ))‖ ≤
      (2 * π * (1 + ‖(2 * π)⁻¹ • ξ‖)) ^ l.length := by
  induction l with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
    have hj : ‖Complex.I * (ξ j : ℂ)‖ ≤ 2 * π * (1 + ‖(2 * π)⁻¹ • ξ‖) := by
      have h1 : ‖Complex.I * (ξ j : ℂ)‖ = |ξ j| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have h2 : |ξ j| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
      have h3 : ‖ξ‖ = 2 * π * ‖(2 * π)⁻¹ • ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le),
          ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
      have h4 : ‖(2 * π)⁻¹ • ξ‖ ≤ 1 + ‖(2 * π)⁻¹ • ξ‖ := le_add_of_nonneg_left zero_le_one
      rw [h1]
      exact h2.trans (h3 ▸ mul_le_mul_of_nonneg_left h4 Real.two_pi_pos.le)
    exact mul_le_mul hj ih (norm_nonneg _) (by positivity)

private theorem norm_fourierIntegrand_le {n : ℕ} (F : Fin n → ClassCFun n) (φ : ClassCFun n)
    {L : ℝ≥0} (hL : LipschitzWith L (fVec F)) (β : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closedBall (0 : CoordinateSpace n) (1 / (2 * ((L : ℝ) + 1))),
      ∀ ξ : CoordinateSpace n,
        ‖fourierIntegrand F φ β x ξ‖ ≤ C * (1 + ‖(2 * π)⁻¹ • ξ‖) ^ (-((n : ℝ) + 1)) := by
  obtain ⟨C₀, hC₀⟩ := exists_unif_bound_lagrangeInnerIntegral F
    (classCFunMulProd F φ β) hL (β.length + n + 1)
  refine ⟨(2 * π) ^ β.length * max C₀ 0, by positivity, fun x hx ξ ↦ ?_⟩
  set w : CoordinateSpace n := (2 * π)⁻¹ • ξ
  have hw1 : 0 < 1 + ‖w‖ := by positivity
  have hprod : ‖List.prod (β.map fun j ↦ Complex.I * (ξ j : ℂ))‖ ≤
      (2 * π) ^ β.length * (1 + ‖w‖) ^ β.length := by
    simpa [mul_pow, w] using norm_list_prod_I_mul_le' β ξ
  have hpow_split : (1 + ‖w‖) ^ (β.length + n + 1) =
      (1 + ‖w‖) ^ β.length * (1 + ‖w‖) ^ (n + 1) := by ring
  have hdecay : (1 + ‖w‖) ^ β.length * ‖lagrangeInnerIntegral F (classCFunMulProd F φ β) x ξ‖ ≤
      max C₀ 0 * (1 + ‖w‖) ^ (-((n : ℝ) + 1)) := by
    have hrpow : (1 + ‖w‖) ^ (-((n : ℝ) + 1)) = ((1 + ‖w‖) ^ (n + 1))⁻¹ := by
      rw [Real.rpow_neg hw1.le]
      norm_cast
    rw [hrpow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hw1 (n + 1))]
    calc (1 + ‖w‖) ^ β.length * ‖lagrangeInnerIntegral F (classCFunMulProd F φ β) x ξ‖ *
          (1 + ‖w‖) ^ (n + 1)
        = (1 + ‖w‖) ^ (β.length + n + 1) *
            ‖lagrangeInnerIntegral F (classCFunMulProd F φ β) x ξ‖ := by
          rw [hpow_split]; ring
      _ ≤ C₀ := hC₀ x hx ξ
      _ ≤ max C₀ 0 := le_max_left _ _
  rw [fourierIntegrand, norm_mul]
  calc ‖List.prod (β.map fun j ↦ Complex.I * (ξ j : ℂ))‖ *
        ‖lagrangeInnerIntegral F (classCFunMulProd F φ β) x ξ‖
      ≤ ((2 * π) ^ β.length * (1 + ‖w‖) ^ β.length) *
          ‖lagrangeInnerIntegral F (classCFunMulProd F φ β) x ξ‖ :=
        mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
    _ = (2 * π) ^ β.length *
          ((1 + ‖w‖) ^ β.length * ‖lagrangeInnerIntegral F (classCFunMulProd F φ β) x ξ‖) := by
        ring
    _ ≤ (2 * π) ^ β.length * (max C₀ 0 * (1 + ‖w‖) ^ (-((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ = (2 * π) ^ β.length * max C₀ 0 * (1 + ‖w‖) ^ (-((n : ℝ) + 1)) := by ring

private theorem continuous_fourierIntegrand {n : ℕ} (F : Fin n → ClassCFun n) (φ : ClassCFun n)
    {L : ℝ≥0} (hL : LipschitzWith L (fVec F)) (β : List (Fin n)) {x : CoordinateSpace n}
    (hx : ‖x‖ * (L : ℝ) < 1) :
    Continuous (fun ξ : CoordinateSpace n ↦ fourierIntegrand F φ β x ξ) := by
  have hprod : Continuous (fun ξ : CoordinateSpace n ↦
      List.prod (β.map fun j ↦ Complex.I * (ξ j : ℂ))) := by
    induction β with
    | nil => simpa using continuous_const
    | cons j js ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (continuous_const.mul
        (Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous)).mul ih
  exact hprod.mul (continuous_lagrangeInnerIntegral F (classCFunMulProd F φ β) hL hx)

private theorem hasFDerivAt_lagrangeFourierDerivIntegral {n : ℕ} (F : Fin n → ClassCFun n)
    (φ : ClassCFun n) (α : List (Fin n)) (j : Fin n) {L : ℝ≥0} (hL : LipschitzWith L (fVec F))
    {x₀ : CoordinateSpace n} (hx₀ : x₀ ∈ ball (0 : CoordinateSpace n) (1 / (2 * ((L : ℝ) + 1)))) :
    fderiv ℝ (lagrangeFourierDerivIntegral F φ α) x₀ (EuclideanSpace.single j 1) =
      lagrangeFourierDerivIntegral F φ (j :: α) x₀ := by
  set ε : ℝ := 1 / (2 * ((L : ℝ) + 1))
  have hball_lt : ∀ x ∈ closedBall (0 : CoordinateSpace n) ε, ‖x‖ * (L : ℝ) < 1 := fun x hx ↦ by
    have hx_le : ‖x‖ ≤ ε := mem_closedBall_zero_iff.mp hx
    calc ‖x‖ * (L : ℝ) ≤ ε * (L : ℝ) := mul_le_mul_of_nonneg_right hx_le (NNReal.coe_nonneg L)
      _ = (L : ℝ) / (2 * ((L : ℝ) + 1)) := by dsimp [ε]; ring
      _ < 1 := (div_lt_one (by positivity)).mpr (by linarith [NNReal.coe_nonneg L])
  have hs_nhds : closedBall (0 : CoordinateSpace n) ε ∈ 𝓝 x₀ :=
    mem_of_superset (isOpen_ball.mem_nhds hx₀) ball_subset_closedBall
  have hF_meas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (fun ξ ↦ fourierIntegrand F φ α x ξ) volume := by
    filter_upwards [isOpen_ball.mem_nhds hx₀] with x hx
    exact (continuous_fourierIntegrand F φ hL α
      (hball_lt x (ball_subset_closedBall hx))).aestronglyMeasurable
  obtain ⟨C_α, hC_α, hbound_α⟩ := norm_fourierIntegrand_le F φ hL α
  have hint_w : Integrable (fun ξ : CoordinateSpace n ↦
      (1 + ‖(2 * π)⁻¹ • ξ‖) ^ (-((n : ℝ) + 1))) :=
    (TauCeti.integrable_one_add_norm_rpow_neg_add_one (n := n)).comp_smul
      (inv_ne_zero Real.two_pi_pos.ne')
  have hF_int : Integrable (fun ξ ↦ fourierIntegrand F φ α x₀ ξ) :=
    (hint_w.const_mul C_α).mono'
      (continuous_fourierIntegrand F φ hL α
        (hball_lt x₀ (ball_subset_closedBall hx₀))).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ hbound_α x₀ (ball_subset_closedBall hx₀) ξ)
  have hF'_cont : Continuous (fun ξ ↦ fourierIntegrandDeriv F φ α x₀ ξ) := by
    refine continuous_finsetSum Finset.univ fun l _ ↦ ?_
    exact (ContinuousLinearMap.smulRightL ℝ (CoordinateSpace n) ℂ
      (EuclideanSpace.proj l : CoordinateSpace n →L[ℝ] ℝ)).continuous.comp
      (continuous_fourierIntegrand F φ hL (l :: α) (hball_lt x₀ (ball_subset_closedBall hx₀)))
  have hbound_j : ∀ l : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closedBall (0 : CoordinateSpace n) ε,
      ∀ ξ : CoordinateSpace n,
        ‖fourierIntegrand F φ (l :: α) x ξ‖ ≤ C * (1 + ‖(2 * π)⁻¹ • ξ‖) ^ (-((n : ℝ) + 1)) :=
    fun l ↦ norm_fourierIntegrand_le F φ hL (l :: α)
  choose Cj hCj_nonneg hCj using hbound_j
  set C_tot : ℝ := ∑ l : Fin n, Cj l
  have h_le_bound : ∀ x ∈ closedBall (0 : CoordinateSpace n) ε, ∀ ξ : CoordinateSpace n,
      ‖fourierIntegrandDeriv F φ α x ξ‖ ≤ C_tot * (1 + ‖(2 * π)⁻¹ • ξ‖) ^ (-((n : ℝ) + 1)) := by
    intro x hx ξ
    calc ‖fourierIntegrandDeriv F φ α x ξ‖
        ≤ ∑ l : Fin n, ‖(EuclideanSpace.proj l : CoordinateSpace n →L[ℝ] ℝ).smulRight
            (fourierIntegrand F φ (l :: α) x ξ)‖ := norm_sum_le _ _
      _ ≤ ∑ l : Fin n, ‖fourierIntegrand F φ (l :: α) x ξ‖ := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          rw [ContinuousLinearMap.norm_smulRight_apply]
          have hproj : ‖(EuclideanSpace.proj l : CoordinateSpace n →L[ℝ] ℝ)‖ ≤ 1 := by
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
            rw [one_mul, EuclideanSpace.coe_proj]
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v l
          exact mul_le_of_le_one_left (norm_nonneg _) hproj
      _ ≤ ∑ l : Fin n, Cj l * (1 + ‖(2 * π)⁻¹ • ξ‖) ^ (-((n : ℝ) + 1)) :=
          Finset.sum_le_sum fun l _ ↦ hCj l x hx ξ
      _ = C_tot * (1 + ‖(2 * π)⁻¹ • ξ‖) ^ (-((n : ℝ) + 1)) := (Finset.sum_mul _ _ _).symm
  have h_diff := hasFDerivAt_integral_of_dominated_of_fderiv_le hs_nhds hF_meas hF_int
    hF'_cont.aestronglyMeasurable
    (ae_of_all _ fun ξ x hx ↦ h_le_bound x hx ξ)
    (hint_w.const_mul C_tot)
    (ae_of_all _ fun ξ x _ ↦ hasFDerivAt_fourierIntegrand F φ α x ξ)
  have h_full := h_diff.const_mul (((2 * π : ℝ)⁻¹ ^ n : ℝ) : ℂ)
  have h_int_deriv : Integrable (fun ξ ↦ fourierIntegrandDeriv F φ α x₀ ξ) :=
    (hint_w.const_mul C_tot).mono' hF'_cont.aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ h_le_bound x₀ (ball_subset_closedBall hx₀) ξ)
  have h_eq_fn : lagrangeFourierDerivIntegral F φ α =
      fun x ↦ (((2 * π : ℝ)⁻¹ ^ n : ℝ) : ℂ) * ∫ ξ, fourierIntegrand F φ α x ξ := by
    ext x
    rw [lagrangeFourierDerivIntegral_def]
    rfl
  rw [h_eq_fn, h_full.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [ContinuousLinearMap.integral_apply h_int_deriv]
  rw [lagrangeFourierDerivIntegral_def]
  congr 1
  congr 1 with ξ
  simp only [fourierIntegrandDeriv, sum_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, PiLp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp [fourierIntegrand]
  · intro l _ hlj
    simp [hlj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- On the contraction ball `ball 0 (1 / (2 * (L + 1)))`, every iterated coordinate derivative of
`lagrangeFourierIntegral F φ` equals `lagrangeFourierDerivIntegral F φ α`. -/
theorem coordinateDeriv_lagrangeFourierIntegral_eqOn {n : ℕ} (F : Fin n → ClassCFun n)
    (φ : ClassCFun n) {L : ℝ≥0} (hL : LipschitzWith L (fVec F)) (α : List (Fin n)) :
    ∀ x ∈ ball (0 : CoordinateSpace n) (1 / (2 * ((L : ℝ) + 1))),
      coordinateDeriv α (lagrangeFourierIntegral F φ) x =
        lagrangeFourierDerivIntegral F φ α x := by
  induction α with
  | nil =>
    intro x _
    rw [coordinateDeriv_nil, lagrangeFourierIntegral_def, lagrangeFourierDerivIntegral_def]
    simp
  | cons j js ih =>
    intro x hx
    rw [coordinateDeriv_cons]
    have hev : coordinateDeriv js (lagrangeFourierIntegral F φ) =ᶠ[𝓝 x]
        lagrangeFourierDerivIntegral F φ js := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact ih y hy
    rw [hev.fderiv_eq]
    exact hasFDerivAt_lagrangeFourierDerivIntegral F φ js j hL hx

/-- Evaluating `coordinateDeriv α (lagrangeFourierIntegral F φ)` at `0`. -/
theorem coordinateDeriv_lagrangeFourierIntegral_zero {n : ℕ} (F : Fin n → ClassCFun n)
    (φ : ClassCFun n) (α : List (Fin n)) :
    coordinateDeriv α (lagrangeFourierIntegral F φ) 0 =
      lagrangeFourierDerivIntegral F φ α 0 := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_fVec F
  exact coordinateDeriv_lagrangeFourierIntegral_eqOn F φ hL α 0
    (Metric.mem_ball_self (by positivity))

end ParametricDifferentiation

/-! ### Main Lagrange–Good theorems (Section 3 Eq. (221) and Section 1 Theorem 1) -/

section MainTheorems

private theorem lagrangeFourierDerivIntegral_zero_eq {n : ℕ} (F : Fin n → ClassCFun n)
    (φ : ClassCFun n) (α : List (Fin n)) :
    lagrangeFourierDerivIntegral F φ α 0 =
      ((coordinateDeriv α (classCFunMulProd F φ α : CoordinateSpace n → ℝ) 0 : ℝ) : ℂ) := by
  let ψ : ClassCFun n := classCFunMulProd F φ α
  let ψC : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ) :=
    ⟨fun u ↦ (ψ u : ℂ), Complex.ofRealCLM.contDiff.comp ψ.contDiff, by
      refine HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport.isCompact
        fun u hu ↦ ?_
      rw [Function.mem_support] at hu
      exact subset_tsupport _ fun h0 ↦ hu (by simp [h0]), Set.subset_univ _⟩
  have hfour := coordinateDeriv_fourier_eq α ψC 0
  have hderiv_coe : coordinateDeriv α (ψC : CoordinateSpace n → ℂ) 0 =
      ((coordinateDeriv α (ψ : CoordinateSpace n → ℝ) 0 : ℝ) : ℂ) := by
    have heq : (ψC : CoordinateSpace n → ℂ) = Complex.ofRealCLM ∘ (ψ : CoordinateSpace n → ℝ) :=
      rfl
    rw [heq]
    exact Complex.ofRealCLM.coordinateDeriv_comp_left α
      (ψ.contDiff.of_le (by simp)) 0
  rw [hderiv_coe] at hfour
  rw [hfour, lagrangeFourierDerivIntegral_def]
  congr 2 with ξ
  congr 1
  rw [lagrangeInnerIntegral_def]
  congr 1 with u
  rw [lagrangeMap_zero_left, sub_zero, mul_comm]
  rfl

/-- Lagrange–Good coefficient identity in class `\mathcal{C}`: for all `F : Fin n → ClassCFun n`,
`φ : ClassCFun n`, and multi-indices `k : Fin n →₀ ℕ`, the `[x^k]` Taylor coefficient of
`lagrangeGoodLHS` agrees with `[x^k] (φ * ∏ j, F_j^{k_j})`. -/
theorem lagrangeGood_classCFun {n : ℕ} (F : Fin n → ClassCFun n) (φ : ClassCFun n)
    (k : Fin n →₀ ℕ) :
    MvPowerSeries.coeff k (lagrangeGoodLHS (fun i ↦ taylorMvPowerSeries (F i))
      (lagrangeGoodSol fun i ↦ taylorMvPowerSeries (F i)) (taylorMvPowerSeries φ)) =
    MvPowerSeries.coeff k
      (taylorMvPowerSeries φ * ∏ j : Fin n, taylorMvPowerSeries (F j) ^ k j) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_fVec F
  set ε : ℝ := 1 / (2 * ((L : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  have hev_eq : (fun x : CoordinateSpace n ↦ ((lagrangeRatio F φ x : ℝ) : ℂ)) =ᶠ[𝓝 0]
      lagrangeFourierIntegral F φ := by
    filter_upwards [ball_mem_nhds 0 hε_pos] with x hx
    have hx_lt : ‖x‖ * (L : ℝ) < 1 := by
      have h1 : ‖x‖ < ε := mem_ball_zero_iff.mp hx
      calc ‖x‖ * (L : ℝ) ≤ ε * (L : ℝ) := mul_le_mul_of_nonneg_right h1.le (NNReal.coe_nonneg L)
        _ = (L : ℝ) / (2 * ((L : ℝ) + 1)) := by dsimp [ε]; ring
        _ < 1 := (div_lt_one (by positivity)).mpr (by linarith [NNReal.coe_nonneg L])
    exact lagrangeRatio_eq_lagrangeFourierIntegral F φ hL hx_lt
  have h_deriv_lhs : ((coordinateDeriv (wordOfFinsupp k) (lagrangeRatio F φ) 0 : ℝ) : ℂ) =
      coordinateDeriv (wordOfFinsupp k) (fun x ↦ ((lagrangeRatio F φ x : ℝ) : ℂ)) 0 := by
    obtain ⟨r_ext, hr_ext, heq⟩ := exists_contDiff_eventuallyEq (wordOfFinsupp k).length
      ((contDiffAt_lagrangeRatio_zero F φ).of_le (by simp))
    have heqC : (fun x : CoordinateSpace n ↦ ((r_ext x : ℝ) : ℂ)) =ᶠ[𝓝 0]
        fun x ↦ ((lagrangeRatio F φ x : ℝ) : ℂ) :=
      heq.mono fun x hx ↦ congrArg Complex.ofReal hx
    rw [(heq.coordinateDeriv (wordOfFinsupp k)).symm.eq_of_nhds,
      (heqC.coordinateDeriv (wordOfFinsupp k)).symm.eq_of_nhds]
    exact (Complex.ofRealCLM.coordinateDeriv_comp_left (wordOfFinsupp k) hr_ext 0).symm
  have hderiv_eq : coordinateDeriv (wordOfFinsupp k) (lagrangeRatio F φ) 0 =
      coordinateDeriv (wordOfFinsupp k)
        (classCFunMulProd F φ (wordOfFinsupp k) : CoordinateSpace n → ℝ) 0 := by
    apply Complex.ofReal_injective
    rw [h_deriv_lhs, (hev_eq.coordinateDeriv (wordOfFinsupp k)).eq_of_nhds,
      coordinateDeriv_lagrangeFourierIntegral_zero, lagrangeFourierDerivIntegral_zero_eq]
  have h_prod_fn : (classCFunMulProd F φ (wordOfFinsupp k) : CoordinateSpace n → ℝ) =
      fun u ↦ φ u * ∏ j : Fin n, F j u ^ k j := by
    ext u
    exact classCFunMulProd_wordOfFinsupp_apply F φ k u
  have hprod_cont : ContDiffAt ℝ ∞ (fun u : CoordinateSpace n ↦ ∏ j : Fin n, F j u ^ k j) 0 := by
    suffices ∀ s : Finset (Fin n),
        ContDiffAt ℝ ∞ (fun u : CoordinateSpace n ↦ ∏ j ∈ s, F j u ^ k j) 0 from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp [contDiffAt_const]
    | @insert j s hj ih =>
      simp_rw [Finset.prod_insert hj]
      exact ((F j).contDiff.contDiffAt.pow (k j)).mul ih
  rw [← taylorMvPowerSeries_lagrangeRatio F φ, coeff_taylorMvPowerSeries, hderiv_eq, h_prod_fn,
    ← coeff_taylorMvPowerSeries, taylorMvPowerSeries_mul φ.contDiff.contDiffAt hprod_cont,
    taylorMvPowerSeries_prod Finset.univ (fun j u ↦ F j u ^ k j)
      (fun j _ ↦ (F j).contDiff.contDiffAt.pow (k j))]
  congr 2
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact taylorMvPowerSeries_pow (F j).contDiff.contDiffAt (k j)

/-- Lagrange–Good formula for real multivariate polynomials (`MvPolynomial (Fin n) ℝ`), proved by
realizing `f` and `φ` in `ClassCFun n` via `ClassCFun.cutoffOfMvPolynomial`. -/
theorem lagrangeGood_mvPolynomial_real {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (φ : MvPolynomial (Fin n) ℝ) (k : Fin n →₀ ℕ) :
    MvPowerSeries.coeff k (lagrangeGoodLHS (fun i ↦ (f i : MvPowerSeries (Fin n) ℝ))
      (lagrangeGoodSol fun i ↦ (f i : MvPowerSeries (Fin n) ℝ)) (φ : MvPowerSeries (Fin n) ℝ)) =
    MvPowerSeries.coeff k ((φ : MvPowerSeries (Fin n) ℝ) *
      ∏ i : Fin n, (f i : MvPowerSeries (Fin n) ℝ) ^ k i) := by
  have h := lagrangeGood_classCFun (fun i ↦ ClassCFun.cutoffOfMvPolynomial (f i))
    (ClassCFun.cutoffOfMvPolynomial φ) k
  simpa only [taylorMvPowerSeries_cutoffOfMvPolynomial] using h

/-- Lagrange–Good formula over any commutative ring `R`: for formal power series
`f_1, …, f_n, φ ∈ R⟦X_1, …, X_n⟧` and the canonical solution `g = lagrangeGoodSol f` solving
`g_i = X_i f_i(g)`, the `[X^k]` coefficient of `φ(g) / det(δ_{ij} - X_i ∂_j f_i(g))` equals
the `[X^k]` coefficient of `φ(X) ∏_i f_i(X)^{k_i}`. -/
theorem lagrangeGood_formula {n : ℕ} {R : Type*} [CommRing R]
    (f : Fin n → MvPowerSeries (Fin n) R) (φ : MvPowerSeries (Fin n) R) (k : Fin n →₀ ℕ) :
    MvPowerSeries.coeff k (lagrangeGoodLHS f (lagrangeGoodSol f) φ) =
      MvPowerSeries.coeff k (φ * ∏ i : Fin n, f i ^ k i) :=
  lagrangeGood_of_real_poly k (fun f₀ φ₀ ↦ lagrangeGood_mvPolynomial_real f₀ φ₀ k) f φ

/-- Lagrange–Good formula over any commutative ring `R` stated for any formal power series family
`g` satisfying `g_i = X_i f_i(g)`. -/
theorem lagrangeGood_formula_unique {n : ℕ} {R : Type*} [CommRing R]
    (f g : Fin n → MvPowerSeries (Fin n) R) (hg : ∀ i, g i = X i * subst g (f i))
    (φ : MvPowerSeries (Fin n) R) (k : Fin n →₀ ℕ) :
    MvPowerSeries.coeff k (lagrangeGoodLHS f g φ) =
      MvPowerSeries.coeff k (φ * ∏ i : Fin n, f i ^ k i) := by
  rw [eq_lagrangeGoodSol hg, lagrangeGood_formula]

/-- Lagrange–Good formula for multivariate formal power series over `ℝ`. -/
theorem lagrangeGood_formula_real {n : ℕ} (f g : Fin n → MvPowerSeries (Fin n) ℝ)
    (hg : ∀ i, g i = X i * subst g (f i)) (φ : MvPowerSeries (Fin n) ℝ) (k : Fin n →₀ ℕ) :
    MvPowerSeries.coeff k (lagrangeGoodLHS f g φ) =
      MvPowerSeries.coeff k (φ * ∏ i : Fin n, f i ^ k i) :=
  lagrangeGood_formula_unique f g hg φ k

/-- Lagrange–Good formula for multivariate formal power series over `ℂ`. -/
theorem lagrangeGood_formula_complex {n : ℕ} (f g : Fin n → MvPowerSeries (Fin n) ℂ)
    (hg : ∀ i, g i = X i * subst g (f i)) (φ : MvPowerSeries (Fin n) ℂ) (k : Fin n →₀ ℕ) :
    MvPowerSeries.coeff k (lagrangeGoodLHS f g φ) =
      MvPowerSeries.coeff k (φ * ∏ i : Fin n, f i ^ k i) :=
  lagrangeGood_formula_unique f g hg φ k

end MainTheorems

/-! ### Coupled `n = 2` non-vacuity verification -/

section NonVacuity

private lemma monomial_pair_eq (c : ℝ) (a b : ℕ) :
    (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) c :
        MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, mul_assoc,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one]

private lemma coeff_monomial_pair (c : ℝ) (a b : ℕ) :
    (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) c :
        MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) =
      if a = 1 ∧ b = 1 then c else 0 := by
  rw [MvPolynomial.coeff_monomial]
  have heq : (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b =
      Finsupp.single 0 1 + Finsupp.single 1 1) ↔ (a = 1 ∧ b = 1) := by
    simp [Finsupp.ext_iff, Fin.forall_fin_two]
  simp [heq]

/-- Non-vacuity check on `n = 2`: `existsUnique_lagrangeGoodSol` produces a unique coupled
solution `g`, and `lagrangeGood_formula` evaluates `[X₀ X₁] LHS = 3` cleanly against
`ClassCFun 2`. -/
theorem coupled_two_var_nonvacuity :
    let F_poly : Fin 2 → MvPolynomial (Fin 2) ℝ :=
      fun i ↦ if i = 0 then 1 + MvPolynomial.X 0 + MvPolynomial.X 1 else 1 + 2 * MvPolynomial.X 0
    let φ_poly : MvPolynomial (Fin 2) ℝ := 1 + MvPolynomial.X 0 * MvPolynomial.X 1
    (∃! g : Fin 2 → MvPowerSeries (Fin 2) ℝ,
      ∀ i, g i = X i * subst g (F_poly i : MvPowerSeries (Fin 2) ℝ)) ∧
    MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
      (lagrangeGoodLHS (fun i ↦ (F_poly i : MvPowerSeries (Fin 2) ℝ))
        (lagrangeGoodSol fun i ↦ (F_poly i : MvPowerSeries (Fin 2) ℝ))
        (φ_poly : MvPowerSeries (Fin 2) ℝ)) = 3 ∧
    MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
      (lagrangeGoodLHS (fun i ↦ taylorMvPowerSeries (ClassCFun.cutoffOfMvPolynomial (F_poly i)))
        (lagrangeGoodSol fun i ↦
          taylorMvPowerSeries (ClassCFun.cutoffOfMvPolynomial (F_poly i)))
        (taylorMvPowerSeries (ClassCFun.cutoffOfMvPolynomial φ_poly))) = 3 := by
  intro F_poly φ_poly
  set k : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hk0 : k 0 = 1 := by simp [k]
  have hk1 : k 1 = 1 := by simp [k]
  have hrhs_eval : MvPowerSeries.coeff k
      ((φ_poly : MvPowerSeries (Fin 2) ℝ) *
        ∏ i : Fin 2, (F_poly i : MvPowerSeries (Fin 2) ℝ) ^ k i) = 3 := by
    rw [Fin.prod_univ_two, hk0, hk1, pow_one, pow_one]
    have hpoly : ((φ_poly : MvPowerSeries (Fin 2) ℝ) *
          ((F_poly 0 : MvPowerSeries (Fin 2) ℝ) *
            (F_poly 1 : MvPowerSeries (Fin 2) ℝ))) =
        ((φ_poly * (F_poly 0 * F_poly 1) : MvPolynomial (Fin 2) ℝ) :
          MvPowerSeries (Fin 2) ℝ) := by
      simp
    rw [hpoly, MvPolynomial.coeff_coe]
    have hexpand : φ_poly * (F_poly 0 * F_poly 1) =
        MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 0) 1 +
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 0) 3 +
        MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 1) 1 +
        MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 0) 2 +
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 3 +
        MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 3 +
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 +
        MvPolynomial.monomial (Finsupp.single 0 3 + Finsupp.single 1 1) 2 +
        MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 2) 2 := by
      simp only [monomial_pair_eq]
      dsimp [F_poly, φ_poly]
      simp only [pow_zero, pow_one, mul_one, one_mul, map_ofNat]
      ring
    rw [hexpand]
    simp only [k, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial_pair]
    norm_num
  refine ⟨existsUnique_lagrangeGoodSol _, ?_, ?_⟩
  · rw [lagrangeGood_formula, hrhs_eval]
  · simp only [taylorMvPowerSeries_cutoffOfMvPolynomial]
    rw [lagrangeGood_formula, hrhs_eval]

end NonVacuity

end Papers.arxiv_2311_05654
