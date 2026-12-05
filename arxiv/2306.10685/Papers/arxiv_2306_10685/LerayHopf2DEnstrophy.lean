module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dixi Wang, Cheng Yu, "Learning operators
   for identifying weak solutions to the Navier-Stokes equations", arXiv:2306.10685,
   https://arxiv.org/abs/2306.10685. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10685.GalerkinLipschitz

import PaperLib.Analysis.Fourier.PeriodicSobolev.Gradient
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 2D Periodic Enstrophy Cancellation and Strong Galerkin Convergence (`arXiv:2306.10685`)

This module establishes the 2D enstrophy identity and strong Cauchy convergence of the
2D periodic Galerkin approximations on $\mathbb{T}^2 = (\mathbb{R}/2\pi\mathbb{Z})^2$:

* `stokesConvective_galerkinBasisSumV_laplacian_eq_zero`: exact 2D periodic enstrophy
  cancellation $b(u, u, A u) = 0$ for finite Stokes eigenbasis sums.
* `galerkinSol_two_enstrophy_eq`, `norm_galerkinSol_two_le`,
  `integral_galerkinSol_two_laplacian_le`: 2D Galerkin enstrophy energy equality and uniform
  $H^1$ / $H^2$ a priori bounds for initial data in $V$.
* `exists_cauchy_galerkinSol_two`, `cauchySeq_galerkinSolOp_two`,
  `exists_uniform_cauchy_galerkinSol_two_toL2`: strong Cauchy convergence of 2D Galerkin
  approximations in $Y = L^2(0, T; V)$ and $C([0, T]; H)$ for every $u_0 \in H$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real UnitAddTorus

namespace Papers.arxiv_2306_10685

/-! ### 1. Smooth Torus Calculus and 2D Enstrophy Cancellation -/

section EnstrophyCancellation

private abbrev pDeriv2 (g : UnitAddTorus (Fin 2) → ℝ) (i : Fin 2) :
    UnitAddTorus (Fin 2) → ℝ :=
  UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) g i

private def lap2 (g : UnitAddTorus (Fin 2) → ℝ) (z : UnitAddTorus (Fin 2)) : ℝ :=
  ∑ r : Fin 2, pDeriv2 (pDeriv2 g r) r z

private theorem exists_torusLift_preimage2 (z : UnitAddTorus (Fin 2)) :
    ∃ y : Fin 2 → ℝ, (fun r ↦ (y r : UnitAddCircle)) = z :=
  ⟨fun r ↦ Quotient.out (z r), funext fun r ↦ Quotient.out_eq (z r)⟩

private theorem torusLift_pDeriv2 {g : UnitAddTorus (Fin 2) → ℝ}
    (hg : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift g)) (i : Fin 2) :
    TauCeti.UnitAddTorus.torusLift (pDeriv2 g i) =
      fun y ↦ (2 * Real.pi)⁻¹ * fderiv ℝ (TauCeti.UnitAddTorus.torusLift g) y (Pi.single i 1) := by
  ext y
  rw [TauCeti.UnitAddTorus.torusLift_apply, pDeriv2, UnitAddTorus.scaledTorusPartDeriv_apply]
  exact congrArg ((2 * Real.pi)⁻¹ * ·)
    (TauCeti.UnitAddTorus.torusPartDeriv_coe_eq_fderiv ((hg.differentiable (by simp)) y))

private theorem contDiff_torusLift_pDeriv2 {g : UnitAddTorus (Fin 2) → ℝ}
    (hg : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift g)) (i : Fin 2) :
    ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift (pDeriv2 g i)) := by
  rw [torusLift_pDeriv2 (hg.of_le (by simp))]
  exact contDiff_const.mul
    ((hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const)

private theorem torusLift_add {f g : UnitAddTorus (Fin 2) → ℝ} :
    TauCeti.UnitAddTorus.torusLift (fun w ↦ f w + g w) =
      fun y ↦ TauCeti.UnitAddTorus.torusLift f y + TauCeti.UnitAddTorus.torusLift g y := by
  ext y; simp only [TauCeti.UnitAddTorus.torusLift_apply]

private theorem torusLift_neg {f : UnitAddTorus (Fin 2) → ℝ} :
    TauCeti.UnitAddTorus.torusLift (fun w ↦ -f w) =
      fun y ↦ -TauCeti.UnitAddTorus.torusLift f y := by
  ext y; simp only [TauCeti.UnitAddTorus.torusLift_apply]

private theorem torusLift_sub {f g : UnitAddTorus (Fin 2) → ℝ} :
    TauCeti.UnitAddTorus.torusLift (fun w ↦ f w - g w) =
      fun y ↦ TauCeti.UnitAddTorus.torusLift f y - TauCeti.UnitAddTorus.torusLift g y := by
  ext y; simp only [TauCeti.UnitAddTorus.torusLift_apply]

private theorem torusLift_mul {f g : UnitAddTorus (Fin 2) → ℝ} :
    TauCeti.UnitAddTorus.torusLift (fun w ↦ f w * g w) =
      fun y ↦ TauCeti.UnitAddTorus.torusLift f y * TauCeti.UnitAddTorus.torusLift g y := by
  ext y; simp only [TauCeti.UnitAddTorus.torusLift_apply]

private theorem torusLift_const_mul (c : ℝ) {f : UnitAddTorus (Fin 2) → ℝ} :
    TauCeti.UnitAddTorus.torusLift (fun w ↦ c * f w) =
      fun y ↦ c * TauCeti.UnitAddTorus.torusLift f y := by
  ext y; simp only [TauCeti.UnitAddTorus.torusLift_apply]

private theorem torusLift_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → UnitAddTorus (Fin 2) → ℝ) :
    TauCeti.UnitAddTorus.torusLift (fun w ↦ ∑ k ∈ s, F k w) =
      fun y ↦ ∑ k ∈ s, TauCeti.UnitAddTorus.torusLift (F k) y := by
  ext y; simp only [TauCeti.UnitAddTorus.torusLift_apply]

private theorem contDiff_torusLift_lap2 {g : UnitAddTorus (Fin 2) → ℝ}
    (hg : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift g)) :
    ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift (lap2 g)) := by
  rw [show lap2 g = fun w ↦ ∑ r : Fin 2, pDeriv2 (pDeriv2 g r) r w from rfl, torusLift_finset_sum]
  exact ContDiff.sum fun r _ ↦ contDiff_torusLift_pDeriv2 (contDiff_torusLift_pDeriv2 hg r) r

private theorem pDeriv2_comm {g : UnitAddTorus (Fin 2) → ℝ}
    (hg : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift g)) (i j : Fin 2)
    (z : UnitAddTorus (Fin 2)) :
    pDeriv2 (pDeriv2 g i) j z = pDeriv2 (pDeriv2 g j) i z := by
  obtain ⟨y, rfl⟩ := exists_torusLift_preimage2 z
  have hstep (a b : Fin 2) :
      pDeriv2 (pDeriv2 g a) b (fun r ↦ (y r : UnitAddCircle)) =
        (2 * Real.pi)⁻¹ * ((2 * Real.pi)⁻¹ *
          fderiv ℝ (fderiv ℝ (TauCeti.UnitAddTorus.torusLift g)) y
            (Pi.single b 1) (Pi.single a 1)) := by
    have ha := contDiff_torusLift_pDeriv2 hg a
    have h1 := congrFun (torusLift_pDeriv2 (ha.of_le (by simp)) b) y
    rw [TauCeti.UnitAddTorus.torusLift_apply] at h1
    rw [h1, torusLift_pDeriv2 (hg.of_le (by simp)) a]
    have hF : HasFDerivAt (fderiv ℝ (TauCeti.UnitAddTorus.torusLift g))
        (fderiv ℝ (fderiv ℝ (TauCeti.UnitAddTorus.torusLift g)) y) y :=
      (((hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)) y).hasFDerivAt
    have hApp : HasFDerivAt
        (fun x ↦ (2 * Real.pi)⁻¹ * fderiv ℝ (TauCeti.UnitAddTorus.torusLift g) x (Pi.single a 1))
        ((2 * Real.pi)⁻¹ • ((ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ (TauCeti.UnitAddTorus.torusLift g)) y))) y :=
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ))).hasFDerivAt.comp y hF).const_mul _
    rw [hApp.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul]
  rw [hstep i j, hstep j i,
    (hg.contDiffAt.isSymmSndFDerivAt (by simp)) (Pi.single j 1) (Pi.single i 1)]

private theorem pDeriv2_add {f g : UnitAddTorus (Fin 2) → ℝ}
    (hf : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift f))
    (hg : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift g)) (i : Fin 2)
    (z : UnitAddTorus (Fin 2)) :
    pDeriv2 (fun w ↦ f w + g w) i z = pDeriv2 f i z + pDeriv2 g i z := by
  obtain ⟨y, rfl⟩ := exists_torusLift_preimage2 z
  have hfg : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift (fun w ↦ f w + g w)) := by
    rw [torusLift_add]; exact hf.add hg
  have h1 := congrFun (torusLift_pDeriv2 hfg i) y
  have h2 := congrFun (torusLift_pDeriv2 hf i) y
  have h3 := congrFun (torusLift_pDeriv2 hg i) y
  rw [TauCeti.UnitAddTorus.torusLift_apply] at h1 h2 h3
  rw [h1, h2, h3, torusLift_add,
    fderiv_fun_add ((hf.differentiable (by simp)) y) ((hg.differentiable (by simp)) y)]
  simp only [add_apply]; ring

private theorem pDeriv2_const_mul (c : ℝ) {f : UnitAddTorus (Fin 2) → ℝ}
    (hf : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift f)) (i : Fin 2)
    (z : UnitAddTorus (Fin 2)) :
    pDeriv2 (fun w ↦ c * f w) i z = c * pDeriv2 f i z := by
  obtain ⟨y, rfl⟩ := exists_torusLift_preimage2 z
  have hcf : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift (fun w ↦ c * f w)) := by
    rw [torusLift_const_mul]; exact contDiff_const.mul hf
  have h1 := congrFun (torusLift_pDeriv2 hcf i) y
  have h2 := congrFun (torusLift_pDeriv2 hf i) y
  rw [TauCeti.UnitAddTorus.torusLift_apply] at h1 h2
  rw [h1, h2, torusLift_const_mul]
  have hsm : (fun x ↦ c * TauCeti.UnitAddTorus.torusLift f x) =
      c • TauCeti.UnitAddTorus.torusLift f := rfl
  rw [hsm, fderiv_const_smul ((hf.differentiable (by simp)) y)]
  simp only [smul_apply, smul_eq_mul]; ring

private theorem pDeriv2_neg {f : UnitAddTorus (Fin 2) → ℝ}
    (hf : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift f)) (i : Fin 2)
    (z : UnitAddTorus (Fin 2)) :
    pDeriv2 (fun w ↦ -f w) i z = -pDeriv2 f i z := by
  have h : (fun w ↦ -f w) = fun w ↦ (-1 : ℝ) * f w := by ext w; ring
  rw [h, pDeriv2_const_mul (-1) hf i z]; ring

private theorem pDeriv2_sub {f g : UnitAddTorus (Fin 2) → ℝ}
    (hf : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift f))
    (hg : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift g)) (i : Fin 2)
    (z : UnitAddTorus (Fin 2)) :
    pDeriv2 (fun w ↦ f w - g w) i z = pDeriv2 f i z - pDeriv2 g i z := by
  have h : (fun w ↦ f w - g w) = fun w ↦ f w + -g w := by ext w; ring
  have hng : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift (fun w ↦ -g w)) := by
    rw [torusLift_neg]; exact hg.neg
  rw [h, pDeriv2_add hf hng i z, pDeriv2_neg hg i z]; ring

private theorem pDeriv2_zero (i : Fin 2) (z : UnitAddTorus (Fin 2)) :
    pDeriv2 (fun _ ↦ (0 : ℝ)) i z = 0 := by
  simp [pDeriv2, UnitAddTorus.scaledTorusPartDeriv_apply, TauCeti.UnitAddTorus.torusPartDeriv_apply]

private theorem pDeriv2_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → UnitAddTorus (Fin 2) → ℝ)
    (hF : ∀ k ∈ s, ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift (F k))) (i : Fin 2)
    (z : UnitAddTorus (Fin 2)) :
    pDeriv2 (fun w ↦ ∑ k ∈ s, F k w) i z = ∑ k ∈ s, pDeriv2 (F k) i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, pDeriv2_zero]
  | @insert a s ha ih =>
    have hfun : (fun w ↦ ∑ k ∈ insert a s, F k w) = fun w ↦ F a w + ∑ k ∈ s, F k w :=
      funext fun w ↦ Finset.sum_insert ha
    have hFs : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift (fun w ↦ ∑ k ∈ s, F k w)) := by
      rw [torusLift_finset_sum]
      exact ContDiff.sum fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
    rw [hfun, pDeriv2_add (hF a (Finset.mem_insert_self _ _)) hFs i z,
      Finset.sum_insert ha, ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)]

private theorem pDeriv2_lap2 {g : UnitAddTorus (Fin 2) → ℝ}
    (hg : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift g)) (i : Fin 2)
    (z : UnitAddTorus (Fin 2)) :
    pDeriv2 (lap2 g) i z = lap2 (pDeriv2 g i) z := by
  rw [show lap2 g = fun w ↦ ∑ r : Fin 2, pDeriv2 (pDeriv2 g r) r w from rfl,
    pDeriv2_finset_sum Finset.univ _ (fun r _ ↦
      (contDiff_torusLift_pDeriv2 (contDiff_torusLift_pDeriv2 hg r) r).of_le (by simp)) i z]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [pDeriv2_comm (contDiff_torusLift_pDeriv2 hg r) r i z]
  congr 1; funext w; exact pDeriv2_comm hg r i w

private theorem lap2_finset_sum {ι : Type*} (s : Finset ι) (F : ι → UnitAddTorus (Fin 2) → ℝ)
    (hF : ∀ k ∈ s, ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift (F k)))
    (z : UnitAddTorus (Fin 2)) :
    lap2 (fun w ↦ ∑ k ∈ s, F k w) z = ∑ k ∈ s, lap2 (F k) z := by
  dsimp only [lap2]
  have hd1 (r : Fin 2) : pDeriv2 (fun w ↦ ∑ k ∈ s, F k w) r =
      fun w ↦ ∑ k ∈ s, pDeriv2 (F k) r w :=
    funext fun w ↦ pDeriv2_finset_sum s F (fun k hk ↦ (hF k hk).of_le (by simp)) r w
  have hd2 (r : Fin 2) : pDeriv2 (pDeriv2 (fun w ↦ ∑ k ∈ s, F k w) r) r z =
      ∑ k ∈ s, pDeriv2 (pDeriv2 (F k) r) r z := by
    rw [hd1 r]
    exact pDeriv2_finset_sum s _ (fun k hk ↦ (contDiff_torusLift_pDeriv2 (hF k hk) r).of_le
      (by simp)) r z
  simp_rw [hd2]; exact Finset.sum_comm

private theorem lap2_const_mul (c : ℝ) {g : UnitAddTorus (Fin 2) → ℝ}
    (hg : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift g)) (z : UnitAddTorus (Fin 2)) :
    lap2 (fun w ↦ c * g w) z = c * lap2 g z := by
  dsimp only [lap2]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hd : pDeriv2 (fun w ↦ c * g w) r = fun w ↦ c * pDeriv2 g r w :=
    funext fun w ↦ pDeriv2_const_mul c (hg.of_le (by simp)) r w
  rw [hd, pDeriv2_const_mul c ((contDiff_torusLift_pDeriv2 hg r).of_le (by simp)) r z]

private theorem integral_fin2_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Fin 2 → α → ℝ) (hf : ∀ r : Fin 2, Integrable (f r) μ) :
    ∫ z, (∑ r : Fin 2, f r z) ∂μ = ∑ r : Fin 2, ∫ z, f r z ∂μ := by
  simp only [Fin.sum_univ_two]
  exact integral_add (hf 0) (hf 1)

private theorem integral_lap2_eq_zero {g : UnitAddTorus (Fin 2) → ℝ}
    (hg : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift g)) :
    ∫ z, lap2 g z ∂(UnitAddTorus.periodicBoxMeasure 2 (2 * Real.pi)) = 0 := by
  dsimp only [lap2]
  rw [integral_fin2_sum _ fun r ↦
    (UnitAddTorus.continuous_scaledTorusPartDeriv (2 * Real.pi)
      ((contDiff_torusLift_pDeriv2 hg r).of_le (by simp)) r
      ).integrable_of_hasCompactSupport (.of_compactSpace _)]
  exact Finset.sum_eq_zero fun r _ ↦
    UnitAddTorus.integral_scaledTorusPartDeriv_eq_zero Real.two_pi_pos.le
      ((contDiff_torusLift_pDeriv2 hg r).of_le (by simp)) r

private theorem integral_neg_lap2_mul {f g : UnitAddTorus (Fin 2) → ℝ}
    (hf : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift f))
    (hg : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift g)) :
    ∫ z, (-lap2 f z) * g z ∂(UnitAddTorus.periodicBoxMeasure 2 (2 * Real.pi)) =
      ∑ r : Fin 2, ∫ z, pDeriv2 f r z * pDeriv2 g r z
        ∂(UnitAddTorus.periodicBoxMeasure 2 (2 * Real.pi)) := by
  let μ := UnitAddTorus.periodicBoxMeasure 2 (2 * Real.pi)
  have hg_cont : Continuous g := TauCeti.UnitAddTorus.continuous_of_contDiff_torusLift hg
  have hint (r : Fin 2) : Integrable (fun z ↦ pDeriv2 (pDeriv2 f r) r z * g z) μ :=
    ((UnitAddTorus.continuous_scaledTorusPartDeriv (2 * Real.pi)
      ((contDiff_torusLift_pDeriv2 hf r).of_le (by simp)) r).mul hg_cont
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hrew : (fun z ↦ (-lap2 f z) * g z) =
      fun z ↦ -(∑ r : Fin 2, pDeriv2 (pDeriv2 f r) r z * g z) := by
    ext z; dsimp only [lap2]; rw [neg_mul, Finset.sum_mul]
  rw [hrew, integral_neg, integral_fin2_sum _ hint, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 : (∫ z, pDeriv2 (pDeriv2 f r) r z * g z ∂μ) =
      ∫ z, g z * pDeriv2 (pDeriv2 f r) r z ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦ mul_comm _ _)
  have h2 := UnitAddTorus.integral_mul_scaledTorusPartDeriv Real.two_pi_pos.le hg
    ((contDiff_torusLift_pDeriv2 hf r).of_le (by simp)) r
  have h3 : (∫ z, pDeriv2 g r z * pDeriv2 f r z ∂μ) =
      ∫ z, pDeriv2 f r z * pDeriv2 g r z ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦ mul_comm _ _)
  rw [h1]; change -(∫ z, g z * UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (pDeriv2 f r) r z
    ∂μ) = _
  rw [h2, neg_neg, ← h3]

private theorem inner_smoothPeriodicDivFreeToV2 (u : V 2)
    (U : UnitAddTorus (Fin 2) → Fin 2 → ℝ)
    (hU_cd : ∀ i : Fin 2, ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift fun z ↦ U z i))
    (hU_rep : ∀ i : Fin 2, ((u.comp i).val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[
      UnitAddTorus.periodicBoxMeasure 2 (2 * Real.pi)] fun z ↦ U z i)
    (F : UnitAddTorus (Fin 2) → Fin 2 → ℝ)
    (hF_smooth : ∀ i : Fin 2, UnitAddTorus.IsSmoothPeriodicTorus 2 (2 * Real.pi) (fun z ↦ F z i))
    (hF_div : ∀ z, UnitAddTorus.smoothPeriodicDiv 2 (2 * Real.pi) F z = 0)
    (hF_mean : ∀ i : Fin 2,
      ∫ z, F z i ∂(UnitAddTorus.periodicBoxMeasure 2 (2 * Real.pi)) = 0) :
    ⟪u, smoothPeriodicDivFreeToV 2 F hF_smooth hF_div hF_mean⟫_ℝ =
      ∑ i : Fin 2, ∑ r : Fin 2, ∫ z,
        pDeriv2 (fun w ↦ U w i) r z * pDeriv2 (fun w ↦ F w i) r z
          ∂(UnitAddTorus.periodicBoxMeasure 2 (2 * Real.pi)) := by
  let fV := smoothPeriodicDivFreeToV 2 F hF_smooth hF_div hF_mean
  rw [UnitAddTorus.PeriodicSolenoidalH1.inner_eq_periodicVecGradInner,
    UnitAddTorus.periodicVecGradInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← UnitAddTorus.sum_inner_periodicPartialDerivL2_eq_periodicGradInner]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hpd (g : UnitAddTorus.PeriodicSobolev 2 (2 * Real.pi) 1) :
      UnitAddTorus.periodicPartialDerivL2 2 (2 * Real.pi) r g =
        UnitAddTorus.periodicPartDeriv r g := by
    refine UnitAddTorus.eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [UnitAddTorus.torusCosCoeff_periodicPartialDerivL2,
        UnitAddTorus.torusCosCoeff_periodicPartDeriv]; ring
    · rw [UnitAddTorus.torusSinCoeff_periodicPartialDerivL2,
        UnitAddTorus.torusSinCoeff_periodicPartDeriv]
  rw [hpd, hpd, L2.inner_def]
  have hF_rep : ((fV.comp i).val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[
      UnitAddTorus.periodicBoxMeasure 2 (2 * Real.pi)] fun z ↦ F z i := by
    have h := smoothPeriodicDivFreeToV_toL2_comp_ae_eq 2 F hF_smooth hF_div hF_mean i
    rwa [UnitAddTorus.PeriodicSolenoidalH1.toL2_comp, UnitAddTorus.PeriodicSobolev.toL2_apply] at h
  refine integral_congr_ae ?_
  filter_upwards [UnitAddTorus.periodicPartDeriv_ae_eq_scaledTorusPartDeriv (hU_cd i) (u.comp i)
      (hU_rep i) r,
    UnitAddTorus.periodicPartDeriv_ae_eq_scaledTorusPartDeriv
      ((hF_smooth i).contDiff_one_torusLift Real.two_pi_pos.ne') (fV.comp i) hF_rep r] with z h1 h2
  simp only [← UnitAddTorus.PeriodicSolenoidalH1.comp_def] at h1 h2 ⊢
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem stokesEigenbasisSmoothRep_laplacian (n : ℕ) (j : Fin 2)
    (z : UnitAddTorus (Fin 2)) :
    lap2 (fun w ↦ UnitAddTorus.stokesEigenbasisSmoothRep 2 (by norm_num) (2 * Real.pi) n w j) z =
      -UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) n *
        UnitAddTorus.stokesEigenbasisSmoothRep 2 (by norm_num) (2 * Real.pi) n z j := by
  let wn := UnitAddTorus.stokesEigenbasisSmoothRep 2 (by norm_num) (2 * Real.pi) n
  let lam := UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) n
  let μ := UnitAddTorus.periodicBoxMeasure 2 (2 * Real.pi)
  have hwn_cd (i : Fin 2) : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift fun w ↦ wn w i) :=
    (UnitAddTorus.isSmoothPeriodicTorus_iff_contDiff_torusLift Real.two_pi_pos.ne' _).1
      (UnitAddTorus.isSmoothPeriodicTorus_stokesEigenbasisSmoothRep 2 (by norm_num)
        Real.two_pi_pos.ne' n i)
  let F : UnitAddTorus (Fin 2) → Fin 2 → ℝ := fun w i ↦ -lap2 (fun y ↦ wn y i) w - lam * wn w i
  have hF_cd (i : Fin 2) : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift fun w ↦ F w i) := by
    dsimp only [F]
    rw [torusLift_sub, torusLift_neg, torusLift_const_mul]
    exact (contDiff_torusLift_lap2 (hwn_cd i)).neg.sub (contDiff_const.mul (hwn_cd i))
  have hF_smooth (i : Fin 2) : UnitAddTorus.IsSmoothPeriodicTorus 2 (2 * Real.pi) (fun w ↦ F w i) :=
    (UnitAddTorus.isSmoothPeriodicTorus_iff_contDiff_torusLift Real.two_pi_pos.ne' _).2 (hF_cd i)
  have hF_mean (i : Fin 2) : ∫ w, F w i ∂μ = 0 := by
    have h1 : Integrable (fun w ↦ -lap2 (fun y ↦ wn y i) w) μ :=
      (TauCeti.UnitAddTorus.continuous_of_contDiff_torusLift
        ((contDiff_torusLift_lap2 (hwn_cd i)).of_le (by simp))).neg.integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have h2 : Integrable (fun w ↦ wn w i) μ :=
      ((UnitAddTorus.isSmoothPeriodicTorus_stokesEigenbasisSmoothRep 2 (by norm_num)
        Real.two_pi_pos.ne' n i).continuous Real.two_pi_pos.ne').integrable_of_hasCompactSupport
        (.of_compactSpace _)
    dsimp only [F]
    rw [integral_sub h1 (h2.const_mul lam), integral_neg, integral_const_mul,
      integral_lap2_eq_zero (hwn_cd i),
      UnitAddTorus.integral_stokesEigenbasisSmoothRep_eq_zero 2 (by norm_num)
        Real.two_pi_pos.le n i]
    ring
  have hF_div (w : UnitAddTorus (Fin 2)) : UnitAddTorus.smoothPeriodicDiv 2 (2 * Real.pi) F w =
    0 := by
    rw [UnitAddTorus.smoothPeriodicDiv_apply]
    have hterm (i : Fin 2) :
        pDeriv2 (fun y ↦ F y i) i w =
          -lap2 (pDeriv2 (fun y ↦ wn y i) i) w - lam * pDeriv2 (fun y ↦ wn y i) i w := by
      have hcd1 : ContDiff ℝ 1
          (TauCeti.UnitAddTorus.torusLift fun y ↦ -lap2 (fun x ↦ wn x i) y) := by
        rw [torusLift_neg]; exact (contDiff_torusLift_lap2 (hwn_cd i)).neg.of_le (by simp)
      have hcd2 : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift fun y ↦ lam * wn y i) := by
        rw [torusLift_const_mul]; exact (contDiff_const.mul (hwn_cd i)).of_le (by simp)
      dsimp only [F]
      rw [pDeriv2_sub hcd1 hcd2 i w,
        pDeriv2_neg ((contDiff_torusLift_lap2 (hwn_cd i)).of_le (by simp)) i w,
        pDeriv2_const_mul lam ((hwn_cd i).of_le (by simp)) i w, pDeriv2_lap2 (hwn_cd i) i w]
    change ∑ i : Fin 2, pDeriv2 (fun y ↦ F y i) i w = 0
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have hdiv0 : (fun y ↦ ∑ i : Fin 2, pDeriv2 (fun x ↦ wn x i) i y) = fun _ ↦ 0 :=
      funext fun y ↦ by
      simpa only [UnitAddTorus.smoothPeriodicDiv_apply] using
        UnitAddTorus.smoothPeriodicDiv_stokesEigenbasisSmoothRep 2 (by norm_num) (2 * Real.pi) n y
    rw [← lap2_finset_sum Finset.univ _ (fun i _ ↦ contDiff_torusLift_pDeriv2 (hwn_cd i) i) w,
      hdiv0, congrFun hdiv0 w, mul_zero, sub_zero, neg_eq_zero]
    simp [lap2]
  let fV : V 2 := smoothPeriodicDivFreeToV 2 F hF_smooth hF_div hF_mean
  let en : V 2 := UnitAddTorus.stokesEigenbasisH1 2 (by norm_num) (2 * Real.pi) n
  have hen_rep (i : Fin 2) :
      ((en.comp i).val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[μ] fun w ↦ wn w i := by
    rw [← UnitAddTorus.PeriodicSobolev.toL2_apply, ← UnitAddTorus.PeriodicSolenoidalH1.toL2_comp,
      UnitAddTorus.stokesEigenbasisH1_toL2]
    exact UnitAddTorus.stokesEigenbasis_comp_ae_eq_smoothRep 2 (by norm_num) (2 * Real.pi) n i
  have hfV_rep (i : Fin 2) :
      ((fV.toL2.comp i : Lp ℝ 2 μ) : UnitAddTorus (Fin 2) → ℝ) =ᵐ[μ] fun w ↦ F w i :=
    smoothPeriodicDivFreeToV_toL2_comp_ae_eq 2 F hF_smooth hF_div hF_mean i
  have hnorm_sq : ‖fV.toL2‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, UnitAddTorus.PeriodicSolenoidalL2.inner_eq]
    have hF_sq : ∑ i : Fin 2, ⟪fV.toL2.comp i, fV.toL2.comp i⟫_ℝ =
        ∑ i : Fin 2, ∫ w, F w i * F w i ∂μ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [L2.inner_def]
      refine integral_congr_ae ((hfV_rep i).mono fun w hw ↦ ?_)
      dsimp only; rw [hw, RCLike.inner_apply, conj_trivial]
    have hIBP (i : Fin 2) :
        ∫ w, F w i * F w i ∂μ =
          (∑ r : Fin 2, ∫ w, pDeriv2 (fun y ↦ wn y i) r w * pDeriv2 (fun y ↦ F y i) r w ∂μ) -
            lam * ∫ w, wn w i * F w i ∂μ := by
      have hF_cont : Continuous (fun w ↦ F w i) := (hF_smooth i).continuous Real.two_pi_pos.ne'
      have h1 : Integrable (fun w ↦ (-lap2 (fun y ↦ wn y i) w) * F w i) μ :=
        ((TauCeti.UnitAddTorus.continuous_of_contDiff_torusLift
          ((contDiff_torusLift_lap2 (hwn_cd i)).of_le (by simp))).neg.mul hF_cont
          ).integrable_of_hasCompactSupport (.of_compactSpace _)
      have h2 : Integrable (fun w ↦ wn w i * F w i) μ :=
        (((UnitAddTorus.isSmoothPeriodicTorus_stokesEigenbasisSmoothRep 2 (by norm_num)
          Real.two_pi_pos.ne' n i).continuous Real.two_pi_pos.ne').mul hF_cont
          ).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hsplit : (fun w ↦ F w i * F w i) =
          fun w ↦ (-lap2 (fun y ↦ wn y i) w) * F w i - lam * (wn w i * F w i) := by
        ext w; dsimp only [F]; ring
      rw [hsplit, integral_sub h1 (h2.const_mul lam), integral_const_mul,
        integral_neg_lap2_mul (hwn_cd i) ((hF_cd i).of_le (by simp))]
    have hL2_inner : ⟪en.toL2, fV.toL2⟫_ℝ = ∑ i : Fin 2, ∫ w, wn w i * F w i ∂μ := by
      rw [UnitAddTorus.PeriodicSolenoidalL2.inner_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [L2.inner_def]
      have hae_en := hen_rep i
      rw [← UnitAddTorus.PeriodicSobolev.toL2_apply,
        ← UnitAddTorus.PeriodicSolenoidalH1.toL2_comp] at hae_en
      refine integral_congr_ae ?_
      filter_upwards [hae_en, hfV_rep i] with w hw1 hw2
      rw [hw1, hw2]; simp [RCLike.inner_apply, mul_comm]
    rw [hF_sq]; simp_rw [hIBP]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hL2_inner,
      ← inner_smoothPeriodicDivFreeToV2 en wn (fun i ↦ (hwn_cd i).of_le (by simp)) hen_rep
        F hF_smooth hF_div hF_mean]
    dsimp only [en, lam]
    rw [UnitAddTorus.inner_stokesEigenbasisH1_left, UnitAddTorus.stokesEigenbasisH1_toL2, sub_self]
  have hfV0 : fV.toL2 = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_sq)
  have hae0 : (fun w ↦ F w j) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
    have h1 := hfV_rep j
    rw [hfV0, UnitAddTorus.PeriodicSolenoidalL2.comp_zero] at h1
    exact (UnitAddTorus.ae_periodicBoxMeasure_iff Real.two_pi_pos).1
      (h1.symm.trans (Lp.coeFn_zero ℝ 2 μ))
  have hFz : F z j = 0 :=
    congrFun ((((hF_smooth j).continuous Real.two_pi_pos.ne').ae_eq_iff_eq volume
      continuous_const).1 hae0) z
  dsimp only [F] at hFz; linarith

private theorem sum_cube_div_zero {a b c d : ℝ} (h : a + d = 0) :
    (a * a * a + c * a * c + (a * b * b + c * b * d)) +
      (b * c * a + d * c * c + (b * d * b + d * d * d)) = 0 := by
  linear_combination (a ^ 2 - a * d + d ^ 2 + b ^ 2 + c ^ 2 + b * c) * h

private theorem smoothRep_galerkinBasisSumV_two (m : ℕ) (a : EuclideanSpace ℝ (Fin m)) (j : Fin 2) :
    (((galerkinBasisSumV 2 (by norm_num) m a).comp j).val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[
      UnitAddTorus.periodicBoxMeasure 2 (2 * Real.pi)]
      fun z ↦ ∑ k : Fin m, a k *
        UnitAddTorus.stokesEigenbasisSmoothRep 2 (by norm_num) (2 * Real.pi) k.1 z j := by
  let μ := UnitAddTorus.periodicBoxMeasure 2 (2 * Real.pi)
  rw [← UnitAddTorus.PeriodicSobolev.toL2_apply, ← UnitAddTorus.PeriodicSolenoidalH1.toL2_comp,
    galerkinBasisSumV_toL2, decoderH_def]
  have hcomp : ∀ s : Finset (Fin m),
      (∑ k ∈ s, a k • UnitAddTorus.stokesEigenbasis 2 (by norm_num) (2 * Real.pi) k.1).comp j =
      ∑ k ∈ s, a k • (UnitAddTorus.stokesEigenbasis 2 (by norm_num) (2 * Real.pi) k.1).comp j := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp [UnitAddTorus.PeriodicSolenoidalL2.comp_zero]
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, UnitAddTorus.PeriodicSolenoidalL2.comp_add,
        UnitAddTorus.PeriodicSolenoidalL2.comp_smul, ih]
  rw [hcomp Finset.univ]
  have hsum_ae : ∀ s : Finset (Fin m),
      ((∑ k ∈ s, a k • (UnitAddTorus.stokesEigenbasis 2 (by norm_num) (2 * Real.pi) k.1).comp j :
        Lp ℝ 2 μ) : UnitAddTorus (Fin 2) → ℝ) =ᵐ[μ]
      fun z ↦ ∑ k ∈ s, a k *
        UnitAddTorus.stokesEigenbasisSmoothRep 2 (by norm_num) (2 * Real.pi) k.1 z j := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (Lp.coeFn_zero ℝ 2 μ).mono fun _ hz ↦ hz
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx]
      filter_upwards [Lp.coeFn_add
          (a x • (UnitAddTorus.stokesEigenbasis 2 (by norm_num) (2 * Real.pi) x.1).comp j)
          (∑ k ∈ s, a k • (UnitAddTorus.stokesEigenbasis 2 (by norm_num) (2 * Real.pi) k.1).comp j),
        Lp.coeFn_smul (a x)
          ((UnitAddTorus.stokesEigenbasis 2 (by norm_num) (2 * Real.pi) x.1).comp j),
        UnitAddTorus.stokesEigenbasis_comp_ae_eq_smoothRep 2 (by norm_num) (2 * Real.pi) x.1 j, ih]
        with z hadd hsmul hrep hih
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hrep, hih, Finset.sum_insert hx]
  exact hsum_ae Finset.univ

/-- Exact 2D periodic enstrophy cancellation: $b(u, u, A u) = 0$ for every finite Stokes
eigenbasis combination $u = \sum_{k < m} c_k w_k$ on $\mathbb{T}^2$. -/
theorem stokesConvective_galerkinBasisSumV_laplacian_eq_zero (m : ℕ)
    (c : EuclideanSpace ℝ (Fin m)) :
    UnitAddTorus.stokesConvective
      (galerkinBasisSumV 2 (by norm_num) m c)
      (galerkinBasisSumV 2 (by norm_num) m c)
      (galerkinBasisSumV 2 (by norm_num) m
        (WithLp.toLp 2 fun k ↦
          UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) k.1 * c k)) = 0 := by
  let μ := UnitAddTorus.periodicBoxMeasure 2 (2 * Real.pi)
  let ac : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun k ↦ UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) k.1 * c k
  let U : UnitAddTorus (Fin 2) → Fin 2 → ℝ := fun z j ↦
    ∑ k : Fin m, c k * UnitAddTorus.stokesEigenbasisSmoothRep 2 (by norm_num) (2 * Real.pi) k.1 z j
  let AU : UnitAddTorus (Fin 2) → Fin 2 → ℝ := fun z j ↦
    ∑ k : Fin m, ac k * UnitAddTorus.stokesEigenbasisSmoothRep 2 (by norm_num) (2 * Real.pi) k.1 z j
  have hwn_cd (k : Fin m) (j : Fin 2) :
      ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift fun w ↦
        UnitAddTorus.stokesEigenbasisSmoothRep 2 (by norm_num) (2 * Real.pi) k.1 w j) :=
    (UnitAddTorus.isSmoothPeriodicTorus_iff_contDiff_torusLift Real.two_pi_pos.ne' _).1
      (UnitAddTorus.isSmoothPeriodicTorus_stokesEigenbasisSmoothRep 2 (by norm_num)
        Real.two_pi_pos.ne' k.1 j)
  have hcwn_cd (k : Fin m) (j : Fin 2) :
      ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift fun w ↦
        c k * UnitAddTorus.stokesEigenbasisSmoothRep 2 (by norm_num) (2 * Real.pi) k.1 w j) := by
    rw [torusLift_const_mul]; exact contDiff_const.mul (hwn_cd k j)
  have hU_cd (j : Fin 2) : ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift fun w ↦ U w j) := by
    dsimp only [U]; rw [torusLift_finset_sum]
    exact ContDiff.sum fun k _ ↦ hcwn_cd k j
  have hAU_eq (j : Fin 2) (z : UnitAddTorus (Fin 2)) : AU z j = -lap2 (fun w ↦ U w j) z := by
    dsimp only [U, AU, ac]
    rw [lap2_finset_sum Finset.univ _ (fun k _ ↦ hcwn_cd k j) z, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lap2_const_mul (c k) (hwn_cd k j) z, stokesEigenbasisSmoothRep_laplacian k.1 j z]
    ring
  have hdivU (z : UnitAddTorus (Fin 2)) : ∑ i : Fin 2, pDeriv2 (fun w ↦ U w i) i z = 0 := by
    have hd (i : Fin 2) : pDeriv2 (fun w ↦ U w i) i z =
        ∑ k : Fin m, c k * pDeriv2 (fun y ↦
          UnitAddTorus.stokesEigenbasisSmoothRep 2 (by norm_num) (2 * Real.pi) k.1 y i) i z := by
      dsimp only [U]
      rw [pDeriv2_finset_sum Finset.univ _ (fun k _ ↦ (hcwn_cd k i).of_le (by simp)) i z]
      exact Finset.sum_congr rfl fun k _ ↦ pDeriv2_const_mul (c k)
        ((hwn_cd k i).of_le (by simp)) i z
    simp_rw [hd]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.mul_sum]
    have h0 := UnitAddTorus.smoothPeriodicDiv_stokesEigenbasisSmoothRep 2 (by norm_num)
      (2 * Real.pi) k.1 z
    rw [UnitAddTorus.smoothPeriodicDiv_apply] at h0
    change c k * (∑ i : Fin 2, UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi)
      (fun y ↦ UnitAddTorus.stokesEigenbasisSmoothRep 2 (by norm_num) (2 * Real.pi) k.1 y i) i z) =
        0
    rw [h0, mul_zero]
  rw [UnitAddTorus.stokesConvective_eq_of_smoothRep (smoothRep_galerkinBasisSumV_two m c)
    (fun j ↦ (hU_cd j).of_le (by simp)) (smoothRep_galerkinBasisSumV_two m c)
    (smoothRep_galerkinBasisSumV_two m ac)]
  have hterm (i j : Fin 2) :
      ∫ z, U z i * pDeriv2 (fun w ↦ U w j) i z * AU z j ∂μ =
        ∑ r : Fin 2,
          ((∫ z, pDeriv2 (fun w ↦ U w i) r z * pDeriv2 (fun w ↦ U w j) i z *
              pDeriv2 (fun w ↦ U w j) r z ∂μ) +
            (∫ z, U z i * pDeriv2 (pDeriv2 (fun w ↦ U w j) r) i z *
              pDeriv2 (fun w ↦ U w j) r z ∂μ)) := by
    have hrew : (fun z ↦ U z i * pDeriv2 (fun w ↦ U w j) i z * AU z j) =
        fun z ↦ (-lap2 (fun w ↦ U w j) z) * (U z i * pDeriv2 (fun w ↦ U w j) i z) := by
      ext z; rw [hAU_eq j z]; ring
    have hcd_prod : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift fun w ↦
        U w i * pDeriv2 (fun y ↦ U y j) i w) := by
      rw [torusLift_mul]
      exact ((hU_cd i).mul (contDiff_torusLift_pDeriv2 (hU_cd j) i)).of_le (by simp)
    rw [hrew, integral_neg_lap2_mul (hU_cd j) hcd_prod]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hexpand : (fun z ↦ pDeriv2 (fun w ↦ U w j) r z *
          pDeriv2 (fun w ↦ U w i * pDeriv2 (fun y ↦ U y j) i w) r z) =
        fun z ↦
          (pDeriv2 (fun w ↦ U w i) r z * pDeriv2 (fun w ↦ U w j) i z *
            pDeriv2 (fun w ↦ U w j) r z) +
          (U z i * pDeriv2 (pDeriv2 (fun w ↦ U w j) r) i z * pDeriv2 (fun w ↦ U w j) r z) := by
      ext z
      have hprod := UnitAddTorus.scaledTorusPartDeriv_mul (2 * Real.pi)
        ((hU_cd i).of_le (by simp))
        ((contDiff_torusLift_pDeriv2 (hU_cd j) i).of_le (by simp)) r z
      change pDeriv2 (fun w ↦ U w j) r z *
        UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi)
          (fun w ↦ U w i * pDeriv2 (fun y ↦ U y j) i w) r z = _
      rw [hprod]
      change pDeriv2 (fun w ↦ U w j) r z * (pDeriv2 (fun w ↦ U w i) r z *
        pDeriv2 (fun w ↦ U w j) i z + U z i * pDeriv2 (pDeriv2 (fun w ↦ U w j) i) r z) = _
      rw [pDeriv2_comm (hU_cd j) i r z]; ring
    have h1 : Integrable (fun z ↦ pDeriv2 (fun w ↦ U w i) r z * pDeriv2 (fun w ↦ U w j) i z *
        pDeriv2 (fun w ↦ U w j) r z) μ :=
      (((UnitAddTorus.continuous_scaledTorusPartDeriv (2 * Real.pi)
        ((hU_cd i).of_le (by simp)) r).mul
        (UnitAddTorus.continuous_scaledTorusPartDeriv (2 * Real.pi) ((hU_cd j).of_le (by simp)) i)
        ).mul (UnitAddTorus.continuous_scaledTorusPartDeriv (2 * Real.pi)
          ((hU_cd j).of_le (by simp)) r)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have h2 : Integrable (fun z ↦ U z i * pDeriv2 (pDeriv2 (fun w ↦ U w j) r) i z *
        pDeriv2 (fun w ↦ U w j) r z) μ :=
      (((TauCeti.UnitAddTorus.continuous_of_contDiff_torusLift ((hU_cd i).of_le (by simp))).mul
        (UnitAddTorus.continuous_scaledTorusPartDeriv (2 * Real.pi)
          ((contDiff_torusLift_pDeriv2 (hU_cd j) r).of_le (by simp)) i)).mul
        (UnitAddTorus.continuous_scaledTorusPartDeriv (2 * Real.pi) ((hU_cd j).of_le (by simp)) r)
        ).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [hexpand, integral_add h1 h2]
  change ∑ i : Fin 2, ∑ j : Fin 2, ∫ z, U z i * pDeriv2 (fun w ↦ U w j) i z * AU z j ∂μ = 0
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsum1 : ∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2,
      ∫ z, pDeriv2 (fun w ↦ U w i) r z * pDeriv2 (fun w ↦ U w j) i z *
        pDeriv2 (fun w ↦ U w j) r z ∂μ = 0 := by
    have hint_ijk (i j r : Fin 2) : Integrable (fun z ↦ pDeriv2 (fun w ↦ U w i) r z *
        pDeriv2 (fun w ↦ U w j) i z * pDeriv2 (fun w ↦ U w j) r z) μ :=
      (((UnitAddTorus.continuous_scaledTorusPartDeriv (2 * Real.pi)
        ((hU_cd i).of_le (by simp)) r).mul
        (UnitAddTorus.continuous_scaledTorusPartDeriv (2 * Real.pi) ((hU_cd j).of_le (by simp)) i)
        ).mul (UnitAddTorus.continuous_scaledTorusPartDeriv (2 * Real.pi)
          ((hU_cd j).of_le (by simp)) r)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hint_ij (i j : Fin 2) : Integrable (fun z ↦ ∑ r : Fin 2,
        pDeriv2 (fun w ↦ U w i) r z * pDeriv2 (fun w ↦ U w j) i z *
          pDeriv2 (fun w ↦ U w j) r z) μ := by
      simp_rw [Fin.sum_univ_two]; exact (hint_ijk i j 0).add (hint_ijk i j 1)
    have hint_i (i : Fin 2) : Integrable (fun z ↦ ∑ j : Fin 2, ∑ r : Fin 2,
        pDeriv2 (fun w ↦ U w i) r z * pDeriv2 (fun w ↦ U w j) i z *
          pDeriv2 (fun w ↦ U w j) r z) μ := by
      have h := (hint_ij i 0).add (hint_ij i 1)
      convert h using 1; ext z; exact Fin.sum_univ_two _
    have hcomb : ∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2,
        ∫ z, pDeriv2 (fun w ↦ U w i) r z * pDeriv2 (fun w ↦ U w j) i z *
          pDeriv2 (fun w ↦ U w j) r z ∂μ =
        ∫ z, ∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2,
          pDeriv2 (fun w ↦ U w i) r z * pDeriv2 (fun w ↦ U w j) i z *
            pDeriv2 (fun w ↦ U w j) r z ∂μ := by
      rw [integral_fin2_sum _ hint_i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_fin2_sum _ (hint_ij i)]
      exact Finset.sum_congr rfl fun j _ ↦ (integral_fin2_sum _ fun r ↦ hint_ijk i j r).symm
    rw [hcomb]
    have hpt (z : UnitAddTorus (Fin 2)) :
        ∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2,
          pDeriv2 (fun w ↦ U w i) r z * pDeriv2 (fun w ↦ U w j) i z *
            pDeriv2 (fun w ↦ U w j) r z = 0 := by
      have hd := hdivU z
      simp only [Fin.sum_univ_two] at hd ⊢
      exact sum_cube_div_zero hd
    simp only [hpt, integral_zero]
  have hsum2 : ∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2,
      ∫ z, U z i * pDeriv2 (pDeriv2 (fun w ↦ U w j) r) i z *
        pDeriv2 (fun w ↦ U w j) r z ∂μ = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    let g := pDeriv2 (fun w ↦ U w j) r
    have hg_cd : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift g) :=
      (contDiff_torusLift_pDeriv2 (hU_cd j) r).of_le (by simp)
    have hgg_cd : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift fun w ↦ g w * g w) := by
      rw [torusLift_mul]; exact hg_cd.mul hg_cd
    have hstep (i : Fin 2) :
        ∫ z, U z i * pDeriv2 g i z * g z ∂μ =
          -(1 / 2 : ℝ) * ∫ z, pDeriv2 (fun w ↦ U w i) i z * (g z * g z) ∂μ := by
      have hsq' : (fun z ↦ U z i * pDeriv2 g i z * g z) =
          fun z ↦ (1 / 2 : ℝ) * (U z i *
            UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ g w * g w) i z) := by
        ext z
        rw [UnitAddTorus.scaledTorusPartDeriv_mul (2 * Real.pi) hg_cd hg_cd i z]
        change U z i * pDeriv2 g i z * g z =
          (1 / 2 : ℝ) * (U z i * (pDeriv2 g i z * g z + g z * pDeriv2 g i z))
        ring
      rw [hsq', integral_const_mul,
        UnitAddTorus.integral_mul_scaledTorusPartDeriv Real.two_pi_pos.le
          ((hU_cd i).of_le (by simp)) hgg_cd i]
      ring
    change ∑ i : Fin 2, ∫ z, U z i * pDeriv2 g i z * g z ∂μ = 0
    simp_rw [hstep, ← Finset.mul_sum]
    have hint_g (i : Fin 2) : Integrable (fun z ↦ pDeriv2 (fun w ↦ U w i) i z * (g z * g z)) μ :=
      ((UnitAddTorus.continuous_scaledTorusPartDeriv (2 * Real.pi)
        ((hU_cd i).of_le (by simp)) i).mul
        ((TauCeti.UnitAddTorus.continuous_of_contDiff_torusLift hg_cd).mul
          (TauCeti.UnitAddTorus.continuous_of_contDiff_torusLift hg_cd))
        ).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← integral_fin2_sum _ hint_g]
    have hzero : (fun z ↦ ∑ i : Fin 2, pDeriv2 (fun w ↦ U w i) i z * (g z * g z)) = fun _ ↦ 0 := by
      ext z; rw [← Finset.sum_mul, hdivU z, zero_mul]
    rw [hzero, integral_zero, mul_zero]
  rw [hsum1, hsum2, add_zero]

end EnstrophyCancellation

/-! ### 2. 2D Galerkin Enstrophy Energy Identity and Uniform $H^1$/$H^2$ Bounds -/

section GalerkinEnstrophy

/-- Weighted $H^2$-norm squared $D_2(c) = \sum_{k < m} \lambda_k^2 c_k^2$ of a 2D Galerkin
coefficient vector. -/
def galerkinLaplacianNormSq (m : ℕ) (c : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ k : Fin m, (UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) k.1) ^ 2 * (c k) ^ 2

/-- Definitional unfolding of `galerkinLaplacianNormSq`. -/
theorem galerkinLaplacianNormSq_def (m : ℕ) (c : EuclideanSpace ℝ (Fin m)) :
    galerkinLaplacianNormSq m c =
      ∑ k : Fin m,
        (UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) k.1) ^ 2 * (c k) ^ 2 := by
  rfl

/-- Nonnegativity of `galerkinLaplacianNormSq`. -/
theorem galerkinLaplacianNormSq_nonneg (m : ℕ) (c : EuclideanSpace ℝ (Fin m)) :
    0 ≤ galerkinLaplacianNormSq m c :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Continuity of `galerkinLaplacianNormSq`. -/
theorem continuous_galerkinLaplacianNormSq (m : ℕ) :
    Continuous (galerkinLaplacianNormSq m) := by
  have heq : galerkinLaplacianNormSq m = fun c ↦
      ∑ k : Fin m,
        (UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) k.1) ^ 2 * (c k) ^ 2 :=
    funext (galerkinLaplacianNormSq_def m)
  rw [heq]
  exact continuous_finsetSum Finset.univ fun k _ ↦
    continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) k).pow 2)

/-- Exact 2D Galerkin enstrophy equality on `[0, T]`:
$\|u^m(t)\|_V^2 + 2\nu \int_0^t \|A u^m(s)\|_H^2\,ds = \|u^m(0)\|_V^2$. -/
theorem galerkinSol_two_enstrophy_eq {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 ≤ T) (m : ℕ)
    (u₀ : H 2) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ t‖ ^ 2 +
        2 * ν * ∫ s in (0 : ℝ)..t,
          galerkinLaplacianNormSq m
            (galerkinCoeffSol 2 (by norm_num) (by norm_num) ν T hT m u₀ s) =
      ‖galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ 0‖ ^ 2 := by
  let c := galerkinCoeffSol 2 (by norm_num) (by norm_num) ν T hT m u₀
  let E₁ : ℝ → ℝ := fun s ↦ ‖galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ s‖ ^ 2
  have hE₁_fun : E₁ = fun s ↦ ∑ k : Fin m,
      UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) k.1 * (c s k) ^ 2 :=
    funext fun s ↦ by dsimp only [E₁, c]; rw [galerkinSol_def, norm_sq_galerkinBasisSumV_eq]
  have hcont_E₁ : ContinuousOn E₁ (Set.Icc 0 t) :=
    (((continuousOn_galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀).norm).pow 2).mono
      (Set.Icc_subset_Icc_right ht.2)
  have hderiv : ∀ s ∈ Set.Ioo 0 t,
      HasDerivAt E₁ (-2 * ν * galerkinLaplacianNormSq m (c s)) s := fun s hs ↦ by
    have hd_c := hasDerivAt_galerkinCoeffSol 2 (by norm_num) (by norm_num) hν hT m u₀
      ⟨hs.1, hs.2.trans_le ht.2⟩
    have hcomp (k : Fin m) :
        HasDerivAt (fun r ↦ UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) k.1 *
            (c r k) ^ 2)
          (2 * (UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) k.1 * c s k) *
            galerkinCoeffField 2 (by norm_num) ν m (c s) k) s := by
      have hk0 := hd_c.inner ℝ (hasDerivAt_const s (EuclideanSpace.single k (1 : ℝ)))
      have hk : HasDerivAt (fun r ↦ c r k) (galerkinCoeffField 2 (by norm_num) ν m (c s) k) s := by
        convert hk0 using 1
        · funext r
          dsimp only [c]
          rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
        · dsimp only [c]
          rw [inner_zero_right, zero_add, real_inner_comm, EuclideanSpace.inner_single_left]; simp
      convert (hk.pow 2).const_mul
        (UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) k.1) using 1
      ring
    rw [hE₁_fun]
    convert HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hcomp k using 1
    let ac : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 fun k ↦
        UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) k.1 * c s k
    have hinn : ∑ k : Fin m,
        (UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) k.1 * c s k) *
          galerkinCoeffField 2 (by norm_num) ν m (c s) k =
        ⟪galerkinCoeffField 2 (by norm_num) ν m (c s), ac⟫_ℝ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [ac, RCLike.inner_apply, mul_comm]
    have hfield := inner_galerkinCoeffField 2 (by norm_num) (by norm_num) ν m (c s) ac
    rw [stokesConvective_galerkinBasisSumV_laplacian_eq_zero m (c s), sub_zero,
      inner_galerkinBasisSumV_eq] at hfield
    have hD₂ : ∑ k : Fin m, UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) k.1 *
        (c s k * ac k) = galerkinLaplacianNormSq m (c s) := by
      rw [galerkinLaplacianNormSq_def]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [ac]; ring
    rw [hD₂] at hfield
    have h2 : ∑ k : Fin m,
        2 * (UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) k.1 * c s k) *
          galerkinCoeffField 2 (by norm_num) ν m (c s) k =
        2 * ∑ k : Fin m,
          (UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) k.1 * c s k) *
            galerkinCoeffField 2 (by norm_num) ν m (c s) k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h2, hinn, hfield]; ring
  have hint : IntervalIntegrable
      (fun s ↦ -2 * ν * galerkinLaplacianNormSq m (c s)) volume 0 t :=
    ((continuousOn_const.mul ((continuous_galerkinLaplacianNormSq m).comp_continuousOn
      (continuousOn_galerkinCoeffSol 2 (by norm_num) (by norm_num) ν T hT m u₀))).mono
      (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont_E₁ hderiv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  dsimp only [E₁] at hftc; linarith

private theorem galerkinSol_zero_eq_galerkinProjH1 (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3)
    (ν T : ℝ) (hT : 0 ≤ T) (m : ℕ) (v₀ : V d) :
    galerkinSol d hd hd3 ν T hT m v₀.toL2 0 =
      UnitAddTorus.galerkinProjH1 d hd (2 * Real.pi) m v₀ := by
  rw [galerkinSol_def, galerkinCoeffSol_zero, galerkinBasisSumV_def,
    UnitAddTorus.galerkinProjH1_apply_eq, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [encoderH_apply, real_inner_comm]

/-- Uniform $V$-norm bound for 2D Galerkin solutions starting from $v_0 \in V$. -/
theorem norm_galerkinSol_two_le {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 ≤ T) (m : ℕ) (v₀ : V 2)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖galerkinSol 2 (by norm_num) (by norm_num) ν T hT m v₀.toL2 t‖ ≤ ‖v₀‖ := by
  have hE := galerkinSol_two_enstrophy_eq hν hT m v₀.toL2 ht
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t,
      galerkinLaplacianNormSq m
        (galerkinCoeffSol 2 (by norm_num) (by norm_num) ν T hT m v₀.toL2 s) :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ galerkinLaplacianNormSq_nonneg m _
  have h0 : ‖galerkinSol 2 (by norm_num) (by norm_num) ν T hT m v₀.toL2 0‖ ≤ ‖v₀‖ := by
    rw [galerkinSol_zero_eq_galerkinProjH1]
    exact UnitAddTorus.norm_galerkinProjH1_le 2 (by norm_num) (2 * Real.pi) m v₀
  have h0_sq := pow_le_pow_left₀ (norm_nonneg _) h0 2
  have hsq : ‖galerkinSol 2 (by norm_num) (by norm_num) ν T hT m v₀.toL2 t‖ ^ 2 ≤ ‖v₀‖ ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hν) hint_nn]
  exact le_of_sq_le_sq hsq (norm_nonneg v₀)

/-- Uniform $L^2(0, T; H^2)$ enstrophy dissipation bound for 2D Galerkin solutions starting
from $v_0 \in V$. -/
theorem integral_galerkinSol_two_laplacian_le {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T) (m : ℕ)
    (v₀ : V 2) :
    ∫ s in (0 : ℝ)..T,
        galerkinLaplacianNormSq m
          (galerkinCoeffSol 2 (by norm_num) (by norm_num) ν T hT m v₀.toL2 s) ≤
      ‖v₀‖ ^ 2 / (2 * ν) := by
  have hE := galerkinSol_two_enstrophy_eq hν.le hT m v₀.toL2 (Set.right_mem_Icc.2 hT)
  have h0 : ‖galerkinSol 2 (by norm_num) (by norm_num) ν T hT m v₀.toL2 0‖ ≤ ‖v₀‖ := by
    rw [galerkinSol_zero_eq_galerkinProjH1]
    exact UnitAddTorus.norm_galerkinProjH1_le 2 (by norm_num) (2 * Real.pi) m v₀
  have h0_sq := pow_le_pow_left₀ (norm_nonneg _) h0 2
  rw [le_div_iff₀ (by positivity : 0 < 2 * ν)]
  linarith [sq_nonneg ‖galerkinSol 2 (by norm_num) (by norm_num) ν T hT m v₀.toL2 T‖]

end GalerkinEnstrophy

/-! ### 3. Strong Cauchy Convergence of 2D Galerkin Solutions -/

section GalerkinCauchy

private theorem hasDerivWithinAt_intervalIntegral_of_continuousOn' {T : ℝ} (hT : 0 ≤ T)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, g s) (g t) (Set.Icc 0 T) t := by
  let gext : ℝ → ℝ := fun r ↦ g (Set.projIcc 0 T hT r)
  have hgext : Continuous gext :=
    hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun r ↦ (Set.projIcc 0 T hT r).2
  have hd := intervalIntegral.integral_hasDerivAt_right (hgext.intervalIntegrable 0 t)
    hgext.stronglyMeasurable.stronglyMeasurableAtFilter hgext.continuousAt
  have heq : ∀ r ∈ Set.Icc 0 T,
      (∫ s in (0 : ℝ)..r, g s) = ∫ s in (0 : ℝ)..r, gext s := fun r hr ↦
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hr.1] at hs
      exact congrArg g (congrArg Subtype.val (Set.projIcc_of_mem hT ⟨hs.1, hs.2.trans hr.2⟩)).symm
  simpa only [gext, Set.projIcc_of_mem hT ht] using
    hd.hasDerivWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall heq) (heq t ht)

private theorem gronwall_energy_diff_inhom {T : ℝ} (hT : 0 ≤ T) {f f' g w r : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hw_cont : ContinuousOn w (Set.Icc 0 T))
    (hr_cont : ContinuousOn r (Set.Icc 0 T))
    (hg_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ g s)
    (hw_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ w s)
    (hr_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ r s)
    (hf_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt f (f' s) (Set.Icc 0 T) s)
    (hineq : ∀ s ∈ Set.Icc 0 T, f' s + g s ≤ w s * f s + r s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    f t + ∫ s in (0 : ℝ)..t, g s ≤
      (f 0 + ∫ s in (0 : ℝ)..t, r s) * Real.exp (∫ s in (0 : ℝ)..t, w s) := by
  let W : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, w τ
  let G : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, g τ
  let R : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, r τ
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (-W s) * f s + Real.exp (-W t) * G s - R s
  have hW (s : ℝ) (hs : s ∈ Set.Icc 0 T) :=
    hasDerivWithinAt_intervalIntegral_of_continuousOn' hT hw_cont hs
  have hG (s : ℝ) (hs : s ∈ Set.Icc 0 T) :=
    hasDerivWithinAt_intervalIntegral_of_continuousOn' hT hg_cont hs
  have hR (s : ℝ) (hs : s ∈ Set.Icc 0 T) :=
    hasDerivWithinAt_intervalIntegral_of_continuousOn' hT hr_cont hs
  have hW_cont : ContinuousOn W (Set.Icc 0 T) := fun s hs ↦ (hW s hs).continuousWithinAt
  have hG_cont : ContinuousOn G (Set.Icc 0 T) := fun s hs ↦ (hG s hs).continuousWithinAt
  have hR_cont : ContinuousOn R (Set.Icc 0 T) := fun s hs ↦ (hR s hs).continuousWithinAt
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 t) :=
    ((((Real.continuous_exp.comp_continuousOn hW_cont.neg).mul hf_cont).add
      (continuousOn_const.mul hG_cont)).sub hR_cont).mono hsub
  have hanti : AntitoneOn Φ (Set.Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hΦ_cont
      (f' := fun s ↦ Real.exp (-W s) * (f' s - w s * f s) + Real.exp (-W t) * g s - r s)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hsIcc := hsub (interior_subset hs)
      have hsub_int : interior (Set.Icc 0 t) ⊆ Set.Icc 0 T := interior_subset.trans hsub
      convert (((((hW s hsIcc).neg.exp).mono hsub_int).mul
        ((hf_deriv s hsIcc).mono hsub_int)).add
        (((hG s hsIcc).const_mul (Real.exp (-W t))).mono hsub_int)).sub
        ((hR s hsIcc).mono hsub_int) using 1
      dsimp only [W, Pi.neg_apply]; ring
    · have hs_t := interior_subset hs
      have hsIcc := hsub hs_t
      have hWs_nn : 0 ≤ W s :=
        intervalIntegral.integral_nonneg hs_t.1 fun τ hτ ↦ hw_nn τ ⟨hτ.1, hτ.2.trans hsIcc.2⟩
      have hWs_le : W s ≤ W t := by
        have h1 : IntervalIntegrable w volume 0 s :=
          (hw_cont.mono (Set.Icc_subset_Icc_right hsIcc.2)).intervalIntegrable_of_Icc hs_t.1
        have h2 : IntervalIntegrable w volume s t :=
          (hw_cont.mono (Set.Icc_subset_Icc hs_t.1 ht.2)).intervalIntegrable_of_Icc hs_t.2
        have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
        have hnn : 0 ≤ ∫ τ in s..t, w τ :=
          intervalIntegral.integral_nonneg hs_t.2 fun τ hτ ↦
            hw_nn τ ⟨hs_t.1.trans hτ.1, hτ.2.trans ht.2⟩
        dsimp only [W]; linarith
      have h1 := mul_le_mul_of_nonneg_left (show f' s - w s * f s ≤ r s - g s by
        linarith [hineq s hsIcc]) (Real.exp_pos (-W s)).le
      have h2 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hWs_le)) (hg_nn s hsIcc)
      have hle1 : Real.exp (-W s) ≤ 1 := by
        simpa only [Real.exp_zero] using Real.exp_le_exp.2 (neg_nonpos.2 hWs_nn)
      have h3 : Real.exp (-W s) * r s ≤ r s :=
        (mul_le_mul_of_nonneg_right hle1 (hr_nn s hsIcc)).trans_eq (one_mul _)
      linarith
  have hle : Φ t ≤ Φ 0 := hanti (Set.left_mem_Icc.2 ht.1) (Set.right_mem_Icc.2 ht.1) ht.1
  have hΦ0 : Φ 0 = f 0 := by simp [Φ, W, G, R]
  have hΦt : Φ t = Real.exp (-W t) * (f t + G t) - R t := by dsimp only [Φ]; ring
  rw [hΦ0, hΦt] at hle
  have hmul := mul_le_mul_of_nonneg_left (show Real.exp (-W t) * (f t + G t) ≤
    f 0 + R t by linarith)
    (Real.exp_pos (W t)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_comm] at hmul
  exact hmul

private def padEuclid (m n : ℕ) (_hmn : m ≤ n) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun k ↦ if hk : k.1 < m then x ⟨k.1, hk⟩ else 0
      map_add' := fun x y ↦ by
        ext k; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun r x ↦ by
        ext k; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> simp }

private def truncEuclid (m n : ℕ) (hmn : m ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun k ↦ x ⟨k.1, lt_of_lt_of_le k.2 hmn⟩

private theorem padEuclid_apply (m n : ℕ) (hmn : m ≤ n) (x : EuclideanSpace ℝ (Fin m))
    (k : Fin n) : padEuclid m n hmn x k = if hk : k.1 < m then x ⟨k.1, hk⟩ else 0 := rfl

private theorem galerkinBasisSumV_padEuclid (m n : ℕ) (hmn : m ≤ n)
    (x : EuclideanSpace ℝ (Fin m)) :
    galerkinBasisSumV 2 (by norm_num) n (padEuclid m n hmn x) =
      galerkinBasisSumV 2 (by norm_num) m x := by
  rw [galerkinBasisSumV_def, galerkinBasisSumV_def]
  have h1 : ∑ k : Fin n, padEuclid m n hmn x k •
        UnitAddTorus.stokesEigenbasisH1 2 (by norm_num) (2 * Real.pi) k.1 =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < m), padEuclid m n hmn x k •
        UnitAddTorus.stokesEigenbasisH1 2 (by norm_num) (2 * Real.pi) k.1 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [padEuclid_apply]; split_ifs <;> simp
  rw [h1]
  refine Finset.sum_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.1 hk).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
    (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hmn⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩,
      Fin.ext rfl⟩)
    fun k hk ↦ by simp [padEuclid_apply, (Finset.mem_filter.1 hk).2]

private theorem inner_padEuclid_right (m n : ℕ) (hmn : m ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪x, padEuclid m n hmn y⟫_ℝ = ⟪truncEuclid m n hmn x, y⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have h1 : ∑ k : Fin n, ⟪x k, padEuclid m n hmn y k⟫_ℝ =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < m), ⟪x k, padEuclid m n hmn y k⟫_ℝ := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [padEuclid_apply]; split_ifs <;> simp
  rw [h1]
  refine Finset.sum_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.1 hk).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
    (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hmn⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩,
      Fin.ext rfl⟩)
    fun k hk ↦ by simp [padEuclid_apply, truncEuclid, (Finset.mem_filter.1 hk).2]

private theorem norm_galerkinBasisSumV_tail_le (m n : ℕ) (hmn : m ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) :
    ‖galerkinBasisSumV 2 (by norm_num) n c -
        galerkinBasisSumV 2 (by norm_num) m (truncEuclid m n hmn c)‖ ≤
      (Real.sqrt (UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) m))⁻¹ *
        Real.sqrt (galerkinLaplacianNormSq n c) := by
  have hlam_pos := UnitAddTorus.stokesEigenvalue_pos 2 (by norm_num) Real.two_pi_pos.ne' m
  have hsub : galerkinBasisSumV 2 (by norm_num) n c -
        galerkinBasisSumV 2 (by norm_num) m (truncEuclid m n hmn c) =
      galerkinBasisSumV 2 (by norm_num) n (c - padEuclid m n hmn (truncEuclid m n hmn c)) := by
    rw [galerkinBasisSumV_sub, galerkinBasisSumV_padEuclid]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hsub, norm_sq_galerkinBasisSumV_eq, mul_pow, inv_pow, Real.sq_sqrt hlam_pos.le,
    Real.sq_sqrt (galerkinLaplacianNormSq_nonneg n c), galerkinLaplacianNormSq_def,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [PiLp.sub_apply, padEuclid_apply]
  by_cases hk : k.1 < m
  · have hzero : (c k - if h : k.1 < m then truncEuclid m n hmn c ⟨k.1, h⟩ else 0) = 0 := by
      simp [hk, truncEuclid]
    rw [hzero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
    positivity
  · have hsub0 : (c k - if h : k.1 < m then truncEuclid m n hmn c ⟨k.1, h⟩ else 0) = c k := by
      simp [hk]
    rw [hsub0]
    have hle := UnitAddTorus.monotone_stokesEigenvalue 2 (by norm_num) (2 * Real.pi) (not_lt.1 hk)
    have hlamk_nn := (UnitAddTorus.stokesEigenvalue_pos 2 (by norm_num) Real.two_pi_pos.ne' k.1).le
    have h2 : UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) k.1 ≤
        (UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) m)⁻¹ *
          (UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) k.1) ^ 2 := by
      rw [← mul_le_mul_iff_right₀ hlam_pos, ← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul, sq]
      exact mul_le_mul_of_nonneg_right hle hlamk_nn
    calc UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) k.1 * (c k) ^ 2
        ≤ ((UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) m)⁻¹ *
            (UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) k.1) ^ 2) * (c k) ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = _ := by ring

private theorem hasDerivWithinAt_galerkinSol_mode_diff_norm_sq {ν T : ℝ} (hν : 0 ≤ ν)
    (hT : 0 ≤ T) {m n : ℕ} (hmn : m ≤ n) (u₀ : H 2) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt
      (fun s ↦ ‖(galerkinSol 2 (by norm_num) (by norm_num) ν T hT n u₀ s -
        galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ s).toL2‖ ^ 2)
      (-2 * ν * ‖galerkinSol 2 (by norm_num) (by norm_num) ν T hT n u₀ t -
          galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ t‖ ^ 2 -
        2 * UnitAddTorus.stokesConvective
          (galerkinSol 2 (by norm_num) (by norm_num) ν T hT n u₀ t -
            galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ t)
          (galerkinSol 2 (by norm_num) (by norm_num) ν T hT n u₀ t)
          (galerkinSol 2 (by norm_num) (by norm_num) ν T hT n u₀ t -
            galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ t) -
        2 * UnitAddTorus.stokesConvective
          (galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ t)
          (galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ t)
          (galerkinSol 2 (by norm_num) (by norm_num) ν T hT n u₀ t -
            galerkinBasisSumV 2 (by norm_num) m
              (truncEuclid m n hmn
                (galerkinCoeffSol 2 (by norm_num) (by norm_num) ν T hT n u₀ t))))
      (Set.Icc 0 T) t := by
  let cn := galerkinCoeffSol 2 (by norm_num) (by norm_num) ν T hT n u₀
  let cm := galerkinCoeffSol 2 (by norm_num) (by norm_num) ν T hT m u₀
  have hfun : (fun s ↦ ‖(galerkinSol 2 (by norm_num) (by norm_num) ν T hT n u₀ s -
      galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ s).toL2‖ ^ 2) =
      fun s ↦ ‖cn s - padEuclid m n hmn (cm s)‖ ^ 2 := funext fun s ↦ by
    rw [galerkinSol_def, galerkinSol_def, ← galerkinBasisSumV_padEuclid m n hmn (cm s),
      ← galerkinBasisSumV_sub, norm_galerkinBasisSumV_toL2]
  rw [hfun]
  have hd_n := hasDerivWithinAt_galerkinCoeffSol 2 (by norm_num) (by norm_num) hν hT n u₀ ht
  have hd_m := (padEuclid m n hmn).hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_galerkinCoeffSol 2 (by norm_num) (by norm_num) hν hT m u₀ ht)
  have hd_sub : HasDerivWithinAt (fun s ↦ ‖cn s - padEuclid m n hmn (cm s)‖ ^ 2)
      (2 * ⟪cn t - padEuclid m n hmn (cm t),
        galerkinCoeffField 2 (by norm_num) ν n (cn t) -
          padEuclid m n hmn (galerkinCoeffField 2 (by norm_num) ν m (cm t))⟫_ℝ) (Set.Icc 0 T) t :=
    (hd_n.sub hd_m).norm_sq
  convert hd_sub using 1
  let un := galerkinBasisSumV 2 (by norm_num) n (cn t)
  let um := galerkinBasisSumV 2 (by norm_num) m (cm t)
  let pm_un := galerkinBasisSumV 2 (by norm_num) m (truncEuclid m n hmn (cn t))
  let tail := un - pm_un
  have hdiff_eq : galerkinBasisSumV 2 (by norm_num) n (cn t - padEuclid m n hmn (cm t)) =
      un - um := by rw [galerkinBasisSumV_sub, galerkinBasisSumV_padEuclid]
  have htrunc_eq : galerkinBasisSumV 2 (by norm_num) m (truncEuclid m n hmn (cn t) - cm t) =
      (un - um) - tail := by rw [galerkinBasisSumV_sub]; dsimp only [tail]; abel
  have horth_tail : ⟪um, tail⟫_ℝ = 0 := by
    dsimp only [tail, um, un, pm_un]
    rw [← galerkinBasisSumV_padEuclid m n hmn (cm t),
      ← galerkinBasisSumV_padEuclid m n hmn (truncEuclid m n hmn (cn t)),
      ← galerkinBasisSumV_sub, inner_galerkinBasisSumV_eq]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [padEuclid_apply, PiLp.sub_apply, padEuclid_apply]
    by_cases hk : k.1 < m <;> simp [hk, truncEuclid]
  have hterm1 : ⟪cn t - padEuclid m n hmn (cm t),
      galerkinCoeffField 2 (by norm_num) ν n (cn t)⟫_ℝ =
      -ν * ⟪un, un - um⟫_ℝ - UnitAddTorus.stokesConvective un un (un - um) := by
    rw [real_inner_comm, inner_galerkinCoeffField 2 (by norm_num) (by norm_num) ν n, hdiff_eq]
  have hterm2 : ⟪cn t - padEuclid m n hmn (cm t),
      padEuclid m n hmn (galerkinCoeffField 2 (by norm_num) ν m (cm t))⟫_ℝ =
      -ν * ⟪um, un - um⟫_ℝ - UnitAddTorus.stokesConvective um um (un - um) +
        UnitAddTorus.stokesConvective um um tail := by
    rw [inner_padEuclid_right]
    have htr : truncEuclid m n hmn (cn t - padEuclid m n hmn (cm t)) =
        truncEuclid m n hmn (cn t) - cm t := by ext k; simp [truncEuclid, padEuclid_apply]
    rw [htr, real_inner_comm, inner_galerkinCoeffField 2 (by norm_num) (by norm_num) ν m,
      htrunc_eq, inner_sub_right, horth_tail, sub_zero,
      UnitAddTorus.stokesConvective_sub_right (by norm_num)]
    ring
  have hconv_diff : UnitAddTorus.stokesConvective un un (un - um) -
      UnitAddTorus.stokesConvective um um (un - um) =
      UnitAddTorus.stokesConvective (un - um) un (un - um) := by
    have h1 := UnitAddTorus.stokesConvective_sub_left (by norm_num) un um un (un - um)
    have h2 := UnitAddTorus.stokesConvective_sub_mid (by norm_num) um un um (un - um)
    have h3 := UnitAddTorus.stokesConvective_self (by norm_num) um (un - um)
    linarith
  have hlin_diff : ⟪un, un - um⟫_ℝ - ⟪um, un - um⟫_ℝ = ‖un - um‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  rw [inner_sub_right, hterm1, hterm2, galerkinSol_def, galerkinSol_def]
  change -2 * ν * ‖un - um‖ ^ 2 - 2 * UnitAddTorus.stokesConvective (un - um) un (un - um) -
      2 * UnitAddTorus.stokesConvective um um tail = _
  linear_combination 2 * ν * hlin_diff + 2 * hconv_diff

private theorem galerkinSol_two_mode_diff_bound_of_V {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (v₀ : V 2) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ {m n : ℕ}, m ≤ n → ∀ t ∈ Set.Icc 0 T,
      ‖(galerkinSol 2 (by norm_num) (by norm_num) ν T hT n v₀.toL2 t -
          galerkinSol 2 (by norm_num) (by norm_num) ν T hT m v₀.toL2 t).toL2‖ ^ 2 +
        ν * ∫ s in (0 : ℝ)..t,
          ‖galerkinSol 2 (by norm_num) (by norm_num) ν T hT n v₀.toL2 s -
            galerkinSol 2 (by norm_num) (by norm_num) ν T hT m v₀.toL2 s‖ ^ 2 ≤
        (‖projH 2 (by norm_num) n v₀.toL2 - projH 2 (by norm_num) m v₀.toL2‖ ^ 2 +
          B * (Real.sqrt (UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) m))⁻¹) *
          A := by
  obtain ⟨C, hC, hconv⟩ := UnitAddTorus.exists_stokesConvective_self_bound_two (2 * Real.pi)
  obtain ⟨Cb, hCb, hnormb⟩ :=
    UnitAddTorus.exists_stokesConvective_norm_bound (d := 2) (by norm_num) (2 * Real.pi)
  let A : ℝ := Real.exp (C ^ 2 / 2 * ‖v₀.toL2‖ ^ 2 / ν ^ 2)
  let B : ℝ := 2 * Cb * ‖v₀‖ ^ 2 * (T + ‖v₀‖ ^ 2 / (2 * ν))
  refine ⟨A, B, (Real.exp_pos _).le, by positivity, fun {m n} hmn t ht ↦ ?_⟩
  let un := galerkinSol 2 (by norm_num) (by norm_num) ν T hT n v₀.toL2
  let um := galerkinSol 2 (by norm_num) (by norm_num) ν T hT m v₀.toL2
  let cn := galerkinCoeffSol 2 (by norm_num) (by norm_num) ν T hT n v₀.toL2
  let cm := galerkinCoeffSol 2 (by norm_num) (by norm_num) ν T hT m v₀.toL2
  let tail : ℝ → V 2 := fun s ↦ un s -
    galerkinBasisSumV 2 (by norm_num) m (truncEuclid m n hmn (cn s))
  let lam_m := UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) m
  let f : ℝ → ℝ := fun s ↦ ‖(un s - um s).toL2‖ ^ 2
  let f' : ℝ → ℝ := fun s ↦
    -2 * ν * ‖un s - um s‖ ^ 2 -
      2 * UnitAddTorus.stokesConvective (un s - um s) (un s) (un s - um s) -
      2 * UnitAddTorus.stokesConvective (um s) (um s) (tail s)
  let g : ℝ → ℝ := fun s ↦ ν * ‖un s - um s‖ ^ 2
  let w : ℝ → ℝ := fun s ↦ (C ^ 2 / ν) * ‖un s‖ ^ 2
  let r : ℝ → ℝ := fun s ↦
    2 * Cb * ‖v₀‖ ^ 2 * (Real.sqrt lam_m)⁻¹ * Real.sqrt (galerkinLaplacianNormSq n (cn s))
  have hf_cont : ContinuousOn f (Set.Icc 0 T) := by
    have hfun : f = fun s ↦ ‖cn s - padEuclid m n hmn (cm s)‖ ^ 2 := funext fun s ↦ by
      simp only [f, un, um, cn, cm, galerkinSol_def, ← galerkinBasisSumV_padEuclid m n hmn,
        ← galerkinBasisSumV_sub, norm_galerkinBasisSumV_toL2]
    rw [hfun]
    exact (((continuousOn_galerkinCoeffSol 2 (by norm_num) (by norm_num) ν T hT n v₀.toL2).sub
      ((padEuclid m n hmn).continuous.comp_continuousOn
        (continuousOn_galerkinCoeffSol 2 (by norm_num) (by norm_num) ν T hT m v₀.toL2))).norm).pow 2
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    continuousOn_const.mul
      ((((continuousOn_galerkinSol 2 (by norm_num) (by norm_num) ν T hT n v₀.toL2).sub
        (continuousOn_galerkinSol 2 (by norm_num) (by norm_num) ν T hT m v₀.toL2)).norm).pow 2)
  have hw_cont : ContinuousOn w (Set.Icc 0 T) :=
    continuousOn_const.mul
      (((continuousOn_galerkinSol 2 (by norm_num) (by norm_num) ν T hT n v₀.toL2).norm).pow 2)
  have hr_cont : ContinuousOn r (Set.Icc 0 T) :=
    continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
      ((continuous_galerkinLaplacianNormSq n).comp_continuousOn
        (continuousOn_galerkinCoeffSol 2 (by norm_num) (by norm_num) ν T hT n v₀.toL2)))
  have hineq : ∀ s ∈ Set.Icc 0 T, f' s + g s ≤ w s * f s + r s := fun s hs ↦ by
    have hb1 := (neg_le_abs _).trans (hconv (un s - um s) (un s))
    have hyoung : 2 * (C * ‖(un s - um s).toL2‖ * ‖un s - um s‖ * ‖un s‖) ≤
        ν * ‖un s - um s‖ ^ 2 + (C ^ 2 / ν) * ‖un s‖ ^ 2 * ‖(un s - um s).toL2‖ ^ 2 := by
      have hid : ν * (ν * ‖un s - um s‖ ^ 2 +
            (C ^ 2 / ν) * ‖un s‖ ^ 2 * ‖(un s - um s).toL2‖ ^ 2) =
          ν ^ 2 * ‖un s - um s‖ ^ 2 + C ^ 2 * ‖un s‖ ^ 2 * ‖(un s - um s).toL2‖ ^ 2 := by
        field_simp [hν.ne']
      refine le_of_mul_le_mul_left ?_ hν
      rw [hid]; nlinarith [sq_nonneg (ν * ‖un s - um s‖ - C * ‖un s‖ * ‖(un s - um s).toL2‖)]
    have hum_le := norm_galerkinSol_two_le hν.le hT m v₀ hs
    have htail_le : ‖tail s‖ ≤
        (Real.sqrt lam_m)⁻¹ * Real.sqrt (galerkinLaplacianNormSq n (cn s)) := by
      simpa only [tail, un, galerkinSol_def] using norm_galerkinBasisSumV_tail_le m n hmn (cn s)
    have hb2 : -2 * UnitAddTorus.stokesConvective (um s) (um s) (tail s) ≤ r s := by
      have hle : |UnitAddTorus.stokesConvective (um s) (um s) (tail s)| ≤
          Cb * ‖v₀‖ ^ 2 * ((Real.sqrt lam_m)⁻¹ * Real.sqrt (galerkinLaplacianNormSq n (cn s))) := by
        calc |UnitAddTorus.stokesConvective (um s) (um s) (tail s)|
            ≤ Cb * (‖um s‖ * ‖um s‖) * ‖tail s‖ := by
              simpa only [mul_assoc] using hnormb (um s) (um s) (tail s)
          _ ≤ Cb * (‖v₀‖ * ‖v₀‖) *
                ((Real.sqrt lam_m)⁻¹ * Real.sqrt (galerkinLaplacianNormSq n (cn s))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (mul_le_mul hum_le hum_le (norm_nonneg _) (norm_nonneg _)) hCb.le)
                htail_le (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hneg := neg_le_abs (UnitAddTorus.stokesConvective (um s) (um s) (tail s))
      dsimp only [r]; linarith
    dsimp only [f, f', g, w]; linarith
  have hgron := gronwall_energy_diff_inhom hT hf_cont hg_cont hw_cont hr_cont
    (fun s _ ↦ mul_nonneg hν.le (sq_nonneg _))
    (fun s _ ↦ mul_nonneg (div_nonneg (sq_nonneg C) hν.le) (sq_nonneg _))
    (fun s _ ↦ by dsimp [r]; positivity)
    (fun s hs ↦ hasDerivWithinAt_galerkinSol_mode_diff_norm_sq hν.le hT hmn v₀.toL2 hs)
    hineq ht
  have hf0 : f 0 = ‖projH 2 (by norm_num) n v₀.toL2 - projH 2 (by norm_num) m v₀.toL2‖ ^ 2 := by
    simp only [f, un, um, map_sub, galerkinSol_zero_toL2]
  have hE := (isEnergyInequality_def _ _ _ _ _).1
    (isEnergyInequality_galerkinSol 2 (by norm_num) (by norm_num) hν.le hT n v₀.toL2) t ht
  have hint_u : ∫ s in (0 : ℝ)..t, ‖un s‖ ^ 2 ≤ ‖v₀.toL2‖ ^ 2 / (2 * ν) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * ν)]; linarith [sq_nonneg ‖(un t).toL2‖]
  have hexp_le : Real.exp (∫ s in (0 : ℝ)..t, w s) ≤ A := by
    refine Real.exp_le_exp.2 ?_
    dsimp only [w]; rw [intervalIntegral.integral_const_mul]
    calc (C ^ 2 / ν) * ∫ s in (0 : ℝ)..t, ‖un s‖ ^ 2
        ≤ (C ^ 2 / ν) * (‖v₀.toL2‖ ^ 2 / (2 * ν)) :=
          mul_le_mul_of_nonneg_left hint_u (by positivity)
      _ = C ^ 2 / 2 * ‖v₀.toL2‖ ^ 2 / ν ^ 2 := by field_simp [hν.ne']
  have hint_r : ∫ s in (0 : ℝ)..t, r s ≤ B * (Real.sqrt lam_m)⁻¹ := by
    have hD_cont : ContinuousOn (fun s ↦ galerkinLaplacianNormSq n (cn s)) (Set.Icc 0 T) :=
      (continuous_galerkinLaplacianNormSq n).comp_continuousOn
        (continuousOn_galerkinCoeffSol 2 (by norm_num) (by norm_num) ν T hT n v₀.toL2)
    have hint1 := ((Real.continuous_sqrt.comp_continuousOn hD_cont).mono
      (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1
    have hintD_t := (hD_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
      (μ := volume) ht.1
    have hintD_rem := (hD_cont.mono (Set.Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc
      (μ := volume) ht.2
    have hD_le_T : ∫ s in (0 : ℝ)..t, galerkinLaplacianNormSq n (cn s) ≤
        ∫ s in (0 : ℝ)..T, galerkinLaplacianNormSq n (cn s) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hintD_t hintD_rem]
      have hnn : 0 ≤ ∫ s in t..T, galerkinLaplacianNormSq n (cn s) :=
        intervalIntegral.integral_nonneg ht.2 fun s _ ↦ galerkinLaplacianNormSq_nonneg n (cn s)
      linarith
    have hbound : ∫ s in (0 : ℝ)..t, Real.sqrt (galerkinLaplacianNormSq n (cn s)) ≤
        T + ‖v₀‖ ^ 2 / (2 * ν) := by
      calc ∫ s in (0 : ℝ)..t, Real.sqrt (galerkinLaplacianNormSq n (cn s))
          ≤ ∫ s in (0 : ℝ)..t, (1 + galerkinLaplacianNormSq n (cn s)) :=
            intervalIntegral.integral_mono_on ht.1 hint1 (intervalIntegrable_const.add hintD_t)
              fun s _ ↦ by
                have hnn := galerkinLaplacianNormSq_nonneg n (cn s)
                nlinarith [Real.sq_sqrt hnn,
                  sq_nonneg (Real.sqrt (galerkinLaplacianNormSq n (cn s)) - 1)]
        _ = (∫ _ in (0 : ℝ)..t, (1 : ℝ)) + ∫ s in (0 : ℝ)..t, galerkinLaplacianNormSq n (cn s) :=
            intervalIntegral.integral_add intervalIntegrable_const hintD_t
        _ ≤ T + ‖v₀‖ ^ 2 / (2 * ν) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
            linarith [ht.2, hD_le_T, integral_galerkinSol_two_laplacian_le hν hT n v₀]
    dsimp only [r]; rw [intervalIntegral.integral_const_mul]
    calc 2 * Cb * ‖v₀‖ ^ 2 * (Real.sqrt lam_m)⁻¹ *
          ∫ s in (0 : ℝ)..t, Real.sqrt (galerkinLaplacianNormSq n (cn s))
        ≤ 2 * Cb * ‖v₀‖ ^ 2 * (Real.sqrt lam_m)⁻¹ * (T + ‖v₀‖ ^ 2 / (2 * ν)) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = B * (Real.sqrt lam_m)⁻¹ := by dsimp only [B]; ring
  rw [hf0, show (∫ s in (0 : ℝ)..t, g s) = ν * ∫ s in (0 : ℝ)..t, ‖un s - um s‖ ^ 2 from
    intervalIntegral.integral_const_mul ν _] at hgron
  exact hgron.trans
    (mul_le_mul (add_le_add le_rfl hint_r) hexp_le (Real.exp_pos _).le (by positivity))

private theorem exists_cauchy_galerkinSol_two_of_V {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (v₀ : V 2) :
    ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      (∀ t ∈ Set.Icc 0 T,
        ‖(galerkinSol 2 (by norm_num) (by norm_num) ν T hT m v₀.toL2 t -
            galerkinSol 2 (by norm_num) (by norm_num) ν T hT n v₀.toL2 t).toL2‖ < ε) ∧
      ‖galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m v₀.toL2 -
          galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT n v₀.toL2‖ < ε := by
  intro ε hε
  obtain ⟨A, B, hA, hB, hbound⟩ := galerkinSol_two_mode_diff_bound_of_V hν hT v₀
  let δ : ℝ := min (ε ^ 2) (ν * ε ^ 2)
  have hδ : 0 < δ := lt_min (sq_pos_of_pos hε) (mul_pos hν (sq_pos_of_pos hε))
  have hA1 : 0 < A + 1 := by linarith
  have hproj_cauchy : CauchySeq (fun m ↦ projH 2 (by norm_num) m v₀.toL2) := by
    have htend : Tendsto (fun m ↦ projH 2 (by norm_num) m v₀.toL2) atTop (𝓝 v₀.toL2) := by
      simp_rw [projH_eq_galerkinProj]
      exact UnitAddTorus.tendsto_galerkinProj 2 (by norm_num) (2 * Real.pi) v₀.toL2
    exact htend.cauchySeq
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 hproj_cauchy (Real.sqrt (δ / (2 * (A + 1))))
    (Real.sqrt_pos.2 (by positivity))
  have hB_tend : Tendsto
      (fun m ↦ B * (Real.sqrt (UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) m))⁻¹)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (UnitAddTorus.tendsto_stokesEigenvalue_atTop 2 (by norm_num) Real.two_pi_pos))).const_mul B
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 hB_tend) (δ / (2 * (A + 1))) (by positivity)
  refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
  have hsym : ∀ a b : ℕ, a ≥ max N₁ N₂ → b ≥ max N₁ N₂ → a ≤ b →
      (∀ t ∈ Set.Icc 0 T,
        ‖(galerkinSol 2 (by norm_num) (by norm_num) ν T hT b v₀.toL2 t -
            galerkinSol 2 (by norm_num) (by norm_num) ν T hT a v₀.toL2 t).toL2‖ < ε) ∧
      ‖galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT b v₀.toL2 -
          galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT a v₀.toL2‖ < ε := by
    intro a b ha hb hab
    have hp : ‖projH 2 (by norm_num) b v₀.toL2 - projH 2 (by norm_num) a v₀.toL2‖ ^ 2 <
        δ / (2 * (A + 1)) := by
      have hd := hN₁ b ((le_max_left N₁ N₂).trans hb) a ((le_max_left N₁ N₂).trans ha)
      rw [dist_eq_norm] at hd
      calc ‖projH 2 (by norm_num) b v₀.toL2 - projH 2 (by norm_num) a v₀.toL2‖ ^ 2
          < (Real.sqrt (δ / (2 * (A + 1)))) ^ 2 :=
            pow_lt_pow_left₀ hd (norm_nonneg _) (by norm_num)
        _ = δ / (2 * (A + 1)) := Real.sq_sqrt (by positivity)
    have hr : B * (Real.sqrt (UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) a))⁻¹ <
        δ / (2 * (A + 1)) := by
      have h2 := hN₂ a ((le_max_right N₁ N₂).trans ha)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    have hsum_lt : ‖projH 2 (by norm_num) b v₀.toL2 - projH 2 (by norm_num) a v₀.toL2‖ ^ 2 +
        B * (Real.sqrt (UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) a))⁻¹ <
        δ / (A + 1) := by
      have h2eq : δ / (2 * (A + 1)) + δ / (2 * (A + 1)) = δ / (A + 1) := by
        field_simp [hA1.ne']; ring
      linarith
    have htot : (‖projH 2 (by norm_num) b v₀.toL2 - projH 2 (by norm_num) a v₀.toL2‖ ^ 2 +
        B * (Real.sqrt (UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) a))⁻¹) * A <
        δ := by
      calc (‖projH 2 (by norm_num) b v₀.toL2 - projH 2 (by norm_num) a v₀.toL2‖ ^ 2 +
            B * (Real.sqrt (UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) a))⁻¹) * A
          ≤ (‖projH 2 (by norm_num) b v₀.toL2 - projH 2 (by norm_num) a v₀.toL2‖ ^ 2 +
              B * (Real.sqrt (UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) a))⁻¹) *
              (A + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ < (δ / (A + 1)) * (A + 1) := mul_lt_mul_of_pos_right hsum_lt hA1
        _ = δ := div_mul_cancel₀ δ hA1.ne'
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · have hb_t := hbound hab t ht
      have hint_nn : 0 ≤ ν * ∫ s in (0 : ℝ)..t,
          ‖galerkinSol 2 (by norm_num) (by norm_num) ν T hT b v₀.toL2 s -
            galerkinSol 2 (by norm_num) (by norm_num) ν T hT a v₀.toL2 s‖ ^ 2 :=
        mul_nonneg hν.le (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _)
      exact lt_of_pow_lt_pow_left₀ 2 hε.le
        (lt_of_le_of_lt (by linarith) (lt_of_lt_of_le htot (min_le_left _ _)))
    · have hb_T := hbound hab T (Set.right_mem_Icc.2 hT)
      have heq : ‖galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT b v₀.toL2 -
          galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT a v₀.toL2‖ ^ 2 =
          ∫ s in (0 : ℝ)..T,
            ‖galerkinSol 2 (by norm_num) (by norm_num) ν T hT b v₀.toL2 s -
              galerkinSol 2 (by norm_num) (by norm_num) ν T hT a v₀.toL2 s‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hT,
          ← timeMeasure_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub
            (galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT b v₀.toL2)
            (galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT a v₀.toL2),
          galerkinSolOp_coeFn_ae 2 (by norm_num) (by norm_num) ν T hT b v₀.toL2,
          galerkinSolOp_coeFn_ae 2 (by norm_num) (by norm_num) ν T hT a v₀.toL2] with s hs h1 h2
        rw [hs, Pi.sub_apply, h1, h2, real_inner_self_eq_norm_sq]
      have hsq_nn : 0 ≤ ‖(galerkinSol 2 (by norm_num) (by norm_num) ν T hT b v₀.toL2 T -
          galerkinSol 2 (by norm_num) (by norm_num) ν T hT a v₀.toL2 T).toL2‖ ^ 2 := sq_nonneg _
      have hY : ν * ‖galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT b v₀.toL2 -
          galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT a v₀.toL2‖ ^ 2 < ν * ε ^ 2 := by
        rw [heq]
        exact lt_of_le_of_lt (by linarith) (lt_of_lt_of_le htot (min_le_right _ _))
      exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_left hY hν.le)
  rcases le_total m n with hmn | hnm
  · obtain ⟨h1, h2⟩ := hsym m n hm hn hmn
    exact ⟨fun t ht ↦ by rw [← norm_neg, ← map_neg, neg_sub]; exact h1 t ht,
      by rw [← norm_neg, neg_sub]; exact h2⟩
  · exact hsym n m hn hm hnm

/-- Joint strong Cauchy property of 2D Galerkin solutions in both $C([0, T]; H)$ and
$Y = L^2(0, T; V)$ for every initial datum $u_0 \in H$. -/
theorem exists_cauchy_galerkinSol_two {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T) (u₀ : H 2) :
    ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      (∀ t ∈ Set.Icc 0 T,
        ‖(galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ t -
            galerkinSol 2 (by norm_num) (by norm_num) ν T hT n u₀ t).toL2‖ < ε) ∧
      ‖galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m u₀ -
          galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT n u₀‖ < ε := by
  intro ε hε
  obtain ⟨C₂, _, hdiff⟩ := galerkinSol_two_diff_bound
  let E : ℝ := Real.exp (C₂ * ‖u₀‖ ^ 2 / ν ^ 2)
  have hE : 0 < E := Real.exp_pos _
  let K : ℝ := max (Real.sqrt E) (Real.sqrt (E / ν))
  have hK : 0 < K := lt_max_of_lt_left (Real.sqrt_pos.2 hE)
  have htend : Tendsto (fun k ↦ projH 2 (by norm_num) k u₀) atTop (𝓝 u₀) := by
    simp_rw [projH_eq_galerkinProj]
    exact UnitAddTorus.tendsto_galerkinProj 2 (by norm_num) (2 * Real.pi) u₀
  obtain ⟨k₀, hk₀⟩ := (Metric.tendsto_atTop.1 htend) (ε / (3 * K)) (by positivity)
  let v₀ : V 2 := galerkinBasisSumV 2 (by norm_num) k₀ (encoderH 2 (by norm_num) k₀ u₀)
  have hv₀_dist : ‖u₀ - v₀.toL2‖ < ε / (3 * K) := by
    rw [show v₀.toL2 = projH 2 (by norm_num) k₀ u₀ by rw [galerkinBasisSumV_toL2, projH_def],
      ← dist_eq_norm, dist_comm]
    exact hk₀ k₀ le_rfl
  obtain ⟨N, hN⟩ := exists_cauchy_galerkinSol_two_of_V hν hT v₀ (ε / 3) (by positivity)
  have happrox (m : ℕ) :
      (∀ t ∈ Set.Icc 0 T,
        ‖(galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ t -
            galerkinSol 2 (by norm_num) (by norm_num) ν T hT m v₀.toL2 t).toL2‖ < ε / 3) ∧
      ‖galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m u₀ -
          galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m v₀.toL2‖ < ε / 3 := by
    have hproj_lt : ‖projH 2 (by norm_num) m u₀ - projH 2 (by norm_num) m v₀.toL2‖ <
        ε / (3 * K) := by
      refine lt_of_le_of_lt ?_ hv₀_dist
      rw [projH_eq_galerkinProj, projH_eq_galerkinProj, ← map_sub]
      exact UnitAddTorus.norm_galerkinProj_le 2 (by norm_num) (2 * Real.pi) m (u₀ - v₀.toL2)
    have hproj_sq : ‖projH 2 (by norm_num) m u₀ - projH 2 (by norm_num) m v₀.toL2‖ ^ 2 <
        (ε / (3 * K)) ^ 2 := pow_lt_pow_left₀ hproj_lt (norm_nonneg _) (by norm_num)
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · have hb := hdiff hν hT (norm_nonneg u₀) m (u₀ := u₀) (v₀ := v₀.toL2) le_rfl t ht
      have hint_nn : 0 ≤ ν * ∫ s in (0 : ℝ)..t,
          ‖galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ s -
            galerkinSol 2 (by norm_num) (by norm_num) ν T hT m v₀.toL2 s‖ ^ 2 :=
        mul_nonneg hν.le (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _)
      have h1 : ‖(galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ t -
          galerkinSol 2 (by norm_num) (by norm_num) ν T hT m v₀.toL2 t).toL2‖ ^ 2 ≤
          ‖projH 2 (by norm_num) m u₀ - projH 2 (by norm_num) m v₀.toL2‖ ^ 2 * E := by
        dsimp only [E]; linarith
      have hEK : E ≤ K ^ 2 := by
        calc E = (Real.sqrt E) ^ 2 := (Real.sq_sqrt hE.le).symm
          _ ≤ K ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
      have h3 : (ε / (3 * K)) ^ 2 * E ≤ (ε / 3) ^ 2 := by
        calc (ε / (3 * K)) ^ 2 * E = (ε / 3) ^ 2 * (E / K ^ 2) := by field_simp [hK.ne']
          _ ≤ (ε / 3) ^ 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one (sq_pos_of_pos hK)).2 hEK)
              (sq_nonneg _)
          _ = (ε / 3) ^ 2 := mul_one _
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity)
        (lt_of_le_of_lt h1 (lt_of_lt_of_le (mul_lt_mul_of_pos_right hproj_sq hE) h3))
    · have hb := hdiff hν hT (norm_nonneg u₀) m (u₀ := u₀) (v₀ := v₀.toL2) le_rfl T
        (Set.right_mem_Icc.2 hT)
      rw [← norm_sq_galerkinSolOp_sub_eq] at hb
      have h1 : ‖galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m u₀ -
          galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m v₀.toL2‖ ^ 2 ≤
          ‖projH 2 (by norm_num) m u₀ - projH 2 (by norm_num) m v₀.toL2‖ ^ 2 * (E / ν) := by
        rw [← mul_le_mul_iff_right₀ hν]
        have hmul : ν * (‖projH 2 (by norm_num) m u₀ -
            projH 2 (by norm_num) m v₀.toL2‖ ^ 2 * (E / ν)) =
            ‖projH 2 (by norm_num) m u₀ - projH 2 (by norm_num) m v₀.toL2‖ ^ 2 * E := by
          field_simp [hν.ne']
        rw [hmul]; dsimp only [E]
        linarith [sq_nonneg ‖(galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ T -
          galerkinSol 2 (by norm_num) (by norm_num) ν T hT m v₀.toL2 T).toL2‖]
      have hEK : E / ν ≤ K ^ 2 := by
        calc E / ν = (Real.sqrt (E / ν)) ^ 2 := (Real.sq_sqrt (div_nonneg hE.le hν.le)).symm
          _ ≤ K ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
      have h3 : (ε / (3 * K)) ^ 2 * (E / ν) ≤ (ε / 3) ^ 2 := by
        calc (ε / (3 * K)) ^ 2 * (E / ν) = (ε / 3) ^ 2 * ((E / ν) / K ^ 2) := by
              field_simp [hK.ne']
          _ ≤ (ε / 3) ^ 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one (sq_pos_of_pos hK)).2 hEK)
              (sq_nonneg _)
          _ = (ε / 3) ^ 2 := mul_one _
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity)
        (lt_of_le_of_lt h1 (lt_of_lt_of_le (mul_lt_mul_of_pos_right hproj_sq (div_pos hE hν)) h3))
  refine ⟨N, fun m hm n hn ↦ ⟨fun t ht ↦ ?_, ?_⟩⟩
  · let a := (galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ t -
      galerkinSol 2 (by norm_num) (by norm_num) ν T hT m v₀.toL2 t).toL2
    let b := (galerkinSol 2 (by norm_num) (by norm_num) ν T hT m v₀.toL2 t -
      galerkinSol 2 (by norm_num) (by norm_num) ν T hT n v₀.toL2 t).toL2
    let c := (galerkinSol 2 (by norm_num) (by norm_num) ν T hT n u₀ t -
      galerkinSol 2 (by norm_num) (by norm_num) ν T hT n v₀.toL2 t).toL2
    have htri : (galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ t -
        galerkinSol 2 (by norm_num) (by norm_num) ν T hT n u₀ t).toL2 = a + b - c := by
      dsimp only [a, b, c]; simp only [map_sub]; abel
    rw [htri]
    calc ‖a + b - c‖ ≤ ‖a + b‖ + ‖c‖ := norm_sub_le _ _
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ := add_le_add (norm_add_le a b) le_rfl
      _ < ε / 3 + ε / 3 + ε / 3 := by
        linarith [(happrox m).1 t ht, (hN m hm n hn).1 t ht, (happrox n).1 t ht]
      _ = ε := by ring
  · let a := galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m u₀ -
      galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m v₀.toL2
    let b := galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m v₀.toL2 -
      galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT n v₀.toL2
    let c := galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT n u₀ -
      galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT n v₀.toL2
    have htri : galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m u₀ -
        galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT n u₀ = a + b - c := by
      dsimp only [a, b, c]; abel
    rw [htri]
    calc ‖a + b - c‖ ≤ ‖a + b‖ + ‖c‖ := norm_sub_le _ _
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ := add_le_add (norm_add_le a b) le_rfl
      _ < ε / 3 + ε / 3 + ε / 3 := by
        linarith [(happrox m).2, (hN m hm n hn).2, (happrox n).2]
      _ = ε := by ring

/-- The 2D Galerkin solution operators form a Cauchy sequence in $Y = L^2(0, T; V)$ for every
initial datum $u_0 \in H$. -/
theorem cauchySeq_galerkinSolOp_two {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T) (u₀ : H 2) :
    CauchySeq (fun m ↦ galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m u₀) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_cauchy_galerkinSol_two hν hT u₀ ε hε
  exact ⟨N, fun m hm n hn ↦ by rw [dist_eq_norm]; exact (hN m hm n hn).2⟩

/-- The 2D Galerkin trajectories `(u^m t).toL2` are uniformly Cauchy on `[0, T]` in $H$. -/
theorem exists_uniform_cauchy_galerkinSol_two_toL2 {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (u₀ : H 2) :
    ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ Set.Icc 0 T,
      ‖(galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ t -
          galerkinSol 2 (by norm_num) (by norm_num) ν T hT n u₀ t).toL2‖ < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_cauchy_galerkinSol_two hν hT u₀ ε hε
  exact ⟨N, fun m hm n hn t ht ↦ (hN m hm n hn).1 t ht⟩

end GalerkinCauchy

end Papers.arxiv_2306_10685
