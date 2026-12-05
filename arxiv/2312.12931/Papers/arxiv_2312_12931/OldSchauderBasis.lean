module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Moucha, "Spectral synthesis of the
   invariant Laplacian and complexified spherical harmonics", arXiv:2312.12931,
   https://arxiv.org/abs/2312.12931, DOI: https://doi.org/10.4064/sm240507-14-1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_1_1.BasisTheory
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2312_12931.OmegaHolomorphic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.TorusIntegral
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Rational Schauder Basis $(f_{p,q})_{p,q \in \mathbb{N}_0}$ of $\mathcal{H}(\Omega)$

Formalization of the rational Schauder basis $(f_{p,q})_{p,q \in \mathbb{N}_0}$ of
$\mathcal{H}(\Omega)$, its Cauchy integral coordinate functionals $b_{p,q}$, the arbitrary-radius
Cauchy estimates on $\mathcal{H}(\Omega)$, and its unconditional and absolute locally uniform
convergence from Annika Moucha, *Spectral synthesis of the invariant Laplacian and complexified
spherical harmonics* (`arXiv:2312.12931`).

## Main declarations

* `Papers.arxiv_2312_12931.oldBasisFun`, `isHolomorphicOmega_oldBasisFun`, `oldBasisOmega`,
  `oldBasisFun_omegaSwap`, `oldBasisFun_psi1_of_lt`, `oldBasisFun_psi1_of_le`,
  `oldBasisFun_psi2_of_le`, `oldBasisFun_psi2_of_lt`.
* `Papers.arxiv_2312_12931.oldBasisCoeff`, `oldBasisCoeff_eq_circleIntegral_of_lt`,
  `oldBasisCoeff_eq_circleIntegral_of_ge`, `norm_oldBasisCoeff_le_of_lt`,
  `norm_oldBasisCoeff_le_of_ge`, `norm_oldBasisCoeff_le_iSup_of_lt`,
  `norm_oldBasisCoeff_le_iSup_of_ge`, `norm_oldBasisCoeff_le`, `oldBasisCoordCLM`.
* `Papers.arxiv_2312_12931.oldBasisCoeff_oldBasisOmega`, `oldBasisCoordCLM_oldBasisOmega`,
  `eq_zero_of_forall_oldBasisCoeff_eq_zero`, `exists_norm_oldBasisFun_le_of_isCompact`,
  `summable_norm_oldBasisCoeff_mul_restrict`, `hasSum_oldBasisOmega`,
  `tendstoLocallyUniformly_oldBasisOmega`, `oldSchauderBasis`, `isAbsolute_oldSchauderBasis`,
  `eq_oldBasisCoeff_of_hasSum`.

## Source correspondence

* `\label{lem:OldSchauder}`, `\label{eq:OldSchauderCoeff}`
  (`l.651–672`): `oldBasisFun`, `oldBasisOmega`, `oldBasisFun_omegaSwap`, `oldBasisCoeff`,
  `oldBasisCoordCLM`, `oldSchauderBasis`, `isAbsolute_oldSchauderBasis`,
  `tendstoLocallyUniformly_oldBasisOmega`, `eq_oldBasisCoeff_of_hasSum`.
* `\label{eq:bestimate}` (`l.843–858`): `oldBasisCoeff_eq_circleIntegral_of_lt`,
  `oldBasisCoeff_eq_circleIntegral_of_ge`, `norm_oldBasisCoeff_le_iSup_of_lt`,
  `norm_oldBasisCoeff_le_iSup_of_ge`, `norm_oldBasisCoeff_le`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric OnePoint Set TopologicalSpace
open scoped ComplexConjugate ContDiff Manifold Real Topology

namespace Papers.arxiv_2312_12931

noncomputable section

/-! ### 1. Compact-open seminorms on `holomorphicFunctionsOmega` -/

private def restrictLinear (K : Compacts OmegaDomain) : C(OmegaDomain, ℂ) →ₗ[ℂ] C(K, ℂ) :=
  (ContinuousMap.compCLM ℂ ℂ
    (⟨Subtype.val, continuous_subtype_val⟩ : C(K, OmegaDomain))).toLinearMap
private lemma restrictLinear_apply (K : Compacts OmegaDomain) (f : C(OmegaDomain, ℂ)) :
    restrictLinear K f = f.restrict (K : Set OmegaDomain) := by ext x; rfl

private def compactSeminormC : SeminormFamily ℂ C(OmegaDomain, ℂ) (Compacts OmegaDomain) :=
  fun K ↦ (normSeminorm ℂ C(K, ℂ)).comp (restrictLinear K)
private lemma compactSeminormC_apply (K : Compacts OmegaDomain) (f : C(OmegaDomain, ℂ)) :
    compactSeminormC K f = ‖f.restrict (K : Set OmegaDomain)‖ := by
  simp [compactSeminormC, restrictLinear_apply]

private lemma withSeminorms_compactSeminormC : WithSeminorms compactSeminormC := by
  have hgrp : IsTopologicalAddGroup C(OmegaDomain, ℂ) :=
    PolynormableSpace.isTopologicalAddGroup ℂ C(OmegaDomain, ℂ)
  rw [@SeminormFamily.withSeminorms_iff_topologicalSpace_eq_iInf _ _ _ _ _ _ _ hgrp]
  have ht : (ContinuousMap.compactOpen : TopologicalSpace C(OmegaDomain, ℂ)) =
      ⨅ K : Compacts OmegaDomain, TopologicalSpace.induced
        (ContinuousMap.restrict (K : Set OmegaDomain)) ContinuousMap.compactOpen := by
    rw [ContinuousMap.compactOpen_eq_iInf_induced]
    exact le_antisymm (le_iInf fun K ↦ iInf₂_le K.1 K.2)
      (le_iInf fun K ↦ le_iInf fun hK ↦ iInf_le _ (⟨K, hK⟩ : Compacts OmegaDomain))
  refine ht.trans (iInf_congr fun K ↦ ?_)
  have hind := (restrictLinear K).withSeminorms_induced (norm_withSeminorms ℂ C(K, ℂ))
  have htop := @WithSeminorms.topologicalSpace_eq_iInf _ _ _ _ _ _
    (TopologicalSpace.induced (restrictLinear K) ContinuousMap.compactOpen) _ hind
  have hfun : (restrictLinear K : C(OmegaDomain, ℂ) → C(K, ℂ)) =
      ContinuousMap.restrict (K : Set OmegaDomain) := funext (restrictLinear_apply K)
  rw [← hfun]; exact htop.trans (iInf_const (a :=
    (compactSeminormC K).toSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace))

private def compactSeminormHol :
    SeminormFamily ℂ holomorphicFunctionsOmega (Compacts OmegaDomain) :=
  compactSeminormC.comp holomorphicFunctionsOmega.toSubmodule.subtype
private lemma compactSeminormHol_apply (K : Compacts OmegaDomain) (F : holomorphicFunctionsOmega) :
    compactSeminormHol K F = ‖(F : C(OmegaDomain, ℂ)).restrict (K : Set OmegaDomain)‖ := by
  simp [compactSeminormHol, SeminormFamily.comp_apply, compactSeminormC_apply]
private lemma withSeminorms_compactSeminormHol : WithSeminorms compactSeminormHol :=
  Topology.IsInducing.subtypeVal.withSeminorms withSeminorms_compactSeminormC

/-! ### 2. Rational basis functions $f_{p,q}$ on $\Omega$ -/

private def oldBasisChart00 (p q : ℕ) (zw : ℂ × ℂ) : ℂ :=
  zw.1 ^ p * zw.2 ^ q / (1 - zw.1 * zw.2) ^ max p q
private def oldBasisChart11 (p q : ℕ) (uv : ℂ × ℂ) : ℂ :=
  (-1 : ℂ) ^ max p q * uv.1 ^ (max p q - p) * uv.2 ^ (max p q - q) / (1 - uv.1 * uv.2) ^ max p q
private def oldBasisChart01 (p q : ℕ) (zv : ℂ × ℂ) : ℂ :=
  zv.1 ^ p * zv.2 ^ (max p q - q) / (zv.2 - zv.1) ^ max p q
private def oldBasisChart10 (p q : ℕ) (uw : ℂ × ℂ) : ℂ :=
  uw.2 ^ q * uw.1 ^ (max p q - p) / (uw.1 - uw.2) ^ max p q

private lemma oldBasisChart00_swap (p q : ℕ) (z w : ℂ) :
    oldBasisChart00 p q (w, z) = oldBasisChart00 q p (z, w) := by
  simp [oldBasisChart00, max_comm p q, mul_comm]
private lemma oldBasisChart11_swap (p q : ℕ) (u v : ℂ) :
    oldBasisChart11 p q (v, u) = oldBasisChart11 q p (u, v) := by
  simp only [oldBasisChart11, max_comm p q]; ring
private lemma oldBasisChart10_eq_swap01 (p q : ℕ) (u w : ℂ) :
    oldBasisChart10 p q (u, w) = oldBasisChart01 q p (w, u) := by
  simp [oldBasisChart01, oldBasisChart10, max_comm p q]

private lemma oldBasisChart00_inv_snd (p q : ℕ) (z : ℂ) {v : ℂ} (hv : v ≠ 0) :
    oldBasisChart00 p q (z, v⁻¹) = oldBasisChart01 p q (z, v) := by
  set m := max p q
  rw [oldBasisChart00, oldBasisChart01, ← mul_div_mul_right _ _ (pow_ne_zero m hv)]
  have hpow : v ^ m = v ^ q * v ^ (m - q) := by rw [← pow_add, Nat.add_sub_of_le (le_max_right p q)]
  have hnum : z ^ p * (v⁻¹) ^ q * v ^ m = z ^ p * v ^ (m - q) := by
    rw [hpow, mul_assoc (z ^ p), ← mul_assoc ((v⁻¹) ^ q), ← mul_pow, inv_mul_cancel₀ hv,
      one_pow, one_mul]
  have hden : (1 - z * v⁻¹) ^ m * v ^ m = (v - z) ^ m := by
    rw [← mul_pow]; congr 1
    calc (1 - z * v⁻¹) * v = v - z * (v⁻¹ * v) := by ring
      _ = v - z := by rw [inv_mul_cancel₀ hv, mul_one]
  rw [hnum, hden]

private lemma oldBasisChart00_inv_fst (p q : ℕ) {u : ℂ} (hu : u ≠ 0) (w : ℂ) :
    oldBasisChart00 p q (u⁻¹, w) = oldBasisChart10 p q (u, w) := by
  rw [oldBasisChart00_swap, oldBasisChart00_inv_snd q p w hu, oldBasisChart10_eq_swap01]

private lemma oldBasisChart01_inv_fst (p q : ℕ) {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    oldBasisChart01 p q (u⁻¹, v) = oldBasisChart11 p q (u, v) := by
  set m := max p q
  have hne : (-u) ^ m ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr hu)
  rw [oldBasisChart01, oldBasisChart11, ← mul_div_mul_right _ _ hne]
  have hneg : (-u) ^ m = (-1 : ℂ) ^ m * (u ^ p * u ^ (m - p)) := by
    rw [← pow_add, Nat.add_sub_of_le (le_max_left p q), neg_eq_neg_one_mul, mul_pow]
  have hnum : (u⁻¹) ^ p * v ^ (m - q) * (-u) ^ m = (-1 : ℂ) ^ m * u ^ (m - p) * v ^ (m - q) := by
    calc (u⁻¹) ^ p * v ^ (m - q) * (-u) ^ m =
          (-1 : ℂ) ^ m * ((u⁻¹) ^ p * u ^ p * u ^ (m - p)) * v ^ (m - q) := by rw [hneg]; ring
      _ = (-1 : ℂ) ^ m * u ^ (m - p) * v ^ (m - q) := by
          rw [← mul_pow, inv_mul_cancel₀ hu, one_pow, one_mul]
  have hden : (v - u⁻¹) ^ m * (-u) ^ m = (1 - u * v) ^ m := by
    rw [← mul_pow]; congr 1
    calc (v - u⁻¹) * (-u) = u⁻¹ * u - u * v := by ring
      _ = 1 - u * v := by rw [inv_mul_cancel₀ hu]
  rw [hnum, hden]

private lemma oldBasisChart10_inv_snd (p q : ℕ) (u : ℂ) {v : ℂ} (hv : v ≠ 0) :
    oldBasisChart10 p q (u, v⁻¹) = oldBasisChart11 p q (u, v) := by
  rw [oldBasisChart10_eq_swap01, oldBasisChart01_inv_fst q p hv u, oldBasisChart11_swap]

/-- The rational basis function $f_{p,q}(z, w) = z^p w^q / (1 - z w)^{\max(p, q)}$ extended
holomorphically to all of `OmegaDomain`. -/
def oldBasisFun (p q : ℕ) (x : OmegaDomain) : ℂ :=
  x.fst.elim (x.snd.elim (oldBasisChart11 p q (0, 0)) fun w ↦ oldBasisChart10 p q (0, w))
    (fun z ↦ x.snd.elim (oldBasisChart01 p q (z, 0)) fun w ↦ oldBasisChart00 p q (z, w))

theorem oldBasisFun_def (p q : ℕ) (x : OmegaDomain) :
    oldBasisFun p q x = x.fst.elim
      (x.snd.elim ((-1 : ℂ) ^ max p q * (0 : ℂ) ^ (max p q - p) * (0 : ℂ) ^ (max p q - q))
        fun w ↦ w ^ q * (0 : ℂ) ^ (max p q - p) / (-w) ^ max p q)
      (fun z ↦ x.snd.elim (z ^ p * (0 : ℂ) ^ (max p q - q) / (-z) ^ max p q)
        fun w ↦ z ^ p * w ^ q / (1 - z * w) ^ max p q) := by
  rw [oldBasisFun]; generalize x.fst = a; generalize x.snd = b
  induction a using OnePoint.rec <;> induction b using OnePoint.rec <;>
    simp [oldBasisChart11, oldBasisChart10, oldBasisChart01, oldBasisChart00]

@[simp] theorem oldBasisFun_coeProdOmega (p q : ℕ) (z w : ℂ) (hzw : z * w ≠ 1) :
    oldBasisFun p q (coeProdOmega z w hzw) = z ^ p * w ^ q / (1 - z * w) ^ max p q := by
  rw [oldBasisFun, fst_coeProdOmega, snd_coeProdOmega]; rfl

theorem oldBasisFun_chart00Fun (p q : ℕ) {zw : ℂ × ℂ} (h : zw ∈ affineOmegaSet) :
    oldBasisFun p q (chart00Fun zw) = zw.1 ^ p * zw.2 ^ q / (1 - zw.1 * zw.2) ^ max p q := by
  rw [chart00Fun_apply h, oldBasisFun_coeProdOmega]

theorem oldBasisFun_chart01Fun (p q : ℕ) {zv : ℂ × ℂ} (h : zv ∈ coeInvOmegaSet) :
    oldBasisFun p q (chart01Fun zv) =
      zv.1 ^ p * zv.2 ^ (max p q - q) / (zv.2 - zv.1) ^ max p q := by
  rw [chart01Fun_apply h, oldBasisFun, fst_coeInvProdOmega, snd_coeInvProdOmega]
  rcases eq_or_ne zv.2 0 with hv | hv
  · rw [hv, OnePoint.invChart_symm_zero]; rfl
  · rw [OnePoint.invChart_symm_of_ne_zero hv]; exact oldBasisChart00_inv_snd p q zv.1 hv

theorem oldBasisFun_chart10Fun (p q : ℕ) {uw : ℂ × ℂ} (h : uw ∈ coeInvOmegaSet) :
    oldBasisFun p q (chart10Fun uw) =
      uw.2 ^ q * uw.1 ^ (max p q - p) / (uw.1 - uw.2) ^ max p q := by
  rw [chart10Fun_apply h, oldBasisFun, fst_invCoeProdOmega, snd_invCoeProdOmega]
  rcases eq_or_ne uw.1 0 with hu | hu
  · rw [hu, OnePoint.invChart_symm_zero]; rfl
  · rw [OnePoint.invChart_symm_of_ne_zero hu]; exact oldBasisChart00_inv_fst p q hu uw.2

theorem oldBasisFun_chart11Fun (p q : ℕ) {uv : ℂ × ℂ} (h : uv ∈ affineOmegaSet) :
    oldBasisFun p q (chart11Fun uv) = (-1 : ℂ) ^ max p q * uv.1 ^ (max p q - p) *
      uv.2 ^ (max p q - q) / (1 - uv.1 * uv.2) ^ max p q := by
  rw [chart11Fun_apply h, oldBasisFun]
  have hfst : (invChartProdOmega uv.1 uv.2 (mem_affineOmegaSet_iff.mp h)).fst =
      OnePoint.invChart.symm uv.1 := rfl
  have hsnd : (invChartProdOmega uv.1 uv.2 (mem_affineOmegaSet_iff.mp h)).snd =
      OnePoint.invChart.symm uv.2 := rfl
  rw [hfst, hsnd]
  rcases eq_or_ne uv.1 0 with hu | hu <;> rcases eq_or_ne uv.2 0 with hv | hv
  · rw [hu, hv, OnePoint.invChart_symm_zero]; rfl
  · rw [hu, OnePoint.invChart_symm_zero, OnePoint.invChart_symm_of_ne_zero hv]
    exact oldBasisChart10_inv_snd p q 0 hv
  · rw [hv, OnePoint.invChart_symm_of_ne_zero hu, OnePoint.invChart_symm_zero]
    exact oldBasisChart01_inv_fst p q hu 0
  · rw [OnePoint.invChart_symm_of_ne_zero hu, OnePoint.invChart_symm_of_ne_zero hv]
    change oldBasisChart00 p q (uv.1⁻¹, uv.2⁻¹) = oldBasisChart11 p q uv
    rw [oldBasisChart00_inv_snd p q uv.1⁻¹ hv, oldBasisChart01_inv_fst p q hu uv.2]

/-- Every basis function `oldBasisFun p q` is holomorphic on `OmegaDomain`. -/
theorem isHolomorphicOmega_oldBasisFun (p q : ℕ) : IsHolomorphicOmega (oldBasisFun p q) := by
  have hfst : ∀ x : ℂ × ℂ, AnalyticAt ℂ Prod.fst x := fun _ ↦ analyticAt_fst
  have hsnd : ∀ x : ℂ × ℂ, AnalyticAt ℂ Prod.snd x := fun _ ↦ analyticAt_snd
  rw [isHolomorphicOmega_iff_charts]; refine ⟨?_, ?_, ?_, ?_⟩
  · refine DifferentiableOn.congr (f := oldBasisChart00 p q) (fun zw hzw ↦ ?_)
      fun _ hzw ↦ oldBasisFun_chart00Fun p q hzw
    exact ((((hfst zw).pow p).mul ((hsnd zw).pow q)).div
      ((analyticAt_const.sub ((hfst zw).mul (hsnd zw))).pow (max p q))
      (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm (mem_affineOmegaSet_iff.mp hzw))))
      ).differentiableAt.differentiableWithinAt
  · refine DifferentiableOn.congr (f := oldBasisChart11 p q) (fun uv huv ↦ ?_)
      fun _ huv ↦ oldBasisFun_chart11Fun p q huv
    exact (((analyticAt_const.mul ((hfst uv).pow _)).mul ((hsnd uv).pow _)).div
      ((analyticAt_const.sub ((hfst uv).mul (hsnd uv))).pow (max p q))
      (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm (mem_affineOmegaSet_iff.mp huv))))
      ).differentiableAt.differentiableWithinAt
  · refine DifferentiableOn.congr (f := oldBasisChart01 p q) (fun zv hzv ↦ ?_)
      fun _ hzv ↦ oldBasisFun_chart01Fun p q hzv
    exact ((((hfst zv).pow p).mul ((hsnd zv).pow _)).div (((hsnd zv).sub (hfst zv)).pow (max p q))
      (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm (mem_coeInvOmegaSet_iff.mp hzv))))
      ).differentiableAt.differentiableWithinAt
  · refine DifferentiableOn.congr (f := oldBasisChart10 p q) (fun uw huw ↦ ?_)
      fun _ huw ↦ oldBasisFun_chart10Fun p q huw
    exact ((((hsnd uw).pow q).mul ((hfst uw).pow _)).div (((hfst uw).sub (hsnd uw)).pow (max p q))
      (pow_ne_zero _ (sub_ne_zero.mpr (mem_coeInvOmegaSet_iff.mp huw)))
      ).differentiableAt.differentiableWithinAt

/-- The rational basis function $f_{p,q}$ bundled as an element of `holomorphicFunctionsOmega`. -/
def oldBasisOmega (p q : ℕ) : holomorphicFunctionsOmega :=
  mkHolomorphicOmega (isHolomorphicOmega_oldBasisFun p q)
theorem oldBasisOmega_def (p q : ℕ) :
    oldBasisOmega p q = mkHolomorphicOmega (isHolomorphicOmega_oldBasisFun p q) := by
  rw [oldBasisOmega]
@[simp] theorem coe_oldBasisOmega_apply (p q : ℕ) (x : OmegaDomain) :
    ((oldBasisOmega p q : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) x =
      oldBasisFun p q x := by rw [oldBasisOmega_def, coe_mkHolomorphicOmega]

/-- Coordinate-swap symmetry $f_{p,q}(w, z) = f_{q,p}(z, w)$ on `OmegaDomain`. -/
@[simp] theorem oldBasisFun_omegaSwap (p q : ℕ) (x : OmegaDomain) :
    oldBasisFun p q (omegaSwap x) = oldBasisFun q p x := by
  rw [oldBasisFun, oldBasisFun, fst_omegaSwap, snd_omegaSwap]
  generalize x.fst = a; generalize x.snd = b
  induction a using OnePoint.rec <;> induction b using OnePoint.rec
  · exact oldBasisChart11_swap p q 0 0
  · rename_i w; exact (oldBasisChart10_eq_swap01 q p 0 w).symm
  · rename_i z; exact oldBasisChart10_eq_swap01 p q 0 z
  · rename_i z w; exact oldBasisChart00_swap p q z w

private lemma psi2_eq_omegaSwap_psi1 (z w : ℂ) :
    Psi2 (z, w) = omegaSwap (Psi1 (w, z)) := by
  have heq_ne : ∀ u v : ℂ, 1 + u * v ≠ 0 → Psi2 (u, v) = omegaSwap (Psi1 (v, u)) := fun u v h ↦ by
    rw [Psi2_apply_of_ne h, Psi1_apply_of_ne (by rwa [mul_comm])]
    exact OmegaDomain.ext (by simp [mul_comm v u])
  by_cases h : 1 + z * w ≠ 0
  · exact heq_ne z w h
  · push Not at h
    have hzw : z * w = -1 := eq_neg_of_add_eq_zero_right h
    let zn : ℕ → ℂ := fun n ↦ z + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * z
    have hne : ∀ n : ℕ, 1 + zn n * w ≠ 0 := fun n ↦ by
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have hval : 1 + zn n * w = -((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by
        calc 1 + zn n * w = 1 + (1 + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) * (z * w) := by
              simp only [zn]; ring
          _ = -((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by rw [hzw]; ring
      rw [hval, neg_ne_zero, Complex.ofReal_ne_zero]; exact hpos.ne'
    have h0 : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      have hc : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 0) := by
        simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto
      exact (hc.comp tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n ↦ by simp [one_div]
    have htend : Tendsto zn atTop (𝓝 z) := by
      simpa [zn] using tendsto_const_nhds.add (h0.mul tendsto_const_nhds)
    exact tendsto_nhds_unique
      ((contMDiff_psi2.continuous.tendsto (z, w)).comp (htend.prodMk_nhds tendsto_const_nhds))
      ((((omegaSwap.continuous.comp contMDiff_psi1.continuous).tendsto (w, z)).comp
        (tendsto_const_nhds.prodMk_nhds htend)).congr fun n ↦ (heq_ne (zn n) w (hne n)).symm)

/-- Evaluation of $f_{p,q}$ along the entire embedding $\Psi_1(z, w) = (z, w / (1 + z w))$. -/
theorem oldBasisFun_psi1 (p q : ℕ) (z w : ℂ) :
    oldBasisFun p q (Psi1 (z, w)) = z ^ p * w ^ q * (1 + z * w) ^ (max p q - q) := by
  set m := max p q
  let L : ℂ × ℂ → ℂ := fun zw ↦
    ((oldBasisOmega p q : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) (Psi1 zw)
  let R : ℂ × ℂ → ℂ := fun zw ↦ zw.1 ^ p * zw.2 ^ q * (1 + zw.1 * zw.2) ^ (m - q)
  have hL : Differentiable ℂ L := differentiable_comp_psi1 (oldBasisOmega p q)
  have hR : Differentiable ℂ R :=
    (((differentiable_fst (𝕜 := ℂ)).pow p).mul ((differentiable_snd (𝕜 := ℂ)).pow q)).mul
      (((differentiable_const (1 : ℂ)).add
        ((differentiable_fst (𝕜 := ℂ)).mul (differentiable_snd (𝕜 := ℂ)))).pow _)
  have han : AnalyticOnNhd ℂ (fun zw ↦ L zw - R zw) univ :=
    (hL.sub hR).differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ
  have ho : IsOpen {zw : ℂ × ℂ | 1 + zw.1 * zw.2 ≠ 0} :=
    isOpen_ne.preimage (continuous_const.add (continuous_fst.mul continuous_snd))
  have hev : (fun zw ↦ L zw - R zw) =ᶠ[𝓝 (0, 0)] 0 := by
    filter_upwards [ho.mem_nhds (by simp : ((0 : ℂ), (0 : ℂ)) ∈ _)] with zw hzw
    simp only [L, R, Pi.zero_apply, sub_eq_zero, coe_oldBasisOmega_apply]
    rw [Psi1_apply_of_ne hzw, oldBasisFun_coeProdOmega]
    have hsub : 1 - zw.1 * (zw.2 / (1 + zw.1 * zw.2)) = (1 + zw.1 * zw.2)⁻¹ := by
      field_simp [hzw]; ring
    have hpow : (1 + zw.1 * zw.2) ^ m = (1 + zw.1 * zw.2) ^ q * (1 + zw.1 * zw.2) ^ (m - q) := by
      rw [← pow_add, Nat.add_sub_of_le (le_max_right p q)]
    rw [hsub, inv_pow, div_inv_eq_mul, div_pow, hpow]
    have hqne : (1 + zw.1 * zw.2) ^ q ≠ 0 := pow_ne_zero q hzw
    field_simp [hqne]
  have hzero := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    PreconnectedSpace.isPreconnected_univ (mem_univ (0, 0)) hev (mem_univ (z, w))
  exact sub_eq_zero.mp (by simpa [L, R] using hzero)

theorem oldBasisFun_psi1_of_lt {p q : ℕ} (hpq : p < q) (z w : ℂ) :
    oldBasisFun p q (Psi1 (z, w)) = z ^ p * w ^ q := by
  rw [oldBasisFun_psi1, max_eq_right hpq.le, Nat.sub_self, pow_zero, mul_one]
theorem oldBasisFun_psi1_of_le {p q : ℕ} (hqp : q ≤ p) (z w : ℂ) :
    oldBasisFun p q (Psi1 (z, w)) = z ^ p * w ^ q * (1 + z * w) ^ (p - q) := by
  rw [oldBasisFun_psi1, max_eq_left hqp]

/-- Evaluation of $f_{p,q}$ along the entire embedding $\Psi_2(z, w) = (z / (1 + z w), w)$. -/
theorem oldBasisFun_psi2 (p q : ℕ) (z w : ℂ) :
    oldBasisFun p q (Psi2 (z, w)) = z ^ p * w ^ q * (1 + z * w) ^ (max p q - p) := by
  rw [psi2_eq_omegaSwap_psi1, oldBasisFun_omegaSwap, oldBasisFun_psi1, max_comm q p,
    mul_comm (w ^ q) (z ^ p), mul_comm w z]
theorem oldBasisFun_psi2_of_le {p q : ℕ} (hqp : q ≤ p) (z w : ℂ) :
    oldBasisFun p q (Psi2 (z, w)) = z ^ p * w ^ q := by
  rw [oldBasisFun_psi2, max_eq_left hqp, Nat.sub_self, pow_zero, mul_one]
theorem oldBasisFun_psi2_of_lt {p q : ℕ} (hpq : p < q) (z w : ℂ) :
    oldBasisFun p q (Psi2 (z, w)) = z ^ p * w ^ q * (1 + z * w) ^ (q - p) := by
  rw [oldBasisFun_psi2, max_eq_right hpq.le]

/-! ### 3. Cauchy integral coordinate functionals $b_{p,q}$ and radius estimates -/

private def cauchyCoeff2D (G : ℂ × ℂ → ℂ) (r₁ r₂ : ℝ) (p q : ℕ) : ℂ :=
  -(4 * (Real.pi : ℂ) ^ 2)⁻¹ *
    ∮ z in C(0, r₁), (∮ w in C(0, r₂), G (z, w) / w ^ (q + 1)) / z ^ (p + 1)

private lemma two_pi_I_mul_self :
    (2 * (Real.pi : ℂ) * Complex.I) * (2 * (Real.pi : ℂ) * Complex.I) = -(4 * (Real.pi : ℂ) ^ 2) :=
  (show _ = 4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 by ring).trans (by rw [Complex.I_sq]; ring)
private lemma two_pi_I_inv_mul_two_pi_I_inv :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (2 * (Real.pi : ℂ) * Complex.I)⁻¹ =
      -(4 * (Real.pi : ℂ) ^ 2)⁻¹ := by rw [← mul_inv, two_pi_I_mul_self, inv_neg]

private lemma circleIntegral_div_pow_eq_iteratedDeriv {h : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hh : DifferentiableOn ℂ h (closedBall 0 R)) (n : ℕ) :
    (∮ z in C(0, R), h z / z ^ (n + 1)) =
      (2 * (Real.pi : ℂ) * Complex.I / (n.factorial : ℂ)) * iteratedDeriv n h 0 := by
  simpa only [sub_zero, smul_eq_mul, one_div_mul_eq_div] using
    hh.circleIntegral_one_div_sub_center_pow_smul hR n

private lemma circleIntegral_eq_zero_of_differentiableOn_closedBall {h : ℂ → ℂ} {R : ℝ}
    (hR : 0 < R) (hh : DifferentiableOn ℂ h (closedBall 0 R)) : (∮ z in C(0, R), h z) = 0 := by
  have hmul : DifferentiableOn ℂ (fun z : ℂ ↦ z * h z) (closedBall 0 R) :=
    differentiableOn_id.mul hh
  have h1 := circleIntegral_div_pow_eq_iteratedDeriv hR hmul 0
  have hcongr : (∮ z in C(0, R), z * h z / z ^ (0 + 1)) = ∮ z in C(0, R), h z :=
    circleIntegral.integral_congr hR.le fun z hz ↦ by
      have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith
      rw [zero_add, pow_one, mul_div_cancel_left₀ _ hz0]
  rw [← hcongr, h1, iteratedDeriv_zero, zero_mul, mul_zero]

private lemma differentiable_circleIntegral_div_pow {G : ℂ × ℂ → ℂ} (hG : Differentiable ℂ G)
    (q : ℕ) : Differentiable ℂ (fun z : ℂ ↦ ∮ w in C(0, 1), G (z, w) / w ^ (q + 1)) := fun z₀ ↦ by
  refine (TauCeti.analyticAt_circleIntegral (c := 0) (R := 1)
    (f := fun zw : ℂ × ℂ ↦ G zw / zw.2 ^ (q + 1)) (p₀ := z₀) fun w hw ↦ ?_).differentiableAt
  have hw0 : w ≠ 0 := fun h0 ↦ by
    rw [h0, abs_of_pos one_pos, mem_sphere_zero_iff_norm, norm_zero] at hw; linarith
  exact (hG.differentiableOn.analyticAt_of_finiteDimensional univ_mem).div
    (analyticAt_snd.pow (q + 1)) (pow_ne_zero (q + 1) hw0)

private lemma cauchyCoeff2D_radius_invariance {G : ℂ × ℂ → ℂ} (hG : Differentiable ℂ G)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (p q : ℕ) :
    cauchyCoeff2D G r₁ r₂ p q = cauchyCoeff2D G 1 1 p q := by
  have hinner : ∀ z : ℂ, (∮ w in C(0, r₂), G (z, w) / w ^ (q + 1)) =
      ∮ w in C(0, 1), G (z, w) / w ^ (q + 1) := fun z ↦ by
    have hz : Differentiable ℂ (fun w ↦ G (z, w)) :=
      hG.comp ((differentiable_const z).prodMk differentiable_id)
    rw [circleIntegral_div_pow_eq_iteratedDeriv hr₂ hz.differentiableOn q,
      circleIntegral_div_pow_eq_iteratedDeriv one_pos hz.differentiableOn q]
  have hH := differentiable_circleIntegral_div_pow hG q
  rw [cauchyCoeff2D, cauchyCoeff2D]; congr 1; simp_rw [hinner]
  rw [circleIntegral_div_pow_eq_iteratedDeriv hr₁ hH.differentiableOn p,
    circleIntegral_div_pow_eq_iteratedDeriv one_pos hH.differentiableOn p]

private lemma norm_cauchyCoeff2D_le {G : ℂ × ℂ → ℂ} {r₁ r₂ B : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (p q : ℕ) (hB : ∀ z ∈ sphere (0 : ℂ) r₁, ∀ w ∈ sphere (0 : ℂ) r₂, ‖G (z, w)‖ ≤ B) :
    ‖cauchyCoeff2D G r₁ r₂ p q‖ ≤ B / (r₁ ^ p * r₂ ^ q) := by
  have hinner : ∀ z ∈ sphere (0 : ℂ) r₁,
      ‖∮ w in C(0, r₂), G (z, w) / w ^ (q + 1)‖ ≤ 2 * Real.pi * B / r₂ ^ q := fun z hz ↦
    (circleIntegral.norm_integral_le_of_norm_le_const hr₂.le fun w hw ↦ by
      rw [norm_div, norm_pow, mem_sphere_zero_iff_norm.mp hw]
      exact div_le_div_of_nonneg_right (hB z hz w hw) (by positivity)).trans_eq
      (by rw [pow_succ]; field_simp [hr₂.ne'])
  have houter : ‖∮ z in C(0, r₁), (∮ w in C(0, r₂), G (z, w) / w ^ (q + 1)) / z ^ (p + 1)‖ ≤
      4 * Real.pi ^ 2 * B / (r₁ ^ p * r₂ ^ q) :=
    (circleIntegral.norm_integral_le_of_norm_le_const hr₁.le fun z hz ↦ by
      rw [norm_div, norm_pow, mem_sphere_zero_iff_norm.mp hz]
      exact div_le_div_of_nonneg_right (hinner z hz) (by positivity)).trans_eq
      (by rw [pow_succ]; field_simp [hr₁.ne', hr₂.ne']; ring)
  have hconst : ‖-(4 * (Real.pi : ℂ) ^ 2)⁻¹‖ = (4 * Real.pi ^ 2)⁻¹ := by
    rw [norm_neg, norm_inv, norm_mul, norm_pow, Complex.norm_ofNat,
      Complex.norm_of_nonneg Real.pi_pos.le]
  rw [cauchyCoeff2D, norm_mul, hconst]
  exact (mul_le_mul_of_nonneg_left houter (by positivity)).trans_eq
    (by have hpi := Real.pi_ne_zero; field_simp [hpi, hr₁.ne', hr₂.ne'])

private lemma circleIntegral_swap {K : ℂ × ℂ → ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hK : ContinuousOn K (sphere (0 : ℂ) r₁ ×ˢ sphere (0 : ℂ) r₂)) :
    (∮ z in C(0, r₁), ∮ w in C(0, r₂), K (z, w)) =
      ∮ w in C(0, r₂), ∮ z in C(0, r₁), K (z, w) := by
  let f : (Fin 2 → ℂ) → ℂ := fun x ↦ K (x 0, x 1)
  let c : Fin 2 → ℂ := 0; let R : Fin 2 → ℝ := ![r₁, r₂]
  have hR : ∀ i : Fin 2, 0 ≤ R i := fun i ↦ by fin_cases i <;> assumption
  have hmap : Continuous (torusMap c R) := TauCeti.continuous_torusMap c R
  have hf : TorusIntegrable f c R :=
    (hK.comp_continuous (((continuous_apply 0).comp hmap).prodMk ((continuous_apply 1).comp hmap))
      fun θ ↦ ⟨TauCeti.torusMap_mem_pi_sphere (c := c) hR θ 0 (mem_univ 0),
        TauCeti.torusMap_mem_pi_sphere (c := c) hR θ 1 (mem_univ 1)⟩).integrableOn_Icc
  have h0 := torusIntegral_succAbove hf 0; have h1 := torusIntegral_succAbove hf 1
  simp only [c, R, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have h0' : (∯ x in T(c, R), f x) = ∮ z in C(0, r₁), ∮ w in C(0, r₂), K (z, w) := by
    rw [h0]; exact circleIntegral.integral_congr hr₁ fun z _ ↦ by rw [torusIntegral_dim1]; simp [f]
  have h1' : (∯ x in T(c, R), f x) = ∮ w in C(0, r₂), ∮ z in C(0, r₁), K (z, w) := by
    rw [h1]; refine circleIntegral.integral_congr hr₂ fun w _ ↦ ?_
    rw [torusIntegral_dim1, show (![r₁, r₂] ∘ Fin.succAbove (1 : Fin 2)) 0 = r₁ from rfl]
    exact circleIntegral.integral_congr hr₁ fun _ _ ↦ rfl
  exact h0'.symm.trans h1'

private lemma cauchyCoeff2D_swap {H : ℂ × ℂ → ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hH : ContinuousOn H (sphere (0 : ℂ) r₂ ×ˢ sphere (0 : ℂ) r₁)) (p q : ℕ) :
    cauchyCoeff2D (fun zw ↦ H (zw.2, zw.1)) r₁ r₂ p q = cauchyCoeff2D H r₂ r₁ q p := by
  rw [cauchyCoeff2D, cauchyCoeff2D]; congr 1
  let K : ℂ × ℂ → ℂ := fun zw ↦ H (zw.2, zw.1) / (zw.1 ^ (p + 1) * zw.2 ^ (q + 1))
  have hK : ContinuousOn K (sphere (0 : ℂ) r₁ ×ˢ sphere (0 : ℂ) r₂) :=
    (hH.comp (continuous_snd.prodMk continuous_fst).continuousOn
      (by rintro _ ⟨h1, h2⟩; exact ⟨h2, h1⟩)).div
      ((continuous_fst.pow (p + 1)).mul (continuous_snd.pow (q + 1))).continuousOn
      fun zw ⟨hz, hw⟩ ↦ mul_ne_zero
        (pow_ne_zero _ fun h0 ↦ by rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith)
        (pow_ne_zero _ fun h0 ↦ by rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hw; linarith)
  have hL : (∮ z in C(0, r₁), (∮ w in C(0, r₂), H (w, z) / w ^ (q + 1)) / z ^ (p + 1)) =
      ∮ z in C(0, r₁), ∮ w in C(0, r₂), K (z, w) :=
    circleIntegral.integral_congr hr₁.le fun z _ ↦ by
      rw [div_eq_inv_mul, ← circleIntegral.integral_const_mul]
      exact circleIntegral.integral_congr hr₂.le fun w _ ↦ by simp only [K]; ring
  have hR : (∮ w in C(0, r₂), (∮ z in C(0, r₁), H (w, z) / z ^ (p + 1)) / w ^ (q + 1)) =
      ∮ w in C(0, r₂), ∮ z in C(0, r₁), K (z, w) :=
    circleIntegral.integral_congr hr₂.le fun w _ ↦ by
      rw [div_eq_inv_mul, ← circleIntegral.integral_const_mul]
      exact circleIntegral.integral_congr hr₁.le fun z _ ↦ by simp only [K]; ring
  rw [hL, hR]; exact circleIntegral_swap hr₁.le hr₂.le hK

private lemma cauchyCoeff2D_add {G₁ G₂ : ℂ × ℂ → ℂ}
    (hG₁ : Differentiable ℂ G₁) (hG₂ : Differentiable ℂ G₂) (p q : ℕ) :
    cauchyCoeff2D (fun zw ↦ G₁ zw + G₂ zw) 1 1 p q =
      cauchyCoeff2D G₁ 1 1 p q + cauchyCoeff2D G₂ 1 1 p q := by
  have hci_div (f : ℂ → ℂ) (hf : Continuous f) (k : ℕ) :
      CircleIntegrable (fun z ↦ f z / z ^ (k + 1)) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one fun z hz ↦
      (hf.continuousAt.div (continuous_id.pow (k + 1)).continuousAt (pow_ne_zero _ fun h0 ↦ by
        change z = 0 at h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz
        norm_num at hz)).continuousWithinAt
  rw [cauchyCoeff2D, cauchyCoeff2D, cauchyCoeff2D, ← mul_add]; congr 1
  rw [circleIntegral.integral_congr zero_le_one fun z _ ↦ by
    simp_rw [add_div]
    rw [circleIntegral.integral_add
      (hci_div (fun w ↦ G₁ (z, w))
        (hG₁.continuous.comp (continuous_const.prodMk continuous_id)) q)
      (hci_div (fun w ↦ G₂ (z, w))
        (hG₂.continuous.comp (continuous_const.prodMk continuous_id)) q), add_div]]
  exact circleIntegral.integral_add
    (hci_div _ (differentiable_circleIntegral_div_pow hG₁ q).continuous p)
    (hci_div _ (differentiable_circleIntegral_div_pow hG₂ q).continuous p)

private lemma cauchyCoeff2D_const_mul (c : ℂ) (G : ℂ × ℂ → ℂ) (r₁ r₂ : ℝ) (p q : ℕ) :
    cauchyCoeff2D (fun zw ↦ c * G zw) r₁ r₂ p q = c * cauchyCoeff2D G r₁ r₂ p q := by
  rw [cauchyCoeff2D, cauchyCoeff2D]
  simp_rw [mul_div_assoc c, circleIntegral.integral_const_mul, mul_div_assoc c]
  rw [circleIntegral.integral_const_mul]; ring

private lemma cauchyCoeff2D_finset_sum {ι : Type*} (s : Finset ι) (G : ι → ℂ × ℂ → ℂ)
    (hG : ∀ i ∈ s, Differentiable ℂ (G i)) (p q : ℕ) :
    cauchyCoeff2D (fun zw ↦ ∑ i ∈ s, G i zw) 1 1 p q =
      ∑ i ∈ s, cauchyCoeff2D (G i) 1 1 p q := by
  classical
  induction s using Finset.induction with
  | empty => simp [cauchyCoeff2D, circleIntegral]
  | @insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    rw [cauchyCoeff2D_add (hG a (Finset.mem_insert_self a t))
      (fun zw ↦ DifferentiableAt.fun_sum fun i hi ↦ (hG i (Finset.mem_insert_of_mem hi)) zw),
      ih fun i hi ↦ hG i (Finset.mem_insert_of_mem hi)]

/-- The Schauder coordinate functional $b_{p,q}(F)$ on `holomorphicFunctionsOmega` defined via
iterated Cauchy integrals over $\partial \mathbb{D} \times \partial \mathbb{D}$. -/
def oldBasisCoeff (p q : ℕ) (F : holomorphicFunctionsOmega) : ℂ :=
  if p < q then
    -(4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∮ z in C(0, 1),
      (∮ w in C(0, 1), (F : C(OmegaDomain, ℂ)) (Psi1 (z, w)) / w ^ (q + 1)) / z ^ (p + 1)
  else
    -(4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∮ z in C(0, 1),
      (∮ w in C(0, 1), (F : C(OmegaDomain, ℂ)) (Psi2 (z, w)) / w ^ (q + 1)) / z ^ (p + 1)

theorem oldBasisCoeff_def (p q : ℕ) (F : holomorphicFunctionsOmega) :
    oldBasisCoeff p q F =
      if p < q then
        -(4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∮ z in C(0, 1),
          (∮ w in C(0, 1), (F : C(OmegaDomain, ℂ)) (Psi1 (z, w)) / w ^ (q + 1)) / z ^ (p + 1)
      else
        -(4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∮ z in C(0, 1),
          (∮ w in C(0, 1), (F : C(OmegaDomain, ℂ)) (Psi2 (z, w)) / w ^ (q + 1)) / z ^ (p + 1) := by
  rw [oldBasisCoeff]

theorem oldBasisCoeff_of_lt {p q : ℕ} (hpq : p < q) (F : holomorphicFunctionsOmega) :
    oldBasisCoeff p q F = -(4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∮ z in C(0, 1),
      (∮ w in C(0, 1), (F : C(OmegaDomain, ℂ)) (Psi1 (z, w)) / w ^ (q + 1)) / z ^ (p + 1) := by
  rw [oldBasisCoeff_def, ite_eq_left_iff.mpr fun h ↦ absurd hpq h]

theorem oldBasisCoeff_of_ge {p q : ℕ} (hqp : q ≤ p) (F : holomorphicFunctionsOmega) :
    oldBasisCoeff p q F = -(4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∮ z in C(0, 1),
      (∮ w in C(0, 1), (F : C(OmegaDomain, ℂ)) (Psi2 (z, w)) / w ^ (q + 1)) / z ^ (p + 1) := by
  rw [oldBasisCoeff_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hqp)]

/-- Arbitrary-radius Cauchy integral representation of $b_{p,q}(F)$ for $p < q$ and
$r_1, r_2 > 0$. -/
theorem oldBasisCoeff_eq_circleIntegral_of_lt {p q : ℕ} (hpq : p < q)
    (F : holomorphicFunctionsOmega) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    oldBasisCoeff p q F = -(4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∮ z in C(0, r₁),
      (∮ w in C(0, r₂), (F : C(OmegaDomain, ℂ)) (Psi1 (z, w)) / w ^ (q + 1)) / z ^ (p + 1) := by
  rw [oldBasisCoeff_of_lt hpq]
  exact (cauchyCoeff2D_radius_invariance (G := fun zw ↦ (F : C(OmegaDomain, ℂ)) (Psi1 zw))
    (differentiable_comp_psi1 F) hr₁ hr₂ p q).symm

/-- Arbitrary-radius Cauchy integral representation of $b_{p,q}(F)$ for $q \le p$ and
$r_1, r_2 > 0$. -/
theorem oldBasisCoeff_eq_circleIntegral_of_ge {p q : ℕ} (hqp : q ≤ p)
    (F : holomorphicFunctionsOmega) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    oldBasisCoeff p q F = -(4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∮ z in C(0, r₁),
      (∮ w in C(0, r₂), (F : C(OmegaDomain, ℂ)) (Psi2 (z, w)) / w ^ (q + 1)) / z ^ (p + 1) := by
  rw [oldBasisCoeff_of_ge hqp]
  exact (cauchyCoeff2D_radius_invariance (G := fun zw ↦ (F : C(OmegaDomain, ℂ)) (Psi2 zw))
    (differentiable_comp_psi2 F) hr₁ hr₂ p q).symm

/-- Cauchy estimate for $b_{p,q}(F)$ when $p < q$ from any uniform bound $B$ on
$|z| = r_1, |w| = r_2$. -/
theorem norm_oldBasisCoeff_le_of_lt {p q : ℕ} (hpq : p < q) (F : holomorphicFunctionsOmega)
    {r₁ r₂ B : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hB : ∀ z ∈ sphere (0 : ℂ) r₁, ∀ w ∈ sphere (0 : ℂ) r₂,
      ‖(F : C(OmegaDomain, ℂ)) (Psi1 (z, w))‖ ≤ B) :
    ‖oldBasisCoeff p q F‖ ≤ B / (r₁ ^ p * r₂ ^ q) := by
  rw [oldBasisCoeff_eq_circleIntegral_of_lt hpq F hr₁ hr₂]
  exact norm_cauchyCoeff2D_le (G := fun zw ↦ (F : C(OmegaDomain, ℂ)) (Psi1 zw)) hr₁ hr₂ p q hB

/-- Cauchy estimate for $b_{p,q}(F)$ when $q \le p$ from any uniform bound $B$ on
$|z| = r_1, |w| = r_2$. -/
theorem norm_oldBasisCoeff_le_of_ge {p q : ℕ} (hqp : q ≤ p) (F : holomorphicFunctionsOmega)
    {r₁ r₂ B : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hB : ∀ z ∈ sphere (0 : ℂ) r₁, ∀ w ∈ sphere (0 : ℂ) r₂,
      ‖(F : C(OmegaDomain, ℂ)) (Psi2 (z, w))‖ ≤ B) :
    ‖oldBasisCoeff p q F‖ ≤ B / (r₁ ^ p * r₂ ^ q) := by
  rw [oldBasisCoeff_eq_circleIntegral_of_ge hqp F hr₁ hr₂]
  exact norm_cauchyCoeff2D_le (G := fun zw ↦ (F : C(OmegaDomain, ℂ)) (Psi2 zw)) hr₁ hr₂ p q hB

private lemma bddAbove_range_norm_psi {r₁ r₂ : ℝ} (F : holomorphicFunctionsOmega)
    {Ψ : ℂ × ℂ → OmegaDomain} (hΨ : Continuous Ψ) :
    BddAbove (Set.range fun zw : sphere (0 : ℂ) r₁ × sphere (0 : ℂ) r₂ ↦
      ‖(F : C(OmegaDomain, ℂ)) (Ψ (zw.1.1, zw.2.1))‖) :=
  (isCompact_range (((F : C(OmegaDomain, ℂ)).continuous.comp (hΨ.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)))).norm)).bddAbove

/-- Sphere-supremum Cauchy estimate $|b_{p,q}(F)| \le r_1^{-p} r_2^{-q}
\sup_{|z|=r_1, |w|=r_2} |F(\Psi_1(z, w))|$ for $p < q$. -/
theorem norm_oldBasisCoeff_le_iSup_of_lt {p q : ℕ} (hpq : p < q) (F : holomorphicFunctionsOmega)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ‖oldBasisCoeff p q F‖ ≤
      (⨆ zw : sphere (0 : ℂ) r₁ × sphere (0 : ℂ) r₂,
        ‖(F : C(OmegaDomain, ℂ)) (Psi1 (zw.1.1, zw.2.1))‖) / (r₁ ^ p * r₂ ^ q) :=
  norm_oldBasisCoeff_le_of_lt hpq F hr₁ hr₂ fun z hz w hw ↦
    le_ciSup (bddAbove_range_norm_psi F contMDiff_psi1.continuous) (⟨z, hz⟩, ⟨w, hw⟩)

/-- Sphere-supremum Cauchy estimate $|b_{p,q}(F)| \le r_1^{-p} r_2^{-q}
\sup_{|z|=r_1, |w|=r_2} |F(\Psi_2(z, w))|$ for $q \le p$. -/
theorem norm_oldBasisCoeff_le_iSup_of_ge {p q : ℕ} (hqp : q ≤ p) (F : holomorphicFunctionsOmega)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ‖oldBasisCoeff p q F‖ ≤
      (⨆ zw : sphere (0 : ℂ) r₁ × sphere (0 : ℂ) r₂,
        ‖(F : C(OmegaDomain, ℂ)) (Psi2 (zw.1.1, zw.2.1))‖) / (r₁ ^ p * r₂ ^ q) :=
  norm_oldBasisCoeff_le_of_ge hqp F hr₁ hr₂ fun z hz w hw ↦
    le_ciSup (bddAbove_range_norm_psi F contMDiff_psi2.continuous) (⟨z, hz⟩, ⟨w, hw⟩)

private def psiTorusCompacts (r₁ r₂ : ℝ) : Compacts OmegaDomain :=
  let S : Set (ℂ × ℂ) := sphere (0 : ℂ) r₁ ×ˢ sphere (0 : ℂ) r₂
  have hSc : IsCompact S := (isCompact_sphere 0 r₁).prod (isCompact_sphere 0 r₂)
  ⟨Psi1 '' S ∪ Psi2 '' S,
    (hSc.image contMDiff_psi1.continuous).union (hSc.image contMDiff_psi2.continuous)⟩

private lemma norm_oldBasisCoeff_le_psiTorus {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (p q : ℕ) (F : holomorphicFunctionsOmega) :
    ‖oldBasisCoeff p q F‖ ≤
      compactSeminormHol (psiTorusCompacts r₁ r₂) F / (r₁ ^ p * r₂ ^ q) := by
  rw [compactSeminormHol_apply]; by_cases hpq : p < q
  · exact norm_oldBasisCoeff_le_of_lt hpq F hr₁ hr₂ fun z hz w hw ↦
      ContinuousMap.norm_coe_le_norm
        ((F : C(OmegaDomain, ℂ)).restrict (psiTorusCompacts r₁ r₂ : Set OmegaDomain))
        ⟨Psi1 (z, w), Or.inl ⟨(z, w), ⟨hz, hw⟩, rfl⟩⟩
  · exact norm_oldBasisCoeff_le_of_ge (not_lt.mp hpq) F hr₁ hr₂ fun z hz w hw ↦
      ContinuousMap.norm_coe_le_norm
        ((F : C(OmegaDomain, ℂ)).restrict (psiTorusCompacts r₁ r₂ : Set OmegaDomain))
        ⟨Psi2 (z, w), Or.inr ⟨(z, w), ⟨hz, hw⟩, rfl⟩⟩

/-- Uniform Cauchy estimate for the Schauder coefficients $b_{p,q}(F)$ at arbitrary radii
$r_1, r_2 > 0$: there exists $M > 0$ such that $|b_{p,q}(F)| \le M / (r_1^p r_2^q)$ for all
$p, q \in \mathbb{N}$. -/
theorem norm_oldBasisCoeff_le (F : holomorphicFunctionsOmega) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∃ M : ℝ, 0 < M ∧ ∀ p q : ℕ, ‖oldBasisCoeff p q F‖ ≤ M / (r₁ ^ p * r₂ ^ q) :=
  ⟨max 1 (compactSeminormHol (psiTorusCompacts r₁ r₂) F),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun p q ↦
      (norm_oldBasisCoeff_le_psiTorus hr₁ hr₂ p q F).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))⟩

private lemma oldBasisCoeff_eq_cauchyCoeff2D (p q : ℕ) (F : holomorphicFunctionsOmega) :
    oldBasisCoeff p q F = if p < q then
      cauchyCoeff2D (fun zw ↦ (F : C(OmegaDomain, ℂ)) (Psi1 zw)) 1 1 p q
    else cauchyCoeff2D (fun zw ↦ (F : C(OmegaDomain, ℂ)) (Psi2 zw)) 1 1 p q := by
  rw [oldBasisCoeff, cauchyCoeff2D, cauchyCoeff2D]

private def oldBasisCoordLinear (idx : ℕ × ℕ) : holomorphicFunctionsOmega →ₗ[ℂ] ℂ where
  toFun F := oldBasisCoeff idx.1 idx.2 F
  map_add' F G := by
    simp only [oldBasisCoeff_eq_cauchyCoeff2D, Subalgebra.coe_add, ContinuousMap.add_apply]
    split_ifs with hpq
    · exact cauchyCoeff2D_add (G₁ := fun zw ↦ (F : C(OmegaDomain, ℂ)) (Psi1 zw))
        (G₂ := fun zw ↦ (G : C(OmegaDomain, ℂ)) (Psi1 zw))
        (differentiable_comp_psi1 F) (differentiable_comp_psi1 G) idx.1 idx.2
    · exact cauchyCoeff2D_add (G₁ := fun zw ↦ (F : C(OmegaDomain, ℂ)) (Psi2 zw))
        (G₂ := fun zw ↦ (G : C(OmegaDomain, ℂ)) (Psi2 zw))
        (differentiable_comp_psi2 F) (differentiable_comp_psi2 G) idx.1 idx.2
  map_smul' c F := by
    simp only [oldBasisCoeff_eq_cauchyCoeff2D, RingHom.id_apply, Subalgebra.coe_smul,
      ContinuousMap.smul_apply, smul_eq_mul]
    split_ifs with hpq
    · exact cauchyCoeff2D_const_mul c (fun zw ↦ (F : C(OmegaDomain, ℂ)) (Psi1 zw)) 1 1 idx.1 idx.2
    · exact cauchyCoeff2D_const_mul c (fun zw ↦ (F : C(OmegaDomain, ℂ)) (Psi2 zw)) 1 1 idx.1 idx.2

/-- The continuous biorthogonal coordinate functional $b_{p,q} \in \mathcal{H}(\Omega)'$. -/
def oldBasisCoordCLM (idx : ℕ × ℕ) : StrongDual ℂ holomorphicFunctionsOmega where
  toLinearMap := oldBasisCoordLinear idx
  cont := WithSeminorms.continuous_of_isBounded withSeminorms_compactSeminormHol
    (norm_withSeminorms ℂ ℂ) (oldBasisCoordLinear idx) <|
      Seminorm.IsBounded.of_real fun _ ↦ ⟨{psiTorusCompacts 1 1}, 1, fun F ↦ by
        rw [Finset.sup_singleton, one_mul]; change ‖oldBasisCoeff idx.1 idx.2 F‖ ≤ _
        simpa using norm_oldBasisCoeff_le_psiTorus one_pos one_pos idx.1 idx.2 F⟩

@[simp] theorem oldBasisCoordCLM_apply (idx : ℕ × ℕ) (F : holomorphicFunctionsOmega) :
    oldBasisCoordCLM idx F = oldBasisCoeff idx.1 idx.2 F := by rw [oldBasisCoordCLM]; rfl

/-! ### 4. Biorthogonality and injectivity of coordinate functionals -/

private lemma hol_of_mem (F : holomorphicFunctionsOmega) :
    IsHolomorphicOmega (F : C(OmegaDomain, ℂ)) :=
  mem_holomorphicFunctionsOmega_iff.mp F.2

private lemma continuousOn_sum_range {α : Type*} [TopologicalSpace α] {s : Set α}
    (N : ℕ) {f : ℕ → α → ℂ} (hf : ∀ b, ContinuousOn (f b) s) :
    ContinuousOn (fun x ↦ ∑ b ∈ Finset.range N, f b x) s := by
  induction N with
  | zero => simpa using continuousOn_const
  | succ n ih => simp_rw [Finset.sum_range_succ]; exact ih.add (hf n)

private lemma circleIntegral_pow_div_pow {r : ℝ} (hr : 0 < r) (a b : ℕ) :
    (∮ z in C(0, r), z ^ a / z ^ (b + 1)) =
      if a = b then 2 * (Real.pi : ℂ) * Complex.I else 0 := by
  by_cases hab : a = b
  · subst hab; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hcongr : (∮ z in C(0, r), z ^ a / z ^ (a + 1)) = ∮ z in C(0, r), (z - 0)⁻¹ :=
      circleIntegral.integral_congr hr.le fun z hz ↦ by
        have hz0 : z ≠ 0 := fun h0 ↦ by
          rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith
        rw [pow_succ, div_mul_eq_div_div, div_self (pow_ne_zero a hz0), one_div, sub_zero]
    rw [hcongr, circleIntegral.integral_sub_center_inv 0 hr.ne']
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    have hcongr : (∮ z in C(0, r), z ^ a / z ^ (b + 1)) =
        ∮ z in C(0, r), (z - 0) ^ ((a : ℤ) - ((b : ℤ) + 1)) :=
      circleIntegral.integral_congr hr.le fun z hz ↦ by
        have hz0 : z ≠ 0 := fun h0 ↦ by
          rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith
        rw [sub_zero, zpow_sub₀ hz0, zpow_natCast, ← Nat.cast_add_one, zpow_natCast]
    rw [hcongr, circleIntegral.integral_sub_zpow_of_ne (by omega)]

private lemma cauchyCoeff2D_monomial (a b p q : ℕ) :
    cauchyCoeff2D (fun zw ↦ zw.1 ^ a * zw.2 ^ b) 1 1 p q =
      if a = p ∧ b = q then 1 else 0 := by
  rw [cauchyCoeff2D]
  have hinner : ∀ z : ℂ, (∮ w in C(0, 1), (z ^ a * w ^ b) / w ^ (q + 1)) =
      z ^ a * if b = q then 2 * (Real.pi : ℂ) * Complex.I else 0 := fun z ↦ by
    simp_rw [mul_div_assoc]
    rw [circleIntegral.integral_const_mul, circleIntegral_pow_div_pow one_pos b q]
  simp_rw [hinner]
  by_cases hbq : b = q
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hbq h]
    have hcomm : ∀ z : ℂ, z ^ a * (2 * (Real.pi : ℂ) * Complex.I) / z ^ (p + 1) =
        (2 * (Real.pi : ℂ) * Complex.I) * (z ^ a / z ^ (p + 1)) := fun _ ↦ by ring
    simp_rw [hcomm]
    rw [circleIntegral.integral_const_mul, circleIntegral_pow_div_pow one_pos a p]
    by_cases hap : a = p
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hap h,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hap, hbq⟩ h, two_pi_I_mul_self]
      have h4pi : 4 * (Real.pi : ℂ) ^ 2 ≠ 0 :=
        mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      field_simp [h4pi]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hap,
        ite_eq_right_iff.mpr fun h ↦ absurd h (fun hh ↦ hap hh.1), mul_zero, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbq,
      ite_eq_right_iff.mpr fun h ↦ absurd h (fun hh ↦ hbq hh.2)]; simp [circleIntegral]

private lemma cauchyCoeff2D_monomial_pair (p q p' q' : ℕ) :
    cauchyCoeff2D (fun zw ↦ zw.1 ^ p' * zw.2 ^ q') 1 1 p q =
      if (p, q) = (p', q') then 1 else 0 := by
  rw [cauchyCoeff2D_monomial]
  by_cases heq : (p, q) = (p', q')
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp
  · have hne : ¬ (p' = p ∧ q' = q) := fun ⟨h1, h2⟩ ↦ heq (Prod.ext h1.symm h2.symm)
    simp [heq, hne]

private lemma cauchyCoeff2D_poly_zero {p q p' q' d : ℕ}
    (hmiss : ∀ k : ℕ, ¬ (p' + k = p ∧ q' + k = q)) :
    cauchyCoeff2D (fun zw ↦ zw.1 ^ p' * zw.2 ^ q' * (1 + zw.1 * zw.2) ^ d) 1 1 p q = 0 := by
  have hfun : (fun zw : ℂ × ℂ ↦ zw.1 ^ p' * zw.2 ^ q' * (1 + zw.1 * zw.2) ^ d) =
      fun zw ↦ ∑ k ∈ Finset.range (d + 1),
        ((d.choose k : ℂ) * (zw.1 ^ (p' + k) * zw.2 ^ (q' + k))) := by
    ext ⟨z, w⟩; rw [add_comm (1 : ℂ) (z * w), add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, mul_pow, pow_add, pow_add]; ring
  have hdiff : ∀ k ∈ Finset.range (d + 1), Differentiable ℂ
      (fun zw : ℂ × ℂ ↦ (d.choose k : ℂ) * (zw.1 ^ (p' + k) * zw.2 ^ (q' + k))) :=
    fun _ _ ↦ (differentiable_const _).mul
      (((differentiable_fst (𝕜 := ℂ)).pow _).mul ((differentiable_snd (𝕜 := ℂ)).pow _))
  rw [hfun, cauchyCoeff2D_finset_sum _ _ hdiff]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [cauchyCoeff2D_const_mul, cauchyCoeff2D_monomial,
    ite_eq_right_iff.mpr fun h ↦ absurd h (hmiss k), mul_zero]

/-- Biorthogonality $b_{p,q}(f_{p',q'}) = \delta_{(p,q),(p',q')}$. -/
@[simp] theorem oldBasisCoeff_oldBasisOmega (p q p' q' : ℕ) :
    oldBasisCoeff p q (oldBasisOmega p' q') = if (p, q) = (p', q') then 1 else 0 := by
  by_cases hpq : p < q
  · rw [oldBasisCoeff_of_lt hpq]; simp_rw [coe_oldBasisOmega_apply]
    change cauchyCoeff2D (fun zw ↦ oldBasisFun p' q' (Psi1 zw)) 1 1 p q = _
    by_cases hpq' : p' < q'
    · rw [show (fun zw : ℂ × ℂ ↦ oldBasisFun p' q' (Psi1 zw)) =
        fun zw ↦ zw.1 ^ p' * zw.2 ^ q' from funext fun ⟨z, w⟩ ↦ oldBasisFun_psi1_of_lt hpq' z w]
      exact cauchyCoeff2D_monomial_pair p q p' q'
    · have hqp' : q' ≤ p' := not_lt.mp hpq'
      have hne : (p, q) ≠ (p', q') := fun h ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        show (fun zw : ℂ × ℂ ↦ oldBasisFun p' q' (Psi1 zw)) =
          fun zw ↦ zw.1 ^ p' * zw.2 ^ q' * (1 + zw.1 * zw.2) ^ (p' - q') from
            funext fun ⟨z, w⟩ ↦ oldBasisFun_psi1_of_le hqp' z w]
      exact cauchyCoeff2D_poly_zero fun _ ↦ by omega
  · have hqp : q ≤ p := not_lt.mp hpq
    rw [oldBasisCoeff_of_ge hqp]; simp_rw [coe_oldBasisOmega_apply]
    change cauchyCoeff2D (fun zw ↦ oldBasisFun p' q' (Psi2 zw)) 1 1 p q = _
    by_cases hqp' : q' ≤ p'
    · rw [show (fun zw : ℂ × ℂ ↦ oldBasisFun p' q' (Psi2 zw)) =
        fun zw ↦ zw.1 ^ p' * zw.2 ^ q' from funext fun ⟨z, w⟩ ↦ oldBasisFun_psi2_of_le hqp' z w]
      exact cauchyCoeff2D_monomial_pair p q p' q'
    · have hpq' : p' < q' := not_le.mp hqp'
      have hne : (p, q) ≠ (p', q') := fun h ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        show (fun zw : ℂ × ℂ ↦ oldBasisFun p' q' (Psi2 zw)) =
          fun zw ↦ zw.1 ^ p' * zw.2 ^ q' * (1 + zw.1 * zw.2) ^ (q' - p') from
            funext fun ⟨z, w⟩ ↦ oldBasisFun_psi2_of_lt hpq' z w]
      exact cauchyCoeff2D_poly_zero fun _ ↦ by omega

theorem oldBasisCoordCLM_oldBasisOmega (idx idx' : ℕ × ℕ) :
    oldBasisCoordCLM idx (oldBasisOmega idx'.1 idx'.2) = if idx = idx' then 1 else 0 := by
  rcases idx with ⟨p, q⟩; rcases idx' with ⟨p', q'⟩
  rw [oldBasisCoordCLM_apply, oldBasisCoeff_oldBasisOmega]

private lemma hasSum_cauchy_half {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (closedBall 0 (1 / 2)))
    {w : ℂ} (hw : ‖w‖ < 1 / 2) :
    HasSum (fun n : ℕ ↦
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ v in C(0, 1 / 2), f v / v ^ (n + 1)) * w ^ n)
      (f w) := by
  have hci : CircleIntegrable f 0 (1 / 2) :=
    (hf.continuousOn.mono sphere_subset_closedBall).circleIntegrable (by norm_num)
  have h1 := hf.circleIntegral_one_div_sub_pow_smul 0 (mem_ball_zero_iff.mpr hw)
  simp only [zero_add, pow_one, one_div, Nat.factorial_zero, Nat.cast_one, div_one,
    iteratedDeriv_zero] at h1
  have h2pi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hcauchy : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ v in C(0, 1 / 2), (v - w)⁻¹ • f v = f w := by
    simp only [one_div]; rw [h1, smul_smul, inv_mul_cancel₀ h2pi, one_smul]
  have hps := hasSum_cauchyPowerSeries_integral hci hw
  rw [zero_add, hcauchy] at hps
  refine hps.congr_fun fun n ↦ ?_
  rw [cauchyPowerSeries_apply]; simp only [sub_zero, smul_eq_mul]
  have hcongr : (∮ v in C(0, 1 / 2), (w / v) ^ n * (v⁻¹ * f v)) =
      w ^ n * ∮ v in C(0, 1 / 2), f v / v ^ (n + 1) := by
    rw [← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr (by norm_num) fun v _ ↦ ?_
    simp only [div_eq_mul_inv, mul_pow, pow_succ, mul_inv, inv_pow]; ring
  rw [hcongr]; ring

private def affineCoeff1 (F : holomorphicFunctionsOmega) (b : ℕ) (z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∮ v in C(0, 1 / 2), (F : C(OmegaDomain, ℂ)) (chart00Fun (z, v)) / v ^ (b + 1)

private def affineCoeff2 (F : holomorphicFunctionsOmega) (a b : ℕ) : ℂ :=
  cauchyCoeff2D (fun uv ↦ (F : C(OmegaDomain, ℂ)) (chart00Fun uv)) (1 / 2) (1 / 2) a b

private lemma differentiableOn_affineCoeff1 (F : holomorphicFunctionsOmega) (b : ℕ) :
    DifferentiableOn ℂ (affineCoeff1 F b) (ball 0 1) := fun z₀ hz₀ ↦ by
  have han : AnalyticAt ℂ (fun z ↦ ∮ v in C(0, 1 / 2),
      (F : C(OmegaDomain, ℂ)) (chart00Fun (z, v)) / v ^ (b + 1)) z₀ := by
    refine TauCeti.analyticAt_circleIntegral (c := 0) (R := 1 / 2)
      (f := fun zv : ℂ × ℂ ↦ (F : C(OmegaDomain, ℂ)) (chart00Fun zv) / zv.2 ^ (b + 1))
      (p₀ := z₀) fun v hv ↦ ?_
    have hv_norm : ‖v‖ = 1 / 2 := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mem_sphere_zero_iff_norm] at hv; exact hv
    have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_norm
    have hmem : (z₀, v) ∈ affineOmegaSet := by
      rw [mem_affineOmegaSet_iff]; intro hmul
      have hz_norm : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
      have hlt : ‖z₀ * v‖ < 1 := by rw [norm_mul, hv_norm]; linarith
      rw [hmul, norm_one] at hlt; exact lt_irrefl 1 hlt
    exact ((hol_of_mem F).differentiableOn_chart00.analyticAt_of_finiteDimensional
      (isOpen_affineOmegaSet.mem_nhds hmem)).div (analyticAt_snd.pow (b + 1))
      (pow_ne_zero (b + 1) hv0)
  exact ((analyticAt_const.mul han).differentiableAt).differentiableWithinAt

private lemma affineCoeff2_eq_quarter_integral (F : holomorphicFunctionsOmega) (a b : ℕ) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ u in C(0, 1 / 4), affineCoeff1 F b u / u ^ (a + 1)) = affineCoeff2 F a b := by
  have hd_half := (differentiableOn_affineCoeff1 F b).mono
    (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))
  have hd_quar := (differentiableOn_affineCoeff1 F b).mono
    (closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1))
  have heq : (∮ u in C(0, 1 / 4), affineCoeff1 F b u / u ^ (a + 1)) =
      ∮ u in C(0, 1 / 2), affineCoeff1 F b u / u ^ (a + 1) := by
    rw [circleIntegral_div_pow_eq_iteratedDeriv (by norm_num) hd_quar a,
      circleIntegral_div_pow_eq_iteratedDeriv (by norm_num) hd_half a]
  rw [heq]; simp only [affineCoeff1, affineCoeff2, cauchyCoeff2D, mul_div_assoc]
  rw [circleIntegral.integral_const_mul, ← mul_assoc, two_pi_I_inv_mul_two_pi_I_inv]

private lemma hasSum_affineCoeff1 (F : holomorphicFunctionsOmega) {z w : ℂ}
    (hz : ‖z‖ ≤ 1 / 2) (hw : ‖w‖ < 1 / 2) :
    HasSum (fun b : ℕ ↦ affineCoeff1 F b z * w ^ b)
      ((F : C(OmegaDomain, ℂ)) (chart00Fun (z, w))) := by
  refine hasSum_cauchy_half ((hol_of_mem F).differentiableOn_chart00.comp
    ((differentiable_const z).prodMk differentiable_id).differentiableOn fun v hv ↦ ?_) hw
  rw [mem_closedBall_zero_iff] at hv; rw [mem_affineOmegaSet_iff]; intro hmul
  dsimp only [id] at hmul
  have hlt : ‖z * v‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg z, norm_nonneg v]
  rw [hmul, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma exists_norm_affineCoeff1_le (F : holomorphicFunctionsOmega) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ (b : ℕ) {z : ℂ}, ‖z‖ ≤ 1 / 2 → ‖affineCoeff1 F b z‖ ≤ M₀ * 2 ^ b := by
  let S : Set (ℂ × ℂ) := closedBall 0 (1 / 2) ×ˢ sphere 0 (1 / 2)
  have hSc : IsCompact S := (isCompact_closedBall 0 (1 / 2)).prod (isCompact_sphere 0 (1 / 2))
  have hSsub : S ⊆ affineOmegaSet := fun ⟨u, v⟩ ⟨hu, hv⟩ ↦ by
    rw [mem_closedBall_zero_iff] at hu; rw [mem_sphere_zero_iff_norm] at hv
    rw [mem_affineOmegaSet_iff]; intro hmul
    have hlt : ‖u * v‖ < 1 := by rw [norm_mul, hv]; linarith [norm_nonneg u]
    rw [hmul, norm_one] at hlt; exact lt_irrefl 1 hlt
  let K : Compacts OmegaDomain :=
    ⟨chart00Fun '' S, hSc.image_of_continuousOn (continuousOn_chart00Fun.mono hSsub)⟩
  let M₀ : ℝ := ‖(F : C(OmegaDomain, ℂ)).restrict (K : Set OmegaDomain)‖
  refine ⟨M₀, norm_nonneg _, fun b z hz ↦ ?_⟩
  have h1 : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      ∮ v in C(0, 1 / 2), (F : C(OmegaDomain, ℂ)) (chart00Fun (z, v)) / v ^ (b + 1)‖ ≤
      (1 / 2 : ℝ) * (M₀ / (1 / 2 : ℝ) ^ (b + 1)) :=
    circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (by norm_num) fun v hv ↦ by
      rw [norm_div, norm_pow, mem_sphere_zero_iff_norm.mp hv]
      exact div_le_div_of_nonneg_right (ContinuousMap.norm_coe_le_norm
        ((F : C(OmegaDomain, ℂ)).restrict (K : Set OmegaDomain))
        ⟨chart00Fun (z, v), ⟨(z, v), ⟨mem_closedBall_zero_iff.mpr hz, hv⟩, rfl⟩⟩) (by positivity)
  have heq : (1 / 2 : ℝ) * (M₀ / (1 / 2 : ℝ) ^ (b + 1)) = M₀ * 2 ^ b := by
    rw [pow_succ, one_div, inv_pow]; field_simp
  rw [affineCoeff1, ← smul_eq_mul]; exact h1.trans_eq heq

private def kappaCoeff (b q : ℕ) : ℂ :=
  ((q - b).factorial : ℂ)⁻¹ * iteratedDeriv (q - b) (fun u : ℂ ↦ ((1 + u) ^ b)⁻¹) 0

private lemma kappaCoeff_self (q : ℕ) : kappaCoeff q q = 1 := by simp [kappaCoeff]

private lemma circleIntegral_psi1_kernel {z : ℂ} (hz : z ∈ sphere (0 : ℂ) (1 / 4)) (b q : ℕ) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ η in C(0, 1 / 4), (η / (1 + z * η)) ^ b / η ^ (q + 1)) =
      if b ≤ q then kappaCoeff b q * z ^ (q - b) else 0 := by
  have hz_norm : ‖z‖ = 1 / 4 := mem_sphere_zero_iff_norm.mp hz
  let φ : ℂ → ℂ := fun u ↦ ((1 + u) ^ b)⁻¹
  have hφ_diff : DifferentiableOn ℂ φ (ball 0 (1 / 2)) := fun u hu ↦ by
    have hu_ne : (1 + u) ^ b ≠ 0 := pow_ne_zero b fun h0 ↦ by
      have h1 : (1 : ℝ) = ‖u‖ := by
        rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
      linarith [mem_ball_zero_iff.mp hu]
    exact ((((differentiableAt_const (1 : ℂ)).add differentiableAt_id).pow b).inv
      hu_ne).differentiableWithinAt
  have hmaps_cl : Set.MapsTo (z * ·) (closedBall 0 (1 / 4)) (ball 0 (1 / 2)) := fun η hη ↦ by
    rw [mem_closedBall_zero_iff] at hη; rw [mem_ball_zero_iff, norm_mul, hz_norm]
    linarith [norm_nonneg η]
  have hcomp_cl : DifferentiableOn ℂ (fun η ↦ φ (z * η)) (closedBall 0 (1 / 4)) :=
    hφ_diff.comp (differentiable_id.const_mul z).differentiableOn hmaps_cl
  by_cases hbq : b ≤ q
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hbq h]
    have hcongr : (∮ η in C(0, 1 / 4), (η / (1 + z * η)) ^ b / η ^ (q + 1)) =
        ∮ η in C(0, 1 / 4), φ (z * η) / η ^ (q - b + 1) :=
      circleIntegral.integral_congr (by norm_num) fun η hη ↦ by
        have hη0 : η ≠ 0 := fun h0 ↦ by
          rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hη; linarith
        have hpow : η ^ (q + 1) = η ^ b * η ^ (q - b + 1) := by
          rw [← pow_add, show b + (q - b + 1) = q + 1 by omega]
        have hbnz : η ^ b ≠ 0 := pow_ne_zero b hη0
        dsimp only [φ]; rw [div_pow, hpow]; field_simp [hbnz]
    rw [hcongr, circleIntegral_div_pow_eq_iteratedDeriv (by norm_num) hcomp_cl (q - b)]
    have hmaps_ball : Set.MapsTo (z * ·) (ball 0 (1 / 2)) (ball 0 (1 / 2)) := fun η hη ↦ by
      rw [mem_ball_zero_iff] at hη ⊢; rw [norm_mul, hz_norm]; linarith [norm_nonneg η]
    have hcd : ContDiffOn ℂ (↑(q - b)) φ (ball 0 (1 / 2)) :=
      hφ_diff.contDiffOn_of_finiteDimensional isOpen_ball
    have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 2) := mem_ball_self (by norm_num)
    have hiter : iteratedDeriv (q - b) (fun η ↦ φ (z * η)) 0 =
        z ^ (q - b) * iteratedDeriv (q - b) φ 0 := by
      rw [← iteratedDerivWithin_of_isOpen isOpen_ball h0mem,
        iteratedDerivWithin_comp_const_smul h0mem isOpen_ball.uniqueDiffOn hcd z hmaps_ball,
        mul_zero, smul_eq_mul, iteratedDerivWithin_of_isOpen isOpen_ball h0mem]
    have h2pi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    dsimp only [φ] at hiter
    rw [hiter, kappaCoeff, div_eq_mul_inv,
      ← mul_assoc (2 * (Real.pi : ℂ) * Complex.I)⁻¹,
      ← mul_assoc (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (2 * (Real.pi : ℂ) * Complex.I),
      inv_mul_cancel₀ h2pi]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbq]
    have hqb : q + 1 ≤ b := by omega
    have hcongr : (∮ η in C(0, 1 / 4), (η / (1 + z * η)) ^ b / η ^ (q + 1)) =
        ∮ η in C(0, 1 / 4), η ^ (b - (q + 1)) * φ (z * η) :=
      circleIntegral.integral_congr (by norm_num) fun η hη ↦ by
        have hη0 : η ≠ 0 := fun h0 ↦ by
          rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hη; linarith
        have hpow : η ^ b = η ^ (q + 1) * η ^ (b - (q + 1)) := by
          rw [← pow_add, Nat.add_sub_of_le hqb]
        have hqnz : η ^ (q + 1) ≠ 0 := pow_ne_zero (q + 1) hη0
        dsimp only [φ]; rw [div_pow, hpow]; field_simp [hqnz]
    rw [hcongr, circleIntegral_eq_zero_of_differentiableOn_closedBall
      (h := fun η ↦ η ^ (b - (q + 1)) * φ (z * η)) (by norm_num)
      ((differentiableOn_id.pow _).mul hcomp_cl), mul_zero]

private lemma psi1_cauchy_triangular (F : holomorphicFunctionsOmega) (p d : ℕ) :
    cauchyCoeff2D (fun zw ↦ (F : C(OmegaDomain, ℂ)) (Psi1 zw)) (1 / 4) (1 / 4) p (p + d) =
      ∑ a ∈ Finset.range (p + 1), kappaCoeff (a + d) (p + d) * affineCoeff2 F a (a + d) := by
  set q := p + d
  obtain ⟨M₀, hM₀, hA_bound⟩ := exists_norm_affineCoeff1_le F
  have hinner_eq : ∀ z ∈ sphere (0 : ℂ) (1 / 4),
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (∮ η in C(0, 1 / 4), (F : C(OmegaDomain, ℂ)) (Psi1 (z, η)) / η ^ (q + 1)) =
        ∑ b ∈ Finset.range (q + 1), kappaCoeff b q * (affineCoeff1 F b z * z ^ (q - b)) := by
    intro z hz
    have hz_norm : ‖z‖ = 1 / 4 := mem_sphere_zero_iff_norm.mp hz
    let term : ℕ → ℂ → ℂ := fun b η ↦ affineCoeff1 F b z * (η / (1 + z * η)) ^ b / η ^ (q + 1)
    have hη_est : ∀ η ∈ sphere (0 : ℂ) (1 / 4),
        1 + z * η ≠ 0 ∧ ‖η / (1 + z * η)‖ ≤ 4 / 15 := fun η hη ↦ by
      have hη_norm : ‖η‖ = 1 / 4 := mem_sphere_zero_iff_norm.mp hη
      have hzw_norm : ‖z * η‖ = 1 / 16 := by rw [norm_mul, hz_norm, hη_norm]; norm_num
      have hlow : (15 / 16 : ℝ) ≤ ‖1 + z * η‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (-(z * η))
        rw [sub_neg_eq_add, norm_one, norm_neg, hzw_norm] at htri; linarith
      refine ⟨fun h0 ↦ by rw [h0, norm_zero] at hlow; linarith, ?_⟩
      rw [norm_div, hη_norm]
      exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlow).trans_eq (by norm_num)
    have hsum_pt : ∀ η ∈ sphere (0 : ℂ) (1 / 4),
        ∑' b : ℕ, term b η = (F : C(OmegaDomain, ℂ)) (Psi1 (z, η)) / η ^ (q + 1) := fun η hη ↦ by
      obtain ⟨hne, hle⟩ := hη_est η hη
      have hm : (z, η / (1 + z * η)) ∈ affineOmegaSet := by
        rw [mem_affineOmegaSet_iff, ← mem_omegaSet_coe_coe_iff, ← psi1Snd_of_ne_zero hne]
        exact coe_psi1Snd_mem_omegaSet z η
      rw [Psi1_apply_of_ne hne, ← chart00Fun_apply hm]
      exact ((hasSum_affineCoeff1 F (by linarith : ‖z‖ ≤ 1 / 2)
        (by linarith : ‖η / (1 + z * η)‖ < 1 / 2)).div_const (η ^ (q + 1))).tsum_eq
    have hu_sum : Summable (fun b : ℕ ↦ M₀ * 4 ^ (q + 1) * (8 / 15 : ℝ) ^ b) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hterm_le : ∀ (b : ℕ) (η : ℂ), η ∈ sphere (0 : ℂ) (1 / 4) →
        ‖term b η‖ ≤ M₀ * 4 ^ (q + 1) * (8 / 15 : ℝ) ^ b := fun b η hη ↦ by
      have hAb : ‖affineCoeff1 F b z‖ ≤ M₀ * 2 ^ b := hA_bound b (by linarith : ‖z‖ ≤ 1 / 2)
      have hrat : ‖(η / (1 + z * η)) ^ b‖ ≤ (4 / 15 : ℝ) ^ b := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hη_est η hη).2 b
      rw [show ‖term b η‖ = ‖affineCoeff1 F b z‖ * ‖(η / (1 + z * η)) ^ b‖ / ‖η‖ ^ (q + 1) by
        simp only [term, norm_div, norm_mul, norm_pow], mem_sphere_zero_iff_norm.mp hη]
      calc ‖affineCoeff1 F b z‖ * ‖(η / (1 + z * η)) ^ b‖ / (1 / 4 : ℝ) ^ (q + 1)
          ≤ (M₀ * 2 ^ b) * (4 / 15 : ℝ) ^ b / (1 / 4 : ℝ) ^ (q + 1) := by gcongr
        _ = M₀ * 4 ^ (q + 1) * (8 / 15 : ℝ) ^ b := by
            rw [mul_assoc M₀, ← mul_pow (2 : ℝ) (4 / 15 : ℝ) b, one_div (4 : ℝ), inv_pow,
              div_inv_eq_mul]
            norm_num; ring
    have hterm_cont : ∀ b : ℕ, ContinuousOn (term b) (sphere (0 : ℂ) (1 / 4)) := fun b η hη ↦ by
      have hη0 : η ^ (q + 1) ≠ 0 := pow_ne_zero _ fun h0 ↦ by
        rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hη; linarith
      exact ((continuousAt_const.mul
        ((continuousAt_id.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
          (hη_est η hη).1).pow b)).div (continuousAt_id.pow (q + 1)) hη0).continuousWithinAt
    have hunif := tendstoUniformlyOn_tsum_nat hu_sum hterm_le
    have htend_int := hunif.tendsto_circleIntegral_of_continuousOn (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (Filter.Eventually.of_forall fun N ↦ continuousOn_sum_range N hterm_cont)
    rw [circleIntegral.integral_congr (by norm_num) hsum_pt] at htend_int
    have hev_const : (fun _ : ℕ ↦
        ∑ b ∈ Finset.range (q + 1), kappaCoeff b q * (affineCoeff1 F b z * z ^ (q - b))) =ᶠ[atTop]
        fun N ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∮ η in C(0, 1 / 4), ∑ b ∈ Finset.range N, term b η := by
      filter_upwards [eventually_ge_atTop (q + 1)] with N hN; symm
      rw [circleIntegral.integral_fun_sum fun b _ ↦ (hterm_cont b).circleIntegrable (by norm_num),
        Finset.mul_sum]
      have hterm_eval : ∀ b : ℕ,
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ η in C(0, 1 / 4), term b η) =
            if b ≤ q then kappaCoeff b q * (affineCoeff1 F b z * z ^ (q - b)) else 0 := fun b ↦ by
        simp only [term, mul_div_assoc (affineCoeff1 F b z)]
        rw [circleIntegral.integral_const_mul, ← mul_assoc, mul_comm _ (affineCoeff1 F b z),
          mul_assoc, circleIntegral_psi1_kernel hz b q]; split_ifs <;> ring
      simp_rw [hterm_eval]
      rw [← Finset.sum_subset (Finset.range_mono hN) fun b _ hb ↦ by
        have hnot : ¬ b ≤ q := by simp only [Finset.mem_range, not_lt] at hb; omega
        simp [hnot]]
      exact Finset.sum_congr rfl fun b hb ↦ by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)]
    exact tendsto_nhds_unique (tendsto_const_nhds.mul htend_int)
      (tendsto_const_nhds.congr' hev_const)
  have houter : cauchyCoeff2D (fun zw ↦ (F : C(OmegaDomain, ℂ)) (Psi1 zw)) (1 / 4) (1 / 4) p q =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ z in C(0, 1 / 4), (∑ b ∈ Finset.range (q + 1),
          kappaCoeff b q * (affineCoeff1 F b z * z ^ (q - b))) / z ^ (p + 1) := by
    rw [cauchyCoeff2D, ← two_pi_I_inv_mul_two_pi_I_inv, mul_assoc]; congr 1
    rw [← circleIntegral.integral_const_mul]
    exact circleIntegral.integral_congr (by norm_num) fun z hz ↦ by
      rw [← mul_div_assoc, hinner_eq z hz]
  rw [houter]
  have hsum_div : (∮ z in C(0, 1 / 4), (∑ b ∈ Finset.range (q + 1),
        kappaCoeff b q * (affineCoeff1 F b z * z ^ (q - b))) / z ^ (p + 1)) =
      ∑ b ∈ Finset.range (q + 1), kappaCoeff b q *
        (∮ z in C(0, 1 / 4), (affineCoeff1 F b z * z ^ (q - b)) / z ^ (p + 1)) := by
    simp_rw [Finset.sum_div, mul_div_assoc (kappaCoeff _ q)]
    rw [circleIntegral.integral_fun_sum]
    · exact Finset.sum_congr rfl fun b _ ↦ circleIntegral.integral_const_mul _ _ _ _
    · intro b _; refine ContinuousOn.circleIntegrable (by norm_num) fun z hz ↦ ?_
      have hz0 : z ^ (p + 1) ≠ 0 := pow_ne_zero _ fun h0 ↦ by
        rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith
      have hA_cont : ContinuousAt (affineCoeff1 F b) z :=
        (differentiableOn_affineCoeff1 F b).continuousOn.continuousAt (isOpen_ball.mem_nhds
          (by rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; norm_num))
      exact (ContinuousAt.mul continuousAt_const
        ((hA_cont.mul (continuousAt_id.pow (q - b))).div
          (continuousAt_id.pow (p + 1)) hz0)).continuousWithinAt
  rw [hsum_div, Finset.mul_sum, show q + 1 = d + (p + 1) by omega, Finset.sum_range_add]
  have hzero_low : ∑ b ∈ Finset.range d, (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (kappaCoeff b q * ∮ z in C(0, 1 / 4), (affineCoeff1 F b z * z ^ (q - b)) / z ^ (p + 1)) =
      0 := Finset.sum_eq_zero fun b hb ↦ by
    have hpqb : p + 1 ≤ q - b := by have := Finset.mem_range.mp hb; omega
    have hcongr : (∮ z in C(0, 1 / 4), (affineCoeff1 F b z * z ^ (q - b)) / z ^ (p + 1)) =
        ∮ z in C(0, 1 / 4), affineCoeff1 F b z * z ^ (q - b - (p + 1)) :=
      circleIntegral.integral_congr (by norm_num) fun z hz ↦ by
        have hz0 : z ≠ 0 := fun h0 ↦ by
          rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith
        have hpow : z ^ (q - b) = z ^ (p + 1) * z ^ (q - b - (p + 1)) := by
          rw [← pow_add, Nat.add_sub_of_le hpqb]
        have hpnz : z ^ (p + 1) ≠ 0 := pow_ne_zero (p + 1) hz0
        rw [hpow]; field_simp [hpnz]
    have hd_cl := (differentiableOn_affineCoeff1 F b).mono
      (closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1))
    rw [hcongr, circleIntegral_eq_zero_of_differentiableOn_closedBall
      (h := fun z ↦ affineCoeff1 F b z * z ^ (q - b - (p + 1))) (by norm_num)
      (hd_cl.mul (differentiableOn_id.pow _)), mul_zero, mul_zero]
  rw [hzero_low, zero_add]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hap : a ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [show q - (d + a) = p - a by omega, add_comm d a]
  have hcongr : (∮ z in C(0, 1 / 4), (affineCoeff1 F (a + d) z * z ^ (p - a)) / z ^ (p + 1)) =
      ∮ z in C(0, 1 / 4), affineCoeff1 F (a + d) z / z ^ (a + 1) :=
    circleIntegral.integral_congr (by norm_num) fun z hz ↦ by
      have hz0 : z ≠ 0 := fun h0 ↦ by
        rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith
      have hpow : z ^ (p + 1) = z ^ (p - a) * z ^ (a + 1) := by
        rw [← pow_add, show p - a + (a + 1) = p + 1 by omega]
      have hpanz : z ^ (p - a) ≠ 0 := pow_ne_zero (p - a) hz0
      rw [hpow]; field_simp [hpanz]
  rw [hcongr, ← mul_assoc, mul_comm (2 * (Real.pi : ℂ) * Complex.I)⁻¹, mul_assoc,
    affineCoeff2_eq_quarter_integral]

private lemma affineCoeff2_eq_zero_of_psi1_zero (F : holomorphicFunctionsOmega) (d : ℕ)
    (hzero : ∀ p : ℕ,
      cauchyCoeff2D (fun zw ↦ (F : C(OmegaDomain, ℂ)) (Psi1 zw)) 1 1 p (p + d) = 0) :
    ∀ p : ℕ, affineCoeff2 F p (p + d) = 0 := by
  intro p; induction p using Nat.strong_induction_on with
  | ind p ih =>
    have hrad := cauchyCoeff2D_radius_invariance
      (G := fun zw ↦ (F : C(OmegaDomain, ℂ)) (Psi1 zw)) (differentiable_comp_psi1 F)
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 / 4) p (p + d)
    have htri := psi1_cauchy_triangular F p d
    rw [hrad, hzero p, Finset.sum_range_succ,
      Finset.sum_eq_zero fun a ha ↦ by rw [ih a (Finset.mem_range.mp ha), mul_zero],
      zero_add, kappaCoeff_self, one_mul] at htri
    exact htri.symm

/-- If all Schauder coordinates $b_{p,q}(G)$ vanish, then $G = 0$ in `holomorphicFunctionsOmega`. -/
theorem eq_zero_of_forall_oldBasisCoeff_eq_zero {G : holomorphicFunctionsOmega}
    (hG : ∀ p q : ℕ, oldBasisCoeff p q G = 0) : G = 0 := by
  let GSwap : holomorphicFunctionsOmega := mkHolomorphicOmega (hol_of_mem G).comp_omegaSwap
  have hupper : ∀ a b : ℕ, a < b → affineCoeff2 G a b = 0 := fun a b hab ↦ by
    rw [(Nat.add_sub_of_le hab.le).symm]
    refine affineCoeff2_eq_zero_of_psi1_zero G (b - a) (fun p ↦ ?_) a
    rw [cauchyCoeff2D, ← oldBasisCoeff_of_lt (by omega : p < p + (b - a)) G]
    exact hG p (p + (b - a))
  have hswap_coeff : ∀ a b : ℕ, affineCoeff2 GSwap a b = affineCoeff2 G b a := fun a b ↦ by
    have hmem_half : ∀ {u v : ℂ}, u ∈ sphere (0 : ℂ) (1 / 2) → v ∈ sphere (0 : ℂ) (1 / 2) →
        (u, v) ∈ affineOmegaSet := fun {u v} hu hv ↦ by
      rw [mem_sphere_zero_iff_norm] at hu hv; rw [mem_affineOmegaSet_iff]; intro hmul
      have hlt : ‖u * v‖ < 1 := by rw [norm_mul, hu, hv]; norm_num
      rw [hmul, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hcongr : affineCoeff2 GSwap a b =
        cauchyCoeff2D (fun uv ↦ (G : C(OmegaDomain, ℂ)) (chart00Fun (uv.2, uv.1)))
          (1 / 2) (1 / 2) a b := by
      simp only [affineCoeff2, cauchyCoeff2D]; congr 1
      refine circleIntegral.integral_congr (by norm_num) fun u hu ↦ ?_; congr 1
      refine circleIntegral.integral_congr (by norm_num) fun v hv ↦ ?_
      simp only [GSwap, coe_mkHolomorphicOmega, Function.comp_apply,
        chart00Fun_apply (hmem_half hu hv), chart00Fun_apply (hmem_half hv hu)]
      congr 1
    rw [hcongr, cauchyCoeff2D_swap (H := fun uv ↦ (G : C(OmegaDomain, ℂ)) (chart00Fun uv))
      (by norm_num) (by norm_num)
      ((hol_of_mem G).differentiableOn_chart00.continuousOn.mono
        fun ⟨_, _⟩ ⟨hu, hv⟩ ↦ hmem_half hu hv), affineCoeff2]
  have hlower : ∀ a b : ℕ, b ≤ a → affineCoeff2 G a b = 0 := fun a b hba ↦ by
    rw [← hswap_coeff b a, (Nat.add_sub_of_le hba).symm]
    refine affineCoeff2_eq_zero_of_psi1_zero GSwap (a - b) (fun p ↦ ?_) b
    have hfun : (fun zw : ℂ × ℂ ↦ (GSwap : C(OmegaDomain, ℂ)) (Psi1 zw)) =
        fun zw ↦ (G : C(OmegaDomain, ℂ)) (Psi2 (zw.2, zw.1)) := funext fun ⟨z, w⟩ ↦ by
      simp only [GSwap, coe_mkHolomorphicOmega, Function.comp_apply, psi2_eq_omegaSwap_psi1 w z]
    rw [hfun, cauchyCoeff2D_swap (H := fun zw ↦ (G : C(OmegaDomain, ℂ)) (Psi2 zw))
      one_pos one_pos (differentiable_comp_psi2 G).continuous.continuousOn, cauchyCoeff2D,
      ← oldBasisCoeff_of_ge (Nat.le_add_right p (a - b)) G]
    exact hG (p + (a - b)) p
  have hall_coeff2 : ∀ a b : ℕ, affineCoeff2 G a b = 0 := fun a b ↦
    if hab : a < b then hupper a b hab else hlower a b (not_lt.mp hab)
  have hall_coeff1 : ∀ (b : ℕ) {z : ℂ}, ‖z‖ < 1 / 2 → affineCoeff1 G b z = 0 := fun b z hz ↦ by
    have hps := hasSum_cauchy_half ((differentiableOn_affineCoeff1 G b).mono
      (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))) hz
    have hzero_term : ∀ a : ℕ,
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∮ u in C(0, 1 / 2), affineCoeff1 G b u / u ^ (a + 1)) * z ^ a = 0 := fun a ↦ by
      have ha2 : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (∮ u in C(0, 1 / 2), affineCoeff1 G b u / u ^ (a + 1)) = affineCoeff2 G a b := by
        simp only [affineCoeff1, affineCoeff2, cauchyCoeff2D, mul_div_assoc]
        rw [circleIntegral.integral_const_mul, ← mul_assoc, two_pi_I_inv_mul_two_pi_I_inv]
      rw [ha2, hall_coeff2 a b, zero_mul]
    exact tendsto_nhds_unique (hps.congr_fun fun a ↦ (hzero_term a).symm) hasSum_zero
  refine eq_zero_of_eventuallyEq_zero_chart00 G (z₀ := 0) (w₀ := 0) (by simp) ?_
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds
    ⟨mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2), mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩]
    with ⟨z, w⟩ ⟨hz, hw⟩
  rw [mem_ball_zero_iff] at hz hw
  simp only [Function.comp_apply, Pi.zero_apply]
  exact tendsto_nhds_unique
    ((hasSum_affineCoeff1 G hz.le hw).congr_fun fun b ↦ by rw [hall_coeff1 b hz, zero_mul])
    hasSum_zero

/-! ### 5. Compact box bounds, absolute convergence, and `oldSchauderBasis` -/

private lemma pow_div_pow_le_mul_pow {a b d A B : ℝ} {p q m : ℕ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hd0 : 0 < d) (hA1 : 1 ≤ A) (hB1 : 1 ≤ B)
    (ha : a ≤ A) (hb : b ≤ A) (hd : d⁻¹ ≤ B) (hm : m ≤ p + q + 1) :
    a ^ p * b ^ q / d ^ m ≤ (A * B) ^ (p + q + 1) := by
  have h1 : a ^ p * b ^ q ≤ A ^ (p + q + 1) :=
    (mul_le_mul (pow_le_pow_left₀ ha0 ha p) (pow_le_pow_left₀ hb0 hb q)
      (by positivity) (by positivity)).trans
      ((pow_add A p q).symm.trans_le (pow_le_pow_right₀ hA1 (Nat.le_succ _)))
  have h2 : (d ^ m)⁻¹ ≤ B ^ (p + q + 1) := by
    rw [← inv_pow]; exact (pow_le_pow_left₀ (by positivity) hd m).trans (pow_le_pow_right₀ hB1 hm)
  rw [div_eq_mul_inv, mul_pow]; exact mul_le_mul h1 h2 (by positivity) (by positivity)

private lemma max_le_add_succ (p q : ℕ) : max p q ≤ p + q + 1 := by omega

private lemma norm_invChart_le_inv_of_outerDisk {R : ℝ} (hR : 0 < R) {x : OnePoint ℂ}
    (hx : x ∈ outerDiskOnePoint R) :
    x ≠ ((0 : ℂ) : OnePoint ℂ) ∧ ‖OnePoint.invChart x‖ ≤ R⁻¹ := by
  refine ⟨fun h ↦ by
    have hle := mem_outerDiskOnePoint_iff.mp hx 0 h; simp only [norm_zero] at hle; linarith, ?_⟩
  induction x using OnePoint.rec with
  | infty => simp [inv_nonneg.mpr hR.le]
  | coe z => simpa only [OnePoint.invChart_coe, norm_inv] using
      inv_anti₀ hR (mem_outerDiskOnePoint_iff.mp hx z rfl)

private lemma exists_norm_oldBasisFun_le_boxA {K : Set OmegaDomain} (hK : IsCompact K)
    {R : ℝ} (hKA : K ⊆ omegaBoxA R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p q : ℕ, ∀ x ∈ K, ‖oldBasisFun p q x‖ ≤ C ^ (p + q + 1) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, le_rfl, fun _ _ _ hx ↦ absurd hx (Set.notMem_empty _)⟩
  let d : OmegaDomain → ℝ := fun x ↦ ‖1 - OnePoint.affineChart x.fst * OnePoint.affineChart x.snd‖
  have hd_cont : ContinuousOn d K := fun x hx ↦ by
    obtain ⟨z, w, _, _, hval⟩ := mem_omegaBoxA_iff.mp (hKA hx)
    have hf : x.fst = (z : OnePoint ℂ) := congrArg Prod.fst hval
    have hs : x.snd = (w : OnePoint ℂ) := congrArg Prod.snd hval
    have hc1 := (contMDiffAt_affineChart_fst (p₀ := x)
      (by rw [hf]; exact OnePoint.coe_ne_infty z)).continuousAt
    have hc2 := (contMDiffAt_affineChart_snd (p₀ := x)
      (by rw [hs]; exact OnePoint.coe_ne_infty w)).continuousAt
    exact ((continuousAt_const.sub (hc1.mul hc2)).norm).continuousWithinAt
  obtain ⟨x₀, hx₀K, hmin⟩ := hK.exists_isMinOn hKne hd_cont
  obtain ⟨z₀, w₀, _, _, hval₀⟩ := mem_omegaBoxA_iff.mp (hKA hx₀K)
  have hzw₀ : z₀ * w₀ ≠ 1 := by rw [← mem_omegaSet_coe_coe_iff, ← hval₀]; exact x₀.mem_omegaSet
  have hf₀ : x₀.fst = (z₀ : OnePoint ℂ) := congrArg Prod.fst hval₀
  have hs₀ : x₀.snd = (w₀ : OnePoint ℂ) := congrArg Prod.snd hval₀
  have hd₀_pos : 0 < d x₀ := by
    rw [show d x₀ = ‖1 - z₀ * w₀‖ by simp [d, hf₀, hs₀], norm_pos_iff, sub_ne_zero]; exact hzw₀.symm
  refine ⟨max 1 R * max 1 (d x₀)⁻¹,
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _), fun p q x hx ↦ ?_⟩
  obtain ⟨z, w, hz, hw, hval⟩ := mem_omegaBoxA_iff.mp (hKA hx)
  have hzw : z * w ≠ 1 := by rw [← mem_omegaSet_coe_coe_iff, ← hval]; exact x.mem_omegaSet
  have hf : x.fst = (z : OnePoint ℂ) := congrArg Prod.fst hval
  have hs : x.snd = (w : OnePoint ℂ) := congrArg Prod.snd hval
  have hdle : d x₀ ≤ ‖1 - z * w‖ := (show d x = ‖1 - z * w‖ by simp [d, hf, hs]) ▸ hmin hx
  have hxeq : x = coeProdOmega z w hzw :=
    OmegaDomain.ext (hval.trans (val_coeProdOmega z w hzw).symm)
  rw [hxeq, oldBasisFun_coeProdOmega, norm_div, norm_mul, norm_pow, norm_pow, norm_pow]
  exact pow_div_pow_le_mul_pow (norm_nonneg _) (norm_nonneg _) (lt_of_lt_of_le hd₀_pos hdle)
    (le_max_left _ _) (le_max_left _ _) (hz.trans (le_max_right _ _))
    (hw.trans (le_max_right _ _)) ((inv_anti₀ hd₀_pos hdle).trans (le_max_right _ _))
    (max_le_add_succ p q)

private lemma exists_norm_oldBasisFun_le_boxB {K : Set OmegaDomain}
    {R : ℝ} (hR : 1 < R) (hKB : K ⊆ omegaBoxB R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p q : ℕ, ∀ x ∈ K, ‖oldBasisFun p q x‖ ≤ C ^ (p + q + 1) := by
  have hR0 : 0 < R := by linarith
  have hRinv_lt : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  let δ : ℝ := 1 - R⁻¹ * R⁻¹
  have hδ : 0 < δ := by nlinarith [inv_nonneg.mpr hR0.le]
  refine ⟨1 * max 1 δ⁻¹, by rw [one_mul]; exact le_max_left 1 δ⁻¹, fun p q x hx ↦ ?_⟩
  obtain ⟨hx1, hu⟩ := norm_invChart_le_inv_of_outerDisk hR0 (hKB hx).1
  obtain ⟨hx2, hv⟩ := norm_invChart_le_inv_of_outerDisk hR0 (hKB hx).2
  set u := OnePoint.invChart x.fst; set v := OnePoint.invChart x.snd
  have hm : (u, v) ∈ affineOmegaSet := invChart_fst_mul_snd_ne_one hx1 hx2
  have hxeq : x = chart11Fun (u, v) := by
    rw [chart11Fun_apply hm]; exact OmegaDomain.ext (invChart_symm_invChart_fst_snd hx1 hx2).symm
  have huv_low : δ ≤ ‖1 - u * v‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (u * v); rw [norm_one, norm_mul] at htri
    linarith [mul_le_mul hu hv (norm_nonneg _) (inv_nonneg.mpr hR0.le)]
  rw [hxeq, oldBasisFun_chart11Fun p q hm, norm_div, norm_mul, norm_mul,
    norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_pow, norm_pow]
  have hnum : ‖u‖ ^ (max p q - p) * ‖v‖ ^ (max p q - q) ≤ 1 ^ p * 1 ^ q := by
    simp only [one_pow]; exact mul_le_mul (pow_le_one₀ (norm_nonneg _) (hu.trans hRinv_lt.le))
      (pow_le_one₀ (norm_nonneg _) (hv.trans hRinv_lt.le)) (by positivity) zero_le_one
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
    (pow_div_pow_le_mul_pow zero_le_one zero_le_one (lt_of_lt_of_le hδ huv_low)
      le_rfl (le_max_left _ _) le_rfl le_rfl ((inv_anti₀ hδ huv_low).trans (le_max_right _ _))
      (max_le_add_succ p q))

private lemma exists_norm_oldBasisFun_le_boxC {K : Set OmegaDomain} (hK : IsCompact K)
    {R : ℝ} (hR : 1 < R) (hKC : K ⊆ omegaBoxC R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p q : ℕ, ∀ x ∈ K, ‖oldBasisFun p q x‖ ≤ C ^ (p + q + 1) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, le_rfl, fun _ _ _ hx ↦ absurd hx (Set.notMem_empty _)⟩
  have hR0 : 0 < R := by linarith
  let d : OmegaDomain → ℝ := fun x ↦ ‖OnePoint.invChart x.snd - OnePoint.affineChart x.fst‖
  have hd_cont : ContinuousOn d K := fun x hx ↦ by
    obtain ⟨⟨z, _, hzf⟩, _⟩ := mem_omegaBoxC_iff.mp ⟨(hKC hx).1, (hKC hx).2⟩
    have hc1 :=
      (contMDiffAt_affineChart_fst (by rw [hzf]; exact OnePoint.coe_ne_infty z)).continuousAt
    have hc2 := (contMDiffAt_invChart_snd
      (norm_invChart_le_inv_of_outerDisk hR0 (hKC hx).2).1).continuousAt
    exact ((hc2.sub hc1).norm).continuousWithinAt
  obtain ⟨x₀, hx₀K, hmin⟩ := hK.exists_isMinOn hKne hd_cont
  obtain ⟨z₀, _, hzf₀⟩ := mem_closedDiskOnePoint_iff.mp (hKC hx₀K).1
  obtain ⟨hs₀, _⟩ := norm_invChart_le_inv_of_outerDisk hR0 (hKC hx₀K).2
  have hzv₀ : z₀ ≠ OnePoint.invChart x₀.snd := fun heq ↦ x₀.snd_ne_invOnePoint_fst <| by
    have hb := OnePoint.invChart.left_inv (by rw [OnePoint.invChart_source (𝕜 := ℂ)]; exact hs₀)
    rw [← hb, ← invOnePoint_coe_eq_invChart_symm, hzf₀, heq]
  have hd₀_pos : 0 < d x₀ := by
    have hf₀ : OnePoint.affineChart x₀.fst = z₀ := by simp [hzf₀]
    rw [show d x₀ = ‖OnePoint.invChart x₀.snd - z₀‖ by simp [d, hf₀], norm_pos_iff, sub_ne_zero]
    exact hzv₀.symm
  refine ⟨max 1 R * max 1 (d x₀)⁻¹,
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _), fun p q x hx ↦ ?_⟩
  obtain ⟨z, hzR, hzf⟩ := mem_closedDiskOnePoint_iff.mp (hKC hx).1
  obtain ⟨hs, hvR⟩ := norm_invChart_le_inv_of_outerDisk hR0 (hKC hx).2
  set v := OnePoint.invChart x.snd
  have hb : OnePoint.invChart.symm v = x.snd :=
    OnePoint.invChart.left_inv (by rw [OnePoint.invChart_source (𝕜 := ℂ)]; exact hs)
  have hzv : (z, v) ∈ coeInvOmegaSet := by
    rw [mem_coeInvOmegaSet_iff]; intro heq; change z = v at heq; apply x.snd_ne_invOnePoint_fst
    rw [← hb, ← invOnePoint_coe_eq_invChart_symm, hzf, ← heq]
  have hxeq : x = chart01Fun (z, v) := by
    ext1; rw [chart01Fun_apply hzv, val_coeInvProdOmega]; exact Prod.ext hzf hb.symm
  have hdle : d x₀ ≤ ‖v - z‖ := (by simp [d, v, hzf] : d x = ‖v - z‖) ▸ hmin hx
  rw [hxeq, oldBasisFun_chart01Fun p q hzv, norm_div, norm_mul, norm_pow, norm_pow, norm_pow]
  have hnum : ‖z‖ ^ p * ‖v‖ ^ (max p q - q) ≤ ‖z‖ ^ p * (1 : ℝ) ^ q := by
    rw [one_pow]; exact mul_le_mul_of_nonneg_left
      (pow_le_one₀ (norm_nonneg _) (hvR.trans (inv_lt_one_of_one_lt₀ hR).le)) (by positivity)
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
    (pow_div_pow_le_mul_pow (norm_nonneg _) zero_le_one (lt_of_lt_of_le hd₀_pos hdle)
      (le_max_left _ _) (le_max_left _ _) (hzR.trans (le_max_right _ _)) (le_max_left _ _)
      ((inv_anti₀ hd₀_pos hdle).trans (le_max_right _ _)) (max_le_add_succ p q))

private lemma exists_norm_oldBasisFun_le_boxD {K : Set OmegaDomain} (hK : IsCompact K)
    {R : ℝ} (hR : 1 < R) (hKD : K ⊆ omegaBoxD R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p q : ℕ, ∀ x ∈ K, ‖oldBasisFun p q x‖ ≤ C ^ (p + q + 1) := by
  obtain ⟨C, hC1, hbound⟩ := exists_norm_oldBasisFun_le_boxC (hK.image omegaSwap.continuous) hR
    (Set.image_subset_iff.mpr (hKD.trans (mapsTo_omegaSwap_omegaBoxD_omegaBoxC R)))
  exact ⟨C, hC1, fun p q x hx ↦ by
    simpa only [oldBasisFun_omegaSwap, add_comm q p] using hbound q p (omegaSwap x) ⟨x, hx, rfl⟩⟩

/-- On every compact subset $K \subseteq \Omega$, the basis functions $f_{p,q}$ satisfy an
exponential sup-norm bound $\|f_{p,q}\|_K \le C^{p + q + 1}$ for some $C \ge 1$. -/
theorem exists_norm_oldBasisFun_le_of_isCompact {K : Set OmegaDomain} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p q : ℕ, ∀ x ∈ K, ‖oldBasisFun p q x‖ ≤ C ^ (p + q + 1) := by
  obtain ⟨Kₐ, K_b, K_c, K_d, hKa, _, hKc, hKd, _, _, _, _,
    hKaA, hKbB, hKcC, hKdD, hunion⟩ := exists_omegaBox_four_cover hK 2
  obtain ⟨Ca, hCa1, hCa⟩ := exists_norm_oldBasisFun_le_boxA hKa hKaA
  obtain ⟨Cb, _, hCb⟩ := exists_norm_oldBasisFun_le_boxB one_lt_two hKbB
  obtain ⟨Cc, _, hCc⟩ := exists_norm_oldBasisFun_le_boxC hKc one_lt_two hKcC
  obtain ⟨Cd, _, hCd⟩ := exists_norm_oldBasisFun_le_boxD hKd one_lt_two hKdD
  refine ⟨max (max Ca Cb) (max Cc Cd),
    hCa1.trans ((le_max_left _ _).trans (le_max_left _ _)), fun p q x hx ↦ ?_⟩
  rw [hunion] at hx; rcases hx with ((hx | hx) | hx) | hx
  · exact (hCa p q x hx).trans
      (pow_le_pow_left₀ (by linarith) ((le_max_left _ _).trans (le_max_left _ _)) _)
  · exact (hCb p q x hx).trans
      (pow_le_pow_left₀ (by linarith) ((le_max_right _ _).trans (le_max_left _ _)) _)
  · exact (hCc p q x hx).trans
      (pow_le_pow_left₀ (by linarith) ((le_max_left _ _).trans (le_max_right _ _)) _)
  · exact (hCd p q x hx).trans
      (pow_le_pow_left₀ (by linarith) ((le_max_right _ _).trans (le_max_right _ _)) _)

/-- Absolute summability of $|b_{p,q}(F)| \cdot \|f_{p,q}\|_K$ on every compact subset
$K \subseteq \Omega$. -/
theorem summable_norm_oldBasisCoeff_mul_restrict (F : holomorphicFunctionsOmega)
    (K : Compacts OmegaDomain) :
    Summable (fun idx : ℕ × ℕ ↦ ‖oldBasisCoeff idx.1 idx.2 F‖ *
      ‖((oldBasisOmega idx.1 idx.2 : holomorphicFunctionsOmega) :
        C(OmegaDomain, ℂ)).restrict (K : Set OmegaDomain)‖) := by
  obtain ⟨C, hC1, hCK⟩ := exists_norm_oldBasisFun_le_of_isCompact K.2
  obtain ⟨M, _, hMF⟩ := norm_oldBasisCoeff_le F (by linarith : 0 < 2 * C) (by linarith : 0 < 2 * C)
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun ⟨p, q⟩ ↦ ?_) ((summable_geometric_two.mul_of_nonneg summable_geometric_two
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left (M * C))
  have hres : ‖((oldBasisOmega p q : holomorphicFunctionsOmega) :
      C(OmegaDomain, ℂ)).restrict (K : Set OmegaDomain)‖ ≤ C ^ (p + q + 1) :=
    (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ by
      rw [ContinuousMap.restrict_apply, coe_oldBasisOmega_apply]; exact hCK p q x.1 x.2
  calc ‖oldBasisCoeff p q F‖ * ‖((oldBasisOmega p q : holomorphicFunctionsOmega) :
          C(OmegaDomain, ℂ)).restrict (K : Set OmegaDomain)‖
      ≤ (M / ((2 * C) ^ p * (2 * C) ^ q)) * C ^ (p + q + 1) :=
        mul_le_mul (hMF p q) hres (norm_nonneg _) (by positivity)
    _ = (M * C) * ((1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ q) := by
        have hCne : C ≠ 0 := by linarith
        rw [pow_add, pow_add, pow_one, mul_pow, mul_pow, one_div, inv_pow, inv_pow]
        field_simp [hCne]

private lemma summable_oldBasisOmega (F : holomorphicFunctionsOmega) :
    Summable (fun idx : ℕ × ℕ ↦ oldBasisCoeff idx.1 idx.2 F • oldBasisOmega idx.1 idx.2) :=
  summable_holomorphicFunctionsOmega_of_norm_le _ fun K ↦
    ⟨fun idx ↦ ‖oldBasisCoeff idx.1 idx.2 F‖ *
      ‖((oldBasisOmega idx.1 idx.2 : holomorphicFunctionsOmega) :
        C(OmegaDomain, ℂ)).restrict (K : Set OmegaDomain)‖,
      summable_norm_oldBasisCoeff_mul_restrict F K, fun idx x hx ↦ by
        simp only [Subalgebra.coe_smul, ContinuousMap.smul_apply, smul_eq_mul, norm_mul]
        rw [← ContinuousMap.restrict_apply
          ((oldBasisOmega idx.1 idx.2 : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ))
          (K : Set OmegaDomain) ⟨x, hx⟩]
        exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm
          (((oldBasisOmega idx.1 idx.2 : holomorphicFunctionsOmega) :
            C(OmegaDomain, ℂ)).restrict (K : Set OmegaDomain)) ⟨x, hx⟩) (norm_nonneg _)⟩

/-- Every $F \in \mathcal{H}(\Omega)$ expands unconditionally as
$\sum_{p,q} b_{p,q}(F) f_{p,q}$ in `holomorphicFunctionsOmega`. -/
theorem hasSum_oldBasisOmega (F : holomorphicFunctionsOmega) :
    HasSum (fun idx : ℕ × ℕ ↦ oldBasisCoeff idx.1 idx.2 F • oldBasisOmega idx.1 idx.2) F := by
  let H : holomorphicFunctionsOmega :=
    ∑' idx : ℕ × ℕ, oldBasisCoeff idx.1 idx.2 F • oldBasisOmega idx.1 idx.2
  have hH : HasSum (fun idx : ℕ × ℕ ↦ oldBasisCoeff idx.1 idx.2 F • oldBasisOmega idx.1 idx.2) H :=
    (summable_oldBasisOmega F).hasSum
  have hcoord : ∀ p q : ℕ, oldBasisCoeff p q (F - H) = 0 := fun p q ↦ by
    have hmap : Tendsto (fun s : Finset (ℕ × ℕ) ↦ ∑ idx ∈ s,
        oldBasisCoordCLM (p, q) (oldBasisCoeff idx.1 idx.2 F • oldBasisOmega idx.1 idx.2))
        atTop (𝓝 (oldBasisCoordCLM (p, q) H)) :=
      (((oldBasisCoordCLM (p, q)).continuous.tendsto H).comp hH).congr fun s ↦ by
        simp only [Function.comp_apply, map_sum]
    have hterm : (fun idx : ℕ × ℕ ↦ oldBasisCoordCLM (p, q)
        (oldBasisCoeff idx.1 idx.2 F • oldBasisOmega idx.1 idx.2)) =
        fun idx ↦ if idx = (p, q) then oldBasisCoeff p q F else 0 := funext fun ⟨p', q'⟩ ↦ by
      rw [_root_.map_smul, smul_eq_mul, oldBasisCoordCLM_oldBasisOmega]
      by_cases heq : (p', q') = (p, q)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp
      · simp [heq, Ne.symm heq]
    have hHF : oldBasisCoeff p q H = oldBasisCoeff p q F := by
      simpa [oldBasisCoordCLM_apply] using
        tendsto_nhds_unique hmap (hterm ▸ hasSum_ite_eq (p, q) (oldBasisCoeff p q F))
    simpa [oldBasisCoordCLM_apply] using
      (by rw [map_sub, oldBasisCoordCLM_apply, oldBasisCoordCLM_apply, hHF, sub_self] :
        oldBasisCoordCLM (p, q) (F - H) = 0)
  have hFH : F = H := sub_eq_zero.mp (eq_zero_of_forall_oldBasisCoeff_eq_zero hcoord)
  rwa [← hFH] at hH

/-- Locally uniform convergence on `OmegaDomain` of the rational Schauder expansion
$F(z, w) = \sum_{p,q} b_{p,q}(F) f_{p,q}(z, w)$. -/
theorem tendstoLocallyUniformly_oldBasisOmega (F : holomorphicFunctionsOmega) :
    TendstoLocallyUniformly (fun (s : Finset (ℕ × ℕ)) (x : OmegaDomain) ↦
        ∑ idx ∈ s, oldBasisCoeff idx.1 idx.2 F * oldBasisFun idx.1 idx.2 x)
      (F : C(OmegaDomain, ℂ)) atTop := by
  simpa only [Subalgebra.coe_smul, ContinuousMap.smul_apply, smul_eq_mul,
    coe_oldBasisOmega_apply] using
    (hasSum_holomorphicFunctionsOmega_iff_tendstoLocallyUniformly _ F).mp (hasSum_oldBasisOmega F)

/-- The unconditional Schauder basis $(f_{p,q})_{(p,q) \in \mathbb{N}^2}$ of
`holomorphicFunctionsOmega`. -/
def oldSchauderBasis :
    LocallyConvex.UnconditionalSchauderBasis (ℕ × ℕ) ℂ holomorphicFunctionsOmega where
  basis idx := oldBasisOmega idx.1 idx.2
  coord := oldBasisCoordCLM
  ortho idx idx' := by
    classical
    rw [oldBasisCoordCLM_oldBasisOmega]
    by_cases h : idx = idx'
    · subst h; rw [@Pi.single_eq_same (ℕ × ℕ) (fun _ ↦ ℂ) _ (Classical.decEq _) idx 1]; simp
    · rw [@Pi.single_eq_of_ne (ℕ × ℕ) (fun _ ↦ ℂ) _ (Classical.decEq _) idx' idx h 1]; simp [h]
  expansion F := by simpa only [oldBasisCoordCLM_apply] using hasSum_oldBasisOmega F

@[simp] theorem oldSchauderBasis_apply (idx : ℕ × ℕ) :
    oldSchauderBasis idx = oldBasisOmega idx.1 idx.2 := by rw [oldSchauderBasis]

@[simp] theorem oldSchauderBasis_coord_apply (idx : ℕ × ℕ) (F : holomorphicFunctionsOmega) :
    oldSchauderBasis.coord idx F = oldBasisCoeff idx.1 idx.2 F := by
  rw [oldSchauderBasis, oldBasisCoordCLM_apply]

/-- `oldSchauderBasis` is an absolute Schauder basis of `holomorphicFunctionsOmega`. -/
theorem isAbsolute_oldSchauderBasis : oldSchauderBasis.IsAbsolute := by
  rw [oldSchauderBasis.isAbsolute_iff_withSeminorms withSeminorms_compactSeminormHol]
  intro K F
  simpa only [oldSchauderBasis_coord_apply, oldSchauderBasis_apply, compactSeminormHol_apply] using
    summable_norm_oldBasisCoeff_mul_restrict F K

/-- Uniqueness of coefficients in any unconditionally convergent expansion
$F = \sum_{p,q} c_{p,q} f_{p,q}$ in `holomorphicFunctionsOmega`. -/
theorem eq_oldBasisCoeff_of_hasSum {c : ℕ × ℕ → ℂ} {F : holomorphicFunctionsOmega}
    (h : HasSum (fun idx : ℕ × ℕ ↦ c idx • oldBasisOmega idx.1 idx.2) F) (p q : ℕ) :
    c (p, q) = oldBasisCoeff p q F := by
  have h' : HasSum (fun idx : ℕ × ℕ ↦ c idx • oldSchauderBasis idx) F := by
    simpa only [oldSchauderBasis_apply] using h
  simpa only [oldSchauderBasis_coord_apply] using
    (oldSchauderBasis.coord_eq_of_hasSum h' (p, q)).symm

end

end Papers.arxiv_2312_12931

end
