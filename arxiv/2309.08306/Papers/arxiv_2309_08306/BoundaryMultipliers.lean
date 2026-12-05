/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxia Liang, Jonathan R. Partington,
   "Cyclic nearly invariant subspaces for semigroups of isometries", arXiv:2309.08306v1,
   https://arxiv.org/abs/2309.08306v1, DOI: https://doi.org/10.1007/s00209-024-03534-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.ToeplitzKernel.Multiplier
public import Papers.arxiv_2309_08306.Defs

import PaperLib.Analysis.Complex.HardySpace.Beurling
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Antilipschitz
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Multipliers Between Toeplitz Kernels, Half-Plane Crofoot Theory, and Boundary Zero Factors

Disc and half-plane Toeplitz-kernel multiplier characterizations, Crofoot's theorem, the atomic
singular inner counterexample to unqualified analytic sufficiency, model-space structural lemmas,
and lower-boundedness / closed-range theory of boundary-zero multipliers on
$K_{\theta_{r,\delta}}$ and $K_{z^r \phi^\delta}$ from Sections 3 and 4 of Y. Liang and
J. R. Partington, *Cyclic nearly invariant subspaces for semigroups of isometries*
(`main.tex`, lines 377–390 and 424–430, arXiv:2309.08306v1), under
standard Lean axioms.

## Main declarations
- `Papers.arxiv_2309_08306.camara_partington_ker_toeplitz_iff`,
  `Papers.arxiv_2309_08306.camara_partington_ker_toeplitz_iff_of_isOuterSmirnovRatio`,
  `Papers.arxiv_2309_08306.atomicSingularInner_counterexample_lem_ker`,
  `Papers.arxiv_2309_08306.crofoot_modelSpace_eq_ker_and_modelSpace`:
  Lemma 3.9 (`\label{lem ker}`), formalized counterexample, and Remark 3.10
  (`\label{rem model}`).
- `Papers.arxiv_2309_08306.IsOuterHalfPlane`,
  `Papers.arxiv_2309_08306.IsHalfPlaneCarlesonMultiplierFor`,
  `Papers.arxiv_2309_08306.isHalfPlaneCarlesonMultiplierFor_iff_isCarlesonMultiplierFor`,
  `Papers.arxiv_2309_08306.mul_ker_halfPlaneToeplitz_eq_iff_of_isUnit_multiplier`,
  `Papers.arxiv_2309_08306.crofoot_halfPlaneModelSpace`:
  half-plane outer/Carleson transfer, Câmara–Partington, and Crofoot (`\label{prop G}`).
- `Papers.arxiv_2309_08306.toeplitz_star_mapsTo_modelSpace`,
  `Papers.arxiv_2309_08306.modelSpace_mul_orth_decomp`,
  `Papers.arxiv_2309_08306.halfPlaneModelSpace_mul`,
  `Papers.arxiv_2309_08306.mem_modelSpace_iff_exists_ae_eq_conj_mul_inner`,
  `Papers.arxiv_2309_08306.ae_eq_conj_mul_inner_symm_and_mem_modelSpace`,
  `Papers.arxiv_2309_08306.exists_ae_norm_le_of_mem_halfPlaneModelSpace_cayley_pow_mul_exp`,
  `Papers.arxiv_2309_08306.halfPlaneImagZeroFactor`,
  `Papers.arxiv_2309_08306.exists_norm_le_halfPlaneToeplitz_prod_halfPlaneImagZeroFactor`,
  `Papers.arxiv_2309_08306.isClosed_map_halfPlaneToeplitz_prod_halfPlaneImagZeroFactor`,
  `Papers.arxiv_2309_08306.exists_norm_le_toeplitz_prod_circle_zero_modelSpace`,
  `Papers.arxiv_2309_08306.isClosed_map_toeplitz_prod_circle_zero_modelSpace`:
  Section 4 model-space lemmas (`\label{lem Hinfinity}`, `\label{u12}`, `\label{lem fgu}`,
  `\label{rem fg}`) and boundary-zero lower bounds.

## Source correspondence
`main.tex` (arXiv:2309.08306v1): Lemma 3.9 (`\label{lem ker}`,
lines 378–379), Remark 3.10 (`\label{rem model}`, lines 382–383), Proposition 3.11 transfer
(`\label{prop G}`, lines 386–390), and Lemmas 4.2–4.4 / Remark 4.5 (lines 426–429).

## Formalization notes
Lemma 3.9 (`\label{lem ker}`, `main.tex:378–379`, citing `[CaP3, Theorem 3.3]`): the
$(\Leftarrow)$ direction requires $k$ to be an outer Smirnov ratio
(`Hardy.IsOuterSmirnovRatio k`), not merely $k \in H(\mathbb{D})$ with holomorphic nonvanishing
reciprocal on $\mathbb{D}$; verified by `atomicSingularInner_counterexample_lem_ker` using
$S_1(z) = \exp(-(1+z)/(1-z))$.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology Hardy OperatorTheory TauCeti
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2309_08306

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev LinfT := Lp ℂ ∞ μT
private abbrev L2R := Lp ℂ 2 (volume : Measure ℝ)
private abbrev LinfR := Lp ℂ ∞ (volume : Measure ℝ)

private lemma mul_star_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [RCLike.star_def, Complex.mul_conj', hz]; norm_num

private lemma star_mul_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm]; exact mul_star_eq_one_of_norm_eq_one hz

private lemma ae_norm_le_norm_LinfR (a : LinfR) : ∀ᵐ y : ℝ ∂volume, ‖a y‖ ≤ ‖a‖ := by
  have ha : eLpNormEssSup (a : ℝ → ℂ) volume = eLpNorm (a : ℝ → ℂ) ∞ volume :=
    (eLpNorm_exponent_top (Lp.aestronglyMeasurable a)).symm
  have htop : eLpNormEssSup (a : ℝ → ℂ) volume ≠ ∞ := by rw [ha]; exact Lp.eLpNorm_ne_top a
  filter_upwards [ae_le_eLpNormEssSup (f := (a : ℝ → ℂ)) (μ := volume)] with y hy
  rw [Lp.norm_def, ← ha, ← toReal_eNorm]; exact ENNReal.toReal_mono htop hy

private lemma ker_toeplitz_star_eq_modelSpace (θ : LinfT) :
    LinearMap.ker (toeplitz (star θ) : HardySpace →ₗ[ℂ] HardySpace) = modelSpace θ := by
  ext f; exact (mem_modelSpace_iff_toeplitz_star_eq_zero θ f).symm

private lemma coe_toeplitz_ae {a : LinfT} (ha : a ∈ hardyMultiplierAlgebra) (f : HardySpace) :
    ((toeplitz a f : HardySpace) : L2T) =ᵐ[μT] fun t ↦ a t * (f : L2T) t := by
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha]
  exact (Lp.multiplicationOperator_ae a (f : L2T)).mono fun _ ht ↦ ht.trans (smul_eq_mul _ _)

private lemma ext_diskFunction {x y : HardySpace}
    (h : ∀ z ∈ ball (0 : ℂ) 1, x.diskFunction z = y.diskFunction z) : x = y := by
  rw [← sub_eq_zero, ← HardySpace.eqOn_diskFunction_zero_iff]; intro z hz
  rw [HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hz), Pi.zero_apply, h z hz, sub_self]

/-! ### Disc Toeplitz-Kernel Multipliers, Singular Inner Counterexample, and Crofoot's Theorem -/

section DiskToeplitzMultipliers

/-- **Câmara–Partington multiplier characterization between nontrivial Toeplitz kernels.** -/
theorem camara_partington_ker_toeplitz_iff
    {g h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hg_ne : LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace) ≠ ⊥)
    (hh_ne : LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace) ≠ ⊥)
    (k : UnitAddCircle → ℂ) :
    ((∀ f ∈ LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace),
        ∃ f' ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace),
          (f' : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle]
            fun t ↦ k t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) ∧
      (∀ f' ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace),
        ∃ f ∈ LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace),
          (f' : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle]
            fun t ↦ k t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)) ↔
      IsOuterSmirnovRatio k ∧
        IsCarlesonMultiplierFor k (LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace)) ∧
        IsCarlesonMultiplierFor (fun t ↦ (k t)⁻¹)
          (LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace)) ∧
        ∃ p q : HardySpace, IsOuterHardy p ∧ IsOuterHardy q ∧
          ∀ᵐ t ∂AddCircle.haarAddCircle, h t = g t * (star (k t) / k t) *
            (star ((q : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) /
              star ((p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)) :=
  Hardy.mul_ker_toeplitz_eq_iff hg_ne hh_ne k

/-- **Câmara–Partington multiplier characterization for outer Smirnov ratios.** -/
theorem camara_partington_ker_toeplitz_iff_of_isOuterSmirnovRatio
    {g h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hg_ne : LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace) ≠ ⊥)
    (hh_ne : LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace) ≠ ⊥)
    {k : UnitAddCircle → ℂ} (hk : IsOuterSmirnovRatio k) :
    ((∀ f ∈ LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace),
        ∃ f' ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace),
          (f' : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle]
            fun t ↦ k t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) ∧
      (∀ f' ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace),
        ∃ f ∈ LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace),
          (f' : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle]
            fun t ↦ k t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)) ↔
      IsCarlesonMultiplierFor k (LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace)) ∧
        IsCarlesonMultiplierFor (fun t ↦ (k t)⁻¹)
          (LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace)) ∧
        ∃ p q : HardySpace, IsOuterHardy p ∧ IsOuterHardy q ∧
          ∀ᵐ t ∂AddCircle.haarAddCircle, h t = g t * (star (k t) / k t) *
            (star ((q : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) /
              star ((p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)) :=
  Hardy.mul_ker_toeplitz_eq_iff_of_isOuterSmirnovRatio hg_ne hh_ne hk

private lemma hardyBasis_zero_mem_modelSpace_fourier_one_mul {θ : LinfT}
    (hθ : θ ∈ hardyMultiplierAlgebra) :
    hardyBasis 0 ∈ modelSpace (fourierLp (T := 1) ∞ 1 * θ) := by
  rw [mem_modelSpace_iff]; intro u
  have hcomp := DFunLike.congr_fun (toeplitz_comp_of_analytic (fourierLp (T := 1) ∞ 1) θ
    ((mem_hardyMultiplierAlgebra_iff θ).mp hθ)) u
  rw [← hcomp, ContinuousLinearMap.comp_apply, ← hardyShift_def,
    ← ContinuousLinearMap.adjoint_inner_right, adjoint_hardyShift_hardyBasis_zero,
    inner_zero_right]

/-- **Counterexample to unqualified analytic sufficiency in Toeplitz-kernel multiplication.**
With $k_{\mathrm{sing}} = S_1$ (`atomicSingularInner 1`), $g = \bar{z}$, and
$h = \overline{z S_1^2}$, all unqualified hypotheses hold (holomorphic $S_1$ and $S_1^{-1}$ on
$B(0, 1)$, nontrivial kernels, Carleson bounds for $S_1$ and $S_1^{-1}$, and
$h = g (\overline{S_1}/S_1) (\bar{q}/\bar{p})$ with $p = q = e_0$), yet $e_0 \in \ker T_h$ is
not in $S_1 \cdot \ker T_g$. -/
theorem atomicSingularInner_counterexample_lem_ker :
    let k_sing : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := atomicSingularInner 1
    let g : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := star (fourierLp (T := 1) ∞ 1)
    let h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
      star (fourierLp (T := 1) ∞ 1 * k_sing ^ 2)
    (k_sing ∈ hardyMultiplierAlgebra ∧
      DifferentiableOn ℂ (toeplitz k_sing (hardyBasis 0)).diskFunction (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ (fun z ↦ ((toeplitz k_sing (hardyBasis 0)).diskFunction z)⁻¹)
        (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        (toeplitz k_sing (hardyBasis 0)).diskFunction z = Complex.exp (-(1 + z) / (1 - z)) ∧
        ((toeplitz k_sing (hardyBasis 0)).diskFunction z)⁻¹ = Complex.exp ((1 + z) / (1 - z)) ∧
        (toeplitz k_sing (hardyBasis 0)).diskFunction z ≠ 0) ∧
    (LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace) =
        modelSpace (fourierLp (T := 1) ∞ 1) ∧
      LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace) ≠ ⊥ ∧
      LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace) =
        modelSpace (fourierLp (T := 1) ∞ 1 * k_sing ^ 2) ∧
      LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace) ≠ ⊥) ∧
    (IsCarlesonMultiplierFor (k_sing : UnitAddCircle → ℂ)
        (LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace)) ∧
      IsCarlesonMultiplierFor (fun t ↦ (k_sing t)⁻¹)
        (LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace))) ∧
    (IsOuterHardy (hardyBasis 0) ∧
      ∀ᵐ t ∂AddCircle.haarAddCircle, h t = g t * (star (k_sing t) / k_sing t) *
        (star ((hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) /
          star ((hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t))) ∧
    (hardyBasis 0 ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace) ∧
      ¬ ∃ f ∈ LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace),
          (hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle]
            fun t ↦ k_sing t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) := by
  intro k_sing g h
  have hk_in : IsInnerMultiplier k_sing := isInnerMultiplier_atomicSingularInner 1 zero_le_one
  have hk_alg : k_sing ∈ hardyMultiplierAlgebra := hk_in.mem_hardyMultiplierAlgebra
  have hdisk (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      (toeplitz k_sing (hardyBasis 0)).diskFunction z = Complex.exp (-(1 + z) / (1 - z)) := by
    rw [diskFunction_toeplitz_atomicSingularInner 1 zero_le_one (hardyBasis 0)
        (mem_ball_zero_iff.mp hz),
      HardySpace.diskFunction_hardyBasis, pow_zero, mul_one, Complex.ofReal_one, neg_one_mul]
  have hdisk_nz (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      (toeplitz k_sing (hardyBasis 0)).diskFunction z ≠ 0 := by
    rw [hdisk z hz]; exact Complex.exp_ne_zero _
  have he0_ne : hardyBasis 0 ≠ (0 : HardySpace) := isOuterHardy_hardyBasis_zero.ne_zero
  have he0_g : hardyBasis 0 ∈ modelSpace (fourierLp (T := 1) ∞ 1) := by
    simpa using hardyBasis_zero_mem_modelSpace_fourier_one_mul (one_mem hardyMultiplierAlgebra)
  have he0_h : hardyBasis 0 ∈ modelSpace (fourierLp (T := 1) ∞ 1 * k_sing ^ 2) :=
    hardyBasis_zero_mem_modelSpace_fourier_one_mul (pow_mem hk_alg 2)
  have hkg := ker_toeplitz_star_eq_modelSpace (fourierLp (T := 1) ∞ 1)
  have hkh := ker_toeplitz_star_eq_modelSpace (fourierLp (T := 1) ∞ 1 * k_sing ^ 2)
  refine ⟨⟨hk_alg, (toeplitz k_sing (hardyBasis 0)).differentiableOn_diskFunction,
    (toeplitz k_sing (hardyBasis 0)).differentiableOn_diskFunction.inv hdisk_nz, fun z hz ↦
      ⟨hdisk z hz, by rw [hdisk z hz, ← Complex.exp_neg, neg_div, neg_neg], hdisk_nz z hz⟩⟩,
    ⟨hkg, fun hb ↦ he0_ne ((Submodule.mem_bot ℂ).mp (hb ▸ hkg.symm ▸ he0_g)),
      hkh, fun hb ↦ he0_ne ((Submodule.mem_bot ℂ).mp (hb ▸ hkh.symm ▸ he0_h))⟩,
    ⟨isCarlesonMultiplierFor_coeFn_Linf k_sing _, isCarlesonMultiplierFor_of_memLp_top ?_ _⟩,
    ⟨isOuterHardy_hardyBasis_zero, ?_⟩, ⟨hkh ▸ he0_h, ?_⟩⟩
  · refine memLp_top_of_bound
      (Lp.aestronglyMeasurable k_sing).aemeasurable.inv.aestronglyMeasurable 1 ?_
    filter_upwards [hk_in.ae_norm_eq_one] with t ht; rw [norm_inv, ht, inv_one]
  · have hh_eq : h = g * (star k_sing * star k_sing) := by
      change star _ = _; rw [sq, star_mul, star_mul]; ring
    filter_upwards [Lp.coeFn_mul g (star k_sing * star k_sing),
      Lp.coeFn_mul (star k_sing) (star k_sing), Lp.coeFn_star k_sing, hk_in.ae_norm_eq_one,
      coeFn_fourierLp (T := 1) 2 0] with t hm hsq hsk hkn h0
    have hmul1 : star (k_sing t) * k_sing t = 1 := star_mul_eq_one_of_norm_eq_one hkn
    have hk0 : k_sing t ≠ 0 := fun hz ↦ by rw [hz, norm_zero] at hkn; norm_num at hkn
    have hdiv : star (k_sing t) / k_sing t = star (k_sing t) * star (k_sing t) := by
      rw [div_eq_iff hk0]
      calc star (k_sing t) = star (k_sing t) * 1 := (mul_one _).symm
        _ = star (k_sing t) * (star (k_sing t) * k_sing t) := by rw [hmul1]
        _ = star (k_sing t) * star (k_sing t) * k_sing t := by ring
    rw [hh_eq, hm, Pi.mul_apply, hsq, Pi.mul_apply, hsk, Pi.star_apply, coe_hardyBasis,
      coe_fourierBasis, Nat.cast_zero, h0, fourier_zero, star_one, div_one, mul_one, hdiv]
  · rintro ⟨f, _, hfae⟩
    have htf : toeplitz k_sing f = hardyBasis 0 := Subtype.ext <| Lp.ext <|
      (coe_toeplitz_ae hk_alg f).trans hfae.symm
    obtain ⟨⟨γ, hγ⟩, _⟩ :=
      isOuterHardy_of_toeplitz_isOuterHardy hk_in (htf ▸ isOuterHardy_hardyBasis_zero)
    have h0_val := hdisk 0 (mem_ball_self zero_lt_one)
    rw [hγ, show ((γ : ℂ) • (1 : LinfT)) = algebraMap ℂ LinfT (γ : ℂ) from
      (Algebra.algebraMap_eq_smul_one (γ : ℂ)).symm, toeplitz_algebraMap, smul_apply,
      ContinuousLinearMap.id_apply, HardySpace.diskFunction_smul,
      HardySpace.diskFunction_hardyBasis, pow_zero, mul_one] at h0_val
    have hnorm := congrArg norm h0_val
    rw [Circle.norm_coe, show -(1 + (0 : ℂ)) / (1 - 0) = ((-1 : ℝ) : ℂ) by norm_num,
      Complex.norm_exp_ofReal] at hnorm
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

/-- **Crofoot's theorem and Toeplitz-kernel identity for multipliers between model spaces.** -/
theorem crofoot_modelSpace_eq_ker_and_modelSpace
    {θ ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : IsInnerMultiplier θ) (hψ : IsInnerMultiplier ψ)
    (hθ_ne : modelSpace θ ≠ ⊥) (hψ_ne : modelSpace ψ ≠ ⊥) {k : UnitAddCircle → ℂ}
    (hmap : ∀ f ∈ modelSpace θ, ∃ f' ∈ modelSpace ψ,
      (f' : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle]
        fun t ↦ k t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)
    (hsurj : ∀ f' ∈ modelSpace ψ, ∃ f ∈ modelSpace θ,
      (f' : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle]
        fun t ↦ k t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) :
    ∃ θk : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      (∀ᵐ t ∂AddCircle.haarAddCircle, θk t = θ t * (k t / star (k t))) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle, (star θk : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) t =
        star (θ t) * (star (k t) / k t)) ∧
      IsInnerMultiplier θk ∧ (∃ γ : Circle, ψ = (γ : ℂ) • θk) ∧
      modelSpace ψ = LinearMap.ker (toeplitz (star θk) : HardySpace →ₗ[ℂ] HardySpace) ∧
      modelSpace ψ = modelSpace θk := by
  obtain ⟨θk, hθk_ae, hθk_in, hγ, hK⟩ := Hardy.crofoot_modelSpace hθ hψ hθ_ne hψ_ne hmap hsurj
  refine ⟨θk, hθk_ae, ?_, hθk_in, hγ, by rw [ker_toeplitz_star_eq_modelSpace, hK], hK⟩
  filter_upwards [Lp.coeFn_star θk, hθk_ae] with t hst ht
  rw [hst, Pi.star_apply, ht, star_mul, star_div₀, star_star]; ring

end DiskToeplitzMultipliers

/-! ### Half-Plane Outer Functions, Carleson Multipliers, Câmara–Partington, and Crofoot -/

section HalfPlaneMultipliers

/-- An element $p \in H^2(\mathbb{C}_+)$ is *outer* if `cayleyHardyEquiv.symm p` is outer. -/
def IsOuterHalfPlane (p : HalfPlaneHardy) : Prop := IsOuterHardy (cayleyHardyEquiv.symm p)

/-- Definitional unfolding of `IsOuterHalfPlane`. -/
theorem isOuterHalfPlane_def (p : HalfPlaneHardy) :
    IsOuterHalfPlane p = IsOuterHardy (cayleyHardyEquiv.symm p) := by rfl

/-- Explicit Cayley-pullback characterization of `IsOuterHalfPlane`. -/
theorem isOuterHalfPlane_iff {p : HalfPlaneHardy} :
    IsOuterHalfPlane p ↔ IsOuterHardy (cayleyHardyEquiv.symm p) := by rw [isOuterHalfPlane_def]

/-- `cayleyHardyEquiv` preserves outerness between `HardySpace` and `HalfPlaneHardy`. -/
@[simp, grind =] theorem isOuterHalfPlane_cayleyHardyEquiv_iff {h : HardySpace} :
    IsOuterHalfPlane (cayleyHardyEquiv h) ↔ IsOuterHardy h := by
  rw [isOuterHalfPlane_iff, cayleyHardyEquiv.symm_apply_apply]

/-- Every outer function in `HalfPlaneHardy` is nonzero. -/
theorem IsOuterHalfPlane.ne_zero {p : HalfPlaneHardy} (hp : IsOuterHalfPlane p) : p ≠ 0 :=
  fun h0 ↦ IsOuterHardy.ne_zero (isOuterHalfPlane_iff.mp hp) (by simp [h0])

/-- `cayleyHardyEquiv.symm` sends `halfPlaneRationalPower 0` to $\sqrt{\pi} e_0$. -/
theorem cayleyHardyEquiv_symm_halfPlaneRationalPower_zero :
    cayleyHardyEquiv.symm (halfPlaneRationalPower 0) = (Real.sqrt Real.pi : ℂ) • hardyBasis 0 :=
  ext_diskFunction fun z hz ↦ by
    rw [diskFunction_cayleyHardyEquiv_symm_rationalPower 0 (mem_ball_zero_iff.mp hz),
      HardySpace.diskFunction_smul, HardySpace.diskFunction_hardyBasis]
    simp

/-- The fundamental rational generator $(1 + s)^{-1}$ (`halfPlaneRationalPower 0`) is outer. -/
theorem isOuterHalfPlane_halfPlaneRationalPower_zero :
    IsOuterHalfPlane (halfPlaneRationalPower 0) := by
  rw [isOuterHalfPlane_iff, cayleyHardyEquiv_symm_halfPlaneRationalPower_zero]
  exact isOuterHardy_hardyBasis_zero.smul
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')

/-- A measurable function $G : \mathbb{R} \to \mathbb{C}$ is a *half-plane Carleson multiplier*
for $X \subseteq H^2(\mathbb{C}_+)$ if $G f \in L^2(\mathbb{R})$ for all $f \in X$ and
$\exists C > 0,\; \forall f \in X,\; \int_{\mathbb{R}} \|G(y) f(y)\|^2\,dy \le C \|f\|^2$. -/
def IsHalfPlaneCarlesonMultiplierFor (G : ℝ → ℂ) (X : Submodule ℂ HalfPlaneHardy) : Prop :=
  AEStronglyMeasurable G volume ∧
    (∀ f ∈ X, MemLp (fun y : ℝ ↦ G y * (f : Lp ℂ 2 (volume : Measure ℝ)) y) 2 volume) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ f ∈ X,
      ∫ y : ℝ, ‖G y * (f : Lp ℂ 2 (volume : Measure ℝ)) y‖ ^ 2 ≤ C * ‖f‖ ^ 2

/-- Definitional unfolding of `IsHalfPlaneCarlesonMultiplierFor`. -/
theorem isHalfPlaneCarlesonMultiplierFor_def (G : ℝ → ℂ) (X : Submodule ℂ HalfPlaneHardy) :
    IsHalfPlaneCarlesonMultiplierFor G X =
      (AEStronglyMeasurable G volume ∧
        (∀ f ∈ X, MemLp (fun y : ℝ ↦ G y * (f : Lp ℂ 2 (volume : Measure ℝ)) y) 2 volume) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ f ∈ X,
          ∫ y : ℝ, ‖G y * (f : Lp ℂ 2 (volume : Measure ℝ)) y‖ ^ 2 ≤ C * ‖f‖ ^ 2) := by rfl

/-- Propositional characterization of `IsHalfPlaneCarlesonMultiplierFor`. -/
@[simp, grind =] theorem isHalfPlaneCarlesonMultiplierFor_iff
    {G : ℝ → ℂ} {X : Submodule ℂ HalfPlaneHardy} :
    IsHalfPlaneCarlesonMultiplierFor G X ↔
      AEStronglyMeasurable G volume ∧
        (∀ f ∈ X, MemLp (fun y : ℝ ↦ G y * (f : Lp ℂ 2 (volume : Measure ℝ)) y) 2 volume) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ f ∈ X,
          ∫ y : ℝ, ‖G y * (f : Lp ℂ 2 (volume : Measure ℝ)) y‖ ^ 2 ≤ C * ‖f‖ ^ 2 := by
  rw [isHalfPlaneCarlesonMultiplierFor_def]

private lemma norm_sq_cayleyWeight (y : ℝ) :
    ‖(1 : ℂ) / ((Real.sqrt Real.pi : ℂ) * (1 + Complex.I * (y : ℂ)))‖ ^ 2 =
      (Real.pi * (1 + y ^ 2))⁻¹ := by
  rw [norm_div, norm_one, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, one_pow,
    mul_pow, Real.sq_sqrt Real.pi_pos.le, one_div]
  have hn : ‖(1 : ℂ) + Complex.I * (y : ℂ)‖ ^ 2 = 1 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [hn]

private lemma eLpNorm_cayleyPullback_mul (G : ℝ → ℂ) (h : HardySpace)
    (hG : AEStronglyMeasurable G volume) :
    eLpNorm (fun y : ℝ ↦ G y * ((cayleyHardyEquiv h : HalfPlaneHardy) : L2R) y) 2 volume =
      eLpNorm (fun t : UnitAddCircle ↦ G (cayleyBoundaryToReal t) * (h : L2T) t) 2 μT := by
  let k : UnitAddCircle → ℂ := fun t ↦ G (cayleyBoundaryToReal t)
  have hk : AEStronglyMeasurable k μT :=
    let ⟨g₀, hg₀, hgeq⟩ := hG
    ⟨fun t ↦ g₀ (cayleyBoundaryToReal t), hg₀.comp_measurable measurable_cayleyBoundaryToReal,
      ae_comp_cayleyBoundaryToReal_iff.mpr hgeq⟩
  have hkh : AEStronglyMeasurable (fun t ↦ G (cayleyBoundaryToReal t) * (h : L2T) t) μT :=
    hk.mul (Lp.aestronglyMeasurable (h : L2T))
  have hae : (fun y : ℝ ↦ G y * ((cayleyHardyEquiv h : HalfPlaneHardy) : L2R) y) =ᵐ[volume]
      fun y : ℝ ↦ (1 / ((Real.sqrt Real.pi : ℂ) * (1 + Complex.I * (y : ℂ)))) *
        (k (cayleyRealToCircle y) * (h : L2T) (cayleyRealToCircle y)) := by
    filter_upwards [cayleyHardyEquiv_ae h] with y hy
    rw [hy]; dsimp only [k]; rw [cayleyBoundaryToReal_cayleyRealToCircle]; ring
  have hmeas_rhs : AEStronglyMeasurable (fun y : ℝ ↦
      (1 / ((Real.sqrt Real.pi : ℂ) * (1 + Complex.I * (y : ℂ)))) *
        (k (cayleyRealToCircle y) * (h : L2T) (cayleyRealToCircle y))) volume := by
    have hwt : Continuous fun y : ℝ ↦
        (1 : ℂ) / ((Real.sqrt Real.pi : ℂ) * (1 + Complex.I * (y : ℂ))) :=
      continuous_const.div
        (continuous_const.mul
          (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)))
        fun y ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
          (one_add_I_mul_ne_zero y)
    rcases hkh with ⟨u₀, hu₀, hueq⟩
    exact hwt.aestronglyMeasurable.mul ⟨fun y ↦ u₀ (cayleyRealToCircle y),
      hu₀.comp_measurable measurable_cayleyRealToCircle, ae_comp_cayleyRealToCircle_iff.mpr hueq⟩
  rw [eLpNorm_congr_ae hae,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas_rhs,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hkh]
  congr 1; rw [lintegral_haarAddCircle_eq_lintegral_cayleyRealToCircle]
  refine lintegral_congr fun y ↦ ?_
  simp only [ENNReal.toReal_ofNat, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
  congr 1
  rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _), norm_sq_cayleyWeight]

private lemma integral_norm_sq_eq_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → ℂ} (hu : MemLp u 2 μ) : ∫ x, ‖u x‖ ^ 2 ∂μ = (eLpNorm u 2 μ).toReal ^ 2 := by
  have hae : (fun x ↦ ‖u x‖ ^ 2) =ᵐ[μ] fun x ↦ ‖(hu.toLp u) x‖ ^ 2 :=
    hu.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]
  rw [integral_congr_ae hae, Lp.integral_norm_sq_eq_norm_sq, Lp.norm_toLp]

/-- **Cayley transfer of Carleson multipliers** between $H^2(\mathbb{C}_+)$ and $H^2(\mathbb{T})$.
-/
theorem isHalfPlaneCarlesonMultiplierFor_iff_isCarlesonMultiplierFor
    (G : ℝ → ℂ) (X : Submodule ℂ HalfPlaneHardy) :
    IsHalfPlaneCarlesonMultiplierFor G X ↔
      IsCarlesonMultiplierFor (fun t ↦ G (cayleyBoundaryToReal t))
        (X.map cayleyHardyEquiv.symm.toLinearMap) := by
  let k : UnitAddCircle → ℂ := fun t ↦ G (cayleyBoundaryToReal t)
  have hmeas_iff : AEStronglyMeasurable G volume ↔ AEStronglyMeasurable k μT := by
    refine ⟨fun ⟨g₀, hg₀, hgeq⟩ ↦ ⟨fun t ↦ g₀ (cayleyBoundaryToReal t),
      hg₀.comp_measurable measurable_cayleyBoundaryToReal,
      ae_comp_cayleyBoundaryToReal_iff.mpr hgeq⟩, fun ⟨k₀, hk₀, hkeq⟩ ↦ ?_⟩
    refine ⟨fun y ↦ k₀ (cayleyRealToCircle y),
      hk₀.comp_measurable measurable_cayleyRealToCircle, ?_⟩
    filter_upwards [ae_comp_cayleyRealToCircle_iff.mpr hkeq] with y hy
    simpa [k, cayleyBoundaryToReal_cayleyRealToCircle] using hy
  rw [isHalfPlaneCarlesonMultiplierFor_def, isCarlesonMultiplierFor_def]
  by_cases hG : AEStronglyMeasurable G volume
  · have hk : AEStronglyMeasurable k μT := hmeas_iff.mp hG
    have hmem_iff : (∀ f ∈ X, MemLp (fun y : ℝ ↦ G y * (f : L2R) y) 2 volume) ↔
        ∀ h ∈ X.map cayleyHardyEquiv.symm.toLinearMap,
          MemLp (fun t : UnitAddCircle ↦ k t * (h : L2T) t) 2 μT := by
      constructor
      · rintro hmem _ ⟨f, hfX, rfl⟩
        rw [memLp_iff]
        change eLpNorm (fun t ↦ G (cayleyBoundaryToReal t) *
          ((cayleyHardyEquiv.symm f : HardySpace) : L2T) t) 2 μT < ∞
        rw [← eLpNorm_cayleyPullback_mul G (cayleyHardyEquiv.symm f) hG,
          cayleyHardyEquiv.apply_symm_apply]
        exact memLp_iff.mp (hmem f hfX)
      · intro hmem f hfX
        rw [memLp_iff]
        have hf_eq : f = cayleyHardyEquiv (cayleyHardyEquiv.symm f) :=
          (cayleyHardyEquiv.apply_symm_apply f).symm
        conv_lhs => rw [hf_eq]
        rw [eLpNorm_cayleyPullback_mul G _ hG]
        exact memLp_iff.mp (hmem (cayleyHardyEquiv.symm f) ⟨f, hfX, rfl⟩)
    by_cases hmem : ∀ f ∈ X, MemLp (fun y : ℝ ↦ G y * (f : L2R) y) 2 volume
    · have hmem' := hmem_iff.mp hmem
      have hint_eq (f : HalfPlaneHardy) (hf : f ∈ X) :
          (∫ y : ℝ, ‖G y * (f : L2R) y‖ ^ 2) =
            ∫ t : UnitAddCircle, ‖k t * ((cayleyHardyEquiv.symm f : HardySpace) : L2T) t‖ ^ 2
              ∂μT := by
        rw [integral_norm_sq_eq_of_memLp (hmem f hf),
          integral_norm_sq_eq_of_memLp (hmem' (cayleyHardyEquiv.symm f) ⟨f, hf, rfl⟩),
          ← eLpNorm_cayleyPullback_mul G (cayleyHardyEquiv.symm f) hG,
          cayleyHardyEquiv.apply_symm_apply]
      refine ⟨fun ⟨_, _, C, hC, hbd⟩ ↦ ⟨hk, hmem', C, hC.le, ?_⟩,
        fun ⟨_, _, C, _, hbd⟩ ↦ ⟨hG, hmem, C + 1, ?_, fun f hfX ↦ ?_⟩⟩
      · rintro _ ⟨f, hfX, rfl⟩
        change ∫ t : UnitAddCircle,
          ‖k t * ((cayleyHardyEquiv.symm f : HardySpace) : L2T) t‖ ^ 2 ∂μT ≤
          C * ‖cayleyHardyEquiv.symm f‖ ^ 2
        rw [← hint_eq f hfX, cayleyHardyEquiv.symm.norm_map]; exact hbd f hfX
      · have h0 := hbd 0 (Submodule.zero_mem _)
        have hnn : 0 ≤ C * ‖(0 : HardySpace)‖ ^ 2 :=
          le_trans (integral_nonneg fun _ ↦ sq_nonneg _) h0
        linarith [ ‹0 ≤ C› ]
      · rw [hint_eq f hfX]
        have h1 := hbd (cayleyHardyEquiv.symm f) ⟨f, hfX, rfl⟩
        rw [cayleyHardyEquiv.symm.norm_map] at h1; nlinarith [sq_nonneg ‖f‖]
    · exact iff_of_false (fun h ↦ hmem h.2.1) (fun h ↦ hmem (hmem_iff.mpr h.2.1))
  · exact iff_of_false (fun h ↦ hG h.1) (fun h ↦ hG (hmeas_iff.mpr h.1))

/-- Every essentially bounded measurable function $G \in L^\infty(\mathbb{R})$ is a half-plane
Carleson multiplier for every subspace $X \subseteq H^2(\mathbb{C}_+)$. -/
theorem isHalfPlaneCarlesonMultiplierFor_of_memLp_top {G : ℝ → ℂ}
    (hG : MemLp G ∞ volume) (X : Submodule ℂ HalfPlaneHardy) :
    IsHalfPlaneCarlesonMultiplierFor G X := by
  let gInf : LinfR := hG.toLp G
  refine ⟨hG.aestronglyMeasurable, fun f _ ↦ ?_, ‖gInf‖ ^ 2 + 1, by positivity, fun f _ ↦ ?_⟩
  · refine (Lp.memLp (gInf • (f : L2R))).ae_eq ?_
    filter_upwards [Lp.coeFn_lpSMul (r := 2) gInf (f : L2R), hG.coeFn_toLp] with y h1 h2
    rw [h1, Pi.smul_apply', h2, smul_eq_mul]
  · have hae : (fun y : ℝ ↦ ‖G y * (f : L2R) y‖ ^ 2) =ᵐ[volume]
        fun y : ℝ ↦ ‖(gInf • (f : L2R) : L2R) y‖ ^ 2 := by
      filter_upwards [Lp.coeFn_lpSMul (r := 2) gInf (f : L2R), hG.coeFn_toLp] with y h1 h2
      rw [h1, Pi.smul_apply', h2, smul_eq_mul]
    rw [integral_congr_ae hae, Lp.integral_norm_sq_eq_norm_sq]
    have hnorm : ‖(gInf • (f : L2R) : L2R)‖ ≤ ‖gInf‖ * ‖f‖ := by
      rw [← Submodule.norm_coe f]; exact Lp.norm_smul_le gInf (f : L2R)
    have hsq : ‖(gInf • (f : L2R) : L2R)‖ ^ 2 ≤ ‖gInf‖ ^ 2 * ‖f‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (mul_pow _ _ 2)
    nlinarith [sq_nonneg ‖f‖]

/-- Every $G \in L^\infty(\mathbb{R})$ is a half-plane Carleson multiplier on every subspace. -/
theorem isHalfPlaneCarlesonMultiplierFor_coeFn_Linf
    (G : Lp ℂ ∞ (volume : Measure ℝ)) (X : Submodule ℂ HalfPlaneHardy) :
    IsHalfPlaneCarlesonMultiplierFor (G : ℝ → ℂ) X :=
  isHalfPlaneCarlesonMultiplierFor_of_memLp_top (Lp.memLp G) X

private lemma isHalfPlaneCarlesonMultiplierFor_congr_ae {G₁ G₂ : ℝ → ℂ} (h : G₁ =ᵐ[volume] G₂)
    {X : Submodule ℂ HalfPlaneHardy} (h1 : IsHalfPlaneCarlesonMultiplierFor G₁ X) :
    IsHalfPlaneCarlesonMultiplierFor G₂ X := by
  rw [isHalfPlaneCarlesonMultiplierFor_iff] at h1 ⊢
  rcases h1 with ⟨hmeas, hmem, C, hC, hbd⟩
  refine ⟨hmeas.congr h, fun f hf ↦ (hmem f hf).ae_eq (h.mono fun y hy ↦ by dsimp; rw [hy]),
    C, hC, fun f hf ↦ ?_⟩
  rw [integral_congr_ae (h.mono fun y hy ↦ by dsimp; rw [hy] :
    (fun y : ℝ ↦ ‖G₂ y * (f : L2R) y‖ ^ 2) =ᵐ[volume] fun y ↦ ‖G₁ y * (f : L2R) y‖ ^ 2)]
  exact hbd f hf

private lemma isCarlesonMultiplierFor_congr_ae {k₁ k₂ : UnitAddCircle → ℂ} (h : k₁ =ᵐ[μT] k₂)
    {X : Submodule ℂ HardySpace} (h1 : IsCarlesonMultiplierFor k₁ X) :
    IsCarlesonMultiplierFor k₂ X := by
  rw [isCarlesonMultiplierFor_iff] at h1 ⊢
  rcases h1 with ⟨hmeas, hmem, C, hC, hbd⟩
  refine ⟨hmeas.congr h, fun f hf ↦ (hmem f hf).ae_eq (h.mono fun t ht ↦ by dsimp; rw [ht]),
    C, hC, fun f hf ↦ ?_⟩
  rw [integral_congr_ae (h.mono fun t ht ↦ by dsimp; rw [ht] :
    (fun t ↦ ‖k₂ t * (f : L2T) t‖ ^ 2) =ᵐ[μT] fun t ↦ ‖k₁ t * (f : L2T) t‖ ^ 2)]
  exact hbd f hf

/-- If $G \cdot G_{\mathrm{inv}} = 1$ in $L^\infty(\mathbb{R})$, then $y \mapsto (G(y))^{-1}$ is
a half-plane Carleson multiplier for every subspace of `HalfPlaneHardy`. -/
theorem isHalfPlaneCarlesonMultiplierFor_inv_of_mul_eq_one
    {G G_inv : Lp ℂ ∞ (volume : Measure ℝ)} (hGG : G * G_inv = 1)
    (X : Submodule ℂ HalfPlaneHardy) :
    IsHalfPlaneCarlesonMultiplierFor (fun y ↦ (G y)⁻¹) X := by
  refine isHalfPlaneCarlesonMultiplierFor_congr_ae ?_
    (isHalfPlaneCarlesonMultiplierFor_coeFn_Linf G_inv X)
  filter_upwards [Lp.coeFn_mul G G_inv, Lp.coeFn_one (E := ℂ) (μ := volume)] with y hm h1
  have hpt := congrFun (congrArg (fun u : LinfR ↦ (u : ℝ → ℂ)) hGG) y
  rw [hm, Pi.mul_apply, h1, Pi.one_apply] at hpt
  exact (inv_eq_of_mul_eq_one_right hpt).symm

private lemma ker_toeplitz_ne_bot_of_isUnit_multiplier
    {g' h' k k_inv : LinfT} (hk : k ∈ hardyMultiplierAlgebra) (hkk : k * k_inv = 1)
    (hg'_ne : LinearMap.ker (toeplitz g' : HardySpace →ₗ[ℂ] HardySpace) ≠ ⊥)
    {p' q' : HardySpace} (hp' : IsOuterHardy p')
    (hrel : ∀ᵐ t ∂μT,
      h' t = g' t * (star (k t) / k t) * (star ((q' : L2T) t) / star ((p' : L2T) t))) :
    LinearMap.ker (toeplitz h' : HardySpace →ₗ[ℂ] HardySpace) ≠ ⊥ := by
  obtain ⟨f, hf_ker, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hg'_ne
  let f' : HardySpace := toeplitz k f
  have h1 : toeplitz (1 : LinfT) = ContinuousLinearMap.id ℂ HardySpace :=
    (hardyMultiplierHom_apply 1).symm.trans hardyMultiplierHom.map_one
  have hf'_ne : f' ≠ 0 := fun h0 ↦ hf_ne <| by
    have hcomp := DFunLike.congr_fun
      (toeplitz_comp_of_analytic k_inv k ((mem_hardyMultiplierAlgebra_iff k).mp hk)) f
    rw [mul_comm, hkk, h1, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      show toeplitz k f = 0 from h0, map_zero] at hcomp
    exact hcomp.symm
  obtain ⟨F, hF⟩ := (mem_hardySubmodule_orthogonal_iff_exists_hardySpace _).mp
    ((toeplitz_apply_eq_zero_iff g' f).mp hf_ker)
  let u : HardySpace := toeplitz k F
  have hf'_ker : f' ∈ LinearMap.ker (toeplitz h' : HardySpace →ₗ[ℂ] HardySpace) := by
    change toeplitz h' f' = 0
    rw [toeplitz_apply_eq_zero_iff, ← fourierLp_neg_one_smul_star_mem_hardySubmodule_iff]
    refine mem_hardySubmodule_of_outer_mul_eq_mul (g := u) (q := q') hp' ?_
    have hk_ne : ∀ᵐ t ∂μT, k t ≠ 0 := by
      filter_upwards [Lp.coeFn_mul k k_inv, Lp.coeFn_one (E := ℂ) (μ := μT)] with t hm ho
      have hpt := congrFun (congrArg (fun x : LinfT ↦ (x : UnitAddCircle → ℂ)) hkk) t
      rw [hm, Pi.mul_apply, ho, Pi.one_apply] at hpt
      exact left_ne_zero_of_mul_eq_one hpt
    filter_upwards [coeFn_fourierLp_smul (-1) (star (h' • (f' : L2T))),
      Lp.coeFn_star (h' • (f' : L2T)), Lp.coeFn_lpSMul (r := 2) h' (f' : L2T),
      coe_toeplitz_ae hk f, coe_toeplitz_ae hk F, Lp.coeFn_lpSMul (r := 2) g' (f : L2T),
      coeFn_fourierLp_smul (-1) (star (F : L2T)), Lp.coeFn_star (F : L2T),
      hrel, hk_ne, HardySpace.ae_ne_zero hp'.ne_zero]
      with t h1' h2' h3' hf't hut hg1 hg2 hg3 hht hk0 hp0
    have hFt : g' t * (f : L2T) t = fourier (T := 1) (-1) t * star ((F : L2T) t) := by
      have hpt := congrFun (congrArg (fun x : L2T ↦ (x : UnitAddCircle → ℂ)) hF) t
      rwa [hg1, Pi.smul_apply', smul_eq_mul, hg2, hg3, Pi.star_apply] at hpt
    have hprod : h' t * (f' : L2T) t * star ((p' : L2T) t) =
        fourier (T := 1) (-1) t * star ((u : L2T) t) * star ((q' : L2T) t) := by
      rw [hht, hf't, hut, star_mul]
      calc g' t * (star (k t) / k t) * (star ((q' : L2T) t) / star ((p' : L2T) t)) *
            (k t * (f : L2T) t) * star ((p' : L2T) t)
          = (g' t * (f : L2T) t) * (star (k t) / k t * k t) *
              (star ((q' : L2T) t) / star ((p' : L2T) t) * star ((p' : L2T) t)) := by ring
        _ = (fourier (T := 1) (-1) t * star ((F : L2T) t)) * star (k t) *
              star ((q' : L2T) t) := by
            rw [hFt, div_mul_cancel₀ _ hk0, div_mul_cancel₀ _ (star_ne_zero.mpr hp0)]
        _ = fourier (T := 1) (-1) t * (star ((F : L2T) t) * star (k t)) *
              star ((q' : L2T) t) := by ring
    have hst := congrArg star hprod
    have hsf1 : star (fourier (T := 1) (-1) t) = fourier (T := 1) 1 t := by
      rw [RCLike.star_def, fourier_neg, Complex.conj_conj]
    simp only [star_mul, star_star, hsf1] at hst
    rw [h1', h2', Pi.star_apply, h3', Pi.smul_apply', smul_eq_mul]
    calc fourier (T := 1) (-1) t * star (h' t * (f' : L2T) t) * (p' : L2T) t
        = fourier (T := 1) (-1) t * ((p' : L2T) t * (star ((f' : L2T) t) * star (h' t))) := by
          rw [star_mul]; ring
      _ = fourier (T := 1) (-1) t * ((q' : L2T) t * ((u : L2T) t * fourier (T := 1) 1 t)) := by
          rw [hst]
      _ = (fourier (T := 1) (-1) t * fourier (T := 1) 1 t) * ((u : L2T) t * (q' : L2T) t) := by
          ring
      _ = (u : L2T) t * (q' : L2T) t := by rw [fourier_neg_mul_fourier, one_mul]
  exact fun hbot ↦ hf'_ne ((Submodule.mem_bot ℂ).mp (hbot ▸ hf'_ker))

private lemma cayley_star_ratio_ae (p q : HalfPlaneHardy) :
    let p' : HardySpace := cayleyHardyEquiv.symm p
    let q' : HardySpace := cayleyHardyEquiv.symm q
    ∀ᵐ t : UnitAddCircle ∂μT,
      star ((q' : L2T) t) / star ((p' : L2T) t) =
        star ((q : L2R) (cayleyBoundaryToReal t)) /
          star ((p : L2R) (cayleyBoundaryToReal t)) := by
  intro p' q'
  filter_upwards [cayleyHardyEquiv_symm_ae p, cayleyHardyEquiv_symm_ae q,
    ae_ne_half_haarAddCircle] with t hp_ae hq_ae hne
  have hwt_ne : (2 * (Real.sqrt Real.pi : ℂ)) / (1 + (AddCircle.toCircle t : ℂ)) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'))
      (one_add_toCircle_ne_zero hne)
  have hswt : star ((2 * (Real.sqrt Real.pi : ℂ)) / (1 + (AddCircle.toCircle t : ℂ))) ≠ 0 :=
    star_ne_zero.mpr hwt_ne
  change star ((cayleyHardyEquiv.symm q : L2T) t) / star ((cayleyHardyEquiv.symm p : L2T) t) = _
  rw [hp_ae, hq_ae, star_mul, star_mul, mul_div_mul_right _ _ hswt]

/-- **Half-plane Câmara–Partington theorem for invertible $H^\infty(\mathbb{C}_+)$ multipliers.**
-/
theorem mul_ker_halfPlaneToeplitz_eq_iff_of_isUnit_multiplier
    {G θ h : Lp ℂ ∞ (volume : Measure ℝ)}
    (hG : G ∈ halfPlaneMultiplierAlgebra)
    (hG_unit : ∃ G_inv ∈ halfPlaneMultiplierAlgebra, G * G_inv = 1)
    (_hθ : IsHalfPlaneInnerMultiplier θ) (hθ_ne : halfPlaneModelSpace θ ≠ ⊥) :
    (halfPlaneModelSpace θ).map (halfPlaneToeplitz G).toLinearMap =
        LinearMap.ker (halfPlaneToeplitz h : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy) ↔
      IsHalfPlaneCarlesonMultiplierFor (G : ℝ → ℂ) (halfPlaneModelSpace θ) ∧
        IsHalfPlaneCarlesonMultiplierFor (fun y ↦ (G y)⁻¹)
          (LinearMap.ker (halfPlaneToeplitz h : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy)) ∧
        ∃ p q : HalfPlaneHardy, IsOuterHalfPlane p ∧ IsOuterHalfPlane q ∧
          ∀ᵐ y : ℝ ∂volume, h y = star (θ y) * (star (G y) / G y) *
            (star ((q : Lp ℂ 2 (volume : Measure ℝ)) y) /
              star ((p : Lp ℂ 2 (volume : Measure ℝ)) y)) := by
  rcases hG_unit with ⟨G_inv, hG_inv, hGG⟩
  let k : LinfT := cayleyLinfEquiv.symm G
  let k_inv : LinfT := cayleyLinfEquiv.symm G_inv
  let θ' : LinfT := cayleyLinfEquiv.symm θ
  let g' : LinfT := star θ'
  let h' : LinfT := cayleyLinfEquiv.symm h
  have hk : k ∈ hardyMultiplierAlgebra := (mem_halfPlaneMultiplierAlgebra_iff G).mp hG
  have hk_inv : k_inv ∈ hardyMultiplierAlgebra :=
    (mem_halfPlaneMultiplierAlgebra_iff G_inv).mp hG_inv
  have hkk : k * k_inv = 1 := by rw [← cayleyLinfEquiv_symm_mul, hGG, cayleyLinfEquiv_symm_one]
  have hk_smir : IsOuterSmirnovRatio (k : UnitAddCircle → ℂ) :=
    isOuterSmirnovRatio_of_isUnit_hardyMultiplierAlgebra hk hk_inv hkk
  have hKθ_map : (halfPlaneModelSpace θ).map cayleyHardyEquiv.symm.toLinearMap =
      LinearMap.ker (toeplitz g' : HardySpace →ₗ[ℂ] HardySpace) := by
    rw [ker_toeplitz_star_eq_modelSpace, halfPlaneModelSpace_eq_map]; ext f; simp [θ']
  have hker_h_map :
      (LinearMap.ker (halfPlaneToeplitz h : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy)).map
        cayleyHardyEquiv.symm.toLinearMap =
      LinearMap.ker (toeplitz h' : HardySpace →ₗ[ℂ] HardySpace) := by
    ext f; simp only [Submodule.mem_map, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact ⟨fun ⟨u, hu, huf⟩ ↦ huf ▸ cayleyHardyEquiv.injective
        ((halfPlaneToeplitz_apply h u).symm.trans (hu.trans (map_zero _).symm)),
      fun hf ↦ ⟨cayleyHardyEquiv f, by
        rw [halfPlaneToeplitz_cayleyHardyEquiv, show cayleyLinfEquiv.symm h = h' from rfl, hf,
          map_zero], cayleyHardyEquiv.symm_apply_apply f⟩⟩
  have hg'_ne : LinearMap.ker (toeplitz g' : HardySpace →ₗ[ℂ] HardySpace) ≠ ⊥ := by
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hθ_ne
    intro hbot; apply hu0
    have hm : cayleyHardyEquiv.symm u ∈
        LinearMap.ker (toeplitz g' : HardySpace →ₗ[ℂ] HardySpace) := hKθ_map ▸ ⟨u, hu, rfl⟩
    exact cayleyHardyEquiv.symm.injective
      (((Submodule.mem_bot ℂ).mp (hbot ▸ hm)).trans (map_zero _).symm)
  have hmap_equiv : ((halfPlaneModelSpace θ).map (halfPlaneToeplitz G).toLinearMap =
        LinearMap.ker (halfPlaneToeplitz h : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy)) ↔
      ((∀ f ∈ LinearMap.ker (toeplitz g' : HardySpace →ₗ[ℂ] HardySpace),
          ∃ f' ∈ LinearMap.ker (toeplitz h' : HardySpace →ₗ[ℂ] HardySpace),
            (f' : L2T) =ᵐ[μT] fun t ↦ k t * (f : L2T) t) ∧
        (∀ f' ∈ LinearMap.ker (toeplitz h' : HardySpace →ₗ[ℂ] HardySpace),
          ∃ f ∈ LinearMap.ker (toeplitz g' : HardySpace →ₗ[ℂ] HardySpace),
            (f' : L2T) =ᵐ[μT] fun t ↦ k t * (f : L2T) t)) := by
    rw [← (Submodule.map_injective_of_injective cayleyHardyEquiv.symm.injective).eq_iff,
      hker_h_map]
    have hL : ((halfPlaneModelSpace θ).map (halfPlaneToeplitz G).toLinearMap).map
        cayleyHardyEquiv.symm.toLinearMap =
        (LinearMap.ker (toeplitz g' : HardySpace →ₗ[ℂ] HardySpace)).map
          (toeplitz k).toLinearMap := by
      rw [← hKθ_map, ← Submodule.map_comp, ← Submodule.map_comp]
      congr 1; ext u; simp [halfPlaneToeplitz_apply, k]
    rw [hL, le_antisymm_iff]
    refine ⟨fun ⟨hle, hge⟩ ↦ ⟨fun f hf ↦ ⟨toeplitz k f, hle ⟨f, hf, rfl⟩, coe_toeplitz_ae hk f⟩,
      fun f' hf' ↦ let ⟨f, hf, hfeq⟩ := hge hf'; ⟨f, hf, hfeq ▸ coe_toeplitz_ae hk f⟩⟩,
      fun ⟨hmap, hsurj⟩ ↦ ⟨?_, fun f' hf' ↦ ?_⟩⟩
    · rintro _ ⟨f, hf, rfl⟩; obtain ⟨f', hf', hfeq⟩ := hmap f hf
      exact (Subtype.ext (Lp.ext ((coe_toeplitz_ae hk f).trans hfeq.symm)) : toeplitz k f = f') ▸
        hf'
    · obtain ⟨f, hf, hfeq⟩ := hsurj f' hf'
      exact ⟨f, hf, Subtype.ext (Lp.ext ((coe_toeplitz_ae hk f).trans hfeq.symm))⟩
  rw [hmap_equiv]; constructor
  · intro ⟨hmap, hsurj⟩
    have hh'_ne : LinearMap.ker (toeplitz h' : HardySpace →ₗ[ℂ] HardySpace) ≠ ⊥ := by
      obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hg'_ne
      obtain ⟨f', hf', hfeq⟩ := hmap f hf; intro hbot
      have hf'0 : f' = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ hf')
      have htk0 : toeplitz k f = 0 := Subtype.ext <| Lp.ext <|
        (coe_toeplitz_ae hk f).trans (hf'0 ▸ hfeq.symm)
      have h1 : toeplitz (1 : LinfT) = ContinuousLinearMap.id ℂ HardySpace :=
        (hardyMultiplierHom_apply 1).symm.trans hardyMultiplierHom.map_one
      have hcomp := DFunLike.congr_fun
        (toeplitz_comp_of_analytic k_inv k ((mem_hardyMultiplierAlgebra_iff k).mp hk)) f
      rw [mul_comm, hkk, h1, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        htk0, map_zero] at hcomp
      exact hf0 hcomp.symm
    obtain ⟨hk_carl, hkinv_carl, p', q', hp', hq', hrel⟩ :=
      (Hardy.mul_ker_toeplitz_eq_iff_of_isOuterSmirnovRatio hg'_ne hh'_ne hk_smir).mp
        ⟨hmap, hsurj⟩
    refine ⟨(isHalfPlaneCarlesonMultiplierFor_iff_isCarlesonMultiplierFor _ _).mpr
        (hKθ_map ▸ isCarlesonMultiplierFor_congr_ae (cayleyLinfEquiv_symm_ae G) hk_carl),
      (isHalfPlaneCarlesonMultiplierFor_iff_isCarlesonMultiplierFor _ _).mpr
        (hker_h_map ▸ isCarlesonMultiplierFor_congr_ae
          ((cayleyLinfEquiv_symm_ae G).mono fun _ ht ↦ congrArg Inv.inv ht) hkinv_carl),
      cayleyHardyEquiv p', cayleyHardyEquiv q',
      isOuterHalfPlane_cayleyHardyEquiv_iff.mpr hp',
      isOuterHalfPlane_cayleyHardyEquiv_iff.mpr hq', ?_⟩
    have hrat := cayley_star_ratio_ae (cayleyHardyEquiv p') (cayleyHardyEquiv q')
    simp only [cayleyHardyEquiv.symm_apply_apply] at hrat
    refine ae_comp_cayleyBoundaryToReal_iff.mp ?_
    filter_upwards [hrel, cayleyLinfEquiv_symm_ae h, Lp.coeFn_star θ',
      cayleyLinfEquiv_symm_ae θ, cayleyLinfEquiv_symm_ae G, hrat]
      with t ht hh_ae hsθ hθ_ae hG_ae hr
    change h' t = g' t * _ * _ at ht
    rwa [hh_ae, show g' t = star (θ' t) from hsθ, hθ_ae, hG_ae, hr] at ht
  · rintro ⟨hG_carl, hGinv_carl, p, q, hp, hq, hrel_y⟩
    let p' : HardySpace := cayleyHardyEquiv.symm p
    let q' : HardySpace := cayleyHardyEquiv.symm q
    have hrel_t : ∀ᵐ t : UnitAddCircle ∂μT,
        h' t = g' t * (star (k t) / k t) * (star ((q' : L2T) t) / star ((p' : L2T) t)) := by
      filter_upwards [ae_comp_cayleyBoundaryToReal_iff.mpr hrel_y, cayleyLinfEquiv_symm_ae h,
        Lp.coeFn_star θ', cayleyLinfEquiv_symm_ae θ, cayleyLinfEquiv_symm_ae G,
        cayley_star_ratio_ae p q] with t hy hh_ae hsθ hθ_ae hG_ae hr
      change (cayleyLinfEquiv.symm h) t = (star θ') t * _ * _
      rw [hh_ae, hsθ, Pi.star_apply, hθ_ae, show k t = G (cayleyBoundaryToReal t) from hG_ae,
        hr, hy]
    have hh'_ne := ker_toeplitz_ne_bot_of_isUnit_multiplier hk hkk hg'_ne
      (isOuterHalfPlane_iff.mp hp) hrel_t
    refine (Hardy.mul_ker_toeplitz_eq_iff_of_isOuterSmirnovRatio hg'_ne hh'_ne hk_smir).mpr
      ⟨?_, ?_, p', q', isOuterHalfPlane_iff.mp hp, isOuterHalfPlane_iff.mp hq, hrel_t⟩
    · have hc := (isHalfPlaneCarlesonMultiplierFor_iff_isCarlesonMultiplierFor _ _).mp hG_carl
      rw [hKθ_map] at hc
      exact isCarlesonMultiplierFor_congr_ae (cayleyLinfEquiv_symm_ae G).symm hc
    · have hc := (isHalfPlaneCarlesonMultiplierFor_iff_isCarlesonMultiplierFor _ _).mp hGinv_carl
      rw [hker_h_map] at hc
      exact isCarlesonMultiplierFor_congr_ae
        ((cayleyLinfEquiv_symm_ae G).symm.mono fun _ ht ↦ congrArg Inv.inv ht) hc

/-- **Half-plane Crofoot theorem** for invertible $H^\infty(\mathbb{C}_+)$ multipliers. -/
theorem crofoot_halfPlaneModelSpace
    {θ ψ G : Lp ℂ ∞ (volume : Measure ℝ)}
    (hθ : IsHalfPlaneInnerMultiplier θ) (hψ : IsHalfPlaneInnerMultiplier ψ)
    (hθ_ne : halfPlaneModelSpace θ ≠ ⊥) (hG : G ∈ halfPlaneMultiplierAlgebra)
    (hG_unit : ∃ G_inv ∈ halfPlaneMultiplierAlgebra, G * G_inv = 1)
    (hmap : (halfPlaneModelSpace θ).map (halfPlaneToeplitz G).toLinearMap =
      halfPlaneModelSpace ψ) :
    ∃ θG ∈ halfPlaneMultiplierAlgebra, IsHalfPlaneInnerMultiplier θG ∧
      (∀ᵐ y : ℝ ∂volume, θG y = θ y * (G y / star (G y))) ∧
      halfPlaneModelSpace ψ = halfPlaneModelSpace θG := by
  rcases hG_unit with ⟨G_inv, _, hGG⟩
  let θ' : LinfT := cayleyLinfEquiv.symm θ
  let ψ' : LinfT := cayleyLinfEquiv.symm ψ
  let k : LinfT := cayleyLinfEquiv.symm G
  have hk : k ∈ hardyMultiplierAlgebra := (mem_halfPlaneMultiplierAlgebra_iff G).mp hG
  have hne_pull {b : LinfR} (hb : halfPlaneModelSpace b ≠ ⊥) :
      modelSpace (cayleyLinfEquiv.symm b) ≠ ⊥ := by
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb; intro hbot; apply hu0
    exact cayleyHardyEquiv.symm.injective (((Submodule.mem_bot ℂ).mp
      (hbot ▸ (mem_halfPlaneModelSpace_iff b u).mp hu)).trans (map_zero _).symm)
  have hψ_ne : halfPlaneModelSpace ψ ≠ ⊥ := by
    rw [← hmap]; obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hθ_ne
    intro hbot; apply hu0
    have hgu0 : halfPlaneToeplitz G u = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ ⟨u, hu, rfl⟩)
    have hcomp := DFunLike.congr_fun (halfPlaneToeplitz_comp_of_mem G_inv hG) u
    rw [mul_comm, hGG, halfPlaneToeplitz_one, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, hgu0, map_zero] at hcomp
    exact hcomp.symm
  have hmap_disk : (modelSpace θ').map (toeplitz k).toLinearMap = modelSpace ψ' := by
    apply Submodule.map_injective_of_injective cayleyHardyEquiv.injective
    have h1 : ((modelSpace θ').map (toeplitz k).toLinearMap).map cayleyHardyEquiv.toLinearMap =
        (halfPlaneModelSpace θ).map (halfPlaneToeplitz G).toLinearMap := by
      rw [halfPlaneModelSpace_eq_map, ← Submodule.map_comp, ← Submodule.map_comp]
      congr 1; ext f; simp [halfPlaneToeplitz_cayleyHardyEquiv, k]
    rw [h1, hmap, halfPlaneModelSpace_eq_map]
  obtain ⟨θk, hθk_ae, hθk_in, _, hK_eq⟩ :=
    Hardy.crofoot_modelSpace ((isHalfPlaneInnerMultiplier_iff θ).mp hθ)
      ((isHalfPlaneInnerMultiplier_iff ψ).mp hψ) (hne_pull hθ_ne) (hne_pull hψ_ne)
      (fun f hf ↦ ⟨toeplitz k f, hmap_disk ▸ ⟨f, hf, rfl⟩, coe_toeplitz_ae hk f⟩)
      (fun f' hf' ↦ let ⟨f, hf, hfe⟩ := hmap_disk.symm ▸ hf'; ⟨f, hf, hfe ▸ coe_toeplitz_ae hk f⟩)
  let θG : LinfR := cayleyLinfEquiv θk
  have hθG_in : IsHalfPlaneInnerMultiplier θG := by
    rw [isHalfPlaneInnerMultiplier_iff, cayleyLinfEquiv.symm_apply_apply]; exact hθk_in
  refine ⟨θG, ((isHalfPlaneInnerMultiplier_def θG).mp hθG_in).1, hθG_in, ?_, ?_⟩
  · filter_upwards [cayleyLinfEquiv_ae θk, ae_comp_cayleyRealToCircle_iff.mpr hθk_ae,
      ae_comp_cayleyRealToCircle_iff.mpr (cayleyLinfEquiv_symm_ae θ),
      ae_comp_cayleyRealToCircle_iff.mpr (cayleyLinfEquiv_symm_ae G)] with y h1 h2 h3 h4
    change (cayleyLinfEquiv θk) y = _; rw [h1, h2]
    change θ' (cayleyRealToCircle y) *
        (k (cayleyRealToCircle y) / star (k (cayleyRealToCircle y))) = _
    rw [h3, h4, cayleyBoundaryToReal_cayleyRealToCircle]
  · rw [halfPlaneModelSpace_eq_map ψ, halfPlaneModelSpace_eq_map θG,
      cayleyLinfEquiv.symm_apply_apply, hK_eq]

end HalfPlaneMultipliers

/-! ### Model-Space Properties and Boundedness Below of Boundary-Zero Multipliers -/

section ModelSpacePropertiesAndBoundaryZeros

/-- Co-analytic Toeplitz invariance $T_{\bar{\varphi}}(K_\theta) \subseteq K_\theta$. -/
theorem toeplitz_star_mapsTo_modelSpace
    {φ θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hφ : φ ∈ hardyMultiplierAlgebra) (hθ : IsInnerMultiplier θ) :
    Set.MapsTo (toeplitz (star φ)) (modelSpace θ) (modelSpace θ) := by
  rw [← adjoint_toeplitz]
  exact adjoint_toeplitz_mapsTo_modelSpace hφ hθ.mem_hardyMultiplierAlgebra

/-- Orthogonal decomposition $K_{\theta_1 \theta_2} = K_{\theta_1} \oplus^\perp T_{\theta_1}
K_{\theta_2}$ on `HardySpace`. -/
theorem modelSpace_mul_orth_decomp
    {θ₁ θ₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ₁ : IsInnerMultiplier θ₁) (hθ₂ : IsInnerMultiplier θ₂) :
    modelSpace (θ₁ * θ₂) =
        modelSpace θ₁ ⊔
          Submodule.map (toeplitz θ₁ : HardySpace →ₗ[ℂ] HardySpace) (modelSpace θ₂) ∧
      modelSpace θ₁ ⟂
        Submodule.map (toeplitz θ₁ : HardySpace →ₗ[ℂ] HardySpace) (modelSpace θ₂) :=
  ⟨Hardy.modelSpace_mul hθ₁ hθ₂, Hardy.orthogonal_modelSpace_map_toeplitz θ₁ θ₂⟩

/-- Orthogonal decomposition $K_{\theta_1 \theta_2} = K_{\theta_1} \oplus^\perp T_{\theta_1}
K_{\theta_2}$ on `HalfPlaneHardy`. -/
theorem halfPlaneModelSpace_mul
    {θ₁ θ₂ : Lp ℂ ∞ (volume : Measure ℝ)}
    (hθ₁ : IsHalfPlaneInnerMultiplier θ₁) (hθ₂ : IsHalfPlaneInnerMultiplier θ₂) :
    halfPlaneModelSpace (θ₁ * θ₂) =
        halfPlaneModelSpace θ₁ ⊔
          Submodule.map (halfPlaneToeplitz θ₁ : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy)
            (halfPlaneModelSpace θ₂) ∧
      halfPlaneModelSpace θ₁ ⟂
        Submodule.map (halfPlaneToeplitz θ₁ : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy)
          (halfPlaneModelSpace θ₂) := by
  refine ⟨?_, ?_⟩
  · rw [halfPlaneModelSpace_eq_map, cayleyLinfEquiv_symm_mul,
      Hardy.modelSpace_mul ((isHalfPlaneInnerMultiplier_iff θ₁).mp hθ₁)
        ((isHalfPlaneInnerMultiplier_iff θ₂).mp hθ₂),
      Submodule.map_sup, ← halfPlaneModelSpace_eq_map, halfPlaneModelSpace_eq_map θ₂,
      ← Submodule.map_comp, ← Submodule.map_comp]
    congr 2; ext f; simp [halfPlaneToeplitz_cayleyHardyEquiv]
  · rw [Submodule.isOrtho_iff_inner_eq]; rintro u hu _ ⟨v, _, rfl⟩
    rw [mem_halfPlaneModelSpace_iff, mem_modelSpace_iff] at hu
    have h0 := hu (cayleyHardyEquiv.symm v)
    rw [← cayleyHardyEquiv.inner_map_map, ← halfPlaneToeplitz_apply,
      cayleyHardyEquiv.apply_symm_apply] at h0
    exact inner_eq_zero_symm.mp h0

/-- Boundary conjugation characterization $f \in K_\theta \iff \exists g \in H^2(\mathbb{T}),\;
f = \overline{g z}\,\theta$ a.e. on $\mathbb{T}$. -/
theorem mem_modelSpace_iff_exists_ae_eq_conj_mul_inner
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) (f : HardySpace) :
    f ∈ modelSpace θ ↔
      ∃ g : HardySpace, ∀ᵐ t ∂AddCircle.haarAddCircle,
        (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
          star ((g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t * (AddCircle.toCircle t : ℂ)) *
            θ t := by
  constructor
  · intro hf
    refine ⟨(modelSpaceConjugation hθ ⟨f, hf⟩ : HardySpace), ?_⟩
    have hinv := modelSpaceConjugation_modelSpaceConjugation hθ ⟨f, hf⟩
    filter_upwards [coeFn_modelSpaceConjugation_apply hθ (modelSpaceConjugation hθ ⟨f, hf⟩)]
      with t ht
    rw [hinv] at ht; simpa [RCLike.star_def, mul_comm, mul_left_comm] using ht
  · rintro ⟨g, hae⟩
    rw [mem_modelSpace_iff_toeplitz_star_eq_zero, toeplitz_apply_eq_zero_iff,
      mem_hardySubmodule_orthogonal_iff_exists_hardySpace]
    refine ⟨g, Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (star θ) (f : L2T), Lp.coeFn_star θ,
      coeFn_fourierLp_smul (-1) (star (g : L2T)), Lp.coeFn_star (g : L2T),
      hae, hθ.ae_norm_eq_one] with t h1 h2 h3 h4 hft hθ1
    have hto : star (AddCircle.toCircle t : ℂ) = fourier (T := 1) (-1) t := by
      rw [show (AddCircle.toCircle t : ℂ) = fourier (T := 1) 1 t by rw [fourier_apply, one_zsmul],
        RCLike.star_def, fourier_neg]
    rw [h1, Pi.smul_apply', h2, Pi.star_apply, smul_eq_mul, hft, h3, h4, Pi.star_apply, star_mul,
      hto]
    linear_combination (fourier (T := 1) (-1) t * star ((g : L2T) t)) *
      star_mul_eq_one_of_norm_eq_one hθ1

/-- Symmetry of $f = \overline{g z}\,\theta$: implies $g = \overline{f z}\,\theta$ a.e. and
$f, g \in K_\theta$. -/
theorem ae_eq_conj_mul_inner_symm_and_mem_modelSpace
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) {f g : HardySpace}
    (hfg : ∀ᵐ t ∂AddCircle.haarAddCircle,
      (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
        star ((g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t * (AddCircle.toCircle t : ℂ)) *
          θ t) :
    (∀ᵐ t ∂AddCircle.haarAddCircle,
      (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
        star ((f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t * (AddCircle.toCircle t : ℂ)) *
          θ t) ∧ f ∈ modelSpace θ ∧ g ∈ modelSpace θ := by
  have hgf : ∀ᵐ t ∂μT, (g : L2T) t = star ((f : L2T) t * (AddCircle.toCircle t : ℂ)) * θ t := by
    filter_upwards [hfg, hθ.ae_norm_eq_one] with t ht hθ1
    have hθ_mul : star (θ t) * θ t = 1 := star_mul_eq_one_of_norm_eq_one hθ1
    have hzt : (AddCircle.toCircle t : ℂ) * star (AddCircle.toCircle t : ℂ) = 1 :=
      mul_star_eq_one_of_norm_eq_one (Circle.norm_coe _)
    rw [ht]; simp only [star_mul, star_star]
    linear_combination -((g : L2T) t * hzt) -
      ((g : L2T) t * (AddCircle.toCircle t : ℂ) * star (AddCircle.toCircle t : ℂ)) * hθ_mul
  exact ⟨hgf, (mem_modelSpace_iff_exists_ae_eq_conj_mul_inner hθ f).mpr ⟨g, hfg⟩,
    (mem_modelSpace_iff_exists_ae_eq_conj_mul_inner hθ g).mpr ⟨f, hgf⟩⟩

private lemma ae_norm_le_of_mem_halfPlaneModelSpace_exp {δ : ℝ} (hδ : 0 < δ) :
    ∀ g ∈ halfPlaneModelSpace (halfPlaneExpInner δ), ∀ᵐ y : ℝ ∂volume,
      ‖(g : Lp ℂ 2 (volume : Measure ℝ)) y‖ ≤ Real.sqrt (δ / (2 * Real.pi)) * ‖g‖ := by
  let μHalf : Measure ℝ := Measure.restrict volume (Ioi (0 : ℝ))
  let δnn : ℝ≥0 := ⟨δ, hδ.le⟩
  have hδnn_coe : (δnn : ℝ) = δ := rfl
  intro g hg
  let f : HalfLineL2 := halfLineLaplace.symm g
  have hgf : halfLineLaplace f = g := halfLineLaplace.apply_symm_apply g
  have hadj_zero : (halfLineShift δnn).adjoint f = 0 := ext_inner_left ℂ fun h ↦ by
    rw [inner_zero_right, ContinuousLinearMap.adjoint_inner_right]
    have horth : ⟪halfPlaneToeplitz (halfPlaneExpInner δ) (halfLineLaplace h), g⟫_ℂ = 0 := by
      rw [halfPlaneModelSpace_def, Submodule.mem_orthogonal] at hg
      exact hg _ ⟨halfLineLaplace h, rfl⟩
    rw [← hδnn_coe, ← halfPlaneMul_def, ← halfLineLaplace_halfLineShift, ← hgf,
      inner_halfLineLaplace] at horth
    exact (mul_eq_zero.mp horth).resolve_left
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hf_supp : ∀ᵐ t : ℝ ∂μHalf, δ < t → (f : ℝ → ℂ) t = 0 := by
    have hae0 : ∀ᵐ ζ : ℝ ∂μHalf, (f : ℝ → ℂ) (ζ + δ) = 0 := by
      filter_upwards [ae_adjoint_halfLineShift δnn f,
        hadj_zero ▸ Lp.coeFn_zero ℂ 2 μHalf] with ζ h1 h2
      simpa [hδnn_coe, h2] using h1.symm
    have hae1 := (ae_restrict_iff' measurableSet_Ioi).mp hae0
    refine ae_restrict_of_ae ?_
    filter_upwards [(measurePreserving_add_right volume (-δ)).quasiMeasurePreserving.ae hae1]
      with t ht hδt
    simpa [sub_eq_add_neg] using ht (by linarith : 0 < t + -δ)
  have hμ_Iic : μHalf (Iic δ) = ENNReal.ofReal δ := by
    rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Real.volume_Ioc, sub_zero]
  have hχ_mem : MemLp ((Iic δ).indicator (fun _ : ℝ ↦ (1 : ℝ))) 2 μHalf :=
    memLp_indicator_const 2 measurableSet_Iic.nullMeasurableSet 1
      (Or.inr (by rw [hμ_Iic]; exact ENNReal.ofReal_ne_top))
  let χ : Lp ℝ 2 μHalf := hχ_mem.toLp _
  let u : Lp ℝ 2 μHalf := (Lp.memLp f).norm.toLp (fun t ↦ ‖(f : ℝ → ℂ) t‖)
  have hχ_norm : ‖χ‖ = Real.sqrt δ := by
    rw [← Real.sqrt_sq (norm_nonneg χ), ← Lp.integral_norm_sq_eq_norm_sq]
    have hae : (fun t ↦ ‖χ t‖ ^ 2) =ᵐ[μHalf] (Iic δ).indicator (fun _ ↦ (1 : ℝ)) :=
      hχ_mem.coeFn_toLp.mono fun t ht ↦ by
        dsimp only [χ]; rw [ht]; by_cases h : t ∈ Iic δ <;> simp [h]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Iic, setIntegral_const,
      smul_eq_mul, mul_one, Measure.real, hμ_Iic, ENNReal.toReal_ofReal hδ.le]
  have hu_norm : ‖u‖ = ‖f‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm (f : ℝ → ℂ) (Lp.aestronglyMeasurable f)]
  have hprod_ae : (fun t : ℝ ↦ ‖(f : ℝ → ℂ) t‖) =ᵐ[μHalf] fun t ↦ χ t * u t := by
    filter_upwards [hχ_mem.coeFn_toLp, (Lp.memLp f).norm.coeFn_toLp, hf_supp] with t h1 h2 hs
    rw [h1, h2]
    by_cases ht : t ≤ δ
    · rw [indicator_of_mem ht, one_mul]
    · rw [indicator_of_notMem ht, zero_mul, hs (lt_of_not_ge ht), norm_zero]
  have hf_norm_int : Integrable (fun t : ℝ ↦ ‖(f : ℝ → ℂ) t‖) μHalf :=
    (L2.integrable_inner (𝕜 := ℝ) χ u).congr
      (hprod_ae.symm.mono fun _ ht ↦ by simpa [RCLike.inner_apply, mul_comm] using ht)
  have hf_l1_le : ∫ t : ℝ in Ioi 0, ‖(f : ℝ → ℂ) t‖ ≤ Real.sqrt δ * ‖f‖ := by
    calc ∫ t : ℝ in Ioi 0, ‖(f : ℝ → ℂ) t‖
        = ∫ t : ℝ, χ t * u t ∂μHalf := integral_congr_ae hprod_ae
      _ = ⟪χ, u⟫_ℝ := by
          rw [L2.inner_def]; refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
          simp [RCLike.inner_apply, mul_comm]
      _ ≤ ‖χ‖ * ‖u‖ := real_inner_le_norm χ u
      _ = Real.sqrt δ * ‖f‖ := by rw [hχ_norm, hu_norm]
  let b : ℝ → ℂ := fun y ↦ ∫ t : ℝ in Ioi 0,
    Complex.exp (-(Complex.I * (y : ℂ)) * (t : ℂ)) * (f : ℝ → ℂ) t
  have hlim (y : ℝ) : Tendsto g.halfPlaneFunction
      (𝓝[Complex.openRightHalfPlane] (Complex.I * (y : ℂ))) (𝓝 (b y)) := by
    have heq : g.halfPlaneFunction =ᶠ[𝓝[Complex.openRightHalfPlane] (Complex.I * (y : ℂ))]
        fun s : ℂ ↦ ∫ t : ℝ in Ioi 0, Complex.exp (-s * (t : ℂ)) * (f : ℝ → ℂ) t := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [← hgf, halfPlaneFunction_halfLineLaplace f (Complex.mem_openRightHalfPlane_iff.mp hs)]
    rw [tendsto_congr' heq]
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖(f : ℝ → ℂ) t‖) ?_ ?_
      hf_norm_int ?_
    · filter_upwards [self_mem_nhdsWithin] with s _
      exact (Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable f)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs_pos : 0 < s.re := Complex.mem_openRightHalfPlane_iff.mp hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [norm_mul, Complex.norm_exp, show (-s * (t : ℂ)).re = -(s.re * t) by simp]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
    · filter_upwards with t
      exact (((Complex.continuous_exp.comp
        (continuous_neg.mul_const (t : ℂ))).tendsto (Complex.I * (y : ℂ))).mul_const
        ((f : ℝ → ℂ) t)).mono_left nhdsWithin_le_nhds
  have hnorm_g : ‖g‖ = Real.sqrt (2 * Real.pi) * ‖f‖ := by rw [← hgf, norm_halfLineLaplace]
  filter_upwards [g.ae_eq_of_tendsto_halfPlaneFunction (Eventually.of_forall hlim)] with y hy
  rw [hy]
  calc ‖b y‖
      ≤ ∫ t : ℝ in Ioi 0, ‖Complex.exp (-(Complex.I * (y : ℂ)) * (t : ℂ)) * (f : ℝ → ℂ) t‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t : ℝ in Ioi 0, ‖(f : ℝ → ℂ) t‖ := integral_congr_ae (Eventually.of_forall fun t ↦ by
        dsimp only
        rw [norm_mul, Complex.norm_exp,
          show (-(Complex.I * (y : ℂ)) * (t : ℂ)).re = 0 by simp, Real.exp_zero, one_mul])
    _ ≤ Real.sqrt δ * ‖f‖ := hf_l1_le
    _ = Real.sqrt (δ / (2 * Real.pi)) * ‖g‖ := by
        have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
        rw [hnorm_g, Real.sqrt_div hδ.le]; field_simp [h2pi]

private lemma ae_norm_le_of_mem_halfPlaneModelSpace_cayleyInner :
    ∀ g ∈ halfPlaneModelSpace halfPlaneCayleyInner,
      ∀ᵐ y : ℝ ∂volume, ‖(g : Lp ℂ 2 (volume : Measure ℝ)) y‖ ≤ (Real.sqrt Real.pi)⁻¹ * ‖g‖ := by
  intro g hg
  let h : HardySpace := cayleyHardyEquiv.symm g
  have hh_mem : h ∈ modelSpace (fourierLp (T := 1) ∞ 1) := by
    have hm := (mem_halfPlaneModelSpace_iff halfPlaneCayleyInner g).mp hg
    rwa [cayleyLinfEquiv_symm_halfPlaneCayleyInner] at hm
  have hadj0 : ContinuousLinearMap.adjoint hardyShift h = 0 := ext_inner_left ℂ fun u ↦ by
    rw [inner_zero_right, ContinuousLinearMap.adjoint_inner_right, hardyShift_def]
    exact (mem_modelSpace_iff _ h).mp hh_mem u
  have hh_eq : h = h.diskFunction 0 • hardyBasis 0 := by
    have hdec := eq_smul_add_hardyShift h
    rwa [hadj0, ContinuousLinearMap.map_zero, add_zero] at hdec
  let c : ℂ := h.diskFunction 0 * ((Real.sqrt Real.pi : ℂ))⁻¹
  have hg_eq : g = c • halfPlaneRationalPower 0 := by
    apply cayleyHardyEquiv.symm.injective
    rw [map_smul, cayleyHardyEquiv_symm_halfPlaneRationalPower_zero, smul_smul]
    change h = _; rw [hh_eq]; congr 1; dsimp only [c]
    rw [mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'), mul_one]
  have hc_norm : ‖c‖ = (Real.sqrt Real.pi)⁻¹ * ‖g‖ := by
    have hgn : ‖g‖ = ‖c‖ * Real.sqrt Real.pi := by
      rw [hg_eq, norm_smul, ← Real.sqrt_sq (norm_nonneg (halfPlaneRationalPower 0)),
        norm_halfPlaneRationalPower_zero_sq]
    rw [hgn, mul_comm ‖c‖, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr Real.pi_pos).ne']
  filter_upwards [Lp.coeFn_smul c (halfPlaneRationalPower 0 : L2R),
    ae_halfPlaneRationalPower 0] with y hsm hr0
  rw [hg_eq, Submodule.coe_smul, hsm, Pi.smul_apply, smul_eq_mul, hr0, zero_add, pow_one,
    norm_mul, hc_norm, norm_div, norm_one]
  have hden : 1 ≤ ‖(1 : ℂ) + Complex.I * (y : ℂ)‖ := by
    have hsq : 1 ≤ ‖(1 : ℂ) + Complex.I * (y : ℂ)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; linarith [mul_self_nonneg y]
    nlinarith [norm_nonneg ((1 : ℂ) + Complex.I * (y : ℂ))]
  rw [← hg_eq]
  exact mul_le_of_le_one_right
    (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg Real.pi)) (norm_nonneg g))
    (div_le_one_of_le₀ hden (norm_nonneg ((1 : ℂ) + Complex.I * (y : ℂ))))

private lemma isHalfPlaneInnerMultiplier_pow {b : LinfR} (hb : IsHalfPlaneInnerMultiplier b) :
    ∀ r : ℕ, IsHalfPlaneInnerMultiplier (b ^ r)
  | 0 => by
      rw [pow_zero, isHalfPlaneInnerMultiplier_iff, cayleyLinfEquiv_symm_one,
        isInnerMultiplier_iff]
      exact ⟨one_mem _, (Lp.coeFn_one (E := ℂ) (μ := μT)).mono fun _ ht ↦ by rw [ht]; simp⟩
  | r + 1 => by
      rw [pow_succ', isHalfPlaneInnerMultiplier_iff, cayleyLinfEquiv_symm_mul]
      exact ((isHalfPlaneInnerMultiplier_iff b).mp hb).mul
        ((isHalfPlaneInnerMultiplier_iff (b ^ r)).mp (isHalfPlaneInnerMultiplier_pow hb r))

/-- **Essential boundedness on $K_{\theta_{r,\delta}}$.** Every function in
$K_{\mathrm{halfPlaneCayleyInner}^r \cdot \mathrm{halfPlaneExpInner}\,\delta}$ ($\delta > 0$)
satisfies an $L^\infty$-by-$L^2$ bound with a uniform constant $M > 0$. -/
theorem exists_ae_norm_le_of_mem_halfPlaneModelSpace_cayley_pow_mul_exp
    (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧
      ∀ g ∈ halfPlaneModelSpace (halfPlaneCayleyInner ^ r * halfPlaneExpInner δ),
        ∀ᵐ y : ℝ ∂volume, ‖(g : Lp ℂ 2 (volume : Measure ℝ)) y‖ ≤ M * ‖g‖ := by
  induction r with
  | zero =>
      rw [pow_zero, one_mul]
      exact ⟨Real.sqrt (δ / (2 * Real.pi)), by positivity,
        ae_norm_le_of_mem_halfPlaneModelSpace_exp hδ⟩
  | succ r ih =>
      rcases ih with ⟨M, hM_pos, hM⟩
      let c₀ : ℝ := (Real.sqrt Real.pi)⁻¹
      have hc₀_pos : 0 < c₀ := by positivity
      refine ⟨c₀ + M, by positivity, fun g hg ↦ ?_⟩
      have hθr : IsHalfPlaneInnerMultiplier (halfPlaneCayleyInner ^ r * halfPlaneExpInner δ) := by
        rw [isHalfPlaneInnerMultiplier_iff, cayleyLinfEquiv_symm_mul]
        exact ((isHalfPlaneInnerMultiplier_iff _).mp
          (isHalfPlaneInnerMultiplier_pow isHalfPlaneInnerMultiplier_halfPlaneCayleyInner r)).mul
          ((isHalfPlaneInnerMultiplier_iff _).mp (isHalfPlaneInnerMultiplier_halfPlaneExpInner
            hδ.le))
      rw [pow_succ', mul_assoc] at hg
      obtain ⟨hdecomp, horth⟩ :=
        halfPlaneModelSpace_mul isHalfPlaneInnerMultiplier_halfPlaneCayleyInner hθr
      rw [hdecomp] at hg
      rcases Submodule.mem_sup.mp hg with ⟨g₁, hg₁, _, ⟨g₂, hg₂, rfl⟩, rfl⟩
      have hin0 : ⟪g₁, halfPlaneToeplitz halfPlaneCayleyInner g₂⟫_ℂ = 0 :=
        (Submodule.isOrtho_iff_inner_eq.mp horth) g₁ hg₁ _ ⟨g₂, hg₂, rfl⟩
      have hpyth : ‖g₁ + halfPlaneToeplitz halfPlaneCayleyInner g₂‖ ^ 2 =
          ‖g₁‖ ^ 2 + ‖g₂‖ ^ 2 := by
        have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero g₁
          (halfPlaneToeplitz halfPlaneCayleyInner g₂) hin0
        have hiso := (isometry_halfPlaneToeplitz_of_isHalfPlaneInnerMultiplier
          isHalfPlaneInnerMultiplier_halfPlaneCayleyInner).norm_map_of_map_zero (map_zero _) g₂
        simp only [← sq] at h1; rw [h1, hiso]
      have hg₁_le : ‖g₁‖ ≤ ‖g₁ + halfPlaneToeplitz halfPlaneCayleyInner g₂‖ := by
        nlinarith [sq_nonneg ‖g₂‖, norm_nonneg g₁,
          norm_nonneg (g₁ + halfPlaneToeplitz halfPlaneCayleyInner g₂)]
      have hg₂_le : ‖g₂‖ ≤ ‖g₁ + halfPlaneToeplitz halfPlaneCayleyInner g₂‖ := by
        nlinarith [sq_nonneg ‖g₁‖, norm_nonneg g₂,
          norm_nonneg (g₁ + halfPlaneToeplitz halfPlaneCayleyInner g₂)]
      have hcay := isHalfPlaneInnerMultiplier_halfPlaneCayleyInner
      filter_upwards [Lp.coeFn_add (g₁ : L2R) (halfPlaneToeplitz halfPlaneCayleyInner g₂ : L2R),
        coe_halfPlaneToeplitz_of_mem ((isHalfPlaneInnerMultiplier_def _).mp hcay).1 g₂ ▸
          Lp.multiplicationOperator_ae halfPlaneCayleyInner (g₂ : L2R),
        ((isHalfPlaneInnerMultiplier_def _).mp hcay).2,
        ae_norm_le_of_mem_halfPlaneModelSpace_cayleyInner g₁ hg₁,
        hM g₂ hg₂] with y hadd hmul hnorm1 hb1 hb2
      change ‖((g₁ : L2R) + (halfPlaneToeplitz halfPlaneCayleyInner g₂ : L2R)) y‖ ≤ _
      rw [hadd, Pi.add_apply]
      have htg₂ : ‖(halfPlaneToeplitz halfPlaneCayleyInner g₂ : L2R) y‖ = ‖(g₂ : L2R) y‖ := by
        rw [coe_halfPlaneToeplitz_of_mem ((isHalfPlaneInnerMultiplier_def _).mp hcay).1 g₂]
          at hmul ⊢
        rw [hmul, smul_eq_mul, norm_mul, hnorm1, one_mul]
      calc ‖(g₁ : L2R) y + (halfPlaneToeplitz halfPlaneCayleyInner g₂ : L2R) y‖
          ≤ ‖(g₁ : L2R) y‖ + ‖(halfPlaneToeplitz halfPlaneCayleyInner g₂ : L2R) y‖ :=
            norm_add_le _ _
        _ = ‖(g₁ : L2R) y‖ + ‖(g₂ : L2R) y‖ := by rw [htg₂]
        _ ≤ c₀ * ‖g₁‖ + M * ‖g₂‖ := add_le_add hb1 hb2
        _ ≤ (c₀ + M) * ‖g₁ + halfPlaneToeplitz halfPlaneCayleyInner g₂‖ := by
            nlinarith [hc₀_pos, hM_pos]

/-- The elementary imaginary-axis zero factor $s \mapsto \frac{s - i \eta}{1 + s}$ in
$H^\infty(\mathbb{C}_+) \subseteq L^\infty(\mathbb{R})$. -/
def halfPlaneImagZeroFactor (η : ℝ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (((1 - Complex.I * (η : ℂ)) / 2) : ℂ) • (1 : Lp ℂ ∞ (volume : Measure ℝ)) -
    (((1 + Complex.I * (η : ℂ)) / 2) : ℂ) • halfPlaneCayleyInner

/-- Definitional formula for `halfPlaneImagZeroFactor`. -/
theorem halfPlaneImagZeroFactor_def (η : ℝ) :
    halfPlaneImagZeroFactor η =
      (((1 - Complex.I * (η : ℂ)) / 2) : ℂ) • (1 : Lp ℂ ∞ (volume : Measure ℝ)) -
        (((1 + Complex.I * (η : ℂ)) / 2) : ℂ) • halfPlaneCayleyInner := by rfl

/-- Every `halfPlaneImagZeroFactor η` belongs to `Hardy.halfPlaneMultiplierAlgebra`. -/
theorem halfPlaneImagZeroFactor_mem_halfPlaneMultiplierAlgebra (η : ℝ) :
    halfPlaneImagZeroFactor η ∈ halfPlaneMultiplierAlgebra :=
  sub_mem (Subalgebra.smul_mem _ (one_mem _) _)
    (Subalgebra.smul_mem _
      ((isHalfPlaneInnerMultiplier_def _).mp isHalfPlaneInnerMultiplier_halfPlaneCayleyInner).1 _)

/-- Almost-everywhere boundary formula for `halfPlaneImagZeroFactor η` on $\mathbb{R}$. -/
theorem ae_halfPlaneImagZeroFactor (η : ℝ) :
    (halfPlaneImagZeroFactor η : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ (Complex.I * (y : ℂ) - Complex.I * (η : ℂ)) / (1 + Complex.I * (y : ℂ)) := by
  let a₁ : ℂ := (1 - Complex.I * (η : ℂ)) / 2
  let a₂ : ℂ := (1 + Complex.I * (η : ℂ)) / 2
  filter_upwards [Lp.coeFn_sub (a₁ • (1 : LinfR)) (a₂ • halfPlaneCayleyInner),
    Lp.coeFn_smul a₁ (1 : LinfR), Lp.coeFn_one (E := ℂ) (μ := volume),
    Lp.coeFn_smul a₂ halfPlaneCayleyInner, ae_halfPlaneCayleyInner] with y hsub hs1 h1 hs2 hc
  rw [halfPlaneImagZeroFactor_def]
  change (a₁ • (1 : LinfR) - a₂ • halfPlaneCayleyInner) y = _
  rw [hsub, Pi.sub_apply, hs1, Pi.smul_apply, h1, Pi.one_apply, hs2, Pi.smul_apply, hc,
    smul_eq_mul, smul_eq_mul, mul_one]
  dsimp only [a₁, a₂]; field_simp [one_add_I_mul_ne_zero y]; ring

/-- Interior right-half-plane formula for `halfPlaneToeplitz (halfPlaneImagZeroFactor η)`. -/
theorem halfPlaneFunction_halfPlaneToeplitz_halfPlaneImagZeroFactor (η : ℝ) (g : HalfPlaneHardy)
    {s : ℂ} (hs : 0 < s.re) :
    (halfPlaneToeplitz (halfPlaneImagZeroFactor η) g).halfPlaneFunction s =
      ((s - Complex.I * (η : ℂ)) / (1 + s)) * g.halfPlaneFunction s := by
  let a₁ : ℂ := (1 - Complex.I * (η : ℂ)) / 2
  let a₂ : ℂ := (1 + Complex.I * (η : ℂ)) / 2
  have hlin : halfPlaneToeplitz (halfPlaneImagZeroFactor η) g =
      a₁ • g - a₂ • halfPlaneToeplitz halfPlaneCayleyInner g := by
    rw [halfPlaneImagZeroFactor_def, halfPlaneToeplitz_apply, map_sub, map_smul, map_smul,
      cayleyLinfEquiv_symm_one, map_sub, map_smul, map_smul,
      show toeplitz (1 : LinfT) = ContinuousLinearMap.id ℂ HardySpace from
        (hardyMultiplierHom_apply 1).symm.trans hardyMultiplierHom.map_one]
    simp [halfPlaneToeplitz_apply, a₁, a₂]
  rw [hlin, HalfPlaneHardy.halfPlaneFunction_sub (g₁ := a₁ • g)
      (g₂ := a₂ • halfPlaneToeplitz halfPlaneCayleyInner g) hs,
    HalfPlaneHardy.halfPlaneFunction_smul, HalfPlaneHardy.halfPlaneFunction_smul,
    halfPlaneFunction_halfPlaneToeplitz_halfPlaneCayleyInner g hs]
  dsimp only [a₁, a₂]; field_simp [one_add_ne_zero_of_re_pos hs]; ring

/-- Pullback of `halfPlaneImagZeroFactor η` under `cayleyLinfEquiv.symm`. -/
theorem cayleyLinfEquiv_symm_halfPlaneImagZeroFactor (η : ℝ) :
    cayleyLinfEquiv.symm (halfPlaneImagZeroFactor η) =
      (((1 - Complex.I * (η : ℂ)) / 2) : ℂ) • (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) -
        (((1 + Complex.I * (η : ℂ)) / 2) : ℂ) • fourierLp (T := 1) ∞ 1 := by
  rw [halfPlaneImagZeroFactor_def, map_sub, map_smul, map_smul, cayleyLinfEquiv_symm_one,
    cayleyLinfEquiv_symm_halfPlaneCayleyInner]

/-- **Lower-boundedness of `halfPlaneImagZeroFactor η` on $L^\infty$-controlled subspaces.** -/
theorem exists_norm_le_halfPlaneToeplitz_halfPlaneImagZeroFactor
    (η : ℝ) {X : Submodule ℂ HalfPlaneHardy} {M : ℝ} (hM : 0 < M)
    (hbd : ∀ g ∈ X, ∀ᵐ ξ : ℝ ∂volume, ‖(g : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ≤ M * ‖g‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ g ∈ X, c * ‖g‖ ≤ ‖halfPlaneToeplitz (halfPlaneImagZeroFactor η) g‖ := by
  let A : ℝ := (4 * M ^ 2)⁻¹
  have hA_pos : 0 < A := by positivity
  let κ : ℝ := A ^ 2 / (1 + 2 * A ^ 2 + 2 * η ^ 2)
  have hκ_pos : 0 < κ := by positivity
  refine ⟨Real.sqrt (κ / 2), by positivity, fun g hg ↦ ?_⟩
  let S : Set ℝ := Ioo (η - A) (η + A)
  have hg_int : Integrable (fun ξ : ℝ ↦ ‖(g : L2R) ξ‖ ^ 2) volume :=
    (Lp.memLp (g : L2R)).integrable_norm_pow two_ne_zero
  have hS_vol : volume.real S = 2 * A := by
    rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
  have hS_int : ∫ ξ in S, ‖(g : L2R) ξ‖ ^ 2 ≤ (1 / 2) * ‖g‖ ^ 2 := by
    have hle : ∀ᵐ ξ : ℝ ∂(volume.restrict S), ‖(g : L2R) ξ‖ ^ 2 ≤ M ^ 2 * ‖g‖ ^ 2 := by
      filter_upwards [ae_restrict_of_ae (hbd g hg)] with ξ hξ
      exact (pow_le_pow_left₀ (norm_nonneg _) hξ 2).trans_eq (mul_pow _ _ 2)
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ M ^ 2 * ‖g‖ ^ 2) S volume :=
      integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    calc ∫ ξ in S, ‖(g : L2R) ξ‖ ^ 2
        ≤ ∫ _ in S, (M ^ 2 * ‖g‖ ^ 2) := integral_mono_ae hg_int.integrableOn hconst_int hle
      _ = volume.real S * (M ^ 2 * ‖g‖ ^ 2) := by rw [setIntegral_const, smul_eq_mul]
      _ = (1 / 2) * ‖g‖ ^ 2 := by rw [hS_vol]; dsimp only [A]; field_simp [hM.ne']; ring
  have hSc_int : (1 / 2) * ‖g‖ ^ 2 ≤ ∫ ξ in Sᶜ, ‖(g : L2R) ξ‖ ^ 2 := by
    have hsum := integral_add_compl (s := S) measurableSet_Ioo hg_int
    rw [Lp.integral_norm_sq_eq_norm_sq, Submodule.norm_coe] at hsum; linarith
  let tg : HalfPlaneHardy := halfPlaneToeplitz (halfPlaneImagZeroFactor η) g
  have htg_int : Integrable (fun ξ : ℝ ↦ ‖(tg : L2R) ξ‖ ^ 2) volume :=
    (Lp.memLp (tg : L2R)).integrable_norm_pow two_ne_zero
  have hpt_Sc : ∀ᵐ ξ : ℝ ∂(volume.restrict Sᶜ), κ * ‖(g : L2R) ξ‖ ^ 2 ≤ ‖(tg : L2R) ξ‖ ^ 2 := by
    have htg_ae : ((tg : L2R) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ halfPlaneImagZeroFactor η ξ * (g : L2R) ξ := by
      rw [coe_halfPlaneToeplitz_of_mem (halfPlaneImagZeroFactor_mem_halfPlaneMultiplierAlgebra η)]
      exact (Lp.multiplicationOperator_ae _ (g : L2R)).mono fun _ ht ↦ ht.trans (smul_eq_mul _ _)
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := η - A) (b := η + A)).compl,
      ae_restrict_of_ae htg_ae, ae_restrict_of_ae (ae_halfPlaneImagZeroFactor η)]
      with ξ hξ_compl h1 h2
    have hA_sq : A ^ 2 ≤ (ξ - η) ^ 2 := by
      simp only [S, mem_compl_iff, mem_Ioo, not_and_or, not_lt] at hξ_compl
      rcases hξ_compl with hle | hge
      · exact (pow_le_pow_left₀ hA_pos.le (by linarith : A ≤ η - ξ) 2).trans_eq (by ring)
      · exact pow_le_pow_left₀ hA_pos.le (by linarith : A ≤ ξ - η) 2
    have hrat : κ ≤ (ξ - η) ^ 2 / (1 + ξ ^ 2) := by
      dsimp only [κ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (ξ - 2 * η), sq_nonneg η]
    have hfac_sq : ‖(Complex.I * (ξ : ℂ) - Complex.I * (η : ℂ)) / (1 + Complex.I * (ξ : ℂ))‖ ^ 2 =
        (ξ - η) ^ 2 / (1 + ξ ^ 2) := by
      rw [norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        show Complex.I * (ξ : ℂ) - Complex.I * (η : ℂ) = Complex.I * ((ξ - η : ℝ) : ℂ) by
          push_cast; ring,
        map_mul, Complex.normSq_I, one_mul, Complex.normSq_ofReal, Complex.normSq_apply]
      simp; ring
    rw [h1, h2, norm_mul, mul_pow, hfac_sq]
    exact mul_le_mul_of_nonneg_right hrat (sq_nonneg _)
  have hnorm_sq : (κ / 2) * ‖g‖ ^ 2 ≤ ‖tg‖ ^ 2 := by
    calc (κ / 2) * ‖g‖ ^ 2 = κ * ((1 / 2) * ‖g‖ ^ 2) := by ring
      _ ≤ κ * ∫ ξ in Sᶜ, ‖(g : L2R) ξ‖ ^ 2 := mul_le_mul_of_nonneg_left hSc_int hκ_pos.le
      _ = ∫ ξ in Sᶜ, κ * ‖(g : L2R) ξ‖ ^ 2 := (integral_const_mul _ _).symm
      _ ≤ ∫ ξ in Sᶜ, ‖(tg : L2R) ξ‖ ^ 2 :=
          integral_mono_ae (hg_int.integrableOn.const_mul κ) htg_int.integrableOn hpt_Sc
      _ ≤ ∫ ξ : ℝ, ‖(tg : L2R) ξ‖ ^ 2 :=
          setIntegral_le_integral htg_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      _ = ‖tg‖ ^ 2 := by rw [Lp.integral_norm_sq_eq_norm_sq, Submodule.norm_coe]
  rw [← Real.sqrt_sq (norm_nonneg tg), ← Real.sqrt_sq (norm_nonneg g),
    ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt hnorm_sq

/-- **Preservation of essential boundedness under `halfPlaneImagZeroFactor η`.** -/
theorem exists_ae_norm_le_map_halfPlaneToeplitz_halfPlaneImagZeroFactor
    (η : ℝ) {X : Submodule ℂ HalfPlaneHardy} {M : ℝ} (hM : 0 < M)
    (hbd : ∀ g ∈ X, ∀ᵐ ξ : ℝ ∂volume, ‖(g : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ≤ M * ‖g‖) :
    ∃ M' : ℝ, 0 < M' ∧
      ∀ h ∈ X.map (halfPlaneToeplitz (halfPlaneImagZeroFactor η)).toLinearMap,
        ∀ᵐ ξ : ℝ ∂volume, ‖(h : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ≤ M' * ‖h‖ := by
  obtain ⟨c, hc_pos, hlow⟩ := exists_norm_le_halfPlaneToeplitz_halfPlaneImagZeroFactor η hM hbd
  let F := halfPlaneImagZeroFactor η
  let M' : ℝ := max 1 (‖F‖ * M / c)
  refine ⟨M', lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  rintro _ ⟨g, hgX, rfl⟩
  have hgae : ((halfPlaneToeplitz F g : L2R) : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ F ξ * (g : L2R) ξ := by
    rw [coe_halfPlaneToeplitz_of_mem (halfPlaneImagZeroFactor_mem_halfPlaneMultiplierAlgebra η)]
    exact (Lp.multiplicationOperator_ae F (g : L2R)).mono fun _ ht ↦ ht.trans (smul_eq_mul _ _)
  have hgn : ‖g‖ ≤ ‖halfPlaneToeplitz F g‖ / c :=
    (le_div_iff₀ hc_pos).mpr (by linarith [hlow g hgX])
  filter_upwards [hgae, ae_norm_le_norm_LinfR F, hbd g hgX] with ξ h1 hFξ hgξ
  change ‖(halfPlaneToeplitz F g : L2R) ξ‖ ≤ M' * ‖halfPlaneToeplitz F g‖
  rw [h1, norm_mul]
  calc ‖F ξ‖ * ‖(g : L2R) ξ‖ ≤ ‖F‖ * (M * ‖g‖) :=
        mul_le_mul hFξ hgξ (norm_nonneg _) (norm_nonneg _)
    _ ≤ ‖F‖ * (M * (‖halfPlaneToeplitz F g‖ / c)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgn hM.le) (norm_nonneg _)
    _ = (‖F‖ * M / c) * ‖halfPlaneToeplitz F g‖ := by ring
    _ ≤ M' * ‖halfPlaneToeplitz F g‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

private lemma isClosed_map_of_bounded_below {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] (T : E →L[ℂ] F)
    {X : Submodule ℂ E} (hX : IsClosed (X : Set E)) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ x ∈ X, c * ‖x‖ ≤ ‖T x‖) :
    IsClosed ((X.map T.toLinearMap : Submodule ℂ F) : Set F) := by
  have : CompleteSpace X := hX.completeSpace_coe
  let L : X →L[ℂ] F := T.comp X.subtypeL
  have hanti : AntilipschitzWith ⟨c⁻¹, inv_nonneg.mpr hc.le⟩ L :=
    AntilipschitzWith.of_le_mul_dist fun x y ↦ by
      rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, ← map_sub]
      change ‖(x : E) - (y : E)‖ ≤ c⁻¹ * ‖T ((x : E) - (y : E))‖
      rw [inv_mul_eq_div, le_div_iff₀' hc]
      exact hlow ((x : E) - (y : E)) (X.sub_mem x.2 y.2)
  have hcl : IsClosed (Set.range L) :=
    (hanti.isClosedEmbedding L.uniformContinuous).isClosed_range
  rwa [show Set.range L = ((X.map T.toLinearMap : Submodule ℂ F) : Set F) by ext z; simp [L]]
    at hcl

private lemma prod_halfPlaneImagZeroFactor_mem {m : ℕ} (y : Fin m → ℝ) :
    (∏ k : Fin m, halfPlaneImagZeroFactor (y k)) ∈ halfPlaneMultiplierAlgebra :=
  Subalgebra.prod_mem _ fun k _ ↦ halfPlaneImagZeroFactor_mem_halfPlaneMultiplierAlgebra (y k)

private lemma exists_norm_le_and_ae_bound_prod_halfPlaneImagZeroFactor
    {X : Submodule ℂ HalfPlaneHardy} {M : ℝ} (hM : 0 < M)
    (hbd : ∀ g ∈ X, ∀ᵐ ξ : ℝ ∂volume, ‖(g : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ≤ M * ‖g‖) :
    ∀ (m : ℕ) (y : Fin m → ℝ),
      (∃ c : ℝ, 0 < c ∧
        ∀ g ∈ X, c * ‖g‖ ≤ ‖halfPlaneToeplitz (∏ k : Fin m, halfPlaneImagZeroFactor (y k)) g‖) ∧
      (∃ M' : ℝ, 0 < M' ∧
        ∀ h ∈ X.map (halfPlaneToeplitz (∏ k : Fin m, halfPlaneImagZeroFactor (y k))).toLinearMap,
          ∀ᵐ ξ : ℝ ∂volume, ‖(h : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ≤ M' * ‖h‖)
  | 0, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, halfPlaneToeplitz_one]
      exact ⟨⟨1, one_pos, fun g _ ↦ by simp⟩, ⟨M, hM, fun _ ⟨g, hg, hge⟩ ↦ hge ▸ hbd g hg⟩⟩
  | m + 1, y => by
      let y' : Fin m → ℝ := fun k ↦ y k.castSucc
      obtain ⟨⟨c₁, hc₁, hlow₁⟩, ⟨M₁, hM₁, hbd₁⟩⟩ :=
        exists_norm_le_and_ae_bound_prod_halfPlaneImagZeroFactor hM hbd m y'
      let P' : LinfR := ∏ k : Fin m, halfPlaneImagZeroFactor (y' k)
      let F_last : LinfR := halfPlaneImagZeroFactor (y (Fin.last m))
      have hprod : (∏ k : Fin (m + 1), halfPlaneImagZeroFactor (y k)) = F_last * P' := by
        rw [Fin.prod_univ_castSucc, mul_comm]
      have hcomp : halfPlaneToeplitz (F_last * P') =
          halfPlaneToeplitz F_last ∘L halfPlaneToeplitz P' :=
        (halfPlaneToeplitz_comp_of_mem F_last (prod_halfPlaneImagZeroFactor_mem y')).symm
      obtain ⟨c₂, hc₂, hlow₂⟩ :=
        exists_norm_le_halfPlaneToeplitz_halfPlaneImagZeroFactor (y (Fin.last m)) hM₁ hbd₁
      obtain ⟨M₂, hM₂, hbd₂⟩ :=
        exists_ae_norm_le_map_halfPlaneToeplitz_halfPlaneImagZeroFactor (y (Fin.last m)) hM₁ hbd₁
      have hlin_comp : (halfPlaneToeplitz F_last ∘L halfPlaneToeplitz P').toLinearMap =
          (halfPlaneToeplitz F_last).toLinearMap.comp (halfPlaneToeplitz P').toLinearMap := rfl
      refine ⟨⟨c₂ * c₁, mul_pos hc₂ hc₁, fun g hg ↦ ?_⟩,
        ⟨M₂, hM₂, fun h hh ↦ hbd₂ h (by rwa [hprod, hcomp, hlin_comp, Submodule.map_comp] at hh)⟩⟩
      rw [hprod, hcomp, ContinuousLinearMap.comp_apply]
      calc c₂ * c₁ * ‖g‖ = c₂ * (c₁ * ‖g‖) := by ring
        _ ≤ c₂ * ‖halfPlaneToeplitz P' g‖ := mul_le_mul_of_nonneg_left (hlow₁ g hg) hc₂.le
        _ ≤ ‖halfPlaneToeplitz F_last (halfPlaneToeplitz P' g)‖ := hlow₂ _ ⟨g, hg, rfl⟩

/-- **Boundedness below of finite imaginary-axis zero products on $K_{\theta_{r,\delta}}$.** -/
theorem exists_norm_le_halfPlaneToeplitz_prod_halfPlaneImagZeroFactor
    (r : ℕ) {δ : ℝ} (hδ : 0 < δ) {m : ℕ} (y : Fin m → ℝ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ g ∈ halfPlaneModelSpace (halfPlaneCayleyInner ^ r * halfPlaneExpInner δ),
        c * ‖g‖ ≤ ‖halfPlaneToeplitz (∏ k : Fin m, halfPlaneImagZeroFactor (y k)) g‖ := by
  obtain ⟨M, hM, hbd⟩ := exists_ae_norm_le_of_mem_halfPlaneModelSpace_cayley_pow_mul_exp r hδ
  exact (exists_norm_le_and_ae_bound_prod_halfPlaneImagZeroFactor hM hbd m y).1

/-- **Closedness of $(\prod_k \frac{s - i y_k}{1 + s}) K_{\theta_{r,\delta}}$ in
`HalfPlaneHardy`.** -/
theorem isClosed_map_halfPlaneToeplitz_prod_halfPlaneImagZeroFactor
    (r : ℕ) {δ : ℝ} (hδ : 0 < δ) {m : ℕ} (y : Fin m → ℝ) :
    IsClosed
      (((halfPlaneModelSpace (halfPlaneCayleyInner ^ r * halfPlaneExpInner δ)).map
          (halfPlaneToeplitz (∏ k : Fin m, halfPlaneImagZeroFactor (y k))).toLinearMap :
          Submodule ℂ HalfPlaneHardy) : Set HalfPlaneHardy) := by
  obtain ⟨c, hc, hlow⟩ := exists_norm_le_halfPlaneToeplitz_prod_halfPlaneImagZeroFactor r hδ y
  exact isClosed_map_of_bounded_below _ (isClosed_halfPlaneModelSpace _) hc hlow

private lemma cayleyLinfEquiv_symm_pow (b : LinfR) :
    ∀ r : ℕ, cayleyLinfEquiv.symm (b ^ r) = cayleyLinfEquiv.symm b ^ r
  | 0 => by rw [pow_zero, pow_zero, cayleyLinfEquiv_symm_one]
  | r + 1 => by rw [pow_succ, pow_succ, cayleyLinfEquiv_symm_mul, cayleyLinfEquiv_symm_pow b r]

private lemma exists_imagZero_of_circle_ne_one {w : Circle} (hw : w ≠ 1) :
    ∃ (η : ℝ) (c : ℂ), c ≠ 0 ∧
      fourierLp (T := 1) ∞ 1 + (w : ℂ) • (1 : LinfT) =
        c • cayleyLinfEquiv.symm (halfPlaneImagZeroFactor η) := by
  have hw_coe : (w : ℂ) ≠ 1 := fun h ↦ hw (Subtype.ext h)
  let z₀ : ℂ := -(w : ℂ)
  have hz₀_add : 1 + z₀ ≠ 0 := sub_ne_zero.mpr hw_coe.symm
  let s₀ : ℂ := cayleyDiskToHalfPlane z₀
  have hs₀_re : s₀.re = 0 := by
    rw [re_cayleyDiskToHalfPlane, norm_neg, Circle.norm_coe, one_pow, sub_self, zero_div]
  let η : ℝ := s₀.im
  have hs₀_eq : Complex.I * (η : ℂ) = s₀ := by apply Complex.ext <;> simp [hs₀_re, η]
  have hcay : (1 - Complex.I * (η : ℂ)) / (1 + Complex.I * (η : ℂ)) = -(w : ℂ) := by
    rw [← cayleyHalfPlaneToDisk_def, hs₀_eq]
    exact cayleyHalfPlaneToDisk_cayleyDiskToHalfPlane hz₀_add
  let c : ℂ := -(2 / (1 + Complex.I * (η : ℂ)))
  refine ⟨η, c, neg_ne_zero.mpr (div_ne_zero two_ne_zero (one_add_I_mul_ne_zero η)), ?_⟩
  rw [cayleyLinfEquiv_symm_halfPlaneImagZeroFactor, smul_sub, smul_smul, smul_smul]
  have hc1 : c * ((1 - Complex.I * (η : ℂ)) / 2) = (w : ℂ) := by
    have h1 : -(2 / (1 + Complex.I * (η : ℂ))) * ((1 - Complex.I * (η : ℂ)) / 2) =
        -((1 - Complex.I * (η : ℂ)) / (1 + Complex.I * (η : ℂ))) := by
      field_simp [one_add_I_mul_ne_zero η]
    dsimp only [c]; rw [h1, hcay, neg_neg]
  have hc2 : c * ((1 + Complex.I * (η : ℂ)) / 2) = -1 := by
    dsimp only [c]; field_simp [one_add_I_mul_ne_zero η]
  rw [hc1, hc2, neg_one_smul, sub_neg_eq_add, add_comm]

private lemma prod_circle_zero_eq_smul_cayley_prod :
    ∀ {m : ℕ} (w : Fin m → Circle), (∀ j : Fin m, w j ≠ 1) →
      ∃ (y : Fin m → ℝ) (C : ℂ), C ≠ 0 ∧
        (∏ j : Fin m, (fourierLp (T := 1) ∞ 1 + (w j : ℂ) • (1 : LinfT))) =
          C • cayleyLinfEquiv.symm (∏ j : Fin m, halfPlaneImagZeroFactor (y j))
  | 0, _, _ => ⟨Fin.elim0, 1, one_ne_zero, by simp [cayleyLinfEquiv_symm_one]⟩
  | m + 1, w, hw => by
      obtain ⟨y', C', hC', hprod'⟩ :=
        prod_circle_zero_eq_smul_cayley_prod (fun j ↦ w j.castSucc) (fun j ↦ hw j.castSucc)
      obtain ⟨η_last, c_last, hc_last, hlast⟩ :=
        exists_imagZero_of_circle_ne_one (hw (Fin.last m))
      refine ⟨Fin.snoc y' η_last, C' * c_last, mul_ne_zero hC' hc_last, ?_⟩
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hprod', hlast, cayleyLinfEquiv_symm_mul, smul_mul_smul_comm]

/-- **Boundedness below of unit-circle zero products $\prod_j (z + w_j)$ ($w_j \neq 1$) on
$K_{z^r \phi^\delta}$.** -/
theorem exists_norm_le_toeplitz_prod_circle_zero_modelSpace
    (r : ℕ) {δ : ℝ} (hδ : 0 < δ) {m : ℕ} (w : Fin m → Circle) (hw : ∀ j : Fin m, w j ≠ 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ f ∈ modelSpace (fourierLp (T := 1) ∞ 1 ^ r * diskExpInner δ),
        c * ‖f‖ ≤
          ‖toeplitz (∏ j : Fin m, (fourierLp (T := 1) ∞ 1 +
            (w j : ℂ) • (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))) f‖ := by
  obtain ⟨y, C, hC_ne, hprod_eq⟩ := prod_circle_zero_eq_smul_cayley_prod w hw
  obtain ⟨c₀, hc₀, hlow⟩ := exists_norm_le_halfPlaneToeplitz_prod_halfPlaneImagZeroFactor r hδ y
  have hC_pos : 0 < ‖C‖ := norm_pos_iff.mpr hC_ne
  refine ⟨‖C‖ * c₀, mul_pos hC_pos hc₀, fun f hf ↦ ?_⟩
  have hf_hp : cayleyHardyEquiv f ∈
      halfPlaneModelSpace (halfPlaneCayleyInner ^ r * halfPlaneExpInner δ) := by
    rw [mem_halfPlaneModelSpace_iff, cayleyHardyEquiv.symm_apply_apply, cayleyLinfEquiv_symm_mul,
      cayleyLinfEquiv_symm_pow, cayleyLinfEquiv_symm_halfPlaneCayleyInner,
      cayleyLinfEquiv_symm_halfPlaneExpInner]
    exact hf
  change ‖C‖ * c₀ * ‖f‖ ≤
    ‖toeplitz (∏ j : Fin m, (fourierLp (T := 1) ∞ 1 + (w j : ℂ) • (1 : LinfT))) f‖
  rw [hprod_eq, map_smul, smul_apply, norm_smul, ← cayleyHardyEquiv.norm_map (toeplitz _ f),
    ← halfPlaneToeplitz_cayleyHardyEquiv]
  calc ‖C‖ * c₀ * ‖f‖
      = ‖C‖ * (c₀ * ‖cayleyHardyEquiv f‖) := by rw [cayleyHardyEquiv.norm_map]; ring
    _ ≤ ‖C‖ * ‖halfPlaneToeplitz (∏ j : Fin m, halfPlaneImagZeroFactor (y j))
          (cayleyHardyEquiv f)‖ := mul_le_mul_of_nonneg_left (hlow _ hf_hp) hC_pos.le

/-- **Closedness of $(\prod_j (z + w_j)) K_{z^r \phi^\delta}$ ($w_j \neq 1$) in `HardySpace`.** -/
theorem isClosed_map_toeplitz_prod_circle_zero_modelSpace
    (r : ℕ) {δ : ℝ} (hδ : 0 < δ) {m : ℕ} (w : Fin m → Circle) (hw : ∀ j : Fin m, w j ≠ 1) :
    IsClosed
      (((modelSpace (fourierLp (T := 1) ∞ 1 ^ r * diskExpInner δ)).map
          (toeplitz
            (∏ j : Fin m, (fourierLp (T := 1) ∞ 1 +
              (w j : ℂ) • (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))))).toLinearMap :
          Submodule ℂ HardySpace) : Set HardySpace) := by
  obtain ⟨c, hc, hlow⟩ := exists_norm_le_toeplitz_prod_circle_zero_modelSpace r hδ w hw
  exact isClosed_map_of_bounded_below _ (isClosed_modelSpace _) hc hlow

end ModelSpacePropertiesAndBoundaryZeros

end Papers.arxiv_2309_08306
