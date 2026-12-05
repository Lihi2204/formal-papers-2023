module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rossen Nenov, Dang-Khoa Nguyen, Peter
   Balazs, Radu Ioan Bot, "Accelerated Griffin-Lim algorithm: A fast and provably converging
   numerical method for phase retrieval", arXiv:2306.12504, https://arxiv.org/abs/2306.12504.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12504.DistanceProj
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Subdifferential Calculus, Semialgebraicity, and Kurdyka–Łojasiewicz Property

Variational analysis of the real-coordinate phase retrieval objective `realObjFun` and the
regularized Lyapunov objective `regObjFun` from Nenov, Nguyen, Balazs, and Bot
(`arXiv:2306.12504`, Section 5 and Appendix).

## Main declarations

- **Smoothness of the magnitude distance off `D`**: `half_infDist_realMagSet_sq_eq_sum`,
  `hasFDerivAt_half_infDist_realMagSet_sq`, `contDiffAt_half_infDist_realMagSet_sq`.
- **Properness, LSC, and limiting subdifferential of `realObjFun`**:
  `lowerSemicontinuous_realObjFun`, `realObjFun_ne_bot`, `realObjFun_zero_ne_top`,
  `realObjFun_ne_top_iff`, `realObjFun_proper_lsc`, `mem_limitingNormalCone_realCoeffSubspace_iff`,
  `mem_limitingSubdiff_realObjFun_iff`, `limitingSubdiff_realObjFun_eq`,
  `realProjC2_sub_realProjC1_realProjC2_mem_limitingSubdiff`,
  `infDist_zero_limitingSubdiff_realObjFun_le`,
  `infDist_zero_limitingSubdiff_realObjFun_complexToRealIso_le`.
- **Regularized objective subdifferential**: `lowerSemicontinuous_regObjFun`,
  `regObjFun_ne_bot`, `regObjFun_zero_ne_top`, `regObjFun_proper_lsc`, `contDiff_one_quadDiff`,
  `hasFDerivAt_quadDiff`, `mem_limitingSubdiff_regObjFun_iff`,
  `regSubgrad_mem_limitingSubdiff`, `norm_innerSL_toLp_prod_le`,
  `infDist_zero_limitingSubdiff_regObjFun_le`,
  `infDist_zero_limitingSubdiff_regObjFun_complexToRealIso_le`.
- **Semialgebraicity and Kurdyka–Łojasiewicz property**: `realCoordEquiv`,
  `realCoordEquiv_apply`, `regCoordEquiv`, `regCoordEquiv_apply`,
  `isSemialgebraic_realCoeffSubspace_preimage`, `isSemialgebraicMap_half_infDist_sq_comp`,
  `isSemialgebraicEReal_half_infDist_sq_comp`, `isSemialgebraicEReal_realObjFun`,
  `isSemialgebraicEReal_regObjFun`, `isSubdiffKLFun_realObjFun`, `isSubdiffKLFun_regObjFun`,
  `hasLocalSubdiffKLAt_realObjFun_of_mem`, `hasLocalSubdiffKLAt_regObjFun_of_mem`.

## Source correspondence

- Section 5 (`\label{prop:Subdiff}`, `\eqref{eq:subdifF}`, KL property of `f` and `F_K`) and
  Appendix proof of Proposition `\ref{prop:Subdiff}`: exact limiting subdifferentials, distance
  bounds to `0`, lower semicontinuity/properness, semialgebraicity, and KL property.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2306_12504

/-! ### Smoothness and Fréchet derivative of `(1/2) d_{C₂}^2` off `realNonregSet` -/

section DistanceSmoothness

private noncomputable def magDistTerm {M : ℕ} (s : Fin M → ℝ) (i : Fin M)
    (z : EuclideanSpace ℝ (Fin M ⊕ Fin M)) : ℝ :=
  (1 / 2 : ℝ) * (Real.sqrt (z (Sum.inl i) ^ 2 + z (Sum.inr i) ^ 2) - s i) ^ 2

/-- Global coordinate sum decomposition of `(1 / 2) * d_{C₂}(z)^2` when all `s i ≥ 0`. -/
theorem half_infDist_realMagSet_sq_eq_sum {M : ℕ} {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i)
    (z : EuclideanSpace ℝ (Fin M ⊕ Fin M)) :
    (1 / 2 : ℝ) * Metric.infDist z (realMagSet s) ^ 2 =
      ∑ i : Fin M, (1 / 2 : ℝ) *
        (Real.sqrt (z (Sum.inl i) ^ 2 + z (Sum.inr i) ^ 2) - s i) ^ 2 := by
  rw [infDist_realMagSet_eq hs z, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.sub_apply, absVec_apply, sVec_apply]
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_complexToRealIso_symm_apply]

private theorem magDistTerm_eq_half_sq_of_eq_zero {M : ℕ} {s : Fin M → ℝ} {i : Fin M}
    (hsi : s i = 0) (z : EuclideanSpace ℝ (Fin M ⊕ Fin M)) :
    magDistTerm s i z = (1 / 2 : ℝ) * (z (Sum.inl i) ^ 2 + z (Sum.inr i) ^ 2) := by
  simp only [magDistTerm, hsi, sub_zero]
  rw [Real.sq_sqrt (by positivity)]

private theorem realProjC2_sub_coords_of_eq_zero {M : ℕ} {s : Fin M → ℝ} {i : Fin M}
    (hsi : s i = 0) (y : EuclideanSpace ℝ (Fin M ⊕ Fin M)) :
    (y - realProjC2 s y) (Sum.inl i) = y (Sum.inl i) ∧
      (y - realProjC2 s y) (Sum.inr i) = y (Sum.inr i) := by
  have hproj0 : projC2 s ((complexToRealIso M).symm y) i = 0 := by
    by_cases hci : ((complexToRealIso M).symm y) i = 0
    · rw [projC2_apply_of_eq_zero hci, hsi, Complex.ofReal_zero]
    · rw [projC2_apply_of_ne_zero hci, hsi, Complex.ofReal_zero, zero_mul, zero_div]
  rw [PiLp.sub_apply, PiLp.sub_apply, realProjC2_apply, complexToRealIso_apply,
    complexToRealIso_apply]
  simp only [Sum.elim_inl, Sum.elim_inr]
  change y (Sum.inl i) - (projC2 s ((complexToRealIso M).symm y) i).re = y (Sum.inl i) ∧
    y (Sum.inr i) - (projC2 s ((complexToRealIso M).symm y) i).im = y (Sum.inr i)
  rw [hproj0]
  simp

private theorem magDistTerm_hasFDerivAt_and_contDiffAt {M : ℕ} {s : Fin M → ℝ}
    {y : EuclideanSpace ℝ (Fin M ⊕ Fin M)} (hy : y ∉ realNonregSet s) (i : Fin M) :
    HasFDerivAt (magDistTerm s i)
      ((y - realProjC2 s y) (Sum.inl i) •
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin M ⊕ Fin M ↦ ℝ) (Sum.inl i) +
        (y - realProjC2 s y) (Sum.inr i) •
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin M ⊕ Fin M ↦ ℝ) (Sum.inr i)) y ∧
      ContDiffAt ℝ 1 (magDistTerm s i) y := by
  let pInl : EuclideanSpace ℝ (Fin M ⊕ Fin M) →L[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin M ⊕ Fin M ↦ ℝ) (Sum.inl i)
  let pInr : EuclideanSpace ℝ (Fin M ⊕ Fin M) →L[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin M ⊕ Fin M ↦ ℝ) (Sum.inr i)
  have hInl : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦ z (Sum.inl i)) pInl y :=
    PiLp.hasFDerivAt_apply 2 y (Sum.inl i)
  have hInr : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦ z (Sum.inr i)) pInr y :=
    PiLp.hasFDerivAt_apply 2 y (Sum.inr i)
  have hInl_cd : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦ z (Sum.inl i)) y :=
    pInl.contDiff.contDiffAt
  have hInr_cd : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦ z (Sum.inr i)) y :=
    pInr.contDiff.contDiffAt
  let rFun : EuclideanSpace ℝ (Fin M ⊕ Fin M) → ℝ :=
    fun z ↦ z (Sum.inl i) ^ 2 + z (Sum.inr i) ^ 2
  have hr_deriv :
      HasFDerivAt rFun
        (((2 : ℝ) * y (Sum.inl i)) • pInl + ((2 : ℝ) * y (Sum.inr i)) • pInr) y := by
    have hsum := (hInl.mul hInl).add (hInr.mul hInr)
    have hfun_sq :
        (((fun z : EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦ z (Sum.inl i)) *
            fun z : EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦ z (Sum.inl i)) +
          (fun z : EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦ z (Sum.inr i)) *
            fun z : EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦ z (Sum.inr i)) = rFun := by
      ext z; simp [rFun, sq]
    have hder :
        (y (Sum.inl i) • pInl + y (Sum.inl i) • pInl) +
            (y (Sum.inr i) • pInr + y (Sum.inr i) • pInr) =
          ((2 : ℝ) * y (Sum.inl i)) • pInl + ((2 : ℝ) * y (Sum.inr i)) • pInr := by
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hfun_sq, hder] at hsum
    exact hsum
  have hr_cd : ContDiffAt ℝ 1 rFun y :=
    (hInl_cd.pow 2).add (hInr_cd.pow 2)
  by_cases hsi : s i = 0
  · have hfun : magDistTerm s i = fun z ↦ (1 / 2 : ℝ) * rFun z :=
      funext (magDistTerm_eq_half_sq_of_eq_zero hsi)
    rw [hfun]
    obtain ⟨hre, him⟩ := realProjC2_sub_coords_of_eq_zero hsi y
    refine ⟨?_, contDiffAt_const.mul hr_cd⟩
    have hmul := hr_deriv.const_mul (1 / 2 : ℝ)
    have hder :
        (1 / 2 : ℝ) • (((2 : ℝ) * y (Sum.inl i)) • pInl + ((2 : ℝ) * y (Sum.inr i)) • pInr) =
          (y - realProjC2 s y) (Sum.inl i) • pInl + (y - realProjC2 s y) (Sum.inr i) • pInr := by
      ext v
      rw [hre, him]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rwa [hder] at hmul
  · have hy_coords := mem_realNonregSet_iff_coords.not.1 hy
    rw [not_exists] at hy_coords
    have hy_ne : y (Sum.inl i) ≠ 0 ∨ y (Sum.inr i) ≠ 0 := by
      by_contra hboth
      rw [not_or, not_ne_iff, not_ne_iff] at hboth
      exact hy_coords i ⟨hboth.1, hboth.2, hsi⟩
    have hr_pos : 0 < rFun y := by
      rcases hy_ne with h1 | h2
      · exact add_pos_of_pos_of_nonneg (sq_pos_iff.2 h1) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.2 h2)
    have hsqrt_cd : ContDiffAt ℝ 1 (fun z ↦ Real.sqrt (rFun z)) y :=
      hr_cd.sqrt hr_pos.ne'
    have hcd : ContDiffAt ℝ 1 (magDistTerm s i) y :=
      contDiffAt_const.mul ((hsqrt_cd.sub contDiffAt_const).pow 2)
    have hsqrt_deriv := hr_deriv.sqrt hr_pos.ne'
    have hsub_deriv :
        HasFDerivAt (fun z ↦ Real.sqrt (rFun z) - s i)
          ((1 / (2 * Real.sqrt (rFun y))) •
            (((2 : ℝ) * y (Sum.inl i)) • pInl + ((2 : ℝ) * y (Sum.inr i)) • pInr)) y :=
      hsqrt_deriv.sub_const (s i)
    have hpow_deriv := hsub_deriv.pow 2
    have hterm_deriv := hpow_deriv.const_mul (1 / 2 : ℝ)
    set ρ : ℝ := Real.sqrt (rFun y)
    have hρ_pos : 0 < ρ := Real.sqrt_pos.2 hr_pos
    set c := (complexToRealIso M).symm y
    have hnorm_sq : ‖c i‖ ^ 2 = rFun y := norm_sq_complexToRealIso_symm_apply M y i
    have hnorm_eq : ‖c i‖ = ρ := by
      rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
    have hci_ne : c i ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm_eq
      exact hρ_pos.ne' hnorm_eq.symm
    have hproj_re :
        (y - realProjC2 s y) (Sum.inl i) = (1 - s i / ρ) * y (Sum.inl i) := by
      rw [PiLp.sub_apply, realProjC2_apply, complexToRealIso_apply, Sum.elim_inl]
      change y (Sum.inl i) - (projC2 s c i).re = _
      rw [projC2_apply_of_ne_zero hci_ne, hnorm_eq]
      have hc_re : (c i).re = y (Sum.inl i) := complexToRealIso_symm_apply_re M y i
      have hmul :
          ((s i : ℂ) * c i / (ρ : ℂ)).re = (s i / ρ) * y (Sum.inl i) := by
        have hcast :
            (s i : ℂ) * c i / (ρ : ℂ) = ((s i / ρ : ℝ) : ℂ) * c i := by
          push_cast
          ring
        rw [hcast, Complex.re_ofReal_mul, hc_re]
      rw [hmul]
      ring
    have hproj_im :
        (y - realProjC2 s y) (Sum.inr i) = (1 - s i / ρ) * y (Sum.inr i) := by
      rw [PiLp.sub_apply, realProjC2_apply, complexToRealIso_apply, Sum.elim_inr]
      change y (Sum.inr i) - (projC2 s c i).im = _
      rw [projC2_apply_of_ne_zero hci_ne, hnorm_eq]
      have hc_im : (c i).im = y (Sum.inr i) := complexToRealIso_symm_apply_im M y i
      have hmul :
          ((s i : ℂ) * c i / (ρ : ℂ)).im = (s i / ρ) * y (Sum.inr i) := by
        have hcast :
            (s i : ℂ) * c i / (ρ : ℂ) = ((s i / ρ : ℝ) : ℂ) * c i := by
          push_cast
          ring
        rw [hcast, Complex.im_ofReal_mul, hc_im]
      rw [hmul]
      ring
    refine ⟨?_, hcd⟩
    have hder :
        ((1 / 2 : ℝ) •
            (((2 : ℕ) • (ρ - s i) ^ (2 - 1)) •
              ((1 / (2 * ρ)) •
                (((2 : ℝ) * y (Sum.inl i)) • pInl + ((2 : ℝ) * y (Sum.inr i)) • pInr)))) =
          (y - realProjC2 s y) (Sum.inl i) • pInl + (y - realProjC2 s y) (Sum.inr i) • pInr := by
      ext v
      rw [hproj_re, hproj_im]
      simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
        Nat.add_one_sub_one, pow_one]
      field_simp [hρ_pos.ne']
    change HasFDerivAt (magDistTerm s i) _ y at hterm_deriv
    rwa [hder] at hterm_deriv

/-- Smoothness (`C¹`) of `(1 / 2) * d_{C₂}^2` on `(realNonregSet s)ᶜ` in real coordinates. -/
theorem contDiffAt_half_infDist_realMagSet_sq {M : ℕ} {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i)
    {y : EuclideanSpace ℝ (Fin M ⊕ Fin M)} (hy : y ∉ realNonregSet s) :
    ContDiffAt ℝ 1 (fun z ↦ (1 / 2 : ℝ) * Metric.infDist z (realMagSet s) ^ 2) y := by
  have hfun :
      (fun z ↦ (1 / 2 : ℝ) * Metric.infDist z (realMagSet s) ^ 2) =
        fun z ↦ ∑ i : Fin M, magDistTerm s i z :=
    funext (half_infDist_realMagSet_sq_eq_sum hs)
  rw [hfun]
  exact ContDiffAt.sum fun i _ ↦ (magDistTerm_hasFDerivAt_and_contDiffAt hy i).2

/-- Exact Fréchet derivative of `(1 / 2) * d_{C₂}^2` off `realNonregSet s`:
its gradient at `y ∉ D` is `y - realProjC2 s y`. -/
theorem hasFDerivAt_half_infDist_realMagSet_sq {M : ℕ} {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i)
    {y : EuclideanSpace ℝ (Fin M ⊕ Fin M)} (hy : y ∉ realNonregSet s) :
    HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * Metric.infDist z (realMagSet s) ^ 2)
      (innerSL ℝ (y - realProjC2 s y)) y := by
  have hfun :
      (fun z ↦ (1 / 2 : ℝ) * Metric.infDist z (realMagSet s) ^ 2) =
        fun z ↦ ∑ i : Fin M, magDistTerm s i z :=
    funext (half_infDist_realMagSet_sq_eq_sum hs)
  rw [hfun]
  have hsum :
      HasFDerivAt (fun z ↦ ∑ i : Fin M, magDistTerm s i z)
        (∑ i : Fin M,
          ((y - realProjC2 s y) (Sum.inl i) •
              PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin M ⊕ Fin M ↦ ℝ) (Sum.inl i) +
            (y - realProjC2 s y) (Sum.inr i) •
              PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin M ⊕ Fin M ↦ ℝ) (Sum.inr i))) y :=
    HasFDerivAt.fun_sum fun i _ ↦ (magDistTerm_hasFDerivAt_and_contDiffAt hy i).1
  have hder :
      (∑ i : Fin M,
          ((y - realProjC2 s y) (Sum.inl i) •
              PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin M ⊕ Fin M ↦ ℝ) (Sum.inl i) +
            (y - realProjC2 s y) (Sum.inr i) •
              PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin M ⊕ Fin M ↦ ℝ) (Sum.inr i))) =
        innerSL ℝ (y - realProjC2 s y) := by
    ext v
    simp only [innerSL_apply_apply, FunLike.coe_sum, Finset.sum_apply,
      add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.star_apply, star_trivial]
    ring
  rwa [hder] at hsum

end DistanceSmoothness

/-! ### Lower semicontinuity, properness, and limiting subdifferential of `realObjFun` -/

section RealObjSubdiff

variable {L M : ℕ} (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M))
  (s : Fin M → ℝ)

/-- `realObjFun T s` is lower semicontinuous on `EuclideanSpace ℝ (Fin M ⊕ Fin M)`. -/
theorem lowerSemicontinuous_realObjFun : LowerSemicontinuous (realObjFun T s) := by
  have hfun :
      realObjFun T s = fun y ↦
        VariationalAnalysis.charIndicator
            (realCoeffSubspace T : Set (EuclideanSpace ℝ (Fin M ⊕ Fin M))) y +
          (((1 / 2 : ℝ) * Metric.infDist y (realMagSet s) ^ 2 : ℝ) : EReal) :=
    funext (realObjFun_def T s)
  rw [hfun]
  have hlsc₁ :
      LowerSemicontinuous
        (VariationalAnalysis.charIndicator
          (realCoeffSubspace T : Set (EuclideanSpace ℝ (Fin M ⊕ Fin M)))) :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 (isClosed_realCoeffSubspace T)
  have hcont₂ :
      Continuous fun y : EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦
        (((1 / 2 : ℝ) * Metric.infDist y (realMagSet s) ^ 2 : ℝ) : EReal) :=
    continuous_coe_real_ereal.comp
      (continuous_const.mul ((Metric.continuous_infDist_pt (realMagSet s)).pow 2))
  exact hlsc₁.add' hcont₂.lowerSemicontinuous fun y ↦
    EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))

/-- `realObjFun T s` never attains `⊥`. -/
theorem realObjFun_ne_bot (y : EuclideanSpace ℝ (Fin M ⊕ Fin M)) :
    realObjFun T s y ≠ ⊥ := by
  rw [realObjFun_def]
  exact EReal.add_ne_bot_iff.2
    ⟨VariationalAnalysis.charIndicator_ne_bot _ _, EReal.coe_ne_bot _⟩

/-- `realObjFun T s 0` is finite (`≠ ⊤`), witnessing nonemptiness of the effective domain. -/
theorem realObjFun_zero_ne_top : realObjFun T s 0 ≠ ⊤ := by
  rw [realObjFun_def,
    VariationalAnalysis.charIndicator_of_mem (realCoeffSubspace T).zero_mem, zero_add]
  exact EReal.coe_ne_top _

/-- Effective domain characterization: `realObjFun T s y ≠ ⊤` if and only if
`y ∈ realCoeffSubspace T`. -/
theorem realObjFun_ne_top_iff {y : EuclideanSpace ℝ (Fin M ⊕ Fin M)} :
    realObjFun T s y ≠ ⊤ ↔ y ∈ realCoeffSubspace T := by
  rw [realObjFun_def]
  by_cases hy : y ∈ realCoeffSubspace T
  · rw [VariationalAnalysis.charIndicator_of_mem hy, zero_add]
    exact iff_of_true (EReal.coe_ne_top _) hy
  · rw [VariationalAnalysis.charIndicator_of_notMem hy, EReal.top_add_coe]
    exact iff_of_false (not_not.2 rfl) hy

/-- `realObjFun T s` is proper (`≠ ⊥` everywhere, finite at `0`) and lower semicontinuous. -/
theorem realObjFun_proper_lsc :
    LowerSemicontinuous (realObjFun T s) ∧
      (∀ y, realObjFun T s y ≠ ⊥) ∧ realObjFun T s 0 ≠ ⊤ :=
  ⟨lowerSemicontinuous_realObjFun T s, realObjFun_ne_bot T s, realObjFun_zero_ne_top T s⟩

/-- Characterization of the limiting normal cone to `realCoeffSubspace T` at any
`y ∈ realCoeffSubspace T` as `{innerSL ℝ z | z ∈ (realCoeffSubspace T)ᗮ}`. -/
theorem mem_limitingNormalCone_realCoeffSubspace_iff
    {T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)}
    {y : EuclideanSpace ℝ (Fin M ⊕ Fin M)} (hy : y ∈ realCoeffSubspace T)
    {η : EuclideanSpace ℝ (Fin M ⊕ Fin M) →L[ℝ] ℝ} :
    η ∈ VariationalAnalysis.limitingNormalCone
        (realCoeffSubspace T : Set (EuclideanSpace ℝ (Fin M ⊕ Fin M))) y ↔
      ∃ z ∈ (realCoeffSubspace T)ᗮ, η = innerSL ℝ z := by
  rw [VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex
      (realCoeffSubspace T).convex hy,
    VariationalAnalysis.mem_frechetNormalCone_iff_of_convex (realCoeffSubspace T).convex hy]
  constructor
  · intro h
    let z : EuclideanSpace ℝ (Fin M ⊕ Fin M) := (InnerProductSpace.toDual ℝ _).symm η
    have hηz : η = innerSL ℝ z := ContinuousLinearMap.ext fun v ↦ by
      simp [z]
    refine ⟨z, (Submodule.mem_orthogonal (realCoeffSubspace T) z).2 fun v hv ↦ ?_, hηz⟩
    have hpos : η v ≤ 0 := by
      have h1 := h (y + v) ((realCoeffSubspace T).add_mem hy hv)
      simpa using h1
    have hneg : -(η v) ≤ 0 := by
      have h2 := h (y - v) ((realCoeffSubspace T).sub_mem hy hv)
      simpa [sub_sub_cancel_left] using h2
    have hv0 : η v = 0 := le_antisymm hpos (by linarith)
    rw [real_inner_comm]
    simpa [InnerProductSpace.toDual_symm_apply, z] using hv0
  · rintro ⟨z, hz, rfl⟩ u hu
    have hsub : u - y ∈ realCoeffSubspace T := (realCoeffSubspace T).sub_mem hu hy
    rw [innerSL_apply_apply, real_inner_comm]
    exact ((Submodule.mem_orthogonal (realCoeffSubspace T) z).1 hz (u - y) hsub).le

/-- Exact membership characterization of `VariationalAnalysis.limitingSubdiff (realObjFun T s) y`
for `y ∈ realCoeffSubspace T \ realNonregSet s`. -/
theorem mem_limitingSubdiff_realObjFun_iff
    {T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)}
    {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i)
    {y : EuclideanSpace ℝ (Fin M ⊕ Fin M)} (hy_sub : y ∈ realCoeffSubspace T)
    (hy_reg : y ∉ realNonregSet s)
    {ξ : EuclideanSpace ℝ (Fin M ⊕ Fin M) →L[ℝ] ℝ} :
    ξ ∈ VariationalAnalysis.limitingSubdiff (realObjFun T s) y ↔
      ∃ z ∈ (realCoeffSubspace T)ᗮ, ξ = innerSL ℝ (z + (y - realProjC2 s y)) := by
  have hfun :
      realObjFun T s = fun w ↦
        VariationalAnalysis.charIndicator
            (realCoeffSubspace T : Set (EuclideanSpace ℝ (Fin M ⊕ Fin M))) w +
          (((1 / 2 : ℝ) * Metric.infDist w (realMagSet s) ^ 2 : ℝ) : EReal) :=
    funext (realObjFun_def T s)
  have hcd := contDiffAt_half_infDist_realMagSet_sq hs hy_reg
  have hfd := hasFDerivAt_half_infDist_realMagSet_sq hs hy_reg
  rw [hfun, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hcd, hfd.fderiv,
    VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hy_sub,
    mem_limitingNormalCone_realCoeffSubspace_iff hy_sub]
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  rw [sub_eq_iff_eq_add, map_add]

/-- Exact set identity for `VariationalAnalysis.limitingSubdiff (realObjFun T s) y` when
`y ∈ realCoeffSubspace T \ realNonregSet s`. -/
theorem limitingSubdiff_realObjFun_eq
    {T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)}
    {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i)
    {y : EuclideanSpace ℝ (Fin M ⊕ Fin M)} (hy_sub : y ∈ realCoeffSubspace T)
    (hy_reg : y ∉ realNonregSet s) :
    VariationalAnalysis.limitingSubdiff (realObjFun T s) y =
      {ξ | ∃ z ∈ (realCoeffSubspace T)ᗮ, ξ = innerSL ℝ (z + (y - realProjC2 s y))} :=
  Set.ext fun _ ↦ mem_limitingSubdiff_realObjFun_iff hs hy_sub hy_reg

/-- The vector `y - realProjC1 T (realProjC2 s y)` defines a limiting subgradient of
`realObjFun T s` at every `y ∈ realCoeffSubspace T \ realNonregSet s`. -/
theorem realProjC2_sub_realProjC1_realProjC2_mem_limitingSubdiff
    {T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)}
    {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i)
    {y : EuclideanSpace ℝ (Fin M ⊕ Fin M)} (hy_sub : y ∈ realCoeffSubspace T)
    (hy_reg : y ∉ realNonregSet s) :
    innerSL ℝ (y - realProjC1 T (realProjC2 s y)) ∈
      VariationalAnalysis.limitingSubdiff (realObjFun T s) y := by
  rw [mem_limitingSubdiff_realObjFun_iff hs hy_sub hy_reg]
  refine ⟨realProjC2 s y - realProjC1 T (realProjC2 s y), ?_, ?_⟩
  · rw [realProjC1_apply]
    exact (realCoeffSubspace T).sub_starProjection_mem_orthogonal (realProjC2 s y)
  · congr 1
    abel

/-- Subgradient distance estimate for `realObjFun T s` at
`y ∈ realCoeffSubspace T \ realNonregSet s`:
`d(0, ∂f(y)) ≤ ‖y - realProjC1 T (realProjC2 s y)‖`. -/
theorem infDist_zero_limitingSubdiff_realObjFun_le
    {T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)}
    {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i)
    {y : EuclideanSpace ℝ (Fin M ⊕ Fin M)} (hy_sub : y ∈ realCoeffSubspace T)
    (hy_reg : y ∉ realNonregSet s) :
    Metric.infDist (0 : EuclideanSpace ℝ (Fin M ⊕ Fin M) →L[ℝ] ℝ)
        (VariationalAnalysis.limitingSubdiff (realObjFun T s) y) ≤
      ‖y - realProjC1 T (realProjC2 s y)‖ := by
  have hmem := realProjC2_sub_realProjC1_realProjC2_mem_limitingSubdiff hs hy_sub hy_reg
  calc Metric.infDist (0 : EuclideanSpace ℝ (Fin M ⊕ Fin M) →L[ℝ] ℝ)
          (VariationalAnalysis.limitingSubdiff (realObjFun T s) y)
      ≤ dist (0 : EuclideanSpace ℝ (Fin M ⊕ Fin M) →L[ℝ] ℝ)
          (innerSL ℝ (y - realProjC1 T (realProjC2 s y))) :=
        Metric.infDist_le_dist_of_mem hmem
    _ = ‖innerSL ℝ (y - realProjC1 T (realProjC2 s y))‖ := dist_zero_left _
    _ = ‖y - realProjC1 T (realProjC2 s y)‖ := innerSL_apply_norm ℝ _

/-- Complex-coordinate subgradient distance estimate for `realObjFun T s` at
`c ∈ coeffSubspace T \ nonregSet s`: `d(0, ∂f(c)) ≤ ‖c - projC1 T (projC2 s c)‖`. -/
theorem infDist_zero_limitingSubdiff_realObjFun_complexToRealIso_le
    {T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)}
    {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i)
    {c : EuclideanSpace ℂ (Fin M)} (hc_sub : c ∈ coeffSubspace T)
    (hc_reg : c ∉ nonregSet s) :
    Metric.infDist (0 : EuclideanSpace ℝ (Fin M ⊕ Fin M) →L[ℝ] ℝ)
        (VariationalAnalysis.limitingSubdiff (realObjFun T s) (complexToRealIso M c)) ≤
      ‖c - projC1 T (projC2 s c)‖ := by
  have hy_sub : complexToRealIso M c ∈ realCoeffSubspace T :=
    complexToRealIso_mem_realCoeffSubspace_iff.2 hc_sub
  have hy_reg : complexToRealIso M c ∉ realNonregSet s := by
    simpa [complexToRealIso_mem_realNonregSet_iff] using hc_reg
  have hle := infDist_zero_limitingSubdiff_realObjFun_le hs hy_sub hy_reg
  have hproj :
      realProjC1 T (realProjC2 s (complexToRealIso M c)) =
        complexToRealIso M (projC1 T (projC2 s c)) := by
    rw [realProjC2_apply, (complexToRealIso M).symm_apply_apply, complexToRealIso_projC1]
  rwa [hproj, ← map_sub, norm_complexToRealIso] at hle

end RealObjSubdiff

/-! ### Regularized objective `regObjFun`: regularity and limiting subdifferential -/

section RegObjSubdiff

variable {L M : ℕ} (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M))
  (s : Fin M → ℝ) (K α : ℝ)

/-- `regObjFun T s K α` is lower semicontinuous. -/
theorem lowerSemicontinuous_regObjFun : LowerSemicontinuous (regObjFun T s K α) := by
  let E := EuclideanSpace ℝ (Fin M ⊕ Fin M)
  let diffMap : WithLp 2 (E × E) →L[ℝ] E := WithLp.fstL 2 ℝ E E - WithLp.sndL 2 ℝ E E
  have hfun :
      regObjFun T s K α = fun w : WithLp 2 (E × E) ↦
        realObjFun T s w.fst + (((K / (2 * α ^ 2)) * ‖w.fst - w.snd‖ ^ 2 : ℝ) : EReal) :=
    funext (regObjFun_def T s K α)
  rw [hfun]
  have hf :
      LowerSemicontinuous (fun w : WithLp 2 (E × E) ↦ realObjFun T s w.fst) :=
    (lowerSemicontinuous_realObjFun T s).comp (WithLp.fstL 2 ℝ E E).continuous
  have hg :
      Continuous
        (fun w : WithLp 2 (E × E) ↦
          (((K / (2 * α ^ 2)) * ‖w.fst - w.snd‖ ^ 2 : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp (continuous_const.mul (diffMap.continuous.norm.pow 2))
  exact hf.add' hg.lowerSemicontinuous fun w ↦
    EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))

/-- `regObjFun T s K α` never attains `⊥`. -/
theorem regObjFun_ne_bot
    (w : WithLp 2 (EuclideanSpace ℝ (Fin M ⊕ Fin M) × EuclideanSpace ℝ (Fin M ⊕ Fin M))) :
    regObjFun T s K α w ≠ ⊥ := by
  rw [regObjFun_def]
  exact EReal.add_ne_bot_iff.2 ⟨realObjFun_ne_bot T s w.fst, EReal.coe_ne_bot _⟩

/-- `regObjFun T s K α 0` is finite (`≠ ⊤`). -/
theorem regObjFun_zero_ne_top : regObjFun T s K α 0 ≠ ⊤ := by
  rw [regObjFun_def]
  have h0 : realObjFun T s (0 : EuclideanSpace ℝ (Fin M ⊕ Fin M)) ≠ ⊤ :=
    realObjFun_zero_ne_top T s
  exact EReal.add_ne_top (by simpa using h0) (EReal.coe_ne_top _)

/-- `regObjFun T s K α` is proper (`≠ ⊥` everywhere, finite at `0`) and lower semicontinuous. -/
theorem regObjFun_proper_lsc :
    LowerSemicontinuous (regObjFun T s K α) ∧
      (∀ w, regObjFun T s K α w ≠ ⊥) ∧ regObjFun T s K α 0 ≠ ⊤ :=
  ⟨lowerSemicontinuous_regObjFun T s K α, regObjFun_ne_bot T s K α, regObjFun_zero_ne_top T s K α⟩

/-- The quadratic coupling term `(K / (2 * α ^ 2)) * ‖w.fst - w.snd‖ ^ 2` is `C¹` everywhere on
`WithLp 2 (E × E)`. -/
theorem contDiff_one_quadDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K α : ℝ) :
    ContDiff ℝ 1 (fun w : WithLp 2 (E × E) ↦ (K / (2 * α ^ 2)) * ‖w.fst - w.snd‖ ^ 2) := by
  let diffMap : WithLp 2 (E × E) →L[ℝ] E := WithLp.fstL 2 ℝ E E - WithLp.sndL 2 ℝ E E
  have hfun :
      (fun w : WithLp 2 (E × E) ↦ (K / (2 * α ^ 2)) * ‖w.fst - w.snd‖ ^ 2) =
        fun w ↦ (K / (2 * α ^ 2)) * ‖diffMap w‖ ^ 2 := rfl
  rw [hfun]
  exact contDiff_const.mul ((contDiff_norm_sq ℝ).comp diffMap.contDiff)

/-- Exact Fréchet derivative of `(K / (2 * α ^ 2)) * ‖w.fst - w.snd‖ ^ 2` on
`WithLp 2 (E × E)`. -/
theorem hasFDerivAt_quadDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K α : ℝ) (w : WithLp 2 (E × E)) :
    HasFDerivAt (fun z : WithLp 2 (E × E) ↦ (K / (2 * α ^ 2)) * ‖z.fst - z.snd‖ ^ 2)
      (((K / α ^ 2) • innerSL ℝ (w.fst - w.snd)).comp
        (WithLp.fstL 2 ℝ E E - WithLp.sndL 2 ℝ E E)) w := by
  let diffMap : WithLp 2 (E × E) →L[ℝ] E := WithLp.fstL 2 ℝ E E - WithLp.sndL 2 ℝ E E
  have hdiff : HasFDerivAt diffMap diffMap w := diffMap.hasFDerivAt
  have hsq : HasFDerivAt (fun z : WithLp 2 (E × E) ↦ ‖diffMap z‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ (w.fst - w.snd)).comp diffMap) w := hdiff.norm_sq
  have hmul := hsq.const_mul (K / (2 * α ^ 2))
  have hder :
      (K / (2 * α ^ 2)) • ((2 : ℕ) • (innerSL ℝ (w.fst - w.snd)).comp diffMap) =
        ((K / α ^ 2) • innerSL ℝ (w.fst - w.snd)).comp diffMap := by
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, diffMap, sub_apply, WithLp.fstL_apply,
      WithLp.sndL_apply]
    have hconst : (K / (2 * α ^ 2)) * 2 = K / α ^ 2 := by
      by_cases hα : α = 0
      · simp [hα]
      · field_simp
    rw [← mul_assoc, hconst]
  change HasFDerivAt (fun z : WithLp 2 (E × E) ↦ (K / (2 * α ^ 2)) * ‖diffMap z‖ ^ 2)
    (((K / α ^ 2) • innerSL ℝ (w.fst - w.snd)).comp diffMap) w
  rwa [← hder]

/-- Exact characterization of `VariationalAnalysis.limitingSubdiff (regObjFun T s K α) w` via the
`inl` and `inr` coordinate embeddings into `WithLp 2 (E × E)`. -/
theorem mem_limitingSubdiff_regObjFun_iff
    {T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)}
    {s : Fin M → ℝ} {K α : ℝ}
    {w : WithLp 2 (EuclideanSpace ℝ (Fin M ⊕ Fin M) × EuclideanSpace ℝ (Fin M ⊕ Fin M))}
    {ξ : WithLp 2 (EuclideanSpace ℝ (Fin M ⊕ Fin M) ×
      EuclideanSpace ℝ (Fin M ⊕ Fin M)) →L[ℝ] ℝ} :
    ξ ∈ VariationalAnalysis.limitingSubdiff (regObjFun T s K α) w ↔
      ξ.comp (((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin M ⊕ Fin M))
          (EuclideanSpace ℝ (Fin M ⊕ Fin M))).symm :
            (EuclideanSpace ℝ (Fin M ⊕ Fin M) × EuclideanSpace ℝ (Fin M ⊕ Fin M)) →L[ℝ]
              WithLp 2 (EuclideanSpace ℝ (Fin M ⊕ Fin M) ×
                EuclideanSpace ℝ (Fin M ⊕ Fin M))).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin M ⊕ Fin M))
            (EuclideanSpace ℝ (Fin M ⊕ Fin M)))) -
          (K / α ^ 2) • innerSL ℝ (w.fst - w.snd) ∈
        VariationalAnalysis.limitingSubdiff (realObjFun T s) w.fst ∧
      ξ.comp (((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin M ⊕ Fin M))
          (EuclideanSpace ℝ (Fin M ⊕ Fin M))).symm :
            (EuclideanSpace ℝ (Fin M ⊕ Fin M) × EuclideanSpace ℝ (Fin M ⊕ Fin M)) →L[ℝ]
              WithLp 2 (EuclideanSpace ℝ (Fin M ⊕ Fin M) ×
                EuclideanSpace ℝ (Fin M ⊕ Fin M))).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin M ⊕ Fin M))
            (EuclideanSpace ℝ (Fin M ⊕ Fin M)))) =
        (K / α ^ 2) • innerSL ℝ (w.snd - w.fst) := by
  let E := EuclideanSpace ℝ (Fin M ⊕ Fin M)
  have hfun :
      regObjFun T s K α = fun z : WithLp 2 (E × E) ↦
        realObjFun T s z.fst + (((K / (2 * α ^ 2)) * ‖z.fst - z.snd‖ ^ 2 : ℝ) : EReal) :=
    funext (regObjFun_def T s K α)
  let q : WithLp 2 (E × E) → ℝ := fun z ↦ (K / (2 * α ^ 2)) * ‖z.fst - z.snd‖ ^ 2
  have hq : ContDiffAt ℝ 1 q w := (contDiff_one_quadDiff K α).contDiffAt
  have hfd :
      fderiv ℝ q w =
        ((K / α ^ 2) • innerSL ℝ (w.fst - w.snd)).comp
          (WithLp.fstL 2 ℝ E E - WithLp.sndL 2 ℝ E E) :=
    (hasFDerivAt_quadDiff K α w).fderiv
  have hinl :
      (fderiv ℝ q w).comp
          (((WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm : E × E →L[ℝ] WithLp 2 (E × E)).comp
            (ContinuousLinearMap.inl ℝ E E)) =
        (K / α ^ 2) • innerSL ℝ (w.fst - w.snd) := by
    ext u
    simp [hfd]
  have hinr :
      (fderiv ℝ q w).comp
          (((WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm : E × E →L[ℝ] WithLp 2 (E × E)).comp
            (ContinuousLinearMap.inr ℝ E E)) =
        (K / α ^ 2) • innerSL ℝ (w.snd - w.fst) := by
    ext v
    simp only [hfd, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
      sub_apply, WithLp.fstL_apply, WithLp.sndL_apply,
      ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
      ContinuousLinearMap.inr_apply, WithLp.toLp_fst, WithLp.toLp_snd, zero_sub,
      innerSL_apply_apply, inner_neg_right, ← inner_neg_left, neg_sub]
  rw [hfun, VariationalAnalysis.mem_limitingSubdiff_withLp_fst_add_coe_iff hq,
    ContinuousLinearMap.sub_comp, hinl, hinr]

/-- Constructive limiting subgradient of `regObjFun T s K α` at `(y, z)` when
`y ∈ realCoeffSubspace T \ realNonregSet s`. -/
theorem regSubgrad_mem_limitingSubdiff
    {T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)}
    {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i) (K α : ℝ)
    {y : EuclideanSpace ℝ (Fin M ⊕ Fin M)} (hy_sub : y ∈ realCoeffSubspace T)
    (hy_reg : y ∉ realNonregSet s) (z : EuclideanSpace ℝ (Fin M ⊕ Fin M)) :
    innerSL ℝ (WithLp.toLp 2
        ((y - realProjC1 T (realProjC2 s y)) + (K / α ^ 2) • (y - z),
          (K / α ^ 2) • (z - y))) ∈
      VariationalAnalysis.limitingSubdiff (regObjFun T s K α) (WithLp.toLp 2 (y, z)) := by
  let E := EuclideanSpace ℝ (Fin M ⊕ Fin M)
  rw [mem_limitingSubdiff_regObjFun_iff]
  have hinl :
      (innerSL ℝ (WithLp.toLp 2
          ((y - realProjC1 T (realProjC2 s y)) + (K / α ^ 2) • (y - z),
            (K / α ^ 2) • (z - y)))).comp
          (((WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm : E × E →L[ℝ] WithLp 2 (E × E)).comp
            (ContinuousLinearMap.inl ℝ E E)) -
          (K / α ^ 2) • innerSL ℝ (y - z) =
        innerSL ℝ (y - realProjC1 T (realProjC2 s y)) := by
    ext u
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      smul_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
      WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.inl_apply,
      innerSL_apply_apply, WithLp.prod_inner_apply,
      inner_zero_right, add_zero, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
    ring
  have hinr :
      (innerSL ℝ (WithLp.toLp 2
          ((y - realProjC1 T (realProjC2 s y)) + (K / α ^ 2) • (y - z),
            (K / α ^ 2) • (z - y)))).comp
          (((WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm : E × E →L[ℝ] WithLp 2 (E × E)).comp
            (ContinuousLinearMap.inr ℝ E E)) =
        (K / α ^ 2) • innerSL ℝ (z - y) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
      ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
      ContinuousLinearMap.inr_apply, innerSL_apply_apply, WithLp.prod_inner_apply,
      inner_zero_right, zero_add, inner_smul_left, starRingEnd_apply, star_trivial]
  refine ⟨?_, ?_⟩
  · rw [WithLp.toLp_fst, WithLp.toLp_snd, hinl]
    exact realProjC2_sub_realProjC1_realProjC2_mem_limitingSubdiff hs hy_sub hy_reg
  · rw [WithLp.toLp_fst, WithLp.toLp_snd]
    exact hinr

/-- Operator norm bound for the Riesz dual of a pair `(u, v)` in `WithLp 2 (E × E)`. -/
theorem norm_innerSL_toLp_prod_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) :
    ‖innerSL ℝ (WithLp.toLp 2 (u, v))‖ ≤ ‖u‖ + ‖v‖ := by
  rw [innerSL_apply_norm ℝ _]
  have hsplit : WithLp.toLp 2 (u, v) = WithLp.toLp 2 (u, (0 : E)) + WithLp.toLp 2 ((0 : E), v) := by
    apply (WithLp.equiv 2 (E × E)).injective
    apply Prod.ext <;> simp
  calc ‖WithLp.toLp 2 (u, v)‖
      = ‖WithLp.toLp 2 (u, (0 : E)) + WithLp.toLp 2 ((0 : E), v)‖ := by rw [hsplit]
    _ ≤ ‖WithLp.toLp 2 (u, (0 : E))‖ + ‖WithLp.toLp 2 ((0 : E), v)‖ := norm_add_le _ _
    _ = ‖u‖ + ‖v‖ := by rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]

/-- Distance-to-zero bound for the limiting subdifferential of `regObjFun T s K α` at
`(y, z)` when `y ∈ realCoeffSubspace T \ realNonregSet s`. -/
theorem infDist_zero_limitingSubdiff_regObjFun_le
    {T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)}
    {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i) (K α : ℝ)
    {y : EuclideanSpace ℝ (Fin M ⊕ Fin M)} (hy_sub : y ∈ realCoeffSubspace T)
    (hy_reg : y ∉ realNonregSet s) (z : EuclideanSpace ℝ (Fin M ⊕ Fin M)) :
    Metric.infDist (0 : WithLp 2 (EuclideanSpace ℝ (Fin M ⊕ Fin M) ×
        EuclideanSpace ℝ (Fin M ⊕ Fin M)) →L[ℝ] ℝ)
        (VariationalAnalysis.limitingSubdiff (regObjFun T s K α) (WithLp.toLp 2 (y, z))) ≤
      ‖(y - realProjC1 T (realProjC2 s y)) + (K / α ^ 2) • (y - z)‖ +
        |K / α ^ 2| * ‖z - y‖ := by
  have hmem := regSubgrad_mem_limitingSubdiff hs K α hy_sub hy_reg z
  have h1 :
      Metric.infDist (0 : WithLp 2 (EuclideanSpace ℝ (Fin M ⊕ Fin M) ×
          EuclideanSpace ℝ (Fin M ⊕ Fin M)) →L[ℝ] ℝ)
          (VariationalAnalysis.limitingSubdiff (regObjFun T s K α) (WithLp.toLp 2 (y, z))) ≤
        ‖innerSL ℝ (WithLp.toLp 2
          ((y - realProjC1 T (realProjC2 s y)) + (K / α ^ 2) • (y - z),
            (K / α ^ 2) • (z - y)))‖ :=
    (Metric.infDist_le_dist_of_mem hmem).trans_eq (by rw [dist_zero_left, innerSL_apply_norm ℝ])
  have h2 := norm_innerSL_toLp_prod_le
    ((y - realProjC1 T (realProjC2 s y)) + (K / α ^ 2) • (y - z))
    ((K / α ^ 2) • (z - y))
  rw [norm_smul, Real.norm_eq_abs] at h2
  exact h1.trans h2

/-- Complex-coordinate subgradient distance estimate for `regObjFun T s K α` at
`(complexToRealIso M c, complexToRealIso M t)` when `c ∈ coeffSubspace T \ nonregSet s`. -/
theorem infDist_zero_limitingSubdiff_regObjFun_complexToRealIso_le
    {T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)}
    {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i) (K α : ℝ)
    {c : EuclideanSpace ℂ (Fin M)} (hc_sub : c ∈ coeffSubspace T)
    (hc_reg : c ∉ nonregSet s) (t : EuclideanSpace ℂ (Fin M)) :
    Metric.infDist (0 : WithLp 2 (EuclideanSpace ℝ (Fin M ⊕ Fin M) ×
        EuclideanSpace ℝ (Fin M ⊕ Fin M)) →L[ℝ] ℝ)
        (VariationalAnalysis.limitingSubdiff (regObjFun T s K α)
          (WithLp.toLp 2 (complexToRealIso M c, complexToRealIso M t))) ≤
      ‖(c - projC1 T (projC2 s c)) + ((K / α ^ 2 : ℝ) : ℂ) • (c - t)‖ +
        |K / α ^ 2| * ‖t - c‖ := by
  have hy_sub : complexToRealIso M c ∈ realCoeffSubspace T :=
    complexToRealIso_mem_realCoeffSubspace_iff.2 hc_sub
  have hy_reg : complexToRealIso M c ∉ realNonregSet s := by
    simpa [complexToRealIso_mem_realNonregSet_iff] using hc_reg
  have hle := infDist_zero_limitingSubdiff_regObjFun_le hs K α hy_sub hy_reg (complexToRealIso M t)
  have hproj :
      realProjC1 T (realProjC2 s (complexToRealIso M c)) =
        complexToRealIso M (projC1 T (projC2 s c)) := by
    rw [realProjC2_apply, (complexToRealIso M).symm_apply_apply, complexToRealIso_projC1]
  have hfst :
      complexToRealIso M c - realProjC1 T (realProjC2 s (complexToRealIso M c)) +
          (K / α ^ 2) • (complexToRealIso M c - complexToRealIso M t) =
        complexToRealIso M ((c - projC1 T (projC2 s c)) + ((K / α ^ 2 : ℝ) : ℂ) • (c - t)) := by
    rw [hproj, map_add, map_sub, complexToRealIso_real_smul, map_sub]
  have hsnd : complexToRealIso M t - complexToRealIso M c = complexToRealIso M (t - c) :=
    (map_sub _ _ _).symm
  rwa [hfst, hsnd, norm_complexToRealIso, norm_complexToRealIso] at hle

end RegObjSubdiff

/-! ### Semialgebraicity and Kurdyka–Łojasiewicz property of `realObjFun` and `regObjFun` -/

section SemialgebraicKL

/-- Continuous linear equivalence identifying `Fin (M + M) → ℝ` with
`EuclideanSpace ℝ (Fin M ⊕ Fin M)`. -/
noncomputable def realCoordEquiv (M : ℕ) :
    (Fin (M + M) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin M ⊕ Fin M) where
  toFun x := WithLp.toLp 2 (x ∘ finSumFinEquiv)
  invFun y := y.ofLp ∘ finSumFinEquiv.symm
  left_inv x := by ext i; simp
  right_inv y := by ext j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun :=
    (PiLp.continuous_toLp 2 (fun _ : Fin M ⊕ Fin M ↦ ℝ)).comp
      (continuous_pi fun j ↦ continuous_apply (finSumFinEquiv j))
  continuous_invFun :=
    continuous_pi fun i ↦
      (PiLp.continuous_apply 2 (fun _ : Fin M ⊕ Fin M ↦ ℝ) (finSumFinEquiv.symm i)).comp
        continuous_id

/-- Pointwise evaluation formula for `realCoordEquiv`. -/
theorem realCoordEquiv_apply (M : ℕ) (x : Fin (M + M) → ℝ) :
    realCoordEquiv M x = WithLp.toLp 2 (x ∘ finSumFinEquiv) := rfl

/-- Real-part (`Sum.inl`) coordinate evaluation of `realCoordEquiv`. -/
@[simp]
theorem realCoordEquiv_apply_inl (M : ℕ) (x : Fin (M + M) → ℝ) (i : Fin M) :
    realCoordEquiv M x (Sum.inl i) = x (Fin.castAdd M i) := rfl

/-- Imaginary-part (`Sum.inr`) coordinate evaluation of `realCoordEquiv`. -/
@[simp]
theorem realCoordEquiv_apply_inr (M : ℕ) (x : Fin (M + M) → ℝ) (i : Fin M) :
    realCoordEquiv M x (Sum.inr i) = x (Fin.natAdd M i) := rfl

/-- Left-half (`Fin.castAdd`) coordinate evaluation of `(realCoordEquiv M).symm`. -/
@[simp]
theorem realCoordEquiv_symm_apply_castAdd (M : ℕ) (y : EuclideanSpace ℝ (Fin M ⊕ Fin M))
    (i : Fin M) :
    (realCoordEquiv M).symm y (Fin.castAdd M i) = y (Sum.inl i) := by
  change y.ofLp (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = y (Sum.inl i)
  rw [Equiv.symm_apply_apply]

/-- Right-half (`Fin.addNat`) coordinate evaluation of `(realCoordEquiv M).symm`. -/
@[simp]
theorem realCoordEquiv_symm_apply_addNat (M : ℕ) (y : EuclideanSpace ℝ (Fin M ⊕ Fin M))
    (i : Fin M) :
    (realCoordEquiv M).symm y (i.addNat M) = y (Sum.inr i) := by
  rw [← Fin.natAdd_eq_addNat]
  change y.ofLp (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) = y (Sum.inr i)
  rw [Equiv.symm_apply_apply]

/-- Continuous linear equivalence identifying `Fin ((M + M) + (M + M)) → ℝ` with
`WithLp 2 (EuclideanSpace ℝ (Fin M ⊕ Fin M) × EuclideanSpace ℝ (Fin M ⊕ Fin M))`. -/
noncomputable def regCoordEquiv (M : ℕ) :
    (Fin ((M + M) + (M + M)) → ℝ) ≃L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin M ⊕ Fin M) × EuclideanSpace ℝ (Fin M ⊕ Fin M)) where
  toFun w :=
    WithLp.toLp 2
      (realCoordEquiv M (w ∘ Fin.castAdd (M + M)),
        realCoordEquiv M (w ∘ Fin.natAdd (M + M)))
  invFun p k :=
    if h : (k : ℕ) < M + M then (realCoordEquiv M).symm p.fst ⟨k, h⟩
    else (realCoordEquiv M).symm p.snd ⟨k - (M + M), Nat.sub_lt_left_of_lt_add (not_lt.1 h) k.isLt⟩
  left_inv w := by
    ext k
    dsimp only
    split_ifs with h
    · have hk : Fin.castAdd (M + M) ⟨(k : ℕ), h⟩ = k := by ext; rfl
      have h' : (realCoordEquiv M).symm (realCoordEquiv M (w ∘ Fin.castAdd (M + M))) =
          w ∘ Fin.castAdd (M + M) :=
        (realCoordEquiv M).symm_apply_apply _
      have hev := congrFun h' ⟨(k : ℕ), h⟩
      change ((realCoordEquiv M).symm
        (realCoordEquiv M (w ∘ Fin.castAdd (M + M)))) ⟨(k : ℕ), h⟩ = w k
      rw [hev, Function.comp_apply, hk]
    · have hk : Fin.natAdd (M + M)
          ⟨(k : ℕ) - (M + M), Nat.sub_lt_left_of_lt_add (not_lt.1 h) k.isLt⟩ = k := by
        ext
        exact Nat.add_sub_of_le (not_lt.1 h)
      have h' : (realCoordEquiv M).symm (realCoordEquiv M (w ∘ Fin.natAdd (M + M))) =
          w ∘ Fin.natAdd (M + M) :=
        (realCoordEquiv M).symm_apply_apply _
      have hev := congrFun h' ⟨(k : ℕ) - (M + M), Nat.sub_lt_left_of_lt_add (not_lt.1 h) k.isLt⟩
      change ((realCoordEquiv M).symm (realCoordEquiv M (w ∘ Fin.natAdd (M + M))))
        ⟨(k : ℕ) - (M + M), Nat.sub_lt_left_of_lt_add (not_lt.1 h) k.isLt⟩ = w k
      rw [hev, Function.comp_apply, hk]
  right_inv p := by
    apply (WithLp.equiv 2
      (EuclideanSpace ℝ (Fin M ⊕ Fin M) × EuclideanSpace ℝ (Fin M ⊕ Fin M))).injective
    apply Prod.ext
    · change realCoordEquiv M _ = p.fst
      rw [← (realCoordEquiv M).apply_symm_apply p.fst]
      refine congrArg (realCoordEquiv M) (funext fun i ↦ ?_)
      change (if h : (Fin.castAdd (M + M) i : ℕ) < M + M then
          (realCoordEquiv M).symm p.fst ⟨(Fin.castAdd (M + M) i : ℕ), h⟩
        else (realCoordEquiv M).symm p.snd
          ⟨(Fin.castAdd (M + M) i : ℕ) - (M + M),
            Nat.sub_lt_left_of_lt_add (not_lt.1 h) (Fin.castAdd (M + M) i).isLt⟩) =
        (realCoordEquiv M).symm p.fst i
      split_ifs with h
      · rfl
      · exact absurd i.isLt h
    · change realCoordEquiv M _ = p.snd
      rw [← (realCoordEquiv M).apply_symm_apply p.snd]
      refine congrArg (realCoordEquiv M) (funext fun i ↦ ?_)
      change (if h : (Fin.natAdd (M + M) i : ℕ) < M + M then
          (realCoordEquiv M).symm p.fst ⟨(Fin.natAdd (M + M) i : ℕ), h⟩
        else (realCoordEquiv M).symm p.snd
          ⟨(Fin.natAdd (M + M) i : ℕ) - (M + M),
            Nat.sub_lt_left_of_lt_add (not_lt.1 h) (Fin.natAdd (M + M) i).isLt⟩) =
        (realCoordEquiv M).symm p.snd i
      split_ifs with h
      · exact absurd h (by simp [Fin.natAdd])
      · exact congrArg ((realCoordEquiv M).symm p.snd) (Fin.ext (by simp [Fin.natAdd]))
  map_add' w₁ w₂ := by
    apply (WithLp.equiv 2
      (EuclideanSpace ℝ (Fin M ⊕ Fin M) × EuclideanSpace ℝ (Fin M ⊕ Fin M))).injective
    apply Prod.ext <;>
    · change realCoordEquiv M _ = realCoordEquiv M _ + realCoordEquiv M _
      rw [← map_add]
      rfl
  map_smul' r w := by
    apply (WithLp.equiv 2
      (EuclideanSpace ℝ (Fin M ⊕ Fin M) × EuclideanSpace ℝ (Fin M ⊕ Fin M))).injective
    apply Prod.ext <;>
    · change realCoordEquiv M _ = r • realCoordEquiv M _
      rw [← map_smul]
      rfl
  continuous_toFun :=
    (WithLp.prod_continuous_toLp 2 (EuclideanSpace ℝ (Fin M ⊕ Fin M))
        (EuclideanSpace ℝ (Fin M ⊕ Fin M))).comp
      (((realCoordEquiv M).continuous.comp
          (continuous_pi fun i ↦ continuous_apply (Fin.castAdd (M + M) i))).prodMk
        ((realCoordEquiv M).continuous.comp
          (continuous_pi fun i ↦ continuous_apply (Fin.natAdd (M + M) i))))
  continuous_invFun := by
    refine continuous_pi fun k ↦ ?_
    split_ifs with h
    · exact (continuous_apply _).comp
        ((realCoordEquiv M).symm.continuous.comp
          (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin M ⊕ Fin M))
            (EuclideanSpace ℝ (Fin M ⊕ Fin M))).continuous)
    · exact (continuous_apply _).comp
        ((realCoordEquiv M).symm.continuous.comp
          (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin M ⊕ Fin M))
            (EuclideanSpace ℝ (Fin M ⊕ Fin M))).continuous)

/-- Pointwise evaluation formula for `regCoordEquiv`. -/
theorem regCoordEquiv_apply (M : ℕ) (w : Fin ((M + M) + (M + M)) → ℝ) :
    regCoordEquiv M w =
      WithLp.toLp 2
        (realCoordEquiv M (w ∘ Fin.castAdd (M + M)),
          realCoordEquiv M (w ∘ Fin.natAdd (M + M))) := rfl

/-- First coordinate component of `regCoordEquiv`. -/
@[simp]
theorem regCoordEquiv_fst (M : ℕ) (w : Fin ((M + M) + (M + M)) → ℝ) :
    (regCoordEquiv M w).fst = realCoordEquiv M (w ∘ Fin.castAdd (M + M)) := rfl

/-- Second coordinate component of `regCoordEquiv`. -/
@[simp]
theorem regCoordEquiv_snd (M : ℕ) (w : Fin ((M + M) + (M + M)) → ℝ) :
    (regCoordEquiv M w).snd = realCoordEquiv M (w ∘ Fin.natAdd (M + M)) := rfl

/-- The linear subspace `realCoeffSubspace T` pulls back along `realCoordEquiv M` to a
semialgebraic subset of `Fin (M + M) → ℝ`. -/
theorem isSemialgebraic_realCoeffSubspace_preimage {L M : ℕ}
    (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)) :
    TauCeti.IsSemialgebraic
      {x : Fin (M + M) → ℝ | realCoordEquiv M x ∈ realCoeffSubspace T} := by
  let Treal : (Fin (L + L) → ℝ) →ₗ[ℝ] (Fin (M + M) → ℝ) :=
    (realCoordEquiv M).symm.toLinearMap.comp
      (((complexToRealIso M).toLinearEquiv.toLinearMap.comp
        (T.restrictScalars ℝ)).comp
        ((complexToRealIso L).symm.toLinearEquiv.toLinearMap.comp
          (realCoordEquiv L).toLinearMap))
  have hmem_iff (x : Fin (M + M) → ℝ) :
      realCoordEquiv M x ∈ realCoeffSubspace T ↔ ∃ u : Fin (L + L) → ℝ, Treal u = x := by
    rw [mem_realCoeffSubspace_iff, mem_coeffSubspace_iff]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨(realCoordEquiv L).symm (complexToRealIso L z), ?_⟩
      apply (realCoordEquiv M).injective
      change realCoordEquiv M ((realCoordEquiv M).symm (complexToRealIso M
          (T ((complexToRealIso L).symm (realCoordEquiv L
            ((realCoordEquiv L).symm (complexToRealIso L z))))))) = realCoordEquiv M x
      rw [(realCoordEquiv M).apply_symm_apply, (realCoordEquiv L).apply_symm_apply,
        (complexToRealIso L).symm_apply_apply, hz, (complexToRealIso M).apply_symm_apply]
    · rintro ⟨u, rfl⟩
      refine ⟨(complexToRealIso L).symm (realCoordEquiv L u), ?_⟩
      change T ((complexToRealIso L).symm (realCoordEquiv L u)) =
        (complexToRealIso M).symm (realCoordEquiv M ((realCoordEquiv M).symm
          (complexToRealIso M (T ((complexToRealIso L).symm (realCoordEquiv L u))))))
      rw [(realCoordEquiv M).apply_symm_apply, (complexToRealIso M).symm_apply_apply]
  let P : Fin (M + M) → MvPolynomial (Fin (M + M) ⊕ Fin (L + L)) ℝ :=
    fun j ↦ (∑ k : Fin (L + L),
      MvPolynomial.C (Treal (Pi.single k 1) j) * MvPolynomial.X (Sum.inr k)) -
        MvPolynomial.X (Sum.inl j)
  have hS_eq :
      {x : Fin (M + M) → ℝ | realCoordEquiv M x ∈ realCoeffSubspace T} =
        {x : Fin (M + M) → ℝ | ∃ u : Fin (L + L) → ℝ,
          Sum.elim x u ∈ ⋂ j : Fin (M + M),
            {z : Fin (M + M) ⊕ Fin (L + L) → ℝ | MvPolynomial.eval z (P j) = 0}} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hmem_iff]
    refine exists_congr fun u ↦ ?_
    rw [Set.mem_iInter, funext_iff]
    refine forall_congr' fun j ↦ ?_
    have heval :
        MvPolynomial.eval (Sum.elim x u) (P j) = Treal u j - x j := by
      simp only [P, map_sub, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Sum.elim_inr, Sum.elim_inl, sub_left_inj]
      have hu_decomp : u = ∑ k : Fin (L + L), u k • Pi.single k (1 : ℝ) := by
        ext r
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hu_decomp, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    simp [heval, sub_eq_zero]
  rw [hS_eq]
  exact (TauCeti.IsSemialgebraic.iInter fun j ↦
    TauCeti.isSemialgebraic_eval_eq_zero (P j)).setOf_exists_sumElim

/-- Under `∀ i, 0 ≤ s i`, the real-coordinate map `x ↦ (1 / 2) * d_{C₂}(realCoordEquiv M x)^2`
is `TauCeti.IsSemialgebraicMap`. -/
theorem isSemialgebraicMap_half_infDist_sq_comp {M : ℕ} {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i) :
    TauCeti.IsSemialgebraicMap
      (fun (x : Fin (M + M) → ℝ) (_ : Unit) ↦
        (1 / 2 : ℝ) * Metric.infDist (realCoordEquiv M x) (realMagSet s) ^ 2) := by
  rw [TauCeti.isSemialgebraicMap_def]
  let Psq : Fin M → MvPolynomial ((Fin (M + M) ⊕ Unit) ⊕ Fin M) ℝ :=
    fun i ↦ MvPolynomial.X (Sum.inr i) ^ 2 -
      (MvPolynomial.X (Sum.inl (Sum.inl (Fin.castAdd M i))) ^ 2 +
        MvPolynomial.X (Sum.inl (Sum.inl (Fin.natAdd M i))) ^ 2)
  let Psum : MvPolynomial ((Fin (M + M) ⊕ Unit) ⊕ Fin M) ℝ :=
    MvPolynomial.C (1 / 2 : ℝ) *
        (∑ i : Fin M, (MvPolynomial.X (Sum.inr i) - MvPolynomial.C (s i)) ^ 2) -
      MvPolynomial.X (Sum.inl (Sum.inr ()))
  let A : Set ((Fin (M + M) ⊕ Unit) ⊕ Fin M → ℝ) :=
    (⋂ i : Fin M,
        {w | 0 ≤ MvPolynomial.eval w (MvPolynomial.X (Sum.inr i) :
          MvPolynomial ((Fin (M + M) ⊕ Unit) ⊕ Fin M) ℝ)}) ∩
      ((⋂ i : Fin M, {w | MvPolynomial.eval w (Psq i) = 0}) ∩
        {w | MvPolynomial.eval w Psum = 0})
  have hA : TauCeti.IsSemialgebraic A :=
    (TauCeti.IsSemialgebraic.iInter fun i ↦
      TauCeti.isSemialgebraic_eval_nonneg (MvPolynomial.X (Sum.inr i))).inter
      ((TauCeti.IsSemialgebraic.iInter fun i ↦ TauCeti.isSemialgebraic_eval_eq_zero (Psq i)).inter
        (TauCeti.isSemialgebraic_eval_eq_zero Psum))
  convert hA.setOf_exists_sumElim using 1
  ext z
  rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
  simp only [Set.mem_univ, true_and, Set.mem_ofPred_eq, A, Set.mem_inter_iff, Set.mem_iInter]
  rw [half_infDist_realMagSet_sq_eq_sum hs]
  simp only [realCoordEquiv_apply_inl, realCoordEquiv_apply_inr]
  constructor
  · intro hval
    refine ⟨fun i ↦ Real.sqrt
        ((z ∘ Sum.inl) (Fin.castAdd M i) ^ 2 + (z ∘ Sum.inl) (Fin.natAdd M i) ^ 2), ?_, ?_, ?_⟩
    · intro i
      simp
    · intro i
      simp only [Psq, map_sub, map_add, map_pow, MvPolynomial.eval_X, Sum.elim_inr, Sum.elim_inl,
        Function.comp_apply, sub_eq_zero]
      exact Real.sq_sqrt (by positivity)
    · simp only [Psum, map_sub, map_mul, map_sum, map_pow, MvPolynomial.eval_C,
        MvPolynomial.eval_X, Sum.elim_inr, Sum.elim_inl, sub_eq_zero]
      rwa [Finset.mul_sum]
  · rintro ⟨r, hnonneg, hsq, hsum⟩
    simp only [Psq, map_sub, map_add, map_pow, MvPolynomial.eval_X, Sum.elim_inr, Sum.elim_inl,
      sub_eq_zero] at hsq
    simp only [Psum, map_sub, map_mul, map_sum, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Sum.elim_inr, Sum.elim_inl, sub_eq_zero] at hsum
    have hr :
        ∀ i : Fin M,
          r i = Real.sqrt
            ((z ∘ Sum.inl) (Fin.castAdd M i) ^ 2 + (z ∘ Sum.inl) (Fin.natAdd M i) ^ 2) := by
      intro i
      have hi_nonneg : 0 ≤ r i := by simpa using hnonneg i
      have hsq_i : r i ^ 2 =
          (z ∘ Sum.inl) (Fin.castAdd M i) ^ 2 + (z ∘ Sum.inl) (Fin.natAdd M i) ^ 2 := hsq i
      rw [← hsq_i, Real.sqrt_sq hi_nonneg]
    rw [← hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hr i]

/-- Under `∀ i, 0 ≤ s i`, `(1 / 2) * d_{C₂}^2` pulled back along `realCoordEquiv M` is
`VariationalAnalysis.IsSemialgebraicEReal`. -/
theorem isSemialgebraicEReal_half_infDist_sq_comp {M : ℕ} {s : Fin M → ℝ} (hs : ∀ i, 0 ≤ s i) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun x : Fin (M + M) → ℝ ↦
        (((1 / 2 : ℝ) * Metric.infDist (realCoordEquiv M x) (realMagSet s) ^ 2 : ℝ) : EReal)) :=
  VariationalAnalysis.isSemialgebraicEReal_coe (isSemialgebraicMap_half_infDist_sq_comp hs)

private theorem isSemialgebraicEReal_half_infDist_sq_comp_all {M : ℕ} (s : Fin M → ℝ) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun x : Fin (M + M) → ℝ ↦
        (((1 / 2 : ℝ) * Metric.infDist (realCoordEquiv M x) (realMagSet s) ^ 2 : ℝ) : EReal)) := by
  by_cases hs : ∀ i, 0 ≤ s i
  · exact isSemialgebraicEReal_half_infDist_sq_comp hs
  · have hemp : realMagSet s = ∅ :=
      Set.not_nonempty_iff_eq_empty.1 ((nonempty_realMagSet_iff s).not.2 hs)
    have hfun :
        (fun x : Fin (M + M) → ℝ ↦
          (((1 / 2 : ℝ) * Metric.infDist (realCoordEquiv M x) (realMagSet s) ^ 2 : ℝ) : EReal)) =
          fun _ ↦ ((0 : ℝ) : EReal) := by
      ext x
      simp [hemp]
    rw [hfun]
    exact VariationalAnalysis.isSemialgebraicEReal_const 0

/-- `realObjFun T s` pulled back along `realCoordEquiv M` is `IsSemialgebraicEReal`. -/
theorem isSemialgebraicEReal_realObjFun {L M : ℕ}
    (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)) (s : Fin M → ℝ) :
    VariationalAnalysis.IsSemialgebraicEReal (realObjFun T s ∘ realCoordEquiv M) := by
  have hfun :
      realObjFun T s ∘ realCoordEquiv M = fun x : Fin (M + M) → ℝ ↦
        VariationalAnalysis.charIndicator
            {z : Fin (M + M) → ℝ | realCoordEquiv M z ∈ realCoeffSubspace T} x +
          (((1 / 2 : ℝ) * Metric.infDist (realCoordEquiv M x) (realMagSet s) ^ 2 : ℝ) : EReal) := by
    ext x
    rw [Function.comp_apply, realObjFun_def]
    congr 1
    by_cases hx : realCoordEquiv M x ∈ realCoeffSubspace T
    · have hx' : x ∈ {z : Fin (M + M) → ℝ | realCoordEquiv M z ∈ realCoeffSubspace T} := hx
      rw [VariationalAnalysis.charIndicator_of_mem hx,
        VariationalAnalysis.charIndicator_of_mem hx']
    · have hx' : x ∉ {z : Fin (M + M) → ℝ | realCoordEquiv M z ∈ realCoeffSubspace T} := hx
      rw [VariationalAnalysis.charIndicator_of_notMem hx,
        VariationalAnalysis.charIndicator_of_notMem hx']
  rw [hfun]
  exact VariationalAnalysis.isSemialgebraicEReal_add
    (VariationalAnalysis.isSemialgebraicEReal_charIndicator
      (isSemialgebraic_realCoeffSubspace_preimage T))
    (isSemialgebraicEReal_half_infDist_sq_comp_all s)

/-- `regObjFun T s K α` pulled back along `regCoordEquiv M` is `IsSemialgebraicEReal`. -/
theorem isSemialgebraicEReal_regObjFun {L M : ℕ}
    (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)) (s : Fin M → ℝ) (K α : ℝ) :
    VariationalAnalysis.IsSemialgebraicEReal (regObjFun T s K α ∘ regCoordEquiv M) := by
  let Pquad : MvPolynomial (Fin ((M + M) + (M + M))) ℝ :=
    MvPolynomial.C (K / (2 * α ^ 2)) *
      ∑ j : Fin (M + M),
        (MvPolynomial.X (Fin.castAdd (M + M) j) - MvPolynomial.X (Fin.natAdd (M + M) j)) ^ 2
  have hnorm_sq : ∀ w : Fin ((M + M) + (M + M)) → ℝ,
      ‖(regCoordEquiv M w).fst - (regCoordEquiv M w).snd‖ ^ 2 =
        ∑ j : Fin (M + M),
          (w (Fin.castAdd (M + M) j) - w (Fin.natAdd (M + M) j)) ^ 2 := by
    intro w
    rw [regCoordEquiv_fst, regCoordEquiv_snd, ← map_sub, EuclideanSpace.real_norm_sq_eq,
      Fintype.sum_sum_type]
    have hsum_left :
        ∑ i : Fin M,
            (realCoordEquiv M (w ∘ Fin.castAdd (M + M) - w ∘ Fin.natAdd (M + M)) (Sum.inl i)) ^ 2 +
          ∑ i : Fin M,
            (realCoordEquiv M (w ∘ Fin.castAdd (M + M) - w ∘ Fin.natAdd (M + M)) (Sum.inr i)) ^ 2 =
          ∑ j : Fin M ⊕ Fin M,
            (w (Fin.castAdd (M + M) (finSumFinEquiv j)) -
              w (Fin.natAdd (M + M) (finSumFinEquiv j))) ^ 2 := by
      simp only [Fintype.sum_sum_type, Pi.sub_apply, Function.comp_apply,
        realCoordEquiv_apply_inl, realCoordEquiv_apply_inr,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    rw [hsum_left]
    exact Fintype.sum_equiv finSumFinEquiv _
      (fun j ↦ (w (Fin.castAdd (M + M) j) - w (Fin.natAdd (M + M) j)) ^ 2) fun _ ↦ rfl
  have hfun :
      regObjFun T s K α ∘ regCoordEquiv M = fun w : Fin ((M + M) + (M + M)) → ℝ ↦
        (realObjFun T s ∘ realCoordEquiv M) (w ∘ Fin.castAdd (M + M)) +
          ((MvPolynomial.eval w Pquad : ℝ) : EReal) := by
    ext w
    rw [Function.comp_apply, regObjFun_def, hnorm_sq w, regCoordEquiv_fst]
    congr 1
    simp only [Pquad, map_mul, map_sum, map_pow, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [hfun]
  exact VariationalAnalysis.isSemialgebraicEReal_add
    (VariationalAnalysis.isSemialgebraicEReal_preimage_coord
      (isSemialgebraicEReal_realObjFun T s) (Fin.castAdd (M + M)))
    (VariationalAnalysis.isSemialgebraicEReal_mvPolynomial Pquad)

/-- `realObjFun T s` is a subdifferential Kurdyka–Łojasiewicz function. -/
theorem isSubdiffKLFun_realObjFun {L M : ℕ}
    (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)) (s : Fin M → ℝ) :
    VariationalAnalysis.IsSubdiffKLFun (realObjFun T s) :=
  VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp
    (realCoordEquiv M) (isSemialgebraicEReal_realObjFun T s)

/-- `regObjFun T s K α` is a subdifferential Kurdyka–Łojasiewicz function. -/
theorem isSubdiffKLFun_regObjFun {L M : ℕ}
    (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)) (s : Fin M → ℝ) (K α : ℝ) :
    VariationalAnalysis.IsSubdiffKLFun (regObjFun T s K α) :=
  VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp
    (regCoordEquiv M) (isSemialgebraicEReal_regObjFun T s K α)

/-- `realObjFun T s` satisfies the local subdifferential Kurdyka–Łojasiewicz property at every
`y ∈ realCoeffSubspace T` (without requiring nonemptiness of `limitingSubdiff`). -/
theorem hasLocalSubdiffKLAt_realObjFun_of_mem {L M : ℕ}
    (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)) (s : Fin M → ℝ)
    {y : EuclideanSpace ℝ (Fin M ⊕ Fin M)} (hy : y ∈ realCoeffSubspace T) :
    VariationalAnalysis.HasLocalSubdiffKLAt (realObjFun T s) y := by
  have htop : (realObjFun T s ∘ realCoordEquiv M) ((realCoordEquiv M).symm y) ≠ ⊤ := by
    simpa [Function.comp_apply, (realCoordEquiv M).apply_symm_apply] using
      (realObjFun_ne_top_iff T s).2 hy
  have hloc := VariationalAnalysis.hasLocalSubdiffKLAt_of_isSemialgebraicEReal
    (isSemialgebraicEReal_realObjFun T s) htop
  simpa using (VariationalAnalysis.hasLocalSubdiffKLAt_comp_continuousLinearEquiv
    (realCoordEquiv M)).1 hloc

/-- `regObjFun T s K α` satisfies the local subdifferential Kurdyka–Łojasiewicz property at every
`w` with `w.fst ∈ realCoeffSubspace T` (without requiring nonemptiness of `limitingSubdiff`). -/
theorem hasLocalSubdiffKLAt_regObjFun_of_mem {L M : ℕ}
    (T : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)) (s : Fin M → ℝ) (K α : ℝ)
    {w : WithLp 2 (EuclideanSpace ℝ (Fin M ⊕ Fin M) × EuclideanSpace ℝ (Fin M ⊕ Fin M))}
    (hw : w.fst ∈ realCoeffSubspace T) :
    VariationalAnalysis.HasLocalSubdiffKLAt (regObjFun T s K α) w := by
  have hfst_top : realObjFun T s w.fst ≠ ⊤ := (realObjFun_ne_top_iff T s).2 hw
  have hw_top : regObjFun T s K α w ≠ ⊤ := by
    rw [regObjFun_def]
    exact EReal.add_ne_top hfst_top (EReal.coe_ne_top _)
  have htop : (regObjFun T s K α ∘ regCoordEquiv M) ((regCoordEquiv M).symm w) ≠ ⊤ := by
    simpa [Function.comp_apply, (regCoordEquiv M).apply_symm_apply] using hw_top
  have hloc := VariationalAnalysis.hasLocalSubdiffKLAt_of_isSemialgebraicEReal
    (isSemialgebraicEReal_regObjFun T s K α) htop
  simpa using (VariationalAnalysis.hasLocalSubdiffKLAt_comp_continuousLinearEquiv
    (regCoordEquiv M)).1 hloc

end SemialgebraicKL

end Papers.arxiv_2306_12504
