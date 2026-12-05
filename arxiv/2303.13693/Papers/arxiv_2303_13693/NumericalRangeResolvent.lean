module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Costabel, "Convergence of a simple
   discretization of the finite Hilbert transformation", arXiv:2303.13693,
   https://arxiv.org/abs/2303.13693v2, DOI: https://doi.org/10.1016/j.camwa.2023.09.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Papers.arxiv_2303_13693.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.RieszTransform.Kernel

/-!
# Numerical Range Resolvent Bounds and Spectral Theory of $A_\Omega$ (Section 2.1)

This module formalizes the continuous-operator half of Section 2.1 of Martin
Costabel's *Convergence of a simple discretization of the finite Hilbert transformation*
(`arXiv:2303.13693v2`):

1. **Numerical range resolvent bound and isometric compression
   (`\eqref{E:W(B)}`, `\eqref{E:resB}`)**:
   for a bounded linear operator `B : H →L[ℂ] H` on a complex Hilbert space and `lam : ℂ` outside
   `closure B.numericalRange`, `lam • 1 - B` is invertible with
   `‖(lam • 1 - B)⁻¹‖ ≤ (Metric.infDist lam B.numericalRange)⁻¹`, and compression along a linear
   isometry `V : H₀ →ₗᵢ[ℂ] H` shrinks the numerical range.
2. **Whole-line Hilbert transform (`A = i R_1`)**:
   `wholeLineHilbertOp` is a self-adjoint involution on $L^2(\mathbb{R}; \mathbb{C})$ with
   numerical range inside $[-1, 1]$.
3. **Finite Hilbert transform (`A_Ω = P_Ω A P_Ω^*`)**:
   `finiteHilbertOp a b` is self-adjoint on $L^2((a, b); \mathbb{C})$ with numerical range inside
   $[-1, 1]$ and, for $a < b$, spectrum and closure of numerical range equal to $[-1, 1]$,
   yielding the exact resolvent norm identity
   `‖(lam • 1 - A_Ω)⁻¹‖ = dist(lam, [-1, 1])⁻¹` for `lam ∉ [-1, 1]`.

## Main declarations

- `Papers.arxiv_2303_13693.unitRealIntervalℂ`
- `Papers.arxiv_2303_13693.numericalRange_isometry_compression`,
  `Papers.arxiv_2303_13693.isUnit_sub_of_notMem_closure_numericalRange`,
  `Papers.arxiv_2303_13693.norm_resolvent_le_infDist_numericalRange`,
  `Papers.arxiv_2303_13693.isUnit_sub_of_numericalRange_subset`,
  `Papers.arxiv_2303_13693.norm_resolvent_le_infDist_of_numericalRange_subset`,
  `Papers.arxiv_2303_13693.mem_spectrum_of_approx_eigen`,
  `Papers.arxiv_2303_13693.inv_infDist_le_norm_resolvent`.
- `Papers.arxiv_2303_13693.isSelfAdjoint_wholeLineHilbertOp`,
  `Papers.arxiv_2303_13693.wholeLineHilbertOp_comp_self`,
  `Papers.arxiv_2303_13693.norm_wholeLineHilbertOp_le`,
  `Papers.arxiv_2303_13693.numericalRange_wholeLineHilbertOp_subset`.
- `Papers.arxiv_2303_13693.isSelfAdjoint_finiteHilbertOp`,
  `Papers.arxiv_2303_13693.numericalRange_finiteHilbertOp_subset`,
  `Papers.arxiv_2303_13693.spectrum_finiteHilbertOp`,
  `Papers.arxiv_2303_13693.closure_numericalRange_finiteHilbertOp`,
  `Papers.arxiv_2303_13693.norm_resolvent_finiteHilbertOp_eq`.

## Source correspondence

- `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 2.1:
  - Eq. `\eqref{E:W(B)}`: `ContinuousLinearMap.numericalRange`
  - Eq. `\eqref{E:resB}`: `isUnit_sub_of_notMem_closure_numericalRange`,
    `norm_resolvent_le_infDist_numericalRange`
  - Proposition 2.1 (, continuous part of Eq. `\eqref{E:Res1D}`):
    `isSelfAdjoint_finiteHilbertOp`, `numericalRange_finiteHilbertOp_subset`,
    `spectrum_finiteHilbertOp`, `closure_numericalRange_finiteHilbertOp`,
    `norm_resolvent_finiteHilbertOp_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Interval FourierTransform Real
open MeasureTheory Set Filter Topology ContinuousLinearMap

namespace Papers.arxiv_2303_13693

/-- The closed interval `[-1, 1]` embedded in `ℂ`. -/
abbrev unitRealIntervalℂ : Set ℂ :=
  Complex.ofReal '' Icc (-1 : ℝ) 1

theorem isCompact_unitRealIntervalℂ : IsCompact unitRealIntervalℂ :=
  isCompact_Icc.image Complex.continuous_ofReal

theorem isClosed_unitRealIntervalℂ : IsClosed unitRealIntervalℂ :=
  isCompact_unitRealIntervalℂ.isClosed

theorem nonempty_unitRealIntervalℂ : unitRealIntervalℂ.Nonempty :=
  ⟨0, 0, by norm_num, by simp⟩

/-! ### 1. Numerical Range Resolvent Bound and Isometric Compression -/

section NumericalRangeResolvent

variable {H H₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]

/-- Compression of a bounded operator `B : H →L[ℂ] H` along a complex-linear isometry
`V : H₀ →ₗᵢ[ℂ] H` does not enlarge its numerical range. -/
theorem numericalRange_isometry_compression (V : H₀ →ₗᵢ[ℂ] H) (B : H →L[ℂ] H) :
    ((V.toContinuousLinearMap).adjoint ∘L B ∘L V.toContinuousLinearMap).numericalRange ⊆
      B.numericalRange := by
  rintro z hz
  obtain ⟨u, hu, rfl⟩ := mem_numericalRange_iff.mp hz
  refine mem_numericalRange_iff.mpr ⟨V u, (V.norm_map u).trans hu, ?_⟩
  simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap, adjoint_inner_right]

omit [CompleteSpace H] in
/-- Coercive lower bound `Metric.infDist lam B.numericalRange * ‖x‖ ≤ ‖(lam • 1 - B) x‖`
from the numerical range \eqref{E:W(B)}. -/
theorem infDist_numericalRange_mul_norm_le (B : H →L[ℂ] H) (lam : ℂ) (x : H) :
    Metric.infDist lam B.numericalRange * ‖x‖ ≤ ‖(lam • 1 - B) x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set u : H := ((‖x‖ : ℝ)⁻¹ : ℂ) • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        inv_mul_cancel₀ hpos.ne']
    have hmem : ⟪u, B u⟫_ℂ ∈ B.numericalRange := B.inner_apply_self_mem_numericalRange hu
    have hdist : Metric.infDist lam B.numericalRange ≤ ‖(lam • 1 - B) u‖ := by
      calc Metric.infDist lam B.numericalRange
          ≤ dist lam ⟪u, B u⟫_ℂ := Metric.infDist_le_dist_of_mem hmem
        _ = ‖lam - ⟪u, B u⟫_ℂ‖ := dist_eq_norm _ _
        _ = ‖⟪u, (lam • 1 - B) u⟫_ℂ‖ := by
          congr 1
          simp only [sub_apply, smul_apply, one_def, id_apply, inner_sub_right, inner_smul_right]
          rw [inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow, mul_one]
        _ ≤ ‖u‖ * ‖(lam • 1 - B) u‖ := norm_inner_le_norm _ _
        _ = ‖(lam • 1 - B) u‖ := by rw [hu, one_mul]
    have hscale : (lam • 1 - B) u = ((‖x‖ : ℝ)⁻¹ : ℂ) • (lam • 1 - B) x := by
      simp only [u, map_smul]
    rw [hscale, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le] at hdist
    calc Metric.infDist lam B.numericalRange * ‖x‖
        ≤ (‖x‖⁻¹ * ‖(lam • 1 - B) x‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right hdist hpos.le
      _ = ‖(lam • 1 - B) x‖ := by
          rw [mul_comm ‖x‖⁻¹, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]

/-- Every `lam ∉ closure B.numericalRange` lies in the resolvent set of `B`. -/
theorem isUnit_sub_of_notMem_closure_numericalRange {B : H →L[ℂ] H} {lam : ℂ}
    (hlam : lam ∉ closure B.numericalRange) :
    IsUnit (lam • (1 : H →L[ℂ] H) - B) := by
  have hnot : lam ∉ spectrum ℂ B := fun hmem ↦ hlam (B.spectrum_subset_closure_numericalRange hmem)
  simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hnot

/-- Resolvent norm bound \eqref{E:resB}: for `lam ∉ closure B.numericalRange`,
`‖(lam • 1 - B)⁻¹‖ ≤ (Metric.infDist lam B.numericalRange)⁻¹`. -/
theorem norm_resolvent_le_infDist_numericalRange {B : H →L[ℂ] H} {lam : ℂ}
    (hlam : lam ∉ closure B.numericalRange) :
    ‖((isUnit_sub_of_notMem_closure_numericalRange hlam).unit.inv : H →L[ℂ] H)‖ ≤
      (Metric.infDist lam B.numericalRange)⁻¹ := by
  rcases subsingleton_or_nontrivial H with hsub | hnon
  · have hzero : ((isUnit_sub_of_notMem_closure_numericalRange hlam).unit.inv : H →L[ℂ] H) = 0 :=
      Subsingleton.elim _ _
    rw [hzero, norm_zero]
    exact inv_nonneg.mpr Metric.infDist_nonneg
  · have hne : B.numericalRange.Nonempty := B.numericalRange_nonempty
    have hδ : 0 < Metric.infDist lam B.numericalRange :=
      (Metric.infDist_pos_iff_notMem_closure hne).mp hlam
    set R : H →L[ℂ] H := (isUnit_sub_of_notMem_closure_numericalRange hlam).unit.inv
    refine opNorm_le_bound R (inv_nonneg.mpr hδ.le) fun y ↦ ?_
    have hinv : (lam • (1 : H →L[ℂ] H) - B) (R y) = y :=
      DFunLike.congr_fun (isUnit_sub_of_notMem_closure_numericalRange hlam).unit.val_inv y
    have hbound := infDist_numericalRange_mul_norm_le B lam (R y)
    rw [hinv] at hbound
    calc ‖R y‖ = (Metric.infDist lam B.numericalRange)⁻¹ *
          (Metric.infDist lam B.numericalRange * ‖R y‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
      _ ≤ (Metric.infDist lam B.numericalRange)⁻¹ * ‖y‖ :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hδ.le)

/-- Invertibility and uniform resolvent bound when `B.numericalRange ⊆ S` and `lam ∉ closure S`. -/
theorem isUnit_sub_of_numericalRange_subset {B : H →L[ℂ] H} {S : Set ℂ}
    (hsub : B.numericalRange ⊆ S) {lam : ℂ} (hlam : lam ∉ closure S) :
    IsUnit (lam • (1 : H →L[ℂ] H) - B) :=
  isUnit_sub_of_notMem_closure_numericalRange fun h ↦ hlam (closure_mono hsub h)

/-- Uniform resolvent estimate `‖(lam • 1 - B)⁻¹‖ ≤ (Metric.infDist lam S)⁻¹` when
`B.numericalRange ⊆ S` (`S.Nonempty`) and `lam ∉ closure S`. -/
theorem norm_resolvent_le_infDist_of_numericalRange_subset {B : H →L[ℂ] H} {S : Set ℂ}
    (hS : S.Nonempty) (hsub : B.numericalRange ⊆ S) {lam : ℂ} (hlam : lam ∉ closure S) :
    ‖((isUnit_sub_of_numericalRange_subset hsub hlam).unit.inv : H →L[ℂ] H)‖ ≤
      (Metric.infDist lam S)⁻¹ := by
  rcases subsingleton_or_nontrivial H with hsub_h | hnon
  · have hzero : ((isUnit_sub_of_numericalRange_subset hsub hlam).unit.inv : H →L[ℂ] H) = 0 :=
      Subsingleton.elim _ _
    rw [hzero, norm_zero]
    exact inv_nonneg.mpr Metric.infDist_nonneg
  · have hlam' : lam ∉ closure B.numericalRange := fun h ↦ hlam (closure_mono hsub h)
    have hδS : 0 < Metric.infDist lam S := (Metric.infDist_pos_iff_notMem_closure hS).mp hlam
    have hle : Metric.infDist lam S ≤ Metric.infDist lam B.numericalRange :=
      Metric.infDist_le_infDist_of_subset hsub B.numericalRange_nonempty
    exact (norm_resolvent_le_infDist_numericalRange hlam').trans
      (inv_anti₀ hδS hle)

omit [CompleteSpace H] in
/-- Weyl's approximate eigenvalue criterion: if `u n` are unit vectors with
`‖(μ • 1 - B) (u n)‖ → 0`, then `μ ∈ spectrum ℂ B`. -/
theorem mem_spectrum_of_approx_eigen (B : H →L[ℂ] H) (μ : ℂ) (u : ℕ → H)
    (hu : ∀ n, ‖u n‖ = 1)
    (htend : Tendsto (fun n ↦ ‖(μ • (1 : H →L[ℂ] H) - B) (u n)‖) atTop (𝓝 0)) :
    μ ∈ spectrum ℂ B := by
  by_contra hnot
  have hunit : IsUnit (μ • (1 : H →L[ℂ] H) - B) := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hnot
  set R : H →L[ℂ] H := hunit.unit.inv
  have h1 : ∀ n, (1 : ℝ) ≤ ‖R‖ * ‖(μ • (1 : H →L[ℂ] H) - B) (u n)‖ := fun n ↦ by
    have hru : R ((μ • (1 : H →L[ℂ] H) - B) (u n)) = u n :=
      DFunLike.congr_fun hunit.unit.inv_val (u n)
    calc (1 : ℝ) = ‖u n‖ := (hu n).symm
      _ = ‖R ((μ • (1 : H →L[ℂ] H) - B) (u n))‖ := by rw [hru]
      _ ≤ ‖R‖ * ‖(μ • (1 : H →L[ℂ] H) - B) (u n)‖ := R.le_opNorm _
  have hlim : Tendsto (fun n ↦ ‖R‖ * ‖(μ • (1 : H →L[ℂ] H) - B) (u n)‖) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul htend
  exact not_le_of_gt zero_lt_one (ge_of_tendsto' hlim h1)

/-- Spectral lower bound on the resolvent norm: for any `μ ∈ spectrum ℂ B` and `lam ∉ spectrum ℂ B`,
`‖lam - μ‖⁻¹ ≤ ‖(lam • 1 - B)⁻¹‖`. -/
theorem inv_infDist_le_norm_resolvent {B : H →L[ℂ] H} {S : Set ℂ}
    (hSc : IsCompact S) (hSne : S.Nonempty) (hS : S ⊆ spectrum ℂ B)
    {lam : ℂ} (hunit : IsUnit (lam • (1 : H →L[ℂ] H) - B)) :
    (Metric.infDist lam S)⁻¹ ≤ ‖(hunit.unit.inv : H →L[ℂ] H)‖ := by
  obtain ⟨μ, hμS, hdist⟩ := hSc.exists_infDist_eq_dist hSne lam
  have hμ : μ ∈ spectrum ℂ B := hS hμS
  set R : H →L[ℂ] H := hunit.unit.inv
  have hge : 1 ≤ ‖(lam - μ) • R‖ := by
    by_contra hlt
    push Not at hlt
    have h1sub : IsUnit ((1 : H →L[ℂ] H) - (lam - μ) • R) :=
      isUnit_one_sub_of_norm_lt_one hlt
    have hvalinv : (lam • (1 : H →L[ℂ] H) - B) * R = 1 := hunit.unit.val_inv
    have hprod : (lam • (1 : H →L[ℂ] H) - B) * ((1 : H →L[ℂ] H) - (lam - μ) • R) =
        μ • (1 : H →L[ℂ] H) - B := by
      calc (lam • (1 : H →L[ℂ] H) - B) * ((1 : H →L[ℂ] H) - (lam - μ) • R)
          = (lam • (1 : H →L[ℂ] H) - B) -
              (lam - μ) • ((lam • (1 : H →L[ℂ] H) - B) * R) := by
            rw [mul_sub, mul_one, mul_smul_comm]
        _ = (lam • (1 : H →L[ℂ] H) - B) - (lam - μ) • (1 : H →L[ℂ] H) := by
            rw [hvalinv]
        _ = μ • (1 : H →L[ℂ] H) - B := by
            rw [sub_smul]; abel
    apply hμ
    simp only [resolventSet, Algebra.algebraMap_eq_smul_one, Set.mem_ofPred_eq]
    rw [← hprod]
    exact hunit.mul h1sub
  have hne0 : ‖lam - μ‖ ≠ 0 := by
    intro h0
    rw [norm_smul, h0, zero_mul] at hge
    linarith
  rw [norm_smul] at hge
  have hle : ‖lam - μ‖⁻¹ ≤ ‖R‖ := by
    calc ‖lam - μ‖⁻¹ = ‖lam - μ‖⁻¹ * 1 := (mul_one _).symm
      _ ≤ ‖lam - μ‖⁻¹ * (‖lam - μ‖ * ‖R‖) :=
          mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr (norm_nonneg _))
      _ = ‖R‖ := by rw [← mul_assoc, inv_mul_cancel₀ hne0, one_mul]
  rwa [← dist_eq_norm, ← hdist] at hle

end NumericalRangeResolvent

/-! ### 2. Whole-Line Hilbert Transform `wholeLineHilbertOp` -/

/-- The whole-line Hilbert transform $A = i R_1$ is self-adjoint on
$L^2(\mathbb{R}; \mathbb{C})$. -/
theorem isSelfAdjoint_wholeLineHilbertOp : IsSelfAdjoint wholeLineHilbertOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  rw [wholeLineHilbertOp_def]
  change ⟪Complex.I • TauCeti.rieszTransform ℂ (1 : ℝ) f, g⟫_ℂ =
    ⟪f, Complex.I • TauCeti.rieszTransform ℂ (1 : ℝ) g⟫_ℂ
  rw [inner_smul_left, inner_smul_right,
    ← adjoint_inner_right (TauCeti.rieszTransform ℂ (1 : ℝ)), TauCeti.adjoint_rieszTransform,
    neg_apply, inner_neg_right, starRingEnd_apply, Complex.star_def, Complex.conj_I]
  ring

/-- The whole-line Hilbert transform is an involution: $A^2 = \mathrm{Id}$. -/
theorem wholeLineHilbertOp_comp_self :
    wholeLineHilbertOp ∘L wholeLineHilbertOp = ContinuousLinearMap.id ℂ L2Real := by
  have hR2 : TauCeti.rieszTransform ℂ (1 : ℝ) ∘L TauCeti.rieszTransform ℂ (1 : ℝ) =
      -ContinuousLinearMap.id ℂ L2Real := by
    rw [TauCeti.rieszTransform_compL_rieszTransform,
      Lp.fourierMultiplierCLM_of_ae_eq_const (c := 1), one_smul]
    filter_upwards [TauCeti.coeFn_hessianSymbolLp (1 : ℝ) (1 : ℝ),
      Measure.ae_ne volume (0 : ℝ)] with ξ h1 hξ
    rw [h1, TauCeti.hessianSymbol_apply]
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    have hξ2 : ((ξ : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hξ)
    push_cast
    field_simp [hξ2]
    exact div_self (Complex.ofReal_ne_zero.mpr hξ)
  rw [wholeLineHilbertOp_def, smul_comp, comp_smul, smul_smul, Complex.I_mul_I, hR2,
    neg_one_smul, neg_neg]

/-- Operator norm bound `‖wholeLineHilbertOp‖ ≤ 1`. -/
theorem norm_wholeLineHilbertOp_le : ‖wholeLineHilbertOp‖ ≤ 1 := by
  rw [wholeLineHilbertOp_def, norm_smul, Complex.norm_I, one_mul]
  exact (TauCeti.norm_rieszTransform_le (1 : ℝ)).trans (by simp)

/-- The numerical range of `wholeLineHilbertOp` is contained in `[-1, 1]`. -/
theorem numericalRange_wholeLineHilbertOp_subset :
    wholeLineHilbertOp.numericalRange ⊆ unitRealIntervalℂ := by
  intro z hz
  have him : z.im = 0 :=
    (wholeLineHilbertOp.isSelfAdjoint_iff_im_eq_zero_on_numericalRange.mp
      isSelfAdjoint_wholeLineHilbertOp) z hz
  have hnorm : ‖z‖ ≤ 1 :=
    (norm_le_opNorm_of_mem_numericalRange hz).trans norm_wholeLineHilbertOp_le
  have habs : |z.re| ≤ 1 := by
    have hzq : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [him])
    rw [← hzq, Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact hnorm
  exact ⟨z.re, abs_le.mp habs, Complex.ext rfl (by simp [him])⟩

/-! ### 3. Finite Hilbert Transform `finiteHilbertOp` -/

/-- The adjoint of `extendIntervalToL2 a b` is `restrictL2ToInterval a b`. -/
theorem adjoint_extendIntervalToL2 (a b : ℝ) :
    (extendIntervalToL2 a b).toContinuousLinearMap.adjoint = restrictL2ToInterval a b := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℂ fun g ↦ ?_
  rw [adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap,
    ← inner_conj_symm f (extendIntervalToL2 a b g), inner_extendIntervalToL2_left,
    inner_conj_symm]

/-- The finite Hilbert transformation $A_\Omega = P_\Omega A P_\Omega^*$ is self-adjoint on
$L^2((a, b); \mathbb{C})$. -/
theorem isSelfAdjoint_finiteHilbertOp (a b : ℝ) : IsSelfAdjoint (finiteHilbertOp a b) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp isSelfAdjoint_wholeLineHilbertOp
  calc ⟪finiteHilbertOp a b f, g⟫_ℂ
      = starRingEnd ℂ ⟪g, restrictL2ToInterval a b
          (wholeLineHilbertOp (extendIntervalToL2 a b f))⟫_ℂ := by
          rw [finiteHilbertOp_def, comp_apply, comp_apply,
            LinearIsometry.coe_toContinuousLinearMap, inner_conj_symm]
    _ = starRingEnd ℂ ⟪extendIntervalToL2 a b g,
          wholeLineHilbertOp (extendIntervalToL2 a b f)⟫_ℂ := by
          rw [inner_extendIntervalToL2_left]
    _ = ⟪wholeLineHilbertOp (extendIntervalToL2 a b f), extendIntervalToL2 a b g⟫_ℂ := by
          rw [inner_conj_symm]
    _ = ⟪extendIntervalToL2 a b f, wholeLineHilbertOp (extendIntervalToL2 a b g)⟫_ℂ :=
          hsym _ _
    _ = ⟪f, finiteHilbertOp a b g⟫_ℂ := by
          rw [inner_extendIntervalToL2_left, finiteHilbertOp_def, comp_apply, comp_apply,
            LinearIsometry.coe_toContinuousLinearMap]

/-- The numerical range of `finiteHilbertOp a b` is contained in `[-1, 1]`. -/
theorem numericalRange_finiteHilbertOp_subset (a b : ℝ) :
    (finiteHilbertOp a b).numericalRange ⊆ unitRealIntervalℂ := by
  have heq : finiteHilbertOp a b =
      (extendIntervalToL2 a b).toContinuousLinearMap.adjoint ∘L wholeLineHilbertOp ∘L
        (extendIntervalToL2 a b).toContinuousLinearMap := by
    rw [adjoint_extendIntervalToL2, finiteHilbertOp_def]
  rw [heq]
  exact (numericalRange_isometry_compression (extendIntervalToL2 a b) wholeLineHilbertOp).trans
    numericalRange_wholeLineHilbertOp_subset

/-- Fourier pairing identity for `wholeLineHilbertOp`:
`⟪g, wholeLineHilbertOp f⟫ = ∫ ξ, star (𝓕 g ξ) * (sign ξ * 𝓕 f ξ)`. -/
private lemma inner_wholeLineHilbertOp_eq_fourier (f g : L2Real) :
    ⟪g, wholeLineHilbertOp f⟫_ℂ =
      ∫ ξ : ℝ, star ((𝓕 g : L2Real) ξ) *
        (Complex.I * TauCeti.rieszSymbol (1 : ℝ) ξ * (𝓕 f : L2Real) ξ) := by
  rw [wholeLineHilbertOp_def]
  change ⟪g, Complex.I • TauCeti.rieszTransform ℂ (1 : ℝ) f⟫_ℂ = _
  rw [inner_smul_right]
  rw [TauCeti.rieszTransform_def, Lp.inner_fourierMultiplierCLM_apply, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.coeFn_rieszSymbolLp (1 : ℝ)] with ξ hξ
  rw [hξ, RCLike.inner_apply']
  simp only [starRingEnd_apply]
  ring

/-- Upper-half-plane Cauchy profile $g_\varepsilon^+(x) = (x - x_0 + i \varepsilon)^{-1}$. -/
def cauchyUpperFun (x₀ ε x : ℝ) : ℂ :=
  ((x : ℂ) - x₀ + Complex.I * ε)⁻¹

@[simp] theorem cauchyUpperFun_apply (x₀ ε x : ℝ) :
    cauchyUpperFun x₀ ε x = ((x : ℂ) - x₀ + Complex.I * ε)⁻¹ := rfl

/-- Lower-half-plane Cauchy profile $g_\varepsilon^-(x) = (x - x_0 - i \varepsilon)^{-1}$. -/
def cauchyLowerFun (x₀ ε x : ℝ) : ℂ :=
  ((x : ℂ) - x₀ - Complex.I * ε)⁻¹

@[simp] theorem cauchyLowerFun_apply (x₀ ε x : ℝ) :
    cauchyLowerFun x₀ ε x = ((x : ℂ) - x₀ - Complex.I * ε)⁻¹ := rfl

/-- One-sided exponential Fourier transform of $g_\varepsilon^+$ supported on $(0, \infty)$. -/
private def oneSidedUpper (x₀ ε ξ : ℝ) : ℂ :=
  if 0 < ξ then
    -2 * Real.pi * Complex.I *
      Complex.exp (-2 * Real.pi * Complex.I * x₀ * ξ - 2 * Real.pi * ε * ξ)
  else 0

/-- One-sided exponential Fourier transform of $g_\varepsilon^-$ supported on $(-\infty, 0)$. -/
private def oneSidedLower (x₀ ε ξ : ℝ) : ℂ :=
  if ξ < 0 then
    2 * Real.pi * Complex.I *
      Complex.exp (-2 * Real.pi * Complex.I * x₀ * ξ + 2 * Real.pi * ε * ξ)
  else 0

theorem norm_sq_cauchyUpperFun (x₀ ε x : ℝ) :
    ‖cauchyUpperFun x₀ ε x‖ ^ 2 = ((x - x₀) ^ 2 + ε ^ 2)⁻¹ := by
  rw [cauchyUpperFun, norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq]
  have hre : (((x : ℂ) - x₀ + Complex.I * ε)).re = x - x₀ := by simp
  have him : (((x : ℂ) - x₀ + Complex.I * ε)).im = ε := by simp
  rw [Complex.normSq_apply, hre, him, sq, sq]

theorem norm_sq_cauchyLowerFun (x₀ ε x : ℝ) :
    ‖cauchyLowerFun x₀ ε x‖ ^ 2 = ((x - x₀) ^ 2 + ε ^ 2)⁻¹ := by
  rw [cauchyLowerFun, norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq]
  have hre : (((x : ℂ) - x₀ - Complex.I * ε)).re = x - x₀ := by simp
  have him : (((x : ℂ) - x₀ - Complex.I * ε)).im = -ε := by simp
  rw [Complex.normSq_apply, hre, him, sq, sq, neg_mul_neg]

theorem integrable_inv_sub_sq_add_sq (x₀ ε : ℝ) (hε : 0 < ε) :
    Integrable (fun x : ℝ ↦ ((x - x₀) ^ 2 + ε ^ 2)⁻¹) := by
  have h1 : Integrable (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) := integrable_inv_one_add_sq
  have h2 := ((h1.comp_div hε.ne').const_mul (ε⁻¹ ^ 2)).comp_sub_right x₀
  refine h2.congr (.of_forall fun x ↦ ?_)
  dsimp only
  have hne : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  field_simp [hne]
  ring

theorem integral_inv_sub_sq_add_sq (x₀ ε : ℝ) (hε : 0 < ε) :
    (∫ x : ℝ, ((x - x₀) ^ 2 + ε ^ 2)⁻¹) = Real.pi / ε := by
  rw [integral_sub_right_eq_self (fun u : ℝ ↦ (u ^ 2 + ε ^ 2)⁻¹) x₀]
  have hsub : (fun u : ℝ ↦ (u ^ 2 + ε ^ 2)⁻¹) =
      fun u : ℝ ↦ ε⁻¹ ^ 2 * (1 + (u / ε) ^ 2)⁻¹ := by
    ext u
    have hne : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
    field_simp [hne]
    ring
  rw [hsub, integral_const_mul, Measure.integral_comp_div (fun v : ℝ ↦ (1 + v ^ 2)⁻¹) ε,
    integral_univ_inv_one_add_sq]
  simp only [abs_of_pos hε, smul_eq_mul]
  field_simp [hε.ne']

theorem memLp_cauchyUpperFun (x₀ ε : ℝ) (hε : 0 < ε) :
    MemLp (cauchyUpperFun x₀ ε) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
  · have hcont : Continuous (cauchyUpperFun x₀ ε) := by
      refine Continuous.inv₀ (by fun_prop) fun x h0 ↦ ?_
      have him := congrArg Complex.im h0
      simp at him
      linarith
    exact hcont.aestronglyMeasurable
  · simpa only [norm_sq_cauchyUpperFun] using integrable_inv_sub_sq_add_sq x₀ ε hε

theorem memLp_cauchyLowerFun (x₀ ε : ℝ) (hε : 0 < ε) :
    MemLp (cauchyLowerFun x₀ ε) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
  · have hcont : Continuous (cauchyLowerFun x₀ ε) := by
      refine Continuous.inv₀ (by fun_prop) fun x h0 ↦ ?_
      have him := congrArg Complex.im h0
      simp at him
      linarith
    exact hcont.aestronglyMeasurable
  · simpa only [norm_sq_cauchyLowerFun] using integrable_inv_sub_sq_add_sq x₀ ε hε

private lemma integrable_oneSidedUpper (x₀ ε : ℝ) (hε : 0 < ε) :
    Integrable (oneSidedUpper x₀ ε) volume := by
  have ha : ((-2 * Real.pi * ε : ℝ) : ℂ).re < 0 := by
    simp only [Complex.ofReal_re]
    nlinarith [Real.pi_pos]
  have hioi : IntegrableOn (fun ξ : ℝ ↦ Complex.exp (((-2 * Real.pi * ε : ℝ) : ℂ) * ξ))
      (Ioi 0) volume := integrableOn_exp_mul_complex_Ioi ha 0
  have hdom : Integrable (fun ξ : ℝ ↦
      (2 * Real.pi) * ‖(Ioi (0 : ℝ)).indicator
        (fun t : ℝ ↦ Complex.exp (((-2 * Real.pi * ε : ℝ) : ℂ) * t)) ξ‖) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioi] at hioi
    exact hioi.norm.const_mul (2 * Real.pi)
  have hmeas : AEStronglyMeasurable (oneSidedUpper x₀ ε) volume := by
    have heq : oneSidedUpper x₀ ε = (Ioi (0 : ℝ)).indicator
        (fun ξ : ℝ ↦ -2 * Real.pi * Complex.I *
          Complex.exp (-2 * Real.pi * Complex.I * x₀ * ξ - 2 * Real.pi * ε * ξ)) := by
      ext ξ; by_cases hξ : 0 < ξ <;> simp [oneSidedUpper, hξ]
    rw [heq]
    refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioi
    fun_prop
  refine hdom.mono' hmeas (.of_forall fun ξ ↦ ?_)
  by_cases hξ : 0 < ξ
  · have hre1 : (-2 * (Real.pi : ℂ) * Complex.I * (x₀ : ℂ) * (ξ : ℂ) -
        2 * (Real.pi : ℂ) * (ε : ℂ) * (ξ : ℂ)).re = -2 * Real.pi * ε * ξ := by
      simp [Complex.mul_re]
    have hmem : ξ ∈ Ioi (0 : ℝ) := hξ
    simp only [oneSidedUpper, hξ, ↓reduceIte, indicator_of_mem hmem, norm_mul, norm_neg,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
      mul_one, Complex.norm_exp, hre1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact le_of_eq rfl
  · have hnot : ξ ∉ Ioi (0 : ℝ) := hξ
    simp only [oneSidedUpper, hξ, ↓reduceIte, indicator_of_notMem hnot, norm_zero, mul_zero]
    exact le_of_eq rfl

private lemma memLp_oneSidedUpper (x₀ ε : ℝ) (hε : 0 < ε) :
    MemLp (oneSidedUpper x₀ ε) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    (integrable_oneSidedUpper x₀ ε hε).aestronglyMeasurable).mpr ?_
  refine ((integrable_oneSidedUpper x₀ ε hε).norm.const_mul (2 * Real.pi)).mono'
    ((integrable_oneSidedUpper x₀ ε hε).aestronglyMeasurable.norm.pow 2) (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases hξ : 0 < ξ
  · have hre1 : (-2 * (Real.pi : ℂ) * Complex.I * (x₀ : ℂ) * (ξ : ℂ) -
        2 * (Real.pi : ℂ) * (ε : ℂ) * (ξ : ℂ)).re = -2 * Real.pi * ε * ξ := by
      simp [Complex.mul_re]
    simp only [oneSidedUpper, hξ, ↓reduceIte, norm_mul, norm_neg, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      Complex.norm_exp, hre1]
    have hpos : 0 < 2 * Real.pi * ε * ξ := mul_pos (mul_pos (by positivity) hε) hξ
    have hexp : Real.exp (-2 * Real.pi * ε * ξ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc 2 * Real.pi * Real.exp (-2 * Real.pi * ε * ξ) ≤ 2 * Real.pi * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 2 * Real.pi := mul_one _
  · simp only [oneSidedUpper, hξ, ↓reduceIte, norm_zero]
    exact mul_nonneg zero_le_two Real.pi_pos.le

private lemma integrable_oneSidedLower (x₀ ε : ℝ) (hε : 0 < ε) :
    Integrable (oneSidedLower x₀ ε) volume := by
  have ha : 0 < ((2 * Real.pi * ε : ℝ) : ℂ).re := by
    simp only [Complex.ofReal_re]
    nlinarith [Real.pi_pos]
  have hiic : IntegrableOn (fun ξ : ℝ ↦ Complex.exp (((2 * Real.pi * ε : ℝ) : ℂ) * ξ))
      (Iic 0) volume := integrableOn_exp_mul_complex_Iic ha 0
  have hioi : IntegrableOn (fun ξ : ℝ ↦ Complex.exp (((2 * Real.pi * ε : ℝ) : ℂ) * ξ))
      (Iio 0) volume := hiic.mono_set Iio_subset_Iic_self
  have hdom : Integrable (fun ξ : ℝ ↦
      (2 * Real.pi) * ‖(Iio (0 : ℝ)).indicator
        (fun t : ℝ ↦ Complex.exp (((2 * Real.pi * ε : ℝ) : ℂ) * t)) ξ‖) volume := by
    rw [← integrable_indicator_iff measurableSet_Iio] at hioi
    exact hioi.norm.const_mul (2 * Real.pi)
  have hmeas : AEStronglyMeasurable (oneSidedLower x₀ ε) volume := by
    have heq : oneSidedLower x₀ ε = (Iio (0 : ℝ)).indicator
        (fun ξ : ℝ ↦ 2 * Real.pi * Complex.I *
          Complex.exp (-2 * Real.pi * Complex.I * x₀ * ξ + 2 * Real.pi * ε * ξ)) := by
      ext ξ; by_cases hξ : ξ < 0 <;> simp [oneSidedLower, hξ]
    rw [heq]
    refine AEStronglyMeasurable.indicator ?_ measurableSet_Iio
    fun_prop
  refine hdom.mono' hmeas (.of_forall fun ξ ↦ ?_)
  by_cases hξ : ξ < 0
  · have hre1 : (-2 * (Real.pi : ℂ) * Complex.I * (x₀ : ℂ) * (ξ : ℂ) +
        2 * (Real.pi : ℂ) * (ε : ℂ) * (ξ : ℂ)).re = 2 * Real.pi * ε * ξ := by
      simp [Complex.mul_re]
    have hmem : ξ ∈ Iio (0 : ℝ) := hξ
    simp only [oneSidedLower, hξ, ↓reduceIte, indicator_of_mem hmem, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
      mul_one, Complex.norm_exp, hre1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact le_of_eq rfl
  · have hnot : ξ ∉ Iio (0 : ℝ) := hξ
    simp only [oneSidedLower, hξ, ↓reduceIte, indicator_of_notMem hnot, norm_zero, mul_zero]
    exact le_of_eq rfl

private lemma memLp_oneSidedLower (x₀ ε : ℝ) (hε : 0 < ε) :
    MemLp (oneSidedLower x₀ ε) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    (integrable_oneSidedLower x₀ ε hε).aestronglyMeasurable).mpr ?_
  refine ((integrable_oneSidedLower x₀ ε hε).norm.const_mul (2 * Real.pi)).mono'
    ((integrable_oneSidedLower x₀ ε hε).aestronglyMeasurable.norm.pow 2) (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases hξ : ξ < 0
  · have hre1 : (-2 * (Real.pi : ℂ) * Complex.I * (x₀ : ℂ) * (ξ : ℂ) +
        2 * (Real.pi : ℂ) * (ε : ℂ) * (ξ : ℂ)).re = 2 * Real.pi * ε * ξ := by
      simp [Complex.mul_re]
    simp only [oneSidedLower, hξ, ↓reduceIte, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      Complex.norm_exp, hre1]
    have hneg_prod : 2 * Real.pi * ε * ξ < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (by positivity) hε) hξ
    have hexp : Real.exp (2 * Real.pi * ε * ξ) ≤ 1 := Real.exp_le_one_iff.mpr hneg_prod.le
    calc 2 * Real.pi * Real.exp (2 * Real.pi * ε * ξ) ≤ 2 * Real.pi * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 2 * Real.pi := mul_one _
  · simp only [oneSidedLower, hξ, ↓reduceIte, norm_zero]
    exact mul_nonneg zero_le_two Real.pi_pos.le

private lemma fourierInv_oneSidedUpper (x₀ ε : ℝ) (hε : 0 < ε) (x : ℝ) :
    𝓕⁻ (oneSidedUpper x₀ ε) x = cauchyUpperFun x₀ ε x := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  have hioi : (∫ ξ : ℝ, Complex.exp (↑(-2 * Real.pi * ξ * -x) * Complex.I) •
        oneSidedUpper x₀ ε ξ) =
      ∫ ξ in Ioi (0 : ℝ), (-2 * Real.pi * Complex.I) *
        Complex.exp (((-2 * Real.pi * ε : ℝ) +
          2 * Real.pi * Complex.I * ((x : ℂ) - x₀)) * ξ) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    by_cases hξ : 0 < ξ
    · have hmem : ξ ∈ Ioi (0 : ℝ) := hξ
      simp only [oneSidedUpper, hξ, ↓reduceIte, indicator_of_mem hmem, smul_eq_mul]
      rw [← mul_assoc, mul_comm (Complex.exp _) (-2 * Real.pi * Complex.I), mul_assoc,
        ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · simp [oneSidedUpper, hξ]
  rw [hioi, integral_const_mul]
  set a : ℂ := ((-2 * Real.pi * ε : ℝ) : ℂ) + 2 * Real.pi * Complex.I * ((x : ℂ) - x₀)
  have ha_re : a.re < 0 := by
    have hre : a.re = -2 * Real.pi * ε := by
      simp [a, Complex.mul_re]
    rw [hre]
    nlinarith [Real.pi_pos]
  rw [integral_exp_mul_complex_Ioi ha_re 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have ha_eq : a = 2 * Real.pi * Complex.I * ((x : ℂ) - x₀ + Complex.I * ε) := by
    simp only [a]
    push_cast
    linear_combination -2 * (Real.pi : ℂ) * (ε : ℂ) * Complex.I_sq
  rw [ha_eq, cauchyUpperFun, inv_eq_one_div]
  have hz : ((x : ℂ) - x₀ + Complex.I * ε) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    linarith
  field_simp [h2pi, hz]

private lemma fourierInv_oneSidedLower (x₀ ε : ℝ) (hε : 0 < ε) (x : ℝ) :
    𝓕⁻ (oneSidedLower x₀ ε) x = cauchyLowerFun x₀ ε x := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  have hiic : (∫ ξ : ℝ, Complex.exp (↑(-2 * Real.pi * ξ * -x) * Complex.I) •
        oneSidedLower x₀ ε ξ) =
      ∫ ξ in Iic (0 : ℝ), (2 * Real.pi * Complex.I) *
        Complex.exp (((2 * Real.pi * ε : ℝ) +
          2 * Real.pi * Complex.I * ((x : ℂ) - x₀)) * ξ) := by
    rw [← integral_indicator measurableSet_Iic]
    have hae : (fun ξ : ℝ ↦ Complex.exp (↑(-2 * Real.pi * ξ * -x) * Complex.I) •
          oneSidedLower x₀ ε ξ) =ᵐ[volume]
        (Iic (0 : ℝ)).indicator (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I) *
          Complex.exp (((2 * Real.pi * ε : ℝ) +
            2 * Real.pi * Complex.I * ((x : ℂ) - x₀)) * ξ)) := by
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with ξ hξ0
      by_cases hξ : ξ < 0
      · have hle : ξ ∈ Iic (0 : ℝ) := hξ.le
        simp only [oneSidedLower, hξ, ↓reduceIte, indicator_of_mem hle, smul_eq_mul]
        rw [← mul_assoc, mul_comm (Complex.exp _) (2 * Real.pi * Complex.I), mul_assoc,
          ← Complex.exp_add]
        congr 2
        push_cast
        ring
      · have hgt : 0 < ξ := lt_of_le_of_ne (not_lt.mp hξ) hξ0.symm
        simp [oneSidedLower, hξ, not_le.mpr hgt]
    exact integral_congr_ae hae
  rw [hiic, integral_const_mul]
  set b : ℂ := ((2 * Real.pi * ε : ℝ) : ℂ) + 2 * Real.pi * Complex.I * ((x : ℂ) - x₀)
  have hb_re : 0 < b.re := by
    have hre : b.re = 2 * Real.pi * ε := by
      simp [b, Complex.mul_re]
    rw [hre]
    nlinarith [Real.pi_pos]
  rw [integral_exp_mul_complex_Iic hb_re 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hb_eq : b = 2 * Real.pi * Complex.I * ((x : ℂ) - x₀ - Complex.I * ε) := by
    simp only [b]
    push_cast
    linear_combination 2 * (Real.pi : ℂ) * (ε : ℂ) * Complex.I_sq
  rw [hb_eq, cauchyLowerFun, inv_eq_one_div]
  have hz : ((x : ℂ) - x₀ - Complex.I * ε) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    linarith
  field_simp [h2pi, hz]

private lemma fourierInv_toLp_eq_of_integrable {f : ℝ → ℂ} (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) (hinv2 : MemLp (𝓕⁻ f) 2 volume) :
    𝓕⁻ (hf2.toLp f) = hinv2.toLp (𝓕⁻ f) := by
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hloc : LocallyIntegrable (𝓕⁻ f) volume := hinv2.locallyIntegrable h12
  have hae := Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕⁻ (hf2.toLp f)) hloc fun φ ↦ ?_
  · apply Lp.ext
    filter_upwards [hae, hinv2.coeFn_toLp] with x h1 h2
    exact h1.trans h2.symm
  · rw [← Lp.fourierInv_toTemperedDistribution_eq]
    exact Lp.fourierInv_toTemperedDistribution_apply _ hf1 hf2.coeFn_toLp φ

theorem wholeLineHilbertOp_cauchyUpperLp (x₀ ε : ℝ) (hε : 0 < ε) :
    wholeLineHilbertOp ((memLp_cauchyUpperFun x₀ ε hε).toLp (cauchyUpperFun x₀ ε)) =
      (memLp_cauchyUpperFun x₀ ε hε).toLp (cauchyUpperFun x₀ ε) := by
  have hinv : 𝓕⁻ ((memLp_oneSidedUpper x₀ ε hε).toLp (oneSidedUpper x₀ ε)) =
      (memLp_cauchyUpperFun x₀ ε hε).toLp (cauchyUpperFun x₀ ε) := by
    have hinv2 : MemLp (𝓕⁻ (oneSidedUpper x₀ ε)) 2 volume :=
      (memLp_cauchyUpperFun x₀ ε hε).ae_eq
        (.of_forall fun x ↦ (fourierInv_oneSidedUpper x₀ ε hε x).symm)
    rw [fourierInv_toLp_eq_of_integrable (integrable_oneSidedUpper x₀ ε hε)
      (memLp_oneSidedUpper x₀ ε hε) hinv2]
    apply Lp.ext
    filter_upwards [hinv2.coeFn_toLp, (memLp_cauchyUpperFun x₀ ε hε).coeFn_toLp] with x h1 h2
    rw [h1, h2, fourierInv_oneSidedUpper x₀ ε hε x]
  have hf : ((Lp.fourierTransformₗᵢ (E := ℝ) ℂ)
      ((memLp_cauchyUpperFun x₀ ε hε).toLp (cauchyUpperFun x₀ ε)) : L2Real) =
      (memLp_oneSidedUpper x₀ ε hε).toLp (oneSidedUpper x₀ ε) := by
    rw [← hinv]
    exact (Lp.fourierTransformₗᵢ (E := ℝ) ℂ).apply_symm_apply
      ((memLp_oneSidedUpper x₀ ε hε).toLp (oneSidedUpper x₀ ε))
  refine ext_inner_left ℂ fun g ↦ ?_
  rw [inner_wholeLineHilbertOp_eq_fourier,
    ← (Lp.fourierTransformₗᵢ (E := ℝ) ℂ).inner_map_map g
      ((memLp_cauchyUpperFun x₀ ε hε).toLp (cauchyUpperFun x₀ ε)),
    MeasureTheory.L2.inner_def]
  change ∫ ξ : ℝ, star (((Lp.fourierTransformₗᵢ (E := ℝ) ℂ) g : L2Real) ξ) *
      (Complex.I * TauCeti.rieszSymbol (1 : ℝ) ξ *
        (((Lp.fourierTransformₗᵢ (E := ℝ) ℂ)
          ((memLp_cauchyUpperFun x₀ ε hε).toLp (cauchyUpperFun x₀ ε)) : L2Real) ξ)) =
    ∫ ξ : ℝ, ⟪(((Lp.fourierTransformₗᵢ (E := ℝ) ℂ) g : L2Real) ξ),
      (((Lp.fourierTransformₗᵢ (E := ℝ) ℂ)
        ((memLp_cauchyUpperFun x₀ ε hε).toLp (cauchyUpperFun x₀ ε)) : L2Real) ξ)⟫_ℂ
  rw [hf]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.coeFn_rieszSymbolLp (1 : ℝ),
    (memLp_oneSidedUpper x₀ ε hε).coeFn_toLp] with ξ hsym hU
  rw [hU, RCLike.inner_apply']
  simp only [starRingEnd_apply]
  by_cases hξ : 0 < ξ
  · have hnorm : ‖ξ‖ = ξ := Real.norm_of_nonneg hξ.le
    have hinner : ⟪ξ, (1 : ℝ)⟫_ℝ = ξ := by simp
    simp only [TauCeti.rieszSymbol_apply, hnorm, hinner, div_self hξ.ne', Complex.ofReal_one,
      mul_one]
    linear_combination -star (((Lp.fourierTransformₗᵢ (E := ℝ) ℂ) g : L2Real) ξ) *
      oneSidedUpper x₀ ε ξ * Complex.I_sq
  · simp [oneSidedUpper, hξ]

theorem wholeLineHilbertOp_cauchyLowerLp (x₀ ε : ℝ) (hε : 0 < ε) :
    wholeLineHilbertOp ((memLp_cauchyLowerFun x₀ ε hε).toLp (cauchyLowerFun x₀ ε)) =
      -(memLp_cauchyLowerFun x₀ ε hε).toLp (cauchyLowerFun x₀ ε) := by
  have hinv : 𝓕⁻ ((memLp_oneSidedLower x₀ ε hε).toLp (oneSidedLower x₀ ε)) =
      (memLp_cauchyLowerFun x₀ ε hε).toLp (cauchyLowerFun x₀ ε) := by
    have hinv2 : MemLp (𝓕⁻ (oneSidedLower x₀ ε)) 2 volume :=
      (memLp_cauchyLowerFun x₀ ε hε).ae_eq
        (.of_forall fun x ↦ (fourierInv_oneSidedLower x₀ ε hε x).symm)
    rw [fourierInv_toLp_eq_of_integrable (integrable_oneSidedLower x₀ ε hε)
      (memLp_oneSidedLower x₀ ε hε) hinv2]
    apply Lp.ext
    filter_upwards [hinv2.coeFn_toLp, (memLp_cauchyLowerFun x₀ ε hε).coeFn_toLp] with x h1 h2
    rw [h1, h2, fourierInv_oneSidedLower x₀ ε hε x]
  have hf : ((Lp.fourierTransformₗᵢ (E := ℝ) ℂ)
      ((memLp_cauchyLowerFun x₀ ε hε).toLp (cauchyLowerFun x₀ ε)) : L2Real) =
      (memLp_oneSidedLower x₀ ε hε).toLp (oneSidedLower x₀ ε) := by
    rw [← hinv]
    exact (Lp.fourierTransformₗᵢ (E := ℝ) ℂ).apply_symm_apply
      ((memLp_oneSidedLower x₀ ε hε).toLp (oneSidedLower x₀ ε))
  refine ext_inner_left ℂ fun g ↦ ?_
  rw [inner_wholeLineHilbertOp_eq_fourier, inner_neg_right,
    ← (Lp.fourierTransformₗᵢ (E := ℝ) ℂ).inner_map_map g
      ((memLp_cauchyLowerFun x₀ ε hε).toLp (cauchyLowerFun x₀ ε)),
    MeasureTheory.L2.inner_def, ← integral_neg]
  change ∫ ξ : ℝ, star (((Lp.fourierTransformₗᵢ (E := ℝ) ℂ) g : L2Real) ξ) *
      (Complex.I * TauCeti.rieszSymbol (1 : ℝ) ξ *
        (((Lp.fourierTransformₗᵢ (E := ℝ) ℂ)
          ((memLp_cauchyLowerFun x₀ ε hε).toLp (cauchyLowerFun x₀ ε)) : L2Real) ξ)) =
    ∫ ξ : ℝ, -⟪(((Lp.fourierTransformₗᵢ (E := ℝ) ℂ) g : L2Real) ξ),
      (((Lp.fourierTransformₗᵢ (E := ℝ) ℂ)
        ((memLp_cauchyLowerFun x₀ ε hε).toLp (cauchyLowerFun x₀ ε)) : L2Real) ξ)⟫_ℂ
  rw [hf]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.coeFn_rieszSymbolLp (1 : ℝ),
    (memLp_oneSidedLower x₀ ε hε).coeFn_toLp] with ξ hsym hL
  rw [hL, RCLike.inner_apply']
  simp only [starRingEnd_apply]
  by_cases hξ : ξ < 0
  · have hnorm : ‖ξ‖ = -ξ := Real.norm_of_nonpos hξ.le
    have hinner : ⟪ξ, (1 : ℝ)⟫_ℝ = ξ := by simp
    have hdiv : ξ / -ξ = -1 := by rw [div_neg, div_self hξ.ne]
    simp only [TauCeti.rieszSymbol_apply, hnorm, hinner, hdiv, Complex.ofReal_neg,
      Complex.ofReal_one]
    linear_combination star (((Lp.fourierTransformₗᵢ (E := ℝ) ℂ) g : L2Real) ξ) *
      oneSidedLower x₀ ε ξ * Complex.I_sq
  · simp [oneSidedLower, hξ]

end Papers.arxiv_2303_13693
