module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven D Miller, "A Stochastic Differential
   Equation For Laser Propagation In Medias With Random Gaussian Absorption Coefficients: A
   Modified Beer's Law Solution Via A Van Kampen Cluster Expansion", arXiv:2301.12752 (v2),
   https://arxiv.org/abs/2301.12752. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2301_12752.GaussianCorrelation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Mean-Square Differentiability of Regulated Gaussian Random Fields

This module formalizes mean-square (`L²(P)`) differentiability of regulated Gaussian random fields
from `arXiv:2301.12752v2` (`Appendix A, Lemma A.2`, `LASERTEXNTNUPDATE.tex:677-686`, Equation
(A.4)) and the stationary orthogonality identity `E[A(Z) A'(Z)] = 0` (`Proposition 2.2`,
`LASERTEXNTNUPDATE.tex:291-296`, Equation (2.20)):

- `HasMeanSquareDerivAt` and `HasMeanSquarePartialDerivAt`: mean-square (`L²(P)`) derivative and
  directional coordinate partial derivative `∇_j G(x)` on `EuclideanSpace ℝ (Fin n)`, together with
  the `|h|` right-hand and punctured-neighborhood limit forms matching Equation (A.4).
- `hasMeanSquareDerivAt_stochasticAbsorption`: mean-square derivative `α * sigmaA * G'(Z)` of the
  stochastic absorption coefficient `stochasticAbsorption sigmaA α G`.
- `mixedPartialCorr` and `contDiff_mixedPartialCorr`: the mixed second partial derivative
  `∂_y ∂_x corr(x, y)` of a two-point covariance kernel, preserving `C²` regularity from `C⁴`
  covariance.
- `exists_meanSquareDeriv_of_contDiff_corr` and `exists_second_meanSquareDeriv_of_contDiff_corr`:
  for any centered Gaussian field `G` with `C²` (resp. `C⁴`) covariance `corr`, existence of first
  (resp. first and second) centered Gaussian mean-square derivative processes `G'` (and `G''`) with
  covariance `mixedPartialCorr corr` (and `mixedPartialCorr (mixedPartialCorr corr)`).
- `exists_meanSquarePartialDeriv_euclidean` and `exists_second_meanSquarePartialDeriv_euclidean`:
  existence and Gaussianity of first-order `∇_j G(x)` and second-order `∇_i ∇_j G(x)` directional
  partial derivatives for centered Gaussian fields on `EuclideanSpace ℝ (Fin n)` matching
  `Appendix A, Lemma A.2`.
- `integral_mul_meanSquareDeriv_eq_zero_of_stationary` and
  `integral_stochasticAbsorption_mul_meanSquareDeriv_eq_zero_of_stationary`: orthogonality
  `E[G(Z) G'(Z)] = 0` and `E[A(Z) A'(Z)] = 0` for stationary `C²` correlation kernels.
- `contDiff_gaussianCorrelationKernel_top`, `contDiff_gaussianCorrelationKernel`,
  `exists_meanSquareDeriv_gaussianCorrelationKernel`, and
  `exists_second_meanSquareDeriv_gaussianCorrelationKernel`: `C^ω` / `C²` regularity and first- and
  second-order mean-square differentiability for `gaussianCorrelationKernel C zeta` (`zeta ≠ 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12752

open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped Topology NNReal ENNReal RealInnerProductSpace

/-! ### 1. Mean-Square Derivative Definitions and `|h|` Limit Corollaries -/

/-- A stochastic process `G : ℝ → Ω → ℝ` has mean-square (`L²(P)`) derivative `g' : Ω → ℝ` at `x`
when `g' ∈ L²(P)`, the difference quotients `(G(x + h) - G(x)) / h` lie in `L²(P)` for `h` near
`0` (`h ≠ 0`), and `E[((G(x + h) - G(x)) / h - g')^2] → 0` as `h → 0` (`h ≠ 0`). -/
@[expose] def HasMeanSquareDerivAt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (G : ℝ → Ω → ℝ) (g' : Ω → ℝ) (x : ℝ) (P : Measure Ω) : Prop :=
  MemLp g' 2 P ∧
    (∀ᶠ h : ℝ in 𝓝[≠] 0, MemLp (fun ω ↦ (G (x + h) ω - G x ω) / h) 2 P) ∧
    Tendsto (fun h : ℝ ↦ ∫ ω, ((G (x + h) ω - G x ω) / h - g' ω) ^ 2 ∂P) (𝓝[≠] 0) (𝓝 0)

theorem hasMeanSquareDerivAt_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (G : ℝ → Ω → ℝ) (g' : Ω → ℝ) (x : ℝ) (P : Measure Ω) :
    HasMeanSquareDerivAt G g' x P =
      (MemLp g' 2 P ∧
        (∀ᶠ h : ℝ in 𝓝[≠] 0, MemLp (fun ω ↦ (G (x + h) ω - G x ω) / h) 2 P) ∧
        Tendsto (fun h : ℝ ↦ ∫ ω, ((G (x + h) ω - G x ω) / h - g' ω) ^ 2 ∂P) (𝓝[≠] 0) (𝓝 0)) :=
  rfl

/-- Mean-square derivatives are unique almost everywhere. -/
theorem HasMeanSquareDerivAt.ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {g₁ g₂ : Ω → ℝ} {x : ℝ} {P : Measure Ω}
    (h₁ : HasMeanSquareDerivAt G g₁ x P) (h₂ : HasMeanSquareDerivAt G g₂ x P) :
    g₁ =ᵐ[P] g₂ := by
  let f₁ : Lp ℝ 2 P := h₁.1.toLp g₁
  let f₂ : Lp ℝ 2 P := h₂.1.toLp g₂
  have hnorm_sq : ∀ (g : Ω → ℝ) (hg : MemLp g 2 P) (h : ℝ)
      (hd : MemLp (fun ω ↦ (G (x + h) ω - G x ω) / h) 2 P),
      ‖hd.toLp (fun ω ↦ (G (x + h) ω - G x ω) / h) - hg.toLp g‖ =
        √(∫ ω, ((G (x + h) ω - G x ω) / h - g ω) ^ 2 ∂P) := by
    intro g hg h hd
    have hsq :
        ‖hd.toLp (fun ω ↦ (G (x + h) ω - G x ω) / h) - hg.toLp g‖ ^ 2 =
          ∫ ω, ((G (x + h) ω - G x ω) / h - g ω) ^ 2 ∂P := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hd.toLp _) (hg.toLp g), hd.coeFn_toLp, hg.coeFn_toLp] with
        ω hsub hdq hgω
      simp only [Pi.sub_apply] at hsub
      rw [hsub, hdq, hgω, RCLike.inner_apply, conj_trivial]
      ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hle :
      ∀ᶠ h : ℝ in 𝓝[≠] 0,
        ‖f₁ - f₂‖ ≤
          √(∫ ω, ((G (x + h) ω - G x ω) / h - g₁ ω) ^ 2 ∂P) +
            √(∫ ω, ((G (x + h) ω - G x ω) / h - g₂ ω) ^ 2 ∂P) := by
    filter_upwards [h₁.2.1] with h hd
    let dq : Lp ℝ 2 P := hd.toLp (fun ω ↦ (G (x + h) ω - G x ω) / h)
    calc
      ‖f₁ - f₂‖ = ‖(f₁ - dq) + (dq - f₂)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖f₁ - dq‖ + ‖dq - f₂‖ := norm_add_le _ _
      _ = ‖dq - f₁‖ + ‖dq - f₂‖ := by rw [norm_sub_rev f₁ dq]
      _ = √(∫ ω, ((G (x + h) ω - G x ω) / h - g₁ ω) ^ 2 ∂P) +
            √(∫ ω, ((G (x + h) ω - G x ω) / h - g₂ ω) ^ 2 ∂P) := by
        rw [hnorm_sq g₁ h₁.1 h hd, hnorm_sq g₂ h₂.1 h hd]
  have hlim1 :
      Tendsto (fun h : ℝ ↦ √(∫ ω, ((G (x + h) ω - G x ω) / h - g₁ ω) ^ 2 ∂P))
        (𝓝[≠] 0) (𝓝 0) := by
    have h0 :
        Tendsto (fun h : ℝ ↦ √(∫ ω, ((G (x + h) ω - G x ω) / h - g₁ ω) ^ 2 ∂P))
          (𝓝[≠] 0) (𝓝 (√0)) :=
      (Real.continuous_sqrt.tendsto 0).comp h₁.2.2
    rwa [Real.sqrt_zero] at h0
  have hlim2 :
      Tendsto (fun h : ℝ ↦ √(∫ ω, ((G (x + h) ω - G x ω) / h - g₂ ω) ^ 2 ∂P))
        (𝓝[≠] 0) (𝓝 0) := by
    have h0 :
        Tendsto (fun h : ℝ ↦ √(∫ ω, ((G (x + h) ω - G x ω) / h - g₂ ω) ^ 2 ∂P))
          (𝓝[≠] 0) (𝓝 (√0)) :=
      (Real.continuous_sqrt.tendsto 0).comp h₂.2.2
    rwa [Real.sqrt_zero] at h0
  have hlim :
      Tendsto (fun h : ℝ ↦
        √(∫ ω, ((G (x + h) ω - G x ω) / h - g₁ ω) ^ 2 ∂P) +
          √(∫ ω, ((G (x + h) ω - G x ω) / h - g₂ ω) ^ 2 ∂P))
        (𝓝[≠] 0) (𝓝 0) := by
    simpa only [add_zero] using hlim1.add hlim2
  have hnorm_le : ‖f₁ - f₂‖ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hle
  have hf_eq : f₁ = f₂ := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm_le (norm_nonneg _)))
  refine h₁.1.coeFn_toLp.symm.trans ?_
  change (f₁ : Ω → ℝ) =ᵐ[P] g₂
  rw [hf_eq]
  exact h₂.1.coeFn_toLp

/-- Directional mean-square partial derivative `∇_j G(x)` of a spatial random field
`G : EuclideanSpace ℝ (Fin n) → Ω → ℝ` along the `j`-th coordinate vector
`EuclideanSpace.single j (1 : ℝ)` (`Appendix A, Lemma A.2`, `LASERTEXNTNUPDATE.tex:677-686`,
Equation (A.4)). -/
@[expose] def HasMeanSquarePartialDerivAt {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (G : EuclideanSpace ℝ (Fin n) → Ω → ℝ) (g' : Ω → ℝ) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (P : Measure Ω) : Prop :=
  HasMeanSquareDerivAt (fun t ω ↦ G (x + t • EuclideanSpace.single j (1 : ℝ)) ω) g' 0 P

theorem hasMeanSquarePartialDerivAt_def {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (G : EuclideanSpace ℝ (Fin n) → Ω → ℝ) (g' : Ω → ℝ) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (P : Measure Ω) :
    HasMeanSquarePartialDerivAt G g' j x P =
      HasMeanSquareDerivAt (fun t ω ↦ G (x + t • EuclideanSpace.single j (1 : ℝ)) ω) g' 0 P :=
  rfl

private lemma tendsto_meanSquarePartialDeriv_nhdsGT
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : EuclideanSpace ℝ (Fin n) → Ω → ℝ} {g' : Ω → ℝ} {j : Fin n}
    {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hderiv : HasMeanSquarePartialDerivAt G g' j x P) :
    Tendsto (fun h : ℝ ↦
      ∫ ω, ((G (x + h • EuclideanSpace.single j (1 : ℝ)) ω - G x ω) / h - g' ω) ^ 2 ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  have ht :
      Tendsto (fun t : ℝ ↦
        ∫ ω, ((G (x + t • EuclideanSpace.single j (1 : ℝ)) ω - G x ω) / t - g' ω) ^ 2 ∂P)
        (𝓝[≠] 0) (𝓝 0) := by
    simpa [HasMeanSquarePartialDerivAt, HasMeanSquareDerivAt] using hderiv.2.2
  exact ht.mono_left (nhdsWithin_mono 0 fun _ (hh : 0 < _) ↦ ne_of_gt hh)

/-- Right-hand limit `h → 0⁺` with `|h|` for a directional mean-square partial derivative, matching
Equation (A.4) of `arXiv:2301.12752v2` (`LASERTEXNTNUPDATE.tex:677-686`). -/
theorem tendsto_meanSquarePartialDeriv_nhdsGT_abs
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : EuclideanSpace ℝ (Fin n) → Ω → ℝ} {g' : Ω → ℝ} {j : Fin n}
    {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hderiv : HasMeanSquarePartialDerivAt G g' j x P) :
    Tendsto (fun h : ℝ ↦
      ∫ ω, ((G (x + |h| • EuclideanSpace.single j (1 : ℝ)) ω - G x ω) / |h| - g' ω) ^ 2 ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_meanSquarePartialDeriv_nhdsGT hderiv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [abs_of_pos hh]

/-- Punctured-neighborhood limit `h → 0` (`h ≠ 0`) with `|h|` for a directional mean-square partial
derivative (`Appendix A, Lemma A.2`, `LASERTEXNTNUPDATE.tex:677-686`, Equation (A.4)). -/
theorem tendsto_meanSquarePartialDeriv_nhdsNE_abs
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : EuclideanSpace ℝ (Fin n) → Ω → ℝ} {g' : Ω → ℝ} {j : Fin n}
    {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hderiv : HasMeanSquarePartialDerivAt G g' j x P) :
    Tendsto (fun h : ℝ ↦
      ∫ ω, ((G (x + |h| • EuclideanSpace.single j (1 : ℝ)) ω - G x ω) / |h| - g' ω) ^ 2 ∂P)
      (𝓝[≠] 0) (𝓝 0) := by
  have habs : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : ContinuousAt (fun h : ℝ ↦ |h|) 0 := continuous_abs.continuousAt
      rw [ContinuousAt, abs_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      exact abs_pos.mpr hh
  exact (tendsto_meanSquarePartialDeriv_nhdsGT hderiv).comp habs

/-- Vector-increment limit `h → 0` (`h ≠ 0` in `EuclideanSpace ℝ (Fin n)`) with `‖h‖` for a
directional mean-square partial derivative (`Appendix A, Lemma A.2`,
`LASERTEXNTNUPDATE.tex:677-686`, Equation (A.4)). -/
theorem tendsto_meanSquarePartialDeriv_norm
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : EuclideanSpace ℝ (Fin n) → Ω → ℝ} {g' : Ω → ℝ} {j : Fin n}
    {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hderiv : HasMeanSquarePartialDerivAt G g' j x P) :
    Tendsto (fun h : EuclideanSpace ℝ (Fin n) ↦
      ∫ ω, ((G (x + ‖h‖ • EuclideanSpace.single j (1 : ℝ)) ω - G x ω) / ‖h‖ - g' ω) ^ 2 ∂P)
      (𝓝[≠] 0) (𝓝 0) := by
  have hnorm : Tendsto (fun h : EuclideanSpace ℝ (Fin n) ↦ ‖h‖) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : ContinuousAt (fun h : EuclideanSpace ℝ (Fin n) ↦ ‖h‖) 0 :=
        continuous_norm.continuousAt
      rw [ContinuousAt, norm_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      exact norm_pos_iff.mpr hh
  exact (tendsto_meanSquarePartialDeriv_nhdsGT hderiv).comp hnorm

/-- Mixed second partial derivative `∂_y ∂_x corr(x, y)` of a two-point covariance kernel
`corr : ℝ → ℝ → ℝ`. -/
@[expose] def mixedPartialCorr (corr : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun v ↦ deriv (fun u ↦ corr u v) x) y

theorem mixedPartialCorr_def (corr : ℝ → ℝ → ℝ) (x y : ℝ) :
    mixedPartialCorr corr x y = deriv (fun v ↦ deriv (fun u ↦ corr u v) x) y :=
  rfl

/-! ### 2. Mixed Difference Quotients of `C²` Covariance Kernels -/

private lemma exists_deriv_eq_slope_ne {f f' : ℝ → ℝ}
    (hf : ∀ z : ℝ, HasDerivAt f (f' z) z) (x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    ∃ ξ : ℝ, |ξ - x| < |h| ∧ (f (x + h) - f x) / h = f' ξ := by
  rcases lt_or_gt_of_ne hh with hneg | hpos
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : x + h < x)
      (fun z _ ↦ (hf z).continuousAt.continuousWithinAt) (fun z _ ↦ hf z)
    refine ⟨ξ, ?_, ?_⟩
    · rw [abs_of_neg (by linarith [hξ.2]), abs_of_neg hneg]
      linarith [hξ.1]
    · rw [hslope]
      field_simp [hh, show x - (x + h) ≠ 0 by linarith]
      ring
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : x < x + h)
      (fun z _ ↦ (hf z).continuousAt.continuousWithinAt) (fun z _ ↦ hf z)
    refine ⟨ξ, ?_, ?_⟩
    · rw [abs_of_pos (by linarith [hξ.1]), abs_of_pos hpos]
      linarith [hξ.2]
    · rw [hslope, add_sub_cancel_left]

private lemma exists_mixedPartial_structure {corr : ℝ → ℝ → ℝ}
    (hcorr : ContDiff ℝ 2 (Function.uncurry corr)) :
    ∃ (D₁ D₂₁ : ℝ × ℝ → ℝ),
      (∀ u v : ℝ, HasDerivAt (fun u' ↦ corr u' v) (D₁ (u, v)) u) ∧
      (∀ u v : ℝ, HasDerivAt (fun v' ↦ D₁ (u, v')) (D₂₁ (u, v)) v) ∧
      Continuous D₂₁ ∧
      (∀ x y : ℝ, D₂₁ (x, y) = mixedPartialCorr corr x y) := by
  let F : ℝ × ℝ → ℝ := Function.uncurry corr
  have hF_diff : Differentiable ℝ F := hcorr.differentiable (by norm_num)
  let D₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ F p ((1 : ℝ), (0 : ℝ))
  have hD₁_deriv : ∀ u v : ℝ, HasDerivAt (fun u' ↦ corr u' v) (D₁ (u, v)) u := by
    intro u v
    have hline : HasDerivAt (fun u' : ℝ ↦ (u', v)) ((1 : ℝ), (0 : ℝ)) u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
    exact (hF_diff (u, v)).hasFDerivAt.comp_hasDerivAt u hline
  have hD₁_cd : ContDiff ℝ 1 D₁ :=
    (hcorr.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hD₁_diff : Differentiable ℝ D₁ := hD₁_cd.differentiable (by norm_num)
  let D₂₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ D₁ p ((0 : ℝ), (1 : ℝ))
  have hD₂₁_deriv : ∀ u v : ℝ, HasDerivAt (fun v' ↦ D₁ (u, v')) (D₂₁ (u, v)) v := by
    intro u v
    have hline : HasDerivAt (fun v' : ℝ ↦ (u, v')) ((0 : ℝ), (1 : ℝ)) v :=
      (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
    exact (hD₁_diff (u, v)).hasFDerivAt.comp_hasDerivAt v hline
  have hD₂₁_cd : ContDiff ℝ 0 D₂₁ :=
    (hD₁_cd.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const
  have hD₂₁_cont : Continuous D₂₁ := hD₂₁_cd.continuous
  refine ⟨D₁, D₂₁, hD₁_deriv, hD₂₁_deriv, hD₂₁_cont, fun x y ↦ ?_⟩
  rw [mixedPartialCorr_def]
  have hinner : (fun v ↦ deriv (fun u ↦ corr u v) x) = fun v ↦ D₁ (x, v) := by
    ext v
    exact (hD₁_deriv x v).deriv
  rw [hinner, (hD₂₁_deriv x y).deriv]

private lemma tendsto_mixedDiffQuot {corr : ℝ → ℝ → ℝ}
    (hcorr : ContDiff ℝ 2 (Function.uncurry corr)) (x y : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦
      ((corr (x + p.1) (y + p.2) - corr (x + p.1) y) -
        (corr x (y + p.2) - corr x y)) / (p.1 * p.2))
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 (mixedPartialCorr corr x y)) := by
  obtain ⟨D₁, D₂₁, hD₁, hD₂₁, hD₂₁_cont, hD₂₁_eq⟩ := exists_mixedPartial_structure hcorr
  rw [← hD₂₁_eq x y, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.mp hD₂₁_cont.continuousAt ε hε
  have hmem :
      (Metric.ball (0 : ℝ) δ ∩ ({0}ᶜ : Set ℝ)) ×ˢ
        (Metric.ball (0 : ℝ) δ ∩ ({0}ᶜ : Set ℝ)) ∈ 𝓝[≠] (0 : ℝ) ×ˢ 𝓝[≠] (0 : ℝ) :=
    prod_mem_prod (inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ)) self_mem_nhdsWithin)
      (inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ)) self_mem_nhdsWithin)
  filter_upwards [hmem] with ⟨h, k⟩ ⟨⟨hh_ball, hh_ne⟩, ⟨hk_ball, hk_ne⟩⟩
  have hh0 : h ≠ 0 := hh_ne
  have hk0 : k ≠ 0 := hk_ne
  have hh_abs : |h| < δ := by simpa [Real.dist_eq] using hh_ball
  have hk_abs : |k| < δ := by simpa [Real.dist_eq] using hk_ball
  let φ : ℝ → ℝ := fun u ↦ corr u (y + k) - corr u y
  have hφ : ∀ u : ℝ, HasDerivAt φ (D₁ (u, y + k) - D₁ (u, y)) u :=
    fun u ↦ (hD₁ u (y + k)).sub (hD₁ u y)
  obtain ⟨ξ, hξ_abs, hξ_eq⟩ := exists_deriv_eq_slope_ne hφ x hh0
  obtain ⟨η, hη_abs, hη_eq⟩ := exists_deriv_eq_slope_ne (fun v ↦ hD₂₁ ξ v) y hk0
  have hquot :
      ((corr (x + h) (y + k) - corr (x + h) y) - (corr x (y + k) - corr x y)) / (h * k) =
        D₂₁ (ξ, η) := by
    rw [← div_div]
    change (φ (x + h) - φ x) / h / k = D₂₁ (ξ, η)
    rw [hξ_eq, hη_eq]
  rw [hquot]
  refine hδ_spec ?_
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt (hξ_abs.trans hh_abs) (hη_abs.trans hk_abs)

/-! ### 3. `L²(P)` Completeness and Gaussianity of `L²(P)` Limits -/

private lemma norm_exp_ofReal_mul_I_sub_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * I) - Complex.exp ((y : ℂ) * I)‖ ≤ |x - y| := by
  let g : ℝ → ℂ := fun θ ↦ Complex.exp ((θ : ℂ) * I)
  have hg_deriv : ∀ θ : ℝ, HasDerivAt g (I * Complex.exp ((θ : ℂ) * I)) θ := by
    intro θ
    have hmul : HasDerivAt (fun θ : ℝ ↦ (θ : ℂ) * I) (1 * I) θ :=
      (Complex.ofRealCLM.hasDerivAt).mul_const I
    simpa [g, mul_comm] using hmul.cexp
  have hbound :
      ‖g x - g y‖ ≤ (1 : ℝ) * ‖x - y‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le (fun θ _ ↦ (hg_deriv θ).differentiableAt)
      (fun θ _ ↦ by
        rw [(hg_deriv θ).deriv, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_exp_ofReal_mul_I])
      convex_univ (mem_univ y) (mem_univ x)
  simpa [g, Real.norm_eq_abs] using hbound

private lemma hasGaussianLaw_of_tendsto_L2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z_n : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hgauss : ∀ n : ℕ, HasGaussianLaw (Z_n n) P)
    (hmean : ∀ n : ℕ, ∫ ω, Z_n n ω ∂P = 0)
    (hZ : MemLp Z 2 P)
    (htend : Tendsto (fun n : ℕ ↦ ∫ ω, (Z_n n ω - Z ω) ^ 2 ∂P) atTop (𝓝 0)) :
    HasGaussianLaw Z P ∧ ∫ ω, Z ω ∂P = 0 := by
  let f_n : ℕ → Lp ℝ 2 P := fun n ↦ (hgauss n).memLp_two.toLp (Z_n n)
  let f : Lp ℝ 2 P := hZ.toLp Z
  have hfn_ae : ∀ n : ℕ, (f_n n : Ω → ℝ) =ᵐ[P] Z_n n :=
    fun n ↦ (hgauss n).memLp_two.coeFn_toLp
  have hf_ae : (f : Ω → ℝ) =ᵐ[P] Z := hZ.coeFn_toLp
  have hnorm_sq : ∀ n : ℕ, ‖f_n n - f‖ ^ 2 = ∫ ω, (Z_n n ω - Z ω) ^ 2 ∂P := by
    intro n
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (f_n n) f, hfn_ae n, hf_ae] with ω hsub hn hZω
    simp only [Pi.sub_apply] at hsub
    rw [hsub, hn, hZω, RCLike.inner_apply, conj_trivial]
    ring
  have hfn_tend : Tendsto f_n atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt : Tendsto (fun n ↦ √(‖f_n n - f‖ ^ 2)) atTop (𝓝 (√0)) :=
      (Real.continuous_sqrt.tendsto 0).comp (htend.congr fun n ↦ (hnorm_sq n).symm)
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hone_mem : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const (1 : ℝ)
  let one_lp : Lp ℝ 2 P := hone_mem.toLp (fun _ ↦ (1 : ℝ))
  have hone_ae : (one_lp : Ω → ℝ) =ᵐ[P] fun _ ↦ (1 : ℝ) := hone_mem.coeFn_toLp
  have hmean_Z : ∫ ω, Z ω ∂P = 0 := by
    have hlim1 : Tendsto (fun n ↦ inner ℝ one_lp (f_n n)) atTop (𝓝 (inner ℝ one_lp f)) :=
      ((continuous_inner.comp (continuous_const.prodMk continuous_id)).tendsto _).comp hfn_tend
    have hzero_n : ∀ n : ℕ, inner ℝ one_lp (f_n n) = 0 := by
      intro n
      rw [L2.inner_def]
      have hint : ∫ ω, inner ℝ (one_lp ω) (f_n n ω) ∂P = ∫ ω, Z_n n ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hone_ae, hfn_ae n] with ω h1 hn
        simp [RCLike.inner_apply, h1, hn]
      rw [hint, hmean n]
    have hinner_Z : inner ℝ one_lp f = ∫ ω, Z ω ∂P := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hone_ae, hf_ae] with ω h1 hZω
      simp [RCLike.inner_apply, h1, hZω]
    rw [← hinner_Z]
    exact tendsto_nhds_unique hlim1 (tendsto_const_nhds.congr fun n ↦ (hzero_n n).symm)
  have hvar_eq : ∀ (g : Ω → ℝ) (hg : MemLp g 2 P),
      (∫ ω, g ω ∂P = 0) → Var[g; P] = ‖hg.toLp g‖ ^ 2 := by
    intro g hg hm0
    rw [variance_eq_integral hg.aemeasurable, hm0, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with ω hgω
    simp only [sub_zero, hgω, RCLike.inner_apply, conj_trivial]
    ring
  have hvar_tend : Tendsto (fun n ↦ Var[Z_n n; P]) atTop (𝓝 Var[Z; P]) := by
    have hnorm2 : Tendsto (fun n ↦ ‖f_n n‖ ^ 2) atTop (𝓝 (‖f‖ ^ 2)) :=
      ((continuous_norm.pow 2).tendsto f).comp hfn_tend
    rw [hvar_eq Z hZ hmean_Z]
    exact hnorm2.congr' (Eventually.of_forall fun n ↦ (hvar_eq (Z_n n) (hgauss n).memLp_two
      (hmean n)).symm)
  let v : ℝ≥0 := ⟨Var[Z; P], variance_nonneg Z P⟩
  let v_n : ℕ → ℝ≥0 := fun n ↦ ⟨Var[Z_n n; P], variance_nonneg (Z_n n) P⟩
  have hlaw_n : ∀ n : ℕ, P.map (Z_n n) = gaussianReal 0 (v_n n) := by
    intro n
    rw [(hgauss n).map_eq_gaussianReal, hmean n]
    congr 1
    exact Real.toNNReal_of_nonneg (variance_nonneg (Z_n n) P)
  have hmap_Z : P.map Z = gaussianReal 0 v := by
    refine Measure.ext_of_charFun ?_
    ext t
    rw [charFun_gaussianReal, charFun_apply_real, integral_map hZ.aemeasurable (by fun_prop)]
    have hlim_rhs :
        Tendsto (fun n ↦ Complex.exp (-(Var[Z_n n; P] : ℂ) * (t : ℂ) ^ 2 / 2))
          atTop (𝓝 (Complex.exp ((t : ℂ) * (0 : ℝ) * I - (v : ℂ) * (t : ℂ) ^ 2 / 2))) := by
      have hvc : Tendsto (fun n ↦ (Var[Z_n n; P] : ℂ)) atTop (𝓝 (Var[Z; P] : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp hvar_tend
      have harg :
          Tendsto (fun n ↦ -(Var[Z_n n; P] : ℂ) * (t : ℂ) ^ 2 / 2) atTop
            (𝓝 ((t : ℂ) * (0 : ℝ) * I - (v : ℂ) * (t : ℂ) ^ 2 / 2)) := by
        have hsub := (hvc.neg.mul_const ((t : ℂ) ^ 2)).div_const (2 : ℂ)
        have heq : (-(Var[Z; P] : ℂ) * (t : ℂ) ^ 2 / 2) =
            ((t : ℂ) * (0 : ℝ) * I - (v : ℂ) * (t : ℂ) ^ 2 / 2) := by
          have hv_coe : ((v : ℝ) : ℂ) = (Var[Z; P] : ℂ) := rfl
          rw [hv_coe]
          simp only [ofReal_zero, mul_zero, zero_mul, zero_sub]
          ring
        exact heq ▸ hsub
      exact Complex.continuous_exp.continuousAt.tendsto.comp harg
    have hlim_lhs :
        Tendsto (fun n ↦ ∫ ω, Complex.exp ((t : ℂ) * (Z_n n ω : ℂ) * I) ∂P)
          atTop (𝓝 (∫ ω, Complex.exp ((t : ℂ) * (Z ω : ℂ) * I) ∂P)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hint_n : ∀ n : ℕ, Integrable (fun ω ↦ Complex.exp ((t : ℂ) * (Z_n n ω : ℂ) * I)) P := by
        intro n
        have hcont : Continuous fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * I) := by fun_prop
        refine Integrable.of_bound
          (hcont.measurable.comp_aemeasurable (hgauss n).aemeasurable).aestronglyMeasurable 1
          (ae_of_all _ fun ω ↦ ?_)
        rw [show (t : ℂ) * (Z_n n ω : ℂ) * I = ((t * Z_n n ω : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hint_Z : Integrable (fun ω ↦ Complex.exp ((t : ℂ) * (Z ω : ℂ) * I)) P := by
        have hcont : Continuous fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * I) := by fun_prop
        refine Integrable.of_bound
          (hcont.measurable.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable 1
          (ae_of_all _ fun ω ↦ ?_)
        rw [show (t : ℂ) * (Z ω : ℂ) * I = ((t * Z ω : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hbound_n : ∀ n : ℕ,
          ‖(∫ ω, Complex.exp ((t : ℂ) * (Z_n n ω : ℂ) * I) ∂P) -
            (∫ ω, Complex.exp ((t : ℂ) * (Z ω : ℂ) * I) ∂P)‖ ≤ |t| * ‖f_n n - f‖ := by
        intro n
        rw [← integral_sub (hint_n n) hint_Z]
        have habs_mem : MemLp (fun ω ↦ |Z_n n ω - Z ω|) 2 P :=
          ((hgauss n).memLp_two.sub hZ).abs
        have hmono :
            ∫ ω, ‖Complex.exp ((t : ℂ) * (Z_n n ω : ℂ) * I) -
              Complex.exp ((t : ℂ) * (Z ω : ℂ) * I)‖ ∂P ≤
              ∫ ω, |t| * |Z_n n ω - Z ω| ∂P := by
          refine integral_mono (hint_n n |>.sub hint_Z).norm
            ((habs_mem.integrable one_le_two).const_mul |t|) fun ω ↦ ?_
          rw [show (t : ℂ) * (Z_n n ω : ℂ) * I = ((t * Z_n n ω : ℝ) : ℂ) * I by push_cast; ring,
            show (t : ℂ) * (Z ω : ℂ) * I = ((t * Z ω : ℝ) : ℂ) * I by push_cast; ring,
            ← abs_mul, mul_sub]
          exact norm_exp_ofReal_mul_I_sub_le (t * Z_n n ω) (t * Z ω)
        refine (norm_integral_le_integral_norm _).trans (hmono.trans ?_)
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
        let u_abs : Lp ℝ 2 P := habs_mem.toLp (fun ω ↦ |Z_n n ω - Z ω|)
        have hu_ae : (u_abs : Ω → ℝ) =ᵐ[P] fun ω ↦ |Z_n n ω - Z ω| := habs_mem.coeFn_toLp
        have hu_inner : ∫ ω, |Z_n n ω - Z ω| ∂P = inner ℝ one_lp u_abs := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hone_ae, hu_ae] with ω h1 hu
          simp [RCLike.inner_apply, h1, hu]
        have hone_norm : ‖one_lp‖ ≤ 1 := by
          have hsq : ‖one_lp‖ ^ 2 = 1 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            have h11 : ∫ ω, inner ℝ (one_lp ω) (one_lp ω) ∂P = ∫ _ : Ω, (1 : ℝ) ∂P := by
              refine integral_congr_ae ?_
              filter_upwards [hone_ae] with ω h1
              simp [h1]
            rw [h11, integral_const, probReal_univ, smul_eq_mul, mul_one]
          nlinarith [norm_nonneg one_lp]
        have hu_norm : ‖u_abs‖ = ‖f_n n - f‖ := by
          have hsq1 : ‖u_abs‖ ^ 2 = ∫ ω, (Z_n n ω - Z ω) ^ 2 ∂P := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hu_ae] with ω hu
            simp [hu, sq]
          have hsq2 : ‖f_n n - f‖ ^ 2 = ∫ ω, (Z_n n ω - Z ω) ^ 2 ∂P := hnorm_sq n
          nlinarith [norm_nonneg u_abs, norm_nonneg (f_n n - f)]
        calc
          ∫ ω, |Z_n n ω - Z ω| ∂P = inner ℝ one_lp u_abs := hu_inner
          _ ≤ ‖one_lp‖ * ‖u_abs‖ := real_inner_le_norm one_lp u_abs
          _ ≤ 1 * ‖f_n n - f‖ := by
            rw [hu_norm]
            exact mul_le_mul_of_nonneg_right hone_norm (norm_nonneg (f_n n - f))
          _ = ‖f_n n - f‖ := one_mul _
      have hzero : Tendsto (fun n ↦ |t| * ‖f_n n - f‖) atTop (𝓝 0) := by
        have hfn0 : Tendsto (fun n ↦ ‖f_n n - f‖) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp hfn_tend
        simpa using hfn0.const_mul |t|
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound_n hzero
    have heq_n : ∀ n : ℕ,
        (∫ ω, Complex.exp ((t : ℂ) * (Z_n n ω : ℂ) * I) ∂P) =
          Complex.exp (-(Var[Z_n n; P] : ℂ) * (t : ℂ) ^ 2 / 2) := by
      intro n
      have hcf := (hgauss n).charFun_map_eq t
      rw [charFun_apply_real, integral_map (hgauss n).aemeasurable (by fun_prop)] at hcf
      have hm0 : (∫ x : Ω, inner ℝ t (Z_n n x) ∂P) = 0 := by
        simp only [RCLike.inner_apply, conj_trivial]
        rw [integral_mul_const, hmean n, zero_mul]
      have hvar_mul : Var[fun ω ↦ inner ℝ t (Z_n n ω); P] = t ^ 2 * Var[Z_n n; P] := by
        rw [show (fun ω ↦ inner ℝ t (Z_n n ω)) = fun ω ↦ t * Z_n n ω by
            ext ω; simp [RCLike.inner_apply, mul_comm],
          variance_const_mul]
      rw [hcf, hm0, hvar_mul]
      push_cast
      ring_nf
    simp_rw [heq_n] at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  exact ⟨⟨hZ.aemeasurable, by rw [hmap_Z]; infer_instance⟩, hmean_Z⟩

/-! ### 4. Mean-Square Derivative of Centered Gaussian Fields (Lemma A.2) -/

private def diffQuot {Ω : Type*} (G : ℝ → Ω → ℝ) (x h : ℝ) (ω : Ω) : ℝ :=
  (G (x + h) ω - G x ω) / h

private lemma memLp_diffQuot {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {P : Measure Ω} (hGp : IsGaussianProcess G P) (x h : ℝ) :
    MemLp (diffQuot G x h) 2 P := by
  have h1 : MemLp (G (x + h)) 2 P := (hGp.hasGaussianLaw_eval (x + h)).memLp_two
  have h2 : MemLp (G x) 2 P := (hGp.hasGaussianLaw_eval x).memLp_two
  have heq : diffQuot G x h = fun ω ↦ h⁻¹ * (G (x + h) ω - G x ω) := by
    ext ω
    simp [diffQuot, div_eq_inv_mul]
  rw [heq]
  exact (h1.sub h2).const_mul h⁻¹

private def diffQuotLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {P : Measure Ω} (hGp : IsGaussianProcess G P) (x h : ℝ) : Lp ℝ 2 P :=
  (memLp_diffQuot hGp x h).toLp (diffQuot G x h)

private lemma coeFn_diffQuotLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {P : Measure Ω} (hGp : IsGaussianProcess G P) (x h : ℝ) :
    (diffQuotLp hGp x h : Ω → ℝ) =ᵐ[P] diffQuot G x h :=
  (memLp_diffQuot hGp x h).coeFn_toLp

private lemma inner_diffQuotLp_pair {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G₁ G₂ : ℝ → Ω → ℝ} {corr₁₂ : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hGp₁ : IsGaussianProcess G₁ P) (hGp₂ : IsGaussianProcess G₂ P)
    (hcov : ∀ z₁ z₂ : ℝ, ∫ ω, G₁ z₁ ω * G₂ z₂ ω ∂P = corr₁₂ z₁ z₂)
    (x y : ℝ) {h k : ℝ} (hh : h ≠ 0) (hk : k ≠ 0) :
    inner ℝ (diffQuotLp hGp₁ x h) (diffQuotLp hGp₂ y k) =
      ((corr₁₂ (x + h) (y + k) - corr₁₂ (x + h) y) -
        (corr₁₂ x (y + k) - corr₁₂ x y)) / (h * k) := by
  have := hGp₁.isProbabilityMeasure
  have hint_mul : ∀ a b : ℝ, Integrable (fun ω ↦ G₁ a ω * G₂ b ω) P := fun a b ↦
    (hGp₁.hasGaussianLaw_eval a).memLp_two.integrable_mul (hGp₂.hasGaussianLaw_eval b).memLp_two
  rw [L2.inner_def]
  have hrew1 :
      ∫ ω, inner ℝ (diffQuotLp hGp₁ x h ω) (diffQuotLp hGp₂ y k ω) ∂P =
        ∫ ω, (h * k)⁻¹ * ((G₁ (x + h) ω * G₂ (y + k) ω - G₁ (x + h) ω * G₂ y ω) -
          (G₁ x ω * G₂ (y + k) ω - G₁ x ω * G₂ y ω)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_diffQuotLp hGp₁ x h, coeFn_diffQuotLp hGp₂ y k] with ω hx hy
    rw [hx, hy, RCLike.inner_apply, conj_trivial]
    simp only [diffQuot]
    field_simp [hh, hk]
  have hint1 : Integrable (fun ω ↦ G₁ (x + h) ω * G₂ (y + k) ω - G₁ (x + h) ω * G₂ y ω) P :=
    (hint_mul (x + h) (y + k)).sub (hint_mul (x + h) y)
  have hint2 : Integrable (fun ω ↦ G₁ x ω * G₂ (y + k) ω - G₁ x ω * G₂ y ω) P :=
    (hint_mul x (y + k)).sub (hint_mul x y)
  rw [hrew1, integral_const_mul, integral_sub hint1 hint2,
    integral_sub (hint_mul (x + h) (y + k)) (hint_mul (x + h) y),
    integral_sub (hint_mul x (y + k)) (hint_mul x y),
    hcov, hcov, hcov, hcov, inv_mul_eq_div]

private lemma inner_diffQuotLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hGp : IsGaussianProcess G P)
    (hcov : ∀ z₁ z₂ : ℝ, ∫ ω, G z₁ ω * G z₂ ω ∂P = corr z₁ z₂)
    (x y : ℝ) {h k : ℝ} (hh : h ≠ 0) (hk : k ≠ 0) :
    inner ℝ (diffQuotLp hGp x h) (diffQuotLp hGp y k) =
      ((corr (x + h) (y + k) - corr (x + h) y) - (corr x (y + k) - corr x y)) / (h * k) :=
  inner_diffQuotLp_pair hGp hGp hcov x y hh hk

private lemma tendsto_diffQuotLp_of_hasMeanSquareDerivAt
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {G : ℝ → Ω → ℝ} {P : Measure Ω}
    (hGp : IsGaussianProcess G P) {g' : Ω → ℝ} {x : ℝ}
    (hderiv : HasMeanSquareDerivAt G g' x P) :
    Tendsto (diffQuotLp hGp x) (𝓝[≠] 0) (𝓝 (hderiv.1.toLp g')) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ h : ℝ,
      ‖diffQuotLp hGp x h - hderiv.1.toLp g'‖ ^ 2 =
        ∫ ω, ((G (x + h) ω - G x ω) / h - g' ω) ^ 2 ∂P := by
    intro h
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (diffQuotLp hGp x h) (hderiv.1.toLp g'),
      coeFn_diffQuotLp hGp x h, hderiv.1.coeFn_toLp] with ω hsub h1 h2
    simp only [Pi.sub_apply] at hsub
    rw [hsub, h1, h2, diffQuot, RCLike.inner_apply, conj_trivial]
    ring
  have hsqrt :
      Tendsto (fun h : ℝ ↦ √(‖diffQuotLp hGp x h - hderiv.1.toLp g'‖ ^ 2))
        (𝓝[≠] 0) (𝓝 (√0)) :=
    (Real.continuous_sqrt.tendsto 0).comp (hderiv.2.2.congr fun h ↦ (hsq h).symm)
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

private lemma tendsto_inv_nat_nhdsNE_zero :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  exact Eventually.of_forall fun n ↦ ne_of_gt (by positivity)

private lemma norm_sq_sub_eq_inner {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (u v : Lp ℝ 2 P) :
    ‖u - v‖ ^ 2 = inner ℝ u u - 2 * inner ℝ u v + inner ℝ v v := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_comm v u]
  ring

private lemma tendsto_norm_sq_diffQuotLp_sub
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ}
    {P : Measure Ω} (hGp : IsGaussianProcess G P)
    (hcov : ∀ z₁ z₂ : ℝ, ∫ ω, G z₁ ω * G z₂ ω ∂P = corr z₁ z₂)
    (hcorr : ContDiff ℝ 2 (Function.uncurry corr)) (x : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ ‖diffQuotLp hGp x p.1 - diffQuotLp hGp x p.2‖ ^ 2)
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 0) := by
  have hmix := tendsto_mixedDiffQuot hcorr x x
  have h11 : Tendsto (fun p : ℝ × ℝ ↦
      ((corr (x + p.1) (x + p.1) - corr (x + p.1) x) -
        (corr x (x + p.1) - corr x x)) / (p.1 * p.1))
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 (mixedPartialCorr corr x x)) :=
    hmix.comp (tendsto_fst.prodMk tendsto_fst)
  have h22 : Tendsto (fun p : ℝ × ℝ ↦
      ((corr (x + p.2) (x + p.2) - corr (x + p.2) x) -
        (corr x (x + p.2) - corr x x)) / (p.2 * p.2))
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 (mixedPartialCorr corr x x)) :=
    hmix.comp (tendsto_snd.prodMk tendsto_snd)
  have hcomb := (h11.sub (hmix.const_mul 2)).add h22
  have hlim0 : (mixedPartialCorr corr x x - 2 * mixedPartialCorr corr x x +
      mixedPartialCorr corr x x) = 0 := by ring
  rw [hlim0] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with
    ⟨h, k⟩ ⟨(hh : h ≠ 0), (hk : k ≠ 0)⟩
  rw [norm_sq_sub_eq_inner, inner_diffQuotLp hGp hcov x x hh hh,
    inner_diffQuotLp hGp hcov x x hh hk, inner_diffQuotLp hGp hcov x x hk hk]

private lemma cauchy_of_tendsto_norm_sq_sub {E : Type*} [SeminormedAddCommGroup E] (f : ℝ → E)
    (h : Tendsto (fun p : ℝ × ℝ ↦ ‖f p.1 - f p.2‖ ^ 2) (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 0)) :
    Cauchy ((𝓝[≠] (0 : ℝ)).map f) := by
  rw [Metric.cauchy_iff]
  refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
  obtain ⟨t, ht_mem, ht_sub⟩ :=
    mem_prod_self_iff.mp ((tendsto_order.mp h).2 (ε ^ 2) (sq_pos_of_pos hε))
  refine ⟨f '' t, image_mem_map ht_mem, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  have hab : ‖f a - f b‖ ^ 2 < ε ^ 2 := ht_sub (Set.mk_mem_prod ha hb)
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (f a - f b)]

private lemma cauchy_diffQuotLp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ}
    {P : Measure Ω} (hGp : IsGaussianProcess G P)
    (hcov : ∀ z₁ z₂ : ℝ, ∫ ω, G z₁ ω * G z₂ ω ∂P = corr z₁ z₂)
    (hcorr : ContDiff ℝ 2 (Function.uncurry corr)) (x : ℝ) :
    Cauchy ((𝓝[≠] (0 : ℝ)).map (diffQuotLp hGp x)) :=
  cauchy_of_tendsto_norm_sq_sub (diffQuotLp hGp x)
    (tendsto_norm_sq_diffQuotLp_sub hGp hcov hcorr x)

private lemma hasMeanSquareDerivAt_of_tendsto_diffQuotLp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {G : ℝ → Ω → ℝ} {P : Measure Ω}
    (hGp : IsGaussianProcess G P) {x : ℝ} {f' : Lp ℝ 2 P}
    (hf' : Tendsto (diffQuotLp hGp x) (𝓝[≠] 0) (𝓝 f')) :
    HasMeanSquareDerivAt G (f' : Ω → ℝ) x P := by
  refine ⟨Lp.memLp f', Eventually.of_forall fun h ↦ memLp_diffQuot hGp x h, ?_⟩
  have hsq : ∀ h : ℝ,
      ∫ ω, ((G (x + h) ω - G x ω) / h - (f' : Ω → ℝ) ω) ^ 2 ∂P =
        ‖diffQuotLp hGp x h - f'‖ ^ 2 := by
    intro h
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (diffQuotLp hGp x h) f', coeFn_diffQuotLp hGp x h] with ω hsub h1
    simp only [Pi.sub_apply] at hsub
    rw [hsub, h1, diffQuot, RCLike.inner_apply, conj_trivial]
    ring
  simp_rw [hsq]
  have hnorm0 : Tendsto (fun h : ℝ ↦ ‖diffQuotLp hGp x h - f'‖) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hf'
  simpa using hnorm0.pow 2

private lemma integral_mul_eq_mixedPartialCorr_of_tendsto_diffQuotLp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ}
    {P : Measure Ω} (hGp : IsGaussianProcess G P)
    (hcov : ∀ z₁ z₂ : ℝ, ∫ ω, G z₁ ω * G z₂ ω ∂P = corr z₁ z₂)
    (hcorr : ContDiff ℝ 2 (Function.uncurry corr))
    {g'_lp : ℝ → Lp ℝ 2 P}
    (hg'_lp : ∀ x : ℝ, Tendsto (diffQuotLp hGp x) (𝓝[≠] 0) (𝓝 (g'_lp x)))
    (x y : ℝ) :
    ∫ ω, (g'_lp x : Ω → ℝ) ω * (g'_lp y : Ω → ℝ) ω ∂P = mixedPartialCorr corr x y := by
  let h_n : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n + 1 : ℝ)
  have hh_n : Tendsto h_n atTop (𝓝[≠] 0) := tendsto_inv_nat_nhdsNE_zero
  have hh_ne : ∀ n : ℕ, h_n n ≠ 0 := fun n ↦ by positivity
  have hlim1 : Tendsto (fun n ↦ inner ℝ (diffQuotLp hGp x (h_n n)) (diffQuotLp hGp y (h_n n)))
      atTop (𝓝 (inner ℝ (g'_lp x) (g'_lp y))) :=
    (Tendsto.comp (hg'_lp x) hh_n).inner (Tendsto.comp (hg'_lp y) hh_n)
  have hlim2 : Tendsto (fun n ↦ inner ℝ (diffQuotLp hGp x (h_n n)) (diffQuotLp hGp y (h_n n)))
      atTop (𝓝 (mixedPartialCorr corr x y)) := by
    have hprod : Tendsto (fun n : ℕ ↦ (h_n n, h_n n)) atTop (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) :=
      hh_n.prodMk hh_n
    exact ((tendsto_mixedDiffQuot hcorr x y).comp hprod).congr
      fun n ↦ (inner_diffQuotLp hGp hcov x y (hh_ne n) (hh_ne n)).symm
  have hinner :
      inner ℝ (g'_lp x) (g'_lp y) = ∫ ω, (g'_lp x : Ω → ℝ) ω * (g'_lp y : Ω → ℝ) ω ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    exact ae_of_all _ fun ω ↦ by simp [RCLike.inner_apply, mul_comm]
  rw [← hinner]
  exact tendsto_nhds_unique hlim1 hlim2

private lemma coeFn_finset_sum_lp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 P) :
    ((∑ i ∈ s, f i : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] fun ω ↦ ∑ i ∈ s, (f i : Ω → ℝ) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 P
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with ω hadd hsum
    simp only [Pi.add_apply, Finset.sum_insert ha] at hadd ⊢
    rw [hadd, hsum]

private lemma isGaussianProcess_of_tendsto_L2_seq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {D : ℝ → ℕ → Ω → ℝ} (hD_mem : ∀ t : ℝ, ∀ n : ℕ, MemLp (D t n) 2 P)
    (hD_mean : ∀ t : ℝ, ∀ n : ℕ, ∫ ω, D t n ω ∂P = 0)
    (hD_gauss : ∀ (I : Finset ℝ) (c : I → ℝ) (n : ℕ),
      HasGaussianLaw (fun ω ↦ ∑ i : I, c i * D i.1 n ω) P)
    {g_lp : ℝ → Lp ℝ 2 P}
    (hg_lp : ∀ t : ℝ, Tendsto (fun n ↦ (hD_mem t n).toLp (D t n)) atTop (𝓝 (g_lp t))) :
    IsGaussianProcess (fun t ω ↦ (g_lp t : Ω → ℝ) ω) P := by
  refine ⟨fun I ↦ ?_⟩
  have hX_ae : AEMeasurable (fun ω ↦ I.restrict fun x ↦ (g_lp x : Ω → ℝ) ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (Lp.memLp (g_lp i.1)).aemeasurable
  have hmap_prob :
      IsProbabilityMeasure (P.map (fun ω ↦ I.restrict fun x ↦ (g_lp x : Ω → ℝ) ω)) :=
    (Measure.isProbabilityMeasure_map_iff hX_ae).mpr ‹IsProbabilityMeasure P›
  refine ⟨hX_ae, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
  let c : I → ℝ := fun i ↦ L (Pi.single i (1 : ℝ))
  have hL_eq : ∀ v : I → ℝ, L v = ∑ i : I, c i * v i := by
    intro v
    conv_lhs => rw [pi_eq_sum_univ v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [c, map_smul, smul_eq_mul]
    rw [mul_comm]
    congr 2
    ext j
    simp only [Pi.single_apply, eq_comm]
  let Z_n : ℕ → Ω → ℝ := fun n ω ↦ L (I.restrict fun x ↦ D x n ω)
  let Z : Ω → ℝ := fun ω ↦ L (I.restrict fun x ↦ (g_lp x : Ω → ℝ) ω)
  have hZ_eq : Z = fun ω ↦ ∑ i : I, c i * (g_lp i.1 : Ω → ℝ) ω := by
    ext ω
    exact hL_eq _
  have hZn_eq : ∀ n : ℕ, Z_n n = fun ω ↦ ∑ i : I, c i * D i.1 n ω := by
    intro n
    ext ω
    exact hL_eq _
  have hgauss_n : ∀ n : ℕ, HasGaussianLaw (Z_n n) P := by
    intro n
    rw [hZn_eq n]
    exact hD_gauss I c n
  have hmean_n : ∀ n : ℕ, ∫ ω, Z_n n ω ∂P = 0 := by
    intro n
    rw [hZn_eq n,
      integral_finsetSum _ fun i _ ↦ ((hD_mem i.1 n).integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, hD_mean i.1 n, mul_zero]
  have hZ_mem : MemLp Z 2 P := by
    rw [hZ_eq]
    have hmem_sum : ∀ s : Finset I, MemLp (fun ω ↦ ∑ i ∈ s, c i * (g_lp i.1 : Ω → ℝ) ω) 2 P := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hstep :
            (fun ω ↦ ∑ i ∈ insert a s, c i * (g_lp i.1 : Ω → ℝ) ω) =
              fun ω ↦ c a * (g_lp a.1 : Ω → ℝ) ω + ∑ i ∈ s, c i * (g_lp i.1 : Ω → ℝ) ω := by
          ext ω
          exact Finset.sum_insert ha
        rw [hstep]
        exact ((Lp.memLp (g_lp a.1)).const_mul (c a)).add ih
    exact hmem_sum Finset.univ
  let S_n : ℕ → Lp ℝ 2 P := fun n ↦ ∑ i : I, c i • (hD_mem i.1 n).toLp (D i.1 n)
  let S : Lp ℝ 2 P := ∑ i : I, c i • g_lp i.1
  have hS_tend : Tendsto S_n atTop (𝓝 S) := by
    have hsum_tend :
        ∀ s : Finset I,
          Tendsto (fun n ↦ ∑ i ∈ s, c i • (hD_mem i.1 n).toLp (D i.1 n))
            atTop (𝓝 (∑ i ∈ s, c i • g_lp i.1)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((hg_lp a.1).const_smul (c a)).add ih
    exact hsum_tend Finset.univ
  have hSn_ae : ∀ n : ℕ, (S_n n : Ω → ℝ) =ᵐ[P] Z_n n := by
    intro n
    rw [hZn_eq n]
    have hsum_ae := coeFn_finset_sum_lp (Finset.univ : Finset I)
      fun i ↦ c i • (hD_mem i.1 n).toLp (D i.1 n)
    have hterm_ae : ∀ i : I,
        ((c i • (hD_mem i.1 n).toLp (D i.1 n) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
          fun ω ↦ c i * D i.1 n ω := by
      intro i
      filter_upwards [Lp.coeFn_smul (c i) ((hD_mem i.1 n).toLp (D i.1 n)),
        (hD_mem i.1 n).coeFn_toLp] with ω hsmul hd
      simp only [Pi.smul_apply, smul_eq_mul] at hsmul
      rw [hsmul, hd]
    filter_upwards [hsum_ae, eventually_all.mpr hterm_ae] with ω hω hti
    rw [hω]
    exact Finset.sum_congr rfl fun i _ ↦ hti i
  have hS_ae : (S : Ω → ℝ) =ᵐ[P] Z := by
    rw [hZ_eq]
    have hsum_ae := coeFn_finset_sum_lp (Finset.univ : Finset I) fun i ↦ c i • g_lp i.1
    have hterm_ae : ∀ i : I,
        ((c i • g_lp i.1 : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] fun ω ↦ c i * (g_lp i.1 : Ω → ℝ) ω := by
      intro i
      filter_upwards [Lp.coeFn_smul (c i) (g_lp i.1)] with ω hsmul
      simp only [Pi.smul_apply, smul_eq_mul] at hsmul
      exact hsmul
    filter_upwards [hsum_ae, eventually_all.mpr hterm_ae] with ω hω hti
    rw [hω]
    exact Finset.sum_congr rfl fun i _ ↦ hti i
  have hnorm_sq : ∀ n : ℕ, ∫ ω, (Z_n n ω - Z ω) ^ 2 ∂P = ‖S_n n - S‖ ^ 2 := by
    intro n
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (S_n n) S, hSn_ae n, hS_ae] with ω hsub hn hZω
    simp only [Pi.sub_apply] at hsub
    rw [hsub, hn, hZω, RCLike.inner_apply, conj_trivial]
    ring
  have htend : Tendsto (fun n : ℕ ↦ ∫ ω, (Z_n n ω - Z ω) ^ 2 ∂P) atTop (𝓝 0) := by
    simp_rw [hnorm_sq]
    have hnorm0 : Tendsto (fun n ↦ ‖S_n n - S‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hS_tend
    simpa using hnorm0.pow 2
  have hZ_gauss : HasGaussianLaw Z P :=
    (hasGaussianLaw_of_tendsto_L2 hgauss_n hmean_n hZ_mem htend).1
  refine ⟨∫ ω, Z ω ∂P, (Var[Z; P]).toNNReal, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.aemeasurable hX_ae]
  exact hZ_gauss.map_eq_gaussianReal

private lemma integral_eq_zero_of_tendsto_L2
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {f_n : ℕ → Lp ℝ 2 P} {f : Lp ℝ 2 P}
    (hf_tend : Tendsto f_n atTop (𝓝 f))
    (hmean_n : ∀ n : ℕ, ∫ ω, (f_n n : Ω → ℝ) ω ∂P = 0) :
    ∫ ω, (f : Ω → ℝ) ω ∂P = 0 := by
  have hone_mem : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const (1 : ℝ)
  let one_lp : Lp ℝ 2 P := hone_mem.toLp (fun _ ↦ (1 : ℝ))
  have hone_ae : (one_lp : Ω → ℝ) =ᵐ[P] fun _ ↦ (1 : ℝ) := hone_mem.coeFn_toLp
  have hlim : Tendsto (fun n ↦ inner ℝ one_lp (f_n n)) atTop (𝓝 (inner ℝ one_lp f)) :=
    ((continuous_inner.comp (continuous_const.prodMk continuous_id)).tendsto _).comp hf_tend
  have hzero : ∀ n : ℕ, inner ℝ one_lp (f_n n) = 0 := by
    intro n
    rw [L2.inner_def]
    have hint : ∫ ω, inner ℝ (one_lp ω) (f_n n ω) ∂P = ∫ ω, (f_n n : Ω → ℝ) ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hone_ae] with ω h1
      simp [RCLike.inner_apply, h1]
    rw [hint, hmean_n n]
  have hinner : inner ℝ one_lp f = ∫ ω, (f : Ω → ℝ) ω ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hone_ae] with ω h1
    simp [RCLike.inner_apply, h1]
  rw [← hinner]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ (hzero n).symm)

private lemma isGaussianProcess_of_tendsto_diffQuotLp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {G : ℝ → Ω → ℝ}
    {P : Measure Ω} (hGp : IsGaussianProcess G P)
    (hmean : ∀ z : ℝ, ∫ ω, G z ω ∂P = 0)
    {g'_lp : ℝ → Lp ℝ 2 P}
    (hg'_lp : ∀ x : ℝ, Tendsto (diffQuotLp hGp x) (𝓝[≠] 0) (𝓝 (g'_lp x))) :
    IsGaussianProcess (fun x ω ↦ (g'_lp x : Ω → ℝ) ω) P := by
  have := hGp.isProbabilityMeasure
  let h_n : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n + 1 : ℝ)
  have hh_n : Tendsto h_n atTop (𝓝[≠] 0) := tendsto_inv_nat_nhdsNE_zero
  refine isGaussianProcess_of_tendsto_L2_seq
    (D := fun x n ↦ diffQuot G x (h_n n))
    (fun x n ↦ memLp_diffQuot hGp x (h_n n)) ?_ ?_
    (fun x ↦ (hg'_lp x).comp hh_n)
  · intro x n
    have h1 : (fun ω ↦ diffQuot G x (h_n n) ω) =
        fun ω ↦ (h_n n)⁻¹ * (G (x + h_n n) ω - G x ω) := by
      ext ω; simp [diffQuot, div_eq_inv_mul]
    rw [h1, integral_const_mul,
      integral_sub (hGp.hasGaussianLaw_eval _).integrable (hGp.hasGaussianLaw_eval _).integrable,
      hmean, hmean, sub_self, mul_zero]
  · intro I c n
    let Y : I × Bool → Ω → ℝ := fun (i, b) ω ↦
      if b then (c i / h_n n) * G (i.1 + h_n n) ω else -(c i / h_n n) * G i.1 ω
    have hY : IsGaussianProcess Y P := by
      refine hGp.of_isGaussianProcess fun ⟨i, b⟩ ↦ ?_
      rcases b with _ | _
      · refine ⟨{i.1}, -(c i / h_n n) •
            ContinuousLinearMap.proj ⟨i.1, Finset.mem_singleton_self _⟩, fun ω ↦ ?_⟩
        simp [Y]
      · refine ⟨{i.1 + h_n n}, (c i / h_n n) •
            ContinuousLinearMap.proj ⟨i.1 + h_n n, Finset.mem_singleton_self _⟩, fun ω ↦ ?_⟩
        simp [Y]
    have hsum_eq : (fun ω ↦ ∑ i : I, c i * diffQuot G i.1 (h_n n) ω) =
        fun ω ↦ ∑ p ∈ (Finset.univ : Finset (I × Bool)), Y p ω := by
      ext ω
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Y, diffQuot]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum_eq]
    exact hY.hasGaussianLaw_fun_sum

private lemma exists_meanSquareDeriv_core
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ}
    {P : Measure Ω} (hGp : IsGaussianProcess G P)
    (hmean : ∀ z : ℝ, ∫ ω, G z ω ∂P = 0)
    (hcov : ∀ z₁ z₂ : ℝ, ∫ ω, G z₁ ω * G z₂ ω ∂P = corr z₁ z₂)
    (hcorr : ContDiff ℝ 2 (Function.uncurry corr)) :
    ∃ G' : ℝ → Ω → ℝ,
      (∀ x : ℝ, HasMeanSquareDerivAt G (G' x) x P) ∧
      IsGaussianProcess G' P ∧
      (∀ x : ℝ, ∫ ω, G' x ω ∂P = 0) ∧
      (∀ x y : ℝ, ∫ ω, G' x ω * G' y ω ∂P = mixedPartialCorr corr x y) := by
  have := hGp.isProbabilityMeasure
  choose g'_lp hg'_lp using fun x ↦ CompleteSpace.complete (cauchy_diffQuotLp hGp hcov hcorr x)
  let G' : ℝ → Ω → ℝ := fun x ↦ (g'_lp x : Ω → ℝ)
  have hderiv : ∀ x : ℝ, HasMeanSquareDerivAt G (G' x) x P :=
    fun x ↦ hasMeanSquareDerivAt_of_tendsto_diffQuotLp hGp (hg'_lp x)
  have hmean' : ∀ x : ℝ, ∫ ω, G' x ω ∂P = 0 := by
    intro x
    let h_n : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n + 1 : ℝ)
    have htend : Tendsto (fun n ↦ diffQuotLp hGp x (h_n n)) atTop (𝓝 (g'_lp x)) :=
      Tendsto.comp (hg'_lp x) tendsto_inv_nat_nhdsNE_zero
    refine integral_eq_zero_of_tendsto_L2 htend fun n ↦ ?_
    rw [integral_congr_ae (coeFn_diffQuotLp hGp x (h_n n))]
    have h1 : (fun ω ↦ diffQuot G x (h_n n) ω) =
        fun ω ↦ (h_n n)⁻¹ * (G (x + h_n n) ω - G x ω) := by
      ext ω; simp [diffQuot, div_eq_inv_mul]
    rw [h1, integral_const_mul,
      integral_sub (hGp.hasGaussianLaw_eval _).integrable (hGp.hasGaussianLaw_eval _).integrable,
      hmean, hmean, sub_self, mul_zero]
  exact ⟨G', hderiv, isGaussianProcess_of_tendsto_diffQuotLp hGp hmean hg'_lp, hmean',
    integral_mul_eq_mixedPartialCorr_of_tendsto_diffQuotLp hGp hcov hcorr hg'_lp⟩

/-! ### 5. Field Differentiability, Stationarity, and Gaussian Kernel Corollaries -/

/-- Existence of a centered Gaussian mean-square derivative process `G'` with covariance
`mixedPartialCorr corr` for any centered Gaussian field `G` with `C²` covariance `corr`
(`Appendix A, Lemma A.2`). -/
theorem exists_meanSquareDeriv_of_contDiff_corr
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ}
    {P : Measure Ω} (hG : IsCenteredGaussianField G corr P)
    (hcorr : ContDiff ℝ 2 (Function.uncurry corr)) :
    ∃ G' : ℝ → Ω → ℝ,
      (∀ x : ℝ, HasMeanSquareDerivAt G (G' x) x P) ∧
      IsGaussianProcess G' P ∧
      (∀ x : ℝ, ∫ ω, G' x ω ∂P = 0) ∧
      (∀ x y : ℝ, ∫ ω, G' x ω * G' y ω ∂P = mixedPartialCorr corr x y) :=
  exists_meanSquareDeriv_core hG.isGaussianProcess hG.mean_zero hG.cov_eq hcorr

/-- If a two-point covariance kernel `corr` is `C⁴` on `ℝ × ℝ`, then its mixed second partial
derivative `mixedPartialCorr corr` is `C²` on `ℝ × ℝ` (`Appendix A, Lemma A.2`). -/
theorem contDiff_mixedPartialCorr {corr : ℝ → ℝ → ℝ}
    (hcorr : ContDiff ℝ 4 (Function.uncurry corr)) :
    ContDiff ℝ 2 (Function.uncurry (mixedPartialCorr corr)) := by
  let F : ℝ × ℝ → ℝ := Function.uncurry corr
  have hF_diff : Differentiable ℝ F := hcorr.differentiable (by norm_num)
  let D₁ : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ F q ((1 : ℝ), (0 : ℝ))
  have hD₁_deriv : ∀ u v : ℝ, HasDerivAt (fun u' ↦ corr u' v) (D₁ (u, v)) u := by
    intro u v
    have hline : HasDerivAt (fun u' : ℝ ↦ (u', v)) ((1 : ℝ), (0 : ℝ)) u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
    exact (hF_diff (u, v)).hasFDerivAt.comp_hasDerivAt u hline
  have hD₁_cd : ContDiff ℝ 3 D₁ :=
    (hcorr.fderiv_right (m := 3) (by norm_num)).clm_apply contDiff_const
  have hD₁_diff : Differentiable ℝ D₁ := hD₁_cd.differentiable (by norm_num)
  let D₂₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ D₁ p ((0 : ℝ), (1 : ℝ))
  have hD₂₁_deriv : ∀ u v : ℝ, HasDerivAt (fun v' ↦ D₁ (u, v')) (D₂₁ (u, v)) v := by
    intro u v
    have hline : HasDerivAt (fun v' : ℝ ↦ (u, v')) ((0 : ℝ), (1 : ℝ)) v :=
      (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
    exact (hD₁_diff (u, v)).hasFDerivAt.comp_hasDerivAt v hline
  have hD₂₁_cd : ContDiff ℝ 2 D₂₁ :=
    (hD₁_cd.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have heq : Function.uncurry (mixedPartialCorr corr) = D₂₁ := by
    ext ⟨x, y⟩
    rw [Function.uncurry_apply_pair, mixedPartialCorr_def]
    have hinner : (fun v ↦ deriv (fun u ↦ corr u v) x) = fun v ↦ D₁ (x, v) := by
      ext v
      exact (hD₁_deriv x v).deriv
    rw [hinner, (hD₂₁_deriv x y).deriv]
  rwa [heq]

/-- Existence of first and second centered Gaussian mean-square derivative processes `G'` and `G''`
for any centered Gaussian field `G` with `C⁴` covariance `corr` (`Appendix A, Lemma A.2`,
`LASERTEXNTNUPDATE.tex:677-686`). -/
theorem exists_second_meanSquareDeriv_of_contDiff_corr
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ}
    {P : Measure Ω} (hG : IsCenteredGaussianField G corr P)
    (hcorr : ContDiff ℝ 4 (Function.uncurry corr)) :
    ∃ G' G'' : ℝ → Ω → ℝ,
      (∀ x : ℝ, HasMeanSquareDerivAt G (G' x) x P) ∧
      IsGaussianProcess G' P ∧
      (∀ x : ℝ, ∫ ω, G' x ω ∂P = 0) ∧
      (∀ x y : ℝ, ∫ ω, G' x ω * G' y ω ∂P = mixedPartialCorr corr x y) ∧
      (∀ x : ℝ, HasMeanSquareDerivAt G' (G'' x) x P) ∧
      IsGaussianProcess G'' P ∧
      (∀ x : ℝ, ∫ ω, G'' x ω ∂P = 0) ∧
      (∀ x y : ℝ,
        ∫ ω, G'' x ω * G'' y ω ∂P = mixedPartialCorr (mixedPartialCorr corr) x y) := by
  obtain ⟨G', hderiv', hGp', hmean', hcov'⟩ :=
    exists_meanSquareDeriv_of_contDiff_corr hG (hcorr.of_le (by norm_num))
  obtain ⟨G'', hderiv'', hGp'', hmean'', hcov''⟩ :=
    exists_meanSquareDeriv_core hGp' hmean' hcov' (contDiff_mixedPartialCorr hcorr)
  exact ⟨G', G'', hderiv', hGp', hmean', hcov', hderiv'', hGp'', hmean'', hcov''⟩

/-- Existence and Gaussianity of directional mean-square partial derivatives `∇_j G(x)` for a
centered Gaussian field on `EuclideanSpace ℝ (Fin n)` whose covariance is `C²` along the `j`-th
coordinate line through `x` (`Appendix A, Lemma A.2`, Equation (A.4)). -/
theorem exists_meanSquarePartialDeriv_euclidean
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : EuclideanSpace ℝ (Fin n) → Ω → ℝ} {cov : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → ℝ}
    {P : Measure Ω} (hGp : IsGaussianProcess G P)
    (hmean : ∀ x : EuclideanSpace ℝ (Fin n), ∫ ω, G x ω ∂P = 0)
    (hcov : ∀ x y : EuclideanSpace ℝ (Fin n), ∫ ω, G x ω * G y ω ∂P = cov x y)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n)
    (hcorr : ContDiff ℝ 2 (Function.uncurry fun s t : ℝ ↦
      cov (x + s • EuclideanSpace.single j (1 : ℝ)) (x + t • EuclideanSpace.single j (1 : ℝ)))) :
    ∃ g' : Ω → ℝ,
      HasMeanSquarePartialDerivAt G g' j x P ∧
      HasGaussianLaw g' P ∧
      ∫ ω, g' ω ∂P = 0 := by
  let G_line : ℝ → Ω → ℝ := fun t ω ↦ G (x + t • EuclideanSpace.single j (1 : ℝ)) ω
  let corr_line : ℝ → ℝ → ℝ := fun s t ↦
    cov (x + s • EuclideanSpace.single j (1 : ℝ)) (x + t • EuclideanSpace.single j (1 : ℝ))
  have hGp_line : IsGaussianProcess G_line P :=
    hGp.of_isGaussianProcess fun t ↦
      ⟨{x + t • EuclideanSpace.single j (1 : ℝ)},
        ContinuousLinearMap.proj
          ⟨x + t • EuclideanSpace.single j (1 : ℝ), Finset.mem_singleton_self _⟩,
        fun _ ↦ rfl⟩
  obtain ⟨G', hderiv', hGp', hmean', _⟩ :=
    exists_meanSquareDeriv_core hGp_line (fun s ↦ hmean _) (fun s t ↦ hcov _ _) hcorr
  exact ⟨G' 0, hderiv' 0, hGp'.hasGaussianLaw_eval 0, hmean' 0⟩

/-- Existence and Gaussianity of second-order mixed directional mean-square partial derivatives
`∇_i ∇_j G(x)` for a centered Gaussian field on `EuclideanSpace ℝ (Fin n)` whose covariance is `C⁴`
on the affine two-dimensional plane through `x` spanned by `e_i` and `e_j` (`Appendix A, Lemma
A.2`, `LASERTEXNTNUPDATE.tex:677-686`). -/
theorem exists_second_meanSquarePartialDeriv_euclidean
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : EuclideanSpace ℝ (Fin n) → Ω → ℝ}
    {cov : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {P : Measure Ω} (hGp : IsGaussianProcess G P)
    (hmean : ∀ x, ∫ ω, G x ω ∂P = 0)
    (hcov : ∀ x y, ∫ ω, G x ω * G y ω ∂P = cov x y)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n)
    (hcorr : ContDiff ℝ 4 (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      cov (x + q.1.1 • EuclideanSpace.single i (1 : ℝ) +
          q.1.2 • EuclideanSpace.single j (1 : ℝ))
        (x + q.2.1 • EuclideanSpace.single i (1 : ℝ) +
          q.2.2 • EuclideanSpace.single j (1 : ℝ)))) :
    ∃ (G_j : ℝ → Ω → ℝ) (g'' : Ω → ℝ),
      (∀ t : ℝ, HasMeanSquarePartialDerivAt G (G_j t) j
        (x + t • EuclideanSpace.single i (1 : ℝ)) P) ∧
      HasMeanSquareDerivAt G_j g'' 0 P ∧
      HasGaussianLaw g'' P ∧
      ∫ ω, g'' ω ∂P = 0 := by
  have := hGp.isProbabilityMeasure
  let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ)
  let G_slice : ℝ → ℝ → Ω → ℝ := fun t s ω ↦ G (x + t • ei + s • ej) ω
  let cov_plane : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦
    cov (x + q.1.1 • ei + q.1.2 • ej) (x + q.2.1 • ei + q.2.2 • ej)
  have hcov_plane_cd : ContDiff ℝ 4 cov_plane := hcorr
  have hGp_slice : ∀ t : ℝ, IsGaussianProcess (G_slice t) P := fun t ↦
    hGp.of_isGaussianProcess fun s ↦
      ⟨{x + t • ei + s • ej},
        ContinuousLinearMap.proj ⟨x + t • ei + s • ej, Finset.mem_singleton_self _⟩,
        fun _ ↦ rfl⟩
  have hcorr_slice_cd : ∀ t : ℝ,
      ContDiff ℝ 2 (Function.uncurry fun a b : ℝ ↦ cov_plane ((t, a), (t, b))) := by
    intro t
    have hmap : ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ ((t, p.1), (t, p.2))) :=
      (contDiff_const.prodMk contDiff_fst).prodMk (contDiff_const.prodMk contDiff_snd)
    exact (hcov_plane_cd.comp hmap).of_le (by norm_num)
  choose g_j_lp hg_j_lp using fun t : ℝ ↦
    CompleteSpace.complete
      (cauchy_diffQuotLp (hGp_slice t) (fun a b ↦ hcov _ _) (hcorr_slice_cd t) 0)
  let G_j : ℝ → Ω → ℝ := fun t ω ↦ (g_j_lp t : Ω → ℝ) ω
  have hderiv_j : ∀ t : ℝ, HasMeanSquarePartialDerivAt G (G_j t) j (x + t • ei) P :=
    fun t ↦ hasMeanSquareDerivAt_of_tendsto_diffQuotLp (hGp_slice t) (hg_j_lp t)
  let h_n : ℕ → ℝ := fun k ↦ (1 : ℝ) / (k + 1 : ℝ)
  have hh_n : Tendsto h_n atTop (𝓝[≠] 0) := tendsto_inv_nat_nhdsNE_zero
  let D : ℝ → ℕ → Ω → ℝ := fun t k ω ↦ diffQuot (G_slice t) 0 (h_n k) ω
  have hD_mem : ∀ t : ℝ, ∀ k : ℕ, MemLp (D t k) 2 P :=
    fun t k ↦ memLp_diffQuot (hGp_slice t) 0 (h_n k)
  have hD_mean : ∀ t : ℝ, ∀ k : ℕ, ∫ ω, D t k ω ∂P = 0 := by
    intro t k
    have h1 : D t k = fun ω ↦ (h_n k)⁻¹ * (G_slice t (0 + h_n k) ω - G_slice t 0 ω) := by
      ext ω; simp [D, diffQuot, div_eq_inv_mul]
    rw [h1, integral_const_mul,
      integral_sub ((hGp_slice t).hasGaussianLaw_eval _).integrable
        ((hGp_slice t).hasGaussianLaw_eval _).integrable,
      hmean, hmean, sub_self, mul_zero]
  have hD_gauss : ∀ (I : Finset ℝ) (c : I → ℝ) (k : ℕ),
      HasGaussianLaw (fun ω ↦ ∑ p : I, c p * D p.1 k ω) P := by
    intro I c k
    let Y : I × Bool → Ω → ℝ := fun (p, b) ω ↦
      if b then (c p / h_n k) * G_slice p.1 (0 + h_n k) ω
      else -(c p / h_n k) * G_slice p.1 0 ω
    have hY : IsGaussianProcess Y P := by
      refine hGp.of_isGaussianProcess fun ⟨p, b⟩ ↦ ?_
      rcases b with _ | _
      · refine ⟨{x + p.1 • ei + (0 : ℝ) • ej}, -(c p / h_n k) •
            ContinuousLinearMap.proj ⟨x + p.1 • ei + (0 : ℝ) • ej,
              Finset.mem_singleton_self _⟩, fun ω ↦ ?_⟩
        simp [Y, G_slice]
      · refine ⟨{x + p.1 • ei + (0 + h_n k) • ej}, (c p / h_n k) •
            ContinuousLinearMap.proj ⟨x + p.1 • ei + (0 + h_n k) • ej,
              Finset.mem_singleton_self _⟩, fun ω ↦ ?_⟩
        simp [Y, G_slice]
    have hsum_eq : (fun ω ↦ ∑ p : I, c p * D p.1 k ω) =
        fun ω ↦ ∑ q ∈ (Finset.univ : Finset (I × Bool)), Y q ω := by
      ext ω
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Y, D, diffQuot]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    rw [hsum_eq]
    exact hY.hasGaussianLaw_fun_sum
  have hGp_j : IsGaussianProcess G_j P :=
    isGaussianProcess_of_tendsto_L2_seq hD_mem hD_mean hD_gauss
      fun t ↦ Tendsto.comp (hg_j_lp t) hh_n
  have hmean_j : ∀ t : ℝ, ∫ ω, G_j t ω ∂P = 0 := by
    intro t
    have htend : Tendsto (fun k ↦ diffQuotLp (hGp_slice t) 0 (h_n k)) atTop (𝓝 (g_j_lp t)) :=
      Tendsto.comp (hg_j_lp t) hh_n
    refine integral_eq_zero_of_tendsto_L2 htend fun k ↦ ?_
    have hae := coeFn_diffQuotLp (hGp_slice t) 0 (h_n k)
    rw [integral_congr_ae hae]
    exact hD_mean t k
  have hcov_diff : Differentiable ℝ cov_plane := hcov_plane_cd.differentiable (by norm_num)
  let D₁ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
    fun q ↦ fderiv ℝ cov_plane q (((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (0 : ℝ)))
  have hD₁_deriv : ∀ t a s b : ℝ,
      HasDerivAt (fun a' ↦ cov_plane ((t, a'), (s, b))) (D₁ ((t, a), (s, b))) a := by
    intro t a s b
    have hline : HasDerivAt (fun a' : ℝ ↦ ((t, a'), (s, b)))
        (((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (0 : ℝ))) a :=
      ((hasDerivAt_const a t).prodMk (hasDerivAt_id a)).prodMk
        ((hasDerivAt_const a s).prodMk (hasDerivAt_const a b))
    exact (hcov_diff ((t, a), (s, b))).hasFDerivAt.comp_hasDerivAt a hline
  have hD₁_cd : ContDiff ℝ 3 D₁ :=
    (hcov_plane_cd.fderiv_right (m := 3) (by norm_num)).clm_apply contDiff_const
  have hD₁_diff : Differentiable ℝ D₁ := hD₁_cd.differentiable (by norm_num)
  let D₂₁ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
    fun q ↦ fderiv ℝ D₁ q (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ)))
  have hD₂₁_deriv : ∀ t a s b : ℝ,
      HasDerivAt (fun b' ↦ D₁ ((t, a), (s, b'))) (D₂₁ ((t, a), (s, b))) b := by
    intro t a s b
    have hline : HasDerivAt (fun b' : ℝ ↦ ((t, a), (s, b')))
        (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))) b :=
      ((hasDerivAt_const b t).prodMk (hasDerivAt_const b a)).prodMk
        ((hasDerivAt_const b s).prodMk (hasDerivAt_id b))
    exact (hD₁_diff ((t, a), (s, b))).hasFDerivAt.comp_hasDerivAt b hline
  have hD₂₁_cd : ContDiff ℝ 2 D₂₁ :=
    (hD₁_cd.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  let corr_j : ℝ → ℝ → ℝ := fun t s ↦ D₂₁ ((t, 0), (s, 0))
  have hcorr_j_cd : ContDiff ℝ 2 (Function.uncurry corr_j) := by
    have hmap : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ ((p.1, (0 : ℝ)), (p.2, (0 : ℝ)))) :=
      (contDiff_fst.prodMk contDiff_const).prodMk (contDiff_snd.prodMk contDiff_const)
    exact hD₂₁_cd.comp hmap
  have hcov_j : ∀ t s : ℝ, ∫ ω, G_j t ω * G_j s ω ∂P = corr_j t s := by
    intro t s
    let φ : ℝ → ℝ → ℝ := fun a b ↦ cov_plane ((t, a), (s, b))
    have hφ_cd : ContDiff ℝ 2 (Function.uncurry φ) := by
      have hmap : ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ ((t, p.1), (s, p.2))) :=
        (contDiff_const.prodMk contDiff_fst).prodMk (contDiff_const.prodMk contDiff_snd)
      exact (hcov_plane_cd.comp hmap).of_le (by norm_num)
    have hh_ne : ∀ k : ℕ, h_n k ≠ 0 := fun k ↦ by positivity
    have hlim1 :
        Tendsto (fun k ↦
          inner ℝ (diffQuotLp (hGp_slice t) 0 (h_n k))
            (diffQuotLp (hGp_slice s) 0 (h_n k)))
          atTop (𝓝 (inner ℝ (g_j_lp t) (g_j_lp s))) :=
      (Tendsto.comp (hg_j_lp t) hh_n).inner (Tendsto.comp (hg_j_lp s) hh_n)
    have hlim2 :
        Tendsto (fun k ↦
          inner ℝ (diffQuotLp (hGp_slice t) 0 (h_n k))
            (diffQuotLp (hGp_slice s) 0 (h_n k)))
          atTop (𝓝 (mixedPartialCorr φ 0 0)) := by
      have hprod : Tendsto (fun k : ℕ ↦ (h_n k, h_n k)) atTop (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) :=
        hh_n.prodMk hh_n
      exact (Tendsto.comp (tendsto_mixedDiffQuot hφ_cd 0 0) hprod).congr fun k ↦
        (inner_diffQuotLp_pair (hGp_slice t) (hGp_slice s) (fun a b ↦ hcov _ _)
          0 0 (hh_ne k) (hh_ne k)).symm
    have hinner :
        inner ℝ (g_j_lp t) (g_j_lp s) = ∫ ω, G_j t ω * G_j s ω ∂P := by
      rw [L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp [G_j, RCLike.inner_apply, mul_comm]
    have hmix : mixedPartialCorr φ 0 0 = corr_j t s := by
      rw [mixedPartialCorr_def]
      have h1 : (fun b ↦ deriv (fun a ↦ φ a b) 0) = fun b ↦ D₁ ((t, 0), (s, b)) := by
        ext b
        exact (hD₁_deriv t 0 s b).deriv
      rw [h1, (hD₂₁_deriv t 0 s 0).deriv]
    rw [← hinner, ← hmix]
    exact tendsto_nhds_unique hlim1 hlim2
  obtain ⟨G'', hderiv'', hGp'', hmean'', _⟩ :=
    exists_meanSquareDeriv_core hGp_j hmean_j hcov_j hcorr_j_cd
  exact ⟨G_j, G'' 0, hderiv_j, hderiv'' 0, hGp''.hasGaussianLaw_eval 0, hmean'' 0⟩

private lemma hasDerivAt_corr_left_zero_of_stationary
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ}
    {P : Measure Ω} (hG : IsCenteredGaussianField G corr P)
    (hcorr : ContDiff ℝ 2 (Function.uncurry corr))
    (hshift : ∀ x y d : ℝ, corr (x + d) (y + d) = corr x y) (Z : ℝ) :
    HasDerivAt (fun h : ℝ ↦ corr (Z + h) Z) 0 0 := by
  let F : ℝ × ℝ → ℝ := Function.uncurry corr
  have hF_diff : Differentiable ℝ F := hcorr.differentiable (by norm_num)
  have hsymm : ∀ x y : ℝ, corr x y = corr y x := by
    intro x y
    rw [← hG.cov_eq x y, ← hG.cov_eq y x]
    congr 1 with ω
    ring
  have hleft :
      HasDerivAt (fun h : ℝ ↦ corr (Z + h) Z) (fderiv ℝ F (Z, Z) ((1 : ℝ), (0 : ℝ))) 0 := by
    have hline : HasDerivAt (fun h : ℝ ↦ (Z + h, Z)) ((1 : ℝ), (0 : ℝ)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add Z).prodMk (hasDerivAt_const (0 : ℝ) Z)
    have hcomp := (hF_diff (Z + 0, Z)).hasFDerivAt.comp_hasDerivAt 0 hline
    rwa [add_zero] at hcomp
  have hright :
      HasDerivAt (fun h : ℝ ↦ corr Z (Z + h)) (fderiv ℝ F (Z, Z) ((0 : ℝ), (1 : ℝ))) 0 := by
    have hline : HasDerivAt (fun h : ℝ ↦ (Z, Z + h)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) Z).prodMk ((hasDerivAt_id (0 : ℝ)).const_add Z)
    have hcomp := (hF_diff (Z, Z + 0)).hasFDerivAt.comp_hasDerivAt 0 hline
    rwa [add_zero] at hcomp
  have hdiag :
      HasDerivAt (fun h : ℝ ↦ corr (Z + h) (Z + h)) (fderiv ℝ F (Z, Z) ((1 : ℝ), (1 : ℝ))) 0 := by
    have hline : HasDerivAt (fun h : ℝ ↦ (Z + h, Z + h)) ((1 : ℝ), (1 : ℝ)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add Z).prodMk ((hasDerivAt_id (0 : ℝ)).const_add Z)
    have hcomp := (hF_diff (Z + 0, Z + 0)).hasFDerivAt.comp_hasDerivAt 0 hline
    rwa [add_zero] at hcomp
  have hdiag_const : (fun h : ℝ ↦ corr (Z + h) (Z + h)) = fun _ ↦ corr Z Z := by
    ext h
    exact hshift Z Z h
  have hdiag_zero : fderiv ℝ F (Z, Z) ((1 : ℝ), (1 : ℝ)) = 0 :=
    hdiag.unique (hdiag_const ▸ hasDerivAt_const (0 : ℝ) (corr Z Z))
  have hright_eq : (fun h : ℝ ↦ corr Z (Z + h)) = fun h : ℝ ↦ corr (Z + h) Z := by
    ext h
    exact hsymm Z (Z + h)
  have hlr : fderiv ℝ F (Z, Z) ((0 : ℝ), (1 : ℝ)) = fderiv ℝ F (Z, Z) ((1 : ℝ), (0 : ℝ)) :=
    hright.unique (hright_eq ▸ hleft)
  have hsum :
      fderiv ℝ F (Z, Z) ((1 : ℝ), (1 : ℝ)) =
        fderiv ℝ F (Z, Z) ((1 : ℝ), (0 : ℝ)) + fderiv ℝ F (Z, Z) ((0 : ℝ), (1 : ℝ)) := by
    rw [← map_add]
    congr 1
    ext <;> simp
  have hleft_zero : fderiv ℝ F (Z, Z) ((1 : ℝ), (0 : ℝ)) = 0 := by
    linarith
  rwa [hleft_zero] at hleft

private lemma integral_eq_zero_of_hasMeanSquareDerivAt
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ}
    {P : Measure Ω} (hG : IsCenteredGaussianField G corr P)
    {g' : Ω → ℝ} {Z : ℝ} (hderiv : HasMeanSquareDerivAt G g' Z P) :
    ∫ ω, g' ω ∂P = 0 := by
  have := hG.isProbabilityMeasure
  let h_n : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n + 1 : ℝ)
  have htend :
      Tendsto (fun n ↦ diffQuotLp hG.isGaussianProcess Z (h_n n)) atTop (𝓝 (hderiv.1.toLp g')) :=
    Tendsto.comp (tendsto_diffQuotLp_of_hasMeanSquareDerivAt hG.isGaussianProcess hderiv)
      tendsto_inv_nat_nhdsNE_zero
  have hzero : ∫ ω, (hderiv.1.toLp g' : Ω → ℝ) ω ∂P = 0 := by
    refine integral_eq_zero_of_tendsto_L2 htend fun n ↦ ?_
    rw [integral_congr_ae (coeFn_diffQuotLp hG.isGaussianProcess Z (h_n n))]
    have h1 : (fun ω ↦ diffQuot G Z (h_n n) ω) =
        fun ω ↦ (h_n n)⁻¹ * (G (Z + h_n n) ω - G Z ω) := by
      ext ω; simp [diffQuot, div_eq_inv_mul]
    rw [h1, integral_const_mul,
      integral_sub (hG.integrable_eval _) (hG.integrable_eval _),
      hG.mean_zero, hG.mean_zero, sub_self, mul_zero]
  exact (integral_congr_ae hderiv.1.coeFn_toLp.symm).trans hzero

/-- Orthogonality `E[G(Z) G'(Z)] = 0` between a stationary `C²`-correlated centered Gaussian field
and its mean-square derivative at the same spatial point (`Proposition 2.2`,
`LASERTEXNTNUPDATE.tex:291-296`, Equation (2.20)). -/
theorem integral_mul_meanSquareDeriv_eq_zero_of_stationary
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {G G' : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ}
    {P : Measure Ω} (hG : IsCenteredGaussianField G corr P)
    (hcorr : ContDiff ℝ 2 (Function.uncurry corr))
    (hshift : ∀ x y d : ℝ, corr (x + d) (y + d) = corr x y)
    (hderiv : ∀ x : ℝ, HasMeanSquareDerivAt G (G' x) x P)
    (Z : ℝ) :
    ∫ ω, G Z ω * G' Z ω ∂P = 0 := by
  have := hG.isProbabilityMeasure
  let g_lp : Lp ℝ 2 P := (hG.memLp_eval Z (p := 2) (by simp)).toLp (G Z)
  let g'_lp : Lp ℝ 2 P := (hderiv Z).1.toLp (G' Z)
  have hg_ae : (g_lp : Ω → ℝ) =ᵐ[P] G Z := (hG.memLp_eval Z (p := 2) (by simp)).coeFn_toLp
  have hg'_ae : (g'_lp : Ω → ℝ) =ᵐ[P] G' Z := (hderiv Z).1.coeFn_toLp
  have htend_lp := tendsto_diffQuotLp_of_hasMeanSquareDerivAt hG.isGaussianProcess (hderiv Z)
  have hlim1 :
      Tendsto (fun h : ℝ ↦ inner ℝ g_lp (diffQuotLp hG.isGaussianProcess Z h))
        (𝓝[≠] 0) (𝓝 (inner ℝ g_lp g'_lp)) :=
    ((continuous_inner.comp (continuous_const.prodMk continuous_id)).tendsto _).comp htend_lp
  have hslope : Tendsto (fun h : ℝ ↦ (corr (Z + h) Z - corr Z Z) / h) (𝓝[≠] 0) (𝓝 0) := by
    have hs := (hasDerivAt_corr_left_zero_of_stationary hG hcorr hshift Z).tendsto_slope_zero
    refine hs.congr fun h ↦ ?_
    simp [smul_eq_mul, div_eq_inv_mul]
  have hlim2 :
      Tendsto (fun h : ℝ ↦ inner ℝ g_lp (diffQuotLp hG.isGaussianProcess Z h))
        (𝓝[≠] 0) (𝓝 0) := by
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [L2.inner_def]
    have h1 :
        ∫ ω, inner ℝ (g_lp ω) (diffQuotLp hG.isGaussianProcess Z h ω) ∂P =
          ∫ ω, h⁻¹ * (G (Z + h) ω * G Z ω - G Z ω * G Z ω) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hg_ae, coeFn_diffQuotLp hG.isGaussianProcess Z h] with ω hg hd
      rw [hg, hd, RCLike.inner_apply, conj_trivial, diffQuot]
      field_simp [hh]
    rw [h1, integral_const_mul,
      integral_sub (hG.integrable_mul (Z + h) Z) (hG.integrable_mul Z Z),
      hG.cov_eq (Z + h) Z, hG.cov_eq Z Z, div_eq_inv_mul]
  have hinner : inner ℝ g_lp g'_lp = ∫ ω, G Z ω * G' Z ω ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg_ae, hg'_ae] with ω hg hg'
    rw [RCLike.inner_apply, conj_trivial, hg, hg', mul_comm]
  rw [← hinner]
  exact tendsto_nhds_unique hlim1 hlim2

/-- Mean-square derivative of the stochastic absorption coefficient
`stochasticAbsorption sigmaA α G`: if `G` has mean-square derivative `g'` at `Z`, then
`stochasticAbsorption sigmaA α G` has mean-square derivative `α * sigmaA * g'` at `Z`
(`Proposition 2.2`, `LASERTEXNTNUPDATE.tex:291-296`, Equation (2.20)). -/
theorem hasMeanSquareDerivAt_stochasticAbsorption
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {G : ℝ → Ω → ℝ} {g' : Ω → ℝ} {Z : ℝ}
    {P : Measure Ω} (hderiv : HasMeanSquareDerivAt G g' Z P) (sigmaA α : ℝ) :
    HasMeanSquareDerivAt (stochasticAbsorption sigmaA α G)
      (fun ω ↦ α * sigmaA * g' ω) Z P := by
  refine ⟨hderiv.1.const_mul (α * sigmaA), ?_, ?_⟩
  · filter_upwards [hderiv.2.1] with h hh
    have heq : (fun ω ↦ (stochasticAbsorption sigmaA α G (Z + h) ω -
        stochasticAbsorption sigmaA α G Z ω) / h) =
        fun ω ↦ (α * sigmaA) * ((G (Z + h) ω - G Z ω) / h) := by
      ext ω
      simp only [stochasticAbsorption_def]
      ring
    rw [heq]
    exact hh.const_mul (α * sigmaA)
  · have hrew : (fun h : ℝ ↦ ∫ ω, ((stochasticAbsorption sigmaA α G (Z + h) ω -
        stochasticAbsorption sigmaA α G Z ω) / h - α * sigmaA * g' ω) ^ 2 ∂P) =
        fun h : ℝ ↦ (α * sigmaA) ^ 2 * ∫ ω, ((G (Z + h) ω - G Z ω) / h - g' ω) ^ 2 ∂P := by
      ext h
      rw [← integral_const_mul]
      congr 1 with ω
      simp only [stochasticAbsorption_def]
      ring
    rw [hrew]
    simpa using hderiv.2.2.const_mul ((α * sigmaA) ^ 2)

/-- Orthogonality `E[A(Z) A'(Z)] = 0` for the stochastic absorption coefficient
`A(Z) = sigmaA + α * sigmaA * G(Z)` and its mean-square derivative `A'(Z) = α * sigmaA * G'(Z)`
under a stationary `C²` correlation kernel (`Proposition 2.2`, `LASERTEXNTNUPDATE.tex:291-296`,
Equation (2.20)). -/
theorem integral_stochasticAbsorption_mul_meanSquareDeriv_eq_zero_of_stationary
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {G G' : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ}
    {P : Measure Ω} (hG : IsCenteredGaussianField G corr P)
    (hcorr : ContDiff ℝ 2 (Function.uncurry corr))
    (hshift : ∀ x y d : ℝ, corr (x + d) (y + d) = corr x y)
    (hderiv : ∀ x : ℝ, HasMeanSquareDerivAt G (G' x) x P)
    (sigmaA α Z : ℝ) :
    ∫ ω, stochasticAbsorption sigmaA α G Z ω * (α * sigmaA * G' Z ω) ∂P = 0 := by
  have := hG.isProbabilityMeasure
  have hint1 : Integrable (fun ω ↦ sigmaA * (α * sigmaA) * G' Z ω) P :=
    ((hderiv Z).1.integrable one_le_two).const_mul _
  have hint2 : Integrable (fun ω ↦ (α * sigmaA) ^ 2 * (G Z ω * G' Z ω)) P :=
    ((hG.memLp_eval Z (p := 2) (by simp)).integrable_mul (hderiv Z).1).const_mul _
  have hrew :
      ∫ ω, stochasticAbsorption sigmaA α G Z ω * (α * sigmaA * G' Z ω) ∂P =
        ∫ ω, sigmaA * (α * sigmaA) * G' Z ω + (α * sigmaA) ^ 2 * (G Z ω * G' Z ω) ∂P := by
    congr 1 with ω
    simp only [stochasticAbsorption_def]
    ring
  rw [hrew, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    integral_eq_zero_of_hasMeanSquareDerivAt hG (hderiv Z),
    integral_mul_meanSquareDeriv_eq_zero_of_stationary hG hcorr hshift hderiv Z,
    mul_zero, mul_zero, add_zero]

/-- For nonzero correlation length `ζ ≠ 0`, the Gaussian correlation kernel
`gaussianCorrelationKernel C ζ` is analytic (`ContDiff ℝ ⊤`) on `ℝ × ℝ`. -/
theorem contDiff_gaussianCorrelationKernel_top (C : ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    ContDiff ℝ ⊤ (Function.uncurry (gaussianCorrelationKernel C ζ)) := by
  have hζ2 : ζ ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 hζ
  have heq : Function.uncurry (gaussianCorrelationKernel C ζ) =
      fun p : ℝ × ℝ ↦ C * Real.exp (-(p.1 - p.2) ^ (2 : ℕ) / ζ ^ (2 : ℕ)) := by
    ext p
    simp [Function.uncurry, gaussianCorrelationKernel_def, sq_abs]
  rw [heq]
  exact contDiff_const.mul
    (((contDiff_fst.sub contDiff_snd).pow 2).neg.div contDiff_const fun _ ↦ hζ2).exp

/-- For nonzero correlation length `ζ ≠ 0`, the Gaussian correlation kernel
`gaussianCorrelationKernel C ζ` is `C²` smooth on `ℝ × ℝ`. -/
theorem contDiff_gaussianCorrelationKernel (C : ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    ContDiff ℝ 2 (Function.uncurry (gaussianCorrelationKernel C ζ)) :=
  (contDiff_gaussianCorrelationKernel_top C hζ).of_le le_top

/-- Any centered Gaussian random field with Gaussian correlation kernel
`gaussianCorrelationKernel C ζ` (`ζ ≠ 0`) admits a centered Gaussian mean-square derivative
process `G'`. -/
theorem exists_meanSquareDeriv_gaussianCorrelationKernel
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {G : ℝ → Ω → ℝ} {C ζ : ℝ}
    {P : Measure Ω} (hG : IsCenteredGaussianField G (gaussianCorrelationKernel C ζ) P)
    (hζ : ζ ≠ 0) :
    ∃ G' : ℝ → Ω → ℝ,
      (∀ x : ℝ, HasMeanSquareDerivAt G (G' x) x P) ∧
      IsGaussianProcess G' P ∧
      (∀ x : ℝ, ∫ ω, G' x ω ∂P = 0) ∧
      (∀ x y : ℝ,
        ∫ ω, G' x ω * G' y ω ∂P = mixedPartialCorr (gaussianCorrelationKernel C ζ) x y) :=
  exists_meanSquareDeriv_of_contDiff_corr hG (contDiff_gaussianCorrelationKernel C hζ)

/-- Any centered Gaussian random field with Gaussian correlation kernel
`gaussianCorrelationKernel C ζ` (`ζ ≠ 0`) admits centered Gaussian first and second mean-square
derivative processes `G'` and `G''` (`Appendix A, Lemma A.2`, `LASERTEXNTNUPDATE.tex:677-686`). -/
theorem exists_second_meanSquareDeriv_gaussianCorrelationKernel
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {G : ℝ → Ω → ℝ} {C ζ : ℝ}
    {P : Measure Ω} (hG : IsCenteredGaussianField G (gaussianCorrelationKernel C ζ) P)
    (hζ : ζ ≠ 0) :
    ∃ G' G'' : ℝ → Ω → ℝ,
      (∀ x : ℝ, HasMeanSquareDerivAt G (G' x) x P) ∧
      IsGaussianProcess G' P ∧
      (∀ x : ℝ, ∫ ω, G' x ω ∂P = 0) ∧
      (∀ x y : ℝ,
        ∫ ω, G' x ω * G' y ω ∂P = mixedPartialCorr (gaussianCorrelationKernel C ζ) x y) ∧
      (∀ x : ℝ, HasMeanSquareDerivAt G' (G'' x) x P) ∧
      IsGaussianProcess G'' P ∧
      (∀ x : ℝ, ∫ ω, G'' x ω ∂P = 0) ∧
      (∀ x y : ℝ,
        ∫ ω, G'' x ω * G'' y ω ∂P =
          mixedPartialCorr (mixedPartialCorr (gaussianCorrelationKernel C ζ)) x y) :=
  exists_second_meanSquareDeriv_of_contDiff_corr hG
    ((contDiff_gaussianCorrelationKernel_top C hζ).of_le le_top)

end Papers.arxiv_2301_12752
