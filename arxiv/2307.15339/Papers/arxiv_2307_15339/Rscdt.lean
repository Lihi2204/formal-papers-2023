module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Gong, Shiying Li, Naqib Sad Pathan,
   Mohammad Shifat-E-Rabbi, Gustavo K. Rohde, Abu Hasnat Mohammad Rubaiyat, Sumati Thareja, "The
   Radon Signed Cumulative Distribution Transform and its applications in classification of
   Signed Images", arXiv:2307.15339 (v1), https://arxiv.org/abs/2307.15339. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15339.PlanarRadon
public import Papers.arxiv_2307_15339.Scdt

import PaperLib.Analysis.RadonTransform.RigidLine
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Radon Signed Cumulative Distribution Transform (RSCDT)

This module formalizes Section 3 (Definition 3.1 through Corollary 3.5) and
Appendices A.2–A.3 of `arXiv:2307.15339v1` under standard Lean axioms:

1. **RSCDT transform and inverse reconstruction**: `RscdtTransform` (angle-indexed family
   `[0, π] → ScdtTransform` with pointwise real vector space structure), `rscdtTransform`
   (Definition 3.1, eq. (3.1)), oracle-free slicewise reconstruction `rscdtInverseSlices`,
   `rscdtInverseSlices_rscdtTransform`, 2D Fourier ramp reconstruction
   `rscdtTransform_fourier_ramp_inversion`, signed non-vacuity witness
   `rscdtInverseSlices_signed_witness`, junk-free interior witness
   `rscdtInverseSlices_interior_witness`, and $L^1(\mathbb{R}^2)$ injectivity
   `rscdtTransform_inj_ae` (noting that full Radon inversion `\mathcal{R}^{-1}` requires sinograms
   in the range of `\mathcal{R}`, per `exists_radon_range_obstruction`).
2. **Composition property (Proposition 3.2, Appendix A.2)**:
   `rscdtTransform_comp_diffeo_piecewise` (unconditional slicewise piecewise formula) and
   `rscdtTransform_comp_diffeo` (repaired guarded identity when each Jordan part has positive
   slice mass or `g^θ(0) = 0`), plus Corollary 3.3 (`rscdtTransform_translate_piecewise`,
   `rscdtTransform_translate`, and `erratum1_rscdt_translate_counterexample` for single-signed
   images under nontrivial planar translations).
3. **Convexification property (Proposition 3.4, Corollary 3.5,
   Appendix A.3)**: `rscdtClassImage`, `rscdtImage_convex_of_inv_convex` (unconditionally handling
   zero-mass Jordan slices), `rscdtImage_convex_of_convexSubgroup`, and concrete instantiation for
   2D affine/translation deformations via `affineConvexSubgroup`.

## Main declarations

- `Papers.«arxiv-2307.15339».RscdtTransform`,
  `Papers.«arxiv-2307.15339».rscdtTransform`,
  `Papers.«arxiv-2307.15339».rscdtTransform_inj_ae`,
  `Papers.«arxiv-2307.15339».rscdtInverseSlices`,
  `Papers.«arxiv-2307.15339».rscdtInverseSlices_rscdtTransform`,
  `Papers.«arxiv-2307.15339».rscdtTransform_fourier_ramp_inversion`,
  `Papers.«arxiv-2307.15339».rscdtInverseSlices_signed_witness`,
  `Papers.«arxiv-2307.15339».rscdtInverseSlices_interior_witness`
- `Papers.«arxiv-2307.15339».rscdtTransform_comp_diffeo_piecewise`,
  `Papers.«arxiv-2307.15339».rscdtTransform_comp_diffeo`,
  `Papers.«arxiv-2307.15339».rscdtTransform_translate`,
  `Papers.«arxiv-2307.15339».erratum1_rscdt_translate_counterexample`
- `Papers.«arxiv-2307.15339».rscdtClassImage`,
  `Papers.«arxiv-2307.15339».rscdtImage_convex_of_inv_convex`,
  `Papers.«arxiv-2307.15339».rscdtImage_convex_of_convexSubgroup`

## Source correspondence

- `arXiv:2307.15339v1`, Section 3 (`main.tex:587–712`: Definition 3.1, Proposition 3.2,
  Corollary 3.3, Proposition 3.4, Corollary 3.5) and Appendices A.2–A.3.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology FourierTransform

namespace Papers.arxiv_2307_15339

section RscdtDefinition

/-- Angle-indexed RSCDT space `([0, π] → ScdtTransform)` equipped with pointwise vector space
operations. -/
@[nolint defsWithUnderscore]
abbrev RscdtTransform := Set.Icc (0 : ℝ) Real.pi → ScdtTransform

/-- Radon Signed Cumulative Distribution Transform (RSCDT) of a signed image `s : ℝ × ℝ → ℝ`
with respect to a reference image `r : ℝ × ℝ → ℝ` (Definition 3.1, eq. (3.1), `main.tex:598–606`):
for each angle `θ ∈ [0, π]`, applies `scdtTransform` to the Radon slice `radon2D s θ.1` with
reference `radon2D r θ.1`. -/
@[nolint defsWithUnderscore]
noncomputable def rscdtTransform (r s : ℝ × ℝ → ℝ) : RscdtTransform :=
  fun θ ↦ scdtTransform (radon2D r θ.1) (radon2D s θ.1)

/-- Definitional unfolding of `rscdtTransform`. -/
theorem rscdtTransform_def (r s : ℝ × ℝ → ℝ) :
    rscdtTransform r s = fun θ ↦ scdtTransform (radon2D r θ.1) (radon2D s θ.1) := by rfl

/-- Pointwise slice evaluation of `rscdtTransform`. -/
@[simp, grind =]
theorem rscdtTransform_apply (r s : ℝ × ℝ → ℝ) (θ : Set.Icc (0 : ℝ) Real.pi) :
    rscdtTransform r s θ = scdtTransform (radon2D r θ.1) (radon2D s θ.1) := by rfl

/-- Positive normalized CDT slice `(radon2D s θ)⁺⋆` in `rscdtTransform r s θ`. -/
theorem rscdtTransform_posCdt (r s : ℝ × ℝ → ℝ) (θ : Set.Icc (0 : ℝ) Real.pi) :
    (rscdtTransform r s θ).posCdt = cdt1D (posPart (radon2D s θ.1)) (radon2D r θ.1) := by
  rw [rscdtTransform_apply, scdtTransform_posCdt]

/-- Positive Radon slice `L¹` mass `‖(radon2D s θ)⁺‖₁` in `rscdtTransform r s θ`. -/
theorem rscdtTransform_posNorm (r s : ℝ × ℝ → ℝ) (θ : Set.Icc (0 : ℝ) Real.pi) :
    (rscdtTransform r s θ).posNorm = ∫ u : ℝ, posPart (radon2D s θ.1) u := by
  rw [rscdtTransform_apply, scdtTransform_posNorm]

/-- Negative normalized CDT slice `(radon2D s θ)⁻⋆` in `rscdtTransform r s θ`. -/
theorem rscdtTransform_negCdt (r s : ℝ × ℝ → ℝ) (θ : Set.Icc (0 : ℝ) Real.pi) :
    (rscdtTransform r s θ).negCdt = cdt1D (negPart (radon2D s θ.1)) (radon2D r θ.1) := by
  rw [rscdtTransform_apply, scdtTransform_negCdt]

/-- Negative Radon slice `L¹` mass `‖(radon2D s θ)⁻‖₁` in `rscdtTransform r s θ`. -/
theorem rscdtTransform_negNorm (r s : ℝ × ℝ → ℝ) (θ : Set.Icc (0 : ℝ) Real.pi) :
    (rscdtTransform r s θ).negNorm = ∫ u : ℝ, negPart (radon2D s θ.1) u := by
  rw [rscdtTransform_apply, scdtTransform_negNorm]

/-- Conservation of signed slice integral:
`(rscdtTransform r s θ).posNorm - (rscdtTransform r s θ).negNorm = ∫ xy, s xy` for every angle
`θ ∈ [0, π]` whenever `s ∈ L¹(ℝ × ℝ)`. -/
theorem rscdtTransform_posNorm_sub_negNorm {r s : ℝ × ℝ → ℝ} (hs : Integrable s volume)
    (θ : Set.Icc (0 : ℝ) Real.pi) :
    (rscdtTransform r s θ).posNorm - (rscdtTransform r s θ).negNorm = ∫ xy : ℝ × ℝ, s xy := by
  have hsl := integrable_radon2D hs θ.1
  rw [rscdtTransform_posNorm, rscdtTransform_negNorm,
    ← integral_sub (integrable_posPart hsl) (integrable_negPart hsl)]
  have hsub : (fun u : ℝ ↦ posPart (radon2D s θ.1) u - negPart (radon2D s θ.1) u) =
      radon2D s θ.1 :=
    funext (posPart_sub_negPart (radon2D s θ.1))
  rw [hsub, radon2D_integral_eq hs θ.1]

/-- For a nonnegative image `s ≥ 0`, `rscdtTransform r s θ` has zero negative part and positive
CDT matching `rcdtTransform r s θ`. -/
theorem rscdtTransform_of_nonneg {r s : ℝ × ℝ → ℝ} (hs : ∀ xy, 0 ≤ s xy)
    (hr_pos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t : ℝ, 0 < radon2D r θ t)
    (hr_int : Integrable r volume) (hs_int : Integrable s volume)
    (θ : Set.Icc (0 : ℝ) Real.pi) :
    rscdtTransform r s θ =
      ⟨rcdtTransform r s θ, ∫ xy : ℝ × ℝ, s xy, 0, 0⟩ := by
  have hsl_nn : ∀ t : ℝ, 0 ≤ radon2D s θ.1 t := fun t ↦ radon2D_nonneg hs θ.1 t
  ext t
  · change (rscdtTransform r s θ).posCdt t = rcdtTransform r s θ t
    rw [rscdtTransform_posCdt, posPart_eq_self hsl_nn, rcdtTransform_apply]
  · rw [rscdtTransform_posNorm, posPart_eq_self hsl_nn, radon2D_integral_eq hs_int θ.1]
  · change (rscdtTransform r s θ).negCdt t = 0
    rw [rscdtTransform_negCdt, negPart_eq_zero hsl_nn,
      cdt1D_zero_left (hr_pos θ.1 θ.2) (integrable_radon2D hr_int θ.1)]
  · rw [rscdtTransform_negNorm, negPart_eq_zero hsl_nn, Pi.zero_def, integral_zero]

/-- RSCDT of the zero image is `0` for any reference image with positive integrable Radon
slices. -/
theorem rscdtTransform_zero {r : ℝ × ℝ → ℝ}
    (hr_pos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t : ℝ, 0 < radon2D r θ t)
    (hr_int : Integrable r volume) :
    rscdtTransform r 0 = 0 := by
  ext θ t
  · change (scdtTransform (radon2D r θ.1) (radon2D 0 θ.1)).posCdt t = 0
    have h0 : radon2D 0 θ.1 = 0 := funext fun u ↦ by
      rw [radon2D_apply]
      exact planarRadonTransform_zero _ u
    rw [h0, scdtTransform_zero (hr_pos θ.1 θ.2) (integrable_radon2D hr_int θ.1),
      ScdtTransform.zero_posCdt]
  · change (scdtTransform (radon2D r θ.1) (radon2D 0 θ.1)).posNorm = 0
    have h0 : radon2D 0 θ.1 = 0 := funext fun u ↦ by
      rw [radon2D_apply]
      exact planarRadonTransform_zero _ u
    rw [h0, scdtTransform_zero (hr_pos θ.1 θ.2) (integrable_radon2D hr_int θ.1),
      ScdtTransform.zero_posNorm]
  · change (scdtTransform (radon2D r θ.1) (radon2D 0 θ.1)).negCdt t = 0
    have h0 : radon2D 0 θ.1 = 0 := funext fun u ↦ by
      rw [radon2D_apply]
      exact planarRadonTransform_zero _ u
    rw [h0, scdtTransform_zero (hr_pos θ.1 θ.2) (integrable_radon2D hr_int θ.1),
      ScdtTransform.zero_negCdt]
  · change (scdtTransform (radon2D r θ.1) (radon2D 0 θ.1)).negNorm = 0
    have h0 : radon2D 0 θ.1 = 0 := funext fun u ↦ by
      rw [radon2D_apply]
      exact planarRadonTransform_zero _ u
    rw [h0, scdtTransform_zero (hr_pos θ.1 θ.2) (integrable_radon2D hr_int θ.1),
      ScdtTransform.zero_negNorm]

/-- `L¹(ℝ × ℝ)` injectivity of `rscdtTransform r` when every reference slice `radon2D r θ` has
positive mass (`0 < ∫ xy, r xy`) and the positive/negative normalized CDTs agree `μ_{r,θ}`-a.e.
on every slice `θ ∈ [0, π]`. -/
theorem rscdtTransform_inj_ae_of_ae_eq {r s₁ s₂ : ℝ × ℝ → ℝ}
    (hr_nonneg : ∀ xy, 0 ≤ r xy) (hr_int : Integrable r volume) (hr_pos : 0 < ∫ xy, r xy)
    (hs₁ : Integrable s₁ volume) (hs₂ : Integrable s₂ volume)
    (hpos_norm : ∀ θ, (rscdtTransform r s₁ θ).posNorm = (rscdtTransform r s₂ θ).posNorm)
    (hneg_norm : ∀ θ, (rscdtTransform r s₁ θ).negNorm = (rscdtTransform r s₂ θ).negNorm)
    (hpos_cdt : ∀ θ,
      (rscdtTransform r s₁ θ).posCdt =ᵐ[normDensityMeasure (radon2D r θ.1)]
        (rscdtTransform r s₂ θ).posCdt)
    (hneg_cdt : ∀ θ,
      (rscdtTransform r s₁ θ).negCdt =ᵐ[normDensityMeasure (radon2D r θ.1)]
        (rscdtTransform r s₂ θ).negCdt) :
    s₁ =ᵐ[volume] s₂ := by
  refine radon2D_ae_eq_of_eq hs₁ hs₂ fun θ hθ ↦ ?_
  have hr_sl_nn : ∀ t : ℝ, 0 ≤ radon2D r θ t := fun t ↦ radon2D_nonneg hr_nonneg θ t
  have hr_sl_pos : 0 < ∫ u : ℝ, radon2D r θ u := by
    rw [radon2D_integral_eq hr_int θ]
    exact hr_pos
  exact scdtTransform_inj_ae_of_ae_eq hr_sl_nn (integrable_radon2D hr_int θ) hr_sl_pos
    (integrable_radon2D hs₁ θ) (integrable_radon2D hs₂ θ)
    (hpos_norm ⟨θ, hθ⟩) (hneg_norm ⟨θ, hθ⟩) (hpos_cdt ⟨θ, hθ⟩) (hneg_cdt ⟨θ, hθ⟩)

/-- `L¹(ℝ × ℝ)` injectivity of `rscdtTransform r`: if `rscdtTransform r s₁ = rscdtTransform r s₂`,
then `s₁ =ᵐ[volume] s₂`. -/
theorem rscdtTransform_inj_ae {r s₁ s₂ : ℝ × ℝ → ℝ}
    (hr_nonneg : ∀ xy, 0 ≤ r xy) (hr_int : Integrable r volume) (hr_pos : 0 < ∫ xy, r xy)
    (hs₁ : Integrable s₁ volume) (hs₂ : Integrable s₂ volume)
    (heq : rscdtTransform r s₁ = rscdtTransform r s₂) :
    s₁ =ᵐ[volume] s₂ := by
  refine rscdtTransform_inj_ae_of_ae_eq hr_nonneg hr_int hr_pos hs₁ hs₂ ?_ ?_ ?_ ?_
  · intro θ
    exact congrArg ScdtTransform.posNorm (congrFun heq θ)
  · intro θ
    exact congrArg ScdtTransform.negNorm (congrFun heq θ)
  · intro θ
    exact EventuallyEq.of_eq (congrArg ScdtTransform.posCdt (congrFun heq θ))
  · intro θ
    exact EventuallyEq.of_eq (congrArg ScdtTransform.negCdt (congrFun heq θ))

/-- Slicewise inverse RSCDT operator (`\mathbb{T}_{\tilde r(\cdot,\theta)}^{-1}` in
`main.tex:633–636`): reconstructs the Radon sinogram slice at `θ ∈ [0, π]` directly from
the generalized inverses `genInv (T θ).posCdt` and `genInv (T θ).negCdt`. -/
@[nolint defsWithUnderscore]
noncomputable def rscdtInverseSlices (r : ℝ × ℝ → ℝ) (T : RscdtTransform)
    (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ) : ℝ :=
  scdtInverse (radon2D r θ.1) (T θ) t

/-- Definitional unfolding of `rscdtInverseSlices`. -/
theorem rscdtInverseSlices_def (r : ℝ × ℝ → ℝ) (T : RscdtTransform)
    (θ : Set.Icc (0 : ℝ) Real.pi) :
    rscdtInverseSlices r T θ = scdtInverse (radon2D r θ.1) (T θ) := by rfl

/-- Pointwise evaluation of `rscdtInverseSlices`. -/
@[simp, grind =]
theorem rscdtInverseSlices_apply (r : ℝ × ℝ → ℝ) (T : RscdtTransform)
    (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ) :
    rscdtInverseSlices r T θ t = scdtInverse (radon2D r θ.1) (T θ) t := by rfl

/-- Local slicewise inverse reconstruction for `rscdtTransform` (`main.tex:633–636`) assuming
continuity of `genInv (rscdtTransform r s θ).posCdt` and `genInv (rscdtTransform r s θ).negCdt`
at `t`. -/
theorem rscdtInverseSlices_rscdtTransform_of_continuousAt {r s : ℝ × ℝ → ℝ}
    (hr_pos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t : ℝ, 0 < radon2D r θ t)
    (hr_int : Integrable r volume)
    (hr_cont : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, Continuous (radon2D r θ))
    (hs_int : Integrable s volume)
    {θ : Set.Icc (0 : ℝ) Real.pi} {t : ℝ}
    (hs_cont : ContinuousAt (radon2D s θ.1) t)
    (hpos_cont : ContinuousAt (genInv (rscdtTransform r s θ).posCdt) t)
    (hneg_cont : ContinuousAt (genInv (rscdtTransform r s θ).negCdt) t) :
    rscdtInverseSlices r (rscdtTransform r s) θ t = radon2D s θ.1 t :=
  scdtInverse_scdtTransform_of_continuousAt (hr_pos θ.1 θ.2)
    (integrable_radon2D hr_int θ.1) (hr_cont θ.1 θ.2) (integrable_radon2D hs_int θ.1)
    hs_cont hpos_cont hneg_cont

/-- Exact slicewise inverse reconstruction for `rscdtTransform` (`main.tex:633–636`): for every
`θ ∈ [0, π]` and `t : ℝ` where both generalized inverse channels are differentiable,
`rscdtInverseSlices` recovers the Radon projection `radon2D s θ.1 t` pointwise. -/
theorem rscdtInverseSlices_rscdtTransform {r s : ℝ × ℝ → ℝ}
    (hr_pos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t : ℝ, 0 < radon2D r θ t)
    (hr_int : Integrable r volume)
    (hr_cont : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, Continuous (radon2D r θ))
    (hs_int : Integrable s volume)
    {θ : Set.Icc (0 : ℝ) Real.pi} {t : ℝ}
    (hs_cont : ContinuousAt (radon2D s θ.1) t)
    (hpos_diff : DifferentiableAt ℝ (genInv (rscdtTransform r s θ).posCdt) t)
    (hneg_diff : DifferentiableAt ℝ (genInv (rscdtTransform r s θ).negCdt) t) :
    rscdtInverseSlices r (rscdtTransform r s) θ t = radon2D s θ.1 t :=
  scdtInverse_scdtTransform (hr_pos θ.1 θ.2) (integrable_radon2D hr_int θ.1)
    (hr_cont θ.1 θ.2) (integrable_radon2D hs_int θ.1) hs_cont hpos_diff hneg_diff

/-- Full 2D RSCDT inversion (`main.tex:633–636`, combining `rscdtInverseSlices` with
`radon2D_fourier_ramp_inversion`): reconstructs `(s xy : ℂ)` whenever the generalized inverse
channels along each slice `θ ∈ [0, π]` are differentiable `volume`-a.e. in `t`. -/
theorem rscdtTransform_fourier_ramp_inversion {r s : ℝ × ℝ → ℝ}
    (hs_int : Integrable s volume)
    (hF_four : Integrable
      (𝓕 (fun v : EuclideanSpace ℝ (Fin 2) ↦ (s (planarEuclideanEquiv.symm v) : ℂ))) volume)
    {xy : ℝ × ℝ} (hs_cont : ContinuousAt s xy)
    (hr_pos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t : ℝ, 0 < radon2D r θ t)
    (hr_int : Integrable r volume)
    (hr_cont : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, Continuous (radon2D r θ))
    (hs_sl_cont : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, Continuous (radon2D s θ))
    (hpos_diff : ∀ θ : Set.Icc (0 : ℝ) Real.pi,
      ∀ᵐ t ∂volume, DifferentiableAt ℝ (genInv (rscdtTransform r s θ).posCdt) t)
    (hneg_diff : ∀ θ : Set.Icc (0 : ℝ) Real.pi,
      ∀ᵐ t ∂volume, DifferentiableAt ℝ (genInv (rscdtTransform r s θ).negCdt) t) :
    (s xy : ℂ) =
      ∫ θ in Set.Icc (0 : ℝ) Real.pi, ∫ σ : ℝ,
        ((|σ| : ℝ) : ℂ) *
          Complex.exp
            (((2 * Real.pi * (σ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ)) : ℝ) : ℂ) *
              Complex.I) *
          𝓕 (fun t : ℝ ↦
            ((if hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi then
              rscdtInverseSlices r (rscdtTransform r s) ⟨θ, hθ⟩ t else 0 : ℝ) : ℂ)) σ := by
  rw [radon2D_fourier_ramp_inversion hs_int hF_four hs_cont]
  refine setIntegral_congr_fun measurableSet_Icc fun θ hθ ↦ ?_
  simp only [hθ, dite_true]
  refine integral_congr_ae (.of_forall fun σ ↦ ?_)
  have hfour_eq :
      𝓕 (fun t : ℝ ↦ (rscdtInverseSlices r (rscdtTransform r s) ⟨θ, hθ⟩ t : ℂ)) σ =
        𝓕 (fun t : ℝ ↦ (radon2D s θ t : ℂ)) σ := by
    rw [Real.fourier_eq', Real.fourier_eq']
    refine integral_congr_ae ?_
    filter_upwards [hpos_diff ⟨θ, hθ⟩, hneg_diff ⟨θ, hθ⟩] with t hpd hnd
    have hrec := rscdtInverseSlices_rscdtTransform (θ := ⟨θ, hθ⟩) (t := t)
      hr_pos hr_int hr_cont hs_int (hs_sl_cont θ hθ).continuousAt hpd hnd
    exact congrArg
      (fun x : ℝ ↦ Complex.exp (((-2 * Real.pi * inner ℝ t σ : ℝ) : ℂ) * Complex.I) • (x : ℂ))
      hrec
  dsimp only
  exact congrArg
    (fun z : ℂ ↦
      ((|σ| : ℝ) : ℂ) *
        Complex.exp
          (((2 * Real.pi * (σ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ)) : ℝ) : ℂ) *
            Complex.I) * z)
    hfour_eq.symm

private lemma normalizedPlanarGaussian_props :
    let r : ℝ × ℝ → ℝ := fun xy ↦ Real.pi⁻¹ * planarGaussian 1 xy
    (∀ xy, 0 < r xy) ∧ Integrable r volume ∧ (∫ xy : ℝ × ℝ, r xy = 1) ∧
      MemLp r 2 volume ∧
      (∀ θ : ℝ, Continuous (radon2D r θ)) ∧
      (∀ θ t : ℝ, radon2D r θ t = (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2)) ∧
      (∀ θ t : ℝ, 0 < radon2D r θ t) := by
  let r : ℝ × ℝ → ℝ := fun xy ↦ Real.pi⁻¹ * planarGaussian 1 xy
  have hr_pos : ∀ xy, 0 < r xy := fun xy ↦
    mul_pos (inv_pos.mpr Real.pi_pos) (planarGaussian_pos 1 xy)
  have h1 : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have hpg_eq : planarGaussian 1 =
      fun xy : ℝ × ℝ ↦ Real.exp (-xy.1 ^ 2) * Real.exp (-xy.2 ^ 2) := by
    ext xy
    simp only [planarGaussian_apply, ← Real.exp_add]
    congr 1; ring
  have hpg_int : Integrable (planarGaussian 1) volume := by
    rw [hpg_eq]
    exact h1.mul_prod h1
  have hr_int : Integrable r volume := hpg_int.const_mul Real.pi⁻¹
  have hr_one : (∫ xy : ℝ × ℝ, r xy) = 1 := by
    have hpg_val : (∫ xy : ℝ × ℝ, planarGaussian 1 xy) = Real.pi := by
      rw [hpg_eq]
      change (∫ xy : ℝ × ℝ, Real.exp (-xy.1 ^ 2) * Real.exp (-xy.2 ^ 2)
        ∂(volume.prod volume)) = Real.pi
      rw [MeasureTheory.integral_prod_mul
        (fun x : ℝ ↦ Real.exp (-x ^ 2)) (fun y : ℝ ↦ Real.exp (-y ^ 2))]
      have hg : (∫ x : ℝ, Real.exp (-x ^ 2)) = Real.sqrt Real.pi := by
        simpa using integral_gaussian (1 : ℝ)
      rw [hg, Real.mul_self_sqrt Real.pi_pos.le]
    dsimp only [r]
    rw [integral_const_mul, hpg_val, inv_mul_cancel₀ Real.pi_ne_zero]
  have hr_cont : Continuous r := by
    have hc : Continuous (planarGaussian 1) := by simp only [planarGaussian_def]; fun_prop
    exact continuous_const.mul hc
  have hr_l2 : MemLp r 2 volume := by
    refine (memLp_two_iff_integrable_sq hr_cont.aestronglyMeasurable).mpr ?_
    have h2 : Integrable (fun x : ℝ ↦ Real.exp (-2 * x ^ 2)) volume := by
      simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
    refine ((h2.mul_prod h2).const_mul (Real.pi⁻¹ ^ 2)).congr (Eventually.of_forall fun xy ↦ ?_)
    dsimp only [r]
    simp only [planarGaussian_apply, mul_pow, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2; ring
  have hrad_eq : ∀ θ t : ℝ, radon2D r θ t = (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2) := by
    intro θ t
    dsimp only [r]
    rw [radon2D_const_mul, radon2D_apply, planarRadonTransform_planarGaussian, div_one, neg_one_mul]
    have hcoeff : Real.pi⁻¹ * Real.sqrt Real.pi = (Real.sqrt Real.pi)⁻¹ := by
      have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
        Real.mul_self_sqrt Real.pi_pos.le
      have hs_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      calc Real.pi⁻¹ * Real.sqrt Real.pi
          = (Real.pi⁻¹ * (Real.sqrt Real.pi * Real.sqrt Real.pi)) * (Real.sqrt Real.pi)⁻¹ := by
              field_simp [hs_ne]
        _ = (Real.pi⁻¹ * Real.pi) * (Real.sqrt Real.pi)⁻¹ := by rw [hpi]
        _ = (Real.sqrt Real.pi)⁻¹ := by rw [inv_mul_cancel₀ Real.pi_ne_zero, one_mul]
    rw [← mul_assoc, hcoeff]
  have hrad_cont : ∀ θ : ℝ, Continuous (radon2D r θ) := fun θ ↦ by
    have heq : radon2D r θ = fun t : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2) :=
      funext (hrad_eq θ)
    rw [heq]
    fun_prop
  have hrad_pos : ∀ θ t : ℝ, 0 < radon2D r θ t := fun θ t ↦ by
    rw [hrad_eq θ t]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)) (Real.exp_pos _)
  exact ⟨hr_pos, hr_int, hr_one, hr_l2, hrad_cont, hrad_eq, hrad_pos⟩

/-- **Non-vacuity witness on a genuinely signed 2D image**: for the normalized Gaussian reference
`r(x, y) = π⁻¹ exp(-(x² + y²))` and signed Hermite-Gaussian `s(x, y) = x exp(-(x² + y²))`
(`s(-1, 0) < 0 < s(1, 0)`), every standing assumption (`∫ r = 1`, `r, s ∈ L¹ ∩ L²`, positive
continuous reference slices) and differentiability of `f†, g†` hold jointly at every `θ ∈ [0, π]`
and every `t ≠ 0`, yielding exact slicewise recovery
`rscdtInverseSlices r (rscdtTransform r s) θ t = radon2D s θ.1 t`. -/
theorem rscdtInverseSlices_signed_witness :
    let r : ℝ × ℝ → ℝ := fun xy ↦ Real.pi⁻¹ * planarGaussian 1 xy
    let s : ℝ × ℝ → ℝ := fun xy ↦ xy.1 * Real.exp (-(xy.1 ^ 2 + xy.2 ^ 2))
    (∀ xy, 0 < r xy) ∧ Integrable r volume ∧ (∫ xy : ℝ × ℝ, r xy = 1) ∧
      MemLp r 2 volume ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, Continuous (radon2D r θ)) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t : ℝ, 0 < radon2D r θ t) ∧
      Integrable s volume ∧ MemLp s 2 volume ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, Continuous (radon2D s θ)) ∧
      s (-1, 0) < 0 ∧ 0 < s (1, 0) ∧
      ∀ (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ), t ≠ 0 →
        DifferentiableAt ℝ (genInv (rscdtTransform r s θ).posCdt) t ∧
        DifferentiableAt ℝ (genInv (rscdtTransform r s θ).negCdt) t ∧
        rscdtInverseSlices r (rscdtTransform r s) θ t = radon2D s θ.1 t := by
  obtain ⟨hr_pos, hr_int, hr_one, hr_l2, hr_sl_cont, _, hr_sl_pos⟩ :=
    normalizedPlanarGaussian_props
  let r : ℝ × ℝ → ℝ := fun xy ↦ Real.pi⁻¹ * planarGaussian 1 xy
  let s : ℝ × ℝ → ℝ := fun xy ↦ xy.1 * Real.exp (-(xy.1 ^ 2 + xy.2 ^ 2))
  have hs_cont : Continuous s := by unfold s; fun_prop
  have hs_int : Integrable s volume := by
    have hint1 : Integrable (fun x : ℝ ↦ |x| * Real.exp (-x ^ 2)) volume := by
      have hr := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (-1 : ℝ) < 1)
      refine hr.norm.congr (Eventually.of_forall fun x ↦ ?_)
      simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hge : Integrable (fun y : ℝ ↦ Real.exp (-y ^ 2)) volume := by
      simpa using integrable_exp_neg_mul_sq zero_lt_one
    refine (hint1.mul_prod hge).mono hs_cont.aestronglyMeasurable (Eventually.of_forall fun xy ↦ ?_)
    dsimp only [s]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
        (Real.exp_pos _).le), neg_add, Real.exp_add]
    ring_nf; rfl
  have hs_l2 : MemLp s 2 volume := by
    refine (memLp_two_iff_integrable_sq hs_cont.aestronglyMeasurable).mpr ?_
    have hint2 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-2 * x ^ 2)) volume := by
      simpa using integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (-1 : ℝ) < 2)
    have hge2 : Integrable (fun y : ℝ ↦ Real.exp (-2 * y ^ 2)) volume := by
      simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
    refine (hint2.mul_prod hge2).congr (Eventually.of_forall fun xy ↦ ?_)
    dsimp only [s]
    rw [mul_assoc, ← Real.exp_add, mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hrad_s : ∀ θ t : ℝ,
      radon2D s θ t = Real.sqrt Real.pi * Real.cos θ * (t * Real.exp (-t ^ 2)) := by
    intro θ t
    rw [radon2D_apply, planarRadonTransform_apply]
    have hpt : ∀ u : ℝ, s (planarRadonLinePoint θ t u) =
        Real.exp (-t ^ 2) * ((t * Real.cos θ) * Real.exp (-u ^ 2) -
          Real.sin θ * (u * Real.exp (-u ^ 2))) := by
      intro u
      dsimp only [s]
      have hns : (planarRadonLinePoint θ t u).1 ^ 2 + (planarRadonLinePoint θ t u).2 ^ 2 =
          t ^ 2 + u ^ 2 := by
        rw [planarRadonLinePoint_fst, planarRadonLinePoint_snd, planarRadonLinePoint_norm_sq]
      rw [hns, planarRadonLinePoint_fst, neg_add, Real.exp_add]
      ring
    simp_rw [hpt, integral_const_mul]
    have hi1 : Integrable (fun u : ℝ ↦ (t * Real.cos θ) * Real.exp (-u ^ 2)) volume :=
      ((by simpa using integrable_exp_neg_mul_sq zero_lt_one :
        Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2)) volume)).const_mul _
    have hi2 : Integrable (fun u : ℝ ↦ Real.sin θ * (u * Real.exp (-u ^ 2))) volume := by
      have hu : Integrable (fun u : ℝ ↦ u * Real.exp (-1 * u ^ 2)) volume := by
        simpa using integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      exact (hu.congr (Eventually.of_forall fun u ↦ by simp)).const_mul _
    rw [integral_sub hi1 hi2, integral_const_mul, integral_const_mul]
    have hg : (∫ u : ℝ, Real.exp (-u ^ 2)) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    have hodd : (∫ u : ℝ, u * Real.exp (-u ^ 2)) = 0 := by
      have ho : ∀ u : ℝ, (-u) * Real.exp (-(-u) ^ 2) = -(u * Real.exp (-u ^ 2)) := fun u ↦ by
        simp [neg_mul]
      have h := MeasureTheory.integral_neg_eq_self (fun u : ℝ ↦ u * Real.exp (-u ^ 2)) volume
      simp_rw [ho, integral_neg] at h
      linarith
    rw [hg, hodd, mul_zero, sub_zero]
    ring
  have hs_sl_cont : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, Continuous (radon2D s θ) := fun θ _ ↦ by
    have heq : radon2D s θ =
        fun t : ℝ ↦ Real.sqrt Real.pi * Real.cos θ * (t * Real.exp (-t ^ 2)) :=
      funext (hrad_s θ)
    rw [heq]
    fun_prop
  have hs_neg1 : s (-1, 0) < 0 := by
    dsimp only [s]
    exact mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)
  have hs_pos1 : 0 < s (1, 0) := by
    dsimp only [s]
    exact mul_pos one_pos (Real.exp_pos _)
  refine ⟨hr_pos, hr_int, hr_one, hr_l2, fun θ _ ↦ hr_sl_cont θ, fun θ _ t ↦ hr_sl_pos θ t,
    hs_int, hs_l2, hs_sl_cont, hs_neg1, hs_pos1, ?_⟩
  intro θ t ht
  have hd := differentiableAt_genInv_scdtTransform_hermite (Real.sqrt Real.pi * Real.cos θ.1)
    (fun u ↦ hr_sl_pos θ.1 u) (integrable_radon2D hr_int θ.1) (hr_sl_cont θ.1) ht
  have hrad_fn : radon2D s θ.1 =
      fun u : ℝ ↦ Real.sqrt Real.pi * Real.cos θ.1 * (u * Real.exp (-u ^ 2)) :=
    funext (hrad_s θ.1)
  have hpos_diff : DifferentiableAt ℝ (genInv (rscdtTransform r s θ).posCdt) t := by
    rw [rscdtTransform_apply, hrad_fn]
    exact hd.1
  have hneg_diff : DifferentiableAt ℝ (genInv (rscdtTransform r s θ).negCdt) t := by
    rw [rscdtTransform_apply, hrad_fn]
    exact hd.2
  exact ⟨hpos_diff, hneg_diff, rscdtInverseSlices_rscdtTransform
    (fun φ _ u ↦ hr_sl_pos φ u) hr_int (fun φ _ ↦ hr_sl_cont φ) hs_int
    (hs_sl_cont θ.1 θ.2).continuousAt hpos_diff hneg_diff⟩

private lemma integral_sq_mul_exp_neg_sq :
    (∫ t : ℝ, t ^ 2 * Real.exp (-t ^ 2)) = Real.sqrt Real.pi / 2 := by
  have hioi : (∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-t ^ 2)) = Real.sqrt Real.pi / 4 := by
    have hgam := integral_rpow_mul_exp_neg_rpow (p := 2) (q := 2) (by norm_num) (by norm_num)
    have heq : (fun t : ℝ ↦ t ^ (2 : ℝ) * Real.exp (-t ^ (2 : ℝ))) =
        fun t : ℝ ↦ t ^ 2 * Real.exp (-t ^ 2) := by
      ext t; simp
    rw [heq] at hgam
    rw [hgam]
    have hnorm : ((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 := by norm_num
    rw [hnorm, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hint : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-t ^ 2)) volume := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (-1 : ℝ) < 2)
  have hiic : (∫ t in Set.Iic (0 : ℝ), t ^ 2 * Real.exp (-t ^ 2)) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-t ^ 2) := by
    have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
      Measure.measurePreserving_neg (volume : Measure ℝ)
    rw [← MeasureTheory.restrict_Iio_eq_restrict_Iic,
      ← hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
      (fun t : ℝ ↦ t ^ 2 * Real.exp (-t ^ 2)) (Set.Ioi (0 : ℝ))]
    simp only [Set.neg_preimage, Set.neg_Ioi, neg_zero]
    refine setIntegral_congr_fun measurableSet_Iio fun t _ ↦ ?_
    simp
  rw [← integral_add_compl measurableSet_Ioi hint, compl_Ioi, hiic, hioi]
  ring

/-- **Interior non-vacuity witness on a genuinely signed radial 2D image (zero totalization)**:
for the normalized Gaussian reference `r(x, y) = π⁻¹ exp(-(x² + y²))` and radial signed signal
`s(x, y) = (x² + y² - 2) exp(-(x² + y²))` (`s(0, 0) < 0 < s(2, 0)`), every Radon slice
`radon2D s θ t = √π (t² - 3/2) exp(-t²)` is independent of `θ` and changes sign across
`t = ±√(3/2)`, so at every angle `θ ∈ [0, π]` and every `t ∈ (-1, 1)` BOTH Jordan slice CDFs
lie strictly inside `(0, 1)` (completely independent of `Real.sInf ∅` or `Real.sInf Set.univ`
totalization), yielding differentiability of `f†, g†` and exact slicewise recovery
`rscdtInverseSlices r (rscdtTransform r s) θ t = radon2D s θ.1 t`. -/
theorem rscdtInverseSlices_interior_witness :
    let r : ℝ × ℝ → ℝ := fun xy ↦ Real.pi⁻¹ * planarGaussian 1 xy
    let s : ℝ × ℝ → ℝ := fun xy ↦ (xy.1 ^ 2 + xy.2 ^ 2 - 2) * Real.exp (-(xy.1 ^ 2 + xy.2 ^ 2))
    (∀ xy, 0 < r xy) ∧ Integrable r volume ∧ (∫ xy : ℝ × ℝ, r xy = 1) ∧
      MemLp r 2 volume ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, Continuous (radon2D r θ)) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t : ℝ, 0 < radon2D r θ t) ∧
      Integrable s volume ∧ MemLp s 2 volume ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, Continuous (radon2D s θ)) ∧
      s (0, 0) < 0 ∧ 0 < s (2, 0) ∧
      ∀ (θ : Set.Icc (0 : ℝ) Real.pi), ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
        cdf (normDensityMeasure (posPart (radon2D s θ.1))) t ∈ Set.Ioo (0 : ℝ) 1 ∧
        cdf (normDensityMeasure (negPart (radon2D s θ.1))) t ∈ Set.Ioo (0 : ℝ) 1 ∧
        DifferentiableAt ℝ (genInv (rscdtTransform r s θ).posCdt) t ∧
        DifferentiableAt ℝ (genInv (rscdtTransform r s θ).negCdt) t ∧
        rscdtInverseSlices r (rscdtTransform r s) θ t = radon2D s θ.1 t := by
  obtain ⟨hr_pos, hr_int, hr_one, hr_l2, hr_sl_cont, _, hr_sl_pos⟩ :=
    normalizedPlanarGaussian_props
  let r : ℝ × ℝ → ℝ := fun xy ↦ Real.pi⁻¹ * planarGaussian 1 xy
  let s : ℝ × ℝ → ℝ := fun xy ↦ (xy.1 ^ 2 + xy.2 ^ 2 - 2) * Real.exp (-(xy.1 ^ 2 + xy.2 ^ 2))
  have hs_cont : Continuous s := by unfold s; fun_prop
  have hs_int : Integrable s volume := by
    have he1 : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume := by
      simpa using integrable_exp_neg_mul_sq zero_lt_one
    have hsq1 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-x ^ 2)) volume := by
      simpa using integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (-1 : ℝ) < 2)
    have hcomb := ((hsq1.mul_prod he1).add (he1.mul_prod hsq1)).sub ((he1.mul_prod he1).const_mul 2)
    refine hcomb.congr (Eventually.of_forall fun xy ↦ ?_)
    dsimp only [s, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [neg_add, Real.exp_add]
    ring
  have hs_l2 : MemLp s 2 volume := by
    refine (memLp_two_iff_integrable_sq hs_cont.aestronglyMeasurable).mpr ?_
    have he2 : Integrable (fun x : ℝ ↦ Real.exp (-2 * x ^ 2)) volume := by
      simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
    have he32 : Integrable (fun x : ℝ ↦ 64 * Real.exp (-(3 / 2 : ℝ) * x ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 3 / 2)).const_mul 64
    have hdom := ((he32.mul_prod he2).add (he2.mul_prod he32)).add ((he2.mul_prod he2).const_mul 8)
    refine hdom.mono ((hs_cont.pow 2).aestronglyMeasurable) (Eventually.of_forall fun xy ↦ ?_)
    dsimp only [s, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hx4 : 4 * xy.1 ^ 4 ≤ 64 * Real.exp (xy.1 ^ 2 / 2) := by
      have hx2 : xy.1 ^ 2 ≤ 4 * Real.exp (xy.1 ^ 2 / 4) := by
        linarith [Real.add_one_le_exp (xy.1 ^ 2 / 4)]
      calc 4 * xy.1 ^ 4 = 4 * (xy.1 ^ 2) ^ 2 := by ring
        _ ≤ 4 * (4 * Real.exp (xy.1 ^ 2 / 4)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hx2 2) (by norm_num)
        _ = 64 * Real.exp (xy.1 ^ 2 / 2) := by
            rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc]
            congr 1
            · norm_num
            · congr 1; push_cast; ring
    have hy4 : 4 * xy.2 ^ 4 ≤ 64 * Real.exp (xy.2 ^ 2 / 2) := by
      have hy2 : xy.2 ^ 2 ≤ 4 * Real.exp (xy.2 ^ 2 / 4) := by
        linarith [Real.add_one_le_exp (xy.2 ^ 2 / 4)]
      calc 4 * xy.2 ^ 4 = 4 * (xy.2 ^ 2) ^ 2 := by ring
        _ ≤ 4 * (4 * Real.exp (xy.2 ^ 2 / 4)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hy2 2) (by norm_num)
        _ = 64 * Real.exp (xy.2 ^ 2 / 2) := by
            rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc]
            congr 1
            · norm_num
            · congr 1; push_cast; ring
    have hpoly : (xy.1 ^ 2 + xy.2 ^ 2 - 2) ^ 2 ≤ 4 * xy.1 ^ 4 + 4 * xy.2 ^ 4 + 8 := by
      nlinarith [sq_nonneg (xy.1 ^ 2 + xy.2 ^ 2 + 2), sq_nonneg (xy.1 ^ 2 - xy.2 ^ 2)]
    have hpoly_exp : (xy.1 ^ 2 + xy.2 ^ 2 - 2) ^ 2 ≤
        64 * Real.exp (xy.1 ^ 2 / 2) + 64 * Real.exp (xy.2 ^ 2 / 2) + 8 := by linarith
    have hLHS_nn : 0 ≤ ((xy.1 ^ 2 + xy.2 ^ 2 - 2) * Real.exp (-(xy.1 ^ 2 + xy.2 ^ 2))) ^ 2 :=
      sq_nonneg _
    have hRHS_nn : 0 ≤ 64 * Real.exp (-(3 / 2) * xy.1 ^ 2) * Real.exp (-2 * xy.2 ^ 2) +
        Real.exp (-2 * xy.1 ^ 2) * (64 * Real.exp (-(3 / 2) * xy.2 ^ 2)) +
        8 * (Real.exp (-2 * xy.1 ^ 2) * Real.exp (-2 * xy.2 ^ 2)) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hLHS_nn, abs_of_nonneg hRHS_nn,
      mul_pow, ← Real.exp_nat_mul]
    have hexp_split : Real.exp (↑(2 : ℕ) * -(xy.1 ^ 2 + xy.2 ^ 2)) =
        Real.exp (-2 * xy.1 ^ 2) * Real.exp (-2 * xy.2 ^ 2) := by
      rw [← Real.exp_add]; congr 1; norm_num; ring
    have hexp1 : Real.exp (xy.1 ^ 2 / 2) * Real.exp (-2 * xy.1 ^ 2) =
        Real.exp (-(3 / 2) * xy.1 ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp2 : Real.exp (xy.2 ^ 2 / 2) * Real.exp (-2 * xy.2 ^ 2) =
        Real.exp (-(3 / 2) * xy.2 ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    calc (xy.1 ^ 2 + xy.2 ^ 2 - 2) ^ 2 * (Real.exp (-2 * xy.1 ^ 2) * Real.exp (-2 * xy.2 ^ 2))
        ≤ (64 * Real.exp (xy.1 ^ 2 / 2) + 64 * Real.exp (xy.2 ^ 2 / 2) + 8) *
            (Real.exp (-2 * xy.1 ^ 2) * Real.exp (-2 * xy.2 ^ 2)) :=
          mul_le_mul_of_nonneg_right hpoly_exp (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = 64 * (Real.exp (xy.1 ^ 2 / 2) * Real.exp (-2 * xy.1 ^ 2)) * Real.exp (-2 * xy.2 ^ 2) +
          Real.exp (-2 * xy.1 ^ 2) *
            (64 * (Real.exp (xy.2 ^ 2 / 2) * Real.exp (-2 * xy.2 ^ 2))) +
          8 * (Real.exp (-2 * xy.1 ^ 2) * Real.exp (-2 * xy.2 ^ 2)) := by ring
      _ = 64 * Real.exp (-(3 / 2) * xy.1 ^ 2) * Real.exp (-2 * xy.2 ^ 2) +
          Real.exp (-2 * xy.1 ^ 2) * (64 * Real.exp (-(3 / 2) * xy.2 ^ 2)) +
          8 * (Real.exp (-2 * xy.1 ^ 2) * Real.exp (-2 * xy.2 ^ 2)) := by
          rw [hexp1, hexp2]
  have hrad_s : ∀ θ t : ℝ,
      radon2D s θ t = Real.sqrt Real.pi * ((t ^ 2 - 3 / 2) * Real.exp (-t ^ 2)) := by
    intro θ t
    rw [radon2D_apply, planarRadonTransform_apply]
    have hpt : ∀ u : ℝ, s (planarRadonLinePoint θ t u) =
        Real.exp (-t ^ 2) * ((t ^ 2 - 2) * Real.exp (-u ^ 2) + u ^ 2 * Real.exp (-u ^ 2)) := by
      intro u
      dsimp only [s]
      have hns : (planarRadonLinePoint θ t u).1 ^ 2 + (planarRadonLinePoint θ t u).2 ^ 2 =
          t ^ 2 + u ^ 2 := by
        rw [planarRadonLinePoint_fst, planarRadonLinePoint_snd, planarRadonLinePoint_norm_sq]
      rw [hns, neg_add, Real.exp_add]
      ring
    simp_rw [hpt, integral_const_mul]
    have hi1 : Integrable (fun u : ℝ ↦ (t ^ 2 - 2) * Real.exp (-u ^ 2)) volume :=
      ((by simpa using integrable_exp_neg_mul_sq zero_lt_one :
        Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2)) volume)).const_mul _
    have hi2 : Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-u ^ 2)) volume := by
      simpa using integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (-1 : ℝ) < 2)
    rw [integral_add hi1 hi2, integral_const_mul]
    have hg : (∫ u : ℝ, Real.exp (-u ^ 2)) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    rw [hg, integral_sq_mul_exp_neg_sq]
    ring
  have hs_sl_cont : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, Continuous (radon2D s θ) := fun θ _ ↦ by
    have heq : radon2D s θ =
        fun t : ℝ ↦ Real.sqrt Real.pi * ((t ^ 2 - 3 / 2) * Real.exp (-t ^ 2)) :=
      funext (hrad_s θ)
    rw [heq]
    fun_prop
  have hs_neg0 : s (0, 0) < 0 := by
    dsimp only [s]; norm_num
  have hs_pos2 : 0 < s (2, 0) := by
    dsimp only [s]
    exact mul_pos (by norm_num) (Real.exp_pos _)
  refine ⟨hr_pos, hr_int, hr_one, hr_l2, fun θ _ ↦ hr_sl_cont θ, fun θ _ t ↦ hr_sl_pos θ t,
    hs_int, hs_l2, hs_sl_cont, hs_neg0, hs_pos2, ?_⟩
  intro θ t ht
  let p : ℝ → ℝ := posPart (radon2D s θ.1)
  let q : ℝ → ℝ := negPart (radon2D s θ.1)
  have hp_nonneg : ∀ u, 0 ≤ p u := posPart_nonneg _
  have hq_nonneg : ∀ u, 0 ≤ q u := negPart_nonneg _
  have hp_int : Integrable p volume := integrable_posPart (integrable_radon2D hs_int θ.1)
  have hq_int : Integrable q volume := integrable_negPart (integrable_radon2D hs_int θ.1)
  have hrad_cont : Continuous (radon2D s θ.1) := hs_sl_cont θ.1 θ.2
  have hp_cont : Continuous p := by
    simp only [p, posPart_def]
    exact continuous_zero.max hrad_cont
  have hq_cont : Continuous q := by
    simp only [q, negPart_def]
    exact continuous_zero.max hrad_cont.neg
  have hp_Iic_pos : 0 < ∫ u in Set.Iic t, p u := by
    have hsub_pos : 0 < ∫ u in Set.Ioo (-3 : ℝ) (-2), p u := by
      refine setIntegral_Ioo_pos_of_continuous_pos hp_nonneg hp_int (by norm_num) fun u hu ↦ ?_
      have hrad_pos : 0 < radon2D s θ.1 u := by
        rw [hrad_s θ.1 u]
        have hpoly : (0 : ℝ) < u ^ 2 - 3 / 2 := by nlinarith [hu.2]
        exact mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (mul_pos hpoly (Real.exp_pos _))
      dsimp only [p]
      rw [posPart_apply]
      exact hrad_pos.trans_le (le_max_right 0 _)
    exact hsub_pos.trans_le (setIntegral_mono_set hp_int.integrableOn
      (ae_of_all _ hp_nonneg)
      (Eventually.of_forall fun u hu ↦ show u ≤ t by linarith [hu.2, ht.1]))
  have hp_Ioi_pos : 0 < ∫ u in Set.Ioi t, p u := by
    have hsub_pos : 0 < ∫ u in Set.Ioo (2 : ℝ) 3, p u := by
      refine setIntegral_Ioo_pos_of_continuous_pos hp_nonneg hp_int (by norm_num) fun u hu ↦ ?_
      have hrad_pos : 0 < radon2D s θ.1 u := by
        rw [hrad_s θ.1 u]
        have hpoly : (0 : ℝ) < u ^ 2 - 3 / 2 := by nlinarith [hu.1]
        exact mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (mul_pos hpoly (Real.exp_pos _))
      dsimp only [p]
      rw [posPart_apply]
      exact hrad_pos.trans_le (le_max_right 0 _)
    exact hsub_pos.trans_le (setIntegral_mono_set hp_int.integrableOn
      (ae_of_all _ hp_nonneg)
      (Eventually.of_forall fun u hu ↦ show t < u by linarith [hu.1, ht.2]))
  have hp_split : (∫ u in Set.Iic t, p u) + (∫ u in Set.Ioi t, p u) = ∫ u : ℝ, p u := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hp_int.integrableOn hp_int.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  have hp_pos : 0 < ∫ u : ℝ, p u := by linarith
  have hp_mem : cdf (normDensityMeasure p) t ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [cdf_normDensityMeasure_eq hp_nonneg hp_int hp_pos t]
    exact ⟨div_pos hp_Iic_pos hp_pos, (div_lt_one hp_pos).mpr (by linarith)⟩
  have hq_Iic_pos : 0 < ∫ u in Set.Iic t, q u := by
    have hsub_pos : 0 < ∫ u in Set.Ioo (-1 : ℝ) t, q u := by
      refine setIntegral_Ioo_pos_of_continuous_pos hq_nonneg hq_int ht.1 fun u hu ↦ ?_
      have hrad_neg : 0 < -radon2D s θ.1 u := by
        rw [hrad_s θ.1 u, ← mul_neg]
        have hpoly : (0 : ℝ) < -(u ^ 2 - 3 / 2) := by
          have hu1 : u < 1 := hu.2.trans ht.2
          nlinarith [hu.1, hu1]
        rw [← neg_mul]
        exact mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (mul_pos hpoly (Real.exp_pos _))
      dsimp only [q]
      rw [negPart_apply]
      exact hrad_neg.trans_le (le_max_right 0 _)
    exact hsub_pos.trans_le (setIntegral_mono_set hq_int.integrableOn
      (ae_of_all _ hq_nonneg) (Eventually.of_forall fun u hu ↦ hu.2.le))
  have hq_Ioi_pos : 0 < ∫ u in Set.Ioi t, q u := by
    have hsub_pos : 0 < ∫ u in Set.Ioo t 1, q u := by
      refine setIntegral_Ioo_pos_of_continuous_pos hq_nonneg hq_int ht.2 fun u hu ↦ ?_
      have hrad_neg : 0 < -radon2D s θ.1 u := by
        rw [hrad_s θ.1 u, ← mul_neg]
        have hpoly : (0 : ℝ) < -(u ^ 2 - 3 / 2) := by
          have hum1 : -1 < u := ht.1.trans hu.1
          nlinarith [hum1, hu.2]
        rw [← neg_mul]
        exact mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (mul_pos hpoly (Real.exp_pos _))
      dsimp only [q]
      rw [negPart_apply]
      exact hrad_neg.trans_le (le_max_right 0 _)
    exact hsub_pos.trans_le (setIntegral_mono_set hq_int.integrableOn
      (ae_of_all _ hq_nonneg) (Eventually.of_forall fun u hu ↦ hu.1))
  have hq_split : (∫ u in Set.Iic t, q u) + (∫ u in Set.Ioi t, q u) = ∫ u : ℝ, q u := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hq_int.integrableOn hq_int.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  have hq_pos : 0 < ∫ u : ℝ, q u := by linarith
  have hq_mem : cdf (normDensityMeasure q) t ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [cdf_normDensityMeasure_eq hq_nonneg hq_int hq_pos t]
    exact ⟨div_pos hq_Iic_pos hq_pos, (div_lt_one hq_pos).mpr (by linarith)⟩
  have hr_sl_int : Integrable (radon2D r θ.1) volume := integrable_radon2D hr_int θ.1
  have hp_diff : DifferentiableAt ℝ (genInv (rscdtTransform r s θ).posCdt) t := by
    rw [rscdtTransform_posCdt]
    exact differentiableAt_genInv_cdt1D_of_cdf_mem_Ioo hp_nonneg hp_int hp_pos
      (hr_sl_pos θ.1) hr_sl_int hp_mem hp_cont.continuousAt (hr_sl_cont θ.1).continuousAt
  have hq_diff : DifferentiableAt ℝ (genInv (rscdtTransform r s θ).negCdt) t := by
    rw [rscdtTransform_negCdt]
    exact differentiableAt_genInv_cdt1D_of_cdf_mem_Ioo hq_nonneg hq_int hq_pos
      (hr_sl_pos θ.1) hr_sl_int hq_mem hq_cont.continuousAt (hr_sl_cont θ.1).continuousAt
  exact ⟨hp_mem, hq_mem, hp_diff, hq_diff, rscdtInverseSlices_rscdtTransform
    (fun φ _ u ↦ hr_sl_pos φ u) hr_int (fun φ _ ↦ hr_sl_cont φ) hs_int
    hrad_cont.continuousAt hp_diff hq_diff⟩

end RscdtDefinition

section CompositionAndTranslation

/-- Unconditional piecewise RSCDT composition property (Proposition 3.2,
Appendix A.2): for `s ∈ L¹(ℝ²)`, reference `r` with positive Radon slices,
`g : AngleDiffeoFamily`, and any `s_g` whose Radon transform satisfies
`radon2D s_g θ.1 t = deriv (g.slice θ) t * radon2D s θ.1 (g.slice θ t)`, the Jordan norms are
preserved at every angle and each normalized CDT transforms by `(g.slice θ).symm` whenever the
corresponding slice mass is strictly positive (returning `0` otherwise). -/
theorem rscdtTransform_comp_diffeo_piecewise {r s s_g : ℝ × ℝ → ℝ} (g : AngleDiffeoFamily)
    (hr_pos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t : ℝ, 0 < radon2D r θ t)
    (hr_int : Integrable r volume) (hs_int : Integrable s volume)
    (hsg : ∀ (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ),
      radon2D s_g θ.1 t = deriv (g.slice θ) t * radon2D s θ.1 (g.slice θ t))
    (θ : Set.Icc (0 : ℝ) Real.pi) :
    (rscdtTransform r s_g θ).posNorm = (rscdtTransform r s θ).posNorm ∧
    (rscdtTransform r s_g θ).negNorm = (rscdtTransform r s θ).negNorm ∧
    (∀ t, (rscdtTransform r s_g θ).posCdt t =
      if 0 < (rscdtTransform r s θ).posNorm
      then (g.slice θ).symm ((rscdtTransform r s θ).posCdt t) else 0) ∧
    (∀ t, (rscdtTransform r s_g θ).negCdt t =
      if 0 < (rscdtTransform r s θ).negNorm
      then (g.slice θ).symm ((rscdtTransform r s θ).negCdt t) else 0) := by
  have hsg_eq : radon2D s_g θ.1 =
      fun t ↦ deriv (g.slice θ) t * radon2D s θ.1 (g.slice θ t) := funext (hsg θ)
  rw [rscdtTransform_apply, rscdtTransform_apply, hsg_eq]
  exact scdtTransform_comp_diffeo_piecewise (g.slice θ) (hr_pos θ.1 θ.2)
    (integrable_radon2D hr_int θ.1) (integrable_radon2D hs_int θ.1)

/-- Repaired Proposition 3.2 (`main.tex:645–656`, Appendix A.2 `main.tex:1132–1168`):
the verbatim composition identity holds at `θ ∈ [0, π]` whenever each Jordan part of the Radon
slice `radon2D s θ` has strictly positive `L¹` mass or `g.slice θ 0 = 0` (and `s_g` lies in the
Radon range as witnessed by `hsg`). -/
theorem rscdtTransform_comp_diffeo {r s s_g : ℝ × ℝ → ℝ} (g : AngleDiffeoFamily)
    (hr_pos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t : ℝ, 0 < radon2D r θ t)
    (hr_int : Integrable r volume) (hs_int : Integrable s volume)
    (hsg : ∀ (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ),
      radon2D s_g θ.1 t = deriv (g.slice θ) t * radon2D s θ.1 (g.slice θ t))
    (hpos : ∀ θ : Set.Icc (0 : ℝ) Real.pi,
      0 < ∫ u : ℝ, posPart (radon2D s θ.1) u ∨ g.slice θ 0 = 0)
    (hneg : ∀ θ : Set.Icc (0 : ℝ) Real.pi,
      0 < ∫ u : ℝ, negPart (radon2D s θ.1) u ∨ g.slice θ 0 = 0)
    (θ : Set.Icc (0 : ℝ) Real.pi) :
    rscdtTransform r s_g θ =
      ⟨fun t ↦ (g.slice θ).symm ((rscdtTransform r s θ).posCdt t),
       (rscdtTransform r s θ).posNorm,
       fun t ↦ (g.slice θ).symm ((rscdtTransform r s θ).negCdt t),
       (rscdtTransform r s θ).negNorm⟩ := by
  have hsg_eq : radon2D s_g θ.1 =
      fun t ↦ deriv (g.slice θ) t * radon2D s θ.1 (g.slice θ t) := funext (hsg θ)
  rw [rscdtTransform_apply, rscdtTransform_apply, hsg_eq]
  exact scdtTransform_comp_diffeo (g.slice θ) (hr_pos θ.1 θ.2)
    (integrable_radon2D hr_int θ.1) (integrable_radon2D hs_int θ.1) (hpos θ) (hneg θ)

/-- Radon slice identity for a 2D translated image `s₁(x₁, x₂) = s(x₁ - x₀, x₂ - y₀)` in terms
of `translationAngleFamily x₀ y₀`: `g^θ(t) = t - x₀ cos θ - y₀ sin θ`. -/
theorem radon2D_translate_eq_translationAngleFamily (s : ℝ × ℝ → ℝ) (x₀ y₀ : ℝ)
    (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ) :
    radon2D (fun xy : ℝ × ℝ ↦ s (xy.1 - x₀, xy.2 - y₀)) θ.1 t =
      deriv ((translationAngleFamily x₀ y₀).slice θ) t *
        radon2D s θ.1 ((translationAngleFamily x₀ y₀).slice θ t) := by
  have hrad := MeasureTheory.planarRadonTransform_translate s x₀ y₀ θ.1 t
  have hder : deriv ((translationAngleFamily x₀ y₀).slice θ) t = 1 := by
    have hfun : ((translationAngleFamily x₀ y₀).slice θ : ℝ → ℝ) =
        fun u ↦ u - (x₀ * Real.cos θ.1 + y₀ * Real.sin θ.1) := funext fun u ↦ by
      rw [translationAngleFamily_apply]; ring
    rw [hfun, deriv_sub_const, deriv_id'']
  rw [hder, one_mul, translationAngleFamily_apply, radon2D_apply, radon2D_apply]
  exact hrad

/-- Unconditional piecewise Corollary 3.3 (`main.tex:660–668`): for `s₁(x₁, x₂) = s(x₁ - x₀,
x₂ - y₀)` and `g^θ(t) = t - x₀ cos θ - y₀ sin θ`, the Jordan slice norms are invariant and each
non-trivial Jordan CDT shifts by `+ x₀ cos θ + y₀ sin θ`, while zero-mass Jordan components remain
`0`. -/
theorem rscdtTransform_translate_piecewise {r s : ℝ × ℝ → ℝ} (x₀ y₀ : ℝ)
    (hr_pos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t : ℝ, 0 < radon2D r θ t)
    (hr_int : Integrable r volume) (hs_int : Integrable s volume)
    (θ : Set.Icc (0 : ℝ) Real.pi) :
    let s₁ : ℝ × ℝ → ℝ := fun xy ↦ s (xy.1 - x₀, xy.2 - y₀)
    (rscdtTransform r s₁ θ).posNorm = (rscdtTransform r s θ).posNorm ∧
    (rscdtTransform r s₁ θ).negNorm = (rscdtTransform r s θ).negNorm ∧
    (∀ t, (rscdtTransform r s₁ θ).posCdt t =
      if 0 < (rscdtTransform r s θ).posNorm
      then (rscdtTransform r s θ).posCdt t + x₀ * Real.cos θ.1 + y₀ * Real.sin θ.1 else 0) ∧
    (∀ t, (rscdtTransform r s₁ θ).negCdt t =
      if 0 < (rscdtTransform r s θ).negNorm
      then (rscdtTransform r s θ).negCdt t + x₀ * Real.cos θ.1 + y₀ * Real.sin θ.1 else 0) := by
  have hpiece := rscdtTransform_comp_diffeo_piecewise (translationAngleFamily x₀ y₀)
    hr_pos hr_int hs_int (radon2D_translate_eq_translationAngleFamily s x₀ y₀) θ
  simpa only [translationAngleFamily_symm_apply] using hpiece

/-- Repaired Corollary 3.3 (`main.tex:660–668`): for `s₁(x₁, x₂) = s(x₁ - x₀, x₂ - y₀)` and
`g^θ(t) = t - x₀ cos θ - y₀ sin θ`, the verbatim RSCDT translation formula holds whenever both
Jordan parts of `radon2D s θ` are non-trivial or `x₀ cos θ + y₀ sin θ = 0`. -/
theorem rscdtTransform_translate {r s : ℝ × ℝ → ℝ} (x₀ y₀ : ℝ)
    (hr_pos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t : ℝ, 0 < radon2D r θ t)
    (hr_int : Integrable r volume) (hs_int : Integrable s volume)
    (hpos : ∀ θ : Set.Icc (0 : ℝ) Real.pi,
      0 < ∫ u : ℝ, posPart (radon2D s θ.1) u ∨ x₀ * Real.cos θ.1 + y₀ * Real.sin θ.1 = 0)
    (hneg : ∀ θ : Set.Icc (0 : ℝ) Real.pi,
      0 < ∫ u : ℝ, negPart (radon2D s θ.1) u ∨ x₀ * Real.cos θ.1 + y₀ * Real.sin θ.1 = 0)
    (θ : Set.Icc (0 : ℝ) Real.pi) :
    let s₁ : ℝ × ℝ → ℝ := fun xy ↦ s (xy.1 - x₀, xy.2 - y₀)
    rscdtTransform r s₁ θ =
      ⟨fun t ↦ (rscdtTransform r s θ).posCdt t + x₀ * Real.cos θ.1 + y₀ * Real.sin θ.1,
       (rscdtTransform r s θ).posNorm,
       fun t ↦ (rscdtTransform r s θ).negCdt t + x₀ * Real.cos θ.1 + y₀ * Real.sin θ.1,
       (rscdtTransform r s θ).negNorm⟩ := by
  have hcomp := rscdtTransform_comp_diffeo (translationAngleFamily x₀ y₀) hr_pos hr_int hs_int
    (radon2D_translate_eq_translationAngleFamily s x₀ y₀)
    (fun φ ↦ by
      rcases hpos φ with hp | hz
      · exact Or.inl hp
      · right
        rw [translationAngleFamily_apply]
        linarith)
    (fun φ ↦ by
      rcases hneg φ with hn | hz
      · exact Or.inl hn
      · right
        rw [translationAngleFamily_apply]
        linarith)
    θ
  simpa only [translationAngleFamily_symm_apply] using hcomp

/-- **Erratum 1 counterexample for Corollary 3.3 (`main.tex:660–668`)**:
for the normalized positive Gaussian `s(x, y) = r(x, y) = π⁻¹ exp(-(x^2 + y^2)) ∈ L¹(ℝ²) ∩ L²(ℝ²)`
(`∫ r = ∫ s = 1`, `s > 0`, hence `(radon2D s θ)⁻ = 0`) and translation `(x₀, y₀) = (1, 0)` with
`g^θ(t) = t - cos θ`, at angle `θ = 0` we have `((s₁)⁻)⋆(0, 0) = 0`, whereas
`(g^0)⁻¹(((s)⁻)⋆(0, 0)) = 0 + 1 = 1 ≠ 0`. -/
theorem erratum1_rscdt_translate_counterexample :
    ∃ (r s : ℝ × ℝ → ℝ) (x₀ y₀ : ℝ) (θ : Set.Icc (0 : ℝ) Real.pi),
      Integrable r volume ∧ (∀ xy, 0 < r xy) ∧ (∫ xy : ℝ × ℝ, r xy = 1) ∧ MemLp r 2 volume ∧
      Integrable s volume ∧ (∀ xy, 0 < s xy) ∧ (∫ xy : ℝ × ℝ, s xy = 1) ∧ MemLp s 2 volume ∧
      (rscdtTransform r (fun xy ↦ s (xy.1 - x₀, xy.2 - y₀)) θ).negCdt 0 ≠
        ((translationAngleFamily x₀ y₀).slice θ).symm ((rscdtTransform r s θ).negCdt 0) := by
  obtain ⟨hr_pos, hr_int, hr_one, hr_l2, _, _, hr_sl_pos⟩ := normalizedPlanarGaussian_props
  let r : ℝ × ℝ → ℝ := fun xy ↦ Real.pi⁻¹ * planarGaussian 1 xy
  let θ0 : Set.Icc (0 : ℝ) Real.pi := ⟨0, ⟨le_rfl, Real.pi_pos.le⟩⟩
  refine ⟨r, r, 1, 0, θ0, hr_int, hr_pos, hr_one, hr_l2, hr_int, hr_pos, hr_one, hr_l2, ?_⟩
  let s₁ : ℝ × ℝ → ℝ := fun xy ↦ r (xy.1 - 1, xy.2 - 0)
  have hrad_nn : ∀ t : ℝ, 0 ≤ radon2D r θ0.1 t := fun t ↦
    radon2D_nonneg (fun xy ↦ (hr_pos xy).le) θ0.1 t
  have hrad1_nn : ∀ t : ℝ, 0 ≤ radon2D s₁ θ0.1 t := fun t ↦
    radon2D_nonneg (fun xy ↦ (hr_pos (xy.1 - 1, xy.2 - 0)).le) θ0.1 t
  have h1 : (rscdtTransform r s₁ θ0).negCdt 0 = 0 := by
    rw [rscdtTransform_negCdt, negPart_eq_zero hrad1_nn,
      cdt1D_zero_left (hr_sl_pos θ0.1) (integrable_radon2D hr_int θ0.1)]
  have h2 : (rscdtTransform r r θ0).negCdt 0 = 0 := by
    rw [rscdtTransform_negCdt, negPart_eq_zero hrad_nn,
      cdt1D_zero_left (hr_sl_pos θ0.1) (integrable_radon2D hr_int θ0.1)]
  rw [h1, h2, translationAngleFamily_symm_apply]
  change (0 : ℝ) ≠ 0 + 1 * Real.cos 0 + 0 * Real.sin 0
  simp

end CompositionAndTranslation

section Convexification

/-- Generative image class `S_{φ, H_R}` (`main.tex:693–694`):
images `s ∈ L¹(ℝ²)` whose Radon transform equals `(g^θ)' * (radon2D φ θ) ∘ g^θ` for some
`g ∈ H_R`. -/
@[nolint defsWithUnderscore]
def rscdtClassImage (φ : ℝ × ℝ → ℝ) (H : Set AngleDiffeoFamily) : Set (ℝ × ℝ → ℝ) :=
  {s | Integrable s volume ∧
    ∃ g ∈ H, ∀ (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ),
      radon2D s θ.1 t = deriv (g.slice θ) t * radon2D φ θ.1 (g.slice θ t)}

/-- Membership characterization for `rscdtClassImage`. -/
theorem mem_rscdtClassImage_iff (φ : ℝ × ℝ → ℝ) (H : Set AngleDiffeoFamily) (s : ℝ × ℝ → ℝ) :
    s ∈ rscdtClassImage φ H ↔
      Integrable s volume ∧
        ∃ g ∈ H, ∀ (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ),
          radon2D s θ.1 t = deriv (g.slice θ) t * radon2D φ θ.1 (g.slice θ t) := by rfl

/-- Convexification Property (Proposition 3.4, `main.tex:691–698`, Appendix A.3):
for any `AngleDiffeoFamily` subset `H` whose image in `AngleBijectionFamily` has convex inverse
image `(H_R)⁻¹` and whose members realize transported sinograms of `φ`,
`rscdtTransform r '' rscdtClassImage φ H` is convex (unconditionally covering zero-mass Jordan
slices without extra `g^θ(0) = 0` assumptions). -/
theorem rscdtImage_convex_of_inv_convex {r φ : ℝ × ℝ → ℝ} (H : Set AngleDiffeoFamily)
    (hr_pos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t : ℝ, 0 < radon2D r θ t)
    (hr_int : Integrable r volume) (hφ_int : Integrable φ volume)
    (hinv_conv : IsConvexAngleSet (Inv.inv '' (AngleDiffeoFamily.toBijectionFamily '' H)))
    (hrange : ∀ g ∈ H, ∃ s : ℝ × ℝ → ℝ, Integrable s volume ∧
      ∀ (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ),
        radon2D s θ.1 t = deriv (g.slice θ) t * radon2D φ θ.1 (g.slice θ t)) :
    Convex ℝ (rscdtTransform r '' rscdtClassImage φ H) := by
  rintro _ ⟨s₁, ⟨_, g₁, hg₁, hsg₁⟩, rfl⟩ _ ⟨s₂, ⟨_, g₂, hg₂, hsg₂⟩, rfl⟩
    lam b h0 hb hsum
  have h1 : lam ≤ 1 := by linarith
  have hb_eq : b = 1 - lam := by linarith
  subst hb_eq
  have hg₁_inv : g₁.toBijectionFamily⁻¹ ∈
      Inv.inv '' (AngleDiffeoFamily.toBijectionFamily '' H) :=
    ⟨g₁.toBijectionFamily, ⟨g₁, hg₁, rfl⟩, rfl⟩
  have hg₂_inv : g₂.toBijectionFamily⁻¹ ∈
      Inv.inv '' (AngleDiffeoFamily.toBijectionFamily '' H) :=
    ⟨g₂.toBijectionFamily, ⟨g₂, hg₂, rfl⟩, rfl⟩
  rw [isConvexAngleSet_def] at hinv_conv
  rcases hinv_conv _ _ hg₁_inv hg₂_inv h0 h1 with ⟨p, ⟨g₃, hg₃_mem, rfl⟩, hp_eq⟩
  have hcb_eq : ∀ (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ),
      (g₃.slice θ).symm t = lam * (g₁.slice θ).symm t + (1 - lam) * (g₂.slice θ).symm t := by
    intro θ t
    have hslice := congrArg (fun q : AngleBijectionFamily ↦ q.slice θ t) hp_eq
    simp only [AngleBijectionFamily.inv_slice, IncreasingBijection1D.inv_eq_symm,
      AngleDiffeoFamily.toBijectionFamily_slice, IncreasingDiffeo1D.toBijection_symm_apply,
      AngleBijectionFamily.convexComb_slice, IncreasingBijection1D.convexComb_apply] at hslice
    exact hslice
  obtain ⟨s₃, hs₃_int, hsg₃⟩ := hrange g₃ hg₃_mem
  refine ⟨s₃, ⟨hs₃_int, g₃, hg₃_mem, hsg₃⟩, ?_⟩
  have hp1 := fun θ ↦ rscdtTransform_comp_diffeo_piecewise g₁ hr_pos hr_int hφ_int hsg₁ θ
  have hp2 := fun θ ↦ rscdtTransform_comp_diffeo_piecewise g₂ hr_pos hr_int hφ_int hsg₂ θ
  have hp3 := fun θ ↦ rscdtTransform_comp_diffeo_piecewise g₃ hr_pos hr_int hφ_int hsg₃ θ
  ext θ t
  · obtain ⟨_, _, hpos1, _⟩ := hp1 θ
    obtain ⟨_, _, hpos2, _⟩ := hp2 θ
    obtain ⟨_, _, hpos3, _⟩ := hp3 θ
    simp only [Pi.add_apply, Pi.smul_apply, ScdtTransform.add_posCdt, ScdtTransform.smul_posCdt]
    rw [hpos1 t, hpos2 t, hpos3 t]
    split_ifs with hpos_mass
    · exact hcb_eq θ ((rscdtTransform r φ θ).posCdt t)
    · ring
  · obtain ⟨hpn1, _⟩ := hp1 θ
    obtain ⟨hpn2, _⟩ := hp2 θ
    obtain ⟨hpn3, _⟩ := hp3 θ
    simp only [Pi.add_apply, Pi.smul_apply, ScdtTransform.add_posNorm, ScdtTransform.smul_posNorm]
    rw [hpn1, hpn2, hpn3]
    ring
  · obtain ⟨_, _, _, hneg1⟩ := hp1 θ
    obtain ⟨_, _, _, hneg2⟩ := hp2 θ
    obtain ⟨_, _, _, hneg3⟩ := hp3 θ
    simp only [Pi.add_apply, Pi.smul_apply, ScdtTransform.add_negCdt, ScdtTransform.smul_negCdt]
    rw [hneg1 t, hneg2 t, hneg3 t]
    split_ifs with hneg_mass
    · exact hcb_eq θ ((rscdtTransform r φ θ).negCdt t)
    · ring
  · obtain ⟨_, hnn1, _⟩ := hp1 θ
    obtain ⟨_, hnn2, _⟩ := hp2 θ
    obtain ⟨_, hnn3, _⟩ := hp3 θ
    simp only [Pi.add_apply, Pi.smul_apply, ScdtTransform.add_negNorm, ScdtTransform.smul_negNorm]
    rw [hnn1, hnn2, hnn3]
    ring

/-- Corollary 3.5 (`main.tex:704–712`): for any `ConvexSubgroup` `H_R` of `AngleBijectionFamily`
(so `(H_R)⁻¹ = H_R` is convex by `H_R.inv_isConvex`), the RSCDT image of `rscdtClassImage φ H` is
convex for any lift `H ⊆ AngleDiffeoFamily` realizing `H_R` whose elements preserve the Radon
range. -/
theorem rscdtImage_convex_of_convexSubgroup {r φ : ℝ × ℝ → ℝ} (H_R : ConvexSubgroup)
    (H : Set AngleDiffeoFamily)
    (hH : AngleDiffeoFamily.toBijectionFamily '' H = (H_R : Set AngleBijectionFamily))
    (hr_pos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t : ℝ, 0 < radon2D r θ t)
    (hr_int : Integrable r volume) (hφ_int : Integrable φ volume)
    (hrange : ∀ g ∈ H, ∃ s : ℝ × ℝ → ℝ, Integrable s volume ∧
      ∀ (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ),
        radon2D s θ.1 t = deriv (g.slice θ) t * radon2D φ θ.1 (g.slice θ t)) :
    Convex ℝ (rscdtTransform r '' rscdtClassImage φ H) := by
  have hinv_conv : IsConvexAngleSet (Inv.inv '' (AngleDiffeoFamily.toBijectionFamily '' H)) := by
    rw [hH]
    exact H_R.inv_isConvex
  exact rscdtImage_convex_of_inv_convex H hr_pos hr_int hφ_int hinv_conv hrange

/-- Integrability of `a^2 * φ(a * x + b₁, a * y + b₂)` for `a > 0` and `φ ∈ L¹(ℝ × ℝ)`. -/
theorem integrable_affine2D {a : ℝ} (ha : 0 < a) (b₁ b₂ : ℝ) {φ : ℝ × ℝ → ℝ}
    (hφ : Integrable φ volume) :
    Integrable (fun xy : ℝ × ℝ ↦ a ^ 2 * φ (a * xy.1 + b₁, a * xy.2 + b₂)) volume := by
  let ψ : ℝ × ℝ → ℝ := fun xy ↦ φ (xy.1 + b₁, xy.2 + b₂)
  have hmp_add : MeasurePreserving (fun xy : ℝ × ℝ ↦ (xy.1 + b₁, xy.2 + b₂)) volume volume :=
    (measurePreserving_add_right volume b₁).prod (measurePreserving_add_right volume b₂)
  have hψ : Integrable ψ volume :=
    (hmp_add.integrable_comp_emb
      (Homeomorph.addRight (b₁, b₂)).measurableEmbedding).mpr hφ
  have hψ_prod := (integrable_prod_iff hψ.1).mp hψ
  have haesm : AEStronglyMeasurable (fun xy : ℝ × ℝ ↦ ψ (a * xy.1, a * xy.2))
      (volume.prod volume) := by
    have hq1 : QuasiMeasurePreserving (fun x : ℝ ↦ a * x) volume volume :=
      Measure.quasiMeasurePreserving_smul (μ := volume) ha.ne'
    exact hψ.1.comp_quasiMeasurePreserving (hq1.prodMap hq1)
  have hψ_a : Integrable (fun xy : ℝ × ℝ ↦ ψ (a * xy.1, a * xy.2)) (volume.prod volume) := by
    rw [integrable_prod_iff haesm]
    refine ⟨?_, ?_⟩
    · have hq1 : QuasiMeasurePreserving (fun x : ℝ ↦ a * x) volume volume :=
        Measure.quasiMeasurePreserving_smul (μ := volume) ha.ne'
      filter_upwards [hq1.ae hψ_prod.1] with x hx
      exact (integrable_comp_mul_left_iff (fun y ↦ ψ (a * x, y)) ha.ne').mpr hx
    · have hcol : Integrable (fun x : ℝ ↦ ∫ y : ℝ, ‖ψ (x, y)‖) volume := hψ_prod.2
      have hcol_a : Integrable (fun x : ℝ ↦ ∫ y : ℝ, ‖ψ (a * x, y)‖) volume :=
        (integrable_comp_mul_left_iff (fun x ↦ ∫ y : ℝ, ‖ψ (x, y)‖) ha.ne').mpr hcol
      refine (hcol_a.const_mul |a⁻¹|).congr (Eventually.of_forall fun x ↦ ?_)
      simp_rw [Measure.integral_comp_mul_left (fun y ↦ ‖ψ (a * x, y)‖) a, smul_eq_mul]
  exact (hψ_a.const_mul (a ^ 2)).congr (Eventually.of_forall fun xy ↦ rfl)

/-- Concrete instantiation of Corollary 3.5 for the 2D translation-and-scaling subgroup
`affineConvexSubgroup`: the set of RSCDTs of all `L¹`-integrable isotropic scalings and
translations `a^2 φ(a x + b₁, a y + b₂)` (`a > 0`, `b₁, b₂ ∈ ℝ`) is convex in
`RscdtTransform` without any Radon-range or positivity oracle. -/
theorem rscdtImage_convex_affine {r φ : ℝ × ℝ → ℝ}
    (hr_pos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t : ℝ, 0 < radon2D r θ t)
    (hr_int : Integrable r volume) (hφ_int : Integrable φ volume) :
    Convex ℝ (rscdtTransform r ''
      {s | ∃ (a b₁ b₂ : ℝ), 0 < a ∧
        s = fun xy : ℝ × ℝ ↦ a ^ 2 * φ (a * xy.1 + b₁, a * xy.2 + b₂)}) := by
  rintro _ ⟨s₁, ⟨a₁, b₁₁, b₁₂, ha₁, rfl⟩, rfl⟩ _ ⟨s₂, ⟨a₂, b₂₁, b₂₂, ha₂, rfl⟩, rfl⟩
    lam b h0 hb hsum
  have h1 : lam ≤ 1 := by linarith
  have hb_eq : b = 1 - lam := by linarith
  subst hb_eq
  have hmem1 : ((affineAngleFamily a₁ b₁₁ b₁₂ ha₁).toBijectionFamily)⁻¹ ∈
      affineConvexSubgroup :=
    affineConvexSubgroup.toSubgroup.inv_mem ((mem_affineConvexSubgroup_iff _).mpr
      ⟨a₁, b₁₁, b₁₂, ha₁, rfl⟩)
  have hmem2 : ((affineAngleFamily a₂ b₂₁ b₂₂ ha₂).toBijectionFamily)⁻¹ ∈
      affineConvexSubgroup :=
    affineConvexSubgroup.toSubgroup.inv_mem ((mem_affineConvexSubgroup_iff _).mpr
      ⟨a₂, b₂₁, b₂₂, ha₂, rfl⟩)
  have hcb : AngleBijectionFamily.convexComb lam h0 h1
      ((affineAngleFamily a₁ b₁₁ b₁₂ ha₁).toBijectionFamily)⁻¹
      ((affineAngleFamily a₂ b₂₁ b₂₂ ha₂).toBijectionFamily)⁻¹ ∈ affineConvexSubgroup :=
    affineConvexSubgroup.convexComb_mem hmem1 hmem2 h0 h1
  have hinv_cb : (AngleBijectionFamily.convexComb lam h0 h1
      ((affineAngleFamily a₁ b₁₁ b₁₂ ha₁).toBijectionFamily)⁻¹
      ((affineAngleFamily a₂ b₂₁ b₂₂ ha₂).toBijectionFamily)⁻¹)⁻¹ ∈ affineConvexSubgroup :=
    affineConvexSubgroup.toSubgroup.inv_mem hcb
  rw [mem_affineConvexSubgroup_iff] at hinv_cb
  rcases hinv_cb with ⟨a₃, b₃₁, b₃₂, ha₃, hinv_eq⟩
  let g₁ := affineAngleFamily a₁ b₁₁ b₁₂ ha₁
  let g₂ := affineAngleFamily a₂ b₂₁ b₂₂ ha₂
  let g₃ := affineAngleFamily a₃ b₃₁ b₃₂ ha₃
  let s₃ : ℝ × ℝ → ℝ := fun xy ↦ a₃ ^ 2 * φ (a₃ * xy.1 + b₃₁, a₃ * xy.2 + b₃₂)
  have hcb_eq : ∀ (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ),
      (g₃.slice θ).symm t = lam * (g₁.slice θ).symm t + (1 - lam) * (g₂.slice θ).symm t := by
    intro θ t
    have hsymm := congrArg (fun p : AngleBijectionFamily ↦ (p⁻¹).slice θ t) hinv_eq
    simp only [inv_inv, AngleBijectionFamily.inv_slice, IncreasingBijection1D.inv_eq_symm,
      AngleDiffeoFamily.toBijectionFamily_slice, IncreasingDiffeo1D.toBijection_symm_apply,
      AngleBijectionFamily.convexComb_slice, IncreasingBijection1D.convexComb_apply] at hsymm
    exact hsymm.symm
  have hp1 := fun θ ↦ rscdtTransform_comp_diffeo_piecewise g₁ hr_pos hr_int hφ_int
    (radon2D_comp_affineAngleFamily ha₁ b₁₁ b₁₂ φ) θ
  have hp2 := fun θ ↦ rscdtTransform_comp_diffeo_piecewise g₂ hr_pos hr_int hφ_int
    (radon2D_comp_affineAngleFamily ha₂ b₂₁ b₂₂ φ) θ
  have hp3 := fun θ ↦ rscdtTransform_comp_diffeo_piecewise g₃ hr_pos hr_int hφ_int
    (radon2D_comp_affineAngleFamily ha₃ b₃₁ b₃₂ φ) θ
  refine ⟨s₃, ⟨a₃, b₃₁, b₃₂, ha₃, rfl⟩, ?_⟩
  ext θ t
  · obtain ⟨_, _, hpos1, _⟩ := hp1 θ
    obtain ⟨_, _, hpos2, _⟩ := hp2 θ
    obtain ⟨_, _, hpos3, _⟩ := hp3 θ
    simp only [Pi.add_apply, Pi.smul_apply, ScdtTransform.add_posCdt, ScdtTransform.smul_posCdt]
    rw [hpos1 t, hpos2 t, hpos3 t]
    split_ifs with hpos_mass
    · exact hcb_eq θ ((rscdtTransform r φ θ).posCdt t)
    · ring
  · obtain ⟨hpn1, _⟩ := hp1 θ
    obtain ⟨hpn2, _⟩ := hp2 θ
    obtain ⟨hpn3, _⟩ := hp3 θ
    simp only [Pi.add_apply, Pi.smul_apply, ScdtTransform.add_posNorm, ScdtTransform.smul_posNorm]
    rw [hpn1, hpn2, hpn3]
    ring
  · obtain ⟨_, _, _, hneg1⟩ := hp1 θ
    obtain ⟨_, _, _, hneg2⟩ := hp2 θ
    obtain ⟨_, _, _, hneg3⟩ := hp3 θ
    simp only [Pi.add_apply, Pi.smul_apply, ScdtTransform.add_negCdt, ScdtTransform.smul_negCdt]
    rw [hneg1 t, hneg2 t, hneg3 t]
    split_ifs with hneg_mass
    · exact hcb_eq θ ((rscdtTransform r φ θ).negCdt t)
    · ring
  · obtain ⟨_, hnn1, _⟩ := hp1 θ
    obtain ⟨_, hnn2, _⟩ := hp2 θ
    obtain ⟨_, hnn3, _⟩ := hp3 θ
    simp only [Pi.add_apply, Pi.smul_apply, ScdtTransform.add_negNorm, ScdtTransform.smul_negNorm]
    rw [hnn1, hnn2, hnn3]
    ring

end Convexification

end Papers.arxiv_2307_15339
