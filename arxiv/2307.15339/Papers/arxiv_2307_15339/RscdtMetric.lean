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

public import Papers.arxiv_2307_15339.RscdtHilbert

import PaperLib.Analysis.RadonTransform.AttenuatedSlice
import PaperLib.Analysis.RadonTransform.RigidLine
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Signed Sliced-Wasserstein Metric and RSCDT Isometry

This module formalizes Section 3.2 (Definition 3.6, Proposition 3.7)
and Appendix A.4 (`main.tex:1220–1274`) of `arXiv:2307.15339v1` under
standard Lean axioms:

1. **Signed Sliced-Wasserstein Distance**: `signedSlicedWassersteinDistSq` and
   `signedSlicedWassersteinDist` (`D`, Definition 3.6), together with the decomposed `D_{W^2}`
   form over positive and negative Radon slice parts (`signedSlicedWassersteinDist_sq_eq_parts`).
2. **RSCDT Isometry (Proposition 3.7, eqs. (3.6)–(3.7))**:
   `signedSlicedWassersteinDist_sq_eq_integral` (eq. (3.6)),
   `signedSlicedWassersteinDist_sq_eq_weighted_integral` (corrected display `main.tex:757–761`), and
   `signedSlicedWassersteinDist_eq_norm_sub`.
3. **Metric Axioms (Appendix A.4)**: nonnegativity, symmetry (`signedSlicedWassersteinDist_symm`),
   triangle inequality (`signedSlicedWassersteinDist_triangle`), and definiteness up to a.e.
   equality (`signedSlicedWassersteinDist_eq_zero_iff`).

## Main declarations

- `Papers.«arxiv-2307.15339».signedSlicedWassersteinDistSq`,
  `Papers.«arxiv-2307.15339».signedSlicedWassersteinDist`,
  `Papers.«arxiv-2307.15339».signedSlicedWassersteinDist_sq_eq_parts`,
  `Papers.«arxiv-2307.15339».signedSlicedWassersteinDist_sq_eq_integral`,
  `Papers.«arxiv-2307.15339».signedSlicedWassersteinDist_sq_eq_weighted_integral`
- `Papers.«arxiv-2307.15339».signedSlicedWassersteinDist_eq_norm_sub`,
  `Papers.«arxiv-2307.15339».signedSlicedWassersteinDist_triangle`,
  `Papers.«arxiv-2307.15339».signedSlicedWassersteinDist_eq_zero_iff`

## Source correspondence

- `arXiv:2307.15339v1`, Section 3 (`main.tex:721–783`, Definition 3.6 and Proposition 3.7) and
  Appendix A.4 (`main.tex:1220–1275`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2307_15339

section SignedSlicedWassersteinMetric

/-- Squared Signed Sliced-Wasserstein distance (Definition 3.6, `main.tex:721–732`):
`D^2(s₁, s₂) = ∫_0^π D_S^2(radon2D s₁ θ, radon2D s₂ θ) dθ`. -/
@[nolint defsWithUnderscore]
noncomputable def signedSlicedWassersteinDistSq (s₁ s₂ : ℝ × ℝ → ℝ) : ℝ :=
  ∫ θ in Set.Icc (0 : ℝ) Real.pi,
    signedWassersteinDistSq (radon2D s₁ θ) (radon2D s₂ θ)

/-- Definitional unfolding of `signedSlicedWassersteinDistSq`. -/
theorem signedSlicedWassersteinDistSq_def (s₁ s₂ : ℝ × ℝ → ℝ) :
    signedSlicedWassersteinDistSq s₁ s₂ =
      ∫ θ in Set.Icc (0 : ℝ) Real.pi,
        signedWassersteinDistSq (radon2D s₁ θ) (radon2D s₂ θ) := by rfl

/-- Signed Sliced-Wasserstein distance `D(s₁, s₂)` between two planar images
(Definition 3.6, `main.tex:724–731`). -/
@[nolint defsWithUnderscore]
noncomputable def signedSlicedWassersteinDist (s₁ s₂ : ℝ × ℝ → ℝ) : ℝ :=
  Real.sqrt (signedSlicedWassersteinDistSq s₁ s₂)

/-- Definitional unfolding of `signedSlicedWassersteinDist`. -/
theorem signedSlicedWassersteinDist_def (s₁ s₂ : ℝ × ℝ → ℝ) :
    signedSlicedWassersteinDist s₁ s₂ = Real.sqrt (signedSlicedWassersteinDistSq s₁ s₂) := by rfl

/-- Nonnegativity of `signedSlicedWassersteinDistSq s₁ s₂`. -/
theorem signedSlicedWassersteinDistSq_nonneg (s₁ s₂ : ℝ × ℝ → ℝ) :
    0 ≤ signedSlicedWassersteinDistSq s₁ s₂ :=
  setIntegral_nonneg measurableSet_Icc fun _ _ ↦ signedWassersteinDistSq_nonneg _ _

/-- Nonnegativity of `signedSlicedWassersteinDist s₁ s₂`. -/
theorem signedSlicedWassersteinDist_nonneg (s₁ s₂ : ℝ × ℝ → ℝ) :
    0 ≤ signedSlicedWassersteinDist s₁ s₂ :=
  Real.sqrt_nonneg _

/-- Squared identity: `signedSlicedWassersteinDist s₁ s₂ ^ 2` equals the squared integral. -/
theorem sq_signedSlicedWassersteinDist (s₁ s₂ : ℝ × ℝ → ℝ) :
    signedSlicedWassersteinDist s₁ s₂ ^ 2 = signedSlicedWassersteinDistSq s₁ s₂ :=
  Real.sq_sqrt (signedSlicedWassersteinDistSq_nonneg s₁ s₂)

/-- Positive-negative Jordan split identity (Definition 3.6, second display at `main.tex:727–730`):
`D^2(s₁, s₂) = ∫_0^π D_{W^2}^2((s₁^~)^+, (s₂^~)^+) + ∫_0^π D_{W^2}^2((s₁^~)^-, (s₂^~)^-)`. -/
theorem signedSlicedWassersteinDist_sq_eq_parts {s₁ s₂ : ℝ × ℝ → ℝ}
    (hpos : IntegrableOn (fun θ ↦ unsignedWassersteinSq
      (posPart (radon2D s₁ θ)) (posPart (radon2D s₂ θ))) (Set.Icc 0 Real.pi))
    (hneg : IntegrableOn (fun θ ↦ unsignedWassersteinSq
      (negPart (radon2D s₁ θ)) (negPart (radon2D s₂ θ))) (Set.Icc 0 Real.pi)) :
    signedSlicedWassersteinDist s₁ s₂ ^ 2 =
      (∫ θ in Set.Icc (0 : ℝ) Real.pi,
        unsignedWassersteinSq (posPart (radon2D s₁ θ)) (posPart (radon2D s₂ θ))) +
      (∫ θ in Set.Icc (0 : ℝ) Real.pi,
        unsignedWassersteinSq (negPart (radon2D s₁ θ)) (negPart (radon2D s₂ θ))) := by
  rw [sq_signedSlicedWassersteinDist, signedSlicedWassersteinDistSq_def]
  simp only [signedWassersteinDistSq_def]
  exact integral_add hpos hneg

/-- Self-distance vanishes: `signedSlicedWassersteinDist s s = 0`. -/
@[simp]
theorem signedSlicedWassersteinDist_self (s : ℝ × ℝ → ℝ) :
    signedSlicedWassersteinDist s s = 0 := by
  rw [signedSlicedWassersteinDist_def, signedSlicedWassersteinDistSq_def]
  have hzero : (fun θ : ℝ ↦ signedWassersteinDistSq (radon2D s θ) (radon2D s θ)) = 0 := by
    ext θ
    rw [Pi.zero_apply, ← sq_signedWassersteinDist, signedWassersteinDist_self, zero_pow two_ne_zero]
  rw [hzero]
  simp

/-- Symmetry of `signedSlicedWassersteinDist` (Appendix A.4, `main.tex:1241`). -/
theorem signedSlicedWassersteinDist_symm (s₁ s₂ : ℝ × ℝ → ℝ) :
    signedSlicedWassersteinDist s₁ s₂ = signedSlicedWassersteinDist s₂ s₁ := by
  rw [signedSlicedWassersteinDist_def, signedSlicedWassersteinDist_def,
    signedSlicedWassersteinDistSq_def, signedSlicedWassersteinDistSq_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ ?_
  have h1 : signedWassersteinDist (radon2D s₁ θ) (radon2D s₂ θ) =
      signedWassersteinDist (radon2D s₂ θ) (radon2D s₁ θ) :=
    signedWassersteinDist_symm _ _
  rw [← sq_signedWassersteinDist (radon2D s₁ θ) (radon2D s₂ θ),
    ← sq_signedWassersteinDist (radon2D s₂ θ) (radon2D s₁ θ), h1]

/-- Slicewise integral isometry (Proposition 3.7, eq. (3.6), `main.tex:745–747`):
`D^2(s₁, s₂) = ∫_0^π (‖(s₁^+)^⋆ - (s₂^+)^⋆‖_{L²(μ_{r,θ})}^2 + (‖s₁^+‖_1 - ‖s₂^+‖_1)^2 +
‖(s₁^-)^⋆ - (s₂^-)^⋆‖_{L²(μ_{r,θ})}^2 + (‖s₁^-‖_1 - ‖s₂^-‖_1)^2) dθ`. -/
theorem signedSlicedWassersteinDist_sq_eq_integral {r s₁ s₂ : ℝ × ℝ → ℝ}
    (hr_nonneg : ∀ xy, 0 ≤ r xy) (hr_int : Integrable r volume) (hr_pos : 0 < ∫ xy, r xy)
    (hs₁_int : Integrable s₁ volume)
    (hs₁_mom : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      Integrable (fun t : ℝ ↦ |radon2D s₁ θ t| * t ^ 2) volume)
    (hs₂_int : Integrable s₂ volume)
    (hs₂_mom : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      Integrable (fun t : ℝ ↦ |radon2D s₂ θ t| * t ^ 2) volume) :
    signedSlicedWassersteinDist s₁ s₂ ^ 2 =
      ∫ θ in Set.Icc (0 : ℝ) Real.pi,
        (((∫ x : ℝ, ((scdtTransform (radon2D r θ) (radon2D s₁ θ)).posCdt x -
            (scdtTransform (radon2D r θ) (radon2D s₂ θ)).posCdt x) ^ 2
            ∂(normDensityMeasure (radon2D r θ))) +
          ((scdtTransform (radon2D r θ) (radon2D s₁ θ)).posNorm -
            (scdtTransform (radon2D r θ) (radon2D s₂ θ)).posNorm) ^ 2) +
         ((∫ x : ℝ, ((scdtTransform (radon2D r θ) (radon2D s₁ θ)).negCdt x -
            (scdtTransform (radon2D r θ) (radon2D s₂ θ)).negCdt x) ^ 2
            ∂(normDensityMeasure (radon2D r θ))) +
          ((scdtTransform (radon2D r θ) (radon2D s₁ θ)).negNorm -
            (scdtTransform (radon2D r θ) (radon2D s₂ θ)).negNorm) ^ 2)) := by
  rw [sq_signedSlicedWassersteinDist, signedSlicedWassersteinDistSq_def]
  refine setIntegral_congr_fun measurableSet_Icc fun θ hθ ↦ ?_
  have hr_sl_pos : 0 < ∫ u : ℝ, radon2D r θ u := by
    rw [radon2D_integral_eq hr_int θ]
    exact hr_pos
  have h1d := signedWassersteinDist_sq_eq_integral (fun t ↦ radon2D_nonneg hr_nonneg θ t)
    (integrable_radon2D hr_int θ) hr_sl_pos (integrable_radon2D hs₁_int θ) (hs₁_mom θ hθ)
    (integrable_radon2D hs₂_int θ) (hs₂_mom θ hθ)
  rw [← sq_signedWassersteinDist, h1d]

/-- Weighted Lebesgue integral form of Proposition 3.7 (`main.tex:754–761`) for a normalized
reference image `r` with `∫ xy, r xy = 1`: integrates against `radon2D r θ x` on every angle
slice `θ ∈ [0, π]`. -/
theorem signedSlicedWassersteinDist_sq_eq_weighted_integral {r s₁ s₂ : ℝ × ℝ → ℝ}
    (hr_nonneg : ∀ xy, 0 ≤ r xy) (hr_int : Integrable r volume) (hr_one : ∫ xy, r xy = 1)
    (hs₁_int : Integrable s₁ volume)
    (hs₁_mom : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      Integrable (fun t : ℝ ↦ |radon2D s₁ θ t| * t ^ 2) volume)
    (hs₂_int : Integrable s₂ volume)
    (hs₂_mom : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      Integrable (fun t : ℝ ↦ |radon2D s₂ θ t| * t ^ 2) volume) :
    signedSlicedWassersteinDist s₁ s₂ ^ 2 =
      ∫ θ in Set.Icc (0 : ℝ) Real.pi,
        (((∫ x : ℝ, ((scdtTransform (radon2D r θ) (radon2D s₁ θ)).posCdt x -
            (scdtTransform (radon2D r θ) (radon2D s₂ θ)).posCdt x) ^ 2 *
            radon2D r θ x) +
          ((scdtTransform (radon2D r θ) (radon2D s₁ θ)).posNorm -
            (scdtTransform (radon2D r θ) (radon2D s₂ θ)).posNorm) ^ 2) +
         ((∫ x : ℝ, ((scdtTransform (radon2D r θ) (radon2D s₁ θ)).negCdt x -
            (scdtTransform (radon2D r θ) (radon2D s₂ θ)).negCdt x) ^ 2 *
            radon2D r θ x) +
          ((scdtTransform (radon2D r θ) (radon2D s₁ θ)).negNorm -
            (scdtTransform (radon2D r θ) (radon2D s₂ θ)).negNorm) ^ 2)) := by
  have hr_pos : 0 < ∫ xy, r xy := hr_one.symm ▸ zero_lt_one
  rw [signedSlicedWassersteinDist_sq_eq_integral hr_nonneg hr_int hr_pos hs₁_int hs₁_mom
    hs₂_int hs₂_mom]
  refine setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ ?_
  have hr_sl_one : (∫ u : ℝ, radon2D r θ u) = 1 :=
    (radon2D_integral_eq hr_int θ).trans hr_one
  rw [integral_normDensityMeasure_eq_mul (fun t ↦ radon2D_nonneg hr_nonneg θ t)
    (integrable_radon2D hr_int θ) hr_sl_one,
    integral_normDensityMeasure_eq_mul (fun t ↦ radon2D_nonneg hr_nonneg θ t)
    (integrable_radon2D hr_int θ) hr_sl_one]

/-- Hilbert-space norm isometry for 2D RSCDT (Proposition 3.7, eq. (3.7), `main.tex:755–761`):
`D(s₁, s₂) = ‖toRscdtHilbert r s₁ - toRscdtHilbert r s₂‖`. -/
theorem signedSlicedWassersteinDist_eq_norm_sub {r s₁ s₂ : ℝ × ℝ → ℝ}
    (hr_nonneg : ∀ xy, 0 ≤ r xy) (hr_int : Integrable r volume) (hr_pos : 0 < ∫ xy, r xy)
    (hs₁ : HasFiniteSlicedEnergy s₁) (hs₂ : HasFiniteSlicedEnergy s₂) :
    signedSlicedWassersteinDist s₁ s₂ =
      ‖toRscdtHilbert r s₁ - toRscdtHilbert r s₂‖ := by
  have hs₁' := (hasFiniteSlicedEnergy_iff s₁).mp hs₁
  have hs₂' := (hasFiniteSlicedEnergy_iff s₂).mp hs₂
  have hm₁p := memLp_radonRef_posCdt hr_nonneg hr_int hr_pos hs₁
  have hm₂p := memLp_radonRef_posCdt hr_nonneg hr_int hr_pos hs₂
  have hm₁n := memLp_radonRef_negCdt hr_nonneg hr_int hr_pos hs₁
  have hm₂n := memLp_radonRef_negCdt hr_nonneg hr_int hr_pos hs₂
  have hma₁p := memLp_angle_posNorm hs₁'.1
  have hma₂p := memLp_angle_posNorm hs₂'.1
  have hma₁n := memLp_angle_negNorm hs₁'.1
  have hma₂n := memLp_angle_negNorm hs₂'.1
  have hnorm_radon_sq : ∀ {f₁ f₂ : ℝ × ℝ → ℝ} (hm₁ : MemLp f₁ 2 (radonRefMeasure r))
      (hm₂ : MemLp f₂ 2 (radonRefMeasure r)),
      ‖toRadonRefLp r f₁ - toRadonRefLp r f₂‖ ^ 2 =
        (∫⁻ p, ‖f₁ p - f₂ p‖ₑ ^ (2 : ℝ) ∂(radonRefMeasure r)).toReal := by
    intro f₁ f₂ hm₁ hm₂
    rw [toRadonRefLp_eq_toLp hm₁, toRadonRefLp_eq_toLp hm₂, ← real_inner_self_eq_norm_sq,
      L2.inner_def]
    have hsub := hm₁.sub hm₂
    have hsq_int : Integrable (fun p : ℝ × ℝ ↦ (f₁ p - f₂ p) ^ 2) (radonRefMeasure r) :=
      hsub.integrable_sq
    have h_ae : (fun p : ℝ × ℝ ↦
        inner ℝ ((hm₁.toLp f₁ - hm₂.toLp f₂) p) ((hm₁.toLp f₁ - hm₂.toLp f₂) p)) =ᵐ[
          radonRefMeasure r] fun p : ℝ × ℝ ↦ (f₁ p - f₂ p) ^ 2 := by
      filter_upwards [Lp.coeFn_sub (hm₁.toLp f₁) (hm₂.toLp f₂), hm₁.coeFn_toLp, hm₂.coeFn_toLp]
        with p hsub_p hp₁ hp₂
      rw [hsub_p, Pi.sub_apply, hp₁, hp₂, inner_self_eq_norm_sq_to_K, RCLike.ofReal_real_eq_id,
        id_eq, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae h_ae]
    have hl := ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)
    have h_eq_fn : (fun p : ℝ × ℝ ↦ ENNReal.ofReal ((f₁ p - f₂ p) ^ 2)) =
        fun p : ℝ × ℝ ↦ ‖f₁ p - f₂ p‖ₑ ^ (2 : ℝ) := by
      ext p
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    rw [h_eq_fn] at hl
    rw [← hl, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hnorm_ang_sq : ∀ {g₁ g₂ : ℝ → ℝ} (hm₁ : MemLp g₁ 2 angleMeasure)
      (hm₂ : MemLp g₂ 2 angleMeasure),
      ‖toAngleLp g₁ - toAngleLp g₂‖ ^ 2 =
        ∫ θ in Set.Icc (0 : ℝ) Real.pi, (g₁ θ - g₂ θ) ^ 2 := by
    intro g₁ g₂ hm₁ hm₂
    rw [toAngleLp_eq_toLp hm₁, toAngleLp_eq_toLp hm₂, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hm₁.toLp g₁) (hm₂.toLp g₂), hm₁.coeFn_toLp, hm₂.coeFn_toLp]
      with θ hsub_θ hθ₁ hθ₂
    rw [hsub_θ, Pi.sub_apply, hθ₁, hθ₂, inner_self_eq_norm_sq_to_K, RCLike.ofReal_real_eq_id,
      id_eq, Real.norm_eq_abs, sq_abs]
  have hpart_lint_eq : ∀ (isPos : Bool),
      let part₁ := fun θ ↦ if isPos then posPart (radon2D s₁ θ) else negPart (radon2D s₁ θ)
      let part₂ := fun θ ↦ if isPos then posPart (radon2D s₂ θ) else negPart (radon2D s₂ θ)
      (∫⁻ p : ℝ × ℝ, ‖cdt1D (part₁ p.1) (radon2D r p.1) p.2 -
          cdt1D (part₂ p.1) (radon2D r p.1) p.2‖ₑ ^ (2 : ℝ) ∂(radonRefMeasure r)).toReal =
        ∫ θ in Set.Icc (0 : ℝ) Real.pi,
          (TauCeti.wassersteinEDist 2
            (normDensityMeasure (part₁ θ)) (normDensityMeasure (part₂ θ))).toReal ^ 2 := by
    intro isPos part₁ part₂
    have haesm_diff : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ cdt1D (part₁ p.1) (radon2D r p.1) p.2 -
          cdt1D (part₂ p.1) (radon2D r p.1) p.2) (radonRefMeasure r) := by
      have hm1 := aestronglyMeasurable_cdt1D_slice_part hr_nonneg hr_int hr_pos hs₁'.1 isPos
      have hm2 := aestronglyMeasurable_cdt1D_slice_part hr_nonneg hr_int hr_pos hs₂'.1 isPos
      have hm1' : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ cdt1D (part₁ p.1) (radon2D r p.1) p.2) (radonRefMeasure r) :=
        hm1.congr (ae_of_all _ fun p ↦ by cases isPos <;> rfl)
      have hm2' : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ cdt1D (part₂ p.1) (radon2D r p.1) p.2) (radonRefMeasure r) :=
        hm2.congr (ae_of_all _ fun p ↦ by cases isPos <;> rfl)
      exact hm1'.sub hm2'
    have hF_meas : AEMeasurable
        (fun p : ℝ × ℝ ↦ ‖cdt1D (part₁ p.1) (radon2D r p.1) p.2 -
          cdt1D (part₂ p.1) (radon2D r p.1) p.2‖ₑ ^ (2 : ℝ)) (radonRefMeasure r) :=
      haesm_diff.aemeasurable.eNorm.pow_const 2
    rw [lintegral_radonRefMeasure_eq hr_int hr_pos hF_meas]
    have hslice_eq : ∀ θ : ℝ,
        (∫⁻ t : ℝ, ‖cdt1D (part₁ θ) (radon2D r θ) t -
            cdt1D (part₂ θ) (radon2D r θ) t‖ₑ ^ (2 : ℝ)
          ∂(normDensityMeasure (radon2D r θ))) =
          ENNReal.ofReal ((TauCeti.wassersteinEDist 2
            (normDensityMeasure (part₁ θ)) (normDensityMeasure (part₂ θ))).toReal ^ 2) := by
      intro θ
      have hr_sl_nn : ∀ t, 0 ≤ radon2D r θ t := fun t ↦ radon2D_nonneg hr_nonneg θ t
      have hr_sl_int : Integrable (radon2D r θ) volume := integrable_radon2D hr_int θ
      have hr_sl_pos : 0 < ∫ u : ℝ, radon2D r θ u := by
        rw [radon2D_integral_eq hr_int θ]; exact hr_pos
      have hp₁_nn : ∀ t, 0 ≤ part₁ θ t := fun t ↦ by
        cases isPos
        · exact negPart_nonneg _ _
        · exact posPart_nonneg _ _
      have hp₂_nn : ∀ t, 0 ≤ part₂ θ t := fun t ↦ by
        cases isPos
        · exact negPart_nonneg _ _
        · exact posPart_nonneg _ _
      have hp₁_int : Integrable (part₁ θ) volume := by
        cases isPos
        · exact integrable_negPart (integrable_radon2D hs₁'.1 θ)
        · exact integrable_posPart (integrable_radon2D hs₁'.1 θ)
      have hp₂_int : Integrable (part₂ θ) volume := by
        cases isPos
        · exact integrable_negPart (integrable_radon2D hs₂'.1 θ)
        · exact integrable_posPart (integrable_radon2D hs₂'.1 θ)
      obtain ⟨hmom_sl1, _⟩ := integrable_abs_radon2D_mul_sq hs₁'.1 hs₁'.2.1 θ
      obtain ⟨hmom_sl2, _⟩ := integrable_abs_radon2D_mul_sq hs₂'.1 hs₂'.2.1 θ
      have hmom1 : Integrable (fun t : ℝ ↦ part₁ θ t * t ^ 2) volume := by
        cases isPos
        · exact integrable_mul_sq_negPart (integrable_radon2D hs₁'.1 θ) hmom_sl1
        · exact integrable_mul_sq_posPart (integrable_radon2D hs₁'.1 θ) hmom_sl1
      have hmom2 : Integrable (fun t : ℝ ↦ part₂ θ t * t ^ 2) volume := by
        cases isPos
        · exact integrable_mul_sq_negPart (integrable_radon2D hs₂'.1 θ) hmom_sl2
        · exact integrable_mul_sq_posPart (integrable_radon2D hs₂'.1 θ) hmom_sl2
      rw [lintegral_enorm_sub_sq_cdt1D hp₁_nn hp₁_int hp₂_nn hp₂_int hr_sl_nn hr_sl_int hr_sl_pos]
      have hw_fin : TauCeti.wassersteinEDist 2
          (normDensityMeasure (part₁ θ)) (normDensityMeasure (part₂ θ)) ≠ ⊤ := by
        have hm1 := memLp_cdt1D_two hp₁_nn hp₁_int hmom1 hr_sl_nn hr_sl_int hr_sl_pos
        have hm2 := memLp_cdt1D_two hp₂_nn hp₂_int hmom2 hr_sl_nn hr_sl_int hr_sl_pos
        have hlt := (hm1.sub hm2).eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (hm1.sub hm2).aestronglyMeasurable] at hlt
        simp only [ENNReal.toReal_ofNat] at hlt
        have hsq := (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp hlt
        have hsub_eq : (fun x : ℝ ↦
            ‖(cdt1D (part₁ θ) (radon2D r θ) - cdt1D (part₂ θ) (radon2D r θ)) x‖ₑ ^ (2 : ℝ)) =
            fun x : ℝ ↦ ‖cdt1D (part₁ θ) (radon2D r θ) x -
              cdt1D (part₂ θ) (radon2D r θ) x‖ₑ ^ (2 : ℝ) := rfl
        rw [hsub_eq, lintegral_enorm_sub_sq_cdt1D hp₁_nn hp₁_int hp₂_nn hp₂_int
          hr_sl_nn hr_sl_int hr_sl_pos] at hsq
        exact ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2)).mp hsq).ne
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hw_fin,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    simp_rw [hslice_eq]
    have hm_sub : MemLp (fun p : ℝ × ℝ ↦ cdt1D (part₁ p.1) (radon2D r p.1) p.2 -
        cdt1D (part₂ p.1) (radon2D r p.1) p.2) 2 (radonRefMeasure r) := by
      cases isPos
      · exact hm₁n.sub hm₂n
      · exact hm₁p.sub hm₂p
    have hlt_top : (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ENNReal.ofReal ((TauCeti.wassersteinEDist 2
        (normDensityMeasure (part₁ θ)) (normDensityMeasure (part₂ θ))).toReal ^ 2)) < ⊤ := by
      have hlt := hm_sub.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hm_sub.aestronglyMeasurable] at hlt
      simp only [ENNReal.toReal_ofNat] at hlt
      have hsq := (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp hlt
      rw [lintegral_radonRefMeasure_eq hr_int hr_pos
        (hm_sub.aestronglyMeasurable.aemeasurable.eNorm.pow_const 2)] at hsq
      simp_rw [hslice_eq] at hsq
      exact hsq
    have hint_w : Integrable (fun θ : ℝ ↦ (TauCeti.wassersteinEDist 2
        (normDensityMeasure (part₁ θ)) (normDensityMeasure (part₂ θ))).toReal ^ 2)
        angleMeasure := by
      refine ⟨aestronglyMeasurable_slicedWasserstein_sq hs₁'.1 hs₁'.2.1 hs₂'.1 hs₂'.2.1 isPos, ?_⟩
      change (∫⁻ θ : ℝ, ‖(TauCeti.wassersteinEDist 2 (normDensityMeasure (part₁ θ))
        (normDensityMeasure (part₂ θ))).toReal ^ 2‖ₑ ∂angleMeasure) < ⊤
      have heq_en : (fun θ : ℝ ↦ ‖(TauCeti.wassersteinEDist 2 (normDensityMeasure (part₁ θ))
          (normDensityMeasure (part₂ θ))).toReal ^ 2‖ₑ) =
          fun θ : ℝ ↦ ENNReal.ofReal ((TauCeti.wassersteinEDist 2 (normDensityMeasure (part₁ θ))
            (normDensityMeasure (part₂ θ))).toReal ^ 2) := by
        ext θ
        rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
      rw [heq_en]
      exact hlt_top
    rw [← ofReal_integral_eq_lintegral_ofReal hint_w (ae_of_all _ fun _ ↦ sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hnorm_sq : ‖toRscdtHilbert r s₁ - toRscdtHilbert r s₂‖ ^ 2 =
      signedSlicedWassersteinDist s₁ s₂ ^ 2 := by
    have hdiff : toRscdtHilbert r s₁ - toRscdtHilbert r s₂ =
        WithLp.toLp 2
          (WithLp.toLp 2
            (toRadonRefLp r (fun p : ℝ × ℝ ↦ cdt1D (posPart (radon2D s₁ p.1)) (radon2D r p.1) p.2)
               - toRadonRefLp r
                   (fun p : ℝ × ℝ ↦ cdt1D (posPart (radon2D s₂ p.1)) (radon2D r p.1) p.2),
             toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, posPart (radon2D s₁ θ) u) -
             toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, posPart (radon2D s₂ θ) u)),
           WithLp.toLp 2
            (toRadonRefLp r (fun p : ℝ × ℝ ↦ cdt1D (negPart (radon2D s₁ p.1)) (radon2D r p.1) p.2)
               - toRadonRefLp r
                   (fun p : ℝ × ℝ ↦ cdt1D (negPart (radon2D s₂ p.1)) (radon2D r p.1) p.2),
             toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, negPart (radon2D s₁ θ) u) -
             toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, negPart (radon2D s₂ θ) u))) := by
      simp only [toRscdtHilbert_def]
      rfl
    rw [hdiff, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    have hpart_t := hpart_lint_eq true
    have hpart_f := hpart_lint_eq false
    simp only [↓reduceIte, Bool.false_eq_true] at hpart_t hpart_f
    rw [hnorm_radon_sq hm₁p hm₂p, hpart_t,
      hnorm_radon_sq hm₁n hm₂n, hpart_f,
      hnorm_ang_sq hma₁p hma₂p, hnorm_ang_sq hma₁n hma₂n]
    have hw_int : ∀ isPos : Bool,
        IntegrableOn (fun θ : ℝ ↦ (TauCeti.wassersteinEDist 2
          (normDensityMeasure
            (if isPos then posPart (radon2D s₁ θ) else negPart (radon2D s₁ θ)))
          (normDensityMeasure
            (if isPos then posPart (radon2D s₂ θ) else negPart (radon2D s₂ θ)))).toReal ^ 2)
          (Set.Icc 0 Real.pi) volume := by
      intro isPos
      have hm_sub : MemLp (fun p : ℝ × ℝ ↦
          cdt1D (if isPos then posPart (radon2D s₁ p.1) else negPart (radon2D s₁ p.1))
            (radon2D r p.1) p.2 -
          cdt1D (if isPos then posPart (radon2D s₂ p.1) else negPart (radon2D s₂ p.1))
            (radon2D r p.1) p.2) 2 (radonRefMeasure r) := by
        cases isPos
        · exact hm₁n.sub hm₂n
        · exact hm₁p.sub hm₂p
      have haesm_diff := hm_sub.aestronglyMeasurable
      have hF_meas : AEMeasurable (fun p : ℝ × ℝ ↦
          ‖cdt1D (if isPos then posPart (radon2D s₁ p.1) else negPart (radon2D s₁ p.1))
            (radon2D r p.1) p.2 -
          cdt1D (if isPos then posPart (radon2D s₂ p.1) else negPart (radon2D s₂ p.1))
            (radon2D r p.1) p.2‖ₑ ^ (2 : ℝ)) (radonRefMeasure r) :=
        haesm_diff.aemeasurable.eNorm.pow_const 2
      have hlt := hm_sub.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top haesm_diff]
        at hlt
      simp only [ENNReal.toReal_ofNat] at hlt
      have hsq := (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp hlt
      have hsub_eq : (∫⁻ p : ℝ × ℝ, ‖cdt1D (if isPos then posPart (radon2D s₁ p.1)
          else negPart (radon2D s₁ p.1)) (radon2D r p.1) p.2 -
          cdt1D (if isPos then posPart (radon2D s₂ p.1) else negPart (radon2D s₂ p.1))
            (radon2D r p.1) p.2‖ₑ ^ (2 : ℝ) ∂(radonRefMeasure r)) =
          ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ t : ℝ,
            ‖cdt1D (if isPos then posPart (radon2D s₁ θ) else negPart (radon2D s₁ θ))
              (radon2D r θ) t -
            cdt1D (if isPos then posPart (radon2D s₂ θ) else negPart (radon2D s₂ θ))
              (radon2D r θ) t‖ₑ ^ (2 : ℝ) ∂(normDensityMeasure (radon2D r θ)) :=
        lintegral_radonRefMeasure_eq hr_int hr_pos hF_meas
      have hsq_rad : (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ t : ℝ,
            ‖cdt1D (if isPos then posPart (radon2D s₁ θ) else negPart (radon2D s₁ θ))
              (radon2D r θ) t -
            cdt1D (if isPos then posPart (radon2D s₂ θ) else negPart (radon2D s₂ θ))
              (radon2D r θ) t‖ₑ ^ (2 : ℝ) ∂(normDensityMeasure (radon2D r θ))) < ⊤ := by
        rw [← hsub_eq]
        exact hsq
      refine ⟨aestronglyMeasurable_slicedWasserstein_sq hs₁'.1 hs₁'.2.1 hs₂'.1 hs₂'.2.1 isPos, ?_⟩
      change (∫⁻ θ : ℝ, ‖(TauCeti.wassersteinEDist 2
        (normDensityMeasure (if isPos then posPart (radon2D s₁ θ) else negPart (radon2D s₁ θ)))
        (normDensityMeasure
          (if isPos then posPart (radon2D s₂ θ) else negPart (radon2D s₂ θ)))).toReal ^ 2‖ₑ
        ∂angleMeasure) < ⊤
      have heq_en : (fun θ : ℝ ↦ ‖(TauCeti.wassersteinEDist 2
          (normDensityMeasure (if isPos then posPart (radon2D s₁ θ) else negPart (radon2D s₁ θ)))
          (normDensityMeasure
            (if isPos then posPart (radon2D s₂ θ) else negPart (radon2D s₂ θ)))).toReal ^ 2‖ₑ) =
          fun θ : ℝ ↦ ENNReal.ofReal ((TauCeti.wassersteinEDist 2
            (normDensityMeasure
              (if isPos then posPart (radon2D s₁ θ) else negPart (radon2D s₁ θ)))
            (normDensityMeasure
              (if isPos then posPart (radon2D s₂ θ) else negPart (radon2D s₂ θ)))).toReal ^ 2) := by
        ext θ
        rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
      rw [heq_en]
      refine lt_of_le_of_lt (lintegral_mono fun θ ↦ ?_) hsq_rad
      have hr_sl_nn : ∀ t, 0 ≤ radon2D r θ t := fun t ↦ radon2D_nonneg hr_nonneg θ t
      have hr_sl_int : Integrable (radon2D r θ) volume := integrable_radon2D hr_int θ
      have hr_sl_pos : 0 < ∫ u : ℝ, radon2D r θ u := by
        rw [radon2D_integral_eq hr_int θ]; exact hr_pos
      let p₁ := if isPos then posPart (radon2D s₁ θ) else negPart (radon2D s₁ θ)
      let p₂ := if isPos then posPart (radon2D s₂ θ) else negPart (radon2D s₂ θ)
      have hp₁_nn : ∀ t, 0 ≤ p₁ t := fun t ↦ by
        cases isPos
        · exact negPart_nonneg _ _
        · exact posPart_nonneg _ _
      have hp₂_nn : ∀ t, 0 ≤ p₂ t := fun t ↦ by
        cases isPos
        · exact negPart_nonneg _ _
        · exact posPart_nonneg _ _
      have hp₁_int : Integrable p₁ volume := by
        cases isPos
        · exact integrable_negPart (integrable_radon2D hs₁'.1 θ)
        · exact integrable_posPart (integrable_radon2D hs₁'.1 θ)
      have hp₂_int : Integrable p₂ volume := by
        cases isPos
        · exact integrable_negPart (integrable_radon2D hs₂'.1 θ)
        · exact integrable_posPart (integrable_radon2D hs₂'.1 θ)
      have hl := lintegral_enorm_sub_sq_cdt1D hp₁_nn hp₁_int hp₂_nn hp₂_int
        hr_sl_nn hr_sl_int hr_sl_pos
      dsimp only
      change ENNReal.ofReal ((TauCeti.wassersteinEDist 2 (normDensityMeasure p₁)
        (normDensityMeasure p₂)).toReal ^ 2) ≤
        ∫⁻ t : ℝ, ‖cdt1D p₁ (radon2D r θ) t - cdt1D p₂ (radon2D r θ) t‖ₑ ^ (2 : ℝ)
          ∂(normDensityMeasure (radon2D r θ))
      rw [hl, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ENNReal.ofReal_pow ENNReal.toReal_nonneg]
      exact pow_le_pow_left' ENNReal.ofReal_toReal_le 2
    have hna_p : IntegrableOn (fun θ : ℝ ↦
        ((∫ u : ℝ, posPart (radon2D s₁ θ) u) - ∫ u : ℝ, posPart (radon2D s₂ θ) u) ^ 2)
        (Set.Icc 0 Real.pi) volume := (hma₁p.sub hma₂p).integrable_sq
    have hna_n : IntegrableOn (fun θ : ℝ ↦
        ((∫ u : ℝ, negPart (radon2D s₁ θ) u) - ∫ u : ℝ, negPart (radon2D s₂ θ) u) ^ 2)
        (Set.Icc 0 Real.pi) volume := (hma₁n.sub hma₂n).integrable_sq
    have hw_t := hw_int true
    have hw_f := hw_int false
    simp only [↓reduceIte, Bool.false_eq_true] at hw_t hw_f
    have hpos_int : IntegrableOn (fun θ : ℝ ↦ unsignedWassersteinSq
        (posPart (radon2D s₁ θ)) (posPart (radon2D s₂ θ))) (Set.Icc 0 Real.pi) volume := by
      simp_rw [unsignedWassersteinSq_def]; exact hw_t.add hna_p
    have hneg_int : IntegrableOn (fun θ : ℝ ↦ unsignedWassersteinSq
        (negPart (radon2D s₁ θ)) (negPart (radon2D s₂ θ))) (Set.Icc 0 Real.pi) volume := by
      simp_rw [unsignedWassersteinSq_def]; exact hw_f.add hna_n
    rw [signedSlicedWassersteinDist_sq_eq_parts hpos_int hneg_int]
    simp only [unsignedWassersteinSq_def]
    rw [integral_add hw_t hna_p, integral_add hw_f hna_n]
  exact (sq_eq_sq₀ (signedSlicedWassersteinDist_nonneg s₁ s₂) (norm_nonneg _)).mp hnorm_sq.symm

/-- Triangle inequality for `signedSlicedWassersteinDist` (Appendix A.4, `main.tex:1242–1267`):
follows immediately from the Hilbert-space isometry `signedSlicedWassersteinDist_eq_norm_sub` with
respect to `r := planarGaussian 1`. -/
theorem signedSlicedWassersteinDist_triangle {s₁ s₂ s₃ : ℝ × ℝ → ℝ}
    (hs₁ : HasFiniteSlicedEnergy s₁) (hs₂ : HasFiniteSlicedEnergy s₂)
    (hs₃ : HasFiniteSlicedEnergy s₃) :
    signedSlicedWassersteinDist s₁ s₃ ≤
      signedSlicedWassersteinDist s₁ s₂ + signedSlicedWassersteinDist s₂ s₃ := by
  let r : ℝ × ℝ → ℝ := planarGaussian 1
  have hr_nonneg : ∀ xy, 0 ≤ r xy := fun xy ↦ (planarGaussian_pos 1 xy).le
  have hr_int : Integrable r volume := by
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume := by
      simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    refine (h1.mul_prod h1).congr (Eventually.of_forall fun xy ↦ ?_)
    simp only [r, planarGaussian_apply, ← Real.exp_add]
    congr 1; ring
  have hr_pos : 0 < ∫ xy : ℝ × ℝ, r xy := by
    have h1 : (∫ x : ℝ, Real.exp (-x ^ 2)) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    have heq : r = fun xy : ℝ × ℝ ↦ Real.exp (-xy.1 ^ 2) * Real.exp (-xy.2 ^ 2) := by
      ext xy; simp only [r, planarGaussian_apply, ← Real.exp_add]; congr 1; ring
    have hprod : (∫ xy : ℝ × ℝ, r xy) = (∫ x : ℝ, Real.exp (-x ^ 2)) *
        ∫ y : ℝ, Real.exp (-y ^ 2) := by
      rw [heq]
      exact integral_prod_mul (fun x : ℝ ↦ Real.exp (-x ^ 2)) (fun y : ℝ ↦ Real.exp (-y ^ 2))
    rw [hprod, h1]
    exact mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr Real.pi_pos)
  rw [signedSlicedWassersteinDist_eq_norm_sub hr_nonneg hr_int hr_pos hs₁ hs₃,
    signedSlicedWassersteinDist_eq_norm_sub hr_nonneg hr_int hr_pos hs₁ hs₂,
    signedSlicedWassersteinDist_eq_norm_sub hr_nonneg hr_int hr_pos hs₂ hs₃]
  exact norm_sub_le_norm_sub_add_norm_sub (toRscdtHilbert r s₁) (toRscdtHilbert r s₂)
    (toRscdtHilbert r s₃)

/-- Definiteness of `signedSlicedWassersteinDist` up to Lebesgue-a.e. equality on `ℝ × ℝ`
(Appendix A.4, `main.tex:1238–1240`): under `HasFiniteSlicedEnergy`,
`D(s₁, s₂) = 0 ↔ s₁ =ᵐ[volume] s₂`. -/
theorem signedSlicedWassersteinDist_eq_zero_iff {s₁ s₂ : ℝ × ℝ → ℝ}
    (hs₁ : HasFiniteSlicedEnergy s₁) (hs₂ : HasFiniteSlicedEnergy s₂) :
    signedSlicedWassersteinDist s₁ s₂ = 0 ↔ s₁ =ᵐ[volume] s₂ := by
  let r : ℝ × ℝ → ℝ := planarGaussian 1
  have hr_nonneg : ∀ xy, 0 ≤ r xy := fun xy ↦ (planarGaussian_pos 1 xy).le
  have hr_int : Integrable r volume := by
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume := by
      simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    refine (h1.mul_prod h1).congr (Eventually.of_forall fun xy ↦ ?_)
    simp only [r, planarGaussian_apply, ← Real.exp_add]
    congr 1; ring
  have hr_pos : 0 < ∫ xy : ℝ × ℝ, r xy := by
    have h1 : (∫ x : ℝ, Real.exp (-x ^ 2)) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    have heq : r = fun xy : ℝ × ℝ ↦ Real.exp (-xy.1 ^ 2) * Real.exp (-xy.2 ^ 2) := by
      ext xy; simp only [r, planarGaussian_apply, ← Real.exp_add]; congr 1; ring
    have hprod : (∫ xy : ℝ × ℝ, r xy) = (∫ x : ℝ, Real.exp (-x ^ 2)) *
        ∫ y : ℝ, Real.exp (-y ^ 2) := by
      rw [heq]
      exact integral_prod_mul (fun x : ℝ ↦ Real.exp (-x ^ 2)) (fun y : ℝ ↦ Real.exp (-y ^ 2))
    rw [hprod, h1]
    exact mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr Real.pi_pos)
  constructor
  · intro hzero
    rw [signedSlicedWassersteinDist_eq_norm_sub hr_nonneg hr_int hr_pos hs₁ hs₂,
      norm_eq_zero, sub_eq_zero, toRscdtHilbert_def, toRscdtHilbert_def] at hzero
    have hs₁' := (hasFiniteSlicedEnergy_iff s₁).mp hs₁
    have hs₂' := (hasFiniteSlicedEnergy_iff s₂).mp hs₂
    have hpos_lp : toRadonRefLp r (fun p : ℝ × ℝ ↦
        cdt1D (posPart (radon2D s₁ p.1)) (radon2D r p.1) p.2) =
        toRadonRefLp r (fun p : ℝ × ℝ ↦
        cdt1D (posPart (radon2D s₂ p.1)) (radon2D r p.1) p.2) :=
      congrArg (fun v : RscdtHilbert r ↦ (v.ofLp.1).ofLp.1) hzero
    have hneg_lp : toRadonRefLp r (fun p : ℝ × ℝ ↦
        cdt1D (negPart (radon2D s₁ p.1)) (radon2D r p.1) p.2) =
        toRadonRefLp r (fun p : ℝ × ℝ ↦
        cdt1D (negPart (radon2D s₂ p.1)) (radon2D r p.1) p.2) :=
      congrArg (fun v : RscdtHilbert r ↦ (v.ofLp.2).ofLp.1) hzero
    have hpos_na : toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, posPart (radon2D s₁ θ) u) =
        toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, posPart (radon2D s₂ θ) u) :=
      congrArg (fun v : RscdtHilbert r ↦ (v.ofLp.1).ofLp.2) hzero
    have hneg_na : toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, negPart (radon2D s₁ θ) u) =
        toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, negPart (radon2D s₂ θ) u) :=
      congrArg (fun v : RscdtHilbert r ↦ (v.ofLp.2).ofLp.2) hzero
    have hm₁p := memLp_radonRef_posCdt hr_nonneg hr_int hr_pos hs₁
    have hm₂p := memLp_radonRef_posCdt hr_nonneg hr_int hr_pos hs₂
    have hm₁n := memLp_radonRef_negCdt hr_nonneg hr_int hr_pos hs₁
    have hm₂n := memLp_radonRef_negCdt hr_nonneg hr_int hr_pos hs₂
    have hma₁p := memLp_angle_posNorm hs₁'.1
    have hma₂p := memLp_angle_posNorm hs₂'.1
    have hma₁n := memLp_angle_negNorm hs₁'.1
    have hma₂n := memLp_angle_negNorm hs₂'.1
    rw [toRadonRefLp_eq_toLp hm₁p, toRadonRefLp_eq_toLp hm₂p] at hpos_lp
    rw [toRadonRefLp_eq_toLp hm₁n, toRadonRefLp_eq_toLp hm₂n] at hneg_lp
    rw [toAngleLp_eq_toLp hma₁p, toAngleLp_eq_toLp hma₂p] at hpos_na
    rw [toAngleLp_eq_toLp hma₁n, toAngleLp_eq_toLp hma₂n] at hneg_na
    have hae_pos_cdt :
        (fun p : ℝ × ℝ ↦ cdt1D (posPart (radon2D s₁ p.1)) (radon2D r p.1) p.2) =ᵐ[
          radonRefMeasure r]
        fun p : ℝ × ℝ ↦ cdt1D (posPart (radon2D s₂ p.1)) (radon2D r p.1) p.2 :=
      hm₁p.coeFn_toLp.symm.trans ((EventuallyEq.of_eq (congrArg
        (fun f : Lp ℝ 2 (radonRefMeasure r) ↦ (f : ℝ × ℝ → ℝ)) hpos_lp)).trans hm₂p.coeFn_toLp)
    have hae_neg_cdt :
        (fun p : ℝ × ℝ ↦ cdt1D (negPart (radon2D s₁ p.1)) (radon2D r p.1) p.2) =ᵐ[
          radonRefMeasure r]
        fun p : ℝ × ℝ ↦ cdt1D (negPart (radon2D s₂ p.1)) (radon2D r p.1) p.2 :=
      hm₁n.coeFn_toLp.symm.trans ((EventuallyEq.of_eq (congrArg
        (fun f : Lp ℝ 2 (radonRefMeasure r) ↦ (f : ℝ × ℝ → ℝ)) hneg_lp)).trans hm₂n.coeFn_toLp)
    have hae_pos_norm :
        (fun θ : ℝ ↦ ∫ u : ℝ, posPart (radon2D s₁ θ) u) =ᵐ[angleMeasure]
        fun θ : ℝ ↦ ∫ u : ℝ, posPart (radon2D s₂ θ) u :=
      hma₁p.coeFn_toLp.symm.trans ((EventuallyEq.of_eq (congrArg
        (fun f : Lp ℝ 2 angleMeasure ↦ (f : ℝ → ℝ)) hpos_na)).trans hma₂p.coeFn_toLp)
    have hae_neg_norm :
        (fun θ : ℝ ↦ ∫ u : ℝ, negPart (radon2D s₁ θ) u) =ᵐ[angleMeasure]
        fun θ : ℝ ↦ ∫ u : ℝ, negPart (radon2D s₂ θ) u :=
      hma₁n.coeFn_toLp.symm.trans ((EventuallyEq.of_eq (congrArg
        (fun f : Lp ℝ 2 angleMeasure ↦ (f : ℝ → ℝ)) hneg_na)).trans hma₂n.coeFn_toLp)
    let d : ℝ × ℝ → ℝ≥0∞ :=
      fun p ↦ ENNReal.ofReal (radon2D r p.1 p.2 / ∫ u : ℝ, radon2D r p.1 u)
    have hmass : ∀ θ : ℝ, (∫ u : ℝ, radon2D r θ u) = ∫ xy : ℝ × ℝ, r xy := fun θ ↦
      radon2D_integral_eq hr_int θ
    have hd_meas : AEMeasurable d radonStripMeasure := by
      have hd_eq : d = fun p : ℝ × ℝ ↦
          ENNReal.ofReal (radon2D r p.1 p.2 / ∫ xy : ℝ × ℝ, r xy) := by
        ext p; dsimp only [d]; rw [hmass p.1]
      rw [hd_eq]
      exact ((aestronglyMeasurable_radon2D hr_int.aestronglyMeasurable).aemeasurable.div_const
        _).ennreal_ofReal
    have hae_pos_slice : ∀ᵐ θ ∂angleMeasure,
        cdt1D (posPart (radon2D s₁ θ)) (radon2D r θ) =ᵐ[normDensityMeasure (radon2D r θ)]
          cdt1D (posPart (radon2D s₂ θ)) (radon2D r θ) := by
      rw [radonRefMeasure_def] at hae_pos_cdt
      filter_upwards [Measure.ae_ae_of_ae_prod ((ae_withDensity_iff' hd_meas).mp hae_pos_cdt)]
        with θ hθ
      rw [normDensityMeasure_of_pos (by rw [hmass θ]; exact hr_pos)]
      exact (ae_withDensity_iff' ((integrable_radon2D hr_int θ).aemeasurable.div_const _
        |>.ennreal_ofReal)).mpr hθ
    have hae_neg_slice : ∀ᵐ θ ∂angleMeasure,
        cdt1D (negPart (radon2D s₁ θ)) (radon2D r θ) =ᵐ[normDensityMeasure (radon2D r θ)]
          cdt1D (negPart (radon2D s₂ θ)) (radon2D r θ) := by
      rw [radonRefMeasure_def] at hae_neg_cdt
      filter_upwards [Measure.ae_ae_of_ae_prod ((ae_withDensity_iff' hd_meas).mp hae_neg_cdt)]
        with θ hθ
      rw [normDensityMeasure_of_pos (by rw [hmass θ]; exact hr_pos)]
      exact (ae_withDensity_iff' ((integrable_radon2D hr_int θ).aemeasurable.div_const _
        |>.ennreal_ofReal)).mpr hθ
    have hae_slice : ∀ᵐ θ ∂angleMeasure,
        radon2D s₁ θ =ᵐ[volume] radon2D s₂ θ := by
      filter_upwards [hae_pos_norm, hae_neg_norm, hae_pos_slice, hae_neg_slice]
        with θ hpn hnn hpc hnc
      have hr_sl_nn : ∀ t, 0 ≤ radon2D r θ t := fun t ↦ radon2D_nonneg hr_nonneg θ t
      have hr_sl_pos : 0 < ∫ u : ℝ, radon2D r θ u := by
        rw [hmass θ]; exact hr_pos
      exact scdtTransform_inj_ae_of_ae_eq hr_sl_nn (integrable_radon2D hr_int θ) hr_sl_pos
        (integrable_radon2D hs₁'.1 θ) (integrable_radon2D hs₂'.1 θ)
        (by simpa only [scdtTransform_posNorm] using hpn)
        (by simpa only [scdtTransform_negNorm] using hnn)
        (by simpa only [scdtTransform_posCdt] using hpc)
        (by simpa only [scdtTransform_negCdt] using hnc)
    let S_valid : Set ℝ := {θ ∈ Set.Icc (0 : ℝ) Real.pi | radon2D s₁ θ =ᵐ[volume] radon2D s₂ θ}
    let F : EuclideanSpace ℝ (Fin 2) → ℂ := fun v ↦
      ((s₁ (planarEuclideanEquiv.symm v) - s₂ (planarEuclideanEquiv.symm v) : ℝ) : ℂ)
    have hf_sub : Integrable (fun xy : ℝ × ℝ ↦ s₁ xy - s₂ xy) volume := hs₁'.1.sub hs₂'.1
    have hf_eucl : Integrable ((fun xy : ℝ × ℝ ↦ s₁ xy - s₂ xy) ∘ planarEuclideanEquiv.symm)
        volume :=
      (measurePreserving_planarEuclideanEquiv_symm.integrable_comp_emb
        planarEuclideanEquiv.symm.toHomeomorph.measurableEmbedding).mpr hf_sub
    have hF : Integrable F volume := Complex.ofRealCLM.integrable_comp hf_eucl
    have hfour_cont : Continuous (angularFourierEuclidean F) := by
      have hfm : ∀ ξ : EuclideanSpace ℝ (Fin 2), AEStronglyMeasurable
          (fun v : EuclideanSpace ℝ (Fin 2) ↦ F v * Complex.exp (-Complex.I * ↑(inner ℝ v ξ)))
          volume := fun ξ ↦
        hF.aestronglyMeasurable.mul
          (Continuous.aestronglyMeasurable (by fun_prop))
      refine continuous_of_dominated hfm (fun ξ ↦ Eventually.of_forall fun v ↦ ?_) hF.norm ?_
      · have harg : -Complex.I * ((inner ℝ v ξ : ℝ) : ℂ) =
            ((-(inner ℝ v ξ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
      · refine Eventually.of_forall fun v ↦ ?_
        fun_prop
    have hzero_on_valid : ∀ θ ∈ S_valid, ∀ σ : ℝ,
        angularFourierEuclidean F (planarEuclideanEquiv (σ * Real.cos θ, σ * Real.sin θ)) = 0 := by
      rintro θ ⟨_, hθ_ae⟩ σ
      have hslice_four :
          angularFourier1D (fun t : ℝ ↦ (radon2D s₁ θ t : ℂ)) σ =
            angularFourier1D (fun t : ℝ ↦ (radon2D s₂ θ t : ℂ)) σ := by
        rw [angularFourier1D_apply, angularFourier1D_apply]
        refine integral_congr_ae ?_
        filter_upwards [hθ_ae] with t ht
        rw [ht]
      let G : EuclideanSpace ℝ (Fin 2) → ℂ := fun v ↦ (s₁ (planarEuclideanEquiv.symm v) : ℂ)
      let H : EuclideanSpace ℝ (Fin 2) → ℂ := fun v ↦ (s₂ (planarEuclideanEquiv.symm v) : ℂ)
      have hG : Integrable G volume := Complex.ofRealCLM.integrable_comp
        ((measurePreserving_planarEuclideanEquiv_symm.integrable_comp_emb
          planarEuclideanEquiv.symm.toHomeomorph.measurableEmbedding).mpr hs₁'.1)
      have hH : Integrable H volume := Complex.ofRealCLM.integrable_comp
        ((measurePreserving_planarEuclideanEquiv_symm.integrable_comp_emb
          planarEuclideanEquiv.symm.toHomeomorph.measurableEmbedding).mpr hs₂'.1)
      let ν := planarEuclideanEquiv (planarUnitNormal θ)
      have hν : ‖ν‖ = 1 := norm_planarEuclideanEquiv_planarUnitNormal θ
      have hb1 : (fun t : ℝ ↦ (radon2D s₁ θ t : ℂ)) = radonTransform G ν :=
        funext fun t ↦ by
          rw [radon2D_apply]
          exact (radonTransform_comp_planarEuclideanEquiv_symm s₁ θ t).symm
      have hb2 : (fun t : ℝ ↦ (radon2D s₂ θ t : ℂ)) = radonTransform H ν :=
        funext fun t ↦ by
          rw [radon2D_apply]
          exact (radonTransform_comp_planarEuclideanEquiv_symm s₂ θ t).symm
      rw [hb1, hb2, angularFourier1D_radonTransform ν hν hG σ,
        angularFourier1D_radonTransform ν hν hH σ] at hslice_four
      have hσν : σ • ν = planarEuclideanEquiv (σ * Real.cos θ, σ * Real.sin θ) := by
        rw [← map_smul]; congr 1
      rw [← hσν, angularFourierEuclidean_apply]
      have hsub : (fun v ↦ F v * Complex.exp (-Complex.I * ↑(inner ℝ v (σ • ν)))) =
          fun v ↦ G v * Complex.exp (-Complex.I * ↑(inner ℝ v (σ • ν))) -
            H v * Complex.exp (-Complex.I * ↑(inner ℝ v (σ • ν))) := by
        ext v; simp [F, G, H]; ring
      have hbdd : ∀ v : EuclideanSpace ℝ (Fin 2),
          ‖Complex.exp (-Complex.I * ↑(inner ℝ v (σ • ν)))‖ ≤ 1 := fun v ↦ by
        have harg : -Complex.I * ((inner ℝ v (σ • ν) : ℝ) : ℂ) =
            ((-(inner ℝ v (σ • ν)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      have hintG := hG.mul_bdd (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall hbdd)
      have hintH := hH.mul_bdd (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall hbdd)
      rw [hsub, integral_sub hintG hintH]
      rw [← angularFourierEuclidean_apply, ← angularFourierEuclidean_apply, hslice_four, sub_self]
    have hdense_Icc : ∀ θ₀ ∈ Set.Icc (0 : ℝ) Real.pi,
        ∃ u : ℕ → ℝ, (∀ n, u n ∈ S_valid) ∧ Filter.Tendsto u Filter.atTop (𝓝 θ₀) := by
      intro θ₀ hθ₀
      have hae_mem : ∀ᵐ θ ∂angleMeasure, θ ∈ S_valid := by
        have hmem_icc : ∀ᵐ θ ∂angleMeasure, θ ∈ Set.Icc (0 : ℝ) Real.pi :=
          ae_restrict_mem measurableSet_Icc
        filter_upwards [hmem_icc, hae_slice] with θ h1 h2
        exact ⟨h1, h2⟩
      have h_ex : ∀ n : ℕ, ∃ θ ∈ S_valid, |θ - θ₀| < (1 : ℝ) / (n + 1) := by
        intro n
        let δ : ℝ := min (1 / ((n : ℝ) + 1)) (Real.pi / 2)
        have hδ : 0 < δ := lt_min (by positivity) (by linarith [Real.pi_pos])
        let J : Set ℝ := Set.Ioo (θ₀ - δ) (θ₀ + δ) ∩ Set.Icc (0 : ℝ) Real.pi
        have hJ_pos : 0 < volume J := by
          have hsub : Set.Ioo (max (θ₀ - δ) 0) (min (θ₀ + δ) Real.pi) ⊆ J := fun x hx ↦
            ⟨⟨lt_of_le_of_lt (le_max_left _ _) hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩,
             (le_max_right _ _).trans hx.1.le, hx.2.le.trans (min_le_right _ _)⟩
          have hlt : max (θ₀ - δ) 0 < min (θ₀ + δ) Real.pi := by
            have hδ_le : δ ≤ Real.pi / 2 := min_le_right _ _
            simp only [lt_min_iff, max_lt_iff]
            exact ⟨⟨by linarith, by linarith [hθ₀.1]⟩,
              ⟨by linarith [hθ₀.2], Real.pi_pos⟩⟩
          exact lt_of_lt_of_le (Real.volume_Ioo.symm ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt))
            (measure_mono hsub)
        have hJ_meas : MeasurableSet (Set.Ioo (θ₀ - δ) (θ₀ + δ)) := measurableSet_Ioo
        have h_nonempty : (S_valid ∩ Set.Ioo (θ₀ - δ) (θ₀ + δ)).Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          have hsub_c : Set.Ioo (θ₀ - δ) (θ₀ + δ) ⊆ S_validᶜ := fun x hx hxs ↦ by
            have : x ∈ S_valid ∩ Set.Ioo (θ₀ - δ) (θ₀ + δ) := ⟨hxs, hx⟩
            rw [hempty] at this
            exact this
          have hnull : angleMeasure (Set.Ioo (θ₀ - δ) (θ₀ + δ)) = 0 :=
            measure_mono_null hsub_c (ae_iff.mp hae_mem)
          rw [Measure.restrict_apply hJ_meas] at hnull
          exact hJ_pos.ne' hnull
        obtain ⟨θ, hθ_val, hθ_J⟩ := h_nonempty
        have hδ_le1 : δ ≤ 1 / ((n : ℝ) + 1) := min_le_left _ _
        exact ⟨θ, hθ_val, (abs_sub_lt_iff.mpr ⟨by linarith [hθ_J.2], by linarith [hθ_J.1]⟩).trans_le
          hδ_le1⟩
      choose u hu_mem hu_dist using h_ex
      refine ⟨u, hu_mem, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      exact (hu_dist n).trans_le ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le)
    have hfour : ∀ ξ : EuclideanSpace ℝ (Fin 2), angularFourierEuclidean F ξ = 0 := by
      intro ξ
      let x₁ := ξ.ofLp 0
      let x₂ := ξ.ofLp 1
      let z : ℂ := (x₁ : ℂ) + (x₂ : ℂ) * Complex.I
      have hz_re : z.re = x₁ := by simp [z]
      have hz_im : z.im = x₂ := by simp [z]
      have harg_mem := Complex.arg_mem_Ioc z
      obtain ⟨θ₀, hθ₀_mem, σ, hσ1, hσ2⟩ :
          ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∃ σ : ℝ,
            σ * Real.cos θ = x₁ ∧ σ * Real.sin θ = x₂ := by
        by_cases hφ : 0 ≤ Complex.arg z
        · refine ⟨Complex.arg z, ⟨hφ, harg_mem.2⟩, ‖z‖, ?_, ?_⟩
          · rw [Complex.norm_mul_cos_arg z, hz_re]
          · rw [Complex.norm_mul_sin_arg z, hz_im]
        · refine ⟨Complex.arg z + Real.pi, ⟨by linarith [harg_mem.1], by linarith⟩, -‖z‖, ?_, ?_⟩
          · rw [Real.cos_add_pi, mul_neg, neg_mul, neg_neg, Complex.norm_mul_cos_arg z, hz_re]
          · rw [Real.sin_add_pi, mul_neg, neg_mul, neg_neg, Complex.norm_mul_sin_arg z, hz_im]
      obtain ⟨u, hu_mem, hu_lim⟩ := hdense_Icc θ₀ hθ₀_mem
      have hseq_lim : Filter.Tendsto
          (fun n : ℕ ↦ planarEuclideanEquiv (σ * Real.cos (u n), σ * Real.sin (u n)))
          Filter.atTop (𝓝 ξ) := by
        have hξ_eq : ξ = planarEuclideanEquiv (σ * Real.cos θ₀, σ * Real.sin θ₀) := by
          rw [hσ1, hσ2]; ext i; fin_cases i <;> rfl
        rw [hξ_eq]
        refine planarEuclideanEquiv.continuous.continuousAt.tendsto.comp ?_
        exact ((continuous_const.mul Real.continuous_cos).prodMk
          (continuous_const.mul Real.continuous_sin)).continuousAt.tendsto.comp hu_lim
      have hfour_lim : Filter.Tendsto
          (fun n : ℕ ↦ angularFourierEuclidean F
            (planarEuclideanEquiv (σ * Real.cos (u n), σ * Real.sin (u n))))
          Filter.atTop (𝓝 (angularFourierEuclidean F ξ)) :=
        hfour_cont.continuousAt.tendsto.comp hseq_lim
      have hzero_seq : (fun n : ℕ ↦ angularFourierEuclidean F
          (planarEuclideanEquiv (σ * Real.cos (u n), σ * Real.sin (u n)))) = fun _ ↦ 0 :=
        funext fun n ↦ hzero_on_valid (u n) (hu_mem n) σ
      rw [hzero_seq] at hfour_lim
      exact (tendsto_const_nhds_iff.mp hfour_lim).symm
    have hF_zero : F =ᵐ[volume] 0 :=
      MeasureTheory.ae_eq_zero_of_integrable_of_angularFourierEuclidean_eq_zero hF hfour
    filter_upwards [measurePreserving_planarEuclideanEquiv.quasiMeasurePreserving.ae_eq_comp
      hF_zero] with xy hxy
    simp only [Function.comp_apply, F, planarEuclideanEquiv.symm_apply_apply, Pi.zero_apply,
      Complex.ofReal_eq_zero, sub_eq_zero] at hxy
    exact hxy
  · intro hae
    have hae_eucl : (s₁ ∘ planarEuclideanEquiv.symm) =ᵐ[volume]
        (s₂ ∘ planarEuclideanEquiv.symm) :=
      measurePreserving_planarEuclideanEquiv_symm.quasiMeasurePreserving.ae_eq_comp hae
    have hreal_ae : Function.uncurry (realRadonTransform (s₁ ∘ planarEuclideanEquiv.symm)) =ᵐ[
        radonMeasure2] Function.uncurry (realRadonTransform (s₂ ∘ planarEuclideanEquiv.symm)) :=
      ae_realRadonTransform_congr hae_eucl
    have hqmp1 : QuasiMeasurePreserving unitCircleMap angleMeasure
        (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
      have hmap : Measure.map unitCircleMap (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))) =
          Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
        map_unitCircleMap_Ioo_zero_two_pi_eq_toSphere
      have hle : angleMeasure ≤ volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)) := by
        have hsub : Set.Ioo (0 : ℝ) Real.pi ⊆ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
          fun x hx ↦ ⟨hx.1, hx.2.trans (by linarith [Real.pi_pos])⟩
        calc angleMeasure = volume.restrict (Set.Ioo (0 : ℝ) Real.pi) := by
              rw [MeasureTheory.restrict_Ioo_eq_restrict_Icc]
          _ ≤ volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)) := Measure.restrict_mono hsub le_rfl
      refine ⟨continuous_unitCircleMap.aemeasurable, ?_⟩
      rw [← hmap]
      exact Measure.absolutelyContinuous_of_le
        (Measure.map_mono hle continuous_unitCircleMap.measurable)
    have hqmp := hqmp1.prodMap (QuasiMeasurePreserving.id (volume : Measure ℝ))
    have hstrip_ae : (fun p : ℝ × ℝ ↦ radon2D s₁ p.1 p.2) =ᵐ[radonStripMeasure]
        fun p : ℝ × ℝ ↦ radon2D s₂ p.1 p.2 := by
      filter_upwards [hqmp.ae_eq_comp hreal_ae] with p hp
      simp only [Function.comp_apply] at hp
      rw [radon2D_eq_realRadonTransform, radon2D_eq_realRadonTransform]
      exact hp
    have hslice_ae : ∀ᵐ θ ∂angleMeasure, radon2D s₁ θ =ᵐ[volume] radon2D s₂ θ :=
      Measure.ae_ae_of_ae_prod hstrip_ae
    have hsq_ae : (fun θ : ℝ ↦ signedWassersteinDistSq (radon2D s₁ θ) (radon2D s₂ θ)) =ᵐ[
        angleMeasure] 0 := by
      filter_upwards [hslice_ae] with θ hθ
      rw [Pi.zero_apply, ← sq_signedWassersteinDist]
      have hs₁' := (hasFiniteSlicedEnergy_iff s₁).mp hs₁
      have hs₂' := (hasFiniteSlicedEnergy_iff s₂).mp hs₂
      have h1d := (signedWassersteinDist_eq_zero_iff (r := fun t ↦ Real.exp (-t ^ 2))
        (fun t ↦ (Real.exp_pos _).le) (by simpa using integrable_exp_neg_mul_sq zero_lt_one)
        (integral_pos_of_pos_of_integrable (fun _ ↦ Real.exp_pos _)
          (by simpa using integrable_exp_neg_mul_sq zero_lt_one))
        (integrable_radon2D hs₁'.1 θ) (integrable_abs_radon2D_mul_sq hs₁'.1 hs₁'.2.1 θ).1
        (integrable_radon2D hs₂'.1 θ) (integrable_abs_radon2D_mul_sq hs₂'.1 hs₂'.2.1 θ).1).mpr hθ
      rw [h1d, zero_pow two_ne_zero]
    rw [signedSlicedWassersteinDist_def, signedSlicedWassersteinDistSq_def,
      integral_congr_ae hsq_ae]
    simp

end SignedSlicedWassersteinMetric

end Papers.arxiv_2307_15339
