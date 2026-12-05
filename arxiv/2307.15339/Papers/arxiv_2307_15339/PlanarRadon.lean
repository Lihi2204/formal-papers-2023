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

public import PaperLib.Analysis.RadonTransform.GaussianInversion
public import PaperLib.Analysis.RadonTransform.NormalOperator
public import PaperLib.Analysis.RadonTransform.RealPlanar
public import Papers.arxiv_2307_15339.AngleGroup
public import Papers.arxiv_2307_15339.Cdt1D

import PaperLib.Analysis.RadonTransform.AttenuatedSlice
import PaperLib.Analysis.RadonTransform.RigidLine
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Planar Radon Transform and Unsigned Radon Cumulative Distribution Transform (R-CDT)

This module formalizes Sections 2.3 (`\label{prelim_c}`) and 2.4 (`\label{prelim_d}`) of
`arXiv:2307.15339v1` under standard Lean axioms:

1. **Planar Radon transform and inversion**: `radon2D` (wrapping
   `MeasureTheory.planarRadonTransform`), joint measurability in `(θ, t)`, slice intensity
   conservation (Property II-C.1), $L^1(\mathbb{R}^2)$ injectivity from `[0, π]`, equivariance under
   2D translations and isotropic scalings, second-moment identity, `exists_radon_range_obstruction`,
   unfiltered backprojection vs. `invSqrtLaplacian`
   (`radon2DBackprojection_eq_two_pi_mul_invSqrtLaplacian`),
   and rigorous polar ramp-filter Fourier inversion (`radon2D_fourier_ramp_inversion`,
   `radon2D_angularFourier_ramp_inversion`) together with non-existence of an $L^1$ ramp filter
   (`not_exists_integrable_fourier_eq_abs`).
2. **Unsigned Radon CDT (R-CDT)**: `rcdtTransform`, defining projection integral identity
   (eq. `\label{eq:rcdt}`), `L¹(ℝ²)` injectivity (`rcdtTransform_inj_ae`), slicewise and full 2D
   inversion (`rcdtInverseSlice`, `rcdtInverseSlice_rcdtTransform`,
   `rcdtTransform_fourier_ramp_inversion`, eq. `\label{Radon_CDT_Inv}`), 2-sliced Wasserstein
   distance `slicedWassersteinDist`, Property II-D.1, and Property II-D.2
   (eq. `\label{eq: rcdtembedding}`).

## Main declarations

- `Papers.«arxiv-2307.15339».radon2D`, `Papers.«arxiv-2307.15339».radon2D_integral_eq`,
  `Papers.«arxiv-2307.15339».radon2D_ae_eq_of_eq`,
  `Papers.«arxiv-2307.15339».radon2DBackprojection`,
  `Papers.«arxiv-2307.15339».radon2D_fourier_ramp_inversion`,
  `Papers.«arxiv-2307.15339».radon2D_angularFourier_ramp_inversion`,
  `Papers.«arxiv-2307.15339».not_exists_integrable_fourier_eq_abs`,
  `Papers.«arxiv-2307.15339».radon2D_comp_affine`,
  `Papers.«arxiv-2307.15339».exists_radon_range_obstruction`
- `Papers.«arxiv-2307.15339».rcdtTransform`, `Papers.«arxiv-2307.15339».rcdtTransform_inj_ae`,
  `Papers.«arxiv-2307.15339».rcdtInverseSlice`,
  `Papers.«arxiv-2307.15339».rcdtInverseSlice_rcdtTransform`,
  `Papers.«arxiv-2307.15339».rcdtTransform_fourier_ramp_inversion`,
  `Papers.«arxiv-2307.15339».slicedWassersteinDist`,
  `Papers.«arxiv-2307.15339».rcdtTransform_comp_diffeo`,
  `Papers.«arxiv-2307.15339».slicedWassersteinDist_sq_eq_integral`

## Source correspondence

- `arXiv:2307.15339v1`, Section 2.3 (`\label{prelim_c}`, eq. (2.4), eq. `\label{radon_inv}`,
  Property II-C.1 `\label{eq:Rtheta}`) and Section 2.4 (`\label{prelim_d}`, eq. `\label{eq:rcdt}`,
  eq. `\label{Radon_CDT_Inv}`, Properties II-D.1 and II-D.2 `\label{eq: rcdtembedding}`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology FourierTransform

namespace Papers.arxiv_2307_15339

section PlanarRadon

/-- Planar Radon transform `radon2D s θ t = ∫ u, s (t cos θ - u sin θ, t sin θ + u cos θ)`
wrapping `MeasureTheory.planarRadonTransform`. -/
noncomputable def radon2D (s : ℝ × ℝ → ℝ) (θ t : ℝ) : ℝ :=
  MeasureTheory.planarRadonTransform s θ t

/-- Function-level unfolding of `radon2D`. -/
theorem radon2D_def (s : ℝ × ℝ → ℝ) (θ : ℝ) :
    radon2D s θ = MeasureTheory.planarRadonTransform s θ := rfl

/-- Pointwise evaluation of `radon2D`. -/
@[simp, grind =]
theorem radon2D_apply (s : ℝ × ℝ → ℝ) (θ t : ℝ) :
    radon2D s θ t = MeasureTheory.planarRadonTransform s θ t := rfl

/-- Nonnegativity of `radon2D` for nonnegative planar images. -/
theorem radon2D_nonneg {s : ℝ × ℝ → ℝ} (hs : ∀ xy, 0 ≤ s xy) (θ t : ℝ) :
    0 ≤ radon2D s θ t :=
  integral_nonneg fun _ ↦ hs _

/-- Scalar homogeneity of `radon2D`. -/
theorem radon2D_const_mul (c : ℝ) (s : ℝ × ℝ → ℝ) (θ t : ℝ) :
    radon2D (fun xy ↦ c * s xy) θ t = c * radon2D s θ t :=
  MeasureTheory.planarRadonTransform_const_mul c s θ t

/-- Negation equivariance of `radon2D`. -/
theorem radon2D_neg (s : ℝ × ℝ → ℝ) (θ t : ℝ) :
    radon2D (fun xy ↦ -s xy) θ t = -radon2D s θ t :=
  MeasureTheory.planarRadonTransform_neg s θ t

/-- Linearity (addition) of `radon2D` when line slices are integrable. -/
theorem radon2D_add {s₁ s₂ : ℝ × ℝ → ℝ} (θ t : ℝ)
    (hs₁ : Integrable (fun u : ℝ ↦ s₁ (planarRadonLinePoint θ t u)) volume)
    (hs₂ : Integrable (fun u : ℝ ↦ s₂ (planarRadonLinePoint θ t u)) volume) :
    radon2D (fun xy ↦ s₁ xy + s₂ xy) θ t = radon2D s₁ θ t + radon2D s₂ θ t :=
  MeasureTheory.planarRadonTransform_add θ t hs₁ hs₂

/-- Linearity (subtraction) of `radon2D` when line slices are integrable. -/
theorem radon2D_sub {s₁ s₂ : ℝ × ℝ → ℝ} (θ t : ℝ)
    (hs₁ : Integrable (fun u : ℝ ↦ s₁ (planarRadonLinePoint θ t u)) volume)
    (hs₂ : Integrable (fun u : ℝ ↦ s₂ (planarRadonLinePoint θ t u)) volume) :
    radon2D (fun xy ↦ s₁ xy - s₂ xy) θ t = radon2D s₁ θ t - radon2D s₂ θ t :=
  MeasureTheory.planarRadonTransform_sub θ t hs₁ hs₂

/-- For `s ∈ L^1(ℝ × ℝ)` and any angle `θ`, the slice `t ↦ radon2D s θ t` is integrable. -/
theorem integrable_radon2D {s : ℝ × ℝ → ℝ} (hs : Integrable s volume) (θ : ℝ) :
    Integrable (radon2D s θ) volume :=
  MeasureTheory.integrable_planarRadonTransform hs θ

/-- Property II-C.1 (`\label{eq:Rtheta}`): for any `s ∈ L^1(ℝ × ℝ)` and angle `θ`,
`∫ t, radon2D s θ t = ∫ xy, s xy`. -/
theorem radon2D_integral_eq {s : ℝ × ℝ → ℝ} (hs : Integrable s volume) (θ : ℝ) :
    (∫ t : ℝ, radon2D s θ t) = ∫ xy : ℝ × ℝ, s xy := by
  let F : EuclideanSpace ℝ (Fin 2) → ℂ := fun v ↦ (s (planarEuclideanEquiv.symm v) : ℂ)
  let ν := planarEuclideanEquiv (planarUnitNormal θ)
  have hν : ‖ν‖ = 1 := norm_planarEuclideanEquiv_planarUnitNormal θ
  have hf_eucl : Integrable (s ∘ planarEuclideanEquiv.symm) volume :=
    (measurePreserving_planarEuclideanEquiv_symm.integrable_comp_emb
      planarEuclideanEquiv.symm.toHomeomorph.measurableEmbedding).mpr hs
  have hF : Integrable F volume := Complex.ofRealCLM.integrable_comp hf_eucl
  have hrad := integral_radonTransform ν hν hF
  have hbridge : (fun t : ℝ ↦ radonTransform F ν t) = fun t : ℝ ↦ (radon2D s θ t : ℂ) :=
    funext fun t ↦ radonTransform_comp_planarEuclideanEquiv_symm s θ t
  rw [hbridge] at hrad
  have hre1 : (∫ t : ℝ, (radon2D s θ t : ℂ)).re = ∫ t : ℝ, radon2D s θ t := by
    have hi : Integrable (fun t : ℝ ↦ (radon2D s θ t : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp (integrable_radon2D hs θ)
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi]
    simp only [Complex.reCLM_apply, Complex.ofReal_re]
  have hre2 : (∫ v : EuclideanSpace ℝ (Fin 2), F v).re = ∫ xy : ℝ × ℝ, s xy := by
    have his : Integrable (fun xy : ℝ × ℝ ↦ (s xy : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp hs
    rw [measurePreserving_planarEuclideanEquiv_symm.integral_comp
      planarEuclideanEquiv.symm.toHomeomorph.measurableEmbedding (fun xy : ℝ × ℝ ↦ (s xy : ℂ)),
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm his]
    simp only [Complex.reCLM_apply, Complex.ofReal_re]
  rw [← hre1, hrad, hre2]

/-- Intensity equality between any two angles `θ₁, θ₂` (eq. `\label{eq:Rtheta}`). -/
theorem radon2D_integral_eq_angle {s : ℝ × ℝ → ℝ} (hs : Integrable s volume) (θ₁ θ₂ : ℝ) :
    (∫ t : ℝ, radon2D s θ₁ t) = ∫ t : ℝ, radon2D s θ₂ t := by
  rw [radon2D_integral_eq hs θ₁, radon2D_integral_eq hs θ₂]

/-- `radon2D s θ t` coincides with `MeasureTheory.realRadonTransform` composed with
`planarEuclideanEquiv` and `unitCircleMap`. -/
theorem radon2D_eq_realRadonTransform (s : ℝ × ℝ → ℝ) (θ t : ℝ) :
    radon2D s θ t =
      realRadonTransform (s ∘ planarEuclideanEquiv.symm) (unitCircleMap θ) t := by
  rw [radon2D_apply, planarRadonTransform_apply, realRadonTransform_apply]
  congr 1 with u
  congr 1
  have hline : planarEuclideanEquiv (planarRadonLinePoint θ t u) =
      t • (unitCircleMap θ).1 + u • perpUnit2 (unitCircleMap θ).1 := by
    ext i
    fin_cases i
    · simp [planarEuclideanEquiv_apply, planarRadonLinePoint_fst, unitCircleMap_ofLp_zero,
        perpUnit2_ofLp_zero, unitCircleMap_ofLp_one]
      ring
    · simp [planarEuclideanEquiv_apply, planarRadonLinePoint_snd, unitCircleMap_ofLp_one,
        perpUnit2_ofLp_one, unitCircleMap_ofLp_zero]
  have hpt : planarRadonLinePoint θ t u =
      planarEuclideanEquiv.symm (t • (unitCircleMap θ).1 + u • perpUnit2 (unitCircleMap θ).1) := by
    rw [← hline, planarEuclideanEquiv.symm_apply_apply]
  rw [hpt]

/-- Joint `AEStronglyMeasurable` regularity of `(θ, t) ↦ radon2D s θ t` on `[0, π] × ℝ`
for any `AEStronglyMeasurable` image `s : ℝ × ℝ → ℝ`. -/
theorem aestronglyMeasurable_radon2D {s : ℝ × ℝ → ℝ} (hs : AEStronglyMeasurable s volume) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ radon2D s p.1 p.2)
      ((volume.restrict (Set.Icc (0 : ℝ) Real.pi)).prod volume) := by
  have hs_eucl : AEStronglyMeasurable (s ∘ planarEuclideanEquiv.symm) volume :=
    hs.comp_measurePreserving measurePreserving_planarEuclideanEquiv_symm
  have hreal : AEStronglyMeasurable
      (Function.uncurry (realRadonTransform (s ∘ planarEuclideanEquiv.symm))) radonMeasure2 :=
    aestronglyMeasurable_realRadonTransform hs_eucl
  have hqmp : QuasiMeasurePreserving
      (fun p : ℝ × ℝ ↦ (unitCircleMap p.1, p.2))
      ((volume.restrict (Set.Icc (0 : ℝ) Real.pi)).prod volume) radonMeasure2 := by
    have hmap : Measure.map unitCircleMap (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))) =
        Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
      map_unitCircleMap_Ioo_zero_two_pi_eq_toSphere
    have hle : volume.restrict (Set.Icc (0 : ℝ) Real.pi) ≤
        volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)) := by
      have hsub : Set.Ioo (0 : ℝ) Real.pi ⊆ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
        fun x hx ↦ ⟨hx.1, hx.2.trans (by linarith [Real.pi_pos])⟩
      calc volume.restrict (Set.Icc (0 : ℝ) Real.pi)
          = volume.restrict (Set.Ioo (0 : ℝ) Real.pi) := by
            rw [MeasureTheory.restrict_Ioo_eq_restrict_Icc]
        _ ≤ volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)) :=
            Measure.restrict_mono hsub le_rfl
    have hqmp1 : QuasiMeasurePreserving unitCircleMap
        (volume.restrict (Set.Icc (0 : ℝ) Real.pi))
        (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
      refine ⟨continuous_unitCircleMap.aemeasurable, ?_⟩
      rw [← hmap]
      exact Measure.absolutelyContinuous_of_le
        (Measure.map_mono hle continuous_unitCircleMap.measurable)
    exact hqmp1.prodMap (QuasiMeasurePreserving.id volume)
  have heq : (fun p : ℝ × ℝ ↦ radon2D s p.1 p.2) =
      (Function.uncurry (realRadonTransform (s ∘ planarEuclideanEquiv.symm))) ∘
        (fun p : ℝ × ℝ ↦ (unitCircleMap p.1, p.2)) := by
    ext p
    exact radon2D_eq_realRadonTransform s p.1 p.2
  rw [heq]
  exact hreal.comp_quasiMeasurePreserving hqmp

private lemma integrable_ofReal_mul_exp_neg_I_planar {f : ℝ × ℝ → ℝ} (hf : Integrable f volume)
    (θ σ : ℝ) :
    Integrable (fun xy : ℝ × ℝ ↦
      (f xy : ℂ) *
        Complex.exp (-Complex.I * ((σ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) : ℝ) : ℂ)))
      volume := by
  have hcont : Continuous fun xy : ℝ × ℝ ↦
      Complex.exp (-Complex.I * ((σ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) : ℝ) : ℂ)) :=
    by fun_prop
  have hbdd : ∀ xy : ℝ × ℝ,
      ‖Complex.exp (-Complex.I * ((σ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) : ℝ) : ℂ))‖ ≤
        1 := fun xy ↦ by
    have harg : -Complex.I * ((σ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) : ℝ) : ℂ) =
        ((-(σ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  exact (Complex.ofRealCLM.integrable_comp hf).mul_bdd hcont.aestronglyMeasurable
    (Eventually.of_forall hbdd)

private lemma angularFourier1D_radon2D_eq {s : ℝ × ℝ → ℝ} (hs : Integrable s volume) (θ σ : ℝ) :
    angularFourier1D (fun t : ℝ ↦ (radon2D s θ t : ℂ)) σ =
      ∫ xy : ℝ × ℝ,
        (s xy : ℂ) *
          Complex.exp (-Complex.I * ((σ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) : ℝ) : ℂ)) := by
  let F : EuclideanSpace ℝ (Fin 2) → ℂ := fun v ↦ (s (planarEuclideanEquiv.symm v) : ℂ)
  let ν := planarEuclideanEquiv (planarUnitNormal θ)
  have hν : ‖ν‖ = 1 := norm_planarEuclideanEquiv_planarUnitNormal θ
  have hf_eucl : Integrable (s ∘ planarEuclideanEquiv.symm) volume :=
    (measurePreserving_planarEuclideanEquiv_symm.integrable_comp_emb
      planarEuclideanEquiv.symm.toHomeomorph.measurableEmbedding).mpr hs
  have hF : Integrable F volume := Complex.ofRealCLM.integrable_comp hf_eucl
  have hbridge : (fun t : ℝ ↦ (radon2D s θ t : ℂ)) = radonTransform F ν :=
    funext fun t ↦ (radonTransform_comp_planarEuclideanEquiv_symm s θ t).symm
  rw [hbridge, angularFourier1D_radonTransform ν hν hF σ, angularFourierEuclidean_apply]
  rw [← measurePreserving_planarEuclideanEquiv.integral_comp
    planarEuclideanEquiv.toHomeomorph.measurableEmbedding]
  congr 1 with xy
  have hsymm : planarEuclideanEquiv.symm (planarEuclideanEquiv xy) = xy :=
    planarEuclideanEquiv.symm_apply_apply xy
  have hinner : inner ℝ (planarEuclideanEquiv xy) (σ • ν) =
      σ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) := by
    change inner ℝ (planarEuclideanEquiv xy) (σ • planarEuclideanEquiv (planarUnitNormal θ)) = _
    rw [inner_smul_right, inner_planarEuclideanEquiv_pair, planarUnitNormal_fst,
      planarUnitNormal_snd]
  dsimp only [F]
  rw [hsymm, hinner]

/-- `L^1(ℝ × ℝ)` injectivity of `radon2D` on `[0, π]`: if `radon2D s₁ θ =ᵐ[volume] radon2D s₂ θ`
for every `θ ∈ [0, π]`, then `s₁ =ᵐ[volume] s₂`. -/
theorem radon2D_ae_eq_of_eq {s₁ s₂ : ℝ × ℝ → ℝ} (hs₁ : Integrable s₁ volume)
    (hs₂ : Integrable s₂ volume)
    (h : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, radon2D s₁ θ =ᵐ[volume] radon2D s₂ θ) :
    s₁ =ᵐ[volume] s₂ := by
  let F : EuclideanSpace ℝ (Fin 2) → ℂ := fun v ↦
    ((s₁ (planarEuclideanEquiv.symm v) - s₂ (planarEuclideanEquiv.symm v) : ℝ) : ℂ)
  have hf_sub : Integrable (fun xy : ℝ × ℝ ↦ s₁ xy - s₂ xy) volume := hs₁.sub hs₂
  have hf_eucl : Integrable ((fun xy : ℝ × ℝ ↦ s₁ xy - s₂ xy) ∘ planarEuclideanEquiv.symm)
      volume :=
    (measurePreserving_planarEuclideanEquiv_symm.integrable_comp_emb
      planarEuclideanEquiv.symm.toHomeomorph.measurableEmbedding).mpr hf_sub
  have hF : Integrable F volume := Complex.ofRealCLM.integrable_comp hf_eucl
  have hfour : ∀ ξ : EuclideanSpace ℝ (Fin 2), angularFourierEuclidean F ξ = 0 := by
    intro ξ
    let x₁ := ξ.ofLp 0
    let x₂ := ξ.ofLp 1
    let z : ℂ := (x₁ : ℂ) + (x₂ : ℂ) * Complex.I
    have hz_re : z.re = x₁ := by simp [z]
    have hz_im : z.im = x₂ := by simp [z]
    have harg_mem := Complex.arg_mem_Ioc z
    obtain ⟨θ, hθ_mem, σ, hσ1, hσ2⟩ :
        ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∃ σ : ℝ,
          σ * Real.cos θ = x₁ ∧ σ * Real.sin θ = x₂ := by
      by_cases hφ : 0 ≤ Complex.arg z
      · refine ⟨Complex.arg z, ⟨hφ, harg_mem.2⟩, ‖z‖, ?_, ?_⟩
        · rw [Complex.norm_mul_cos_arg z, hz_re]
        · rw [Complex.norm_mul_sin_arg z, hz_im]
      · refine ⟨Complex.arg z + Real.pi, ⟨by linarith [harg_mem.1], by linarith⟩, -‖z‖, ?_, ?_⟩
        · rw [Real.cos_add_pi, mul_neg, neg_mul, neg_neg, Complex.norm_mul_cos_arg z, hz_re]
        · rw [Real.sin_add_pi, mul_neg, neg_mul, neg_neg, Complex.norm_mul_sin_arg z, hz_im]
    have hslice_four :
        angularFourier1D (fun t : ℝ ↦ (radon2D s₁ θ t : ℂ)) σ =
          angularFourier1D (fun t : ℝ ↦ (radon2D s₂ θ t : ℂ)) σ := by
      rw [angularFourier1D_apply, angularFourier1D_apply]
      refine integral_congr_ae ?_
      filter_upwards [h θ hθ_mem] with t ht
      rw [ht]
    rw [angularFourier1D_radon2D_eq hs₁ θ σ, angularFourier1D_radon2D_eq hs₂ θ σ] at hslice_four
    have hdiff_zero : (∫ xy : ℝ × ℝ,
        ((s₁ xy - s₂ xy : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((σ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) : ℝ) : ℂ))) =
        0 := by
      have hsub_eq : (fun xy : ℝ × ℝ ↦
          ((s₁ xy - s₂ xy : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((σ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) : ℝ) : ℂ))) =
          fun xy : ℝ × ℝ ↦
            (s₁ xy : ℂ) *
              Complex.exp (-Complex.I * ((σ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) : ℝ) : ℂ)) -
            (s₂ xy : ℂ) *
              Complex.exp
                (-Complex.I * ((σ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) : ℝ) : ℂ)) := by
        ext xy
        push_cast
        ring
      rw [hsub_eq, integral_sub (integrable_ofReal_mul_exp_neg_I_planar hs₁ θ σ)
        (integrable_ofReal_mul_exp_neg_I_planar hs₂ θ σ), hslice_four, sub_self]
    rw [angularFourierEuclidean_apply, ← measurePreserving_planarEuclideanEquiv.integral_comp
      planarEuclideanEquiv.toHomeomorph.measurableEmbedding]
    refine Eq.trans ?_ hdiff_zero
    congr 1 with xy
    have hsymm : planarEuclideanEquiv.symm (planarEuclideanEquiv xy) = xy :=
      planarEuclideanEquiv.symm_apply_apply xy
    have hxi : ξ = planarEuclideanEquiv (x₁, x₂) := by
      ext i
      fin_cases i <;> rfl
    have hinner : inner ℝ (planarEuclideanEquiv xy) ξ =
        σ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) := by
      rw [hxi, inner_planarEuclideanEquiv_pair, ← hσ1, ← hσ2]
      ring
    simp only [F, hsymm, hinner]
  have hF_zero : F =ᵐ[volume] 0 :=
    ae_eq_zero_of_integrable_of_angularFourierEuclidean_eq_zero hF hfour
  filter_upwards [measurePreserving_planarEuclideanEquiv.quasiMeasurePreserving.ae_eq_comp
    hF_zero] with xy hxy
  simp only [Function.comp_apply, F, planarEuclideanEquiv.symm_apply_apply, Pi.zero_apply,
    Complex.ofReal_eq_zero, sub_eq_zero] at hxy
  exact hxy

/-- Planar Radon transform equivariance under 2D isotropic scaling and translation
`(x, y) ↦ (a * x + b₁, a * y + b₂)` for `a > 0`. -/
theorem radon2D_comp_affine {a : ℝ} (ha : 0 < a) (b₁ b₂ : ℝ) (s : ℝ × ℝ → ℝ) (θ t : ℝ) :
    radon2D (fun xy : ℝ × ℝ ↦ a ^ 2 * s (a * xy.1 + b₁, a * xy.2 + b₂)) θ t =
      a * radon2D s θ (a * t + (b₁ * Real.cos θ + b₂ * Real.sin θ)) := by
  let t' := a * t + (b₁ * Real.cos θ + b₂ * Real.sin θ)
  let c := -b₁ * Real.sin θ + b₂ * Real.cos θ
  have hpt : ∀ u : ℝ,
      (a * (planarRadonLinePoint θ t u).1 + b₁, a * (planarRadonLinePoint θ t u).2 + b₂) =
        planarRadonLinePoint θ t' (a * u + c) := by
    intro u
    ext
    · simp only [planarRadonLinePoint_fst, t', c]
      linear_combination -b₁ * Real.cos_sq_add_sin_sq θ
    · simp only [planarRadonLinePoint_snd, t', c]
      linear_combination -b₂ * Real.cos_sq_add_sin_sq θ
  rw [radon2D_apply, planarRadonTransform_apply, radon2D_apply, planarRadonTransform_apply]
  simp_rw [hpt]
  rw [integral_const_mul,
    Measure.integral_comp_mul_left (fun v ↦ s (planarRadonLinePoint θ t' (v + c))),
    integral_add_right_eq_self (fun v ↦ s (planarRadonLinePoint θ t' v)) c,
    abs_inv, abs_of_pos ha, smul_eq_mul]
  field_simp [ha.ne']
  rfl

/-- Planar Radon transform equivariance expressed via `affineAngleFamily`. -/
theorem radon2D_comp_affineAngleFamily {a : ℝ} (ha : 0 < a) (b₁ b₂ : ℝ) (s : ℝ × ℝ → ℝ)
    (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ) :
    radon2D (fun xy : ℝ × ℝ ↦ a ^ 2 * s (a * xy.1 + b₁, a * xy.2 + b₂)) θ.1 t =
      deriv ((affineAngleFamily a b₁ b₂ ha).slice θ) t *
        radon2D s θ.1 ((affineAngleFamily a b₁ b₂ ha).slice θ t) := by
  rw [affineAngleFamily_slice, deriv_affineDiffeo1D, affineDiffeo1D_apply]
  exact radon2D_comp_affine ha b₁ b₂ s θ.1 t

/-- Second-moment identity for the planar Radon transform:
`∫ t, t^2 * radon2D f θ t = ∫ (x, y), (x cos θ + y sin θ)^2 * f (x, y)`. -/
theorem integral_sq_mul_radon2D {f : ℝ × ℝ → ℝ} (hf : Integrable f volume)
    (hf_mom : Integrable (fun xy : ℝ × ℝ ↦ (xy.1 ^ 2 + xy.2 ^ 2) * |f xy|)) (θ : ℝ) :
    (∫ t : ℝ, t ^ 2 * radon2D f θ t) =
      ∫ xy : ℝ × ℝ, (xy.1 * Real.cos θ + xy.2 * Real.sin θ) ^ 2 * f xy := by
  let F : EuclideanSpace ℝ (Fin 2) → ℂ := fun v ↦ (f (planarEuclideanEquiv.symm v) : ℂ)
  let ν := planarEuclideanEquiv (planarUnitNormal θ)
  have hν : ‖ν‖ = 1 := norm_planarEuclideanEquiv_planarUnitNormal θ
  let g : ℝ → ℂ := fun t ↦ ((t ^ 2 : ℝ) : ℂ)
  have hfg_pair : Integrable
      (fun xy : ℝ × ℝ ↦
        (f xy : ℂ) * (((xy.1 * Real.cos θ + xy.2 * Real.sin θ) ^ 2 : ℝ) : ℂ)) volume := by
    refine hf_mom.mono ?_ (Eventually.of_forall fun xy ↦ ?_)
    · exact (Complex.ofRealCLM.integrable_comp hf).aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (by fun_prop))
    · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_sq,
        abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg xy.1) (sq_nonneg xy.2))
          (abs_nonneg (f xy))),
        mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hid : (xy.1 * Real.cos θ + xy.2 * Real.sin θ) ^ 2 +
          (xy.1 * Real.sin θ - xy.2 * Real.cos θ) ^ 2 = xy.1 ^ 2 + xy.2 ^ 2 := by
        linear_combination (xy.1 ^ 2 + xy.2 ^ 2) * Real.cos_sq_add_sin_sq θ
      nlinarith [sq_nonneg (xy.1 * Real.sin θ - xy.2 * Real.cos θ)]
  have hfg : Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦ F v * g (inner ℝ v ν)) volume := by
    have hcomp : Integrable
        ((fun v : EuclideanSpace ℝ (Fin 2) ↦ F v * g (inner ℝ v ν)) ∘ planarEuclideanEquiv)
        volume := by
      refine hfg_pair.congr (Eventually.of_forall fun xy ↦ ?_)
      simp only [Function.comp_apply, F, g, planarEuclideanEquiv.symm_apply_apply]
      have hinner : inner ℝ (planarEuclideanEquiv xy) ν =
          xy.1 * Real.cos θ + xy.2 * Real.sin θ := by
        rw [inner_planarEuclideanEquiv_pair, planarUnitNormal_fst, planarUnitNormal_snd]
      rw [hinner]
    exact (measurePreserving_planarEuclideanEquiv.integrable_comp_emb
      planarEuclideanEquiv.toHomeomorph.measurableEmbedding).mp hcomp
  have hrad := integral_radonTransform_mul ν hν hfg
  have hrad_int := integrable_radonTransform_mul ν hν hfg
  have hbridge : (fun t : ℝ ↦ radonTransform F ν t * g t) =
      fun t : ℝ ↦ ((t ^ 2 * radon2D f θ t : ℝ) : ℂ) := by
    ext t
    rw [radonTransform_comp_planarEuclideanEquiv_symm, radon2D_apply]
    simp only [g]
    push_cast
    ring
  rw [hbridge] at hrad hrad_int
  have hre1 : (∫ t : ℝ, ((t ^ 2 * radon2D f θ t : ℝ) : ℂ)).re =
      ∫ t : ℝ, t ^ 2 * radon2D f θ t := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hrad_int]
    simp only [Complex.reCLM_apply, Complex.ofReal_re]
  have hre2 : (∫ v : EuclideanSpace ℝ (Fin 2), F v * g (inner ℝ v ν)).re =
      ∫ xy : ℝ × ℝ, (xy.1 * Real.cos θ + xy.2 * Real.sin θ) ^ 2 * f xy := by
    have heq_fg : (fun v : EuclideanSpace ℝ (Fin 2) ↦ F v * g (inner ℝ v ν)) =
        fun v : EuclideanSpace ℝ (Fin 2) ↦
          (f (planarEuclideanEquiv.symm v) : ℂ) *
            ((((planarEuclideanEquiv.symm v).1 * Real.cos θ +
              (planarEuclideanEquiv.symm v).2 * Real.sin θ) ^ 2 : ℝ) : ℂ) := by
      ext v
      simp only [F, g]
      have hv : v = planarEuclideanEquiv (planarEuclideanEquiv.symm v) :=
        (planarEuclideanEquiv.apply_symm_apply v).symm
      conv_lhs => rw [hv]
      rw [planarEuclideanEquiv.symm_apply_apply, inner_planarEuclideanEquiv_pair,
        planarUnitNormal_fst, planarUnitNormal_snd]
    rw [heq_fg, measurePreserving_planarEuclideanEquiv_symm.integral_comp
      planarEuclideanEquiv.symm.toHomeomorph.measurableEmbedding
      (fun xy : ℝ × ℝ ↦
        (f xy : ℂ) * (((xy.1 * Real.cos θ + xy.2 * Real.sin θ) ^ 2 : ℝ) : ℂ)),
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hfg_pair]
    congr 1 with xy
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    ring
  rw [← hre1, hrad, hre2]

/-- Quadrature compatibility identity satisfied by the Radon second moments of every planar
image with finite second moment:
`M_2(π / 4) + M_2(3π / 4) = M_2(0) + M_2(π / 2)`. -/
theorem radon2D_second_moment_quadrature {f : ℝ × ℝ → ℝ} (hf : Integrable f volume)
    (hf_mom : Integrable (fun xy : ℝ × ℝ ↦ (xy.1 ^ 2 + xy.2 ^ 2) * |f xy|)) :
    (∫ t : ℝ, t ^ 2 * radon2D f (Real.pi / 4) t) +
        (∫ t : ℝ, t ^ 2 * radon2D f (3 * Real.pi / 4) t) =
      (∫ t : ℝ, t ^ 2 * radon2D f 0 t) +
        (∫ t : ℝ, t ^ 2 * radon2D f (Real.pi / 2) t) := by
  have hint : ∀ θ : ℝ, Integrable (fun xy : ℝ × ℝ ↦
      (xy.1 * Real.cos θ + xy.2 * Real.sin θ) ^ 2 * f xy) volume := fun θ ↦ by
    refine hf_mom.mono (Continuous.aestronglyMeasurable (by fun_prop) |>.mul hf.1)
      (Eventually.of_forall fun xy ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_sq,
      abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg xy.1) (sq_nonneg xy.2))
        (abs_nonneg (f xy)))]
    have hid : (xy.1 * Real.cos θ + xy.2 * Real.sin θ) ^ 2 +
        (xy.1 * Real.sin θ - xy.2 * Real.cos θ) ^ 2 = xy.1 ^ 2 + xy.2 ^ 2 := by
      linear_combination (xy.1 ^ 2 + xy.2 ^ 2) * Real.cos_sq_add_sin_sq θ
    have hle : (xy.1 * Real.cos θ + xy.2 * Real.sin θ) ^ 2 ≤ xy.1 ^ 2 + xy.2 ^ 2 := by
      nlinarith [sq_nonneg (xy.1 * Real.sin θ - xy.2 * Real.cos θ)]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg (f xy))
  rw [integral_sq_mul_radon2D hf hf_mom (Real.pi / 4),
    integral_sq_mul_radon2D hf hf_mom (3 * Real.pi / 4),
    integral_sq_mul_radon2D hf hf_mom 0,
    integral_sq_mul_radon2D hf hf_mom (Real.pi / 2),
    ← integral_add (hint (Real.pi / 4)) (hint (3 * Real.pi / 4)),
    ← integral_add (hint 0) (hint (Real.pi / 2))]
  congr 1 with xy
  have hcos3 : Real.cos (3 * Real.pi / 4) = -Real.cos (Real.pi / 4) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub]
  have hsin3 : Real.sin (3 * Real.pi / 4) = Real.sin (Real.pi / 4) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub]
  rw [hcos3, hsin3, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_zero, Real.sin_zero,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring_nf
  rw [show Real.sqrt 2 ^ 2 = 2 from Real.sq_sqrt (by norm_num)]
  ring

/-- **Radon range obstruction witness**: for the planar Gaussian `s(x, y) = exp(-(x^2 + y^2))`
and the piecewise angle family `g` taking `g^0(t) = 2t` at `θ = 0` and `g^θ(t) = t` for
`θ ∈ (0, π]`, the transported sinogram `(g^θ)' (radon2D s θ) ∘ g^θ` preserves total slice
mass (`√π` at every angle `θ`), yet no `L^1(ℝ^2)` image `f` with finite second moment can
realize it as `radon2D f`, because `M_2(0) = (1/4) M_2(π/2)` violates the Radon second-moment
quadrature identity `M_2(π/4) + M_2(3π/4) = M_2(0) + M_2(π/2)`. -/
theorem exists_radon_range_obstruction :
    ∃ (s : ℝ × ℝ → ℝ) (g : AngleDiffeoFamily),
      Integrable s volume ∧ (∀ xy, 0 < s xy) ∧
      (∀ f : ℝ × ℝ → ℝ, Integrable f volume →
        Integrable (fun xy : ℝ × ℝ ↦ (xy.1 ^ 2 + xy.2 ^ 2) * |f xy|) volume →
        ¬ ∀ (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ),
          radon2D f θ.1 t = deriv (g.slice θ) t * radon2D s θ.1 (g.slice θ t)) := by
  classical
  let s : ℝ × ℝ → ℝ := planarGaussian 1
  have hs_pos : ∀ xy, 0 < s xy := planarGaussian_pos 1
  have hs_int : Integrable s volume := by
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume := by
      simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    have hmul : Integrable (fun xy : ℝ × ℝ ↦ Real.exp (-xy.1 ^ 2) * Real.exp (-xy.2 ^ 2)) volume :=
      h1.mul_prod h1
    refine hmul.congr (Eventually.of_forall fun xy ↦ ?_)
    simp only [s, planarGaussian_apply, ← Real.exp_add]
    congr 1
    ring
  let g0 : IncreasingDiffeo1D := affineDiffeo1D 2 0 (by norm_num)
  let g : AngleDiffeoFamily :=
    ⟨fun θ ↦ if θ.1 = 0 then g0 else 1⟩
  refine ⟨s, g, hs_int, hs_pos, ?_⟩
  rintro f hf hf_mom hmatch
  have hpi4 : Real.pi / 4 ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have h3pi4 : 3 * Real.pi / 4 ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hpi2 : Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hrad_s : ∀ θ t : ℝ, radon2D s θ t = Real.sqrt Real.pi * Real.exp (-t ^ 2) := fun θ t ↦ by
    rw [radon2D_apply, planarRadonTransform_planarGaussian, div_one, neg_one_mul]
  have hf_match : ∀ (θ : Set.Icc (0 : ℝ) Real.pi),
      (∫ t : ℝ, t ^ 2 * radon2D f θ.1 t) =
        ∫ t : ℝ, t ^ 2 * (deriv (g.slice θ) t * radon2D s θ.1 (g.slice θ t)) := by
    intro θ
    congr 1 with t
    rw [hmatch θ t]
  have hm_id : ∀ (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) (hne : θ ≠ 0),
      (∫ t : ℝ, t ^ 2 * radon2D f θ t) =
        ∫ t : ℝ, t ^ 2 * (Real.sqrt Real.pi * Real.exp (-t ^ 2)) := by
    intro θ hθ hne
    rw [hf_match ⟨θ, hθ⟩]
    congr 1 with t
    have hsl : g.slice ⟨θ, hθ⟩ = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hne
    have hder : deriv (1 : IncreasingDiffeo1D) t = 1 := by
      change deriv id t = 1
      exact congrFun deriv_id'' t
    rw [hsl, IncreasingDiffeo1D.one_apply, hder, one_mul, hrad_s]
  have hm_0 : (∫ t : ℝ, t ^ 2 * radon2D f 0 t) =
      ∫ t : ℝ, t ^ 2 * (2 * (Real.sqrt Real.pi * Real.exp (-(2 * t) ^ 2))) := by
    rw [hf_match ⟨0, h0⟩]
    congr 1 with t
    have hsl : g.slice ⟨0, h0⟩ = g0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [hsl, deriv_affineDiffeo1D, affineDiffeo1D_apply, hrad_s, add_zero]
  have hm_pos : 0 < ∫ t : ℝ, t ^ 2 * (Real.sqrt Real.pi * Real.exp (-t ^ 2)) := by
    have hint_g : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-t ^ 2)) volume := by
      have hpow : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-1 * t ^ 2)) volume := by
        simpa using integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
          (by norm_num : (-1 : ℝ) < 2)
      refine hpow.congr (Eventually.of_forall fun t ↦ ?_)
      simp
    have hint_s : Integrable (fun t : ℝ ↦ t ^ 2 * (Real.sqrt Real.pi * Real.exp (-t ^ 2)))
        volume := by
      refine (hint_g.const_mul (Real.sqrt Real.pi)).congr (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      ring
    rw [integral_pos_iff_support_of_nonneg (fun t ↦ mul_nonneg (sq_nonneg t)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)) hint_s]
    have hsub : Set.Ioi (0 : ℝ) ⊆
        Function.support (fun t : ℝ ↦ t ^ 2 * (Real.sqrt Real.pi * Real.exp (-t ^ 2))) := by
      intro t ht
      change t ^ 2 * (Real.sqrt Real.pi * Real.exp (-t ^ 2)) ≠ 0
      exact mul_ne_zero (pow_ne_zero 2 (ne_of_gt ht))
        (mul_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne' (Real.exp_pos _).ne')
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  have hm_0_eq : (∫ t : ℝ, t ^ 2 * (2 * (Real.sqrt Real.pi * Real.exp (-(2 * t) ^ 2)))) =
      (1 / 4 : ℝ) * ∫ u : ℝ, u ^ 2 * (Real.sqrt Real.pi * Real.exp (-u ^ 2)) := by
    have hrew : (fun t : ℝ ↦ t ^ 2 * (2 * (Real.sqrt Real.pi * Real.exp (-(2 * t) ^ 2)))) =
        fun t : ℝ ↦
          (1 / 2 : ℝ) * ((2 * t) ^ 2 * (Real.sqrt Real.pi * Real.exp (-(2 * t) ^ 2))) := by
      ext t
      ring
    rw [hrew, integral_const_mul,
      Measure.integral_comp_mul_left (fun u : ℝ ↦ u ^ 2 * (Real.sqrt Real.pi * Real.exp (-u ^ 2))),
      smul_eq_mul, abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have hquad := radon2D_second_moment_quadrature hf hf_mom
  rw [hm_id (Real.pi / 4) hpi4 (by positivity),
    hm_id (3 * Real.pi / 4) h3pi4 (by positivity),
    hm_id (Real.pi / 2) hpi2 (by positivity),
    hm_0, hm_0_eq] at hquad
  linarith

/-- No `L¹(ℝ)` ramp filter `w` can satisfy `𝓕 w ξ = |ξ|` for all `ξ ∈ ℝ` (see Erratum 4 on
eq. `\label{radon_inv}`, `main.tex:386–389`). -/
theorem not_exists_integrable_fourier_eq_abs :
    ¬ ∃ w : ℝ → ℂ, Integrable w volume ∧ ∀ ξ : ℝ, 𝓕 w ξ = ((|ξ| : ℝ) : ℂ) := by
  rintro ⟨w, _, hw⟩
  let C : ℝ := ∫ t : ℝ, ‖w t‖
  have hle : ‖𝓕 w (|C| + 1)‖ ≤ C := Real.norm_fourier_le_integral_norm w (|C| + 1)
  rw [hw (|C| + 1), Complex.norm_real, Real.norm_eq_abs, abs_abs,
    abs_of_pos (by positivity)] at hle
  linarith [le_abs_self C]

/-- No `L¹(ℝ)` ramp filter `w` can satisfy `angularFourier1D w ξ = |ξ|` for all `ξ ∈ ℝ`
(`main.tex:389`). -/
theorem not_exists_integrable_angularFourier1D_eq_abs :
    ¬ ∃ w : ℝ → ℂ, Integrable w volume ∧
      ∀ ξ : ℝ, angularFourier1D w ξ = ((|ξ| : ℝ) : ℂ) := by
  rintro ⟨w, _, hw⟩
  let C : ℝ := ∫ t : ℝ, ‖w t‖
  have hle : ‖angularFourier1D w (|C| + 1)‖ ≤ C := by
    rw [angularFourier1D_eq_fourier]
    exact Real.norm_fourier_le_integral_norm w ((|C| + 1) / (2 * Real.pi))
  rw [hw (|C| + 1), Complex.norm_real, Real.norm_eq_abs, abs_abs,
    abs_of_pos (by positivity)] at hle
  linarith [le_abs_self C]

/-- Unfiltered backprojection over `[0, π]`:
`radon2DBackprojection s xy = ∫ θ in Set.Icc 0 π, radon2D s θ (xy.1 * cos θ + xy.2 * sin θ)`. -/
noncomputable def radon2DBackprojection (s : ℝ × ℝ → ℝ) (xy : ℝ × ℝ) : ℝ :=
  ∫ θ in Set.Icc (0 : ℝ) Real.pi, radon2D s θ (xy.1 * Real.cos θ + xy.2 * Real.sin θ)

/-- Pointwise evaluation of `radon2DBackprojection`. -/
theorem radon2DBackprojection_apply (s : ℝ × ℝ → ℝ) (xy : ℝ × ℝ) :
    radon2DBackprojection s xy =
      ∫ θ in Set.Icc (0 : ℝ) Real.pi, radon2D s θ (xy.1 * Real.cos θ + xy.2 * Real.sin θ) :=
  rfl

private lemma unitCircleMap_add_pi_coe (θ : ℝ) :
    (unitCircleMap (θ + Real.pi)).1 = -(unitCircleMap θ).1 := by
  ext i
  fin_cases i
  · simp [unitCircleMap_ofLp_zero, Real.cos_add_pi]
  · simp [unitCircleMap_ofLp_one, Real.sin_add_pi]

private lemma inner_planarEuclideanEquiv_unitCircleMap (xy : ℝ × ℝ) (θ : ℝ) :
    inner ℝ (planarEuclideanEquiv xy) (unitCircleMap θ).1 =
      xy.1 * Real.cos θ + xy.2 * Real.sin θ := by
  have hunit : (unitCircleMap θ).1 = planarEuclideanEquiv (Real.cos θ, Real.sin θ) := by
    ext i
    fin_cases i
    · simp [unitCircleMap_ofLp_zero]
    · simp [unitCircleMap_ofLp_one]
  rw [hunit, inner_planarEuclideanEquiv_pair]

private lemma planarEuclideanEquiv_planarUnitNormal_eq_unitCircleMap (θ : ℝ) :
    planarEuclideanEquiv (planarUnitNormal θ) = (unitCircleMap θ).1 := by
  ext i
  fin_cases i
  · simp [unitCircleMap_ofLp_zero]
  · simp [unitCircleMap_ofLp_one]

private lemma radon2D_backprojection_add_pi (s : ℝ × ℝ → ℝ) (xy : ℝ × ℝ) (θ : ℝ) :
    radon2D s (θ + Real.pi) (xy.1 * Real.cos (θ + Real.pi) + xy.2 * Real.sin (θ + Real.pi)) =
      radon2D s θ (xy.1 * Real.cos θ + xy.2 * Real.sin θ) := by
  rw [radon2D_eq_realRadonTransform, radon2D_eq_realRadonTransform,
    ← inner_planarEuclideanEquiv_unitCircleMap xy (θ + Real.pi),
    ← inner_planarEuclideanEquiv_unitCircleMap xy θ]
  have hneg_u : unitCircleMap (θ + Real.pi) =
      ⟨-(unitCircleMap θ).1, by simp [norm_neg]⟩ := Subtype.ext (unitCircleMap_add_pi_coe θ)
  rw [hneg_u]
  dsimp only
  rw [inner_neg_right]
  exact realRadonTransform_neg (s ∘ planarEuclideanEquiv.symm) (unitCircleMap θ) _

/-- Relation between `[0, π]` unfiltered backprojection and `PaperLib`'s `S¹` dual Radon
transform `realDualRadonTransform`: `radon2DBackprojection s xy = (1/2) * R^* R f (x)`. -/
theorem radon2DBackprojection_eq_half_realDualRadonTransform (s : ℝ × ℝ → ℝ) (xy : ℝ × ℝ)
    (hθ_int : IntervalIntegrable
      (fun θ ↦ radon2D s θ (xy.1 * Real.cos θ + xy.2 * Real.sin θ)) volume 0 Real.pi) :
    radon2DBackprojection s xy =
      (1 / 2 : ℝ) * realDualRadonTransform (realRadonTransform (s ∘ planarEuclideanEquiv.symm))
        (planarEuclideanEquiv xy) := by
  let g : ℝ → ℝ := fun θ ↦ radon2D s θ (xy.1 * Real.cos θ + xy.2 * Real.sin θ)
  have hdual : realDualRadonTransform (realRadonTransform (s ∘ planarEuclideanEquiv.symm))
      (planarEuclideanEquiv xy) = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    rw [realDualRadonTransform_apply, integral_toSphere_two_eq_intervalIntegral]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [g]
    rw [← radon2D_eq_realRadonTransform, inner_planarEuclideanEquiv_unitCircleMap]
  have hper : IntervalIntegrable g volume Real.pi (2 * Real.pi) := by
    have hcomp := hθ_int.comp_add_right (-Real.pi)
    rw [show (0 : ℝ) - -Real.pi = Real.pi by ring,
      show Real.pi - -Real.pi = 2 * Real.pi by ring] at hcomp
    refine hcomp.congr_ae (ae_of_all _ fun θ ↦ ?_)
    have heq := radon2D_backprojection_add_pi s xy (θ + -Real.pi)
    rw [show θ + -Real.pi + Real.pi = θ by ring] at heq
    exact heq.symm
  have hsplit : (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) =
      (∫ θ in (0 : ℝ)..Real.pi, g θ) + ∫ θ in Real.pi..(2 * Real.pi), g θ :=
    (intervalIntegral.integral_add_adjacent_intervals hθ_int hper).symm
  have hpi2 : (∫ θ in Real.pi..(2 * Real.pi), g θ) = ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    have hc := intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := Real.pi)
    rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    exact radon2D_backprojection_add_pi s xy θ
  have hIcc : radon2DBackprojection s xy = ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    rw [radon2DBackprojection_apply, intervalIntegral.integral_of_le Real.pi_pos.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
  rw [hdual, hsplit, hpi2, ← hIcc]
  ring

/-- Normal-operator backprojection identity over `[0, π]`: under the hypotheses of
`realDualRadonTransform_realRadonTransform_eq_four_pi_mul_invSqrtLaplacian`,
`radon2DBackprojection s xy = 2 * π * invSqrtLaplacian (s ∘ planarEuclideanEquiv.symm) x`. -/
theorem radon2DBackprojection_eq_two_pi_mul_invSqrtLaplacian {s : ℝ × ℝ → ℝ}
    (hs : Integrable s volume)
    (hfR₂ : ∀ᵐ u ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))),
      MemLp (realRadonTransform (s ∘ planarEuclideanEquiv.symm) u) 2 volume)
    (hG : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) •
        𝓕 (fun x ↦ ((s (planarEuclideanEquiv.symm x) : ℝ) : ℂ)) ξ) volume)
    (hcont : Continuous (realDualRadonTransform
      (realRadonTransform (s ∘ planarEuclideanEquiv.symm))))
    (xy : ℝ × ℝ)
    (hθ_int : IntervalIntegrable
      (fun θ ↦ radon2D s θ (xy.1 * Real.cos θ + xy.2 * Real.sin θ)) volume 0 Real.pi) :
    radon2DBackprojection s xy =
      2 * Real.pi * invSqrtLaplacian (s ∘ planarEuclideanEquiv.symm) (planarEuclideanEquiv xy) := by
  have hs_eucl : Integrable (s ∘ planarEuclideanEquiv.symm) volume :=
    (measurePreserving_planarEuclideanEquiv_symm.integrable_comp_emb
      planarEuclideanEquiv.symm.toHomeomorph.measurableEmbedding).mpr hs
  have hnorm := realDualRadonTransform_realRadonTransform_eq_four_pi_mul_invSqrtLaplacian
    hs_eucl hfR₂ hG hcont (planarEuclideanEquiv xy)
  rw [radon2DBackprojection_eq_half_realDualRadonTransform s xy hθ_int, hnorm]
  ring

/-- Rigorous Fourier-domain polar ramp-filter Radon inversion (eq. `\label{radon_inv}` in unitary
Fourier convention): for `s ∈ L¹(ℝ²)` continuous at `xy` with integrable 2D Fourier transform
`𝓕 F ∈ L¹(ℝ²)`,
`(s xy : ℂ) = ∫ θ in Set.Icc 0 π, ∫ σ : ℝ, |σ| * exp(2πi σ (x·cos θ + y·sin θ)) *
𝓕(radon2D s θ)(σ)`. -/
theorem radon2D_fourier_ramp_inversion {s : ℝ × ℝ → ℝ} (hs : Integrable s volume)
    (hF_four : Integrable
      (𝓕 (fun v : EuclideanSpace ℝ (Fin 2) ↦ (s (planarEuclideanEquiv.symm v) : ℂ))) volume)
    {xy : ℝ × ℝ} (hs_cont : ContinuousAt s xy) :
    (s xy : ℂ) =
      ∫ θ in Set.Icc (0 : ℝ) Real.pi, ∫ σ : ℝ,
        ((|σ| : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (σ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ)) : ℝ) : ℂ) *
            Complex.I) *
          𝓕 (fun t : ℝ ↦ (radon2D s θ t : ℂ)) σ := by
  let F : EuclideanSpace ℝ (Fin 2) → ℂ := fun v ↦ (s (planarEuclideanEquiv.symm v) : ℂ)
  let x : EuclideanSpace ℝ (Fin 2) := planarEuclideanEquiv xy
  have hs_eucl : Integrable (s ∘ planarEuclideanEquiv.symm) volume :=
    (measurePreserving_planarEuclideanEquiv_symm.integrable_comp_emb
      planarEuclideanEquiv.symm.toHomeomorph.measurableEmbedding).mpr hs
  have hF : Integrable F volume := Complex.ofRealCLM.integrable_comp hs_eucl
  have hF_cont : ContinuousAt F x :=
    Complex.continuous_ofReal.continuousAt.comp
      (hs_cont.comp (by
        simpa [x] using planarEuclideanEquiv.symm.continuous.continuousAt))
  have hinv : 𝓕⁻ (𝓕 F) x = (s xy : ℂ) := by
    rw [hF.fourierInv_fourier_eq hF_four hF_cont]
    simp [F, x]
  let H : EuclideanSpace ℝ (Fin 2) → ℂ := fun ξ ↦
    Complex.exp (((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) * 𝓕 F ξ
  have hH_eq : 𝓕⁻ (𝓕 F) x = ∫ ξ : EuclideanSpace ℝ (Fin 2), H ξ := by
    rw [Real.fourierInv_eq']
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only [H]
    rw [smul_eq_mul, real_inner_comm]
  have hH_int : Integrable H volume := by
    refine hF_four.mono ?_ (Eventually.of_forall fun ξ ↦ ?_)
    · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hF_four.1
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hH_cont : Continuous H :=
    (Continuous.cexp (by fun_prop)).mul hF.continuous_fourier
  have hpolar := TauCeti.integral_eq_integral_toSphere_integral_Ioi H hH_int
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  simp_rw [hdim, pow_one, Complex.real_smul] at hpolar
  let G : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℂ := fun ω ↦
    ∫ σ in Set.Ioi (0 : ℝ), (σ : ℂ) * H (σ • ω.1)
  have hG_int : Integrable G (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
    obtain ⟨hP, _⟩ := TauCeti.integrable_and_integral_eq_integral_prod_toSphere H hH_int
    have hP' := hP.integral_prod_left
    refine hP'.congr (.of_forall fun ω ↦ ?_)
    dsimp only [G]
    rw [TauCeti.integral_volumeIoiPow _ (fun σ : ℝ ↦ H (σ • ω.1)), hdim]
    refine integral_congr_ae (.of_forall fun σ ↦ ?_)
    simp [Complex.real_smul]
  have hsph_interval : (∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, G ω
      ∂Measure.toSphere volume) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), G (unitCircleMap θ) :=
    integral_toSphere_two_eq_intervalIntegral G
  have hG_ion : IntegrableOn (G ∘ unitCircleMap) (Set.Ioo (0 : ℝ) (2 * Real.pi)) volume := by
    have hG_int' : Integrable G
        (Measure.map unitCircleMap (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)))) := by
      rwa [map_unitCircleMap_Ioo_zero_two_pi_eq_toSphere]
    exact (integrable_map_measure hG_int'.1 continuous_unitCircleMap.aemeasurable).mp hG_int'
  have hG_0_pi : IntervalIntegrable (fun θ ↦ G (unitCircleMap θ)) volume 0 Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
    exact hG_ion.mono_set fun θ hθ ↦ ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩
  have hG_pi_2pi : IntervalIntegrable (fun θ ↦ G (unitCircleMap θ)) volume Real.pi (2 * Real.pi) :=
    by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])]
      exact hG_ion.mono_set fun θ hθ ↦ ⟨Real.pi_pos.trans hθ.1, hθ.2⟩
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hG_0_pi hG_pi_2pi).symm
  have hshift : (∫ θ in Real.pi..(2 * Real.pi), G (unitCircleMap θ)) =
      ∫ θ in (0 : ℝ)..Real.pi, G (unitCircleMap (θ + Real.pi)) := by
    have hc := intervalIntegral.integral_comp_add_right
      (fun θ ↦ G (unitCircleMap θ)) Real.pi (a := 0) (b := Real.pi)
    rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hc
    exact hc.symm
  have hae_sph : ∀ᵐ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∂Measure.toSphere volume,
      IntegrableOn (fun σ : ℝ ↦ (σ : ℂ) * H (σ • ω.1)) (Set.Ioi (0 : ℝ)) volume := by
    have hlt_top : (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∫⁻ σ in Set.Ioi (0 : ℝ), ‖(σ : ℂ) * H (σ • ω.1)‖ₑ) ∂Measure.toSphere volume) < ⊤ := by
      have hl := TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := volume)
        (f := fun ξ ↦ ‖H ξ‖ₑ) hH_cont.measurable.eNorm
      rw [hdim] at hl
      have hfin : (∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ‖H ξ‖ₑ) < ⊤ := hH_int.2
      rw [hl] at hfin
      refine lt_of_le_of_lt (lintegral_mono fun ω ↦ lintegral_mono_ae ?_) hfin
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun σ hσ ↦ ?_
      rw [pow_one, eNorm_mul, eNorm_eq_nnNorm, Complex.nnNorm_real, ← eNorm_eq_nnNorm,
        Real.eNorm_eq_ofReal_abs, abs_of_pos hσ]
    have hmeas_in : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
        ‖(p.2 : ℂ) * H (p.2 • p.1.1)‖ₑ) :=
      (Continuous.measurable (by fun_prop)).eNorm
    have hae := ae_lt_top'
      (hmeas_in.lintegral_prod_right' (ν := volume.restrict (Set.Ioi 0))).aemeasurable hlt_top.ne
    filter_upwards [hae] with ω hω
    refine ⟨(Continuous.aestronglyMeasurable (by fun_prop)).restrict, hω⟩
  have hae_Ioo : ∀ᵐ θ : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))),
      IntegrableOn (fun σ : ℝ ↦ (σ : ℂ) * H (σ • (unitCircleMap θ).1)) (Set.Ioi (0 : ℝ))
        volume := by
    rw [← map_unitCircleMap_Ioo_zero_two_pi_eq_toSphere] at hae_sph
    exact ae_of_ae_map continuous_unitCircleMap.aemeasurable hae_sph
  have hae_pos : ∀ᵐ θ : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      IntegrableOn (fun σ : ℝ ↦ (σ : ℂ) * H (σ • (unitCircleMap θ).1)) (Set.Ioi (0 : ℝ))
        volume := by
    have hsub : Set.Ioo (0 : ℝ) Real.pi ⊆ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
      fun θ hθ ↦ ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩
    exact ae_mono (Measure.restrict_mono hsub le_rfl) hae_Ioo
  have hae_neg : ∀ᵐ θ : ℝ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      IntegrableOn (fun σ : ℝ ↦ (σ : ℂ) * H (σ • (unitCircleMap (θ + Real.pi)).1))
        (Set.Ioi (0 : ℝ)) volume := by
    have hsub : Set.Ioo Real.pi (2 * Real.pi) ⊆ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
      fun θ hθ ↦ ⟨Real.pi_pos.trans hθ.1, hθ.2⟩
    have hae_pi2 : ∀ᵐ θ : ℝ ∂(volume.restrict (Set.Ioo Real.pi (2 * Real.pi))),
        IntegrableOn (fun σ : ℝ ↦ (σ : ℂ) * H (σ • (unitCircleMap θ).1)) (Set.Ioi (0 : ℝ))
          volume := ae_mono (Measure.restrict_mono hsub le_rfl) hae_Ioo
    have hm_add : Measurable (fun θ : ℝ ↦ θ + Real.pi) :=
      (continuous_add_const Real.pi).measurable
    have hpre_add : (fun θ : ℝ ↦ θ + Real.pi) ⁻¹' Set.Ioo Real.pi (2 * Real.pi) =
        Set.Ioo (0 : ℝ) Real.pi := by
      ext θ; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hmap : Measure.map (fun θ : ℝ ↦ θ + Real.pi)
        (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) =
        volume.restrict (Set.Ioo Real.pi (2 * Real.pi)) := by
      rw [← hpre_add, ← Measure.restrict_map hm_add measurableSet_Ioo,
        (measurePreserving_add_right volume Real.pi).map_eq]
    rw [← hmap] at hae_pi2
    exact ae_of_ae_map hm_add.aemeasurable hae_pi2
  have hneg_part : ∀ θ : ℝ,
      G (unitCircleMap (θ + Real.pi)) =
        ∫ σ in Set.Iio (0 : ℝ), ((|σ| : ℝ) : ℂ) * H (σ • (unitCircleMap θ).1) := by
    intro θ
    dsimp only [G]
    rw [unitCircleMap_add_pi_coe]
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext σ; simp
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hneg_int : (∫ σ in Set.Ioi (0 : ℝ), (σ : ℂ) * H (σ • (-(unitCircleMap θ).1))) =
        ∫ σ in Set.Iio (0 : ℝ), ((-σ : ℝ) : ℂ) * H ((-σ) • (-(unitCircleMap θ).1)) := by
      rw [← hpre]
      exact (hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
        (fun σ : ℝ ↦ (σ : ℂ) * H (σ • (-(unitCircleMap θ).1))) (Set.Ioi 0)).symm
    rw [hneg_int]
    refine setIntegral_congr_fun measurableSet_Iio fun σ hσ ↦ ?_
    rw [neg_smul_neg, abs_of_neg hσ]
  have hG_pi_add : IntervalIntegrable (fun θ ↦ G (unitCircleMap (θ + Real.pi))) volume 0 Real.pi :=
    by
      have h := hG_pi_2pi.comp_add_right Real.pi
      rw [sub_self, show 2 * Real.pi - Real.pi = Real.pi by ring] at h
      exact h
  have hcomb := intervalIntegral.integral_add hG_0_pi hG_pi_add
  have hae_sum : ∀ᵐ θ : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) Real.pi)),
      G (unitCircleMap θ) + G (unitCircleMap (θ + Real.pi)) =
        ∫ σ : ℝ, ((|σ| : ℝ) : ℂ) * H (σ • (unitCircleMap θ).1) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [hae_pos, hae_neg] with θ hpos hneg
    have hIoi_eq : G (unitCircleMap θ) =
        ∫ σ in Set.Ioi (0 : ℝ), ((|σ| : ℝ) : ℂ) * H (σ • (unitCircleMap θ).1) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ ↦ ?_
      rw [abs_of_pos hσ]
    have hIoi_int : IntegrableOn
        (fun σ : ℝ ↦ ((|σ| : ℝ) : ℂ) * H (σ • (unitCircleMap θ).1)) (Set.Ioi (0 : ℝ)) volume :=
      hpos.congr_fun (fun σ hσ ↦ by rw [abs_of_pos hσ]) measurableSet_Ioi
    have hIio_int : IntegrableOn
        (fun σ : ℝ ↦ ((|σ| : ℝ) : ℂ) * H (σ • (unitCircleMap θ).1)) (Set.Iio (0 : ℝ)) volume := by
      have hcomp_int : IntegrableOn
          (fun σ : ℝ ↦ (σ : ℂ) * H (σ • (-(unitCircleMap θ).1))) (Set.Ioi (0 : ℝ)) volume := by
        simpa only [unitCircleMap_add_pi_coe] using hneg
      have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext σ; simp
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hneg_ion : IntegrableOn
          (fun σ : ℝ ↦ ((-σ : ℝ) : ℂ) * H ((-σ) • (-(unitCircleMap θ).1)))
          (Set.Iio (0 : ℝ)) volume := by
        rw [← hpre]
        exact (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mpr
          hcomp_int
      exact hneg_ion.congr_fun
        (fun σ hσ ↦ by dsimp only; rw [neg_smul_neg, abs_of_neg hσ]) measurableSet_Iio
    rw [hIoi_eq, hneg_part θ,
      ← setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2)
        measurableSet_Iio hIoi_int hIio_int]
    have hunion_ae : ((Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ)) : Set ℝ) =ᵐ[volume] Set.univ := by
      have hc : (Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ)) = ({(0 : ℝ)} : Set ℝ)ᶜ := by
        ext σ
        simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_compl_iff,
          Set.mem_singleton_iff, ne_iff_lt_or_gt, or_comm]
      rw [hc]
      exact MeasureTheory.ae_eq_univ.mpr (by simp)
    rw [Measure.restrict_congr_set hunion_ae, setIntegral_univ]
  have hfinal_congr :
      (∫ θ in (0 : ℝ)..Real.pi, G (unitCircleMap θ) + G (unitCircleMap (θ + Real.pi))) =
        ∫ θ in (0 : ℝ)..Real.pi,
          ∫ σ : ℝ, ((|σ| : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * (σ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ)) : ℝ) : ℂ) *
              Complex.I) *
            𝓕 (fun t : ℝ ↦ (radon2D s θ t : ℂ)) σ := by
    rw [intervalIntegral.integral_congr_ae (by
      rw [Set.uIoc_of_le Real.pi_pos.le]
      exact (ae_restrict_iff' measurableSet_Ioc).mp hae_sum)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    refine integral_congr_ae (.of_forall fun σ ↦ ?_)
    have hinner_θ : inner ℝ x (σ • (unitCircleMap θ).1) =
        σ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) := by
      rw [inner_smul_right, inner_planarEuclideanEquiv_unitCircleMap]
    have hfour_slice : 𝓕 F (σ • (unitCircleMap θ).1) =
        𝓕 (fun t : ℝ ↦ (radon2D s θ t : ℂ)) σ := by
      have hbr : (fun t : ℝ ↦ (radon2D s θ t : ℂ)) =
          radonTransform F (planarEuclideanEquiv (planarUnitNormal θ)) :=
        funext fun t ↦ (radonTransform_comp_planarEuclideanEquiv_symm s θ t).symm
      rw [hbr, fourier_radonTransform (planarEuclideanEquiv (planarUnitNormal θ))
        (norm_planarEuclideanEquiv_planarUnitNormal θ) hF σ,
        planarEuclideanEquiv_planarUnitNormal_eq_unitCircleMap]
    dsimp only [H]
    rw [hinner_θ, hfour_slice, ← mul_assoc]
  rw [← hinv, hH_eq, hpolar, hsph_interval, hsplit, hshift, ← hcomb, hfinal_congr,
    intervalIntegral.integral_of_le Real.pi_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.restrict_Ioo_eq_restrict_Icc]

/-- Real-part form of `radon2D_fourier_ramp_inversion`. -/
theorem radon2D_fourier_ramp_inversion_re {s : ℝ × ℝ → ℝ} (hs : Integrable s volume)
    (hF_four : Integrable
      (𝓕 (fun v : EuclideanSpace ℝ (Fin 2) ↦ (s (planarEuclideanEquiv.symm v) : ℂ))) volume)
    {xy : ℝ × ℝ} (hs_cont : ContinuousAt s xy) :
    s xy =
      (∫ θ in Set.Icc (0 : ℝ) Real.pi, ∫ σ : ℝ,
        ((|σ| : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (σ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ)) : ℝ) : ℂ) *
            Complex.I) *
          𝓕 (fun t : ℝ ↦ (radon2D s θ t : ℂ)) σ).re := by
  exact congrArg Complex.re (radon2D_fourier_ramp_inversion hs hF_four hs_cont)

/-- Angular-frequency Fourier ramp-filter Radon inversion (eq. `\label{radon_inv}` in signal
processing `angularFourier1D` convention, displaying the exact `1 / (4π²)` prefactor omitted in
`main.tex:387`):
`(s xy : ℂ) = (1 / (4π²)) * ∫ θ in Set.Icc 0 π, ∫ ξ : ℝ, |ξ| * exp(i ξ (x cos θ + y sin θ)) *
angularFourier1D (radon2D s θ) ξ`. -/
theorem radon2D_angularFourier_ramp_inversion {s : ℝ × ℝ → ℝ} (hs : Integrable s volume)
    (hF_four : Integrable
      (𝓕 (fun v : EuclideanSpace ℝ (Fin 2) ↦ (s (planarEuclideanEquiv.symm v) : ℂ))) volume)
    {xy : ℝ × ℝ} (hs_cont : ContinuousAt s xy) :
    (s xy : ℂ) =
      (((2 * Real.pi)⁻¹ ^ 2 : ℝ) : ℂ) *
        ∫ θ in Set.Icc (0 : ℝ) Real.pi, ∫ ξ : ℝ,
          ((|ξ| : ℝ) : ℂ) *
            Complex.exp (((ξ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) : ℝ) : ℂ) * Complex.I) *
            angularFourier1D (fun t : ℝ ↦ (radon2D s θ t : ℂ)) ξ := by
  have hunit := radon2D_fourier_ramp_inversion hs hF_four hs_cont
  rw [hunit, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ ?_
  let g : ℝ → ℂ := fun σ ↦
    ((|σ| : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * (σ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ)) : ℝ) : ℂ) *
        Complex.I) *
      𝓕 (fun t : ℝ ↦ (radon2D s θ t : ℂ)) σ
  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := h2pi_pos.ne'
  have hsub : (∫ σ : ℝ, g σ) = ∫ ξ : ℝ, (2 * Real.pi)⁻¹ • g (ξ / (2 * Real.pi)) := by
    have hcomp := Measure.integral_comp_div g (2 * Real.pi)
    rw [integral_smul, hcomp, smul_smul, abs_of_pos h2pi_pos, inv_mul_cancel₀ h2pi_ne, one_smul]
  rw [hsub, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only [g]
  rw [Complex.real_smul, angularFourier1D_eq_fourier, abs_div, abs_of_pos h2pi_pos]
  have harg : 2 * Real.pi * (ξ / (2 * Real.pi) * (xy.1 * Real.cos θ + xy.2 * Real.sin θ)) =
      ξ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) := by
    field_simp [h2pi_ne]
  rw [harg]
  push_cast
  ring

/-- Non-vacuity witness for Radon inversion (`radon2DBackprojection_eq_two_pi_mul_invSqrtLaplacian`,
`radon2D_fourier_ramp_inversion`, and `radon2D_angularFourier_ramp_inversion`) on the planar
Gaussian `s(x, y) = exp(-(x² + y²))`. -/
theorem radon2D_inversion_gaussian_witness (xy : ℝ × ℝ) :
    let s := planarGaussian 1
    radon2DBackprojection s xy =
        2 * Real.pi * invSqrtLaplacian (s ∘ planarEuclideanEquiv.symm) (planarEuclideanEquiv xy) ∧
      (s xy : ℂ) =
        ∫ θ in Set.Icc (0 : ℝ) Real.pi, ∫ σ : ℝ,
          ((|σ| : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * (σ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ)) : ℝ) : ℂ) *
              Complex.I) *
            𝓕 (fun t : ℝ ↦ (radon2D s θ t : ℂ)) σ ∧
      (s xy : ℂ) =
        (((2 * Real.pi)⁻¹ ^ 2 : ℝ) : ℂ) *
          ∫ θ in Set.Icc (0 : ℝ) Real.pi, ∫ ξ : ℝ,
            ((|ξ| : ℝ) : ℂ) *
              Complex.exp (((ξ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ) : ℝ) : ℂ) *
                Complex.I) *
              angularFourier1D (fun t : ℝ ↦ (radon2D s θ t : ℂ)) ξ := by
  let s := planarGaussian 1
  have hs_int : Integrable s volume := by
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume := by
      simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    refine (h1.mul_prod h1).congr (Eventually.of_forall fun p ↦ ?_)
    simp only [s, planarGaussian_apply, ← Real.exp_add]
    congr 1; ring
  have hs_cont : ContinuousAt s xy :=
    (Continuous.continuousAt (by simp only [s, planarGaussian_def]; fun_prop))
  have hf_eq : s ∘ planarEuclideanEquiv.symm =
      fun v : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖v‖ ^ 2) := by
    ext v
    have hnv : ‖v‖ ^ 2 = (planarEuclideanEquiv.symm v).1 ^ 2 +
        (planarEuclideanEquiv.symm v).2 ^ 2 := by
      rw [← norm_planarEuclideanEquiv_pair_sq (planarEuclideanEquiv.symm v),
        ContinuousLinearEquiv.apply_symm_apply]
    simp [s, planarGaussian_apply, hnv]
  have hf_four : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      𝓕 (fun v : EuclideanSpace ℝ (Fin 2) ↦ (s (planarEuclideanEquiv.symm v) : ℂ)) ξ =
        ((Real.pi * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
    intro ξ
    have hgf := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin 2))
      (b := 1) (by norm_num) ξ
    have hfn : (fun v : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (-1 * (‖v‖ : ℂ) ^ 2)) =
        fun v ↦ (s (planarEuclideanEquiv.symm v) : ℂ) := by
      ext v
      change Complex.exp (-1 * (‖v‖ : ℂ) ^ 2) = ((s ∘ planarEuclideanEquiv.symm) v : ℂ)
      rw [hf_eq]
      norm_cast; simp
    have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) / 2 : ℂ) = 1 := by
      rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num
    rw [hfn, hdim, div_one, Complex.cpow_one, div_one] at hgf
    rw [hgf]
    push_cast; ring_nf
  have hF_four : Integrable
      (𝓕 (fun v : EuclideanSpace ℝ (Fin 2) ↦ (s (planarEuclideanEquiv.symm v) : ℂ))) volume := by
    have hbre : (0 : ℝ) < ((Real.pi ^ 2 : ℝ) : ℂ).re := by
      simp only [Complex.ofReal_re]
      positivity
    have hg_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-((Real.pi ^ 2 : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2)) volume := by
      simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (V := EuclideanSpace ℝ (Fin 2)) (b := ((Real.pi ^ 2 : ℝ) : ℂ)) hbre 0 0
    refine (hg_int.const_mul (Real.pi : ℂ)).congr (.of_forall fun ξ ↦ ?_)
    rw [hf_four ξ]
    push_cast; ring_nf
  have hfR₂ : ∀ᵐ u ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))),
      MemLp (realRadonTransform (s ∘ planarEuclideanEquiv.symm) u) 2 volume := by
    refine .of_forall fun u ↦ ?_
    have hrad_u : realRadonTransform (s ∘ planarEuclideanEquiv.symm) u =
        fun t ↦ Real.sqrt Real.pi * Real.exp (-t ^ 2) :=
      funext fun t ↦ by
        rw [hf_eq, realRadonTransform_gaussian_eq]
    rw [hrad_u]
    refine (memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))).mpr ?_
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).const_mul Real.pi).congr
      (.of_forall fun t ↦ ?_)
    dsimp only
    symm
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.exp_nat_mul]
    congr 2; ring
  have hG : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      (TauCeti.PDE.fractionalLaplacianSymbol (-1 / 2 : ℝ) ξ : ℂ) •
        𝓕 (fun x ↦ (s (planarEuclideanEquiv.symm x) : ℂ)) ξ) volume := by
    have hfC : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (s (planarEuclideanEquiv.symm x) : ℂ)) volume := by
      change Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((s ∘ planarEuclideanEquiv.symm) x : ℂ)) volume
      rw [hf_eq]
      exact Complex.ofRealCLM.integrable_comp integrable_gaussian_two
    rw [integrable_invSqrtSymbol_smul_fourier_iff hfC]
    have hinv_norm : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        ‖ξ‖⁻¹ * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2)) volume := by
      have hm : Measurable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
          ‖ξ‖⁻¹ * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2)) :=
        (continuous_norm.measurable.inv).mul (Continuous.measurable (by fun_prop))
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      have hl := TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := volume)
        (f := fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖‖ξ‖⁻¹ * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2)‖ₑ)
        hm.eNorm
      have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by
        rw [finrank_euclideanSpace, Fintype.card_fin]
      rw [HasFiniteIntegral, hl, hdim]
      have h_in : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 1) *
            ‖‖r • ω.1‖⁻¹ * Real.exp (-Real.pi ^ 2 * ‖r • ω.1‖ ^ 2)‖ₑ) ≤
            ∫⁻ r : ℝ, ‖Real.exp (-Real.pi ^ 2 * r ^ 2)‖ₑ := by
        intro ω
        refine (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_)).trans
          (setLIntegral_le_lintegral _ _)
        have hnr : ‖r • ω.1‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp ω.2, mul_one]
        rw [pow_one, hnr, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
          abs_mul, abs_of_pos (inv_pos.mpr hr), abs_of_pos (Real.exp_pos _),
          ← ENNReal.ofReal_mul hr.le, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
      have h1d : Integrable (fun r : ℝ ↦ Real.exp (-Real.pi ^ 2 * r ^ 2)) volume := by
        simpa using integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < Real.pi ^ 2)
      refine lt_of_le_of_lt (lintegral_mono h_in) ?_
      rw [lintegral_const, toSphere_volume_two_univ]
      exact ENNReal.mul_lt_top h1d.2 ENNReal.ofReal_lt_top
    have h_eq : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        (2 * Real.pi * ‖ξ‖)⁻¹ * ‖𝓕 (fun x ↦ (s (planarEuclideanEquiv.symm x) : ℂ)) ξ‖) =
        fun ξ ↦ 2⁻¹ * (‖ξ‖⁻¹ * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2)) := by
      ext ξ
      rw [hf_four ξ, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg Real.pi_pos.le (Real.exp_pos _).le)]
      by_cases hξ : ‖ξ‖ = 0 <;> [simp [hξ]; field_simp [Real.pi_ne_zero, hξ]]
    rw [h_eq]
    exact hinv_norm.const_mul 2⁻¹
  have hcont : Continuous (realDualRadonTransform
      (realRadonTransform (s ∘ planarEuclideanEquiv.symm))) := by
    refine continuous_realDualRadonTransform ?_ ?_ (M := Real.sqrt Real.pi) ?_
    · intro x
      have heq : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          realRadonTransform (s ∘ planarEuclideanEquiv.symm) u (inner ℝ x u.1)) =
          fun u ↦ Real.sqrt Real.pi * Real.exp (-(inner ℝ x u.1) ^ 2) := by
        ext u
        rw [hf_eq, realRadonTransform_gaussian_eq]
      rw [heq]
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · intro u
      have hrad_u : realRadonTransform (s ∘ planarEuclideanEquiv.symm) u =
          fun t ↦ Real.sqrt Real.pi * Real.exp (-t ^ 2) :=
        funext fun t ↦ by
          rw [hf_eq, realRadonTransform_gaussian_eq]
      rw [hrad_u]
      fun_prop
    · intro u t
      have hrad_ut : realRadonTransform (s ∘ planarEuclideanEquiv.symm) u t =
          Real.sqrt Real.pi * Real.exp (-t ^ 2) := by
        rw [hf_eq, realRadonTransform_gaussian_eq]
      rw [hrad_ut, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
  have hθ_int : IntervalIntegrable
      (fun θ ↦ radon2D s θ (xy.1 * Real.cos θ + xy.2 * Real.sin θ)) volume 0 Real.pi := by
    have heq : (fun θ ↦ radon2D s θ (xy.1 * Real.cos θ + xy.2 * Real.sin θ)) =
        fun θ ↦ Real.sqrt Real.pi * Real.exp (-(xy.1 * Real.cos θ + xy.2 * Real.sin θ) ^ 2) := by
      ext θ
      rw [radon2D_apply, planarRadonTransform_planarGaussian, div_one, neg_one_mul]
    rw [heq]
    exact Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
  exact ⟨radon2DBackprojection_eq_two_pi_mul_invSqrtLaplacian hs_int hfR₂ hG hcont xy hθ_int,
    radon2D_fourier_ramp_inversion hs_int hF_four hs_cont,
    radon2D_angularFourier_ramp_inversion hs_int hF_four hs_cont⟩

end PlanarRadon

section Rcdt

/-- Unsigned Radon Cumulative Distribution Transform (R-CDT, eq. `\label{eq:rcdt}`,
`main.tex:401–403`): applies 1D CDT along the `t` variable of the Radon projections at each
angle `θ ∈ [0, π]`. -/
noncomputable def rcdtTransform (r s : ℝ × ℝ → ℝ) (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ) : ℝ :=
  cdt1D (radon2D s θ.1) (radon2D r θ.1) t

/-- Function-level unfolding of `rcdtTransform`. -/
theorem rcdtTransform_def (r s : ℝ × ℝ → ℝ) :
    rcdtTransform r s = fun θ t ↦ cdt1D (radon2D s θ.1) (radon2D r θ.1) t := rfl

/-- Pointwise evaluation of `rcdtTransform`. -/
@[simp, grind =]
theorem rcdtTransform_apply (r s : ℝ × ℝ → ℝ) (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ) :
    rcdtTransform r s θ t = cdt1D (radon2D s θ.1) (radon2D r θ.1) t := rfl

/-- Defining CDF equation for R-CDT (eq. `\label{eq:rcdt}`):
`∫_{-∞}^{rcdtTransform r s θ t} radon2D s θ.1 u du = ∫_{-∞}^t radon2D r θ.1 u du`. -/
theorem setIntegral_Iic_rcdtTransform {r s : ℝ × ℝ → ℝ}
    (hs_nonneg : ∀ xy, 0 ≤ s xy) (hs_int : Integrable s volume) (hs_one : ∫ xy, s xy = 1)
    (hr_pos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t : ℝ, 0 < radon2D r θ t)
    (hr_int : Integrable r volume) (hr_one : ∫ xy, r xy = 1)
    (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ) :
    (∫ u in Set.Iic (rcdtTransform r s θ t), radon2D s θ.1 u) =
      ∫ u in Set.Iic t, radon2D r θ.1 u := by
  have hs_sl_one : (∫ u : ℝ, radon2D s θ.1 u) = 1 :=
    (radon2D_integral_eq hs_int θ.1).trans hs_one
  have hr_sl_one : (∫ u : ℝ, radon2D r θ.1 u) = 1 :=
    (radon2D_integral_eq hr_int θ.1).trans hr_one
  exact setIntegral_Iic_cdt1D (fun u ↦ radon2D_nonneg hs_nonneg θ.1 u)
    (integrable_radon2D hs_int θ.1) hs_sl_one (hr_pos θ.1 θ.2) (integrable_radon2D hr_int θ.1)
    hr_sl_one t

/-- `L¹(ℝ²)` injectivity of `rcdtTransform r` for nonnegative equal-mass images (`hmass : ∫ s₁ =
∫ s₂`) and reference `r ≥ 0` with `0 < ∫ r`. -/
theorem rcdtTransform_inj_ae {r s₁ s₂ : ℝ × ℝ → ℝ}
    (hr_nonneg : ∀ xy, 0 ≤ r xy) (hr_int : Integrable r volume) (hr_pos : 0 < ∫ xy, r xy)
    (hs₁_nonneg : ∀ xy, 0 ≤ s₁ xy) (hs₁_int : Integrable s₁ volume)
    (hs₂_nonneg : ∀ xy, 0 ≤ s₂ xy) (hs₂_int : Integrable s₂ volume)
    (hmass : (∫ xy : ℝ × ℝ, s₁ xy) = ∫ xy : ℝ × ℝ, s₂ xy)
    (hcdt : ∀ θ : Set.Icc (0 : ℝ) Real.pi,
      rcdtTransform r s₁ θ =ᵐ[normDensityMeasure (radon2D r θ.1)] rcdtTransform r s₂ θ) :
    s₁ =ᵐ[volume] s₂ := by
  refine radon2D_ae_eq_of_eq hs₁_int hs₂_int fun θ hθ ↦ ?_
  exact ae_eq_of_cdt1D_ae_eq (fun t ↦ radon2D_nonneg hs₁_nonneg θ t)
    (integrable_radon2D hs₁_int θ) (fun t ↦ radon2D_nonneg hs₂_nonneg θ t)
    (integrable_radon2D hs₂_int θ) (fun t ↦ radon2D_nonneg hr_nonneg θ t)
    (integrable_radon2D hr_int θ) (by rw [radon2D_integral_eq hr_int θ]; exact hr_pos)
    (by rw [radon2D_integral_eq hs₁_int θ, radon2D_integral_eq hs₂_int θ, hmass])
    (hcdt ⟨θ, hθ⟩)

/-- `L¹(ℝ²)` injectivity of `rcdtTransform r` from equality of R-CDTs. -/
theorem rcdtTransform_inj_ae_of_eq {r s₁ s₂ : ℝ × ℝ → ℝ}
    (hr_nonneg : ∀ xy, 0 ≤ r xy) (hr_int : Integrable r volume) (hr_pos : 0 < ∫ xy, r xy)
    (hs₁_nonneg : ∀ xy, 0 ≤ s₁ xy) (hs₁_int : Integrable s₁ volume)
    (hs₂_nonneg : ∀ xy, 0 ≤ s₂ xy) (hs₂_int : Integrable s₂ volume)
    (hmass : (∫ xy : ℝ × ℝ, s₁ xy) = ∫ xy : ℝ × ℝ, s₂ xy)
    (heq : rcdtTransform r s₁ = rcdtTransform r s₂) :
    s₁ =ᵐ[volume] s₂ :=
  rcdtTransform_inj_ae hr_nonneg hr_int hr_pos hs₁_nonneg hs₁_int hs₂_nonneg hs₂_int hmass
    fun θ ↦ EventuallyEq.of_eq (congrFun heq θ)

/-- Slicewise inverse R-CDT sinogram reconstruction (eq. `\label{Radon_CDT_Inv}`,
`main.tex:415–417`): given an R-CDT `T : [0, π] → ℝ → ℝ`, computes at each `(θ, t)` the
derivative-weighted reference slice
`(genInv (T θ))'(t) * (radon2D r θ.1 (genInv (T θ) t) / ∫ r)`. -/
noncomputable def rcdtInverseSlice (r : ℝ × ℝ → ℝ) (T : Set.Icc (0 : ℝ) Real.pi → ℝ → ℝ)
    (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ) : ℝ :=
  deriv (genInv (T θ)) t * (radon2D r θ.1 (genInv (T θ) t) / ∫ u : ℝ, radon2D r θ.1 u)

/-- Pointwise evaluation of `rcdtInverseSlice`. -/
theorem rcdtInverseSlice_apply (r : ℝ × ℝ → ℝ) (T : Set.Icc (0 : ℝ) Real.pi → ℝ → ℝ)
    (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ) :
    rcdtInverseSlice r T θ t =
      deriv (genInv (T θ)) t * (radon2D r θ.1 (genInv (T θ) t) / ∫ u : ℝ, radon2D r θ.1 u) :=
  rfl

/-- Normalization simplification of `rcdtInverseSlice` when `∫ r = 1`. -/
theorem rcdtInverseSlice_of_integral_eq_one {r : ℝ × ℝ → ℝ} (hr_int : Integrable r volume)
    (hr_one : ∫ xy : ℝ × ℝ, r xy = 1) (T : Set.Icc (0 : ℝ) Real.pi → ℝ → ℝ)
    (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ) :
    rcdtInverseSlice r T θ t = deriv (genInv (T θ)) t * radon2D r θ.1 (genInv (T θ) t) := by
  rw [rcdtInverseSlice_apply, radon2D_integral_eq hr_int θ.1, hr_one, div_one]

/-- Local slicewise R-CDT inverse formula assuming continuity of `genInv (rcdtTransform r s θ)` at
`t`. -/
theorem rcdtInverseSlice_rcdtTransform_of_continuousAt {r s : ℝ × ℝ → ℝ}
    (hs_nonneg : ∀ xy, 0 ≤ s xy) (hs_int : Integrable s volume) (hs_one : ∫ xy, s xy = 1)
    (hr_pos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t : ℝ, 0 < radon2D r θ t)
    (hr_int : Integrable r volume)
    (hr_cont : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, Continuous (radon2D r θ))
    {θ : Set.Icc (0 : ℝ) Real.pi} {t : ℝ}
    (hs_cont : ContinuousAt (radon2D s θ.1) t)
    (hcont : ContinuousAt (genInv (rcdtTransform r s θ)) t) :
    rcdtInverseSlice r (rcdtTransform r s) θ t = radon2D s θ.1 t := by
  change deriv (genInv (cdt1D (radon2D s θ.1) (radon2D r θ.1))) t *
      (radon2D r θ.1 (genInv (cdt1D (radon2D s θ.1) (radon2D r θ.1)) t) /
        ∫ u : ℝ, radon2D r θ.1 u) = radon2D s θ.1 t
  have hcont' : ContinuousAt (genInv (cdt1D (radon2D s θ.1) (radon2D r θ.1))) t := hcont
  have hrec := genInv_cdt1D_mul_deriv_eq_of_continuousAt (hr_pos θ.1 θ.2)
    (integrable_radon2D hr_int θ.1) (fun u ↦ radon2D_nonneg hs_nonneg θ.1 u)
    (integrable_radon2D hs_int θ.1) hs_cont (hr_cont θ.1 θ.2).continuousAt hcont'
  have hs_sl_one : (∫ u : ℝ, radon2D s θ.1 u) = 1 :=
    (radon2D_integral_eq hs_int θ.1).trans hs_one
  rw [hs_sl_one] at hrec
  rw [← hrec]
  ring

/-- Slicewise R-CDT inverse formula (eq. `\label{Radon_CDT_Inv}`, `main.tex:415–417`): recovers
`radon2D s θ.1 t` pointwise whenever `genInv (rcdtTransform r s θ)` is differentiable at `t`. -/
theorem rcdtInverseSlice_rcdtTransform {r s : ℝ × ℝ → ℝ}
    (hs_nonneg : ∀ xy, 0 ≤ s xy) (hs_int : Integrable s volume) (hs_one : ∫ xy, s xy = 1)
    (hr_pos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t : ℝ, 0 < radon2D r θ t)
    (hr_int : Integrable r volume)
    (hr_cont : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, Continuous (radon2D r θ))
    {θ : Set.Icc (0 : ℝ) Real.pi} {t : ℝ}
    (hs_cont : ContinuousAt (radon2D s θ.1) t)
    (hdiff : DifferentiableAt ℝ (genInv (rcdtTransform r s θ)) t) :
    rcdtInverseSlice r (rcdtTransform r s) θ t = radon2D s θ.1 t :=
  rcdtInverseSlice_rcdtTransform_of_continuousAt hs_nonneg hs_int hs_one hr_pos hr_int hr_cont
    hs_cont hdiff.continuousAt

/-- Full 2D R-CDT inversion (eq. `\label{Radon_CDT_Inv}` combined with `\label{radon_inv}`):
reconstructs `(s xy : ℂ)` by polar Fourier ramp-filter inversion applied to `rcdtInverseSlice`. -/
theorem rcdtTransform_fourier_ramp_inversion {r s : ℝ × ℝ → ℝ}
    (hs_nonneg : ∀ xy, 0 ≤ s xy) (hs_int : Integrable s volume) (hs_one : ∫ xy, s xy = 1)
    (hF_four : Integrable
      (𝓕 (fun v : EuclideanSpace ℝ (Fin 2) ↦ (s (planarEuclideanEquiv.symm v) : ℂ))) volume)
    {xy : ℝ × ℝ} (hs_cont : ContinuousAt s xy)
    (hr_pos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t : ℝ, 0 < radon2D r θ t)
    (hr_int : Integrable r volume)
    (hr_cont : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, Continuous (radon2D r θ))
    (hs_sl_cont : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, Continuous (radon2D s θ))
    (hdiff : ∀ (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ),
      DifferentiableAt ℝ (genInv (rcdtTransform r s θ)) t) :
    (s xy : ℂ) =
      ∫ θ in Set.Icc (0 : ℝ) Real.pi, ∫ σ : ℝ,
        ((|σ| : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (σ * (xy.1 * Real.cos θ + xy.2 * Real.sin θ)) : ℝ) : ℂ) *
            Complex.I) *
          𝓕 (fun t : ℝ ↦
            ((if hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi then
              rcdtInverseSlice r (rcdtTransform r s) ⟨θ, hθ⟩ t else 0 : ℝ) : ℂ)) σ := by
  rw [radon2D_fourier_ramp_inversion hs_int hF_four hs_cont]
  refine setIntegral_congr_fun measurableSet_Icc fun θ hθ ↦ ?_
  have hslice : (fun t : ℝ ↦
      ((if h : θ ∈ Set.Icc (0 : ℝ) Real.pi then
        rcdtInverseSlice r (rcdtTransform r s) ⟨θ, h⟩ t else 0 : ℝ) : ℂ)) =
      fun t : ℝ ↦ (radon2D s θ t : ℂ) := by
    have hif : (fun t : ℝ ↦
        if h : θ ∈ Set.Icc (0 : ℝ) Real.pi then
          rcdtInverseSlice r (rcdtTransform r s) ⟨θ, h⟩ t else 0) =
        fun t : ℝ ↦ rcdtInverseSlice r (rcdtTransform r s) ⟨θ, hθ⟩ t := by
      simp only [hθ, dite_true]
    ext t
    rw [congrFun (congrArg (fun f : ℝ → ℝ ↦ fun u ↦ (f u : ℂ)) hif) t]
    exact congrArg Complex.ofReal
      (rcdtInverseSlice_rcdtTransform hs_nonneg hs_int hs_one hr_pos hr_int hr_cont
        (hs_sl_cont θ hθ).continuousAt (hdiff ⟨θ, hθ⟩ t))
  rw [hslice]

/-- R-CDT composition property (Property II-D.1, `main.tex:436–440`): for any `g` in
`AngleDiffeoFamily` and image `s_g` whose Radon transform satisfies
`radon2D s_g θ.1 t = deriv (g.slice θ) t * radon2D s θ.1 (g.slice θ t)`, the R-CDT of `s_g`
satisfies `rcdtTransform r s_g θ t = (g.slice θ).symm (rcdtTransform r s θ t)`. -/
theorem rcdtTransform_comp_diffeo {r s s_g : ℝ × ℝ → ℝ} (g : AngleDiffeoFamily)
    (hs_nonneg : ∀ xy, 0 ≤ s xy) (hs_int : Integrable s volume) (hs_pos : 0 < ∫ xy, s xy)
    (hr_pos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t : ℝ, 0 < radon2D r θ t)
    (hr_int : Integrable r volume)
    (hsg : ∀ (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ),
      radon2D s_g θ.1 t = deriv (g.slice θ) t * radon2D s θ.1 (g.slice θ t))
    (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ) :
    rcdtTransform r s_g θ t = (g.slice θ).symm (rcdtTransform r s θ t) := by
  have hsg_eq : radon2D s_g θ.1 =
      fun u ↦ deriv (g.slice θ) u * radon2D s θ.1 (g.slice θ u) :=
    funext (hsg θ)
  have hs_sl_pos : 0 < ∫ u : ℝ, radon2D s θ.1 u := by
    rw [radon2D_integral_eq hs_int θ.1]
    exact hs_pos
  rw [rcdtTransform_apply, hsg_eq]
  exact cdt1D_comp_diffeo (g.slice θ) (fun u ↦ radon2D_nonneg hs_nonneg θ.1 u)
    (integrable_radon2D hs_int θ.1) hs_sl_pos (hr_pos θ.1 θ.2) (integrable_radon2D hr_int θ.1) t

/-- 2-Sliced Wasserstein distance squared `SW_2^2(s₁, s₂) = ∫_{0}^{π} W_2^2(\tilde{s₁}(·, θ),
\tilde{s₂}(·, θ)) dθ` between two nonnegative images `s₁, s₂ : ℝ × ℝ → ℝ`. -/
noncomputable def slicedWassersteinDistSq (s₁ s₂ : ℝ × ℝ → ℝ) : ℝ :=
  ∫ θ in Set.Icc (0 : ℝ) Real.pi,
    (TauCeti.wassersteinEDist 2
      (normDensityMeasure (radon2D s₁ θ)) (normDensityMeasure (radon2D s₂ θ))).toReal ^ 2

/-- Definitional unfolding of `slicedWassersteinDistSq`. -/
theorem slicedWassersteinDistSq_def (s₁ s₂ : ℝ × ℝ → ℝ) :
    slicedWassersteinDistSq s₁ s₂ =
      ∫ θ in Set.Icc (0 : ℝ) Real.pi,
        (TauCeti.wassersteinEDist 2
          (normDensityMeasure (radon2D s₁ θ)) (normDensityMeasure (radon2D s₂ θ))).toReal ^ 2 :=
  rfl

/-- 2-Sliced Wasserstein distance `SW_2(s₁, s₂)` between two nonnegative images. -/
noncomputable def slicedWassersteinDist (s₁ s₂ : ℝ × ℝ → ℝ) : ℝ :=
  Real.sqrt (slicedWassersteinDistSq s₁ s₂)

/-- Definitional unfolding of `slicedWassersteinDist`. -/
theorem slicedWassersteinDist_def (s₁ s₂ : ℝ × ℝ → ℝ) :
    slicedWassersteinDist s₁ s₂ = Real.sqrt (slicedWassersteinDistSq s₁ s₂) := rfl

/-- Self-distance vanishes: `slicedWassersteinDist s s = 0`. -/
@[simp]
theorem slicedWassersteinDist_self (s : ℝ × ℝ → ℝ) :
    slicedWassersteinDist s s = 0 := by
  rw [slicedWassersteinDist_def, slicedWassersteinDistSq_def]
  have hzero : (fun θ : ℝ ↦ (TauCeti.wassersteinEDist 2
      (normDensityMeasure (radon2D s θ)) (normDensityMeasure (radon2D s θ))).toReal ^ 2) = 0 := by
    ext θ
    simp [TauCeti.wassersteinEDist_self]
  rw [hzero]
  simp

/-- Nonnegativity of `slicedWassersteinDistSq s₁ s₂`. -/
theorem slicedWassersteinDistSq_nonneg (s₁ s₂ : ℝ × ℝ → ℝ) :
    0 ≤ slicedWassersteinDistSq s₁ s₂ :=
  setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _

/-- Squared 2-Sliced Wasserstein identity. -/
theorem sq_slicedWassersteinDist (s₁ s₂ : ℝ × ℝ → ℝ) :
    slicedWassersteinDist s₁ s₂ ^ 2 = slicedWassersteinDistSq s₁ s₂ :=
  Real.sq_sqrt (slicedWassersteinDistSq_nonneg s₁ s₂)

/-- Property II-D.2 (R-CDT isometric embedding, eq. `\label{eq: rcdtembedding}`, `main.tex:454`):
for nonnegative `L^1(ℝ^2)` images `s₁, s₂` with finite second moments on every Radon slice and
normalized positive reference image `r` (`∫ r = 1`),
`SW_2^2(s₁, s₂) = ∫_0^π ∫_ℝ ((rcdtTransform r s₁ θ t - rcdtTransform r s₂ θ t) *
√(radon2D r θ t))^2`. -/
theorem slicedWassersteinDist_sq_eq_integral {r s₁ s₂ : ℝ × ℝ → ℝ}
    (hs₁_nonneg : ∀ xy, 0 ≤ s₁ xy) (hs₁_int : Integrable s₁ volume)
    (hs₁_mom : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      Integrable (fun t : ℝ ↦ radon2D s₁ θ t * t ^ 2))
    (hs₂_nonneg : ∀ xy, 0 ≤ s₂ xy) (hs₂_int : Integrable s₂ volume)
    (hs₂_mom : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      Integrable (fun t : ℝ ↦ radon2D s₂ θ t * t ^ 2))
    (hr_nonneg : ∀ xy, 0 ≤ r xy) (hr_int : Integrable r volume) (hr_one : ∫ xy, r xy = 1) :
    slicedWassersteinDist s₁ s₂ ^ 2 =
      ∫ θ in Set.Icc (0 : ℝ) Real.pi,
        ∫ t : ℝ,
          ((cdt1D (radon2D s₁ θ) (radon2D r θ) t -
            cdt1D (radon2D s₂ θ) (radon2D r θ) t) * Real.sqrt (radon2D r θ t)) ^ 2 := by
  rw [sq_slicedWassersteinDist, slicedWassersteinDistSq]
  refine setIntegral_congr_fun measurableSet_Icc fun θ hθ ↦ ?_
  exact wassersteinEDist_sq_eq_weighted_integral_cdt1D
    (fun t ↦ radon2D_nonneg hs₁_nonneg θ t) (integrable_radon2D hs₁_int θ) (hs₁_mom θ hθ)
    (fun t ↦ radon2D_nonneg hs₂_nonneg θ t) (integrable_radon2D hs₂_int θ) (hs₂_mom θ hθ)
    (fun t ↦ radon2D_nonneg hr_nonneg θ t) (integrable_radon2D hr_int θ)
    ((radon2D_integral_eq hr_int θ).trans hr_one)

end Rcdt

end Papers.arxiv_2307_15339
