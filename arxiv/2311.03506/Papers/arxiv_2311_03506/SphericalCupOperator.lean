module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Bruno Volzone, "On Gilles
   Pisier’s approach to Gaussian concentration, isoperimetry, and Poincaré-type inequalities",
   arXiv:2311.03506, https://arxiv.org/abs/2311.03506, DOI: https://doi.org/10.1214/24-ejp1104.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2311_03506.SphericalCup

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# `L²` Operator Properties of the Spherical Cup Transform

This module formalizes the `L²(ℝⁿ × ℝⁿ; ℂ)` operator properties of the spherical cup density
transform `U` in Proposition 3.2 of Bobkov and Volzone (`arXiv:2311.03506`):

* `sphericalCupDensityOp`: `U` as a bounded linear operator on `L²(ℝⁿ × ℝⁿ; ℂ)`;
* `diagSwapOp`: the unitary diagonal reflection `R(x, y) = (y, x)` on `L²(ℝⁿ × ℝⁿ; ℂ)`;
* `norm_sphericalCupDensityOp_le_one`: `‖U‖ ≤ 1`;
* `adjoint_sphericalCupDensityOp`: `⟪U f, g⟫ = ⟪f, R (U (R g))⟫` (i.e. `U^* = R U R`);
* `sphericalCupDensityOp_not_isometry_one`: explicit `n = 1` counterexample showing that `U` is a
  contraction with `U^* = R U R` rather than unitary on `L²` (documenting the erratum in
  Proposition 3.2 of `main.tex`).

## Main declarations

* `Papers.arxiv_2311_03506.sphericalCupComplex`
* `Papers.arxiv_2311_03506.sphericalCupDensityOp`
* `Papers.arxiv_2311_03506.diagSwapOp`
* `Papers.arxiv_2311_03506.norm_sphericalCupDensityOp_le_one`
* `Papers.arxiv_2311_03506.adjoint_sphericalCupDensityOp`
* `Papers.arxiv_2311_03506.sphericalCupDensityOp_not_isometry_one`

## Source correspondence

* `main.tex` (`arXiv:2311.03506`):
  - Proposition 3.2 (`norm_sphericalCupDensityOp_le_one`, `adjoint_sphericalCupDensityOp`,
    `sphericalCupDensityOp_not_isometry_one`).

## Formalization Notes

* Proposition 3.2 (`main.tex` lines 586–636) claims that the spherical cup density operator `U`
  represents a unitary operator on `L²(ℝⁿ × ℝⁿ)`. In its proof (line 629), substituting
  `(x, y) ↦ R(x, y) = (y, x)` inside `∫ f(x, y) \bar{g}(R(T_t(y, x))) dx dy` drops the outer
  reflection `R` on `g`; retaining `R` gives `U^* = R U R` (`adjoint_sphericalCupDensityOp`), not
  `U^* = U`. For `n = 1` and `f(u, v) = u exp(-(u² + v²)/2)`,
  `‖Uf‖₂² = (8 / π²) ‖f‖₂² < ‖f‖₂²` (`sphericalCupDensityOp_not_isometry_one`).
-/

public section

noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2311_03506

/-- Complex-valued spherical cup averaging operator on `(ℝⁿ × ℝⁿ) → ℂ`. -/
@[expose] def sphericalCupComplex (n : ℕ)
    (f : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℂ)
    (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((2 / Real.pi : ℝ) : ℂ) *
    ∫ t in (0 : ℝ)..(Real.pi / 2), f (sphericalInverseRotation n t q)

theorem norm_sphericalCupComplex_le {n : ℕ}
    (f : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℂ)
    (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ‖sphericalCupComplex n f q‖ ≤ sphericalCupDensity (fun p ↦ ‖f p‖) q := by
  simp only [sphericalCupComplex, sphericalCupDensity_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 / Real.pi),
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)

private theorem aestronglyMeasurable_sphericalCupDensity_norm (n : ℕ)
    (f : MeasureTheory.Lp ℂ 2
      (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) :
    AEStronglyMeasurable (sphericalCupDensity (fun p ↦ ‖(f : _ → ℂ) p‖)) volume := by
  have hf_meas : AEStronglyMeasurable (f : _ → ℂ) volume := Lp.aestronglyMeasurable f
  have h1 : AEStronglyMeasurable
      (fun q ↦ ∫ t, ‖(f : _ → ℂ) (sphericalInverseRotation n t q)‖
        ∂quarterCircleProbMeasure) volume :=
    AEStronglyMeasurable.integral_prod_right'
      ((hf_meas.norm.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_uncurry_sphericalInverseRotation n)).prod_swap)
  exact h1.congr (Eventually.of_forall fun q ↦
    (sphericalCupDensity_eq_integral_quarterCircle (fun p ↦ ‖(f : _ → ℂ) p‖) q).symm)

private theorem memLp_sphericalCupComplex_two (n : ℕ)
    (f : MeasureTheory.Lp ℂ 2
      (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) :
    MemLp (sphericalCupComplex n f) 2 volume := by
  have hf_meas : AEStronglyMeasurable (f : _ → ℂ) volume := Lp.aestronglyMeasurable f
  have hmem_norm : MemLp (sphericalCupDensity (fun p ↦ ‖(f : _ → ℂ) p‖)) 2 volume := by
    have hle := sphericalCupDensity_Lp_norm_le (n := n) hf_meas.norm (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have haes_n := aestronglyMeasurable_sphericalCupDensity_norm n f
    have hlt : eLpNorm (sphericalCupDensity (fun p ↦ ‖(f : _ → ℂ) p‖)) 2 volume < ⊤ :=
      lt_of_le_of_lt hle (Lp.memLp f).norm.eLpNorm_lt_top
    have hint_rpow : Integrable
        (fun q ↦ ‖sphericalCupDensity (fun p ↦ ‖(f : _ → ℂ) p‖) q‖ ^ (2 : ℝ)) volume := by
      refine ⟨(haes_n.norm.aemeasurable.pow_const 2).aestronglyMeasurable, ?_⟩
      have hlt' := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
        (by norm_num) (by norm_num) haes_n).mp hlt
      have hcongr : (∫⁻ q, ‖‖sphericalCupDensity (fun p ↦ ‖(f : _ → ℂ) p‖) q‖ ^ (2 : ℝ)‖ₑ) =
          ∫⁻ q, ‖sphericalCupDensity (fun p ↦ ‖(f : _ → ℂ) p‖) q‖ₑ ^ (2 : ℝ) := by
        refine lintegral_congr fun q ↦ ?_
        simp only [Real.rpow_two, ENNReal.rpow_two, eNorm_eq_nnNorm,
          Real.nnNorm_of_nonneg (sq_nonneg _)]
        rw [← ENNReal.coe_pow]
        exact congrArg ENNReal.ofNNReal (Subtype.ext rfl)
      rw [HasFiniteIntegral, hcongr]
      exact hlt'
    have h1 : MemLp
        (fun q ↦ ‖sphericalCupDensity (fun p ↦ ‖(f : _ → ℂ) p‖) q‖ ^ (2 : ℝ)) (2 / 2) volume := by
      rw [ENNReal.div_self (by norm_num) (by norm_num)]
      exact memLp_one_iff_integrable.mpr hint_rpow
    exact (memLp_norm_rpow_iff (p := 2) (q := 2) haes_n (by norm_num) (by norm_num)).mp h1
  have haes : AEStronglyMeasurable (sphericalCupComplex n f) volume := by
    have h1 : AEStronglyMeasurable
        (fun q ↦ ∫ t, (f : _ → ℂ) (sphericalInverseRotation n t q) ∂quarterCircleProbMeasure)
        volume :=
      AEStronglyMeasurable.integral_prod_right'
        ((hf_meas.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_uncurry_sphericalInverseRotation n)).prod_swap)
    refine h1.congr (Eventually.of_forall fun q ↦ ?_)
    simp only [sphericalCupComplex, quarterCircleProbMeasure_def, integral_smul_measure,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 / Real.pi), Complex.real_smul]
  exact hmem_norm.mono' haes (Eventually.of_forall fun q ↦ norm_sphericalCupComplex_le f q)

private theorem ae_rot_null_of_ae_null {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hS_meas : MeasurableSet S) (hS_zero : volume S = 0) :
    ∀ᵐ q ∂volume, ∀ᵐ t ∂quarterCircleProbMeasure, sphericalInverseRotation n t q ∉ S := by
  have : SFinite (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :=
    inferInstance
  have hmeas_prod : MeasurableSet
      {p : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) |
        sphericalInverseRotation n p.1 p.2 ∉ S} :=
    ((measurable_uncurry_sphericalInverseRotation n) hS_meas).compl
  have h1 : ∀ᵐ p ∂(quarterCircleProbMeasure.prod volume),
      sphericalInverseRotation n p.1 p.2 ∉ S :=
    (Measure.ae_prod_iff_ae_ae hmeas_prod).mpr (Eventually.of_forall fun t ↦
      (volume_preserving_sphericalInverseRotation n t).quasiMeasurePreserving.ae
        (compl_mem_ae_iff.mpr hS_zero))
  have h2 : ∀ᵐ p ∂(volume.prod quarterCircleProbMeasure),
      sphericalInverseRotation n p.2 p.1 ∉ S :=
    (Measure.measurePreserving_swap (μ := volume)
      (ν := quarterCircleProbMeasure)).quasiMeasurePreserving.ae h1
  exact (Measure.ae_prod_iff_ae_ae (hmeas_prod.preimage measurable_swap)).mp h2

private theorem ae_slice_of_ae_rot {n : ℕ}
    {f g : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (haeq : f =ᵐ[volume] g) :
    ∀ᵐ q ∂volume, ∀ᵐ t ∂quarterCircleProbMeasure,
      f (sphericalInverseRotation n t q) = g (sphericalInverseRotation n t q) := by
  let f₀ := hf_meas.mk f
  let g₀ := hg_meas.mk g
  let N := toMeasurable volume {x | f x ≠ f₀ x ∨ g x ≠ g₀ x ∨ f₀ x ≠ g₀ x}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN_zero : volume N = 0 := by
    rw [measure_toMeasurable]
    have hae_fg₀ : f₀ =ᵐ[volume] g₀ :=
      hf_meas.ae_eq_mk.symm.trans (haeq.trans hg_meas.ae_eq_mk)
    have hunion : {x | f x ≠ f₀ x ∨ g x ≠ g₀ x ∨ f₀ x ≠ g₀ x} ⊆
        {x | f x ≠ f₀ x} ∪ ({x | g x ≠ g₀ x} ∪ {x | f₀ x ≠ g₀ x}) := by
      intro x hx
      rcases hx with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    exact measure_mono_null hunion
      (measure_union_null hf_meas.ae_eq_mk (measure_union_null hg_meas.ae_eq_mk hae_fg₀))
  filter_upwards [ae_rot_null_of_ae_null hN_meas hN_zero] with q hqN
  filter_upwards [hqN] with t htN
  by_contra hne
  have hmem : sphericalInverseRotation n t q ∈ {x | f x ≠ f₀ x ∨ g x ≠ g₀ x ∨ f₀ x ≠ g₀ x} := by
    by_cases h1 : f (sphericalInverseRotation n t q) = f₀ (sphericalInverseRotation n t q)
    · by_cases h2 : g (sphericalInverseRotation n t q) = g₀ (sphericalInverseRotation n t q)
      · exact Or.inr (Or.inr fun h3 ↦ hne (h1.trans (h3.trans h2.symm)))
      · exact Or.inr (Or.inl h2)
    · exact Or.inl h1
  exact htN (subset_toMeasurable volume _ hmem)

private theorem ae_integrable_slice_Lp_two (n : ℕ)
    (f : MeasureTheory.Lp ℂ 2
      (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) :
    ∀ᵐ q ∂volume,
      Integrable (fun t ↦ (f : _ → ℂ) (sphericalInverseRotation n t q))
        quarterCircleProbMeasure := by
  have hf_meas : AEStronglyMeasurable (f : _ → ℂ) volume := Lp.aestronglyMeasurable f
  let f₀ := hf_meas.mk (f : _ → ℂ)
  have hf₀_meas : Measurable f₀ := hf_meas.stronglyMeasurable_mk.measurable
  have hnorm_f := sphericalCupDensity_ae_integrable
    (n := n) ((Lp.memLp f).integrable_norm_rpow (by norm_num) (by norm_num))
  have hae_eq := ae_slice_of_ae_rot hf_meas hf_meas.stronglyMeasurable_mk.aestronglyMeasurable
    hf_meas.ae_eq_mk
  filter_upwards [hnorm_f, hae_eq] with q hq hq_eq
  have hrot_q : Measurable (fun t ↦ sphericalInverseRotation n t q) := by
    have hcont : Continuous (fun t ↦ sphericalInverseRotation n t q) := by
      simp only [sphericalInverseRotation_apply]
      exact ((Real.continuous_cos.smul continuous_const).sub
        (Real.continuous_sin.smul continuous_const)).prodMk
        ((Real.continuous_sin.smul continuous_const).add
          (Real.continuous_cos.smul continuous_const))
    exact hcont.measurable
  have haes_q : AEStronglyMeasurable
      (fun t ↦ (f : _ → ℂ) (sphericalInverseRotation n t q)) quarterCircleProbMeasure :=
    (hf₀_meas.comp hrot_q).aestronglyMeasurable.congr
      (by filter_upwards [hq_eq] with t ht; exact ht.symm)
  have h1 : MemLp
      (fun t ↦ ‖(f : _ → ℂ) (sphericalInverseRotation n t q)‖ ^ (2 : ℝ)) (2 / 2)
      quarterCircleProbMeasure := by
    rw [ENNReal.div_self (by norm_num) (by norm_num)]
    exact memLp_one_iff_integrable.mpr (by simpa using hq)
  have hmem_q : MemLp (fun t ↦ (f : _ → ℂ) (sphericalInverseRotation n t q)) 2
      quarterCircleProbMeasure :=
    (memLp_norm_rpow_iff (p := 2) (q := 2) haes_q (by norm_num) (by norm_num)).mp h1
  exact hmem_q.integrable (by norm_num)

private theorem ae_ioc_of_ae_quarterCircle {P : ℝ → Prop}
    (h : ∀ᵐ t ∂quarterCircleProbMeasure, P t) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 (Real.pi / 2))), P t := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_iff]
  have h0 := ae_iff.mp h
  simp only [quarterCircleProbMeasure_def, smul_apply, smul_eq_mul, mul_eq_zero,
    ENNReal.ofReal_eq_zero, not_le.mpr (by positivity : (0 : ℝ) < 2 / Real.pi), false_or] at h0
  exact h0

private theorem integrable_ioc_of_quarterCircle {g : ℝ → ℂ}
    (h : Integrable g quarterCircleProbMeasure) :
    Integrable g (volume.restrict (Set.Ioc 0 (Real.pi / 2))) := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (integrable_smul_measure (by positivity : ENNReal.ofReal (2 / Real.pi) ≠ 0)
    ENNReal.ofReal_ne_top).mp h

private def sphericalCupLinearMap (n : ℕ) :
    MeasureTheory.Lp ℂ 2
      (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) →ₗ[ℂ]
    MeasureTheory.Lp ℂ 2
      (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) where
  toFun f := MemLp.toLp (sphericalCupComplex n f) (memLp_sphericalCupComplex_two n f)
  map_add' f g := by
    rw [Lp.ext_iff]
    have hae_slice := ae_slice_of_ae_rot
      (Lp.aestronglyMeasurable (f + g))
      ((Lp.aestronglyMeasurable f).add (Lp.aestronglyMeasurable g))
      (Lp.coeFn_add f g)
    have hsum : ∀ᵐ q ∂volume,
        sphericalCupComplex n (⇑(f + g)) q =
          sphericalCupComplex n f q + sphericalCupComplex n g q := by
      filter_upwards [ae_integrable_slice_Lp_two n f, ae_integrable_slice_Lp_two n g,
        hae_slice] with q hqf hqg hfg
      simp only [sphericalCupComplex,
        intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
      rw [integral_congr_ae (ae_ioc_of_ae_quarterCircle hfg)]
      simp only [Pi.add_apply]
      rw [integral_add (integrable_ioc_of_quarterCircle hqf)
        (integrable_ioc_of_quarterCircle hqg)]
      ring
    filter_upwards [(memLp_sphericalCupComplex_two n (f + g)).coeFn_toLp,
      (memLp_sphericalCupComplex_two n f).coeFn_toLp,
      (memLp_sphericalCupComplex_two n g).coeFn_toLp,
      Lp.coeFn_add (MemLp.toLp (sphericalCupComplex n f) (memLp_sphericalCupComplex_two n f))
        (MemLp.toLp (sphericalCupComplex n g) (memLp_sphericalCupComplex_two n g)),
      hsum] with q h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, h5]
  map_smul' c f := by
    rw [Lp.ext_iff]
    simp only [RingHom.id_apply]
    have hae_slice := ae_slice_of_ae_rot
      (Lp.aestronglyMeasurable (c • f))
      ((Lp.aestronglyMeasurable f).const_smul c)
      (Lp.coeFn_smul c f)
    filter_upwards [(memLp_sphericalCupComplex_two n (c • f)).coeFn_toLp,
      (memLp_sphericalCupComplex_two n f).coeFn_toLp,
      Lp.coeFn_smul c (MemLp.toLp (sphericalCupComplex n f) (memLp_sphericalCupComplex_two n f)),
      hae_slice] with q h1 h2 h3 h4
    rw [h1, h3, Pi.smul_apply, h2]
    simp only [sphericalCupComplex,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    rw [integral_congr_ae (ae_ioc_of_ae_quarterCircle h4)]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul]
    ring

/-- Bounded linear operator `U : L²(ℝⁿ × ℝⁿ; ℂ) →L[ℂ] L²(ℝⁿ × ℝⁿ; ℂ)` (Proposition 3.2). -/
def sphericalCupDensityOp (n : ℕ) :
    MeasureTheory.Lp ℂ 2
      (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) →L[ℂ]
    MeasureTheory.Lp ℂ 2
      (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :=
  LinearMap.mkContinuous (sphericalCupLinearMap n) 1
    (fun f ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
      calc
        eLpNorm (MemLp.toLp (sphericalCupComplex n f) (memLp_sphericalCupComplex_two n f))
            2 volume =
            eLpNorm (sphericalCupComplex n f) 2 volume :=
          eLpNorm_congr_ae (memLp_sphericalCupComplex_two n f).coeFn_toLp
        _ ≤ eLpNorm (sphericalCupDensity (fun p ↦ ‖(f : _ → ℂ) p‖)) 2 volume :=
            eLpNorm_mono (memLp_sphericalCupComplex_two n f).aestronglyMeasurable
              (fun q ↦ (norm_sphericalCupComplex_le f q).trans (le_abs_self _))
        _ ≤ eLpNorm (fun p ↦ ‖(f : _ → ℂ) p‖) 2 volume :=
            sphericalCupDensity_Lp_norm_le (Lp.aestronglyMeasurable f).norm (by norm_num)
        _ = eLpNorm f 2 volume := eLpNorm_norm (f : _ → ℂ) (Lp.aestronglyMeasurable f))

/-- **Proposition 3.2 (part 1, `p = 2`)**: `U` is a contraction on `L²(ℝⁿ × ℝⁿ; ℂ)`. -/
theorem norm_sphericalCupDensityOp_le_one (n : ℕ) :
    ‖sphericalCupDensityOp n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private theorem eLpNorm_diagSwap (n : ℕ)
    (f : MeasureTheory.Lp ℂ 2
      (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) :
    eLpNorm (fun q ↦ (f : _ → ℂ) (diagSwap n q)) 2 volume = eLpNorm f 2 volume := by
  have haes : AEStronglyMeasurable (fun q ↦ (f : _ → ℂ) (diagSwap n q)) volume :=
    (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
      (volume_preserving_diagSwap n).quasiMeasurePreserving
  have hl := (volume_preserving_diagSwap n).lintegral_comp_emb
    (linearEquivHomeomorph (diagSwap n)).measurableEmbedding
    (fun p ↦ ‖(f : _ → ℂ) p‖ₑ ^ (2 : ℝ≥0∞).toReal)
  simp only [eLpNorm, OfNat.ofNat_ne_zero, ↓reduceIte, ENNReal.ofNat_ne_top, eLpNorm',
    haes, Lp.aestronglyMeasurable f, hl]

/-- Membership in `L²` after diagonal reflection `R(x, y) = (y, x)`. -/
theorem memLp_diagSwap (n : ℕ)
    (f : MeasureTheory.Lp ℂ 2
      (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) :
    MemLp (fun q ↦ (f : _ → ℂ) (diagSwap n q)) 2 volume :=
  (Lp.memLp f).comp_measurePreserving (volume_preserving_diagSwap n)

/-- Underlying linear map for the diagonal reflection `R(x, y) = (y, x)` on `L²(ℝⁿ × ℝⁿ; ℂ)`. -/
@[expose] def diagSwapLinearMap (n : ℕ) :
    MeasureTheory.Lp ℂ 2
      (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) →ₗ[ℂ]
    MeasureTheory.Lp ℂ 2
      (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) where
  toFun f := (memLp_diagSwap n f).toLp (fun q ↦ (f : _ → ℂ) (diagSwap n q))
  map_add' f g := by
    ext
    filter_upwards [(memLp_diagSwap n (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_diagSwap n f).toLp _) ((memLp_diagSwap n g).toLp _),
      (memLp_diagSwap n f).coeFn_toLp, (memLp_diagSwap n g).coeFn_toLp,
      (volume_preserving_diagSwap n).quasiMeasurePreserving.ae (Lp.coeFn_add f g)]
      with q h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
  map_smul' c f := by
    ext
    filter_upwards [(memLp_diagSwap n (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_diagSwap n f).toLp _),
      (memLp_diagSwap n f).coeFn_toLp,
      (volume_preserving_diagSwap n).quasiMeasurePreserving.ae (Lp.coeFn_smul c f)]
      with q h1 h2 h3 h4
    simp only [RingHom.id_apply] at *
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]

/-- The diagonal reflection `R(x, y) = (y, x)` acting unitarily on `L²(ℝⁿ × ℝⁿ; ℂ)`. -/
@[expose] def diagSwapOp (n : ℕ) :
    MeasureTheory.Lp ℂ 2
      (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) →L[ℂ]
    MeasureTheory.Lp ℂ 2
      (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :=
  LinearMap.mkContinuous (diagSwapLinearMap n) 1
    (fun f ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
      dsimp only [diagSwapLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [eLpNorm_congr_ae (memLp_diagSwap n f).coeFn_toLp, eLpNorm_diagSwap])

private theorem diagSwapOp_ae_apply (n : ℕ)
    (g : MeasureTheory.Lp ℂ 2
      (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) :
    ∀ᵐ q ∂volume, (diagSwapOp n g : _ → ℂ) q = (g : _ → ℂ) (diagSwap n q) := by
  dsimp only [diagSwapOp, LinearMap.mkContinuous_apply, diagSwapLinearMap, LinearMap.coe_mk,
    AddHom.coe_mk]
  exact (memLp_diagSwap n g).coeFn_toLp

private theorem diagSwapOp_inner (n : ℕ)
    (f g : MeasureTheory.Lp ℂ 2
      (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) :
    inner ℂ (diagSwapOp n f) (diagSwapOp n g) = inner ℂ f g := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have h1 : (∫ q, inner ℂ ((diagSwapOp n f : _ → ℂ) q) ((diagSwapOp n g : _ → ℂ) q)) =
      ∫ q, inner ℂ ((f : _ → ℂ) (diagSwap n q)) ((g : _ → ℂ) (diagSwap n q)) := by
    refine integral_congr_ae ?_
    filter_upwards [diagSwapOp_ae_apply n f, diagSwapOp_ae_apply n g] with q hqf hqg
    rw [hqf, hqg]
  rw [h1]
  exact (volume_preserving_diagSwap n).integral_comp
    (linearEquivHomeomorph (diagSwap n)).measurableEmbedding
    (fun p ↦ inner ℂ ((f : _ → ℂ) p) ((g : _ → ℂ) p))

private theorem diagSwapOp_involutive (n : ℕ)
    (f : MeasureTheory.Lp ℂ 2
      (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) :
    diagSwapOp n (diagSwapOp n f) = f := by
  ext
  filter_upwards [diagSwapOp_ae_apply n (diagSwapOp n f),
    (volume_preserving_diagSwap n).quasiMeasurePreserving.ae (diagSwapOp_ae_apply n f)]
    with q h1 h2
  rw [h1, h2]
  rfl

private theorem sphericalRotation_eq_diagSwap_inv_conj (n : ℕ) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    sphericalRotation n t q =
      diagSwap n (sphericalInverseRotation n t (diagSwap n q)) :=
  sphericalRotation_eq_diagSwap_conj n t q

/-- **Proposition 3.2 (part 2, corrected)**: On `L²(ℝⁿ × ℝⁿ; ℂ)`, the `L²`-adjoint of `U` is
`U^* = R U R`, i.e. `⟪U f, g⟫ = ⟪f, R (U (R g))⟫` for all `f, g ∈ L²(ℝⁿ × ℝⁿ; ℂ)`. -/
theorem adjoint_sphericalCupDensityOp (n : ℕ)
    (f g : MeasureTheory.Lp ℂ 2
      (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) :
    inner ℂ (sphericalCupDensityOp n f) g =
      inner ℂ f (diagSwapOp n (sphericalCupDensityOp n (diagSwapOp n g))) := by
  have hf_meas : AEStronglyMeasurable (f : _ → ℂ) volume := Lp.aestronglyMeasurable f
  have hg_meas : AEStronglyMeasurable (g : _ → ℂ) volume := Lp.aestronglyMeasurable g
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have hcoe_f : ∀ᵐ q ∂volume,
      (sphericalCupDensityOp n f : _ → ℂ) q = sphericalCupComplex n f q :=
    (memLp_sphericalCupComplex_two n f).coeFn_toLp
  have hcoe_rhs : ∀ᵐ q ∂volume,
      (diagSwapOp n (sphericalCupDensityOp n (diagSwapOp n g)) : _ → ℂ) q =
        ((2 / Real.pi : ℝ) : ℂ) *
          ∫ t in (0 : ℝ)..(Real.pi / 2), (g : _ → ℂ) (sphericalRotation n t q) := by
    have h1 := diagSwapOp_ae_apply n (sphericalCupDensityOp n (diagSwapOp n g))
    have h2 : ∀ᵐ q ∂volume,
        (sphericalCupDensityOp n (diagSwapOp n g) : _ → ℂ) (diagSwap n q) =
          sphericalCupComplex n (diagSwapOp n g) (diagSwap n q) :=
      (volume_preserving_diagSwap n).quasiMeasurePreserving.ae
        (memLp_sphericalCupComplex_two n (diagSwapOp n g)).coeFn_toLp
    have hslice := (volume_preserving_diagSwap n).quasiMeasurePreserving.ae
      (ae_slice_of_ae_rot (Lp.aestronglyMeasurable (diagSwapOp n g))
        (hg_meas.comp_quasiMeasurePreserving
          (volume_preserving_diagSwap n).quasiMeasurePreserving)
        (diagSwapOp_ae_apply n g))
    filter_upwards [h1, h2, hslice] with q hq1 hq2 hq3
    rw [hq1, hq2]
    simp only [sphericalCupComplex,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_ioc_of_ae_quarterCircle hq3] with t ht
    rw [ht, Function.comp_apply, ← sphericalRotation_eq_diagSwap_inv_conj]
  have hintegrand_lhs :
      (∫ q, inner ℂ ((sphericalCupDensityOp n f : _ → ℂ) q) ((g : _ → ℂ) q)) =
        ∫ q, inner ℂ (sphericalCupComplex n f q) ((g : _ → ℂ) q) := by
    refine integral_congr_ae ?_
    filter_upwards [hcoe_f] with q hq
    rw [hq]
  have hintegrand_rhs :
      (∫ q, inner ℂ ((f : _ → ℂ) q)
        ((diagSwapOp n (sphericalCupDensityOp n (diagSwapOp n g)) : _ → ℂ) q)) =
        ∫ q, inner ℂ ((f : _ → ℂ) q)
          (((2 / Real.pi : ℝ) : ℂ) *
            ∫ t in (0 : ℝ)..(Real.pi / 2), (g : _ → ℂ) (sphericalRotation n t q)) := by
    refine integral_congr_ae ?_
    filter_upwards [hcoe_rhs] with q hq
    rw [hq]
  rw [hintegrand_lhs, hintegrand_rhs]
  have hf_fin : (∫⁻ q, ‖(f : _ → ℂ) q‖ₑ ^ (2 : ℝ)) < ∞ := by
    have h := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (by norm_num) (by norm_num) hf_meas).mp (Lp.eLpNorm_lt_top f)
    simpa [ENNReal.toReal_ofNat] using h
  have hg_fin : (∫⁻ q, ‖(g : _ → ℂ) q‖ₑ ^ (2 : ℝ)) < ∞ := by
    have h := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (by norm_num) (by norm_num) hg_meas).mp (Lp.eLpNorm_lt_top g)
    simpa [ENNReal.toReal_ofNat] using h
  have hint_prod : Integrable
      (Function.uncurry (fun (t : ℝ) (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        inner ℂ ((f : _ → ℂ) (sphericalInverseRotation n t q)) ((g : _ → ℂ) q)))
      (quarterCircleProbMeasure.prod volume) := by
    have haes : AEStronglyMeasurable
        (Function.uncurry (fun (t : ℝ) (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
          inner ℂ ((f : _ → ℂ) (sphericalInverseRotation n t q)) ((g : _ → ℂ) q)))
        (quarterCircleProbMeasure.prod volume) :=
      AEStronglyMeasurable.inner
        (hf_meas.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_uncurry_sphericalInverseRotation n))
        (hg_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    refine ⟨haes, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ haes.eNorm]
    have hbound : ∀ t : ℝ,
        (∫⁻ q, ‖inner ℂ ((f : _ → ℂ) (sphericalInverseRotation n t q)) ((g : _ → ℂ) q)‖ₑ) ≤
        (∫⁻ q, ‖(f : _ → ℂ) q‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∫⁻ q, ‖(g : _ → ℂ) q‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      intro t
      have hconst : ∀ q,
          ‖inner ℂ ((f : _ → ℂ) (sphericalInverseRotation n t q)) ((g : _ → ℂ) q)‖ₑ ≤
            ‖(f : _ → ℂ) (sphericalInverseRotation n t q)‖ₑ * ‖(g : _ → ℂ) q‖ₑ := by
        intro q
        simp [RCLike.inner_apply, mul_comm]
      refine (lintegral_mono hconst).trans ?_
      have hpq : Real.HolderConjugate 2 2 := by constructor <;> norm_num
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
        (hf_meas.comp_quasiMeasurePreserving
          (volume_preserving_sphericalInverseRotation n t).quasiMeasurePreserving).eNorm
        hg_meas.eNorm
      dsimp only [Function.comp_apply] at hhold
      have hinv : (∫⁻ q, ‖(f : _ → ℂ) (sphericalInverseRotation n t q)‖ₑ ^ (2 : ℝ)) =
          ∫⁻ q, ‖(f : _ → ℂ) q‖ₑ ^ (2 : ℝ) :=
        (volume_preserving_sphericalInverseRotation n t).lintegral_comp_emb
          (linearEquivHomeomorph (sphericalInverseRotation n t)).measurableEmbedding
          (fun q ↦ ‖(f : _ → ℂ) q‖ₑ ^ (2 : ℝ))
      rwa [hinv] at hhold
    refine (lintegral_mono hbound).trans_lt ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hf_fin.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hg_fin.ne)
  have h_lhs_swap :
      (∫ q, inner ℂ (sphericalCupComplex n f q) ((g : _ → ℂ) q)) =
        ∫ t, ∫ q,
          inner ℂ ((f : _ → ℂ) (sphericalInverseRotation n t q)) ((g : _ → ℂ) q)
          ∂volume ∂quarterCircleProbMeasure := by
    have h1 : (∫ q, inner ℂ (sphericalCupComplex n f q) ((g : _ → ℂ) q)) =
        ∫ q, ∫ t, Function.uncurry
          (fun (t : ℝ) (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
            inner ℂ ((f : _ → ℂ) (sphericalInverseRotation n t q)) ((g : _ → ℂ) q)) (t, q)
          ∂quarterCircleProbMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [ae_integrable_slice_Lp_two n f] with q hq
      have hq_int : ∫ t, (f : _ → ℂ) (sphericalInverseRotation n t q) ∂quarterCircleProbMeasure =
          ((2 / Real.pi : ℝ) : ℂ) *
            ∫ t in (0 : ℝ)..(Real.pi / 2), (f : _ → ℂ) (sphericalInverseRotation n t q) := by
        simp only [quarterCircleProbMeasure_def, integral_smul_measure,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
          ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 / Real.pi), Complex.real_smul]
      simp only [sphericalCupComplex, ← hq_int, Function.uncurry_apply_pair]
      have hcomm : ⟪(g : _ → ℂ) q,
          ∫ t, (f : _ → ℂ) (sphericalInverseRotation n t q) ∂quarterCircleProbMeasure⟫_ℂ =
          ∫ t, ⟪(g : _ → ℂ) q, (f : _ → ℂ) (sphericalInverseRotation n t q)⟫_ℂ
            ∂quarterCircleProbMeasure :=
        ((innerSL ℂ ((g : _ → ℂ) q)).integral_comp_comm hq).symm
      rw [← inner_conj_symm (𝕜 := ℂ)
        (∫ t, (f : _ → ℂ) (sphericalInverseRotation n t q) ∂quarterCircleProbMeasure)
        ((g : _ → ℂ) q), hcomm, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun t ↦
        inner_conj_symm (𝕜 := ℂ) ((f : _ → ℂ) (sphericalInverseRotation n t q)) ((g : _ → ℂ) q))
    rw [h1, ← integral_prod_symm _ hint_prod, integral_prod _ hint_prod]
    simp only [Function.uncurry_apply_pair]
  have h_rhs_swap :
      (∫ q, inner ℂ ((f : _ → ℂ) q)
        (((2 / Real.pi : ℝ) : ℂ) *
          ∫ t in (0 : ℝ)..(Real.pi / 2), (g : _ → ℂ) (sphericalRotation n t q))) =
        ∫ t, ∫ q,
          inner ℂ ((f : _ → ℂ) q) ((g : _ → ℂ) (sphericalRotation n t q))
          ∂volume ∂quarterCircleProbMeasure := by
    have hqmp_rot : QuasiMeasurePreserving
        (fun p : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
          sphericalRotation n p.1 p.2)
        (quarterCircleProbMeasure.prod volume) volume := by
      have h1 : (fun p : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
          sphericalRotation n p.1 p.2) =
          (diagSwap n) ∘
          (fun p : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
            sphericalInverseRotation n p.1 p.2) ∘
          (fun p : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
            (p.1, diagSwap n p.2)) := by
        funext p
        exact sphericalRotation_eq_diagSwap_inv_conj n p.1 p.2
      rw [h1]
      exact (volume_preserving_diagSwap n).quasiMeasurePreserving.comp
        ((quasiMeasurePreserving_uncurry_sphericalInverseRotation n).comp
          ((MeasurePreserving.id quarterCircleProbMeasure).prod
            (volume_preserving_diagSwap n)).quasiMeasurePreserving)
    have hint_prod_g : Integrable
        (Function.uncurry (fun (t : ℝ) (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
          inner ℂ ((f : _ → ℂ) q) ((g : _ → ℂ) (sphericalRotation n t q))))
        (quarterCircleProbMeasure.prod volume) := by
      have haes : AEStronglyMeasurable
          (Function.uncurry (fun (t : ℝ) (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
            inner ℂ ((f : _ → ℂ) q) ((g : _ → ℂ) (sphericalRotation n t q))))
          (quarterCircleProbMeasure.prod volume) :=
        AEStronglyMeasurable.inner
          (hf_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
          (hg_meas.comp_quasiMeasurePreserving hqmp_rot)
      refine ⟨haes, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ haes.eNorm]
      have hbound : ∀ t : ℝ,
          (∫⁻ q, ‖inner ℂ ((f : _ → ℂ) q) ((g : _ → ℂ) (sphericalRotation n t q))‖ₑ) ≤
          (∫⁻ q, ‖(f : _ → ℂ) q‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
            (∫⁻ q, ‖(g : _ → ℂ) q‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        intro t
        have hconst : ∀ q,
            ‖inner ℂ ((f : _ → ℂ) q) ((g : _ → ℂ) (sphericalRotation n t q))‖ₑ ≤
              ‖(f : _ → ℂ) q‖ₑ * ‖(g : _ → ℂ) (sphericalRotation n t q)‖ₑ := by
          intro q
          simp [RCLike.inner_apply, mul_comm]
        refine (lintegral_mono hconst).trans ?_
        have hpq : Real.HolderConjugate 2 2 := by constructor <;> norm_num
        have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
          hf_meas.eNorm
          (hg_meas.comp_quasiMeasurePreserving
            (volume_preserving_sphericalRotation n t).quasiMeasurePreserving).eNorm
        dsimp only [Function.comp_apply] at hhold
        have hinv : (∫⁻ q, ‖(g : _ → ℂ) (sphericalRotation n t q)‖ₑ ^ (2 : ℝ)) =
            ∫⁻ q, ‖(g : _ → ℂ) q‖ₑ ^ (2 : ℝ) :=
          (volume_preserving_sphericalRotation n t).lintegral_comp_emb
            (linearEquivHomeomorph (sphericalRotation n t)).measurableEmbedding
            (fun q ↦ ‖(g : _ → ℂ) q‖ₑ ^ (2 : ℝ))
        rwa [hinv] at hhold
      refine (lintegral_mono hbound).trans_lt ?_
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hf_fin.ne)
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hg_fin.ne)
    have hae_rot_slice : ∀ᵐ q ∂volume,
        Integrable (fun t : ℝ ↦ (g : _ → ℂ) (sphericalRotation n t q))
          quarterCircleProbMeasure := by
      have hcomp := (volume_preserving_diagSwap n).quasiMeasurePreserving.ae
        (ae_integrable_slice_Lp_two n (diagSwapOp n g))
      have hslice_g := (volume_preserving_diagSwap n).quasiMeasurePreserving.ae
        (ae_slice_of_ae_rot (Lp.aestronglyMeasurable (diagSwapOp n g))
          (hg_meas.comp_quasiMeasurePreserving
            (volume_preserving_diagSwap n).quasiMeasurePreserving)
          (diagSwapOp_ae_apply n g))
      filter_upwards [hcomp, hslice_g] with q hq1 hq2
      refine hq1.congr ?_
      filter_upwards [hq2] with t ht
      rw [ht, Function.comp_apply, ← sphericalRotation_eq_diagSwap_inv_conj]
    have h1 : (∫ q, inner ℂ ((f : _ → ℂ) q)
        (((2 / Real.pi : ℝ) : ℂ) *
          ∫ t in (0 : ℝ)..(Real.pi / 2), (g : _ → ℂ) (sphericalRotation n t q))) =
        ∫ q, ∫ t, Function.uncurry
          (fun (t : ℝ) (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
            inner ℂ ((f : _ → ℂ) q) ((g : _ → ℂ) (sphericalRotation n t q))) (t, q)
          ∂quarterCircleProbMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [hae_rot_slice] with q hq
      have hq_int : ∫ t, (g : _ → ℂ) (sphericalRotation n t q) ∂quarterCircleProbMeasure =
          ((2 / Real.pi : ℝ) : ℂ) *
            ∫ t in (0 : ℝ)..(Real.pi / 2), (g : _ → ℂ) (sphericalRotation n t q) := by
        simp only [quarterCircleProbMeasure_def, integral_smul_measure,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
          ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 / Real.pi), Complex.real_smul]
      simp only [← hq_int, Function.uncurry_apply_pair]
      rw [← integral_inner hq ((f : _ → ℂ) q)]
    rw [h1, ← integral_prod_symm _ hint_prod_g, integral_prod _ hint_prod_g]
    simp only [Function.uncurry_apply_pair]
  rw [h_lhs_swap, h_rhs_swap]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  have hmp := (volume_preserving_sphericalRotation n t).integral_comp
    (linearEquivHomeomorph (sphericalRotation n t)).measurableEmbedding
    (fun q ↦ inner ℂ ((f : _ → ℂ) (sphericalInverseRotation n t q)) ((g : _ → ℂ) q))
  rw [← hmp]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  dsimp only [Function.comp_apply]
  simp only [sphericalInverseRotation_def, LinearEquiv.symm_apply_apply]

private noncomputable def witnessFunOne :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → ℂ := fun q ↦
  ((q.1 0 * Real.exp (-((q.1 0) ^ 2 + (q.2 0) ^ 2) / 2) : ℝ) : ℂ)

private theorem continuous_witnessFunOne : Continuous witnessFunOne := by
  refine Complex.continuous_ofReal.comp (Continuous.mul ?_ (Real.continuous_exp.comp ?_))
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst
  · refine ((Continuous.add ?_ ?_).neg).div_const 2
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst).pow 2
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd).pow 2

private theorem integrable_gauss_witnessFunOne :
    Integrable
      (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        (q.1 0) ^ 2 * Real.exp (-((q.1 0) ^ 2 + (q.2 0) ^ 2))) volume := by
  have hsplit : (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      (q.1 0) ^ 2 * Real.exp (-((q.1 0) ^ 2 + (q.2 0) ^ 2))) =
      fun q ↦ ((q.1 0) ^ 2 * Real.exp (-(q.1 0) ^ 2)) * Real.exp (-(q.2 0) ^ 2) := by
    ext q
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hsplit]
  have h1 : Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦
      (u 0) ^ 2 * Real.exp (-(u 0) ^ 2)) volume := by
    have h1d : Integrable (fun x : Fin 1 → ℝ ↦ (x 0) ^ 2 * Real.exp (-(x 0) ^ 2)) volume := by
      refine ((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm.integrable_comp_emb
        (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding).mp ?_
      have hcomp : ((fun x : Fin 1 → ℝ ↦ (x 0) ^ 2 * Real.exp (-(x 0) ^ 2)) ∘
          (MeasurableEquiv.funUnique (Fin 1) ℝ).symm) =
          fun y : ℝ ↦ y ^ 2 * Real.exp (-1 * y ^ 2) := by
        ext y; simp
      rw [hcomp]
      simpa [Real.rpow_two] using
        integrable_rpow_mul_exp_neg_mul_sq (b := 1) (by norm_num) (by norm_num : (-1 : ℝ) < 2)
    exact ((PiLp.volume_preserving_toLp (Fin 1)).integrable_comp_emb
      (g := fun u : EuclideanSpace ℝ (Fin 1) ↦ (u 0) ^ 2 * Real.exp (-(u 0) ^ 2))
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurableEmbedding).mp h1d
  have h2 : Integrable (fun v : EuclideanSpace ℝ (Fin 1) ↦
      Real.exp (-(v 0) ^ 2)) volume := by
    have h1d : Integrable (fun x : Fin 1 → ℝ ↦ Real.exp (-(x 0) ^ 2)) volume := by
      refine ((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm.integrable_comp_emb
        (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding).mp ?_
      have hcomp : ((fun x : Fin 1 → ℝ ↦ Real.exp (-(x 0) ^ 2)) ∘
          (MeasurableEquiv.funUnique (Fin 1) ℝ).symm) =
          fun y : ℝ ↦ Real.exp (-1 * y ^ 2) := by
        ext y; simp
      rw [hcomp]
      exact integrable_exp_neg_mul_sq (b := 1) (by norm_num)
    exact ((PiLp.volume_preserving_toLp (Fin 1)).integrable_comp_emb
      (g := fun v : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(v 0) ^ 2))
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurableEmbedding).mp h1d
  exact h1.mul_prod h2

private theorem memLp_witnessFunOne : MemLp witnessFunOne 2 volume := by
  have hnorm_f₀ : ∀ q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      ‖witnessFunOne q‖ ^ 2 = (q.1 0) ^ 2 * Real.exp (-((q.1 0) ^ 2 + (q.2 0) ^ 2)) := by
    intro q
    simp only [witnessFunOne, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      ← Real.exp_nat_mul]
    congr 2
    ring
  refine (memLp_norm_rpow_iff (p := 2) (q := 2)
    continuous_witnessFunOne.aestronglyMeasurable (by norm_num) (by norm_num)).mp ?_
  have hrw : (fun x : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      ‖witnessFunOne x‖ ^ (2 : ℝ≥0∞).toReal) =
      fun x ↦ (x.1 0) ^ 2 * Real.exp (-((x.1 0) ^ 2 + (x.2 0) ^ 2)) := by
    ext x
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, hnorm_f₀]
  rw [hrw, ENNReal.div_self (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  exact memLp_one_iff_integrable.mpr integrable_gauss_witnessFunOne

private theorem witnessFunOne_norm_sq_relations :
    let f := memLp_witnessFunOne.toLp witnessFunOne
    ‖sphericalCupDensityOp 1 f‖ ^ 2 = (8 / Real.pi ^ 2) * ‖f‖ ^ 2 ∧ 0 < ‖f‖ ^ 2 := by
  intro f
  have hnorm_f₀ : ∀ q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      ‖witnessFunOne q‖ ^ 2 = (q.1 0) ^ 2 * Real.exp (-((q.1 0) ^ 2 + (q.2 0) ^ 2)) := by
    intro q
    simp only [witnessFunOne, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      ← Real.exp_nat_mul]
    congr 2
    ring
  have hnorm_sq_f : ‖f‖ ^ 2 =
      ∫ q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        (q.1 0) ^ 2 * Real.exp (-((q.1 0) ^ 2 + (q.2 0) ^ 2)) := by
    rw [Lp.norm_def, (Lp.memLp f).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _),
      ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
    norm_num
    refine integral_congr_ae ?_
    filter_upwards [memLp_witnessFunOne.coeFn_toLp] with q hq
    rw [hq, hnorm_f₀]
    congr 2
    ring
  refine ⟨?_, ?_⟩
  · have h_explicit : ∀ q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        sphericalCupComplex 1 witnessFunOne q =
          (((2 / Real.pi) * (q.1 0 - q.2 0) *
            Real.exp (-((q.1 0) ^ 2 + (q.2 0) ^ 2) / 2) : ℝ) : ℂ) := by
      intro q
      have hrot : ∀ t : ℝ,
          witnessFunOne (sphericalInverseRotation 1 t q) =
            (((q.1 0 * Real.cos t - q.2 0 * Real.sin t) *
              Real.exp (-((q.1 0) ^ 2 + (q.2 0) ^ 2) / 2) : ℝ) : ℂ) := by
        intro t
        have hnsq := sphericalInverseRotation_norm_sq 1 t q
        simp only [EuclideanSpace.norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Real.norm_eq_abs, sq_abs, sphericalInverseRotation_apply,
          PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hnsq
        simp only [witnessFunOne, sphericalInverseRotation_apply, PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        congr 2
        · ring
        · rw [hnsq]
      simp only [sphericalCupComplex]
      simp_rw [hrot]
      rw [intervalIntegral.integral_ofReal, ← Complex.ofReal_mul]
      congr 1
      rw [intervalIntegral.integral_mul_const]
      have hcos_int : ∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos t = 1 := by simp [integral_cos]
      have hsin_int : ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t = 1 := by simp [integral_sin]
      have hlin : (∫ t in (0 : ℝ)..(Real.pi / 2),
          (q.1 0 * Real.cos t - q.2 0 * Real.sin t)) = q.1 0 - q.2 0 := by
        rw [intervalIntegral.integral_sub
          (f := fun t ↦ q.1 0 * Real.cos t) (g := fun t ↦ q.2 0 * Real.sin t)
          ((continuous_const.mul Real.continuous_cos).intervalIntegrable 0 (Real.pi / 2))
          ((continuous_const.mul Real.continuous_sin).intervalIntegrable 0 (Real.pi / 2)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          hcos_int, hsin_int]
        ring
      rw [hlin]
      ring
    have h_ae_Uf : ∀ᵐ q ∂volume,
        (sphericalCupDensityOp 1 f : _ → ℂ) q = sphericalCupComplex 1 witnessFunOne q := by
      have h1 : (sphericalCupDensityOp 1 f : _ → ℂ) =ᵐ[volume] sphericalCupComplex 1 f :=
        (memLp_sphericalCupComplex_two 1 f).coeFn_toLp
      have hae_slice := ae_slice_of_ae_rot
        (Lp.aestronglyMeasurable f) continuous_witnessFunOne.aestronglyMeasurable
        memLp_witnessFunOne.coeFn_toLp
      have h2 : ∀ᵐ q ∂volume,
          sphericalCupComplex 1 f q = sphericalCupComplex 1 witnessFunOne q := by
        filter_upwards [hae_slice] with q hq
        simp only [sphericalCupComplex,
          intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
        rw [integral_congr_ae (ae_ioc_of_ae_quarterCircle hq)]
      filter_upwards [h1, h2] with q hq1 hq2
      exact hq1.trans hq2
    have hswap_int :
        (∫ q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
          (q.2 0) ^ 2 * Real.exp (-((q.1 0) ^ 2 + (q.2 0) ^ 2))) =
        ∫ q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
          (q.1 0) ^ 2 * Real.exp (-((q.1 0) ^ 2 + (q.2 0) ^ 2)) := by
      have hmp := (volume_preserving_diagSwap 1).integral_comp
        (linearEquivHomeomorph (diagSwap 1)).measurableEmbedding
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (q.1 0) ^ 2 * Real.exp (-((q.1 0) ^ 2 + (q.2 0) ^ 2)))
      rw [← hmp]
      refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
      simp only [diagSwap_apply, add_comm]
    have hcross_int :
        (∫ q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
          (q.1 0 * q.2 0) * Real.exp (-((q.1 0) ^ 2 + (q.2 0) ^ 2))) = 0 := by
      let negFst : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ]
          (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
        { toFun := fun q ↦ (-q.1, q.2)
          invFun := fun q ↦ (-q.1, q.2)
          map_add' := fun p q ↦ Prod.ext (neg_add _ _) rfl
          map_smul' := fun c p ↦ Prod.ext (smul_neg c p.1).symm rfl
          left_inv := fun q ↦ Prod.ext (neg_neg q.1) rfl
          right_inv := fun q ↦ Prod.ext (neg_neg q.1) rfl }
      have hmp : MeasurePreserving negFst volume volume :=
        (LinearIsometryEquiv.neg ℝ).measurePreserving.prod (MeasurePreserving.id volume)
      have hcov := hmp.integral_comp (linearEquivHomeomorph negFst).measurableEmbedding
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (q.1 0 * q.2 0) * Real.exp (-((q.1 0) ^ 2 + (q.2 0) ^ 2)))
      have hneg_eq :
          (∫ q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
            (negFst q).1 0 * (negFst q).2 0 *
              Real.exp (-(((negFst q).1 0) ^ 2 + ((negFst q).2 0) ^ 2))) =
          -(∫ q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
            (q.1 0 * q.2 0) * Real.exp (-((q.1 0) ^ 2 + (q.2 0) ^ 2))) := by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
        simp [negFst]
      linarith
    rw [Lp.norm_def, (Lp.memLp (sphericalCupDensityOp 1 f)).eLpNorm_eq_integral_rpow_norm
      (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _),
      ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
    norm_num
    have hpoint : ∀ᵐ q ∂volume,
        ‖(sphericalCupDensityOp 1 f : _ → ℂ) q‖ ^ 2 =
          (4 / Real.pi ^ 2) *
            ((q.1 0) ^ 2 * Real.exp (-((q.1 0) ^ 2 + (q.2 0) ^ 2)) +
              (q.2 0) ^ 2 * Real.exp (-((q.1 0) ^ 2 + (q.2 0) ^ 2)) -
              2 * ((q.1 0 * q.2 0) * Real.exp (-((q.1 0) ^ 2 + (q.2 0) ^ 2)))) := by
      filter_upwards [h_ae_Uf] with q hq
      rw [hq, h_explicit]
      simp only [Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Real.exp_nat_mul]
      have hexp_eq : Real.exp ((2 : ℕ) * (-((q.1 0) ^ 2 + (q.2 0) ^ 2) / 2)) =
          Real.exp (-((q.1 0) ^ 2 + (q.2 0) ^ 2)) := by
        push_cast; congr 1; ring
      rw [hexp_eq]
      ring
    have hint_swap : Integrable
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (q.2 0) ^ 2 * Real.exp (-((q.1 0) ^ 2 + (q.2 0) ^ 2))) volume := by
      have hmp := (volume_preserving_diagSwap 1).integrable_comp_emb
        (linearEquivHomeomorph (diagSwap 1)).measurableEmbedding
        (g := fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (q.1 0) ^ 2 * Real.exp (-((q.1 0) ^ 2 + (q.2 0) ^ 2)))
      refine (hmp.mpr integrable_gauss_witnessFunOne).congr (Eventually.of_forall fun q ↦ ?_)
      simp only [Function.comp_apply, diagSwap_apply]
      congr 2
      ring
    have hint_cross : Integrable
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (q.1 0 * q.2 0) * Real.exp (-((q.1 0) ^ 2 + (q.2 0) ^ 2))) volume := by
      refine (integrable_gauss_witnessFunOne.add hint_swap).mono' ?_ ?_
      · exact (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd) |>.mul
          (Real.continuous_exp.comp (((((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
            continuous_fst).pow 2).add
            (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
              continuous_snd).pow 2)).neg))).aestronglyMeasurable
      · filter_upwards with q
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have habs : |q.1 0 * q.2 0| ≤ (q.1 0) ^ 2 + (q.2 0) ^ 2 := by
          rw [abs_mul]
          nlinarith [sq_abs (q.1 0), sq_abs (q.2 0), sq_nonneg (|q.1 0| - |q.2 0|)]
        nlinarith [Real.exp_pos (-((q.1 0) ^ 2 + (q.2 0) ^ 2))]
    rw [integral_congr_ae hpoint, integral_const_mul,
      integral_sub
        (f := fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (q.1 0) ^ 2 * Real.exp (-((q.1 0) ^ 2 + (q.2 0) ^ 2)) +
            (q.2 0) ^ 2 * Real.exp (-((q.1 0) ^ 2 + (q.2 0) ^ 2)))
        (g := fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          2 * ((q.1 0 * q.2 0) * Real.exp (-((q.1 0) ^ 2 + (q.2 0) ^ 2))))
        (integrable_gauss_witnessFunOne.add hint_swap) (hint_cross.const_mul 2),
      integral_add integrable_gauss_witnessFunOne hint_swap, integral_const_mul,
      hswap_int, hcross_int, hnorm_sq_f]
    ring
  · rw [hnorm_sq_f]
    refine (integral_pos_iff_support_of_nonneg
      (fun q ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) integrable_gauss_witnessFunOne).mpr ?_
    have hsub : {q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
        q.1 0 ≠ 0} ⊆ Function.support (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (q.1 0) ^ 2 * Real.exp (-((q.1 0) ^ 2 + (q.2 0) ^ 2))) := by
      intro q hq
      simp only [Function.mem_support, ne_eq, mul_eq_zero, sq_eq_zero_iff,
        (Real.exp_pos _).ne', or_false]
      exact hq
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    have hcomp_eq : {q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) | q.1 0 ≠ 0} =
        ({u : EuclideanSpace ℝ (Fin 1) | u 0 ≠ 0} ×ˢ Set.univ) := by
      ext q; simp
    rw [hcomp_eq, Measure.volume_eq_prod, Measure.prod_prod]
    have huniv_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 1))) Set.univ := by simp
    have hfst_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 1)))
        {u : EuclideanSpace ℝ (Fin 1) | u 0 ≠ 0} := by
      have hopen : IsOpen {u : EuclideanSpace ℝ (Fin 1) | u 0 ≠ 0} :=
        isOpen_ne.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
      refine hopen.measure_pos volume ⟨EuclideanSpace.single 0 1, ?_⟩
      simp
    exact ENNReal.mul_pos hfst_pos.ne' huniv_pos.ne'

/-- **Counterexample to unitarity in Proposition 3.2 (`n = 1`)**:
For `f(u, v) = u exp(-(u² + v²)/2) ∈ L²(ℝ × ℝ; ℂ)`,
`(U f)(u, v) = (2 / π)(u - v) exp(-(u² + v²)/2)` satisfies
`‖U f‖₂² = (8 / π²) ‖f‖₂² < ‖f‖₂²`, so `U` is not unitary on `L²`. -/
theorem sphericalCupDensityOp_not_isometry_one :
    ∃ f : MeasureTheory.Lp ℂ 2
      (volume : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))),
      ‖sphericalCupDensityOp 1 f‖ ^ 2 = (8 / Real.pi ^ 2) * ‖f‖ ^ 2 ∧
      ‖sphericalCupDensityOp 1 f‖ ≠ ‖f‖ := by
  let f := memLp_witnessFunOne.toLp witnessFunOne
  obtain ⟨hsq_eq, hpos_f⟩ := witnessFunOne_norm_sq_relations
  refine ⟨f, hsq_eq, ?_⟩
  have hpi_lt : 8 / Real.pi ^ 2 < 1 := by
    have hpi3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    rw [div_lt_one (sq_pos_of_pos Real.pi_pos)]
    nlinarith
  intro heq
  rw [heq] at hsq_eq
  nlinarith

end Papers.arxiv_2311_03506
