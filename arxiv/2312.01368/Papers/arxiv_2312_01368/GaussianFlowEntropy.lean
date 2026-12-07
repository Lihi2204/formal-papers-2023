module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "HWI
   inequalities in discrete spaces via couplings", arXiv:2312.01368,
   https://arxiv.org/abs/2312.01368, DOI: https://doi.org/10.1214/24-ecp595. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01368.GaussianFisherDecay
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.InformationTheory.FisherInformation.GaussianSmoothing

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.Basic
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Entropy, Second Moments, and Fisher Monotonicity Along the Ornstein–Uhlenbeck Flow

This module proves monotonicity of `klDiv (ouFlow d t ν) (stdGaussianMeasure d)` and
`gaussianRelFisherInfo d (ouFlow d t ν)`, the dilation bridge between `ouSmoothedPDF` and
`InformationTheory.gaussianSmoothDensity`, finite second moments along `ouFlow`, and the exact
differential-entropy formula for `klDiv (ouFlow d s ν) (stdGaussianMeasure d)` at `s > 0`.

## Main declarations

* `Papers.arxiv_2312_01368.klDiv_ouFlow_le_klDiv`: data processing monotonicity of relative entropy
  along `ouFlow`.
* `Papers.arxiv_2312_01368.antitoneOn_toReal_gaussianRelFisherInfo_ouFlow`,
  `Papers.arxiv_2312_01368.intervalIntegrable_gaussianRelFisherInfo_ouFlow`: monotonicity and
  interval integrability of relative Fisher information along `ouFlow`.
* `Papers.arxiv_2312_01368.ouSmoothedPDF_eq_dilateDensity_gaussianSmoothDensity`: dilation identity
  linking `ouSmoothedPDF` and `InformationTheory.gaussianSmoothDensity`.
* `Papers.arxiv_2312_01368.hasFiniteSecondMoment_ouSmoothedPDF`: finite second moment and
  closed-form formula along `ouFlow`.
* `Papers.arxiv_2312_01368.klDiv_ouFlow_eq_shannonDiffEntropy`: integrability of `q log q`,
  finiteness of `klDiv (ouFlow d s ν) γ`, and exact formula in terms of `shannonDiffEntropy`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Pointwise
  RealInnerProductSpace Topology

namespace Papers.arxiv_2312_01368

/-! ### Part 1: Monotonicity and Interval Integrability Along `ouFlow` -/

/-- Data processing monotonicity of relative entropy along the Ornstein–Uhlenbeck semigroup:
for `0 ≤ t`, `klDiv (ouFlow d t ν) γ ≤ klDiv ν γ`. -/
theorem klDiv_ouFlow_le_klDiv {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ν] {t : ℝ} (ht : 0 ≤ t) :
    InformationTheory.klDiv (ouFlow d t ν) (stdGaussianMeasure d) ≤
      InformationTheory.klDiv ν (stdGaussianMeasure d) := by
  let γ := stdGaussianMeasure d
  have heq : γ = ouFlow d t γ := (ouFlow_stdGaussianMeasure d ht).symm
  calc InformationTheory.klDiv (ouFlow d t ν) γ
      = InformationTheory.klDiv (ouFlow d t ν) (ouFlow d t γ) := by rw [← heq]
    _ = InformationTheory.klDiv
          ((ν.prod γ).map (fun p ↦
            Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2))
          ((γ.prod γ).map (fun p ↦
            Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2)) := by
          rw [ouFlow_def, ouFlow_def]
    _ ≤ InformationTheory.klDiv (ν.prod γ) (γ.prod γ) :=
          InformationTheory.klDiv_map_le (ν.prod γ) (γ.prod γ) (by fun_prop)
    _ = InformationTheory.klDiv ν γ := by simp [γ]

/-- Antitonicity of `s ↦ (gaussianRelFisherInfo d (ouFlow d s ν)).toReal` on `[0, ∞)` whenever
`gaussianRelFisherInfo d ν ≠ ⊤`. -/
theorem antitoneOn_toReal_gaussianRelFisherInfo_ouFlow {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hI : gaussianRelFisherInfo d ν ≠ ⊤) :
    AntitoneOn (fun s ↦ (gaussianRelFisherInfo d (ouFlow d s ν)).toReal) (Ici 0) := by
  intro s hs t ht hst
  dsimp only
  have hIs : gaussianRelFisherInfo d (ouFlow d s ν) ≠ ⊤ :=
    gaussianRelFisherInfo_ouFlow_ne_top hI hs
  have hdiff : 0 ≤ t - s := sub_nonneg.mpr hst
  have hsem : ouFlow d t ν = ouFlow d (t - s) (ouFlow d s ν) := by
    rw [← ouFlow_add d hs hdiff ν]
    congr 1; ring
  rw [hsem]
  calc (gaussianRelFisherInfo d (ouFlow d (t - s) (ouFlow d s ν))).toReal
      ≤ Real.exp (-2 * (t - s)) * (gaussianRelFisherInfo d (ouFlow d s ν)).toReal :=
        gaussianRelFisherInfo_ouFlow_le hIs hdiff
    _ ≤ 1 * (gaussianRelFisherInfo d (ouFlow d s ν)).toReal := by
        gcongr
        exact Real.exp_le_one_iff.mpr (by linarith)
    _ = (gaussianRelFisherInfo d (ouFlow d s ν)).toReal := one_mul _

/-- Interval integrability of `s ↦ (gaussianRelFisherInfo d (ouFlow d s ν)).toReal` on any
`a..b` with `0 ≤ a` and `0 ≤ b` whenever `gaussianRelFisherInfo d ν ≠ ⊤`. -/
theorem intervalIntegrable_gaussianRelFisherInfo_ouFlow {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hI : gaussianRelFisherInfo d ν ≠ ⊤) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s ↦ (gaussianRelFisherInfo d (ouFlow d s ν)).toReal) volume a b := by
  refine ((antitoneOn_toReal_gaussianRelFisherInfo_ouFlow ν hI).mono ?_).intervalIntegrable
  intro x hx
  rw [Set.mem_uIcc] at hx
  rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Set.mem_Ici.mpr (by linarith)

/-! ### Part 2: Dilation Bridge to `gaussianSmoothDensity` and Second Moments -/

private lemma one_sub_exp_neg_two_mul_pos {t : ℝ} (ht : 0 < t) :
    0 < 1 - Real.exp (-2 * t) := by
  have := Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0); linarith

private lemma exp_two_mul_sub_one_pos {t : ℝ} (ht : 0 < t) :
    0 < Real.exp (2 * t) - 1 := by
  have := Real.one_lt_exp_iff.mpr (by linarith : 0 < 2 * t); linarith

private lemma ouKernelPDF_eq_dilate_isotropicGaussianPDF {d : ℕ} {s : ℝ} (hs : 0 < s)
    (u y : EuclideanSpace ℝ (Fin d)) :
    PaperLib.ProbabilityTheory.ouKernelPDF (Real.sqrt (1 - Real.exp (-2 * s))) u y =
      (Real.exp s) ^ d *
        InformationTheory.isotropicGaussianPDF (Real.exp (2 * s) - 1) (Real.exp s • u - y) := by
  let σ : ℝ := Real.sqrt (1 - Real.exp (-2 * s))
  let τ : ℝ := Real.exp (2 * s) - 1
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (one_sub_exp_neg_two_mul_pos hs)
  have hτ_pos : 0 < τ := exp_two_mul_sub_one_pos hs
  have hσ_sq : σ ^ 2 = Real.exp (-2 * s) * τ := by
    dsimp [σ, τ]
    rw [Real.sq_sqrt (one_sub_exp_neg_two_mul_pos hs).le, mul_sub, ← Real.exp_add]
    simp [mul_one]
  have h1_sub : Real.sqrt (1 - σ ^ 2) = Real.exp (-s) := by
    have hsq : 1 - σ ^ 2 = Real.exp (-s) ^ 2 := by
      dsimp [σ]
      rw [Real.sq_sqrt (one_sub_exp_neg_two_mul_pos hs).le, sub_sub_cancel,
        ← Real.exp_nat_mul]
      congr 1; ring
    rw [hsq, Real.sqrt_sq (Real.exp_pos (-s)).le]
  have hdiff_vec : u - Real.exp (-s) • y = Real.exp (-s) • (Real.exp s • u - y) := by
    rw [smul_sub, smul_smul, ← Real.exp_add]
    simp
  have hnorm : ‖u - Real.exp (-s) • y‖ ^ 2 / (2 * σ ^ 2) =
      ‖Real.exp s • u - y‖ ^ 2 / (2 * τ) := by
    rw [hdiff_vec, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      ← Real.exp_nat_mul, show (2 : ℕ) * (-s) = -2 * s by ring, hσ_sq]
    have he : Real.exp (-2 * s) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [he, hτ_pos.ne']
  have hpref : (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) =
      (Real.exp s) ^ d * (2 * Real.pi * τ) ^ (-(d : ℝ) / 2) := by
    rw [show 2 * Real.pi * σ ^ 2 = Real.exp (-2 * s) * (2 * Real.pi * τ) by rw [hσ_sq]; ring,
      Real.mul_rpow (Real.exp_pos _).le (by positivity)]
    congr 1
    rw [← Real.rpow_natCast (Real.exp s) d, ← Real.exp_mul, ← Real.exp_mul]
    congr 1; ring
  change PaperLib.ProbabilityTheory.ouKernelPDF σ u y =
    (Real.exp s) ^ d * InformationTheory.isotropicGaussianPDF τ (Real.exp s • u - y)
  rw [PaperLib.ProbabilityTheory.ouKernelPDF_of_pos hσ_pos, h1_sub,
    InformationTheory.isotropicGaussianPDF_apply hτ_pos, finrank_euclideanSpace_fin,
    show -‖u - Real.exp (-s) • y‖ ^ 2 / (2 * σ ^ 2) =
      -(‖u - Real.exp (-s) • y‖ ^ 2 / (2 * σ ^ 2)) by ring, hnorm,
    show -(‖Real.exp s • u - y‖ ^ 2 / (2 * τ)) =
      -‖Real.exp s • u - y‖ ^ 2 / (2 * τ) by ring, hpref, mul_assoc]

/-- Dilation bridge: for `s > 0`, `ouSmoothedPDF ν (√(1 - exp(-2s)))` equals the mass-preserving
dilation by `exp s` of `gaussianSmoothDensity ν (exp(2s) - 1)`. -/
theorem ouSmoothedPDF_eq_dilateDensity_gaussianSmoothDensity {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) {s : ℝ} (hs : 0 < s)
    (u : EuclideanSpace ℝ (Fin d)) :
    PaperLib.ProbabilityTheory.ouSmoothedPDF ν (Real.sqrt (1 - Real.exp (-2 * s))) u =
      InformationTheory.dilateDensity (Real.exp s)
        (InformationTheory.gaussianSmoothDensity ν (Real.exp (2 * s) - 1)) u := by
  have hτ_pos : 0 < Real.exp (2 * s) - 1 := exp_two_mul_sub_one_pos hs
  rw [PaperLib.ProbabilityTheory.ouSmoothedPDF_def,
    InformationTheory.dilateDensity_of_pos (Real.exp_pos s),
    InformationTheory.gaussianSmoothDensity_apply ν hτ_pos, finrank_euclideanSpace_fin]
  simp_rw [ouKernelPDF_eq_dilate_isotropicGaussianPDF hs]
  exact integral_const_mul ((Real.exp s) ^ d) _

private lemma integrable_norm_sq_stdGaussian (d : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) (stdGaussianMeasure d) ∧
      ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 ∂(stdGaussianMeasure d) = (d : ℝ) := by
  have hiso := InformationTheory.hasFiniteSecondMoment_isotropicGaussianPDF
    (E := EuclideanSpace ℝ (Fin d)) zero_lt_one
  have hm2 : InformationTheory.densitySecondMoment
      (InformationTheory.isotropicGaussianPDF (1 : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ) =
        (d : ℝ) := by
    rw [InformationTheory.densitySecondMoment_isotropicGaussianPDF zero_lt_one,
      finrank_euclideanSpace_fin, mul_one]
  have hdens_eq : (fun z : EuclideanSpace ℝ (Fin d) ↦ stdGaussianDensity d z * ‖z‖ ^ 2) =
      fun z ↦ ‖z‖ ^ 2 * InformationTheory.isotropicGaussianPDF 1 z := by
    funext z; rw [stdGaussianDensity_eq_isotropicGaussianPDF d z, mul_comm]
  have hint_vol : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 *
      InformationTheory.isotropicGaussianPDF 1 z) volume := hiso.integrable_norm_sq_mul
  have hint_γ : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) (stdGaussianMeasure d) := by
    rw [integrable_mul_stdGaussianDensity_iff]
    simpa only [smul_eq_mul, hdens_eq] using hint_vol
  have heq : ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 ∂(stdGaussianMeasure d) = (d : ℝ) := by
    rw [stdGaussianMeasure_eq_withDensity d,
      integral_withDensity_eq_integral_toReal_smul₀
        (measurable_stdGaussianDensity d).aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _]
    calc ∫ z, (ENNReal.ofReal (stdGaussianDensity d z)).toReal • ‖z‖ ^ 2 ∂volume
        = ∫ z, ‖z‖ ^ 2 * InformationTheory.isotropicGaussianPDF 1 z ∂volume := by
            refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
            dsimp only
            rw [ENNReal.toReal_ofReal (stdGaussianDensity_nonneg d z), smul_eq_mul, mul_comm,
              stdGaussianDensity_eq_isotropicGaussianPDF d z]
      _ = (d : ℝ) := hm2
  exact ⟨hint_γ, heq⟩

private lemma integral_id_stdGaussian (d : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin d), z ∂(stdGaussianMeasure d) = 0 := by
  have h1 := InformationTheory.densityFirstMoment_isotropicGaussianPDF
    (E := EuclideanSpace ℝ (Fin d)) 1
  rw [InformationTheory.densityFirstMoment_apply] at h1
  rw [stdGaussianMeasure_eq_withDensity d,
    integral_withDensity_eq_integral_toReal_smul₀
      (measurable_stdGaussianDensity d).aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _]
  calc ∫ z, (ENNReal.ofReal (stdGaussianDensity d z)).toReal • z ∂volume
      = ∫ z, InformationTheory.isotropicGaussianPDF 1 z • z ∂volume := by
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only
          rw [ENNReal.toReal_ofReal (stdGaussianDensity_nonneg d z),
            stdGaussianDensity_eq_isotropicGaussianPDF d z]
    _ = 0 := h1

/-- Finite second moment and exact closed-form second moment formula for `ouSmoothedPDF`
when `ν` has finite second moment. -/
theorem hasFiniteSecondMoment_ouSmoothedPDF {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun x ↦ ‖x‖ ^ 2) ν) {s : ℝ} (hs : 0 < s) :
    InformationTheory.HasFiniteSecondMoment
        (PaperLib.ProbabilityTheory.ouSmoothedPDF ν (Real.sqrt (1 - Real.exp (-2 * s)))) ∧
      InformationTheory.densitySecondMoment
          (PaperLib.ProbabilityTheory.ouSmoothedPDF ν (Real.sqrt (1 - Real.exp (-2 * s)))) =
        Real.exp (-2 * s) * (∫ x, ‖x‖ ^ 2 ∂ν) + (1 - Real.exp (-2 * s)) * (d : ℝ) := by
  set γ := stdGaussianMeasure d
  set a : ℝ := Real.exp (-s)
  set b : ℝ := Real.sqrt (1 - Real.exp (-2 * s))
  set q := PaperLib.ProbabilityTheory.ouSmoothedPDF ν b
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (one_sub_exp_neg_two_mul_pos hs)
  have hγ2 := integrable_norm_sq_stdGaussian d
  have hnorm_int : ∀ {μ : Measure (EuclideanSpace ℝ (Fin d))}, [IsProbabilityMeasure μ] →
      Integrable (fun x ↦ ‖x‖ ^ 2) μ → Integrable (fun x ↦ ‖x‖) μ := fun hμ2 ↦
    ((integrable_const (1 : ℝ)).add hμ2).mono' continuous_norm.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        nlinarith [sq_nonneg (‖x‖ - 1)])
  have hν_norm : Integrable (fun x ↦ ‖x‖) ν := hnorm_int hν2
  have hγ_norm : Integrable (fun z ↦ ‖z‖) γ := hnorm_int hγ2.1
  let T : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ a • p.1 + b • p.2
  have hT_meas : Measurable T := by dsimp [T]; fun_prop
  have hx2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a ^ 2 * ‖p.1‖ ^ 2) (ν.prod γ) :=
    (Integrable.comp_fst hν2 (ν := γ)).const_mul (a ^ 2)
  have hz2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b ^ 2 * ‖p.2‖ ^ 2) (ν.prod γ) :=
    (Integrable.comp_snd hγ2.1 (μ := ν)).const_mul (b ^ 2)
  have hxz_norm : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1‖ * ‖p.2‖) (ν.prod γ) := hν_norm.mul_prod hγ_norm
  have hxz : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      2 * (a * b) * ⟪p.1, p.2⟫_ℝ) (ν.prod γ) := by
    refine ((hxz_norm.const_mul (|2 * (a * b)|)).mono'
      ((continuous_fst.inner continuous_snd).aestronglyMeasurable.const_mul _)
      (ae_of_all _ fun p ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm p.1 p.2) (abs_nonneg _)
  have hT_sq_eq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖T p‖ ^ 2) =
      fun p ↦ a ^ 2 * ‖p.1‖ ^ 2 + 2 * (a * b) * ⟪p.1, p.2⟫_ℝ + b ^ 2 * ‖p.2‖ ^ 2 := by
    funext p
    dsimp [T]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg hb_pos.le, mul_pow, mul_pow, real_inner_smul_left,
      real_inner_smul_right]
    ring
  have hprod_int : Integrable (fun p ↦ ‖T p‖ ^ 2) (ν.prod γ) := by
    rw [hT_sq_eq]; exact (hx2.add hxz).add hz2
  have hou_eq := ouFlow_eq_withDensity_ouSmoothedPDF d hs ν
  have hou_map : ouFlow d s ν = (ν.prod γ).map T := rfl
  have hint_ou : Integrable (fun u ↦ ‖u‖ ^ 2) (ouFlow d s ν) := by
    rw [hou_map, integrable_map_measure (by fun_prop) hT_meas.aemeasurable]
    exact hprod_int
  have hq_nn : ∀ u, 0 ≤ q u := fun u ↦ PaperLib.ProbabilityTheory.ouSmoothedPDF_nonneg ν b u
  have hq_int : Integrable q volume := PaperLib.ProbabilityTheory.integrable_ouSmoothedPDF ν hb_pos
  have hq_one : ∫ u, q u ∂volume = 1 := by
    have huniv := measure_univ (μ := ouFlow d s ν)
    rw [hou_eq, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hq_int (ae_of_all _ hq_nn)] at huniv
    exact ENNReal.ofReal_eq_one.mp huniv
  have hq_m2_int : Integrable (fun u ↦ ‖u‖ ^ 2 * q u) volume := by
    have hq_aem : AEMeasurable (fun u ↦ ENNReal.ofReal (q u)) volume :=
      (PaperLib.ProbabilityTheory.continuous_ouSmoothedPDF ν b).measurable
        |>.aemeasurable.ennreal_ofReal
    rw [hou_eq, integrable_withDensity_iff_integrable_smul₀' hq_aem
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint_ou
    refine hint_ou.congr (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hq_nn u), smul_eq_mul, mul_comm]
  have hxz_zero : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      2 * (a * b) * ⟪p.1, p.2⟫_ℝ ∂(ν.prod γ) = 0 := by
    have hinner_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ⟪p.1, p.2⟫_ℝ) (ν.prod γ) :=
      hxz_norm.mono' (continuous_fst.inner continuous_snd).aestronglyMeasurable
        (ae_of_all _ fun p ↦ abs_real_inner_le_norm p.1 p.2)
    rw [integral_const_mul, integral_prod _ hinner_int]
    have hint_id_γ : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) γ :=
      hγ_norm.mono' aestronglyMeasurable_id (ae_of_all _ fun _ ↦ le_rfl)
    have h_inner_zero : ∀ x : EuclideanSpace ℝ (Fin d),
        ∫ z : EuclideanSpace ℝ (Fin d), ⟪x, z⟫_ℝ ∂γ = 0 := fun x ↦ by
      have hcomm := (innerSL ℝ x).integral_comp_comm hint_id_γ
      dsimp only [γ, id] at hcomm ⊢
      rw [integral_id_stdGaussian d] at hcomm
      simp only [innerSL_apply_apply, inner_zero_right] at hcomm
      exact hcomm
    simp_rw [h_inner_zero, integral_zero, mul_zero]
  have hm2_eq : InformationTheory.densitySecondMoment q =
      Real.exp (-2 * s) * (∫ x, ‖x‖ ^ 2 ∂ν) + (1 - Real.exp (-2 * s)) * (d : ℝ) := by
    rw [InformationTheory.densitySecondMoment_apply]
    have hstep1 : ∫ u, ‖u‖ ^ 2 * q u ∂volume = ∫ u, ‖u‖ ^ 2 ∂(ouFlow d s ν) := by
      have hq_aem : AEMeasurable (fun u ↦ ENNReal.ofReal (q u)) volume :=
        (PaperLib.ProbabilityTheory.continuous_ouSmoothedPDF ν b).measurable
          |>.aemeasurable.ennreal_ofReal
      rw [hou_eq, integral_withDensity_eq_integral_toReal_smul₀ hq_aem
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hq_nn u), smul_eq_mul, mul_comm]
    have hx2_12 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        a ^ 2 * ‖p.1‖ ^ 2 + 2 * (a * b) * ⟪p.1, p.2⟫_ℝ) (ν.prod γ) := hx2.add hxz
    rw [hstep1, hou_map, integral_map hT_meas.aemeasurable (by fun_prop), hT_sq_eq,
      integral_add hx2_12 hz2, integral_add hx2 hxz, hxz_zero, add_zero,
      integral_const_mul, integral_const_mul,
      integral_prod_symm (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.1‖ ^ 2) (Integrable.comp_fst hν2 (ν := γ)),
      integral_prod (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖p.2‖ ^ 2)
        (Integrable.comp_snd hγ2.1 (μ := ν))]
    have ha2 : a ^ 2 = Real.exp (-2 * s) := by
      dsimp [a]; rw [← Real.exp_nat_mul]; ring_nf
    have hb2 : b ^ 2 = 1 - Real.exp (-2 * s) :=
      Real.sq_sqrt (one_sub_exp_neg_two_mul_pos hs).le
    rw [ha2, hb2]
    have hx_int : ∫ y : EuclideanSpace ℝ (Fin d), (∫ x : EuclideanSpace ℝ (Fin d),
        ‖(x, y).1‖ ^ 2 ∂ν) ∂γ = ∫ x, ‖x‖ ^ 2 ∂ν := by simp
    have hz_int : ∫ x : EuclideanSpace ℝ (Fin d), (∫ y : EuclideanSpace ℝ (Fin d),
        ‖(x, y).2‖ ^ 2 ∂γ) ∂ν = (d : ℝ) := by
      have hinner : (fun _ : EuclideanSpace ℝ (Fin d) ↦
          ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 ∂γ) = fun _ ↦ (d : ℝ) :=
        funext fun _ ↦ by dsimp only [γ]; exact hγ2.2
      change ∫ x : EuclideanSpace ℝ (Fin d), (∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 ∂γ) ∂ν =
        (d : ℝ)
      rw [hinner, integral_const, probReal_univ, one_smul]
    rw [hx_int, hz_int]
  exact ⟨⟨⟨hq_nn, hq_int, hq_one⟩, hq_m2_int⟩, hm2_eq⟩

/-! ### Part 3: Entropy and KL Divergence Formula Along `ouFlow` at `s > 0` -/

private lemma withDensity_stdGaussianDensity_mul {d : ℕ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : Measurable ρ) :
    (stdGaussianMeasure d).withDensity (fun x ↦ ENNReal.ofReal (ρ x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (stdGaussianDensity d x * ρ x)) := by
  rw [stdGaussianMeasure_eq_withDensity d]
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_stdGaussianDensity d).ennreal_ofReal
      (hρ_meas.ennreal_ofReal.indicator hs),
    withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s
  · dsimp only [Pi.mul_apply]
    rw [Set.indicator_of_mem hx, ← ENNReal.ofReal_mul (stdGaussianDensity_nonneg d x)]
    exact (Set.indicator_of_mem hx (fun a ↦ ENNReal.ofReal (stdGaussianDensity d a * ρ a))).symm
  · dsimp only [Pi.mul_apply]
    simp only [hx, not_false_eq_true, Set.indicator_of_notMem, mul_zero]

/-- Integrability of `q log q`, finiteness of `klDiv (ouFlow d s ν) γ`, and the exact Shannon
differential entropy formula for `klDiv (ouFlow d s ν) γ` at `s > 0`. -/
theorem klDiv_ouFlow_eq_shannonDiffEntropy {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun x ↦ ‖x‖ ^ 2) ν) {s : ℝ} (hs : 0 < s) :
    let q := PaperLib.ProbabilityTheory.ouSmoothedPDF ν (Real.sqrt (1 - Real.exp (-2 * s)))
    let g := InformationTheory.gaussianSmoothDensity ν (Real.exp (2 * s) - 1)
    Integrable (fun u ↦ q u * Real.log (q u)) volume ∧
      Integrable (fun x ↦ g x * Real.log (g x)) volume ∧
      InformationTheory.klDiv (ouFlow d s ν) (stdGaussianMeasure d) ≠ ⊤ ∧
      (InformationTheory.klDiv (ouFlow d s ν) (stdGaussianMeasure d)).toReal =
        -InformationTheory.shannonDiffEntropy g + (d : ℝ) * s +
          ((d : ℝ) / 2) * Real.log (2 * Real.pi) +
          (1 / 2 : ℝ) * InformationTheory.densitySecondMoment q := by
  set γ := stdGaussianMeasure d
  set γd := stdGaussianDensity d
  set σ : ℝ := Real.sqrt (1 - Real.exp (-2 * s))
  set τ : ℝ := Real.exp (2 * s) - 1
  set q := PaperLib.ProbabilityTheory.ouSmoothedPDF ν σ
  set g := InformationTheory.gaussianSmoothDensity ν τ
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (one_sub_exp_neg_two_mul_pos hs)
  have hτ_pos : 0 < τ := exp_two_mul_sub_one_pos hs
  have hq_m2 := hasFiniteSecondMoment_ouSmoothedPDF hν2 hs
  have hq_prob := hq_m2.1.isProbabilityDensity
  have hq_pos : ∀ u, 0 < q u := PaperLib.ProbabilityTheory.ouSmoothedPDF_pos ν hσ_pos
  have hq_cont : Continuous q := PaperLib.ProbabilityTheory.continuous_ouSmoothedPDF ν σ
  set M : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)
  have hq_le : ∀ u, q u ≤ M := fun u ↦ by
    simpa only [M, finrank_euclideanSpace_fin] using
      PaperLib.ProbabilityTheory.ouSmoothedPDF_le ν hσ_pos u
  have hγd_int : Integrable γd volume := integrable_stdGaussianDensity d
  have hq_logγd_eq : ∀ u, q u * Real.log (γd u) =
      -((d : ℝ) / 2 * Real.log (2 * Real.pi)) * q u - (1 / 2 : ℝ) * (‖u‖ ^ 2 * q u) := by
    intro u
    dsimp only [γd]
    rw [stdGaussianDensity_def, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_rpow (by positivity), Real.log_exp]
    ring
  have hq_logγd_int : Integrable (fun u ↦ q u * Real.log (γd u)) volume := by
    simp_rw [hq_logγd_eq]
    exact (hq_prob.integrable.const_mul _).sub (hq_m2.1.integrable_norm_sq_mul.const_mul _)
  have hq_log_int : Integrable (fun u ↦ q u * Real.log (q u)) volume := by
    let lo : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ q u * Real.log (γd u) + q u - γd u
    let hi : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ q u * Real.log M
    have hlo_int : Integrable lo volume := (hq_logγd_int.add hq_prob.integrable).sub hγd_int
    have hhi_int : Integrable hi volume := hq_prob.integrable.mul_const _
    have hlo_le : ∀ u, lo u ≤ q u * Real.log (q u) := fun u ↦ by
      have hklein := Real.sub_le_mul_log_sub_mul_log (hq_pos u).le
        (stdGaussianDensity_pos d u).le (fun h0 ↦ absurd h0 (stdGaussianDensity_pos d u).ne')
      dsimp only [lo]; linarith
    have hle_hi : ∀ u, q u * Real.log (q u) ≤ hi u := fun u ↦
      mul_le_mul_of_nonneg_left (Real.log_le_log (hq_pos u) (hq_le u)) (hq_pos u).le
    have hmeas : AEStronglyMeasurable (fun u ↦ q u * Real.log (q u)) volume :=
      (hq_cont.mul (hq_cont.log fun u ↦ (hq_pos u).ne')).aestronglyMeasurable
    exact integrable_of_le_of_le hmeas (ae_of_all _ hlo_le) (ae_of_all _ hle_hi) hlo_int hhi_int
  have hg_log_int : Integrable (fun x ↦ g x * Real.log (g x)) volume := by
    have hq_eq_dil : q = InformationTheory.dilateDensity (Real.exp s) g :=
      funext (ouSmoothedPDF_eq_dilateDensity_gaussianSmoothDensity ν hs)
    have ha_pos : 0 < Real.exp s := Real.exp_pos s
    have hcomb : Integrable (fun u ↦
        InformationTheory.dilateDensity (Real.exp s) g u *
          Real.log (InformationTheory.dilateDensity (Real.exp s) g u) -
        Real.log ((Real.exp s) ^ d) *
          InformationTheory.dilateDensity (Real.exp s) g u) volume := by
      have h1 : Integrable (fun u ↦ InformationTheory.dilateDensity (Real.exp s) g u *
          Real.log (InformationTheory.dilateDensity (Real.exp s) g u)) volume := by
        rw [← hq_eq_dil]; exact hq_log_int
      have h2 : Integrable (fun u ↦ Real.log ((Real.exp s) ^ d) *
          InformationTheory.dilateDensity (Real.exp s) g u) volume := by
        rw [← hq_eq_dil]; exact hq_prob.integrable.const_mul (Real.log ((Real.exp s) ^ d))
      exact h1.sub h2
    have h_rew : (fun u ↦
        InformationTheory.dilateDensity (Real.exp s) g u *
          Real.log (InformationTheory.dilateDensity (Real.exp s) g u) -
        Real.log ((Real.exp s) ^ d) *
          InformationTheory.dilateDensity (Real.exp s) g u) =
        fun u ↦ (Real.exp s) ^ d *
          (g (Real.exp s • u) * Real.log (g (Real.exp s • u))) := by
      funext u
      rw [InformationTheory.dilateDensity_of_pos ha_pos, finrank_euclideanSpace_fin,
        Real.log_mul (pow_pos ha_pos d).ne'
          (InformationTheory.gaussianSmoothDensity_pos ν hτ_pos _).ne']
      ring
    rw [h_rew] at hcomb
    have hcomp : Integrable
        (fun u ↦ g (Real.exp s • u) * Real.log (g (Real.exp s • u))) volume := by
      refine (hcomb.const_mul ((Real.exp s) ^ d)⁻¹).congr (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [← mul_assoc, inv_mul_cancel₀ (pow_pos ha_pos d).ne', one_mul]
    have hinv := hcomp.comp_smul (inv_ne_zero ha_pos.ne')
    refine hinv.congr (ae_of_all _ fun x ↦ ?_)
    simp [smul_smul, ha_pos.ne']
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ q u / γd u
  have hρ_nn : ∀ u, 0 ≤ ρ u := fun u ↦ div_nonneg (hq_pos u).le (stdGaussianDensity_pos d u).le
  have hγd_cont : Continuous γd := by
    dsimp only [γd]
    rw [show stdGaussianDensity d =
        fun x ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) from
      funext (stdGaussianDensity_def d)]
    fun_prop
  have hρ_cont : Continuous ρ := hq_cont.div hγd_cont fun u ↦ (stdGaussianDensity_pos d u).ne'
  have hρ_int : Integrable ρ γ := by
    rw [integrable_mul_stdGaussianDensity_iff]
    refine hq_prob.integrable.congr (ae_of_all _ fun u ↦ ?_)
    dsimp only [ρ, γd]
    rw [smul_eq_mul, mul_div_cancel₀ _ (stdGaussianDensity_pos d u).ne']
  have hρ_one : ∫ u, ρ u ∂γ = 1 := by
    dsimp only [γ]
    rw [stdGaussianMeasure_eq_withDensity d,
      integral_withDensity_eq_integral_toReal_smul₀
        (measurable_stdGaussianDensity d).aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _]
    calc ∫ u, (ENNReal.ofReal (stdGaussianDensity d u)).toReal • ρ u ∂volume
        = ∫ u, q u ∂volume := by
            refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
            dsimp only [ρ, γd]
            rw [ENNReal.toReal_ofReal (stdGaussianDensity_nonneg d u), smul_eq_mul,
              mul_div_cancel₀ _ (stdGaussianDensity_pos d u).ne']
      _ = 1 := hq_prob.integral_eq_one
  have hρ_log_eq : (fun u ↦ γd u • (ρ u * Real.log (ρ u))) =
      fun u ↦ q u * Real.log (q u) - q u * Real.log (γd u) := by
    funext u
    dsimp only [ρ, γd]
    rw [smul_eq_mul, Real.log_div (hq_pos u).ne' (stdGaussianDensity_pos d u).ne']
    field_simp [(stdGaussianDensity_pos d u).ne']
  have hρ_log_int : Integrable (fun u ↦ ρ u * Real.log (ρ u)) γ := by
    rw [integrable_mul_stdGaussianDensity_iff]
    simpa only [γd] using (hρ_log_eq ▸ (hq_log_int.sub hq_logγd_int))
  have hou_eq : ouFlow d s ν = γ.withDensity (fun u ↦ ENNReal.ofReal (ρ u)) := by
    rw [ouFlow_eq_withDensity_ouSmoothedPDF d hs ν]
    dsimp only [γ]
    rw [withDensity_stdGaussianDensity_mul hρ_cont.measurable]
    refine congrArg (volume.withDensity) (funext fun u ↦ ?_)
    dsimp only [ρ, γd]
    rw [mul_div_cancel₀ _ (stdGaussianDensity_pos d u).ne']
  have hkl_eq : InformationTheory.klDiv (ouFlow d s ν) γ =
      ENNReal.ofReal (∫ u, ρ u * Real.log (ρ u) ∂γ) := by
    rw [hou_eq]
    exact klDiv_stdGaussianMeasure_withDensity hρ_nn hρ_int hρ_one hρ_log_int
  have hkl_ne_top : InformationTheory.klDiv (ouFlow d s ν) γ ≠ ⊤ := by
    rw [hkl_eq]; exact ENNReal.ofReal_ne_top
  have hkl_int_nn : 0 ≤ ∫ u, ρ u * Real.log (ρ u) ∂γ := by
    have hpt : ∀ u, ρ u - 1 ≤ ρ u * Real.log (ρ u) := fun u ↦ by
      simpa using Real.sub_le_mul_log_sub_mul_log (hρ_nn u) zero_le_one (fun h ↦ by linarith)
    have h_sub_int : Integrable (fun u ↦ ρ u - 1) γ := hρ_int.sub (integrable_const 1)
    have h_sub_zero : ∫ u, (ρ u - 1) ∂γ = 0 := by
      rw [integral_sub hρ_int (integrable_const 1), hρ_one]; simp
    calc (0 : ℝ) = ∫ u, (ρ u - 1) ∂γ := h_sub_zero.symm
      _ ≤ ∫ u, ρ u * Real.log (ρ u) ∂γ := integral_mono h_sub_int hρ_log_int hpt
  have hkl_toReal : (InformationTheory.klDiv (ouFlow d s ν) γ).toReal =
      -InformationTheory.shannonDiffEntropy g + (d : ℝ) * s +
        ((d : ℝ) / 2) * Real.log (2 * Real.pi) +
        (1 / 2 : ℝ) * InformationTheory.densitySecondMoment q := by
    rw [hkl_eq, ENNReal.toReal_ofReal hkl_int_nn]
    dsimp only [γ]
    rw [stdGaussianMeasure_eq_withDensity d,
      integral_withDensity_eq_integral_toReal_smul₀
        (measurable_stdGaussianDensity d).aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _]
    have hrew : (∫ u, (ENNReal.ofReal (stdGaussianDensity d u)).toReal •
          (ρ u * Real.log (ρ u)) ∂volume) =
        ∫ u, (q u * Real.log (q u) - q u * Real.log (γd u)) ∂volume := by
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (stdGaussianDensity_nonneg d u),
        show stdGaussianDensity d u • (ρ u * Real.log (ρ u)) =
          γd u • (ρ u * Real.log (ρ u)) from rfl, congrFun hρ_log_eq u]
    have hlogγd_val : ∫ u, q u * Real.log (γd u) ∂volume =
        -((d : ℝ) / 2 * Real.log (2 * Real.pi)) -
          (1 / 2 : ℝ) * InformationTheory.densitySecondMoment q := by
      simp_rw [hq_logγd_eq]
      rw [integral_sub (hq_prob.integrable.const_mul _)
          (hq_m2.1.integrable_norm_sq_mul.const_mul _),
        integral_const_mul, integral_const_mul, hq_prob.integral_eq_one,
        ← InformationTheory.densitySecondMoment_def]
      ring
    have hq_dil_ent : InformationTheory.shannonDiffEntropy q =
        InformationTheory.shannonDiffEntropy g - (d : ℝ) * s := by
      have hq_eq_dil : q = InformationTheory.dilateDensity (Real.exp s) g :=
        funext (ouSmoothedPDF_eq_dilateDensity_gaussianSmoothDensity ν hs)
      rw [hq_eq_dil, InformationTheory.shannonDiffEntropy_dilateDensity (Real.exp_pos s)
        (InformationTheory.isProbabilityDensity_gaussianSmoothDensity ν hτ_pos) hg_log_int,
        finrank_euclideanSpace_fin, Real.log_exp]
    rw [hrew, integral_sub hq_log_int hq_logγd_int, hlogγd_val]
    have hneg_ent : ∫ u, q u * Real.log (q u) ∂volume =
        -InformationTheory.shannonDiffEntropy q := by
      rw [InformationTheory.shannonDiffEntropy_def, neg_neg]
    rw [hneg_ent, hq_dil_ent]
    ring
  exact ⟨hq_log_int, hg_log_int, hkl_ne_top, hkl_toReal⟩

end Papers.arxiv_2312_01368
