module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Yang and Zhengtao Gui,
   "An introduction on the multivariate normal-ratio distribution", arXiv:2310.14306,
   https://arxiv.org/abs/2310.14306. Original paper copyright (c) 2023 Sheng Yang and
   Zhengtao Gui, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14306.Defs

import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Pushforward Density of the Multivariate Normal-Ratio Distribution (`arXiv:2310.14306`)

Rigorous change-of-variables derivation of the joint density of `(x₀, normalRatioMap x)`, the
marginal pushforward density `normalRatioPDF` of `normalRatioMeasure μ S`, existence and
identification of `HasPDF`/`pdf`/`rnDeriv`, the standard Cauchy heavy-tail moment counterexample,
and the normalizing-constant discrepancy witness for *An introduction on the multivariate
normal-ratio distribution* (`arXiv:2310.14306`).

## Main declarations

- **Coordinate hyperplane & a.s. nonzero denominator**: `volume_coord_zero_eq_zero`,
  `ae_coord_zero_ne_multivariateGaussian`.
- **Ray Jacobian**: `ratioPhi`, `ratioPhiFDeriv`, `hasFDerivAt_ratioPhi`,
  `det_ratioPhiFDeriv_eq`, `injOn_ratioPhi_coord_ne_zero`.
- **Joint & marginal pushforward density (Section 2)**:
  `map_pair_normalRatioMap_multivariateGaussian_eq_withDensity`,
  `integrable_jointRatioPDFReal`, `normalRatioMeasure_eq_withDensity`, `hasPDF_normalRatioMeasure`,
  `hasPDF_normalRatioMap_of_hasLaw`, `pdf_normalRatioMap_ae_eq`, `rnDeriv_normalRatioMeasure`,
  `lintegral_normalRatioPDF_eq_one`, `integrable_normalRatioPDFReal`,
  `integral_normalRatioPDFReal_eq_one`.
- **Heavy-tailed moment counterexample (Section 1)**: `normalRatioPDFReal_zero_one_eq_cauchy`,
  `not_integrable_norm_normalRatioMeasure_zero_one`.
- **Normalizing-constant discrepancy (Section 1 & Section 2.1)**:
  `integral_multivariateGaussianPDFLitReal_eq_det`, `integral_normalRatioPDFLitReal_eq_det`,
  `exists_normConstLit_counterexample`.

## Source correspondence

- **Section 1 (Introduction)**: heavy-tailed ratio of standard normals (`normalRatioPDFReal` at
  `d = 1, μ = 0, S = 1` equals the standard Cauchy density and lacks a finite first moment);
  literal Gaussian normalizing factor `multivariateGaussianPDFLitReal`.
- **Section 2 (eq. (1)–(2))**: change of variables `ratioPhi` on
  `{u | u 0 ≠ 0}` with Jacobian determinant `(u 0) ^ d`, yielding joint density `jointRatioPDFReal`
  of `(x₀, normalRatioMap x)` and marginal pushforward density `normalRatioPDF` via Tonelli's
  theorem.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2310_14306

section Hyperplane

variable {d : ℕ}

/-- The coordinate hyperplane `{x : EuclideanSpace ℝ (Fin (d + 1)) | x 0 = 0}` has Lebesgue
measure zero. -/
theorem volume_coord_zero_eq_zero :
    (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) {x | x 0 = 0} = 0 := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
    LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin (d + 1)))
  have hset : {x : EuclideanSpace ℝ (Fin (d + 1)) | x 0 = 0} = (K : Set _) := by
    ext x
    simp [K, LinearMap.mem_ker]
  have hK : K ≠ ⊤ := by
    intro htop
    let v : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    have hv : v ∈ K := htop.symm ▸ Submodule.mem_top
    have hv0 : v 0 = 0 := by simpa [K, LinearMap.mem_ker] using hv
    have hv1 : v 0 = 1 := rfl
    linarith
  rw [hset]
  exact Measure.addHaar_submodule volume K hK

/-- When `S` is positive definite, the zeroth coordinate of a `multivariateGaussian μ S` vector is
almost surely nonzero. -/
theorem ae_coord_zero_ne_multivariateGaussian (μ : EuclideanSpace ℝ (Fin (d + 1)))
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef) :
    ∀ᵐ x ∂multivariateGaussian μ S, x 0 ≠ 0 := by
  rw [ae_iff]
  have hnull : (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) {x | ¬x 0 ≠ 0} = 0 := by
    simpa only [not_not] using volume_coord_zero_eq_zero (d := d)
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ]
  exact withDensity_absolutelyContinuous volume _ hnull

end Hyperplane

section RayJacobian

variable {d : ℕ}

/-- Uncurried ray change-of-variables map `u ↦ ratioTransform (u 0) (u₁, ..., u_d)` on
`EuclideanSpace ℝ (Fin (d + 1))`. -/
def ratioPhi (u : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  ratioTransform (u 0) (WithLp.toLp 2 (fun i : Fin d ↦ u (Fin.succ i)))

theorem ratioPhi_def (u : EuclideanSpace ℝ (Fin (d + 1))) :
    ratioPhi u = ratioTransform (u 0) (WithLp.toLp 2 (fun i : Fin d ↦ u (Fin.succ i))) := by rfl

@[simp, grind =]
theorem ratioPhi_zero (u : EuclideanSpace ℝ (Fin (d + 1))) : ratioPhi u 0 = u 0 := by
  rw [ratioPhi_def, ratioTransform_zero]

@[simp, grind =]
theorem ratioPhi_succ (u : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    ratioPhi u (Fin.succ i) = u 0 * u (Fin.succ i) := by
  rw [ratioPhi_def, ratioTransform_succ]

@[fun_prop]
theorem continuous_ratioPhi : Continuous (ratioPhi (d := d)) := by
  rw [funext (ratioPhi_def (d := d))]
  have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin (d + 1)) ↦ u 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) 0
  have hrest : Continuous (fun u : EuclideanSpace ℝ (Fin (d + 1)) ↦
      WithLp.toLp 2 (fun i : Fin d ↦ u (Fin.succ i))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
      (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) (Fin.succ i))
  exact continuous_ratioTransform.comp (h0.prodMk hrest)

@[fun_prop]
theorem measurable_ratioPhi : Measurable (ratioPhi (d := d)) :=
  continuous_ratioPhi.measurable

/-- Fréchet derivative of `ratioPhi` at `u : EuclideanSpace ℝ (Fin (d + 1))`, represented as the
continuous linear map of its lower-triangular Jacobian matrix. -/
def ratioPhiFDeriv (u : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun i : Fin (d + 1) ↦ Fin.cases
    (Fin.cases (1 : ℝ) (fun _ : Fin d ↦ (0 : ℝ)))
    (fun r ↦ Fin.cases (u (Fin.succ r)) (fun c ↦ if r = c then u 0 else 0)) i)

theorem ratioPhiFDeriv_def (u : EuclideanSpace ℝ (Fin (d + 1))) :
    ratioPhiFDeriv u =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun i : Fin (d + 1) ↦ Fin.cases
        (Fin.cases (1 : ℝ) (fun _ : Fin d ↦ (0 : ℝ)))
        (fun r ↦ Fin.cases (u (Fin.succ r)) (fun c ↦ if r = c then u 0 else 0)) i)
      := by rfl

@[simp, grind =]
theorem ratioPhiFDeriv_zero (u v : EuclideanSpace ℝ (Fin (d + 1))) :
    ratioPhiFDeriv u v 0 = v 0 := by
  rw [ratioPhiFDeriv_def, Matrix.toEuclideanCLM_apply_apply]
  simp [Fin.sum_univ_succ]

@[simp, grind =]
theorem ratioPhiFDeriv_succ (u v : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    ratioPhiFDeriv u v (Fin.succ i) = u (Fin.succ i) * v 0 + u 0 * v (Fin.succ i) := by
  rw [ratioPhiFDeriv_def, Matrix.toEuclideanCLM_apply_apply]
  simp [Fin.sum_univ_succ, ite_mul, zero_mul, Finset.sum_ite_eq]

/-- `ratioPhi` is Fréchet differentiable everywhere with derivative `ratioPhiFDeriv u`. -/
theorem hasFDerivAt_ratioPhi (u : EuclideanSpace ℝ (Fin (d + 1))) :
    HasFDerivAt ratioPhi (ratioPhiFDeriv u) u := by
  let g : EuclideanSpace ℝ (Fin (d + 1)) → (Fin (d + 1) → ℝ) := fun v j ↦
    Fin.cases (v 0) (fun i ↦ v 0 * v (Fin.succ i)) j
  have hcomp : (ratioPhi (d := d)) = fun v ↦
      (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (g v) := by
    ext v j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp [g]
    · simp [g]
  let Lpi : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] (Fin (d + 1) → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ Fin.cases (EuclideanSpace.proj (𝕜 := ℝ) 0)
      (fun i ↦ u 0 • EuclideanSpace.proj (𝕜 := ℝ) (Fin.succ i) +
        u (Fin.succ i) • EuclideanSpace.proj (𝕜 := ℝ) 0) j
  have hg : HasFDerivAt g Lpi u := by
    rw [hasFDerivAt_pi]
    intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · change HasFDerivAt (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v 0)
        (EuclideanSpace.proj (𝕜 := ℝ) 0) u
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1))).hasFDerivAt
    · have h0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v 0)
          (EuclideanSpace.proj (𝕜 := ℝ) 0) u :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1))).hasFDerivAt
      have hi : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v (Fin.succ i))
          (EuclideanSpace.proj (𝕜 := ℝ) (Fin.succ i)) u :=
        (EuclideanSpace.proj (𝕜 := ℝ) (Fin.succ i)).hasFDerivAt
      change HasFDerivAt (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v 0 * v (Fin.succ i))
        (u 0 • EuclideanSpace.proj (𝕜 := ℝ) (Fin.succ i) +
          u (Fin.succ i) • EuclideanSpace.proj (𝕜 := ℝ) 0) u
      exact h0.mul hi
  have hfull : HasFDerivAt ratioPhi
      (((EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm :
        (Fin (d + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))).comp Lpi) u := by
    rw [hcomp]
    exact (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp
      u hg
  refine hfull.congr_fderiv ?_
  ext v j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp [Lpi]
  · simp [Lpi]; ring

/-- Determinant of `ratioPhiFDeriv u` equals `(u 0) ^ d`. -/
theorem det_ratioPhiFDeriv_eq (u : EuclideanSpace ℝ (Fin (d + 1))) :
    (ratioPhiFDeriv u).det = (u 0) ^ d := by
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun i : Fin (d + 1) ↦ Fin.cases
      (Fin.cases (1 : ℝ) (fun _ : Fin d ↦ (0 : ℝ)))
      (fun r ↦ Fin.cases (u (Fin.succ r)) (fun c ↦ if r = c then u 0 else 0)) i
  have hlt : M.IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    refine Fin.cases (fun j hj ↦ ?_) (fun r j hj ↦ ?_) i j hij'
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨c, rfl⟩
      · exact absurd hj (lt_irrefl _)
      · simp [M]
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨c, rfl⟩
      · exact absurd hj (Fin.succ_pos r).not_gt
      · have hrc : r ≠ c := fun h ↦ by subst h; exact absurd hj (lt_irrefl _)
        simp [M, hrc]
  have hM : ratioPhiFDeriv u = Matrix.toEuclideanCLM (𝕜 := ℝ) M := ratioPhiFDeriv_def u
  rw [hM, Matrix.det_toEuclideanCLM, Matrix.det_of_isLowerTriangular M hlt, Fin.prod_univ_succ]
  simp [M]

/-- `ratioPhi` is injective on `{u | u 0 ≠ 0}`. -/
theorem injOn_ratioPhi_coord_ne_zero :
    Set.InjOn (ratioPhi (d := d)) {u : EuclideanSpace ℝ (Fin (d + 1)) | u 0 ≠ 0} := by
  intro u₁ hu₁ u₂ _ heq
  have h0 : u₁ 0 = u₂ 0 := by simpa only [ratioPhi_zero] using congrArg (fun v ↦ v 0) heq
  ext j
  refine Fin.cases h0 (fun i ↦ ?_) j
  have hi : u₁ 0 * u₁ (Fin.succ i) = u₂ 0 * u₂ (Fin.succ i) := by
    simpa only [ratioPhi_succ] using congrArg (fun v ↦ v (Fin.succ i)) heq
  rw [← h0] at hi
  exact mul_left_cancel₀ hu₁ hi

end RayJacobian

section PushforwardDensity

variable {d : ℕ}

private def split0 (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin d) :=
  (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin d → ℝ))))

private lemma split0_apply (u : EuclideanSpace ℝ (Fin (d + 1))) :
    split0 d u = (u 0, WithLp.toLp 2 (fun i : Fin d ↦ u (Fin.succ i))) := rfl

private lemma split0_symm_fst (z : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ((split0 d).symm (z, y)) 0 = z := rfl

private lemma ratioPhi_eq_ratioTransform_split0 (u : EuclideanSpace ℝ (Fin (d + 1))) :
    ratioPhi u = ratioTransform (split0 d u).1 (split0 d u).2 := by
  rw [ratioPhi_def, split0_apply]

private lemma measurePreserving_split0 (d : ℕ) :
    MeasurePreserving (split0 d) volume (volume.prod volume) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
      (volume : Measure (Fin (d + 1) → ℝ)) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0)
      (volume : Measure (Fin (d + 1) → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin d → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    (MeasurePreserving.id volume).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  exact (h1.trans h2).trans h3

/-- Joint law of `(x 0, normalRatioMap x)` when `x ~ multivariateGaussian μ S` with `S.PosDef`
is Lebesgue product measure weighted by `jointRatioPDFReal μ S`. -/
theorem map_pair_normalRatioMap_multivariateGaussian_eq_withDensity
    (μ : EuclideanSpace ℝ (Fin (d + 1))) {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hS : S.PosDef) :
    (multivariateGaussian μ S).map (fun x ↦ (x 0, normalRatioMap x)) =
      (volume.prod volume).withDensity
        (fun p ↦ ENNReal.ofReal (jointRatioPDFReal μ S p.1 p.2)) := by
  let Φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ × EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (x 0, normalRatioMap x)
  have hΦ : Measurable Φ :=
    (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) 0).measurable.prodMk
      measurable_normalRatioMap
  have hsplit := measurePreserving_split0 d
  have hnull : (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) {x | x 0 = 0} = 0 :=
    volume_coord_zero_eq_zero
  have hne_ae : ({x : EuclideanSpace ℝ (Fin (d + 1)) | x 0 ≠ 0} : Set _) =ᵐ[volume] Set.univ := by
    rw [ae_eq_univ]
    simpa [Set.compl_def] using hnull
  ext A hA
  rw [Measure.map_apply hΦ hA, TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ,
    withDensity_apply _ (hΦ hA), withDensity_apply _ hA]
  let S₀ : Set (EuclideanSpace ℝ (Fin (d + 1))) := {x | x 0 ≠ 0}
  let U : Set (EuclideanSpace ℝ (Fin (d + 1))) := S₀ ∩ (split0 d) ⁻¹' A
  have hS₀ : MeasurableSet S₀ :=
    ((measurableSet_singleton (0 : ℝ)).preimage
      (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) 0).measurable).compl
  have hU : MeasurableSet U := hS₀.inter ((split0 d).measurable hA)
  have him : ratioPhi '' U = (Φ ⁻¹' A) ∩ S₀ := by
    ext x
    constructor
    · rintro ⟨u, ⟨hu0, huA⟩, rfl⟩
      have hu0' : u 0 ≠ 0 := hu0
      have hx0 : ratioPhi u 0 ≠ 0 := by simpa [ratioPhi_zero] using hu0'
      have hΦx : Φ (ratioPhi u) = split0 d u := by
        ext1
        · exact ratioPhi_zero u
        · simp only [Φ, ratioPhi_eq_ratioTransform_split0, split0_apply,
            normalRatioMap_ratioTransform hu0']
      refine ⟨?_, hx0⟩
      change Φ (ratioPhi u) ∈ A
      rw [hΦx]
      exact huA
    · rintro ⟨hxA, hx0⟩
      have hx0' : x 0 ≠ 0 := hx0
      refine ⟨(split0 d).symm (Φ x), ⟨?_, ?_⟩, ?_⟩
      · change ((split0 d).symm (Φ x)) 0 ≠ 0
        simpa only [Φ, split0_symm_fst] using hx0'
      · simpa only [Set.mem_preimage, MeasurableEquiv.apply_symm_apply] using hxA
      · rw [ratioPhi_eq_ratioTransform_split0, MeasurableEquiv.apply_symm_apply]
        exact ratioTransform_normalRatioMap hx0'
  have hpre_ae : Φ ⁻¹' A =ᵐ[volume] (Φ ⁻¹' A) ∩ S₀ := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · refine measure_mono_null (fun x hx ↦ ?_) hnull
      simp only [Set.mem_sdiff, Set.mem_inter_iff, not_and] at hx
      by_contra hne
      exact hx.2 hx.1 hne
    · simp [Set.sdiff_eq_empty.mpr Set.inter_subset_left]
  have hU_ae : U =ᵐ[volume] (split0 d) ⁻¹' A := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · simp [U, Set.sdiff_eq_empty.mpr Set.inter_subset_right]
    · refine measure_mono_null (fun u hu ↦ ?_) hnull
      simp only [U, Set.mem_sdiff, Set.mem_inter_iff, not_and] at hu
      by_contra hne
      exact hu.2 hne hu.1
  rw [setLIntegral_congr hpre_ae, ← him,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU
      (fun u _ ↦ (hasFDerivAt_ratioPhi u).hasFDerivWithinAt)
      (injOn_ratioPhi_coord_ne_zero.mono Set.inter_subset_left)]
  have hintegrand : ∀ u : EuclideanSpace ℝ (Fin (d + 1)),
      ENNReal.ofReal |(ratioPhiFDeriv u).det| *
          TauCeti.Probability.multivariateGaussianPDF μ S (ratioPhi u) =
        ENNReal.ofReal (jointRatioPDFReal μ S (split0 d u).1 (split0 d u).2) := fun u ↦ by
    have hu1 : (split0 d u).1 = u 0 := rfl
    rw [det_ratioPhiFDeriv_eq, abs_pow,
      TauCeti.Probability.multivariateGaussianPDF_def,
      ← ENNReal.ofReal_mul (pow_nonneg (abs_nonneg _) _), mul_comm,
      ratioPhi_eq_ratioTransform_split0, ← hu1,
      ← jointRatioPDFReal_eq_multivariateGaussianPDFReal]
  simp_rw [hintegrand]
  rw [setLIntegral_congr hU_ae]
  have hmeas_g : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (jointRatioPDFReal μ S p.1 p.2)) :=
    (measurable_jointRatioPDFReal μ S).ennreal_ofReal
  rw [← lintegral_indicator ((split0 d).measurable hA), ← lintegral_indicator hA]
  have hind : (split0 d ⁻¹' A).indicator
      (fun u ↦ ENNReal.ofReal (jointRatioPDFReal μ S (split0 d u).1 (split0 d u).2)) =
      fun u ↦ A.indicator (fun q ↦ ENNReal.ofReal (jointRatioPDFReal μ S q.1 q.2))
        (split0 d u) := by
    ext u
    by_cases hu : split0 d u ∈ A <;> simp [hu]
  rw [hind, hsplit.lintegral_comp (hmeas_g.indicator hA)]

/-- For every `y` and positive-definite `S`, `z ↦ jointRatioPDFReal μ S z y` is Lebesgue
integrable. -/
theorem integrable_jointRatioPDFReal (μ : EuclideanSpace ℝ (Fin (d + 1)))
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z : ℝ ↦ jointRatioPDFReal μ S z y) := by
  let M := ratioQuadM S y
  let b := ratioShiftB μ S y
  let a := ratioDiscrA μ S y
  have hM : 0 < M := ratioQuadM_pos hS y
  have ha : 0 < a := ratioDiscrA_pos μ hS y
  have hnormC : 0 ≤ normalRatioNormConst S := normalRatioNormConst_nonneg S
  let C0 : ℝ := normalRatioNormConst S * Real.exp (1 / 2 - M * a / 2) * (1 + |b|) ^ d *
    ((Nat.factorial d : ℝ) / ((M / 4) / 2) ^ d * Real.exp (M / 4))
  have hbase : Integrable (fun z : ℝ ↦ Real.exp (-(M / 4) * (z - b) ^ 2)) := by
    have h0 : Integrable (fun u : ℝ ↦ Real.exp (-(M / 4) * u ^ 2)) :=
      integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < M / 4)
    have hmp : MeasurePreserving (fun z : ℝ ↦ z + (-b)) volume volume :=
      measurePreserving_add_right volume (-b)
    simpa only [Function.comp_def, ← sub_eq_add_neg] using
      (hmp.integrable_comp h0.aestronglyMeasurable).mpr h0
  refine (hbase.const_mul C0).mono'
    ((continuous_jointRatioPDFReal μ S).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (jointRatioPDFReal_nonneg μ S z y),
    jointRatioPDFReal_def, inner_inv_ratioTransform_sub μ hS z y]
  have hexp_eq : -((M * ((z - b) ^ 2 + a) - 1)) / 2 =
      (1 / 2 - M * a / 2) + (-(M / 4) * |z - b| ^ 2 + -(M / 4) * (z - b) ^ 2) := by
    rw [sq_abs]; ring
  rw [hexp_eq, Real.exp_add, Real.exp_add]
  have hpow_le : |z| ^ d ≤ (1 + |b|) ^ d * (1 + |z - b|) ^ d := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (abs_nonneg z) ?_ d
    have htri : |z| ≤ |z - b| + |b| := by
      simpa [sub_add_cancel] using abs_add_le (z - b) b
    nlinarith [abs_nonneg (z - b), abs_nonneg b]
  have hschwartz : (1 + |z - b|) ^ d * Real.exp (-(M / 4) * |z - b| ^ 2) ≤
      (Nat.factorial d : ℝ) / ((M / 4) / 2) ^ d * Real.exp (M / 4) := by
    simpa only [neg_mul] using
      TauCeti.one_add_pow_mul_exp_neg_mul_sq_le (by positivity : (0 : ℝ) < M / 4) d
  calc
    normalRatioNormConst S *
        (Real.exp (1 / 2 - M * a / 2) *
          (Real.exp (-(M / 4) * |z - b| ^ 2) * Real.exp (-(M / 4) * (z - b) ^ 2))) *
        |z| ^ d
      = normalRatioNormConst S * Real.exp (1 / 2 - M * a / 2) *
          (|z| ^ d * Real.exp (-(M / 4) * |z - b| ^ 2)) *
          Real.exp (-(M / 4) * (z - b) ^ 2) := by ring
    _ ≤ normalRatioNormConst S * Real.exp (1 / 2 - M * a / 2) *
          (((1 + |b|) ^ d * (1 + |z - b|) ^ d) * Real.exp (-(M / 4) * |z - b| ^ 2)) *
          Real.exp (-(M / 4) * (z - b) ^ 2) := by
        gcongr
    _ = normalRatioNormConst S * Real.exp (1 / 2 - M * a / 2) * (1 + |b|) ^ d *
          ((1 + |z - b|) ^ d * Real.exp (-(M / 4) * |z - b| ^ 2)) *
          Real.exp (-(M / 4) * (z - b) ^ 2) := by ring
    _ ≤ C0 * Real.exp (-(M / 4) * (z - b) ^ 2) := by
        dsimp only [C0]
        gcongr

/-- **Main pushforward density theorem**: when `S` is positive definite, `normalRatioMeasure μ S`
is Lebesgue measure weighted by `normalRatioPDF μ S`. -/
theorem normalRatioMeasure_eq_withDensity (μ : EuclideanSpace ℝ (Fin (d + 1)))
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef) :
    normalRatioMeasure μ S = volume.withDensity (normalRatioPDF μ S) := by
  have hΦ : Measurable (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ (x 0, normalRatioMap x)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) 0).measurable.prodMk
      measurable_normalRatioMap
  have hmap_snd : normalRatioMeasure μ S =
      ((multivariateGaussian μ S).map (fun x ↦ (x 0, normalRatioMap x))).map Prod.snd := by
    rw [normalRatioMeasure_def, Measure.map_map measurable_snd hΦ]
    rfl
  rw [hmap_snd, map_pair_normalRatioMap_multivariateGaussian_eq_withDensity μ hS]
  ext A hA
  rw [Measure.map_apply measurable_snd hA, withDensity_apply _ (measurable_snd hA),
    withDensity_apply _ hA, ← lintegral_indicator (measurable_snd hA),
    ← lintegral_indicator hA]
  have hmeas_ind : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (Prod.snd ⁻¹' A).indicator (fun q ↦ ENNReal.ofReal (jointRatioPDFReal μ S q.1 q.2)) p) :=
    ((measurable_jointRatioPDFReal μ S).ennreal_ofReal).indicator (measurable_snd hA)
  rw [lintegral_prod_symm _ hmeas_ind.aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ A
  · simp only [Set.indicator_of_mem hy]
    have hind_eq : (fun z : ℝ ↦ (Prod.snd ⁻¹' A).indicator
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (jointRatioPDFReal μ S q.1 q.2)) (z, y)) =
        fun z : ℝ ↦ ENNReal.ofReal (jointRatioPDFReal μ S z y) := by
      ext z
      simp [Set.indicator_of_mem (show (z, y) ∈ Prod.snd ⁻¹' A from hy)]
    rw [hind_eq, ← ofReal_integral_eq_lintegral_ofReal (integrable_jointRatioPDFReal μ hS y)
      (Filter.Eventually.of_forall fun z ↦ jointRatioPDFReal_nonneg μ S z y),
      ← normalRatioPDFReal_def, ← normalRatioPDF_def]
  · simp [hy]

/-- The law `normalRatioMeasure μ S` admits a density with respect to Lebesgue measure when `S` is
positive definite. -/
theorem hasPDF_normalRatioMeasure (μ : EuclideanSpace ℝ (Fin (d + 1)))
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef) :
    HasPDF (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (normalRatioMeasure μ S) :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity (measurable_normalRatioPDF μ S).aemeasurable
    ⟨aemeasurable_id, by rw [Measure.map_id, normalRatioMeasure_eq_withDensity μ hS]⟩

/-- Any random vector with a nondegenerate multivariate Gaussian law induces a ratio vector
having a probability density function. -/
theorem hasPDF_normalRatioMap_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin (d + 1))} {μ : EuclideanSpace ℝ (Fin (d + 1))}
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef)
    (hX : HasLaw X (multivariateGaussian μ S) P) :
    HasPDF (fun ω ↦ normalRatioMap (X ω)) P := by
  have hY : HasLaw (fun ω ↦ normalRatioMap (X ω)) (normalRatioMeasure μ S) P :=
    HasLaw.fun_comp ⟨measurable_normalRatioMap.aemeasurable, (normalRatioMeasure_def μ S).symm⟩ hX
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_normalRatioPDF μ S).aemeasurable
    (by rwa [← normalRatioMeasure_eq_withDensity μ hS])

/-- The Lebesgue density of `normalRatioMap ∘ X` is a.e. equal to `normalRatioPDF μ S`. -/
theorem pdf_normalRatioMap_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin (d + 1))} {μ : EuclideanSpace ℝ (Fin (d + 1))}
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef)
    (hX : HasLaw X (multivariateGaussian μ S) P) :
    pdf (fun ω ↦ normalRatioMap (X ω)) P =ᵐ[volume] normalRatioPDF μ S := by
  have hY : HasLaw (fun ω ↦ normalRatioMap (X ω)) (normalRatioMeasure μ S) P :=
    HasLaw.fun_comp ⟨measurable_normalRatioMap.aemeasurable, (normalRatioMeasure_def μ S).symm⟩ hX
  exact TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_normalRatioPDF μ S).aemeasurable
    (by rwa [← normalRatioMeasure_eq_withDensity μ hS])

/-- The Radon–Nikodym derivative of `normalRatioMeasure μ S` with respect to Lebesgue measure
agrees a.e. with `normalRatioPDF μ S`. -/
theorem rnDeriv_normalRatioMeasure (μ : EuclideanSpace ℝ (Fin (d + 1)))
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef) :
    (normalRatioMeasure μ S).rnDeriv volume =ᵐ[volume] normalRatioPDF μ S := by
  rw [normalRatioMeasure_eq_withDensity μ hS]
  exact Measure.rnDeriv_withDensity _ (measurable_normalRatioPDF μ S)

/-- Total `ℝ≥0∞` integral of `normalRatioPDF μ S` equals `1` when `S` is positive definite. -/
theorem lintegral_normalRatioPDF_eq_one (μ : EuclideanSpace ℝ (Fin (d + 1)))
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef) :
    ∫⁻ y, normalRatioPDF μ S y = 1 := by
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← normalRatioMeasure_eq_withDensity μ hS, measure_univ]

/-- When `S` is positive definite, `normalRatioPDFReal μ S` is Lebesgue integrable. -/
theorem integrable_normalRatioPDFReal (μ : EuclideanSpace ℝ (Fin (d + 1)))
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef) :
    Integrable (normalRatioPDFReal μ S) := by
  refine TauCeti.Probability.integrable_of_eq_withDensity (ν := normalRatioMeasure μ S) ?_
    (measurable_normalRatioPDFReal μ S).aemeasurable
    (Filter.Eventually.of_forall (normalRatioPDFReal_nonneg μ S))
  rw [normalRatioMeasure_eq_withDensity μ hS]
  exact congrArg volume.withDensity (funext (normalRatioPDF_def μ S))

/-- Total Bochner integral of `normalRatioPDFReal μ S` equals `1` when `S` is positive definite.
-/
theorem integral_normalRatioPDFReal_eq_one (μ : EuclideanSpace ℝ (Fin (d + 1)))
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef) :
    ∫ y, normalRatioPDFReal μ S y = 1 := by
  have hof : ENNReal.ofReal (∫ y, normalRatioPDFReal μ S y) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_normalRatioPDFReal μ hS)
      (Filter.Eventually.of_forall (normalRatioPDFReal_nonneg μ S))]
    simp_rw [← normalRatioPDF_def]
    exact lintegral_normalRatioPDF_eq_one μ hS
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (normalRatioPDFReal_nonneg μ S)) zero_le_one] at hof
  exact hof

end PushforwardDensity

section HeavyTail

/-- For `d = 1`, `μ = 0`, and `S = 1`, `normalRatioPDFReal` equals the standard Cauchy density
`(π * (1 + (y 0) ^ 2))⁻¹`. -/
theorem normalRatioPDFReal_zero_one_eq_cauchy (y : EuclideanSpace ℝ (Fin 1)) :
    normalRatioPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) y = (Real.pi * (1 + (y 0) ^ 2))⁻¹ := by
  let c : ℝ := (1 + (y 0) ^ 2) / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hjoint : ∀ z : ℝ,
      jointRatioPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) z y =
        (2 * Real.pi)⁻¹ * (|z| * Real.exp (-c * z ^ 2)) := fun z ↦ by
    rw [jointRatioPDFReal_def, normalRatioNormConst_def]
    have hnormC : (2 * Real.pi) ^ (-((1 + 1 : ℕ) : ℝ) / 2) *
        (1 : Matrix (Fin 2) (Fin 2) ℝ).det ^ (-(1 : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
      rw [Matrix.det_one, Real.one_rpow, mul_one,
        show (-((1 + 1 : ℕ) : ℝ) / 2) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    have hinner : ⟪ratioTransform z y - 0,
        (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.toEuclideanLin (ratioTransform z y - 0)⟫ =
        (1 + (y 0) ^ 2) * z ^ 2 := by
      rw [sub_zero, inv_one, show (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin = LinearMap.id from
        by ext x i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_one],
        LinearMap.id_apply, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, ratioTransform_zero]
      have h1 : ratioTransform z y 1 = z * y 0 := by
        simpa using ratioTransform_succ z y 0
      rw [h1]
      ring
    rw [hnormC, hinner, pow_one]
    have hexp : -(1 + (y 0) ^ 2) * z ^ 2 / 2 = -c * z ^ 2 := by dsimp [c]; ring
    rw [show -((1 + (y 0) ^ 2) * z ^ 2) / 2 = -(1 + (y 0) ^ 2) * z ^ 2 / 2 by ring, hexp]
    ring
  have hIoi : ∫ z in Set.Ioi (0 : ℝ), z * Real.exp (-c * z ^ 2) = (2 * c)⁻¹ := by
    let F : ℝ → ℝ := fun z ↦ -(2 * c)⁻¹ * Real.exp (-c * z ^ 2)
    have hderiv : ∀ z ∈ Set.Ici (0 : ℝ), HasDerivAt F (z * Real.exp (-c * z ^ 2)) z := by
      intro z _
      have hpow : HasDerivAt (fun x : ℝ ↦ -c * x ^ 2) (-c * (2 * z)) z := by
        simpa using (hasDerivAt_pow 2 z).const_mul (-c)
      have hmul : HasDerivAt F (-(2 * c)⁻¹ * (Real.exp (-c * z ^ 2) * (-c * (2 * z)))) z :=
        hpow.exp.const_mul (-(2 * c)⁻¹)
      refine hmul.congr_deriv ?_
      field_simp [hc.ne']
    have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
      have hexp_lim : Filter.Tendsto (fun z : ℝ ↦ Real.exp (-c * z ^ 2)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          ((Filter.tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
      simpa only [F, mul_zero] using hexp_lim.const_mul (-(2 * c)⁻¹)
    have hint : IntegrableOn (fun z : ℝ ↦ z * Real.exp (-c * z ^ 2)) (Set.Ioi 0) :=
      (integrable_mul_exp_neg_mul_sq hc).integrableOn
    simpa [F] using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [normalRatioPDFReal_def]
  simp_rw [hjoint]
  rw [integral_const_mul,
    show (∫ z : ℝ, |z| * Real.exp (-c * z ^ 2)) =
      ∫ z : ℝ, (fun t : ℝ ↦ t * Real.exp (-c * t ^ 2)) |z| by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        simp only [sq_abs],
    integral_comp_abs (f := fun t : ℝ ↦ t * Real.exp (-c * t ^ 2)), hIoi]
  dsimp [c]
  field_simp [Real.pi_ne_zero]

/-- For `d = 1`, `μ = 0`, and `S = 1`, the ratio vector has no finite first moment. -/
theorem not_integrable_norm_normalRatioMeasure_zero_one :
    ¬ Integrable (fun y ↦ ‖y‖) (normalRatioMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hS : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_ofLp (Fin 1)).trans (volume_preserving_funUnique (Fin 1) ℝ)
  have he_apply : ∀ y : EuclideanSpace ℝ (Fin 1), e y = y 0 := fun _ ↦ rfl
  have he_symm_apply : ∀ t : ℝ, (e.symm t) 0 = t := fun _ ↦ rfl
  have hmap_eq : (normalRatioMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1).map e =
      cauchyMeasure 0 1 := by
    rw [normalRatioMeasure_eq_withDensity 0 hS, MeasurableEquiv.map_withDensity,
      he.map_eq, cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [normalRatioPDF_def, normalRatioPDFReal_zero_one_eq_cauchy, he_symm_apply, cauchyPDF_def]
    congr 1
    rw [cauchyPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one, one_pow, mul_inv]
    rw [add_comm (1 : ℝ)]
  intro hint
  have hnorm_eq : ∀ y : EuclideanSpace ℝ (Fin 1), ‖y‖ = |e y| := fun y ↦ by
    have hsq : ‖y‖ ^ 2 = |e y| ^ 2 := by
      rw [he_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg y) (abs_nonneg (e y))).mp hsq
  have hint_abs : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦ |e y|)
      (normalRatioMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    hint.congr (Filter.Eventually.of_forall fun y ↦ hnorm_eq y)
  have hint_id_cauchy : Integrable (fun t : ℝ ↦ |t|) (cauchyMeasure 0 1) := by
    rw [← hmap_eq]
    exact (integrable_map_measure (by fun_prop) e.measurable.aemeasurable).mpr hint_abs
  have hint_id : Integrable (id : ℝ → ℝ) (cauchyMeasure 0 1) :=
    (integrable_norm_iff measurable_id.aestronglyMeasurable).mp (by simpa using hint_id_cauchy)
  exact TauCeti.Probability.not_integrable_id_cauchyMeasure 0 one_ne_zero hint_id

end HeavyTail

section NormConstErratum

variable {d : ℕ}

private lemma integral_multivariateGaussianPDFReal_eq_one (μ : EuclideanSpace ℝ (Fin (d + 1)))
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef) :
    ∫ x, TauCeti.Probability.multivariateGaussianPDFReal μ S x = 1 := by
  have h1 : ∫ x, TauCeti.Probability.multivariateGaussianPDFReal μ S x * (1 : ℝ) =
      ∫ _, (1 : ℝ) ∂(multivariateGaussian μ S) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ]
    simp_rw [TauCeti.Probability.multivariateGaussianPDF_def]
    exact (TauCeti.Probability.integral_withDensity_ofReal
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal μ S).aemeasurable
      (Filter.Eventually.of_forall
        (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ S))
      (fun _ ↦ (1 : ℝ))).symm
  simpa using h1

/-- Integrating the literal Gaussian density `multivariateGaussianPDFLitReal μ S` gives `S.det`
rather than `1`. -/
theorem integral_multivariateGaussianPDFLitReal_eq_det (μ : EuclideanSpace ℝ (Fin (d + 1)))
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef) :
    ∫ x, multivariateGaussianPDFLitReal μ S x = S.det := by
  have hcongr : (fun x ↦ multivariateGaussianPDFLitReal μ S x) =
      fun x ↦ S.det * TauCeti.Probability.multivariateGaussianPDFReal μ S x :=
    funext (multivariateGaussianPDFLitReal_eq_det_mul μ hS.det_pos)
  rw [hcongr, integral_const_mul, integral_multivariateGaussianPDFReal_eq_one μ hS, mul_one]

/-- Integrating the literal normal-ratio density `normalRatioPDFLitReal μ S` gives `S.det` rather
than `1`. -/
theorem integral_normalRatioPDFLitReal_eq_det (μ : EuclideanSpace ℝ (Fin (d + 1)))
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef) :
    ∫ y, normalRatioPDFLitReal μ S y = S.det := by
  have hcongr : (fun y ↦ normalRatioPDFLitReal μ S y) =
      fun y ↦ S.det * normalRatioPDFReal μ S y :=
    funext (normalRatioPDFLitReal_eq_det_mul μ hS.det_pos)
  rw [hcongr, integral_const_mul, integral_normalRatioPDFReal_eq_one μ hS, mul_one]

/-- Counterexample witnessing Erratum 1: for `μ = 0` and `S = 2 • 1` (`S.PosDef`), both literal
densities integrate to `2 ^ (d + 1) ≠ 1`. -/
theorem exists_normConstLit_counterexample (d : ℕ) :
    ∃ (μ : EuclideanSpace ℝ (Fin (d + 1))) (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ),
      S.PosDef ∧
        (∫ x, multivariateGaussianPDFLitReal μ S x) = (2 : ℝ) ^ (d + 1) ∧
        (∫ x, multivariateGaussianPDFLitReal μ S x) ≠ 1 ∧
        (∫ y, normalRatioPDFLitReal μ S y) = (2 : ℝ) ^ (d + 1) ∧
        (∫ y, normalRatioPDFLitReal μ S y) ≠ 1 := by
  refine ⟨0, (2 : ℝ) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ), ?_, ?_⟩
  · exact Matrix.PosDef.one.smul (by norm_num)
  have hS : ((2 : ℝ) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have hdet : ((2 : ℝ) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)).det = (2 : ℝ) ^ (d + 1) := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hne : (2 : ℝ) ^ (d + 1) ≠ 1 :=
    (one_lt_pow₀ one_lt_two (Nat.succ_ne_zero d)).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [integral_multivariateGaussianPDFLitReal_eq_det 0 hS, hdet]
  · rw [integral_multivariateGaussianPDFLitReal_eq_det 0 hS, hdet]; exact hne
  · rw [integral_normalRatioPDFLitReal_eq_det 0 hS, hdet]
  · rw [integral_normalRatioPDFLitReal_eq_det 0 hS, hdet]; exact hne

end NormConstErratum

end Papers.arxiv_2310_14306

end
