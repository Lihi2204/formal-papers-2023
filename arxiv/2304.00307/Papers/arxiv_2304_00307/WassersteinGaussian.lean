module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Colangeli, M. H. Duong, A. Muntean,
   "Model reduction of Brownian oscillators: quantification of errors and long-time behaviour",
   arXiv:2304.00307, https://arxiv.org/abs/2304.00307, DOI:
   https://doi.org/10.1088/1751-8121/ace948. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Basic

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Moment
import TauCeti.Probability.Distributions.Gaussian.LowDimension

/-!
# Quadratic Wasserstein Space, Gaussian Formulas, and Contraction Bounds

Formalization of the optimal-transport and Gaussian Wasserstein preliminaries from Section 2.1
of Colangeli, Duong, and Muntean, *Model reduction of Brownian oscillators: quantification of
errors and long-time behaviour* (`arXiv:2304.00307`, `error.tex`),
together with convolution and Markov-kernel disintegration bounds used in the oscillator error
analysis.

## Main declarations

- **Finite-second-moment space `P₂(ℝᵈ)` and variational `W₂²` (`\eqref{eq: W2}`)**:
  `Papers.arxiv_2304_00307.hasFiniteMoment_two_iff_integrable_sq`,
  `Papers.arxiv_2304_00307.isCoupling_iff_measure_prod_univ`,
  `Papers.arxiv_2304_00307.wassersteinEDist_two_sq_eq_iInf`,
  `Papers.arxiv_2304_00307.wassersteinEDist_two_toReal_sq_eq_sInf`,
  `Papers.arxiv_2304_00307.wassersteinSpace_two_dist_sq_eq_sInf`.
- **Multivariate Gaussian Bures–Wasserstein formula (`\eqref{eq: W2-Gaussians}`)**:
  `Papers.arxiv_2304_00307.wassersteinEDist_two_multivariateGaussian_rpow_two_symm`,
  `Papers.arxiv_2304_00307.wassersteinEDist_two_multivariateGaussian_toReal_sq_symm`.
- **One-dimensional Gaussian `W₂²` formula**:
  `Papers.arxiv_2304_00307.gaussianReal_eq_map_multivariateGaussian_finOne`,
  `Papers.arxiv_2304_00307.map_single_gaussianReal_eq_multivariateGaussian_finOne`,
  `Papers.arxiv_2304_00307.hasFiniteMoment_two_gaussianReal`,
  `Papers.arxiv_2304_00307.wassersteinEDist_two_gaussianReal_rpow_two`,
  `Papers.arxiv_2304_00307.wassersteinEDist_two_gaussianReal_toReal_sq`,
  `Papers.arxiv_2304_00307.wassersteinEDist_two_gaussianReal_sq_stdDev`,
  `Papers.arxiv_2304_00307.wassersteinEDist_two_gaussianReal_same_var`,
  `Papers.arxiv_2304_00307.sq_sqrt_sub_sqrt_le_abs`,
  `Papers.arxiv_2304_00307.wassersteinEDist_two_gaussianReal_toReal_sq_le_abs`.
- **Convolution contraction and Markov-kernel disintegration bounds**:
  `Papers.arxiv_2304_00307.hasFiniteMoment_two_conv_of_hasFiniteMoment`,
  `Papers.arxiv_2304_00307.wassersteinEDist_two_conv_right_le`,
  `Papers.arxiv_2304_00307.wassersteinEDist_two_conv_right_toReal_le`,
  `Papers.arxiv_2304_00307.wassersteinEDist_two_conv_right_toReal_sq_le`,
  `Papers.arxiv_2304_00307.wassersteinEDist_two_comp_le_integral`,
  `Papers.arxiv_2304_00307.wassersteinEDist_two_comp_const_le_integral`,
  `Papers.arxiv_2304_00307.affineGaussianKernel`,
  `Papers.arxiv_2304_00307.affineGaussianKernel_def`,
  `Papers.arxiv_2304_00307.affineGaussianKernel_apply`,
  `Papers.arxiv_2304_00307.instIsMarkovKernelAffineGaussianKernel`,
  `Papers.arxiv_2304_00307.hasFiniteMoment_two_comp_affineGaussian`,
  `Papers.arxiv_2304_00307.wassersteinEDist_two_affineGaussian_comp_le`,
  `Papers.arxiv_2304_00307.wassersteinEDist_two_affineGaussian_comp_gaussianReal_le`.

## Source correspondence

- `error.tex`:
  - Section 2.1 (`P_2(\mathbb{R}^d)` and `\eqref{eq: W2}`, lines 123–136):
    `hasFiniteMoment_two_iff_integrable_sq`, `isCoupling_iff_measure_prod_univ`,
    `wassersteinEDist_two_sq_eq_iInf`, `wassersteinEDist_two_toReal_sq_eq_sInf`,
    `wassersteinSpace_two_dist_sq_eq_sInf`.
  - `\eqref{eq: W2-Gaussians}` (lines 140–145):
    `wassersteinEDist_two_multivariateGaussian_toReal_sq_symm`.
  - One-dimensional Gaussian `W₂²` (lines 146–149):
    `gaussianReal_eq_map_multivariateGaussian_finOne`,
    `wassersteinEDist_two_gaussianReal_toReal_sq`,
    `wassersteinEDist_two_gaussianReal_sq_stdDev`.
  - Section 3 `(vi)` and Section 4 random-initial-data estimates (lines 435–444, 798):
    `wassersteinEDist_two_conv_right_le`, `wassersteinEDist_two_conv_right_toReal_le`,
    `wassersteinEDist_two_comp_le_integral`, `affineGaussianKernel`,
    `hasFiniteMoment_two_comp_affineGaussian`, `wassersteinEDist_two_affineGaussian_comp_le`.

## Formalization Notes

None for Section 2.1.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MatrixOrder

namespace Papers.arxiv_2304_00307

/-! ### 1. Finite Second Moments and Variational `W₂²` (`\eqref{eq: W2}`) -/

section VariationalW2

/-- A finite measure on a second-countable open-measurable normed group has finite second moment
if and only if `x ↦ ‖x‖ ^ 2` is integrable. -/
theorem hasFiniteMoment_two_iff_integrable_sq
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (μ : Measure E) [IsFiniteMeasure μ] :
    TauCeti.HasFiniteMoment 2 μ ↔ Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
  rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : E))
    measurable_edist_right.aestronglyMeasurable]
  have hcongr : MemLp (fun y : E ↦ edist (0 : E) y) 2 μ ↔ MemLp (id : E → E) 2 μ :=
    memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable aestronglyMeasurable_id
      (.of_forall fun y ↦ by simp [eDist_eq_eNorm_sub])
  exact hcongr.trans (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id)

/-- A measure `γ` on `X × X` is a coupling of `μ` and `ν` if and only if every measurable
cylinder `s ×ˢ Set.univ` has `γ`-measure `μ s` and `Set.univ ×ˢ s` has `γ`-measure `ν s`. -/
theorem isCoupling_iff_measure_prod_univ {X : Type*} [MeasurableSpace X]
    (γ : Measure (X × X)) (μ ν : Measure X) :
    TauCeti.IsCoupling γ μ ν ↔
      ∀ s, MeasurableSet s → γ (s ×ˢ Set.univ) = μ s ∧ γ (Set.univ ×ˢ s) = ν s :=
  ⟨fun h s hs ↦ ⟨h.measure_prod_univ (s := s) hs, h.measure_univ_prod (t := s) hs⟩,
    fun h ↦ TauCeti.isCoupling_of_measure_prod_univ_of_measure_univ_prod
      (fun s hs ↦ (h s hs).1) (fun t ht ↦ (h t ht).2)⟩

/-- Extended-valued variational formula for `W₂²` as the infimum of `∫⁻ z, edist z.1 z.2 ^ 2`
over all couplings `γ` of `μ` and `ν`. -/
theorem wassersteinEDist_two_sq_eq_iInf {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) =
      ⨅ (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (_ : TauCeti.IsCoupling γ μ ν), ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ := by
  have h := TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
    ENNReal.ofNat_ne_top μ ν
  simpa only [ENNReal.toReal_ofNat, TauCeti.transportCost_def] using h

private lemma integrable_norm_sub_sq_of_isCoupling {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : TauCeti.IsCoupling γ μ ν) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖z.1 - z.2‖ ^ 2) γ := by
  have hγ_prob : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hsub := (hμ.comp_measurePreserving hγ.measurePreserving_fst).sub
    (hν.comp_measurePreserving hγ.measurePreserving_snd)
  exact (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub

/-- Real-valued variational `W₂²` characterization for probability measures on `EuclideanSpace ℝ
(Fin d)` with finite second moments: `W₂(μ, ν)²` equals `sInf` of `∫ ‖x - y‖² dγ` over all
couplings `γ` of `μ` and `ν`. -/
theorem wassersteinEDist_two_toReal_sq_eq_sInf {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 =
      sInf {c : ℝ | ∃ γ, TauCeti.IsCoupling γ μ ν ∧ c = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ} := by
  set S : Set ℝ := {c : ℝ | ∃ γ, TauCeti.IsCoupling γ μ ν ∧ c = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ}
  have hne_top : TauCeti.wassersteinEDist 2 μ ν ≠ ∞ :=
    wassersteinEDist_two_ne_top_of_memLp hμ hν
  have hpow : TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) =
      ENNReal.ofReal ((TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2) := by
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hne_top]
  symm
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt (s := S) ?_ ?_ ?_
  · exact ⟨_, μ.prod ν, TauCeti.isCoupling_prod μ ν, rfl⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    have hint := integrable_norm_sub_sq_of_isCoupling hμ hν hγ
    have hle := TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top hγ
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hle
    have hle' : ENNReal.ofReal ((TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2) ≤
        ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ) := by
      rw [← hpow, ENNReal.rpow_two]
      exact hle.trans (TauCeti.lintegral_edist_sq_eq_ofReal_integral hint).le
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp hle'
  · intro w hw
    have hw_pos : 0 < w := lt_of_le_of_lt (sq_nonneg _) hw
    have hlt_sq : TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) < ENNReal.ofReal w := by
      rw [hpow]
      exact ENNReal.ofReal_lt_ofReal_iff hw_pos |>.mpr hw
    have hlt_w : TauCeti.wassersteinEDist 2 μ ν < ENNReal.ofReal (Real.sqrt w) := by
      have hsq : ENNReal.ofReal (Real.sqrt w) ^ (2 : ℝ) = ENNReal.ofReal w := by
        rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg w), Real.sq_sqrt hw_pos.le]
      rw [← hsq] at hlt_sq
      exact (ENNReal.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp hlt_sq
    obtain ⟨γ, hγ, hγ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.mp hlt_w
    have hint := integrable_norm_sub_sq_of_isCoupling hμ hν hγ
    have hγ_rpow : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ < ENNReal.ofReal w := by
      have hr : eLpNorm (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          edist z.1 z.2) 2 γ ^ (2 : ℝ) < ENNReal.ofReal (Real.sqrt w) ^ (2 : ℝ) :=
        ENNReal.rpow_lt_rpow hγ_lt two_pos
      rw [← ENNReal.toReal_ofNat 2,
        TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
          measurable_edist.aemeasurable,
        ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg w),
        Real.sq_sqrt hw_pos.le] at hr
      exact hr
    have hcost : ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ) < ENNReal.ofReal w := by
      simpa only [ENNReal.rpow_two, TauCeti.lintegral_edist_sq_eq_ofReal_integral hint] using
        hγ_rpow
    exact ⟨∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ, ⟨γ, hγ, rfl⟩, (ENNReal.ofReal_lt_ofReal_iff hw_pos).mp hcost⟩

/-- Variational `W₂²` formula read directly on the canonical Wasserstein space `P₂(ℝᵈ)`. -/
theorem wassersteinSpace_two_dist_sq_eq_sInf {d : ℕ}
    (μ ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) :
    dist μ ν ^ 2 =
      sInf {c : ℝ | ∃ γ, TauCeti.IsCoupling γ
        ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d)))
        ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) ∧ c = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ} := by
  rw [TauCeti.WassersteinSpace.dist_def]
  exact wassersteinEDist_two_toReal_sq_eq_sInf _ _ μ.hasFiniteMoment.memLp_id
    ν.hasFiniteMoment.memLp_id

end VariationalW2

/-! ### 2. Multivariate Givens–Shortt / Bures–Wasserstein (`\eqref{eq: W2-Gaussians}`) -/

section MultivariateGaussianW2

/-- `ENNReal` squared quadratic Wasserstein distance between two multivariate Gaussian laws on
`EuclideanSpace ℝ (Fin d)`, written in the symmetric Bures–Wasserstein form with
`√(V^{1/2} U V^{1/2})`. -/
theorem wassersteinEDist_two_multivariateGaussian_rpow_two_symm {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin d)) {U V : Matrix (Fin d) (Fin d) ℝ}
    (hU : U.PosSemidef) (hV : V.PosSemidef) :
    TauCeti.wassersteinEDist 2 (multivariateGaussian u U) (multivariateGaussian v V) ^ (2 : ℝ) =
      ENNReal.ofReal (‖u - v‖ ^ 2 + U.trace + V.trace -
        2 * (CFC.sqrt (CFC.sqrt V * U * CFC.sqrt V)).trace) := by
  rw [wassersteinEDist_two_multivariateGaussian_rpow_two_of_posSemidef hU hV,
    gaussianWassersteinSq_comm hU hV, TauCeti.gaussianWassersteinSq_def, norm_sub_rev]
  congr 1; ring

/-- Givens–Shortt / Bures–Wasserstein formula for the real squared quadratic Wasserstein distance
between two multivariate Gaussian laws on `EuclideanSpace ℝ (Fin d)`:
`W₂(N(u, U), N(v, V))² = ‖u - v‖² + tr U + tr V - 2 tr √(V^{1/2} U V^{1/2})`. -/
theorem wassersteinEDist_two_multivariateGaussian_toReal_sq_symm {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin d)) {U V : Matrix (Fin d) (Fin d) ℝ}
    (hU : U.PosSemidef) (hV : V.PosSemidef) :
    (TauCeti.wassersteinEDist 2 (multivariateGaussian u U)
        (multivariateGaussian v V)).toReal ^ 2 =
      ‖u - v‖ ^ 2 + U.trace + V.trace -
        2 * (CFC.sqrt (CFC.sqrt V * U * CFC.sqrt V)).trace := by
  rw [wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef hU hV,
    gaussianWassersteinSq_comm hU hV, TauCeti.gaussianWassersteinSq_def, norm_sub_rev]
  ring

end MultivariateGaussianW2

/-! ### 3. One-Dimensional Gaussian `W₂²` Formulas -/

section UnivariateGaussianW2

private lemma norm_sq_toLp_finOne (x y : ℝ) :
    ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ x) - WithLp.toLp 2 (fun _ : Fin 1 ↦ y)‖ ^ 2 =
      (x - y) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Finset.univ_unique, Real.norm_eq_abs, sq_abs]

private lemma cfcSqrt_smul_one_finOne {c : ℝ} (hc : 0 ≤ c) :
    CFC.sqrt (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      Real.sqrt c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hnonneg : (0 : Matrix (Fin 1) (Fin 1) ℝ) ≤
      Real.sqrt c • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg c)).nonneg
  have hsq : (Real.sqrt c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
      (Real.sqrt c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [smul_mul_smul_comm, mul_one, Real.mul_self_sqrt hc]
  exact CFC.sqrt_unique hsq hnonneg

private lemma single_finOne_eq (x : ℝ) :
    EuclideanSpace.single (0 : Fin 1) x = WithLp.toLp 2 (fun _ : Fin 1 ↦ x) := by
  ext i; fin_cases i; simp

private lemma isometry_single_finOne :
    Isometry (EuclideanSpace.single (0 : Fin 1) : ℝ → EuclideanSpace ℝ (Fin 1)) := by
  intro x y
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, single_finOne_eq, single_finOne_eq,
    EuclideanSpace.norm_eq]
  simp [Finset.univ_unique, Real.sqrt_sq_eq_abs]

private lemma measurableEmbedding_single_finOne :
    MeasurableEmbedding (EuclideanSpace.single (0 : Fin 1) : ℝ → EuclideanSpace ℝ (Fin 1)) := by
  let e : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)
      invFun := fun x ↦ x 0
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by ext i; fin_cases i; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  rw [show (EuclideanSpace.single (0 : Fin 1) : ℝ → EuclideanSpace ℝ (Fin 1)) =
      e.toMeasurableEquiv from funext fun x ↦ single_finOne_eq x]
  exact e.toMeasurableEquiv.measurableEmbedding

/-- Pushing `gaussianReal m v` forward along `EuclideanSpace.single 0` yields the `Fin 1`
multivariate Gaussian with mean `toLp 2 (fun _ ↦ m)` and covariance `Matrix.of (fun _ _ ↦ v)`. -/
theorem map_single_gaussianReal_eq_multivariateGaussian_finOne (m : ℝ) (v : ℝ≥0) :
    (gaussianReal m v).map (EuclideanSpace.single (0 : Fin 1)) =
      multivariateGaussian (WithLp.toLp 2 (fun _ : Fin 1 ↦ m))
        (Matrix.of fun _ _ : Fin 1 ↦ (v : ℝ)) := by
  have h := EuclideanSpace.multivariateGaussian_eq_map_single
    (WithLp.toLp 2 (fun _ : Fin 1 ↦ m)) (Matrix.of fun _ _ : Fin 1 ↦ (v : ℝ))
  simp only [Fin.default_eq_zero, Matrix.of_apply, Real.toNNReal_coe] at h
  convert h.symm

/-- Recovering `gaussianReal m ⟨v, hv⟩` as the coordinate pushforward of the `Fin 1` multivariate
Gaussian with mean `toLp 2 (fun _ ↦ m)` and `1 × 1` covariance `Matrix.of (fun _ _ ↦ v)`. -/
theorem gaussianReal_eq_map_multivariateGaussian_finOne (m : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    gaussianReal m ⟨v, hv⟩ =
      (multivariateGaussian (WithLp.toLp 2 (fun _ : Fin 1 ↦ m))
        (Matrix.of fun _ _ : Fin 1 ↦ v)).map (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by
  let w : ℝ≥0 := ⟨v, hv⟩
  change gaussianReal m w = _
  have hmg := map_single_gaussianReal_eq_multivariateGaussian_finOne m w
  have hcoe : (w : ℝ) = v := rfl
  rw [hcoe] at hmg
  rw [← hmg, Measure.map_map (by fun_prop) (measurableEmbedding_single_finOne.measurable)]
  simp only [Function.comp_def, single_finOne_eq, WithLp.ofLp_toLp]
  exact Measure.map_id.symm

/-- Every real Gaussian law `gaussianReal m v` has finite second moment. -/
theorem hasFiniteMoment_two_gaussianReal (m : ℝ) (v : ℝ≥0) :
    TauCeti.HasFiniteMoment 2 (gaussianReal m v) := by
  rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ))
    measurable_edist_right.aestronglyMeasurable]
  exact (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable aestronglyMeasurable_id
    (.of_forall fun y ↦ by simp [eDist_eq_eNorm_sub])).2 (memLp_id_gaussianReal 2)

private lemma gaussianWassersteinSq_finOne (u₁ u₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    TauCeti.gaussianWassersteinSq (WithLp.toLp 2 (fun _ : Fin 1 ↦ u₁))
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ u₂))
        (Matrix.of fun _ _ : Fin 1 ↦ (v₁ : ℝ)) (Matrix.of fun _ _ : Fin 1 ↦ (v₂ : ℝ)) =
      (u₁ - u₂) ^ 2 + (Real.sqrt v₁ - Real.sqrt v₂) ^ 2 := by
  have hmat (c : ℝ) :
      (Matrix.of fun _ _ : Fin 1 ↦ c) = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [TauCeti.gaussianWassersteinSq_def, norm_sq_toLp_finOne, hmat v₁, hmat v₂,
    cfcSqrt_smul_one_finOne v₁.coe_nonneg]
  simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one, smul_eq_mul,
    mul_one, smul_mul_smul_comm,
    cfcSqrt_smul_one_finOne (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) v₂.coe_nonneg)
      (Real.sqrt_nonneg _))]
  have hrad : Real.sqrt (Real.sqrt v₁ * v₂ * Real.sqrt v₁) = Real.sqrt v₁ * Real.sqrt v₂ := by
    rw [mul_right_comm, Real.mul_self_sqrt v₁.coe_nonneg, Real.sqrt_mul v₁.coe_nonneg]
  rw [hrad,
    show (Real.sqrt v₁ - Real.sqrt v₂) ^ 2 =
      Real.sqrt v₁ ^ 2 + Real.sqrt v₂ ^ 2 - 2 * (Real.sqrt v₁ * Real.sqrt v₂) by ring,
    Real.sq_sqrt v₁.coe_nonneg, Real.sq_sqrt v₂.coe_nonneg]
  ring

private lemma posSemidef_finOne {v : ℝ} (hv : 0 ≤ v) :
    (Matrix.of fun _ _ : Fin 1 ↦ v).PosSemidef := by
  have hmat : (Matrix.of fun _ _ : Fin 1 ↦ v) = v • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hmat]
  exact Matrix.PosSemidef.one.smul hv

/-- Extended-valued squared quadratic Wasserstein distance between two real Gaussian laws:
`W₂(N(u₁, v₁), N(u₂, v₂))² = ENNReal.ofReal ((u₁ - u₂)² + (√v₁ - √v₂)²)`. -/
theorem wassersteinEDist_two_gaussianReal_rpow_two (u₁ u₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    TauCeti.wassersteinEDist 2 (gaussianReal u₁ v₁) (gaussianReal u₂ v₂) ^ (2 : ℝ) =
      ENNReal.ofReal ((u₁ - u₂) ^ 2 + (Real.sqrt v₁ - Real.sqrt v₂) ^ 2) := by
  rw [← TauCeti.wassersteinEDist_map_eq measurableEmbedding_single_finOne isometry_single_finOne
      (gaussianReal u₁ v₁) (gaussianReal u₂ v₂),
    map_single_gaussianReal_eq_multivariateGaussian_finOne,
    map_single_gaussianReal_eq_multivariateGaussian_finOne,
    wassersteinEDist_two_multivariateGaussian_rpow_two_of_posSemidef
      (posSemidef_finOne v₁.coe_nonneg) (posSemidef_finOne v₂.coe_nonneg),
    gaussianWassersteinSq_finOne]

/-- Real squared quadratic Wasserstein distance between two real Gaussian laws:
`W₂(N(u₁, v₁), N(u₂, v₂))² = (u₁ - u₂)² + (√v₁ - √v₂)²`. -/
theorem wassersteinEDist_two_gaussianReal_toReal_sq (u₁ u₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    (TauCeti.wassersteinEDist 2 (gaussianReal u₁ v₁) (gaussianReal u₂ v₂)).toReal ^ 2 =
      (u₁ - u₂) ^ 2 + (Real.sqrt v₁ - Real.sqrt v₂) ^ 2 := by
  rw [← TauCeti.wassersteinEDist_map_eq measurableEmbedding_single_finOne isometry_single_finOne
      (gaussianReal u₁ v₁) (gaussianReal u₂ v₂),
    map_single_gaussianReal_eq_multivariateGaussian_finOne,
    map_single_gaussianReal_eq_multivariateGaussian_finOne,
    wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef
      (posSemidef_finOne v₁.coe_nonneg) (posSemidef_finOne v₂.coe_nonneg),
    gaussianWassersteinSq_finOne]

/-- One-dimensional Gaussian `W₂²` formula parametrized by nonnegative standard deviations
`σ₁, σ₂ ≥ 0`: `W₂(N(u₁, σ₁²), N(u₂, σ₂²))² = (u₁ - u₂)² + (σ₁ - σ₂)²`. -/
theorem wassersteinEDist_two_gaussianReal_sq_stdDev (u₁ u₂ : ℝ)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) :
    (TauCeti.wassersteinEDist 2
        (gaussianReal u₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩)
        (gaussianReal u₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩)).toReal ^ 2 =
      (u₁ - u₂) ^ 2 + (σ₁ - σ₂) ^ 2 := by
  let v₁ : ℝ≥0 := NNReal.mk (σ₁ ^ 2) (sq_nonneg σ₁)
  let v₂ : ℝ≥0 := NNReal.mk (σ₂ ^ 2) (sq_nonneg σ₂)
  change (TauCeti.wassersteinEDist 2 (gaussianReal u₁ v₁) (gaussianReal u₂ v₂)).toReal ^ 2 =
    (u₁ - u₂) ^ 2 + (σ₁ - σ₂) ^ 2
  rw [wassersteinEDist_two_gaussianReal_toReal_sq]
  simp only [v₁, v₂, NNReal.coe_mk, Real.sqrt_sq hσ₁, Real.sqrt_sq hσ₂]

/-- Exact `2`-Wasserstein distance between two equal-variance real Gaussian laws:
`W₂(N(u₁, v), N(u₂, v)) = ENNReal.ofReal |u₁ - u₂|`. -/
theorem wassersteinEDist_two_gaussianReal_same_var (u₁ u₂ : ℝ) (v : ℝ≥0) :
    TauCeti.wassersteinEDist 2 (gaussianReal u₁ v) (gaussianReal u₂ v) =
      ENNReal.ofReal |u₁ - u₂| := by
  have h := wassersteinEDist_two_gaussianReal_rpow_two u₁ u₂ v v
  rw [sub_self, zero_pow two_ne_zero, add_zero, ← sq_abs (u₁ - u₂),
    ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.rpow_two (ENNReal.ofReal |u₁ - u₂|)] at h
  exact ENNReal.rpow_left_injective two_ne_zero h

/-- Elementary square-root inequality: `(√a - √b)² ≤ |a - b|` for all `a, b ≥ 0`. -/
theorem sq_sqrt_sub_sqrt_le_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
  have hsum : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt a + Real.sqrt b := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  calc (Real.sqrt a - Real.sqrt b) ^ 2
      = |Real.sqrt a - Real.sqrt b| * |Real.sqrt a - Real.sqrt b| := by rw [← sq_abs, sq]
    _ ≤ |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |(Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b)| := by
        rw [abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
    _ = |a - b| := by
        rw [show (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) =
            Real.sqrt a ^ 2 - Real.sqrt b ^ 2 by ring, Real.sq_sqrt ha, Real.sq_sqrt hb]

/-- Variance-difference upper bound for one-dimensional Gaussian `W₂²`:
`W₂(N(u₁, v₁), N(u₂, v₂))² ≤ (u₁ - u₂)² + |v₁ - v₂|`. -/
theorem wassersteinEDist_two_gaussianReal_toReal_sq_le_abs (u₁ u₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    (TauCeti.wassersteinEDist 2 (gaussianReal u₁ v₁) (gaussianReal u₂ v₂)).toReal ^ 2 ≤
      (u₁ - u₂) ^ 2 + |(v₁ : ℝ) - v₂| := by
  rw [wassersteinEDist_two_gaussianReal_toReal_sq]
  exact add_le_add le_rfl (sq_sqrt_sub_sqrt_le_abs v₁.coe_nonneg v₂.coe_nonneg)

end UnivariateGaussianW2

/-! ### 4. Convolution Contraction and Markov-Kernel Disintegration Bounds -/

section ConvolutionAndKernel

/-- Convolving two finite-second-moment measures preserves finite second moments. -/
theorem hasFiniteMoment_two_conv_of_hasFiniteMoment
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] [MeasurableAdd₂ E] {μ ρ₀ : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ρ₀]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hρ : TauCeti.HasFiniteMoment 2 ρ₀) :
    TauCeti.HasFiniteMoment 2 (μ ∗ ρ₀) := by
  rw [Measure.conv, TauCeti.hasFiniteMoment_map_iff_memLp_edist measurable_add.aemeasurable 0]
  have hfst : MemLp (Prod.fst : E × E → E) 2 (μ.prod ρ₀) := by
    have hmp : MemLp id 2 ((μ.prod ρ₀).map Prod.fst) := by
      rw [Measure.map_fst_prod]
      exact hμ.memLp_id.smul_measure (measure_ne_top ρ₀ Set.univ)
    exact hmp.comp_of_map measurable_fst.aemeasurable
  have hsnd : MemLp (Prod.snd : E × E → E) 2 (μ.prod ρ₀) := by
    have hmp : MemLp id 2 ((μ.prod ρ₀).map Prod.snd) := by
      rw [Measure.map_snd_prod]
      exact hρ.memLp_id.smul_measure (measure_ne_top μ Set.univ)
    exact hmp.comp_of_map measurable_snd.aemeasurable
  have hsum : MemLp (fun z : E × E ↦ z.1 + z.2) 2 (μ.prod ρ₀) := hfst.add hsnd
  exact (memLp_congr_eNorm hsum.aestronglyMeasurable
    (measurable_edist_left.comp measurable_add).aestronglyMeasurable
    (.of_forall fun z ↦ by simp [eDist_eq_eNorm_sub])).1 hsum

/-- Convolution with a common probability measure does not increase `W₂` (`ENNReal` form). -/
theorem wassersteinEDist_two_conv_right_le
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ ν ρ₀ : Measure E) [IsProbabilityMeasure ρ₀] :
    TauCeti.wassersteinEDist 2 (μ ∗ ρ₀) (ν ∗ ρ₀) ≤ TauCeti.wassersteinEDist 2 μ ν :=
  TauCeti.wassersteinEDist_conv_right_le measurable_edist μ ν ρ₀

private lemma wassersteinEDist_two_ne_top_of_hasFiniteMoment
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    TauCeti.wassersteinEDist 2 μ ν ≠ ∞ :=
  (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist hμ).1 hν

/-- Convolution with a common probability measure does not increase `W₂` (real form). -/
theorem wassersteinEDist_two_conv_right_toReal_le
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ ν ρ₀ : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ₀]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    (TauCeti.wassersteinEDist 2 (μ ∗ ρ₀) (ν ∗ ρ₀)).toReal ≤
      (TauCeti.wassersteinEDist 2 μ ν).toReal :=
  ENNReal.toReal_mono (wassersteinEDist_two_ne_top_of_hasFiniteMoment hμ hν)
    (wassersteinEDist_two_conv_right_le μ ν ρ₀)

/-- Convolution with a common probability measure does not increase `W₂²` (real squared form). -/
theorem wassersteinEDist_two_conv_right_toReal_sq_le
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ ν ρ₀ : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ₀]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    (TauCeti.wassersteinEDist 2 (μ ∗ ρ₀) (ν ∗ ρ₀)).toReal ^ 2 ≤
      (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 :=
  pow_le_pow_left₀ ENNReal.toReal_nonneg
    (wassersteinEDist_two_conv_right_toReal_le μ ν ρ₀ hμ hν) 2

private lemma ae_hasFiniteMoment_two_of_comp {X Y : Type*} [MeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {κ : Kernel X Y} [IsMarkovKernel κ] {ρ₀ : Measure X} [IsProbabilityMeasure ρ₀]
    (hκ : TauCeti.HasFiniteMoment 2 (κ ∘ₘ ρ₀)) :
    ∀ᵐ x ∂ρ₀, TauCeti.HasFiniteMoment 2 (κ x) := by
  obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure (κ ∘ₘ ρ₀)
  have hmem := (TauCeti.hasFiniteMoment_comp_iff_memLp y₀).mp hκ
  have hlt := TauCeti.ae_lt_top_of_eLpNorm_ne_top two_ne_zero hmem.eLpNorm_ne_top
  filter_upwards [hlt] with x hx
  exact TauCeti.hasFiniteMoment_def.mpr ⟨y₀, by simpa only [memLp_iff, eNorm_eq_self] using hx⟩

/-- **Disintegration bound for `W₂²` of Markov-kernel mixtures**: if `κ ∘ₘ ρ₀` and `η ∘ₘ ρ₀`
have finite second moments and `W₂(κ x, η x)² ≤ g x` for all `x` with `Integrable g ρ₀`, then
`W₂(κ ∘ₘ ρ₀, η ∘ₘ ρ₀)² ≤ ∫ x, g x ∂ρ₀`. -/
theorem wassersteinEDist_two_comp_le_integral
    {X Y : Type*} [MeasurableSpace X] [MeasurableEq X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [StandardBorelSpace Y]
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    {ρ₀ : Measure X} [IsProbabilityMeasure ρ₀]
    (hκ : TauCeti.HasFiniteMoment 2 (κ ∘ₘ ρ₀))
    (hη : TauCeti.HasFiniteMoment 2 (η ∘ₘ ρ₀))
    {g : X → ℝ} (hg_int : Integrable g ρ₀)
    (hbound : ∀ x, (TauCeti.wassersteinEDist 2 (κ x) (η x)).toReal ^ 2 ≤ g x) :
    (TauCeti.wassersteinEDist 2 (κ ∘ₘ ρ₀) (η ∘ₘ ρ₀)).toReal ^ 2 ≤ ∫ x, g x ∂ρ₀ := by
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ (sq_nonneg _).trans (hbound x)
  have hfin_ae : ∀ᵐ x ∂ρ₀, TauCeti.wassersteinEDist 2 (κ x) (η x) ≠ ∞ := by
    filter_upwards [ae_hasFiniteMoment_two_of_comp hκ, ae_hasFiniteMoment_two_of_comp hη]
      with x hxκ hxη
    exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hxκ).1 hxη
  have hpt_ae : ∀ᵐ x ∂ρ₀,
      TauCeti.wassersteinEDist 2 (κ x) (η x) ≤ ENNReal.ofReal (Real.sqrt (g x)) := by
    filter_upwards [hfin_ae] with x hx
    rw [← ENNReal.ofReal_toReal hx]
    exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le (hbound x))
  have hdiag_eq : ∀ᵐ z ∂ρ₀.diagonalCoupling, z.1 = z.2 := by
    rw [← ρ₀.measurePreserving_diagonal.map_eq]
    refine (ae_map_iff (measurable_id.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun measurable_fst measurable_snd)).mpr ?_
    exact .of_forall fun _ ↦ rfl
  have hdiag_bound : ∀ᵐ z ∂ρ₀.diagonalCoupling,
      TauCeti.wassersteinEDist 2 (κ z.1) (η z.2) ≤ ENNReal.ofReal (Real.sqrt (g z.1)) := by
    have hfst := (ρ₀.isCoupling_diagonalCoupling.measurePreserving_fst).quasiMeasurePreserving.ae
      hpt_ae
    filter_upwards [hdiag_eq, hfst] with z hzeq hzle
    rwa [← hzeq]
  have hW_le := TauCeti.wassersteinEDist_comp_le_eLpNorm one_le_two ENNReal.ofNat_ne_top
    hκ hη ρ₀.isCoupling_diagonalCoupling hdiag_bound
  have hG_meas : AEStronglyMeasurable (fun x ↦ ENNReal.ofReal (Real.sqrt (g x))) ρ₀ :=
    (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).comp_aestronglyMeasurable
      hg_int.aestronglyMeasurable
  rw [show (fun z : X × X ↦ ENNReal.ofReal (Real.sqrt (g z.1))) =
      (fun x ↦ ENNReal.ofReal (Real.sqrt (g x))) ∘ Prod.fst from rfl,
    eLpNorm_comp_measurePreserving hG_meas ρ₀.isCoupling_diagonalCoupling.measurePreserving_fst]
    at hW_le
  have hW_rpow := ENNReal.rpow_le_rpow hW_le (ENNReal.toReal_nonneg (a := (2 : ℝ≥0∞)))
  rw [TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top hG_meas.aemeasurable,
    ENNReal.toReal_ofNat] at hW_rpow
  have hrhs_eq : ∫⁻ x, ENNReal.ofReal (Real.sqrt (g x)) ^ (2 : ℝ) ∂ρ₀ =
      ENNReal.ofReal (∫ x, g x ∂ρ₀) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall hg_nonneg)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hg_nonneg x)]
  have hW_fin : TauCeti.wassersteinEDist 2 (κ ∘ₘ ρ₀) (η ∘ₘ ρ₀) ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hκ).1 hη
  have hlhs_eq : TauCeti.wassersteinEDist 2 (κ ∘ₘ ρ₀) (η ∘ₘ ρ₀) ^ (2 : ℝ) =
      ENNReal.ofReal ((TauCeti.wassersteinEDist 2 (κ ∘ₘ ρ₀) (η ∘ₘ ρ₀)).toReal ^ 2) := by
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hW_fin]
  rw [hlhs_eq, hrhs_eq] at hW_rpow
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hg_nonneg)).mp hW_rpow

/-- Disintegration bound comparing a Markov-kernel mixture `κ ∘ₘ ρ₀` against a fixed
probability measure `μ` via the constant kernel `Kernel.const X μ`. -/
theorem wassersteinEDist_two_comp_const_le_integral
    {X Y : Type*} [MeasurableSpace X] [MeasurableEq X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [StandardBorelSpace Y]
    {κ : Kernel X Y} [IsMarkovKernel κ]
    {μ : Measure Y} [IsProbabilityMeasure μ]
    {ρ₀ : Measure X} [IsProbabilityMeasure ρ₀]
    (hκ : TauCeti.HasFiniteMoment 2 (κ ∘ₘ ρ₀))
    (hμ : TauCeti.HasFiniteMoment 2 μ)
    {g : X → ℝ} (hg_int : Integrable g ρ₀)
    (hbound : ∀ x, (TauCeti.wassersteinEDist 2 (κ x) μ).toReal ^ 2 ≤ g x) :
    (TauCeti.wassersteinEDist 2 (κ ∘ₘ ρ₀) μ).toReal ^ 2 ≤ ∫ x, g x ∂ρ₀ := by
  have hconst : (Kernel.const X μ) ∘ₘ ρ₀ = μ := by simp
  have hη : TauCeti.HasFiniteMoment 2 ((Kernel.const X μ) ∘ₘ ρ₀) := by rwa [hconst]
  simpa only [hconst, Kernel.const_apply] using
    wassersteinEDist_two_comp_le_integral hκ hη hg_int fun x ↦ by
      simpa only [Kernel.const_apply] using hbound x

/-- Affine Gaussian Markov kernel `x ↦ gaussianReal (a * x + b) v` on `ℝ`. -/
def affineGaussianKernel (a b : ℝ) (v : ℝ≥0) : Kernel ℝ ℝ :=
  ⟨fun x ↦ gaussianReal (a * x + b) v,
    measurable_gaussianReal.comp
      (((measurable_const.mul measurable_id).add measurable_const).prodMk measurable_const)⟩

/-- Definitional expansion of `affineGaussianKernel`. -/
theorem affineGaussianKernel_def (a b : ℝ) (v : ℝ≥0) :
    affineGaussianKernel a b v =
      ⟨fun x ↦ gaussianReal (a * x + b) v,
        measurable_gaussianReal.comp
          (((measurable_const.mul measurable_id).add measurable_const).prodMk measurable_const)⟩ :=
  rfl

@[simp, grind =]
theorem affineGaussianKernel_apply (a b : ℝ) (v : ℝ≥0) (x : ℝ) :
    affineGaussianKernel a b v x = gaussianReal (a * x + b) v := rfl

/-- Every affine Gaussian kernel is a Markov kernel. -/
instance instIsMarkovKernelAffineGaussianKernel (a b : ℝ) (v : ℝ≥0) :
    IsMarkovKernel (affineGaussianKernel a b v) :=
  ⟨fun x ↦ by rw [affineGaussianKernel_apply]; infer_instance⟩

/-- Mixing a finite-second-moment measure on `ℝ` through `affineGaussianKernel a b v` preserves
finite second moments. -/
theorem hasFiniteMoment_two_comp_affineGaussian (a b : ℝ) (v : ℝ≥0)
    {ρ₀ : Measure ℝ} [IsFiniteMeasure ρ₀] (hρ : TauCeti.HasFiniteMoment 2 ρ₀) :
    TauCeti.HasFiniteMoment 2 (affineGaussianKernel a b v ∘ₘ ρ₀) := by
  refine hρ.comp_kernel one_le_two (L := ‖a‖₊) (x₀ := 0) (.of_forall fun x ↦ ?_) ?_
  · rw [affineGaussianKernel_apply, affineGaussianKernel_apply,
      wassersteinEDist_two_gaussianReal_same_var, edist_dist, Real.dist_eq, zero_sub, abs_neg]
    have hdiff : |(a * 0 + b) - (a * x + b)| = ‖a‖₊ * |x| := by
      rw [show (a * 0 + b) - (a * x + b) = -(a * x) by ring, abs_neg, abs_mul]
      simp [Real.norm_eq_abs]
    rw [hdiff, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  · rw [affineGaussianKernel_apply]
    exact hasFiniteMoment_two_gaussianReal _ v

/-- Explicit `W₂²` disintegration bound for two affine Gaussian mixtures over a common initial law
`ρ₀` with finite second moment. -/
theorem wassersteinEDist_two_affineGaussian_comp_le (a₁ b₁ : ℝ) (v₁ : ℝ≥0)
    (a₂ b₂ : ℝ) (v₂ : ℝ≥0) {ρ₀ : Measure ℝ} [IsProbabilityMeasure ρ₀]
    (hρ : TauCeti.HasFiniteMoment 2 ρ₀) :
    (TauCeti.wassersteinEDist 2
        (affineGaussianKernel a₁ b₁ v₁ ∘ₘ ρ₀)
        (affineGaussianKernel a₂ b₂ v₂ ∘ₘ ρ₀)).toReal ^ 2 ≤
      ∫ x, (((a₁ - a₂) * x + (b₁ - b₂)) ^ 2 + (Real.sqrt v₁ - Real.sqrt v₂) ^ 2) ∂ρ₀ := by
  have hmem : MemLp (fun x : ℝ ↦ (a₁ - a₂) * x + (b₁ - b₂)) 2 ρ₀ :=
    (hρ.memLp_id.const_mul (a₁ - a₂)).add (memLp_const (b₁ - b₂))
  have hsq_int : Integrable (fun x : ℝ ↦ ((a₁ - a₂) * x + (b₁ - b₂)) ^ 2) ρ₀ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hg_int : Integrable
      (fun x : ℝ ↦ ((a₁ - a₂) * x + (b₁ - b₂)) ^ 2 + (Real.sqrt v₁ - Real.sqrt v₂) ^ 2) ρ₀ :=
    hsq_int.add (integrable_const _)
  refine wassersteinEDist_two_comp_le_integral
    (hasFiniteMoment_two_comp_affineGaussian a₁ b₁ v₁ hρ)
    (hasFiniteMoment_two_comp_affineGaussian a₂ b₂ v₂ hρ) hg_int fun x ↦ ?_
  rw [affineGaussianKernel_apply, affineGaussianKernel_apply,
    wassersteinEDist_two_gaussianReal_toReal_sq]
  have hmean : (a₁ * x + b₁ - (a₂ * x + b₂)) ^ 2 = ((a₁ - a₂) * x + (b₁ - b₂)) ^ 2 := by ring
  rw [hmean]

/-- Explicit `W₂²` disintegration bound comparing an affine Gaussian mixture
`affineGaussianKernel a b v ∘ₘ ρ₀` against a fixed Gaussian `gaussianReal m w`. -/
theorem wassersteinEDist_two_affineGaussian_comp_gaussianReal_le (a b : ℝ) (v : ℝ≥0)
    (m : ℝ) (w : ℝ≥0) {ρ₀ : Measure ℝ} [IsProbabilityMeasure ρ₀]
    (hρ : TauCeti.HasFiniteMoment 2 ρ₀) :
    (TauCeti.wassersteinEDist 2
        (affineGaussianKernel a b v ∘ₘ ρ₀) (gaussianReal m w)).toReal ^ 2 ≤
      ∫ x, ((a * x + b - m) ^ 2 + (Real.sqrt v - Real.sqrt w) ^ 2) ∂ρ₀ := by
  have hconst : (affineGaussianKernel 0 m w) ∘ₘ ρ₀ = gaussianReal m w := by
    have hk : affineGaussianKernel 0 m w = Kernel.const ℝ (gaussianReal m w) := by
      ext x s _
      simp
    rw [hk, Measure.const_comp, measure_univ, one_smul]
  rw [← hconst]
  refine (wassersteinEDist_two_affineGaussian_comp_le a b v 0 m w hρ).trans_eq ?_
  congr 1; funext x; ring

end ConvolutionAndKernel

end Papers.arxiv_2304_00307

end
