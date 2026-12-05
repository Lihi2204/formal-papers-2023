module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Wynne, "Bayes Hilbert Spaces for
   Posterior Approximation", arXiv:2304.09053, https://arxiv.org/abs/2304.09053. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09053.Defs
public import PaperLib.Analysis.PositiveDefinite.KernelMeanEmbedding
public import PaperLib.Probability.Concentration.HilbertWithoutReplacement
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.PopulationSampling.Finite

/-!
# Maximum Mean Discrepancy Bridge and Without-Replacement Concentration

Formalization of Section 5 and Appendix A.2 of George Wynne's *"Bayes Hilbert Spaces for
Posterior Approximation"* (`arXiv:2304.09053`, `MMD_BHS.tex:49-97` and `Appendix.tex:100-109`),
verified under standard Lean axioms.

## Main declarations

* `bhsKernel`, `bhsKernel_posSemidef`, `bhsRKHS`, `bhsRKHSFeature`: the Bayes Hilbert space
  likelihood kernel $k(x, y) = \langle \phi_\mu(x), \phi_\mu(y) \rangle_{L^2(\mu)}$
  (Eq. `eq:BHS_kernel`), its positive semidefiniteness, canonical Kolmogorov RKHS realization,
  and canonical feature map.
* `weightedEmpiricalMeasure`, `dataEmpiricalMeasure`, `meanEmbedding_weightedEmpiricalMeasure`,
  `meanEmbedding_dataEmpiricalMeasure`, `norm_weightedFeatureSub_sq`,
  `mmd_sq_weightedEmpiricalMeasure_dataEmpiricalMeasure`: the kernel pre-image problem
  (Problem `prob:MMD`), mean embeddings, and double-sum expansions.
* `norm_weightedFeatureSub_eq_norm_coresetBHS_sub_postBHS`,
  `norm_bhsRKHSFeature_sub_eq_norm_coresetBHS_sub_postBHS`,
  `mmd_weightedEmpiricalMeasure_eq_norm_coresetBHS_sub_postBHS`,
  `mmd_bhsRKHS_eq_norm_coresetBHS_sub_postBHS`: equality of MMD / RKHS pre-image distance and
  Bayes Hilbert space posterior approximation error (Theorem `thm:MMD_BHS`, Eq. `eq:MMD_thm`).
* `uniformSubsampleCoresetBHS`, `powersetCard_coreset_concentration_sharp`,
  `powersetCard_coreset_concentration`, `sampleWithoutReplacement_coreset_concentration_sharp`,
  `sampleWithoutReplacement_coreset_concentration`: without-replacement uniform subsampling
  concentration bounds (Corollary `cor:concentration`), in both sharp `log (2 / δ)` and paper
  `sqrt (2 * log (2 / δ))` forms.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_09053

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace BigOperators

/-! ### 1. Bayes Hilbert Space Kernel and Kolmogorov RKHS (`eq:BHS_kernel`) -/

section BHSKernel

variable {Θ 𝒳 : Type*} [MeasurableSpace Θ]

/-- The Bayes Hilbert space kernel
$k(x, y) = \langle \phi_\mu(x), \phi_\mu(y) \rangle_{L^2(\mu)}$ (Eq. `eq:BHS_kernel`). -/
@[expose] def bhsKernel (μ : Measure Θ) [IsFiniteMeasure μ] (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ x : 𝒳, MemLp (fun θ ↦ Real.log (l θ x)) 2 μ) : 𝒳 → 𝒳 → ℝ :=
  fun x y ↦ ⟪phiMuLp μ l x (hlL2 x), phiMuLp μ l y (hlL2 y)⟫_ℝ

/-- Definitional formula for `bhsKernel`. -/
theorem bhsKernel_def (μ : Measure Θ) [IsFiniteMeasure μ] (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ x : 𝒳, MemLp (fun θ ↦ Real.log (l θ x)) 2 μ) :
    bhsKernel μ l hlL2 = fun x y ↦ ⟪phiMuLp μ l x (hlL2 x), phiMuLp μ l y (hlL2 y)⟫_ℝ := rfl

/-- Pointwise evaluation formula for `bhsKernel`. -/
@[simp] theorem bhsKernel_apply (μ : Measure Θ) [IsFiniteMeasure μ] (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ x : 𝒳, MemLp (fun θ ↦ Real.log (l θ x)) 2 μ) (x y : 𝒳) :
    bhsKernel μ l hlL2 x y = ⟪phiMuLp μ l x (hlL2 x), phiMuLp μ l y (hlL2 y)⟫_ℝ := rfl

/-- Symmetry of `bhsKernel`. -/
theorem bhsKernel_comm (μ : Measure Θ) [IsFiniteMeasure μ] (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ x : 𝒳, MemLp (fun θ ↦ Real.log (l θ x)) 2 μ) (x y : 𝒳) :
    bhsKernel μ l hlL2 x y = bhsKernel μ l hlL2 y x := by
  simp only [bhsKernel_apply, real_inner_comm]

/-- Integral representation $k(x, y) = \int_\Theta \phi_\mu(x)(\theta)\phi_\mu(y)(\theta)\,d\mu$
of `bhsKernel`. -/
theorem bhsKernel_eq_integral (μ : Measure Θ) [IsFiniteMeasure μ] (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ x : 𝒳, MemLp (fun θ ↦ Real.log (l θ x)) 2 μ) (x y : 𝒳) :
    bhsKernel μ l hlL2 x y = ∫ θ, phiMu μ l x θ * phiMu μ l y θ ∂μ := by
  rw [bhsKernel_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [phiMuLp_coeFn μ l x (hlL2 x), phiMuLp_coeFn μ l y (hlL2 y)] with θ hx hy
  rw [hx, hy]; simp [mul_comm]

/-- Positive semidefiniteness of `bhsKernel` (Eq. `eq:BHS_kernel`). -/
theorem bhsKernel_posSemidef (μ : Measure Θ) [IsFiniteMeasure μ] (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ x : 𝒳, MemLp (fun θ ↦ Real.log (l θ x)) 2 μ) :
    Matrix.PosSemidef (bhsKernel μ l hlL2) := by
  refine ⟨Matrix.ext fun x y ↦ ?_, fun c ↦ ?_⟩
  · change star (bhsKernel μ l hlL2 y x) = bhsKernel μ l hlL2 x y
    rw [star_trivial, bhsKernel_comm]
  · have hsum :
        (c.sum fun i ci ↦ c.sum fun j cj ↦ star ci * bhsKernel μ l hlL2 i j * cj) =
          ⟪c.sum fun i ci ↦ ci • phiMuLp μ l i (hlL2 i),
            c.sum fun j cj ↦ cj • phiMuLp μ l j (hlL2 j)⟫_ℝ := by
      rw [Finsupp.sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only; rw [Finsupp.inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only; rw [real_inner_smul_left, real_inner_smul_right, star_trivial, bhsKernel_apply]
      ring
    rw [hsum]; exact real_inner_self_nonneg

/-- Canonical reproducing kernel Hilbert space associated to `bhsKernel` via the Kolmogorov
construction. -/
abbrev bhsRKHS (μ : Measure Θ) [IsFiniteMeasure μ] (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ x : 𝒳, MemLp (fun θ ↦ Real.log (l θ x)) 2 μ) : Type _ :=
  Matrix.PosSemidef.KolmogorovSpace (bhsKernel_posSemidef μ l hlL2)

/-- Canonical feature map $x \mapsto k(x, \cdot)$ into `bhsRKHS`. -/
@[expose] def bhsRKHSFeature (μ : Measure Θ) [IsFiniteMeasure μ] (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ x : 𝒳, MemLp (fun θ ↦ Real.log (l θ x)) 2 μ) (x : 𝒳) : bhsRKHS μ l hlL2 :=
  Matrix.PosSemidef.kolmogorovFeature (bhsKernel_posSemidef μ l hlL2) x

/-- Definitional formula for `bhsRKHSFeature`. -/
theorem bhsRKHSFeature_def (μ : Measure Θ) [IsFiniteMeasure μ] (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ x : 𝒳, MemLp (fun θ ↦ Real.log (l θ x)) 2 μ) (x : 𝒳) :
    bhsRKHSFeature μ l hlL2 x =
      Matrix.PosSemidef.kolmogorovFeature (bhsKernel_posSemidef μ l hlL2) x := rfl

/-- The reproducing kernel of `bhsRKHS` evaluates to `bhsKernel`. -/
theorem bhsRKHS_kernel_apply (μ : Measure Θ) [IsFiniteMeasure μ] (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ x : 𝒳, MemLp (fun θ ↦ Real.log (l θ x)) 2 μ) (x y : 𝒳) :
    RKHS.kernel (bhsRKHS μ l hlL2) x y 1 = bhsKernel μ l hlL2 x y := by
  have : Fact (TauCeti.positiveDefiniteKernelOperator (bhsKernel μ l hlL2)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (bhsKernel_posSemidef μ l hlL2)⟩
  rw [RKHS.OfKernel.kernel_ofKernel]; simp

/-- Inner product of canonical features in `bhsRKHS` recovers `bhsKernel`. -/
@[simp] theorem inner_bhsRKHSFeature (μ : Measure Θ) [IsFiniteMeasure μ] (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ x : 𝒳, MemLp (fun θ ↦ Real.log (l θ x)) 2 μ) (x y : 𝒳) :
    ⟪bhsRKHSFeature μ l hlL2 x, bhsRKHSFeature μ l hlL2 y⟫_ℝ = bhsKernel μ l hlL2 x y := by
  simp only [bhsRKHSFeature_def, Matrix.PosSemidef.inner_kolmogorovFeature]

end BHSKernel

/-! ### 2. Empirical Measures and the Kernel Pre-Image Problem (`prob:MMD`) -/

section PreImageProblem

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Weighted empirical measure $P_{w,z} = \sum_{m=1}^{M} w_m \delta_{z_m}$ for non-negative
weights `w : Fin M → ℝ≥0` (Problem `prob:MMD`). -/
@[expose] def weightedEmpiricalMeasure {M : ℕ} (w : Fin M → ℝ≥0) (z : Fin M → 𝒳) : Measure 𝒳 :=
  ∑ m : Fin M, (w m : ℝ≥0∞) • Measure.dirac (z m)

/-- Definitional formula for `weightedEmpiricalMeasure`. -/
theorem weightedEmpiricalMeasure_def {M : ℕ} (w : Fin M → ℝ≥0) (z : Fin M → 𝒳) :
    weightedEmpiricalMeasure w z = ∑ m : Fin M, (w m : ℝ≥0∞) • Measure.dirac (z m) := rfl

/-- Pointwise set evaluation of `weightedEmpiricalMeasure`. -/
@[simp] theorem weightedEmpiricalMeasure_apply {M : ℕ} (w : Fin M → ℝ≥0) (z : Fin M → 𝒳)
    (s : Set 𝒳) :
    weightedEmpiricalMeasure w z s = ∑ m : Fin M, (w m : ℝ≥0∞) * Measure.dirac (z m) s := by
  simp [weightedEmpiricalMeasure_def]

/-- Unnormalized data empirical measure $P_x = \sum_{n=1}^{N} \delta_{x_n}$
(Problem `prob:MMD`). -/
@[expose] def dataEmpiricalMeasure {N : ℕ} (x : Fin N → 𝒳) : Measure 𝒳 :=
  ∑ n : Fin N, Measure.dirac (x n)

/-- Definitional formula for `dataEmpiricalMeasure`. -/
theorem dataEmpiricalMeasure_def {N : ℕ} (x : Fin N → 𝒳) :
    dataEmpiricalMeasure x = ∑ n : Fin N, Measure.dirac (x n) := rfl

/-- Pointwise set evaluation of `dataEmpiricalMeasure`. -/
@[simp] theorem dataEmpiricalMeasure_apply {N : ℕ} (x : Fin N → 𝒳) (s : Set 𝒳) :
    dataEmpiricalMeasure x s = ∑ n : Fin N, Measure.dirac (x n) s := by
  simp [dataEmpiricalMeasure_def]

/-- `dataEmpiricalMeasure x` is `weightedEmpiricalMeasure` with unit weights. -/
theorem dataEmpiricalMeasure_eq_weightedEmpiricalMeasure_ones {N : ℕ} (x : Fin N → 𝒳) :
    dataEmpiricalMeasure x = weightedEmpiricalMeasure (fun _ ↦ (1 : ℝ≥0)) x := by
  simp [dataEmpiricalMeasure_def, weightedEmpiricalMeasure_def]

/-- Relation between unnormalized `dataEmpiricalMeasure x` and `empiricalFiniteMeasure x`. -/
theorem dataEmpiricalMeasure_eq_card_smul_empiricalFiniteMeasure {N : ℕ} (x : Fin N → 𝒳) :
    dataEmpiricalMeasure x =
      (N : ℝ≥0∞) • (TauCeti.Probability.empiricalFiniteMeasure x : Measure 𝒳) := by
  simpa [dataEmpiricalMeasure_def, Fintype.card_fin] using
    (TauCeti.Probability.card_smul_empiricalFiniteMeasure x).symm

/-- Every function into a normed space is integrable against `weightedEmpiricalMeasure` when
singletons are measurable. -/
theorem integrable_weightedEmpiricalMeasure [MeasurableSingletonClass 𝒳]
    {E : Type*} [NormedAddCommGroup E] {M : ℕ} (w : Fin M → ℝ≥0) (z : Fin M → 𝒳) (f : 𝒳 → E) :
    Integrable f (weightedEmpiricalMeasure w z) := by
  rw [weightedEmpiricalMeasure_def]
  exact integrable_finsetSum_measure.mpr fun m _ ↦
    (integrable_dirac (by simp)).smul_measure (by simp)

/-- Every function into a normed space is integrable against `dataEmpiricalMeasure` when
singletons are measurable. -/
theorem integrable_dataEmpiricalMeasure [MeasurableSingletonClass 𝒳]
    {E : Type*} [NormedAddCommGroup E] {N : ℕ} (x : Fin N → 𝒳) (f : 𝒳 → E) :
    Integrable f (dataEmpiricalMeasure x) := by
  rw [dataEmpiricalMeasure_eq_weightedEmpiricalMeasure_ones]
  exact integrable_weightedEmpiricalMeasure _ x f

section RKHSPreImage

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H 𝒳 ℝ]

/-- Kernel mean embedding of `weightedEmpiricalMeasure w z` is
$\sum_{m=1}^{M} w_m k(z_m, \cdot)$ (Problem `prob:MMD`). -/
theorem meanEmbedding_weightedEmpiricalMeasure [MeasurableSingletonClass 𝒳]
    {M : ℕ} (w : Fin M → ℝ≥0) (z : Fin M → 𝒳) :
    RKHS.meanEmbedding H (weightedEmpiricalMeasure w z) =
      ∑ m : Fin M, (w m : ℝ) • RKHS.featureMap H (z m) := by
  rw [RKHS.meanEmbedding_def, weightedEmpiricalMeasure_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.coe_toReal]
  · exact fun m _ ↦ (integrable_dirac (by simp)).smul_measure (by simp)

/-- Kernel mean embedding of `dataEmpiricalMeasure x` is
$\sum_{n=1}^{N} k(x_n, \cdot)$ (Problem `prob:MMD`). -/
theorem meanEmbedding_dataEmpiricalMeasure [MeasurableSingletonClass 𝒳] {N : ℕ} (x : Fin N → 𝒳) :
    RKHS.meanEmbedding H (dataEmpiricalMeasure x) = ∑ n : Fin N, RKHS.featureMap H (x n) := by
  rw [dataEmpiricalMeasure_eq_weightedEmpiricalMeasure_ones,
    meanEmbedding_weightedEmpiricalMeasure]
  simp

private lemma norm_sub_weightedFeature_sq_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M N : ℕ} (w : Fin M → ℝ) (φz : Fin M → E) (φx : Fin N → E) :
    ‖(∑ m : Fin M, w m • φz m) - (∑ n : Fin N, φx n)‖ ^ 2 =
      (∑ m : Fin M, ∑ m' : Fin M, w m * w m' * ⟪φz m, φz m'⟫_ℝ) -
        2 * (∑ m : Fin M, ∑ n : Fin N, w m * ⟪φz m, φx n⟫_ℝ) +
        (∑ n : Fin N, ∑ n' : Fin N, ⟪φx n, φx n'⟫_ℝ) := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]

omit [MeasurableSpace 𝒳] in
/-- Double-sum kernel expansion of the signed-weight RKHS pre-image objective
$\|\sum_{m=1}^{M} w_m k(z_m, \cdot) - \sum_{n=1}^{N} k(x_n, \cdot)\|_k^2$
for arbitrary real weights `w : Fin M → ℝ` (Problem `prob:MMD`). -/
theorem norm_weightedFeatureSub_sq {M N : ℕ} (w : Fin M → ℝ) (z : Fin M → 𝒳) (x : Fin N → 𝒳) :
    ‖(∑ m : Fin M, w m • RKHS.featureMap H (z m)) -
          (∑ n : Fin N, RKHS.featureMap H (x n))‖ ^ 2 =
      (∑ m : Fin M, ∑ m' : Fin M, w m * w m' * RKHS.kernel H (z m) (z m') 1) -
        2 * (∑ m : Fin M, ∑ n : Fin N, w m * RKHS.kernel H (z m) (x n) 1) +
        (∑ n : Fin N, ∑ n' : Fin N, RKHS.kernel H (x n) (x n') 1) := by
  rw [norm_sub_weightedFeature_sq_aux]; simp only [RKHS.featureMap_inner_featureMap]

/-- MMD between `weightedEmpiricalMeasure w z` and `dataEmpiricalMeasure x` as the RKHS norm
$\|\sum_{m=1}^{M} w_m k(z_m, \cdot) - \sum_{n=1}^{N} k(x_n, \cdot)\|_k$
(Problem `prob:MMD`). -/
theorem mmd_weightedEmpiricalMeasure_dataEmpiricalMeasure [MeasurableSingletonClass 𝒳]
    {M N : ℕ} (w : Fin M → ℝ≥0) (z : Fin M → 𝒳) (x : Fin N → 𝒳) :
    RKHS.mmd H (weightedEmpiricalMeasure w z) (dataEmpiricalMeasure x) =
      ‖(∑ m : Fin M, (w m : ℝ) • RKHS.featureMap H (z m)) -
        (∑ n : Fin N, RKHS.featureMap H (x n))‖ := by
  rw [RKHS.mmd_def, meanEmbedding_weightedEmpiricalMeasure, meanEmbedding_dataEmpiricalMeasure]

/-- Double-sum kernel expansion of $\mathrm{MMD}_k(P_{w,z}, P_x)^2$ for non-negative weights
`w : Fin M → ℝ≥0` (Problem `prob:MMD`). -/
theorem mmd_sq_weightedEmpiricalMeasure_dataEmpiricalMeasure [MeasurableSingletonClass 𝒳]
    {M N : ℕ} (w : Fin M → ℝ≥0) (z : Fin M → 𝒳) (x : Fin N → 𝒳) :
    RKHS.mmd H (weightedEmpiricalMeasure w z) (dataEmpiricalMeasure x) ^ 2 =
      (∑ m : Fin M, ∑ m' : Fin M, (w m : ℝ) * (w m' : ℝ) * RKHS.kernel H (z m) (z m') 1) -
        2 * (∑ m : Fin M, ∑ n : Fin N, (w m : ℝ) * RKHS.kernel H (z m) (x n) 1) +
        (∑ n : Fin N, ∑ n' : Fin N, RKHS.kernel H (x n) (x n') 1) := by
  rw [mmd_weightedEmpiricalMeasure_dataEmpiricalMeasure, norm_weightedFeatureSub_sq]

end RKHSPreImage

end PreImageProblem

/-! ### 3. Equivalence of MMD and Bayes Hilbert Space Error (`thm:MMD_BHS`, `eq:MMD_thm`) -/

section MMDBridgeTheorem

private lemma norm_sub_weighted_eq_of_inner_eq {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {M N : ℕ} (w : Fin M → ℝ) (φ₁ : Fin M → E₁) (ψ₁ : Fin N → E₁)
    (φ₂ : Fin M → E₂) (ψ₂ : Fin N → E₂)
    (hφφ : ∀ m m', ⟪φ₁ m, φ₁ m'⟫_ℝ = ⟪φ₂ m, φ₂ m'⟫_ℝ)
    (hφψ : ∀ m n, ⟪φ₁ m, ψ₁ n⟫_ℝ = ⟪φ₂ m, ψ₂ n⟫_ℝ)
    (hψψ : ∀ n n', ⟪ψ₁ n, ψ₁ n'⟫_ℝ = ⟪ψ₂ n, ψ₂ n'⟫_ℝ) :
    ‖(∑ m : Fin M, w m • φ₁ m) - (∑ n : Fin N, ψ₁ n)‖ =
      ‖(∑ m : Fin M, w m • φ₂ m) - (∑ n : Fin N, ψ₂ n)‖ := by
  have hsq : ‖(∑ m : Fin M, w m • φ₁ m) - (∑ n : Fin N, ψ₁ n)‖ ^ 2 =
      ‖(∑ m : Fin M, w m • φ₂ m) - (∑ n : Fin N, ψ₂ n)‖ ^ 2 := by
    rw [norm_sub_weightedFeature_sq_aux, norm_sub_weightedFeature_sq_aux]
    simp only [hφφ, hφψ, hψψ]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (norm_nonneg _)]

/-- **Theorem `thm:MMD_BHS` (signed-weight RKHS-norm level, general RKHS)**: for any RKHS
`[RKHS ℝ H 𝒳 ℝ]` realizing `bhsKernel`, the signed-weight pre-image norm in `H` equals the Bayes
Hilbert space distance $\|\pi_{w,z} - \pi\|_{B^2(\mu)}$ (Eq. `eq:MMD_thm`). -/
theorem norm_weightedFeatureSub_eq_norm_coresetBHS_sub_postBHS
    {Θ 𝒳 H : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [IsFiniteMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H 𝒳 ℝ]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ a : 𝒳, MemLp (fun θ ↦ Real.log (l θ a)) 2 μ)
    (hk : ∀ a b : 𝒳, RKHS.kernel H a b 1 = bhsKernel μ l hlL2 a b)
    {M N : ℕ} (w : Fin M → ℝ) (z : Fin M → 𝒳) (x : Fin N → 𝒳)
    (hzm : ∀ m : Fin M, AEMeasurable (fun θ ↦ l θ (z m)) μ)
    (hzpos : ∀ m : Fin M, ∀ᵐ θ ∂μ, 0 < l θ (z m))
    (hxm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hxpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n)) :
    ‖(∑ m : Fin M, w m • RKHS.featureMap H (z m)) - (∑ n : Fin N, RKHS.featureMap H (x n))‖ =
      ‖coresetBHS π₀ l w z hzm hzpos (fun m ↦ hlL2 (z m)) -
        postBHS π₀ l x hxm hxpos (fun n ↦ hlL2 (x n))‖ := by
  rw [norm_coresetBHS_sub_postBHS_eq]
  refine norm_sub_weighted_eq_of_inner_eq w _ _ _ _
    (fun m m' ↦ by rw [RKHS.featureMap_inner_featureMap, hk, bhsKernel_apply])
    (fun m n ↦ by rw [RKHS.featureMap_inner_featureMap, hk, bhsKernel_apply])
    (fun n n' ↦ by rw [RKHS.featureMap_inner_featureMap, hk, bhsKernel_apply])

/-- **Theorem `thm:MMD_BHS` (signed-weight RKHS-norm level, canonical `bhsRKHS`)**: specialization
to `bhsRKHSFeature` in the canonical Kolmogorov space `bhsRKHS μ l hlL2` (Eq. `eq:MMD_thm`). -/
theorem norm_bhsRKHSFeature_sub_eq_norm_coresetBHS_sub_postBHS
    {Θ 𝒳 : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [IsFiniteMeasure μ]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ a : 𝒳, MemLp (fun θ ↦ Real.log (l θ a)) 2 μ)
    {M N : ℕ} (w : Fin M → ℝ) (z : Fin M → 𝒳) (x : Fin N → 𝒳)
    (hzm : ∀ m : Fin M, AEMeasurable (fun θ ↦ l θ (z m)) μ)
    (hzpos : ∀ m : Fin M, ∀ᵐ θ ∂μ, 0 < l θ (z m))
    (hxm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hxpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n)) :
    ‖(∑ m : Fin M, w m • bhsRKHSFeature μ l hlL2 (z m)) -
        (∑ n : Fin N, bhsRKHSFeature μ l hlL2 (x n))‖ =
      ‖coresetBHS π₀ l w z hzm hzpos (fun m ↦ hlL2 (z m)) -
        postBHS π₀ l x hxm hxpos (fun n ↦ hlL2 (x n))‖ := by
  rw [norm_coresetBHS_sub_postBHS_eq]
  refine norm_sub_weighted_eq_of_inner_eq w _ _ _ _
    (fun m m' ↦ by rw [inner_bhsRKHSFeature, bhsKernel_apply])
    (fun m n ↦ by rw [inner_bhsRKHSFeature, bhsKernel_apply])
    (fun n n' ↦ by rw [inner_bhsRKHSFeature, bhsKernel_apply])

/-- **Theorem `thm:MMD_BHS` (measure-level MMD, general RKHS)**: on a metric space `𝒳` with
its Borel $\sigma$-algebra, for non-negative weights `w : Fin M → ℝ≥0` and any `[RKHS ℝ H 𝒳 ℝ]`
realizing `bhsKernel`, $\mathrm{MMD}_k(P_{w,z}, P_x) = \|\pi_{w,z} - \pi\|_{B^2(\mu)}$
(Eq. `eq:MMD_thm`). -/
theorem mmd_weightedEmpiricalMeasure_eq_norm_coresetBHS_sub_postBHS
    {Θ 𝒳 H : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [IsFiniteMeasure μ]
    [MetricSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H 𝒳 ℝ]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ a : 𝒳, MemLp (fun θ ↦ Real.log (l θ a)) 2 μ)
    (hk : ∀ a b : 𝒳, RKHS.kernel H a b 1 = bhsKernel μ l hlL2 a b)
    {M N : ℕ} (w : Fin M → ℝ≥0) (z : Fin M → 𝒳) (x : Fin N → 𝒳)
    (hzm : ∀ m : Fin M, AEMeasurable (fun θ ↦ l θ (z m)) μ)
    (hzpos : ∀ m : Fin M, ∀ᵐ θ ∂μ, 0 < l θ (z m))
    (hxm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hxpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n)) :
    RKHS.mmd H (weightedEmpiricalMeasure w z) (dataEmpiricalMeasure x) =
      ‖coresetBHS π₀ l (fun m ↦ (w m : ℝ)) z hzm hzpos (fun m ↦ hlL2 (z m)) -
        postBHS π₀ l x hxm hxpos (fun n ↦ hlL2 (x n))‖ := by
  rw [mmd_weightedEmpiricalMeasure_dataEmpiricalMeasure]
  exact norm_weightedFeatureSub_eq_norm_coresetBHS_sub_postBHS
    π₀ l hlL2 hk (fun m ↦ (w m : ℝ)) z x hzm hzpos hxm hxpos

/-- **Theorem `thm:MMD_BHS` (measure-level MMD, canonical `bhsRKHS`)**:
$\mathrm{MMD}_k(P_{w,z}, P_x) = \|\pi_{w,z} - \pi\|_{B^2(\mu)}$ in the canonical Kolmogorov RKHS
`bhsRKHS μ l hlL2` (Eq. `eq:MMD_thm`). -/
theorem mmd_bhsRKHS_eq_norm_coresetBHS_sub_postBHS
    {Θ 𝒳 : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [IsFiniteMeasure μ]
    [MetricSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ)
    (hlL2 : ∀ a : 𝒳, MemLp (fun θ ↦ Real.log (l θ a)) 2 μ)
    {M N : ℕ} (w : Fin M → ℝ≥0) (z : Fin M → 𝒳) (x : Fin N → 𝒳)
    (hzm : ∀ m : Fin M, AEMeasurable (fun θ ↦ l θ (z m)) μ)
    (hzpos : ∀ m : Fin M, ∀ᵐ θ ∂μ, 0 < l θ (z m))
    (hxm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hxpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n)) :
    RKHS.mmd (bhsRKHS μ l hlL2) (weightedEmpiricalMeasure w z) (dataEmpiricalMeasure x) =
      ‖coresetBHS π₀ l (fun m ↦ (w m : ℝ)) z hzm hzpos (fun m ↦ hlL2 (z m)) -
        postBHS π₀ l x hxm hxpos (fun n ↦ hlL2 (x n))‖ :=
  mmd_weightedEmpiricalMeasure_eq_norm_coresetBHS_sub_postBHS
    π₀ l hlL2 (bhsRKHS_kernel_apply μ l hlL2) w z x hzm hzpos hxm hxpos

end MMDBridgeTheorem

/-! ### 4. Without-Replacement Subsampling Concentration (`cor:concentration`) -/

section SubsamplingConcentration

/-- Uniformly subsampled coreset posterior $\pi_M$ with density proportional to
$(N/M) \odot \bigoplus_{n \in Q} l_{x_n}$ on a subset $Q \subseteq \{1, \dots, N\}$ of size
`M` (`cor:concentration`). -/
@[expose] def uniformSubsampleCoresetBHS {Θ 𝒳 : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsFiniteMeasure μ] (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ) {N : ℕ} (x : Fin N → 𝒳)
    (M : ℕ) (Q : Finset (Fin N)) (hxm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hxpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hxL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ) : BayesHilbertSpace μ :=
  π₀ + ((N : ℝ) / (M : ℝ)) • ∑ n ∈ Q, likelihoodBHS l (x n) (hxm n) (hxpos n) (hxL2 n)

/-- Definitional formula for `uniformSubsampleCoresetBHS`. -/
theorem uniformSubsampleCoresetBHS_def {Θ 𝒳 : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsFiniteMeasure μ] (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ) {N : ℕ} (x : Fin N → 𝒳)
    (M : ℕ) (Q : Finset (Fin N)) (hxm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hxpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hxL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ) :
    uniformSubsampleCoresetBHS π₀ l x M Q hxm hxpos hxL2 =
      π₀ + ((N : ℝ) / (M : ℝ)) • ∑ n ∈ Q, likelihoodBHS l (x n) (hxm n) (hxpos n) (hxL2 n) := rfl

/-- Identification of `uniformSubsampleCoresetBHS` with `coresetBHS` under uniform weights
`N / M` along any enumeration `e : Fin M ≃ Q`. -/
theorem uniformSubsampleCoresetBHS_eq_coresetBHS {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsFiniteMeasure μ] (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ) {M N : ℕ}
    (x : Fin N → 𝒳) (Q : Finset (Fin N)) (e : Fin M ≃ Q)
    (hxm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hxpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hxL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ) :
    uniformSubsampleCoresetBHS π₀ l x M Q hxm hxpos hxL2 =
      coresetBHS π₀ l (fun _ : Fin M ↦ (N : ℝ) / (M : ℝ)) (fun m ↦ x (e m))
        (fun m ↦ hxm (e m)) (fun m ↦ hxpos (e m)) (fun m ↦ hxL2 (e m)) := by
  rw [uniformSubsampleCoresetBHS_def, coresetBHS_def, Finset.smul_sum]
  congr 1; rw [← Finset.sum_coe_sort Q]
  exact (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm

private lemma norm_scale_sub_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M N : ℕ} (hM0 : (M : ℝ) ≠ 0) (hN0 : (N : ℝ) ≠ 0) (u v : E) :
    ‖((N : ℝ) / (M : ℝ)) • u - v‖ = ((N : ℝ) / (M : ℝ)) * ‖u - (M : ℝ) • ((N : ℝ)⁻¹ • v)‖ := by
  have hcoef : ((N : ℝ) / (M : ℝ)) * (M : ℝ) * (N : ℝ)⁻¹ = 1 := by field_simp [hM0, hN0]
  rw [show ((N : ℝ) / (M : ℝ)) • u - v =
      ((N : ℝ) / (M : ℝ)) • (u - (M : ℝ) • ((N : ℝ)⁻¹ • v)) by
    rw [smul_sub, smul_smul, smul_smul, hcoef, one_smul], norm_smul, Real.norm_of_nonneg]
  positivity

private lemma norm_postBHS_sub_uniformSubsampleCoresetBHS_eq {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsFiniteMeasure μ] (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ) {M N : ℕ}
    (hM1 : 1 ≤ M) (hMN : M ≤ N) (x : Fin N → 𝒳) (Q : Finset (Fin N))
    (hxm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hxpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hxL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ) :
    ‖postBHS π₀ l x hxm hxpos hxL2 -
        uniformSubsampleCoresetBHS π₀ l x M Q hxm hxpos hxL2‖ =
      ((N : ℝ) / (M : ℝ)) * ‖(∑ n ∈ Q, phiMuLp μ l (x n) (hxL2 n)) -
        (M : ℝ) • ((N : ℝ)⁻¹ • ∑ n : Fin N, phiMuLp μ l (x n) (hxL2 n))‖ := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : postBHS π₀ l x hxm hxpos hxL2 -
      uniformSubsampleCoresetBHS π₀ l x M Q hxm hxpos hxL2 =
      -((uniformSubsampleCoresetBHS π₀ l x M Q hxm hxpos hxL2 - π₀) -
        (postBHS π₀ l x hxm hxpos hxL2 - π₀)) := by abel
  rw [hsub, norm_neg, ← (clrEquiv μ).norm_map]
  change ‖((clrEquiv μ ((uniformSubsampleCoresetBHS π₀ l x M Q hxm hxpos hxL2 - π₀) -
      (postBHS π₀ l x hxm hxpos hxL2 - π₀)) : meanZeroLp ℝ μ) : Lp ℝ 2 μ)‖ = _
  have h1 : ((clrEquiv μ (uniformSubsampleCoresetBHS π₀ l x M Q hxm hxpos hxL2 - π₀) :
      meanZeroLp ℝ μ) : Lp ℝ 2 μ) =
      ((N : ℝ) / (M : ℝ)) • ∑ n ∈ Q, phiMuLp μ l (x n) (hxL2 n) := by
    rw [uniformSubsampleCoresetBHS_def, add_sub_cancel_left, map_smul, map_sum]
    push_cast; congr 1
    exact Finset.sum_congr rfl fun n _ ↦ clrEquiv_likelihoodBHS l (x n) _ _ _
  rw [map_sub, Submodule.coe_sub, h1, clrEquiv_postBHS_sub_prior]
  exact norm_scale_sub_eq hM0 hN0 _ _

private lemma norm_sub_swrCoreset_eq {Θ 𝒳 : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsFiniteMeasure μ] (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ) {M N : ℕ}
    (hM1 : 1 ≤ M) (hMN : M ≤ N) (x : Fin N → 𝒳) (z : Fin M → 𝒳)
    (hlm : ∀ a : 𝒳, AEMeasurable (fun θ ↦ l θ a) μ)
    (hlpos : ∀ a : 𝒳, ∀ᵐ θ ∂μ, 0 < l θ a) (hlL2 : ∀ a : 𝒳, MemLp (fun θ ↦ Real.log (l θ a)) 2 μ) :
    ‖postBHS π₀ l x (fun n ↦ hlm (x n)) (fun n ↦ hlpos (x n)) (fun n ↦ hlL2 (x n)) -
        coresetBHS π₀ l (fun _ : Fin M ↦ (N : ℝ) / (M : ℝ)) z
          (fun m ↦ hlm (z m)) (fun m ↦ hlpos (z m)) (fun m ↦ hlL2 (z m))‖ =
      ((N : ℝ) / (M : ℝ)) * ‖(∑ m : Fin M, phiMuLp μ l (z m) (hlL2 (z m))) -
        (M : ℝ) • ((N : ℝ)⁻¹ • ∑ n : Fin N, phiMuLp μ l (x n) (hlL2 (x n)))‖ := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [norm_sub_rev, norm_coresetBHS_sub_postBHS_eq, ← Finset.smul_sum]
  exact norm_scale_sub_eq hM0 hN0 _ _

private lemma lt_div_mul_iff {M N : ℕ} (hM_pos : (0 : ℝ) < M) (hN_pos : (0 : ℝ) < N)
    (a b : ℝ) : a < ((N : ℝ) / (M : ℝ)) * b ↔ ((M : ℝ) / (N : ℝ)) * a < b := by
  have hid : ((M : ℝ) / (N : ℝ)) * (((N : ℝ) / (M : ℝ)) * b) = b := by
    field_simp [hM_pos.ne', hN_pos.ne']
  rw [← mul_lt_mul_iff_right₀ (div_pos hM_pos hN_pos), hid]

private lemma sharp_bound_le_paper_bound {M N : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N)
    {γ δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    Real.sqrt (8 * γ ^ 2 * (N : ℝ) * ((N : ℝ) - (M : ℝ) + 1) / (M : ℝ) * Real.log (2 / δ)) ≤
      Real.sqrt (8 * γ ^ 2 * (N : ℝ) * ((N : ℝ) - (M : ℝ) + 1) / (M : ℝ)) *
        Real.sqrt (2 * Real.log (2 / δ)) := by
  have hNM1 : (0 : ℝ) ≤ (N : ℝ) - (M : ℝ) + 1 := by
    have : (M : ℝ) ≤ N := Nat.cast_le.mpr hMN; linarith
  have hV_nn : 0 ≤ 8 * γ ^ 2 * (N : ℝ) * ((N : ℝ) - (M : ℝ) + 1) / (M : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ2)
  rw [← Real.sqrt_mul hV_nn]; exact Real.sqrt_le_sqrt (by nlinarith)

private lemma variance_algebra {M N : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N)
    {γ δ : ℝ} (hγ_pos : 0 < γ) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    let V : ℝ := 8 * γ ^ 2 * (N : ℝ) * ((N : ℝ) - (M : ℝ) + 1) / (M : ℝ)
    let r : ℝ := ((M : ℝ) / (N : ℝ)) * Real.sqrt (V * Real.log (2 / δ))
    0 ≤ r ∧
      2 * Real.exp (-r ^ 2 / (8 * γ ^ 2 * (M : ℝ) * (1 - ((M : ℝ) - 1) / (N : ℝ)))) = δ := by
  intro V r
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNM1_pos : (0 : ℝ) < (N : ℝ) - (M : ℝ) + 1 := by
    have : (M : ℝ) ≤ N := Nat.cast_le.mpr hMN; linarith
  have hV_pos : 0 < V := by dsimp [V]; positivity
  have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ2)
  refine ⟨by dsimp [r]; positivity, ?_⟩
  have hR_sq : Real.sqrt (V * Real.log (2 / δ)) ^ 2 = V * Real.log (2 / δ) :=
    Real.sq_sqrt (mul_nonneg hV_pos.le hlog_nn)
  have hfac : 1 - ((M : ℝ) - 1) / (N : ℝ) = ((N : ℝ) - (M : ℝ) + 1) / (N : ℝ) := by
    field_simp [hN_pos.ne']; ring
  have hexp_eq :
      -r ^ 2 / (8 * γ ^ 2 * (M : ℝ) * (1 - ((M : ℝ) - 1) / (N : ℝ))) = -Real.log (2 / δ) := by
    dsimp [r]; rw [mul_pow, hR_sq, hfac]; dsimp [V]
    field_simp [hM_pos.ne', hN_pos.ne', hγ_pos.ne', hNM1_pos.ne']
  rw [hexp_eq, Real.exp_neg, Real.exp_log (div_pos two_pos hδ0), inv_div]; field_simp

private lemma one_sub_le_probReal_le_of_tail_lt {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] (f : α → ℝ) (R δ : ℝ)
    (hnull : NullMeasurableSet {x | R < f x} P) (htail : P.real {x | R < f x} ≤ δ) :
    1 - δ ≤ P.real {x | f x ≤ R} := by
  have hcompl : {x | f x ≤ R} = ({x | R < f x})ᶜ := by ext x; simp [not_lt]
  rw [hcompl, probReal_compl_eq_one_sub₀ hnull]; linarith

private lemma isProbabilityMeasure_uniformOn_powersetCard_fin {M N : ℕ} (hMN : M ≤ N)
    [MeasurableSpace (Finset (Fin N))] [MeasurableSingletonClass (Finset (Fin N))] :
    IsProbabilityMeasure
      (uniformOn ((Finset.univ : Finset (Fin N)).powersetCard M : Set (Finset (Fin N)))) := by
  have hne : ((Finset.univ : Finset (Fin N)).powersetCard M).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hMN
  exact isProbabilityMeasure_uniformOn
    ((Finset.univ : Finset (Fin N)).powersetCard M).finite_toSet hne

/-- **Corollary `cor:concentration` (sharp `log (2 / δ)` bound on `powersetCard`, tail form)**:
for uniform without-replacement subsampling `Q ∈ (Finset.univ : Finset (Fin N)).powersetCard M`
with `1 ≤ M ≤ N` and `‖φ_μ(x_n)‖_{L²(μ)} ≤ γ`, the probability that
`‖π - π_M‖ > √(8 γ² N (N - M + 1) / M · log (2 / δ))` is at most `δ`. -/
theorem powersetCard_coreset_concentration_sharp_tail
    {Θ 𝒳 : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [IsFiniteMeasure μ]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ) {M N : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (x : Fin N → 𝒳) (hxm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hxpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hxL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ)
    {γ δ : ℝ} (hγ : ∀ n : Fin N, ‖phiMuLp μ l (x n) (hxL2 n)‖ ≤ γ) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    [MeasurableSpace (Finset (Fin N))] [MeasurableSingletonClass (Finset (Fin N))] :
    (uniformOn ((Finset.univ : Finset (Fin N)).powersetCard M : Set (Finset (Fin N)))).real
        {Q : Finset (Fin N) |
          Real.sqrt (8 * γ ^ 2 * (N : ℝ) * ((N : ℝ) - (M : ℝ) + 1) / (M : ℝ) *
              Real.log (2 / δ)) <
            ‖postBHS π₀ l x hxm hxpos hxL2 -
              uniformSubsampleCoresetBHS π₀ l x M Q hxm hxpos hxL2‖} ≤ δ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgamma_nn : 0 ≤ γ := (norm_nonneg _).trans (hγ ⟨0, by omega⟩)
  set R : ℝ := Real.sqrt (8 * γ ^ 2 * (N : ℝ) * ((N : ℝ) - (M : ℝ) + 1) / (M : ℝ) *
    Real.log (2 / δ))
  let S : Set (Finset (Fin N)) := {Q |
    R < ‖postBHS π₀ l x hxm hxpos hxL2 - uniformSubsampleCoresetBHS π₀ l x M Q hxm hxpos hxL2‖}
  change (uniformOn ((Finset.univ : Finset (Fin N)).powersetCard M : Set (Finset (Fin N)))).real
      S ≤ δ
  by_cases hγ0 : γ = 0
  · subst hγ0
    have hphi0 : ∀ n : Fin N, phiMuLp μ l (x n) (hxL2 n) = 0 :=
      fun n ↦ norm_le_zero_iff.mp (hγ n)
    have hR0 : R = 0 := by simp [R]
    have hempty : S = ∅ := by
      ext Q; simp [S, hR0, norm_postBHS_sub_uniformSubsampleCoresetBHS_eq π₀ l hM1 hMN, hphi0]
    rw [hempty, measureReal_empty]; exact hδ0.le
  · have hγ_pos : 0 < γ := lt_of_le_of_ne hgamma_nn (Ne.symm hγ0)
    set r : ℝ := ((M : ℝ) / (N : ℝ)) * R
    obtain ⟨hr_nn, hexp_eq⟩ := variance_algebra hM1 hMN hγ_pos hδ0 hδ2
    have hset : S = {Q : Finset (Fin N) |
        r < ‖(∑ n ∈ Q, phiMuLp μ l (x n) (hxL2 n)) -
          (M : ℝ) • (((Finset.univ : Finset (Fin N)).card : ℝ)⁻¹ •
            ∑ n ∈ (Finset.univ : Finset (Fin N)), phiMuLp μ l (x n) (hxL2 n))‖} := by
      ext Q
      simp only [S, Set.mem_ofPred_eq, Finset.card_univ, Fintype.card_fin,
        norm_postBHS_sub_uniformSubsampleCoresetBHS_eq π₀ l hM1 hMN]
      exact lt_div_mul_iff hM_pos hN_pos R _
    rw [hset]
    have htail := ProbabilityTheory.powersetCard_hilbert_tail_lt
      (A := (Finset.univ : Finset (Fin N))) (s := M) hM1 (by simpa using hMN)
      (f := fun n ↦ phiMuLp μ l (x n) (hxL2 n)) (fun n _ ↦ hγ n) hr_nn
    refine htail.trans_eq ?_
    simpa only [Finset.card_univ, Fintype.card_fin] using hexp_eq

/-- **Corollary `cor:concentration` (sharp `log (2 / δ)` bound on `powersetCard`,
high-probability form)**: with probability at least `1 - δ` under uniform subset sampling,
`‖π - π_M‖ ≤ √(8 γ² N (N - M + 1) / M · log (2 / δ))`. -/
theorem powersetCard_coreset_concentration_sharp
    {Θ 𝒳 : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [IsFiniteMeasure μ]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ) {M N : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (x : Fin N → 𝒳) (hxm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hxpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hxL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ)
    {γ δ : ℝ} (hγ : ∀ n : Fin N, ‖phiMuLp μ l (x n) (hxL2 n)‖ ≤ γ) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    [MeasurableSpace (Finset (Fin N))] [MeasurableSingletonClass (Finset (Fin N))] :
    1 - δ ≤
      (uniformOn ((Finset.univ : Finset (Fin N)).powersetCard M : Set (Finset (Fin N)))).real
        {Q : Finset (Fin N) |
          ‖postBHS π₀ l x hxm hxpos hxL2 -
              uniformSubsampleCoresetBHS π₀ l x M Q hxm hxpos hxL2‖ ≤
            Real.sqrt (8 * γ ^ 2 * (N : ℝ) * ((N : ℝ) - (M : ℝ) + 1) / (M : ℝ) *
              Real.log (2 / δ))} := by
  have := isProbabilityMeasure_uniformOn_powersetCard_fin hMN
  exact one_sub_le_probReal_le_of_tail_lt _ _ _ δ (Set.toFinite _).measurableSet.nullMeasurableSet
    (powersetCard_coreset_concentration_sharp_tail π₀ l hM1 hMN x hxm hxpos hxL2 hγ hδ0 hδ2)

/-- **Corollary `cor:concentration` (paper RHS on `powersetCard`)**: under uniform without-
replacement subset sampling, with probability at least `1 - δ`,
`‖π - π_M‖ ≤ √(8 γ² N (N - M + 1) / M) · √(2 log (2 / δ))`. -/
theorem powersetCard_coreset_concentration
    {Θ 𝒳 : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [IsFiniteMeasure μ]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ) {M N : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (x : Fin N → 𝒳) (hxm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hxpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hxL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ)
    {γ δ : ℝ} (hγ : ∀ n : Fin N, ‖phiMuLp μ l (x n) (hxL2 n)‖ ≤ γ) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    [MeasurableSpace (Finset (Fin N))] [MeasurableSingletonClass (Finset (Fin N))] :
    1 - δ ≤
      (uniformOn ((Finset.univ : Finset (Fin N)).powersetCard M : Set (Finset (Fin N)))).real
        {Q : Finset (Fin N) |
          ‖postBHS π₀ l x hxm hxpos hxL2 -
              uniformSubsampleCoresetBHS π₀ l x M Q hxm hxpos hxL2‖ ≤
            Real.sqrt (8 * γ ^ 2 * (N : ℝ) * ((N : ℝ) - (M : ℝ) + 1) / (M : ℝ)) *
              Real.sqrt (2 * Real.log (2 / δ))} := by
  have := isProbabilityMeasure_uniformOn_powersetCard_fin hMN
  refine (powersetCard_coreset_concentration_sharp π₀ l hM1 hMN x hxm hxpos hxL2 hγ hδ0 hδ2).trans
    (measureReal_mono fun Q hQ ↦ le_trans hQ (sharp_bound_le_paper_bound hM1 hMN hδ0 hδ2))

private lemma map_real_eq_preimage_of_finite {ι α : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace α] [MeasurableSingletonClass α]
    (σ : Measure ι) (read : ι → α) (S : Set α) :
    (σ.map read).real S = σ.real (read ⁻¹' S) ∧ NullMeasurableSet S (σ.map read) := by
  let F : Finset α := (Set.finite_range read).toFinset
  have hmr : Measurable read := measurable_of_countable read
  have hSF : MeasurableSet (S ∩ (F : Set α)) := (F.finite_toSet.inter_of_right S).measurableSet
  have hdiff : (σ.map read) (S \ (F : Set α)) = 0 := by
    refine measure_mono_null (Set.sdiff_subset_compl S (F : Set α)) ?_
    rw [Measure.map_apply hmr F.measurableSet.compl,
      show read ⁻¹' (F : Set α)ᶜ = ∅ by ext k; simp [F], measure_empty]
  have hmeas_eq : (σ.map read) S = (σ.map read) (S ∩ (F : Set α)) := by
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    simpa [Set.inter_union_sdiff, hdiff] using
      measure_union_le (μ := σ.map read) (S ∩ (F : Set α)) (S \ (F : Set α))
  refine ⟨?_, ?_⟩
  · have hpre : read ⁻¹' (S ∩ (F : Set α)) = read ⁻¹' S := by ext k; simp [F]
    rw [Measure.real_def, hmeas_eq, Measure.map_apply hmr hSF, hpre, Measure.real_def]
  · rw [← Set.inter_union_sdiff S (F : Set α)]
    exact hSF.nullMeasurableSet.union (NullMeasurableSet.of_null hdiff)

private lemma isProbabilityMeasure_swr_dirac {𝒳 : Type*} [MeasurableSpace 𝒳]
    {M N : ℕ} (hMN : M ≤ N) (x : Fin N → 𝒳) :
    IsProbabilityMeasure
      (TauCeti.Probability.sampleWithoutReplacement (ι := Fin M) (Measure.dirac x)) :=
  TauCeti.Probability.isProbabilityMeasure_sampleWithoutReplacement (Measure.dirac x)
    (Fin.castLEEmb hMN)

private lemma nullMeasurableSet_swr_dirac {𝒳 : Type*} [MetricSpace 𝒳] [MeasurableSpace 𝒳]
    [BorelSpace 𝒳] {M N : ℕ} (x : Fin N → 𝒳) (S : Set (Fin M → 𝒳)) :
    NullMeasurableSet S
      (TauCeti.Probability.sampleWithoutReplacement (ι := Fin M) (Measure.dirac x)) := by
  rw [TauCeti.Probability.sampleWithoutReplacement_dirac x]
  exact (map_real_eq_preimage_of_finite _ _ S).2

/-- **Corollary `cor:concentration` (sharp `log (2 / δ)` bound on `sampleWithoutReplacement`,
tail form)**: for `z : Fin M → 𝒳` distributed according to
`TauCeti.Probability.sampleWithoutReplacement (ι := Fin M) (Measure.dirac x)`, the probability
that `‖π - π_M‖ > √(8 γ² N (N - M + 1) / M · log (2 / δ))` is at most `δ`. -/
theorem sampleWithoutReplacement_coreset_concentration_sharp_tail
    {Θ 𝒳 : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [IsFiniteMeasure μ]
    [MetricSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ) {M N : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (x : Fin N → 𝒳) (hlm : ∀ a : 𝒳, AEMeasurable (fun θ ↦ l θ a) μ)
    (hlpos : ∀ a : 𝒳, ∀ᵐ θ ∂μ, 0 < l θ a)
    (hlL2 : ∀ a : 𝒳, MemLp (fun θ ↦ Real.log (l θ a)) 2 μ)
    {γ δ : ℝ} (hγ : ∀ n : Fin N, ‖phiMuLp μ l (x n) (hlL2 (x n))‖ ≤ γ)
    (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    (TauCeti.Probability.sampleWithoutReplacement (ι := Fin M) (Measure.dirac x)).real
        {z : Fin M → 𝒳 |
          Real.sqrt (8 * γ ^ 2 * (N : ℝ) * ((N : ℝ) - (M : ℝ) + 1) / (M : ℝ) *
              Real.log (2 / δ)) <
            ‖postBHS π₀ l x (fun n ↦ hlm (x n)) (fun n ↦ hlpos (x n)) (fun n ↦ hlL2 (x n)) -
              coresetBHS π₀ l (fun _ : Fin M ↦ (N : ℝ) / (M : ℝ)) z
                (fun m ↦ hlm (z m)) (fun m ↦ hlpos (z m)) (fun m ↦ hlL2 (z m))‖} ≤ δ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgamma_nn : 0 ≤ γ := (norm_nonneg _).trans (hγ ⟨0, by omega⟩)
  let σ : Measure (Fin M → Fin N) := uniformOn {k : Fin M → Fin N | Function.Injective k}
  let readX : (Fin M → Fin N) → (Fin M → 𝒳) := fun k m ↦ x (k m)
  have hdiracX :
      TauCeti.Probability.sampleWithoutReplacement (ι := Fin M) (Measure.dirac x) =
        σ.map readX := TauCeti.Probability.sampleWithoutReplacement_dirac x
  set R : ℝ := Real.sqrt (8 * γ ^ 2 * (N : ℝ) * ((N : ℝ) - (M : ℝ) + 1) / (M : ℝ) *
    Real.log (2 / δ))
  let S : Set (Fin M → 𝒳) := {z | R < ‖postBHS π₀ l x (fun n ↦ hlm (x n))
    (fun n ↦ hlpos (x n)) (fun n ↦ hlL2 (x n)) -
    coresetBHS π₀ l (fun _ : Fin M ↦ (N : ℝ) / (M : ℝ)) z
      (fun m ↦ hlm (z m)) (fun m ↦ hlpos (z m)) (fun m ↦ hlL2 (z m))‖}
  change (TauCeti.Probability.sampleWithoutReplacement (ι := Fin M) (Measure.dirac x)).real S ≤ δ
  by_cases hγ0 : γ = 0
  · subst hγ0
    have hphi0 : ∀ n : Fin N, phiMuLp μ l (x n) (hlL2 (x n)) = 0 :=
      fun n ↦ norm_le_zero_iff.mp (hγ n)
    have hR0 : R = 0 := by simp [R]
    have hpre_empty : readX ⁻¹' S = ∅ := by
      ext k; simp [S, hR0, norm_sub_swrCoreset_eq π₀ l hM1 hMN, readX, hphi0]
    rw [hdiracX, (map_real_eq_preimage_of_finite σ readX S).1, hpre_empty, measureReal_empty]
    exact hδ0.le
  · have hγ_pos : 0 < γ := lt_of_le_of_ne hgamma_nn (Ne.symm hγ0)
    set r : ℝ := ((M : ℝ) / (N : ℝ)) * R
    obtain ⟨hr_nn, hexp_eq⟩ := variance_algebra hM1 hMN hγ_pos hδ0 hδ2
    let instMS : MeasurableSpace (Lp ℝ 2 μ) := borel (Lp ℝ 2 μ)
    let instBS : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
    let f : Fin N → Lp ℝ 2 μ := fun n ↦ phiMuLp μ l (x n) (hlL2 (x n))
    let readF : (Fin M → Fin N) → (Fin M → Lp ℝ 2 μ) := fun k m ↦ f (k m)
    let T := {ω : Fin M → Lp ℝ 2 μ | r < ‖(∑ m : Fin M, ω m) -
      (M : ℝ) • ((Fintype.card (Fin N) : ℝ)⁻¹ • ∑ n : Fin N, f n)‖}
    have hpre_eq : readX ⁻¹' S = readF ⁻¹' T := by
      ext k
      simp only [S, T, Set.mem_ofPred_eq, mem_preimage, norm_sub_swrCoreset_eq π₀ l hM1 hMN,
        readX, readF, f, Fintype.card_fin]
      exact lt_div_mul_iff hM_pos hN_pos R _
    rw [hdiracX, (map_real_eq_preimage_of_finite σ readX S).1, hpre_eq,
      ← (map_real_eq_preimage_of_finite σ readF T).1,
      ← TauCeti.Probability.sampleWithoutReplacement_dirac f]
    have htail := ProbabilityTheory.sampleWithoutReplacement_hilbert_tail_lt
      (κ := Fin N) (H := Lp ℝ 2 μ) (s := M) hM1 (by simpa using hMN) (f := f) hγ hr_nn
    refine htail.trans_eq ?_
    simpa only [Fintype.card_fin] using hexp_eq

/-- **Corollary `cor:concentration` (sharp `log (2 / δ)` bound on `sampleWithoutReplacement`,
high-probability form)**: with probability at least `1 - δ` under
`TauCeti.Probability.sampleWithoutReplacement (ι := Fin M) (Measure.dirac x)`,
`‖π - π_M‖ ≤ √(8 γ² N (N - M + 1) / M · log (2 / δ))`. -/
theorem sampleWithoutReplacement_coreset_concentration_sharp
    {Θ 𝒳 : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [IsFiniteMeasure μ]
    [MetricSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ) {M N : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (x : Fin N → 𝒳) (hlm : ∀ a : 𝒳, AEMeasurable (fun θ ↦ l θ a) μ)
    (hlpos : ∀ a : 𝒳, ∀ᵐ θ ∂μ, 0 < l θ a)
    (hlL2 : ∀ a : 𝒳, MemLp (fun θ ↦ Real.log (l θ a)) 2 μ)
    {γ δ : ℝ} (hγ : ∀ n : Fin N, ‖phiMuLp μ l (x n) (hlL2 (x n))‖ ≤ γ)
    (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    1 - δ ≤
      (TauCeti.Probability.sampleWithoutReplacement (ι := Fin M) (Measure.dirac x)).real
        {z : Fin M → 𝒳 |
          ‖postBHS π₀ l x (fun n ↦ hlm (x n)) (fun n ↦ hlpos (x n)) (fun n ↦ hlL2 (x n)) -
              coresetBHS π₀ l (fun _ : Fin M ↦ (N : ℝ) / (M : ℝ)) z
                (fun m ↦ hlm (z m)) (fun m ↦ hlpos (z m)) (fun m ↦ hlL2 (z m))‖ ≤
            Real.sqrt (8 * γ ^ 2 * (N : ℝ) * ((N : ℝ) - (M : ℝ) + 1) / (M : ℝ) *
              Real.log (2 / δ))} := by
  have := isProbabilityMeasure_swr_dirac hMN x
  exact one_sub_le_probReal_le_of_tail_lt _ _ _ δ (nullMeasurableSet_swr_dirac x _)
    (sampleWithoutReplacement_coreset_concentration_sharp_tail
      π₀ l hM1 hMN x hlm hlpos hlL2 hγ hδ0 hδ2)

/-- **Corollary `cor:concentration` (paper RHS on `sampleWithoutReplacement`)**: under
`TauCeti.Probability.sampleWithoutReplacement (ι := Fin M) (Measure.dirac x)`, with probability
at least `1 - δ`,
`‖π - π_M‖ ≤ √(8 γ² N (N - M + 1) / M) · √(2 log (2 / δ))`. -/
theorem sampleWithoutReplacement_coreset_concentration
    {Θ 𝒳 : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [IsFiniteMeasure μ]
    [MetricSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ) {M N : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (x : Fin N → 𝒳) (hlm : ∀ a : 𝒳, AEMeasurable (fun θ ↦ l θ a) μ)
    (hlpos : ∀ a : 𝒳, ∀ᵐ θ ∂μ, 0 < l θ a)
    (hlL2 : ∀ a : 𝒳, MemLp (fun θ ↦ Real.log (l θ a)) 2 μ)
    {γ δ : ℝ} (hγ : ∀ n : Fin N, ‖phiMuLp μ l (x n) (hlL2 (x n))‖ ≤ γ)
    (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    1 - δ ≤
      (TauCeti.Probability.sampleWithoutReplacement (ι := Fin M) (Measure.dirac x)).real
        {z : Fin M → 𝒳 |
          ‖postBHS π₀ l x (fun n ↦ hlm (x n)) (fun n ↦ hlpos (x n)) (fun n ↦ hlL2 (x n)) -
              coresetBHS π₀ l (fun _ : Fin M ↦ (N : ℝ) / (M : ℝ)) z
                (fun m ↦ hlm (z m)) (fun m ↦ hlpos (z m)) (fun m ↦ hlL2 (z m))‖ ≤
            Real.sqrt (8 * γ ^ 2 * (N : ℝ) * ((N : ℝ) - (M : ℝ) + 1) / (M : ℝ)) *
              Real.sqrt (2 * Real.log (2 / δ))} := by
  have := isProbabilityMeasure_swr_dirac hMN x
  refine (sampleWithoutReplacement_coreset_concentration_sharp
    π₀ l hM1 hMN x hlm hlpos hlL2 hγ hδ0 hδ2).trans
    (measureReal_mono fun z hz ↦ le_trans hz (sharp_bound_le_paper_bound hM1 hMN hδ0 hδ2))

end SubsamplingConcentration

end Papers.arxiv_2304_09053

end
