module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Okano, Masaaki Imaizumi,
   "Distribution-on-Distribution Regression with Wasserstein Metric: Multivariate Gaussian
   Case", arXiv:2307.06137 (v1), https://arxiv.org/abs/2307.06137. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06137.Geometry
public import Papers.arxiv_2307_06137.HilbertRate

import Papers.arxiv_2307_06137.Estimation
import Papers.arxiv_2307_06137.Vectorization
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Tangent Space Embedding, Basic Model Prediction Rate, and Quartic-Norm Discrepancy

Formalization of the isometric tangent-space embedding `xiEmbed`, Theorem 1
(`draft_arXiv.tex:823-832, 1227-1264`), and the counterexample refuting the norm-like property
of `‖·‖'''` in Appendix A (`draft_arXiv.tex:1273-1294`) of `arXiv:2307.06137v1` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Isometric tangent embedding and risk bridges**: `xiEmbed`, `xiEmbed_def`, `xiEmbed_apply_inl`,
  `xiEmbed_apply_inr`, `inner_xiEmbed_eq_xiInner`, `norm_sq_xiEmbed_eq_xiNormSq`,
  `norm_xiEmbed_eq_xiNorm`, `measurable_xiEmbed_comp`, `iIndepFun_xiEmbed_comp`,
  `hasGaussianLaw_inner_xiEmbed`, `integral_inner_xiEmbed_eq_zero`, `gammaLin_congr_tensor`,
  `gammaLin_add_tensor`, `gammaLin_sub_tensor`, `gammaLin_smul_tensor`, `IsBasicTensor.zero`,
  `IsBasicTensor.add`, `IsBasicTensor.sub`, `IsBasicTensor.smul`, `hilbertLsqRisk_xiEmbed_eq`,
  `inSampleWassersteinRisk_le_hilbertEmpNorm`.
- **Theorem 1 (`draft_arXiv.tex:823-832`)**: `thm_conv_rate_basic_moment_le`,
  `thm_conv_rate_basic_tail_le`, `thm_conv_rate_basic_uniform`, `thm_conv_rate_basic`.
- **Counterexample for `‖·‖'''`**: `normTriplePrime`, `normTriplePrime_def`,
  `errata_thm2_quartic_norm_counterexample`.

## Source correspondence

- Section 5 & Appendix A (Theorem 1, `draft_arXiv.tex:823-832, 1227-1264`):
  `thm_conv_rate_basic_moment_le`, `thm_conv_rate_basic_tail_le`, `thm_conv_rate_basic_uniform`,
  `thm_conv_rate_basic`.
- Appendix A (`draft_arXiv.tex:1273-1294`): `normTriplePrime`,
  `errata_thm2_quartic_norm_counterexample`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2307_06137

/-! ### 1. Isometric Tangent Embedding `xiEmbed` and Risk Bridges -/

section XiEmbed

/-- Linear isometric embedding of `(XiSpace d, xiInner mStar SStar)` into
`EuclideanSpace ℝ (Fin d ⊕ (Fin d × Fin d))` sending `(a, V)` to `(a + V mStar, V √SStar)`. -/
@[expose, nolint defsWithUnderscore]
def xiEmbed {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d))
    (SStar : Matrix (Fin d) (Fin d) ℝ) :
    XiSpace d →ₗ[ℝ] EuclideanSpace ℝ (Fin d ⊕ (Fin d × Fin d)) where
  toFun x :=
    WithLp.toLp 2
      (Sum.elim (fun p ↦ (x.a + x.V.toEuclideanLin mStar).ofLp p)
        (fun jk ↦ (x.V * CFC.sqrt SStar) jk.1 jk.2))
  map_add' x y := by
    ext z; rcases z with p | ⟨j, k⟩
    · simp [map_add, LinearMap.add_apply, add_add_add_comm]
    · simp [Matrix.add_mul]
  map_smul' c x := by
    ext z; rcases z with p | ⟨j, k⟩
    · simp [map_smul, LinearMap.smul_apply]; ring
    · simp

/-- Definitional expansion of `xiEmbed`. -/
theorem xiEmbed_def {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d))
    (SStar : Matrix (Fin d) (Fin d) ℝ) (x : XiSpace d) :
    xiEmbed mStar SStar x =
      WithLp.toLp 2
        (Sum.elim (fun p ↦ (x.a + x.V.toEuclideanLin mStar).ofLp p)
          (fun jk ↦ (x.V * CFC.sqrt SStar) jk.1 jk.2)) := rfl

@[simp]
theorem xiEmbed_apply_inl {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d))
    (SStar : Matrix (Fin d) (Fin d) ℝ) (x : XiSpace d) (p : Fin d) :
    (xiEmbed mStar SStar x).ofLp (Sum.inl p) = (x.a + x.V.toEuclideanLin mStar).ofLp p := rfl

@[simp]
theorem xiEmbed_apply_inr {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d))
    (SStar : Matrix (Fin d) (Fin d) ℝ) (x : XiSpace d) (jk : Fin d × Fin d) :
    (xiEmbed mStar SStar x).ofLp (Sum.inr jk) = (x.V * CFC.sqrt SStar) jk.1 jk.2 := rfl

/-- `xiEmbed mStar SStar` preserves the tangent inner product whenever `SStar.PosSemidef`. -/
theorem inner_xiEmbed_eq_xiInner {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d))
    {SStar : Matrix (Fin d) (Fin d) ℝ} (hSStar : SStar.PosSemidef) (x y : XiSpace d) :
    ⟪xiEmbed mStar SStar x, xiEmbed mStar SStar y⟫ = xiInner mStar SStar x y := by
  let R := CFC.sqrt SStar
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg SStar)
  have hR_t : Rᵀ = R := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hR_psd.isHermitian
  have hRR : R * R = SStar := CFC.sqrt_mul_sqrt_self SStar hSStar.nonneg
  rw [PiLp.inner_apply, Fintype.sum_sum_type, xiInner_def]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [RCLike.inner_apply]
  · rw [Fintype.sum_prod_type]
    have htr : (x.V * SStar * y.V).trace =
        ∑ j : Fin d, ∑ k : Fin d, (y.V * R) j k * (x.V * R) j k := by
      calc (x.V * SStar * y.V).trace
          = ((x.V * R) * (R * y.V)).trace := by
            rw [← hRR, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = ∑ j : Fin d, ∑ k : Fin d, (x.V * R) j k * (R * y.V) k j := by
            simp [Matrix.trace, Matrix.mul_apply]
        _ = ∑ j : Fin d, ∑ k : Fin d, (y.V * R) j k * (x.V * R) j k := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            have hsym : (R * y.V) k j = (y.V * R) j k := by
              calc (R * y.V) k j = (R * y.V)ᵀ j k := rfl
                _ = (y.Vᵀ * Rᵀ) j k := by rw [Matrix.transpose_mul]
                _ = (y.V * R) j k := by rw [y.symm.eq, hR_t]
            rw [hsym, mul_comm]
    rw [htr]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      simp [RCLike.inner_apply, R]

/-- `xiEmbed mStar SStar` preserves the squared tangent norm whenever `SStar.PosSemidef`. -/
theorem norm_sq_xiEmbed_eq_xiNormSq {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d))
    {SStar : Matrix (Fin d) (Fin d) ℝ} (hSStar : SStar.PosSemidef) (x : XiSpace d) :
    ‖xiEmbed mStar SStar x‖ ^ 2 = xiNormSq mStar SStar x := by
  rw [← real_inner_self_eq_norm_sq, inner_xiEmbed_eq_xiInner mStar hSStar,
    xiInner_self_eq_xiNormSq]

/-- `xiEmbed mStar SStar` preserves the tangent norm whenever `SStar.PosSemidef`. -/
theorem norm_xiEmbed_eq_xiNorm {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d))
    {SStar : Matrix (Fin d) (Fin d) ℝ} (hSStar : SStar.PosSemidef) (x : XiSpace d) :
    ‖xiEmbed mStar SStar x‖ = xiNorm mStar SStar x := by
  rw [xiNorm_def, ← norm_sq_xiEmbed_eq_xiNormSq mStar hSStar, Real.sqrt_sq (norm_nonneg _)]

private def xiEmbedFromFreeAug {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d))
    (SStar : Matrix (Fin d) (Fin d) ℝ) :
    (freeAugIdx d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d ⊕ (Fin d × Fin d)) :=
  (xiEmbed mStar SStar).comp (xiSpaceEquivFreeAugIdx d).symm.toLinearMap

private lemma measurable_xiEmbedFromFreeAug {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d))
    (SStar : Matrix (Fin d) (Fin d) ℝ) : Measurable (xiEmbedFromFreeAug mStar SStar) :=
  (xiEmbedFromFreeAug mStar SStar).continuous_of_finiteDimensional.measurable

/-- Measurability of `fun ω ↦ xiEmbed mStar SStar (E ω)` from measurability of its
half-vectorized coordinate process `fun ω ↦ vechStar (xiToAugMat (E ω))`. -/
theorem measurable_xiEmbed_comp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (mStar : EuclideanSpace ℝ (Fin d)) (SStar : Matrix (Fin d) (Fin d) ℝ)
    {E : Ω → XiSpace d} (hE : Measurable (fun ω ↦ vechStar (xiToAugMat (E ω)))) :
    Measurable (fun ω ↦ xiEmbed mStar SStar (E ω)) := by
  have heq : (fun ω ↦ xiEmbed mStar SStar (E ω)) =
      (xiEmbedFromFreeAug mStar SStar) ∘ (fun ω ↦ vechStar (xiToAugMat (E ω))) := by
    ext ω; simp [xiEmbedFromFreeAug]
  rw [heq]; exact (measurable_xiEmbedFromFreeAug mStar SStar).comp hE

/-- Mutual independence of `fun i ω ↦ xiEmbed mStar SStar (E i ω)` from mutual independence of
the half-vectorized processes `fun i ω ↦ vechStar (xiToAugMat (E i ω))`. -/
theorem iIndepFun_xiEmbed_comp {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (mStar : EuclideanSpace ℝ (Fin d)) (SStar : Matrix (Fin d) (Fin d) ℝ)
    {E : Fin n → Ω → XiSpace d} (hE : iIndepFun (fun i ω ↦ vechStar (xiToAugMat (E i ω))) μ) :
    iIndepFun (fun i ω ↦ xiEmbed mStar SStar (E i ω)) μ := by
  have heq : (fun i ω ↦ xiEmbed mStar SStar (E i ω)) =
      fun i ω ↦ xiEmbedFromFreeAug mStar SStar (vechStar (xiToAugMat (E i ω))) := by
    ext i ω; simp [xiEmbedFromFreeAug]
  rw [heq]
  exact hE.comp (fun _ ↦ xiEmbedFromFreeAug mStar SStar)
    fun _ ↦ measurable_xiEmbedFromFreeAug mStar SStar

private lemma inner_xiEmbed_eq_xiInner_proj {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d))
    {SStar : Matrix (Fin d) (Fin d) ℝ} (hSStar : SStar.PosSemidef)
    (v : EuclideanSpace ℝ (Fin d ⊕ (Fin d × Fin d))) :
    ∃ A : XiSpace d, ∀ x : XiSpace d, ⟪xiEmbed mStar SStar x, v⟫ = xiInner mStar SStar x A := by
  let U := LinearMap.range (xiEmbed mStar SStar)
  obtain ⟨A, hA⟩ := LinearMap.mem_range.mp (U.starProjection_apply_mem v)
  refine ⟨A, fun x ↦ ?_⟩
  have horth := U.starProjection_inner_eq_zero v (xiEmbed mStar SStar x)
    (LinearMap.mem_range_self _ x)
  rw [inner_sub_left] at horth
  have heq : ⟪xiEmbed mStar SStar x, v⟫ = ⟪xiEmbed mStar SStar x, U.starProjection v⟫ := by
    linarith [real_inner_comm (xiEmbed mStar SStar x) v,
      real_inner_comm (xiEmbed mStar SStar x) (U.starProjection v)]
  rw [heq, ← hA, inner_xiEmbed_eq_xiInner mStar hSStar]

/-- Every scalar linear projection `⟪xiEmbed mStar SStar (E ·), v⟫` of a Gaussian
`XiSpace`-valued random element is a real Gaussian random variable. -/
theorem hasGaussianLaw_inner_xiEmbed {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (mStar : EuclideanSpace ℝ (Fin d)) {SStar : Matrix (Fin d) (Fin d) ℝ}
    (hSStar : SStar.PosSemidef) {E : Ω → XiSpace d}
    (hgauss : ∀ A : XiSpace d, HasGaussianLaw (fun ω ↦ xiInner mStar SStar (E ω) A) μ)
    (v : EuclideanSpace ℝ (Fin d ⊕ (Fin d × Fin d))) :
    HasGaussianLaw (fun ω ↦ ⟪xiEmbed mStar SStar (E ω), v⟫) μ := by
  obtain ⟨A, hA⟩ := inner_xiEmbed_eq_xiInner_proj mStar hSStar v
  simpa only [hA] using hgauss A

/-- Every scalar linear projection `⟪xiEmbed mStar SStar (E ·), v⟫` of a mean-zero
`XiSpace`-valued random element has expectation `0`. -/
theorem integral_inner_xiEmbed_eq_zero {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (mStar : EuclideanSpace ℝ (Fin d)) {SStar : Matrix (Fin d) (Fin d) ℝ}
    (hSStar : SStar.PosSemidef) {E : Ω → XiSpace d}
    (hmean : ∀ A : XiSpace d, ∫ ω, xiInner mStar SStar (E ω) A ∂μ = 0)
    (v : EuclideanSpace ℝ (Fin d ⊕ (Fin d × Fin d))) :
    ∫ ω, ⟪xiEmbed mStar SStar (E ω), v⟫ ∂μ = 0 := by
  obtain ⟨A, hA⟩ := inner_xiEmbed_eq_xiInner_proj mStar hSStar v
  simpa only [hA] using hmean A

/-- Congruence of `gammaLin` in the tensor argument modulo `IsBasicTensor` proofs. -/
theorem gammaLin_congr_tensor {d₁ d₂ : ℕ} {B₁ B₂ : Tensor4 d₁ d₂} (h : B₁ = B₂)
    (h₁ : IsBasicTensor B₁) (h₂ : IsBasicTensor B₂) (X : XiSpace d₁) :
    gammaLin B₁ h₁ X = gammaLin B₂ h₂ X := by
  subst h; exact Eq.refl (gammaLin B₁ h₁ X)

/-- Additivity of `gammaLin` in the basic tensor argument. -/
theorem gammaLin_add_tensor {d₁ d₂ : ℕ} {B₁ B₂ : Tensor4 d₁ d₂} (h₁ : IsBasicTensor B₁)
    (h₂ : IsBasicTensor B₂) (h₁₂ : IsBasicTensor (B₁ + B₂)) (X : XiSpace d₁) :
    gammaLin (B₁ + B₂) h₁₂ X = gammaLin B₁ h₁ X + gammaLin B₂ h₂ X := by
  ext r <;> simp [gammaAugMat_def, mul_add, Finset.sum_add_distrib]

/-- Subtractivity of `gammaLin` in the basic tensor argument. -/
theorem gammaLin_sub_tensor {d₁ d₂ : ℕ} {B₁ B₂ : Tensor4 d₁ d₂} (h₁ : IsBasicTensor B₁)
    (h₂ : IsBasicTensor B₂) (h₁₂ : IsBasicTensor (B₁ - B₂)) (X : XiSpace d₁) :
    gammaLin (B₁ - B₂) h₁₂ X = gammaLin B₁ h₁ X - gammaLin B₂ h₂ X := by
  ext r <;> simp [gammaAugMat_def, mul_sub, Finset.sum_sub_distrib]

/-- Homogeneity of `gammaLin` in the basic tensor argument. -/
theorem gammaLin_smul_tensor {d₁ d₂ : ℕ} (c : ℝ) {B : Tensor4 d₁ d₂} (hB : IsBasicTensor B)
    (hcB : IsBasicTensor (c • B)) (X : XiSpace d₁) :
    gammaLin (c • B) hcB X = c • gammaLin B hB X := by
  ext r
  · simp only [gammaLin_a, XiSpace.smul_a, PiLp.smul_apply, smul_eq_mul, gammaAugMat_def,
      tensorContract₂_apply, Pi.smul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_; ring
  · simp only [gammaLin_V, XiSpace.smul_V, Matrix.smul_apply, smul_eq_mul, gammaAugMat_def,
      tensorContract₂_apply, Pi.smul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_; ring

/-- The zero tensor belongs to the basic-tensor subspace $\mathcal{B}$. -/
theorem IsBasicTensor.zero {d₁ d₂ : ℕ} : IsBasicTensor (0 : Tensor4 d₁ d₂) := by
  intro _ _ _ _; rfl

/-- The basic-tensor subspace $\mathcal{B}$ is closed under addition. -/
theorem IsBasicTensor.add {d₁ d₂ : ℕ} {B₁ B₂ : Tensor4 d₁ d₂} (h₁ : IsBasicTensor B₁)
    (h₂ : IsBasicTensor B₂) : IsBasicTensor (B₁ + B₂) := by
  intro p q r s; simp [h₁ p q r s, h₂ p q r s]

/-- The basic-tensor subspace $\mathcal{B}$ is closed under subtraction. -/
theorem IsBasicTensor.sub {d₁ d₂ : ℕ} {B₁ B₂ : Tensor4 d₁ d₂} (h₁ : IsBasicTensor B₁)
    (h₂ : IsBasicTensor B₂) : IsBasicTensor (B₁ - B₂) := by
  intro p q r s; simp [h₁ p q r s, h₂ p q r s]

/-- The basic-tensor subspace $\mathcal{B}$ is closed under scalar multiplication. -/
theorem IsBasicTensor.smul {d₁ d₂ : ℕ} {c : ℝ} {B : Tensor4 d₁ d₂} (hB : IsBasicTensor B) :
    IsBasicTensor (c • B) := by
  intro p q r s; simp [hB p q r s]

/-- The Hilbert-space empirical least-squares risk on `xiEmbed` equals `(n : ℝ)⁻¹` times
`lsqObjective`. -/
theorem hilbertLsqRisk_xiEmbed_eq {d₁ d₂ n : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    {S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ} (hS₂ : S₂Star.PosSemidef)
    (X : Fin n → XiSpace d₁) (Y : Fin n → XiSpace d₂) (B : Tensor4 d₁ d₂)
    (hB : IsBasicTensor B) :
    hilbertLsqRisk X (fun i ↦ xiEmbed m₂Star S₂Star (Y i))
        (fun x ↦ xiEmbed m₂Star S₂Star (gammaLin B hB x)) =
      (n : ℝ)⁻¹ * lsqObjective m₂Star S₂Star X Y B hB := by
  rw [hilbertLsqRisk_def, lsqObjective_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← map_sub, norm_sq_xiEmbed_eq_xiNormSq m₂Star hS₂]

/-- Nonnegative sectional curvature of Gaussian Wasserstein space bounds
`inSampleWassersteinRisk` above by the Hilbert empirical `L²` norm of `xiEmbed ∘ (Γ_Bhat - Γ_B₀)`.
-/
theorem inSampleWassersteinRisk_le_hilbertEmpNorm {d₁ d₂ n : ℕ}
    (m₁Star : EuclideanSpace ℝ (Fin d₁)) (S₁Star : Matrix (Fin d₁) (Fin d₁) ℝ)
    (m₂Star : EuclideanSpace ℝ (Fin d₂)) {S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hS₂ : S₂Star.PosDef) (Bhat : Tensor4 d₁ d₂) (hBhat : IsBasicTensor Bhat)
    (B₀ : Tensor4 d₁ d₂) (hB₀ : IsBasicTensor B₀) (ms : Fin n → EuclideanSpace ℝ (Fin d₁))
    (Ss : Fin n → Matrix (Fin d₁) (Fin d₁) ℝ) (X : Fin n → XiSpace d₁)
    (hX : ∀ i, X i = gaussianLogMap m₁Star S₁Star (ms i) (Ss i))
    (hlog_hat : ∀ i, IsInGaussianLogRange (gammaLin Bhat hBhat (X i)))
    (hlog₀ : ∀ i, IsInGaussianLogRange (gammaLin B₀ hB₀ (X i))) :
    inSampleWassersteinRisk m₁Star S₁Star m₂Star S₂Star Bhat hBhat B₀ hB₀ ms Ss ≤
      hilbertEmpNorm X
        (fun x ↦ xiEmbed m₂Star S₂Star (gammaLin Bhat hBhat x) -
          xiEmbed m₂Star S₂Star (gammaLin B₀ hB₀ x)) := by
  rw [inSampleWassersteinRisk_def, hilbertEmpNorm_def, hilbertEmpNormSq_def]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg n)))
  let g1 := gammaGaussian m₁Star S₁Star m₂Star S₂Star Bhat hBhat (ms i) (Ss i)
  let g2 := gammaGaussian m₁Star S₁Star m₂Star S₂Star B₀ hB₀ (ms i) (Ss i)
  have hw_nn : 0 ≤ wassersteinDistGaussian g1.1 g1.2 g2.1 g2.2 := by
    rw [wassersteinDistGaussian_def]; exact ENNReal.toReal_nonneg
  have h1 : g1.2.PosSemidef := by
    dsimp only [g1]; rw [gammaGaussian_def]; exact gaussianExpMap_posSemidef m₂Star hS₂.posSemidef _
  have h2 : g2.2.PosSemidef := by
    dsimp only [g2]; rw [gammaGaussian_def]; exact gaussianExpMap_posSemidef m₂Star hS₂.posSemidef _
  have hle := wassersteinDistGaussian_le_xiNorm_sub m₂Star hS₂ h1 h2 g1.1 g2.1
  have hlog1 : gaussianLogMap m₂Star S₂Star g1.1 g1.2 = gammaLin Bhat hBhat (X i) := by
    dsimp only [g1]; rw [gammaGaussian_def, ← hX i]
    exact gaussianLogMap_gaussianExpMap m₂Star hS₂ (hlog_hat i)
  have hlog2 : gaussianLogMap m₂Star S₂Star g2.1 g2.2 = gammaLin B₀ hB₀ (X i) := by
    dsimp only [g2]; rw [gammaGaussian_def, ← hX i]
    exact gaussianLogMap_gaussianExpMap m₂Star hS₂ (hlog₀ i)
  rw [hlog1, hlog2] at hle
  have hsq : wassersteinDistGaussian g1.1 g1.2 g2.1 g2.2 ^ 2 ≤
      xiNorm m₂Star S₂Star (gammaLin Bhat hBhat (X i) - gammaLin B₀ hB₀ (X i)) ^ 2 :=
    pow_le_pow_left₀ hw_nn hle 2
  dsimp only [g1, g2] at hsq
  rw [xiNorm_sq m₂Star hS₂.posSemidef, ← norm_sq_xiEmbed_eq_xiNormSq m₂Star hS₂.posSemidef,
    map_sub] at hsq
  exact hsq

end XiEmbed

/-! ### 2. Theorem 1: Prediction Error Rate for the Basic Model -/

section BasicModelRate

private def basicTensorInv {d₁ d₂ : ℕ} (θ : Fin d₁ × Fin (d₁ + 1) → freeAugIdx d₂ → ℝ) :
    Tensor4 d₁ d₂ :=
  fun p q r s ↦
    Fin.cases (θ (p, q) ⟨(r, 0), Nat.zero_le _⟩)
      (fun j ↦
        if hj : j.1 ≤ r.1 then θ (p, q) ⟨(r, j.succ), Nat.succ_le_succ hj⟩
        else θ (p, q) ⟨(j, r.succ), Nat.succ_le_succ (Nat.le_of_not_ge hj)⟩) s

private lemma basicTensorInv_isBasicTensor {d₁ d₂ : ℕ}
    (θ : Fin d₁ × Fin (d₁ + 1) → freeAugIdx d₂ → ℝ) : IsBasicTensor (basicTensorInv θ) := by
  intro p q r s
  simp only [basicTensorInv, Fin.cases_succ]
  by_cases hrs : s.1 ≤ r.1
  · by_cases hsr : r.1 ≤ s.1
    · obtain rfl : r = s := Fin.ext (Nat.le_antisymm hsr hrs); simp
    · simp [hrs, hsr]
  · simp [hrs, Nat.le_of_not_ge hrs]

private lemma basicTensorInv_add {d₁ d₂ : ℕ}
    (θ₁ θ₂ : Fin d₁ × Fin (d₁ + 1) → freeAugIdx d₂ → ℝ) :
    basicTensorInv (θ₁ + θ₂) = basicTensorInv θ₁ + basicTensorInv θ₂ := by
  ext p q r s
  rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨j, rfl⟩
  · simp [basicTensorInv]
  · simp only [basicTensorInv, Fin.cases_succ, Pi.add_apply]; split_ifs <;> rfl

private lemma basicTensorInv_smul {d₁ d₂ : ℕ} (c : ℝ)
    (θ : Fin d₁ × Fin (d₁ + 1) → freeAugIdx d₂ → ℝ) :
    basicTensorInv (c • θ) = c • basicTensorInv θ := by
  ext p q r s
  rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨j, rfl⟩
  · simp [basicTensorInv]
  · simp only [basicTensorInv, Fin.cases_succ, Pi.smul_apply, smul_eq_mul]; split_ifs <;> rfl

private lemma basicTensorInv_of_isBasicTensor {d₁ d₂ : ℕ} {B : Tensor4 d₁ d₂}
    (hB : IsBasicTensor B) :
    basicTensorInv (fun pq idx₂ ↦ B pq.1 pq.2 idx₂.1.1 idx₂.1.2) = B := by
  ext p q r s
  rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨j, rfl⟩
  · simp [basicTensorInv]
  · simp only [basicTensorInv, Fin.cases_succ]
    split_ifs with hj
    · rfl
    · exact (hB p q r j).symm

private def basicTensorToFun (d₁ : ℕ) {d₂ : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) :
    (Fin d₁ × Fin (d₁ + 1) → freeAugIdx d₂ → ℝ) →ₗ[ℝ]
      (XiSpace d₁ → EuclideanSpace ℝ (Fin d₂ ⊕ (Fin d₂ × Fin d₂))) where
  toFun θ := fun x ↦
    xiEmbed m₂Star S₂Star (gammaLin (basicTensorInv θ) (basicTensorInv_isBasicTensor θ) x)
  map_add' θ₁ θ₂ := by
    ext x z
    have hadd := (gammaLin_congr_tensor (basicTensorInv_add θ₁ θ₂)
      (basicTensorInv_isBasicTensor (θ₁ + θ₂))
      (IsBasicTensor.add (basicTensorInv_isBasicTensor θ₁) (basicTensorInv_isBasicTensor θ₂))
      x).trans (gammaLin_add_tensor (basicTensorInv_isBasicTensor θ₁)
      (basicTensorInv_isBasicTensor θ₂)
      (IsBasicTensor.add (basicTensorInv_isBasicTensor θ₁) (basicTensorInv_isBasicTensor θ₂)) x)
    simp [hadd]
  map_smul' c θ := by
    ext x z
    have hsmul := (gammaLin_congr_tensor (basicTensorInv_smul c θ)
      (basicTensorInv_isBasicTensor (c • θ))
      (IsBasicTensor.smul (basicTensorInv_isBasicTensor θ)) x).trans
      (gammaLin_smul_tensor c (basicTensorInv_isBasicTensor θ)
        (IsBasicTensor.smul (basicTensorInv_isBasicTensor θ)) x)
    simp [hsmul]

private lemma mem_range_basicTensorToFun {d₁ d₂ : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) {B : Tensor4 d₁ d₂} (hB : IsBasicTensor B) :
    (fun x ↦ xiEmbed m₂Star S₂Star (gammaLin B hB x)) ∈
      LinearMap.range (basicTensorToFun d₁ m₂Star S₂Star) := by
  refine ⟨fun pq idx₂ ↦ B pq.1 pq.2 idx₂.1.1 idx₂.1.2, ?_⟩
  ext x z
  have heq := gammaLin_congr_tensor (basicTensorInv_of_isBasicTensor hB)
    (basicTensorInv_isBasicTensor _) hB x
  simp [basicTensorToFun, heq]

private lemma basicTensorToFun_eq_gammaLin {d₁ d₂ : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) {g : XiSpace d₁ →
      EuclideanSpace ℝ (Fin d₂ ⊕ (Fin d₂ × Fin d₂))}
    (hg : g ∈ LinearMap.range (basicTensorToFun d₁ m₂Star S₂Star)) :
    ∃ B : Tensor4 d₁ d₂, ∃ hB : IsBasicTensor B,
      g = fun x ↦ xiEmbed m₂Star S₂Star (gammaLin B hB x) := by
  obtain ⟨θ, rfl⟩ := hg
  exact ⟨basicTensorInv θ, basicTensorInv_isBasicTensor θ, rfl⟩

private lemma finrank_map_basicTensor_le {d₁ d₂ n : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (m₂Star : EuclideanSpace ℝ (Fin d₂)) (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ)
    (X : Fin n → XiSpace d₁) :
    Module.finrank ℝ (Submodule.map (hilbertEvalLinear X)
      (LinearMap.range (basicTensorToFun d₁ m₂Star S₂Star))) ≤ 4 * d₁ ^ 2 * d₂ ^ 2 := by
  let V := Fin d₁ × Fin (d₁ + 1) → freeAugIdx d₂ → ℝ
  let T := (hilbertEvalLinear X).comp (basicTensorToFun d₁ m₂Star S₂Star)
  have hfin_V : Module.finrank ℝ V = d₁ * (d₁ + 1) * (d₂ * (d₂ + 3) / 2) := by
    dsimp only [V]; rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_fintype_fun_eq_card, card_freeAugIdx, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_assoc]
  have hd₁_two : d₁ + 1 ≤ 2 * d₁ := by omega
  have hd₂_four : d₂ + 3 ≤ 4 * d₂ := by omega
  have hnum : d₁ * (d₁ + 1) * (d₂ * (d₂ + 3)) ≤ 8 * d₁ ^ 2 * d₂ ^ 2 := by
    calc d₁ * (d₁ + 1) * (d₂ * (d₂ + 3))
        ≤ d₁ * (2 * d₁) * (d₂ * (4 * d₂)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left d₁ hd₁_two) (Nat.mul_le_mul_left d₂ hd₂_four)
      _ = 8 * d₁ ^ 2 * d₂ ^ 2 := by ring
  have hdiv_le : d₁ * (d₁ + 1) * (d₂ * (d₂ + 3) / 2) ≤ d₁ * (d₁ + 1) * (d₂ * (d₂ + 3)) / 2 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (by
      calc d₁ * (d₁ + 1) * (d₂ * (d₂ + 3) / 2) * 2
          = d₁ * (d₁ + 1) * ((d₂ * (d₂ + 3) / 2) * 2) := by ring
        _ ≤ d₁ * (d₁ + 1) * (d₂ * (d₂ + 3)) :=
          Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ 2))
  rw [← LinearMap.range_comp]
  exact (LinearMap.finrank_range_le T).trans
    (hfin_V.le.trans (hdiv_le.trans (Nat.div_le_of_le_mul (by linarith))))

private lemma basic_subspace_domination {𝒳 𝒴 Ω : Type*} [NormedAddCommGroup 𝒴]
    [InnerProductSpace ℝ 𝒴] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (n : ℕ) (hn : 1 ≤ n)
    (x : Fin n → 𝒳) (W : Submodule ℝ (𝒳 → 𝒴))
    [FiniteDimensional ℝ (Submodule.map (hilbertEvalLinear x) W)]
    (g₀ : 𝒳 → 𝒴) (ε Y : Fin n → Ω → 𝒴) (gHat : Ω → 𝒳 → 𝒴)
    (hε_meas : ∀ i, Measurable (ε i)) (hε_indep : iIndepFun ε μ)
    (hε_mean : ∀ i (v : 𝒴), ∫ ω, ⟪ε i ω, v⟫ ∂μ = 0)
    (hε_int : ∀ i, Integrable (fun ω ↦ ‖ε i ω‖ ^ 2) μ)
    (hε_var : ∀ i, ∫ ω, ‖ε i ω‖ ^ 2 ∂μ ≤ 1) (hY : ∀ i ω, Y i ω = g₀ (x i) + ε i ω)
    (hgHat : ∀ ω, gHat ω ∈ W ∧ ∀ g ∈ W,
      hilbertLsqRisk x (fun i ↦ Y i ω) (gHat ω) ≤ hilbertLsqRisk x (fun i ↦ Y i ω) g)
    (hg₀ : g₀ ∈ W) :
    ∃ Z : Ω → ℝ, (∀ ω, hilbertEmpNorm x (gHat ω - g₀) ^ 2 ≤ Z ω ∧ 0 ≤ Z ω) ∧ Integrable Z μ ∧
      ∫ ω, Z ω ∂μ ≤
        4 * (Module.finrank ℝ (Submodule.map (hilbertEvalLinear x) W) : ℝ) / (n : ℝ) := by
  let E := PiLp 2 (fun _ : Fin n ↦ 𝒴)
  let W_n : Submodule ℝ E := Submodule.map (hilbertEvalLinear x) W
  let b := stdOrthonormalBasis ℝ W_n
  let η : Ω → E := fun ω ↦ WithLp.toLp 2 (fun i ↦ (Real.sqrt (n : ℝ))⁻¹ • ε i ω)
  let Z : Ω → ℝ := fun ω ↦ 4 * ∑ j : Fin (Module.finrank ℝ W_n), ⟪η ω, (b j : E)⟫ ^ 2
  have hpt : ∀ ω, hilbertEmpNorm x (gHat ω - g₀) ^ 2 ≤ Z ω ∧ 0 ≤ Z ω := fun ω ↦ by
    let v := hilbertEvalLinear x (gHat ω - g₀)
    have hv_mem : v ∈ W_n := Submodule.mem_map_of_mem (W.sub_mem (hgHat ω).1 hg₀)
    have hnorm_sub : ‖η ω - v‖ ^ 2 = hilbertLsqRisk x (fun i ↦ Y i ω) (gHat ω) := by
      rw [PiLp.norm_sq_eq_of_L2, hilbertLsqRisk_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [η, v]
      rw [PiLp.sub_apply, hilbertEvalLinear_apply]
      simp only [Pi.sub_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), hY i ω,
        show g₀ (x i) + ε i ω - gHat ω (x i) = ε i ω - (gHat ω (x i) - g₀ (x i)) by abel]
    have hnorm_zero : ‖η ω‖ ^ 2 = hilbertLsqRisk x (fun i ↦ Y i ω) g₀ := by
      rw [PiLp.norm_sq_eq_of_L2, hilbertLsqRisk_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [η]
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg n), hY i ω, add_sub_cancel_left]
    have hle_sq : ‖v‖ ^ 2 ≤ 2 * ⟪η ω, v⟫ := by
      have hle : ‖η ω - v‖ ^ 2 ≤ ‖η ω‖ ^ 2 := by
        rw [hnorm_sub, hnorm_zero]; exact (hgHat ω).2 g₀ hg₀
      rw [norm_sub_sq_real] at hle; linarith
    let vW : W_n := ⟨v, hv_mem⟩
    have hv_repr : v = ∑ j : Fin (Module.finrank ℝ W_n), ⟪b j, vW⟫ • (b j : E) := by
      simpa [vW] using (congrArg Subtype.val (b.sum_repr' vW)).symm
    have hcs :
        ⟪η ω, v⟫ ^ 2 ≤ ‖v‖ ^ 2 * ∑ j : Fin (Module.finrank ℝ W_n), ⟪η ω, (b j : E)⟫ ^ 2 := by
      have hinner_eq :
          ⟪η ω, v⟫ = ∑ j : Fin (Module.finrank ℝ W_n), ⟪b j, vW⟫ * ⟪η ω, (b j : E)⟫ := by
        rw [hv_repr, inner_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right]
      have hparseval : ∑ j : Fin (Module.finrank ℝ W_n), ⟪b j, vW⟫ ^ 2 = ‖v‖ ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs, vW] using b.sum_sq_norm_inner_right vW
      rw [hinner_eq, ← hparseval]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hbd : ‖v‖ ^ 2 ≤ Z ω := by
      by_cases hv0 : ‖v‖ = 0
      · rw [hv0, zero_pow two_ne_zero]
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      · have hsq : (‖v‖ ^ 2) ^ 2 ≤ (2 * ⟪η ω, v⟫) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hle_sq 2
        have hmul : ‖v‖ ^ 2 * ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 * Z ω := by dsimp only [Z]; nlinarith
        exact le_of_mul_le_mul_left hmul (sq_pos_of_ne_zero hv0)
    rw [norm_hilbertEvalLinear] at hbd
    exact ⟨hbd, mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩
  have hterm : ∀ j : Fin (Module.finrank ℝ W_n),
      Integrable (fun ω ↦ ⟪η ω, (b j : E)⟫ ^ 2) μ ∧
        ∫ ω, ⟪η ω, (b j : E)⟫ ^ 2 ∂μ ≤ 1 / (n : ℝ) := fun j ↦ by
    let u : E := (b j : E)
    let X : Fin n → Ω → ℝ := fun i ω ↦ ⟪ε i ω, u.ofLp i⟫
    have hX_meas : ∀ i, Measurable (X i) := fun i ↦
      (continuous_id.inner continuous_const).measurable.comp (hε_meas i)
    have hX_indep : iIndepFun X μ := hε_indep.comp (fun i y ↦ ⟪y, u.ofLp i⟫)
      fun _ ↦ (continuous_id.inner continuous_const).measurable
    have hX_pt : ∀ i ω, (X i ω) ^ 2 ≤ ‖ε i ω‖ ^ 2 * ‖u.ofLp i‖ ^ 2 := fun i ω ↦ by
      rw [← sq_abs (X i ω)]
      exact (pow_le_pow_left₀ (abs_nonneg _)
        (abs_real_inner_le_norm (ε i ω) (u.ofLp i)) 2).trans_eq (mul_pow _ _ _)
    have hX_sq_int : ∀ i, Integrable (fun ω ↦ (X i ω) ^ 2) μ := fun i ↦
      ((hε_int i).mul_const (‖u.ofLp i‖ ^ 2)).mono'
        ((hX_meas i).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hX_pt i ω)
    have hX_memLp : ∀ i, MemLp (X i) 2 μ := fun i ↦
      (memLp_two_iff_integrable_sq (hX_meas i).aestronglyMeasurable).mpr (hX_sq_int i)
    let S : Ω → ℝ := fun ω ↦ ∑ i : Fin n, X i ω
    let Ys : Ω → ℝ := fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * S ω
    have hY_eq : (fun ω ↦ ⟪η ω, u⟫) = Ys := by
      ext ω; rw [PiLp.inner_apply]; simp only [η, real_inner_smul_left, ← Finset.mul_sum, Ys, S, X]
    have hS_eq : S = ∑ i : Fin n, X i := by ext ω; simp [S]
    have hS_memLp : MemLp S 2 μ := by
      rw [hS_eq]
      exact Finset.sum_induction X (fun f ↦ MemLp f 2 μ) (fun _ _ ha hb ↦ ha.add hb)
        MeasureTheory.MemLp.zero fun i _ ↦ hX_memLp i
    have hY_memLp : MemLp Ys 2 μ := hS_memLp.const_smul (Real.sqrt (n : ℝ))⁻¹
    have hY_sq_int : Integrable (fun ω ↦ (Ys ω) ^ 2) μ :=
      (memLp_two_iff_integrable_sq hY_memLp.aestronglyMeasurable).mp hY_memLp
    have hY_mean : ∫ ω, Ys ω ∂μ = 0 := by
      dsimp only [Ys, S]
      rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hX_memLp i).integrable one_le_two]
      simp [X, hε_mean]
    have hX_var_le : ∀ i, Var[X i; μ] ≤ ‖u.ofLp i‖ ^ 2 := fun i ↦ by
      rw [variance_eq_sub (hX_memLp i), show ∫ ω, X i ω ∂μ = 0 from hε_mean i (u.ofLp i)]
      simp only [Pi.pow_apply, zero_pow two_ne_zero, sub_zero]
      calc ∫ ω, X i ω ^ 2 ∂μ ≤ ∫ ω, ‖ε i ω‖ ^ 2 * ‖u.ofLp i‖ ^ 2 ∂μ :=
            integral_mono (hX_sq_int i) ((hε_int i).mul_const _) (hX_pt i)
        _ = (∫ ω, ‖ε i ω‖ ^ 2 ∂μ) * ‖u.ofLp i‖ ^ 2 := integral_mul_const _ _
        _ ≤ 1 * ‖u.ofLp i‖ ^ 2 := mul_le_mul_of_nonneg_right (hε_var i) (sq_nonneg _)
        _ = ‖u.ofLp i‖ ^ 2 := one_mul _
    have hnorm : ‖u‖ = 1 := by change ‖b j‖ = 1; exact b.orthonormal.1 j
    have hY_sq_le : ∫ ω, (Ys ω) ^ 2 ∂μ ≤ 1 / (n : ℝ) := by
      have hvar_eq : Var[Ys; μ] = ∫ ω, (Ys ω) ^ 2 ∂μ := by
        rw [variance_eq_sub hY_memLp]; simp [hY_mean]
      rw [← hvar_eq]
      change Var[fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * S ω; μ] ≤ _
      rw [variance_const_mul, hS_eq,
        IndepFun.variance_sum (fun i _ ↦ hX_memLp i) (fun i _ j _ hij ↦ hX_indep.indepFun hij),
        inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, Var[X i; μ]
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖u.ofLp i‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hX_var_le i) (by positivity)
        _ = (n : ℝ)⁻¹ * ‖u‖ ^ 2 := by rw [← PiLp.norm_sq_eq_of_L2]
        _ = 1 / (n : ℝ) := by rw [hnorm, one_pow, mul_one, one_div]
    have hY_sq_eq : (fun ω ↦ ⟪η ω, u⟫ ^ 2) = fun ω ↦ (Ys ω) ^ 2 := by
      ext ω; exact congrArg (· ^ 2) (congrFun hY_eq ω)
    exact ⟨hY_sq_eq ▸ hY_sq_int, hY_sq_eq ▸ hY_sq_le⟩
  have hZ_int : Integrable Z μ :=
    (integrable_finsetSum Finset.univ fun j _ ↦ (hterm j).1).const_mul 4
  have hZ_le : ∫ ω, Z ω ∂μ ≤ 4 * (Module.finrank ℝ W_n : ℝ) / (n : ℝ) := by
    dsimp only [Z]
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (hterm j).1]
    calc 4 * ∑ j : Fin (Module.finrank ℝ W_n), ∫ ω, ⟪η ω, (b j : E)⟫ ^ 2 ∂μ
        ≤ 4 * ∑ _j : Fin (Module.finrank ℝ W_n), 1 / (n : ℝ) := by
          gcongr with j _; exact (hterm j).2
      _ = 4 * (Module.finrank ℝ W_n : ℝ) / (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact ⟨Z, hpt, hZ_int, hZ_le⟩

private lemma basic_risk_domination {d₁ d₂ n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hn : 1 ≤ n) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (m₁Star : EuclideanSpace ℝ (Fin d₁)) (S₁Star : Matrix (Fin d₁) (Fin d₁) ℝ)
    (m₂Star : EuclideanSpace ℝ (Fin d₂)) {S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hS₂ : S₂Star.PosDef) (ms : Fin n → EuclideanSpace ℝ (Fin d₁))
    (Ss : Fin n → Matrix (Fin d₁) (Fin d₁) ℝ) (X : Fin n → XiSpace d₁)
    (hX : ∀ i, X i = gaussianLogMap m₁Star S₁Star (ms i) (Ss i)) (B₀ : Tensor4 d₁ d₂)
    (hB₀ : IsBasicTensor B₀) (hlog₀ : ∀ i, IsInGaussianLogRange (gammaLin B₀ hB₀ (X i)))
    (E Y : Fin n → Ω → XiSpace d₂) (Btilde : Ω → Tensor4 d₁ d₂)
    (hBtilde : ∀ ω, IsBasicTensor (Btilde ω))
    (hE_meas : ∀ i, Measurable (fun ω ↦ vechStar (xiToAugMat (E i ω))))
    (hE_indep : iIndepFun (fun i ω ↦ vechStar (xiToAugMat (E i ω))) μ)
    (hE_mean : ∀ i (A : XiSpace d₂), ∫ ω, xiInner m₂Star S₂Star (E i ω) A ∂μ = 0)
    (hE_int : ∀ i, Integrable (fun ω ↦ xiNormSq m₂Star S₂Star (E i ω)) μ)
    (hE_trace : ∀ i, ∫ ω, xiNormSq m₂Star S₂Star (E i ω) ∂μ ≤ 1)
    (hY : ∀ i ω, Y i ω = gammaLin B₀ hB₀ (X i) + E i ω)
    (hBtilde_opt : ∀ ω B (hB : IsBasicTensor B),
      lsqObjective m₂Star S₂Star X (fun i ↦ Y i ω) (Btilde ω) (hBtilde ω) ≤
        lsqObjective m₂Star S₂Star X (fun i ↦ Y i ω) B hB)
    (hlog_tilde : ∀ ω i, IsInGaussianLogRange (gammaLin (Btilde ω) (hBtilde ω) (X i))) :
    ∃ Z : Ω → ℝ, (∀ ω, inSampleWassersteinRisk m₁Star S₁Star m₂Star S₂Star (Btilde ω)
        (hBtilde ω) B₀ hB₀ ms Ss ^ 2 ≤ Z ω ∧ 0 ≤ Z ω) ∧ Integrable Z μ ∧
      ∫ ω, Z ω ∂μ ≤ 16 * (d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2 / (n : ℝ) := by
  let W := LinearMap.range (basicTensorToFun d₁ m₂Star S₂Star)
  have _ : Module.Finite ℝ W := Module.Finite.range (basicTensorToFun d₁ m₂Star S₂Star)
  have _ : FiniteDimensional ℝ (Submodule.map (hilbertEvalLinear X) W) :=
    Module.Finite.map W (hilbertEvalLinear X)
  let ε : Fin n → Ω → EuclideanSpace ℝ (Fin d₂ ⊕ (Fin d₂ × Fin d₂)) :=
    fun i ω ↦ xiEmbed m₂Star S₂Star (E i ω)
  let Y_vec : Fin n → Ω → EuclideanSpace ℝ (Fin d₂ ⊕ (Fin d₂ × Fin d₂)) :=
    fun i ω ↦ xiEmbed m₂Star S₂Star (Y i ω)
  let g₀ : XiSpace d₁ → EuclideanSpace ℝ (Fin d₂ ⊕ (Fin d₂ × Fin d₂)) :=
    fun x ↦ xiEmbed m₂Star S₂Star (gammaLin B₀ hB₀ x)
  let gHat : Ω → XiSpace d₁ → EuclideanSpace ℝ (Fin d₂ ⊕ (Fin d₂ × Fin d₂)) :=
    fun ω x ↦ xiEmbed m₂Star S₂Star (gammaLin (Btilde ω) (hBtilde ω) x)
  obtain ⟨Z, hpt, hZ_int, hZ_le⟩ := basic_subspace_domination n hn X W g₀ ε Y_vec gHat
    (fun i ↦ measurable_xiEmbed_comp m₂Star S₂Star (hE_meas i))
    (iIndepFun_xiEmbed_comp m₂Star S₂Star hE_indep)
    (fun i v ↦ integral_inner_xiEmbed_eq_zero m₂Star hS₂.posSemidef (hE_mean i) v)
    (fun i ↦ by
      simpa only [ε, norm_sq_xiEmbed_eq_xiNormSq m₂Star hS₂.posSemidef] using hE_int i)
    (fun i ↦ by
      simpa only [ε, norm_sq_xiEmbed_eq_xiNormSq m₂Star hS₂.posSemidef] using hE_trace i)
    (fun i ω ↦ by simp only [Y_vec, g₀, ε, hY i ω, map_add])
    (fun ω ↦ ⟨mem_range_basicTensorToFun m₂Star S₂Star (hBtilde ω), fun g hg ↦ by
      obtain ⟨B, hB, rfl⟩ := basicTensorToFun_eq_gammaLin m₂Star S₂Star hg
      rw [hilbertLsqRisk_xiEmbed_eq m₂Star hS₂.posSemidef,
        hilbertLsqRisk_xiEmbed_eq m₂Star hS₂.posSemidef]
      exact mul_le_mul_of_nonneg_left (hBtilde_opt ω B hB) (inv_nonneg.mpr (Nat.cast_nonneg n))⟩)
    (mem_range_basicTensorToFun m₂Star S₂Star hB₀)
  have hfin : (Module.finrank ℝ (Submodule.map (hilbertEvalLinear X) W) : ℝ) ≤
      4 * (d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2 := by
    exact_mod_cast finrank_map_basicTensor_le hd₁ hd₂ m₂Star S₂Star X
  refine ⟨Z, fun ω ↦ ?_, hZ_int, hZ_le.trans (div_le_div_of_nonneg_right (by linarith)
    (Nat.cast_nonneg n))⟩
  have hrisk := inSampleWassersteinRisk_le_hilbertEmpNorm m₁Star S₁Star m₂Star hS₂
    (Btilde ω) (hBtilde ω) B₀ hB₀ ms Ss X hX (hlog_tilde ω) hlog₀
  have hnonneg : 0 ≤ inSampleWassersteinRisk m₁Star S₁Star m₂Star S₂Star
      (Btilde ω) (hBtilde ω) B₀ hB₀ ms Ss := by
    rw [inSampleWassersteinRisk_def]
    exact Real.sqrt_nonneg _
  exact ⟨(pow_le_pow_left₀ hnonneg hrisk 2).trans (hpt ω).1, (hpt ω).2⟩

/-- **Theorem 1, Second-Moment Bound** (`draft_arXiv.tex:823-832`): under independent
mean-zero error matrices with trace bound $\mathbb{E}[\|E_i\|^2] \le 1$, any measurable empirical
least-squares estimator $\tilde{\mathbb{B}} \in \mathcal{B}$ with predictions in
$\varphi_{\nu_{2\oplus}}\mathcal{G}(\mathbb{R}^{d_2})$ satisfies
$\mathbb{E}[\mathcal{R}_n^2] \le 16 d_1^2 d_2^2 / n$. -/
theorem thm_conv_rate_basic_moment_le {d₁ d₂ n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hn : 1 ≤ n) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (m₁Star : EuclideanSpace ℝ (Fin d₁)) (S₁Star : Matrix (Fin d₁) (Fin d₁) ℝ)
    (m₂Star : EuclideanSpace ℝ (Fin d₂)) {S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hS₂ : S₂Star.PosDef) (ms : Fin n → EuclideanSpace ℝ (Fin d₁))
    (Ss : Fin n → Matrix (Fin d₁) (Fin d₁) ℝ) (X : Fin n → XiSpace d₁)
    (hX : ∀ i, X i = gaussianLogMap m₁Star S₁Star (ms i) (Ss i)) (B₀ : Tensor4 d₁ d₂)
    (hB₀ : IsBasicTensor B₀) (hlog₀ : ∀ i, IsInGaussianLogRange (gammaLin B₀ hB₀ (X i)))
    (E Y : Fin n → Ω → XiSpace d₂) (Btilde : Ω → Tensor4 d₁ d₂)
    (hBtilde : ∀ ω, IsBasicTensor (Btilde ω))
    (hE_meas : ∀ i, Measurable (fun ω ↦ vechStar (xiToAugMat (E i ω))))
    (hE_indep : iIndepFun (fun i ω ↦ vechStar (xiToAugMat (E i ω))) μ)
    (hE_mean : ∀ i (A : XiSpace d₂), ∫ ω, xiInner m₂Star S₂Star (E i ω) A ∂μ = 0)
    (hE_int : ∀ i, Integrable (fun ω ↦ xiNormSq m₂Star S₂Star (E i ω)) μ)
    (hE_trace : ∀ i, ∫ ω, xiNormSq m₂Star S₂Star (E i ω) ∂μ ≤ 1)
    (hY : ∀ i ω, Y i ω = gammaLin B₀ hB₀ (X i) + E i ω)
    (hBtilde_opt : ∀ ω B (hB : IsBasicTensor B),
      lsqObjective m₂Star S₂Star X (fun i ↦ Y i ω) (Btilde ω) (hBtilde ω) ≤
        lsqObjective m₂Star S₂Star X (fun i ↦ Y i ω) B hB)
    (hlog_tilde : ∀ ω i, IsInGaussianLogRange (gammaLin (Btilde ω) (hBtilde ω) (X i)))
    (hR_meas : AEStronglyMeasurable (fun ω ↦
      inSampleWassersteinRisk m₁Star S₁Star m₂Star S₂Star (Btilde ω) (hBtilde ω)
        B₀ hB₀ ms Ss) μ) :
    ∫ ω, inSampleWassersteinRisk m₁Star S₁Star m₂Star S₂Star (Btilde ω) (hBtilde ω)
        B₀ hB₀ ms Ss ^ 2 ∂μ ≤
      16 * (d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2 / (n : ℝ) := by
  obtain ⟨Z, hpt, hZ_int, hZ_bd⟩ := basic_risk_domination hn hd₁ hd₂ m₁Star S₁Star m₂Star hS₂ ms
    Ss X hX B₀ hB₀ hlog₀ E Y Btilde hBtilde hE_meas hE_indep hE_mean hE_int hE_trace hY
    hBtilde_opt hlog_tilde
  have hR_int : Integrable (fun ω ↦ inSampleWassersteinRisk m₁Star S₁Star m₂Star S₂Star
      (Btilde ω) (hBtilde ω) B₀ hB₀ ms Ss ^ 2) μ :=
    hZ_int.mono' (hR_meas.pow 2) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact (hpt ω).1)
  exact (integral_mono hR_int hZ_int fun ω ↦ (hpt ω).1).trans hZ_bd

/-- **Theorem 1, Non-Asymptotic Tail Bound** (`draft_arXiv.tex:823-832`): without requiring
measurability of the empirical minimizer `Btilde`, for every `M > 0`,
`μ.real {ω | M * ((d₁ * d₂ : ℝ) / √(n : ℝ)) < R_n ω} ≤ 16 / M ^ 2`. -/
theorem thm_conv_rate_basic_tail_le {d₁ d₂ n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hn : 1 ≤ n) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    {M : ℝ} (hM : 0 < M) (m₁Star : EuclideanSpace ℝ (Fin d₁))
    (S₁Star : Matrix (Fin d₁) (Fin d₁) ℝ) (m₂Star : EuclideanSpace ℝ (Fin d₂))
    {S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ} (hS₂ : S₂Star.PosDef)
    (ms : Fin n → EuclideanSpace ℝ (Fin d₁)) (Ss : Fin n → Matrix (Fin d₁) (Fin d₁) ℝ)
    (X : Fin n → XiSpace d₁) (hX : ∀ i, X i = gaussianLogMap m₁Star S₁Star (ms i) (Ss i))
    (B₀ : Tensor4 d₁ d₂) (hB₀ : IsBasicTensor B₀)
    (hlog₀ : ∀ i, IsInGaussianLogRange (gammaLin B₀ hB₀ (X i)))
    (E Y : Fin n → Ω → XiSpace d₂) (Btilde : Ω → Tensor4 d₁ d₂)
    (hBtilde : ∀ ω, IsBasicTensor (Btilde ω))
    (hE_meas : ∀ i, Measurable (fun ω ↦ vechStar (xiToAugMat (E i ω))))
    (hE_indep : iIndepFun (fun i ω ↦ vechStar (xiToAugMat (E i ω))) μ)
    (hE_mean : ∀ i (A : XiSpace d₂), ∫ ω, xiInner m₂Star S₂Star (E i ω) A ∂μ = 0)
    (hE_int : ∀ i, Integrable (fun ω ↦ xiNormSq m₂Star S₂Star (E i ω)) μ)
    (hE_trace : ∀ i, ∫ ω, xiNormSq m₂Star S₂Star (E i ω) ∂μ ≤ 1)
    (hY : ∀ i ω, Y i ω = gammaLin B₀ hB₀ (X i) + E i ω)
    (hBtilde_opt : ∀ ω B (hB : IsBasicTensor B),
      lsqObjective m₂Star S₂Star X (fun i ↦ Y i ω) (Btilde ω) (hBtilde ω) ≤
        lsqObjective m₂Star S₂Star X (fun i ↦ Y i ω) B hB)
    (hlog_tilde : ∀ ω i, IsInGaussianLogRange (gammaLin (Btilde ω) (hBtilde ω) (X i))) :
    μ.real {ω | M * ((d₁ * d₂ : ℝ) / Real.sqrt (n : ℝ)) <
        inSampleWassersteinRisk m₁Star S₁Star m₂Star S₂Star (Btilde ω) (hBtilde ω) B₀ hB₀ ms Ss} ≤
      16 / M ^ 2 := by
  obtain ⟨Z, hpt, hZ_int, hZ_bd⟩ := basic_risk_domination hn hd₁ hd₂ m₁Star S₁Star m₂Star hS₂ ms
    Ss X hX B₀ hB₀ hlog₀ E Y Btilde hBtilde hE_meas hE_indep hE_mean hE_int hE_trace hY
    hBtilde_opt hlog_tilde
  let t : ℝ := M ^ 2 * ((d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2 / (n : ℝ))
  have hsub : {ω | M * ((d₁ * d₂ : ℝ) / Real.sqrt (n : ℝ)) <
      inSampleWassersteinRisk m₁Star S₁Star m₂Star S₂Star (Btilde ω) (hBtilde ω) B₀ hB₀ ms Ss} ⊆
      {ω | t ≤ Z ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsq1 : (M * ((d₁ * d₂ : ℝ) / Real.sqrt (n : ℝ))) ^ 2 <
        inSampleWassersteinRisk m₁Star S₁Star m₂Star S₂Star (Btilde ω) (hBtilde ω)
          B₀ hB₀ ms Ss ^ 2 :=
      pow_lt_pow_left₀ hω (by positivity) (by norm_num)
    have hteq : (M * ((d₁ * d₂ : ℝ) / Real.sqrt (n : ℝ))) ^ 2 = t := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact (hteq ▸ hsq1.le).trans (hpt ω).1
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ (hpt ω).2) hZ_int t
  have hmeas_le : μ.real {ω | t ≤ Z ω} ≤ 16 / M ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hM)]
    have hd12 : (0 : ℝ) < (d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2 / (n : ℝ) := by positivity
    have hmul : t * μ.real {ω | t ≤ Z ω} ≤ 16 * (d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2 / (n : ℝ) :=
      hmarkov.trans hZ_bd
    have hmul' : (M ^ 2 * μ.real {ω | t ≤ Z ω}) * ((d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2 / (n : ℝ)) ≤
        16 * ((d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2 / (n : ℝ)) := by
      linarith [show t * μ.real {ω | t ≤ Z ω} =
        (M ^ 2 * μ.real {ω | t ≤ Z ω}) * ((d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2 / (n : ℝ)) by
          dsimp only [t]; ring,
        show 16 * (d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2 / (n : ℝ) =
          16 * ((d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2 / (n : ℝ)) by ring]
    rw [mul_comm (M ^ 2)] at hmul'
    exact le_of_mul_le_mul_right hmul' hd12
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans hmeas_le

/-- **Theorem 1, Uniform Rate** (`draft_arXiv.tex:823-832`): uniformly over any parameter
family `ι`, `inSampleWassersteinRisk` is `O_P(d₁ * d₂ / √n)` without measurability assumptions
on `Btilde` and without Gaussianity on `E`. -/
theorem thm_conv_rate_basic_uniform {ι : Type*} {Ω : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (d₁ d₂ n : ι → ℕ) (hn : ∀ k, 1 ≤ n k) (hd₁ : ∀ k, 1 ≤ d₁ k) (hd₂ : ∀ k, 1 ≤ d₂ k)
    (m₁Star : ∀ k, EuclideanSpace ℝ (Fin (d₁ k)))
    (S₁Star : ∀ k, Matrix (Fin (d₁ k)) (Fin (d₁ k)) ℝ)
    (m₂Star : ∀ k, EuclideanSpace ℝ (Fin (d₂ k)))
    (S₂Star : ∀ k, Matrix (Fin (d₂ k)) (Fin (d₂ k)) ℝ) (hS₂ : ∀ k, (S₂Star k).PosDef)
    (ms : ∀ k, Fin (n k) → EuclideanSpace ℝ (Fin (d₁ k)))
    (Ss : ∀ k, Fin (n k) → Matrix (Fin (d₁ k)) (Fin (d₁ k)) ℝ)
    (X : ∀ k, Fin (n k) → XiSpace (d₁ k))
    (hX : ∀ k i, X k i = gaussianLogMap (m₁Star k) (S₁Star k) (ms k i) (Ss k i))
    (B₀ : ∀ k, Tensor4 (d₁ k) (d₂ k)) (hB₀ : ∀ k, IsBasicTensor (B₀ k))
    (hlog₀ : ∀ k i, IsInGaussianLogRange (gammaLin (B₀ k) (hB₀ k) (X k i)))
    (E Y : ∀ k, Fin (n k) → Ω k → XiSpace (d₂ k))
    (Btilde : ∀ k, Ω k → Tensor4 (d₁ k) (d₂ k)) (hBtilde : ∀ k ω, IsBasicTensor (Btilde k ω))
    (hE_meas : ∀ k i, Measurable (fun ω ↦ vechStar (xiToAugMat (E k i ω))))
    (hE_indep : ∀ k, iIndepFun (fun i ω ↦ vechStar (xiToAugMat (E k i ω))) (μ k))
    (hE_mean : ∀ k i (A : XiSpace (d₂ k)),
      ∫ ω, xiInner (m₂Star k) (S₂Star k) (E k i ω) A ∂(μ k) = 0)
    (hE_int : ∀ k i,
      Integrable (fun ω ↦ xiNormSq (m₂Star k) (S₂Star k) (E k i ω)) (μ k))
    (hE_trace : ∀ k i, ∫ ω, xiNormSq (m₂Star k) (S₂Star k) (E k i ω) ∂(μ k) ≤ 1)
    (hY : ∀ k i ω, Y k i ω = gammaLin (B₀ k) (hB₀ k) (X k i) + E k i ω)
    (hBtilde_opt : ∀ k ω B (hB : IsBasicTensor B),
      lsqObjective (m₂Star k) (S₂Star k) (X k) (fun i ↦ Y k i ω) (Btilde k ω) (hBtilde k ω) ≤
        lsqObjective (m₂Star k) (S₂Star k) (X k) (fun i ↦ Y k i ω) B hB)
    (hlog_tilde : ∀ k ω i,
      IsInGaussianLogRange (gammaLin (Btilde k ω) (hBtilde k ω) (X k i))) :
    IsBigOInProbability μ
      (fun k ω ↦ inSampleWassersteinRisk (m₁Star k) (S₁Star k) (m₂Star k) (S₂Star k)
        (Btilde k ω) (hBtilde k ω) (B₀ k) (hB₀ k) (ms k) (Ss k))
      (fun k ↦ (d₁ k * d₂ k : ℝ) / Real.sqrt (n k : ℝ)) := by
  let W : ∀ k, Submodule ℝ (XiSpace (d₁ k) →
      EuclideanSpace ℝ (Fin (d₂ k) ⊕ (Fin (d₂ k) × Fin (d₂ k)))) :=
    fun k ↦ LinearMap.range (basicTensorToFun (d₁ k) (m₂Star k) (S₂Star k))
  have _ : ∀ k, Module.Finite ℝ (W k) :=
    fun k ↦ Module.Finite.range (basicTensorToFun (d₁ k) (m₂Star k) (S₂Star k))
  have _ : ∀ k, FiniteDimensional ℝ (Submodule.map (hilbertEvalLinear (X k)) (W k)) :=
    fun k ↦ Module.Finite.map (W k) (hilbertEvalLinear (X k))
  let ε : ∀ k, Fin (n k) → Ω k → EuclideanSpace ℝ (Fin (d₂ k) ⊕ (Fin (d₂ k) × Fin (d₂ k))) :=
    fun k i ω ↦ xiEmbed (m₂Star k) (S₂Star k) (E k i ω)
  let Y_vec : ∀ k, Fin (n k) → Ω k →
      EuclideanSpace ℝ (Fin (d₂ k) ⊕ (Fin (d₂ k) × Fin (d₂ k))) :=
    fun k i ω ↦ xiEmbed (m₂Star k) (S₂Star k) (Y k i ω)
  let g₀ : ∀ k, XiSpace (d₁ k) → EuclideanSpace ℝ (Fin (d₂ k) ⊕ (Fin (d₂ k) × Fin (d₂ k))) :=
    fun k x ↦ xiEmbed (m₂Star k) (S₂Star k) (gammaLin (B₀ k) (hB₀ k) x)
  let gHat : ∀ k, Ω k → XiSpace (d₁ k) →
      EuclideanSpace ℝ (Fin (d₂ k) ⊕ (Fin (d₂ k) × Fin (d₂ k))) :=
    fun k ω x ↦ xiEmbed (m₂Star k) (S₂Star k) (gammaLin (Btilde k ω) (hBtilde k ω) x)
  have hHilb := pred_error_hilbert_submodule_isBigOInProbability (σ := 1) μ n hn X W g₀
    (fun k ↦ mem_range_basicTensorToFun (m₂Star k) (S₂Star k) (hB₀ k)) ε Y_vec gHat
    (fun k i ↦ measurable_xiEmbed_comp (m₂Star k) (S₂Star k) (hE_meas k i))
    (fun k ↦ iIndepFun_xiEmbed_comp (m₂Star k) (S₂Star k) (hE_indep k))
    (fun k i v ↦ integral_inner_xiEmbed_eq_zero (m₂Star k) (hS₂ k).posSemidef (hE_mean k i) v)
    (fun k i ↦ by
      simpa only [ε, norm_sq_xiEmbed_eq_xiNormSq (m₂Star k) (hS₂ k).posSemidef] using hE_int k i)
    (fun k i ↦ by
      simpa only [ε, norm_sq_xiEmbed_eq_xiNormSq (m₂Star k) (hS₂ k).posSemidef, one_pow]
        using hE_trace k i)
    (fun k i ω ↦ by simp only [Y_vec, g₀, ε, hY k i ω, map_add])
    (fun k ω ↦ ⟨mem_range_basicTensorToFun (m₂Star k) (S₂Star k) (hBtilde k ω), fun g hg ↦ by
      obtain ⟨B, hB, rfl⟩ := basicTensorToFun_eq_gammaLin (m₂Star k) (S₂Star k) hg
      rw [hilbertLsqRisk_xiEmbed_eq (m₂Star k) (hS₂ k).posSemidef,
        hilbertLsqRisk_xiEmbed_eq (m₂Star k) (hS₂ k).posSemidef]
      exact mul_le_mul_of_nonneg_left (hBtilde_opt k ω B hB)
        (inv_nonneg.mpr (Nat.cast_nonneg (n k)))⟩)
  have hmono : IsBigOInProbability μ (fun k ω ↦ hilbertEmpNorm (X k) (gHat k ω - g₀ k))
      (fun k ↦ (d₁ k * d₂ k : ℝ) / Real.sqrt (n k : ℝ)) := by
    refine hHilb.mono (C := 2) fun k ↦ ?_
    have hfin : (Module.finrank ℝ (Submodule.map (hilbertEvalLinear (X k)) (W k)) : ℝ) ≤
        4 * (d₁ k : ℝ) ^ 2 * (d₂ k : ℝ) ^ 2 := by
      exact_mod_cast finrank_map_basicTensor_le (hd₁ k) (hd₂ k) (m₂Star k) (S₂Star k) (X k)
    have hdiv : (Module.finrank ℝ (Submodule.map (hilbertEvalLinear (X k)) (W k)) : ℝ) /
        (n k : ℝ) ≤ (2 * ((d₁ k * d₂ k : ℝ) / Real.sqrt (n k : ℝ))) ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg (n k))]
      calc (Module.finrank ℝ (Submodule.map (hilbertEvalLinear (X k)) (W k)) : ℝ) / (n k : ℝ)
          ≤ (4 * (d₁ k : ℝ) ^ 2 * (d₂ k : ℝ) ^ 2) / (n k : ℝ) :=
            div_le_div_of_nonneg_right hfin (Nat.cast_nonneg (n k))
        _ = 2 ^ 2 * ((d₁ k : ℝ) ^ 2 * (d₂ k : ℝ) ^ 2 / (n k : ℝ)) := by ring
    have hr := Real.sqrt_le_sqrt hdiv
    rw [Real.sqrt_sq (by positivity)] at hr
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity)]
    exact hr
  intro ε_prob hε_prob
  obtain ⟨M, hM, htail⟩ := (isBigOInProbability_def _ _ _).mp hmono ε_prob hε_prob
  refine ⟨M, hM, fun k ↦ (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top (μ k) _)).trans
    (htail k)⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hrisk_nn : 0 ≤ inSampleWassersteinRisk (m₁Star k) (S₁Star k) (m₂Star k) (S₂Star k)
      (Btilde k ω) (hBtilde k ω) (B₀ k) (hB₀ k) (ms k) (Ss k) := by
    rw [inSampleWassersteinRisk_def]; exact Real.sqrt_nonneg _
  rw [abs_of_nonneg (hilbertEmpNorm_nonneg _ _)]
  rw [abs_of_nonneg (by positivity)] at hω ⊢
  rw [abs_of_nonneg hrisk_nn] at hω
  exact hω.trans_le (inSampleWassersteinRisk_le_hilbertEmpNorm (m₁Star k) (S₁Star k) (m₂Star k)
    (hS₂ k) (Btilde k ω) (hBtilde k ω) (B₀ k) (hB₀ k) (ms k) (Ss k) (X k)
    (hX k) (hlog_tilde k ω) (hlog₀ k))

/-- **Theorem 1, Asymptotic Rate** (`draft_arXiv.tex:823-832`): at fixed dimensions
`d₁, d₂ ≥ 1`, as sample size `n k` grows, `inSampleWassersteinRisk` is `O_P(d₁ * d₂ / √(n k))`. -/
theorem thm_conv_rate_basic {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (n : ℕ → ℕ)
    (hn : ∀ k, 1 ≤ n k) {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (m₁Star : EuclideanSpace ℝ (Fin d₁)) (S₁Star : Matrix (Fin d₁) (Fin d₁) ℝ)
    (m₂Star : EuclideanSpace ℝ (Fin d₂)) {S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hS₂ : S₂Star.PosDef) (ms : ∀ k, Fin (n k) → EuclideanSpace ℝ (Fin d₁))
    (Ss : ∀ k, Fin (n k) → Matrix (Fin d₁) (Fin d₁) ℝ) (X : ∀ k, Fin (n k) → XiSpace d₁)
    (hX : ∀ k i, X k i = gaussianLogMap m₁Star S₁Star (ms k i) (Ss k i))
    (B₀ : Tensor4 d₁ d₂) (hB₀ : IsBasicTensor B₀)
    (hlog₀ : ∀ k i, IsInGaussianLogRange (gammaLin B₀ hB₀ (X k i)))
    (E Y : ∀ k, Fin (n k) → Ω k → XiSpace d₂)
    (Btilde : ∀ k, Ω k → Tensor4 d₁ d₂) (hBtilde : ∀ k ω, IsBasicTensor (Btilde k ω))
    (hE_meas : ∀ k i, Measurable (fun ω ↦ vechStar (xiToAugMat (E k i ω))))
    (hE_indep : ∀ k, iIndepFun (fun i ω ↦ vechStar (xiToAugMat (E k i ω))) (μ k))
    (hE_mean : ∀ k i (A : XiSpace d₂), ∫ ω, xiInner m₂Star S₂Star (E k i ω) A ∂(μ k) = 0)
    (hE_int : ∀ k i, Integrable (fun ω ↦ xiNormSq m₂Star S₂Star (E k i ω)) (μ k))
    (hE_trace : ∀ k i, ∫ ω, xiNormSq m₂Star S₂Star (E k i ω) ∂(μ k) ≤ 1)
    (hY : ∀ k i ω, Y k i ω = gammaLin B₀ hB₀ (X k i) + E k i ω)
    (hBtilde_opt : ∀ k ω B (hB : IsBasicTensor B),
      lsqObjective m₂Star S₂Star (X k) (fun i ↦ Y k i ω) (Btilde k ω) (hBtilde k ω) ≤
        lsqObjective m₂Star S₂Star (X k) (fun i ↦ Y k i ω) B hB)
    (hlog_tilde : ∀ k ω i,
      IsInGaussianLogRange (gammaLin (Btilde k ω) (hBtilde k ω) (X k i))) :
    IsBigOInProbability μ
      (fun k ω ↦ inSampleWassersteinRisk m₁Star S₁Star m₂Star S₂Star
        (Btilde k ω) (hBtilde k ω) B₀ hB₀ (ms k) (Ss k))
      (fun k ↦ (d₁ * d₂ : ℝ) / Real.sqrt (n k : ℝ)) :=
  thm_conv_rate_basic_uniform μ (fun _ ↦ d₁) (fun _ ↦ d₂) n hn (fun _ ↦ hd₁) (fun _ ↦ hd₂)
    (fun _ ↦ m₁Star) (fun _ ↦ S₁Star) (fun _ ↦ m₂Star) (fun _ ↦ S₂Star) (fun _ ↦ hS₂)
    ms Ss X hX (fun _ ↦ B₀) (fun _ ↦ hB₀) hlog₀ E Y Btilde hBtilde hE_meas hE_indep hE_mean
    hE_int hE_trace hY hBtilde_opt hlog_tilde

end BasicModelRate

/-! ### 3. Low-Rank `‖·‖'''` Quartic-Homogeneity Discrepancy Counterexample -/

section QuarticNormDiscrepancy

/-- The factor-space functional `‖(vec(A₁), vec(A₂), vec(A₃), vec(A₄))‖''' :=
‖Γ_{(A + A*)/2}‖_n` introduced in the Appendix A proof of Theorem 2
(`draft_arXiv.tex:1281-1286`). -/
@[expose, nolint defsWithUnderscore]
def normTriplePrime {d₁ d₂ n K : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (X : Fin n → XiSpace d₁)
    (A₁ : Matrix (Fin d₁) (Fin K) ℝ) (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ)
    (A₃ : Matrix (Fin d₂) (Fin K) ℝ) (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) : ℝ :=
  hilbertEmpNorm X
    (fun x ↦ xiEmbed m₂Star S₂Star
      (gammaLin (blockTensor4 A₁ A₂ A₃ A₄) (blockTensor4_isBasicTensor A₁ A₂ A₃ A₄) x))

/-- Definitional expansion of `normTriplePrime`. -/
theorem normTriplePrime_def {d₁ d₂ n K : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (X : Fin n → XiSpace d₁)
    (A₁ : Matrix (Fin d₁) (Fin K) ℝ) (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ)
    (A₃ : Matrix (Fin d₂) (Fin K) ℝ) (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    normTriplePrime m₂Star S₂Star X A₁ A₂ A₃ A₄ =
      hilbertEmpNorm X
        (fun x ↦ xiEmbed m₂Star S₂Star
          (gammaLin (blockTensor4 A₁ A₂ A₃ A₄) (blockTensor4_isBasicTensor A₁ A₂ A₃ A₄) x)) :=
  rfl

private lemma normTriplePrime_smul_blocks {d₁ d₂ n K : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (X : Fin n → XiSpace d₁) (c₁ c₂ c₃ c₄ : ℝ)
    (A₁ : Matrix (Fin d₁) (Fin K) ℝ) (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ)
    (A₃ : Matrix (Fin d₂) (Fin K) ℝ) (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    normTriplePrime m₂Star S₂Star X (c₁ • A₁) (c₂ • A₂) (c₃ • A₃) (c₄ • A₄) =
      |c₁ * c₂ * c₃ * c₄| * normTriplePrime m₂Star S₂Star X A₁ A₂ A₃ A₄ := by
  rw [normTriplePrime_def, normTriplePrime_def]
  have hfun : (fun x ↦ xiEmbed m₂Star S₂Star
      (gammaLin (blockTensor4 (c₁ • A₁) (c₂ • A₂) (c₃ • A₃) (c₄ • A₄))
        (blockTensor4_isBasicTensor _ _ _ _) x)) =
      (c₁ * c₂ * c₃ * c₄) • fun x ↦ xiEmbed m₂Star S₂Star
        (gammaLin (blockTensor4 A₁ A₂ A₃ A₄) (blockTensor4_isBasicTensor A₁ A₂ A₃ A₄) x) := by
    ext x z
    have hbt : blockTensor4 (c₁ • A₁) (c₂ • A₂) (c₃ • A₃) (c₄ • A₄) =
        (c₁ * c₂ * c₃ * c₄) • blockTensor4 A₁ A₂ A₃ A₄ := by
      rw [blockTensor4_smul_A₁, blockTensor4_smul_A₂, blockTensor4_smul_A₃, blockTensor4_smul_A₄]
      module
    have hgam := (gammaLin_congr_tensor hbt (blockTensor4_isBasicTensor _ _ _ _)
      (IsBasicTensor.smul (blockTensor4_isBasicTensor A₁ A₂ A₃ A₄)) x).trans
      (gammaLin_smul_tensor (c₁ * c₂ * c₃ * c₄) (blockTensor4_isBasicTensor A₁ A₂ A₃ A₄)
        (IsBasicTensor.smul (blockTensor4_isBasicTensor A₁ A₂ A₃ A₄)) x)
    simp [hgam]
  rw [hfun, hilbertEmpNorm_smul]

/-- **Counterexample for `‖·‖'''` (`draft_arXiv.tex:1273-1294`)**: at
`d₁ = d₂ = K = n = 1`, `‖·‖'''` is quartically homogeneous (`‖2 • θ‖''' = 16 ≠ 2 = 2 * ‖θ‖'''`),
violates the triangle inequality (`‖θ + θ‖''' = 16 > 2 = ‖θ‖''' + ‖θ‖'''`), has an unbounded
unit ball (`‖(t • A₁, t⁻¹ • A₂, A₃, A₄)‖''' = 1` for every `t > 0`), and has a non-convex unit
ball (`‖((5/4) • A₁, (5/4) • A₂, A₃, A₄)‖''' = 625 / 256 > 1`). -/
theorem errata_thm2_quartic_norm_counterexample :
    ∃ (m₂Star : EuclideanSpace ℝ (Fin 1)) (S₂Star : Matrix (Fin 1) (Fin 1) ℝ)
      (X : Fin 1 → XiSpace 1) (A₁ : Matrix (Fin 1) (Fin 1) ℝ) (A₂ : Matrix (Fin 2) (Fin 1) ℝ)
      (A₃ : Matrix (Fin 1) (Fin 1) ℝ) (A₄ : Matrix (Fin 2) (Fin 1) ℝ),
      S₂Star.PosDef ∧
      normTriplePrime m₂Star S₂Star X A₁ A₂ A₃ A₄ = 1 ∧
      normTriplePrime m₂Star S₂Star X ((2 : ℝ) • A₁) ((2 : ℝ) • A₂)
        ((2 : ℝ) • A₃) ((2 : ℝ) • A₄) = 16 ∧
      normTriplePrime m₂Star S₂Star X A₁ A₂ A₃ A₄ +
        normTriplePrime m₂Star S₂Star X A₁ A₂ A₃ A₄ <
        normTriplePrime m₂Star S₂Star X (A₁ + A₁) (A₂ + A₂) (A₃ + A₃) (A₄ + A₄) ∧
      (∀ t : ℝ, 0 < t →
        normTriplePrime m₂Star S₂Star X (t • A₁) (t⁻¹ • A₂) A₃ A₄ = 1 ∧ (t • A₁) 0 0 = t) ∧
      (normTriplePrime m₂Star S₂Star X ((2 : ℝ) • A₁) ((1 / 2 : ℝ) • A₂) A₃ A₄ = 1 ∧
        normTriplePrime m₂Star S₂Star X ((1 / 2 : ℝ) • A₁) ((2 : ℝ) • A₂) A₃ A₄ = 1 ∧
        1 < normTriplePrime m₂Star S₂Star X
          ((1 / 2 : ℝ) • ((2 : ℝ) • A₁) + (1 / 2 : ℝ) • ((1 / 2 : ℝ) • A₁))
          ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • A₂) + (1 / 2 : ℝ) • ((2 : ℝ) • A₂)) A₃ A₄) := by
  let m₁Star : EuclideanSpace ℝ (Fin 1) := 0
  let S₁Star : Matrix (Fin 1) (Fin 1) ℝ := 1
  let m₂Star : EuclideanSpace ℝ (Fin 1) := 0
  let S₂Star : Matrix (Fin 1) (Fin 1) ℝ := 1
  let X : Fin 1 → XiSpace 1 :=
    fun _ ↦ gaussianLogMap m₁Star S₁Star (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) 1
  let A₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let A₂ : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![0]]
  let A₃ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let A₄ : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![0]]
  have hX0_a : (X 0).a = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by
    simp [X, m₁Star, S₁Star, gaussianTransportMat_self Matrix.PosDef.one]
  have hX0_V : (X 0).V = 0 := by
    simp [X, S₁Star, gaussianTransportMat_self Matrix.PosDef.one]
  have hgam_a : (gammaLin (blockTensor4 A₁ A₂ A₃ A₄)
      (blockTensor4_isBasicTensor A₁ A₂ A₃ A₄) (X 0)).a.ofLp 0 = 1 := by
    rw [gammaLin_a, gammaAugMat_def, tensorContract₂_apply, Fin.sum_univ_one, Fin.sum_univ_two,
      show (1 : Fin 2) = (0 : Fin 1).succ from rfl, xiToAugMat_zero_col, xiToAugMat_succ_col,
      hX0_a, hX0_V]
    simp only [blockTensor4_def, cpTensor4_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Fin.sum_univ_one, symmTensor4_zero_col, outerProd4_apply, Matrix.col_apply]
    simp [A₁, A₂, A₃, A₄]
    norm_num
  have hgam_V : (gammaLin (blockTensor4 A₁ A₂ A₃ A₄)
      (blockTensor4_isBasicTensor A₁ A₂ A₃ A₄) (X 0)).V = 0 := by
    ext i j; fin_cases i; fin_cases j
    rw [gammaLin_V, gammaAugMat_def, tensorContract₂_apply, Fin.sum_univ_one, Fin.sum_univ_two,
      show (1 : Fin 2) = (0 : Fin 1).succ from rfl, xiToAugMat_zero_col, xiToAugMat_succ_col,
      hX0_a, hX0_V]
    simp only [blockTensor4_def, cpTensor4_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Fin.sum_univ_one, symmTensor4_succ_col, outerProd4_apply, Matrix.col_apply]
    simp [A₁, A₂, A₃, A₄]
  have hnorm1 : normTriplePrime m₂Star S₂Star X A₁ A₂ A₃ A₄ = 1 := by
    rw [normTriplePrime_def, hilbertEmpNorm_def, hilbertEmpNormSq_def]
    simp only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one,
      norm_sq_xiEmbed_eq_xiNormSq m₂Star Matrix.PosDef.one.posSemidef, xiNormSq_def, m₂Star,
      S₂Star, map_zero, add_zero, hgam_V, Matrix.zero_mul, Matrix.trace_zero]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, hgam_a]; norm_num
  refine ⟨m₂Star, S₂Star, X, A₁, A₂, A₃, A₄, Matrix.PosDef.one, hnorm1, ?_, ?_, ?_, ?_⟩
  · rw [normTriplePrime_smul_blocks, hnorm1]; norm_num
  · rw [show A₁ + A₁ = (2 : ℝ) • A₁ from (two_smul ℝ A₁).symm,
      show A₂ + A₂ = (2 : ℝ) • A₂ from (two_smul ℝ A₂).symm,
      normTriplePrime_smul_blocks, hnorm1]; norm_num
  · intro t ht
    refine ⟨?_, by simp [A₁]⟩
    have h := normTriplePrime_smul_blocks m₂Star S₂Star X t t⁻¹ 1 1 A₁ A₂ A₃ A₄
    rw [one_smul, one_smul, hnorm1, show t * t⁻¹ * 1 * 1 = t * t⁻¹ by ring,
      mul_inv_cancel₀ ht.ne', abs_one, mul_one] at h
    exact h
  · refine ⟨?_, ?_, ?_⟩
    · have h := normTriplePrime_smul_blocks m₂Star S₂Star X 2 (1 / 2) 1 1 A₁ A₂ A₃ A₄
      rw [one_smul, one_smul, hnorm1] at h; simpa using h
    · have h := normTriplePrime_smul_blocks m₂Star S₂Star X (1 / 2) 2 1 1 A₁ A₂ A₃ A₄
      rw [one_smul, one_smul, hnorm1] at h; simpa using h
    · have ha1 : (1 / 2 : ℝ) • ((2 : ℝ) • A₁) + (1 / 2 : ℝ) • ((1 / 2 : ℝ) • A₁) =
          (5 / 4 : ℝ) • A₁ := by rw [smul_smul, smul_smul, ← add_smul]; norm_num
      have ha2 : (1 / 2 : ℝ) • ((1 / 2 : ℝ) • A₂) + (1 / 2 : ℝ) • ((2 : ℝ) • A₂) =
          (5 / 4 : ℝ) • A₂ := by rw [smul_smul, smul_smul, ← add_smul]; norm_num
      rw [ha1, ha2]
      have h := normTriplePrime_smul_blocks m₂Star S₂Star X (5 / 4) (5 / 4) 1 1 A₁ A₂ A₃ A₄
      rw [one_smul, one_smul, hnorm1] at h; rw [h]; norm_num

end QuarticNormDiscrepancy

end Papers.arxiv_2307_06137

end
