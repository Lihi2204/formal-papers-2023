module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Khartov, I. A. Limar, "Asymptotic
   analysis in multivariate worst case approximation with Gaussian kernels", arXiv:2306.14239
   (v1), https://arxiv.org/abs/2306.14239. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14239.GaussianKernel
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
public import TauCeti.Topology.Order.DecreasingRearrangement

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Gaussian Reproducing Kernel Hilbert Space, Approximation Operator, and Spectral Decomposition

This module constructs the canonical reproducing kernel Hilbert space `GaussRKHS d γ` associated
with the `d`-variate Gaussian kernel `gaussKernel d γ`, the canonical embedding
`gaussAppCLM d γ : GaussRKHS d γ →L[ℝ] GaussianL2 d` (`APP_d`), its spectral decomposition via
the orthonormal RKHS eigenbasis `gaussRKHSBasis hγ`, the singular value and compactness theorems
for `APP_d`, the initial error formula `‖gaussAppCLM d γ‖ = √((1 - omega γ) ^ d)`, and the
integral operator `gaussIntegralOp d γ` (`I_d`).

## Main declarations

- `Papers.«arxiv-2306.14239».posSemidef_gaussKernelFun`: positive semidefiniteness of
  `gaussKernel d γ` as a `Matrix (Fin d → ℝ) (Fin d → ℝ) ℝ`.
- `Papers.«arxiv-2306.14239».GaussRKHS`: the canonical Kolmogorov RKHS
  `(posSemidef_gaussKernelFun d γ).KolmogorovSpace`.
- `Papers.«arxiv-2306.14239».gaussFeature`: the reproducing kernel feature vector
  `RKHS.kerFun (GaussRKHS d γ) t 1`.
- `Papers.«arxiv-2306.14239».inner_gaussFeature_apply`,
  `Papers.«arxiv-2306.14239».inner_gaussFeature`,
  `Papers.«arxiv-2306.14239».gaussFeature_apply`, `Papers.«arxiv-2306.14239».norm_gaussFeature`,
  `Papers.«arxiv-2306.14239».continuous_gaussFeature`,
  `Papers.«arxiv-2306.14239».gaussFeature_dense`,
  `Papers.«arxiv-2306.14239».abs_gaussRKHS_apply_le_norm`,
  `Papers.«arxiv-2306.14239».continuous_gaussRKHS`: reproducing, boundedness, continuity, and
  density properties of `GaussRKHS d γ`.
- `Papers.«arxiv-2306.14239».isOpenPosMeasure_gaussianMeasure1D`,
  `Papers.«arxiv-2306.14239».isOpenPosMeasure_gaussianMeasure`: full topological support of the
  Gaussian measures.
- `Papers.«arxiv-2306.14239».memLp_gaussRKHS`, `Papers.«arxiv-2306.14239».gaussAppCLM`,
  `Papers.«arxiv-2306.14239».gaussAppCLM_injective`: the canonical inclusion
  `APP_d : H_{d,γ} → L_{2,d}`.
- `Papers.«arxiv-2306.14239».inner_gaussAppCLM_gaussL2Basis`,
  `Papers.«arxiv-2306.14239».gaussAppCLM_adjoint_gaussL2Basis`,
  `Papers.«arxiv-2306.14239».gaussRKHSBasis`,
  `Papers.«arxiv-2306.14239».gaussRKHSBasis_apply_fun`,
  `Papers.«arxiv-2306.14239».gaussAppCLM_gaussRKHSBasis`: Mercer spectral decomposition of `APP_d`.
- `Papers.«arxiv-2306.14239».singularValue_gaussAppCLM`,
  `Papers.«arxiv-2306.14239».isCompactOperator_gaussAppCLM`,
  `Papers.«arxiv-2306.14239».norm_gaussAppCLM`: singular values, compactness, and initial error of
  `APP_d`.
- `Papers.«arxiv-2306.14239».gaussIntegralOp`, `Papers.«arxiv-2306.14239».gaussIntegralOp_apply`,
  `Papers.«arxiv-2306.14239».isSymmetric_gaussIntegralOp`,
  `Papers.«arxiv-2306.14239».adjoint_gaussIntegralOp`,
  `Papers.«arxiv-2306.14239».isCompactOperator_gaussIntegralOp`,
  `Papers.«arxiv-2306.14239».gaussIntegralOp_gaussRKHSBasis`,
  `Papers.«arxiv-2306.14239».gaussIntegralOp_gaussEigenfun`: the integral operator
  `I_d = APP_d^* ∘ APP_d`, its self-adjointness, compactness, and eigenfunctions.

## Source correspondence

- `main.tex` (`arXiv:2306.14239v1`):
  - Section 1 (lines 107–120): `GaussRKHS`, `gaussFeature`, `gaussAppCLM` (`APP_d`).
  - Section 1 (lines 134–138): `norm_gaussAppCLM` (`e(d, 0) = ‖APP_d‖ = √((1 - ω)^d)`).
  - Section 1 (lines 146–184): `gaussIntegralOp` (`I_d`), `gaussIntegralOp_apply`,
    `gaussRKHSBasis`, `gaussIntegralOp_gaussRKHSBasis`, `gaussIntegralOp_gaussEigenfun`,
    `singularValue_gaussAppCLM`.
-/

public section

namespace Papers.arxiv_2306_14239

open MeasureTheory Filter

open scoped ENNReal NNReal Topology InnerProductSpace

/-! ## Positive semidefiniteness of `gaussKernel` and the canonical RKHS -/

/-- The `d`-variate Gaussian kernel `gaussKernel d γ` is positive semidefinite as a kernel matrix
indexed by `Fin d → ℝ`. -/
theorem posSemidef_gaussKernelFun (d : ℕ) (γ : ℝ) : Matrix.PosSemidef (gaussKernel d γ) := by
  classical
  refine ⟨?_, fun x ↦ ?_⟩
  · ext t s
    change star (gaussKernel d γ s t) = gaussKernel d γ t s
    rw [star_trivial, gaussKernel_symm]
  · set n : ℕ := x.support.card
    let e : x.support ≃ Fin n := Fintype.equivFinOfCardEq (Fintype.card_coe x.support)
    let pts : Fin n → Fin d → ℝ := fun i ↦ (e.symm i).1
    let v : Fin n → ℝ := fun i ↦ x (pts i)
    have hpsd := (posSemidef_gaussKernel γ pts).dotProduct_mulVec_nonneg v
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply] at hpsd
    have hsum_eq :
        (x.sum fun t xt ↦ x.sum fun s xs ↦ star xt * gaussKernel d γ t s * xs) =
          ∑ i : Fin n, v i * ∑ j : Fin n, gaussKernel d γ (pts i) (pts j) * v j := by
      simp only [Finsupp.sum, star_trivial]
      rw [← Finset.sum_coe_sort x.support, ← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_coe_sort x.support, ← e.symm.sum_comp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [pts, v]
      ring
    rw [hsum_eq]
    exact hpsd

/-- The canonical reproducing kernel Hilbert space `H_{d, γ}` with reproducing kernel
`gaussKernel d γ`. -/
noncomputable abbrev GaussRKHS (d : ℕ) (γ : ℝ) : Type :=
  (posSemidef_gaussKernelFun d γ).KolmogorovSpace

/-! ## Reproducing kernel feature vectors and pointwise properties -/

/-- The canonical reproducing feature vector `k(·, t)` in `GaussRKHS d γ`. -/
noncomputable def gaussFeature (d : ℕ) (γ : ℝ) (t : Fin d → ℝ) : GaussRKHS d γ :=
  RKHS.kerFun (GaussRKHS d γ) t (1 : ℝ)

/-- Defining equation for `gaussFeature`. -/
lemma gaussFeature_def (d : ℕ) (γ : ℝ) (t : Fin d → ℝ) :
    gaussFeature d γ t = RKHS.kerFun (GaussRKHS d γ) t (1 : ℝ) :=
  gaussFeature.eq_1 d γ t

/-- Reproducing property of `gaussFeature`: `⟪gaussFeature d γ t, f⟫_ℝ = f t`. -/
@[simp]
theorem inner_gaussFeature_apply (d : ℕ) (γ : ℝ) (t : Fin d → ℝ) (f : GaussRKHS d γ) :
    ⟪gaussFeature d γ t, f⟫_ℝ = f t := by
  rw [gaussFeature_def, RKHS.kerFun_inner, Real.inner_apply, one_mul]

/-- Pointwise evaluation of a feature vector: `(gaussFeature d γ s) t = gaussKernel d γ t s`. -/
@[simp]
theorem gaussFeature_apply (d : ℕ) (γ : ℝ) (s t : Fin d → ℝ) :
    (gaussFeature d γ s) t = gaussKernel d γ t s := by
  let : Fact (TauCeti.positiveDefiniteKernelOperator (gaussKernel d γ)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_gaussKernelFun d γ)⟩
  rw [gaussFeature_def, RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel,
    TauCeti.positiveDefiniteKernelOperator_apply, mul_one]

/-- Inner product of two feature vectors recovers the Gaussian kernel. -/
theorem inner_gaussFeature (d : ℕ) (γ : ℝ) (t s : Fin d → ℝ) :
    ⟪gaussFeature d γ t, gaussFeature d γ s⟫_ℝ = gaussKernel d γ t s := by
  rw [inner_gaussFeature_apply, gaussFeature_apply]

/-- The squared norm of every feature vector is `1`. -/
theorem norm_gaussFeature_sq (d : ℕ) (γ : ℝ) (t : Fin d → ℝ) :
    ‖gaussFeature d γ t‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_gaussFeature, gaussKernel_diag]

/-- Every feature vector has unit norm `‖gaussFeature d γ t‖ = 1`. -/
@[simp]
theorem norm_gaussFeature (d : ℕ) (γ : ℝ) (t : Fin d → ℝ) : ‖gaussFeature d γ t‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_gaussFeature_sq, one_pow]

/-- Continuity of the feature map `t ↦ gaussFeature d γ t`. -/
theorem continuous_gaussFeature (d : ℕ) (γ : ℝ) : Continuous (gaussFeature d γ) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hcont : Continuous fun t : Fin d → ℝ ↦ gaussKernel d γ t t₀ :=
    (continuous_gaussKernel d γ).comp (continuous_id.prodMk continuous_const)
  have hsq : Filter.Tendsto (fun t : Fin d → ℝ ↦ ‖gaussFeature d γ t - gaussFeature d γ t₀‖ ^ 2)
      (nhds t₀) (nhds 0) := by
    have hrew : (fun t : Fin d → ℝ ↦ ‖gaussFeature d γ t - gaussFeature d γ t₀‖ ^ 2) =
        fun t ↦ 2 * (1 - gaussKernel d γ t t₀) := by
      funext t
      rw [norm_sub_sq (𝕜 := ℝ), norm_gaussFeature_sq, norm_gaussFeature_sq,
        inner_gaussFeature, RCLike.re_to_real]
      ring
    rw [hrew]
    have htend : Filter.Tendsto (fun t : Fin d → ℝ ↦ 2 * (1 - gaussKernel d γ t t₀))
        (nhds t₀) (nhds (2 * (1 - gaussKernel d γ t₀ t₀))) :=
      (tendsto_const_nhds.sub (hcont.tendsto t₀)).const_mul 2
    simpa [gaussKernel_diag] using htend
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

/-- The feature vectors `gaussFeature d γ t` span a dense subspace of `GaussRKHS d γ`. -/
theorem gaussFeature_dense (d : ℕ) (γ : ℝ) :
    (Submodule.span ℝ (Set.range (gaussFeature d γ))).topologicalClosure = ⊤ := by
  have hspan :
      Submodule.span ℝ {y | ∃ (t : Fin d → ℝ) (z : ℝ), RKHS.kerFun (GaussRKHS d γ) t z = y} =
        Submodule.span ℝ (Set.range (gaussFeature d γ)) := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.2 ?_
      rintro y ⟨t, z, rfl⟩
      have hker : RKHS.kerFun (GaussRKHS d γ) t z = z • gaussFeature d γ t := by
        rw [gaussFeature_def, ← map_smul]
        simp
      rw [hker]
      exact Submodule.smul_mem _ z (Submodule.subset_span ⟨t, rfl⟩)
    · refine Submodule.span_le.2 ?_
      rintro y ⟨t, rfl⟩
      exact Submodule.subset_span ⟨t, 1, (gaussFeature_def d γ t).symm⟩
  have hdense := RKHS.kerFun_dense (H := GaussRKHS d γ)
  rw [hspan] at hdense
  exact hdense

/-- Every element `f : GaussRKHS d γ` is uniformly bounded by its RKHS norm: `|f t| ≤ ‖f‖`. -/
theorem abs_gaussRKHS_apply_le_norm {d : ℕ} {γ : ℝ} (f : GaussRKHS d γ) (t : Fin d → ℝ) :
    |f t| ≤ ‖f‖ := by
  rw [← inner_gaussFeature_apply d γ t f]
  calc
    |⟪gaussFeature d γ t, f⟫_ℝ| ≤ ‖gaussFeature d γ t‖ * ‖f‖ := abs_real_inner_le_norm _ _
    _ = ‖f‖ := by rw [norm_gaussFeature, one_mul]

/-- Every element `f : GaussRKHS d γ` is a continuous function on `Fin d → ℝ`. -/
theorem continuous_gaussRKHS {d : ℕ} {γ : ℝ} (f : GaussRKHS d γ) : Continuous (⇑f) := by
  have hfun : (⇑f : (Fin d → ℝ) → ℝ) = fun t ↦ ⟪f, gaussFeature d γ t⟫_ℝ := by
    funext t
    rw [real_inner_comm, inner_gaussFeature_apply]
  rw [hfun]
  exact (innerSL ℝ f).continuous.comp (continuous_gaussFeature d γ)

/-! ## Gaussian measure positivity and the approximation embedding `APP_d` -/

/-- The 1D Gaussian measure `gaussianMeasure1D` assigns positive mass to every nonempty open
set. -/
instance isOpenPosMeasure_gaussianMeasure1D : Measure.IsOpenPosMeasure gaussianMeasure1D := by
  rw [gaussianMeasure1D_def]
  exact (MeasureTheory.withDensity_absolutelyContinuous'
    continuous_gaussianWeight1D.measurable.ennreal_ofReal.aemeasurable
    (.of_forall fun x ↦ ENNReal.ofReal_pos.mpr (gaussianWeight1D_pos x) |>.ne')).isOpenPosMeasure

/-- The `d`-variate Gaussian measure `gaussianMeasure d` assigns positive mass to every nonempty
open set. -/
instance isOpenPosMeasure_gaussianMeasure (d : ℕ) :
    Measure.IsOpenPosMeasure (gaussianMeasure d) := by
  rw [gaussianMeasure_def]
  infer_instance

/-- Every function in `GaussRKHS d γ` belongs to `L²(gaussianMeasure d)`. -/
theorem memLp_gaussRKHS {d : ℕ} {γ : ℝ} (f : GaussRKHS d γ) :
    MemLp (⇑f) 2 (gaussianMeasure d) :=
  MemLp.of_bound (continuous_gaussRKHS f).aestronglyMeasurable ‖f‖
    (.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using abs_gaussRKHS_apply_le_norm f t)

private lemma measureUnivNNReal_gaussianMeasure (d : ℕ) :
    measureUnivNNReal (gaussianMeasure d) = 1 :=
  ENNReal.coe_injective (by rw [coe_measureUnivNNReal, measure_univ, ENNReal.coe_one])

/-- The canonical approximation embedding `APP_d : GaussRKHS d γ →L[ℝ] GaussianL2 d`. -/
noncomputable def gaussAppCLM (d : ℕ) (γ : ℝ) : GaussRKHS d γ →L[ℝ] GaussianL2 d :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_gaussRKHS f).toLp ⇑f
      map_add' := fun f g ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_gaussRKHS (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_gaussRKHS f).toLp ⇑f) ((memLp_gaussRKHS g).toLp ⇑g),
          (memLp_gaussRKHS f).coeFn_toLp, (memLp_gaussRKHS g).coeFn_toLp] with x hfg hadd hf hg
        rw [hfg, hadd, Pi.add_apply, hf, hg, RKHS.coe_add, Pi.add_apply]
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        filter_upwards [(memLp_gaussRKHS (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_gaussRKHS f).toLp ⇑f),
          (memLp_gaussRKHS f).coeFn_toLp] with x hcf hsmul hf
        rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf, RKHS.coe_smul, Pi.smul_apply] }
    1 fun f ↦ by
      rw [one_mul]
      have hbound : ∀ᵐ x ∂gaussianMeasure d,
          ‖((memLp_gaussRKHS f).toLp ⇑f) x‖ ≤ ‖f‖ := by
        filter_upwards [(memLp_gaussRKHS f).coeFn_toLp] with x hx
        rw [hx, Real.norm_eq_abs]
        exact abs_gaussRKHS_apply_le_norm f x
      have hle := Lp.norm_le_of_ae_bound (norm_nonneg f) hbound
      rwa [measureUnivNNReal_gaussianMeasure, NNReal.coe_one, Real.one_rpow, one_mul] at hle

/-- Defining evaluation equation for `gaussAppCLM`. -/
lemma gaussAppCLM_def (d : ℕ) (γ : ℝ) (f : GaussRKHS d γ) :
    gaussAppCLM d γ f = (memLp_gaussRKHS f).toLp ⇑f := by
  simp [gaussAppCLM.eq_1]

/-- Almost-everywhere pointwise identification of `gaussAppCLM d γ f` with `⇑f`. -/
theorem coeFn_gaussAppCLM (d : ℕ) (γ : ℝ) (f : GaussRKHS d γ) :
    ⇑(gaussAppCLM d γ f) =ᵐ[gaussianMeasure d] ⇑f := by
  rw [gaussAppCLM_def]
  exact (memLp_gaussRKHS f).coeFn_toLp

/-- `gaussAppCLM d γ` is a contraction: `‖gaussAppCLM d γ f‖ ≤ ‖f‖`. -/
theorem norm_gaussAppCLM_apply_le (d : ℕ) (γ : ℝ) (f : GaussRKHS d γ) :
    ‖gaussAppCLM d γ f‖ ≤ ‖f‖ := by
  have hbound : ∀ᵐ x ∂gaussianMeasure d, ‖(gaussAppCLM d γ f) x‖ ≤ ‖f‖ := by
    filter_upwards [coeFn_gaussAppCLM d γ f] with x hx
    rw [hx, Real.norm_eq_abs]
    exact abs_gaussRKHS_apply_le_norm f x
  have hle := Lp.norm_le_of_ae_bound (norm_nonneg f) hbound
  rwa [measureUnivNNReal_gaussianMeasure, NNReal.coe_one, Real.one_rpow, one_mul] at hle

/-- The operator norm of `gaussAppCLM d γ` is at most `1`. -/
theorem norm_gaussAppCLM_le (d : ℕ) (γ : ℝ) : ‖gaussAppCLM d γ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦
    (norm_gaussAppCLM_apply_le d γ f).trans_eq (one_mul ‖f‖).symm

/-- The embedding `gaussAppCLM d γ` is injective. -/
theorem gaussAppCLM_injective (d : ℕ) (γ : ℝ) : Function.Injective (gaussAppCLM d γ) := by
  intro f g hfg
  have hae : (⇑f : (Fin d → ℝ) → ℝ) =ᵐ[gaussianMeasure d] ⇑g :=
    (coeFn_gaussAppCLM d γ f).symm.trans (by rw [hfg]; exact coeFn_gaussAppCLM d γ g)
  have hfun : (⇑f : (Fin d → ℝ) → ℝ) = ⇑g :=
    ((continuous_gaussRKHS f).ae_eq_iff_eq (gaussianMeasure d) (continuous_gaussRKHS g)).mp hae
  exact DFunLike.coe_injective hfun

/-! ## Spectral decomposition of `gaussAppCLM`, singular values, and compactness -/

private lemma integrable_gaussEigenfun_mul (d : ℕ) (γ : ℝ) (m k : Fin d → ℕ) :
    Integrable (fun s : Fin d → ℝ ↦ gaussEigenfun d γ m s * gaussEigenfun d γ k s)
      (gaussianMeasure d) := by
  refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ)
    (gaussL2Basis d γ m) (gaussL2Basis d γ k)).congr ?_
  filter_upwards [coeFn_gaussL2Basis d γ m, coeFn_gaussL2Basis d γ k] with s hm hk
  rw [hm, hk, Real.inner_apply]

private lemma integral_gaussEigenfun_mul_eq_ite (d : ℕ) (γ : ℝ) (m k : Fin d → ℕ) :
    (∫ s : Fin d → ℝ, gaussEigenfun d γ m s * gaussEigenfun d γ k s ∂gaussianMeasure d) =
      if m = k then 1 else 0 := by
  have hint :
      (∫ s : Fin d → ℝ, gaussEigenfun d γ m s * gaussEigenfun d γ k s ∂gaussianMeasure d) =
        ⟪gaussL2Basis d γ m, gaussL2Basis d γ k⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_gaussL2Basis d γ m, coeFn_gaussL2Basis d γ k] with s hm hk
    rw [hm, hk, Real.inner_apply]
  rw [hint, (orthonormal_iff_ite.mp (gaussL2Basis d γ).orthonormal) m k]

private lemma summable_gaussEigenval_mul_abs_gaussEigenfun (d : ℕ) {γ : ℝ} (hγ : 0 < γ)
    (t : Fin d → ℝ) :
    Summable fun m : Fin d → ℕ ↦ gaussEigenval d γ m * |gaussEigenfun d γ m t| := by
  have hdom : Summable fun m : Fin d → ℕ ↦
      (gaussEigenval d γ m +
        gaussEigenval d γ m * gaussEigenfun d γ m t * gaussEigenfun d γ m t) / 2 :=
    ((hasSum_gaussEigenval d hγ).summable.add (summable_gaussEigenfun_mul hγ t t)).div_const 2
  refine hdom.of_nonneg_of_le (fun m ↦ mul_nonneg (gaussEigenval_nonneg γ m) (abs_nonneg _))
    fun m ↦ ?_
  have hev : 0 ≤ gaussEigenval d γ m := gaussEigenval_nonneg γ m
  have hsq : 2 * |gaussEigenfun d γ m t| ≤ 1 + gaussEigenfun d γ m t * gaussEigenfun d γ m t := by
    have hnonneg : 0 ≤ (1 - |gaussEigenfun d γ m t|) ^ 2 := sq_nonneg _
    nlinarith [sq_abs (gaussEigenfun d γ m t)]
  nlinarith

/-- Mercer spectral action of `(gaussAppCLM d γ).adjoint` on the Hermite Hilbert basis
`gaussL2Basis d γ k`. -/
theorem inner_gaussAppCLM_gaussL2Basis (d : ℕ) {γ : ℝ} (hγ : 0 < γ) (k : Fin d → ℕ)
    (t : Fin d → ℝ) :
    ((gaussAppCLM d γ).adjoint (gaussL2Basis d γ k)) t =
      gaussEigenval d γ k * gaussEigenfun d γ k t := by
  have hadj : ((gaussAppCLM d γ).adjoint (gaussL2Basis d γ k)) t =
      ∫ s : Fin d → ℝ, gaussKernel d γ t s * gaussEigenfun d γ k s ∂gaussianMeasure d := by
    rw [← inner_gaussFeature_apply, ContinuousLinearMap.adjoint_inner_right,
      MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_gaussAppCLM d γ (gaussFeature d γ t),
      coeFn_gaussL2Basis d γ k] with s hs hk
    rw [hs, hk, gaussFeature_apply, gaussKernel_symm, Real.inner_apply]
  let F : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun m s ↦
    (gaussEigenval d γ m * gaussEigenfun d γ m t) *
      (gaussEigenfun d γ m s * gaussEigenfun d γ k s)
  have hF_eq : ∀ s : Fin d → ℝ, (∑' m : Fin d → ℕ, F m s) =
      gaussKernel d γ t s * gaussEigenfun d γ k s := fun s ↦ by
    have hterm : (fun m : Fin d → ℕ ↦ F m s) = fun m ↦
        (gaussEigenval d γ m * gaussEigenfun d γ m t * gaussEigenfun d γ m s) *
          gaussEigenfun d γ k s := by
      funext m
      dsimp only [F]
      ring
    rw [hterm, tsum_mul_right, (hasSum_gaussEigenfun_mul hγ t s).tsum_eq]
  have hF_int : ∀ m : Fin d → ℕ, Integrable (F m) (gaussianMeasure d) := fun m ↦
    (integrable_gaussEigenfun_mul d γ m k).const_mul _
  have hF_norm_le : ∀ m : Fin d → ℕ,
      (∫ s : Fin d → ℝ, ‖F m s‖ ∂gaussianMeasure d) ≤
        gaussEigenval d γ m * |gaussEigenfun d γ m t| := fun m ↦ by
    have hint_bound : Integrable (fun s : Fin d → ℝ ↦
        (gaussEigenval d γ m * |gaussEigenfun d γ m t|) *
          ((gaussEigenfun d γ m s ^ 2 + gaussEigenfun d γ k s ^ 2) / 2)) (gaussianMeasure d) := by
      have hm2 :
          Integrable (fun s : Fin d → ℝ ↦ gaussEigenfun d γ m s ^ 2) (gaussianMeasure d) := by
        simpa only [sq] using integrable_gaussEigenfun_mul d γ m m
      have hk2 :
          Integrable (fun s : Fin d → ℝ ↦ gaussEigenfun d γ k s ^ 2) (gaussianMeasure d) := by
        simpa only [sq] using integrable_gaussEigenfun_mul d γ k k
      exact ((hm2.add hk2).div_const 2).const_mul _
    have hpt : ∀ s : Fin d → ℝ, ‖F m s‖ ≤
        (gaussEigenval d γ m * |gaussEigenfun d γ m t|) *
          ((gaussEigenfun d γ m s ^ 2 + gaussEigenfun d γ k s ^ 2) / 2) := fun s ↦ by
      have hev : 0 ≤ gaussEigenval d γ m := gaussEigenval_nonneg γ m
      have hnorm : ‖F m s‖ = (gaussEigenval d γ m * |gaussEigenfun d γ m t|) *
          |gaussEigenfun d γ m s * gaussEigenfun d γ k s| := by
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hev]
      have hsq : 2 * |gaussEigenfun d γ m s * gaussEigenfun d γ k s| ≤
          gaussEigenfun d γ m s ^ 2 + gaussEigenfun d γ k s ^ 2 := by
        have hnonneg : 0 ≤ (|gaussEigenfun d γ m s| - |gaussEigenfun d γ k s|) ^ 2 := sq_nonneg _
        rw [abs_mul]
        nlinarith [sq_abs (gaussEigenfun d γ m s), sq_abs (gaussEigenfun d γ k s)]
      rw [hnorm]
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hev (abs_nonneg _))
    have hm_int : (∫ s : Fin d → ℝ, gaussEigenfun d γ m s ^ 2 ∂gaussianMeasure d) = 1 := by
      simpa only [sq] using (integral_gaussEigenfun_mul_eq_ite d γ m m).trans (by simp)
    have hk_int : (∫ s : Fin d → ℝ, gaussEigenfun d γ k s ^ 2 ∂gaussianMeasure d) = 1 := by
      simpa only [sq] using (integral_gaussEigenfun_mul_eq_ite d γ k k).trans (by simp)
    have hm2 : Integrable (fun s : Fin d → ℝ ↦ gaussEigenfun d γ m s ^ 2) (gaussianMeasure d) := by
      simpa only [sq] using integrable_gaussEigenfun_mul d γ m m
    have hk2 : Integrable (fun s : Fin d → ℝ ↦ gaussEigenfun d γ k s ^ 2) (gaussianMeasure d) := by
      simpa only [sq] using integrable_gaussEigenfun_mul d γ k k
    calc
      (∫ s : Fin d → ℝ, ‖F m s‖ ∂gaussianMeasure d)
          ≤ ∫ s : Fin d → ℝ, (gaussEigenval d γ m * |gaussEigenfun d γ m t|) *
              ((gaussEigenfun d γ m s ^ 2 + gaussEigenfun d γ k s ^ 2) / 2)
              ∂gaussianMeasure d :=
            integral_mono (hF_int m).norm hint_bound hpt
      _ = (gaussEigenval d γ m * |gaussEigenfun d γ m t|) *
            (((∫ s : Fin d → ℝ, gaussEigenfun d γ m s ^ 2 ∂gaussianMeasure d) +
              (∫ s : Fin d → ℝ, gaussEigenfun d γ k s ^ 2 ∂gaussianMeasure d)) / 2) := by
            rw [integral_const_mul, integral_div, integral_add hm2 hk2]
      _ = gaussEigenval d γ m * |gaussEigenfun d γ m t| := by
            rw [hm_int, hk_int]
            ring
  have hF_sum : Summable fun m : Fin d → ℕ ↦ ∫ s : Fin d → ℝ, ‖F m s‖ ∂gaussianMeasure d :=
    (summable_gaussEigenval_mul_abs_gaussEigenfun d hγ t).of_nonneg_of_le
      (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm_le
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hterm_int : ∀ m : Fin d → ℕ,
      (∫ s : Fin d → ℝ, F m s ∂gaussianMeasure d) =
        if m = k then gaussEigenval d γ k * gaussEigenfun d γ k t else 0 := fun m ↦ by
    dsimp only [F]
    rw [integral_const_mul, integral_gaussEigenfun_mul_eq_ite]
    split_ifs with hmk
    · subst hmk; ring
    · ring
  rw [hadj, ← funext hF_eq, ← htsum]
  simp_rw [hterm_int]
  rw [tsum_ite_eq]

/-- Applying `gaussAppCLM d γ` to `(gaussAppCLM d γ).adjoint (gaussL2Basis d γ k)` yields
`gaussEigenval d γ k • gaussL2Basis d γ k`. -/
theorem gaussAppCLM_adjoint_gaussL2Basis (d : ℕ) {γ : ℝ} (hγ : 0 < γ) (k : Fin d → ℕ) :
    gaussAppCLM d γ ((gaussAppCLM d γ).adjoint (gaussL2Basis d γ k)) =
      gaussEigenval d γ k • gaussL2Basis d γ k := by
  refine Lp.ext ?_
  filter_upwards [coeFn_gaussAppCLM d γ ((gaussAppCLM d γ).adjoint (gaussL2Basis d γ k)),
    Lp.coeFn_smul (gaussEigenval d γ k) (gaussL2Basis d γ k),
    coeFn_gaussL2Basis d γ k] with t ht hsmul hk
  rw [ht, hsmul, Pi.smul_apply, smul_eq_mul, hk, inner_gaussAppCLM_gaussL2Basis d hγ k t]

private lemma orthonormal_gaussRKHSBasisVec {d : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    Orthonormal ℝ (fun k : Fin d → ℕ ↦
      (Real.sqrt (gaussEigenval d γ k))⁻¹ • (gaussAppCLM d γ).adjoint (gaussL2Basis d γ k)) := by
  rw [orthonormal_iff_ite]
  intro j k
  have hj_pos : 0 < Real.sqrt (gaussEigenval d γ j) :=
    Real.sqrt_pos.mpr (gaussEigenval_pos hγ j)
  rw [real_inner_smul_left, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
    gaussAppCLM_adjoint_gaussL2Basis d hγ j, real_inner_smul_left,
    (orthonormal_iff_ite.mp (gaussL2Basis d γ).orthonormal) j k]
  split_ifs with hjk
  · subst hjk
    have hsq : Real.sqrt (gaussEigenval d γ j) * Real.sqrt (gaussEigenval d γ j) =
        gaussEigenval d γ j := Real.mul_self_sqrt (gaussEigenval_nonneg γ j)
    field_simp [hj_pos.ne']
    nlinarith [hsq]
  · simp

private lemma span_gaussRKHSBasisVec_eq_top {d : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    ⊤ ≤ (Submodule.span ℝ (Set.range (fun k : Fin d → ℕ ↦
      (Real.sqrt (gaussEigenval d γ k))⁻¹ •
        (gaussAppCLM d γ).adjoint (gaussL2Basis d γ k)))).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, top_le_iff, Submodule.orthogonal_eq_top_iff]
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hcoord : ∀ k : Fin d → ℕ, ⟪gaussL2Basis d γ k, gaussAppCLM d γ f⟫_ℝ = 0 := by
    intro k
    have hk := (Submodule.mem_orthogonal _ f).mp hf _
      (Submodule.subset_span ⟨k, rfl⟩)
    rw [real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left] at hk
    have hinv : (Real.sqrt (gaussEigenval d γ k))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_pos.mpr (gaussEigenval_pos hγ k)).ne'
    exact (mul_eq_zero.mp hk).resolve_left hinv
  have hTf : gaussAppCLM d γ f = 0 := by
    apply (gaussL2Basis d γ).repr.injective
    ext k
    simp [HilbertBasis.repr_apply_apply, hcoord k]
  exact gaussAppCLM_injective d γ (hTf.trans (map_zero (gaussAppCLM d γ)).symm)

private lemma inv_sqrt_mul_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) (hx0 : Real.sqrt x ≠ 0) :
    (Real.sqrt x)⁻¹ * x = Real.sqrt x := by
  nth_rw 2 [← Real.mul_self_sqrt hx]
  rw [inv_mul_cancel_left₀ hx0]

/-- The canonical orthonormal eigenbasis of `GaussRKHS d γ` for `γ > 0`, indexed by
`Fin d → ℕ`. -/
noncomputable def gaussRKHSBasis {d : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    HilbertBasis (Fin d → ℕ) ℝ (GaussRKHS d γ) :=
  HilbertBasis.mk (orthonormal_gaussRKHSBasisVec hγ) (span_gaussRKHSBasisVec_eq_top hγ)

private lemma gaussRKHSBasis_eq {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (k : Fin d → ℕ) :
    gaussRKHSBasis hγ k =
      (Real.sqrt (gaussEigenval d γ k))⁻¹ • (gaussAppCLM d γ).adjoint (gaussL2Basis d γ k) :=
  congrFun (HilbertBasis.coe_mk (orthonormal_gaussRKHSBasisVec hγ)
    (span_gaussRKHSBasisVec_eq_top hγ)) k

/-- Pointwise evaluation of the RKHS basis function:
`(gaussRKHSBasis hγ k) t = √(gaussEigenval d γ k) * gaussEigenfun d γ k t`. -/
theorem gaussRKHSBasis_apply_fun {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (k : Fin d → ℕ)
    (t : Fin d → ℝ) :
    (gaussRKHSBasis hγ k) t = Real.sqrt (gaussEigenval d γ k) * gaussEigenfun d γ k t := by
  rw [gaussRKHSBasis_eq hγ k, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
    inner_gaussAppCLM_gaussL2Basis d hγ k t]
  have hsqrt : Real.sqrt (gaussEigenval d γ k) ≠ 0 :=
    (Real.sqrt_pos.mpr (gaussEigenval_pos hγ k)).ne'
  rw [← mul_assoc, inv_sqrt_mul_self_of_nonneg (gaussEigenval_nonneg γ k) hsqrt]

/-- `gaussAppCLM d γ` maps `gaussRKHSBasis hγ k` to
`√(gaussEigenval d γ k) • gaussL2Basis d γ k`. -/
theorem gaussAppCLM_gaussRKHSBasis {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (k : Fin d → ℕ) :
    gaussAppCLM d γ (gaussRKHSBasis hγ k) =
      Real.sqrt (gaussEigenval d γ k) • gaussL2Basis d γ k := by
  rw [gaussRKHSBasis_eq hγ k, map_smul, gaussAppCLM_adjoint_gaussL2Basis d hγ k, smul_smul]
  have hsqrt : Real.sqrt (gaussEigenval d γ k) ≠ 0 :=
    (Real.sqrt_pos.mpr (gaussEigenval_pos hγ k)).ne'
  rw [inv_sqrt_mul_self_of_nonneg (gaussEigenval_nonneg γ k) hsqrt]

/-- Images of distinct basis vectors `gaussRKHSBasis hγ` under `gaussAppCLM d γ` are
orthogonal in `GaussianL2 d`. -/
theorem pairwise_inner_gaussAppCLM_gaussRKHSBasis {d : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    Pairwise fun i j ↦
      ⟪gaussAppCLM d γ (gaussRKHSBasis hγ i), gaussAppCLM d γ (gaussRKHSBasis hγ j)⟫_ℝ = 0 := by
  intro i j hij
  rw [gaussAppCLM_gaussRKHSBasis hγ i, gaussAppCLM_gaussRKHSBasis hγ j, inner_smul_left,
    inner_smul_right, (gaussL2Basis d γ).orthonormal.inner_eq_zero hij, mul_zero, mul_zero]

/-- The `n`-th approximation (singular) value of `gaussAppCLM d γ` is the `n`-th term of the
decreasing rearrangement of `k ↦ √(gaussEigenval d γ k)`. -/
theorem singularValue_gaussAppCLM {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    ((gaussAppCLM d γ).singularValue n : ℝ) =
      TauCeti.decreasingRearrangement (fun k ↦ Real.sqrt (gaussEigenval d γ k)) n := by
  rw [(gaussRKHSBasis hγ).singularValue_eq_decreasingRearrangement
    (pairwise_inner_gaussAppCLM_gaussRKHSBasis hγ) n]
  congr 1
  funext k
  rw [gaussAppCLM_gaussRKHSBasis hγ k, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    (gaussL2Basis d γ).orthonormal.1 k, mul_one]

/-- The singular values `√(gaussEigenval d γ k)` tend to `0` along the cofinite filter. -/
theorem tendsto_sqrt_gaussEigenval_cofinite (d : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto (fun k : Fin d → ℕ ↦ Real.sqrt (gaussEigenval d γ k))
      Filter.cofinite (nhds 0) := by
  simpa only [Function.comp_def, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (hasSum_gaussEigenval d hγ).summable.tendsto_cofinite_zero

/-- For `γ > 0`, the approximation embedding `gaussAppCLM d γ` is a compact operator. -/
theorem isCompactOperator_gaussAppCLM {d : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    IsCompactOperator (gaussAppCLM d γ) := by
  refine ContinuousLinearMap.isCompactOperator_of_tendsto_singularValue ?_
  rw [← NNReal.tendsto_coe]
  simp_rw [singularValue_gaussAppCLM hγ]
  exact TauCeti.tendsto_decreasingRearrangement (tendsto_sqrt_gaussEigenval_cofinite d hγ)

/-- The operator norm (initial error `e(d, 0)`) of `gaussAppCLM d γ` equals
`√((1 - omega γ) ^ d)`. -/
theorem norm_gaussAppCLM {d : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    ‖gaussAppCLM d γ‖ = Real.sqrt ((1 - omega γ) ^ d) := by
  have hzero : ‖gaussAppCLM d γ‖ = ((gaussAppCLM d γ).singularValue 0 : ℝ) := by
    rw [(gaussAppCLM d γ).singularValue_zero, coe_nnNorm]
  rw [hzero, singularValue_gaussAppCLM hγ 0]
  set r : (Fin d → ℕ) → ℝ := fun k ↦ Real.sqrt (gaussEigenval d γ k)
  have hle0 : ∀ k : Fin d → ℕ, r k ≤ r 0 := fun k ↦
    Real.sqrt_le_sqrt (gaussEigenval_le_zero γ k)
  have hbdd : BddAbove (Set.range r) := ⟨r 0, Set.forall_mem_range.2 hle0⟩
  have hle : TauCeti.decreasingRearrangement r 0 ≤ r 0 :=
    TauCeti.decreasingRearrangement_le_of_card_le (Real.sqrt_nonneg _)
      (s := ∅) (by simp) (fun k _ ↦ hle0 k)
  have hge : r 0 ≤ TauCeti.decreasingRearrangement r 0 :=
    TauCeti.le_decreasingRearrangement hbdd (s := {0}) (by simp) fun k hk ↦ by
      rw [Finset.mem_singleton] at hk
      rw [hk]
  rw [le_antisymm hle hge]
  dsimp only [r]
  rw [gaussEigenval_zero_eq]

/-! ## The Gaussian kernel integral operator `I_d` -/

/-- The integral operator `I_d = APP_d^* ∘ APP_d : GaussRKHS d γ →L[ℝ] GaussRKHS d γ`. -/
noncomputable def gaussIntegralOp (d : ℕ) (γ : ℝ) : GaussRKHS d γ →L[ℝ] GaussRKHS d γ :=
  (gaussAppCLM d γ).adjoint.comp (gaussAppCLM d γ)

/-- Defining equation for `gaussIntegralOp`. -/
lemma gaussIntegralOp_def (d : ℕ) (γ : ℝ) :
    gaussIntegralOp d γ = (gaussAppCLM d γ).adjoint.comp (gaussAppCLM d γ) :=
  gaussIntegralOp.eq_1 d γ

/-- Integral representation `(I_d f)(t) = ∫ s, f s * gaussKernel d γ t s ∂gaussianMeasure d`. -/
theorem gaussIntegralOp_apply (d : ℕ) (γ : ℝ) (f : GaussRKHS d γ) (t : Fin d → ℝ) :
    gaussIntegralOp d γ f t = ∫ s, f s * gaussKernel d γ t s ∂gaussianMeasure d := by
  rw [gaussIntegralOp_def, ContinuousLinearMap.comp_apply, ← inner_gaussFeature_apply,
    ContinuousLinearMap.adjoint_inner_right, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_gaussAppCLM d γ (gaussFeature d γ t),
    coeFn_gaussAppCLM d γ f] with s hker hf
  rw [hker, hf, gaussFeature_apply, gaussKernel_symm, Real.inner_apply, mul_comm]

/-- `gaussIntegralOp d γ` is symmetric on `GaussRKHS d γ`. -/
theorem isSymmetric_gaussIntegralOp (d : ℕ) (γ : ℝ) :
    (gaussIntegralOp d γ : GaussRKHS d γ →ₗ[ℝ] GaussRKHS d γ).IsSymmetric := by
  intro f g
  rw [gaussIntegralOp_def, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]

/-- `gaussIntegralOp d γ` is self-adjoint: `(gaussIntegralOp d γ).adjoint = gaussIntegralOp d γ`. -/
@[simp]
theorem adjoint_gaussIntegralOp (d : ℕ) (γ : ℝ) :
    (gaussIntegralOp d γ).adjoint = gaussIntegralOp d γ :=
  (isSymmetric_gaussIntegralOp d γ).clm_adjoint_eq

/-- For `γ > 0`, the integral operator `gaussIntegralOp d γ` is compact. -/
theorem isCompactOperator_gaussIntegralOp {d : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    IsCompactOperator (gaussIntegralOp d γ) := by
  rw [gaussIntegralOp_def, ContinuousLinearMap.coe_comp]
  exact (isCompactOperator_gaussAppCLM hγ).clm_comp (gaussAppCLM d γ).adjoint

/-- The RKHS basis vectors `gaussRKHSBasis hγ k` are eigenfunctions of `gaussIntegralOp d γ`
with eigenvalues `gaussEigenval d γ k`. -/
theorem gaussIntegralOp_gaussRKHSBasis {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (k : Fin d → ℕ) :
    gaussIntegralOp d γ (gaussRKHSBasis hγ k) =
      gaussEigenval d γ k • gaussRKHSBasis hγ k := by
  rw [gaussIntegralOp_def, ContinuousLinearMap.comp_apply, gaussAppCLM_gaussRKHSBasis hγ k,
    map_smul, gaussRKHSBasis_eq hγ k, smul_smul]
  have hsqrt : Real.sqrt (gaussEigenval d γ k) ≠ 0 :=
    (Real.sqrt_pos.mpr (gaussEigenval_pos hγ k)).ne'
  rw [mul_comm (gaussEigenval d γ k),
    inv_sqrt_mul_self_of_nonneg (gaussEigenval_nonneg γ k) hsqrt]

/-- Eigenvalue integral equation for the eigenfunctions `gaussEigenfun d γ k`:
`∫ s, gaussEigenfun d γ k s * gaussKernel d γ t s ∂gaussianMeasure d =
  gaussEigenval d γ k * gaussEigenfun d γ k t`. -/
theorem gaussIntegralOp_gaussEigenfun {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (k : Fin d → ℕ)
    (t : Fin d → ℝ) :
    (∫ s, gaussEigenfun d γ k s * gaussKernel d γ t s ∂gaussianMeasure d) =
      gaussEigenval d γ k * gaussEigenfun d γ k t := by
  have hint :
      (∫ s, gaussEigenfun d γ k s * gaussKernel d γ t s ∂gaussianMeasure d) =
        (Real.sqrt (gaussEigenval d γ k))⁻¹ *
          ∫ s, (gaussRKHSBasis hγ k) s * gaussKernel d γ t s ∂gaussianMeasure d := by
    have hpt : (fun s : Fin d → ℝ ↦ gaussEigenfun d γ k s * gaussKernel d γ t s) =
        fun s ↦ (Real.sqrt (gaussEigenval d γ k))⁻¹ *
          ((gaussRKHSBasis hγ k) s * gaussKernel d γ t s) := by
      funext s
      rw [gaussRKHSBasis_apply_fun hγ k s]
      have hsqrt : Real.sqrt (gaussEigenval d γ k) ≠ 0 :=
        (Real.sqrt_pos.mpr (gaussEigenval_pos hγ k)).ne'
      field_simp [hsqrt]
    rw [hpt, integral_const_mul]
  rw [hint, ← gaussIntegralOp_apply, gaussIntegralOp_gaussRKHSBasis hγ k, RKHS.coe_smul,
    Pi.smul_apply, smul_eq_mul, gaussRKHSBasis_apply_fun hγ k t]
  have hsqrt : Real.sqrt (gaussEigenval d γ k) ≠ 0 :=
    (Real.sqrt_pos.mpr (gaussEigenval_pos hγ k)).ne'
  field_simp [hsqrt]

end Papers.arxiv_2306_14239
