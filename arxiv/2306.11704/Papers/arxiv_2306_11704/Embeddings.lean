module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos García-Meixide, Marcos Matabuena,
   "Causal survival embeddings: non-parametric counterfactual inference under censoring",
   arXiv:2306.11704, https://arxiv.org/abs/2306.11704, DOI:
   https://doi.org/10.1177/09622802241311455. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11704.Setup
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding
public import TauCeti.Analysis.PositiveDefinite.Kernel.Universal
public import PaperLib.Analysis.CompletelyMonotone.Schoenberg

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Kernel Mean Embeddings, Counterfactual Embeddings, and Integrated Depth Bands

This module formalizes Section 3.2, Section 3.3, and the population RKHS decomposition in Figure 4
of *Causal survival embeddings: non-parametric counterfactual inference under censoring*
(`arXiv:2306.11704v1`, `Chapter1.tex` lines 278--371 and 887) under standard Lean axioms:

- Bochner kernel mean embeddings (`rkhsMeanEmbedding`) in scalar real reproducing kernel Hilbert
  spaces (`RKHS ℝ H 𝒯 ℝ`), square-root diagonal kernel integrability, reproducing evaluation, and
  the isometric equivalence to `Matrix.PosSemidef.KolmogorovSpace` and
  `Matrix.PosSemidef.kernelMeanEmbedding`.
- Conditional mean embeddings (`condMeanEmbedding`), counterfactual mean embeddings
  (`counterfactualMeanEmbedding`), iterated-expectation identification with
  `rkhsMeanEmbedding H (counterfactualMeasure ...)`, cross-arm identification under conditional
  exogeneity, the RKHS Oaxaca--Blinder decomposition, and universal-kernel injectivity of
  distributional causal effects.
- Statistical depth axioms (`IsStatisticalDepth`, instantiated on `ℝ` via smoothed spatial depth),
  `h`-band profiles (`IsHBandProfile`), `h`-depth (`hDepth`), `h`-integrated depth bands
  (`hIntegratedDepthBand`) and their translation, orthogonal, and affine pushforward properties,
  the `h`-depth / kernel mean embedding identity, and the repaired infinite-dimensional Schoenberg
  radial kernel equivalence.

## Main declarations

- `Papers.arxiv_2306_11704.rkhsMeanEmbedding`, `inner_rkhsMeanEmbedding`,
  `rkhsMeanEmbedding_apply`, `kolmogorovToRKHS`, `kolmogorovToRKHS_kernelMeanEmbedding`
- `Papers.arxiv_2306_11704.condMeanEmbedding`, `counterfactualMeanEmbedding`,
  `counterfactualMeanEmbedding_eq_rkhsMeanEmbedding_counterfactualMeasure`,
  `counterfactualMeanEmbedding_cross`, `rkhs_oaxacaBlinder_decomposition`,
  `rkhsMeanEmbedding_sub_eq_zero_iff_eq`, `counterfactualMeanEmbedding_sub_eq_zero_iff_eq`
- `Papers.arxiv_2306_11704.IsStatisticalDepth`, `smoothedSpatialDepth`,
  `isStatisticalDepth_smoothedSpatialDepth`
- `Papers.arxiv_2306_11704.IsHBandProfile`, `hDepth`, `hIntegratedDepthBand`,
  `hIntegratedDepthBand_affine_map`, `hDepth_eq_rkhsMeanEmbedding_apply`,
  `hDepth_eq_inner_kernelMeanEmbedding`, `radial_kernel_schoenberg_tfae`

## Source correspondence

- `Chapter1.tex` lines 280--301: `rkhsMeanEmbedding`, `integrable_kerFun_one_iff`,
  `condMeanEmbedding`, `counterfactualMeanEmbedding`,
  `counterfactualMeanEmbedding_eq_rkhsMeanEmbedding_counterfactualMeasure`,
  `counterfactualMeanEmbedding_cross`
- `Chapter1.tex` line 887: `rkhs_oaxacaBlinder_decomposition`,
  `rkhsMeanEmbedding_sub_eq_zero_iff_eq`, `counterfactualMeanEmbedding_sub_eq_zero_iff_eq`
- `Chapter1.tex` lines 305--348: `IsStatisticalDepth`, `IsHBandProfile`, `hDepth`,
  `hIntegratedDepthBand`, `hIntegratedDepthBand_add_right`, `hIntegratedDepthBand_affine_map`
- `Chapter1.tex` lines 355--357: `hDepth_eq_rkhsMeanEmbedding_apply`,
  `hDepth_eq_inner_kernelMeanEmbedding`
- `Chapter1.tex` lines 361--368: `radial_kernel_schoenberg_tfae`,
  `radial_kernel_schoenberg_tfae_with_rightContinuity`

## Formalization Notes

- In `Chapter1.tex` lines 361--368 (Theorem 2), Schoenberg's radial kernel equivalence requires
  infinite-dimensionality (`¬ FiniteDimensional ℝ 𝒴`) and right-continuity of `κ` at `0`
  (`ContinuousWithinAt κ (Set.Ici 0) 0`); both hypotheses are made explicit in
  `radial_kernel_schoenberg_tfae`, with counterexamples when either is omitted in `Errata.lean`.
-/

namespace Papers.arxiv_2306_11704

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace ProbabilityTheory ComplexOrder

/-! ### Section 3.2: Scalar RKHS Mean, Conditional Mean, and Counterfactual Mean Embeddings -/

section RKHSMeanEmbeddings

variable {𝒯 : Type*}

/-- Diagonal values of the scalar reproducing kernel `RKHS.kernel H t t 1` are nonnegative. -/
theorem rkhs_kernel_diag_nonneg (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H 𝒯 ℝ] (t : 𝒯) :
    0 ≤ RKHS.kernel H t t 1 := by
  have h := RKHS.kernel_inner (H := H) t t (1 : ℝ) (1 : ℝ)
  simp only [RCLike.inner_apply, conj_trivial, one_mul, real_inner_self_eq_norm_sq] at h
  linarith [sq_nonneg ‖RKHS.kerFun H t 1‖]

/-- Symmetry of the scalar reproducing kernel `RKHS.kernel H s t 1 = RKHS.kernel H t s 1`. -/
theorem rkhs_kernel_symm (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H 𝒯 ℝ] (s t : 𝒯) :
    RKHS.kernel H s t 1 = RKHS.kernel H t s 1 := by
  have h1 := RKHS.kernel_inner (H := H) s t (1 : ℝ) (1 : ℝ)
  have h2 := RKHS.kernel_inner (H := H) t s (1 : ℝ) (1 : ℝ)
  simp only [RCLike.inner_apply, conj_trivial, one_mul] at h1 h2
  rw [h1, h2, real_inner_comm]

/-- Inner product of two canonical feature sections `RKHS.kerFun H s 1` and `RKHS.kerFun H t 1`. -/
theorem inner_kerFun_one (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H 𝒯 ℝ] (s t : 𝒯) :
    ⟪RKHS.kerFun H s 1, RKHS.kerFun H t 1⟫_ℝ = RKHS.kernel H s t 1 := by
  have h := RKHS.kernel_inner (H := H) t s (1 : ℝ) (1 : ℝ)
  simp only [RCLike.inner_apply, conj_trivial, one_mul] at h
  rw [← h, rkhs_kernel_symm H s t]

/-- The norm of the canonical feature section `RKHS.kerFun H t 1` equals
`√(RKHS.kernel H t t 1)`. -/
theorem norm_kerFun_one (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H 𝒯 ℝ] (t : 𝒯) :
    ‖RKHS.kerFun H t 1‖ = Real.sqrt (RKHS.kernel H t t 1) := by
  have hsq : ‖RKHS.kerFun H t 1‖ ^ 2 = RKHS.kernel H t t 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_kerFun_one H t t]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Bochner integrability of the canonical feature map `t ↦ RKHS.kerFun H t 1` is equivalent to
scalar integrability of `t ↦ √(RKHS.kernel H t t 1)` whenever the feature map is almost everywhere
strongly measurable. -/
theorem integrable_kerFun_one_iff (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace 𝒯] [RKHS ℝ H 𝒯 ℝ] {μ : Measure 𝒯}
    (hmeas : AEStronglyMeasurable (fun t ↦ RKHS.kerFun H t 1) μ) :
    Integrable (fun t ↦ RKHS.kerFun H t 1) μ ↔
      Integrable (fun t ↦ Real.sqrt (RKHS.kernel H t t 1)) μ := by
  rw [← integrable_norm_iff hmeas]
  simp_rw [norm_kerFun_one H]

/-- Kernel mean embedding `μ_P = ∫ t, l(t, ·) dP(t)` of a measure `μ` in a scalar real RKHS `H`. -/
noncomputable def rkhsMeanEmbedding (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace 𝒯] [RKHS ℝ H 𝒯 ℝ] (μ : Measure 𝒯) : H :=
  ∫ t, RKHS.kerFun H t 1 ∂μ

/-- Definitional formula for `rkhsMeanEmbedding`. -/
theorem rkhsMeanEmbedding_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace 𝒯] [RKHS ℝ H 𝒯 ℝ] (μ : Measure 𝒯) :
    rkhsMeanEmbedding H μ = ∫ t, RKHS.kerFun H t 1 ∂μ := by
  rfl

/-- Reproducing expectation property `⟪μ_P, f⟫_H = ∫ f(t) dP(t)` for Bochner-integrable feature
maps. -/
theorem inner_rkhsMeanEmbedding (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace 𝒯] [RKHS ℝ H 𝒯 ℝ] {μ : Measure 𝒯}
    (hμ : Integrable (fun t ↦ RKHS.kerFun H t 1) μ) (f : H) :
    ⟪rkhsMeanEmbedding H μ, f⟫_ℝ = ∫ t, f t ∂μ := by
  have hcomm := ((innerSL ℝ f).integral_comp_comm hμ).symm
  rw [real_inner_comm, rkhsMeanEmbedding_def]
  change (innerSL ℝ f) (∫ t, RKHS.kerFun H t 1 ∂μ) = ∫ t, f t ∂μ
  refine hcomm.trans (integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_))
  have hker := RKHS.inner_kerFun (H := H) t (1 : ℝ) f
  simpa only [RCLike.inner_apply, conj_trivial, one_mul, innerSL_apply_apply] using hker

/-- Symmetric form `⟪f, μ_P⟫_H = ∫ f(t) dP(t)` of the reproducing expectation property. -/
theorem inner_rkhsMeanEmbedding_right (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace 𝒯] [RKHS ℝ H 𝒯 ℝ] {μ : Measure 𝒯}
    (hμ : Integrable (fun t ↦ RKHS.kerFun H t 1) μ) (f : H) :
    ⟪f, rkhsMeanEmbedding H μ⟫_ℝ = ∫ t, f t ∂μ := by
  rw [real_inner_comm, inner_rkhsMeanEmbedding H hμ f]

/-- Pointwise kernel integral formula `(μ_P)(s) = ∫ l(s, t) dP(t)`. -/
theorem rkhsMeanEmbedding_apply (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace 𝒯] [RKHS ℝ H 𝒯 ℝ] {μ : Measure 𝒯}
    (hμ : Integrable (fun t ↦ RKHS.kerFun H t 1) μ) (s : 𝒯) :
    rkhsMeanEmbedding H μ s = ∫ t, RKHS.kernel H s t 1 ∂μ := by
  have heval := ((RKHS.eval H s).integral_comp_comm hμ).symm
  rw [rkhsMeanEmbedding_def, ← RKHS.eval_apply (H := H) s (∫ t, RKHS.kerFun H t 1 ∂μ)]
  exact heval.trans (integral_congr_ae (Filter.Eventually.of_forall fun t ↦
    (RKHS.eval_apply s (RKHS.kerFun H t 1)).trans (RKHS.kerFun_apply H t 1 s)))

/-- Pointwise kernel integral formula under the square-root diagonal integrability condition
`∫ √(l(t, t)) dμ(t) < ∞`. -/
theorem rkhsMeanEmbedding_apply_of_integrable_sqrt (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace 𝒯] [RKHS ℝ H 𝒯 ℝ] {μ : Measure 𝒯}
    (hmeas : AEStronglyMeasurable (fun t ↦ RKHS.kerFun H t 1) μ)
    (hsqrt : Integrable (fun t ↦ Real.sqrt (RKHS.kernel H t t 1)) μ) (s : 𝒯) :
    rkhsMeanEmbedding H μ s = ∫ t, RKHS.kernel H s t 1 ∂μ :=
  rkhsMeanEmbedding_apply H ((integrable_kerFun_one_iff H hmeas).mpr hsqrt) s

/-- The scalar reproducing kernel `(s, t) ↦ RKHS.kernel H s t 1` of any real scalar RKHS is
positive semidefinite. -/
theorem posSemidef_rkhsKernelScalar (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H 𝒯 ℝ] :
    Matrix.PosSemidef (fun s t : 𝒯 ↦ RKHS.kernel H s t 1) := by
  rw [TauCeti.posSemidef_iff_finite_sum]
  refine ⟨fun s t ↦ by simp [rkhs_kernel_symm H s t], fun {ι : Type} _ v c ↦ ?_⟩
  have hsum : ∑ i, ∑ j, star (c i) * RKHS.kernel H (v i) (v j) 1 * c j =
      ‖∑ i, c i • RKHS.kerFun H (v i) 1‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, inner_kerFun_one H, star_trivial]
    ring
  rw [hsum]
  exact sq_nonneg _

private lemma dense_span_kerFun_one (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H 𝒯 ℝ] :
    (Submodule.span ℝ (Set.range fun t : 𝒯 ↦ RKHS.kerFun H t 1)).topologicalClosure = ⊤ := by
  have hset : Submodule.span ℝ (Set.range fun t : 𝒯 ↦ RKHS.kerFun H t 1) =
      Submodule.span ℝ {RKHS.kerFun H t v | (t : 𝒯) (v : ℝ)} := by
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨t, rfl⟩
      exact ⟨t, 1, rfl⟩
    · rintro _ ⟨t, v, rfl⟩
      have hv : RKHS.kerFun H t v = v • RKHS.kerFun H t 1 := by
        simpa using (RKHS.kerFun H t).map_smul v (1 : ℝ)
      rw [hv]
      exact Submodule.smul_mem _ v (Submodule.subset_span ⟨t, rfl⟩)
  rw [hset]
  exact RKHS.kerFun_dense (𝕜 := ℝ) (H := H)

/-- Canonical linear isometric equivalence from `hk.KolmogorovSpace` onto any complete scalar real
RKHS `H` whose reproducing kernel equals `k`. -/
noncomputable def kolmogorovToRKHS {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H 𝒯 ℝ] {k : 𝒯 → 𝒯 → ℝ} (hk : Matrix.PosSemidef k)
    (hkeq : ∀ s t : 𝒯, RKHS.kernel H s t 1 = k s t) :
    hk.KolmogorovSpace ≃ₗᵢ[ℝ] H :=
  hk.kolmogorovEquiv (fun t ↦ RKHS.kerFun H t 1)
    (fun s t ↦ by rw [inner_kerFun_one H, hkeq])
    (dense_span_kerFun_one H)

/-- `kolmogorovToRKHS` maps `hk.kolmogorovFeature t` to `RKHS.kerFun H t 1`. -/
@[simp, grind =]
theorem kolmogorovToRKHS_kolmogorovFeature {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H 𝒯 ℝ] {k : 𝒯 → 𝒯 → ℝ}
    (hk : Matrix.PosSemidef k) (hkeq : ∀ s t : 𝒯, RKHS.kernel H s t 1 = k s t) (t : 𝒯) :
    kolmogorovToRKHS hk hkeq (hk.kolmogorovFeature t) = RKHS.kerFun H t 1 :=
  hk.kolmogorovEquiv_apply _ _ _ t

/-- `kolmogorovToRKHS` transports `hk.kernelMeanEmbedding μ` to `rkhsMeanEmbedding H μ` for every
measure `μ`. -/
theorem kolmogorovToRKHS_kernelMeanEmbedding {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace 𝒯] [RKHS ℝ H 𝒯 ℝ]
    {k : 𝒯 → 𝒯 → ℝ} (hk : Matrix.PosSemidef k)
    (hkeq : ∀ s t : 𝒯, RKHS.kernel H s t 1 = k s t) (μ : Measure 𝒯) :
    kolmogorovToRKHS hk hkeq (hk.kernelMeanEmbedding μ) = rkhsMeanEmbedding H μ := by
  rw [hk.kernelMeanEmbedding_def, rkhsMeanEmbedding_def]
  have hcomm := ((kolmogorovToRKHS hk hkeq).toContinuousLinearEquiv.integral_comp_comm
    hk.kolmogorovFeature (μ := μ)).symm
  change (kolmogorovToRKHS hk hkeq).toContinuousLinearEquiv (∫ t, hk.kolmogorovFeature t ∂μ) =
    ∫ t, RKHS.kerFun H t 1 ∂μ
  exact hcomm.trans (integral_congr_ae (Filter.Eventually.of_forall fun t ↦
    kolmogorovToRKHS_kolmogorovFeature hk hkeq t))

/-- Universal-kernel injectivity for `rkhsMeanEmbedding` on a compact metric target space. -/
theorem rkhsMeanEmbedding_inj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MetricSpace 𝒯] [CompactSpace 𝒯] [MeasurableSpace 𝒯] [BorelSpace 𝒯]
    [RKHS ℝ H 𝒯 ℝ] {k : 𝒯 → 𝒯 → ℝ} (hk : Matrix.PosSemidef k)
    (hkeq : ∀ s t : 𝒯, RKHS.kernel H s t 1 = k s t)
    (hkc : Continuous (Function.uncurry k)) (hku : TauCeti.IsUniversalKernel k)
    {μ ν : Measure 𝒯} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    rkhsMeanEmbedding H μ = rkhsMeanEmbedding H ν ↔ μ = ν := by
  rw [← kolmogorovToRKHS_kernelMeanEmbedding hk hkeq μ,
    ← kolmogorovToRKHS_kernelMeanEmbedding hk hkeq ν,
    (kolmogorovToRKHS hk hkeq).injective.eq_iff]
  exact hk.kernelMeanEmbedding_inj hkc hku

/-- Vanishing of the RKHS mean embedding difference characterizes equality of finite measures on a
compact metric space under a continuous universal kernel. -/
theorem rkhsMeanEmbedding_sub_eq_zero_iff_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MetricSpace 𝒯] [CompactSpace 𝒯]
    [MeasurableSpace 𝒯] [BorelSpace 𝒯] [RKHS ℝ H 𝒯 ℝ] {k : 𝒯 → 𝒯 → ℝ}
    (hk : Matrix.PosSemidef k) (hkeq : ∀ s t : 𝒯, RKHS.kernel H s t 1 = k s t)
    (hkc : Continuous (Function.uncurry k)) (hku : TauCeti.IsUniversalKernel k)
    {μ ν : Measure 𝒯} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    rkhsMeanEmbedding H μ - rkhsMeanEmbedding H ν = 0 ↔ μ = ν := by
  rw [sub_eq_zero]
  exact rkhsMeanEmbedding_inj hk hkeq hkc hku

end RKHSMeanEmbeddings

section CounterfactualMeanEmbeddings

variable {Ω 𝒯 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]

/-- Conditional mean embedding `μ_{T^b | X^b = x} = ∫ l(t, ·) dP_{T^b | X^b = x}(t)` in a scalar
real RKHS `H` associated with treatment arm `Z = b`. -/
noncomputable def condMeanEmbedding (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace 𝒯] [StandardBorelSpace 𝒯] [Nonempty 𝒯] [RKHS ℝ H 𝒯 ℝ]
    (P : Measure Ω) (Z : Ω → Bool) (T : Ω → 𝒯) (X : Ω → 𝒳) (b : Bool) (x : 𝒳) : H :=
  rkhsMeanEmbedding H (ProbabilityTheory.condDistrib T X (armMeasure P Z b) x)

/-- Definitional formula for `condMeanEmbedding`. -/
theorem condMeanEmbedding_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace 𝒯] [StandardBorelSpace 𝒯] [Nonempty 𝒯] [RKHS ℝ H 𝒯 ℝ]
    (P : Measure Ω) (Z : Ω → Bool) (T : Ω → 𝒯) (X : Ω → 𝒳) (b : Bool) :
    condMeanEmbedding H P Z T X b = fun x ↦
      rkhsMeanEmbedding H (ProbabilityTheory.condDistrib T X (armMeasure P Z b) x) := by
  rfl

/-- Pointwise evaluation `(μ_{T^b | X^b = x})(s) = ∫ l(s, t) dP_{T^b | X^b = x}(t)`. -/
theorem condMeanEmbedding_eval (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace 𝒯] [StandardBorelSpace 𝒯] [Nonempty 𝒯] [RKHS ℝ H 𝒯 ℝ]
    (P : Measure Ω) (Z : Ω → Bool) (T : Ω → 𝒯) (X : Ω → 𝒳) (b : Bool) (x : 𝒳)
    (hint : Integrable (fun t ↦ RKHS.kerFun H t 1)
      (ProbabilityTheory.condDistrib T X (armMeasure P Z b) x))
    (s : 𝒯) :
    condMeanEmbedding H P Z T X b x s =
      ∫ t, RKHS.kernel H s t 1 ∂(ProbabilityTheory.condDistrib T X (armMeasure P Z b) x) :=
  rkhsMeanEmbedding_apply H hint s

/-- Counterfactual mean embedding `μ_{T⟨b|c⟩} = ∫ μ_{T^b | X^b = x} dP_{X^c}(x) ∈ H` obtained by
averaging the arm-`b` conditional mean embedding against the arm-`c` covariate marginal. Here
`b = false, c = true` represents `μ_{T⟨0|1⟩}` and `b = true, c = false` represents
`μ_{T⟨1|0⟩}`. -/
noncomputable def counterfactualMeanEmbedding (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace 𝒯] [StandardBorelSpace 𝒯]
    [Nonempty 𝒯] [RKHS ℝ H 𝒯 ℝ]
    (P : Measure Ω) (Z : Ω → Bool) (T : Ω → 𝒯) (X : Ω → 𝒳) (b c : Bool) : H :=
  ∫ x, condMeanEmbedding H P Z T X b x ∂((armMeasure P Z c).map X)

/-- Definitional formula for `counterfactualMeanEmbedding`. -/
theorem counterfactualMeanEmbedding_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace 𝒯] [StandardBorelSpace 𝒯] [Nonempty 𝒯] [RKHS ℝ H 𝒯 ℝ]
    (P : Measure Ω) (Z : Ω → Bool) (T : Ω → 𝒯) (X : Ω → 𝒳) (b c : Bool) :
    counterfactualMeanEmbedding H P Z T X b c =
      ∫ x, condMeanEmbedding H P Z T X b x ∂((armMeasure P Z c).map X) := by
  rfl

/-- Iterated-expectation representation of the counterfactual mean embedding:
`μ_{T⟨b|c⟩} = ∫ l(t, ·) dP_{T⟨b|c⟩}(t) = rkhsMeanEmbedding H (counterfactualMeasure P Z T X b c)`
whenever the feature map is Bochner-integrable under `counterfactualMeasure P Z T X b c`. -/
theorem counterfactualMeanEmbedding_eq_rkhsMeanEmbedding_counterfactualMeasure
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℝ ℝ]
    (P : Measure Ω) (Z : Ω → Bool) (T : Ω → ℝ) (X : Ω → 𝒳) (b c : Bool)
    (hint : Integrable (fun t ↦ RKHS.kerFun H t 1) (counterfactualMeasure P Z T X b c)) :
    counterfactualMeanEmbedding H P Z T X b c =
      rkhsMeanEmbedding H (counterfactualMeasure P Z T X b c) := by
  let κ := ProbabilityTheory.condDistrib T X (armMeasure P Z b)
  let ν := (armMeasure P Z c).map X
  rw [counterfactualMeanEmbedding_def, rkhsMeanEmbedding_def]
  rw [counterfactualMeasure_def] at hint ⊢
  change (∫ x, ∫ t, RKHS.kerFun H t 1 ∂(κ x) ∂ν) = ∫ t, RKHS.kerFun H t 1 ∂(ν.bind κ)
  exact (Measure.integral_bind κ.aemeasurable hint).symm

/-- Iterated-expectation representation under the square-root diagonal kernel integrability
condition `∫ √(l(t, t)) dP_{T⟨b|c⟩}(t) < ∞`. -/
theorem counterfactualMeanEmbedding_eq_rkhsMeanEmbedding_of_integrable_sqrt
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℝ ℝ]
    (P : Measure Ω) (Z : Ω → Bool) (T : Ω → ℝ) (X : Ω → 𝒳) (b c : Bool)
    (hmeas : AEStronglyMeasurable (fun t ↦ RKHS.kerFun H t 1)
      (counterfactualMeasure P Z T X b c))
    (hsqrt : Integrable (fun t ↦ Real.sqrt (RKHS.kernel H t t 1))
      (counterfactualMeasure P Z T X b c)) :
    counterfactualMeanEmbedding H P Z T X b c =
      rkhsMeanEmbedding H (counterfactualMeasure P Z T X b c) :=
  counterfactualMeanEmbedding_eq_rkhsMeanEmbedding_counterfactualMeasure H P Z T X b c
    ((integrable_kerFun_one_iff H hmeas).mpr hsqrt)

/-- Pointwise evaluation `(μ_{T⟨b|c⟩})(s) = ∫ l(s, t) dP_{T⟨b|c⟩}(t)`. -/
theorem counterfactualMeanEmbedding_eval (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℝ ℝ] (P : Measure Ω) (Z : Ω → Bool) (T : Ω → ℝ) (X : Ω → 𝒳)
    (b c : Bool)
    (hint : Integrable (fun t ↦ RKHS.kerFun H t 1) (counterfactualMeasure P Z T X b c))
    (s : ℝ) :
    counterfactualMeanEmbedding H P Z T X b c s =
      ∫ t, RKHS.kernel H s t 1 ∂(counterfactualMeasure P Z T X b c) := by
  have heq := counterfactualMeanEmbedding_eq_rkhsMeanEmbedding_counterfactualMeasure
    H P Z T X b c hint
  rw [heq]
  exact rkhsMeanEmbedding_apply H hint s

/-- Diagonal counterfactual mean embedding identification: `μ_{T⟨b|b⟩}` equals the RKHS mean
embedding of the arm-`b` potential survival law `(armMeasure P Z b).map (Tpot b)`. -/
theorem counterfactualMeanEmbedding_self (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℝ ℝ] {P : Measure Ω} {Z : Ω → Bool} (hZ : Measurable Z)
    (Tpot : Bool → Ω → ℝ) {X : Ω → 𝒳} (hX : Measurable X) (b : Bool) (hTb : Measurable (Tpot b))
    (hint : Integrable (fun t ↦ RKHS.kerFun H t 1) ((armMeasure P Z b).map (Tpot b))) :
    counterfactualMeanEmbedding H P Z (realizedTime Z Tpot) X b b =
      rkhsMeanEmbedding H ((armMeasure P Z b).map (Tpot b)) := by
  have hmeas_eq := counterfactualMeasure_self (P := P) hZ Tpot hX b hTb
  have hint' : Integrable (fun t ↦ RKHS.kerFun H t 1)
      (counterfactualMeasure P Z (realizedTime Z Tpot) X b b) := by
    rwa [hmeas_eq]
  rw [counterfactualMeanEmbedding_eq_rkhsMeanEmbedding_counterfactualMeasure H P Z
    (realizedTime Z Tpot) X b b hint', hmeas_eq]

/-- Cross-arm counterfactual mean embedding identification: under conditional exogeneity
`Tpot b ⟂ᵢ[X; P] Z` and covariate absolute continuity
`(armMeasure P Z c).map X ≪ (armMeasure P Z b).map X`, `μ_{T⟨b|c⟩}` equals the RKHS mean embedding
of `(armMeasure P Z c).map (Tpot b)` (valid both for `(false, true)` and `(true, false)`). -/
theorem counterfactualMeanEmbedding_cross (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℝ ℝ] [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Z : Ω → Bool} (hZ : Measurable Z) (Tpot : Bool → Ω → ℝ) {X : Ω → 𝒳} (hX : Measurable X)
    {b c : Bool} (hTb : Measurable (Tpot b)) (hInd : Tpot b ⟂ᵢ[X, hX; P] Z)
    (hac : (armMeasure P Z c).map X ≪ (armMeasure P Z b).map X)
    (hint : Integrable (fun t ↦ RKHS.kerFun H t 1) ((armMeasure P Z c).map (Tpot b))) :
    counterfactualMeanEmbedding H P Z (realizedTime Z Tpot) X b c =
      rkhsMeanEmbedding H ((armMeasure P Z c).map (Tpot b)) := by
  have hmeas_eq := counterfactualMeasure_cross (P := P) hZ Tpot hX hTb hInd hac
  have hint' : Integrable (fun t ↦ RKHS.kerFun H t 1)
      (counterfactualMeasure P Z (realizedTime Z Tpot) X b c) := by
    rwa [hmeas_eq]
  rw [counterfactualMeanEmbedding_eq_rkhsMeanEmbedding_counterfactualMeasure H P Z
    (realizedTime Z Tpot) X b c hint', hmeas_eq]

/-- Oaxaca--Blinder decomposition on the RKHS counterfactual mean embedding scale:
`(μ_{T⟨0|0⟩} - μ_{T⟨0|1⟩}) + (μ_{T⟨0|1⟩} - μ_{T⟨1|1⟩}) = μ_{T⟨0|0⟩} - μ_{T⟨1|1⟩}`,
identifying the sum of the composition and treated RKHS effects with the realized arm difference
`μ_{T̃⁰|Z=0} - μ_{T̃¹|Z=1}`. -/
theorem rkhs_oaxacaBlinder_decomposition (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℝ ℝ] {P : Measure Ω} {Z : Ω → Bool} (hZ : Measurable Z)
    (Tpot : Bool → Ω → ℝ) {X : Ω → 𝒳} (hX : Measurable X) (hT0 : Measurable (Tpot false))
    (hT1 : Measurable (Tpot true))
    (hint0 : Integrable (fun t ↦ RKHS.kerFun H t 1) ((armMeasure P Z false).map (Tpot false)))
    (hint1 : Integrable (fun t ↦ RKHS.kerFun H t 1) ((armMeasure P Z true).map (Tpot true))) :
    (counterfactualMeanEmbedding H P Z (realizedTime Z Tpot) X false false -
        counterfactualMeanEmbedding H P Z (realizedTime Z Tpot) X false true) +
      (counterfactualMeanEmbedding H P Z (realizedTime Z Tpot) X false true -
        counterfactualMeanEmbedding H P Z (realizedTime Z Tpot) X true true) =
      counterfactualMeanEmbedding H P Z (realizedTime Z Tpot) X false false -
        counterfactualMeanEmbedding H P Z (realizedTime Z Tpot) X true true ∧
      counterfactualMeanEmbedding H P Z (realizedTime Z Tpot) X false false -
        counterfactualMeanEmbedding H P Z (realizedTime Z Tpot) X true true =
      rkhsMeanEmbedding H ((armMeasure P Z false).map (Tpot false)) -
        rkhsMeanEmbedding H ((armMeasure P Z true).map (Tpot true)) := by
  refine ⟨sub_add_sub_cancel _ _ _, ?_⟩
  rw [counterfactualMeanEmbedding_self H hZ Tpot hX false hT0 hint0,
    counterfactualMeanEmbedding_self H hZ Tpot hX true hT1 hint1]

/-- Universal-kernel characterization of zero distributional counterfactual shift on a compact
metric target space `𝒯`: for any continuous universal kernel `k` on `𝒯`, the counterfactual mean
embedding difference vanishes if and only if the underlying counterfactual distributions coincide
(specializing to `(false, false)` vs `(false, true)` for zero covariate-shift effect and
`(false, true)` vs `(true, true)` for zero distributional treatment effect on the treated). -/
theorem counterfactualMeanEmbedding_sub_eq_zero_iff_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MetricSpace 𝒯] [CompactSpace 𝒯]
    [MeasurableSpace 𝒯] [BorelSpace 𝒯] [StandardBorelSpace 𝒯] [Nonempty 𝒯] [RKHS ℝ H 𝒯 ℝ]
    {k : 𝒯 → 𝒯 → ℝ} (hk : Matrix.PosSemidef k)
    (hkeq : ∀ s t : 𝒯, RKHS.kernel H s t 1 = k s t)
    (hkc : Continuous (Function.uncurry k)) (hku : TauCeti.IsUniversalKernel k)
    (P : Measure Ω) (Z : Ω → Bool) (T : Ω → 𝒯) (X : Ω → 𝒳) (b₁ c₁ b₂ c₂ : Bool) :
    let μ₁ := ProbabilityTheory.condDistrib T X (armMeasure P Z b₁) ∘ₘ ((armMeasure P Z c₁).map X)
    let μ₂ := ProbabilityTheory.condDistrib T X (armMeasure P Z b₂) ∘ₘ ((armMeasure P Z c₂).map X)
    counterfactualMeanEmbedding H P Z T X b₁ c₁ - counterfactualMeanEmbedding H P Z T X b₂ c₂ = 0 ↔
      μ₁ = μ₂ := by
  intro μ₁ μ₂
  let e := (kolmogorovToRKHS hk hkeq).toContinuousLinearEquiv.toContinuousLinearMap
  have hfeat : ∀ ν : Measure 𝒯, [IsFiniteMeasure ν] →
      Integrable (fun t ↦ RKHS.kerFun H t 1) ν := fun ν _ ↦ by
    have hintK := hk.integrable_kolmogorovFeature hkc ν
    have hmap := e.integrable_comp hintK
    refine hmap.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    exact kolmogorovToRKHS_kolmogorovFeature hk hkeq t
  have h1 : counterfactualMeanEmbedding H P Z T X b₁ c₁ = rkhsMeanEmbedding H μ₁ := by
    let κ := ProbabilityTheory.condDistrib T X (armMeasure P Z b₁)
    let ν := (armMeasure P Z c₁).map X
    have : IsFiniteMeasure μ₁ := by dsimp [μ₁]; infer_instance
    rw [counterfactualMeanEmbedding_def, rkhsMeanEmbedding_def]
    change (∫ x, ∫ t, RKHS.kerFun H t 1 ∂(κ x) ∂ν) = ∫ t, RKHS.kerFun H t 1 ∂(ν.bind κ)
    exact (Measure.integral_bind κ.aemeasurable (hfeat μ₁)).symm
  have h2 : counterfactualMeanEmbedding H P Z T X b₂ c₂ = rkhsMeanEmbedding H μ₂ := by
    let κ := ProbabilityTheory.condDistrib T X (armMeasure P Z b₂)
    let ν := (armMeasure P Z c₂).map X
    have : IsFiniteMeasure μ₂ := by dsimp [μ₂]; infer_instance
    rw [counterfactualMeanEmbedding_def, rkhsMeanEmbedding_def]
    change (∫ x, ∫ t, RKHS.kerFun H t 1 ∂(κ x) ∂ν) = ∫ t, RKHS.kerFun H t 1 ∂(ν.bind κ)
    exact (Measure.integral_bind κ.aemeasurable (hfeat μ₂)).symm
  have : IsFiniteMeasure μ₁ := by dsimp [μ₁]; infer_instance
  have : IsFiniteMeasure μ₂ := by dsimp [μ₂]; infer_instance
  rw [h1, h2]
  exact rkhsMeanEmbedding_sub_eq_zero_iff_eq hk hkeq hkc hku

end CounterfactualMeanEmbeddings

/-! ### Section 3.3: Statistical Depth, `h`-Depth Bands, and Radial Kernel Theorems -/

section StatisticalDepthAndHBands

/-- Axiomatic statistical depth functional `D : 𝒴 → ProbabilityMeasure 𝒴 → ℝ` on a normed space `𝒴`,
collecting nonnegativity and Properties P-1 through P-6:
- `nonneg`: `0 ≤ D y P`;
- `isometry_invariant` (P-1): invariance under isometric transformations of `𝒴`;
- `center_maximal` (P-2): maximality at a center of central symmetry `c`;
- `ray_antitone` (P-3): monotonicity along rays emanating from any deepest point `c`;
- `upperSemicontinuous` (P-4): upper semicontinuity in `y ∈ 𝒴`;
- `tendsto_zero_cobounded` (P-5): vanishing as `‖y‖ → ∞` (`Bornology.cobounded 𝒴`);
- `continuous_measure` (P-6): weak continuity on `ProbabilityMeasure 𝒴`. -/
structure IsStatisticalDepth {𝒴 : Type*} [NormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴]
    [MeasurableSpace 𝒴] [BorelSpace 𝒴] (D : 𝒴 → ProbabilityMeasure 𝒴 → ℝ) : Prop where
  nonneg : ∀ (y : 𝒴) (P : ProbabilityMeasure 𝒴), 0 ≤ D y P
  isometry_invariant : ∀ {f : 𝒴 → 𝒴} (_hf : Isometry f) (y : 𝒴) (P : ProbabilityMeasure 𝒴),
    D (f y) (P.map f) = D y P
  center_maximal : ∀ (c : 𝒴) (P : ProbabilityMeasure 𝒴),
    (P : Measure 𝒴).map (fun z ↦ (2 : ℝ) • c - z) = (P : Measure 𝒴) → ∀ y : 𝒴, D y P ≤ D c P
  ray_antitone : ∀ (c : 𝒴) (P : ProbabilityMeasure 𝒴),
    (∀ z : 𝒴, D z P ≤ D c P) →
      ∀ (y : 𝒴) ⦃θ : ℝ⦄, θ ∈ Set.Icc (0 : ℝ) 1 → D y P ≤ D (c + θ • (y - c)) P
  upperSemicontinuous : ∀ P : ProbabilityMeasure 𝒴, UpperSemicontinuous (fun y ↦ D y P)
  tendsto_zero_cobounded : ∀ P : ProbabilityMeasure 𝒴,
    Tendsto (fun y ↦ D y P) (Bornology.cobounded 𝒴) (𝓝 0)
  continuous_measure : ∀ y : 𝒴, Continuous (fun P : ProbabilityMeasure 𝒴 ↦ D y P)

/-- Smooth spatial sign `u ↦ u / √(1 + u²)` used to construct a globally well-defined statistical
depth on `ℝ`. -/
private noncomputable def smoothSign (u : ℝ) : ℝ :=
  u / Real.sqrt (1 + u ^ 2)

private lemma smoothSign_neg (u : ℝ) : smoothSign (-u) = -smoothSign u := by
  simp [smoothSign, neg_div]

private lemma abs_smoothSign_lt_one (u : ℝ) : |smoothSign u| < 1 := by
  have hpos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [smoothSign, abs_div, abs_of_pos hpos, div_lt_one hpos]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)

private lemma abs_smoothSign_le_one (u : ℝ) : |smoothSign u| ≤ 1 :=
  (abs_smoothSign_lt_one u).le

private lemma continuous_smoothSign : Continuous smoothSign := by
  refine continuous_id.div (Real.continuous_sqrt.comp (by fun_prop)) fun u ↦ ?_
  exact (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma smoothSign_lt_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    smoothSign a < smoothSign b := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hsq : a ^ 2 < b ^ 2 := by nlinarith
  have hfrac : a ^ 2 * (1 + b ^ 2) < b ^ 2 * (1 + a ^ 2) := by linarith
  have hsa : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsb : 0 < Real.sqrt (1 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [smoothSign, smoothSign, div_lt_div_iff₀ hsa hsb]
  have hlhs : 0 ≤ a * Real.sqrt (1 + b ^ 2) := mul_nonneg ha hsb.le
  have hrhs : 0 ≤ b * Real.sqrt (1 + a ^ 2) := mul_nonneg hb.le hsa.le
  rw [← sq_lt_sq₀ hlhs hrhs, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  exact hfrac

private lemma strictMono_smoothSign : StrictMono smoothSign := by
  intro a b hab
  by_cases ha : 0 ≤ a
  · exact smoothSign_lt_of_nonneg ha hab
  · push Not at ha
    by_cases hb : 0 ≤ b
    · have h1 : smoothSign a < 0 :=
        div_neg_of_neg_of_pos ha (Real.sqrt_pos.mpr (by positivity))
      have h2 : 0 ≤ smoothSign b := div_nonneg hb (Real.sqrt_nonneg _)
      linarith
    · push Not at hb
      have hneg := smoothSign_lt_of_nonneg (by linarith : 0 ≤ -b) (by linarith : -b < -a)
      rw [smoothSign_neg, smoothSign_neg] at hneg
      linarith

private lemma tendsto_smoothSign_atTop : Tendsto smoothSign atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  refine ⟨max 1 (M : ℝ), fun u hu ↦ ?_⟩
  have hu1 : 1 ≤ u := le_trans (le_max_left _ _) hu
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hsqrt_pos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hdiff : |smoothSign u - 1| ≤ 1 / u := by
    have hle : u ≤ Real.sqrt (1 + u ^ 2) :=
      calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq hu_pos.le).symm
        _ ≤ Real.sqrt (1 + u ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have hsub : Real.sqrt (1 + u ^ 2) - u ≤ 1 := by
      have hprod : (Real.sqrt (1 + u ^ 2) - u) * (Real.sqrt (1 + u ^ 2) + u) = 1 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ 1 + u ^ 2 by positivity)]
      nlinarith
    rw [smoothSign, show |u / Real.sqrt (1 + u ^ 2) - 1| =
      (Real.sqrt (1 + u ^ 2) - u) / Real.sqrt (1 + u ^ 2) by
      rw [div_sub_one hsqrt_pos.ne', abs_div, abs_of_pos hsqrt_pos, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hle)]]
    exact (div_le_div_of_nonneg_right hsub hsqrt_pos.le).trans
      (one_div_le_one_div_of_le hu_pos hle)
  rw [Real.dist_eq]
  have huM : (M : ℝ) ≤ u := le_trans (le_max_right _ _) hu
  have hM_pos : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  have h1u : 1 / u < ε :=
    calc 1 / u ≤ 1 / (M : ℝ) := one_div_le_one_div_of_le hM_pos huM
      _ < ε := (div_lt_iff₀ hM_pos).mpr (by have := (div_lt_iff₀ hε).mp hM; linarith)
  exact lt_of_le_of_lt hdiff h1u

private lemma tendsto_smoothSign_atBot : Tendsto smoothSign atBot (𝓝 (-1)) := by
  have hcomp := tendsto_smoothSign_atTop.neg.comp tendsto_neg_atBot_atTop
  refine hcomp.congr fun u ↦ ?_
  simp [smoothSign_neg]

private lemma isometry_real_eq_add_or_neg_add {f : ℝ → ℝ} (hf : Isometry f) :
    (∃ a : ℝ, ∀ z : ℝ, f z = z + a) ∨ (∃ a : ℝ, ∀ z : ℝ, f z = -z + a) := by
  have hd01 : |f 1 - f 0| = 1 := by simpa [Real.dist_eq] using hf.dist_eq 1 0
  have hd : ∀ z : ℝ, (f z - f 0) ^ 2 = z ^ 2 ∧ (f z - f 1) ^ 2 = (z - 1) ^ 2 := fun z ↦ by
    have h0 : |f z - f 0| = |z - 0| := by simpa [Real.dist_eq] using hf.dist_eq z 0
    have h1 : |f z - f 1| = |z - 1| := by simpa [Real.dist_eq] using hf.dist_eq z 1
    exact ⟨by rw [← sq_abs, h0, sub_zero, sq_abs], by rw [← sq_abs, h1, sq_abs]⟩
  have hlin : ∀ z : ℝ, (f 1 - f 0) * (f z - f 0) = z := fun z ↦ by
    obtain ⟨h0, h1⟩ := hd z
    have h01 : (f 1 - f 0) ^ 2 = 1 := by rw [← sq_abs, hd01, one_pow]
    nlinarith
  rcases eq_or_eq_neg_of_abs_eq hd01 with hpos | hneg
  · left
    refine ⟨f 0, fun z ↦ ?_⟩
    have hz := hlin z
    rw [hpos, one_mul] at hz
    linarith
  · right
    refine ⟨f 0, fun z ↦ ?_⟩
    have hz := hlin z
    rw [hneg] at hz
    linarith

/-- Smoothed spatial depth `D(y, P) = 1 - |∫ (y - z) / √(1 + (y - z)²) dP(z)|` on `ℝ`. -/
noncomputable def smoothedSpatialDepth (y : ℝ) (P : ProbabilityMeasure ℝ) : ℝ :=
  1 - |∫ z, smoothSign (y - z) ∂(P : Measure ℝ)|

/-- Definitional formula for `smoothedSpatialDepth`. -/
theorem smoothedSpatialDepth_def (y : ℝ) (P : ProbabilityMeasure ℝ) :
    smoothedSpatialDepth y P =
      1 - |∫ z, (y - z) / Real.sqrt (1 + (y - z) ^ 2) ∂(P : Measure ℝ)| := by
  rfl

private lemma integrable_smoothSign_sub (y : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun z ↦ smoothSign (y - z)) μ :=
  Integrable.of_bound
    (continuous_smoothSign.comp (continuous_const.sub continuous_id)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]; exact abs_smoothSign_le_one _)

/-- Non-vacuity theorem: `smoothedSpatialDepth` satisfies all axioms of `IsStatisticalDepth` on
the genuine real line `ℝ`. -/
theorem isStatisticalDepth_smoothedSpatialDepth : IsStatisticalDepth smoothedSpatialDepth := by
  let g : ℝ → ProbabilityMeasure ℝ → ℝ := fun y P ↦
    ∫ z, smoothSign (y - z) ∂(P : Measure ℝ)
  have hg_cont : ∀ P : ProbabilityMeasure ℝ, Continuous (fun y ↦ g y P) := fun P ↦ by
    refine continuous_of_dominated
      (fun y ↦ (continuous_smoothSign.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (fun y ↦ Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]; exact abs_smoothSign_le_one _)
      (integrable_const (μ := (P : Measure ℝ)) (1 : ℝ))
      (Filter.Eventually.of_forall fun z ↦
        continuous_smoothSign.comp (continuous_id.sub continuous_const))
  have hg_mono : ∀ P : ProbabilityMeasure ℝ, Monotone (fun y ↦ g y P) := fun P y₁ y₂ hy ↦
    integral_mono (integrable_smoothSign_sub y₁ P) (integrable_smoothSign_sub y₂ P)
      fun z ↦ strictMono_smoothSign.monotone (sub_le_sub_right hy z)
  have hg_top : ∀ P : ProbabilityMeasure ℝ, Tendsto (fun y ↦ g y P) atTop (𝓝 1) := fun P ↦ by
    have hdct := tendsto_integral_filter_of_dominated_convergence (μ := (P : Measure ℝ))
      (fun _ : ℝ ↦ (1 : ℝ))
      (Filter.Eventually.of_forall fun y ↦
        (continuous_smoothSign.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]; exact abs_smoothSign_le_one _)
      (integrable_const (μ := (P : Measure ℝ)) (1 : ℝ))
      (Filter.Eventually.of_forall fun z ↦
        tendsto_smoothSign_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds))
    simpa [g] using hdct
  have hg_bot : ∀ P : ProbabilityMeasure ℝ, Tendsto (fun y ↦ g y P) atBot (𝓝 (-1)) := fun P ↦ by
    have hdct := tendsto_integral_filter_of_dominated_convergence (μ := (P : Measure ℝ))
      (fun _ : ℝ ↦ (1 : ℝ))
      (Filter.Eventually.of_forall fun y ↦
        (continuous_smoothSign.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]; exact abs_smoothSign_le_one _)
      (integrable_const (μ := (P : Measure ℝ)) (1 : ℝ))
      (Filter.Eventually.of_forall fun z ↦
        tendsto_smoothSign_atBot.comp (tendsto_id.atBot_add tendsto_const_nhds))
    simpa [g] using hdct
  refine
    { nonneg := fun y P ↦ ?_
      isometry_invariant := fun {f} hf y P ↦ ?_
      center_maximal := fun c P hsym y ↦ ?_
      ray_antitone := fun c P hmax y θ hθ ↦ ?_
      upperSemicontinuous := fun P ↦ ?_
      tendsto_zero_cobounded := fun P ↦ ?_
      continuous_measure := fun y ↦ ?_ }
  · have hbound : |g y P| ≤ 1 :=
      calc |g y P| ≤ ∫ z, |smoothSign (y - z)| ∂(P : Measure ℝ) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂(P : Measure ℝ) :=
            integral_mono (integrable_smoothSign_sub y P).abs (integrable_const 1)
              fun _ ↦ abs_smoothSign_le_one _
        _ = 1 := by simp
    linarith [show smoothedSpatialDepth y P = 1 - |g y P| from rfl]
  · simp only [smoothedSpatialDepth, ProbabilityMeasure.toMeasure_map]
    have hmap : ∫ z, smoothSign (f y - z) ∂((P : Measure ℝ).map f) =
        ∫ z, smoothSign (f y - f z) ∂(P : Measure ℝ) :=
      integral_map hf.continuous.aemeasurable
        (continuous_smoothSign.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    rw [hmap]
    rcases isometry_real_eq_add_or_neg_add hf with ⟨a, ha⟩ | ⟨a, ha⟩
    · have heq : (fun z ↦ smoothSign (f y - f z)) = fun z ↦ smoothSign (y - z) := by
        ext z; rw [ha y, ha z]; ring_nf
      rw [heq]
    · have heq : (fun z ↦ smoothSign (f y - f z)) = fun z ↦ -smoothSign (y - z) := by
        ext z; rw [ha y, ha z, show -y + a - (-z + a) = -(y - z) by ring, smoothSign_neg]
      rw [heq, integral_neg, abs_neg]
  · have hzero : g c P = 0 := by
      have hmeas_sym : Measurable (fun z : ℝ ↦ (2 : ℝ) • c - z) := by fun_prop
      have hmap : ∫ z, smoothSign (c - z) ∂((P : Measure ℝ).map (fun z ↦ (2 : ℝ) • c - z)) =
          ∫ z, smoothSign (c - ((2 : ℝ) • c - z)) ∂(P : Measure ℝ) :=
        integral_map hmeas_sym.aemeasurable
          (continuous_smoothSign.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      have h1 : g c P = ∫ z, smoothSign (c - z) ∂((P : Measure ℝ).map (fun z ↦ (2 : ℝ) • c - z)) :=
        congrArg (fun μ : Measure ℝ ↦ ∫ z, smoothSign (c - z) ∂μ) hsym.symm
      rw [hmap] at h1
      have h2 : (fun z : ℝ ↦ smoothSign (c - ((2 : ℝ) • c - z))) =
          fun z ↦ -smoothSign (c - z) := by
        ext z
        have hsub : c - ((2 : ℝ) • c - z) = -(c - z) := by simp [smul_eq_mul]; ring
        rw [hsub, smoothSign_neg]
      rw [h2, integral_neg] at h1
      linarith
    change 1 - |g y P| ≤ 1 - |g c P|
    rw [hzero, abs_zero, sub_zero]
    linarith [abs_nonneg (g y P)]
  · have hex_zero : ∃ c₀ : ℝ, g c₀ P = 0 := by
      rcases eventually_atBot.mp ((hg_bot P).eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
        with ⟨a, ha⟩
      rcases eventually_atTop.mp ((hg_top P).eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
        with ⟨b, hb⟩
      set A := min a b
      set B := max a b
      have hAB : A ≤ B := le_trans (min_le_left a b) (le_max_left a b)
      have hA_neg : g A P ≤ 0 := (ha A (min_le_left a b)).le
      have hB_pos : 0 ≤ g B P := (hb B (le_max_right a b)).le
      obtain ⟨c₀, _, hc₀⟩ := intermediate_value_Icc hAB (hg_cont P).continuousOn ⟨hA_neg, hB_pos⟩
      exact ⟨c₀, hc₀⟩
    obtain ⟨c₀, hc₀⟩ := hex_zero
    have hc_zero : g c P = 0 := by
      have hle := hmax c₀
      change 1 - |g c₀ P| ≤ 1 - |g c P| at hle
      rw [hc₀, abs_zero, sub_zero] at hle
      exact abs_nonpos_iff.mp (by linarith)
    rcases hθ with ⟨hθ0, hθ1⟩
    change 1 - |g y P| ≤ 1 - |g (c + θ • (y - c)) P|
    simp only [smul_eq_mul]
    rcases le_total c y with hcy | hyc
    · have h1 : c ≤ c + θ * (y - c) := by nlinarith
      have h2 : c + θ * (y - c) ≤ y := by nlinarith
      have hg1 : 0 ≤ g (c + θ * (y - c)) P := hc_zero ▸ hg_mono P h1
      have hg2 : g (c + θ * (y - c)) P ≤ g y P := hg_mono P h2
      rw [abs_of_nonneg hg1, abs_of_nonneg (hg1.trans hg2)]
      linarith
    · have h1 : y ≤ c + θ * (y - c) := by nlinarith
      have h2 : c + θ * (y - c) ≤ c := by nlinarith
      have hg2 : g (c + θ * (y - c)) P ≤ 0 := hc_zero ▸ hg_mono P h2
      have hg1 : g y P ≤ g (c + θ * (y - c)) P := hg_mono P h1
      rw [abs_of_nonpos hg2, abs_of_nonpos (hg1.trans hg2)]
      linarith
  · exact (continuous_const.sub (hg_cont P).abs).upperSemicontinuous
  · have htop_d : Tendsto (fun y ↦ 1 - |g y P|) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((continuous_abs.tendsto 1).comp (hg_top P))
    have hbot_d : Tendsto (fun y ↦ 1 - |g y P|) atBot (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((continuous_abs.tendsto (-1)).comp (hg_bot P))
    rw [Metric.tendsto_nhds]
    intro ε hε
    rcases eventually_atTop.mp (Metric.tendsto_nhds.mp htop_d ε hε) with ⟨M₁, hM₁⟩
    rcases eventually_atBot.mp (Metric.tendsto_nhds.mp hbot_d ε hε) with ⟨M₂, hM₂⟩
    set R := max M₁ (-M₂)
    have hcob : ∀ᶠ y : ℝ in Bornology.cobounded ℝ, R ≤ ‖y‖ :=
      tendsto_norm_cobounded_atTop.eventually_ge_atTop R
    refine hcob.mono fun y hy ↦ ?_
    rw [Real.norm_eq_abs] at hy
    rcases le_abs.mp hy with hy_pos | hy_neg
    · exact hM₁ y (le_trans (le_max_left M₁ (-M₂)) hy_pos)
    · exact hM₂ y (by linarith [le_max_right M₁ (-M₂)])
  · let bcf : BoundedContinuousFunction ℝ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun z ↦ smoothSign (y - z))
        (continuous_smoothSign.comp (continuous_const.sub continuous_id))
        1 (fun z ↦ by rw [Real.norm_eq_abs]; exact abs_smoothSign_le_one _)
    have hint_cont : Continuous (fun P : ProbabilityMeasure ℝ ↦ ∫ z, bcf z ∂(P : Measure ℝ)) :=
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction bcf
    exact continuous_const.sub hint_cont.abs

/-- Radial profile conditions for `h`-depth bands: `κ : ℝ → ℝ` is nonnegative, continuous, and
antitone on `[0, ∞)`, strictly positive at `0`, and vanishes as `t → ∞`. -/
structure IsHBandProfile (κ : ℝ → ℝ) : Prop where
  nonneg : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ κ t
  continuousOn : ContinuousOn κ (Set.Ici 0)
  antitoneOn : AntitoneOn κ (Set.Ici 0)
  pos_zero : 0 < κ 0
  tendsto_atTop : Tendsto κ atTop (𝓝 0)

/-- The Gaussian profile `t ↦ exp(-t²)` is a canonical `IsHBandProfile` instance. -/
theorem isHBandProfile_exp_neg_sq : IsHBandProfile (fun t : ℝ ↦ Real.exp (-t ^ 2)) where
  nonneg _ _ := Real.exp_nonneg _
  continuousOn := (Real.continuous_exp.comp (by fun_prop)).continuousOn
  antitoneOn a ha b _ hab := Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ici.mp ha])
  pos_zero := by simp
  tendsto_atTop := by
    have hsq : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop :=
      Filter.tendsto_pow_atTop (by norm_num)
    have hneg : Tendsto (fun t : ℝ ↦ -t ^ 2) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp hsq
    exact Real.tendsto_exp_atBot.comp hneg

lemma IsHBandProfile.le_zero_of_nonneg {κ : ℝ → ℝ} (hκ : IsHBandProfile κ) {t : ℝ} (ht : 0 ≤ t) :
    κ t ≤ κ 0 :=
  hκ.antitoneOn (Set.mem_Ici.mpr le_rfl) ht ht

/-- The `h`-depth `D_κ(y; P) = ∫ κ(‖y - z‖) dP(z)` of `y ∈ 𝒴` with respect to a measure `P` on
`𝒴`. -/
noncomputable def hDepth {𝒴 : Type*} [SeminormedAddCommGroup 𝒴] [MeasurableSpace 𝒴]
    (κ : ℝ → ℝ) (y : 𝒴) (P : Measure 𝒴) : ℝ :=
  ∫ z, κ ‖y - z‖ ∂P

/-- Definitional formula for `hDepth`. -/
theorem hDepth_def {𝒴 : Type*} [SeminormedAddCommGroup 𝒴] [MeasurableSpace 𝒴] (κ : ℝ → ℝ) :
    hDepth (𝒴 := 𝒴) κ = fun y P ↦ ∫ z, κ ‖y - z‖ ∂P := by
  rfl

@[simp, grind =]
theorem hDepth_apply {𝒴 : Type*} [SeminormedAddCommGroup 𝒴] [MeasurableSpace 𝒴]
    (κ : ℝ → ℝ) (y : 𝒴) (P : Measure 𝒴) :
    hDepth κ y P = ∫ z, κ ‖y - z‖ ∂P := by
  rfl

private lemma continuous_profile_norm_sub {𝒴 : Type*} [SeminormedAddCommGroup 𝒴]
    {κ : ℝ → ℝ} (hκ : IsHBandProfile κ) (y : 𝒴) :
    Continuous (fun z : 𝒴 ↦ κ ‖y - z‖) :=
  hκ.continuousOn.comp_continuous (continuous_const.sub continuous_id).norm fun _ ↦ norm_nonneg _

/-- Nonnegativity of `hDepth`: `0 ≤ D_κ(y; P)` whenever `κ` is nonnegative on `[0, ∞)`. -/
theorem hDepth_nonneg {𝒴 : Type*} [SeminormedAddCommGroup 𝒴] [MeasurableSpace 𝒴]
    {κ : ℝ → ℝ} (hκ : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ κ t) (y : 𝒴) (P : Measure 𝒴) :
    0 ≤ hDepth κ y P :=
  integral_nonneg fun _ ↦ hκ (norm_nonneg _)

/-- Upper bound `D_κ(y; P) ≤ κ(0) * P.real univ` on finite measures for any `IsHBandProfile`. -/
theorem hDepth_le_mul_univ {𝒴 : Type*} [SeminormedAddCommGroup 𝒴] [MeasurableSpace 𝒴]
    [OpensMeasurableSpace 𝒴] {κ : ℝ → ℝ} (hκ : IsHBandProfile κ)
    (y : 𝒴) (P : Measure 𝒴) [IsFiniteMeasure P] :
    hDepth κ y P ≤ κ 0 * P.real Set.univ := by
  have hint : Integrable (fun z : 𝒴 ↦ κ ‖y - z‖) P :=
    Integrable.of_bound (continuous_profile_norm_sub hκ y).aestronglyMeasurable (κ 0)
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (hκ.nonneg (norm_nonneg _))]
        exact hκ.le_zero_of_nonneg (norm_nonneg _))
  calc hDepth κ y P ≤ ∫ _ : 𝒴, κ 0 ∂P :=
        integral_mono hint (integrable_const (κ 0)) fun _ ↦ hκ.le_zero_of_nonneg (norm_nonneg _)
    _ = κ 0 * P.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- Distance/isometry invariance (Property P-1) of `hDepth`. -/
theorem hDepth_isometry_invariant {𝒴 : Type*} [SeminormedAddCommGroup 𝒴] [MeasurableSpace 𝒴]
    [BorelSpace 𝒴] {κ : ℝ → ℝ} (hκ : IsHBandProfile κ)
    {f : 𝒴 → 𝒴} (hf : Isometry f) (y : 𝒴) (P : Measure 𝒴) :
    hDepth κ (f y) (P.map f) = hDepth κ y P := by
  rw [hDepth_apply, hDepth_apply, integral_map hf.continuous.aemeasurable
    (continuous_profile_norm_sub hκ (f y)).aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hnorm : ‖f y - f z‖ = ‖y - z‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, hf.dist_eq]
  rw [hnorm]

/-- Continuity in `y ∈ 𝒴` (hence Property P-4, upper semicontinuity) of `hDepth` on finite
measures. -/
theorem continuous_hDepth_left {𝒴 : Type*} [SeminormedAddCommGroup 𝒴] [MeasurableSpace 𝒴]
    [OpensMeasurableSpace 𝒴] {κ : ℝ → ℝ} (hκ : IsHBandProfile κ)
    (P : Measure 𝒴) [IsFiniteMeasure P] :
    Continuous (fun y : 𝒴 ↦ hDepth κ y P) := by
  refine continuous_of_dominated
    (fun y ↦ (continuous_profile_norm_sub hκ y).aestronglyMeasurable)
    (fun y ↦ Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (hκ.nonneg (norm_nonneg _))]
      exact hκ.le_zero_of_nonneg (norm_nonneg _))
    (integrable_const (κ 0))
    (Filter.Eventually.of_forall fun z ↦
      hκ.continuousOn.comp_continuous (continuous_id.sub continuous_const).norm
        fun _ ↦ norm_nonneg _)

/-- Upper semicontinuity (Property P-4) of `hDepth`. -/
theorem upperSemicontinuous_hDepth_left {𝒴 : Type*} [SeminormedAddCommGroup 𝒴] [MeasurableSpace 𝒴]
    [OpensMeasurableSpace 𝒴] {κ : ℝ → ℝ} (hκ : IsHBandProfile κ)
    (P : Measure 𝒴) [IsFiniteMeasure P] :
    UpperSemicontinuous (fun y : 𝒴 ↦ hDepth κ y P) :=
  (continuous_hDepth_left hκ P).upperSemicontinuous

/-- Vanishing at infinity (Property P-5) of `hDepth`: `D_κ(y; P) → 0` along `Bornology.cobounded 𝒴`
for every finite measure `P`. -/
theorem tendsto_hDepth_cobounded {𝒴 : Type*} [NormedAddCommGroup 𝒴] [MeasurableSpace 𝒴]
    [OpensMeasurableSpace 𝒴] {κ : ℝ → ℝ} (hκ : IsHBandProfile κ)
    (P : Measure 𝒴) [IsFiniteMeasure P] :
    Tendsto (fun y : 𝒴 ↦ hDepth κ y P) (Bornology.cobounded 𝒴) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let B : ℕ → Set 𝒴 := fun k ↦ Metric.closedBall (0 : 𝒴) k
  have hB_mono : Monotone B := fun i j hij ↦
    Metric.closedBall_subset_closedBall (by exact_mod_cast hij)
  have hB_union : ⋃ k : ℕ, B k = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, B, Metric.mem_closedBall, dist_zero_right, Set.mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_ge ‖z‖
    exact ⟨k, hk⟩
  have htail_lim : Tendsto (fun k ↦ P.real (B k)ᶜ) atTop (𝓝 0) := by
    have ht := tendsto_measure_iUnion_atTop (μ := P) hB_mono
    rw [hB_union] at ht
    have hreal : Tendsto (fun k ↦ P.real (B k)) atTop (𝓝 (P.real Set.univ)) :=
      (ENNReal.tendsto_toReal (measure_ne_top P Set.univ)).comp ht
    have hcompl : ∀ k, P.real (B k)ᶜ = P.real Set.univ - P.real (B k) := fun k ↦
      measureReal_compl Metric.isClosed_closedBall.measurableSet
    simpa [hcompl] using (tendsto_const_nhds (x := P.real Set.univ)).sub hreal
  have hκ0_pos := hκ.pos_zero
  rcases eventually_atTop.mp (htail_lim.eventually (gt_mem_nhds (div_pos (half_pos hε) hκ0_pos)))
    with ⟨K, hK⟩
  have htail_lt : κ 0 * P.real (B K)ᶜ < ε / 2 :=
    (mul_lt_mul_of_pos_left (hK K le_rfl) hκ0_pos).trans_eq (mul_div_cancel₀ _ hκ0_pos.ne')
  set δ := ε / (2 * (P.real Set.univ + 1))
  have hδ_pos : 0 < δ := by positivity
  rcases eventually_atTop.mp ((Metric.tendsto_nhds.mp hκ.tendsto_atTop δ hδ_pos)) with ⟨M, hM⟩
  set R := max (K : ℝ) 0 + max M 0
  have hcob : ∀ᶠ y : 𝒴 in Bornology.cobounded 𝒴, R ≤ ‖y‖ :=
    tendsto_norm_cobounded_atTop.eventually_ge_atTop R
  refine hcob.mono fun y hy ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hDepth_nonneg hκ.nonneg y P)]
  have hint : Integrable (fun z : 𝒴 ↦ κ ‖y - z‖) P :=
    Integrable.of_bound (continuous_profile_norm_sub hκ y).aestronglyMeasurable (κ 0)
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (hκ.nonneg (norm_nonneg _))]
        exact hκ.le_zero_of_nonneg (norm_nonneg _))
  have hpt : ∀ z : 𝒴, κ ‖y - z‖ ≤ δ + (B K)ᶜ.indicator (fun _ ↦ κ 0) z := fun z ↦ by
    by_cases hz : z ∈ B K
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz), add_zero]
      have hz_le : ‖z‖ ≤ K := by simpa [B, dist_zero_right] using hz
      have hdiff_ge : M ≤ ‖y - z‖ := by
        have htri := norm_sub_norm_le y z
        linarith [le_max_left (K : ℝ) 0, le_max_left M 0]
      have hlt := hM ‖y - z‖ hdiff_ge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hκ.nonneg (norm_nonneg _))] at hlt
      exact hlt.le
    · rw [Set.indicator_of_mem hz]
      linarith [hκ.le_zero_of_nonneg (norm_nonneg (y - z))]
  have hint_rhs : Integrable (fun z : 𝒴 ↦ δ + (B K)ᶜ.indicator (fun _ ↦ κ 0) z) P :=
    (integrable_const δ).add ((integrable_const (κ 0)).indicator
      Metric.isClosed_closedBall.measurableSet.compl)
  have hle : hDepth κ y P ≤ δ * P.real Set.univ + κ 0 * P.real (B K)ᶜ := by
    calc hDepth κ y P ≤ ∫ z : 𝒴, (δ + (B K)ᶜ.indicator (fun _ ↦ κ 0) z) ∂P :=
          integral_mono hint hint_rhs hpt
      _ = (∫ _ : 𝒴, δ ∂P) + ∫ z : 𝒴, (B K)ᶜ.indicator (fun _ ↦ κ 0) z ∂P :=
          integral_add (integrable_const δ)
            ((integrable_const (κ 0)).indicator Metric.isClosed_closedBall.measurableSet.compl)
      _ = δ * P.real Set.univ + κ 0 * P.real (B K)ᶜ := by
          rw [integral_const, integral_indicator Metric.isClosed_closedBall.measurableSet.compl,
            setIntegral_const, smul_eq_mul, smul_eq_mul]
          ring
  have hδ_le : δ * P.real Set.univ < ε / 2 := by
    have hpos_u : 0 < P.real Set.univ + 1 := by positivity
    calc (ε / (2 * (P.real Set.univ + 1))) * P.real Set.univ
        = (P.real Set.univ / (P.real Set.univ + 1)) * (ε / 2) := by field_simp
      _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right ((div_lt_one hpos_u).mpr (by linarith))
          (half_pos hε)
      _ = ε / 2 := one_mul _
  linarith

/-- Weak continuity (Property P-6) of `hDepth`: for every `y ∈ 𝒴` and `IsHBandProfile κ`, the map
`P ↦ D_κ(y; P)` is continuous on `ProbabilityMeasure 𝒴` (without requiring separability of `𝒴`). -/
theorem continuous_hDepth_probabilityMeasure {𝒴 : Type*} [SeminormedAddCommGroup 𝒴]
    [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴] {κ : ℝ → ℝ} (hκ : IsHBandProfile κ) (y : 𝒴) :
    Continuous (fun P : ProbabilityMeasure 𝒴 ↦ hDepth κ y (P : Measure 𝒴)) := by
  let bcf : BoundedContinuousFunction 𝒴 ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z ↦ κ ‖y - z‖)
      (continuous_profile_norm_sub hκ y)
      (κ 0) (fun z ↦ by
        rw [Real.norm_of_nonneg (hκ.nonneg (norm_nonneg _))]
        exact hκ.le_zero_of_nonneg (norm_nonneg _))
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction bcf

/-- The `h`-integrated depth band functional
`D(f, P_Y) = ∫_𝒴 D_{κ₁}(⟪f, v⟫; (P_Y)_{⟪·, v⟫}) dη(v)` on a real inner product space `𝒴`. -/
noncomputable def hIntegratedDepthBand {𝒴 : Type*} [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴]
    [MeasurableSpace 𝒴] (κ₁ : ℝ → ℝ) (η : Measure 𝒴) (f : 𝒴) (P_Y : Measure 𝒴) : ℝ :=
  ∫ v, hDepth κ₁ ⟪f, v⟫_ℝ (P_Y.map (fun g ↦ ⟪g, v⟫_ℝ)) ∂η

/-- Definitional formula for `hIntegratedDepthBand`. -/
theorem hIntegratedDepthBand_def {𝒴 : Type*} [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴]
    [MeasurableSpace 𝒴] (κ₁ : ℝ → ℝ) (η : Measure 𝒴) :
    hIntegratedDepthBand (𝒴 := 𝒴) κ₁ η =
      fun f P_Y ↦ ∫ v, hDepth κ₁ ⟪f, v⟫_ℝ (P_Y.map (fun g ↦ ⟪g, v⟫_ℝ)) ∂η := by
  rfl

@[simp, grind =]
theorem hIntegratedDepthBand_apply {𝒴 : Type*} [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴]
    [MeasurableSpace 𝒴] (κ₁ : ℝ → ℝ) (η : Measure 𝒴) (f : 𝒴) (P_Y : Measure 𝒴) :
    hIntegratedDepthBand κ₁ η f P_Y =
      ∫ v, hDepth κ₁ ⟪f, v⟫_ℝ (P_Y.map (fun g ↦ ⟪g, v⟫_ℝ)) ∂η := by
  rfl

/-- Translation invariance of `hIntegratedDepthBand` for every auxiliary measure `η`: shifting both
`f` and `P_Y` by `b ∈ 𝒴` leaves `hIntegratedDepthBand` unchanged. -/
theorem hIntegratedDepthBand_add_right {𝒴 : Type*} [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴]
    [MeasurableSpace 𝒴] [BorelSpace 𝒴] {κ₁ : ℝ → ℝ} (hκ₁ : IsHBandProfile κ₁)
    (η : Measure 𝒴) (f b : 𝒴) (P_Y : Measure 𝒴) :
    hIntegratedDepthBand κ₁ η (f + b) (P_Y.map (· + b)) = hIntegratedDepthBand κ₁ η f P_Y := by
  rw [hIntegratedDepthBand_apply, hIntegratedDepthBand_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  have hm_add : Measurable (fun g : 𝒴 ↦ g + b) := (continuous_id.add continuous_const).measurable
  have hm_ip : Measurable (fun g : 𝒴 ↦ ⟪g, v⟫_ℝ) :=
    (continuous_id.inner continuous_const).measurable
  have hmap1 : (P_Y.map (· + b)).map (fun g : 𝒴 ↦ ⟪g, v⟫_ℝ) =
      P_Y.map ((fun g : 𝒴 ↦ ⟪g, v⟫_ℝ) ∘ (· + b)) :=
    Measure.map_map hm_ip hm_add
  have hcomp : ((fun g : 𝒴 ↦ ⟪g, v⟫_ℝ) ∘ (· + b)) =
      (· + ⟪b, v⟫_ℝ) ∘ (fun g : 𝒴 ↦ ⟪g, v⟫_ℝ) := by
    ext g; simp [inner_add_left]
  have hm_radd : Measurable (fun s : ℝ ↦ s + ⟪b, v⟫_ℝ) := by fun_prop
  rw [hmap1, hcomp, ← Measure.map_map hm_radd hm_ip, inner_add_left]
  exact hDepth_isometry_invariant hκ₁ (Isometry.of_dist_eq fun x y ↦ by simp) ⟪f, v⟫_ℝ _

/-- General affine pushforward covariance of `hIntegratedDepthBand` on a real Hilbert space `𝒴`:
transforming `f ↦ A f + b` and `P_Y ↦ (A · + b)_# P_Y` pushes the dual projection measure `η`
forward by the Hilbert adjoint `A.adjoint`. -/
theorem hIntegratedDepthBand_affine_map {𝒴 : Type*} [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴]
    [CompleteSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴]
    {κ₁ : ℝ → ℝ} (hκ₁ : IsHBandProfile κ₁) (η : Measure 𝒴) (A : 𝒴 →L[ℝ] 𝒴) (b f : 𝒴)
    (P_Y : Measure 𝒴) [IsFiniteMeasure P_Y] :
    hIntegratedDepthBand κ₁ η (A f + b) (P_Y.map (fun g ↦ A g + b)) =
      hIntegratedDepthBand κ₁ (η.map A.adjoint) f P_Y := by
  have htrans : hIntegratedDepthBand κ₁ η (A f + b) (P_Y.map (fun g ↦ A g + b)) =
      hIntegratedDepthBand κ₁ η (A f) (P_Y.map A) := by
    have hdecomp : P_Y.map (fun g ↦ A g + b) = (P_Y.map A).map (· + b) :=
      (Measure.map_map (continuous_id.add continuous_const).measurable A.continuous.measurable).symm
    rw [hdecomp]
    exact hIntegratedDepthBand_add_right hκ₁ η (A f) b (P_Y.map A)
  rw [htrans, hIntegratedDepthBand_apply, hIntegratedDepthBand_apply]
  have hcont_integrand : Continuous (fun w : 𝒴 ↦
      hDepth κ₁ ⟪f, w⟫_ℝ (P_Y.map (fun g ↦ ⟪g, w⟫_ℝ))) := by
    have hexpr : (fun w : 𝒴 ↦ hDepth κ₁ ⟪f, w⟫_ℝ (P_Y.map (fun g ↦ ⟪g, w⟫_ℝ))) =
        fun w ↦ ∫ g, κ₁ ‖⟪f - g, w⟫_ℝ‖ ∂P_Y := by
      ext w
      have hm_w : Measurable (fun g : 𝒴 ↦ ⟪g, w⟫_ℝ) :=
        (continuous_id.inner continuous_const).measurable
      rw [hDepth_apply, integral_map hm_w.aemeasurable
        (continuous_profile_norm_sub hκ₁ ⟪f, w⟫_ℝ).aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
      dsimp only
      rw [← inner_sub_left]
    rw [hexpr]
    refine continuous_of_dominated
      (fun w ↦ (hκ₁.continuousOn.comp_continuous
        (((continuous_const.sub continuous_id).inner continuous_const)).norm
          fun _ ↦ norm_nonneg _).aestronglyMeasurable)
      (fun w ↦ Filter.Eventually.of_forall fun g ↦ by
        rw [Real.norm_of_nonneg (hκ₁.nonneg (norm_nonneg _))]
        exact hκ₁.le_zero_of_nonneg (norm_nonneg _))
      (integrable_const (κ₁ 0))
      (Filter.Eventually.of_forall fun g ↦
        hκ₁.continuousOn.comp_continuous ((innerSL ℝ (f - g)).continuous.norm)
          fun _ ↦ norm_nonneg _)
  rw [integral_map A.adjoint.continuous.aemeasurable hcont_integrand.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  have hm_A : Measurable A := A.continuous.measurable
  have hm_v : Measurable (fun g : 𝒴 ↦ ⟪g, v⟫_ℝ) :=
    (continuous_id.inner continuous_const).measurable
  rw [Measure.map_map hm_v hm_A, ContinuousLinearMap.adjoint_inner_right]
  have hfn : ((fun g : 𝒴 ↦ ⟪g, v⟫_ℝ) ∘ A) = fun g : 𝒴 ↦ ⟪g, A.adjoint v⟫_ℝ := by
    ext g; simp [ContinuousLinearMap.adjoint_inner_right]
  rw [hfn]

/-- Affine invariance of `hIntegratedDepthBand` whenever the dual projection measure `η` is
invariant under the Hilbert adjoint `A.adjoint`. -/
theorem hIntegratedDepthBand_affine_invariant {𝒴 : Type*} [NormedAddCommGroup 𝒴]
    [InnerProductSpace ℝ 𝒴] [CompleteSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴]
    {κ₁ : ℝ → ℝ} (hκ₁ : IsHBandProfile κ₁) {η : Measure 𝒴} {A : 𝒴 →L[ℝ] 𝒴}
    (hη : η.map A.adjoint = η) (b f : 𝒴) (P_Y : Measure 𝒴) [IsFiniteMeasure P_Y] :
    hIntegratedDepthBand κ₁ η (A f + b) (P_Y.map (fun g ↦ A g + b)) =
      hIntegratedDepthBand κ₁ η f P_Y := by
  rw [hIntegratedDepthBand_affine_map hκ₁ η A b f P_Y, hη]

/-- Orthogonal/rigid-motion invariance of `hIntegratedDepthBand`: under `g ↦ U g + b` with
`U : 𝒴 ≃ₗᵢ[ℝ] 𝒴` and `U⁻¹`-invariant projection measure `η`, the depth band is invariant. -/
theorem hIntegratedDepthBand_rigidMotion_invariant {𝒴 : Type*} [NormedAddCommGroup 𝒴]
    [InnerProductSpace ℝ 𝒴] [CompleteSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴]
    {κ₁ : ℝ → ℝ} (hκ₁ : IsHBandProfile κ₁) {η : Measure 𝒴}
    (U : 𝒴 ≃ₗᵢ[ℝ] 𝒴) (hη : η.map U.symm = η) (b f : 𝒴) (P_Y : Measure 𝒴)
    [IsFiniteMeasure P_Y] :
    hIntegratedDepthBand κ₁ η (U f + b) (P_Y.map (fun g ↦ U g + b)) =
      hIntegratedDepthBand κ₁ η f P_Y := by
  have hadj : (U.toLinearIsometry.toContinuousLinearMap).adjoint =
      U.symm.toLinearIsometry.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext fun v ↦ ext_inner_left ℝ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact U.inner_map_eq_flip x v
  have hη' : η.map (U.toLinearIsometry.toContinuousLinearMap).adjoint = η := by
    rw [hadj]; exact hη
  exact hIntegratedDepthBand_affine_invariant hκ₁ hη' b f P_Y

/-- **Identity between `h`-depth and RKHS mean embedding:**
Let `𝒴` be a normed vector space, `κ` satisfy `IsHBandProfile κ`, and `H` be a complete scalar
real RKHS on `𝒴` with radial reproducing kernel `k(x, y) = κ ‖x - y‖`. Then for every finite
measure (in particular every probability measure) `P` on `𝒴` and every `y ∈ 𝒴`,
`D_κ(y; P) = (rkhsMeanEmbedding H P) y`. -/
theorem hDepth_eq_rkhsMeanEmbedding_apply {𝒴 H : Type*} [SeminormedAddCommGroup 𝒴]
    [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SecondCountableTopologyEither 𝒴 H] [RKHS ℝ H 𝒴 ℝ] {κ : ℝ → ℝ}
    (hκ : IsHBandProfile κ) (hk : ∀ x y : 𝒴, RKHS.kernel H x y 1 = κ ‖x - y‖)
    (P : Measure 𝒴) [IsFiniteMeasure P] (y : 𝒴) :
    hDepth κ y P = rkhsMeanEmbedding H P y := by
  have hcont_ker : Continuous (fun p : 𝒴 × 𝒴 ↦ RKHS.kernel H p.1 p.2) := by
    have heq : (fun p : 𝒴 × 𝒴 ↦ RKHS.kernel H p.1 p.2) =
        fun p ↦ (κ ‖p.1 - p.2‖) • ContinuousLinearMap.id ℝ ℝ := by
      refine funext fun ⟨x, z⟩ ↦ ContinuousLinearMap.ext fun r ↦ ?_
      have hlin := (RKHS.kernel H x z).map_smul r (1 : ℝ)
      simp only [smul_eq_mul, mul_one, hk x z, smul_apply,
        ContinuousLinearMap.id_apply] at hlin ⊢
      rw [hlin, mul_comm]
    rw [heq]
    exact (hκ.continuousOn.comp_continuous (continuous_fst.sub continuous_snd).norm
      fun _ ↦ norm_nonneg _).smul continuous_const
  have hcont_feat : Continuous (fun z : 𝒴 ↦ RKHS.kerFun H z 1) :=
    ((RKHS.continuous_kernel_iff_continuous_kerFun (H := H)).mp hcont_ker).eval_const 1
  have hint_feat : Integrable (fun z : 𝒴 ↦ RKHS.kerFun H z 1) P :=
    Integrable.of_bound hcont_feat.aestronglyMeasurable (Real.sqrt (κ 0))
      (Filter.Eventually.of_forall fun z ↦ by
        rw [norm_kerFun_one H z, hk z z, sub_self, norm_zero])
  rw [rkhsMeanEmbedding_apply H hint_feat y, hDepth_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ (hk y z).symm)

/-- **`KolmogorovSpace` form of the `h`-depth / kernel mean embedding identity:**
For any positive-semidefinite radial kernel `k(x, y) = κ ‖x - y‖` with `IsHBandProfile κ` on a
separable normed space `𝒴`, `⟪hk.kolmogorovFeature y, hk.kernelMeanEmbedding P⟫_ℝ = D_κ(y; P)`. -/
theorem hDepth_eq_inner_kernelMeanEmbedding {𝒴 : Type*} [SeminormedAddCommGroup 𝒴]
    [TopologicalSpace.SeparableSpace 𝒴] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴] {κ : ℝ → ℝ}
    (hκ : IsHBandProfile κ) (hk : Matrix.PosSemidef (fun x y : 𝒴 ↦ κ ‖x - y‖))
    (P : Measure 𝒴) [IsFiniteMeasure P] (y : 𝒴) :
    ⟪hk.kolmogorovFeature y, hk.kernelMeanEmbedding P⟫_ℝ = hDepth κ y P := by
  have hcont_k : Continuous (Function.uncurry fun x z : 𝒴 ↦ κ ‖x - z‖) :=
    hκ.continuousOn.comp_continuous (continuous_fst.sub continuous_snd).norm fun _ ↦ norm_nonneg _
  have hint : Integrable hk.kolmogorovFeature P :=
    Integrable.of_bound (hk.continuous_kolmogorovFeature hcont_k).aestronglyMeasurable
      (Real.sqrt (κ 0)) (Filter.Eventually.of_forall fun z ↦ by
        have hsq := hk.norm_kolmogorovFeature_sq z
        simp only [RCLike.re_to_real, sub_self, norm_zero] at hsq
        rw [← Real.sqrt_sq (norm_nonneg _), hsq])
  rw [hk.inner_kolmogorovFeature_kernelMeanEmbedding hint y, hDepth_apply]

/-- **Repaired Schoenberg radial kernel theorem on infinite-dimensional real Hilbert spaces:**
Let `𝒴` be an infinite-dimensional real inner product space (`¬ FiniteDimensional ℝ 𝒴`) and let
`κ : ℝ → ℝ` be right-continuous at `0` (`ContinuousWithinAt κ (Set.Ici 0) 0`). Then the following
are equivalent:
1. `k(x, y) = κ ‖x - y‖` is a positive-semidefinite kernel on `𝒴`;
2. There exists a finite Borel measure `μ` on `ℝ` supported on `[0, ∞)` (`μ (Set.Iio 0) = 0`)
   such that `κ ‖x - y‖ = ∫_{t ∈ [0, ∞)} exp(-t² ‖x - y‖²) dμ(t)` for all `x, y ∈ 𝒴`;
3. `u ↦ κ (√u)` is completely monotone on `(0, ∞)`. -/
theorem radial_kernel_schoenberg_tfae {𝒴 : Type*} [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴]
    (h𝒴 : ¬ FiniteDimensional ℝ 𝒴) {κ : ℝ → ℝ} (hc0 : ContinuousWithinAt κ (Set.Ici 0) 0) :
    List.TFAE
      [ Matrix.PosSemidef (fun x y : 𝒴 ↦ κ ‖x - y‖),
        ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
          ∀ x y : 𝒴, κ ‖x - y‖ = ∫ t in Set.Ici 0, Real.exp (-t ^ 2 * ‖x - y‖ ^ 2) ∂μ,
        TauCeti.CompletelyMonotoneOn (fun u ↦ κ (Real.sqrt u)) (Set.Ioi 0) ] := by
  let f : ℝ → ℝ := fun u ↦ κ (Real.sqrt u)
  have hf_sq : ∀ x y : 𝒴, f (‖x - y‖ ^ 2) = κ ‖x - y‖ := fun x y ↦ by
    dsimp [f]; rw [Real.sqrt_sq (norm_nonneg _)]
  have hfc0 : ContinuousWithinAt f (Set.Ici 0) 0 := by
    have hsqrt0 : ContinuousWithinAt Real.sqrt (Set.Ici 0) 0 :=
      Real.continuous_sqrt.continuousWithinAt
    have hmaps : Set.MapsTo Real.sqrt (Set.Ici 0) (Set.Ici 0) := fun _ _ ↦ Real.sqrt_nonneg _
    have hc0' : ContinuousWithinAt κ (Set.Ici 0) (Real.sqrt 0) := by simpa using hc0
    exact hc0'.comp hsqrt0 hmaps
  tfae_have 1 → 3 := by
    intro hpsd
    have hpsd_f : Matrix.PosSemidef (fun x y : 𝒴 ↦ (f (‖x - y‖ ^ 2) : ℂ)) := by
      apply Matrix.posSemidef_ofReal_iff.mpr
      have heq : (fun x y : 𝒴 ↦ f (‖x - y‖ ^ 2)) = fun x y : 𝒴 ↦ κ ‖x - y‖ := by
        ext x y; exact hf_sq x y
      rwa [heq]
    have hcm := (TauCeti.isContinuousCompletelyMonotoneOnIoi_iff_posSemidef_norm_sub_sq h𝒴).mpr
      ⟨hfc0, hpsd_f⟩
    exact TauCeti.isCompletelyMonotoneOnIoi_iff_completelyMonotoneOn.mp
      hcm.isCompletelyMonotoneOnIoi
  tfae_have 3 → 2 := by
    intro hcm_on
    have hcm_ioi : TauCeti.IsCompletelyMonotoneOnIoi f :=
      TauCeti.isCompletelyMonotoneOnIoi_iff_completelyMonotoneOn.mpr hcm_on
    have hcont_f : ContinuousOn f (Set.Ici 0) := by
      intro u hu
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hu) with rfl | hu_pos
      · exact hfc0
      · exact (hcm_ioi.contDiffOn.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hu_pos))
          |>.continuousWithinAt
    have hccm : TauCeti.IsContinuousCompletelyMonotoneOnIoi f :=
      TauCeti.isContinuousCompletelyMonotoneOnIoi_iff.mpr ⟨hcont_f, hcm_ioi⟩
    obtain ⟨ν, hν⟩ := (TauCeti.hausdorff_bernstein_widder f).mp hccm
    have : IsFiniteMeasure ν := hν.isFiniteMeasure
    let φ : ℝ≥0 → ℝ := fun p ↦ Real.sqrt (p : ℝ)
    have hφ_meas : Measurable φ := (Real.continuous_sqrt.comp continuous_subtype_val).measurable
    let μ : Measure ℝ := ν.map φ
    have hμ_fin : IsFiniteMeasure μ := Measure.isFiniteMeasure_map ν φ
    have hμ_neg : μ (Set.Iio 0) = 0 := by
      rw [Measure.map_apply hφ_meas measurableSet_Iio]
      have hempty : φ ⁻¹' Set.Iio 0 = ∅ := by
        ext p
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt, φ]
        exact Real.sqrt_nonneg _
      rw [hempty, measure_empty]
    refine ⟨μ, hμ_fin, hμ_neg, fun x y ↦ ?_⟩
    have hrestr : μ.restrict (Set.Ici 0) = μ := by
      rw [Measure.restrict_eq_self_of_ae_mem]
      rw [ae_iff]
      have hcompl : {t : ℝ | t ∉ Set.Ici (0 : ℝ)} = Set.Iio 0 := by ext t; simp
      rw [hcompl, hμ_neg]
    rw [hrestr, ← hf_sq x y, hν.eq_laplaceTransform (sq_nonneg ‖x - y‖),
      TauCeti.laplaceTransform_apply]
    have hcont_exp : Continuous (fun t : ℝ ↦ Real.exp (-t ^ 2 * ‖x - y‖ ^ 2)) := by fun_prop
    rw [integral_map hφ_meas.aemeasurable hcont_exp.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp [φ]
    rw [Real.sq_sqrt p.coe_nonneg]
    ring_nf
  tfae_have 2 → 1 := by
    rintro ⟨μ, hμ_fin, _, hrep⟩
    let μ₀ := μ.restrict (Set.Ici 0)
    have : IsFiniteMeasure μ₀ := inferInstance
    rw [TauCeti.posSemidef_iff_finite_sum]
    refine ⟨fun x y ↦ by simp [norm_sub_rev], fun {ι : Type} _ v c ↦ ?_⟩
    have hint_pair : ∀ i j : ι,
        Integrable (fun t : ℝ ↦ star (c i) * Real.exp (-t ^ 2 * ‖v i - v j‖ ^ 2) * c j) μ₀ :=
      fun i j ↦ by
        have hcont : Continuous (fun t : ℝ ↦
            star (c i) * Real.exp (-t ^ 2 * ‖v i - v j‖ ^ 2) * c j) := by fun_prop
        refine Integrable.of_bound hcont.aestronglyMeasurable (|c i| * |c j|)
          (Filter.Eventually.of_forall fun t ↦ ?_)
        have hexp_le : Real.exp (-t ^ 2 * ‖v i - v j‖ ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t, sq_nonneg ‖v i - v j‖])
        rw [star_trivial, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (Real.exp_pos _)]
        calc |c i| * Real.exp (-t ^ 2 * ‖v i - v j‖ ^ 2) * |c j|
            = |c i| * |c j| * Real.exp (-t ^ 2 * ‖v i - v j‖ ^ 2) := by ring
          _ ≤ |c i| * |c j| * 1 :=
              mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = |c i| * |c j| := mul_one _
    have hterm : ∀ i j : ι, star (c i) * κ ‖v i - v j‖ * c j =
        ∫ t, star (c i) * Real.exp (-t ^ 2 * ‖v i - v j‖ ^ 2) * c j ∂μ₀ := fun i j ↦ by
      rw [hrep (v i) (v j)]
      change star (c i) * (∫ t, Real.exp (-t ^ 2 * ‖v i - v j‖ ^ 2) ∂μ₀) * c j = _
      rw [← integral_const_mul, ← integral_mul_const]
    simp_rw [hterm]
    simp_rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_pair _ j]
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_pair i j]
    refine integral_nonneg fun t ↦ ?_
    have hpsd_t : Matrix.PosSemidef (fun x y : 𝒴 ↦ Real.exp (-(t ^ 2 * ‖x - y‖ ^ 2))) :=
      (TauCeti.isConditionallyNegDef_norm_sub_sq (V := 𝒴)).posSemidef_real_exp_of_nonneg
        (sq_nonneg t)
    have hquad := (TauCeti.posSemidef_iff_finite_sum.mp hpsd_t).2 v c
    refine hquad.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    ring_nf
  tfae_finish

/-- Unconditional form of the infinite-dimensional Schoenberg radial kernel equivalence bundling
right-continuity at `0` directly into conditions (1) and (3). -/
theorem radial_kernel_schoenberg_tfae_with_rightContinuity {𝒴 : Type*} [NormedAddCommGroup 𝒴]
    [InnerProductSpace ℝ 𝒴] (h𝒴 : ¬ FiniteDimensional ℝ 𝒴) (κ : ℝ → ℝ) :
    List.TFAE
      [ ContinuousWithinAt κ (Set.Ici 0) 0 ∧ Matrix.PosSemidef (fun x y : 𝒴 ↦ κ ‖x - y‖),
        ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
          ∀ x y : 𝒴, κ ‖x - y‖ = ∫ t in Set.Ici 0, Real.exp (-t ^ 2 * ‖x - y‖ ^ 2) ∂μ,
        ContinuousWithinAt κ (Set.Ici 0) 0 ∧
          TauCeti.CompletelyMonotoneOn (fun u ↦ κ (Real.sqrt u)) (Set.Ioi 0) ] := by
  have hex_unit : ∃ u : 𝒴, ‖u‖ = 1 := by
    by_contra hno
    push Not at hno
    have hsub : Subsingleton 𝒴 := ⟨fun x y ↦ by
      by_contra hxy
      have hne : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
      exact hno (‖x - y‖⁻¹ • (x - y)) (by rw [norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hne])⟩
    exact h𝒴 inferInstance
  tfae_have 1 → 3 := fun ⟨hc0, hpsd⟩ ↦
    ⟨hc0, ((radial_kernel_schoenberg_tfae h𝒴 hc0).out 1 3).mp hpsd⟩
  tfae_have 3 → 2 := fun ⟨hc0, hcm⟩ ↦
    ((radial_kernel_schoenberg_tfae h𝒴 hc0).out 3 2).mp hcm
  tfae_have 2 → 1 := by
    intro hrep
    rcases hrep with ⟨μ, hμ_fin, hμ_neg, hκ_eq⟩
    obtain ⟨u, hu⟩ := hex_unit
    have hc0 : ContinuousWithinAt κ (Set.Ici 0) 0 := by
      let μ₀ := μ.restrict (Set.Ici 0)
      have : IsFiniteMeasure μ₀ := inferInstance
      have hcont : Continuous (fun r : ℝ ↦ ∫ t, Real.exp (-t ^ 2 * r ^ 2) ∂μ₀) := by
        refine continuous_of_dominated
          (fun r ↦ (by fun_prop : Continuous fun t : ℝ ↦
            Real.exp (-t ^ 2 * r ^ 2)).aestronglyMeasurable)
          (fun r ↦ Filter.Eventually.of_forall fun t ↦ by
            rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
            exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t, sq_nonneg r]))
          (integrable_const (1 : ℝ))
          (Filter.Eventually.of_forall fun t ↦ by fun_prop)
      refine hcont.continuousWithinAt.congr (fun r hr ↦ ?_) ?_
      · have hr_norm : ‖(r • u) - 0‖ = r := by
          rw [sub_zero, norm_smul, hu, mul_one, Real.norm_of_nonneg (Set.mem_Ici.mp hr)]
        have heq := hκ_eq (r • u) 0
        rw [hr_norm] at heq
        exact heq
      · have heq := hκ_eq 0 0
        simpa [μ₀] using heq
    have h21 : (∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
          ∀ x y : 𝒴, κ ‖x - y‖ = ∫ t in Set.Ici 0, Real.exp (-t ^ 2 * ‖x - y‖ ^ 2) ∂μ) ↔
        Matrix.PosSemidef (fun x y : 𝒴 ↦ κ ‖x - y‖) :=
      (radial_kernel_schoenberg_tfae h𝒴 hc0).out 2 1
    exact ⟨hc0, h21.mp ⟨μ, hμ_fin, hμ_neg, hκ_eq⟩⟩
  tfae_finish

end StatisticalDepthAndHBands

end

end Papers.arxiv_2306_11704
