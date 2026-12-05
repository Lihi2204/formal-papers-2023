module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vered Paslev, Wasim Huleihel, "Testing
   Dependency of Unlabeled Databases", arXiv:2311.05874, https://arxiv.org/abs/2311.05874, DOI:
   https://doi.org/10.1109/tit.2024.3442977. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace
public import Papers.arxiv_2311_05874.PoissonSecondMoment

import PaperLib.Analysis.IntegralEquation.Compact
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.HilbertSchmidt
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Topology.Order.DecreasingRearrangement

/-!
# Single-Letter Likelihood Kernel, Spectral Bounds, and Trace Identities (arXiv:2311.05874)

Formalization of the single-letter likelihood kernel $\mathcal{L}(x, y)$, the induced
Hilbert--Schmidt integral operator `\eqref{eqn:kernel}`, compactness, self-adjointness, the
constant-one eigenfunction at eigenvalue $1$, Lemma 2, the decreasing-modulus
eigenvalue enumeration on $(\mathbb{R} \cdot \mathbf{1})^\perp$, and the operator-trace /
resolvent-trace identities from Section 3 (lines 229--233, 267--273) and Section 4
(lines 571--624) of Vered Paslev and Wasim Huleihel,
*Testing Dependency of Unlabeled Databases* (arXiv:2311.05874v1).

## Main declarations

- **Kernel & integral operator**: `Papers.arxiv_2311_05874.likelihoodKernel`,
  `Papers.arxiv_2311_05874.constOneLp`, `Papers.arxiv_2311_05874.likelihoodKernelLp`,
  `Papers.arxiv_2311_05874.likelihoodIntegralCLM`,
  `Papers.arxiv_2311_05874.isHilbertSchmidt_likelihoodIntegralCLM`,
  `Papers.arxiv_2311_05874.isCompactOperator_likelihoodIntegralCLM`.
- **Self-adjointness & eigenvalue `1`**:
  `Papers.arxiv_2311_05874.adjointKernelL2_likelihoodKernelLp`,
  `Papers.arxiv_2311_05874.isSelfAdjoint_likelihoodIntegralCLM`,
  `Papers.arxiv_2311_05874.isSymmetric_likelihoodIntegralCLM`,
  `Papers.arxiv_2311_05874.ae_integral_likelihoodKernel_eq_one`,
  `Papers.arxiv_2311_05874.likelihoodIntegralCLM_constOneLp`,
  `Papers.arxiv_2311_05874.hasEigenvector_one_constOneLp`.
- **Spectral radius bound (Lemma 2)**:
  `Papers.arxiv_2311_05874.abs_inner_likelihoodIntegralCLM_le`,
  `Papers.arxiv_2311_05874.abs_inner_likelihoodIntegralCLM_self_le`,
  `Papers.arxiv_2311_05874.opNorm_likelihoodIntegralCLM_le_one`,
  `Papers.arxiv_2311_05874.abs_eigenvalue_le_one`, `Papers.arxiv_2311_05874.lem_eigen`.
- **Orthogonal complement, singular-value sequence & trace identities**:
  `Papers.arxiv_2311_05874.likelihoodOrthCLM`, `Papers.arxiv_2311_05874.kernelSingVals`,
  `Papers.arxiv_2311_05874.operatorTrace_pow_two_mul_eq_eigPowSum`,
  `Papers.arxiv_2311_05874.operatorTrace_pow_two_mul_eq_tsum`,
  `Papers.arxiv_2311_05874.eigPowSum_kernelSingVals_eq_tsum`,
  `Papers.arxiv_2311_05874.spectralRatioSum_kernelSingVals_eq_operatorTrace`.
- **Concrete Bernoulli witness**: `Papers.arxiv_2311_05874.witness_bernoulli_kernel_spectrum`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.05874v1`):
- Section 3 (`\eqref{eqn:kernel}`, lines 229--233): `likelihoodKernel`, `constOneLp`,
  `likelihoodKernelLp`, `likelihoodIntegralCLM`, `isHilbertSchmidt_likelihoodIntegralCLM`,
  `isCompactOperator_likelihoodIntegralCLM`, `isSelfAdjoint_likelihoodIntegralCLM`,
  `isSymmetric_likelihoodIntegralCLM`, `kernelSingVals`.
- Section 3 (lines 267--273): `spectralRatioSum_kernelSingVals_eq_operatorTrace`,
  `operatorTrace_pow_two_mul_eq_eigPowSum`.
- Section 4 (`\label{lem:secoLOrbit}` trace step, lines 584--585):
  `operatorTrace_pow_two_mul_eq_eigPowSum`, `operatorTrace_pow_two_mul_eq_tsum`,
  `eigPowSum_kernelSingVals_eq_tsum`.
- Section 4 (`\label{lem:eigen}`, lines 599--624): `likelihoodIntegralCLM_constOneLp`,
  `hasEigenvector_one_constOneLp`, `abs_inner_likelihoodIntegralCLM_le`,
  `opNorm_likelihoodIntegralCLM_le_one`, `abs_eigenvalue_le_one`, `lem_eigen`.

## Formalization Notes

In Section 4 (`\label{lem:eigen}`, line 612), the continuous-case proof assumes an arbitrary
$L^2(Q_Y)$ eigenfunction $f_\lambda$ attains a pointwise maximum $|f_\lambda(x^\star)| =
\max_{x \in \mathcal{X}} |f_\lambda(x)|$; in general $L^2(\mu)$ eigenfunctions need not be
bounded or attain a pointwise maximum. `abs_inner_likelihoodIntegralCLM_le` and `lem_eigen`
establish $|\lambda| \le 1$ unconditionally for all $f \in L^2(\mu)$ via Cauchy--Schwarz under
the joint law $P$. In Section 3 (line 268), $\mathrm{trace}(\mathcal{L}^2(\mathbf{I} -
\mathcal{L}^2)^{-1})$ is written on the full space, where $\mathbf{I} - \mathcal{L}^2$ annihilates
$\mathbf{1}$ ($\lambda_0 = 1$); `spectralRatioSum_kernelSingVals_eq_operatorTrace` formulates this
resolvent trace on the invariant orthogonal complement $(\mathbb{R} \cdot \mathbf{1})^\perp$.
-/

public section

namespace Papers.arxiv_2311_05874

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators

/-! ### 1. Single-letter likelihood kernel, constant-one vector, and integral operator -/

section Definitions

variable {α : Type*} [MeasurableSpace α]

/-- Single-letter likelihood kernel
$\mathcal{L}(x, y) = \frac{\mathrm{d}P}{\mathrm{d}(\mu \otimes \mu)}(x, y)$
evaluated as a real-valued function on `α × α`. -/
@[expose] noncomputable def likelihoodKernel (μ : Measure α) (P : Measure (α × α))
    (p : α × α) : ℝ :=
  (P.rnDeriv (μ.prod μ) p).toReal

/-- Definitional unfolding of `likelihoodKernel`. -/
theorem likelihoodKernel_def (μ : Measure α) (P : Measure (α × α)) :
    likelihoodKernel μ P = fun p ↦ (P.rnDeriv (μ.prod μ) p).toReal := rfl

/-- Pointwise evaluation of `likelihoodKernel`. -/
@[simp, grind =]
theorem likelihoodKernel_apply (μ : Measure α) (P : Measure (α × α)) (p : α × α) :
    likelihoodKernel μ P p = (P.rnDeriv (μ.prod μ) p).toReal := rfl

/-- `likelihoodKernel` is everywhere nonnegative. -/
theorem likelihoodKernel_nonneg (μ : Measure α) (P : Measure (α × α)) (p : α × α) :
    0 ≤ likelihoodKernel μ P p :=
  ENNReal.toReal_nonneg

/-- `likelihoodKernel` is Borel measurable. -/
theorem measurable_likelihoodKernel (μ : Measure α) (P : Measure (α × α)) :
    Measurable (likelihoodKernel μ P) :=
  (Measure.measurable_rnDeriv P (μ.prod μ)).ennreal_toReal

/-- `likelihoodKernel` is a.e. strongly measurable with respect to `μ.prod μ`. -/
theorem aestronglyMeasurable_likelihoodKernel (μ : Measure α) (P : Measure (α × α)) :
    AEStronglyMeasurable (likelihoodKernel μ P) (μ.prod μ) :=
  (measurable_likelihoodKernel μ P).aestronglyMeasurable

/-- The constant-one element $\mathbf{1} \in L^2(\mu)$ on a finite measure space. -/
@[expose] noncomputable def constOneLp (μ : Measure α) [IsFiniteMeasure μ] : Lp ℝ 2 μ :=
  Lp.const 2 μ (1 : ℝ)

/-- Definitional unfolding of `constOneLp`. -/
theorem constOneLp_def (μ : Measure α) [IsFiniteMeasure μ] :
    constOneLp μ = Lp.const 2 μ (1 : ℝ) := rfl

/-- `constOneLp μ` equals `1` almost everywhere with respect to `μ`. -/
theorem constOneLp_ae_eq_one (μ : Measure α) [IsFiniteMeasure μ] :
    (constOneLp μ : α → ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
  Lp.coeFn_const 2 μ (1 : ℝ)

/-- On a probability space, `constOneLp μ` has unit $L^2(\mu)$ norm. -/
@[simp]
theorem norm_constOneLp (μ : Measure α) [IsProbabilityMeasure μ] :
    ‖constOneLp μ‖ = 1 := by
  rw [constOneLp_def, Lp.norm_const' 2 μ (1 : ℝ) two_ne_zero ENNReal.ofNat_ne_top]
  simp

/-- On a probability space, `constOneLp μ` is nonzero. -/
theorem constOneLp_ne_zero (μ : Measure α) [IsProbabilityMeasure μ] :
    constOneLp μ ≠ 0 := by
  intro h
  have hn := norm_constOneLp μ
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

/-- Inner product of `constOneLp μ` with any `u : Lp ℝ 2 μ` equals `∫ x, u x ∂μ`. -/
theorem inner_constOneLp_left (μ : Measure α) [IsFiniteMeasure μ] (u : Lp ℝ 2 μ) :
    ⟪constOneLp μ, u⟫_ℝ = ∫ x, u x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [constOneLp_ae_eq_one μ] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_one]

/-- The single-letter likelihood kernel viewed as an element of $L^2(\mu \otimes \mu)$. -/
@[expose] noncomputable def likelihoodKernelLp {μ : Measure α} {P : Measure (α × α)}
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) : Lp ℝ 2 (μ.prod μ) :=
  hmem.toLp (likelihoodKernel μ P)

/-- Definitional unfolding of `likelihoodKernelLp`. -/
theorem likelihoodKernelLp_def {μ : Measure α} {P : Measure (α × α)}
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    likelihoodKernelLp hmem = hmem.toLp (likelihoodKernel μ P) := rfl

/-- `likelihoodKernelLp hmem` agrees `μ.prod μ`-a.e. with `likelihoodKernel μ P`. -/
theorem likelihoodKernelLp_ae_eq {μ : Measure α} {P : Measure (α × α)}
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    (likelihoodKernelLp hmem : α × α → ℝ) =ᵐ[μ.prod μ] likelihoodKernel μ P :=
  hmem.coeFn_toLp

/-- The single-letter likelihood integral operator `\eqref{eqn:kernel}` on $L^2(\mu)$:
$(\mathcal{L} u)(x) = \int \mathcal{L}(x, y)\,u(y)\,\mathrm{d}\mu(y)$. -/
@[expose] noncomputable def likelihoodIntegralCLM {μ : Measure α} {P : Measure (α × α)} [SFinite μ]
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  MeasureTheory.hilbertSchmidtIntegralCLM (likelihoodKernelLp hmem)

/-- Definitional unfolding of `likelihoodIntegralCLM`. -/
theorem likelihoodIntegralCLM_def {μ : Measure α} {P : Measure (α × α)} [SFinite μ]
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    likelihoodIntegralCLM hmem =
      MeasureTheory.hilbertSchmidtIntegralCLM (likelihoodKernelLp hmem) :=
  rfl

/-- Almost-everywhere pointwise action of `likelihoodIntegralCLM hmem`. -/
theorem coeFn_likelihoodIntegralCLM {μ : Measure α} {P : Measure (α × α)} [SFinite μ]
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) (u : Lp ℝ 2 μ) :
    (likelihoodIntegralCLM hmem u : α → ℝ) =ᵐ[μ]
      fun x ↦ ∫ y, likelihoodKernel μ P (x, y) * u y ∂μ := by
  filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM (likelihoodKernelLp hmem) u,
    Measure.ae_ae_of_ae_prod (likelihoodKernelLp_ae_eq hmem)] with x hx hslice
  rw [likelihoodIntegralCLM_def, hx]
  exact integral_congr_ae (hslice.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Double-integral pairing formula for `likelihoodIntegralCLM hmem`. -/
theorem inner_likelihoodIntegralCLM_right {μ : Measure α} {P : Measure (α × α)} [SigmaFinite μ]
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) (u v : Lp ℝ 2 μ) :
    ⟪v, likelihoodIntegralCLM hmem u⟫_ℝ =
      ∫ p, v p.1 * likelihoodKernel μ P p * u p.2 ∂(μ.prod μ) := by
  rw [likelihoodIntegralCLM_def, MeasureTheory.inner_hilbertSchmidtIntegralCLM_right]
  refine integral_congr_ae ?_
  filter_upwards [likelihoodKernelLp_ae_eq hmem] with p hp
  rw [hp, conj_trivial]

end Definitions

/-! ### 2. Compactness, self-adjointness, and the constant-one eigenvector -/

section CompactSelfAdjointEigenOne

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {P : Measure (α × α)}

/-- `likelihoodIntegralCLM hmem` is a Hilbert--Schmidt operator on $L^2(\mu)$. -/
theorem isHilbertSchmidt_likelihoodIntegralCLM [SFinite μ]
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    (likelihoodIntegralCLM hmem).IsHilbertSchmidt :=
  PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM (likelihoodKernelLp hmem)

/-- `likelihoodIntegralCLM hmem` is a compact operator on $L^2(\mu)$. -/
theorem isCompactOperator_likelihoodIntegralCLM [SFinite μ]
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    IsCompactOperator (likelihoodIntegralCLM hmem) :=
  MeasureTheory.isCompactOperator_hilbertSchmidtIntegralCLM (likelihoodKernelLp hmem)

private lemma mutuallySingular_map_swap {ν₁ ν₂ : Measure (α × α)} (h : ν₁ ⟂ₘ ν₂) :
    ν₁.map Prod.swap ⟂ₘ ν₂.map Prod.swap := by
  obtain ⟨s, hs, h1, h2⟩ := h
  refine ⟨Prod.swap ⁻¹' s, hs.preimage measurable_swap, ?_, ?_⟩
  · rw [Measure.map_apply measurable_swap (hs.preimage measurable_swap)]
    simpa [Set.preimage_preimage] using h1
  · rw [Measure.map_apply measurable_swap (hs.preimage measurable_swap).compl]
    simpa [Set.preimage_compl, Set.preimage_preimage] using h2

private lemma withDensity_map_swap (ν : Measure (α × α)) {f : α × α → ℝ≥0∞} (hf : Measurable f) :
    (ν.withDensity f).map Prod.swap = (ν.map Prod.swap).withDensity (fun p ↦ f p.swap) := by
  ext s hs
  rw [Measure.map_apply measurable_swap hs,
    withDensity_apply _ (hs.preimage measurable_swap),
    withDensity_apply _ hs]
  have heq : ∫⁻ p in Prod.swap ⁻¹' s, f p ∂ν =
      ∫⁻ q in s, f q.swap ∂(ν.map Prod.swap) := by
    rw [← lintegral_indicator (hs.preimage measurable_swap), ← lintegral_indicator hs]
    have hcomp : s.indicator (fun q : α × α ↦ f q.swap) = s.indicator (f ∘ Prod.swap) := rfl
    rw [hcomp, lintegral_map ((hf.comp measurable_swap).indicator hs) measurable_swap]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p.swap ∈ s <;> simp [hp]
  exact heq

/-- When `P.map Prod.swap = P` and `μ` is `σ`-finite, `likelihoodKernel μ P` is symmetric under
`Prod.swap` almost everywhere with respect to `μ.prod μ`. -/
theorem likelihoodKernel_swap_ae_eq [SigmaFinite μ] (hswap : P.map Prod.swap = P) :
    (fun p : α × α ↦ likelihoodKernel μ P p.swap) =ᵐ[μ.prod μ] likelihoodKernel μ P := by
  by_cases hld : P.HaveLebesgueDecomposition (μ.prod μ)
  · have hdecomp := P.haveLebesgueDecomposition_add (μ.prod μ)
    have hmap : P = (P.singularPart (μ.prod μ)).map Prod.swap +
        (μ.prod μ).withDensity (fun p ↦ P.rnDeriv (μ.prod μ) p.swap) := by
      conv_lhs => rw [← hswap, hdecomp]
      rw [Measure.map_add _ _ measurable_swap,
        withDensity_map_swap (μ.prod μ) (Measure.measurable_rnDeriv P (μ.prod μ)),
        Measure.prod_swap]
    have hsing : (P.singularPart (μ.prod μ)).map Prod.swap ⟂ₘ μ.prod μ := by
      simpa only [Measure.prod_swap] using
        mutuallySingular_map_swap (Measure.mutuallySingular_singularPart P (μ.prod μ))
    have hrn := Measure.eq_rnDeriv
      ((Measure.measurable_rnDeriv P (μ.prod μ)).comp measurable_swap) hsing hmap
    filter_upwards [hrn] with p hp
    simp only [likelihoodKernel_apply]
    exact congrArg ENNReal.toReal hp
  · have hrn0 := Measure.rnDeriv_of_not_haveLebesgueDecomposition hld
    exact Filter.Eventually.of_forall fun p ↦ by simp [likelihoodKernel_apply, hrn0]

/-- When `P.map Prod.swap = P`, `likelihoodKernelLp hmem` is fixed by `adjointKernelL2`. -/
theorem adjointKernelL2_likelihoodKernelLp [IsProbabilityMeasure μ] (hswap : P.map Prod.swap = P)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    MeasureTheory.adjointKernelL2 (likelihoodKernelLp hmem) = likelihoodKernelLp hmem := by
  rw [MeasureTheory.adjointKernelL2_eq_iff]
  filter_upwards [
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp
      (likelihoodKernelLp_ae_eq hmem),
    likelihoodKernel_swap_ae_eq hswap,
    likelihoodKernelLp_ae_eq hmem] with p h1 h2 h3
  have h1' : (likelihoodKernelLp hmem : α × α → ℝ) p.swap = likelihoodKernel μ P p.swap := h1
  simp only [conj_trivial, h1', h2, h3]

/-- When `P.map Prod.swap = P`, `likelihoodIntegralCLM hmem` is self-adjoint on $L^2(\mu)$. -/
theorem isSelfAdjoint_likelihoodIntegralCLM [IsProbabilityMeasure μ] (hswap : P.map Prod.swap = P)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    IsSelfAdjoint (likelihoodIntegralCLM hmem) :=
  MeasureTheory.isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq
    (adjointKernelL2_likelihoodKernelLp hswap hmem)

/-- When `P.map Prod.swap = P`, `likelihoodIntegralCLM hmem` is symmetric as a linear endomorphism.
-/
theorem isSymmetric_likelihoodIntegralCLM [IsProbabilityMeasure μ] (hswap : P.map Prod.swap = P)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    (likelihoodIntegralCLM hmem : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ).IsSymmetric := by
  intro u v
  have hadj := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (isSelfAdjoint_likelihoodIntegralCLM hswap hmem)
  calc ⟪(likelihoodIntegralCLM hmem) u, v⟫_ℝ
      = ⟪u, ContinuousLinearMap.adjoint (likelihoodIntegralCLM hmem) v⟫_ℝ :=
        (ContinuousLinearMap.adjoint_inner_right (likelihoodIntegralCLM hmem) u v).symm
    _ = ⟪u, (likelihoodIntegralCLM hmem) v⟫_ℝ := by rw [hadj]

private lemma isProbabilityMeasure_of_map_fst [IsProbabilityMeasure μ] (hfst : P.map Prod.fst = μ) :
    IsProbabilityMeasure P :=
  ⟨by rw [← Set.preimage_univ (f := Prod.fst),
    ← Measure.map_apply measurable_fst MeasurableSet.univ, hfst, measure_univ]⟩

/-- When `P ≪ μ.prod μ` and `P.map Prod.fst = μ`, the conditional expectation of
`likelihoodKernel μ P (x, y)` over `y ~ μ` equals `1` for `μ`-almost every `x`. -/
theorem ae_integral_likelihoodKernel_eq_one [IsProbabilityMeasure μ]
    (hPQ : P ≪ μ.prod μ) (hfst : P.map Prod.fst = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    (fun x ↦ ∫ y, likelihoodKernel μ P (x, y) ∂μ) =ᵐ[μ] 1 := by
  have hPprob : IsProbabilityMeasure P := isProbabilityMeasure_of_map_fst hfst
  have hint_prod : Integrable (likelihoodKernel μ P) (μ.prod μ) :=
    hmem.integrable one_le_two
  have hint_left : Integrable (fun x ↦ ∫ y, likelihoodKernel μ P (x, y) ∂μ) μ :=
    hint_prod.integral_prod_left
  refine MeasureTheory.ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ ↦ hint_left.integrableOn)
    (fun _ _ _ ↦ (integrable_const (1 : ℝ)).integrableOn) fun A hA _ ↦ ?_
  have hind_prod : Integrable ((A ×ˢ Set.univ).indicator (likelihoodKernel μ P)) (μ.prod μ) :=
    hint_prod.indicator (hA.prod MeasurableSet.univ)
  have hfub : ∫ p, (A ×ˢ Set.univ).indicator (likelihoodKernel μ P) p ∂(μ.prod μ) =
      ∫ x, ∫ y, (A ×ˢ Set.univ).indicator (likelihoodKernel μ P) (x, y) ∂μ ∂μ :=
    integral_prod _ hind_prod
  have hinner : (fun x ↦ ∫ y, (A ×ˢ Set.univ).indicator (likelihoodKernel μ P) (x, y) ∂μ) =
      A.indicator (fun x ↦ ∫ y, likelihoodKernel μ P (x, y) ∂μ) := by
    ext x
    by_cases hx : x ∈ A
    · have hslice : (fun y ↦ (A ×ˢ Set.univ).indicator (likelihoodKernel μ P) (x, y)) =
          fun y ↦ likelihoodKernel μ P (x, y) := by
        ext y
        simp [Set.mem_prod, hx]
      rw [hslice, Set.indicator_of_mem hx]
    · have hslice : (fun y ↦ (A ×ˢ Set.univ).indicator (likelihoodKernel μ P) (x, y)) = 0 := by
        ext y
        simp [Set.mem_prod, hx]
      rw [hslice, Pi.zero_def, integral_zero, Set.indicator_of_notMem hx]
  have hLHS : ∫ x in A, (∫ y, likelihoodKernel μ P (x, y) ∂μ) ∂μ =
      ∫ p in A ×ˢ Set.univ, likelihoodKernel μ P p ∂(μ.prod μ) := by
    rw [← integral_indicator hA, ← hinner, ← hfub,
      integral_indicator (hA.prod MeasurableSet.univ)]
  have hRN : ∫ p in A ×ˢ Set.univ, likelihoodKernel μ P p ∂(μ.prod μ) =
      ∫ p in A ×ˢ Set.univ, (1 : ℝ) ∂P := by
    simpa [likelihoodKernel_apply, mul_one] using
      MeasureTheory.setIntegral_toReal_rnDeriv_mul hPQ (f := fun _ ↦ (1 : ℝ))
        (hA.prod MeasurableSet.univ)
  have hRHS : ∫ p in A ×ˢ Set.univ, (1 : ℝ) ∂P = ∫ x in A, (1 : ℝ) ∂μ := by
    rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      measureReal_def, measureReal_def]
    congr 1
    have hpre : A ×ˢ (Set.univ : Set α) = (Prod.fst : α × α → α) ⁻¹' A := by
      ext ⟨x, y⟩; simp
    rw [hpre, ← Measure.map_apply measurable_fst hA, hfst]
  exact hLHS.trans (hRN.trans hRHS)

/-- The constant-one function is fixed by `likelihoodIntegralCLM hmem`. -/
theorem likelihoodIntegralCLM_constOneLp [IsProbabilityMeasure μ]
    (hPQ : P ≪ μ.prod μ) (hfst : P.map Prod.fst = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    likelihoodIntegralCLM hmem (constOneLp μ) = constOneLp μ := by
  rw [likelihoodIntegralCLM_def, MeasureTheory.hilbertSchmidtIntegralCLM_eq_iff]
  filter_upwards [Measure.ae_ae_of_ae_prod (likelihoodKernelLp_ae_eq hmem),
    ae_integral_likelihoodKernel_eq_one hPQ hfst hmem,
    constOneLp_ae_eq_one μ] with x hslice hint hx1
  have hint_eq : ∫ y, (likelihoodKernelLp hmem : α × α → ℝ) (x, y) * constOneLp μ y ∂μ =
      ∫ y, likelihoodKernel μ P (x, y) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hslice, constOneLp_ae_eq_one μ] with y hy1 hy2
    rw [hy1, hy2, mul_one]
  have hint' : ∫ y, likelihoodKernel μ P (x, y) ∂μ = 1 := hint
  rw [hint_eq, hint', hx1]

/-- `constOneLp μ` is an eigenvector of `likelihoodIntegralCLM hmem` with eigenvalue `1`. -/
theorem hasEigenvector_one_constOneLp [IsProbabilityMeasure μ]
    (hPQ : P ≪ μ.prod μ) (hfst : P.map Prod.fst = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    Module.End.HasEigenvector
      (likelihoodIntegralCLM hmem : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) 1 (constOneLp μ) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨?_, constOneLp_ne_zero μ⟩
  change likelihoodIntegralCLM hmem (constOneLp μ) = (1 : ℝ) • constOneLp μ
  rw [one_smul, likelihoodIntegralCLM_constOneLp hPQ hfst hmem]

end CompactSelfAdjointEigenOne

/-! ### 3. Spectral radius bound without boundedness assumptions -/

section LemmaTwo

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {P : Measure (α × α)}

/-- Bilinear Cauchy--Schwarz bound `|⟪f, L g⟫| ≤ ‖f‖ * ‖g‖` via the joint distribution `P`,
requiring no pointwise boundedness of `f` or `g`. -/
theorem abs_inner_likelihoodIntegralCLM_le [IsProbabilityMeasure μ]
    (hPQ : P ≪ μ.prod μ) (hfst : P.map Prod.fst = μ) (hsnd : P.map Prod.snd = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) (f g : Lp ℝ 2 μ) :
    |⟪f, likelihoodIntegralCLM hmem g⟫_ℝ| ≤ ‖f‖ * ‖g‖ := by
  have hPprob : IsProbabilityMeasure P := isProbabilityMeasure_of_map_fst hfst
  have hmp1 : MeasurePreserving Prod.fst P μ := ⟨measurable_fst, hfst⟩
  have hmp2 : MeasurePreserving Prod.snd P μ := ⟨measurable_snd, hsnd⟩
  have hf1 : MemLp (fun p : α × α ↦ f p.1) 2 P := (Lp.memLp f).comp_measurePreserving hmp1
  have hg2 : MemLp (fun p : α × α ↦ g p.2) 2 P := (Lp.memLp g).comp_measurePreserving hmp2
  have hinner_eq : ⟪f, likelihoodIntegralCLM hmem g⟫_ℝ = ⟪hf1.toLp _, hg2.toLp _⟫_ℝ := by
    rw [inner_likelihoodIntegralCLM_right]
    have hrew : (fun p : α × α ↦ f p.1 * likelihoodKernel μ P p * g p.2) =
        fun p : α × α ↦ (P.rnDeriv (μ.prod μ) p).toReal * (f p.1 * g p.2) := by
      ext p
      rw [likelihoodKernel_apply]
      ring
    rw [hrew, MeasureTheory.integral_toReal_rnDeriv_mul hPQ (f := fun p : α × α ↦ f p.1 * g p.2),
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf1.coeFn_toLp, hg2.coeFn_toLp] with p hp1 hp2
    rw [hp1, hp2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hnorm1 : ‖hf1.toLp _‖ = ‖f‖ := by
    have hcomp : (fun p : α × α ↦ f p.1) = f ∘ Prod.fst := rfl
    rw [Lp.norm_toLp, hcomp,
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) hmp1, Lp.norm_def]
  have hnorm2 : ‖hg2.toLp _‖ = ‖g‖ := by
    have hcomp : (fun p : α × α ↦ g p.2) = g ∘ Prod.snd := rfl
    rw [Lp.norm_toLp, hcomp,
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable g) hmp2, Lp.norm_def]
  rw [hinner_eq]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hnorm1, hnorm2])

/-- Quadratic-form bound `|⟪f, L f⟫| ≤ ‖f‖ ^ 2` for all `f ∈ L^2(μ)`. -/
theorem abs_inner_likelihoodIntegralCLM_self_le [IsProbabilityMeasure μ]
    (hPQ : P ≪ μ.prod μ) (hfst : P.map Prod.fst = μ) (hsnd : P.map Prod.snd = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) (f : Lp ℝ 2 μ) :
    |⟪f, likelihoodIntegralCLM hmem f⟫_ℝ| ≤ ‖f‖ ^ 2 := by
  simpa only [sq] using abs_inner_likelihoodIntegralCLM_le hPQ hfst hsnd hmem f f

/-- Pointwise operator contraction `‖L f‖ ≤ ‖f‖` for all `f ∈ L^2(μ)`. -/
theorem norm_likelihoodIntegralCLM_apply_le [IsProbabilityMeasure μ]
    (hPQ : P ≪ μ.prod μ) (hfst : P.map Prod.fst = μ) (hsnd : P.map Prod.snd = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) (f : Lp ℝ 2 μ) :
    ‖likelihoodIntegralCLM hmem f‖ ≤ ‖f‖ := by
  set y := likelihoodIntegralCLM hmem f
  rcases eq_or_ne y 0 with hy0 | hy0
  · simp [hy0]
  have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hsq : ‖y‖ * ‖y‖ ≤ ‖y‖ * ‖f‖ := by
    calc ‖y‖ * ‖y‖ = ‖y‖ ^ 2 := (sq ‖y‖).symm
      _ = ⟪y, y⟫_ℝ := (real_inner_self_eq_norm_sq y).symm
      _ ≤ |⟪y, likelihoodIntegralCLM hmem f⟫_ℝ| := le_abs_self _
      _ ≤ ‖y‖ * ‖f‖ := abs_inner_likelihoodIntegralCLM_le hPQ hfst hsnd hmem y f
  exact le_of_mul_le_mul_left hsq hpos

/-- Operator norm bound `‖likelihoodIntegralCLM hmem‖ ≤ 1`. -/
theorem opNorm_likelihoodIntegralCLM_le_one [IsProbabilityMeasure μ]
    (hPQ : P ≪ μ.prod μ) (hfst : P.map Prod.fst = μ) (hsnd : P.map Prod.snd = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    ‖likelihoodIntegralCLM hmem‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦
    (norm_likelihoodIntegralCLM_apply_le hPQ hfst hsnd hmem f).trans_eq (one_mul ‖f‖).symm

/-- Every real eigenvalue `r` of `likelihoodIntegralCLM hmem` satisfies `|r| ≤ 1`. -/
theorem abs_eigenvalue_le_one [IsProbabilityMeasure μ]
    (hPQ : P ≪ μ.prod μ) (hfst : P.map Prod.fst = μ) (hsnd : P.map Prod.snd = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ))
    {f : Lp ℝ 2 μ} {r : ℝ}
    (hf : (likelihoodIntegralCLM hmem : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) f = r • f) (hf0 : f ≠ 0) :
    |r| ≤ 1 := by
  have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
  have hmul : |r| * ‖f‖ ≤ 1 * ‖f‖ := by
    calc |r| * ‖f‖ = ‖r • f‖ := (norm_smul r f).symm
      _ = ‖likelihoodIntegralCLM hmem f‖ := by rw [← hf]; rfl
      _ ≤ ‖f‖ := norm_likelihoodIntegralCLM_apply_le hPQ hfst hsnd hmem f
      _ = 1 * ‖f‖ := (one_mul ‖f‖).symm
  exact le_of_mul_le_mul_right hmul hpos

/-- **Lemma 2**: every eigenvalue `r` of the single-letter likelihood
integral operator `\eqref{eqn:kernel}` satisfies `|r| ≤ 1`, with `1` achieved at `constOneLp μ`. -/
theorem lem_eigen [IsProbabilityMeasure μ]
    (hPQ : P ≪ μ.prod μ) (hfst : P.map Prod.fst = μ) (hsnd : P.map Prod.snd = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ))
    {f : Lp ℝ 2 μ} {r : ℝ}
    (hf : (likelihoodIntegralCLM hmem : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) f = r • f) (hf0 : f ≠ 0) :
    |r| ≤ 1 :=
  abs_eigenvalue_le_one hPQ hfst hsnd hmem hf hf0

end LemmaTwo

/-! ### 4. Orthogonal complement operator and decreasing-modulus singular values -/

section OrthogonalSpectrum

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {P : Measure (α × α)}

private lemma map_snd_eq_of_map_swap_of_map_fst (hswap : P.map Prod.swap = P)
    (hfst : P.map Prod.fst = μ) : P.map Prod.snd = μ := by
  have hcomp : Prod.snd = (Prod.fst : α × α → α) ∘ Prod.swap := rfl
  rw [hcomp, ← Measure.map_map measurable_fst measurable_swap, hswap, hfst]

/-- Orthogonal complement `(ℝ ∙ constOneLp μ)ᗮ` of the constant-one subspace inside $L^2(\mu)$.
-/
noncomputable abbrev orthSubmodule (μ : Measure α) [IsFiniteMeasure μ] :
    Submodule ℝ (Lp ℝ 2 μ) :=
  (ℝ ∙ constOneLp μ)ᗮ

/-- Definitional unfolding of `orthSubmodule`. -/
theorem orthSubmodule_def (μ : Measure α) [IsFiniteMeasure μ] :
    orthSubmodule μ = (ℝ ∙ constOneLp μ)ᗮ := rfl

/-- Membership in `orthSubmodule μ` is equivalent to orthogonality to `constOneLp μ`. -/
@[simp, grind =]
theorem mem_orthSubmodule_iff [IsFiniteMeasure μ] {u : Lp ℝ 2 μ} :
    u ∈ orthSubmodule μ ↔ ⟪constOneLp μ, u⟫_ℝ = 0 := by
  rw [orthSubmodule_def, Submodule.mem_orthogonal]
  constructor
  · intro h
    exact h (constOneLp μ) (Submodule.mem_span_singleton_self _)
  · intro hu w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [inner_smul_left, RCLike.conj_to_real, hu, mul_zero]

/-- Membership in `orthSubmodule μ` is equivalent to having zero `μ`-integral. -/
theorem mem_orthSubmodule_iff_integral [IsFiniteMeasure μ] {u : Lp ℝ 2 μ} :
    u ∈ orthSubmodule μ ↔ ∫ x, u x ∂μ = 0 := by
  rw [mem_orthSubmodule_iff, inner_constOneLp_left]

/-- On a probability space, `constOneLp μ` does not belong to `orthSubmodule μ`. -/
theorem constOneLp_notMem_orthSubmodule [IsProbabilityMeasure μ] :
    constOneLp μ ∉ orthSubmodule μ := by
  rw [mem_orthSubmodule_iff, real_inner_self_eq_norm_sq, norm_constOneLp, one_pow]
  exact one_ne_zero

/-- Under symmetry `P.map Prod.swap = P`, `P ≪ μ.prod μ`, and `P.map Prod.fst = μ`, the subspace
`orthSubmodule μ` is invariant under `likelihoodIntegralCLM hmem`. -/
theorem likelihoodIntegralCLM_mem_orthSubmodule [IsProbabilityMeasure μ]
    (hswap : P.map Prod.swap = P) (hPQ : P ≪ μ.prod μ) (hfst : P.map Prod.fst = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) {u : Lp ℝ 2 μ} (hu : u ∈ orthSubmodule μ) :
    likelihoodIntegralCLM hmem u ∈ orthSubmodule μ := by
  rw [mem_orthSubmodule_iff] at hu ⊢
  calc ⟪constOneLp μ, likelihoodIntegralCLM hmem u⟫_ℝ
      = ⟪likelihoodIntegralCLM hmem (constOneLp μ), u⟫_ℝ :=
        ((isSymmetric_likelihoodIntegralCLM hswap hmem) (constOneLp μ) u).symm
    _ = ⟪constOneLp μ, u⟫_ℝ := by rw [likelihoodIntegralCLM_constOneLp hPQ hfst hmem]
    _ = 0 := hu

/-- Restriction of `likelihoodIntegralCLM hmem` compressed onto the closed orthogonal complement
`orthSubmodule μ = (ℝ ∙ constOneLp μ)ᗮ`. -/
@[expose] noncomputable def likelihoodOrthCLM [IsFiniteMeasure μ]
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    ↥(orthSubmodule μ) →L[ℝ] ↥(orthSubmodule μ) :=
  (orthSubmodule μ).orthogonalProjectionOnto ∘L
    (likelihoodIntegralCLM hmem) ∘L (orthSubmodule μ).subtypeL

/-- Definitional unfolding of `likelihoodOrthCLM`. -/
theorem likelihoodOrthCLM_def [IsFiniteMeasure μ]
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    likelihoodOrthCLM hmem =
      (orthSubmodule μ).orthogonalProjectionOnto ∘L
        (likelihoodIntegralCLM hmem) ∘L (orthSubmodule μ).subtypeL := rfl

/-- Pointwise evaluation of `likelihoodOrthCLM`. -/
@[simp, grind =]
theorem likelihoodOrthCLM_apply [IsFiniteMeasure μ]
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) (u : ↥(orthSubmodule μ)) :
    likelihoodOrthCLM hmem u =
      (orthSubmodule μ).orthogonalProjectionOnto (likelihoodIntegralCLM hmem (u : Lp ℝ 2 μ)) := rfl

/-- Because `orthSubmodule μ` is invariant under `likelihoodIntegralCLM hmem`, `likelihoodOrthCLM`
acts without projection bias on `orthSubmodule μ`. -/
theorem coe_likelihoodOrthCLM_apply [IsProbabilityMeasure μ]
    (hswap : P.map Prod.swap = P) (hPQ : P ≪ μ.prod μ) (hfst : P.map Prod.fst = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) (u : ↥(orthSubmodule μ)) :
    (likelihoodOrthCLM hmem u : Lp ℝ 2 μ) = likelihoodIntegralCLM hmem (u : Lp ℝ 2 μ) := by
  have hmem_orth : likelihoodIntegralCLM hmem (u : Lp ℝ 2 μ) ∈ orthSubmodule μ :=
    likelihoodIntegralCLM_mem_orthSubmodule hswap hPQ hfst hmem u.2
  have hproj := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
    ⟨likelihoodIntegralCLM hmem (u : Lp ℝ 2 μ), hmem_orth⟩
  rw [likelihoodOrthCLM_apply]
  exact congrArg Subtype.val hproj

/-- Iterated powers of `likelihoodOrthCLM hmem` agree with powers of `likelihoodIntegralCLM hmem`
under the canonical embedding `↥(orthSubmodule μ) → Lp ℝ 2 μ`. -/
theorem coe_pow_likelihoodOrthCLM_apply [IsProbabilityMeasure μ]
    (hswap : P.map Prod.swap = P) (hPQ : P ≪ μ.prod μ) (hfst : P.map Prod.fst = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) (m : ℕ) (u : ↥(orthSubmodule μ)) :
    ((likelihoodOrthCLM hmem ^ m) u : Lp ℝ 2 μ) =
      ((likelihoodIntegralCLM hmem) ^ m) (u : Lp ℝ 2 μ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ']
    change (likelihoodOrthCLM hmem ((likelihoodOrthCLM hmem ^ m) u) : Lp ℝ 2 μ) =
      likelihoodIntegralCLM hmem (((likelihoodIntegralCLM hmem) ^ m) (u : Lp ℝ 2 μ))
    rw [coe_likelihoodOrthCLM_apply hswap hPQ hfst hmem, ih]

/-- `likelihoodOrthCLM hmem` is a compact operator on `↥(orthSubmodule μ)`. -/
theorem isCompactOperator_likelihoodOrthCLM [IsFiniteMeasure μ]
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    IsCompactOperator (likelihoodOrthCLM hmem) :=
  ((isCompactOperator_likelihoodIntegralCLM hmem).comp_clm
    (orthSubmodule μ).subtypeL).clm_comp (orthSubmodule μ).orthogonalProjectionOnto

/-- `likelihoodOrthCLM hmem` is a Hilbert--Schmidt operator on `↥(orthSubmodule μ)`. -/
theorem isHilbertSchmidt_likelihoodOrthCLM [IsFiniteMeasure μ]
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    (likelihoodOrthCLM hmem).IsHilbertSchmidt :=
  ((isHilbertSchmidt_likelihoodIntegralCLM hmem).comp_right
    (orthSubmodule μ).subtypeL).comp_left (orthSubmodule μ).orthogonalProjectionOnto

/-- Under `P.map Prod.swap = P`, `likelihoodOrthCLM hmem` is symmetric as a linear endomorphism. -/
theorem isSymmetric_likelihoodOrthCLM [IsProbabilityMeasure μ]
    (hswap : P.map Prod.swap = P) (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    (likelihoodOrthCLM hmem : ↥(orthSubmodule μ) →ₗ[ℝ] ↥(orthSubmodule μ)).IsSymmetric := by
  intro u v
  change ⟪likelihoodOrthCLM hmem u, v⟫_ℝ = ⟪u, likelihoodOrthCLM hmem v⟫_ℝ
  calc ⟪likelihoodOrthCLM hmem u, v⟫_ℝ
      = ⟪likelihoodIntegralCLM hmem (u : Lp ℝ 2 μ), (v : Lp ℝ 2 μ)⟫_ℝ :=
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right v _
    _ = ⟪(u : Lp ℝ 2 μ), likelihoodIntegralCLM hmem (v : Lp ℝ 2 μ)⟫_ℝ :=
        isSymmetric_likelihoodIntegralCLM hswap hmem (u : Lp ℝ 2 μ) (v : Lp ℝ 2 μ)
    _ = ⟪u, likelihoodOrthCLM hmem v⟫_ℝ :=
        (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left u _).symm

/-- Under `P.map Prod.swap = P`, `likelihoodOrthCLM hmem` is self-adjoint on `↥(orthSubmodule μ)`.
-/
theorem isSelfAdjoint_likelihoodOrthCLM [IsProbabilityMeasure μ]
    (hswap : P.map Prod.swap = P) (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    IsSelfAdjoint (likelihoodOrthCLM hmem) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (isSymmetric_likelihoodOrthCLM hswap hmem)

/-- Operator norm bound `‖likelihoodOrthCLM hmem‖ ≤ 1`. -/
theorem opNorm_likelihoodOrthCLM_le_one [IsProbabilityMeasure μ]
    (hPQ : P ≪ μ.prod μ) (hfst : P.map Prod.fst = μ) (hsnd : P.map Prod.snd = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    ‖likelihoodOrthCLM hmem‖ ≤ 1 := by
  rw [likelihoodOrthCLM_def]
  have h1 := ContinuousLinearMap.opNorm_comp_le (orthSubmodule μ).orthogonalProjectionOnto
    ((likelihoodIntegralCLM hmem).comp (orthSubmodule μ).subtypeL)
  have h2 := ContinuousLinearMap.opNorm_comp_le (likelihoodIntegralCLM hmem)
    (orthSubmodule μ).subtypeL
  have hp : ‖(orthSubmodule μ).orthogonalProjectionOnto‖ ≤ 1 :=
    (orthSubmodule μ).orthogonalProjectionOnto_norm_le
  have hL : ‖likelihoodIntegralCLM hmem‖ ≤ 1 :=
    opNorm_likelihoodIntegralCLM_le_one hPQ hfst hsnd hmem
  have hs : ‖(orthSubmodule μ).subtypeL‖ ≤ 1 := (orthSubmodule μ).norm_subtypeL_le
  calc ‖(orthSubmodule μ).orthogonalProjectionOnto ∘L
        (likelihoodIntegralCLM hmem ∘L (orthSubmodule μ).subtypeL)‖
      ≤ ‖(orthSubmodule μ).orthogonalProjectionOnto‖ *
          ‖likelihoodIntegralCLM hmem ∘L (orthSubmodule μ).subtypeL‖ := h1
    _ ≤ 1 * (‖likelihoodIntegralCLM hmem‖ * ‖(orthSubmodule μ).subtypeL‖) :=
        mul_le_mul hp h2 (norm_nonneg _) zero_le_one
    _ ≤ 1 * (1 * 1) := by gcongr
    _ = 1 := by norm_num

/-- Decreasing-modulus eigenvalue / singular-value sequence `kernelSingVals`: index `0` is `1`
(corresponding to `constOneLp μ`) and index `n + 1` is the `n`-th approximation number of
`likelihoodOrthCLM hmem`. -/
@[expose] noncomputable def kernelSingVals [IsFiniteMeasure μ]
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((likelihoodOrthCLM hmem).singularValue n : ℝ)

/-- Index `0` of `kernelSingVals` equals `1`. -/
@[simp, grind =]
theorem kernelSingVals_zero [IsFiniteMeasure μ]
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    kernelSingVals hmem 0 = 1 := rfl

/-- Index `n + 1` of `kernelSingVals` equals `((likelihoodOrthCLM hmem).singularValue n : ℝ)`. -/
@[simp, grind =]
theorem kernelSingVals_succ [IsFiniteMeasure μ]
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) (n : ℕ) :
    kernelSingVals hmem (n + 1) = ((likelihoodOrthCLM hmem).singularValue n : ℝ) := rfl

/-- Index `1` of `kernelSingVals` equals `‖likelihoodOrthCLM hmem‖`. -/
theorem kernelSingVals_one [IsFiniteMeasure μ]
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    kernelSingVals hmem 1 = ‖likelihoodOrthCLM hmem‖ := by
  rw [kernelSingVals_succ, ContinuousLinearMap.singularValue_zero, coe_nnNorm]

/-- Every term of `kernelSingVals` is nonnegative. -/
theorem kernelSingVals_nonneg [IsFiniteMeasure μ]
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) (i : ℕ) :
    0 ≤ kernelSingVals hmem i := by
  cases i with
  | zero => exact zero_le_one
  | succ n => exact NNReal.coe_nonneg _

/-- The tail `n ↦ kernelSingVals hmem (n + 1)` is antitone. -/
theorem antitone_kernelSingVals_succ [IsFiniteMeasure μ]
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    Antitone (fun n : ℕ ↦ kernelSingVals hmem (n + 1)) := fun m n hmn ↦ by
  simp only [kernelSingVals_succ, NNReal.coe_le_coe]
  exact (likelihoodOrthCLM hmem).antitone_singularValue hmn

/-- Every term of `kernelSingVals hmem` has absolute value at most `1`. -/
theorem abs_kernelSingVals_le_one [IsProbabilityMeasure μ]
    (hPQ : P ≪ μ.prod μ) (hfst : P.map Prod.fst = μ) (hsnd : P.map Prod.snd = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) (i : ℕ) :
    |kernelSingVals hmem i| ≤ 1 := by
  rw [abs_of_nonneg (kernelSingVals_nonneg hmem i)]
  cases i with
  | zero => simp
  | succ n =>
    rw [kernelSingVals_succ]
    exact (NNReal.coe_le_coe.mpr ((likelihoodOrthCLM hmem).singularValue_le_nnnorm n)).trans
      (opNorm_likelihoodOrthCLM_le_one hPQ hfst hsnd hmem)

/-- The entire sequence `kernelSingVals hmem` is antitone under the joint-law contraction
hypotheses. -/
theorem antitone_kernelSingVals [IsProbabilityMeasure μ]
    (hPQ : P ≪ μ.prod μ) (hfst : P.map Prod.fst = μ) (hsnd : P.map Prod.snd = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    Antitone (kernelSingVals hmem) := by
  intro m n hmn
  cases m with
  | zero =>
    rw [kernelSingVals_zero]
    exact (le_abs_self _).trans (abs_kernelSingVals_le_one hPQ hfst hsnd hmem n)
  | succ m =>
    cases n with
    | zero => omega
    | succ n =>
      exact antitone_kernelSingVals_succ hmem (Nat.succ_le_succ_iff.mp hmn)

/-- The squared singular values `i ↦ kernelSingVals hmem i ^ 2` are summable. -/
theorem summable_sq_kernelSingVals [IsFiniteMeasure μ]
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    Summable (fun i : ℕ ↦ kernelSingVals hmem i ^ 2) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ ↥(orthSubmodule μ)
  have hfin : (likelihoodOrthCLM hmem).hilbertSchmidtEnergy b ≠ ⊤ :=
    (isHilbertSchmidt_likelihoodOrthCLM hmem).hilbertSchmidtEnergy_ne_top b
  have htail : Summable (fun n : ℕ ↦ kernelSingVals hmem (n + 1) ^ 2) :=
    ((likelihoodOrthCLM hmem).hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq b).mp hfin
  exact (summable_nat_add_iff 1).mp (by simpa only [Nat.add_comm 1] using htail)

/-- Spectral decomposition of `likelihoodOrthCLM hmem` matching `kernelSingVals hmem (n + 1)`
with the decreasing rearrangement of `|ν x|` over an orthonormal eigenbasis `b` of
`↥(orthSubmodule μ)`. -/
theorem exists_hilbertBasis_orthSubmodule_kernelSingVals [IsProbabilityMeasure μ]
    (hswap : P.map Prod.swap = P) (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    ∃ (s : Set ↥(orthSubmodule μ)) (b : HilbertBasis s ℝ ↥(orthSubmodule μ)) (nu : s → ℝ),
      ⇑b = ((↑) : s → ↥(orthSubmodule μ)) ∧
      (∀ x : s, likelihoodOrthCLM hmem (b x) = nu x • b x) ∧
      (Tendsto (fun x : s ↦ |nu x|) cofinite (𝓝 0)) ∧
      (∀ n : ℕ, kernelSingVals hmem (n + 1) =
        TauCeti.decreasingRearrangement (fun x : s ↦ |nu x|) n) := by
  obtain ⟨s, b, nu, hb_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
      (isCompactOperator_likelihoodOrthCLM hmem) (isSymmetric_likelihoodOrthCLM hswap hmem)
  have happly : ∀ x : s, likelihoodOrthCLM hmem (b x) = nu x • b x := fun x ↦ by
    rw [hb_coe]
    exact (hev x).apply_eq_smul
  have horth : Pairwise fun x y : s ↦
      ⟪likelihoodOrthCLM hmem (b x), likelihoodOrthCLM hmem (b y)⟫_ℝ = 0 := by
    intro x y hxy
    rw [happly x, happly y, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, b.orthonormal.inner_eq_zero hxy, mul_zero, mul_zero]
  have hnorm : ∀ x : s, ‖likelihoodOrthCLM hmem (b x)‖ = |nu x| := fun x ↦ by
    rw [happly x, norm_smul, Real.norm_eq_abs, b.orthonormal.1 x, mul_one]
  have hnull : Tendsto (fun x : s ↦ |nu x|) cofinite (𝓝 0) := by
    simpa only [hnorm] using
      b.orthonormal.tendsto_norm_apply_cofinite (isCompactOperator_likelihoodOrthCLM hmem)
  refine ⟨s, b, nu, hb_coe, happly, hnull, fun n ↦ ?_⟩
  rw [kernelSingVals_succ, b.singularValue_eq_decreasingRearrangement horth n]
  simp_rw [hnorm]

/-- Full-space Hilbert basis of `Lp ℝ 2 μ` extending `constOneLp μ` by an orthonormal eigenbasis
`b` of `orthSubmodule μ`. -/
theorem exists_hilbertBasis_Lp_eigen_kernelSingVals [IsProbabilityMeasure μ]
    (hswap : P.map Prod.swap = P) (hPQ : P ≪ μ.prod μ) (hfst : P.map Prod.fst = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    ∃ (s : Set ↥(orthSubmodule μ)) (B : HilbertBasis (Option s) ℝ (Lp ℝ 2 μ)) (nu : s → ℝ),
      B none = constOneLp μ ∧
      (∀ x : s, (B (some x) ∈ orthSubmodule μ) ∧
        likelihoodIntegralCLM hmem (B (some x)) = nu x • B (some x)) ∧
      (Tendsto (fun x : s ↦ |nu x|) cofinite (𝓝 0)) ∧
      (∀ n : ℕ, kernelSingVals hmem (n + 1) =
        TauCeti.decreasingRearrangement (fun x : s ↦ |nu x|) n) := by
  classical
  obtain ⟨s, b, nu, _, happly, hnull, hrearr⟩ :=
    exists_hilbertBasis_orthSubmodule_kernelSingVals hswap hmem
  let v : Option s → Lp ℝ 2 μ
    | none => constOneLp μ
    | some x => (b x : Lp ℝ 2 μ)
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rcases i with _ | x <;> rcases j with _ | y
    · simp [v, norm_constOneLp]
    · simp only [v, reduceCtorEq, ↓reduceIte]
      exact mem_orthSubmodule_iff.mp (b y).2
    · simp only [v, reduceCtorEq, ↓reduceIte]
      rw [real_inner_comm]
      exact mem_orthSubmodule_iff.mp (b x).2
    · have hsub : ⟪(b x : Lp ℝ 2 μ), (b y : Lp ℝ 2 μ)⟫_ℝ = ⟪b x, b y⟫_ℝ := rfl
      simp [v, hsub, orthonormal_iff_ite.mp b.orthonormal x y]
  have hbot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun f hf ↦ ?_
    rw [Submodule.mem_orthogonal] at hf
    have hf_orth : f ∈ orthSubmodule μ := by
      rw [mem_orthSubmodule_iff]
      exact hf (constOneLp μ) (Submodule.subset_span ⟨none, rfl⟩)
    let f' : ↥(orthSubmodule μ) := ⟨f, hf_orth⟩
    have hf'0 : f' = 0 := by
      refine b.repr.injective (lp.ext (funext fun x ↦ ?_))
      rw [b.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
      have hmem_span : (b x : Lp ℝ 2 μ) ∈ Submodule.span ℝ (Set.range v) :=
        Submodule.subset_span ⟨some x, rfl⟩
      exact hf _ hmem_span
    exact congrArg Subtype.val hf'0
  let B : HilbertBasis (Option s) ℝ (Lp ℝ 2 μ) := HilbertBasis.mkOfOrthogonalEqBot horth hbot
  have hB_none : B none = constOneLp μ := by
    change HilbertBasis.mkOfOrthogonalEqBot horth hbot none = constOneLp μ
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  have hB_some : ∀ x : s, B (some x) = (b x : Lp ℝ 2 μ) := fun x ↦ by
    change HilbertBasis.mkOfOrthogonalEqBot horth hbot (some x) = (b x : Lp ℝ 2 μ)
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  refine ⟨s, B, nu, hB_none, fun x ↦ ⟨?_, ?_⟩, hnull, hrearr⟩
  · rw [hB_some x]
    exact (b x).2
  · rw [hB_some x, ← coe_likelihoodOrthCLM_apply hswap hPQ hfst hmem (b x), happly x]
    rfl

end OrthogonalSpectrum

/-! ### 5. Operator trace and resolvent trace identities -/

section TraceAndResolvent

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {P : Measure (α × α)}

private lemma isHilbertSchmidt_pow_likelihoodIntegralCLM [SFinite μ]
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) {m : ℕ} (hm : 1 ≤ m) :
    ((likelihoodIntegralCLM hmem) ^ m).IsHilbertSchmidt := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [pow_add, pow_one, ContinuousLinearMap.mul_def]
  exact (isHilbertSchmidt_likelihoodIntegralCLM hmem).comp_left _

private lemma pow_two_mul_mem_traceClass_likelihoodIntegralCLM [SFinite μ]
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) {k : ℕ} (hk : 1 ≤ k) :
    (likelihoodIntegralCLM hmem) ^ (2 * k) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        (Lp ℝ 2 μ) (Lp ℝ 2 μ)).finiteSubmodule := by
  have hm1 : 2 * k = (2 * k - 1) + 1 := by omega
  have hk1 : 1 ≤ 2 * k - 1 := by omega
  rw [hm1, pow_succ', ContinuousLinearMap.mul_def]
  exact (isHilbertSchmidt_likelihoodIntegralCLM hmem).comp_mem_traceClass
    (isHilbertSchmidt_pow_likelihoodIntegralCLM hmem hk1)

private lemma summable_pow_two_mul_kernelSingVals [IsFiniteMeasure μ]
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun i : ℕ ↦ kernelSingVals hmem i ^ (2 * k)) := by
  have hsq := summable_sq_kernelSingVals hmem
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine .of_nonneg_of_le (fun i ↦ pow_nonneg (kernelSingVals_nonneg hmem i) _) (fun i ↦ ?_)
    (hsq.mul_right ((∑' j : ℕ, kernelSingVals hmem j ^ 2) ^ m))
  have hle : kernelSingVals hmem i ^ 2 ≤ ∑' j : ℕ, kernelSingVals hmem j ^ 2 :=
    hsq.le_tsum i fun _ _ ↦ sq_nonneg _
  rw [mul_add, mul_one, pow_add, pow_mul, mul_comm _ (kernelSingVals hmem i ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hle m) (sq_nonneg _)

/-- Integral representation of `((likelihoodIntegralCLM hmem) ^ (2 * k)).operatorTrace` via
`iteratedKernelL2` and `MeasureTheory.operatorTrace_comp_hilbertSchmidtIntegralCLM`. -/
theorem operatorTrace_pow_two_mul_eq_integral [SigmaFinite μ]
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) {k : ℕ} (hk : 1 ≤ k) :
    ((likelihoodIntegralCLM hmem) ^ (2 * k)).operatorTrace =
      ∫ p : α × α,
        (iteratedKernelL2 (likelihoodKernelLp hmem) (2 * k - 2)) p.swap *
          (likelihoodKernelLp hmem) p ∂(μ.prod μ) := by
  have hpow : (likelihoodIntegralCLM hmem) ^ (2 * k) =
      MeasureTheory.hilbertSchmidtIntegralCLM
        (iteratedKernelL2 (likelihoodKernelLp hmem) (2 * k - 2)) ∘L
        MeasureTheory.hilbertSchmidtIntegralCLM (likelihoodKernelLp hmem) := by
    have hidx : 2 * k = (2 * k - 2 + 1) + 1 := by omega
    nth_rw 1 [hidx]
    rw [pow_succ, ContinuousLinearMap.mul_def,
      MeasureTheory.hilbertSchmidtIntegralCLM_iteratedKernelL2 (likelihoodKernelLp hmem)
        (2 * k - 2),
      likelihoodIntegralCLM_def]
  rw [hpow, PaperLib.MeasureTheory.operatorTrace_comp_hilbertSchmidtIntegralCLM]

/-- For `k = 1`, `((likelihoodIntegralCLM hmem) ^ 2).operatorTrace` equals
`‖likelihoodKernelLp hmem‖ ^ 2` when `P.map Prod.swap = P`. -/
theorem operatorTrace_sq_eq_norm_sq [IsProbabilityMeasure μ]
    (hswap : P.map Prod.swap = P) (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    ((likelihoodIntegralCLM hmem) ^ 2).operatorTrace = ‖likelihoodKernelLp hmem‖ ^ 2 := by
  have h1 := operatorTrace_pow_two_mul_eq_integral hmem (k := 1) le_rfl
  simp only [mul_one, Nat.sub_self, iteratedKernelL2_zero] at h1
  rw [h1, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  have hswap_ae := (Measure.measurePreserving_swap (μ := μ)
    (ν := μ)).quasiMeasurePreserving.ae_eq_comp (likelihoodKernelLp_ae_eq hmem)
  filter_upwards [likelihoodKernelLp_ae_eq hmem, hswap_ae,
    likelihoodKernel_swap_ae_eq hswap] with p hp1 hp2 hks
  have hp2' : (likelihoodKernelLp hmem : α × α → ℝ) p.swap = likelihoodKernel μ P p.swap := hp2
  rw [hp2', hks, ← hp1, RCLike.inner_apply, conj_trivial]

/-- For `k = 1`, `((likelihoodIntegralCLM hmem) ^ 2).operatorTrace` equals the `μ.prod μ`-integral
of `likelihoodKernel μ P p ^ 2` when `P.map Prod.swap = P`. -/
theorem operatorTrace_sq_eq_integral [IsProbabilityMeasure μ]
    (hswap : P.map Prod.swap = P) (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    ((likelihoodIntegralCLM hmem) ^ 2).operatorTrace =
      ∫ p : α × α, likelihoodKernel μ P p ^ 2 ∂(μ.prod μ) := by
  have h1 := operatorTrace_pow_two_mul_eq_integral hmem (k := 1) le_rfl
  simp only [mul_one, Nat.sub_self, iteratedKernelL2_zero] at h1
  rw [h1]
  refine integral_congr_ae ?_
  have hswap_ae := (Measure.measurePreserving_swap (μ := μ)
    (ν := μ)).quasiMeasurePreserving.ae_eq_comp (likelihoodKernelLp_ae_eq hmem)
  filter_upwards [likelihoodKernelLp_ae_eq hmem, hswap_ae,
    likelihoodKernel_swap_ae_eq hswap] with p hp1 hp2 hks
  have hp2' : (likelihoodKernelLp hmem : α × α → ℝ) p.swap = likelihoodKernel μ P p.swap := hp2
  rw [hp2', hks, hp1, sq]

private lemma pow_apply_of_apply_eq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) {v : E} {c : ℝ} (hv : T v = c • v) (m : ℕ) :
    (T ^ m) v = (c ^ m) • v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change T ((T ^ m) v) = (c ^ (m + 1)) • v
    rw [ih, map_smul, hv, smul_smul, pow_succ]

private lemma tsum_option_real {s : Type*} {g : Option s → ℝ} (hg : Summable g) :
    (∑' i : Option s, g i) = g none + ∑' x : s, g (some x) := by
  classical
  rw [hg.tsum_eq_add_tsum_ite none]
  congr 1
  have hsupp : Function.support (fun i : Option s ↦ if i = none then 0 else g i) ⊆
      Set.range Option.some := by
    intro i hi
    rcases i with _ | x
    · simp at hi
    · exact ⟨x, rfl⟩
  have heq := (Option.some_injective s).tsum_eq hsupp
  simpa using heq.symm

/-- **Operator trace vs. spectral tail series**: for every `k ≥ 1`,
`((likelihoodIntegralCLM hmem) ^ (2 * k)).operatorTrace =
1 + ∑' n, kernelSingVals hmem (n + 1) ^ (2 * k)`. -/
theorem operatorTrace_pow_two_mul_eq_tsum [IsProbabilityMeasure μ]
    (hswap : P.map Prod.swap = P) (hPQ : P ≪ μ.prod μ) (hfst : P.map Prod.fst = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) {k : ℕ} (hk : 1 ≤ k) :
    ((likelihoodIntegralCLM hmem) ^ (2 * k)).operatorTrace =
      1 + ∑' n : ℕ, kernelSingVals hmem (n + 1) ^ (2 * k) := by
  obtain ⟨s, B, nu, hB_none, hB_some, hnull, hrearr⟩ :=
    exists_hilbertBasis_Lp_eigen_kernelSingVals hswap hPQ hfst hmem
  have htc := pow_two_mul_mem_traceClass_likelihoodIntegralCLM hmem hk
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass htc B]
  have hdiag_sum : Summable fun i : Option s ↦
      ⟪B i, ((likelihoodIntegralCLM hmem) ^ (2 * k)) (B i)⟫_ℝ :=
    ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass htc B
  rw [tsum_option_real hdiag_sum]
  have hnone_fix : likelihoodIntegralCLM hmem (constOneLp μ) = (1 : ℝ) • constOneLp μ := by
    rw [one_smul, likelihoodIntegralCLM_constOneLp hPQ hfst hmem]
  have hnone_term :
      ⟪B none, ((likelihoodIntegralCLM hmem) ^ (2 * k)) (B none)⟫_ℝ = 1 := by
    rw [hB_none, pow_apply_of_apply_eq_smul _ hnone_fix, one_pow, one_smul,
      real_inner_self_eq_norm_sq, norm_constOneLp, one_pow]
  have hsome_term : ∀ x : s,
      ⟪B (some x), ((likelihoodIntegralCLM hmem) ^ (2 * k)) (B (some x))⟫_ℝ =
        |nu x| ^ (2 * k) := fun x ↦ by
    rw [pow_apply_of_apply_eq_smul _ (hB_some x).2, inner_smul_right,
      real_inner_self_eq_norm_sq, B.orthonormal.1 (some x), one_pow, mul_one,
      pow_mul, pow_mul, ← sq_abs (nu x)]
  rw [hnone_term]
  simp_rw [hsome_term]
  congr 1
  have hsing_sum : Summable (fun n : ℕ ↦ kernelSingVals hmem (n + 1) ^ (2 * k)) :=
    (summable_pow_two_mul_kernelSingVals hmem hk).comp_injective Nat.succ_injective
  have hs_sum : Summable (fun x : s ↦ |nu x| ^ (2 * k)) := by
    have hcomp := hdiag_sum.comp_injective (Option.some_injective s)
    simpa only [Function.comp_def, hsome_term] using hcomp
  have hrpow := TauCeti.tsum_ofReal_decreasingRearrangement_rpow
    (fun x : s ↦ abs_nonneg (nu x)) hnull (p := ((2 * k : ℕ) : ℝ)) (by positivity)
  have hL : ∑' n : ℕ, ENNReal.ofReal (TauCeti.decreasingRearrangement (fun x ↦ |nu x|) n) ^
      ((2 * k : ℕ) : ℝ) =
      ENNReal.ofReal (∑' n : ℕ, kernelSingVals hmem (n + 1) ^ (2 * k)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ pow_nonneg (kernelSingVals_nonneg hmem (n + 1)) _) hsing_sum]
    refine tsum_congr fun n ↦ ?_
    rw [← hrearr n, ENNReal.rpow_natCast,
      ENNReal.ofReal_pow (kernelSingVals_nonneg hmem (n + 1))]
  have hR : ∑' x : s, ENNReal.ofReal |nu x| ^ ((2 * k : ℕ) : ℝ) =
      ENNReal.ofReal (∑' x : s, |nu x| ^ (2 * k)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun x ↦ pow_nonneg (abs_nonneg (nu x)) _) hs_sum]
    refine tsum_congr fun x ↦ ?_
    rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (abs_nonneg _)]
  rw [hL, hR] at hrpow
  have hreal := congrArg ENNReal.toReal hrpow
  rw [ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ pow_nonneg (kernelSingVals_nonneg hmem (n + 1)) _),
    ENNReal.toReal_ofReal (tsum_nonneg fun x ↦ pow_nonneg (abs_nonneg (nu x)) _)] at hreal
  exact hreal.symm

/-- **Trace-to-spectral-sum identity**: for every `k ≥ 1`,
`((likelihoodIntegralCLM hmem) ^ (2 * k)).operatorTrace = eigPowSum (kernelSingVals hmem) k`. -/
theorem operatorTrace_pow_two_mul_eq_eigPowSum [IsProbabilityMeasure μ]
    (hswap : P.map Prod.swap = P) (hPQ : P ≪ μ.prod μ) (hfst : P.map Prod.fst = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) {k : ℕ} (hk : 1 ≤ k) :
    ((likelihoodIntegralCLM hmem) ^ (2 * k)).operatorTrace =
      eigPowSum (kernelSingVals hmem) k := by
  rw [operatorTrace_pow_two_mul_eq_tsum hswap hPQ hfst hmem hk,
    eigPowSum_eq_one_add_tsum (kernelSingVals_zero hmem)
      (summable_pow_two_mul_kernelSingVals hmem hk)]

/-- Decomposition of `eigPowSum (kernelSingVals hmem) k` as
`1 + ∑' n, kernelSingVals hmem (n + 1) ^ (2 * k)` and identification with
`((likelihoodIntegralCLM hmem) ^ (2 * k)).operatorTrace`. -/
theorem eigPowSum_kernelSingVals_eq_tsum [IsProbabilityMeasure μ]
    (hswap : P.map Prod.swap = P) (hPQ : P ≪ μ.prod μ) (hfst : P.map Prod.fst = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) {k : ℕ} (hk : 1 ≤ k) :
    eigPowSum (kernelSingVals hmem) k =
      ((likelihoodIntegralCLM hmem) ^ (2 * k)).operatorTrace ∧
    eigPowSum (kernelSingVals hmem) k =
      1 + ∑' n : ℕ, kernelSingVals hmem (n + 1) ^ (2 * k) :=
  ⟨(operatorTrace_pow_two_mul_eq_eigPowSum hswap hPQ hfst hmem hk).symm,
    eigPowSum_eq_one_add_tsum (kernelSingVals_zero hmem)
      (summable_pow_two_mul_kernelSingVals hmem hk)⟩

/-- Integral identity for `eigPowSum (kernelSingVals hmem) k` (`k ≥ 1`) in terms of
`iteratedKernelL2`. -/
theorem eigPowSum_kernelSingVals_eq_integral [IsProbabilityMeasure μ]
    (hswap : P.map Prod.swap = P) (hPQ : P ≪ μ.prod μ) (hfst : P.map Prod.fst = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) {k : ℕ} (hk : 1 ≤ k) :
    eigPowSum (kernelSingVals hmem) k =
      ∫ p : α × α,
        (iteratedKernelL2 (likelihoodKernelLp hmem) (2 * k - 2)) p.swap *
          (likelihoodKernelLp hmem) p ∂(μ.prod μ) := by
  rw [← operatorTrace_pow_two_mul_eq_eigPowSum hswap hPQ hfst hmem hk,
    operatorTrace_pow_two_mul_eq_integral hmem hk]

/-- For `k = 1`, `eigPowSum (kernelSingVals hmem) 1 = ‖likelihoodKernelLp hmem‖ ^ 2`. -/
theorem eigPowSum_kernelSingVals_one_eq_norm_sq [IsProbabilityMeasure μ]
    (hswap : P.map Prod.swap = P) (hPQ : P ≪ μ.prod μ) (hfst : P.map Prod.fst = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    eigPowSum (kernelSingVals hmem) 1 = ‖likelihoodKernelLp hmem‖ ^ 2 := by
  rw [← operatorTrace_pow_two_mul_eq_eigPowSum hswap hPQ hfst hmem le_rfl,
    mul_one, operatorTrace_sq_eq_norm_sq hswap hmem]

/-- When every non-trivial singular value squared is strictly less than `1`,
`‖likelihoodOrthCLM hmem‖ < 1`. -/
theorem norm_likelihoodOrthCLM_lt_one_of_kernelSingVals_lt [IsFiniteMeasure μ]
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ))
    (hlt : ∀ i : ℕ, kernelSingVals hmem (i + 1) ^ 2 < 1) :
    ‖likelihoodOrthCLM hmem‖ < 1 := by
  have h1 := hlt 0
  rw [zero_add, kernelSingVals_one] at h1
  nlinarith [norm_nonneg (likelihoodOrthCLM hmem)]

/-- Under `∀ i, kernelSingVals hmem (i + 1) ^ 2 < 1`, the operator `1 - likelihoodOrthCLM hmem ^ 2`
is invertible on `↥(orthSubmodule μ)`. -/
theorem isUnit_one_sub_sq_likelihoodOrthCLM [IsFiniteMeasure μ]
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ))
    (hlt : ∀ i : ℕ, kernelSingVals hmem (i + 1) ^ 2 < 1) :
    IsUnit (1 - likelihoodOrthCLM hmem ^ 2) := by
  have hnorm_lt : ‖likelihoodOrthCLM hmem‖ < 1 :=
    norm_likelihoodOrthCLM_lt_one_of_kernelSingVals_lt hmem hlt
  have hsq_lt : ‖likelihoodOrthCLM hmem ^ 2‖ < 1 := by
    rw [pow_two, ContinuousLinearMap.mul_def]
    calc ‖likelihoodOrthCLM hmem ∘L likelihoodOrthCLM hmem‖
        ≤ ‖likelihoodOrthCLM hmem‖ * ‖likelihoodOrthCLM hmem‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ < 1 * 1 := mul_self_lt_mul_self (norm_nonneg _) hnorm_lt
      _ = 1 := one_mul 1
  exact isUnit_one_sub_of_norm_lt_one hsq_lt

/-- **Resolvent trace identity** on `(ℝ ∙ constOneLp μ)ᗮ`: under
`∀ i, kernelSingVals hmem (i + 1) ^ 2 < 1`, the spectral ratio sum
`spectralRatioSum (kernelSingVals hmem)` equals the operator trace of
`(likelihoodOrthCLM hmem ^ 2) ∘L (1 - likelihoodOrthCLM hmem ^ 2)⁻¹` on `↥(orthSubmodule μ)`. -/
theorem spectralRatioSum_kernelSingVals_eq_operatorTrace [IsProbabilityMeasure μ]
    (hswap : P.map Prod.swap = P)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ))
    (hlt : ∀ i : ℕ, kernelSingVals hmem (i + 1) ^ 2 < 1) :
    spectralRatioSum (kernelSingVals hmem) =
      ((likelihoodOrthCLM hmem ^ 2) ∘L
        (↑((isUnit_one_sub_sq_likelihoodOrthCLM hmem hlt).unit⁻¹) :
          ↥(orthSubmodule μ) →L[ℝ] ↥(orthSubmodule μ))).operatorTrace := by
  let T := likelihoodOrthCLM hmem
  let hunit := isUnit_one_sub_sq_likelihoodOrthCLM hmem hlt
  let R : ↥(orthSubmodule μ) →L[ℝ] ↥(orthSubmodule μ) := ↑(hunit.unit⁻¹)
  have hnorm_lt : ‖T‖ < 1 := norm_likelihoodOrthCLM_lt_one_of_kernelSingVals_lt hmem hlt
  have hT_hs : T.IsHilbertSchmidt := isHilbertSchmidt_likelihoodOrthCLM hmem
  have hmem_tc : (T ^ 2) ∘L R ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        ↥(orthSubmodule μ) ↥(orthSubmodule μ)).finiteSubmodule := by
    rw [pow_two, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    exact hT_hs.comp_mem_traceClass (hT_hs.comp_right R)
  obtain ⟨s, b, nu, _, happly, hnull, hrearr⟩ :=
    exists_hilbertBasis_orthSubmodule_kernelSingVals hswap hmem
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem_tc b]
  have hnu_le : ∀ x : s, |nu x| ≤ ‖T‖ := fun x ↦ by
    have hnorm : |nu x| = ‖T (b x)‖ := by
      rw [happly x, norm_smul, Real.norm_eq_abs, b.orthonormal.1 x, mul_one]
    rw [hnorm]
    calc ‖T (b x)‖ ≤ ‖T‖ * ‖b x‖ := T.le_opNorm _
      _ = ‖T‖ := by rw [b.orthonormal.1 x, mul_one]
  have hnu_sq_lt : ∀ x : s, nu x ^ 2 < 1 := fun x ↦ by
    have h1 : |nu x| < 1 := (hnu_le x).trans_lt hnorm_lt
    rw [← sq_abs (nu x)]
    nlinarith [abs_nonneg (nu x)]
  have hR_apply : ∀ x : s, R (b x) = (1 - nu x ^ 2)⁻¹ • b x := fun x ↦ by
    have hsub : ((1 : ↥(orthSubmodule μ) →L[ℝ] ↥(orthSubmodule μ)) - T ^ 2) (b x) =
        (1 - nu x ^ 2) • b x := by
      rw [FunLike.coe_sub, Pi.sub_apply, one_apply_eq_self,
        pow_apply_of_apply_eq_smul T (happly x) 2, sub_smul, one_smul]
    have hinv : R (((1 : ↥(orthSubmodule μ) →L[ℝ] ↥(orthSubmodule μ)) - T ^ 2) (b x)) = b x := by
      change (R ∘L (1 - T ^ 2)) (b x) = b x
      have hm : R ∘L (1 - T ^ 2) = 1 := by
        rw [← ContinuousLinearMap.mul_def]
        exact Units.inv_mul hunit.unit
      rw [hm, one_apply_eq_self]
    have hne : 1 - nu x ^ 2 ≠ 0 := (sub_pos.mpr (hnu_sq_lt x)).ne'
    calc R (b x)
        = ((1 - nu x ^ 2)⁻¹ * (1 - nu x ^ 2)) • R (b x) := by
          rw [inv_mul_cancel₀ hne, one_smul]
      _ = (1 - nu x ^ 2)⁻¹ • R ((1 - nu x ^ 2) • b x) := by rw [mul_smul, map_smul]
      _ = (1 - nu x ^ 2)⁻¹ • b x := by rw [← hsub, hinv]
  have hdiag : ∀ x : s,
      ⟪b x, ((T ^ 2) ∘L R) (b x)⟫_ℝ = |nu x| ^ 2 / (1 - |nu x| ^ 2) := fun x ↦ by
    rw [ContinuousLinearMap.comp_apply, hR_apply x, map_smul,
      pow_apply_of_apply_eq_smul T (happly x) 2, smul_smul, inner_smul_right,
      real_inner_self_eq_norm_sq, b.orthonormal.1 x, one_pow, mul_one,
      sq_abs (nu x), div_eq_inv_mul]
  simp_rw [hdiag]
  have hdiag_sum : Summable (fun x : s ↦ |nu x| ^ 2 / (1 - |nu x| ^ 2)) := by
    have hsum :=
      (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hmem_tc b).of_norm
    simpa only [hdiag] using hsum
  have hrat_sum := summable_spectralRatioSum (summable_sq_kernelSingVals hmem) hlt
  let Φ : ℝ≥0∞ → ℝ≥0∞ := fun u ↦
    if u ≤ ENNReal.ofReal ‖T‖ then ENNReal.ofReal (u.toReal ^ 2 / (1 - u.toReal ^ 2)) else ⊤
  have hΦ_zero : Φ 0 = 0 := by simp [Φ]
  have hΦ_mono : Monotone Φ := by
    intro u v huv
    by_cases hv : v ≤ ENNReal.ofReal ‖T‖
    · have hu : u ≤ ENNReal.ofReal ‖T‖ := huv.trans hv
      simp only [Φ, hu, hv, ↓reduceIte]
      have hv_lt_top : v < ⊤ := hv.trans_lt ENNReal.ofReal_lt_top
      have huv_real : u.toReal ≤ v.toReal := ENNReal.toReal_mono hv_lt_top.ne huv
      have hv_le_norm : v.toReal ≤ ‖T‖ :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans
          (ENNReal.toReal_ofReal (norm_nonneg T)).le
      have hu0 : 0 ≤ u.toReal := ENNReal.toReal_nonneg
      have hv1 : v.toReal ^ 2 < 1 := by
        have : v.toReal < 1 := hv_le_norm.trans_lt hnorm_lt
        nlinarith
      have hden_v : 0 < 1 - v.toReal ^ 2 := sub_pos.mpr hv1
      have hsq_le : u.toReal ^ 2 ≤ v.toReal ^ 2 := pow_le_pow_left₀ hu0 huv_real 2
      have hden_le : 1 - v.toReal ^ 2 ≤ 1 - u.toReal ^ 2 := sub_le_sub_left hsq_le 1
      have hdiv_le : u.toReal ^ 2 / (1 - u.toReal ^ 2) ≤ v.toReal ^ 2 / (1 - v.toReal ^ 2) :=
        div_le_div₀ (sq_nonneg _) hsq_le hden_v hden_le
      exact ENNReal.ofReal_le_ofReal hdiv_le
    · simp only [Φ, hv, ↓reduceIte, le_top]
  have hcomp_eq := TauCeti.tsum_comp_ofReal_decreasingRearrangement
    (fun x : s ↦ abs_nonneg (nu x)) hnull hΦ_mono hΦ_zero
  have hL : ∑' n : ℕ, Φ (ENNReal.ofReal (TauCeti.decreasingRearrangement (fun x ↦ |nu x|) n)) =
      ENNReal.ofReal (spectralRatioSum (kernelSingVals hmem)) := by
    rw [spectralRatioSum_def, ENNReal.ofReal_tsum_of_nonneg (fun i ↦ ?_) hrat_sum]
    · refine tsum_congr fun n ↦ ?_
      have hle_norm : kernelSingVals hmem (n + 1) ≤ ‖T‖ := by
        calc kernelSingVals hmem (n + 1) ≤ kernelSingVals hmem (0 + 1) :=
              antitone_kernelSingVals_succ hmem (Nat.zero_le n)
          _ = ‖T‖ := kernelSingVals_one hmem
      have hle_enn : ENNReal.ofReal (kernelSingVals hmem (n + 1)) ≤ ENNReal.ofReal ‖T‖ :=
        ENNReal.ofReal_le_ofReal hle_norm
      rw [← hrearr n]
      dsimp only [Φ]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle_enn)),
        ENNReal.toReal_ofReal (kernelSingVals_nonneg hmem (n + 1))]
    · exact div_nonneg (sq_nonneg _) (sub_pos.mpr (hlt i)).le
  have hR : ∑' x : s, Φ (ENNReal.ofReal |nu x|) =
      ENNReal.ofReal (∑' x : s, |nu x| ^ 2 / (1 - |nu x| ^ 2)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun x ↦ ?_) hdiag_sum]
    · refine tsum_congr fun x ↦ ?_
      have hle_enn : ENNReal.ofReal |nu x| ≤ ENNReal.ofReal ‖T‖ :=
        ENNReal.ofReal_le_ofReal (hnu_le x)
      dsimp only [Φ]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle_enn)),
        ENNReal.toReal_ofReal (abs_nonneg (nu x))]
    · have h1 : |nu x| ^ 2 < 1 := by simpa only [sq_abs] using hnu_sq_lt x
      exact div_nonneg (sq_nonneg _) (sub_pos.mpr h1).le
  rw [hL, hR] at hcomp_eq
  have hreal := congrArg ENNReal.toReal hcomp_eq
  have hnonneg_L : 0 ≤ spectralRatioSum (kernelSingVals hmem) :=
    spectralRatioSum_nonneg hlt
  have hnonneg_R : 0 ≤ ∑' x : s, |nu x| ^ 2 / (1 - |nu x| ^ 2) :=
    tsum_nonneg fun x ↦ div_nonneg (sq_nonneg _)
      (sub_pos.mpr (by simpa only [sq_abs] using hnu_sq_lt x)).le
  rw [ENNReal.toReal_ofReal hnonneg_L, ENNReal.toReal_ofReal hnonneg_R] at hreal
  exact hreal

/-- Equivalent `Ring.inverse` formulation of `spectralRatioSum_kernelSingVals_eq_operatorTrace`. -/
theorem spectralRatioSum_kernelSingVals_eq_operatorTrace_ringInverse [IsProbabilityMeasure μ]
    (hswap : P.map Prod.swap = P)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ))
    (hlt : ∀ i : ℕ, kernelSingVals hmem (i + 1) ^ 2 < 1) :
    spectralRatioSum (kernelSingVals hmem) =
      ((likelihoodOrthCLM hmem ^ 2) ∘L Ring.inverse (1 - likelihoodOrthCLM hmem ^ 2)).operatorTrace
    := by
  rw [spectralRatioSum_kernelSingVals_eq_operatorTrace hswap hmem hlt]
  congr 2
  exact (Ring.inverse_unit (isUnit_one_sub_sq_likelihoodOrthCLM hmem hlt).unit).symm

end TraceAndResolvent

/-! ### 6. Concrete Bernoulli kernel spectrum witness -/

section BernoulliWitness

private noncomputable def fairBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0) • Measure.dirac true + (1 / 2 : ℝ≥0) • Measure.dirac false

private lemma isProbabilityMeasure_fairBoolMeasure : IsProbabilityMeasure fairBoolMeasure := by
  refine ⟨?_⟩
  simp only [fairBoolMeasure, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
    mul_one, ← ENNReal.coe_add]
  exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)

private lemma fairBoolMeasure_singleton (a : Bool) :
    fairBoolMeasure {a} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  cases a <;> simp [fairBoolMeasure, ENNReal.smul_def,
    Measure.dirac_apply' _ (measurableSet_singleton _)]

private lemma prod_fairBoolMeasure_singleton (a b : Bool) :
    (fairBoolMeasure.prod fairBoolMeasure) {(a, b)} = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, fairBoolMeasure_singleton,
    fairBoolMeasure_singleton]
  exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) * (1 / 2) = 1 / 4)

private noncomputable def corrBernoulliJoint : Measure (Bool × Bool) :=
  (3 / 8 : ℝ≥0) • Measure.dirac (true, true) +
  (1 / 8 : ℝ≥0) • Measure.dirac (true, false) +
  (1 / 8 : ℝ≥0) • Measure.dirac (false, true) +
  (3 / 8 : ℝ≥0) • Measure.dirac (false, false)

private lemma isProbabilityMeasure_corrBernoulliJoint :
    IsProbabilityMeasure corrBernoulliJoint := by
  refine ⟨?_⟩
  simp only [corrBernoulliJoint, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
    mul_one, ← ENNReal.coe_add]
  exact_mod_cast (by norm_num : (3 / 8 : ℝ≥0) + 1 / 8 + 1 / 8 + 3 / 8 = 1)

private lemma corrBernoulliJoint_singleton (a b : Bool) :
    corrBernoulliJoint {(a, b)} =
      if a = b then ((3 / 8 : ℝ≥0) : ℝ≥0∞) else ((1 / 8 : ℝ≥0) : ℝ≥0∞) := by
  cases a <;> cases b <;>
    simp [corrBernoulliJoint, ENNReal.smul_def, Measure.dirac_apply' _ (measurableSet_singleton _)]

private lemma corrBernoulliJoint_map_swap :
    corrBernoulliJoint.map Prod.swap = corrBernoulliJoint := by
  rw [corrBernoulliJoint]
  simp only [Measure.map_add _ _ measurable_swap,
    Measure.map_smul _ measurable_swap.aemeasurable,
    Measure.map_dirac' measurable_swap, Prod.swap_prod_mk]
  ac_rfl

private lemma corrBernoulliJoint_map_fst :
    corrBernoulliJoint.map Prod.fst = fairBoolMeasure := by
  rw [corrBernoulliJoint, fairBoolMeasure]
  simp only [Measure.map_add _ _ measurable_fst,
    Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_dirac' measurable_fst]
  rw [add_assoc ((3 / 8 : ℝ≥0) • _ + (1 / 8 : ℝ≥0) • _), ← add_smul, ← add_smul,
    show (3 / 8 + 1 / 8 : ℝ≥0) = 1 / 2 by norm_num,
    show (1 / 8 + 3 / 8 : ℝ≥0) = 1 / 2 by norm_num]

private lemma corrBernoulliJoint_ac :
    corrBernoulliJoint ≪ fairBoolMeasure.prod fairBoolMeasure := by
  intro s hs0
  suffices h : s = ∅ by simp [h]
  ext ⟨a, b⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hx0 := measure_mono_null (Set.singleton_subset_iff.mpr hx) hs0
  rw [prod_fairBoolMeasure_singleton] at hx0
  simp at hx0

private lemma likelihoodKernel_corrBernoulliJoint (a b : Bool) :
    likelihoodKernel fairBoolMeasure corrBernoulliJoint (a, b) =
      if a = b then (3 / 2 : ℝ) else (1 / 2 : ℝ) := by
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  have : IsProbabilityMeasure corrBernoulliJoint := isProbabilityMeasure_corrBernoulliJoint
  have hset := Measure.setLIntegral_rnDeriv corrBernoulliJoint_ac {(a, b)}
  rw [Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac' (a, b) (Measure.measurable_rnDeriv _ _), smul_eq_mul] at hset
  have htoReal := congrArg ENNReal.toReal hset
  rw [ENNReal.toReal_mul, prod_fairBoolMeasure_singleton, corrBernoulliJoint_singleton,
    ← likelihoodKernel_apply fairBoolMeasure corrBernoulliJoint (a, b)] at htoReal
  have hq : (((1 / 4 : ℝ≥0) : ℝ≥0∞)).toReal = 1 / 4 := by norm_num
  rw [hq] at htoReal
  split_ifs at htoReal ⊢ <;>
    (try rw [show (((3 / 8 : ℝ≥0) : ℝ≥0∞)).toReal = 3 / 8 by norm_num] at htoReal) <;>
    (try rw [show (((1 / 8 : ℝ≥0) : ℝ≥0∞)).toReal = 1 / 8 by norm_num] at htoReal) <;>
    linarith

private lemma memLp_likelihoodKernel_corrBernoulliJoint :
    MemLp (likelihoodKernel fairBoolMeasure corrBernoulliJoint) 2
      (fairBoolMeasure.prod fairBoolMeasure) := by
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  refine MemLp.of_bound (aestronglyMeasurable_likelihoodKernel _ _) (3 / 2) ?_
  refine Filter.Eventually.of_forall fun ⟨a, b⟩ ↦ ?_
  rw [likelihoodKernel_corrBernoulliJoint, Real.norm_eq_abs]
  split_ifs <;> norm_num

private lemma integral_fairBoolMeasure (f : Bool → ℝ) :
    ∫ x, f x ∂fairBoolMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  rw [fairBoolMeasure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  simp [NNReal.smul_def, smul_eq_mul]

private lemma eq_of_ae_eq_fairBoolMeasure {f g : Bool → ℝ}
    (h : f =ᵐ[fairBoolMeasure] g) (b : Bool) : f b = g b := by
  by_contra hne
  have hb0 := measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp h)
  rw [fairBoolMeasure_singleton] at hb0
  simp at hb0

private lemma witnessLam_zero : witnessLam 0 = 1 := rfl
private lemma witnessLam_one : witnessLam 1 = 1 / 2 := rfl
private lemma witnessLam_succ_succ (n : ℕ) : witnessLam (n + 2) = 0 := rfl

/-- Concrete intended-domain kernel-spectrum witness on `Bool` (`μ = fairBoolMeasure`,
`P = corrBernoulliJoint`, correlation `ρ = 1 / 2`): proves all standing hypotheses hold jointly,
identifies `kernelSingVals hmem = witnessLam` (`1, 1 / 2, 0, ...`), and verifies
`eigPowSum (kernelSingVals hmem) 1 = 5 / 4`, `((likelihoodIntegralCLM hmem) ^ 2).operatorTrace =
5 / 4`, `‖likelihoodKernelLp hmem‖ ^ 2 = 5 / 4`, `spectralRatioSum (kernelSingVals hmem) = 1 / 3`,
and the orthogonal resolvent trace identity `= 1 / 3`. -/
theorem witness_bernoulli_kernel_spectrum :
    ∃ (μB : Measure Bool) (PB : Measure (Bool × Bool))
      (_ : IsProbabilityMeasure μB)
      (hmem : MemLp (likelihoodKernel μB PB) 2 (μB.prod μB))
      (_ : PB.map Prod.swap = PB)
      (_ : PB ≪ μB.prod μB)
      (_ : PB.map Prod.fst = μB)
      (_ : PB.map Prod.snd = μB)
      (hlt : ∀ i : ℕ, kernelSingVals hmem (i + 1) ^ 2 < 1),
      kernelSingVals hmem = witnessLam ∧
      eigPowSum (kernelSingVals hmem) 1 = 5 / 4 ∧
      ((likelihoodIntegralCLM hmem) ^ 2).operatorTrace = 5 / 4 ∧
      ‖likelihoodKernelLp hmem‖ ^ 2 = 5 / 4 ∧
      spectralRatioSum (kernelSingVals hmem) = 1 / 3 ∧
      ((likelihoodOrthCLM hmem ^ 2) ∘L
        (↑((isUnit_one_sub_sq_likelihoodOrthCLM hmem hlt).unit⁻¹) :
          ↥(orthSubmodule μB) →L[ℝ] ↥(orthSubmodule μB))).operatorTrace = 1 / 3 := by
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  have hmem := memLp_likelihoodKernel_corrBernoulliJoint
  have hswap := corrBernoulliJoint_map_swap
  have hPQ := corrBernoulliJoint_ac
  have hfst := corrBernoulliJoint_map_fst
  have hsnd := map_snd_eq_of_map_swap_of_map_fst hswap hfst
  let signBool : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hsign_mem : MemLp signBool 2 fairBoolMeasure :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun b ↦ by cases b <;> norm_num [signBool])
  let v : Lp ℝ 2 fairBoolMeasure := hsign_mem.toLp signBool
  have hv_eval : ∀ b : Bool, v b = signBool b :=
    fun b ↦ eq_of_ae_eq_fairBoolMeasure hsign_mem.coeFn_toLp b
  have hv_mem : v ∈ orthSubmodule fairBoolMeasure := by
    rw [mem_orthSubmodule_iff_integral, integral_fairBoolMeasure, hv_eval true, hv_eval false]
    norm_num [signBool]
  let v' : ↥(orthSubmodule fairBoolMeasure) := ⟨v, hv_mem⟩
  have hv'_ne : v' ≠ 0 := by
    intro h0
    have hv0 : v = 0 := congrArg Subtype.val h0
    have h1 := eq_of_ae_eq_fairBoolMeasure (Lp.coeFn_zero ℝ 2 fairBoolMeasure) true
    rw [← hv0, hv_eval true] at h1
    norm_num [signBool] at h1
  have hspan_all : ∀ u : ↥(orthSubmodule fairBoolMeasure),
      ((u : Lp ℝ 2 fairBoolMeasure) true) • v' = u := by
    intro u
    have hu_int : ∫ x, (u : Lp ℝ 2 fairBoolMeasure) x ∂fairBoolMeasure = 0 :=
      mem_orthSubmodule_iff_integral.mp u.2
    rw [integral_fairBoolMeasure] at hu_int
    have hu_false : (u : Lp ℝ 2 fairBoolMeasure) false = -(u : Lp ℝ 2 fairBoolMeasure) true := by
      linarith
    apply Subtype.ext; apply Lp.ext
    refine Filter.Eventually.of_forall fun b ↦ ?_
    have hcoe : (((((u : Lp ℝ 2 fairBoolMeasure) true) • v' :
        ↥(orthSubmodule fairBoolMeasure)) : Lp ℝ 2 fairBoolMeasure) : Bool → ℝ) =ᵐ[fairBoolMeasure]
        fun x ↦ ((u : Lp ℝ 2 fairBoolMeasure) true) * v x :=
      Lp.coeFn_smul ((u : Lp ℝ 2 fairBoolMeasure) true) v
    rw [eq_of_ae_eq_fairBoolMeasure hcoe b]
    cases b <;> simp [hv_eval, signBool, hu_false]
  have hTv' : likelihoodOrthCLM hmem v' = (1 / 2 : ℝ) • v' := by
    apply Subtype.ext
    rw [coe_likelihoodOrthCLM_apply hswap hPQ hfst hmem v']
    change likelihoodIntegralCLM hmem v = (1 / 2 : ℝ) • v
    apply Lp.ext
    refine Filter.Eventually.of_forall fun a ↦ ?_
    rw [eq_of_ae_eq_fairBoolMeasure (coeFn_likelihoodIntegralCLM hmem v) a,
      eq_of_ae_eq_fairBoolMeasure (Lp.coeFn_smul (1 / 2 : ℝ) v) a, Pi.smul_apply, smul_eq_mul,
      integral_fairBoolMeasure, likelihoodKernel_corrBernoulliJoint,
      likelihoodKernel_corrBernoulliJoint, hv_eval true, hv_eval false, hv_eval a]
    cases a <;> norm_num [signBool]
  have hT_eq : likelihoodOrthCLM hmem =
      (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ↥(orthSubmodule fairBoolMeasure) := by
    ext u
    rw [← hspan_all u]
    simp only [map_smul, smul_apply, ContinuousLinearMap.id_apply, hTv']
    rfl
  have hrank : Module.rank ℝ ↥(orthSubmodule fairBoolMeasure) ≤ 1 :=
    rank_le_one_iff.mpr ⟨v', fun u ↦ ⟨(u : Lp ℝ 2 fairBoolMeasure) true, hspan_all u⟩⟩
  have : Nontrivial ↥(orthSubmodule fairBoolMeasure) := ⟨⟨v', 0, hv'_ne⟩⟩
  have hT_norm : ‖likelihoodOrthCLM hmem‖ = 1 / 2 := by
    rw [hT_eq, norm_smul, ContinuousLinearMap.norm_id, Real.norm_of_nonneg (by norm_num), mul_one]
  have hsing_eq : kernelSingVals hmem = witnessLam := by
    ext i
    rcases i with _ | _ | n
    · rw [kernelSingVals_zero, witnessLam_zero]
    · rw [kernelSingVals_one, hT_norm, witnessLam_one]
    · rw [kernelSingVals_succ]
      have hle : Module.rank ℝ ↥(orthSubmodule fairBoolMeasure) ≤ ((n + 1 : ℕ) : Cardinal) :=
        hrank.trans (by exact_mod_cast (by omega : 1 ≤ n + 1))
      rw [(likelihoodOrthCLM hmem).singularValue_eq_zero_of_rank_domain_le hle,
        NNReal.coe_zero, witnessLam_succ_succ]
  have hlt : ∀ i : ℕ, kernelSingVals hmem (i + 1) ^ 2 < 1 := by
    rw [hsing_eq]
    intro i; rcases i with _ | i
    · rw [zero_add, witnessLam_one]; norm_num
    · rw [witnessLam_succ_succ]; norm_num
  have heig1 : eigPowSum (kernelSingVals hmem) 1 = 5 / 4 := by
    rw [hsing_eq, eigPowSum_def, tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · rw [Finset.sum_pair (by decide), witnessLam_zero, witnessLam_one]; norm_num
    · intro i hi; rcases i with _ | _ | i
      · simp at hi
      · simp at hi
      · rw [witnessLam_succ_succ]; norm_num
  have htr_sq : ((likelihoodIntegralCLM hmem) ^ 2).operatorTrace = 5 / 4 := by
    simpa only [mul_one] using
      (operatorTrace_pow_two_mul_eq_eigPowSum hswap hPQ hfst hmem (k := 1) le_rfl).trans heig1
  have hnorm_sq : ‖likelihoodKernelLp hmem‖ ^ 2 = 5 / 4 := by
    rw [← operatorTrace_sq_eq_norm_sq hswap hmem, htr_sq]
  have hrat : spectralRatioSum (kernelSingVals hmem) = 1 / 3 := by
    rw [hsing_eq, spectralRatioSum_def, tsum_eq_single 0]
    · rw [zero_add, witnessLam_one]; norm_num
    · intro i hi; rcases i with _ | i
      · contradiction
      · rw [witnessLam_succ_succ]; norm_num
  have hres : ((likelihoodOrthCLM hmem ^ 2) ∘L
      (↑((isUnit_one_sub_sq_likelihoodOrthCLM hmem hlt).unit⁻¹) :
        ↥(orthSubmodule fairBoolMeasure) →L[ℝ] ↥(orthSubmodule fairBoolMeasure))).operatorTrace =
      1 / 3 := by
    rw [← spectralRatioSum_kernelSingVals_eq_operatorTrace hswap hmem hlt, hrat]
  exact ⟨fairBoolMeasure, corrBernoulliJoint, isProbabilityMeasure_fairBoolMeasure, hmem,
    hswap, hPQ, hfst, hsnd, hlt, hsing_eq, heig1, htr_sq, hnorm_sq, hrat, hres⟩

end BernoulliWitness

end Papers.arxiv_2311_05874
