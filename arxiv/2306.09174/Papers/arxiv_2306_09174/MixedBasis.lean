module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Potts, Pascal Schröter, "ANOVA
   approximation with mixed tensor product basis on scattered points", arXiv:2306.09174,
   https://arxiv.org/abs/2306.09174. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09174.Defs

/-!
# Mixed Tensor Product Orthonormal Bases and Repaired Wiener Characterization

Formalization of Sections 2.1 and 2.2 of Daniel Potts and Pascal Schröter,
*ANOVA approximation with mixed tensor product basis on scattered points*
(`NFMT.tex`, lines 185–255), built on
`Papers.«arxiv-2306.09174».Defs` and
`PaperLib.Analysis.ProductAnova.{AnovaDecomposition, UnitIntervalBases, WienerSpace}`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2306.09174»`:

* **Repaired continuous-representative, $L^\infty$, and $L^1$ Wiener theorems**:
  * `Papers.«arxiv-2306.09174».memLp_top_of_mem_wienerSubmodule_bcf`,
    `Papers.«arxiv-2306.09174».lemma_s10_wiener_continuous_rep_bcf`,
    `Papers.«arxiv-2306.09174».memLp_top_of_mem_wienerSubmodule`,
    `Papers.«arxiv-2306.09174».lemma_s10_wiener_continuous_rep`,
    `Papers.«arxiv-2306.09174».lemma_s10_l1_wiener_rep`,
    `Papers.«arxiv-2306.09174».remark_s10_wiener_embeddings`.
* **Sharpness counterexample**:
  * `Papers.«arxiv-2306.09174».erratum_lemma_s10_discontinuous_basis`.
* **Stone–Weierstrass uniform span density for the mixed basis**:
  * `Papers.«arxiv-2306.09174».dense_span_mixedModeFun`.
* **Mixed Wiener continuous representatives, partial sums, polynomial spans, and ANOVA
  compatibility**:
  * `Papers.«arxiv-2306.09174».mixed_wiener_continuous_rep`,
    `Papers.«arxiv-2306.09174».mixed_wienerFunPred_iff`,
    `Papers.«arxiv-2306.09174».mixed_wienerFunPred_continuous_rep`,
    `Papers.«arxiv-2306.09174».partialSumFun`,
    `Papers.«arxiv-2306.09174».toLp_partialSumFun_eq_partialSumLp`,
    `Papers.«arxiv-2306.09174».tendsto_partialSumFun`,
    `Papers.«arxiv-2306.09174».mixedPartialSumFun`,
    `Papers.«arxiv-2306.09174».toLp_mixedPartialSumFun_eq_partialSumLp`,
    `Papers.«arxiv-2306.09174».tendsto_mixedPartialSumFun`,
    `Papers.«arxiv-2306.09174».mem_mixedPolySubmodule_finset_iff`,
    `Papers.«arxiv-2306.09174».map_toLp_mixedPolySubmodule_eq_modeSpanLp`,
    `Papers.«arxiv-2306.09174».dependsOn_mixedWienerRep_anovaTerm`,
    `Papers.«arxiv-2306.09174».dependsOn_mixedWienerRep_anovaTrunc`.
* **Unconditional non-degenerate 4D mixed-basis witness**:
  * `Papers.«arxiv-2306.09174».mixedBasis_nfmt_section5_witness`.

## Source correspondence

* `NFMT.tex` (lines 185–255):
  * Section `\label{sec:2.1}` (lines 185–218):
    * Weighted $L^p$ and Wiener space $\mathcal{A}(\mathbb{D}, \omega)$ (lines 186–198):
      `Papers.«arxiv-2306.09174».lemma_s10_l1_wiener_rep`.
    * Lemma `\label{s:10}` and Remark (lines 199–213):
      `Papers.«arxiv-2306.09174».memLp_top_of_mem_wienerSubmodule_bcf`,
      `Papers.«arxiv-2306.09174».lemma_s10_wiener_continuous_rep_bcf`,
      `Papers.«arxiv-2306.09174».memLp_top_of_mem_wienerSubmodule`,
      `Papers.«arxiv-2306.09174».lemma_s10_wiener_continuous_rep`,
      `Papers.«arxiv-2306.09174».remark_s10_wiener_embeddings`,
      `Papers.«arxiv-2306.09174».erratum_lemma_s10_discontinuous_basis`.
    * Partial sums $S_{\mathcal{I}}(\mathcal{B}) f$ and polynomial span
      $\mathcal{T}_{\mathcal{I}}(\mathcal{B})$ in `\eqref{eq:30}` (lines 214–217):
      `Papers.«arxiv-2306.09174».partialSumFun`,
      `Papers.«arxiv-2306.09174».partialSumFun_mem_polySubmodule`,
      `Papers.«arxiv-2306.09174».toLp_partialSumFun_eq_partialSumLp`,
      `Papers.«arxiv-2306.09174».tendsto_partialSumFun`,
      `Papers.«arxiv-2306.09174».mixedPartialSumFun`,
      `Papers.«arxiv-2306.09174».mixedPartialSumFun_mem_mixedPolySubmodule`,
      `Papers.«arxiv-2306.09174».toLp_mixedPartialSumFun_eq_partialSumLp`,
      `Papers.«arxiv-2306.09174».tendsto_mixedPartialSumFun`,
      `Papers.«arxiv-2306.09174».mem_mixedPolySubmodule_finset_iff`,
      `Papers.«arxiv-2306.09174».map_toLp_mixedPolySubmodule_eq_modeSpanLp`.
  * Section `\label{sec:2.2}` (lines 219–255), Definition `\label{d:1}`:
    * Mixed product basis density and mixed Wiener–ANOVA compatibility:
      `Papers.«arxiv-2306.09174».dense_span_mixedModeFun`,
      `Papers.«arxiv-2306.09174».mixed_wiener_continuous_rep`,
      `Papers.«arxiv-2306.09174».mixed_wienerFunPred_iff`,
      `Papers.«arxiv-2306.09174».mixed_wienerFunPred_continuous_rep`,
      `Papers.«arxiv-2306.09174».dependsOn_mixedWienerRep_anovaTerm`,
      `Papers.«arxiv-2306.09174».dependsOn_mixedWienerRep_anovaTrunc`.

## Formalization notes

1. **Missing continuity and uniform density hypotheses (Lemma `\label{s:10}` and Remark,
   lines 199–213)**: `NFMT.tex` assumes only $\sup_{k \in \mathcal{K}} \|\phi_k\|_{L^\infty} <
   \infty$ without requiring each $\phi_k$ to admit a continuous representative.
   `Papers.«arxiv-2306.09174».erratum_lemma_s10_discontinuous_basis` uses
   `AddCircle.flippedFourierBasis` to show that uniform $L^\infty$ boundedness alone allows
   Wiener elements with no continuous representative. Moreover, `NFMT.tex` defines
   $\mathcal{A}(\mathbb{D}, \omega)$ inside $L^1(\mathbb{D}, \omega)$ and deduces
   $\mathcal{A} \subseteq L^2$ without uniform span density or outer closed regularity;
   `Papers.«arxiv-2306.09174».lemma_s10_wiener_continuous_rep`,
   `Papers.«arxiv-2306.09174».lemma_s10_l1_wiener_rep`, and
   `Papers.«arxiv-2306.09174».remark_s10_wiener_embeddings` supply these exact hypotheses, and
   `Papers.«arxiv-2306.09174».dense_span_mixedModeFun` discharges uniform span density for the
   mixed basis $\mathcal{B}^{\mathbf{d}}$.
2. **Codomain typo in Remark (line 206)**: `NFMT.tex` writes
   $C(\mathbb{D}) := \{f : \mathbb{D} \to \mathbb{R} \mid f \text{ continuous}\}$, whereas $L^p$,
   $\phi_k^{\exp}$, and $\mathcal{A}(\mathbb{D}, \omega)$ are $\mathbb{C}$-valued (`C(α, ℂ)`).
-/

public section

namespace Papers.arxiv_2306_09174

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ComplexConjugate ENNReal InnerProductSpace

/-! ### 1. Repaired Continuous-Representative and Remark Embeddings -/

section RepairedLemmaS10

section BcfVersion

variable {α κ : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  {μ : Measure α} [IsFiniteMeasure μ] (b : HilbertBasis κ ℂ (Lp ℂ 2 μ))
  (φ : κ → (α →ᵇ ℂ))

/-- Every element of `wienerSubmodule b` under a uniformly bounded continuous basis belongs to
`L^∞(μ)` with `eLpNorm (f : α → ℂ) ∞ μ ≤ ENNReal.ofReal (M * wienerNorm b f)`. -/
theorem memLp_top_of_mem_wienerSubmodule_bcf
    (hφ : ∀ k, b k = BoundedContinuousFunction.toLp 2 μ ℂ (φ k)) {M : ℝ} (hM : ∀ k, ‖φ k‖ ≤ M)
    {f : Lp ℂ 2 μ} (hf : f ∈ wienerSubmodule b) :
    MemLp (f : α → ℂ) ∞ μ ∧ eLpNorm (f : α → ℂ) ∞ μ ≤ ENNReal.ofReal (M * wienerNorm b f) := by
  have hae : (f : α → ℂ) =ᵐ[μ] wienerBcfRep b φ f := (wienerBcfRep_ae_eq b φ hφ hM hf).symm
  have hbound : ∀ᵐ x ∂μ, ‖(f : α → ℂ) x‖ ≤ M * wienerNorm b f := by
    filter_upwards [hae] with x hx
    rw [hx]
    exact norm_wienerBcfRep_apply_le b φ hM hf x
  refine ⟨memLp_top_of_bound (Lp.aestronglyMeasurable f) (M * wienerNorm b f) hbound, ?_⟩
  have hel := eLpNorm_le_of_ae_bound (p := ∞) (Lp.aestronglyMeasurable f) hbound
  simpa using hel

/-- Repaired continuous-representative theorem in `α →ᵇ ℂ` on any finite Borel topological space
with uniformly bounded continuous basis modes: provides the bounded continuous representative,
`L²(μ)` equality, a.e. equality, supremum bound, and `L^∞(μ)` embedding. -/
theorem lemma_s10_wiener_continuous_rep_bcf
    (hφ : ∀ k, b k = BoundedContinuousFunction.toLp 2 μ ℂ (φ k)) {M : ℝ} (hM : ∀ k, ‖φ k‖ ≤ M)
    {f : Lp ℂ 2 μ} (hf : f ∈ wienerSubmodule b) :
    BoundedContinuousFunction.toLp 2 μ ℂ (wienerBcfRep b φ f) = f ∧
      (f : α → ℂ) =ᵐ[μ] wienerBcfRep b φ f ∧
      ‖wienerBcfRep b φ f‖ ≤ M * wienerNorm b f ∧
      MemLp (f : α → ℂ) ∞ μ ∧
      eLpNorm (f : α → ℂ) ∞ μ ≤ ENNReal.ofReal (M * wienerNorm b f) := by
  obtain ⟨hmem, hel⟩ := memLp_top_of_mem_wienerSubmodule_bcf b φ hφ hM hf
  exact ⟨toLp_wienerBcfRep b φ hφ hM hf, (wienerBcfRep_ae_eq b φ hφ hM hf).symm,
    norm_wienerBcfRep_le b φ hM hf, hmem, hel⟩

end BcfVersion

section CompactVersion

variable {α κ : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [BorelSpace α]
  {μ : Measure α} [IsFiniteMeasure μ] (b : HilbertBasis κ ℂ (Lp ℂ 2 μ)) (φ : κ → C(α, ℂ))

/-- On a compact space, every element of `wienerSubmodule b` under a uniformly bounded continuous
basis belongs to `L^∞(μ)` with `eLpNorm (f : α → ℂ) ∞ μ ≤ ENNReal.ofReal (M * wienerNorm b f)`. -/
theorem memLp_top_of_mem_wienerSubmodule
    (hφ : ∀ k, b k = ContinuousMap.toLp 2 μ ℂ (φ k)) {M : ℝ} (hM : ∀ k, ‖φ k‖ ≤ M)
    {f : Lp ℂ 2 μ} (hf : f ∈ wienerSubmodule b) :
    MemLp (f : α → ℂ) ∞ μ ∧ eLpNorm (f : α → ℂ) ∞ μ ≤ ENNReal.ofReal (M * wienerNorm b f) := by
  have hae : (f : α → ℂ) =ᵐ[μ] wienerContinuousRep b φ f :=
    (wienerContinuousRep_ae_eq b φ hφ hM hf).symm
  have hbound : ∀ᵐ x ∂μ, ‖(f : α → ℂ) x‖ ≤ M * wienerNorm b f := by
    filter_upwards [hae] with x hx
    rw [hx]
    exact norm_wienerContinuousRep_apply_le b φ hM hf x
  refine ⟨memLp_top_of_bound (Lp.aestronglyMeasurable f) (M * wienerNorm b f) hbound, ?_⟩
  have hel := eLpNorm_le_of_ae_bound (p := ∞) (Lp.aestronglyMeasurable f) hbound
  simpa using hel

/-- Repaired continuous-representative theorem on a compact finite Borel space with uniformly
bounded continuous basis modes: `wienerContinuousRep b φ f` represents `f` in `L²(μ)` and a.e.,
satisfies the uniform norm bound `‖g‖ ≤ M * wienerNorm b f`, and places `f` in `L^∞(μ)`. -/
theorem lemma_s10_wiener_continuous_rep
    (hφ : ∀ k, b k = ContinuousMap.toLp 2 μ ℂ (φ k)) {M : ℝ} (hM : ∀ k, ‖φ k‖ ≤ M)
    {f : Lp ℂ 2 μ} (hf : f ∈ wienerSubmodule b) :
    ContinuousMap.toLp 2 μ ℂ (wienerContinuousRep b φ f) = f ∧
      (f : α → ℂ) =ᵐ[μ] wienerContinuousRep b φ f ∧
      ‖wienerContinuousRep b φ f‖ ≤ M * wienerNorm b f ∧
      MemLp (f : α → ℂ) ∞ μ ∧
      eLpNorm (f : α → ℂ) ∞ μ ≤ ENNReal.ofReal (M * wienerNorm b f) := by
  obtain ⟨hmem, hel⟩ := memLp_top_of_mem_wienerSubmodule b φ hφ hM hf
  exact ⟨toLp_wienerContinuousRep b φ hφ hM hf, (wienerContinuousRep_ae_eq b φ hφ hM hf).symm,
    norm_wienerContinuousRep_le b φ hM hf, hmem, hel⟩

/-- Repaired `L¹`-to-`L² ∩ L^∞ ∩ C` Wiener characterization on a compact finite Borel space with
outer closed approximation and uniformly dense continuous basis span: any `f` satisfying
`wienerFunPred μ φ f` belongs to `L²(μ)`, `wienerSubmodule b`, and `L^∞(μ)`, and admits a
continuous representative bounded by `M * wienerNorm b (hf2.toLp f)`. -/
theorem lemma_s10_l1_wiener_rep [HasOuterApproxClosed α]
    (hφ : ∀ k, b k = ContinuousMap.toLp 2 μ ℂ (φ k)) {M : ℝ} (hM : ∀ k, ‖φ k‖ ≤ M)
    (hdense : Dense (Submodule.span ℂ (Set.range φ) : Set C(α, ℂ)))
    {f : α → ℂ} (hf : wienerFunPred μ φ f) :
    ∃ hf2 : MemLp f 2 μ,
      hf2.toLp f ∈ wienerSubmodule b ∧
      MemLp f ∞ μ ∧
      eLpNorm f ∞ μ ≤ ENNReal.ofReal (M * wienerNorm b (hf2.toLp f)) ∧
      f =ᵐ[μ] wienerContinuousRep b φ (hf2.toLp f) ∧
      ‖wienerContinuousRep b φ (hf2.toLp f)‖ ≤ M * wienerNorm b (hf2.toLp f) := by
  obtain ⟨g, hf2, hfg, hmem, hrep⟩ := exists_continuous_ae_eq_of_wienerFunPred b φ hφ hM hdense hf
  obtain ⟨_, htop, hbound, hmemInf, helInf⟩ := lemma_s10_wiener_continuous_rep b φ hφ hM hmem
  have hf_ae : f =ᵐ[μ] (hf2.toLp f : α → ℂ) := hf2.coeFn_toLp.symm
  refine ⟨hf2, hmem, hmemInf.ae_eq hf_ae.symm, ?_, hrep ▸ hfg, hrep ▸ hbound⟩
  rwa [eLpNorm_congr_ae hf_ae]

/-- Continuous embedding, `L^∞(μ)` supremum bound, and `L²(μ)` norm-bound properties of the
Wiener space on a compact finite Borel space with uniformly bounded continuous basis modes:
every `f ∈ wienerSubmodule b` admits a continuous representative in `C(α, ℂ)` and belongs to both
`L^∞(μ)` and `L²(μ)` with `‖f‖_{L^∞} ≤ M * wienerNorm b f` and `‖f‖ ≤ wienerNorm b f`. -/
theorem remark_s10_wiener_embeddings
    (hφ : ∀ k, b k = ContinuousMap.toLp 2 μ ℂ (φ k)) {M : ℝ} (hM : ∀ k, ‖φ k‖ ≤ M)
    {f : Lp ℂ 2 μ} (hf : f ∈ wienerSubmodule b) :
    (∃ g : C(α, ℂ), ContinuousMap.toLp 2 μ ℂ g = f ∧ ‖g‖ ≤ M * wienerNorm b f) ∧
      (∃ hfInf : MemLp (f : α → ℂ) ∞ μ, ‖hfInf.toLp (f : α → ℂ)‖ ≤ M * wienerNorm b f) ∧
      MemLp (f : α → ℂ) 2 μ ∧
      ‖f‖ ≤ wienerNorm b f := by
  obtain ⟨htop, -, hbound, hmemInf, helInf⟩ := lemma_s10_wiener_continuous_rep b φ hφ hM hf
  have hnonneg : 0 ≤ M * wienerNorm b f := (norm_nonneg _).trans hbound
  refine ⟨⟨wienerContinuousRep b φ f, htop, hbound⟩, ⟨hmemInf, ?_⟩, Lp.memLp f,
    norm_le_wienerNorm b hf⟩
  rw [Lp.norm_toLp (f : α → ℂ) hmemInf]
  exact ENNReal.toReal_le_of_le_ofReal hnonneg helInf

end CompactVersion

end RepairedLemmaS10

/-! ### 2. Sharpness Counterexample on `AddCircle 1` -/

section ErratumDiscontinuousBasis

open AddCircle

/-- Sharpness counterexample for the continuous-representative Wiener lemma. On the unit circle
`(AddCircle 1, haarAddCircle)`, `AddCircle.flippedFourierBasis` is a Hilbert basis of
`L²(haarAddCircle)` every element of which has `L^∞` norm at most `1` and admits a measurable
representative bounded everywhere by `1`. Its zeroth basis element `flippedFourierBasis 0` belongs
to the Wiener space with Wiener norm `1` (and satisfies both `L¹` integrability and summability
of basis moments), yet admits no continuous a.e. representative. -/
theorem erratum_lemma_s10_discontinuous_basis :
    (∀ k : ℤ, eLpNorm (flippedFourierBasis k : AddCircle (1 : ℝ) → ℂ) ∞ haarAddCircle ≤ 1) ∧
      (∀ k : ℤ, ∃ ψ : AddCircle (1 : ℝ) → ℂ, Measurable ψ ∧ (∀ x, ‖ψ x‖ ≤ 1) ∧
        (flippedFourierBasis k : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle] ψ) ∧
      flippedFourierBasis 0 ∈ wienerSubmodule flippedFourierBasis ∧
      wienerNorm flippedFourierBasis (flippedFourierBasis 0) = 1 ∧
      Integrable (flippedFourierBasis 0 : AddCircle (1 : ℝ) → ℂ) haarAddCircle ∧
      Summable (fun k : ℤ ↦
        ‖∫ x, star ((flippedFourierBasis k : AddCircle (1 : ℝ) → ℂ) x) *
          (flippedFourierBasis 0 : AddCircle (1 : ℝ) → ℂ) x ∂haarAddCircle‖) ∧
      (¬ ∃ g : AddCircle (1 : ℝ) → ℂ, Continuous g ∧
        (flippedFourierBasis 0 : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle] g) ∧
      (¬ ∃ g : C(AddCircle (1 : ℝ), ℂ),
        ContinuousMap.toLp 2 haarAddCircle ℂ g = flippedFourierBasis 0) := by
  have hel : ∀ k : ℤ,
      eLpNorm (flippedFourierBasis k : AddCircle (1 : ℝ) → ℂ) ∞ haarAddCircle ≤ 1 := fun k ↦ by
    have hle := eLpNorm_le_of_ae_bound (p := ∞) (Lp.aestronglyMeasurable (flippedFourierBasis k))
      (ae_norm_flippedFourierBasis_le_one k)
    simpa using hle
  have hint : Integrable (flippedFourierBasis 0 : AddCircle (1 : ℝ) → ℂ) haarAddCircle :=
    (Lp.memLp (flippedFourierBasis 0)).integrable one_le_two
  have hsum : Summable (fun k : ℤ ↦
      ‖∫ x, star ((flippedFourierBasis k : AddCircle (1 : ℝ) → ℂ) x) *
        (flippedFourierBasis 0 : AddCircle (1 : ℝ) → ℂ) x ∂haarAddCircle‖) := by
    have hcoeff : (fun k : ℤ ↦
        ‖∫ x, star ((flippedFourierBasis k : AddCircle (1 : ℝ) → ℂ) x) *
          (flippedFourierBasis 0 : AddCircle (1 : ℝ) → ℂ) x ∂haarAddCircle‖) =
        fun k : ℤ ↦ ‖basisCoeff flippedFourierBasis (flippedFourierBasis 0) k‖ := by
      ext k
      rw [basisCoeff_eq_integral]
    rw [hcoeff]
    exact (mem_wienerSubmodule_iff_basisCoeff flippedFourierBasis (flippedFourierBasis 0)).mp
      flippedFourierBasis_zero_mem_wienerSubmodule
  exact ⟨hel, exists_bounded_ae_eq_flippedFourierBasis,
    flippedFourierBasis_zero_mem_wienerSubmodule, wienerNorm_flippedFourierBasis_zero, hint,
    hsum, not_exists_continuous_ae_eq_flippedFourierBasis_zero,
    not_exists_continuousMap_toLp_eq_flippedFourierBasis_zero⟩

end ErratumDiscontinuousBasis

/-! ### 3. Uniform Span Density for the Mixed Tensor Product Basis -/

section MixedDensity

private lemma cos_modes_mul_mem_span (f : ℕ → C(unitInterval, ℂ)) (θ : unitInterval → ℝ)
    (hf0 : f 0 = 1)
    (hfne : ∀ {k : ℕ}, k ≠ 0 → ∀ x, f k x = ((Real.sqrt 2 * Real.cos (k * θ x) : ℝ) : ℂ))
    (m n : ℕ) : f m * f n ∈ Submodule.span ℂ (Set.range f) := by
  by_cases hm : m = 0
  · subst hm; rw [hf0, one_mul]; exact Submodule.subset_span ⟨n, rfl⟩
  by_cases hn : n = 0
  · subst hn; rw [hf0, mul_one]; exact Submodule.subset_span ⟨m, rfl⟩
  let d : ℕ := Int.natAbs ((m : ℤ) - n)
  have hsm : m + n ≠ 0 := by omega
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have heq : f m * f n =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • f (m + n) +
        ((if d = 0 then (1 : ℝ) else 1 / Real.sqrt 2 : ℝ) : ℂ) • f d := by
    ext x
    have htrig : 2 * Real.cos (m * θ x) * Real.cos (n * θ x) =
        Real.cos ((m + n : ℕ) * θ x) + Real.cos ((d : ℕ) * θ x) := by
      have hcos : 2 * Real.cos ((m : ℝ) * θ x) * Real.cos ((n : ℝ) * θ x) =
          Real.cos ((m : ℝ) * θ x + (n : ℝ) * θ x) +
            Real.cos ((m : ℝ) * θ x - (n : ℝ) * θ x) := by
        rw [Real.cos_add, Real.cos_sub]; ring
      rw [hcos]; congr 1
      · congr 1; push_cast; ring
      · rw [show (m : ℝ) * θ x - (n : ℝ) * θ x = ((m : ℤ) - n : ℤ) * θ x by push_cast; ring]
        rcases le_total (n : ℤ) m with h | h
        · have hn' : (d : ℤ) = (m : ℤ) - n := Int.natAbs_of_nonneg (sub_nonneg.mpr h)
          rw [← Int.cast_natCast d, hn']
        · have hn' : (d : ℤ) = -((m : ℤ) - n) := Int.ofNat_natAbs_of_nonpos (sub_nonpos.mpr h)
          rw [← Real.cos_neg, ← Int.cast_natCast d, hn', Int.cast_neg, neg_mul]
    simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul]
    rw [hfne hm x, hfne hn x, hfne hsm x, ← Complex.ofReal_mul,
      show Real.sqrt 2 * Real.cos (m * θ x) * (Real.sqrt 2 * Real.cos (n * θ x)) =
        2 * Real.cos (m * θ x) * Real.cos (n * θ x) by
        calc _ = (Real.sqrt 2 * Real.sqrt 2) * (Real.cos (m * θ x) * Real.cos (n * θ x)) := by ring
          _ = _ := by rw [hsq]; ring, htrig]
    by_cases hd : d = 0
    · have hfd : f 0 x = 1 := by rw [hf0]; rfl
      have hite : (if d = 0 then (1 : ℝ) else 1 / Real.sqrt 2) = 1 := by simp [hd]
      rw [hite, hd, hfd, mul_one, Nat.cast_zero, zero_mul, Real.cos_zero,
        ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1; field_simp [hsqrt2]
    · have hite : (if d = 0 then (1 : ℝ) else 1 / Real.sqrt 2) = 1 / Real.sqrt 2 := by simp [hd]
      rw [hite, hfne hd x, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1
      field_simp [hsqrt2]
  rw [heq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨m + n, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩))

private lemma modeFun_mul_mem_span (k : BasisKind) (m n : k.Index) :
    k.modeFun m * k.modeFun n ∈ Submodule.span ℂ (Set.range k.modeFun) := by
  cases k
  · simp only [BasisKind.modeFun_exp]
    refine Submodule.subset_span ⟨m + n, by ext x; simp⟩
  · rw [show BasisKind.cos.modeFun = unitInterval.unitCosineFun from funext BasisKind.modeFun_cos]
    refine cos_modes_mul_mem_span unitInterval.unitCosineFun (fun x ↦ Real.pi * x)
      unitInterval.unitCosineFun_zero (fun {r} hr x ↦ by
        rw [unitInterval.unitCosineFun_of_ne_zero hr,
          show Real.pi * (r : ℝ) * (x : ℝ) = (r : ℝ) * (Real.pi * (x : ℝ)) by ring]) m n
  · rw [show BasisKind.alg.modeFun = unitInterval.unitChebyshevFun
      from funext BasisKind.modeFun_alg]
    refine cos_modes_mul_mem_span unitInterval.unitChebyshevFun
      (fun x ↦ Real.arccos (2 * (x : ℝ) - 1)) unitInterval.unitChebyshevFun_zero
      (fun {r} hr x ↦ unitInterval.unitChebyshevFun_of_ne_zero hr x) m n

private lemma modeFun_oneIdx_injective (k : BasisKind) :
    Function.Injective (fun x : k.Domain ↦ k.modeFun k.oneIdx x) := by
  cases k
  · intro x y heq
    simp only [BasisKind.oneIdx_exp, BasisKind.modeFun_exp, _root_.fourier_one] at heq
    exact @AddCircle.injective_toCircle 1 one_ne_zero x y (Circle.coe_inj.mp heq)
  · intro x y heq
    simp only [BasisKind.oneIdx_cos, BasisKind.modeFun_cos] at heq
    rw [unitInterval.unitCosineFun_of_ne_zero one_ne_zero,
      unitInterval.unitCosineFun_of_ne_zero one_ne_zero] at heq
    have hre := congrArg Complex.re heq
    simp only [Nat.cast_one, mul_one, Complex.ofReal_re] at hre
    have hcos := mul_left_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne' hre
    exact Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos
      ⟨mul_nonneg Real.pi_pos.le x.2.1, mul_le_of_le_one_right Real.pi_pos.le x.2.2⟩
      ⟨mul_nonneg Real.pi_pos.le y.2.1, mul_le_of_le_one_right Real.pi_pos.le y.2.2⟩ hcos))
  · intro x y heq
    simp only [BasisKind.oneIdx_alg, BasisKind.modeFun_alg,
      unitInterval.unitChebyshevFun_eq_eval_T, one_ne_zero, ↓reduceIte, Nat.cast_one,
      Polynomial.Chebyshev.T_one, Polynomial.eval_X] at heq
    have hre := congrArg Complex.re heq
    simp only [Complex.ofReal_re] at hre
    have hlin := mul_left_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne' hre
    exact Subtype.ext (by linarith)

noncomputable section

private def evalMode {ι : Type*} (sig : ι → BasisKind) (j : ι)
    (f : C((sig j).Domain, ℂ)) : C(MixedDomain sig, ℂ) :=
  f.comp ⟨fun x ↦ x j, continuous_apply j⟩

private lemma prod_evalMode_mem_span {ι : Type*} [Fintype ι] (sig : ι → BasisKind)
    (S : Finset ι) :
    ∀ F : ∀ j : ι, C((sig j).Domain, ℂ),
      (∀ j ∈ S, F j ∈ Submodule.span ℂ (Set.range (sig j).modeFun)) →
      (∀ j ∉ S, ∃ n : (sig j).Index, F j = (sig j).modeFun n) →
      (∏ j : ι, evalMode sig j (F j)) ∈
        Submodule.span ℂ (Set.range (mixedModeFun sig)) := by
  classical
  induction S using Finset.induction with
  | empty =>
      intro F _ hmodes
      choose k hk using fun j ↦ hmodes j (Finset.notMem_empty j)
      exact Submodule.subset_span ⟨k, by ext x; simp [evalMode, mixedModeFun_apply, hk]⟩
  | @insert a S ha ih =>
      intro F hspan hmodes
      have hfactor (g : C((sig a).Domain, ℂ)) :
          (∏ j : ι, evalMode sig j (Function.update F a g j)) =
            evalMode sig a g * ∏ j ∈ Finset.univ.erase a, evalMode sig j (F j) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
        congr 1
        · simp
        · exact Finset.prod_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [show F = Function.update F a (F a) by ext j; by_cases h : j = a <;> simp [h]]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ (hspan a (Finset.mem_insert_self a S))
      · rintro g ⟨n, rfl⟩
        refine ih (Function.update F a ((sig a).modeFun n)) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
        · have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
          simpa [Function.update_of_ne hja] using hspan j (Finset.mem_insert_of_mem hj)
        · by_cases hja : j = a
          · subst hja; exact ⟨n, by simp⟩
          · have hj' : j ∉ insert a S := by simpa [Finset.mem_insert, hja] using hj
            simpa [Function.update_of_ne hja] using hmodes j hj'
      · rw [hfactor 0]; simp [evalMode]
      · intro g₁ g₂ _ _ hg₁ hg₂
        have h1 := hg₁; have h2 := hg₂
        rw [hfactor g₁] at h1; rw [hfactor g₂] at h2; rw [hfactor (g₁ + g₂)]
        rw [show evalMode sig a (g₁ + g₂) = evalMode sig a g₁ + evalMode sig a g₂ by
          ext x; simp [evalMode], add_mul]
        exact Submodule.add_mem _ h1 h2
      · intro c g _ hg
        have h1 := hg
        rw [hfactor g] at h1; rw [hfactor (c • g)]
        rw [show evalMode sig a (c • g) = c • evalMode sig a g by ext x; simp [evalMode],
          smul_mul_assoc]
        exact Submodule.smul_mem _ c h1

private def mixedSpanStarSubalgebra {ι : Type*} [Fintype ι] (sig : ι → BasisKind) :
    StarSubalgebra ℂ C(MixedDomain sig, ℂ) where
  carrier := Submodule.span ℂ (Set.range (mixedModeFun sig))
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  one_mem' := Submodule.subset_span ⟨0, mixedModeFun_zero sig⟩
  mul_mem' {a b} ha hb := by
    induction ha using Submodule.span_induction with
    | mem _ hax =>
      obtain ⟨m, rfl⟩ := hax
      induction hb using Submodule.span_induction with
      | mem _ hby =>
        obtain ⟨n, rfl⟩ := hby
        rw [show mixedModeFun sig m * mixedModeFun sig n =
            ∏ j : ι, evalMode sig j ((sig j).modeFun (m j) * (sig j).modeFun (n j)) by
          ext x; simp [evalMode, mixedModeFun_apply, Finset.prod_mul_distrib]]
        exact prod_evalMode_mem_span sig Finset.univ
          (fun j ↦ (sig j).modeFun (m j) * (sig j).modeFun (n j))
          (fun j _ ↦ modeFun_mul_mem_span (sig j) (m j) (n j))
          (fun j hj ↦ absurd (Finset.mem_univ j) hj)
      | zero => simp
      | add _ _ _ _ h1 h2 =>
        simpa [mul_add] using (Submodule.span ℂ (Set.range (mixedModeFun sig))).add_mem h1 h2
      | smul c _ _ h1 =>
        simpa [mul_smul_comm] using
          (Submodule.span ℂ (Set.range (mixedModeFun sig))).smul_mem c h1
    | zero => simp
    | add _ _ _ _ h1 h2 =>
      simpa [add_mul] using (Submodule.span ℂ (Set.range (mixedModeFun sig))).add_mem h1 h2
    | smul c _ _ h1 =>
      simpa [smul_mul_assoc] using
        (Submodule.span ℂ (Set.range (mixedModeFun sig))).smul_mem c h1
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, mixedModeFun_zero sig⟩)
  star_mem' {a} ha := by
    induction ha using Submodule.span_induction with
    | mem _ hax =>
      obtain ⟨k, rfl⟩ := hax
      rw [star_mixedModeFun]
      exact Submodule.subset_span ⟨fun j ↦ (sig j).conjIdx (k j), rfl⟩
    | zero => simp
    | add _ _ _ _ h1 h2 =>
      simpa [star_add] using (Submodule.span ℂ (Set.range (mixedModeFun sig))).add_mem h1 h2
    | smul c _ _ h1 =>
      simpa [star_smul] using
        (Submodule.span ℂ (Set.range (mixedModeFun sig))).smul_mem (star c) h1

/-- The `ℂ`-linear span of the mixed basis functions `mixedModeFun sig` is uniformly dense in
`C(MixedDomain sig, ℂ)`. -/
theorem dense_span_mixedModeFun {ι : Type*} [Fintype ι] (sig : ι → BasisKind) :
    Dense (Submodule.span ℂ (Set.range (mixedModeFun sig)) : Set C(MixedDomain sig, ℂ)) := by
  classical
  let A := mixedSpanStarSubalgebra sig
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hne : ∃ j : ι, x j ≠ y j := by
      by_contra hall; apply hxy; ext j; by_contra hj; exact hall ⟨j, hj⟩
    obtain ⟨j, hj⟩ := hne
    let k : MixedIndex sig := Function.update 0 j (sig j).oneIdx
    refine ⟨⇑(mixedModeFun sig k),
      ⟨mixedModeFun sig k, Submodule.subset_span ⟨k, rfl⟩, rfl⟩, fun heq ↦ hj ?_⟩
    apply modeFun_oneIdx_injective (sig j)
    have hval (z : MixedDomain sig) :
        mixedModeFun sig k z = (sig j).modeFun (sig j).oneIdx (z j) := by
      rw [mixedModeFun_apply, Finset.prod_eq_single j]
      · simp [k]
      · intro i _ hij; simp [k, hij]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    simpa [hval] using heq
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (congrArg (Subalgebra.toSubmodule ∘ StarSubalgebra.toSubalgebra)
      (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep))

end

end MixedDensity

/-! ### 4. Mixed Wiener Space, Mixed Polynomials, and Product ANOVA Compatibility -/

noncomputable section

section MixedWienerAndAnova

variable {ι : Type*} [Fintype ι] (sig : ι → BasisKind)

/-- Every element `f ∈ mixedWienerSubmodule sig` admits `mixedWienerRep sig f` as its unique
continuous representative in `C(MixedDomain sig, ℂ)`, bounded uniformly by
`(√2) ^ Fintype.card ι * mixedWienerNorm sig f`, and lies in `L^∞(mixedMeasure sig)`. -/
theorem mixed_wiener_continuous_rep {f : Lp ℂ 2 (mixedMeasure sig)}
    (hf : f ∈ mixedWienerSubmodule sig) :
    ContinuousMap.toLp 2 (mixedMeasure sig) ℂ (mixedWienerRep sig f) = f ∧
      (f : MixedDomain sig → ℂ) =ᵐ[mixedMeasure sig] mixedWienerRep sig f ∧
      ‖mixedWienerRep sig f‖ ≤ Real.sqrt 2 ^ Fintype.card ι * mixedWienerNorm sig f ∧
      MemLp (f : MixedDomain sig → ℂ) ∞ (mixedMeasure sig) ∧
      eLpNorm (f : MixedDomain sig → ℂ) ∞ (mixedMeasure sig) ≤
        ENNReal.ofReal (Real.sqrt 2 ^ Fintype.card ι * mixedWienerNorm sig f) ∧
      (∀ g : C(MixedDomain sig, ℂ), (g : MixedDomain sig → ℂ) =ᵐ[mixedMeasure sig] f →
        g = mixedWienerRep sig f) := by
  rw [mixedWienerSubmodule_def] at hf
  rw [mixedWienerRep_def, mixedWienerNorm_def]
  have hrep := lemma_s10_wiener_continuous_rep (mixedHilbertBasis sig)
    (mixedModeFun sig) (mixedHilbertBasis_eq_toLp sig) (norm_mixedModeFun_le sig) hf
  refine ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, hrep.2.2.2.2, fun g hg ↦ ?_⟩
  exact eq_wienerContinuousRep_of_ae_eq (mixedHilbertBasis sig) (mixedModeFun sig)
    (mixedHilbertBasis_eq_toLp sig) (norm_mixedModeFun_le sig) hf hg

/-- Full `L¹`-to-`L²` equivalence for the mixed Wiener space
`\mathcal{A}(\mathbb{D}^{\mathbf{d}}, \omega^{\mathbf{d}})`. -/
theorem mixed_wienerFunPred_iff (f : MixedDomain sig → ℂ) :
    wienerFunPred (mixedMeasure sig) (mixedModeFun sig) f ↔
      ∃ hf2 : MemLp f 2 (mixedMeasure sig), hf2.toLp f ∈ mixedWienerSubmodule sig := by
  rw [mixedWienerSubmodule_def]
  exact wienerFunPred_iff_memLp_mem_wienerSubmodule (mixedHilbertBasis sig)
    (mixedModeFun sig) (mixedHilbertBasis_eq_toLp sig) (norm_mixedModeFun_le sig)
    (dense_span_mixedModeFun sig) f

/-- Every `L¹`-integrable function with summable formal mixed moments belongs to `L²` and `L^∞`,
lies in `mixedWienerSubmodule sig`, and agrees almost everywhere with `mixedWienerRep`. -/
theorem mixed_wienerFunPred_continuous_rep {f : MixedDomain sig → ℂ}
    (hf : wienerFunPred (mixedMeasure sig) (mixedModeFun sig) f) :
    ∃ hf2 : MemLp f 2 (mixedMeasure sig),
      hf2.toLp f ∈ mixedWienerSubmodule sig ∧
      MemLp f ∞ (mixedMeasure sig) ∧
      eLpNorm f ∞ (mixedMeasure sig) ≤
        ENNReal.ofReal (Real.sqrt 2 ^ Fintype.card ι * mixedWienerNorm sig (hf2.toLp f)) ∧
      f =ᵐ[mixedMeasure sig] mixedWienerRep sig (hf2.toLp f) ∧
      ‖mixedWienerRep sig (hf2.toLp f)‖ ≤
        Real.sqrt 2 ^ Fintype.card ι * mixedWienerNorm sig (hf2.toLp f) := by
  simp_rw [mixedWienerSubmodule_def, mixedWienerNorm_def, mixedWienerRep_def]
  exact lemma_s10_l1_wiener_rep (mixedHilbertBasis sig) (mixedModeFun sig)
    (mixedHilbertBasis_eq_toLp sig) (norm_mixedModeFun_le sig) (dense_span_mixedModeFun sig) hf

/-- Membership characterization for finite mixed polynomial spaces. -/
theorem mem_mixedPolySubmodule_finset_iff (I : Finset (MixedIndex sig))
    (g : C(MixedDomain sig, ℂ)) :
    g ∈ mixedPolySubmodule sig (I : Set (MixedIndex sig)) ↔
      ∃ c : MixedIndex sig → ℂ, g = ∑ k ∈ I, c k • mixedModeFun sig k := by
  rw [mixedPolySubmodule_def]
  exact mem_polySubmodule_finset_iff (mixedModeFun sig) I g

/-- Mapping `mixedPolySubmodule sig I` into `L²(mixedMeasure sig)` yields
`MeasureTheory.modeSpanLp (mixedHilbertBasis sig) I`. -/
theorem map_toLp_mixedPolySubmodule_eq_modeSpanLp (I : Set (MixedIndex sig)) :
    Submodule.map (ContinuousMap.toLp 2 (mixedMeasure sig) ℂ).toLinearMap
        (mixedPolySubmodule sig I) =
      modeSpanLp (mixedHilbertBasis sig) I := by
  rw [mixedPolySubmodule_def]
  exact map_toLp_polySubmodule_eq_modeSpanLp (mixedHilbertBasis sig)
    (mixedModeFun sig) (mixedHilbertBasis_eq_toLp sig) I

section PartialSums

/-- Continuous finite partial sum `S_I(B) f = ∑ k ∈ I, basisCoeff b f k • φ k` in `C(α, ℂ)`. -/
def partialSumFun {α κ : Type*} [TopologicalSpace α] [MeasurableSpace α] {μ : Measure α}
    (b : HilbertBasis κ ℂ (Lp ℂ 2 μ)) (φ : κ → C(α, ℂ)) (I : Finset κ) (f : Lp ℂ 2 μ) :
    C(α, ℂ) :=
  ∑ k ∈ I, basisCoeff b f k • φ k

/-- Defining equation for `Papers.«arxiv-2306.09174».partialSumFun`. -/
theorem partialSumFun_def {α κ : Type*} [TopologicalSpace α] [MeasurableSpace α] {μ : Measure α}
    (b : HilbertBasis κ ℂ (Lp ℂ 2 μ)) (φ : κ → C(α, ℂ)) (I : Finset κ) (f : Lp ℂ 2 μ) :
    partialSumFun b φ I f = ∑ k ∈ I, basisCoeff b f k • φ k := by
  unfold partialSumFun
  rfl

/-- Every finite continuous partial sum `partialSumFun b φ I f` belongs to
`polySubmodule φ I`. -/
theorem partialSumFun_mem_polySubmodule {α κ : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ : Measure α} (b : HilbertBasis κ ℂ (Lp ℂ 2 μ)) (φ : κ → C(α, ℂ)) (I : Finset κ)
    (f : Lp ℂ 2 μ) :
    partialSumFun b φ I f ∈ polySubmodule φ (I : Set κ) :=
  (mem_polySubmodule_finset_iff φ I _).mpr ⟨fun k ↦ basisCoeff b f k, partialSumFun_def b φ I f⟩

/-- Under `hφ : ∀ k, b k = ContinuousMap.toLp 2 μ ℂ (φ k)`, the `L²(μ)` class of
`partialSumFun b φ I f` is `partialSumLp b I f`. -/
theorem toLp_partialSumFun_eq_partialSumLp {α κ : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (b : HilbertBasis κ ℂ (Lp ℂ 2 μ)) (φ : κ → C(α, ℂ))
    (hφ : ∀ k, b k = ContinuousMap.toLp 2 μ ℂ (φ k)) (I : Finset κ) (f : Lp ℂ 2 μ) :
    ContinuousMap.toLp 2 μ ℂ (partialSumFun b φ I f) = partialSumLp b I f := by
  rw [partialSumFun_def, partialSumLp_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, hφ k]

/-- On a compact space with uniformly bounded continuous modes `φ`, the finite continuous partial
sums of `f ∈ wienerSubmodule b` converge uniformly to `wienerContinuousRep b φ f`. -/
theorem tendsto_partialSumFun {α κ : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] {μ : Measure α} (b : HilbertBasis κ ℂ (Lp ℂ 2 μ)) (φ : κ → C(α, ℂ))
    {M : ℝ} (hM : ∀ k, ‖φ k‖ ≤ M) {f : Lp ℂ 2 μ} (hf : f ∈ wienerSubmodule b) :
    Tendsto (fun I : Finset κ ↦ partialSumFun b φ I f) atTop (𝓝 (wienerContinuousRep b φ f)) := by
  have hs : HasSum (fun k ↦ basisCoeff b f k • φ k) (wienerContinuousRep b φ f) := by
    rw [wienerContinuousRep_def]
    exact (summable_basisCoeff_smul_continuousMap b φ hM hf).hasSum
  rw [HasSum, SummationFilter.unconditional_filter] at hs
  simpa only [partialSumFun_def] using hs

/-- Continuous finite partial sum `S_I(B^d) f` of a mixed-basis function `f ∈ L²`. -/
def mixedPartialSumFun (I : Finset (MixedIndex sig)) (f : Lp ℂ 2 (mixedMeasure sig)) :
    C(MixedDomain sig, ℂ) :=
  partialSumFun (mixedHilbertBasis sig) (mixedModeFun sig) I f

/-- Defining equation for `Papers.«arxiv-2306.09174».mixedPartialSumFun`. -/
theorem mixedPartialSumFun_def (I : Finset (MixedIndex sig)) (f : Lp ℂ 2 (mixedMeasure sig)) :
    mixedPartialSumFun sig I f =
      partialSumFun (mixedHilbertBasis sig) (mixedModeFun sig) I f := by
  unfold mixedPartialSumFun
  rfl

/-- Every mixed continuous partial sum belongs to `mixedPolySubmodule sig I`. -/
theorem mixedPartialSumFun_mem_mixedPolySubmodule (I : Finset (MixedIndex sig))
    (f : Lp ℂ 2 (mixedMeasure sig)) :
    mixedPartialSumFun sig I f ∈ mixedPolySubmodule sig (I : Set (MixedIndex sig)) := by
  rw [mixedPartialSumFun_def, mixedPolySubmodule_def]
  exact partialSumFun_mem_polySubmodule (mixedHilbertBasis sig) (mixedModeFun sig) I f

/-- The `L²(mixedMeasure sig)` class of `mixedPartialSumFun sig I f` is
`partialSumLp (mixedHilbertBasis sig) I f`. -/
theorem toLp_mixedPartialSumFun_eq_partialSumLp (I : Finset (MixedIndex sig))
    (f : Lp ℂ 2 (mixedMeasure sig)) :
    ContinuousMap.toLp 2 (mixedMeasure sig) ℂ (mixedPartialSumFun sig I f) =
      partialSumLp (mixedHilbertBasis sig) I f := by
  rw [mixedPartialSumFun_def]
  exact toLp_partialSumFun_eq_partialSumLp (mixedHilbertBasis sig) (mixedModeFun sig)
    (mixedHilbertBasis_eq_toLp sig) I f

/-- Finite mixed continuous partial sums of `f ∈ mixedWienerSubmodule sig` converge uniformly to
`mixedWienerRep sig f`. -/
theorem tendsto_mixedPartialSumFun {f : Lp ℂ 2 (mixedMeasure sig)}
    (hf : f ∈ mixedWienerSubmodule sig) :
    Tendsto (fun I : Finset (MixedIndex sig) ↦ mixedPartialSumFun sig I f) atTop
      (𝓝 (mixedWienerRep sig f)) := by
  rw [mixedWienerSubmodule_def] at hf
  rw [mixedWienerRep_def]
  simpa only [mixedPartialSumFun_def] using
    tendsto_partialSumFun (mixedHilbertBasis sig) (mixedModeFun sig) (norm_mixedModeFun_le sig) hf

end PartialSums

/-- Continuous ANOVA terms of functions in `mixedWienerSubmodule sig` depend pointwise only on the
coordinates in `u`. -/
theorem dependsOn_mixedWienerRep_anovaTerm {f : Lp ℂ 2 (mixedMeasure sig)}
    (hf : f ∈ mixedWienerSubmodule sig) (u : Finset ι) :
    DependsOn
      (mixedWienerRep sig (anovaTerm (fun j ↦ (sig j).measure)
        (fun j ↦ (sig j).hilbertBasis) u f) : MixedDomain sig → ℂ)
      (u : Set ι) := by
  rw [mixedWienerSubmodule_def, mixedHilbertBasis_def] at hf
  rw [mixedWienerRep_def, mixedHilbertBasis_def, mixedModeFun_eq_piContinuousMap sig]
  exact dependsOn_wienerContinuousRep_anovaTerm (fun j ↦ (sig j).measure)
    (fun j ↦ (sig j).hilbertBasis) (fun j ↦ (sig j).modeFun) (fun j ↦ (sig j).modeFun_zero)
    (fun k ↦ by rw [← mixedModeFun_eq_piContinuousMap sig]; exact norm_mixedModeFun_le sig k)
    hf u

/-- Continuous truncated ANOVA approximations of functions in `mixedWienerSubmodule sig`
depend pointwise only on `⋃ u ∈ U, (u : Set ι)`. -/
theorem dependsOn_mixedWienerRep_anovaTrunc {f : Lp ℂ 2 (mixedMeasure sig)}
    (hf : f ∈ mixedWienerSubmodule sig) (U : Finset (Finset ι)) :
    DependsOn
      (mixedWienerRep sig (anovaTrunc (fun j ↦ (sig j).measure)
        (fun j ↦ (sig j).hilbertBasis) U f) : MixedDomain sig → ℂ)
      (⋃ u ∈ U, (u : Set ι)) := by
  rw [mixedWienerSubmodule_def, mixedHilbertBasis_def] at hf
  rw [mixedWienerRep_def, mixedHilbertBasis_def, mixedModeFun_eq_piContinuousMap sig]
  exact dependsOn_wienerContinuousRep_anovaTrunc (fun j ↦ (sig j).measure)
    (fun j ↦ (sig j).hilbertBasis) (fun j ↦ (sig j).modeFun) (fun j ↦ (sig j).modeFun_zero)
    (fun k ↦ by rw [← mixedModeFun_eq_piContinuousMap sig]; exact norm_mixedModeFun_le sig k)
    hf U

end MixedWienerAndAnova

/-! ### 5. Unconditional Concrete Non-Degenerate Witness -/

section ConcreteWitness

/-- Unconditional joint non-vacuity witness on the 4-dimensional mixed signature
`![BasisKind.exp, BasisKind.alg, BasisKind.cos, BasisKind.alg]`: the concrete mixed polynomial
`g₀ = 1 + mixedModeFun sig k₁ + mixedModeFun sig k₂` lies in `mixedPolySubmodule`, its `L²`
class `f₀` lies in `mixedWienerSubmodule` with exact Wiener norm `3`, strictly positive variance
`2`, sup-norm bound `‖mixedWienerRep sig f₀‖ ≤ 4 * 3`, continuous representative `g₀`, and
normalized global sensitivity indices summing to `1`. -/
theorem mixedBasis_nfmt_section5_witness :
    let sig : Fin 4 → BasisKind := ![BasisKind.exp, BasisKind.alg, BasisKind.cos, BasisKind.alg]
    let k₁ : MixedIndex sig := Function.update 0 0 (sig 0).oneIdx
    let k₂ : MixedIndex sig := fun j ↦ (sig j).oneIdx
    let g₀ : C(MixedDomain sig, ℂ) := 1 + mixedModeFun sig k₁ + mixedModeFun sig k₂
    let f₀ : Lp ℂ 2 (mixedMeasure sig) := ContinuousMap.toLp 2 (mixedMeasure sig) ℂ g₀
    g₀ ∈ mixedPolySubmodule sig ({0, k₁, k₂} : Set (MixedIndex sig)) ∧
      f₀ ∈ mixedWienerSubmodule sig ∧
      mixedWienerNorm sig f₀ = 3 ∧
      0 < probVariance (mixedMeasure sig) f₀ ∧
      probVariance (mixedMeasure sig) f₀ = 2 ∧
      ‖mixedWienerRep sig f₀‖ ≤ 4 * mixedWienerNorm sig f₀ ∧
      mixedWienerRep sig f₀ = g₀ ∧
      ∑ u ∈ Finset.univ.erase ∅,
        globalSensitivityIndex (fun j ↦ (sig j).measure)
          (fun j ↦ (sig j).hilbertBasis) u f₀ = 1 := by
  intro sig k₁ k₂ g₀ f₀
  have hk₁0 : k₁ ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp only [k₁, Function.update_self, Pi.zero_apply] at h0
    exact (sig 0).oneIdx_ne_zero h0
  have hk₂0 : k₂ ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp only [k₂, Pi.zero_apply] at h0
    exact (sig 0).oneIdx_ne_zero h0
  have hk₁₂ : k₁ ≠ k₂ := by
    intro h
    have h1 := congrFun h 1
    simp only [k₁, k₂, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0), Pi.zero_apply] at h1
    exact (sig 1).oneIdx_ne_zero h1.symm
  have hg₀_poly : g₀ ∈ mixedPolySubmodule sig ({0, k₁, k₂} : Set (MixedIndex sig)) := by
    rw [mixedPolySubmodule_def, polySubmodule_def]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · rw [← mixedModeFun_zero sig]
      exact Submodule.subset_span ⟨0, by simp, rfl⟩
    · exact Submodule.subset_span ⟨k₁, by simp, rfl⟩
    · exact Submodule.subset_span ⟨k₂, by simp, rfl⟩
  have hf₀_eq : f₀ =
      mixedHilbertBasis sig 0 + mixedHilbertBasis sig k₁ + mixedHilbertBasis sig k₂ := by
    dsimp only [f₀, g₀]
    rw [← mixedModeFun_zero sig, map_add, map_add, mixedHilbertBasis_eq_toLp sig 0,
      mixedHilbertBasis_eq_toLp sig k₁, mixedHilbertBasis_eq_toLp sig k₂]
  have hf₀_mem : f₀ ∈ mixedWienerSubmodule sig := by
    rw [hf₀_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (basis_mem_mixedWienerSubmodule sig 0) (basis_mem_mixedWienerSubmodule sig k₁))
      (basis_mem_mixedWienerSubmodule sig k₂)
  have hrepr (k : MixedIndex sig) :
      (mixedHilbertBasis sig).repr f₀ k =
        (if (0 : MixedIndex sig) = k then 1 else 0) +
          (if k₁ = k then 1 else 0) + (if k₂ = k then 1 else 0) := by
    rw [hf₀_eq, map_add, map_add, lp.coeFn_add, lp.coeFn_add, Pi.add_apply, Pi.add_apply]
    simp_rw [← basisCoeff_apply, basisCoeff_basis]
  let S : Finset (MixedIndex sig) := {0, k₁, k₂}
  have hS0 : (0 : MixedIndex sig) ∉ ({k₁, k₂} : Finset (MixedIndex sig)) := by
    simp [hk₁0.symm, hk₂0.symm]
  have hS1 : k₁ ∉ ({k₂} : Finset (MixedIndex sig)) := by
    simp [hk₁₂]
  have hwn : mixedWienerNorm sig f₀ = 3 := by
    rw [mixedWienerNorm_def, wienerNorm_def]
    have hvan : ∀ k ∉ S, ‖(mixedHilbertBasis sig).repr f₀ k‖ = 0 := by
      intro k hk
      have hne0 : (0 : MixedIndex sig) ≠ k := fun h ↦ hk (by simp [S, h])
      have hnek1 : k₁ ≠ k := fun h ↦ hk (by simp [S, h])
      have hnek2 : k₂ ≠ k := fun h ↦ hk (by simp [S, h])
      rw [hrepr k, ite_eq_right hne0, ite_eq_right hnek1, ite_eq_right hnek2,
        add_zero, add_zero, norm_zero]
    rw [tsum_eq_sum hvan]
    simp only [S, Finset.sum_insert hS0, Finset.sum_insert hS1, Finset.sum_singleton]
    rw [hrepr 0, ite_eq_left rfl, ite_eq_right hk₁0, ite_eq_right hk₂0,
      add_zero, add_zero, norm_one]
    rw [hrepr k₁, ite_eq_right hk₁0.symm, ite_eq_left rfl, ite_eq_right hk₁₂.symm,
      zero_add, add_zero, norm_one]
    rw [hrepr k₂, ite_eq_right hk₂0.symm, ite_eq_right hk₁₂, ite_eq_left rfl,
      zero_add, zero_add, norm_one]
    norm_num
  have hnorm_sq : ‖f₀‖ ^ 2 = 3 := by
    rw [← tsum_sq_norm_basisCoeff (mixedHilbertBasis sig) f₀]
    have hvan : ∀ k ∉ S, ‖basisCoeff (mixedHilbertBasis sig) f₀ k‖ ^ 2 = 0 := by
      intro k hk
      have hne0 : (0 : MixedIndex sig) ≠ k := fun h ↦ hk (by simp [S, h])
      have hnek1 : k₁ ≠ k := fun h ↦ hk (by simp [S, h])
      have hnek2 : k₂ ≠ k := fun h ↦ hk (by simp [S, h])
      rw [basisCoeff_apply, hrepr k, ite_eq_right hne0, ite_eq_right hnek1,
        ite_eq_right hnek2, add_zero, add_zero, norm_zero]
      norm_num
    rw [tsum_eq_sum hvan]
    simp only [S, Finset.sum_insert hS0, Finset.sum_insert hS1, Finset.sum_singleton,
      basisCoeff_apply]
    rw [hrepr 0, ite_eq_left rfl, ite_eq_right hk₁0, ite_eq_right hk₂0,
      add_zero, add_zero, norm_one]
    rw [hrepr k₁, ite_eq_right hk₁0.symm, ite_eq_left rfl, ite_eq_right hk₁₂.symm,
      zero_add, add_zero, norm_one]
    rw [hrepr k₂, ite_eq_right hk₂0.symm, ite_eq_right hk₁₂, ite_eq_left rfl,
      zero_add, zero_add, norm_one]
    norm_num
  have hmean : probMean (mixedMeasure sig) f₀ = 1 := by
    rw [← repr_piHilbertBasis_zero_eq_probMean (fun j ↦ (sig j).measure)
      (fun j ↦ (sig j).hilbertBasis) (fun j ↦ (sig j).hilbertBasis_zero_ae_one) f₀,
      ← mixedHilbertBasis_def sig, hrepr 0, ite_eq_left rfl, ite_eq_right hk₁0,
      ite_eq_right hk₂0, add_zero, add_zero]
  have hvar_eq : probVariance (mixedMeasure sig) f₀ = 2 := by
    rw [probVariance_eq_norm_sq_sub_norm_probMean_sq, hnorm_sq, hmean, norm_one]
    norm_num
  have hvar_pos : 0 < probVariance (mixedMeasure sig) f₀ := by
    rw [hvar_eq]
    norm_num
  have hrep_all := mixed_wiener_continuous_rep sig hf₀_mem
  have hpow : Real.sqrt 2 ^ Fintype.card (Fin 4) = 4 := by
    rw [Fintype.card_fin, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt zero_le_two]
    norm_num
  have hbound : ‖mixedWienerRep sig f₀‖ ≤ 4 * mixedWienerNorm sig f₀ := by
    simpa only [hpow] using hrep_all.2.2.1
  have hrep_eq : mixedWienerRep sig f₀ = g₀ := by
    have hae : (g₀ : MixedDomain sig → ℂ) =ᵐ[mixedMeasure sig] f₀ :=
      (ContinuousMap.coeFn_toLp (mixedMeasure sig) g₀).symm
    exact (hrep_all.2.2.2.2.2 g₀ hae).symm
  have hgsi : ∑ u ∈ Finset.univ.erase ∅,
      globalSensitivityIndex (fun j ↦ (sig j).measure)
        (fun j ↦ (sig j).hilbertBasis) u f₀ = 1 :=
    sum_globalSensitivityIndex_eq_one (fun j ↦ (sig j).measure)
      (fun j ↦ (sig j).hilbertBasis) (fun j ↦ (sig j).hilbertBasis_zero_ae_one) hvar_pos
  exact ⟨hg₀_poly, hf₀_mem, hwn, hvar_pos, hvar_eq, hbound, hrep_eq, hgsi⟩

end ConcreteWitness

end

end Papers.arxiv_2306_09174
