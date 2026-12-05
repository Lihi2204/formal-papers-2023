module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietmar Ferger, "On semi-continuity and
   continuity of the smallest and largest minimizing point of real convex functions with
   applications in probability and statistics", arXiv:2306.08358 (v1),
   https://arxiv.org/abs/2306.08358v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2306_08358.Semicontinuity
public import Papers.arxiv_2306_08358.UniformNetConvergence

/-!
# Dense-Subset Argmin Continuity, Almost-Sure Uniqueness, and Argmin Limit Theorems

This module develops dense-subset semi-continuity and continuity of minimizing-point functionals,
Lebesgue/Fubini characterizations of almost-sure minimizer uniqueness, almost-sure and
convergence-in-probability argmin limit theorems for convex stochastic processes, and non-convex
compact-open discontinuity counterexamples:

1. **Dense-subset net convergence of argmin functionals**: extending pointwise semi-continuity and
   continuity along arbitrary filters from all of `ℝ` to any dense subset `D ⊆ ℝ` for
   `ConvexFun.smallestMin` ($\sigma$), `ConvexFun.largestMin` ($\tau$), and measurable argmin
   selections `ξ : compactMinSet → ℝ`.
2. **Almost-sure uniqueness via Fubini/Tonelli**: for a convex stochastic process `Z` in
   `compactMinSet` ($S^*$), the expectation identity
   $$\mathbb{E}[\tau(Z) - \sigma(Z)]
     = \int_{\mathbb{R}} \mathbb{P}(x \in A(Z))\,dx
     = \int_{\mathbb{R}} \mathbb{P}(D^- Z(x) \le 0 \le D^+ Z(x))\,dx,$$
   the three-way equivalence (`List.TFAE`) for $\sigma(Z) = \tau(Z)$ almost surely, and the
   differentiable specialization $Z'(x) \ne 0$ almost surely for Lebesgue-almost every $x$.
3. **Almost-sure argmin theorem for nets and measurability for sequences**: almost-sure
   $\liminf$/$\limsup$ and Euclidean convergence of $\sigma(Z_\alpha)$, $\tau(Z_\alpha)$, and
   $\xi(Z_\alpha)$ from almost-sure pointwise convergence on a countable dense subset
   $D \subseteq \mathbb{R}$, together with genuine `(Ω, 𝒜)`-measurability of the sequential
   convergence events without completeness assumptions on the measurable space.
4. **Convergence-in-probability argmin theorem**: convergence in measure of $\sigma(Z_n)$,
   $\tau(Z_n)$, and $\xi(Z_n)$ when $Z_n(t) \to Z(t)$ in probability on a countable dense subset
   $D \subseteq \mathbb{R}$ and $Z \in S^*$ has an almost-surely unique minimizer, together with
   non-convex compact-open escape counterexamples on `C(ℝ, ℝ)` and Gaussian process witnesses.

## Main declarations

* `ConvexFun.le_liminf_smallestMin_of_dense_tendsto`,
  `ConvexFun.limsup_largestMin_le_of_dense_tendsto`,
  `ConvexFun.tendsto_smallestMin_of_dense_tendsto_uniqueMinSet`,
  `ConvexFun.tendsto_largestMin_of_dense_tendsto_uniqueMinSet`,
  `ConvexFun.tendsto_smallestMin_of_dense_tendsto_of_mem_uniqueMinSet`,
  `ConvexFun.tendsto_largestMin_of_dense_tendsto_of_mem_uniqueMinSet`,
  `ConvexFun.tendsto_toUpper_argminSelection_of_dense_tendsto`,
  `ConvexFun.tendsto_toLower_argminSelection_of_dense_tendsto`,
  `ConvexFun.le_liminf_argminSelection_of_dense_tendsto`,
  `ConvexFun.limsup_argminSelection_le_of_dense_tendsto`,
  `ConvexFun.tendsto_argminSelection_of_dense_tendsto_uniqueMinSet`.
* `ConvexFun.measurable_smallestMin_of_isConvexProcessIn`,
  `ConvexFun.measurable_largestMin_of_isConvexProcessIn`,
  `ConvexFun.measurable_argminSelection_of_isConvexProcessIn`.
* `ConvexFun.lintegral_largestMin_sub_smallestMin_eq`,
  `ConvexFun.lintegral_argminSet_prob_eq_deriv`,
  `ConvexFun.smallestMin_ae_eq_largestMin_tfae`,
  `ConvexFun.smallestMin_ae_eq_largestMin_iff_ae_volume_notMem_argminSet`,
  `ConvexFun.smallestMin_ae_eq_largestMin_iff_ae_volume_zero_notMem_derivIcc`,
  `ConvexFun.smallestMin_ae_eq_largestMin_iff_ae_volume_deriv_ne_zero`,
  `ConvexFun.smallestMin_ae_eq_largestMin_iff_ae_volume_deriv_ne_zero_of_forall`.
* `ConvexFun.ae_le_liminf_smallestMin_of_dense_tendsto`,
  `ConvexFun.ae_limsup_largestMin_le_of_dense_tendsto`,
  `ConvexFun.ae_tendsto_smallestMin_and_largestMin_of_dense_tendsto`,
  `ConvexFun.ae_tendsto_smallestMin_of_dense_tendsto`,
  `ConvexFun.ae_tendsto_largestMin_of_dense_tendsto`,
  `ConvexFun.ae_tendsto_smallestMin_of_dense_tendsto_of_ae_mem_uniqueMinSet`,
  `ConvexFun.ae_tendsto_largestMin_of_dense_tendsto_of_ae_mem_uniqueMinSet`,
  `ConvexFun.ae_liminf_and_limsup_argminSelection_of_dense_tendsto`,
  `ConvexFun.ae_tendsto_argminSelection_of_dense_tendsto`.
* `ConvexFun.measurableSet_tendsto_eval_atTop`,
  `ConvexFun.measurableSet_forall_mem_tendsto_atTop`,
  `ConvexFun.measurableSet_le_liminf_smallestMin_atTop`,
  `ConvexFun.measurableSet_limsup_largestMin_le_atTop`,
  `ConvexFun.measurableSet_tendsto_smallestMin_atTop`,
  `ConvexFun.measurableSet_tendsto_largestMin_atTop`,
  `ConvexFun.measurableSet_tendsto_argminSelection_atTop`.
* `ConvexFun.tendstoInMeasure_smallestMin_of_dense`,
  `ConvexFun.tendstoInMeasure_largestMin_of_dense`,
  `ConvexFun.tendstoInMeasure_argminSelection_of_dense`.
* `ConvexFun.nonConvexEscapeSeq`, `ConvexFun.sqContinuousMap`,
  `ConvexFun.tendsto_nonConvexEscapeSeq`,
  `ConvexFun.argmin_sqContinuousMap`, `ConvexFun.argmin_nonConvexEscapeSeq`,
  `ConvexFun.tendsto_smallestMin_nonConvexEscapeSeq_atBot`,
  `ConvexFun.gaussianSqSubProcess`, `ConvexFun.gaussianFlatTubeProcess`,
  `ConvexFun.gaussianPerturbedSqSubSeq`, `ConvexFun.gaussianPerturbedFlatTubeSeq`,
  `ConvexFun.isConvexProcessIn_gaussianSqSub`, `ConvexFun.isConvexProcessIn_gaussianFlatTube`,
  `ConvexFun.isConvexProcessIn_gaussianPerturbedSqSub`,
  `ConvexFun.isConvexProcessIn_gaussianPerturbedFlatTube`,
  `ConvexFun.gaussian_almost_sure_and_in_measure_witness`.

## Source correspondence

* Section 2, Corollary `\label{dense}` (lines 516–519):
  `ConvexFun.le_liminf_smallestMin_of_dense_tendsto`,
  `ConvexFun.limsup_largestMin_le_of_dense_tendsto`,
  `ConvexFun.tendsto_smallestMin_of_dense_tendsto_uniqueMinSet`,
  `ConvexFun.tendsto_largestMin_of_dense_tendsto_uniqueMinSet`,
  `ConvexFun.tendsto_smallestMin_of_dense_tendsto_of_mem_uniqueMinSet`,
  `ConvexFun.tendsto_largestMin_of_dense_tendsto_of_mem_uniqueMinSet`,
  `ConvexFun.tendsto_toUpper_argminSelection_of_dense_tendsto`,
  `ConvexFun.tendsto_toLower_argminSelection_of_dense_tendsto`,
  `ConvexFun.le_liminf_argminSelection_of_dense_tendsto`,
  `ConvexFun.limsup_argminSelection_le_of_dense_tendsto`,
  `ConvexFun.tendsto_argminSelection_of_dense_tendsto_uniqueMinSet`.
* Section 3, Corollary `\label{mbargmin}` (lines 596–603):
  `ConvexFun.measurable_smallestMin_of_isConvexProcessIn`,
  `ConvexFun.measurable_largestMin_of_isConvexProcessIn`,
  `ConvexFun.measurable_argminSelection_of_isConvexProcessIn`.
* Section 3, Proposition `\label{unique}` and differentiable corollary (lines 748–775):
  `ConvexFun.lintegral_largestMin_sub_smallestMin_eq`,
  `ConvexFun.lintegral_argminSet_prob_eq_deriv`,
  `ConvexFun.smallestMin_ae_eq_largestMin_tfae`,
  `ConvexFun.smallestMin_ae_eq_largestMin_iff_ae_volume_notMem_argminSet`,
  `ConvexFun.smallestMin_ae_eq_largestMin_iff_ae_volume_zero_notMem_derivIcc`,
  `ConvexFun.smallestMin_ae_eq_largestMin_iff_ae_volume_deriv_ne_zero`,
  `ConvexFun.smallestMin_ae_eq_largestMin_iff_ae_volume_deriv_ne_zero_of_forall`.
* Section 3, Theorem `\label{as}` (lines 782–804):
  `ConvexFun.ae_le_liminf_smallestMin_of_dense_tendsto`,
  `ConvexFun.ae_limsup_largestMin_le_of_dense_tendsto`,
  `ConvexFun.ae_tendsto_smallestMin_and_largestMin_of_dense_tendsto`,
  `ConvexFun.ae_tendsto_smallestMin_of_dense_tendsto`,
  `ConvexFun.ae_tendsto_largestMin_of_dense_tendsto`,
  `ConvexFun.ae_tendsto_smallestMin_of_dense_tendsto_of_ae_mem_uniqueMinSet`,
  `ConvexFun.ae_tendsto_largestMin_of_dense_tendsto_of_ae_mem_uniqueMinSet`,
  `ConvexFun.ae_liminf_and_limsup_argminSelection_of_dense_tendsto`,
  `ConvexFun.ae_tendsto_argminSelection_of_dense_tendsto`.
* Section 3, Remark `\label{drop}` (lines 806–810):
  `ConvexFun.measurableSet_tendsto_eval_atTop`,
  `ConvexFun.measurableSet_forall_mem_tendsto_atTop`,
  `ConvexFun.measurableSet_le_liminf_smallestMin_atTop`,
  `ConvexFun.measurableSet_limsup_largestMin_le_atTop`,
  `ConvexFun.measurableSet_tendsto_smallestMin_atTop`,
  `ConvexFun.measurableSet_tendsto_largestMin_atTop`,
  `ConvexFun.measurableSet_tendsto_argminSelection_atTop`.
* Section 3, Theorem `\label{convinprobab}` (lines 818–840):
  `ConvexFun.tendstoInMeasure_smallestMin_of_dense`,
  `ConvexFun.tendstoInMeasure_largestMin_of_dense`,
  `ConvexFun.tendstoInMeasure_argminSelection_of_dense`.
* Concluding remarks, non-convex compact-open discontinuity on $C(\mathbb{R}, \mathbb{R})$
  (lines 863–865):
  `ConvexFun.nonConvexEscapeSeq`, `ConvexFun.sqContinuousMap`,
  `ConvexFun.tendsto_nonConvexEscapeSeq`,
  `ConvexFun.argmin_sqContinuousMap`, `ConvexFun.argmin_nonConvexEscapeSeq`,
  `ConvexFun.tendsto_smallestMin_nonConvexEscapeSeq_atBot`.

## Formalization Notes

None.
-/

public section

open Filter Set MeasureTheory
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2306_08358

namespace ConvexFun

open Topology

/-! ### Dense-subset net convergence of minimizing-point functionals -/

/-- If `g : I → S` converges pointwise on a dense subset `D ⊆ ℝ` along `l` to `f ∈ S`, then
`(σ(f) : EReal) ≤ liminf (σ(g α) : EReal)`. -/
theorem le_liminf_smallestMin_of_dense_tendsto {I : Type*} {l : Filter I} {D : Set ℝ}
    (hD : Dense D) {g : I → smallestMinSet} {f : smallestMinSet}
    (hconv : ∀ t ∈ D, Filter.Tendsto (fun α ↦ (g α).1 t) l (𝓝 (f.1 t))) :
    (smallestMin f : EReal) ≤ Filter.liminf (fun α ↦ (smallestMin (g α) : EReal)) l :=
  le_liminf_smallestMin_of_tendsto
    (tendsto_iff_forall_eval_tendsto.1 (tendsto_of_dense_tendsto hD hconv))

/-- If `g : I → S'` converges pointwise on a dense subset `D ⊆ ℝ` along `l` to `f ∈ S'`, then
`limsup (τ(g α) : EReal) ≤ (τ(f) : EReal)`. -/
theorem limsup_largestMin_le_of_dense_tendsto {I : Type*} {l : Filter I} {D : Set ℝ}
    (hD : Dense D) {g : I → largestMinSet} {f : largestMinSet}
    (hconv : ∀ t ∈ D, Filter.Tendsto (fun α ↦ (g α).1 t) l (𝓝 (f.1 t))) :
    Filter.limsup (fun α ↦ (largestMin (g α) : EReal)) l ≤ (largestMin f : EReal) :=
  limsup_largestMin_le_of_tendsto
    (tendsto_iff_forall_eval_tendsto.1 (tendsto_of_dense_tendsto hD hconv))

/-- If `g : I → S^*` converges pointwise on a dense subset `D ⊆ ℝ` along `l` to `f ∈ S_u`, then
`σ(g α) → σ(f)` in the Euclidean topology on `ℝ`. -/
theorem tendsto_smallestMin_of_dense_tendsto_uniqueMinSet {I : Type*} {l : Filter I} {D : Set ℝ}
    (hD : Dense D) {g : I → compactMinSet} {f : uniqueMinSet}
    (hconv : ∀ t ∈ D, Filter.Tendsto (fun α ↦ (g α).1 t) l (𝓝 (f.1 t))) :
    Filter.Tendsto (fun α ↦ smallestMin (compactToSmallest (g α))) l
      (𝓝 (smallestMin (uniqueToSmallest f))) :=
  tendsto_smallestMin_of_uniqueMinSet
    (tendsto_iff_forall_eval_tendsto.1 (tendsto_of_dense_tendsto hD hconv))

/-- If `g : I → S^*` converges pointwise on a dense subset `D ⊆ ℝ` along `l` to `f ∈ S_u`, then
`τ(g α) → τ(f)` in the Euclidean topology on `ℝ`. -/
theorem tendsto_largestMin_of_dense_tendsto_uniqueMinSet {I : Type*} {l : Filter I} {D : Set ℝ}
    (hD : Dense D) {g : I → compactMinSet} {f : uniqueMinSet}
    (hconv : ∀ t ∈ D, Filter.Tendsto (fun α ↦ (g α).1 t) l (𝓝 (f.1 t))) :
    Filter.Tendsto (fun α ↦ largestMin (compactToLargest (g α))) l
      (𝓝 (largestMin (uniqueToLargest f))) :=
  tendsto_largestMin_of_uniqueMinSet
    (tendsto_iff_forall_eval_tendsto.1 (tendsto_of_dense_tendsto hD hconv))

/-- Ambient convergence on `S`: if `g : I → S` converges pointwise on a dense subset `D ⊆ ℝ`
along `l` to `f ∈ S` with `f.1 ∈ S_u`, then `σ(g α) → σ(f)` in `ℝ`. -/
theorem tendsto_smallestMin_of_dense_tendsto_of_mem_uniqueMinSet {I : Type*} {l : Filter I}
    {D : Set ℝ} (hD : Dense D) {g : I → smallestMinSet} {f : smallestMinSet}
    (hf : f.1 ∈ uniqueMinSet)
    (hconv : ∀ t ∈ D, Filter.Tendsto (fun α ↦ (g α).1 t) l (𝓝 (f.1 t))) :
    Filter.Tendsto (fun α ↦ smallestMin (g α)) l (𝓝 (smallestMin f)) := by
  have hgf : Filter.Tendsto g l (𝓝 f) :=
    Topology.IsInducing.subtypeVal.tendsto_nhds_iff.2 (tendsto_of_dense_tendsto hD hconv)
  exact (continuousAt_smallestMin_of_mem_uniqueMinSet hf).tendsto.comp hgf

/-- Ambient convergence on `S'`: if `g : I → S'` converges pointwise on a dense subset `D ⊆ ℝ`
along `l` to `f ∈ S'` with `f.1 ∈ S_u`, then `τ(g α) → τ(f)` in `ℝ`. -/
theorem tendsto_largestMin_of_dense_tendsto_of_mem_uniqueMinSet {I : Type*} {l : Filter I}
    {D : Set ℝ} (hD : Dense D) {g : I → largestMinSet} {f : largestMinSet}
    (hf : f.1 ∈ uniqueMinSet)
    (hconv : ∀ t ∈ D, Filter.Tendsto (fun α ↦ (g α).1 t) l (𝓝 (f.1 t))) :
    Filter.Tendsto (fun α ↦ largestMin (g α)) l (𝓝 (largestMin f)) := by
  have hgf : Filter.Tendsto g l (𝓝 f) :=
    Topology.IsInducing.subtypeVal.tendsto_nhds_iff.2 (tendsto_of_dense_tendsto hD hconv)
  exact (continuousAt_largestMin_of_mem_uniqueMinSet hf).tendsto.comp hgf

/-- If `g : I → S^*` converges pointwise on a dense subset `D ⊆ ℝ` along `l` to `f ∈ S^*`, then
any measurable argmin selection satisfies `ξ(g α) → σ(f)` in `WithUpper ℝ` (`(ℝ, 𝒪_>)`). -/
theorem tendsto_toUpper_argminSelection_of_dense_tendsto {I : Type*} {l : Filter I} {D : Set ℝ}
    (hD : Dense D) {ξ : compactMinSet → ℝ} (hξ : IsMeasurableArgminSelection ξ)
    {g : I → compactMinSet} {f : compactMinSet}
    (hconv : ∀ t ∈ D, Filter.Tendsto (fun α ↦ (g α).1 t) l (𝓝 (f.1 t))) :
    Filter.Tendsto (fun α ↦ WithUpper.toUpper (ξ (g α))) l
      (𝓝 (WithUpper.toUpper (smallestMin (compactToSmallest f)))) :=
  tendsto_toUpper_argminSelection_of_tendsto hξ
    (tendsto_iff_forall_eval_tendsto.1 (tendsto_of_dense_tendsto hD hconv))

/-- If `g : I → S^*` converges pointwise on a dense subset `D ⊆ ℝ` along `l` to `f ∈ S^*`, then
any measurable argmin selection satisfies `ξ(g α) → τ(f)` in `WithLower ℝ` (`(ℝ, 𝒪_<)`). -/
theorem tendsto_toLower_argminSelection_of_dense_tendsto {I : Type*} {l : Filter I} {D : Set ℝ}
    (hD : Dense D) {ξ : compactMinSet → ℝ} (hξ : IsMeasurableArgminSelection ξ)
    {g : I → compactMinSet} {f : compactMinSet}
    (hconv : ∀ t ∈ D, Filter.Tendsto (fun α ↦ (g α).1 t) l (𝓝 (f.1 t))) :
    Filter.Tendsto (fun α ↦ WithLower.toLower (ξ (g α))) l
      (𝓝 (WithLower.toLower (largestMin (compactToLargest f)))) :=
  tendsto_toLower_argminSelection_of_tendsto hξ
    (tendsto_iff_forall_eval_tendsto.1 (tendsto_of_dense_tendsto hD hconv))

/-- Extended-real lower-limit form `(σ(f) : EReal) ≤ liminf (ξ(g α) : EReal)` for any measurable
argmin selection `ξ` along a dense-pointwise convergent family `g : I → S^*`. -/
theorem le_liminf_argminSelection_of_dense_tendsto {I : Type*} {l : Filter I} {D : Set ℝ}
    (hD : Dense D) {ξ : compactMinSet → ℝ} (hξ : IsMeasurableArgminSelection ξ)
    {g : I → compactMinSet} {f : compactMinSet}
    (hconv : ∀ t ∈ D, Filter.Tendsto (fun α ↦ (g α).1 t) l (𝓝 (f.1 t))) :
    (smallestMin (compactToSmallest f) : EReal) ≤ Filter.liminf (fun α ↦ (ξ (g α) : EReal)) l :=
  tendsto_toUpper_iff_le_liminf.1 (tendsto_toUpper_argminSelection_of_dense_tendsto hD hξ hconv)

/-- Extended-real upper-limit form `limsup (ξ(g α) : EReal) ≤ (τ(f) : EReal)` for any measurable
argmin selection `ξ` along a dense-pointwise convergent family `g : I → S^*`. -/
theorem limsup_argminSelection_le_of_dense_tendsto {I : Type*} {l : Filter I} {D : Set ℝ}
    (hD : Dense D) {ξ : compactMinSet → ℝ} (hξ : IsMeasurableArgminSelection ξ)
    {g : I → compactMinSet} {f : compactMinSet}
    (hconv : ∀ t ∈ D, Filter.Tendsto (fun α ↦ (g α).1 t) l (𝓝 (f.1 t))) :
    Filter.limsup (fun α ↦ (ξ (g α) : EReal)) l ≤ (largestMin (compactToLargest f) : EReal) :=
  tendsto_toLower_iff_limsup_le.1 (tendsto_toLower_argminSelection_of_dense_tendsto hD hξ hconv)

/-- If `g : I → S^*` converges pointwise on a dense subset `D ⊆ ℝ` along `l` to `f ∈ S_u`, then
any measurable argmin selection satisfies `ξ(g α) → σ(f)` in `(ℝ, 𝒪_n)`. -/
theorem tendsto_argminSelection_of_dense_tendsto_uniqueMinSet {I : Type*} {l : Filter I}
    {D : Set ℝ} (hD : Dense D) {ξ : compactMinSet → ℝ} (hξ : IsMeasurableArgminSelection ξ)
    {g : I → compactMinSet} {f : uniqueMinSet}
    (hconv : ∀ t ∈ D, Filter.Tendsto (fun α ↦ (g α).1 t) l (𝓝 (f.1 t))) :
    Filter.Tendsto (fun α ↦ ξ (g α)) l (𝓝 (smallestMin (uniqueToSmallest f))) :=
  tendsto_argminSelection_of_uniqueMinSet hξ
    (tendsto_iff_forall_eval_tendsto.1 (tendsto_of_dense_tendsto hD hconv))

/-! ### Measurability of minimizing-point random variables -/

/-- If `Z` is a convex stochastic process in `S`, then `ω ↦ σ(Z ω)` is measurable (`(𝒜, ℬ(ℝ))`). -/
theorem measurable_smallestMin_of_isConvexProcessIn {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ConvexFun} (hZ : IsConvexProcessIn smallestMinSet Z) :
    Measurable (fun ω ↦ smallestMin (hZ.toSubtype ω)) :=
  measurable_smallestMin.comp hZ.measurable_toSubtype

/-- If `Z` is a convex stochastic process in `S'`, then `ω ↦ τ(Z ω)` is measurable (`(𝒜, ℬ(ℝ))`).
-/
theorem measurable_largestMin_of_isConvexProcessIn {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ConvexFun} (hZ : IsConvexProcessIn largestMinSet Z) :
    Measurable (fun ω ↦ largestMin (hZ.toSubtype ω)) :=
  measurable_largestMin.comp hZ.measurable_toSubtype

/-- If `Z` is a convex stochastic process in `S^*` and `ξ` is a measurable argmin selection on
`S^*`, then `ω ↦ ξ(Z ω)` is measurable (`(𝒜, ℬ(ℝ))`). -/
theorem measurable_argminSelection_of_isConvexProcessIn {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ConvexFun} (hZ : IsConvexProcessIn compactMinSet Z) {ξ : compactMinSet → ℝ}
    (hξ : IsMeasurableArgminSelection ξ) :
    Measurable (fun ω ↦ ξ (hZ.toSubtype ω)) :=
  hξ.measurable.comp hZ.measurable_toSubtype

/-! ### Almost-sure minimizer uniqueness via Fubini/Tonelli -/

section AlmostSureUniqueness

private lemma measurable_smallestMin_compact {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ConvexFun}
    (hZ : IsConvexProcessIn compactMinSet Z) :
    Measurable (fun ω ↦ smallestMin (compactToSmallest (hZ.toSubtype ω))) :=
  (measurable_smallestMin.comp measurable_compactToSmallest).comp hZ.measurable_toSubtype

private lemma measurable_largestMin_compact {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ConvexFun}
    (hZ : IsConvexProcessIn compactMinSet Z) :
    Measurable (fun ω ↦ largestMin (compactToLargest (hZ.toSubtype ω))) :=
  (measurable_largestMin.comp measurable_compactToLargest).comp hZ.measurable_toSubtype

private lemma measurableSet_joint_argmin {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ConvexFun}
    (hZ : IsConvexProcessIn compactMinSet Z) :
    MeasurableSet {p : Ω × ℝ |
      smallestMin (compactToSmallest (hZ.toSubtype p.1)) ≤ p.2 ∧
        p.2 ≤ largestMin (compactToLargest (hZ.toSubtype p.1))} :=
  (measurableSet_le ((measurable_smallestMin_compact hZ).comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd ((measurable_largestMin_compact hZ).comp measurable_fst))

/-- Tonelli/Fubini expectation identity for a convex stochastic process `Z` in `S^*`:
`∫⁻ ω, ENNReal.ofReal (τ(Z ω) - σ(Z ω)) ∂P = ∫⁻ x : ℝ, P {ω | x ∈ A(Z ω)} ∂volume`. -/
theorem lintegral_largestMin_sub_smallestMin_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ConvexFun}
    (hZ : IsConvexProcessIn compactMinSet Z) :
    ∫⁻ ω, ENNReal.ofReal
        (largestMin (compactToLargest (hZ.toSubtype ω)) -
          smallestMin (compactToSmallest (hZ.toSubtype ω))) ∂P =
      ∫⁻ x : ℝ, P {ω | x ∈ (Z ω).argminSet} ∂MeasureTheory.volume := by
  classical
  let E : Set (Ω × ℝ) :=
    {p : Ω × ℝ |
      smallestMin (compactToSmallest (hZ.toSubtype p.1)) ≤ p.2 ∧
        p.2 ≤ largestMin (compactToLargest (hZ.toSubtype p.1))}
  have hE : MeasurableSet E := measurableSet_joint_argmin hZ
  have hsliceΩ : ∀ ω : Ω,
      ∫⁻ x : ℝ, E.indicator 1 (ω, x) ∂MeasureTheory.volume =
        ENNReal.ofReal
          (largestMin (compactToLargest (hZ.toSubtype ω)) -
            smallestMin (compactToSmallest (hZ.toSubtype ω))) := by
    intro ω
    have hind : (fun x : ℝ ↦ E.indicator (1 : Ω × ℝ → ℝ≥0∞) (ω, x)) =
        (Set.Icc (smallestMin (compactToSmallest (hZ.toSubtype ω)))
          (largestMin (compactToLargest (hZ.toSubtype ω)))).indicator 1 := by
      ext x
      by_cases hx : smallestMin (compactToSmallest (hZ.toSubtype ω)) ≤ x ∧
          x ≤ largestMin (compactToLargest (hZ.toSubtype ω)) <;> simp [E, hx]
    rw [hind, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
  have hsliceR : ∀ x : ℝ,
      ∫⁻ ω : Ω, E.indicator 1 (ω, x) ∂P = P {ω | x ∈ (Z ω).argminSet} := by
    intro x
    let A : Set Ω := {ω : Ω | x ∈ (Z ω).argminSet}
    have hset : A =
        {ω : Ω | smallestMin (compactToSmallest (hZ.toSubtype ω)) ≤ x ∧
          x ≤ largestMin (compactToLargest (hZ.toSubtype ω))} := by
      ext ω
      have harg := argminSet_eq_Icc_smallestMin_largestMin (hZ.toSubtype ω)
      rw [IsConvexProcessIn.coe_toSubtype] at harg
      change x ∈ (Z ω).argminSet ↔ _
      rw [harg, mem_Icc]
      rfl
    have hmeas : MeasurableSet A := by
      rw [hset]
      exact (measurableSet_le (measurable_smallestMin_compact hZ) measurable_const).inter
        (measurableSet_le measurable_const (measurable_largestMin_compact hZ))
    have hind : (fun ω : Ω ↦ E.indicator (1 : Ω × ℝ → ℝ≥0∞) (ω, x)) = A.indicator 1 := by
      ext ω
      by_cases hω : ω ∈ A
      · have hω' : (ω, x) ∈ E := by
          have hm := hω; rw [hset] at hm; exact hm
        rw [indicator_of_mem hω', indicator_of_mem hω]; rfl
      · have hω' : (ω, x) ∉ E := by
          intro hm; exact hω (by rw [hset]; exact hm)
        rw [indicator_of_notMem hω', indicator_of_notMem hω]
    change ∫⁻ ω : Ω, E.indicator 1 (ω, x) ∂P = P A
    rw [hind, lintegral_indicator_one hmeas]
  calc ∫⁻ ω, ENNReal.ofReal
        (largestMin (compactToLargest (hZ.toSubtype ω)) -
          smallestMin (compactToSmallest (hZ.toSubtype ω))) ∂P
      = ∫⁻ ω, ∫⁻ x : ℝ, E.indicator 1 (ω, x) ∂MeasureTheory.volume ∂P := by
        simp_rw [hsliceΩ]
    _ = ∫⁻ x : ℝ, ∫⁻ ω, E.indicator 1 (ω, x) ∂P ∂MeasureTheory.volume :=
        lintegral_lintegral_swap (measurable_one.indicator hE).aemeasurable
    _ = ∫⁻ x : ℝ, P {ω | x ∈ (Z ω).argminSet} ∂MeasureTheory.volume := by
        simp_rw [hsliceR]

/-- One-sided derivative form of the integrated minimum-set probability:
`∫⁻ x : ℝ, P {ω | x ∈ A(Z ω)} ∂volume = ∫⁻ x : ℝ, P {ω | D^- Z(x) ≤ 0 ≤ D^+ Z(x)} ∂volume`. -/
theorem lintegral_argminSet_prob_eq_deriv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Z : Ω → ConvexFun) :
    ∫⁻ x : ℝ, P {ω | x ∈ (Z ω).argminSet} ∂MeasureTheory.volume =
      ∫⁻ x : ℝ, P {ω | (Z ω).leftDeriv x ≤ 0 ∧ 0 ≤ (Z ω).rightDeriv x}
        ∂MeasureTheory.volume := by
  refine lintegral_congr fun x ↦ congr_arg P ?_
  ext ω
  exact mem_argminSet_iff_deriv

/-- Pairwise equivalence between almost-sure uniqueness `σ(Z) = τ(Z)` a.s. and
`x ∉ A(Z)` `P`-a.s. for Lebesgue-almost every `x ∈ ℝ`. -/
theorem smallestMin_ae_eq_largestMin_iff_ae_volume_notMem_argminSet {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ConvexFun}
    (hZ : IsConvexProcessIn compactMinSet Z) :
    ((fun ω ↦ smallestMin (compactToSmallest (hZ.toSubtype ω))) =ᵐ[P]
        (fun ω ↦ largestMin (compactToLargest (hZ.toSubtype ω)))) ↔
      ∀ᵐ x : ℝ ∂MeasureTheory.volume, ∀ᵐ ω ∂P, x ∉ (Z ω).argminSet := by
  have hmeas_diff : Measurable (fun ω ↦ ENNReal.ofReal
      (largestMin (compactToLargest (hZ.toSubtype ω)) -
        smallestMin (compactToSmallest (hZ.toSubtype ω)))) :=
    ((measurable_largestMin_compact hZ).sub (measurable_smallestMin_compact hZ)).ennreal_ofReal
  have hmeas_prob : Measurable (fun x : ℝ ↦ P {ω | x ∈ (Z ω).argminSet}) := by
    let E : Set (Ω × ℝ) :=
      {p : Ω × ℝ |
        smallestMin (compactToSmallest (hZ.toSubtype p.1)) ≤ p.2 ∧
          p.2 ≤ largestMin (compactToLargest (hZ.toSubtype p.1))}
    have hEq : (fun x : ℝ ↦ P {ω | x ∈ (Z ω).argminSet}) =
        (fun x : ℝ ↦ P (Prod.mk x ⁻¹' (Prod.swap ⁻¹' E))) := by
      ext x
      congr 1
      ext ω
      have harg := argminSet_eq_Icc_smallestMin_largestMin (hZ.toSubtype ω)
      rw [IsConvexProcessIn.coe_toSubtype] at harg
      change x ∈ (Z ω).argminSet ↔ _
      rw [harg, mem_Icc]
      rfl
    rw [hEq]
    exact measurable_measure_prodMk_left ((measurableSet_joint_argmin hZ).preimage measurable_swap)
  have h1 : ((fun ω ↦ smallestMin (compactToSmallest (hZ.toSubtype ω))) =ᵐ[P]
      (fun ω ↦ largestMin (compactToLargest (hZ.toSubtype ω)))) ↔
      ∫⁻ ω, ENNReal.ofReal
        (largestMin (compactToLargest (hZ.toSubtype ω)) -
          smallestMin (compactToSmallest (hZ.toSubtype ω))) ∂P = 0 := by
    rw [lintegral_eq_zero_iff hmeas_diff]
    refine Filter.eventually_congr (Eventually.of_forall fun ω ↦ ?_)
    have hle := smallestMin_le_largestMin (hZ.toSubtype ω)
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero]
    exact ⟨fun heq ↦ by linarith, fun hsub ↦ by linarith⟩
  have h2 : ∫⁻ x : ℝ, P {ω | x ∈ (Z ω).argminSet} ∂MeasureTheory.volume = 0 ↔
      ∀ᵐ x : ℝ ∂MeasureTheory.volume, ∀ᵐ ω ∂P, x ∉ (Z ω).argminSet := by
    rw [lintegral_eq_zero_iff hmeas_prob]
    refine Filter.eventually_congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.zero_apply, ae_iff, Classical.not_not]
  rw [h1, lintegral_largestMin_sub_smallestMin_eq hZ, h2]

/-- Pairwise equivalence between almost-sure uniqueness `σ(Z) = τ(Z)` a.s. and
`0 ∉ [D^- Z(x), D^+ Z(x)]` `P`-a.s. for Lebesgue-almost every `x ∈ ℝ`. -/
theorem smallestMin_ae_eq_largestMin_iff_ae_volume_zero_notMem_derivIcc {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ConvexFun}
    (hZ : IsConvexProcessIn compactMinSet Z) :
    ((fun ω ↦ smallestMin (compactToSmallest (hZ.toSubtype ω))) =ᵐ[P]
        (fun ω ↦ largestMin (compactToLargest (hZ.toSubtype ω)))) ↔
      ∀ᵐ x : ℝ ∂MeasureTheory.volume, ∀ᵐ ω ∂P,
        (0 : ℝ) ∉ Set.Icc ((Z ω).leftDeriv x) ((Z ω).rightDeriv x) := by
  rw [smallestMin_ae_eq_largestMin_iff_ae_volume_notMem_argminSet hZ]
  refine Filter.eventually_congr (Eventually.of_forall fun x ↦ ?_)
  refine Filter.eventually_congr (Eventually.of_forall fun ω ↦ ?_)
  rw [mem_argminSet_iff_deriv, mem_Icc]

/-- Three-way equivalence (`List.TFAE`) for almost-sure uniqueness of the global minimizer of a
convex stochastic process `Z` in `S^*`:
1. `σ(Z) = τ(Z)` `P`-a.s.;
2. `x ∉ A(Z)` `P`-a.s. for Lebesgue-almost every `x ∈ ℝ`;
3. `0 ∉ [D^- Z(x), D^+ Z(x)]` `P`-a.s. for Lebesgue-almost every `x ∈ ℝ`. -/
theorem smallestMin_ae_eq_largestMin_tfae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ConvexFun} (hZ : IsConvexProcessIn compactMinSet Z) :
    List.TFAE
      [(fun ω ↦ smallestMin (compactToSmallest (hZ.toSubtype ω))) =ᵐ[P]
          (fun ω ↦ largestMin (compactToLargest (hZ.toSubtype ω))),
        ∀ᵐ x : ℝ ∂MeasureTheory.volume, ∀ᵐ ω ∂P, x ∉ (Z ω).argminSet,
        ∀ᵐ x : ℝ ∂MeasureTheory.volume, ∀ᵐ ω ∂P,
          (0 : ℝ) ∉ Set.Icc ((Z ω).leftDeriv x) ((Z ω).rightDeriv x)] := by
  tfae_have 1 ↔ 2 := smallestMin_ae_eq_largestMin_iff_ae_volume_notMem_argminSet hZ
  tfae_have 1 ↔ 3 := smallestMin_ae_eq_largestMin_iff_ae_volume_zero_notMem_derivIcc hZ
  tfae_finish

/-- Differentiable characterization of almost-sure minimizer uniqueness: if `Z` is a convex
stochastic process in `S^*` with `Differentiable ℝ (Z ω)` `P`-a.s., then `σ(Z) = τ(Z)` `P`-a.s.
if and only if `deriv (Z ω) x ≠ 0` `P`-a.s. for Lebesgue-almost every `x ∈ ℝ`. -/
theorem smallestMin_ae_eq_largestMin_iff_ae_volume_deriv_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ConvexFun}
    (hZ : IsConvexProcessIn compactMinSet Z) (hdiff : ∀ᵐ ω ∂P, Differentiable ℝ (Z ω)) :
    ((fun ω ↦ smallestMin (compactToSmallest (hZ.toSubtype ω))) =ᵐ[P]
        (fun ω ↦ largestMin (compactToLargest (hZ.toSubtype ω)))) ↔
      ∀ᵐ x : ℝ ∂MeasureTheory.volume, ∀ᵐ ω ∂P, deriv (Z ω) x ≠ 0 := by
  rw [smallestMin_ae_eq_largestMin_iff_ae_volume_notMem_argminSet hZ]
  refine Filter.eventually_congr (Eventually.of_forall fun x ↦ ?_)
  refine Filter.eventually_congr ?_
  filter_upwards [hdiff] with ω hω
  rw [mem_argminSet_iff_deriv_eq_zero (hω x)]

/-- Differentiable characterization of almost-sure minimizer uniqueness when every trajectory
`Z ω` is differentiable on `ℝ`. -/
theorem smallestMin_ae_eq_largestMin_iff_ae_volume_deriv_ne_zero_of_forall {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ConvexFun}
    (hZ : IsConvexProcessIn compactMinSet Z) (hdiff : ∀ ω : Ω, Differentiable ℝ (Z ω)) :
    ((fun ω ↦ smallestMin (compactToSmallest (hZ.toSubtype ω))) =ᵐ[P]
        (fun ω ↦ largestMin (compactToLargest (hZ.toSubtype ω)))) ↔
      ∀ᵐ x : ℝ ∂MeasureTheory.volume, ∀ᵐ ω ∂P, deriv (Z ω) x ≠ 0 :=
  smallestMin_ae_eq_largestMin_iff_ae_volume_deriv_ne_zero hZ (Eventually.of_forall hdiff)

end AlmostSureUniqueness

/-! ### Almost-sure argmin theorem for nets and measurability for sequences -/

section AlmostSureArgmin

/-- Almost-sure lower semi-continuity along a filter `l`: if `Zα α` and `Z` are convex stochastic
processes in `S` and `Zα α ω t → Z ω t` `P`-a.s. for each `t` in a countable dense subset
`D ⊆ ℝ`, then `(σ(Z ω) : EReal) ≤ liminf (σ(Zα α ω) : EReal)` `P`-a.s. -/
theorem ae_le_liminf_smallestMin_of_dense_tendsto {Ω I : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {l : Filter I} {D : Set ℝ} (hD_count : D.Countable) (hD_dense : Dense D)
    {Zα : I → Ω → ConvexFun} {Z : Ω → ConvexFun}
    (hZα : ∀ α : I, IsConvexProcessIn smallestMinSet (Zα α))
    (hZ : IsConvexProcessIn smallestMinSet Z)
    (hconv : ∀ t ∈ D, ∀ᵐ ω ∂P, Filter.Tendsto (fun α ↦ Zα α ω t) l (𝓝 (Z ω t))) :
    ∀ᵐ ω ∂P, (smallestMin (hZ.toSubtype ω) : EReal) ≤
      Filter.liminf (fun α ↦ (smallestMin ((hZα α).toSubtype ω) : EReal)) l := by
  filter_upwards [(ae_ball_iff hD_count).2 hconv] with ω hω
  exact le_liminf_smallestMin_of_dense_tendsto hD_dense fun t ht ↦ by simpa using hω t ht

/-- Almost-sure upper semi-continuity along a filter `l`: if `Zα α` and `Z` are convex stochastic
processes in `S'` and `Zα α ω t → Z ω t` `P`-a.s. for each `t` in a countable dense subset
`D ⊆ ℝ`, then `limsup (τ(Zα α ω) : EReal) ≤ (τ(Z ω) : EReal)` `P`-a.s. -/
theorem ae_limsup_largestMin_le_of_dense_tendsto {Ω I : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {l : Filter I} {D : Set ℝ} (hD_count : D.Countable) (hD_dense : Dense D)
    {Zα : I → Ω → ConvexFun} {Z : Ω → ConvexFun}
    (hZα : ∀ α : I, IsConvexProcessIn largestMinSet (Zα α))
    (hZ : IsConvexProcessIn largestMinSet Z)
    (hconv : ∀ t ∈ D, ∀ᵐ ω ∂P, Filter.Tendsto (fun α ↦ Zα α ω t) l (𝓝 (Z ω t))) :
    ∀ᵐ ω ∂P, Filter.limsup (fun α ↦ (largestMin ((hZα α).toSubtype ω) : EReal)) l ≤
      (largestMin (hZ.toSubtype ω) : EReal) := by
  filter_upwards [(ae_ball_iff hD_count).2 hconv] with ω hω
  exact limsup_largestMin_le_of_dense_tendsto hD_dense fun t ht ↦ by simpa using hω t ht

/-- Almost-sure convergence of both `σ(Zα α)` and `τ(Zα α)` along a filter `l` for convex
stochastic processes in `S^*` when `Z ∈ S_u` `P`-a.s. and `Zα α ω t → Z ω t` `P`-a.s. on a
countable dense `D ⊆ ℝ`. -/
theorem ae_tendsto_smallestMin_and_largestMin_of_dense_tendsto {Ω I : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {l : Filter I} {D : Set ℝ} (hD_count : D.Countable) (hD_dense : Dense D)
    {Zα : I → Ω → ConvexFun} {Z : Ω → ConvexFun}
    (hZα : ∀ α : I, IsConvexProcessIn compactMinSet (Zα α))
    (hZ : IsConvexProcessIn compactMinSet Z) (hu : ∀ᵐ ω ∂P, Z ω ∈ uniqueMinSet)
    (hconv : ∀ t ∈ D, ∀ᵐ ω ∂P, Filter.Tendsto (fun α ↦ Zα α ω t) l (𝓝 (Z ω t))) :
    ∀ᵐ ω ∂P,
      Filter.Tendsto (fun α ↦ smallestMin (compactToSmallest ((hZα α).toSubtype ω))) l
        (𝓝 (smallestMin (compactToSmallest (hZ.toSubtype ω)))) ∧
      Filter.Tendsto (fun α ↦ largestMin (compactToLargest ((hZα α).toSubtype ω))) l
        (𝓝 (largestMin (compactToLargest (hZ.toSubtype ω)))) ∧
      smallestMin (compactToSmallest (hZ.toSubtype ω)) =
        largestMin (compactToLargest (hZ.toSubtype ω)) := by
  filter_upwards [(ae_ball_iff hD_count).2 hconv, hu] with ω hω hωu
  let fu : uniqueMinSet := ⟨Z ω, hωu⟩
  have hcs : compactToSmallest (hZ.toSubtype ω) = uniqueToSmallest fu :=
    Subtype.ext (by simp [fu])
  have hcl : compactToLargest (hZ.toSubtype ω) = uniqueToLargest fu :=
    Subtype.ext (by simp [fu])
  have hωu' : (hZ.toSubtype ω).1 ∈ uniqueMinSet := by simpa using hωu
  have hω' : ∀ t ∈ D,
      Filter.Tendsto (fun α ↦ ((hZα α).toSubtype ω).1 t) l (𝓝 (fu.1 t)) := fun t ht ↦ by
    simpa [fu] using hω t ht
  refine ⟨?_, ?_, (mem_uniqueMinSet_iff_smallestMin_eq_largestMin (hZ.toSubtype ω)).1 hωu'⟩
  · rw [hcs]
    exact tendsto_smallestMin_of_dense_tendsto_uniqueMinSet hD_dense hω'
  · rw [hcl]
    exact tendsto_largestMin_of_dense_tendsto_uniqueMinSet hD_dense hω'

/-- Almost-sure convergence `σ(Zα α) → σ(Z)` along `l` for convex stochastic processes in `S^*`
when `Z ∈ S_u` `P`-a.s. -/
theorem ae_tendsto_smallestMin_of_dense_tendsto {Ω I : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {l : Filter I} {D : Set ℝ} (hD_count : D.Countable) (hD_dense : Dense D)
    {Zα : I → Ω → ConvexFun} {Z : Ω → ConvexFun}
    (hZα : ∀ α : I, IsConvexProcessIn compactMinSet (Zα α))
    (hZ : IsConvexProcessIn compactMinSet Z) (hu : ∀ᵐ ω ∂P, Z ω ∈ uniqueMinSet)
    (hconv : ∀ t ∈ D, ∀ᵐ ω ∂P, Filter.Tendsto (fun α ↦ Zα α ω t) l (𝓝 (Z ω t))) :
    ∀ᵐ ω ∂P,
      Filter.Tendsto (fun α ↦ smallestMin (compactToSmallest ((hZα α).toSubtype ω))) l
        (𝓝 (smallestMin (compactToSmallest (hZ.toSubtype ω)))) :=
  (ae_tendsto_smallestMin_and_largestMin_of_dense_tendsto hD_count hD_dense hZα hZ hu hconv).mono
    fun _ h ↦ h.1

/-- Almost-sure convergence `τ(Zα α) → τ(Z)` along `l` for convex stochastic processes in `S^*`
when `Z ∈ S_u` `P`-a.s. -/
theorem ae_tendsto_largestMin_of_dense_tendsto {Ω I : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {l : Filter I} {D : Set ℝ} (hD_count : D.Countable) (hD_dense : Dense D)
    {Zα : I → Ω → ConvexFun} {Z : Ω → ConvexFun}
    (hZα : ∀ α : I, IsConvexProcessIn compactMinSet (Zα α))
    (hZ : IsConvexProcessIn compactMinSet Z) (hu : ∀ᵐ ω ∂P, Z ω ∈ uniqueMinSet)
    (hconv : ∀ t ∈ D, ∀ᵐ ω ∂P, Filter.Tendsto (fun α ↦ Zα α ω t) l (𝓝 (Z ω t))) :
    ∀ᵐ ω ∂P,
      Filter.Tendsto (fun α ↦ largestMin (compactToLargest ((hZα α).toSubtype ω))) l
        (𝓝 (largestMin (compactToLargest (hZ.toSubtype ω)))) :=
  (ae_tendsto_smallestMin_and_largestMin_of_dense_tendsto hD_count hD_dense hZα hZ hu hconv).mono
    fun _ h ↦ h.2.1

/-- Ambient almost-sure convergence `σ(Zα α) → σ(Z)` along `l` for convex stochastic processes in
`S` (not necessarily in `S^*`) when `Z ∈ S_u` `P`-a.s. -/
theorem ae_tendsto_smallestMin_of_dense_tendsto_of_ae_mem_uniqueMinSet {Ω I : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {l : Filter I} {D : Set ℝ} (hD_count : D.Countable)
    (hD_dense : Dense D) {Zα : I → Ω → ConvexFun} {Z : Ω → ConvexFun}
    (hZα : ∀ α : I, IsConvexProcessIn smallestMinSet (Zα α))
    (hZ : IsConvexProcessIn smallestMinSet Z) (hu : ∀ᵐ ω ∂P, Z ω ∈ uniqueMinSet)
    (hconv : ∀ t ∈ D, ∀ᵐ ω ∂P, Filter.Tendsto (fun α ↦ Zα α ω t) l (𝓝 (Z ω t))) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun α ↦ smallestMin ((hZα α).toSubtype ω)) l
      (𝓝 (smallestMin (hZ.toSubtype ω))) := by
  filter_upwards [(ae_ball_iff hD_count).2 hconv, hu] with ω hω hωu
  have hωu' : (hZ.toSubtype ω).1 ∈ uniqueMinSet := by simpa using hωu
  exact tendsto_smallestMin_of_dense_tendsto_of_mem_uniqueMinSet hD_dense hωu'
    fun t ht ↦ by simpa using hω t ht

/-- Ambient almost-sure convergence `τ(Zα α) → τ(Z)` along `l` for convex stochastic processes in
`S'` (not necessarily in `S^*`) when `Z ∈ S_u` `P`-a.s. -/
theorem ae_tendsto_largestMin_of_dense_tendsto_of_ae_mem_uniqueMinSet {Ω I : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {l : Filter I} {D : Set ℝ} (hD_count : D.Countable)
    (hD_dense : Dense D) {Zα : I → Ω → ConvexFun} {Z : Ω → ConvexFun}
    (hZα : ∀ α : I, IsConvexProcessIn largestMinSet (Zα α))
    (hZ : IsConvexProcessIn largestMinSet Z) (hu : ∀ᵐ ω ∂P, Z ω ∈ uniqueMinSet)
    (hconv : ∀ t ∈ D, ∀ᵐ ω ∂P, Filter.Tendsto (fun α ↦ Zα α ω t) l (𝓝 (Z ω t))) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun α ↦ largestMin ((hZα α).toSubtype ω)) l
      (𝓝 (largestMin (hZ.toSubtype ω))) := by
  filter_upwards [(ae_ball_iff hD_count).2 hconv, hu] with ω hω hωu
  have hωu' : (hZ.toSubtype ω).1 ∈ uniqueMinSet := by simpa using hωu
  exact tendsto_largestMin_of_dense_tendsto_of_mem_uniqueMinSet hD_dense hωu'
    fun t ht ↦ by simpa using hω t ht

/-- Almost-sure `liminf`/`limsup` sandwich bounds for any measurable argmin selection `ξ` along a
filter `l` of convex stochastic processes in `S^*`. -/
theorem ae_liminf_and_limsup_argminSelection_of_dense_tendsto {Ω I : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {l : Filter I} {D : Set ℝ} (hD_count : D.Countable) (hD_dense : Dense D)
    {ξ : compactMinSet → ℝ} (hξ : IsMeasurableArgminSelection ξ)
    {Zα : I → Ω → ConvexFun} {Z : Ω → ConvexFun}
    (hZα : ∀ α : I, IsConvexProcessIn compactMinSet (Zα α))
    (hZ : IsConvexProcessIn compactMinSet Z)
    (hconv : ∀ t ∈ D, ∀ᵐ ω ∂P, Filter.Tendsto (fun α ↦ Zα α ω t) l (𝓝 (Z ω t))) :
    ∀ᵐ ω ∂P,
      (smallestMin (compactToSmallest (hZ.toSubtype ω)) : EReal) ≤
        Filter.liminf (fun α ↦ (ξ ((hZα α).toSubtype ω) : EReal)) l ∧
      Filter.limsup (fun α ↦ (ξ ((hZα α).toSubtype ω) : EReal)) l ≤
        (largestMin (compactToLargest (hZ.toSubtype ω)) : EReal) := by
  filter_upwards [(ae_ball_iff hD_count).2 hconv] with ω hω
  have hω' : ∀ t ∈ D,
      Filter.Tendsto (fun α ↦ ((hZα α).toSubtype ω).1 t) l (𝓝 ((hZ.toSubtype ω).1 t)) :=
    fun t ht ↦ by simpa using hω t ht
  exact ⟨le_liminf_argminSelection_of_dense_tendsto hD_dense hξ hω',
    limsup_argminSelection_le_of_dense_tendsto hD_dense hξ hω'⟩

/-- Almost-sure convergence `ξ(Zα α) → σ(Z) = τ(Z)` along `l` for any measurable argmin selection
`ξ` when `Z ∈ S_u` `P`-a.s. -/
theorem ae_tendsto_argminSelection_of_dense_tendsto {Ω I : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {l : Filter I} {D : Set ℝ} (hD_count : D.Countable) (hD_dense : Dense D)
    {ξ : compactMinSet → ℝ} (hξ : IsMeasurableArgminSelection ξ)
    {Zα : I → Ω → ConvexFun} {Z : Ω → ConvexFun}
    (hZα : ∀ α : I, IsConvexProcessIn compactMinSet (Zα α))
    (hZ : IsConvexProcessIn compactMinSet Z) (hu : ∀ᵐ ω ∂P, Z ω ∈ uniqueMinSet)
    (hconv : ∀ t ∈ D, ∀ᵐ ω ∂P, Filter.Tendsto (fun α ↦ Zα α ω t) l (𝓝 (Z ω t))) :
    (∀ᵐ ω ∂P, Filter.Tendsto (fun α ↦ ξ ((hZα α).toSubtype ω)) l
        (𝓝 (smallestMin (compactToSmallest (hZ.toSubtype ω))))) ∧
      ((fun ω ↦ smallestMin (compactToSmallest (hZ.toSubtype ω))) =ᵐ[P]
        (fun ω ↦ largestMin (compactToLargest (hZ.toSubtype ω)))) := by
  refine ⟨?_, hu.mono fun ω hωu ↦
    (mem_uniqueMinSet_iff_smallestMin_eq_largestMin (hZ.toSubtype ω)).1 (by simpa using hωu)⟩
  filter_upwards [(ae_ball_iff hD_count).2 hconv, hu] with ω hω hωu
  let fu : uniqueMinSet := ⟨Z ω, hωu⟩
  have hcs : compactToSmallest (hZ.toSubtype ω) = uniqueToSmallest fu :=
    Subtype.ext (by simp [fu])
  rw [hcs]
  exact tendsto_argminSelection_of_dense_tendsto_uniqueMinSet hD_dense hξ
    fun t ht ↦ by simpa [fu] using hω t ht

/-! ### Exact `(Ω, 𝒜)`-measurability of sequential convergence events without completeness -/

/-- For a sequence `Zn : ℕ → Ω → ConvexFun` of convex stochastic processes on an arbitrary
measurable space `(Ω, 𝒜)` (with no completeness assumption), the pointwise convergence event
`Ω_t = {ω | Zn n ω t → Z ω t}` is `𝒜`-measurable. -/
theorem measurableSet_tendsto_eval_atTop {Ω : Type*} [MeasurableSpace Ω]
    {Zn : ℕ → Ω → ConvexFun} {Z : Ω → ConvexFun} (hZn : ∀ n : ℕ, IsConvexProcess (Zn n))
    (hZ : IsConvexProcess Z) (t : ℝ) :
    MeasurableSet {ω : Ω | Filter.Tendsto (fun n ↦ Zn n ω t) Filter.atTop (𝓝 (Z ω t))} :=
  MeasureTheory.measurableSet_tendsto_fun
    (fun n ↦ isConvexProcess_iff.1 (hZn n) t) (isConvexProcess_iff.1 hZ t)

/-- For a sequence `Zn : ℕ → Ω → ConvexFun` of convex stochastic processes and any countable set
`D ⊆ ℝ`, the joint convergence event `Ω_0 = {ω | ∀ t ∈ D, Zn n ω t → Z ω t}` is `𝒜`-measurable. -/
theorem measurableSet_forall_mem_tendsto_atTop {Ω : Type*} [MeasurableSpace Ω] {D : Set ℝ}
    (hD_count : D.Countable) {Zn : ℕ → Ω → ConvexFun} {Z : Ω → ConvexFun}
    (hZn : ∀ n : ℕ, IsConvexProcess (Zn n)) (hZ : IsConvexProcess Z) :
    MeasurableSet
      {ω : Ω | ∀ t ∈ D, Filter.Tendsto (fun n ↦ Zn n ω t) Filter.atTop (𝓝 (Z ω t))} := by
  have heq : {ω : Ω | ∀ t ∈ D, Filter.Tendsto (fun n ↦ Zn n ω t) Filter.atTop (𝓝 (Z ω t))} =
      ⋂ t ∈ D, {ω : Ω | Filter.Tendsto (fun n ↦ Zn n ω t) Filter.atTop (𝓝 (Z ω t))} := by
    ext ω; simp
  rw [heq]
  exact MeasurableSet.biInter hD_count fun t _ ↦ measurableSet_tendsto_eval_atTop hZn hZ t

/-- For a sequence of convex stochastic processes in `S` on an arbitrary measurable space `(Ω, 𝒜)`,
the lower-limit event `{ω | σ(Z ω) ≤ liminf σ(Zn n ω)}` is `𝒜`-measurable. -/
theorem measurableSet_le_liminf_smallestMin_atTop {Ω : Type*} [MeasurableSpace Ω]
    {Zn : ℕ → Ω → ConvexFun} {Z : Ω → ConvexFun}
    (hZn : ∀ n : ℕ, IsConvexProcessIn smallestMinSet (Zn n))
    (hZ : IsConvexProcessIn smallestMinSet Z) :
    MeasurableSet {ω : Ω |
      (smallestMin (hZ.toSubtype ω) : EReal) ≤
        Filter.liminf (fun n ↦ (smallestMin ((hZn n).toSubtype ω) : EReal)) Filter.atTop} :=
  measurableSet_le (measurable_smallestMin_of_isConvexProcessIn hZ).coe_real_ereal
    (Measurable.liminf fun n ↦ (measurable_smallestMin_of_isConvexProcessIn (hZn n)).coe_real_ereal)

/-- For a sequence of convex stochastic processes in `S'` on an arbitrary measurable space
`(Ω, 𝒜)`, the upper-limit event `{ω | limsup τ(Zn n ω) ≤ τ(Z ω)}` is `𝒜`-measurable. -/
theorem measurableSet_limsup_largestMin_le_atTop {Ω : Type*} [MeasurableSpace Ω]
    {Zn : ℕ → Ω → ConvexFun} {Z : Ω → ConvexFun}
    (hZn : ∀ n : ℕ, IsConvexProcessIn largestMinSet (Zn n))
    (hZ : IsConvexProcessIn largestMinSet Z) :
    MeasurableSet {ω : Ω |
      Filter.limsup (fun n ↦ (largestMin ((hZn n).toSubtype ω) : EReal)) Filter.atTop ≤
        (largestMin (hZ.toSubtype ω) : EReal)} :=
  measurableSet_le
    (Measurable.limsup fun n ↦ (measurable_largestMin_of_isConvexProcessIn (hZn n)).coe_real_ereal)
    (measurable_largestMin_of_isConvexProcessIn hZ).coe_real_ereal

/-- For a sequence of convex stochastic processes in `S` on an arbitrary measurable space `(Ω, 𝒜)`,
the convergence event `{ω | σ(Zn n ω) → σ(Z ω)}` is `𝒜`-measurable. -/
theorem measurableSet_tendsto_smallestMin_atTop {Ω : Type*} [MeasurableSpace Ω]
    {Zn : ℕ → Ω → ConvexFun} {Z : Ω → ConvexFun}
    (hZn : ∀ n : ℕ, IsConvexProcessIn smallestMinSet (Zn n))
    (hZ : IsConvexProcessIn smallestMinSet Z) :
    MeasurableSet {ω : Ω | Filter.Tendsto (fun n ↦ smallestMin ((hZn n).toSubtype ω))
      Filter.atTop (𝓝 (smallestMin (hZ.toSubtype ω)))} :=
  MeasureTheory.measurableSet_tendsto_fun
    (fun n ↦ measurable_smallestMin_of_isConvexProcessIn (hZn n))
    (measurable_smallestMin_of_isConvexProcessIn hZ)

/-- For a sequence of convex stochastic processes in `S'` on an arbitrary measurable space
`(Ω, 𝒜)`, the convergence event `{ω | τ(Zn n ω) → τ(Z ω)}` is `𝒜`-measurable. -/
theorem measurableSet_tendsto_largestMin_atTop {Ω : Type*} [MeasurableSpace Ω]
    {Zn : ℕ → Ω → ConvexFun} {Z : Ω → ConvexFun}
    (hZn : ∀ n : ℕ, IsConvexProcessIn largestMinSet (Zn n))
    (hZ : IsConvexProcessIn largestMinSet Z) :
    MeasurableSet {ω : Ω | Filter.Tendsto (fun n ↦ largestMin ((hZn n).toSubtype ω))
      Filter.atTop (𝓝 (largestMin (hZ.toSubtype ω)))} :=
  MeasureTheory.measurableSet_tendsto_fun
    (fun n ↦ measurable_largestMin_of_isConvexProcessIn (hZn n))
    (measurable_largestMin_of_isConvexProcessIn hZ)

/-- For a sequence of convex stochastic processes in `S^*` and a measurable argmin selection `ξ` on
`S^*`, the convergence event `{ω | ξ(Zn n ω) → σ(Z ω)}` is `𝒜`-measurable. -/
theorem measurableSet_tendsto_argminSelection_atTop {Ω : Type*} [MeasurableSpace Ω]
    {ξ : compactMinSet → ℝ} (hξ : IsMeasurableArgminSelection ξ)
    {Zn : ℕ → Ω → ConvexFun} {Z : Ω → ConvexFun}
    (hZn : ∀ n : ℕ, IsConvexProcessIn compactMinSet (Zn n))
    (hZ : IsConvexProcessIn compactMinSet Z) :
    MeasurableSet {ω : Ω | Filter.Tendsto (fun n ↦ ξ ((hZn n).toSubtype ω))
      Filter.atTop (𝓝 (smallestMin (compactToSmallest (hZ.toSubtype ω))))} :=
  MeasureTheory.measurableSet_tendsto_fun
    (fun n ↦ measurable_argminSelection_of_isConvexProcessIn (hZn n) hξ)
    (measurable_smallestMin_compact hZ)

end AlmostSureArgmin

/-! ### Convergence-in-probability argmin theorem -/

section ConvergenceInProbability

private structure SubseqStep {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (t : ℕ → ℝ)
    (Zn : ℕ → Ω → ConvexFun) (Z : Ω → ConvexFun) (ns : ℕ → ℕ) (k : ℕ) where
  seq : ℕ → ℕ
  strictMono : StrictMono seq
  ae_tendsto : ∀ j < k, ∀ᵐ ω ∂P,
    Filter.Tendsto (fun i ↦ Zn (ns (seq i)) ω (t j)) Filter.atTop (𝓝 (Z ω (t j)))

private noncomputable def nextSubseqStep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {t : ℕ → ℝ} {Zn : ℕ → Ω → ConvexFun} {Z : Ω → ConvexFun}
    (hconv : ∀ k : ℕ, MeasureTheory.TendstoInMeasure P (fun n ω ↦ Zn n ω (t k))
      Filter.atTop (fun ω ↦ Z ω (t k)))
    {ns : ℕ → ℕ} (hns : StrictMono ns) (k : ℕ) (prev : SubseqStep P t Zn Z ns k) :
    SubseqStep P t Zn Z ns (k + 1) :=
  let hsub : MeasureTheory.TendstoInMeasure P (fun i ω ↦ Zn (ns (prev.seq i)) ω (t k))
      Filter.atTop (fun ω ↦ Z ω (t k)) :=
    (hconv k).comp (hns.comp prev.strictMono).tendsto_atTop
  let r : ℕ → ℕ := hsub.exists_seq_tendsto_ae.choose
  let hr_mono : StrictMono r := hsub.exists_seq_tendsto_ae.choose_spec.1
  let hr_ae : ∀ᵐ ω ∂P,
      Filter.Tendsto (fun i ↦ Zn (ns (prev.seq (r i))) ω (t k))
        Filter.atTop (𝓝 (Z ω (t k))) :=
    hsub.exists_seq_tendsto_ae.choose_spec.2
  { seq := prev.seq ∘ r
    strictMono := prev.strictMono.comp hr_mono
    ae_tendsto := fun j hj ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
      · exact (prev.ae_tendsto j hlt).mono fun ω hω ↦ hω.comp hr_mono.tendsto_atTop
      · exact hr_ae }

private lemma nextSubseqStep_exists_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {t : ℕ → ℝ} {Zn : ℕ → Ω → ConvexFun} {Z : Ω → ConvexFun}
    (hconv : ∀ k : ℕ, MeasureTheory.TendstoInMeasure P (fun n ω ↦ Zn n ω (t k))
      Filter.atTop (fun ω ↦ Z ω (t k)))
    {ns : ℕ → ℕ} (hns : StrictMono ns) (k : ℕ) (prev : SubseqStep P t Zn Z ns k) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ (nextSubseqStep hconv hns k prev).seq = prev.seq ∘ r := by
  let hsub : MeasureTheory.TendstoInMeasure P (fun i ω ↦ Zn (ns (prev.seq i)) ω (t k))
      Filter.atTop (fun ω ↦ Z ω (t k)) :=
    (hconv k).comp (hns.comp prev.strictMono).tendsto_atTop
  exact ⟨hsub.exists_seq_tendsto_ae.choose, hsub.exists_seq_tendsto_ae.choose_spec.1, rfl⟩

private noncomputable def buildSubseqTower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {t : ℕ → ℝ} {Zn : ℕ → Ω → ConvexFun} {Z : Ω → ConvexFun}
    (hconv : ∀ k : ℕ, MeasureTheory.TendstoInMeasure P (fun n ω ↦ Zn n ω (t k))
      Filter.atTop (fun ω ↦ Z ω (t k)))
    {ns : ℕ → ℕ} (hns : StrictMono ns) (k : ℕ) : SubseqStep P t Zn Z ns k :=
  Nat.rec
    { seq := id
      strictMono := strictMono_id
      ae_tendsto := fun _ hj ↦ (Nat.not_lt_zero _ hj).elim }
    (fun m prev ↦ nextSubseqStep hconv hns m prev) k

private lemma buildSubseqTower_subseq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {t : ℕ → ℝ} {Zn : ℕ → Ω → ConvexFun} {Z : Ω → ConvexFun}
    (hconv : ∀ k : ℕ, MeasureTheory.TendstoInMeasure P (fun n ω ↦ Zn n ω (t k))
      Filter.atTop (fun ω ↦ Z ω (t k)))
    {ns : ℕ → ℕ} (hns : StrictMono ns) {k m : ℕ} (hkm : k ≤ m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (buildSubseqTower hconv hns m).seq = (buildSubseqTower hconv hns k).seq ∘ φ := by
  induction m, hkm using Nat.le_induction with
  | base => exact ⟨id, strictMono_id, rfl⟩
  | succ m _ ih =>
    obtain ⟨φ, hφ_mono, hφ_eq⟩ := ih
    obtain ⟨r, hr_mono, hr_eq⟩ :=
      nextSubseqStep_exists_comp hconv hns m (buildSubseqTower hconv hns m)
    refine ⟨φ ∘ r, hφ_mono.comp hr_mono, ?_⟩
    change (nextSubseqStep hconv hns m (buildSubseqTower hconv hns m)).seq =
      (buildSubseqTower hconv hns k).seq ∘ (φ ∘ r)
    rw [hr_eq, hφ_eq]
    rfl

private lemma exists_diag_subseq_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {t : ℕ → ℝ} {Zn : ℕ → Ω → ConvexFun} {Z : Ω → ConvexFun}
    (hconv : ∀ k : ℕ, MeasureTheory.TendstoInMeasure P (fun n ω ↦ Zn n ω (t k))
      Filter.atTop (fun ω ↦ Z ω (t k)))
    {ns : ℕ → ℕ} (hns : StrictMono ns) :
    ∃ δ : ℕ → ℕ, StrictMono δ ∧
      ∀ᵐ ω ∂P, ∀ k : ℕ,
        Filter.Tendsto (fun i ↦ Zn (ns (δ i)) ω (t k)) Filter.atTop (𝓝 (Z ω (t k))) := by
  let tower := buildSubseqTower hconv hns
  let δ : ℕ → ℕ := fun i ↦ (tower i).seq i
  have hδ_mono : StrictMono δ := by
    refine strictMono_nat_of_lt_succ fun i ↦ ?_
    obtain ⟨r, hr_mono, hr_eq⟩ := buildSubseqTower_subseq hconv hns (Nat.le_succ i)
    have hle : i + 1 ≤ r (i + 1) := hr_mono.id_le (i + 1)
    have hlt : (tower i).seq i < (tower i).seq (r (i + 1)) :=
      (tower i).strictMono (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hle)
    have heq : (tower (i + 1)).seq (i + 1) = (tower i).seq (r (i + 1)) :=
      congr_fun hr_eq (i + 1)
    exact hlt.trans_eq heq.symm
  have hae : ∀ k : ℕ, ∀ᵐ ω ∂P,
      Filter.Tendsto (fun i ↦ Zn (ns (δ i)) ω (t k)) Filter.atTop (𝓝 (Z ω (t k))) := by
    intro k
    filter_upwards [(tower (k + 1)).ae_tendsto k (Nat.lt_succ_self k)] with ω hω
    let idx : ℕ → ℕ := fun i ↦
      if hi : k + 1 ≤ i then (buildSubseqTower_subseq hconv hns hi).choose i else i
    have hidx_tendsto : Filter.Tendsto idx Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro b
      filter_upwards [Filter.eventually_ge_atTop (max (k + 1) b)] with i hi
      have hik : k + 1 ≤ i := (le_max_left _ _).trans hi
      have hib : b ≤ i := (le_max_right _ _).trans hi
      have hmono : StrictMono (buildSubseqTower_subseq hconv hns hik).choose :=
        (buildSubseqTower_subseq hconv hns hik).choose_spec.1
      simpa only [idx, hik, ↓reduceDIte] using hib.trans (hmono.id_le i)
    have hcomp := hω.comp hidx_tendsto
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (k + 1)] with i hik
    have heq := congr_fun (buildSubseqTower_subseq hconv hns hik).choose_spec.2 i
    dsimp only [Function.comp_def, idx, δ]
    rw [dite_eq_left hik]
    exact congr_arg (fun m ↦ Zn (ns m) ω (t k)) heq.symm
  exact ⟨δ, hδ_mono, ae_all_iff.2 hae⟩

private lemma tendstoInMeasure_of_dense_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {D : Set ℝ} (hD_count : D.Countable) (hD_dense : Dense D)
    {Zn : ℕ → Ω → ConvexFun} {Z : Ω → ConvexFun}
    (hconv : ∀ t ∈ D, MeasureTheory.TendstoInMeasure P (fun n ω ↦ Zn n ω t)
      Filter.atTop (fun ω ↦ Z ω t))
    {φn : ℕ → Ω → ℝ} {φ : Ω → ℝ} (hφn_meas : ∀ n : ℕ, Measurable (φn n))
    (hstep : ∀ᵐ ω ∂P,
      ∀ {m : ℕ → ℕ}, (∀ t ∈ D, Filter.Tendsto (fun i ↦ Zn (m i) ω t) Filter.atTop (𝓝 (Z ω t))) →
        Filter.Tendsto (fun i ↦ φn (m i) ω) Filter.atTop (𝓝 (φ ω))) :
    MeasureTheory.TendstoInMeasure P φn Filter.atTop φ := by
  obtain ⟨t, rfl⟩ := hD_count.exists_eq_range hD_dense.nonempty
  rw [MeasureTheory.exists_seq_tendstoInMeasure_atTop_iff fun n ↦ (hφn_meas n).aestronglyMeasurable]
  intro ns hns
  obtain ⟨δ, hδ_mono, hδ_ae⟩ :=
    exists_diag_subseq_ae_tendsto (fun k ↦ hconv (t k) (Set.mem_range_self k)) hns
  refine ⟨δ, hδ_mono, ?_⟩
  filter_upwards [hδ_ae, hstep] with ω hω hωstep
  refine hωstep ?_
  rintro _ ⟨k, rfl⟩
  exact hω k

/-- Convergence-in-probability argmin theorem for `smallestMin` (`σ`): if `Zn n` are convex
stochastic processes in `S`, `Z` is a convex stochastic process in `S^*` with an almost-surely
unique global minimizer (`Z ω ∈ S_u` `P`-a.s.), and `Zn n · t → Z · t` in measure for every `t` in
a countable dense subset `D ⊆ ℝ`, then `σ(Zn n) → σ(Z) = τ(Z)` in measure. -/
theorem tendstoInMeasure_smallestMin_of_dense {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {D : Set ℝ} (hD_count : D.Countable) (hD_dense : Dense D)
    {Zn : ℕ → Ω → ConvexFun} {Z : Ω → ConvexFun}
    (hZn : ∀ n : ℕ, IsConvexProcessIn smallestMinSet (Zn n))
    (hZ : IsConvexProcessIn compactMinSet Z) (hu : ∀ᵐ ω ∂P, Z ω ∈ uniqueMinSet)
    (hconv : ∀ t ∈ D, MeasureTheory.TendstoInMeasure P (fun n ω ↦ Zn n ω t)
      Filter.atTop (fun ω ↦ Z ω t)) :
    MeasureTheory.TendstoInMeasure P (fun n ω ↦ smallestMin ((hZn n).toSubtype ω))
      Filter.atTop (fun ω ↦ smallestMin (compactToSmallest (hZ.toSubtype ω))) ∧
      ((fun ω ↦ smallestMin (compactToSmallest (hZ.toSubtype ω))) =ᵐ[P]
        (fun ω ↦ largestMin (compactToLargest (hZ.toSubtype ω)))) := by
  refine ⟨tendstoInMeasure_of_dense_aux hD_count hD_dense hconv
    (fun n ↦ measurable_smallestMin_of_isConvexProcessIn (hZn n)) ?_,
    hu.mono fun ω hωu ↦
      (mem_uniqueMinSet_iff_smallestMin_eq_largestMin (hZ.toSubtype ω)).1 (by simpa using hωu)⟩
  filter_upwards [hu] with ω hωu m hm
  have hωu' : (compactToSmallest (hZ.toSubtype ω)).1 ∈ uniqueMinSet := by simpa using hωu
  refine tendsto_smallestMin_of_dense_tendsto_of_mem_uniqueMinSet hD_dense hωu' ?_
  intro t ht
  simpa using hm t ht

/-- Convergence-in-probability argmin theorem for `largestMin` (`τ`): if `Zn n` are convex
stochastic processes in `S'`, `Z` is a convex stochastic process in `S^*` with an almost-surely
unique global minimizer (`Z ω ∈ S_u` `P`-a.s.), and `Zn n · t → Z · t` in measure for every `t` in
a countable dense subset `D ⊆ ℝ`, then `τ(Zn n) → τ(Z) = σ(Z)` in measure. -/
theorem tendstoInMeasure_largestMin_of_dense {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {D : Set ℝ} (hD_count : D.Countable) (hD_dense : Dense D)
    {Zn : ℕ → Ω → ConvexFun} {Z : Ω → ConvexFun}
    (hZn : ∀ n : ℕ, IsConvexProcessIn largestMinSet (Zn n))
    (hZ : IsConvexProcessIn compactMinSet Z) (hu : ∀ᵐ ω ∂P, Z ω ∈ uniqueMinSet)
    (hconv : ∀ t ∈ D, MeasureTheory.TendstoInMeasure P (fun n ω ↦ Zn n ω t)
      Filter.atTop (fun ω ↦ Z ω t)) :
    MeasureTheory.TendstoInMeasure P (fun n ω ↦ largestMin ((hZn n).toSubtype ω))
      Filter.atTop (fun ω ↦ largestMin (compactToLargest (hZ.toSubtype ω))) ∧
      ((fun ω ↦ largestMin (compactToLargest (hZ.toSubtype ω))) =ᵐ[P]
        (fun ω ↦ smallestMin (compactToSmallest (hZ.toSubtype ω)))) := by
  refine ⟨tendstoInMeasure_of_dense_aux hD_count hD_dense hconv
    (fun n ↦ measurable_largestMin_of_isConvexProcessIn (hZn n)) ?_,
    hu.mono fun ω hωu ↦
      ((mem_uniqueMinSet_iff_smallestMin_eq_largestMin (hZ.toSubtype ω)).1
        (by simpa using hωu)).symm⟩
  filter_upwards [hu] with ω hωu m hm
  have hωu' : (compactToLargest (hZ.toSubtype ω)).1 ∈ uniqueMinSet := by simpa using hωu
  refine tendsto_largestMin_of_dense_tendsto_of_mem_uniqueMinSet hD_dense hωu' ?_
  intro t ht
  simpa using hm t ht

/-- Convergence-in-probability argmin theorem for measurable selections `ξ : S^* → ℝ`: if `Zn n`
and `Z` are convex stochastic processes in `S^*`, `Z ω ∈ S_u` `P`-a.s., and `Zn n · t → Z · t` in
measure on a countable dense subset `D ⊆ ℝ`, then `ξ(Zn n) → σ(Z) = τ(Z)` in measure. -/
theorem tendstoInMeasure_argminSelection_of_dense {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {D : Set ℝ} (hD_count : D.Countable) (hD_dense : Dense D)
    {ξ : compactMinSet → ℝ} (hξ : IsMeasurableArgminSelection ξ)
    {Zn : ℕ → Ω → ConvexFun} {Z : Ω → ConvexFun}
    (hZn : ∀ n : ℕ, IsConvexProcessIn compactMinSet (Zn n))
    (hZ : IsConvexProcessIn compactMinSet Z) (hu : ∀ᵐ ω ∂P, Z ω ∈ uniqueMinSet)
    (hconv : ∀ t ∈ D, MeasureTheory.TendstoInMeasure P (fun n ω ↦ Zn n ω t)
      Filter.atTop (fun ω ↦ Z ω t)) :
    MeasureTheory.TendstoInMeasure P (fun n ω ↦ ξ ((hZn n).toSubtype ω))
      Filter.atTop (fun ω ↦ smallestMin (compactToSmallest (hZ.toSubtype ω))) ∧
      ((fun ω ↦ smallestMin (compactToSmallest (hZ.toSubtype ω))) =ᵐ[P]
        (fun ω ↦ largestMin (compactToLargest (hZ.toSubtype ω)))) := by
  refine ⟨tendstoInMeasure_of_dense_aux hD_count hD_dense hconv
    (fun n ↦ measurable_argminSelection_of_isConvexProcessIn (hZn n) hξ) ?_,
    hu.mono fun ω hωu ↦
      (mem_uniqueMinSet_iff_smallestMin_eq_largestMin (hZ.toSubtype ω)).1 (by simpa using hωu)⟩
  filter_upwards [hu] with ω hωu m hm
  let fu : uniqueMinSet := ⟨Z ω, hωu⟩
  have hcs : compactToSmallest (hZ.toSubtype ω) = uniqueToSmallest fu :=
    Subtype.ext (by simp [fu])
  rw [hcs]
  refine tendsto_argminSelection_of_dense_tendsto_uniqueMinSet hD_dense hξ ?_
  intro t ht
  simpa [fu] using hm t ht

end ConvergenceInProbability

/-! ### Non-convex compact-open discontinuity witness and Gaussian process benchmarks -/

section Witnesses

/-- The quadratic continuous map `t ↦ t ^ 2` in `C(ℝ, ℝ)`, serving as the strictly convex limit
with unique global minimizer `0` in the compact-open non-convex escape counterexample. -/
def sqContinuousMap : C(ℝ, ℝ) := ⟨fun t ↦ t ^ 2, continuous_pow 2⟩

theorem sqContinuousMap_def : sqContinuousMap = ⟨fun t ↦ t ^ 2, continuous_pow 2⟩ := by rfl

@[simp, grind =]
theorem sqContinuousMap_apply (t : ℝ) : sqContinuousMap t = t ^ 2 := by rfl

/-- Unique global minimizer `{0}` of `sqContinuousMap`. -/
theorem argmin_sqContinuousMap : {t : ℝ | IsMinOn sqContinuousMap Set.univ t} = {0} := by
  ext t
  simp only [mem_ofPred_eq, isMinOn_univ_iff, sqContinuousMap_apply, mem_singleton_iff]
  refine ⟨fun h ↦ sq_eq_zero_iff.1 (le_antisymm (by simpa using h 0) (sq_nonneg t)), ?_⟩
  rintro rfl s
  simpa using sq_nonneg s

/-- Explicit sequence of non-convex continuous functions
`f_n(t) = t ^ 2 - 2 * max 0 (1 - |t + (n + 2)|) * ((t ^ 2) + 1)` in `C(ℝ, ℝ)` agreeing identically
with `t ^ 2` on `[-(n + 1), ∞)`, converging uniformly on every compact subset of `ℝ` to `t ^ 2`,
and attaining its unique global minimum at `-(n + 2) → -∞`. -/
def nonConvexEscapeSeq (n : ℕ) : C(ℝ, ℝ) where
  toFun t := t ^ 2 - 2 * max 0 (1 - |t + ((n : ℝ) + 2)|) * (t ^ 2 + 1)
  continuous_toFun :=
    (continuous_pow 2).sub
      ((continuous_const.mul
        (continuous_const.max
          (continuous_const.sub ((continuous_id.add continuous_const).abs)))).mul
        ((continuous_pow 2).add continuous_const))

theorem nonConvexEscapeSeq_def (n : ℕ) (t : ℝ) :
    nonConvexEscapeSeq n t = t ^ 2 - 2 * max 0 (1 - |t + ((n : ℝ) + 2)|) * (t ^ 2 + 1) := by rfl

@[simp, grind =]
theorem nonConvexEscapeSeq_apply (n : ℕ) (t : ℝ) :
    nonConvexEscapeSeq n t = t ^ 2 - 2 * max 0 (1 - |t + ((n : ℝ) + 2)|) * (t ^ 2 + 1) := by rfl

private lemma nonConvexEscapeSeq_eq_sq_of_ge (n : ℕ) {t : ℝ} (ht : -((n : ℝ) + 1) ≤ t) :
    nonConvexEscapeSeq n t = t ^ 2 := by
  rw [nonConvexEscapeSeq_apply]
  have habs : 1 ≤ |t + ((n : ℝ) + 2)| :=
    (show (1 : ℝ) ≤ t + ((n : ℝ) + 2) by linarith).trans (le_abs_self _)
  rw [max_eq_left (by linarith : 1 - |t + ((n : ℝ) + 2)| ≤ 0)]
  ring

/-- `nonConvexEscapeSeq n` converges to `sqContinuousMap` in the compact-open topology on
`C(ℝ, ℝ)` (equivalently, uniformly on every compact subset `K ⊆ ℝ`). -/
theorem tendsto_nonConvexEscapeSeq :
    Filter.Tendsto nonConvexEscapeSeq Filter.atTop (𝓝 sqContinuousMap) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt R
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Filter.eventually_ge_atTop N] with n hn t htK
  have ht_abs : |t| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR htK
  have hNR : R < (n : ℝ) := hN.trans_le (Nat.cast_le.2 hn)
  have ht_ge : -((n : ℝ) + 1) ≤ t := by
    rw [abs_le] at ht_abs
    linarith
  simp [nonConvexEscapeSeq_eq_sq_of_ge n ht_ge, hε]

/-- Each `nonConvexEscapeSeq n` has unique global minimizer `-((n : ℝ) + 2)`. -/
theorem argmin_nonConvexEscapeSeq (n : ℕ) :
    {t : ℝ | IsMinOn (nonConvexEscapeSeq n) Set.univ t} = {-((n : ℝ) + 2)} := by
  set c : ℝ := -((n : ℝ) + 2)
  have hc_neg : c ≤ -2 := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hval_c : nonConvexEscapeSeq n c = -(c ^ 2) - 2 := by
    rw [nonConvexEscapeSeq_apply]
    have hzero : c + ((n : ℝ) + 2) = 0 := by dsimp [c]; ring
    rw [hzero, abs_zero, sub_zero, max_eq_right zero_le_one]
    ring
  have hgt : ∀ s : ℝ, s ≠ c → nonConvexEscapeSeq n c < nonConvexEscapeSeq n s := by
    intro s hs
    rw [hval_c, nonConvexEscapeSeq_apply]
    by_cases habs : 1 ≤ |s - c|
    · have hmax : max (0 : ℝ) (1 - |s + ((n : ℝ) + 2)|) = 0 := by
        have heq : s + ((n : ℝ) + 2) = s - c := by dsimp [c]; ring
        rw [heq, max_eq_left_iff]
        linarith
      rw [hmax]
      nlinarith [sq_nonneg c, sq_nonneg s]
    · push Not at habs
      have heq_sc : s + ((n : ℝ) + 2) = s - c := by dsimp [c]; ring
      have hmax : max (0 : ℝ) (1 - |s + ((n : ℝ) + 2)|) = 1 - |s - c| := by
        rw [heq_sc]
        exact max_eq_right (by linarith)
      rw [hmax]
      have hsc_pos : 0 < |s - c| := abs_pos.2 (sub_ne_zero.2 hs)
      have hcs_le : s ^ 2 - c ^ 2 ≤ |s - c| * (-s - c) := by
        rcases lt_or_gt_of_ne hs with hlt | hgt_sc
        · have habs_eq : |s - c| = -(s - c) := abs_of_neg (sub_neg.2 hlt)
          rw [habs_eq]
          nlinarith
        · have habs_eq : |s - c| = s - c := abs_of_pos (sub_pos.2 hgt_sc)
          rw [habs_eq]
          nlinarith
      have hfactor : 0 < 2 * s ^ 2 + s + c + 2 := by
        have hsc1 : c - s < 1 := (abs_sub_lt_iff.1 habs).2
        have hsc2 : s - c < 1 := (abs_sub_lt_iff.1 habs).1
        have hs_neg : s < -1 := by linarith
        nlinarith [sq_nonneg (s + 1)]
      nlinarith
  ext t
  simp only [mem_ofPred_eq, isMinOn_univ_iff, mem_singleton_iff]
  refine ⟨fun ht ↦ ?_, fun htc s ↦ ?_⟩
  · by_contra hne
    exact (hgt t hne).not_ge (ht c)
  · subst htc
    rcases eq_or_ne s c with rfl | hne
    · exact le_rfl
    · exact (hgt s hne).le

/-- The unique global minimizers `-((n : ℝ) + 2)` of `nonConvexEscapeSeq n` diverge to `-∞` even
though `nonConvexEscapeSeq n → sqContinuousMap` uniformly on compacta. -/
theorem tendsto_smallestMin_nonConvexEscapeSeq_atBot :
    Filter.Tendsto (fun n : ℕ ↦ -((n : ℝ) + 2)) Filter.atTop Filter.atBot :=
  Filter.tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Gaussian shifted-quadratic convex stochastic process `ω ↦ sqSub ω` (`t ↦ (t - ω) ^ 2`) on
`(ℝ, gaussianReal 0 1)` with unique global minimizer `ω`. -/
def gaussianSqSubProcess (ω : ℝ) : ConvexFun := sqSub ω

theorem gaussianSqSubProcess_def (ω : ℝ) : gaussianSqSubProcess ω = sqSub ω := by rfl

@[simp, grind =]
theorem gaussianSqSubProcess_apply (ω t : ℝ) : gaussianSqSubProcess ω t = (t - ω) ^ 2 := by
  rw [gaussianSqSubProcess_def, sqSub_apply]

/-- Gaussian flat-bottom convex stochastic process `ω ↦ flatTube ω 1` (`t ↦ max 0 (|t - ω| - 1)`)
on `(ℝ, gaussianReal 0 1)` with non-unique compact minimum interval `[ω - 1, ω + 1]`. -/
def gaussianFlatTubeProcess (ω : ℝ) : ConvexFun := flatTube ω 1

theorem gaussianFlatTubeProcess_def (ω : ℝ) : gaussianFlatTubeProcess ω = flatTube ω 1 := by rfl

@[simp, grind =]
theorem gaussianFlatTubeProcess_apply (ω t : ℝ) :
    gaussianFlatTubeProcess ω t = max 0 (|t - ω| - 1) := by
  rw [gaussianFlatTubeProcess_def, flatTube_apply]

/-- Perturbed Gaussian quadratic sequence `ω ↦ sqSub (ω + (n + 1)⁻¹)`. -/
noncomputable def gaussianPerturbedSqSubSeq (n : ℕ) (ω : ℝ) : ConvexFun :=
  sqSub (ω + ((n : ℝ) + 1)⁻¹)

theorem gaussianPerturbedSqSubSeq_def (n : ℕ) (ω : ℝ) :
    gaussianPerturbedSqSubSeq n ω = sqSub (ω + ((n : ℝ) + 1)⁻¹) := by rfl

@[simp, grind =]
theorem gaussianPerturbedSqSubSeq_apply (n : ℕ) (ω t : ℝ) :
    gaussianPerturbedSqSubSeq n ω t = (t - (ω + ((n : ℝ) + 1)⁻¹)) ^ 2 := by
  rw [gaussianPerturbedSqSubSeq_def, sqSub_apply]

/-- Perturbed Gaussian non-unique convex sequence `ω ↦ flatTube (ω + (n + 1)⁻¹) 1`. -/
noncomputable def gaussianPerturbedFlatTubeSeq (n : ℕ) (ω : ℝ) : ConvexFun :=
  flatTube (ω + ((n : ℝ) + 1)⁻¹) 1

theorem gaussianPerturbedFlatTubeSeq_def (n : ℕ) (ω : ℝ) :
    gaussianPerturbedFlatTubeSeq n ω = flatTube (ω + ((n : ℝ) + 1)⁻¹) 1 := by rfl

@[simp, grind =]
theorem gaussianPerturbedFlatTubeSeq_apply (n : ℕ) (ω t : ℝ) :
    gaussianPerturbedFlatTubeSeq n ω t = max 0 (|t - (ω + ((n : ℝ) + 1)⁻¹)| - 1) := by
  rw [gaussianPerturbedFlatTubeSeq_def, flatTube_apply]

/-- `gaussianSqSubProcess` is a convex stochastic process in `S^*`. -/
theorem isConvexProcessIn_gaussianSqSub :
    IsConvexProcessIn compactMinSet gaussianSqSubProcess :=
  isConvexProcessIn_iff.2 ⟨isConvexProcess_iff.2 fun t ↦ by
    have hcont : Continuous (fun ω : ℝ ↦ (t - ω) ^ 2) :=
      (continuous_const.sub continuous_id).pow 2
    exact (hcont.congr fun ω ↦ (gaussianSqSubProcess_apply ω t).symm).measurable,
    fun ω ↦ by rw [gaussianSqSubProcess_def]; exact sqSub_mem_compactMinSet ω⟩

/-- `gaussianFlatTubeProcess` is a convex stochastic process in `S^*`. -/
theorem isConvexProcessIn_gaussianFlatTube :
    IsConvexProcessIn compactMinSet gaussianFlatTubeProcess :=
  isConvexProcessIn_iff.2 ⟨isConvexProcess_iff.2 fun t ↦ by
    have hcont : Continuous (fun ω : ℝ ↦ max 0 (|t - ω| - 1)) :=
      continuous_const.max (((continuous_const.sub continuous_id).abs).sub continuous_const)
    exact (hcont.congr fun ω ↦ (gaussianFlatTubeProcess_apply ω t).symm).measurable,
    fun ω ↦ by rw [gaussianFlatTubeProcess_def]; exact flatTube_mem_compactMinSet ω 1 zero_le_one⟩

/-- `gaussianPerturbedSqSubSeq n` is a convex stochastic process in `S^*` for every `n : ℕ`. -/
theorem isConvexProcessIn_gaussianPerturbedSqSub (n : ℕ) :
    IsConvexProcessIn compactMinSet (gaussianPerturbedSqSubSeq n) :=
  isConvexProcessIn_iff.2 ⟨isConvexProcess_iff.2 fun t ↦ by
    have hcont : Continuous (fun ω : ℝ ↦ (t - (ω + ((n : ℝ) + 1)⁻¹)) ^ 2) :=
      (continuous_const.sub (continuous_id.add continuous_const)).pow 2
    exact (hcont.congr fun ω ↦ (gaussianPerturbedSqSubSeq_apply n ω t).symm).measurable,
    fun ω ↦ by rw [gaussianPerturbedSqSubSeq_def]; exact sqSub_mem_compactMinSet _⟩

/-- `gaussianPerturbedFlatTubeSeq n` is a convex stochastic process in `S^*` for every `n : ℕ`. -/
theorem isConvexProcessIn_gaussianPerturbedFlatTube (n : ℕ) :
    IsConvexProcessIn compactMinSet (gaussianPerturbedFlatTubeSeq n) :=
  isConvexProcessIn_iff.2 ⟨isConvexProcess_iff.2 fun t ↦ by
    have hcont : Continuous (fun ω : ℝ ↦ max 0 (|t - (ω + ((n : ℝ) + 1)⁻¹)| - 1)) :=
      continuous_const.max
        (((continuous_const.sub (continuous_id.add continuous_const)).abs).sub continuous_const)
    exact (hcont.congr fun ω ↦ (gaussianPerturbedFlatTubeSeq_apply n ω t).symm).measurable,
    fun ω ↦ by
      rw [gaussianPerturbedFlatTubeSeq_def]
      exact flatTube_mem_compactMinSet _ 1 zero_le_one⟩

/-- Concrete non-vacuity benchmark on `(ℝ, ProbabilityTheory.gaussianReal 0 1)` jointly
inhabiting:
1. Fubini uniqueness characterization and differentiable corollary on `gaussianSqSubProcess`, plus
   positive Fubini expectation `2` on the non-unique `gaussianFlatTubeProcess`;
2. Almost-sure `liminf`/`limsup` bounds on `gaussianPerturbedFlatTubeSeq → gaussianFlatTubeProcess`
   (non-unique limit) and almost-sure convergence on `gaussianPerturbedSqSubSeq →
   gaussianSqSubProcess` (unique limit);
3. Convergence in probability of measurable argmin selections under `gaussianReal 0 1`. -/
theorem gaussian_almost_sure_and_in_measure_witness :
    let P := ProbabilityTheory.gaussianReal 0 1
    let hZ_sq := isConvexProcessIn_gaussianSqSub
    let hZ_ft := isConvexProcessIn_gaussianFlatTube
    let hZn_sq := isConvexProcessIn_gaussianPerturbedSqSub
    let hZn_ft := isConvexProcessIn_gaussianPerturbedFlatTube
    let D : Set ℝ := Set.range ((↑) : ℚ → ℝ)
    (∀ᵐ x : ℝ ∂MeasureTheory.volume, ∀ᵐ ω ∂P, deriv (gaussianSqSubProcess ω) x ≠ 0) ∧
      (∫⁻ x : ℝ, P {ω | x ∈ (gaussianFlatTubeProcess ω).argminSet} ∂MeasureTheory.volume = 2) ∧
      (∀ᵐ ω ∂P,
        (smallestMin (compactToSmallest (hZ_ft.toSubtype ω)) : EReal) ≤
          Filter.liminf (fun n ↦
            (smallestMin (compactToSmallest ((hZn_ft n).toSubtype ω)) : EReal)) Filter.atTop ∧
        Filter.limsup (fun n ↦
            (largestMin (compactToLargest ((hZn_ft n).toSubtype ω)) : EReal)) Filter.atTop ≤
          (largestMin (compactToLargest (hZ_ft.toSubtype ω)) : EReal)) ∧
      (∀ᵐ ω ∂P,
        Filter.Tendsto (fun n ↦ smallestMin (compactToSmallest ((hZn_sq n).toSubtype ω)))
          Filter.atTop (𝓝 (smallestMin (compactToSmallest (hZ_sq.toSubtype ω))))) ∧
      MeasureTheory.TendstoInMeasure P
        (fun n ω ↦ (smallestMin (compactToSmallest ((hZn_sq n).toSubtype ω)) +
          largestMin (compactToLargest ((hZn_sq n).toSubtype ω))) / 2)
        Filter.atTop
        (fun ω ↦ smallestMin (compactToSmallest (hZ_sq.toSubtype ω))) ∧
      D.Countable ∧ Dense D := by
  intro P hZ_sq hZ_ft hZn_sq hZn_ft D
  have hD_count : D.Countable := Set.countable_range _
  have hD_dense : Dense D := Rat.denseRange_cast
  have hu_sq : ∀ᵐ ω ∂P, gaussianSqSubProcess ω ∈ uniqueMinSet :=
    Eventually.of_forall fun ω ↦ by rw [gaussianSqSubProcess_def]; exact sqSub_mem_uniqueMinSet ω
  have hdiff_sq : ∀ ω : ℝ, Differentiable ℝ (gaussianSqSubProcess ω) := fun ω ↦ by
    have hfun : ⇑(gaussianSqSubProcess ω) = fun t : ℝ ↦ (t - ω) ^ 2 :=
      funext (gaussianSqSubProcess_apply ω)
    rw [hfun]
    exact (differentiable_id.sub_const ω).pow 2
  have hae_eq_sq : (fun ω ↦ smallestMin (compactToSmallest (hZ_sq.toSubtype ω))) =ᵐ[P]
      (fun ω ↦ largestMin (compactToLargest (hZ_sq.toSubtype ω))) :=
    hu_sq.mono fun ω hω ↦
      (mem_uniqueMinSet_iff_smallestMin_eq_largestMin (hZ_sq.toSubtype ω)).1 (by simpa using hω)
  have hderiv_ne :
      ∀ᵐ x : ℝ ∂MeasureTheory.volume, ∀ᵐ ω ∂P, deriv (gaussianSqSubProcess ω) x ≠ 0 :=
    (smallestMin_ae_eq_largestMin_iff_ae_volume_deriv_ne_zero_of_forall hZ_sq hdiff_sq).1 hae_eq_sq
  have hft_int :
      ∫⁻ x : ℝ, P {ω | x ∈ (gaussianFlatTubeProcess ω).argminSet} ∂MeasureTheory.volume = 2 := by
    rw [← lintegral_largestMin_sub_smallestMin_eq hZ_ft]
    have hval : ∀ ω : ℝ,
        largestMin (compactToLargest (hZ_ft.toSubtype ω)) -
          smallestMin (compactToSmallest (hZ_ft.toSubtype ω)) = 2 := by
      intro ω
      have hcs : compactToSmallest (hZ_ft.toSubtype ω) =
          ⟨flatTube ω 1, flatTube_mem_smallestMinSet ω 1 zero_le_one⟩ :=
        Subtype.ext (by simp [gaussianFlatTubeProcess_def])
      have hcl : compactToLargest (hZ_ft.toSubtype ω) =
          ⟨flatTube ω 1, flatTube_mem_largestMinSet ω 1 zero_le_one⟩ :=
        Subtype.ext (by simp [gaussianFlatTubeProcess_def])
      rw [hcs, hcl, smallestMin_flatTube ω 1 zero_le_one, largestMin_flatTube ω 1 zero_le_one]
      ring
    simp_rw [hval]
    simp
  have hinv_zero : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [one_div] using h1
  have hconv_ft : ∀ t ∈ D, ∀ᵐ ω ∂P,
      Filter.Tendsto (fun n ↦ gaussianPerturbedFlatTubeSeq n ω t) Filter.atTop
        (𝓝 (gaussianFlatTubeProcess ω t)) := by
    intro t _
    refine Eventually.of_forall fun ω ↦ ?_
    simp only [gaussianPerturbedFlatTubeSeq_apply, gaussianFlatTubeProcess_apply]
    have hshift : Filter.Tendsto (fun n : ℕ ↦ ω + ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 (ω + 0)) :=
      tendsto_const_nhds.add hinv_zero
    rw [add_zero] at hshift
    exact tendsto_const_nhds.max (((tendsto_const_nhds.sub hshift).abs).sub tendsto_const_nhds)
  have hconv_sq : ∀ t ∈ D, ∀ᵐ ω ∂P,
      Filter.Tendsto (fun n ↦ gaussianPerturbedSqSubSeq n ω t) Filter.atTop
        (𝓝 (gaussianSqSubProcess ω t)) := by
    intro t _
    refine Eventually.of_forall fun ω ↦ ?_
    simp only [gaussianPerturbedSqSubSeq_apply, gaussianSqSubProcess_apply]
    have hshift : Filter.Tendsto (fun n : ℕ ↦ ω + ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 (ω + 0)) :=
      tendsto_const_nhds.add hinv_zero
    rw [add_zero] at hshift
    exact (tendsto_const_nhds.sub hshift).pow 2
  have hconv_sq_prob : ∀ t ∈ D,
      MeasureTheory.TendstoInMeasure P (fun n ω ↦ gaussianPerturbedSqSubSeq n ω t)
        Filter.atTop (fun ω ↦ gaussianSqSubProcess ω t) := fun t ht ↦
    MeasureTheory.tendstoInMeasure_of_tendsto_ae
      (fun n ↦
        (isConvexProcess_iff.1 (isConvexProcessIn_iff.1 (hZn_sq n)).1 t).aestronglyMeasurable)
      (hconv_sq t ht)
  have hft_bounds :=
    (ae_liminf_and_limsup_argminSelection_of_dense_tendsto hD_count hD_dense
      isMeasurableArgminSelection_smallestMin hZn_ft hZ_ft hconv_ft).and
    (ae_liminf_and_limsup_argminSelection_of_dense_tendsto hD_count hD_dense
      isMeasurableArgminSelection_largestMin hZn_ft hZ_ft hconv_ft)
  refine ⟨hderiv_ne, hft_int, hft_bounds.mono fun _ h ↦ ⟨h.1.1, h.2.2⟩,
    ae_tendsto_smallestMin_of_dense_tendsto hD_count hD_dense hZn_sq hZ_sq hu_sq hconv_sq,
    (tendstoInMeasure_argminSelection_of_dense hD_count hD_dense
      isMeasurableArgminSelection_midpoint hZn_sq hZ_sq hu_sq hconv_sq_prob).1,
    hD_count, hD_dense⟩

end Witnesses

end ConvexFun

end Papers.arxiv_2306_08358
