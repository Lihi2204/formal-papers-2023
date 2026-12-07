module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietmar Ferger, "On semi-continuity and
   continuity of the smallest and largest minimizing point of real convex functions with
   applications in probability and statistics", arXiv:2306.08358 (v2),
   https://arxiv.org/abs/2306.08358v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2306_08358.AlmostSureArgmin

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Distributional Convergence in Topological Spaces, Functional Limits, and Argmin Theorems

This module develops Topsøe and Gänssler–Stute convergence in distribution for nets of random
variables in general topological spaces, order-topological distributional convergence on `ℝ`, the
functional limit theorem for convex stochastic processes from finite-dimensional distributions on a
countable dense set, and distributional argmin theorems with and without minimizer uniqueness:

1. **Topsøe / Gänssler–Stute distributional convergence (`TendstoInDist`)**: open-set `liminf`
   convergence of Borel-measurable random variables along arbitrary filters `l : Filter I`,
   closed-set `limsup` equivalence, equivalence with `MeasureTheory.TendstoInDistribution` on
   pseudo-emetrizable Borel spaces along countably generated filters, the topological Continuous
   Mapping Theorem under outer-measure-zero discontinuity locus, and the Subspace Lemma.
2. **Distributional convergence in `(ℝ, 𝒪_>)`, `(ℝ, 𝒪_<)`, and `(ℝ, 𝒪_n)`**: right-ray and
   left-ray characterizations, CDF continuity-point convergence, coincidence of joint `(𝒪_>, 𝒪_<)`
   distributional convergence with Euclidean `(ℝ, 𝒪_n)` distributional convergence along arbitrary
   filters, counterexamples to unconstrained disjunctive monotonicity, repaired joint and one-sided
   almost-sure monotonicity laws, and non-uniqueness of order-topological distributional limits.
3. **Functional limit theorem for convex stochastic processes (`ConvexFun.TendstoFidiOn`)**:
   convergence in distribution on `(ℕ → ℝ)` from finite-dimensional distributions along arbitrary
   filters via cylinder `π`-systems, and equivalence of distributional convergence in `ConvexFun`
   with finite-dimensional convergence on any countable dense subset `D ⊆ ℝ`.
4. **Distributional argmin theorems and uniqueness comparisons**: distributional convergence of
   `σ(Z_α)`, `τ(Z_α)`, and measurable argmin selections `ξ(Z_α)` in `(ℝ, 𝒪_>)`, `(ℝ, 𝒪_<)`, and
   `(ℝ, 𝒪_n)`, equivalence of `Z ∈ S_u` a.s. and `σ(Z) =ᵈ τ(Z)` under integrability, and Gaussian
   stochastic-process non-vacuity benchmarks.

## Main declarations

* `TendstoInDist`, `tendstoInDist_iff_forall_isClosed_limsup_le`,
  `tendstoInDist_iff_tendstoInDistribution`, `TendstoInDist.comp_of_null_discontinuous`,
  `TendstoInDist.comp_of_continuous`, `borel_subtype_eq_comap`, `measurable_borel_subtype_iff`,
  `tendstoInDist_subtype_iff`.
* `tendstoInDist_toUpper_iff`, `tendstoInDist_toLower_iff`,
  `tendsto_measure_Iic_of_tendstoInDist_toUpper_and_toLower`,
  `tendstoInDist_toUpper_and_toLower_iff`,
  `exists_not_tendstoInDist_toUpper_of_or_disjunction`,
  `exists_not_tendstoInDist_toLower_of_or_disjunction`,
  `TendstoInDist.mono_toUpper`, `TendstoInDist.mono_toUpper_seq`,
  `TendstoInDist.mono_toUpper_limit`, `TendstoInDist.mono_toLower`,
  `TendstoInDist.mono_toLower_seq`, `TendstoInDist.mono_toLower_limit`,
  `tendstoInDist_toUpper_sub_one`, `tendstoInDist_toLower_add_one`.
* `tendstoInDist_pi_nat_of_fidi`, `ConvexFun.TendstoFidiOn`,
  `ConvexFun.tendstoInDist_iff_tendstoFidiOn`.
* `ConvexFun.measurableSet_mem_uniqueMinSet_of_isConvexProcessIn`,
  `ConvexFun.tendstoInDist_toUpper_smallestMin_of_fidi`,
  `ConvexFun.tendstoInDist_smallestMin_of_fidi_of_compactMinSet`,
  `ConvexFun.tendstoInDist_smallestMin_of_fidi`,
  `ConvexFun.tendstoInDist_toLower_largestMin_of_fidi`,
  `ConvexFun.tendstoInDist_largestMin_of_fidi_of_compactMinSet`,
  `ConvexFun.tendstoInDist_largestMin_of_fidi`,
  `ConvexFun.tendstoInDist_toUpper_and_toLower_argminSelection_of_fidi`,
  `ConvexFun.tendstoInDist_argminSelection_of_fidi_of_map_eq`,
  `ConvexFun.tendstoInDist_argminSelection_of_fidi_of_identDistrib`.
* `ConvexFun.ae_mem_uniqueMinSet_iff_smallestMin_ae_eq_largestMin`,
  `ConvexFun.map_smallestMin_eq_map_largestMin_of_ae_mem_uniqueMinSet`,
  `ConvexFun.ae_mem_uniqueMinSet_of_map_smallestMin_eq_of_integrable`,
  `ConvexFun.gaussian_distributional_argmin_witness`.

## Source correspondence

* Section 3, Topsøe / Gänssler–Stute distributional convergence (eqs. `\label{open}`, lines
  605–618): `TendstoInDist`, `tendstoInDist_iff_forall_isClosed_limsup_le`,
  `tendstoInDist_iff_tendstoInDistribution`.
* Section 3, Continuous Mapping Theorem (lines 623–628):
  `TendstoInDist.comp_of_null_discontinuous`, `TendstoInDist.comp_of_continuous`.
* Section 3, Subspace-lemma (lines 631–636): `borel_subtype_eq_comap`,
  `measurable_borel_subtype_iff`, `tendstoInDist_subtype_iff`.
* Section 3, Example `\label{disordertop}` (eqs. `\label{left}`, Properties 1–2, lines 642–670):
  `tendstoInDist_toUpper_iff`,
  `tendstoInDist_toLower_iff`, `tendsto_measure_Iic_of_tendstoInDist_toUpper_and_toLower`,
  `tendstoInDist_toUpper_and_toLower_iff`,
  `exists_not_tendstoInDist_toUpper_of_or_disjunction`,
  `exists_not_tendstoInDist_toLower_of_or_disjunction`,
  `TendstoInDist.mono_toUpper`, `TendstoInDist.mono_toUpper_seq`,
  `TendstoInDist.mono_toUpper_limit`, `TendstoInDist.mono_toLower`,
  `TendstoInDist.mono_toLower_seq`, `TendstoInDist.mono_toLower_limit`,
  `tendstoInDist_toUpper_sub_one`, `tendstoInDist_toLower_add_one`.
* Section 3, Proposition `\label{fidis}` (eqs. `\label{convinC}`,
  lines 676–697): `tendstoInDist_pi_nat_of_fidi`, `ConvexFun.TendstoFidiOn`,
  `ConvexFun.tendstoInDist_iff_tendstoFidiOn`.
* Section 3, Theorem `\label{notunique}` (eq. `\label{convinS}`, lines 702–737):
  `ConvexFun.measurableSet_mem_uniqueMinSet_of_isConvexProcessIn`,
  `ConvexFun.tendstoInDist_toUpper_smallestMin_of_fidi`,
  `ConvexFun.tendstoInDist_smallestMin_of_fidi_of_compactMinSet`,
  `ConvexFun.tendstoInDist_smallestMin_of_fidi`,
  `ConvexFun.tendstoInDist_toLower_largestMin_of_fidi`,
  `ConvexFun.tendstoInDist_largestMin_of_fidi_of_compactMinSet`,
  `ConvexFun.tendstoInDist_largestMin_of_fidi`,
  `ConvexFun.tendstoInDist_toUpper_and_toLower_argminSelection_of_fidi`,
  `ConvexFun.tendstoInDist_argminSelection_of_fidi_of_map_eq`,
  `ConvexFun.tendstoInDist_argminSelection_of_fidi_of_identDistrib`.
* Section 3, uniqueness comparison remarks (lines 740–744):
  `ConvexFun.ae_mem_uniqueMinSet_iff_smallestMin_ae_eq_largestMin`,
  `ConvexFun.map_smallestMin_eq_map_largestMin_of_ae_mem_uniqueMinSet`,
  `ConvexFun.ae_mem_uniqueMinSet_of_map_smallestMin_eq_of_integrable`.

## Formalization Notes

* **Section 3, Example `\label{disordertop}`, Properties 1 and 2 (`arXiv:2306.08358v2`,
  lines 665–669)**: Properties 1 and 2 write "If $Z_\alpha \le Z_\alpha^*$ a.s. for all
  $\alpha \ge \alpha_0 \in I$ or if $Z \ge Z^*$ a.s., then $Z_\alpha \xrightarrow{\mathcal{D}} Z$
  in $(\mathbb{R}, \mathcal{O}_>)$ entails $Z_\alpha^* \xrightarrow{\mathcal{D}} Z^*$ in
  $(\mathbb{R}, \mathcal{O}_>)$" (and dually for $(\mathbb{R}, \mathcal{O}_<)$), using "or" as
  informal shorthand for the two separate single-sided specializations $Z^* = Z$ (used in Theorem
  `\label{notunique}`(3), line 735) and $Z_\alpha^* = Z_\alpha$ (motivating line 669 on
  non-uniqueness of limits). Read literally with all four families unconstrained, the disjunction
  fails (`exists_not_tendstoInDist_toUpper_of_or_disjunction`,
  `exists_not_tendstoInDist_toLower_of_or_disjunction`). We formalize both counterexamples together
  with the joint comparison theorems (`TendstoInDist.mono_toUpper`, `TendstoInDist.mono_toLower`)
  and both single-sided specializations (`mono_toUpper_seq`, `mono_toUpper_limit`,
  `mono_toLower_seq`, `mono_toLower_limit`).
-/

public section

open Filter Set MeasureTheory
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2306_08358

open Topology

/-! ### Topsøe / Gänssler–Stute distributional convergence in topological spaces -/

section TopsoeConvergence

/-- Convergence in distribution in the sense of Topsøe and Gänssler–Stute for a family
`Zα : I → Ω → X` of `(𝒜, borel X)`-measurable random variables along a filter `l : Filter I` to a
`(𝒜, borel X)`-measurable random variable `Z : Ω → X` in a topological space `X`:
`P (Z ⁻¹' U) ≤ Filter.liminf (fun α ↦ P (Zα α ⁻¹' U)) l` for every open set `U ⊆ X`. -/
def TendstoInDist {Ω I X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    (P : Measure Ω) (Zα : I → Ω → X) (l : Filter I) (Z : Ω → X) : Prop :=
  (∀ α : I, Measurable[_, borel X] (Zα α)) ∧ Measurable[_, borel X] Z ∧
    ∀ U : Set X, IsOpen U → P (Z ⁻¹' U) ≤ Filter.liminf (fun α ↦ P (Zα α ⁻¹' U)) l

theorem tendstoInDist_def {Ω I X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    (P : Measure Ω) (Zα : I → Ω → X) (l : Filter I) (Z : Ω → X) :
    TendstoInDist P Zα l Z =
      ((∀ α : I, Measurable[_, borel X] (Zα α)) ∧ Measurable[_, borel X] Z ∧
        ∀ U : Set X, IsOpen U → P (Z ⁻¹' U) ≤ Filter.liminf (fun α ↦ P (Zα α ⁻¹' U)) l) := by
  rfl

@[simp, grind =]
theorem tendstoInDist_iff {Ω I X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    {P : Measure Ω} {Zα : I → Ω → X} {l : Filter I} {Z : Ω → X} :
    TendstoInDist P Zα l Z ↔
      (∀ α : I, Measurable[_, borel X] (Zα α)) ∧ Measurable[_, borel X] Z ∧
        ∀ U : Set X, IsOpen U → P (Z ⁻¹' U) ≤ Filter.liminf (fun α ↦ P (Zα α ⁻¹' U)) l :=
  Iff.rfl

/-- Every random variable `Zα α` in a `TendstoInDist` family is `(𝒜, borel X)`-measurable. -/
theorem TendstoInDist.measurable_seq {Ω I X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    {P : Measure Ω} {Zα : I → Ω → X} {l : Filter I} {Z : Ω → X}
    (h : TendstoInDist P Zα l Z) (α : I) :
    Measurable[_, borel X] (Zα α) :=
  h.1 α

/-- The limit random variable `Z` in `TendstoInDist` is `(𝒜, borel X)`-measurable. -/
theorem TendstoInDist.measurable_limit {Ω I X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    {P : Measure Ω} {Zα : I → Ω → X} {l : Filter I} {Z : Ω → X}
    (h : TendstoInDist P Zα l Z) :
    Measurable[_, borel X] Z :=
  h.2.1

/-- Open-set `liminf` inequality for `TendstoInDist`. -/
theorem TendstoInDist.le_liminf_of_isOpen {Ω I X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    {P : Measure Ω} {Zα : I → Ω → X} {l : Filter I} {Z : Ω → X}
    (h : TendstoInDist P Zα l Z) {U : Set X} (hU : IsOpen U) :
    P (Z ⁻¹' U) ≤ Filter.liminf (fun α ↦ P (Zα α ⁻¹' U)) l :=
  h.2.2 U hU

/-- Closed-set `limsup` characterization of `TendstoInDist` on a probability space:
`Zα →ᵈ Z` in `X` iff all `Zα α` and `Z` are `(𝒜, borel X)`-measurable and
`Filter.limsup (fun α ↦ P (Zα α ⁻¹' F)) l ≤ P (Z ⁻¹' F)` for every closed set `F ⊆ X`. -/
theorem tendstoInDist_iff_forall_isClosed_limsup_le {Ω I X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {Zα : I → Ω → X} {l : Filter I}
    {Z : Ω → X} :
    TendstoInDist P Zα l Z ↔
      (∀ α : I, Measurable[_, borel X] (Zα α)) ∧ Measurable[_, borel X] Z ∧
        ∀ F : Set X, IsClosed F → Filter.limsup (fun α ↦ P (Zα α ⁻¹' F)) l ≤ P (Z ⁻¹' F) := by
  let mX : MeasurableSpace X := borel X
  refine and_congr_right fun hZα ↦ and_congr_right fun hZ ↦ ?_
  let μ : @Measure X mX := @Measure.map Ω X _ mX Z P
  let μs : I → @Measure X mX := fun α ↦ @Measure.map Ω X _ mX (Zα α) P
  have hprob_μ : @IsProbabilityMeasure X mX μ :=
    (@Measure.isProbabilityMeasure_map_iff Ω X _ mX P Z
      (@Measurable.aemeasurable Ω X _ mX Z P hZ)).2 inferInstance
  have hprob_μs : ∀ α : I, @IsProbabilityMeasure X mX (μs α) := fun α ↦
    (@Measure.isProbabilityMeasure_map_iff Ω X _ mX P (Zα α)
      (@Measurable.aemeasurable Ω X _ mX (Zα α) P (hZα α))).2 inferInstance
  have hiff := @MeasureTheory.limsup_measure_closed_le_iff_liminf_measure_open_ge X mX _ ⟨le_rfl⟩ I
    l μ μs hprob_μ hprob_μs
  have hopen_eq : (∀ G : Set X, IsOpen G → μ G ≤ Filter.liminf (fun α ↦ μs α G) l) ↔
      ∀ U : Set X, IsOpen U → P (Z ⁻¹' U) ≤ Filter.liminf (fun α ↦ P (Zα α ⁻¹' U)) l := by
    refine forall₂_congr fun U hU ↦ ?_
    have hUm : @MeasurableSet X mX U := MeasurableSpace.measurableSet_generateFrom hU
    have hZ_eq : μ U = P (Z ⁻¹' U) := @Measure.map_apply Ω X _ mX P Z hZ U hUm
    have hZα_eq : Filter.liminf (fun α ↦ μs α U) l =
        Filter.liminf (fun α ↦ P (Zα α ⁻¹' U)) l :=
      congr_arg (fun g ↦ Filter.liminf g l)
        (funext fun α ↦ @Measure.map_apply Ω X _ mX P (Zα α) (hZα α) U hUm)
    rw [hZ_eq, hZα_eq]
  have hclosed_eq : (∀ F : Set X, IsClosed F → Filter.limsup (fun α ↦ μs α F) l ≤ μ F) ↔
      ∀ F : Set X, IsClosed F → Filter.limsup (fun α ↦ P (Zα α ⁻¹' F)) l ≤ P (Z ⁻¹' F) := by
    refine forall₂_congr fun F hF ↦ ?_
    have hFm : @MeasurableSet X mX F :=
      @MeasurableSet.of_compl X F mX (MeasurableSpace.measurableSet_generateFrom hF.isOpen_compl)
    have hZ_eq : μ F = P (Z ⁻¹' F) := @Measure.map_apply Ω X _ mX P Z hZ F hFm
    have hZα_eq : Filter.limsup (fun α ↦ μs α F) l =
        Filter.limsup (fun α ↦ P (Zα α ⁻¹' F)) l :=
      congr_arg (fun g ↦ Filter.limsup g l)
        (funext fun α ↦ @Measure.map_apply Ω X _ mX P (Zα α) (hZα α) F hFm)
    rw [hZ_eq, hZα_eq]
  exact hopen_eq.symm.trans (hiff.symm.trans hclosed_eq)

/-- Closed-set `limsup` inequality for `TendstoInDist` on a probability space. -/
theorem TendstoInDist.limsup_le_of_isClosed {Ω I X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {Zα : I → Ω → X} {l : Filter I}
    {Z : Ω → X} (h : TendstoInDist P Zα l Z) {F : Set X} (hF : IsClosed F) :
    Filter.limsup (fun α ↦ P (Zα α ⁻¹' F)) l ≤ P (Z ⁻¹' F) :=
  (tendstoInDist_iff_forall_isClosed_limsup_le.1 h).2.2 F hF

private lemma ofNNReal_liminf_probabilityMeasure {I X : Type*} [MeasurableSpace X]
    {l : Filter I} [l.NeBot] (μ : I → ProbabilityMeasure X) (G : Set X) :
    ENNReal.ofNNReal (Filter.liminf (fun α ↦ μ α G) l) =
      Filter.liminf (ENNReal.ofNNReal ∘ fun α ↦ μ α G) l :=
  Monotone.map_liminf_of_continuousAt (F := l) ENNReal.coe_mono (μ · G) (by fun_prop)
    (isCoboundedUnder_ge_of_le l (x := 1) fun _ ↦ ProbabilityMeasure.apply_le_one _ _)
    (isBoundedUnder_of ⟨0, fun _ ↦ zero_le⟩)

/-- On a pseudo-emetrizable Borel space `X` along a countably generated filter `l`, Topsøe
convergence `TendstoInDist P Zα l Z` for measurable `Zα α` and `Z` coincides with Mathlib's
`MeasureTheory.TendstoInDistribution Zα l Z (fun _ ↦ P) P`. -/
theorem tendstoInDist_iff_tendstoInDistribution {Ω I X : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace X] [MeasurableSpace X] [BorelSpace X] {P : Measure Ω}
    [IsProbabilityMeasure P] {Zα : I → Ω → X} {l : Filter I} [l.IsCountablyGenerated] {Z : Ω → X}
    (hZα : ∀ α : I, Measurable (Zα α)) (hZ : Measurable Z) :
    TendstoInDist P Zα l Z ↔
      MeasureTheory.TendstoInDistribution Zα l Z (fun _ ↦ P) P := by
  have hZα_borel : ∀ α : I, Measurable[_, borel X] (Zα α) := fun α ↦
    BorelSpace.measurable_eq (α := X) ▸ hZα α
  have hZ_borel : Measurable[_, borel X] Z :=
    BorelSpace.measurable_eq (α := X) ▸ hZ
  let μ : ProbabilityMeasure X :=
    ⟨P.map Z, (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance⟩
  let μs : I → ProbabilityMeasure X := fun α ↦
    ⟨P.map (Zα α), (Measure.isProbabilityMeasure_map_iff (hZα α).aemeasurable).2 inferInstance⟩
  constructor
  · intro h
    refine ⟨fun α ↦ (hZα α).aemeasurable, hZ.aemeasurable, ?_⟩
    refine MeasureTheory.tendsto_of_forall_isOpen_le_liminf' (μ := μ) (μs := μs) fun G hG ↦ ?_
    simpa [μ, μs, Measure.map_apply hZ hG.measurableSet,
      Measure.map_apply (hZα _) hG.measurableSet] using h.le_liminf_of_isOpen hG
  · intro h
    refine ⟨hZα_borel, hZ_borel, fun G hG ↦ ?_⟩
    have hlim := MeasureTheory.ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hG
    simpa only [ProbabilityMeasure.coe_mk, Measure.map_apply hZ hG.measurableSet,
      Measure.map_apply (hZα _) hG.measurableSet] using hlim

/-- Topological Continuous Mapping Theorem (Gänssler–Stute): if `g : X → E` is
`(borel X, borel E)`-measurable and `Z` lands in the discontinuity set
`{x : X | ¬ ContinuousAt g x}` with outer measure `0`, then `Zα →ᵈ Z` in `X` entails
`g ∘ Zα →ᵈ g ∘ Z` in `E`. -/
theorem TendstoInDist.comp_of_null_discontinuous {Ω I X E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [TopologicalSpace E] {P : Measure Ω} {Zα : I → Ω → X} {l : Filter I}
    {Z : Ω → X} (h : TendstoInDist P Zα l Z) {g : X → E} (hg : Measurable[borel X, borel E] g)
    (hdisc : P.toOuterMeasure (Z ⁻¹' {x : X | ¬ ContinuousAt g x}) = 0) :
    TendstoInDist P (fun α ω ↦ g (Zα α ω)) l (fun ω ↦ g (Z ω)) := by
  refine ⟨fun α ↦ hg.comp (h.measurable_seq α), hg.comp h.measurable_limit, fun G hG ↦ ?_⟩
  let O : Set X := interior (g ⁻¹' G)
  have hsub : g ⁻¹' G ⊆ O ∪ {x : X | ¬ ContinuousAt g x} := fun x hx ↦ by
    by_cases hcont : ContinuousAt g x
    · exact Or.inl (mem_interior_iff_mem_nhds.2 (hcont.preimage_mem_nhds (hG.mem_nhds hx)))
    · exact Or.inr hcont
  have hZ_le : P ((g ∘ Z) ⁻¹' G) ≤ P (Z ⁻¹' O) := by
    have hpre : (g ∘ Z) ⁻¹' G ⊆ Z ⁻¹' O ∪ Z ⁻¹' {x : X | ¬ ContinuousAt g x} := fun _ hω ↦
      hsub hω
    have h0 : P (Z ⁻¹' {x : X | ¬ ContinuousAt g x}) = 0 := hdisc
    calc P ((g ∘ Z) ⁻¹' G)
        ≤ P (Z ⁻¹' O ∪ Z ⁻¹' {x : X | ¬ ContinuousAt g x}) := measure_mono hpre
      _ ≤ P (Z ⁻¹' O) + P (Z ⁻¹' {x : X | ¬ ContinuousAt g x}) := measure_union_le _ _
      _ = P (Z ⁻¹' O) := by rw [h0, add_zero]
  refine hZ_le.trans ((h.le_liminf_of_isOpen isOpen_interior).trans ?_)
  exact Filter.liminf_le_liminf (Eventually.of_forall fun _ ↦
    measure_mono (preimage_mono interior_subset))

/-- Continuous Mapping Theorem for continuous maps `g : X → E` in general topological spaces. -/
theorem TendstoInDist.comp_of_continuous {Ω I X E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [TopologicalSpace E] {P : Measure Ω} {Zα : I → Ω → X} {l : Filter I}
    {Z : Ω → X} (h : TendstoInDist P Zα l Z) {g : X → E} (hg : Continuous g) :
    TendstoInDist P (fun α ω ↦ g (Zα α ω)) l (fun ω ↦ g (Z ω)) := by
  have hg_meas : Measurable[borel X, borel E] g :=
    @Continuous.borel_measurable X E _ _ g hg
  have hempty : Z ⁻¹' {x : X | ¬ ContinuousAt g x} = ∅ := by
    ext ω
    simp [hg.continuousAt]
  refine h.comp_of_null_discontinuous hg_meas ?_
  change P (Z ⁻¹' {x : X | ¬ ContinuousAt g x}) = 0
  rw [hempty, measure_empty]

/-- For any subset `Y : Set X` with the subspace topology, `borel Y` equals the pullback of
`borel X` along `Subtype.val : Y → X`. -/
theorem borel_subtype_eq_comap {X : Type*} [TopologicalSpace X] (Y : Set X) :
    borel Y = MeasurableSpace.comap (Subtype.val : Y → X) (borel X) :=
  borel_comap

/-- A `Y`-valued map `Z : Ω → Y` is `(𝒜, borel Y)`-measurable if and only if `(fun ω ↦ (Z ω : X))`
is `(𝒜, borel X)`-measurable. -/
theorem measurable_borel_subtype_iff {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    {Y : Set X} {Z : Ω → Y} :
    Measurable[_, borel Y] Z ↔ Measurable[_, borel X] (fun ω ↦ (Z ω : X)) := by
  let mX : MeasurableSpace X := borel X
  rw [borel_subtype_eq_comap]
  change @Measurable Ω Y _ (MeasurableSpace.comap Subtype.val mX) Z ↔
    @Measurable Ω X _ mX (Subtype.val ∘ Z)
  rw [@measurable_iff_comap_le Ω Y _ (MeasurableSpace.comap Subtype.val mX) Z,
    @measurable_iff_comap_le Ω X _ mX (Subtype.val ∘ Z), MeasurableSpace.comap_comp]

/-- Subspace Lemma: for random variables `Zα : I → Ω → Y` and `Z : Ω → Y` taking values in a
subspace `Y : Set X`, `Zα →ᵈ Z` in `Y` holds if and only if `(↑) ∘ Zα →ᵈ (↑) ∘ Z` in `X`. -/
theorem tendstoInDist_subtype_iff {Ω I X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    {Y : Set X} {P : Measure Ω} {Zα : I → Ω → Y} {l : Filter I} {Z : Ω → Y} :
    TendstoInDist P Zα l Z ↔
      TendstoInDist P (fun α ω ↦ (Zα α ω : X)) l (fun ω ↦ (Z ω : X)) := by
  constructor
  · exact fun h ↦ h.comp_of_continuous continuous_subtype_val
  · intro h
    refine ⟨fun α ↦ measurable_borel_subtype_iff.2 (h.measurable_seq α),
      measurable_borel_subtype_iff.2 h.measurable_limit, fun V hV ↦ ?_⟩
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hV
    exact h.le_liminf_of_isOpen hO

end TopsoeConvergence

/-! ### Distributional convergence in `(ℝ, 𝒪_>)`, `(ℝ, 𝒪_<)`, and `(ℝ, 𝒪_n)` -/

section OrderDistributionalConvergence

private lemma measure_univ_le_liminf_const {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (l : Filter I) :
    P Set.univ ≤ Filter.liminf (fun _ : I ↦ P Set.univ) l := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  · simp [Filter.liminf_const]

/-- Distributional convergence in `(ℝ, 𝒪_>)` (`WithUpper ℝ`) is equivalent to measurability of
`Zα α` and `Z` together with `P {ω | x < Z ω} ≤ liminf (P {ω | x < Zα α ω})` for every `x : ℝ`. -/
theorem tendstoInDist_toUpper_iff {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zα : I → Ω → ℝ} {l : Filter I} {Z : Ω → ℝ} :
    TendstoInDist P (fun α ω ↦ WithUpper.toUpper (Zα α ω)) l (fun ω ↦ WithUpper.toUpper (Z ω)) ↔
      (∀ α : I, Measurable (Zα α)) ∧ Measurable Z ∧
        ∀ x : ℝ, P {ω | x < Z ω} ≤ Filter.liminf (fun α ↦ P {ω | x < Zα α ω}) l := by
  simp only [tendstoInDist_iff, measurable_toUpper_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h U hU ↦ ?_⟩
  · have hpre : ∀ f : Ω → ℝ,
        (fun ω ↦ WithUpper.toUpper (f ω)) ⁻¹' Set.Ioi (WithUpper.toUpper x) =
          {ω | x < f ω} := fun f ↦ by
      ext ω; exact WithUpper.toUpper_lt_toUpper
    simpa only [hpre] using h (Set.Ioi (WithUpper.toUpper x)) isOpen_Ioi
  · rcases isOpen_withUpper_real_iff.1 hU with rfl | rfl | ⟨b, rfl⟩
    · simp
    · exact measure_univ_le_liminf_const P l
    · obtain ⟨x, rfl⟩ : ∃ x : ℝ, WithUpper.toUpper x = b :=
        ⟨WithUpper.ofUpper b, WithUpper.toUpper_ofUpper b⟩
      have hpre : ∀ f : Ω → ℝ,
          (fun ω ↦ WithUpper.toUpper (f ω)) ⁻¹' Set.Ioi (WithUpper.toUpper x) =
            {ω | x < f ω} := fun f ↦ by
        ext ω; exact WithUpper.toUpper_lt_toUpper
      simpa only [hpre] using h x

/-- Distributional convergence in `(ℝ, 𝒪_<)` (`WithLower ℝ`) is equivalent to measurability of
`Zα α` and `Z` together with `P {ω | Z ω < x} ≤ liminf (P {ω | Zα α ω < x})` for every `x : ℝ`. -/
theorem tendstoInDist_toLower_iff {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zα : I → Ω → ℝ} {l : Filter I} {Z : Ω → ℝ} :
    TendstoInDist P (fun α ω ↦ WithLower.toLower (Zα α ω)) l (fun ω ↦ WithLower.toLower (Z ω)) ↔
      (∀ α : I, Measurable (Zα α)) ∧ Measurable Z ∧
        ∀ x : ℝ, P {ω | Z ω < x} ≤ Filter.liminf (fun α ↦ P {ω | Zα α ω < x}) l := by
  simp only [tendstoInDist_iff, measurable_toLower_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h U hU ↦ ?_⟩
  · have hpre : ∀ f : Ω → ℝ,
        (fun ω ↦ WithLower.toLower (f ω)) ⁻¹' Set.Iio (WithLower.toLower x) =
          {ω | f ω < x} := fun f ↦ by
      ext ω; exact WithLower.toLower_lt_toLower
    simpa only [hpre] using h (Set.Iio (WithLower.toLower x)) isOpen_Iio
  · rcases isOpen_withLower_real_iff.1 hU with rfl | rfl | ⟨b, rfl⟩
    · simp
    · exact measure_univ_le_liminf_const P l
    · obtain ⟨x, rfl⟩ : ∃ x : ℝ, WithLower.toLower x = b :=
        ⟨WithLower.ofLower b, WithLower.toLower_ofLower b⟩
      have hpre : ∀ f : Ω → ℝ,
          (fun ω ↦ WithLower.toLower (f ω)) ⁻¹' Set.Iio (WithLower.toLower x) =
            {ω | f ω < x} := fun f ↦ by
        ext ω; exact WithLower.toLower_lt_toLower
      simpa only [hpre] using h x

/-- At every continuity point `x : ℝ` of the distribution of `Z` (`P {ω | Z ω = x} = 0`), joint
distributional convergence in `WithUpper ℝ` and `WithLower ℝ` implies convergence of both strict and
non-strict CDF values `P {ω | Zα α ω ≤ x} → P {ω | Z ω ≤ x}` and
`P {ω | Zα α ω < x} → P {ω | Z ω < x}`. -/
theorem tendsto_measure_Iic_of_tendstoInDist_toUpper_and_toLower {Ω I : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zα : I → Ω → ℝ} {l : Filter I} {Z : Ω → ℝ}
    (hup : TendstoInDist P (fun α ω ↦ WithUpper.toUpper (Zα α ω)) l
      (fun ω ↦ WithUpper.toUpper (Z ω)))
    (hlow : TendstoInDist P (fun α ω ↦ WithLower.toLower (Zα α ω)) l
      (fun ω ↦ WithLower.toLower (Z ω)))
    {x : ℝ} (hcont : P {ω | Z ω = x} = 0) :
    Filter.Tendsto (fun α ↦ P {ω | Zα α ω ≤ x}) l (𝓝 (P {ω | Z ω ≤ x})) ∧
      Filter.Tendsto (fun α ↦ P {ω | Zα α ω < x}) l (𝓝 (P {ω | Z ω < x})) := by
  rcases l.eq_or_neBot with rfl | _
  · exact ⟨tendsto_bot, tendsto_bot⟩
  have hlt_eq_le : P {ω | Z ω < x} = P {ω | Z ω ≤ x} := by
    have hunion : {ω | Z ω ≤ x} = {ω | Z ω < x} ∪ {ω | Z ω = x} := by
      ext ω
      simp only [mem_ofPred_eq, mem_union]
      exact le_iff_lt_or_eq
    rw [hunion]
    exact le_antisymm
      (measure_mono subset_union_left)
      ((measure_union_le _ _).trans (by rw [hcont, add_zero]))
  have hliminf_lt : P {ω | Z ω < x} ≤ Filter.liminf (fun α ↦ P {ω | Zα α ω < x}) l :=
    (tendstoInDist_toLower_iff.1 hlow).2.2 x
  have hlimsup_le : Filter.limsup (fun α ↦ P {ω | Zα α ω ≤ x}) l ≤ P {ω | Z ω ≤ x} := by
    have hclosed : IsClosed (Set.Iic (WithUpper.toUpper x)) := isClosed_Iic
    have hpre : ∀ f : Ω → ℝ,
        (fun ω ↦ WithUpper.toUpper (f ω)) ⁻¹' Set.Iic (WithUpper.toUpper x) =
          {ω | f ω ≤ x} := fun f ↦ by
      ext ω; exact WithUpper.toUpper_le_toUpper
    simpa only [hpre] using hup.limsup_le_of_isClosed hclosed
  have hmono : ∀ α : I, P {ω | Zα α ω < x} ≤ P {ω | Zα α ω ≤ x} := fun α ↦
    measure_mono fun _ (hω : _ < _) ↦ (hω.le : _ ≤ _)
  have hliminf_le : P {ω | Z ω ≤ x} ≤ Filter.liminf (fun α ↦ P {ω | Zα α ω ≤ x}) l := by
    rw [← hlt_eq_le]
    exact hliminf_lt.trans (Filter.liminf_le_liminf (Eventually.of_forall hmono))
  have hlimsup_lt : Filter.limsup (fun α ↦ P {ω | Zα α ω < x}) l ≤ P {ω | Z ω < x} := by
    rw [hlt_eq_le]
    exact (Filter.limsup_le_limsup (Eventually.of_forall hmono)).trans hlimsup_le
  exact ⟨tendsto_of_le_liminf_of_limsup_le hliminf_le hlimsup_le,
    tendsto_of_le_liminf_of_limsup_le hliminf_lt hlimsup_lt⟩

private lemma exists_mem_Ioo_measure_singleton_eq_zero (ν : Measure ℝ) [IsFiniteMeasure ν]
    {a b : ℝ} (hab : a < b) : ∃ r ∈ Set.Ioo a b, ν {r} = 0 := by
  have hcount : Set.Countable {x : ℝ | 0 < ν (id ⁻¹' {x})} :=
    Measure.countable_meas_level_set_pos (μ := ν) measurable_id
  by_contra! hall
  have hIoo_count : (Set.Ioo a b).Countable := hcount.mono fun x hx ↦ by
    change 0 < ν {x}
    exact pos_iff_ne_zero.2 (hall x hx)
  exact not_lt_of_ge (Cardinal.Real.Ioo_countable_iff.1 hIoo_count) hab

/-- A family `Zα : I → Ω → ℝ` converges in distribution to `Z` in both `(ℝ, 𝒪_>)` (`WithUpper ℝ`)
and `(ℝ, 𝒪_<)` (`WithLower ℝ`) along an arbitrary filter `l : Filter I` if and only if it converges
in distribution to `Z` in the Euclidean topology `(ℝ, 𝒪_n)`. -/
theorem tendstoInDist_toUpper_and_toLower_iff {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Zα : I → Ω → ℝ} {l : Filter I} {Z : Ω → ℝ} :
    (TendstoInDist P (fun α ω ↦ WithUpper.toUpper (Zα α ω)) l (fun ω ↦ WithUpper.toUpper (Z ω)) ∧
      TendstoInDist P (fun α ω ↦ WithLower.toLower (Zα α ω)) l
        (fun ω ↦ WithLower.toLower (Z ω))) ↔
      TendstoInDist P Zα l Z := by
  constructor
  · rintro ⟨hup, hlow⟩
    obtain ⟨hZα, hZ, _⟩ := tendstoInDist_toUpper_iff.1 hup
    refine ⟨fun α ↦ BorelSpace.measurable_eq (α := ℝ) ▸ hZα α,
      BorelSpace.measurable_eq (α := ℝ) ▸ hZ, fun G hG ↦ ?_⟩
    rcases l.eq_or_neBot with rfl | _
    · simp
    let ν : ProbabilityMeasure ℝ :=
      ⟨P.map Z, (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance⟩
    let μ : I → ProbabilityMeasure ℝ := fun α ↦
      ⟨P.map (Zα α), (Measure.isProbabilityMeasure_map_iff (hZα α).aemeasurable).2 inferInstance⟩
    let S : Set (Set ℝ) :=
      {s | ∃ a b : ℝ, a < b ∧ (ν : Measure ℝ) {a} = 0 ∧ (ν : Measure ℝ) {b} = 0 ∧ s = Set.Ioo a b}
    have hS_pi : IsPiSystem S := by
      rintro s₁ ⟨a₁, b₁, _, ha₁, hb₁, rfl⟩ s₂ ⟨a₂, b₂, _, ha₂, hb₂, rfl⟩ hne
      obtain ⟨x, hx₁, hx₂⟩ := hne
      refine ⟨max a₁ a₂, min b₁ b₂, max_lt hx₁.1 hx₂.1 |>.trans (lt_min hx₁.2 hx₂.2), ?_, ?_,
        Ioo_inter_Ioo⟩
      · rcases max_choice a₁ a₂ with hmax | hmax <;> rwa [hmax]
      · rcases min_choice b₁ b₂ with hmin | hmin <;> rwa [hmin]
    have hS_meas : ∀ s ∈ S, MeasurableSet s := by
      rintro _ ⟨a, b, _, _, _, rfl⟩
      exact measurableSet_Ioo
    have hS_basis : ∀ u : Set ℝ, IsOpen u → ∀ x ∈ u, ∃ s ∈ S, s ∈ 𝓝 x ∧ s ⊆ u := by
      intro u hu x hxu
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hu x hxu
      obtain ⟨a, ha_mem, ha0⟩ :=
        exists_mem_Ioo_measure_singleton_eq_zero (ν : Measure ℝ) (sub_lt_self x hε)
      obtain ⟨b, hb_mem, hb0⟩ :=
        exists_mem_Ioo_measure_singleton_eq_zero (ν : Measure ℝ) (lt_add_of_pos_right x hε)
      refine ⟨Set.Ioo a b, ⟨a, b, ha_mem.2.trans hb_mem.1, ha0, hb0, rfl⟩,
        Ioo_mem_nhds ha_mem.2 hb_mem.1, fun y hy ↦ hball ?_⟩
      rw [Set.mem_Ioo] at ha_mem hb_mem hy
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith, by linarith⟩
    have hS_tendsto : ∀ s ∈ S, Filter.Tendsto (fun α ↦ μ α s) l (𝓝 (ν s)) := by
      rintro _ ⟨a, b, hab, ha0, hb0, rfl⟩
      have ha_pre : P {ω | Z ω = a} = 0 := by
        change (P.map Z) {a} = 0 at ha0
        rw [Measure.map_apply hZ (measurableSet_singleton a)] at ha0
        exact ha0
      have hb_pre : P {ω | Z ω = b} = 0 := by
        change (P.map Z) {b} = 0 at hb0
        rw [Measure.map_apply hZ (measurableSet_singleton b)] at hb0
        exact hb0
      have hta := (tendsto_measure_Iic_of_tendstoInDist_toUpper_and_toLower hup hlow ha_pre).1
      have htb := (tendsto_measure_Iic_of_tendstoInDist_toUpper_and_toLower hup hlow hb_pre).2
      have hta_real : Filter.Tendsto (fun α ↦ (P {ω | Zα α ω ≤ a}).toReal) l
          (𝓝 ((P {ω | Z ω ≤ a}).toReal)) :=
        (ENNReal.tendsto_toReal (measure_ne_top P _)).comp hta
      have htb_real : Filter.Tendsto (fun α ↦ (P {ω | Zα α ω < b}).toReal) l
          (𝓝 ((P {ω | Z ω < b}).toReal)) :=
        (ENNReal.tendsto_toReal (measure_ne_top P _)).comp htb
      have hdiff_real := htb_real.sub hta_real
      have hIoo_eq : ∀ f : Ω → ℝ, Measurable f →
          ((P.map f).real (Set.Ioo a b)) =
            (P {ω | f ω < b}).toReal - (P {ω | f ω ≤ a}).toReal := fun f hf ↦ by
        have hdiff : Set.Ioo a b = Set.Iio b \ Set.Iic a := by
          ext y; simp
        have hsub_ab : Set.Iic a ⊆ Set.Iio b := fun _ hy ↦ hy.trans_lt hab
        rw [Measure.real, Measure.map_apply hf measurableSet_Ioo, hdiff, preimage_sdiff,
          measure_sdiff (preimage_mono hsub_ab) (measurableSet_Iic.preimage hf).nullMeasurableSet
            (measure_ne_top P _),
          ENNReal.toReal_sub_of_le (measure_mono (preimage_mono hsub_ab)) (measure_ne_top P _)]
        rfl
      have hreal_tendsto : Filter.Tendsto (fun α ↦ (μ α : Measure ℝ).real (Set.Ioo a b)) l
          (𝓝 ((ν : Measure ℝ).real (Set.Ioo a b))) := by
        have hfun : (fun α ↦ (μ α : Measure ℝ).real (Set.Ioo a b)) =
            (fun α ↦ (P {ω | Zα α ω < b}).toReal - (P {ω | Zα α ω ≤ a}).toReal) :=
          funext fun α ↦ hIoo_eq (Zα α) (hZα α)
        have hval : (ν : Measure ℝ).real (Set.Ioo a b) =
            (P {ω | Z ω < b}).toReal - (P {ω | Z ω ≤ a}).toReal :=
          hIoo_eq Z hZ
        rwa [hfun, hval]
      exact NNReal.tendsto_coe.1 hreal_tendsto
    have hlim_nnreal : ν G ≤ Filter.liminf (fun α ↦ μ α G) l := by
      refine (le_liminf_iff (isCoboundedUnder_ge_of_le l (x := 1)
          (fun _ ↦ ProbabilityMeasure.apply_le_one _ _))
        (by isBoundedDefault)).2 fun r hr ↦ ?_
      obtain ⟨T, hTS, hT_lt, hTG⟩ := ν.exists_lt_measure_biUnion_of_isOpen hS_basis hG hr
      have hT_lim := hS_pi.tendsto_probabilityMeasure_biUnion hTS hS_meas hS_tendsto
      filter_upwards [(tendsto_order.1 hT_lim).1 r hT_lt] with α hα
      exact hα.trans_le (ProbabilityMeasure.apply_mono _ hTG)
    have hle := ENNReal.coe_mono hlim_nnreal
    rw [ofNNReal_liminf_probabilityMeasure μ G] at hle
    simpa [Function.comp_def, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ν, μ,
      Measure.map_apply hZ hG.measurableSet,
      Measure.map_apply (hZα _) hG.measurableSet] using hle
  · intro h
    have hZα : ∀ α : I, Measurable (Zα α) := fun α ↦
      BorelSpace.measurable_eq (α := ℝ).symm ▸ h.measurable_seq α
    have hZ : Measurable Z :=
      BorelSpace.measurable_eq (α := ℝ).symm ▸ h.measurable_limit
    exact ⟨tendstoInDist_toUpper_iff.2 ⟨hZα, hZ, fun x ↦ h.le_liminf_of_isOpen isOpen_Ioi⟩,
      tendstoInDist_toLower_iff.2 ⟨hZα, hZ, fun x ↦ h.le_liminf_of_isOpen isOpen_Iio⟩⟩

/-- Counterexample showing that unconstrained disjunctive monotonicity fails for measurable random
variables in `WithUpper ℝ`: on `(ℝ, gaussianReal 0 1)`, neither `(∀ n, Zn n ≤ᵐ[P] ZnStar n)` alone
(with `ZStar` unconstrained) nor `ZStar ≤ᵐ[P] Z` alone (with `ZnStar` unconstrained) suffices for
`Zn →ᵈ Z` in `WithUpper ℝ` to entail `ZnStar →ᵈ ZStar` in `WithUpper ℝ`. -/
theorem exists_not_tendstoInDist_toUpper_of_or_disjunction :
    let P := ProbabilityTheory.gaussianReal 0 1
    (∃ (Zn ZnStar : ℕ → ℝ → ℝ) (Z ZStar : ℝ → ℝ),
      (∀ n, Measurable (ZnStar n)) ∧ Measurable ZStar ∧
      (∀ n, Zn n ≤ᵐ[P] ZnStar n) ∧
      TendstoInDist P (fun n ω ↦ WithUpper.toUpper (Zn n ω)) Filter.atTop
        (fun ω ↦ WithUpper.toUpper (Z ω)) ∧
      ¬ TendstoInDist P (fun n ω ↦ WithUpper.toUpper (ZnStar n ω)) Filter.atTop
        (fun ω ↦ WithUpper.toUpper (ZStar ω))) ∧
    (∃ (Zn ZnStar : ℕ → ℝ → ℝ) (Z ZStar : ℝ → ℝ),
      (∀ n, Measurable (ZnStar n)) ∧ Measurable ZStar ∧
      (ZStar ≤ᵐ[P] Z) ∧
      TendstoInDist P (fun n ω ↦ WithUpper.toUpper (Zn n ω)) Filter.atTop
        (fun ω ↦ WithUpper.toUpper (Z ω)) ∧
      ¬ TendstoInDist P (fun n ω ↦ WithUpper.toUpper (ZnStar n ω)) Filter.atTop
        (fun ω ↦ WithUpper.toUpper (ZStar ω))) := by
  intro P
  constructor
  · refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1,
      fun _ ↦ measurable_const, measurable_const,
      fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl,
      tendstoInDist_toUpper_iff.2 ⟨fun _ ↦ measurable_const, measurable_const, fun x ↦ by
        simp [Filter.liminf_const]⟩, ?_⟩
    rw [tendstoInDist_toUpper_iff]
    intro h
    have h0 := h.2.2 0
    have hZStar : {ω : ℝ | (0 : ℝ) < 1} = Set.univ := by ext; simp
    have hZnStar : {ω : ℝ | (0 : ℝ) < 0} = ∅ := by ext; simp
    rw [hZStar, hZnStar, measure_univ, measure_empty, Filter.liminf_const] at h0
    exact one_ne_zero (le_antisymm h0 zero_le_one)
  · refine ⟨fun _ _ ↦ 0, fun _ _ ↦ -1, fun _ ↦ 0, fun _ ↦ 0,
      fun _ ↦ measurable_const, measurable_const,
      Eventually.of_forall fun _ ↦ le_rfl,
      tendstoInDist_toUpper_iff.2 ⟨fun _ ↦ measurable_const, measurable_const, fun x ↦ by
        simp [Filter.liminf_const]⟩, ?_⟩
    rw [tendstoInDist_toUpper_iff]
    intro h
    have hm := h.2.2 (-1 / 2)
    have hZStar : {ω : ℝ | (-1 / 2 : ℝ) < 0} = Set.univ := by ext; norm_num
    have hZnStar : {ω : ℝ | (-1 / 2 : ℝ) < -1} = ∅ := by ext; norm_num
    rw [hZStar, hZnStar, measure_univ, measure_empty, Filter.liminf_const] at hm
    exact one_ne_zero (le_antisymm hm zero_le_one)

/-- Counterexample showing that unconstrained disjunctive monotonicity fails for measurable random
variables in `WithLower ℝ`: on `(ℝ, gaussianReal 0 1)`, neither `(∀ n, ZnStar n ≤ᵐ[P] Zn n)` alone
(with `ZStar` unconstrained) nor `Z ≤ᵐ[P] ZStar` alone (with `ZnStar` unconstrained) suffices for
`Zn →ᵈ Z` in `WithLower ℝ` to entail `ZnStar →ᵈ ZStar` in `WithLower ℝ`. -/
theorem exists_not_tendstoInDist_toLower_of_or_disjunction :
    let P := ProbabilityTheory.gaussianReal 0 1
    (∃ (Zn ZnStar : ℕ → ℝ → ℝ) (Z ZStar : ℝ → ℝ),
      (∀ n, Measurable (ZnStar n)) ∧ Measurable ZStar ∧
      (∀ n, ZnStar n ≤ᵐ[P] Zn n) ∧
      TendstoInDist P (fun n ω ↦ WithLower.toLower (Zn n ω)) Filter.atTop
        (fun ω ↦ WithLower.toLower (Z ω)) ∧
      ¬ TendstoInDist P (fun n ω ↦ WithLower.toLower (ZnStar n ω)) Filter.atTop
        (fun ω ↦ WithLower.toLower (ZStar ω))) ∧
    (∃ (Zn ZnStar : ℕ → ℝ → ℝ) (Z ZStar : ℝ → ℝ),
      (∀ n, Measurable (ZnStar n)) ∧ Measurable ZStar ∧
      (Z ≤ᵐ[P] ZStar) ∧
      TendstoInDist P (fun n ω ↦ WithLower.toLower (Zn n ω)) Filter.atTop
        (fun ω ↦ WithLower.toLower (Z ω)) ∧
      ¬ TendstoInDist P (fun n ω ↦ WithLower.toLower (ZnStar n ω)) Filter.atTop
        (fun ω ↦ WithLower.toLower (ZStar ω))) := by
  intro P
  constructor
  · refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0, fun _ ↦ -1,
      fun _ ↦ measurable_const, measurable_const,
      fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl,
      tendstoInDist_toLower_iff.2 ⟨fun _ ↦ measurable_const, measurable_const, fun x ↦ by
        simp [Filter.liminf_const]⟩, ?_⟩
    rw [tendstoInDist_toLower_iff]
    intro h
    have h0 := h.2.2 0
    have hZStar : {ω : ℝ | (-1 : ℝ) < 0} = Set.univ := by ext; norm_num
    have hZnStar : {ω : ℝ | (0 : ℝ) < 0} = ∅ := by ext; simp
    rw [hZStar, hZnStar, measure_univ, measure_empty, Filter.liminf_const] at h0
    exact one_ne_zero (le_antisymm h0 zero_le_one)
  · refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0,
      fun _ ↦ measurable_const, measurable_const,
      Eventually.of_forall fun _ ↦ le_rfl,
      tendstoInDist_toLower_iff.2 ⟨fun _ ↦ measurable_const, measurable_const, fun x ↦ by
        simp [Filter.liminf_const]⟩, ?_⟩
    rw [tendstoInDist_toLower_iff]
    intro h
    have hp := h.2.2 (1 / 2)
    have hZStar : {ω : ℝ | (0 : ℝ) < 1 / 2} = Set.univ := by ext; norm_num
    have hZnStar : {ω : ℝ | (1 : ℝ) < 1 / 2} = ∅ := by ext; norm_num
    rw [hZStar, hZnStar, measure_univ, measure_empty, Filter.liminf_const] at hp
    exact one_ne_zero (le_antisymm hp zero_le_one)

/-- Joint almost-sure monotonicity in `WithUpper ℝ`: if `Zα α ≤ᵐ[P] ZαStar α` eventually along `l`
and `ZStar ≤ᵐ[P] Z`, then `Zα →ᵈ Z` in `WithUpper ℝ` entails `ZαStar →ᵈ ZStar` in `WithUpper ℝ`. -/
theorem TendstoInDist.mono_toUpper {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zα ZαStar : I → Ω → ℝ} {l : Filter I} {Z ZStar : Ω → ℝ}
    (h : TendstoInDist P (fun α ω ↦ WithUpper.toUpper (Zα α ω)) l
      (fun ω ↦ WithUpper.toUpper (Z ω)))
    (hZαStar : ∀ α : I, Measurable (ZαStar α)) (hZStar : Measurable ZStar)
    (hseq : ∀ᶠ α in l, Zα α ≤ᵐ[P] ZαStar α) (hlim : ZStar ≤ᵐ[P] Z) :
    TendstoInDist P (fun α ω ↦ WithUpper.toUpper (ZαStar α ω)) l
      (fun ω ↦ WithUpper.toUpper (ZStar ω)) := by
  obtain ⟨_, _, hopen⟩ := tendstoInDist_toUpper_iff.1 h
  refine tendstoInDist_toUpper_iff.2 ⟨hZαStar, hZStar, fun x ↦ ?_⟩
  have h1 : P {ω | x < ZStar ω} ≤ P {ω | x < Z ω} :=
    measure_mono_ae (hlim.mono fun _ hω hlt ↦ hlt.trans_le hω)
  have h2 : Filter.liminf (fun α ↦ P {ω | x < Zα α ω}) l ≤
      Filter.liminf (fun α ↦ P {ω | x < ZαStar α ω}) l :=
    Filter.liminf_le_liminf (hseq.mono fun _ hα ↦
      measure_mono_ae (hα.mono fun _ hω hlt ↦ hlt.trans_le hω))
  exact h1.trans ((hopen x).trans h2)

/-- Sequence-side almost-sure monotonicity in `WithUpper ℝ`: if `Zα α ≤ᵐ[P] ZαStar α` eventually
along `l`, then `Zα →ᵈ Z` in `WithUpper ℝ` entails `ZαStar →ᵈ Z` in `WithUpper ℝ`. -/
theorem TendstoInDist.mono_toUpper_seq {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zα ZαStar : I → Ω → ℝ} {l : Filter I} {Z : Ω → ℝ}
    (h : TendstoInDist P (fun α ω ↦ WithUpper.toUpper (Zα α ω)) l
      (fun ω ↦ WithUpper.toUpper (Z ω)))
    (hZαStar : ∀ α : I, Measurable (ZαStar α)) (hseq : ∀ᶠ α in l, Zα α ≤ᵐ[P] ZαStar α) :
    TendstoInDist P (fun α ω ↦ WithUpper.toUpper (ZαStar α ω)) l
      (fun ω ↦ WithUpper.toUpper (Z ω)) :=
  h.mono_toUpper hZαStar (tendstoInDist_toUpper_iff.1 h).2.1 hseq
    (Eventually.of_forall fun _ ↦ le_rfl)

/-- Limit-side almost-sure monotonicity in `WithUpper ℝ`: if `ZStar ≤ᵐ[P] Z`, then `Zα →ᵈ Z` in
`WithUpper ℝ` entails `Zα →ᵈ ZStar` in `WithUpper ℝ`. -/
theorem TendstoInDist.mono_toUpper_limit {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zα : I → Ω → ℝ} {l : Filter I} {Z ZStar : Ω → ℝ}
    (h : TendstoInDist P (fun α ω ↦ WithUpper.toUpper (Zα α ω)) l
      (fun ω ↦ WithUpper.toUpper (Z ω)))
    (hZStar : Measurable ZStar) (hlim : ZStar ≤ᵐ[P] Z) :
    TendstoInDist P (fun α ω ↦ WithUpper.toUpper (Zα α ω)) l
      (fun ω ↦ WithUpper.toUpper (ZStar ω)) :=
  h.mono_toUpper (tendstoInDist_toUpper_iff.1 h).1 hZStar
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl) hlim

/-- Joint almost-sure monotonicity in `WithLower ℝ`: if `ZαStar α ≤ᵐ[P] Zα α` eventually along `l`
and `Z ≤ᵐ[P] ZStar`, then `Zα →ᵈ Z` in `WithLower ℝ` entails `ZαStar →ᵈ ZStar` in `WithLower ℝ`. -/
theorem TendstoInDist.mono_toLower {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zα ZαStar : I → Ω → ℝ} {l : Filter I} {Z ZStar : Ω → ℝ}
    (h : TendstoInDist P (fun α ω ↦ WithLower.toLower (Zα α ω)) l
      (fun ω ↦ WithLower.toLower (Z ω)))
    (hZαStar : ∀ α : I, Measurable (ZαStar α)) (hZStar : Measurable ZStar)
    (hseq : ∀ᶠ α in l, ZαStar α ≤ᵐ[P] Zα α) (hlim : Z ≤ᵐ[P] ZStar) :
    TendstoInDist P (fun α ω ↦ WithLower.toLower (ZαStar α ω)) l
      (fun ω ↦ WithLower.toLower (ZStar ω)) := by
  obtain ⟨_, _, hopen⟩ := tendstoInDist_toLower_iff.1 h
  refine tendstoInDist_toLower_iff.2 ⟨hZαStar, hZStar, fun x ↦ ?_⟩
  have h1 : P {ω | ZStar ω < x} ≤ P {ω | Z ω < x} :=
    measure_mono_ae (hlim.mono fun _ hω hlt ↦ hω.trans_lt hlt)
  have h2 : Filter.liminf (fun α ↦ P {ω | Zα α ω < x}) l ≤
      Filter.liminf (fun α ↦ P {ω | ZαStar α ω < x}) l :=
    Filter.liminf_le_liminf (hseq.mono fun _ hα ↦
      measure_mono_ae (hα.mono fun _ hω hlt ↦ hω.trans_lt hlt))
  exact h1.trans ((hopen x).trans h2)

/-- Sequence-side almost-sure monotonicity in `WithLower ℝ`: if `ZαStar α ≤ᵐ[P] Zα α` eventually
along `l`, then `Zα →ᵈ Z` in `WithLower ℝ` entails `ZαStar →ᵈ Z` in `WithLower ℝ`. -/
theorem TendstoInDist.mono_toLower_seq {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zα ZαStar : I → Ω → ℝ} {l : Filter I} {Z : Ω → ℝ}
    (h : TendstoInDist P (fun α ω ↦ WithLower.toLower (Zα α ω)) l
      (fun ω ↦ WithLower.toLower (Z ω)))
    (hZαStar : ∀ α : I, Measurable (ZαStar α)) (hseq : ∀ᶠ α in l, ZαStar α ≤ᵐ[P] Zα α) :
    TendstoInDist P (fun α ω ↦ WithLower.toLower (ZαStar α ω)) l
      (fun ω ↦ WithLower.toLower (Z ω)) :=
  h.mono_toLower hZαStar (tendstoInDist_toLower_iff.1 h).2.1 hseq
    (Eventually.of_forall fun _ ↦ le_rfl)

/-- Limit-side almost-sure monotonicity in `WithLower ℝ`: if `Z ≤ᵐ[P] ZStar`, then `Zα →ᵈ Z` in
`WithLower ℝ` entails `Zα →ᵈ ZStar` in `WithLower ℝ`. -/
theorem TendstoInDist.mono_toLower_limit {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zα : I → Ω → ℝ} {l : Filter I} {Z ZStar : Ω → ℝ}
    (h : TendstoInDist P (fun α ω ↦ WithLower.toLower (Zα α ω)) l
      (fun ω ↦ WithLower.toLower (Z ω)))
    (hZStar : Measurable ZStar) (hlim : Z ≤ᵐ[P] ZStar) :
    TendstoInDist P (fun α ω ↦ WithLower.toLower (Zα α ω)) l
      (fun ω ↦ WithLower.toLower (ZStar ω)) :=
  h.mono_toLower (tendstoInDist_toLower_iff.1 h).1 hZStar
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl) hlim

/-- Non-uniqueness of distributional limits in `(ℝ, 𝒪_>)`: if `Zα →ᵈ Z` in `WithUpper ℝ`, then
`Zα →ᵈ Z - 1` in `WithUpper ℝ` as well. -/
theorem tendstoInDist_toUpper_sub_one {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zα : I → Ω → ℝ} {l : Filter I} {Z : Ω → ℝ}
    (h : TendstoInDist P (fun α ω ↦ WithUpper.toUpper (Zα α ω)) l
      (fun ω ↦ WithUpper.toUpper (Z ω))) :
    TendstoInDist P (fun α ω ↦ WithUpper.toUpper (Zα α ω)) l
      (fun ω ↦ WithUpper.toUpper (Z ω - 1)) :=
  h.mono_toUpper_limit ((tendstoInDist_toUpper_iff.1 h).2.1.sub_const 1)
    (Eventually.of_forall fun ω ↦ sub_le_self (Z ω) zero_le_one)

/-- Non-uniqueness of distributional limits in `(ℝ, 𝒪_<)`: if `Zα →ᵈ Z` in `WithLower ℝ`, then
`Zα →ᵈ Z + 1` in `WithLower ℝ` as well. -/
theorem tendstoInDist_toLower_add_one {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zα : I → Ω → ℝ} {l : Filter I} {Z : Ω → ℝ}
    (h : TendstoInDist P (fun α ω ↦ WithLower.toLower (Zα α ω)) l
      (fun ω ↦ WithLower.toLower (Z ω))) :
    TendstoInDist P (fun α ω ↦ WithLower.toLower (Zα α ω)) l
      (fun ω ↦ WithLower.toLower (Z ω + 1)) :=
  h.mono_toLower_limit ((tendstoInDist_toLower_iff.1 h).2.1.add_const 1)
    (Eventually.of_forall fun _ ↦ le_add_of_nonneg_right zero_le_one)

end OrderDistributionalConvergence

/-! ### Functional limit theorem on `ℕ → ℝ` and `ConvexFun` -/

section FunctionalLimits

/-- Billingsley's coordinatewise convergence criterion on `ℕ → ℝ` for arbitrary filters:
if `Yα : I → Ω → (ℕ → ℝ)` and `Y : Ω → (ℕ → ℝ)` have measurable coordinates and every finite
prefix `fun j : Fin k ↦ Yα α ω j` converges in distribution to `fun j : Fin k ↦ Y ω j` in
`Fin k → ℝ` along `l`, then `Yα →ᵈ Y` in `ℕ → ℝ`. -/
theorem tendstoInDist_pi_nat_of_fidi {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Yα : I → Ω → (ℕ → ℝ)} {l : Filter I} {Y : Ω → (ℕ → ℝ)}
    (hYα : ∀ (α : I) (n : ℕ), Measurable (fun ω ↦ Yα α ω n))
    (hY : ∀ n : ℕ, Measurable (fun ω ↦ Y ω n))
    (hfidi : ∀ k : ℕ,
      TendstoInDist P (fun α ω (j : Fin k) ↦ Yα α ω j) l (fun ω (j : Fin k) ↦ Y ω j)) :
    TendstoInDist P Yα l Y := by
  have hYα_m : ∀ α : I, Measurable (Yα α) := fun α ↦ Measurable.of_eval (hYα α)
  have hY_m : Measurable Y := Measurable.of_eval hY
  refine ⟨fun α ↦ BorelSpace.measurable_eq (α := ℕ → ℝ) ▸ hYα_m α,
    BorelSpace.measurable_eq (α := ℕ → ℝ) ▸ hY_m, fun G hG ↦ ?_⟩
  rcases l.eq_or_neBot with rfl | _
  · simp
  let ν : ProbabilityMeasure (ℕ → ℝ) :=
    ⟨P.map Y, (Measure.isProbabilityMeasure_map_iff hY_m.aemeasurable).2 inferInstance⟩
  let μ : I → ProbabilityMeasure (ℕ → ℝ) := fun α ↦
    ⟨P.map (Yα α),
      (Measure.isProbabilityMeasure_map_iff (hYα_m α).aemeasurable).2 inferInstance⟩
  let S : Set (Set (ℕ → ℝ)) :=
    {s | ∃ (J : Finset ℕ) (a b : ℕ → ℝ),
      (∀ i ∈ J, a i < b i ∧
        (ν : Measure (ℕ → ℝ)) {x | x i = a i} = 0 ∧
        (ν : Measure (ℕ → ℝ)) {x | x i = b i} = 0) ∧
      s = Set.pi (↑J) (fun i ↦ Set.Ioo (a i) (b i))}
  have hS_pi : IsPiSystem S := by
    rintro s₁ ⟨J₁, a₁, b₁, h₁, rfl⟩ s₂ ⟨J₂, a₂, b₂, h₂, rfl⟩ hne
    classical
    obtain ⟨x₀, hx₁, hx₂⟩ := hne
    let a : ℕ → ℝ := fun i ↦
      if i ∈ J₁ then (if i ∈ J₂ then max (a₁ i) (a₂ i) else a₁ i) else a₂ i
    let b : ℕ → ℝ := fun i ↦
      if i ∈ J₁ then (if i ∈ J₂ then min (b₁ i) (b₂ i) else b₁ i) else b₂ i
    have hinter : Set.pi (↑J₁) (fun i ↦ Set.Ioo (a₁ i) (b₁ i)) ∩
        Set.pi (↑J₂) (fun i ↦ Set.Ioo (a₂ i) (b₂ i)) =
        Set.pi (↑(J₁ ∪ J₂)) (fun i ↦ Set.Ioo (a i) (b i)) := by
      ext x
      simp only [mem_inter_iff, Set.mem_pi, Finset.mem_coe]
      constructor
      · rintro ⟨hxJ₁, hxJ₂⟩ i hi
        have hi_or : i ∈ J₁ ∨ i ∈ J₂ := Finset.mem_union.1 hi
        by_cases hJ₁ : i ∈ J₁
        · by_cases hJ₂ : i ∈ J₂
          · have h1x := hxJ₁ i hJ₁
            have h2x := hxJ₂ i hJ₂
            simp only [a, b, hJ₁, hJ₂, ↓reduceIte, Set.mem_Ioo]
            exact ⟨max_lt h1x.1 h2x.1, lt_min h1x.2 h2x.2⟩
          · simp only [a, b, hJ₁, hJ₂, ↓reduceIte]
            exact hxJ₁ i hJ₁
        · have hJ₂ : i ∈ J₂ := hi_or.resolve_left hJ₁
          simp only [a, b, hJ₁, ↓reduceIte]
          exact hxJ₂ i hJ₂
      · intro hx
        refine ⟨fun i hi₁ ↦ ?_, fun i hi₂ ↦ ?_⟩
        · have hxi := hx i (Finset.mem_union_left J₂ hi₁)
          by_cases hi₂ : i ∈ J₂
          · simp only [a, b, hi₁, hi₂, ↓reduceIte, Set.mem_Ioo, max_lt_iff, lt_min_iff] at hxi
            exact ⟨hxi.1.1, hxi.2.1⟩
          · simpa only [a, b, hi₁, hi₂, ↓reduceIte] using hxi
        · have hxi := hx i (Finset.mem_union_right J₁ hi₂)
          by_cases hi₁ : i ∈ J₁
          · simp only [a, b, hi₁, hi₂, ↓reduceIte, Set.mem_Ioo, max_lt_iff, lt_min_iff] at hxi
            exact ⟨hxi.1.2, hxi.2.2⟩
          · simpa only [a, b, hi₁, ↓reduceIte] using hxi
    refine ⟨J₁ ∪ J₂, a, b, fun i hi ↦ ?_, hinter⟩
    have hx₀_mem : x₀ ∈ Set.pi (↑(J₁ ∪ J₂)) (fun i ↦ Set.Ioo (a i) (b i)) := by
      rw [← hinter]; exact ⟨hx₁, hx₂⟩
    have hlt_ab : a i < b i := (hx₀_mem i hi).1.trans (hx₀_mem i hi).2
    have hi_or : i ∈ J₁ ∨ i ∈ J₂ := Finset.mem_union.1 hi
    refine ⟨hlt_ab, ?_, ?_⟩
    · by_cases hi₁ : i ∈ J₁
      · by_cases hi₂ : i ∈ J₂
        · simp only [a, hi₁, hi₂, ↓reduceIte]
          rcases max_choice (a₁ i) (a₂ i) with hm | hm
          · rw [hm]; exact (h₁ i hi₁).2.1
          · rw [hm]; exact (h₂ i hi₂).2.1
        · simp only [a, hi₁, hi₂, ↓reduceIte]; exact (h₁ i hi₁).2.1
      · simp only [a, hi₁, ↓reduceIte]; exact (h₂ i (hi_or.resolve_left hi₁)).2.1
    · by_cases hi₁ : i ∈ J₁
      · by_cases hi₂ : i ∈ J₂
        · simp only [b, hi₁, hi₂, ↓reduceIte]
          rcases min_choice (b₁ i) (b₂ i) with hm | hm
          · rw [hm]; exact (h₁ i hi₁).2.2
          · rw [hm]; exact (h₂ i hi₂).2.2
        · simp only [b, hi₁, hi₂, ↓reduceIte]; exact (h₁ i hi₁).2.2
      · simp only [b, hi₁, ↓reduceIte]; exact (h₂ i (hi_or.resolve_left hi₁)).2.2
  have hS_meas : ∀ s ∈ S, MeasurableSet s := by
    rintro _ ⟨J, a, b, _, rfl⟩
    exact (isOpen_set_pi J.finite_toSet fun _ _ ↦ isOpen_Ioo).measurableSet
  have hS_basis : ∀ u : Set (ℕ → ℝ), IsOpen u → ∀ x ∈ u, ∃ s ∈ S, s ∈ 𝓝 x ∧ s ⊆ u := by
    intro u hu x hxu
    have hnhds : u ∈ 𝓝 x := hu.mem_nhds hxu
    rw [nhds_pi, Filter.mem_pi'] at hnhds
    obtain ⟨J, v, hv_nhds, hv_sub⟩ := hnhds
    have hex : ∀ i : ℕ, ∃ a b : ℝ, a < x i ∧ x i < b ∧
        (ν : Measure (ℕ → ℝ)) {y | y i = a} = 0 ∧
        (ν : Measure (ℕ → ℝ)) {y | y i = b} = 0 ∧
        (i ∈ J → Set.Ioo a b ⊆ v i) := by
      intro i
      let νi : Measure ℝ := (ν : Measure (ℕ → ℝ)).map (fun y : ℕ → ℝ ↦ y i)
      have hνi_fin : IsFiniteMeasure νi :=
        Measure.isFiniteMeasure_map (ν : Measure (ℕ → ℝ)) (fun y : ℕ → ℝ ↦ y i)
      by_cases hi : i ∈ J
      · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hv_nhds i)
        obtain ⟨a, ha_mem, ha0⟩ :=
          exists_mem_Ioo_measure_singleton_eq_zero νi (sub_lt_self (x i) hε)
        obtain ⟨b, hb_mem, hb0⟩ :=
          exists_mem_Ioo_measure_singleton_eq_zero νi (lt_add_of_pos_right (x i) hε)
        have ha0' : (ν : Measure (ℕ → ℝ)) {y | y i = a} = 0 := by
          rw [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton a)] at ha0
          exact ha0
        have hb0' : (ν : Measure (ℕ → ℝ)) {y | y i = b} = 0 := by
          rw [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton b)] at hb0
          exact hb0
        refine ⟨a, b, ha_mem.2, hb_mem.1, ha0', hb0', fun _ z hz ↦ hball ?_⟩
        rw [Set.mem_Ioo] at ha_mem hb_mem hz
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith, by linarith⟩
      · obtain ⟨a, ha_mem, ha0⟩ :=
          exists_mem_Ioo_measure_singleton_eq_zero νi (sub_lt_self (x i) zero_lt_one)
        obtain ⟨b, hb_mem, hb0⟩ :=
          exists_mem_Ioo_measure_singleton_eq_zero νi (lt_add_of_pos_right (x i) zero_lt_one)
        have ha0' : (ν : Measure (ℕ → ℝ)) {y | y i = a} = 0 := by
          rw [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton a)] at ha0
          exact ha0
        have hb0' : (ν : Measure (ℕ → ℝ)) {y | y i = b} = 0 := by
          rw [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton b)] at hb0
          exact hb0
        exact ⟨a, b, ha_mem.2, hb_mem.1, ha0', hb0', fun hJ ↦ (hi hJ).elim⟩
    choose a b hab using hex
    refine ⟨Set.pi (↑J) (fun i ↦ Set.Ioo (a i) (b i)),
      ⟨J, a, b, fun i _ ↦ ⟨(hab i).1.trans (hab i).2.1, (hab i).2.2.1, (hab i).2.2.2.1⟩, rfl⟩,
      set_pi_mem_nhds J.finite_toSet (fun i _ ↦ Ioo_mem_nhds (hab i).1 (hab i).2.1),
      (Set.pi_mono fun i hi ↦ (hab i).2.2.2.2 hi).trans hv_sub⟩
  have hS_tendsto : ∀ s ∈ S, Filter.Tendsto (fun α ↦ μ α s) l (𝓝 (ν s)) := by
    rintro _ ⟨J, a, b, hJab, rfl⟩
    let k : ℕ := J.sup id + 1
    have hJk : ∀ i ∈ J, i < k := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    let R_open : Set (Fin k → ℝ) :=
      Set.pi {j : Fin k | j.1 ∈ J} (fun j ↦ Set.Ioo (a j.1) (b j.1))
    let R_closed : Set (Fin k → ℝ) :=
      Set.pi {j : Fin k | j.1 ∈ J} (fun j ↦ Set.Icc (a j.1) (b j.1))
    have hRo : IsOpen R_open := isOpen_set_pi (Set.toFinite _) fun _ _ ↦ isOpen_Ioo
    have hRc : IsClosed R_closed := isClosed_set_pi fun _ _ ↦ isClosed_Icc
    let proj : (ℕ → ℝ) → (Fin k → ℝ) := fun x j ↦ x j.1
    have hproj_meas : Measurable proj := Measurable.of_eval fun j : Fin k ↦ measurable_pi_apply j.1
    have hpre_open : proj ⁻¹' R_open = Set.pi (↑J) (fun i ↦ Set.Ioo (a i) (b i)) := by
      ext x
      simp only [mem_preimage, R_open, Set.mem_pi]
      exact ⟨fun h i hi ↦ h ⟨i, hJk i hi⟩ hi, fun h j hj ↦ h j.1 hj⟩
    have hsub_oc : R_open ⊆ R_closed := Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self
    have hnull_bdry : (ν : Measure (ℕ → ℝ)) (proj ⁻¹' R_closed \ proj ⁻¹' R_open) = 0 := by
      have hdiff_sub : proj ⁻¹' R_closed \ proj ⁻¹' R_open ⊆
          ⋃ i ∈ J, ({x : ℕ → ℝ | x i = a i} ∪ {x : ℕ → ℝ | x i = b i}) := by
        intro x ⟨hxc, hxo⟩
        rw [hpre_open, Set.mem_pi] at hxo
        push Not at hxo
        obtain ⟨i, hiJ, hxi_not⟩ := hxo
        have hxi_cc : x i ∈ Set.Icc (a i) (b i) := hxc ⟨i, hJk i hiJ⟩ hiJ
        refine mem_biUnion hiJ ?_
        rcases eq_or_lt_of_le hxi_cc.1 with heq | hlt
        · exact Or.inl heq.symm
        · rcases eq_or_lt_of_le hxi_cc.2 with heq | hlt2
          · exact Or.inr heq
          · exact False.elim (hxi_not ⟨hlt, hlt2⟩)
      refine measure_mono_null hdiff_sub ?_
      exact (measure_biUnion_null_iff J.countable_toSet).2 fun i hi ↦
        measure_union_null (hJab i hi).2.1 (hJab i hi).2.2
    have hRc_eq_Ro : P ((fun ω (j : Fin k) ↦ Y ω j) ⁻¹' R_closed) =
        P ((fun ω (j : Fin k) ↦ Y ω j) ⁻¹' R_open) := by
      have hm_open : MeasurableSet (proj ⁻¹' R_open) := hRo.measurableSet.preimage hproj_meas
      have hm_closed : MeasurableSet (proj ⁻¹' R_closed) := hRc.measurableSet.preimage hproj_meas
      have hY_open : (fun ω (j : Fin k) ↦ Y ω j) ⁻¹' R_open = Y ⁻¹' (proj ⁻¹' R_open) := rfl
      have hY_closed : (fun ω (j : Fin k) ↦ Y ω j) ⁻¹' R_closed = Y ⁻¹' (proj ⁻¹' R_closed) := rfl
      rw [hY_closed, hY_open, ← Measure.map_apply hY_m hm_closed, ← Measure.map_apply hY_m hm_open]
      have hunion : proj ⁻¹' R_closed =
          proj ⁻¹' R_open ∪ (proj ⁻¹' R_closed \ proj ⁻¹' R_open) :=
        (union_sdiff_cancel (preimage_mono hsub_oc)).symm
      change (ν : Measure (ℕ → ℝ)) (proj ⁻¹' R_closed) =
        (ν : Measure (ℕ → ℝ)) (proj ⁻¹' R_open)
      rw [hunion]
      exact le_antisymm
        ((measure_union_le _ _).trans (by rw [hnull_bdry, add_zero]))
        (measure_mono subset_union_left)
    have hliminf := (hfidi k).le_liminf_of_isOpen hRo
    have hlimsup := (hfidi k).limsup_le_of_isClosed hRc
    rw [hRc_eq_Ro] at hlimsup
    have hmono : ∀ α : I, P ((fun ω (j : Fin k) ↦ Yα α ω j) ⁻¹' R_open) ≤
        P ((fun ω (j : Fin k) ↦ Yα α ω j) ⁻¹' R_closed) := fun α ↦
      measure_mono (preimage_mono hsub_oc)
    have hlimsup' : Filter.limsup (fun α ↦ P ((fun ω (j : Fin k) ↦ Yα α ω j) ⁻¹' R_open)) l ≤
        P ((fun ω (j : Fin k) ↦ Y ω j) ⁻¹' R_open) :=
      (Filter.limsup_le_limsup (Eventually.of_forall hmono)).trans hlimsup
    have htend_enn := tendsto_of_le_liminf_of_limsup_le hliminf hlimsup'
    have htend_nn : Filter.Tendsto
        (fun α ↦ (P ((fun ω (j : Fin k) ↦ Yα α ω j) ⁻¹' R_open)).toNNReal) l
        (𝓝 ((P ((fun ω (j : Fin k) ↦ Y ω j) ⁻¹' R_open)).toNNReal)) :=
      (ENNReal.tendsto_toNNReal (measure_ne_top P _)).comp htend_enn
    have hbox_meas : MeasurableSet (Set.pi (↑J) (fun i ↦ Set.Ioo (a i) (b i))) :=
      (isOpen_set_pi J.finite_toSet fun _ _ ↦ isOpen_Ioo).measurableSet
    have hμ_eq : ∀ α : I, μ α (Set.pi (↑J) (fun i ↦ Set.Ioo (a i) (b i))) =
        (P ((fun ω (j : Fin k) ↦ Yα α ω j) ⁻¹' R_open)).toNNReal := fun α ↦ by
      change (P.map (Yα α) (Set.pi (↑J) (fun i ↦ Set.Ioo (a i) (b i)))).toNNReal = _
      rw [Measure.map_apply (hYα_m α) hbox_meas, ← hpre_open]
      rfl
    have hν_eq : ν (Set.pi (↑J) (fun i ↦ Set.Ioo (a i) (b i))) =
        (P ((fun ω (j : Fin k) ↦ Y ω j) ⁻¹' R_open)).toNNReal := by
      change (P.map Y (Set.pi (↑J) (fun i ↦ Set.Ioo (a i) (b i)))).toNNReal = _
      rw [Measure.map_apply hY_m hbox_meas, ← hpre_open]
      rfl
    simpa only [hμ_eq, hν_eq] using htend_nn
  have hlim_nnreal : ν G ≤ Filter.liminf (fun α ↦ μ α G) l := by
    refine (le_liminf_iff (isCoboundedUnder_ge_of_le l (x := 1)
        (fun _ ↦ ProbabilityMeasure.apply_le_one _ _))
      (by isBoundedDefault)).2 fun r hr ↦ ?_
    obtain ⟨T, hTS, hT_lt, hTG⟩ := ν.exists_lt_measure_biUnion_of_isOpen hS_basis hG hr
    have hT_lim := hS_pi.tendsto_probabilityMeasure_biUnion hTS hS_meas hS_tendsto
    filter_upwards [(tendsto_order.1 hT_lim).1 r hT_lt] with α hα
    exact hα.trans_le (ProbabilityMeasure.apply_mono _ hTG)
  have hle := ENNReal.coe_mono hlim_nnreal
  rw [ofNNReal_liminf_probabilityMeasure μ G] at hle
  simpa [Function.comp_def, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ν, μ,
    Measure.map_apply hY_m hG.measurableSet,
    Measure.map_apply (hYα_m _) hG.measurableSet] using hle

end FunctionalLimits

namespace ConvexFun

/-- Convergence of the finite-dimensional distributions on a subset `D ⊆ ℝ`
(`Z_α →^{fd}_D Z`): for every `k : ℕ` and every `k`-tuple `t : Fin k → ℝ` in `D`,
`(fun j ↦ Zα α ω (t j)) →ᵈ (fun j ↦ Z ω (t j))` in `Fin k → ℝ` along `l`. -/
def TendstoFidiOn {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω) (D : Set ℝ)
    (Zα : I → Ω → ConvexFun) (l : Filter I) (Z : Ω → ConvexFun) : Prop :=
  ∀ (k : ℕ) (t : Fin k → ℝ), (∀ j : Fin k, t j ∈ D) →
    TendstoInDist P (fun α ω (j : Fin k) ↦ Zα α ω (t j)) l (fun ω (j : Fin k) ↦ Z ω (t j))

theorem tendstoFidiOn_def {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω) (D : Set ℝ)
    (Zα : I → Ω → ConvexFun) (l : Filter I) (Z : Ω → ConvexFun) :
    TendstoFidiOn P D Zα l Z =
      (∀ (k : ℕ) (t : Fin k → ℝ), (∀ j : Fin k, t j ∈ D) →
        TendstoInDist P (fun α ω (j : Fin k) ↦ Zα α ω (t j)) l
          (fun ω (j : Fin k) ↦ Z ω (t j))) := by
  rfl

@[simp, grind =]
theorem tendstoFidiOn_iff {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} {D : Set ℝ}
    {Zα : I → Ω → ConvexFun} {l : Filter I} {Z : Ω → ConvexFun} :
    TendstoFidiOn P D Zα l Z ↔
      ∀ (k : ℕ) (t : Fin k → ℝ), (∀ j : Fin k, t j ∈ D) →
        TendstoInDist P (fun α ω (j : Fin k) ↦ Zα α ω (t j)) l
          (fun ω (j : Fin k) ↦ Z ω (t j)) :=
  Iff.rfl

/-- Functional limit theorem for convex stochastic processes: for convex stochastic processes
`Zα α` and `Z` on a probability space `(Ω, 𝒜, P)` and any countable dense subset `D ⊆ ℝ`,
`Zα →ᵈ Z` in `(ConvexFun, 𝒯)` holds if and only if the finite-dimensional distributions of `Zα` on
`D` converge to those of `Z` (`TendstoFidiOn P D Zα l Z`). -/
theorem tendstoInDist_iff_tendstoFidiOn {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D : Set ℝ} (hD_count : D.Countable) (hD_dense : Dense D)
    {Zα : I → Ω → ConvexFun} {l : Filter I} {Z : Ω → ConvexFun}
    (hZα : ∀ α : I, IsConvexProcess (Zα α)) (hZ : IsConvexProcess Z) :
    TendstoInDist P Zα l Z ↔ TendstoFidiOn P D Zα l Z := by
  constructor
  · intro h k t _
    have hcont : Continuous (fun f : ConvexFun ↦ fun j : Fin k ↦ f (t j)) :=
      continuous_pi fun j ↦ (continuous_eval (t j)).congr fun f ↦ eval_apply (t j) f
    exact h.comp_of_continuous hcont
  · intro hfidi
    obtain ⟨d, hd_eq⟩ := hD_count.exists_eq_range hD_dense.nonempty
    have hd_dense : Dense (Set.range d) := hd_eq ▸ hD_dense
    have hd_mem : ∀ i : ℕ, d i ∈ D := fun i ↦ hd_eq ▸ Set.mem_range_self i
    have hH : TendstoInDist P (fun α ω ↦ denseSeqProj d (Zα α ω)) l
        (fun ω ↦ denseSeqProj d (Z ω)) :=
      tendstoInDist_pi_nat_of_fidi
        (fun α i ↦ by simpa [denseSeqProj_apply] using isConvexProcess_iff.1 (hZα α) (d i))
        (fun i ↦ by simpa [denseSeqProj_apply] using isConvexProcess_iff.1 hZ (d i))
        (fun k ↦ by
          have hk := hfidi k (fun j : Fin k ↦ d j.1) (fun j : Fin k ↦ hd_mem j.1)
          simpa only [denseSeqProj_apply] using hk)
    have hH_coe : TendstoInDist P
        (fun α ω ↦ (denseSeqHomeomorph hd_dense (Zα α ω) : ℕ → ℝ)) l
        (fun ω ↦ (denseSeqHomeomorph hd_dense (Z ω) : ℕ → ℝ)) := by
      simpa only [denseSeqHomeomorph_apply] using hH
    have hR : TendstoInDist P (fun α ω ↦ denseSeqHomeomorph hd_dense (Zα α ω)) l
        (fun ω ↦ denseSeqHomeomorph hd_dense (Z ω)) :=
      tendstoInDist_subtype_iff.2 hH_coe
    simpa only [Homeomorph.symm_apply_apply] using
      hR.comp_of_continuous (continuous_symm_denseSeqHomeomorph hd_dense)

/-! ### Distributional argmin limit theorems and uniqueness comparisons -/

section DistributionalArgmin

/-- For a convex stochastic process `Z` in `S^*`, the uniqueness event
`{ω | Z ω ∈ uniqueMinSet}` belongs to the `σ`-algebra `𝒜` on `Ω`. -/
theorem measurableSet_mem_uniqueMinSet_of_isConvexProcessIn {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → ConvexFun} (hZ : IsConvexProcessIn compactMinSet Z) :
    MeasurableSet {ω : Ω | Z ω ∈ uniqueMinSet} := by
  have heq : {ω : Ω | Z ω ∈ uniqueMinSet} =
      hZ.toSubtype ⁻¹' {f : compactMinSet | f.1 ∈ uniqueMinSet} := by
    ext ω; simp
  rw [heq]
  exact measurableSet_uniqueMinSet_in_compactMinSet.preimage hZ.measurable_toSubtype

private lemma tendstoInDist_toSubtype_of_fidi {Ω I : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Set ConvexFun} {D : Set ℝ}
    (hD_count : D.Countable) (hD_dense : Dense D) {Zα : I → Ω → ConvexFun} {l : Filter I}
    {Z : Ω → ConvexFun} (hZα : ∀ α : I, IsConvexProcessIn U (Zα α))
    (hZ : IsConvexProcessIn U Z) (hfidi : TendstoFidiOn P D Zα l Z) :
    TendstoInDist P (fun α ↦ (hZα α).toSubtype) l hZ.toSubtype := by
  have hC : TendstoInDist P Zα l Z :=
    (tendstoInDist_iff_tendstoFidiOn hD_count hD_dense
      (fun α ↦ (isConvexProcessIn_iff.1 (hZα α)).1) (isConvexProcessIn_iff.1 hZ).1).2 hfidi
  have hC_sub : TendstoInDist P (fun α ω ↦ ((hZα α).toSubtype ω : ConvexFun)) l
      (fun ω ↦ (hZ.toSubtype ω : ConvexFun)) := by
    simpa only [IsConvexProcessIn.coe_toSubtype] using hC
  exact tendstoInDist_subtype_iff.2 hC_sub

/-- If `D ⊆ ℝ` is countable and dense, `Zα α` and `Z` are convex stochastic processes in
`smallestMinSet`, and `Zα` converges to `Z` in finite-dimensional distributions on `D`, then
`σ(Zα) →ᵈ σ(Z)` in `WithUpper ℝ`. -/
theorem tendstoInDist_toUpper_smallestMin_of_fidi {Ω I : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Set ℝ} (hD_count : D.Countable)
    (hD_dense : Dense D) {Zα : I → Ω → ConvexFun} {l : Filter I} {Z : Ω → ConvexFun}
    (hZα : ∀ α : I, IsConvexProcessIn smallestMinSet (Zα α))
    (hZ : IsConvexProcessIn smallestMinSet Z) (hfidi : TendstoFidiOn P D Zα l Z) :
    TendstoInDist P (fun α ω ↦ WithUpper.toUpper (smallestMin ((hZα α).toSubtype ω))) l
      (fun ω ↦ WithUpper.toUpper (smallestMin (hZ.toSubtype ω))) :=
  (tendstoInDist_toSubtype_of_fidi hD_count hD_dense hZα hZ hfidi).comp_of_continuous
    continuous_toUpper_smallestMin

/-- If `D ⊆ ℝ` is countable and dense, `Zα α` and `Z` are convex stochastic processes in
`smallestMinSet`, `Z ω ∈ uniqueMinSet` almost surely, and `Zα` converges to `Z` in
finite-dimensional distributions on `D`, then `σ(Zα) →ᵈ σ(Z)` in `ℝ`. -/
theorem tendstoInDist_smallestMin_of_fidi {Ω I : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Set ℝ} (hD_count : D.Countable)
    (hD_dense : Dense D) {Zα : I → Ω → ConvexFun} {l : Filter I} {Z : Ω → ConvexFun}
    (hZα : ∀ α : I, IsConvexProcessIn smallestMinSet (Zα α))
    (hZ : IsConvexProcessIn smallestMinSet Z) (hu : ∀ᵐ ω ∂P, Z ω ∈ uniqueMinSet)
    (hfidi : TendstoFidiOn P D Zα l Z) :
    TendstoInDist P (fun α ω ↦ smallestMin ((hZα α).toSubtype ω)) l
      (fun ω ↦ smallestMin (hZ.toSubtype ω)) := by
  have hS := tendstoInDist_toSubtype_of_fidi hD_count hD_dense hZα hZ hfidi
  have hσ_meas : Measurable[borel smallestMinSet, borel ℝ] smallestMin := by
    rw [subtype_borel_eq_measurableSpace, ← BorelSpace.measurable_eq (α := ℝ)]
    exact measurable_smallestMin
  refine hS.comp_of_null_discontinuous hσ_meas ?_
  change P {ω : Ω | ¬ ContinuousAt smallestMin (hZ.toSubtype ω)} = 0
  refine measure_mono_null (t := {ω : Ω | Z ω ∉ uniqueMinSet}) (fun ω hdisc hmem ↦ ?_)
    (ae_iff.1 hu)
  exact hdisc (continuousAt_smallestMin_of_mem_uniqueMinSet (by simpa using hmem))

/-- If `D ⊆ ℝ` is countable and dense, `Zα α` are convex stochastic processes in `smallestMinSet`,
`Z` is a convex stochastic process in `compactMinSet` with `Z ω ∈ uniqueMinSet` almost surely, and
`Zα` converges to `Z` in finite-dimensional distributions on `D`, then `σ(Zα) →ᵈ σ(Z)` in `ℝ`. -/
theorem tendstoInDist_smallestMin_of_fidi_of_compactMinSet {Ω I : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Set ℝ} (hD_count : D.Countable)
    (hD_dense : Dense D) {Zα : I → Ω → ConvexFun} {l : Filter I} {Z : Ω → ConvexFun}
    (hZα : ∀ α : I, IsConvexProcessIn smallestMinSet (Zα α))
    (hZ : IsConvexProcessIn compactMinSet Z) (hu : ∀ᵐ ω ∂P, Z ω ∈ uniqueMinSet)
    (hfidi : TendstoFidiOn P D Zα l Z) :
    TendstoInDist P (fun α ω ↦ smallestMin ((hZα α).toSubtype ω)) l
      (fun ω ↦ smallestMin (compactToSmallest (hZ.toSubtype ω))) := by
  have hZS : IsConvexProcessIn smallestMinSet Z :=
    isConvexProcessIn_iff.2 ⟨(isConvexProcessIn_iff.1 hZ).1,
      fun ω ↦ (mem_compactMinSet_iff_mem.1 ((isConvexProcessIn_iff.1 hZ).2 ω)).1⟩
  have heq : (fun ω ↦ smallestMin (compactToSmallest (hZ.toSubtype ω))) =
      (fun ω ↦ smallestMin (hZS.toSubtype ω)) :=
    funext fun ω ↦ congr_arg smallestMin (Subtype.ext (by simp))
  rw [heq]
  exact tendstoInDist_smallestMin_of_fidi hD_count hD_dense hZα hZS hu hfidi

/-- If `D ⊆ ℝ` is countable and dense, `Zα α` and `Z` are convex stochastic processes in
`largestMinSet`, and `Zα` converges to `Z` in finite-dimensional distributions on `D`, then
`τ(Zα) →ᵈ τ(Z)` in `WithLower ℝ`. -/
theorem tendstoInDist_toLower_largestMin_of_fidi {Ω I : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Set ℝ} (hD_count : D.Countable)
    (hD_dense : Dense D) {Zα : I → Ω → ConvexFun} {l : Filter I} {Z : Ω → ConvexFun}
    (hZα : ∀ α : I, IsConvexProcessIn largestMinSet (Zα α))
    (hZ : IsConvexProcessIn largestMinSet Z) (hfidi : TendstoFidiOn P D Zα l Z) :
    TendstoInDist P (fun α ω ↦ WithLower.toLower (largestMin ((hZα α).toSubtype ω))) l
      (fun ω ↦ WithLower.toLower (largestMin (hZ.toSubtype ω))) :=
  (tendstoInDist_toSubtype_of_fidi hD_count hD_dense hZα hZ hfidi).comp_of_continuous
    continuous_toLower_largestMin

/-- If `D ⊆ ℝ` is countable and dense, `Zα α` and `Z` are convex stochastic processes in
`largestMinSet`, `Z ω ∈ uniqueMinSet` almost surely, and `Zα` converges to `Z` in
finite-dimensional distributions on `D`, then `τ(Zα) →ᵈ τ(Z)` in `ℝ`. -/
theorem tendstoInDist_largestMin_of_fidi {Ω I : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Set ℝ} (hD_count : D.Countable)
    (hD_dense : Dense D) {Zα : I → Ω → ConvexFun} {l : Filter I} {Z : Ω → ConvexFun}
    (hZα : ∀ α : I, IsConvexProcessIn largestMinSet (Zα α))
    (hZ : IsConvexProcessIn largestMinSet Z) (hu : ∀ᵐ ω ∂P, Z ω ∈ uniqueMinSet)
    (hfidi : TendstoFidiOn P D Zα l Z) :
    TendstoInDist P (fun α ω ↦ largestMin ((hZα α).toSubtype ω)) l
      (fun ω ↦ largestMin (hZ.toSubtype ω)) := by
  have hS' := tendstoInDist_toSubtype_of_fidi hD_count hD_dense hZα hZ hfidi
  have hτ_meas : Measurable[borel largestMinSet, borel ℝ] largestMin := by
    rw [subtype_borel_eq_measurableSpace, ← BorelSpace.measurable_eq (α := ℝ)]
    exact measurable_largestMin
  refine hS'.comp_of_null_discontinuous hτ_meas ?_
  change P {ω : Ω | ¬ ContinuousAt largestMin (hZ.toSubtype ω)} = 0
  refine measure_mono_null (t := {ω : Ω | Z ω ∉ uniqueMinSet}) (fun ω hdisc hmem ↦ ?_)
    (ae_iff.1 hu)
  exact hdisc (continuousAt_largestMin_of_mem_uniqueMinSet (by simpa using hmem))

/-- If `D ⊆ ℝ` is countable and dense, `Zα α` are convex stochastic processes in `largestMinSet`,
`Z` is a convex stochastic process in `compactMinSet` with `Z ω ∈ uniqueMinSet` almost surely, and
`Zα` converges to `Z` in finite-dimensional distributions on `D`, then `τ(Zα) →ᵈ τ(Z)` in `ℝ`. -/
theorem tendstoInDist_largestMin_of_fidi_of_compactMinSet {Ω I : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Set ℝ} (hD_count : D.Countable)
    (hD_dense : Dense D) {Zα : I → Ω → ConvexFun} {l : Filter I} {Z : Ω → ConvexFun}
    (hZα : ∀ α : I, IsConvexProcessIn largestMinSet (Zα α))
    (hZ : IsConvexProcessIn compactMinSet Z) (hu : ∀ᵐ ω ∂P, Z ω ∈ uniqueMinSet)
    (hfidi : TendstoFidiOn P D Zα l Z) :
    TendstoInDist P (fun α ω ↦ largestMin ((hZα α).toSubtype ω)) l
      (fun ω ↦ largestMin (compactToLargest (hZ.toSubtype ω))) := by
  have hZL : IsConvexProcessIn largestMinSet Z :=
    isConvexProcessIn_iff.2 ⟨(isConvexProcessIn_iff.1 hZ).1,
      fun ω ↦ (mem_compactMinSet_iff_mem.1 ((isConvexProcessIn_iff.1 hZ).2 ω)).2⟩
  have heq : (fun ω ↦ largestMin (compactToLargest (hZ.toSubtype ω))) =
      (fun ω ↦ largestMin (hZL.toSubtype ω)) :=
    funext fun ω ↦ congr_arg largestMin (Subtype.ext (by simp))
  rw [heq]
  exact tendstoInDist_largestMin_of_fidi hD_count hD_dense hZα hZL hu hfidi

/-- If `D ⊆ ℝ` is countable and dense, `Zα α` and `Z` are convex stochastic processes in
`compactMinSet`, `ξ : compactMinSet → ℝ` is any measurable argmin selection, and `Zα` converges to
`Z` in finite-dimensional distributions on `D`, then `ξ(Zα) →ᵈ σ(Z)` in `WithUpper ℝ` and
`ξ(Zα) →ᵈ τ(Z)` in `WithLower ℝ`. -/
theorem tendstoInDist_toUpper_and_toLower_argminSelection_of_fidi {Ω I : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {D : Set ℝ}
    (hD_count : D.Countable) (hD_dense : Dense D) {ξ : compactMinSet → ℝ}
    (hξ : IsMeasurableArgminSelection ξ) {Zα : I → Ω → ConvexFun} {l : Filter I}
    {Z : Ω → ConvexFun} (hZα : ∀ α : I, IsConvexProcessIn compactMinSet (Zα α))
    (hZ : IsConvexProcessIn compactMinSet Z) (hfidi : TendstoFidiOn P D Zα l Z) :
    TendstoInDist P (fun α ω ↦ WithUpper.toUpper (ξ ((hZα α).toSubtype ω))) l
        (fun ω ↦ WithUpper.toUpper (smallestMin (compactToSmallest (hZ.toSubtype ω)))) ∧
      TendstoInDist P (fun α ω ↦ WithLower.toLower (ξ ((hZα α).toSubtype ω))) l
        (fun ω ↦ WithLower.toLower (largestMin (compactToLargest (hZ.toSubtype ω)))) := by
  have hZαS : ∀ α : I, IsConvexProcessIn smallestMinSet (Zα α) := fun α ↦
    isConvexProcessIn_iff.2 ⟨(isConvexProcessIn_iff.1 (hZα α)).1,
      fun ω ↦ (mem_compactMinSet_iff_mem.1 ((isConvexProcessIn_iff.1 (hZα α)).2 ω)).1⟩
  have hZS : IsConvexProcessIn smallestMinSet Z :=
    isConvexProcessIn_iff.2 ⟨(isConvexProcessIn_iff.1 hZ).1,
      fun ω ↦ (mem_compactMinSet_iff_mem.1 ((isConvexProcessIn_iff.1 hZ).2 ω)).1⟩
  have hZαL : ∀ α : I, IsConvexProcessIn largestMinSet (Zα α) := fun α ↦
    isConvexProcessIn_iff.2 ⟨(isConvexProcessIn_iff.1 (hZα α)).1,
      fun ω ↦ (mem_compactMinSet_iff_mem.1 ((isConvexProcessIn_iff.1 (hZα α)).2 ω)).2⟩
  have hZL : IsConvexProcessIn largestMinSet Z :=
    isConvexProcessIn_iff.2 ⟨(isConvexProcessIn_iff.1 hZ).1,
      fun ω ↦ (mem_compactMinSet_iff_mem.1 ((isConvexProcessIn_iff.1 hZ).2 ω)).2⟩
  have hξ_meas : ∀ α : I, Measurable (fun ω ↦ ξ ((hZα α).toSubtype ω)) := fun α ↦
    measurable_argminSelection_of_isConvexProcessIn (hZα α) hξ
  have hup_σ := tendstoInDist_toUpper_smallestMin_of_fidi hD_count hD_dense hZαS hZS hfidi
  have hlow_τ := tendstoInDist_toLower_largestMin_of_fidi hD_count hD_dense hZαL hZL hfidi
  have heq_ZS : (fun ω ↦ WithUpper.toUpper (smallestMin (compactToSmallest (hZ.toSubtype ω)))) =
      (fun ω ↦ WithUpper.toUpper (smallestMin (hZS.toSubtype ω))) :=
    funext fun ω ↦ congr_arg WithUpper.toUpper (congr_arg smallestMin (Subtype.ext (by simp)))
  have heq_ZL : (fun ω ↦ WithLower.toLower (largestMin (compactToLargest (hZ.toSubtype ω)))) =
      (fun ω ↦ WithLower.toLower (largestMin (hZL.toSubtype ω))) :=
    funext fun ω ↦ congr_arg WithLower.toLower (congr_arg largestMin (Subtype.ext (by simp)))
  rw [heq_ZS, heq_ZL]
  refine ⟨hup_σ.mono_toUpper_seq hξ_meas (Eventually.of_forall fun α ↦
      Eventually.of_forall fun ω ↦ ?_),
    hlow_τ.mono_toLower_seq hξ_meas (Eventually.of_forall fun α ↦
      Eventually.of_forall fun ω ↦ ?_)⟩
  · have hcs : (hZαS α).toSubtype ω = compactToSmallest ((hZα α).toSubtype ω) :=
      Subtype.ext (by simp)
    change smallestMin ((hZαS α).toSubtype ω) ≤ ξ ((hZα α).toSubtype ω)
    rw [hcs]
    exact smallestMin_le_of_argminSelection hξ ((hZα α).toSubtype ω)
  · have hcl : (hZαL α).toSubtype ω = compactToLargest ((hZα α).toSubtype ω) :=
      Subtype.ext (by simp)
    change ξ ((hZα α).toSubtype ω) ≤ largestMin ((hZαL α).toSubtype ω)
    rw [hcl]
    exact le_largestMin_of_argminSelection hξ ((hZα α).toSubtype ω)

/-- If `D ⊆ ℝ` is countable and dense, `Zα α` and `Z` are convex stochastic processes in
`compactMinSet`, `ξ : compactMinSet → ℝ` is a measurable argmin selection, `Zα` converges to `Z` in
finite-dimensional distributions on `D`, and `σ(Z)` and `τ(Z)` have the same pushforward measure
under `P`, then `ξ(Zα) →ᵈ σ(Z)` in `ℝ`. -/
theorem tendstoInDist_argminSelection_of_fidi_of_map_eq {Ω I : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Set ℝ} (hD_count : D.Countable)
    (hD_dense : Dense D) {ξ : compactMinSet → ℝ} (hξ : IsMeasurableArgminSelection ξ)
    {Zα : I → Ω → ConvexFun} {l : Filter I} {Z : Ω → ConvexFun}
    (hZα : ∀ α : I, IsConvexProcessIn compactMinSet (Zα α))
    (hZ : IsConvexProcessIn compactMinSet Z)
    (hdist : P.map (fun ω ↦ smallestMin (compactToSmallest (hZ.toSubtype ω))) =
      P.map (fun ω ↦ largestMin (compactToLargest (hZ.toSubtype ω))))
    (hfidi : TendstoFidiOn P D Zα l Z) :
    TendstoInDist P (fun α ω ↦ ξ ((hZα α).toSubtype ω)) l
      (fun ω ↦ smallestMin (compactToSmallest (hZ.toSubtype ω))) := by
  obtain ⟨hup, hlow_τ⟩ :=
    tendstoInDist_toUpper_and_toLower_argminSelection_of_fidi hD_count hD_dense hξ hZα hZ hfidi
  have hσ_meas : Measurable (fun ω ↦ smallestMin (compactToSmallest (hZ.toSubtype ω))) :=
    (measurable_smallestMin.comp measurable_compactToSmallest).comp hZ.measurable_toSubtype
  have hτ_meas : Measurable (fun ω ↦ largestMin (compactToLargest (hZ.toSubtype ω))) :=
    (measurable_largestMin.comp measurable_compactToLargest).comp hZ.measurable_toSubtype
  have hlow_σ : TendstoInDist P (fun α ω ↦ WithLower.toLower (ξ ((hZα α).toSubtype ω))) l
      (fun ω ↦ WithLower.toLower (smallestMin (compactToSmallest (hZ.toSubtype ω)))) := by
    obtain ⟨hξ_m, _, hlt_τ⟩ := tendstoInDist_toLower_iff.1 hlow_τ
    refine tendstoInDist_toLower_iff.2 ⟨hξ_m, hσ_meas, fun x ↦ ?_⟩
    have heq : P {ω | smallestMin (compactToSmallest (hZ.toSubtype ω)) < x} =
        P {ω | largestMin (compactToLargest (hZ.toSubtype ω)) < x} := by
      have hmap := congr_arg (fun μ : Measure ℝ ↦ μ (Set.Iio x)) hdist
      rw [Measure.map_apply hσ_meas measurableSet_Iio,
        Measure.map_apply hτ_meas measurableSet_Iio] at hmap
      exact hmap
    exact heq.le.trans (hlt_τ x)
  exact tendstoInDist_toUpper_and_toLower_iff.1 ⟨hup, hlow_σ⟩

/-- If `D ⊆ ℝ` is countable and dense, `Zα α` and `Z` are convex stochastic processes in
`compactMinSet`, `ξ : compactMinSet → ℝ` is a measurable argmin selection, `Zα` converges to `Z` in
finite-dimensional distributions on `D`, and `σ(Z)` and `τ(Z)` are identically distributed under
`P` (`ProbabilityTheory.IdentDistrib`), then `ξ(Zα) →ᵈ σ(Z)` in `ℝ`. -/
theorem tendstoInDist_argminSelection_of_fidi_of_identDistrib {Ω I : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Set ℝ} (hD_count : D.Countable)
    (hD_dense : Dense D) {ξ : compactMinSet → ℝ} (hξ : IsMeasurableArgminSelection ξ)
    {Zα : I → Ω → ConvexFun} {l : Filter I} {Z : Ω → ConvexFun}
    (hZα : ∀ α : I, IsConvexProcessIn compactMinSet (Zα α))
    (hZ : IsConvexProcessIn compactMinSet Z)
    (hdist : ProbabilityTheory.IdentDistrib
      (fun ω ↦ smallestMin (compactToSmallest (hZ.toSubtype ω)))
      (fun ω ↦ largestMin (compactToLargest (hZ.toSubtype ω))) P P)
    (hfidi : TendstoFidiOn P D Zα l Z) :
    TendstoInDist P (fun α ω ↦ ξ ((hZα α).toSubtype ω)) l
      (fun ω ↦ smallestMin (compactToSmallest (hZ.toSubtype ω))) :=
  tendstoInDist_argminSelection_of_fidi_of_map_eq hD_count hD_dense hξ hZα hZ hdist.map_eq hfidi

/-- For a convex stochastic process `Z` in `S^*`, `Z ω ∈ uniqueMinSet` a.s. holds if and only if
`σ(Z) = τ(Z)` a.s. -/
theorem ae_mem_uniqueMinSet_iff_smallestMin_ae_eq_largestMin {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ConvexFun} (hZ : IsConvexProcessIn compactMinSet Z) :
    (∀ᵐ ω ∂P, Z ω ∈ uniqueMinSet) ↔
      (fun ω ↦ smallestMin (compactToSmallest (hZ.toSubtype ω))) =ᵐ[P]
        (fun ω ↦ largestMin (compactToLargest (hZ.toSubtype ω))) :=
  eventually_congr (Eventually.of_forall fun ω ↦ by
    simpa only [IsConvexProcessIn.coe_toSubtype] using
      mem_uniqueMinSet_iff_smallestMin_eq_largestMin (hZ.toSubtype ω))

/-- Almost-sure uniqueness `Z ω ∈ uniqueMinSet` a.s. implies distributional equality
`P.map σ(Z) = P.map τ(Z)`. -/
theorem map_smallestMin_eq_map_largestMin_of_ae_mem_uniqueMinSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ConvexFun} (hZ : IsConvexProcessIn compactMinSet Z)
    (hu : ∀ᵐ ω ∂P, Z ω ∈ uniqueMinSet) :
    P.map (fun ω ↦ smallestMin (compactToSmallest (hZ.toSubtype ω))) =
      P.map (fun ω ↦ largestMin (compactToLargest (hZ.toSubtype ω))) :=
  Measure.map_congr ((ae_mem_uniqueMinSet_iff_smallestMin_ae_eq_largestMin hZ).1 hu)

/-- For a convex stochastic process `Z` in `compactMinSet`, if `σ(Z)` and `τ(Z)` are `P`-integrable
and have the same pushforward measure (`P.map σ(Z) = P.map τ(Z)`), then `Z ω ∈ uniqueMinSet` almost
surely. -/
theorem ae_mem_uniqueMinSet_of_map_smallestMin_eq_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ConvexFun} (hZ : IsConvexProcessIn compactMinSet Z)
    (hσ_int : Integrable (fun ω ↦ smallestMin (compactToSmallest (hZ.toSubtype ω))) P)
    (hτ_int : Integrable (fun ω ↦ largestMin (compactToLargest (hZ.toSubtype ω))) P)
    (hdist : P.map (fun ω ↦ smallestMin (compactToSmallest (hZ.toSubtype ω))) =
      P.map (fun ω ↦ largestMin (compactToLargest (hZ.toSubtype ω)))) :
    ∀ᵐ ω ∂P, Z ω ∈ uniqueMinSet := by
  let σZ : Ω → ℝ := fun ω ↦ smallestMin (compactToSmallest (hZ.toSubtype ω))
  let τZ : Ω → ℝ := fun ω ↦ largestMin (compactToLargest (hZ.toSubtype ω))
  have hid : ProbabilityTheory.IdentDistrib σZ τZ P P :=
    ⟨hσ_int.aemeasurable, hτ_int.aemeasurable, hdist⟩
  have hint_zero : ∫ ω, (τZ ω - σZ ω) ∂P = 0 := by
    rw [integral_sub hτ_int hσ_int, hid.integral_eq, sub_self]
  have hnonneg : 0 ≤ fun ω ↦ τZ ω - σZ ω := fun ω ↦
    sub_nonneg.2 (smallestMin_le_largestMin (hZ.toSubtype ω))
  have hae_zero : (fun ω ↦ τZ ω - σZ ω) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg hnonneg (hτ_int.sub hσ_int)).1 hint_zero
  exact (ae_mem_uniqueMinSet_iff_smallestMin_ae_eq_largestMin hZ).2
    (hae_zero.mono fun _ hω ↦ (sub_eq_zero.1 hω).symm)

/-- Concrete non-vacuity benchmark on `(ℝ, ProbabilityTheory.gaussianReal 0 1)` jointly inhabiting:
1. Finite-dimensional convergence `TendstoFidiOn` on `ℚ` for both the non-unique flat-tube process
   sequence `gaussianPerturbedFlatTubeSeq → gaussianFlatTubeProcess` and the unique quadratic
   process sequence `gaussianPerturbedSqSubSeq → gaussianSqSubProcess`;
2. Order-topological distributional convergence of the midpoint selection into `WithUpper ℝ` and
   `WithLower ℝ` on the genuinely non-unique limit (`P {ω | Z ω ∈ uniqueMinSet} = 0`);
3. Euclidean `(ℝ, 𝒪_n)` distributional convergence of the midpoint selection on the unique limit. -/
theorem gaussian_distributional_argmin_witness :
    let P := ProbabilityTheory.gaussianReal 0 1
    let hZ_sq := isConvexProcessIn_gaussianSqSub
    let hZ_ft := isConvexProcessIn_gaussianFlatTube
    let hZn_sq := isConvexProcessIn_gaussianPerturbedSqSub
    let hZn_ft := isConvexProcessIn_gaussianPerturbedFlatTube
    let D : Set ℝ := Set.range ((↑) : ℚ → ℝ)
    let mid : compactMinSet → ℝ := fun f ↦
      (smallestMin (compactToSmallest f) + largestMin (compactToLargest f)) / 2
    TendstoFidiOn P D gaussianPerturbedFlatTubeSeq Filter.atTop gaussianFlatTubeProcess ∧
      TendstoFidiOn P D gaussianPerturbedSqSubSeq Filter.atTop gaussianSqSubProcess ∧
      P {ω : ℝ | gaussianFlatTubeProcess ω ∈ uniqueMinSet} = 0 ∧
      TendstoInDist P (fun n ω ↦ WithUpper.toUpper (mid ((hZn_ft n).toSubtype ω))) Filter.atTop
        (fun ω ↦ WithUpper.toUpper (smallestMin (compactToSmallest (hZ_ft.toSubtype ω)))) ∧
      TendstoInDist P (fun n ω ↦ WithLower.toLower (mid ((hZn_ft n).toSubtype ω))) Filter.atTop
        (fun ω ↦ WithLower.toLower (largestMin (compactToLargest (hZ_ft.toSubtype ω)))) ∧
      TendstoInDist P (fun n ω ↦ mid ((hZn_sq n).toSubtype ω)) Filter.atTop
        (fun ω ↦ smallestMin (compactToSmallest (hZ_sq.toSubtype ω))) := by
  intro P hZ_sq hZ_ft hZn_sq hZn_ft D mid
  have hD_count : D.Countable := Set.countable_range _
  have hD_dense : Dense D := Rat.denseRange_cast
  have hinv_zero : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [one_div] using h1
  have hfidi_ft :
      TendstoFidiOn P D gaussianPerturbedFlatTubeSeq Filter.atTop gaussianFlatTubeProcess := by
    intro k t _
    have hZα_m : ∀ n : ℕ, Measurable (fun ω (j : Fin k) ↦ gaussianPerturbedFlatTubeSeq n ω (t j)) :=
      fun n ↦ Measurable.of_eval fun j ↦
        isConvexProcess_iff.1 (isConvexProcessIn_iff.1 (hZn_ft n)).1 (t j)
    have hZ_m : Measurable (fun ω (j : Fin k) ↦ gaussianFlatTubeProcess ω (t j)) :=
      Measurable.of_eval fun j ↦
        isConvexProcess_iff.1 (isConvexProcessIn_iff.1 hZ_ft).1 (t j)
    refine (tendstoInDist_iff_tendstoInDistribution hZα_m hZ_m).2 ?_
    refine MeasureTheory.tendstoInDistribution_of_ae_tendsto
      (fun n ↦ (hZα_m n).aemeasurable) hZ_m.aemeasurable (Eventually.of_forall fun ω ↦ ?_)
    refine tendsto_pi_nhds.2 fun j ↦ ?_
    simp only [gaussianPerturbedFlatTubeSeq_apply, gaussianFlatTubeProcess_apply]
    have hshift : Filter.Tendsto (fun n : ℕ ↦ ω + ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 (ω + 0)) :=
      tendsto_const_nhds.add hinv_zero
    rw [add_zero] at hshift
    exact tendsto_const_nhds.max (((tendsto_const_nhds.sub hshift).abs).sub tendsto_const_nhds)
  have hfidi_sq :
      TendstoFidiOn P D gaussianPerturbedSqSubSeq Filter.atTop gaussianSqSubProcess := by
    intro k t _
    have hZα_m : ∀ n : ℕ, Measurable (fun ω (j : Fin k) ↦ gaussianPerturbedSqSubSeq n ω (t j)) :=
      fun n ↦ Measurable.of_eval fun j ↦
        isConvexProcess_iff.1 (isConvexProcessIn_iff.1 (hZn_sq n)).1 (t j)
    have hZ_m : Measurable (fun ω (j : Fin k) ↦ gaussianSqSubProcess ω (t j)) :=
      Measurable.of_eval fun j ↦
        isConvexProcess_iff.1 (isConvexProcessIn_iff.1 hZ_sq).1 (t j)
    refine (tendstoInDist_iff_tendstoInDistribution hZα_m hZ_m).2 ?_
    refine MeasureTheory.tendstoInDistribution_of_ae_tendsto
      (fun n ↦ (hZα_m n).aemeasurable) hZ_m.aemeasurable (Eventually.of_forall fun ω ↦ ?_)
    refine tendsto_pi_nhds.2 fun j ↦ ?_
    simp only [gaussianPerturbedSqSubSeq_apply, gaussianSqSubProcess_apply]
    have hshift : Filter.Tendsto (fun n : ℕ ↦ ω + ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 (ω + 0)) :=
      tendsto_const_nhds.add hinv_zero
    rw [add_zero] at hshift
    exact (tendsto_const_nhds.sub hshift).pow 2
  have hft_not_unique : P {ω : ℝ | gaussianFlatTubeProcess ω ∈ uniqueMinSet} = 0 := by
    have hempty : {ω : ℝ | gaussianFlatTubeProcess ω ∈ uniqueMinSet} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hu
      have hu_sub : (hZ_ft.toSubtype ω).1 ∈ uniqueMinSet := by simpa using hu
      have heq := (mem_uniqueMinSet_iff_smallestMin_eq_largestMin (hZ_ft.toSubtype ω)).1 hu_sub
      have hcs : compactToSmallest (hZ_ft.toSubtype ω) =
          ⟨flatTube ω 1, flatTube_mem_smallestMinSet ω 1 zero_le_one⟩ :=
        Subtype.ext (by simp [gaussianFlatTubeProcess_def])
      have hcl : compactToLargest (hZ_ft.toSubtype ω) =
          ⟨flatTube ω 1, flatTube_mem_largestMinSet ω 1 zero_le_one⟩ :=
        Subtype.ext (by simp [gaussianFlatTubeProcess_def])
      rw [hcs, hcl, smallestMin_flatTube ω 1 zero_le_one, largestMin_flatTube ω 1 zero_le_one]
        at heq
      linarith
    rw [hempty, measure_empty]
  obtain ⟨hup_ft, hlow_ft⟩ :=
    tendstoInDist_toUpper_and_toLower_argminSelection_of_fidi hD_count hD_dense
      isMeasurableArgminSelection_midpoint hZn_ft hZ_ft hfidi_ft
  have hu_sq : ∀ᵐ ω ∂P, gaussianSqSubProcess ω ∈ uniqueMinSet :=
    Eventually.of_forall fun ω ↦ by rw [gaussianSqSubProcess_def]; exact sqSub_mem_uniqueMinSet ω
  have hmid_sq :=
    tendstoInDist_argminSelection_of_fidi_of_map_eq hD_count hD_dense
      isMeasurableArgminSelection_midpoint hZn_sq hZ_sq
      (map_smallestMin_eq_map_largestMin_of_ae_mem_uniqueMinSet hZ_sq hu_sq) hfidi_sq
  exact ⟨hfidi_ft, hfidi_sq, hft_not_unique, hup_ft, hlow_ft, hmid_sq⟩

end DistributionalArgmin

end ConvexFun

end Papers.arxiv_2306_08358
