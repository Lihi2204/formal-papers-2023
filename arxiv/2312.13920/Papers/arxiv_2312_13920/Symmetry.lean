module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sophie Grivaux, Étienne Matheron, Quentin Menet,
"Orthogonality of invariant measures for weighted shifts", arXiv:2312.13920 (v1),
https://arxiv.org/abs/2312.13920. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Field.UnitBall
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2312_13920.Defs

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Invariant Measures with Symmetry Properties

This module formalizes group-averaged symmetrization of Borel probability measures on Polish spaces
and its applications to continuous linear operators and weighted backward shifts on
$\ell^p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$, $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$).

Given a topological group $G$ equipped with a probability Haar measure $\mu_G$ acting continuously
on a Polish Borel space $X$, averaging a $T$-invariant probability measure $m$ along $G$ via
$\widetilde{m} = (\mu_G \otimes m).\mathrm{map}((g, x) \mapsto g \cdot x)$ yields a $G$-invariant
probability measure. Whenever $T(g \cdot x) = \beta(g) \cdot T(x)$ for a continuous
$\mu_G$-preserving map $\beta : G \to G$, compactness of $G$ and full support of $\mu_G$ force
$\beta$ to be surjective, making $\widetilde{m}$ invariant under both $x \mapsto g \cdot T(x)$ and
$x \mapsto T(g \cdot x)$ for every $g \in G$.

## Main declarations

- `negSymmMeasure`, `negSymmMeasure_def`, `isProbabilityMeasure_negSymmMeasure`,
  `map_neg_negSymmMeasure`, `negSymmMeasure_singleton_zero`, `negSymmMeasure_ne_dirac_zero`,
  `measurePreserving_negSymmMeasure`, `measurePreserving_neg_comp_negSymmMeasure`,
  `negSymmMeasure_operator_invariant`: negation-symmetrization
  $\widetilde{m} = \frac{1}{2}(m + m.\mathrm{map}(-\cdot))$ of invariant measures.
- `symmMeasure`, `symmMeasure_def`, `isProbabilityMeasure_symmMeasure`, `symmMeasure_apply`,
  `lintegral_symmMeasure`,
  `symmMeasure_eq_zero_iff`, `symmMeasure_singleton_eq_of_fixed`, `isOpenPosMeasure_symmMeasure`,
  `absolutelyContinuous_symmMeasure`, `not_mutuallySingular_symmMeasure`: group-averaged measure
  pushforward and preservation of full support, fixed-point mass, absolute continuity, and
  non-orthogonality.
- `compactHaarProb`, `surjective_of_measurePreserving_of_isOpenPosMeasure`,
  `measurePreserving_smul_symmMeasure`, `measurePreserving_smul_comp_symmMeasure`,
  `measurePreserving_comp_smul_symmMeasure`, `symmMeasure_invariant`: compact-group Haar averaging
  invariance under $\beta$-twisted continuous dynamics.
- `symmMeasure_equiv_of_commute`, `symmMeasure_not_mutuallySingular_of_commute`,
  `exists_smul_invariant_equiv_of_commute`,
  `exists_smul_invariant_not_mutuallySingular_of_commute`: upgrading equivalent or non-orthogonal
  invariant measures to $G$-invariant ones not charging a fixed point $x_0$.
- `exists_invariant_of_norm_eq_smul`: unimodular scalar averaging turning a non-trivial
  $(\kappa \cdot T)$-invariant measure into a non-trivial measure invariant under $a \cdot T$ for
  all $\|a\| = \|\kappa\|$.
- `exists_isOpenPosMeasure_shift_invariant_of_norm_eq`, `isometric_conj_shift_iff_norm_eq`,
  `isometric_conj_weightedShiftCLM_iff_norm_eq`: coordinatewise unimodular torus averaging on
  $\ell^p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$) producing a full-support measure
  simultaneously invariant under all weighted backward shifts with the same weight moduli, together
  with the isometric similarity characterization of equal weight moduli.

## Source correspondence

Corresponds to Section 6.1 (`\label{add}`) of `arXiv:2312.13920v1`:

- Section 6.1 negation-symmetrization remark (lines 1256–1257): `negSymmMeasure`,
  `map_neg_negSymmMeasure`, `measurePreserving_negSymmMeasure`,
  `measurePreserving_neg_comp_negSymmMeasure`, `negSymmMeasure_operator_invariant`.
- Proposition `\label{symm}` (lines 1259–1273):
  `surjective_of_measurePreserving_of_isOpenPosMeasure`, `measurePreserving_smul_symmMeasure`,
  `measurePreserving_smul_comp_symmMeasure`, `measurePreserving_comp_smul_symmMeasure`,
  `symmMeasure_invariant`.
- First Corollary to Proposition `symm` (lines 1275–1282): `symmMeasure_equiv_of_commute`,
  `symmMeasure_not_mutuallySingular_of_commute`, `exists_smul_invariant_equiv_of_commute`,
  `exists_smul_invariant_not_mutuallySingular_of_commute`.
- Second Corollary to Proposition `symm` (lines 1285–1288): `exists_invariant_of_norm_eq_smul`.
- Corollary `\label{unitary}` core and Section 6.1 isometric similarity remark (lines 1290–1297):
  `exists_isOpenPosMeasure_shift_invariant_of_norm_eq`, `isometric_conj_shift_iff_norm_eq`,
  `isometric_conj_weightedShiftCLM_iff_norm_eq`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_13920

private lemma eq_dirac_iff_measure_singleton_eq_one {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ : Measure X} [IsProbabilityMeasure μ] (x₀ : X) :
    μ = Measure.dirac x₀ ↔ μ {x₀} = 1 := by
  refine ⟨fun h ↦ by simp [h], fun hx₀ ↦ Measure.ext fun A hA ↦ ?_⟩
  have hcompl : μ {x₀}ᶜ = 0 := by
    rw [measure_compl (measurableSet_singleton x₀) (measure_ne_top μ _), measure_univ, hx₀,
      tsub_self]
  by_cases hxA : x₀ ∈ A
  · rw [Measure.dirac_apply' _ hA, Set.indicator_of_mem hxA, Pi.one_apply]
    exact le_antisymm prob_le_one (hx₀ ▸ measure_mono (Set.singleton_subset_iff.2 hxA))
  · rw [Measure.dirac_apply' _ hA, Set.indicator_of_notMem hxA]
    exact nonpos_iff_eq_zero.1
      ((measure_mono (t := {x₀}ᶜ) fun y hy (hyeq : y = x₀) ↦ hxA (hyeq ▸ hy)).trans_eq hcompl)

/-! ### Negation-symmetrization of measures -/

section NegSymm

/-- The negation-symmetrization $\widetilde{m} = \frac{1}{2}(m + m.\mathrm{map}(-\cdot))$ of a
measure $m$ on a space equipped with negation. -/
noncomputable def negSymmMeasure {X : Type*} [MeasurableSpace X] [Neg X]
    (m : Measure X) : Measure X :=
  (2 : ℝ≥0∞)⁻¹ • (m + m.map Neg.neg)

/-- Unfolding identity for `negSymmMeasure`. -/
theorem negSymmMeasure_def {X : Type*} [MeasurableSpace X] [Neg X] (m : Measure X) :
    negSymmMeasure m = (2 : ℝ≥0∞)⁻¹ • (m + m.map Neg.neg) := rfl

/-- Evaluation of `negSymmMeasure` on a measurable set. -/
@[simp]
theorem negSymmMeasure_apply {X : Type*} [MeasurableSpace X] [Neg X] [MeasurableNeg X]
    (m : Measure X) {A : Set X} (hA : MeasurableSet A) :
    negSymmMeasure m A = (2 : ℝ≥0∞)⁻¹ * (m A + m (Neg.neg ⁻¹' A)) := by
  simp only [negSymmMeasure, smul_apply, FunLike.coe_add, Pi.add_apply,
    Measure.map_apply measurable_neg hA, smul_eq_mul]

/-- If `m` is a probability measure and negation is measurable, `negSymmMeasure m` is a probability
measure. -/
theorem isProbabilityMeasure_negSymmMeasure {X : Type*} [MeasurableSpace X] [Neg X]
    [MeasurableNeg X] (m : Measure X) [IsProbabilityMeasure m] :
    IsProbabilityMeasure (negSymmMeasure m) := by
  refine ⟨?_⟩
  rw [negSymmMeasure_apply m MeasurableSet.univ, Set.preimage_univ, measure_univ,
    one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Typeclass instance registering `negSymmMeasure m` as a probability measure. -/
instance instIsProbabilityMeasureNegSymmMeasure {X : Type*} [MeasurableSpace X] [Neg X]
    [MeasurableNeg X] (m : Measure X) [IsProbabilityMeasure m] :
    IsProbabilityMeasure (negSymmMeasure m) :=
  isProbabilityMeasure_negSymmMeasure m

/-- For an involutive measurable negation, `negSymmMeasure m` is symmetric under `x ↦ -x`. -/
@[simp]
theorem map_neg_negSymmMeasure {X : Type*} [MeasurableSpace X] [InvolutiveNeg X]
    [MeasurableNeg X] (m : Measure X) :
    (negSymmMeasure m).map Neg.neg = negSymmMeasure m := by
  ext A hA
  rw [Measure.map_apply measurable_neg hA, negSymmMeasure_apply m (measurable_neg hA),
    negSymmMeasure_apply m hA]
  have hpre : Neg.neg ⁻¹' (Neg.neg ⁻¹' A) = A := by ext x; simp
  rw [hpre, add_comm]

/-- Negation is measure-preserving with respect to `negSymmMeasure m`. -/
theorem measurePreserving_neg_negSymmMeasure {X : Type*} [MeasurableSpace X] [InvolutiveNeg X]
    [MeasurableNeg X] (m : Measure X) :
    MeasurePreserving Neg.neg (negSymmMeasure m) (negSymmMeasure m) :=
  ⟨measurable_neg, map_neg_negSymmMeasure m⟩

/-- `negSymmMeasure m` assigns equal measure to `Neg.neg ⁻¹' A` and `A` for every measurable set
`A`. -/
theorem negSymmMeasure_preimage_neg {X : Type*} [MeasurableSpace X] [InvolutiveNeg X]
    [MeasurableNeg X] (m : Measure X) {A : Set X} (hA : MeasurableSet A) :
    negSymmMeasure m (Neg.neg ⁻¹' A) = negSymmMeasure m A := by
  rw [← Measure.map_apply measurable_neg hA, map_neg_negSymmMeasure]

/-- On an additive group with measurable negation and measurable singletons, `negSymmMeasure m`
assigns the same mass to `{0}` as `m`. -/
theorem negSymmMeasure_singleton_zero {X : Type*} [MeasurableSpace X] [AddGroup X]
    [MeasurableNeg X] [MeasurableSingletonClass X] (m : Measure X) :
    negSymmMeasure m {0} = m {0} := by
  have h0 : Neg.neg ⁻¹' ({0} : Set X) = {0} := by ext x; simp
  rw [negSymmMeasure_apply m (measurableSet_singleton 0), h0, ← two_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- If `m` is a probability measure different from `Measure.dirac 0`, then `negSymmMeasure m` is
also different from `Measure.dirac 0`. -/
theorem negSymmMeasure_ne_dirac_zero {X : Type*} [MeasurableSpace X] [AddGroup X]
    [MeasurableNeg X] [MeasurableSingletonClass X] {m : Measure X} [IsProbabilityMeasure m]
    (hm : m ≠ Measure.dirac 0) : negSymmMeasure m ≠ Measure.dirac 0 := by
  rwa [Ne, eq_dirac_iff_measure_singleton_eq_one, negSymmMeasure_singleton_zero,
    ← eq_dirac_iff_measure_singleton_eq_one]

/-- If `m` is `T`-invariant and `T` commutes with negation, then `negSymmMeasure m` is
`T`-invariant. -/
theorem measurePreserving_negSymmMeasure {X : Type*} [MeasurableSpace X] [InvolutiveNeg X]
    [MeasurableNeg X] {T : X → X} {m : Measure X} (hm : MeasurePreserving T m m)
    (hT : ∀ x, T (-x) = -T x) :
    MeasurePreserving T (negSymmMeasure m) (negSymmMeasure m) := by
  refine ⟨hm.measurable, Measure.ext fun A hA ↦ ?_⟩
  have hcomm : Neg.neg ⁻¹' (T ⁻¹' A) = T ⁻¹' (Neg.neg ⁻¹' A) := by
    ext x; simp only [Set.mem_preimage, hT]
  rw [Measure.map_apply hm.measurable hA, negSymmMeasure_apply m (hm.measurable hA),
    negSymmMeasure_apply m hA, hcomm, hm.measure_preimage hA.nullMeasurableSet,
    hm.measure_preimage (measurable_neg hA).nullMeasurableSet]

/-- If `m` is `T`-invariant and `T` commutes with negation, then `negSymmMeasure m` is
`(-T)`-invariant. -/
theorem measurePreserving_neg_comp_negSymmMeasure {X : Type*} [MeasurableSpace X]
    [InvolutiveNeg X] [MeasurableNeg X] {T : X → X} {m : Measure X}
    (hm : MeasurePreserving T m m) (hT : ∀ x, T (-x) = -T x) :
    MeasurePreserving (-T) (negSymmMeasure m) (negSymmMeasure m) :=
  (measurePreserving_neg_negSymmMeasure m).comp (measurePreserving_negSymmMeasure hm hT)

/-- For a continuous linear operator `T` on a T1 Borel topological additive group module, if `m` is
a non-trivial `T`-invariant probability measure, then `negSymmMeasure m` is a symmetric non-trivial
probability measure invariant under both `T` and `-T`. -/
theorem negSymmMeasure_operator_invariant {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [T1Space X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
    (T : X →L[𝕜] X) {m : Measure X} [IsProbabilityMeasure m] (hm : MeasurePreserving T m m)
    (h_nontriv : m ≠ Measure.dirac 0) :
    IsProbabilityMeasure (negSymmMeasure m) ∧
      (negSymmMeasure m).map Neg.neg = negSymmMeasure m ∧
      negSymmMeasure m ≠ Measure.dirac 0 ∧
      MeasurePreserving T (negSymmMeasure m) (negSymmMeasure m) ∧
      MeasurePreserving (⇑(-T)) (negSymmMeasure m) (negSymmMeasure m) :=
  ⟨inferInstance, map_neg_negSymmMeasure m, negSymmMeasure_ne_dirac_zero h_nontriv,
    measurePreserving_negSymmMeasure hm T.map_neg,
    measurePreserving_neg_comp_negSymmMeasure hm T.map_neg⟩

end NegSymm

/-! ### Group-averaged symmetrized measure -/

section SymmMeasure

/-- The `G`-averaged symmetrization of a measure `m` on `X` with respect to a measure `μG` on `G`,
defined as the pushforward `(μG.prod m).map (fun p : G × X ↦ p.1 • p.2)`. -/
noncomputable def symmMeasure (G : Type*) [MeasurableSpace G] (μG : Measure G)
    {X : Type*} [MeasurableSpace X] [SMul G X] (m : Measure X) : Measure X :=
  (μG.prod m).map (fun p : G × X ↦ p.1 • p.2)

/-- Unfolding identity for `symmMeasure`. -/
theorem symmMeasure_def (G : Type*) [MeasurableSpace G] (μG : Measure G)
    {X : Type*} [MeasurableSpace X] [SMul G X] (m : Measure X) :
    symmMeasure G μG m = (μG.prod m).map (fun p : G × X ↦ p.1 • p.2) := rfl

/-- If `μG` and `m` are probability measures and `(g, x) ↦ g • x` is jointly measurable, then
`symmMeasure G μG m` is a probability measure. -/
theorem isProbabilityMeasure_symmMeasure {G : Type*} [MeasurableSpace G] (μG : Measure G)
    [IsProbabilityMeasure μG] {X : Type*} [MeasurableSpace X] [SMul G X] [MeasurableSMul₂ G X]
    (m : Measure X) [IsProbabilityMeasure m] :
    IsProbabilityMeasure (symmMeasure G μG m) :=
  (Measure.isProbabilityMeasure_map_iff measurable_smul.aemeasurable).2 inferInstance

/-- Typeclass instance registering `symmMeasure G μG m` as a probability measure. -/
instance instIsProbabilityMeasureSymmMeasure {G : Type*} [MeasurableSpace G] (μG : Measure G)
    [IsProbabilityMeasure μG] {X : Type*} [MeasurableSpace X] [SMul G X] [MeasurableSMul₂ G X]
    (m : Measure X) [IsProbabilityMeasure m] :
    IsProbabilityMeasure (symmMeasure G μG m) :=
  isProbabilityMeasure_symmMeasure μG m

/-- Evaluation of `symmMeasure G μG m` on a measurable set `A` as a Lebesgue integral over `G`. -/
theorem symmMeasure_apply_of_measurable {G : Type*} [MeasurableSpace G] (μG : Measure G)
    {X : Type*} [MeasurableSpace X] [SMul G X] (m : Measure X) [SFinite m]
    (hsmul : Measurable fun p : G × X ↦ p.1 • p.2) {A : Set X} (hA : MeasurableSet A) :
    symmMeasure G μG m A = ∫⁻ g, m ((g • ·) ⁻¹' A) ∂μG := by
  rw [symmMeasure, Measure.map_apply hsmul hA, Measure.prod_apply (hsmul hA)]; rfl

/-- Evaluation of `symmMeasure G μG m` on a measurable set `A` under `MeasurableSMul₂ G X`. -/
@[simp]
theorem symmMeasure_apply {G : Type*} [MeasurableSpace G] (μG : Measure G)
    {X : Type*} [MeasurableSpace X] [SMul G X] [MeasurableSMul₂ G X]
    (m : Measure X) [SFinite m] {A : Set X} (hA : MeasurableSet A) :
    symmMeasure G μG m A = ∫⁻ g, m ((g • ·) ⁻¹' A) ∂μG :=
  symmMeasure_apply_of_measurable μG m measurable_smul hA

/-- Lebesgue integration against `symmMeasure G μG m` unfolds as an iterated Lebesgue integral over
`G` and `X`. -/
theorem lintegral_symmMeasure {G : Type*} [MeasurableSpace G] (μG : Measure G)
    {X : Type*} [MeasurableSpace X] [SMul G X] [MeasurableSMul₂ G X]
    (m : Measure X) [SFinite m] {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂symmMeasure G μG m = ∫⁻ g, ∫⁻ x, f (g • x) ∂m ∂μG := by
  have hsmul : Measurable (fun p : G × X ↦ p.1 • p.2) := measurable_smul
  rw [symmMeasure, lintegral_map hf hsmul,
    lintegral_prod (fun p : G × X ↦ f (p.1 • p.2)) (hf.comp hsmul).aemeasurable]

/-- A measurable set `A` is null for `symmMeasure G μG m` if and only if `(g • ·) ⁻¹' A` is
`m`-null for `μG`-almost every `g`. -/
theorem symmMeasure_eq_zero_iff {G : Type*} [MeasurableSpace G] (μG : Measure G)
    {X : Type*} [MeasurableSpace X] [SMul G X] [MeasurableSMul₂ G X]
    (m : Measure X) [SFinite m] {A : Set X} (hA : MeasurableSet A) :
    symmMeasure G μG m A = 0 ↔ ∀ᵐ g ∂μG, m ((g • ·) ⁻¹' A) = 0 := by
  have hm_meas : Measurable (fun g : G ↦ m ((g • ·) ⁻¹' A)) :=
    measurable_measure_prodMk_left (measurable_smul hA)
  rw [symmMeasure_apply μG m hA, lintegral_eq_zero_iff hm_meas]; rfl

/-- If `x₀` is fixed by every element of the group `G`, then `symmMeasure G μG m` assigns the same
mass to `{x₀}` as `m`. -/
theorem symmMeasure_singleton_eq_of_fixed {G : Type*} [Group G] [MeasurableSpace G]
    (μG : Measure G) [IsProbabilityMeasure μG] {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [MulAction G X] [MeasurableSMul₂ G X]
    (m : Measure X) [SFinite m] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀) :
    symmMeasure G μG m {x₀} = m {x₀} := by
  have hpre (g : G) : (g • ·) ⁻¹' ({x₀} : Set X) = {x₀} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← inv_smul_smul g x, h, hx₀], fun h ↦ h ▸ hx₀ g⟩
  rw [symmMeasure_apply μG m (measurableSet_singleton x₀)]
  simp only [hpre, lintegral_const, measure_univ, mul_one]

/-- If `x₀` is a `G`-fixed point and `m` is a probability measure different from `Measure.dirac x₀`,
then `symmMeasure G μG m` is also different from `Measure.dirac x₀`. -/
theorem symmMeasure_ne_dirac_of_fixed {G : Type*} [Group G] [MeasurableSpace G]
    (μG : Measure G) [IsProbabilityMeasure μG] {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [MulAction G X] [MeasurableSMul₂ G X]
    {m : Measure X} [IsProbabilityMeasure m] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
    (hm : m ≠ Measure.dirac x₀) : symmMeasure G μG m ≠ Measure.dirac x₀ := by
  rwa [Ne, eq_dirac_iff_measure_singleton_eq_one, symmMeasure_singleton_eq_of_fixed μG m hx₀,
    ← eq_dirac_iff_measure_singleton_eq_one]

/-- If `m` gives positive mass to every nonempty open set and `μG` is nonzero, then
`symmMeasure G μG m` also gives positive mass to every nonempty open set. -/
theorem isOpenPosMeasure_symmMeasure {G : Type*} [Group G] [MeasurableSpace G]
    (μG : Measure G) [NeZero μG] {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MulAction G X] [ContinuousConstSMul G X] [MeasurableSMul₂ G X]
    (m : Measure X) [SFinite m] [m.IsOpenPosMeasure] :
    (symmMeasure G μG m).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨y, hy⟩ hzero ↦ ?_⟩
  have hae := (symmMeasure_eq_zero_iff μG m hU.measurableSet).1 hzero
  have : (ae μG).NeBot := ae_neBot.2 (NeZero.ne μG)
  obtain ⟨g, hg⟩ := hae.exists
  exact (hU.preimage (continuous_const_smul g)).measure_ne_zero m ⟨g⁻¹ • y, by simpa using hy⟩ hg

/-- Typeclass instance propagating `IsOpenPosMeasure` to `symmMeasure G μG m`. -/
instance instIsOpenPosMeasureSymmMeasure {G : Type*} [Group G] [MeasurableSpace G]
    (μG : Measure G) [NeZero μG] {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MulAction G X] [ContinuousConstSMul G X] [MeasurableSMul₂ G X]
    (m : Measure X) [SFinite m] [m.IsOpenPosMeasure] :
    (symmMeasure G μG m).IsOpenPosMeasure :=
  isOpenPosMeasure_symmMeasure μG m

/-- Symmetrization preserves absolute continuity: `m₁ ≪ m₂` implies
`symmMeasure G μG m₁ ≪ symmMeasure G μG m₂`. -/
theorem absolutelyContinuous_symmMeasure {G : Type*} [MeasurableSpace G] (μG : Measure G)
    {X : Type*} [MeasurableSpace X] [SMul G X] [MeasurableSMul₂ G X]
    {m₁ m₂ : Measure X} [SFinite m₁] [SFinite m₂] (h : m₁ ≪ m₂) :
    symmMeasure G μG m₁ ≪ symmMeasure G μG m₂ := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_
  rw [symmMeasure_eq_zero_iff μG m₂ hA] at hA0
  exact (symmMeasure_eq_zero_iff μG m₁ hA).2 (hA0.mono fun g hg ↦ h hg)

/-- Symmetrization with respect to a nonzero measure `μG` preserves non-orthogonality: if
`¬ (m₁ ⟂ₘ m₂)`, then `¬ (symmMeasure G μG m₁ ⟂ₘ symmMeasure G μG m₂)`. -/
theorem not_mutuallySingular_symmMeasure {G : Type*} [MeasurableSpace G] (μG : Measure G)
    [NeZero μG] {X : Type*} [MeasurableSpace X] [SMul G X] [MeasurableSMul₂ G X]
    {m₁ m₂ : Measure X} [SFinite m₁] [SFinite m₂] (h : ¬ m₁ ⟂ₘ m₂) :
    ¬ symmMeasure G μG m₁ ⟂ₘ symmMeasure G μG m₂ := by
  rintro ⟨A, hA, h1, h2⟩
  rw [symmMeasure_eq_zero_iff μG m₁ hA] at h1
  rw [symmMeasure_eq_zero_iff μG m₂ hA.compl] at h2
  have : (ae μG).NeBot := ae_neBot.2 (NeZero.ne μG)
  obtain ⟨g, hg1, hg2⟩ := (h1.and h2).exists
  have hsmul_g : Measurable (g • · : X → X) :=
    measurable_smul.comp (measurable_const.prodMk measurable_id)
  exact h ⟨(g • ·) ⁻¹' A, hsmul_g hA, hg1, hg2⟩

end SymmMeasure

/-! ### Compact group Haar averaging and twisted dynamics -/

section CompactGroupHaar

/-- The canonical normalized probability Haar measure on a compact topological Borel group `G`,
normalized on `⊤ : TopologicalSpace.PositiveCompacts G`. -/
noncomputable def compactHaarProb (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] : Measure G :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)

/-- `compactHaarProb G` is a Haar measure on `G`. -/
instance instIsHaarMeasureCompactHaarProb (G : Type*) [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] :
    (compactHaarProb G).IsHaarMeasure := by
  dsimp only [compactHaarProb]; infer_instance

/-- `compactHaarProb G` is a probability measure on `G`. -/
instance instIsProbabilityMeasureCompactHaarProb (G : Type*) [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] :
    IsProbabilityMeasure (compactHaarProb G) := by
  refine ⟨?_⟩
  rw [compactHaarProb, ← TopologicalSpace.PositiveCompacts.coe_top]
  exact Measure.haarMeasure_self

/-- Every continuous self-map `β` of a compact Hausdorff Borel space `G` preserving a measure `μG`
with `IsOpenPosMeasure` is surjective. -/
theorem surjective_of_measurePreserving_of_isOpenPosMeasure {G : Type*} [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {μG : Measure G}
    [μG.IsOpenPosMeasure] {β : G → G} (hβ_cont : Continuous β)
    (hβ_mp : MeasurePreserving β μG μG) : Function.Surjective β := by
  rw [← Set.range_eq_univ]
  by_contra hne_univ
  have hU_open : IsOpen (Set.range β)ᶜ := (isCompact_range hβ_cont).isClosed.isOpen_compl
  have hpos : μG (Set.range β)ᶜ ≠ 0 :=
    hU_open.measure_ne_zero μG (Set.nonempty_compl.2 hne_univ)
  have hzero : μG (Set.range β)ᶜ = 0 := by
    rw [← hβ_mp.map_eq, Measure.map_apply hβ_mp.measurable hU_open.measurableSet,
      Set.preimage_compl, Set.preimage_range, Set.compl_univ, measure_empty]
  exact hpos hzero

/-- If `μG` is left-invariant under multiplication on `G`, then `symmMeasure G μG m` is
`G`-invariant under `x ↦ g • x` for every `g : G`. -/
theorem measurePreserving_smul_symmMeasure {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (μG : Measure G) [μG.IsMulLeftInvariant]
    {X : Type*} [MeasurableSpace X] [MulAction G X] [MeasurableSMul₂ G X]
    (m : Measure X) [SFinite m] (g : G) :
    MeasurePreserving (g • ·) (symmMeasure G μG m) (symmMeasure G μG m) := by
  have hsmul : Measurable (fun p : G × X ↦ p.1 • p.2) := measurable_smul
  have hg_meas : Measurable (g • · : X → X) := hsmul.comp (measurable_const.prodMk measurable_id)
  refine ⟨hg_meas, ?_⟩
  rw [symmMeasure, Measure.map_map hg_meas hsmul]
  have hcomp : (fun x : X ↦ g • x) ∘ (fun p : G × X ↦ p.1 • p.2) =
      (fun p : G × X ↦ p.1 • p.2) ∘ Prod.map (g * ·) id := by
    ext ⟨h, x⟩; exact smul_smul g h x
  rw [hcomp, ← Measure.map_map hsmul ((measurable_const_mul g).prodMap measurable_id),
    ← Measure.map_prod_map μG m (measurable_const_mul g) measurable_id,
    map_mul_left_eq_self μG g, Measure.map_id]

end CompactGroupHaar

section PropositionSymm

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  (μG : Measure G) [μG.IsHaarMeasure]
  {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- Under the hypotheses of Proposition `symm`, `symmMeasure G μG m` is invariant under
`x ↦ g • T x` for every `g : G`. -/
theorem measurePreserving_smul_comp_symmMeasure {T : X → X} (hT : Continuous T)
    {m : Measure X} [IsProbabilityMeasure m] (hm : MeasurePreserving T m m)
    {β : G → G} (hβ_cont : Continuous β) (hβ_mp : MeasurePreserving β μG μG)
    (hT_intertwine : ∀ (g : G) (x : X), T (g • x) = β g • T x) (g : G) :
    MeasurePreserving (fun x ↦ g • T x) (symmMeasure G μG m) (symmMeasure G μG m) := by
  obtain ⟨h, rfl⟩ := surjective_of_measurePreserving_of_isOpenPosMeasure hβ_cont hβ_mp g
  have hsmul : Measurable (fun p : G × X ↦ p.1 • p.2) := measurable_smul
  have hS_meas : Measurable (fun x : X ↦ β h • T x) :=
    ((continuous_const_smul (β h)).comp hT).measurable
  refine ⟨hS_meas, ?_⟩
  rw [symmMeasure, Measure.map_map hS_meas hsmul]
  have hcomp : (fun x : X ↦ β h • T x) ∘ (fun p : G × X ↦ p.1 • p.2) =
      ((fun q : G × X ↦ q.1 • q.2) ∘ Prod.map (β h * ·) id) ∘ Prod.map β T := by
    ext ⟨k, x⟩
    simp only [Function.comp_apply, Prod.map_apply, id_eq, hT_intertwine, smul_smul]
  have h1 : Measurable (Prod.map β T) := hβ_mp.measurable.prodMap hm.measurable
  have h2 : Measurable (Prod.map (β h * ·) (id : X → X)) :=
    (measurable_const_mul (β h)).prodMap measurable_id
  rw [hcomp, ← Measure.map_map (hsmul.comp h2) h1,
    ← Measure.map_prod_map μG m hβ_mp.measurable hm.measurable, hβ_mp.map_eq, hm.map_eq,
    ← Measure.map_map hsmul h2,
    ← Measure.map_prod_map μG m (measurable_const_mul (β h)) measurable_id,
    map_mul_left_eq_self μG (β h), Measure.map_id]

/-- Under the hypotheses of Proposition `symm`, `symmMeasure G μG m` is invariant under
`x ↦ T (g • x)` for every `g : G`. -/
theorem measurePreserving_comp_smul_symmMeasure {T : X → X} (hT : Continuous T)
    {m : Measure X} [IsProbabilityMeasure m] (hm : MeasurePreserving T m m)
    {β : G → G} (hβ_cont : Continuous β) (hβ_mp : MeasurePreserving β μG μG)
    (hT_intertwine : ∀ (g : G) (x : X), T (g • x) = β g • T x) (g : G) :
    MeasurePreserving (fun x ↦ T (g • x)) (symmMeasure G μG m) (symmMeasure G μG m) := by
  have heq : (fun x ↦ T (g • x)) = fun x ↦ β g • T x := funext (hT_intertwine g)
  rw [heq]
  exact measurePreserving_smul_comp_symmMeasure μG hT hm hβ_cont hβ_mp hT_intertwine (β g)

/-- **Proposition (`symm`)**: if `G` is a compact abelian group with probability Haar measure `μG`
acting continuously on a Polish Borel space `X`, `T : X → X` is continuous with `T`-invariant
probability measure `m`, and `T (g • x) = β g • T x` for a continuous `μG`-preserving map
`β : G → G`, then `symmMeasure G μG m` is a `G`-invariant probability measure that is invariant
under both `x ↦ g • T x` and `x ↦ T (g • x)` for every `g : G`. -/
theorem symmMeasure_invariant [IsProbabilityMeasure μG] {T : X → X} (hT : Continuous T)
    {m : Measure X} [IsProbabilityMeasure m] (hm : MeasurePreserving T m m)
    {β : G → G} (hβ_cont : Continuous β) (hβ_mp : MeasurePreserving β μG μG)
    (hT_intertwine : ∀ (g : G) (x : X), T (g • x) = β g • T x) :
    IsProbabilityMeasure (symmMeasure G μG m) ∧
      (∀ g : G, MeasurePreserving (g • ·) (symmMeasure G μG m) (symmMeasure G μG m)) ∧
      (∀ g : G, MeasurePreserving (fun x ↦ g • T x) (symmMeasure G μG m) (symmMeasure G μG m)) ∧
      (∀ g : G, MeasurePreserving (fun x ↦ T (g • x)) (symmMeasure G μG m) (symmMeasure G μG m)) :=
  ⟨inferInstance, measurePreserving_smul_symmMeasure μG m,
    measurePreserving_smul_comp_symmMeasure μG hT hm hβ_cont hβ_mp hT_intertwine,
    measurePreserving_comp_smul_symmMeasure μG hT hm hβ_cont hβ_mp hT_intertwine⟩

private lemma measurePreserving_self_symmMeasure_of_commute {T : X → X} (hT : Continuous T)
    {m : Measure X} [IsProbabilityMeasure m] (hm : MeasurePreserving T m m)
    (hcomm : ∀ (g : G) (x : X), T (g • x) = g • T x) :
    MeasurePreserving T (symmMeasure G μG m) (symmMeasure G μG m) := by
  simpa only [one_smul] using measurePreserving_smul_comp_symmMeasure μG hT hm continuous_id
    (MeasurePreserving.id μG) hcomm (1 : G)

end PropositionSymm

/-! ### Corollary 1: Equivalent and non-orthogonal `G`-invariant measures -/

section CommutingPair

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- If `T₁, T₂` commute with the continuous action of a compact abelian group `G` on a Polish
Borel space `X`, `x₀` is a `G`-fixed point, and `m₁, m₂` are equivalent `T₁`- and `T₂`-invariant
probability measures not charging `{x₀}`, then `symmMeasure G μG m₁` and `symmMeasure G μG m₂` are
`G`-invariant, `T₁`- and `T₂`-invariant, do not charge `{x₀}`, and remain equivalent. -/
theorem symmMeasure_equiv_of_commute (μG : Measure G) [IsProbabilityMeasure μG] [μG.IsHaarMeasure]
    {T₁ T₂ : X → X} (hT₁ : Continuous T₁) (hT₂ : Continuous T₂)
    (hcomm₁ : ∀ (g : G) (x : X), T₁ (g • x) = g • T₁ x)
    (hcomm₂ : ∀ (g : G) (x : X), T₂ (g • x) = g • T₂ x)
    {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
    {m₁ m₂ : Measure X} [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂]
    (hm₁ : MeasurePreserving T₁ m₁ m₁) (hm₂ : MeasurePreserving T₂ m₂ m₂)
    (hm₁_x₀ : m₁ {x₀} = 0) (hm₂_x₀ : m₂ {x₀} = 0) (hequiv : m₁ ≪ m₂ ∧ m₂ ≪ m₁) :
    MeasurePreserving T₁ (symmMeasure G μG m₁) (symmMeasure G μG m₁) ∧
      MeasurePreserving T₂ (symmMeasure G μG m₂) (symmMeasure G μG m₂) ∧
      (∀ g : G, MeasurePreserving (g • ·) (symmMeasure G μG m₁) (symmMeasure G μG m₁)) ∧
      (∀ g : G, MeasurePreserving (g • ·) (symmMeasure G μG m₂) (symmMeasure G μG m₂)) ∧
      symmMeasure G μG m₁ {x₀} = 0 ∧ symmMeasure G μG m₂ {x₀} = 0 ∧
      symmMeasure G μG m₁ ≪ symmMeasure G μG m₂ ∧ symmMeasure G μG m₂ ≪ symmMeasure G μG m₁ :=
  ⟨measurePreserving_self_symmMeasure_of_commute μG hT₁ hm₁ hcomm₁,
    measurePreserving_self_symmMeasure_of_commute μG hT₂ hm₂ hcomm₂,
    measurePreserving_smul_symmMeasure μG m₁, measurePreserving_smul_symmMeasure μG m₂,
    (symmMeasure_singleton_eq_of_fixed μG m₁ hx₀).trans hm₁_x₀,
    (symmMeasure_singleton_eq_of_fixed μG m₂ hx₀).trans hm₂_x₀,
    absolutelyContinuous_symmMeasure μG hequiv.1, absolutelyContinuous_symmMeasure μG hequiv.2⟩

/-- If `T₁, T₂` commute with the continuous action of a compact abelian group `G` on a Polish
Borel space `X`, `x₀` is a `G`-fixed point, and `m₁, m₂` are non-orthogonal `T₁`- and
`T₂`-invariant probability measures not charging `{x₀}`, then `symmMeasure G μG m₁` and
`symmMeasure G μG m₂` are `G`-invariant, `T₁`- and `T₂`-invariant, do not charge `{x₀}`, and remain
non-orthogonal. -/
theorem symmMeasure_not_mutuallySingular_of_commute (μG : Measure G) [IsProbabilityMeasure μG]
    [μG.IsHaarMeasure] {T₁ T₂ : X → X} (hT₁ : Continuous T₁) (hT₂ : Continuous T₂)
    (hcomm₁ : ∀ (g : G) (x : X), T₁ (g • x) = g • T₁ x)
    (hcomm₂ : ∀ (g : G) (x : X), T₂ (g • x) = g • T₂ x)
    {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
    {m₁ m₂ : Measure X} [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂]
    (hm₁ : MeasurePreserving T₁ m₁ m₁) (hm₂ : MeasurePreserving T₂ m₂ m₂)
    (hm₁_x₀ : m₁ {x₀} = 0) (hm₂_x₀ : m₂ {x₀} = 0) (hnot_perp : ¬ m₁ ⟂ₘ m₂) :
    MeasurePreserving T₁ (symmMeasure G μG m₁) (symmMeasure G μG m₁) ∧
      MeasurePreserving T₂ (symmMeasure G μG m₂) (symmMeasure G μG m₂) ∧
      (∀ g : G, MeasurePreserving (g • ·) (symmMeasure G μG m₁) (symmMeasure G μG m₁)) ∧
      (∀ g : G, MeasurePreserving (g • ·) (symmMeasure G μG m₂) (symmMeasure G μG m₂)) ∧
      symmMeasure G μG m₁ {x₀} = 0 ∧ symmMeasure G μG m₂ {x₀} = 0 ∧
      ¬ symmMeasure G μG m₁ ⟂ₘ symmMeasure G μG m₂ :=
  ⟨measurePreserving_self_symmMeasure_of_commute μG hT₁ hm₁ hcomm₁,
    measurePreserving_self_symmMeasure_of_commute μG hT₂ hm₂ hcomm₂,
    measurePreserving_smul_symmMeasure μG m₁, measurePreserving_smul_symmMeasure μG m₂,
    (symmMeasure_singleton_eq_of_fixed μG m₁ hx₀).trans hm₁_x₀,
    (symmMeasure_singleton_eq_of_fixed μG m₂ hx₀).trans hm₂_x₀,
    not_mutuallySingular_symmMeasure μG hnot_perp⟩

variable (G) in
/-- Existential form of the first Corollary (equivalent case), using the canonical probability Haar
measure on `G`. -/
theorem exists_smul_invariant_equiv_of_commute {T₁ T₂ : X → X} (hT₁ : Continuous T₁)
    (hT₂ : Continuous T₂) (hcomm₁ : ∀ (g : G) (x : X), T₁ (g • x) = g • T₁ x)
    (hcomm₂ : ∀ (g : G) (x : X), T₂ (g • x) = g • T₂ x) {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
    {m₁ m₂ : Measure X} [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂]
    (hm₁ : MeasurePreserving T₁ m₁ m₁) (hm₂ : MeasurePreserving T₂ m₂ m₂)
    (hm₁_x₀ : m₁ {x₀} = 0) (hm₂_x₀ : m₂ {x₀} = 0) (hequiv : m₁ ≪ m₂ ∧ m₂ ≪ m₁) :
    ∃ m₁' m₂' : Measure X,
      IsProbabilityMeasure m₁' ∧ IsProbabilityMeasure m₂' ∧
      MeasurePreserving T₁ m₁' m₁' ∧ MeasurePreserving T₂ m₂' m₂' ∧
      (∀ g : G, MeasurePreserving (g • ·) m₁' m₁') ∧
      (∀ g : G, MeasurePreserving (g • ·) m₂' m₂') ∧
      m₁' {x₀} = 0 ∧ m₂' {x₀} = 0 ∧ m₁' ≪ m₂' ∧ m₂' ≪ m₁' := by
  let μG := compactHaarProb G
  have h := symmMeasure_equiv_of_commute μG hT₁ hT₂ hcomm₁ hcomm₂ hx₀ hm₁ hm₂ hm₁_x₀ hm₂_x₀ hequiv
  exact ⟨symmMeasure G μG m₁, symmMeasure G μG m₂, inferInstance, inferInstance, h⟩

variable (G) in
/-- Existential form of the first Corollary (non-orthogonal case), using the canonical probability
Haar measure on `G`. -/
theorem exists_smul_invariant_not_mutuallySingular_of_commute {T₁ T₂ : X → X}
    (hT₁ : Continuous T₁) (hT₂ : Continuous T₂)
    (hcomm₁ : ∀ (g : G) (x : X), T₁ (g • x) = g • T₁ x)
    (hcomm₂ : ∀ (g : G) (x : X), T₂ (g • x) = g • T₂ x) {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
    {m₁ m₂ : Measure X} [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂]
    (hm₁ : MeasurePreserving T₁ m₁ m₁) (hm₂ : MeasurePreserving T₂ m₂ m₂)
    (hm₁_x₀ : m₁ {x₀} = 0) (hm₂_x₀ : m₂ {x₀} = 0) (hnot_perp : ¬ m₁ ⟂ₘ m₂) :
    ∃ m₁' m₂' : Measure X,
      IsProbabilityMeasure m₁' ∧ IsProbabilityMeasure m₂' ∧
      MeasurePreserving T₁ m₁' m₁' ∧ MeasurePreserving T₂ m₂' m₂' ∧
      (∀ g : G, MeasurePreserving (g • ·) m₁' m₁') ∧
      (∀ g : G, MeasurePreserving (g • ·) m₂' m₂') ∧
      m₁' {x₀} = 0 ∧ m₂' {x₀} = 0 ∧ ¬ m₁' ⟂ₘ m₂' := by
  let μG := compactHaarProb G
  have h := symmMeasure_not_mutuallySingular_of_commute μG hT₁ hT₂ hcomm₁ hcomm₂ hx₀ hm₁ hm₂
    hm₁_x₀ hm₂_x₀ hnot_perp
  exact ⟨symmMeasure G μG m₁, symmMeasure G μG m₂, inferInstance, inferInstance, h⟩

end CommutingPair

/-! ### Corollary 2: Unimodular scalar averaging of `κ • T` -/

section UnitSphere

private local instance instMulActionUnitSphere {𝕜 X : Type*} [RCLike 𝕜] [MulAction 𝕜 X] :
    MulAction (Metric.sphere (0 : 𝕜) 1) X :=
  inferInstanceAs <| MulAction (Submonoid.unitSphere 𝕜) X

private local instance instContinuousSMulUnitSphere {𝕜 X : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [MulAction 𝕜 X] [ContinuousSMul 𝕜 X] :
    ContinuousSMul (Metric.sphere (0 : 𝕜) 1) X :=
  inferInstanceAs <| ContinuousSMul (Submonoid.unitSphere 𝕜) X

/-- **Second Corollary to Proposition `symm`**: if `X` is a Polish topological vector space over
`𝕜` (`[RCLike 𝕜]`), `T : X →L[𝕜] X`, and `κ • T` admits a `κ • T`-invariant probability measure `m`
with `m ≠ Measure.dirac 0`, then there exists a probability measure `m'` satisfying
`m' {0} = m {0}` (so `m' ≠ Measure.dirac 0`, and `m' {0} = 0` whenever `m {0} = 0`) that is
`(a • T)`-invariant for every `a : 𝕜` with `‖a‖ = ‖κ‖`. -/
theorem exists_invariant_of_norm_eq_smul {𝕜 : Type*} [RCLike 𝕜]
    {X : Type*} [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [PolishSpace X]
    [ContinuousSMul 𝕜 X] [MeasurableSpace X] [BorelSpace X]
    (T : X →L[𝕜] X) {κ : 𝕜} {m : Measure X} [IsProbabilityMeasure m]
    (hm : MeasurePreserving (κ • T) m m) (h_nontriv : m ≠ Measure.dirac 0) :
    ∃ m' : Measure X,
      IsProbabilityMeasure m' ∧ m' {0} = m {0} ∧ m' ≠ Measure.dirac 0 ∧
      ∀ a : 𝕜, ‖a‖ = ‖κ‖ → MeasurePreserving (a • T) m' m' := by
  let G := Metric.sphere (0 : 𝕜) 1
  let μG := compactHaarProb G
  have h0_fixed : ∀ ω : G, ω • (0 : X) = 0 := fun ω ↦ smul_zero (ω : 𝕜)
  have hcomm : ∀ (ω : G) (x : X), (κ • T) (ω • x) = ω • (κ • T) x := fun ω x ↦
    (κ • T).map_smul (ω : 𝕜) x
  have hrot := fun ω : G ↦ measurePreserving_smul_comp_symmMeasure μG (κ • T).continuous hm
    continuous_id (MeasurePreserving.id μG) hcomm ω
  refine ⟨symmMeasure G μG m, inferInstance,
    symmMeasure_singleton_eq_of_fixed μG m h0_fixed,
    symmMeasure_ne_dirac_of_fixed μG h0_fixed h_nontriv, fun a ha ↦ ?_⟩
  by_cases hκ : κ = 0
  · subst hκ
    have ha0 : a = 0 := norm_eq_zero.1 (by simpa using ha)
    subst ha0
    have heq : (⇑((0 : 𝕜) • T) : X → X) = fun x ↦ (1 : G) • ((0 : 𝕜) • T) x := by ext x; simp
    rw [heq]; exact hrot 1
  · let ω : G := ⟨a / κ, by
      rw [mem_sphere_zero_iff_norm, norm_div, ha, div_self (norm_ne_zero_iff.2 hκ)]⟩
    have heq : (⇑(a • T) : X → X) = fun x ↦ ω • (κ • T) x := by
      ext x; change a • T x = (a / κ) • (κ • T x); rw [smul_smul, div_mul_cancel₀ a hκ]
    rw [heq]; exact hrot ω

end UnitSphere

/-! ### Corollary `unitary` core and isometric similarity of weighted shifts on `ℓ^p` -/

section LpShift

private local instance instSMulUnitSphereSeqLp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} :
    SMul (ℕ → Metric.sphere (0 : 𝕜) 1) (lp (fun _ : ℕ ↦ 𝕜) p) where
  smul g x := ⟨fun k ↦ (g k : 𝕜) * x k,
    (lp.memℓp x).mono' fun k ↦ by rw [norm_mul, mem_sphere_zero_iff_norm.1 (g k).2, one_mul]⟩

private lemma unitSphereSeq_smul_apply {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    (g : ℕ → Metric.sphere (0 : 𝕜) 1) (x : lp (fun _ : ℕ ↦ 𝕜) p) (k : ℕ) :
    (g • x) k = (g k : 𝕜) * x k := rfl

private local instance instMulActionUnitSphereSeqLp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} :
    MulAction (ℕ → Metric.sphere (0 : 𝕜) 1) (lp (fun _ : ℕ ↦ 𝕜) p) where
  one_smul x := by ext k; exact one_mul (x k)
  mul_smul g h x := by ext k; exact mul_assoc (g k : 𝕜) (h k : 𝕜) (x k)

private lemma unitSphereSeq_smul_add {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    (g : ℕ → Metric.sphere (0 : 𝕜) 1) (x y : lp (fun _ : ℕ ↦ 𝕜) p) :
    g • (x + y) = g • x + g • y := by ext k; exact mul_add (g k : 𝕜) (x k) (y k)

private lemma unitSphereSeq_smul_sub {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    (g : ℕ → Metric.sphere (0 : 𝕜) 1) (x y : lp (fun _ : ℕ ↦ 𝕜) p) :
    g • (x - y) = g • x - g • y := by ext k; exact mul_sub (g k : 𝕜) (x k) (y k)

private lemma norm_unitSphereSeq_smul {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : ℕ → Metric.sphere (0 : 𝕜) 1) (x : lp (fun _ : ℕ ↦ 𝕜) p) :
    ‖g • x‖ = ‖x‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  refine le_antisymm (lp.norm_mono hp0 fun k ↦ ?_) ?_
  · rw [unitSphereSeq_smul_apply, norm_mul, mem_sphere_zero_iff_norm.1 (g k).2, one_mul]
  · calc
      ‖x‖ = ‖g⁻¹ • (g • x)‖ := by rw [inv_smul_smul]
      _ ≤ ‖g • x‖ := lp.norm_mono hp0 fun k ↦ by
          rw [unitSphereSeq_smul_apply, norm_mul, mem_sphere_zero_iff_norm.1 (g⁻¹ k).2, one_mul]

private lemma continuousSMul_unitSphereSeq_lp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) :
    ContinuousSMul (ℕ → Metric.sphere (0 : 𝕜) 1) (lp (fun _ : ℕ ↦ 𝕜) p) := by
  refine ⟨continuous_iff_continuousAt.2 fun ⟨g₀, x₀⟩ ↦ Metric.continuousAt_iff'.2 fun ε hε ↦ ?_⟩
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.1
    ((lp.hasSum_single hp x₀).eventually (Metric.ball_mem_nhds x₀ hε4))
  let xs : lp (fun _ : ℕ ↦ 𝕜) p := ∑ k ∈ s, lp.single p k (x₀ k)
  have hxs : ‖xs - x₀‖ < ε / 4 := by simpa [xs, dist_eq_norm] using hs s le_rfl
  let Fs : (ℕ → Metric.sphere (0 : 𝕜) 1) → lp (fun _ : ℕ ↦ 𝕜) p :=
    fun g ↦ ∑ k ∈ s, lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ ↦ 𝕜) p k ((g k : 𝕜) * x₀ k)
  have hFs_eq : ∀ g : ℕ → Metric.sphere (0 : 𝕜) 1, g • xs = Fs g := fun g ↦ by
    ext j
    simp only [xs, Fs, unitSphereSeq_smul_apply, lp.coeFn_sum, Finset.sum_apply,
      lp.singleContinuousLinearMap_apply, lp.single_apply, Pi.single_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hjk
    · subst hjk; rfl
    · exact mul_zero _
  have hFs_cont : Continuous Fs :=
    continuous_finsetSum s fun k _ ↦
      (lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ ↦ 𝕜) p k).continuous.comp
        ((continuous_subtype_val.comp (continuous_apply k)).mul continuous_const)
  have hFs_nhds : Fs ⁻¹' Metric.ball (Fs g₀) (ε / 4) ∈ 𝓝 g₀ :=
    hFs_cont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (Fs g₀) hε4)
  refine Filter.mem_of_superset (prod_mem_nhds hFs_nhds (Metric.ball_mem_nhds x₀ hε4)) ?_
  rintro ⟨g, x⟩ ⟨hg, hx⟩
  simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hg hx ⊢
  have hdecomp : g • x - g₀ • x₀ =
      g • (x - x₀) + g • (x₀ - xs) + (Fs g - Fs g₀) + g₀ • (xs - x₀) := by
    rw [unitSphereSeq_smul_sub, unitSphereSeq_smul_sub, unitSphereSeq_smul_sub,
      hFs_eq g, hFs_eq g₀]; abel
  calc
    ‖g • x - g₀ • x₀‖
      = ‖g • (x - x₀) + g • (x₀ - xs) + (Fs g - Fs g₀) + g₀ • (xs - x₀)‖ := by rw [hdecomp]
    _ ≤ ‖g • (x - x₀) + g • (x₀ - xs) + (Fs g - Fs g₀)‖ + ‖g₀ • (xs - x₀)‖ := norm_add_le _ _
    _ ≤ ‖g • (x - x₀) + g • (x₀ - xs)‖ + ‖Fs g - Fs g₀‖ + ‖g₀ • (xs - x₀)‖ := by
        linarith [norm_add_le (g • (x - x₀) + g • (x₀ - xs)) (Fs g - Fs g₀)]
    _ ≤ ‖g • (x - x₀)‖ + ‖g • (x₀ - xs)‖ + ‖Fs g - Fs g₀‖ + ‖g₀ • (xs - x₀)‖ := by
        linarith [norm_add_le (g • (x - x₀)) (g • (x₀ - xs))]
    _ = ‖x - x₀‖ + ‖xs - x₀‖ + ‖Fs g - Fs g₀‖ + ‖xs - x₀‖ := by
        rw [norm_unitSphereSeq_smul, norm_unitSphereSeq_smul, norm_unitSphereSeq_smul,
          norm_sub_rev x₀ xs]
    _ < ε := by linarith

/-- **Corollary (`unitary`) symmetrization core**: let `1 ≤ p < ∞`, `u : ℕ → 𝕜`, and `Bu` be a
continuous weighted backward shift on `ℓ^p(ℕ, 𝕜)` satisfying `Bu x k = u k * x (k + 1)`. If `m` is
a `Bu`-invariant Borel probability measure on `ℓ^p(ℕ, 𝕜)` with full support (`IsOpenPosMeasure m`),
then there exists a Borel probability measure `m'` on `ℓ^p(ℕ, 𝕜)` with full support
(`IsOpenPosMeasure m'` and `m'.support = Set.univ`) that is invariant under every map `Bv` on
`ℓ^p(ℕ, 𝕜)` satisfying `Bv x k = v k * x (k + 1)` with `∀ n, ‖v n‖ = ‖u n‖`. -/
theorem exists_isOpenPosMeasure_shift_invariant_of_norm_eq {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {u : ℕ → 𝕜} {Bu : lp (fun _ : ℕ ↦ 𝕜) p → lp (fun _ : ℕ ↦ 𝕜) p}
    (hBu_cont : Continuous Bu)
    (hBu : ∀ (x : lp (fun _ : ℕ ↦ 𝕜) p) (k : ℕ), Bu x k = u k * x (k + 1))
    {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)} [IsProbabilityMeasure m] [m.IsOpenPosMeasure]
    (hm : MeasurePreserving Bu m m) :
    ∃ m' : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
      IsProbabilityMeasure m' ∧ m'.IsOpenPosMeasure ∧ m'.support = Set.univ ∧
      ∀ v : ℕ → 𝕜, (∀ n, ‖v n‖ = ‖u n‖) →
        ∀ Bv : lp (fun _ : ℕ ↦ 𝕜) p → lp (fun _ : ℕ ↦ 𝕜) p,
          (∀ (x : lp (fun _ : ℕ ↦ 𝕜) p) (k : ℕ), Bv x k = v k * x (k + 1)) →
            MeasurePreserving Bv m' m' := by
  let G := ℕ → Metric.sphere (0 : 𝕜) 1
  let μG := compactHaarProb G
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ 𝕜) p) := lp.separableSpace hp
  have : ContinuousSMul G (lp (fun _ : ℕ ↦ 𝕜) p) := continuousSMul_unitSphereSeq_lp hp
  let σHom : G →* G := { toFun := fun g n ↦ g (n + 1), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hσ_cont : Continuous σHom := continuous_pi fun n ↦ continuous_apply (n + 1)
  have hσ_surj : Function.Surjective σHom := fun g ↦
    ⟨fun k ↦ match k with | 0 => 1 | n + 1 => g n, rfl⟩
  have : (μG.map σHom).IsMulLeftInvariant :=
    isMulLeftInvariant_map σHom.toMulHom hσ_cont.measurable hσ_surj
  have : IsProbabilityMeasure (μG.map σHom) :=
    (Measure.isProbabilityMeasure_map_iff hσ_cont.measurable.aemeasurable).2 inferInstance
  have hσ_mp : MeasurePreserving σHom μG μG :=
    ⟨hσ_cont.measurable, ((Measure.haarMeasure_eq_iff (⊤ : TopologicalSpace.PositiveCompacts G)
      (μG.map σHom)).2 (by rw [TopologicalSpace.PositiveCompacts.coe_top, measure_univ])).symm⟩
  have hBu_intertwine : ∀ (g : G) (x : lp (fun _ : ℕ ↦ 𝕜) p), Bu (g • x) = σHom g • Bu x := by
    intro g x; ext k
    change Bu (g • x) k = (g (k + 1)).1 * Bu x k
    rw [hBu, hBu, unitSphereSeq_smul_apply, mul_left_comm]
  have hrot := fun g : G ↦
    measurePreserving_smul_comp_symmMeasure μG hBu_cont hm hσ_cont hσ_mp hBu_intertwine g
  have hopen : (symmMeasure G μG m).IsOpenPosMeasure := isOpenPosMeasure_symmMeasure μG m
  refine ⟨symmMeasure G μG m, inferInstance, hopen, Measure.support_eq_univ, fun v hv Bv hBv ↦ ?_⟩
  let gv : G := fun k ↦
    if hk : u k = 0 then 1
    else ⟨v k / u k, by
      rw [mem_sphere_zero_iff_norm, norm_div, hv k, div_self (norm_ne_zero_iff.2 hk)]⟩
  have hBv_eq : Bv = fun x ↦ gv • Bu x := by
    ext x k; rw [hBv, unitSphereSeq_smul_apply, hBu]; dsimp only [gv]
    split_ifs with hk
    · have hvk : v k = 0 := norm_eq_zero.1 (by simpa [hk] using hv k)
      simp [hk, hvk]
    · change v k * x (k + 1) = (v k / u k) * (u k * x (k + 1))
      rw [← mul_assoc, div_mul_cancel₀ (v k) hk]
  rw [hBv_eq]; exact hrot gv

private lemma shift_iterate_eq_zero_iff {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0) {Bw : lp (fun _ : ℕ ↦ 𝕜) p → lp (fun _ : ℕ ↦ 𝕜) p}
    (hBw : ∀ (x : lp (fun _ : ℕ ↦ 𝕜) p) (k : ℕ), Bw x k = w k * x (k + 1)) :
    ∀ (m : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) p), Bw^[m] x = 0 ↔ ∀ k ≥ m, x k = 0
  | 0, x => by
    simp only [Function.iterate_zero, id_eq, ge_iff_le, zero_le, forall_true_left, lp.ext_iff,
      funext_iff, lp.coeFn_zero, Pi.zero_apply]
  | m + 1, x => by
    rw [Function.iterate_succ_apply, shift_iterate_eq_zero_iff hw hBw m (Bw x)]
    refine ⟨fun h k hk ↦ ?_, fun h j hj ↦ by rw [hBw, h (j + 1) (by omega), mul_zero]⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hj := h j (by omega); rw [hBw] at hj
    exact (mul_eq_zero.1 hj).resolve_left (hw j)

/-- **Isometric similarity of weighted backward shifts (Shields)**: for `1 ≤ p < ∞` and non-zero
weight sequences `u, v : ℕ → 𝕜`, two weighted backward shifts `Bu, Bv` on `ℓ^p(ℕ, 𝕜)` satisfying
`Bu x k = u k * x (k + 1)` and `Bv x k = v k * x (k + 1)` are intertwined by a linear isometric
equivalence `J : ℓ^p(ℕ, 𝕜) ≃ₗᵢ[𝕜] ℓ^p(ℕ, 𝕜)` (`∀ x, Bv (J x) = J (Bu x)`) if and only if
`∀ n, ‖v n‖ = ‖u n‖`. -/
theorem isometric_conj_shift_iff_norm_eq {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {u v : ℕ → 𝕜} (hu : ∀ n, u n ≠ 0) (hv : ∀ n, v n ≠ 0)
    {Bu Bv : lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p}
    (hBu : ∀ (x : lp (fun _ : ℕ ↦ 𝕜) p) (k : ℕ), Bu x k = u k * x (k + 1))
    (hBv : ∀ (x : lp (fun _ : ℕ ↦ 𝕜) p) (k : ℕ), Bv x k = v k * x (k + 1)) :
    (∃ J : lp (fun _ : ℕ ↦ 𝕜) p ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) p, ∀ x, Bv (J x) = J (Bu x)) ↔
      ∀ n, ‖v n‖ = ‖u n‖ := by
  constructor
  · rintro ⟨J, hJ⟩
    have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp
    have hJ_iter : ∀ (m : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) p), Bv^[m] (J x) = J (Bu^[m] x) := by
      intro m; induction m with
      | zero => intro x; rfl
      | succ m ih =>
        intro x
        rw [Function.iterate_succ_apply', ih x, hJ ((⇑Bu)^[m] x),
          ← Function.iterate_succ_apply' (f := ⇑Bu)]
    have hJsymm_iter : ∀ (m : ℕ) (y : lp (fun _ : ℕ ↦ 𝕜) p),
        Bu^[m] (J.symm y) = J.symm (Bv^[m] y) := fun m y ↦
      J.injective (by rw [← hJ_iter m (J.symm y), J.apply_symm_apply, J.apply_symm_apply])
    have hdiag : ∀ n : ℕ, J (lp.single p n (1 : 𝕜)) =
        lp.single p n (J (lp.single p n (1 : 𝕜)) n) ∧ ‖J (lp.single p n (1 : 𝕜)) n‖ = 1 := by
      intro n
      let en : lp (fun _ : ℕ ↦ 𝕜) p := lp.single p n 1
      let dn : 𝕜 := J en n
      let yn : lp (fun _ : ℕ ↦ 𝕜) p := J en - lp.single p n dn
      have hen_zero : (⇑Bu)^[n + 1] en = 0 :=
        (shift_iterate_eq_zero_iff hu hBu (n + 1) en).2 fun k hk ↦
          lp.single_apply_ne p n 1 (by omega)
      have hJen_above : ∀ k ≥ n + 1, J en k = 0 :=
        (shift_iterate_eq_zero_iff hv hBv (n + 1) (J en)).1 (by rw [hJ_iter, hen_zero, map_zero])
      have hyn_above : ∀ k ≥ n, yn k = 0 := fun k hk ↦ by
        rcases eq_or_lt_of_le hk with rfl | hgt
        · simp [yn, dn]
        · simp [yn, hJen_above k hgt, Pi.single_eq_of_ne (by omega : k ≠ n)]
      have hyn_iter : (⇑Bv)^[n] yn = 0 := (shift_iterate_eq_zero_iff hv hBv n yn).2 hyn_above
      let zn : lp (fun _ : ℕ ↦ 𝕜) p := J.symm yn
      have hzn_above : ∀ k ≥ n, zn k = 0 :=
        (shift_iterate_eq_zero_iff hu hBu n zn).1 (by rw [hJsymm_iter, hyn_iter, map_zero])
      have hzn_n : zn n = 0 := hzn_above n le_rfl
      have eq1 := lp.norm_sub_norm_compl_sub_single hpr (J en) {n}
      simp only [Finset.sum_singleton] at eq1
      have hJen_norm : ‖J en‖ = 1 := by rw [J.norm_map, lp.norm_single hp0, norm_one]
      rw [hJen_norm, Real.one_rpow] at eq1
      change 1 - ‖yn‖ ^ p.toReal = ‖dn‖ ^ p.toReal at eq1
      have eq2 := lp.norm_sub_norm_compl_sub_single hpr (en - zn) {n}
      simp only [Finset.sum_singleton] at eq2
      have henzn_n : (en - zn) n = 1 := by simp [en, hzn_n]
      have hcompl : en - zn - lp.single p n ((en - zn) n) = -zn := by rw [henzn_n]; abel
      have hJ_enzn : J (en - zn) = lp.single p n dn := by
        rw [map_sub, J.apply_symm_apply]; dsimp only [yn]; abel
      have henzn_norm : ‖en - zn‖ = ‖dn‖ := by
        rw [← J.norm_map (en - zn), hJ_enzn, lp.norm_single hp0]
      have hzn_norm : ‖-zn‖ = ‖yn‖ := by rw [norm_neg, LinearIsometryEquiv.norm_map]
      rw [hcompl, henzn_norm, hzn_norm, henzn_n, norm_one, Real.one_rpow] at eq2
      have hyn_rpow : ‖yn‖ ^ p.toReal = 0 := by linarith
      have hyn0 : yn = 0 := norm_eq_zero.1 <| by
        by_contra hne
        exact (Real.rpow_pos_of_pos (norm_pos_iff.2 (norm_ne_zero_iff.1 hne)) p.toReal).ne'
          hyn_rpow
      have hJen_eq : J en = lp.single p n dn := sub_eq_zero.1 hyn0
      refine ⟨hJen_eq, ?_⟩
      have := congrArg norm hJen_eq
      rwa [hJen_norm, lp.norm_single hp0, eq_comm] at this
    intro n
    have hBu_en1 : Bu (lp.single p (n + 1) 1) = u n • lp.single p n 1 := by
      ext k; rw [hBu, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hkn : k = n
      · subst hkn; simp
      · simp [Pi.single_eq_of_ne (by omega : k + 1 ≠ n + 1), Pi.single_eq_of_ne hkn]
    have hstep := congrArg (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ x n) (hJ (lp.single p (n + 1) 1))
    rw [hBv, (hdiag (n + 1)).1, lp.single_apply_self, hBu_en1, map_smul, (hdiag n).1,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply_self] at hstep
    simpa only [norm_mul, (hdiag (n + 1)).2, (hdiag n).2, mul_one] using congrArg norm hstep
  · intro hmod
    let ratio : ℕ → Metric.sphere (0 : 𝕜) 1 := fun k ↦
      ⟨u k / v k, by
        rw [mem_sphere_zero_iff_norm, norm_div, hmod k, div_self (norm_ne_zero_iff.2 (hu k))]⟩
    let d : ℕ → Metric.sphere (0 : 𝕜) 1 := fun n ↦ Nat.rec 1 (fun k dk ↦ dk * ratio k) n
    have hd_step : ∀ k : ℕ, (d (k + 1)).1 * v k = (d k).1 * u k := fun k ↦ by
      change ((d k).1 * (u k / v k)) * v k = (d k).1 * u k
      rw [mul_assoc, div_mul_cancel₀ (u k) (hv k)]
    let J : lp (fun _ : ℕ ↦ 𝕜) p ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
      { toFun := fun x ↦ d • x
        invFun := fun x ↦ d⁻¹ • x
        left_inv := fun x ↦ inv_smul_smul d x
        right_inv := fun x ↦ smul_inv_smul d x
        map_add' := fun x y ↦ unitSphereSeq_smul_add d x y
        map_smul' := fun c x ↦ by
          ext k; change (d k).1 * (c * x k) = c * ((d k).1 * x k)
          exact mul_left_comm (d k).1 c (x k)
        norm_map' := fun x ↦ norm_unitSphereSeq_smul d x }
    refine ⟨J, fun x ↦ ?_⟩
    ext k; change Bv (d • x) k = (d k).1 * Bu x k
    rw [hBv, hBu, unitSphereSeq_smul_apply, ← mul_assoc, mul_comm (v k) (d (k + 1)).1,
      hd_step k, mul_assoc]

/-- Specialization of `isometric_conj_shift_iff_norm_eq` to `weightedShiftCLM` (Section 6.1
isometric similarity remark): `weightedShiftCLM u hu` and `weightedShiftCLM v hv` on
`ℓ^p(ℕ, 𝕜)` ($1 \le p < \infty$) are unitarily/isometrically similar (`Bv = J ∘ Bu ∘ J⁻¹` for a
linear isometric equivalence `J`) if and only if `∀ n, ‖u n‖ = ‖v n‖`. -/
theorem isometric_conj_weightedShiftCLM_iff_norm_eq {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {u v : ℕ → 𝕜}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v) :
    (∃ J : lp (fun _ : ℕ ↦ 𝕜) p ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) p,
      weightedShiftCLM (p := p) v hv =
        J.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((weightedShiftCLM (p := p) u hu).comp
            J.symm.toContinuousLinearEquiv.toContinuousLinearMap)) ↔
      ∀ n, ‖u n‖ = ‖v n‖ := by
  have hiff := isometric_conj_shift_iff_norm_eq hp hu.ne_zero hv.ne_zero
    (weightedShiftCLM_apply (p := p) u hu) (weightedShiftCLM_apply (p := p) v hv)
  refine ⟨?_, ?_⟩
  · rintro ⟨J, hJ⟩
    have hconj : ∀ x, weightedShiftCLM (p := p) v hv (J x) =
        J (weightedShiftCLM (p := p) u hu x) := fun x ↦ by
      have hx := congrArg (fun T : lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p ↦ T (J x)) hJ
      simpa using hx
    exact fun n ↦ (hiff.1 ⟨J, hconj⟩ n).symm
  · intro hnorm
    obtain ⟨J, hJ⟩ := hiff.2 fun n ↦ (hnorm n).symm
    refine ⟨J, ?_⟩
    ext x k
    have hx := hJ (J.symm x)
    rw [J.apply_symm_apply] at hx
    exact congrArg (fun y : lp (fun _ : ℕ ↦ 𝕜) p ↦ y k) hx

end LpShift

end Papers.arxiv_2312_13920
