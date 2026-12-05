module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Berger, Diana Conache, Anders
   Johannson, Anders Öberg, "Doeblin measures: uniqueness and mixing properties",
   arXiv:2303.13891, https://arxiv.org/abs/2303.13891. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.DoeblinMeasure
public import PaperLib.Dynamics.Ergodic.BilateralExtension
public import PaperLib.Analysis.ErgodicDualityPrinciple.MeasureDuality
public import PaperLib.Topology.FixedPoint.ProbabilityMeasure
public import Mathlib.Analysis.Convex.Extreme
public import TauCeti.Probability.MarkovChain.MarkovProperty

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.Constructions

/-!
# Existence, Extremal Reduction, and Natural-Extension Ergodicity of Doeblin Measures

Supporting ergodic-theoretic results for the uniqueness proof (Section 2) of
`arXiv:2303.13891` (*Doeblin measures: uniqueness and mixing properties*,
Berger–Conache–Johansson–Öberg):

* Schauder–Tychonoff existence of at least one Doeblin measure for every continuous Doeblin
  function on a nonempty finite alphabet (`exists_isDoeblinMeasure`, `main.tex:322-324`).
* Weak-* compactness and convexity of the space `doeblinProbMeasures` of Doeblin measures,
  identification of extreme points as `T`-ergodic Doeblin measures, and Krein–Milman reduction
  showing that any two distinct Doeblin measures yield two distinct ergodic Doeblin measures
  (`exists_ergodic_isDoeblinMeasure_ne_of_ne`, `main.tex:746-751`).
* Equivalence of law between the forward stationary `g`-chain `(x^(n))_{n ≥ 0}` and the backward
  orbit coordinates of Rokhlin's bilateral natural extension (`map_bilateralToForward_eq`), yielding
  almost-sure Birkhoff ergodic convergence `n⁻¹ ∑_{i < n} f(x^(i)) → ∫ f dμ` for ergodic Doeblin
  measures (`ae_tendsto_birkhoffAverage_markovChainLaw`, `main.tex:764-815`).

## Source correspondence

* `main.tex`:
  * Schauder–Tychonoff existence of Doeblin measures (`main.tex:322-324`):
    `exists_isDoeblinMeasure`.
  * Compactness, convexity, and extremal/ergodic reduction of `\mathcal{M}_g` (`main.tex:746-751`):
    `doeblinProbMeasures`, `isClosed_doeblinProbMeasures`, `isCompact_doeblinProbMeasures`,
    `convex_toMeasure_image_doeblinProbMeasures`,
    `ergodic_of_mem_extremePoints_doeblinProbMeasures`, `exists_ergodic_isDoeblinMeasure_ne_of_ne`.
  * Natural extension Birkhoff ergodic theorem (`main.tex:764-815`):
    `map_bilateralToForward_eq`, `ae_tendsto_birkhoffAverage_markovChainLaw`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2303_13891

open SymbolicDynamics.FullShift

/-! ### Schauder–Tychonoff Existence of Doeblin Measures -/

section Existence

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]

/-- Induced pushforward map `μ ↦ L_g^* μ` on `ProbabilityMeasure (ℕ → A)`. -/
@[expose] noncomputable def dualTransferProb [BorelSpace A] (g : (ℕ → A) → ℝ)
    (hg : IsDoeblinFunction g) (μ : ProbabilityMeasure (ℕ → A)) : ProbabilityMeasure (ℕ → A) :=
  ⟨dualTransferOp g hg (μ : Measure (ℕ → A)),
    isProbabilityMeasure_dualTransferOp g hg (μ : Measure (ℕ → A))⟩

/-- Weak-* continuity of `μ ↦ L_g^* μ` on `ProbabilityMeasure (ℕ → A)`. -/
theorem continuous_dualTransferOp_prob [BorelSpace A]
    (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) :
    Continuous (dualTransferProb g hg) := by
  rw [continuous_iff_continuousAt]
  intro μ
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let Lf : (ℕ → A) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨transferOp g f, continuous_transferOp hg.continuous f.continuous⟩
  have hrew : ∀ ν : ProbabilityMeasure (ℕ → A),
      ∫ y, f y ∂(dualTransferOp g hg (ν : Measure (ℕ → A))) =
        ∫ x, Lf x ∂(ν : Measure (ℕ → A)) := fun ν ↦
    integral_dualTransferOp g hg (ν : Measure (ℕ → A)) f.continuous
  change Tendsto
    (fun ν : ProbabilityMeasure (ℕ → A) ↦ ∫ y, f y ∂(dualTransferOp g hg (ν : Measure (ℕ → A))))
    (nhds μ) (nhds (∫ y, f y ∂(dualTransferOp g hg (μ : Measure (ℕ → A)))))
  simp_rw [hrew]
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id) Lf

private lemma isCompact_probMeasure_univ {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] :
    IsCompact (Set.univ : Set (ProbabilityMeasure X)) := by
  rw [(ProbabilityMeasure.toFiniteMeasure_isEmbedding X).isCompact_iff, Set.image_univ,
    ProbabilityMeasure.range_toFiniteMeasure]
  have hsub : {μ : FiniteMeasure X | μ.mass = 1} =
      {μ : FiniteMeasure X | μ.mass ≤ 1} ∩ {μ : FiniteMeasure X | μ.mass = 1} := by
    ext μ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.le, h⟩, And.right⟩
  rw [hsub]
  exact (isCompact_setOfPred_finiteMeasure_le_of_compactSpace X 1).inter_right
    (isClosed_eq (by fun_prop) continuous_const)

/-- **Schauder–Tychonoff existence of a Doeblin measure** (`main.tex:322-324`): every continuous
Doeblin function `g` on `ℕ → A` admits at least one Doeblin measure `μ`. -/
theorem exists_isDoeblinMeasure [BorelSpace A] [Nonempty A]
    {g : (ℕ → A) → ℝ} (hg : IsDoeblinFunction g) :
    ∃ μ : Measure (ℕ → A), IsDoeblinMeasure g hg μ := by
  let K : Set (ProbabilityMeasure (ℕ → A)) := Set.univ
  have hne : K.Nonempty :=
    ⟨⟨Measure.dirac (fun _ : ℕ ↦ Classical.arbitrary A), inferInstance⟩, mem_univ _⟩
  have hcomp : IsCompact K := isCompact_probMeasure_univ
  have hconv : Convex ℝ≥0 (((↑) : ProbabilityMeasure (ℕ → A) → Measure (ℕ → A)) '' K) := by
    rintro _ ⟨μ₁, _, rfl⟩ _ ⟨μ₂, _, rfl⟩ a b _ _ hab
    have hprob : IsProbabilityMeasure
        (a • (μ₁ : Measure (ℕ → A)) + b • (μ₂ : Measure (ℕ → A))) :=
      ⟨by
        simp only [add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one,
          ← ENNReal.coe_add, hab, ENNReal.coe_one]⟩
    exact ⟨⟨a • (μ₁ : Measure (ℕ → A)) + b • (μ₂ : Measure (ℕ → A)), hprob⟩, mem_univ _, rfl⟩
  obtain ⟨μStar, _, hfix⟩ := exists_isFixedPt_probabilityMeasure hne hcomp hconv
    (continuous_dualTransferOp_prob g hg).continuousOn
    (Set.mapsTo_univ (dualTransferProb g hg) Set.univ)
  refine ⟨(μStar : Measure (ℕ → A)), inferInstance, ?_⟩
  exact congrArg ProbabilityMeasure.toMeasure hfix

end Existence

/-! ### Convexity, Compactness, and Extremal Reduction of Doeblin Measures -/

section ExtremalReduction

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A]

/-- The set of Doeblin probability measures `ℳ_g` as a subset of `ProbabilityMeasure (ℕ → A)`. -/
def doeblinProbMeasures (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) :
    Set (ProbabilityMeasure (ℕ → A)) :=
  {μ : ProbabilityMeasure (ℕ → A) | IsDoeblinMeasure g hg (μ : Measure (ℕ → A))}

omit [DiscreteTopology A] in
theorem mem_doeblinProbMeasures_iff {g : (ℕ → A) → ℝ} {hg : IsDoeblinFunction g}
    {μ : ProbabilityMeasure (ℕ → A)} :
    μ ∈ doeblinProbMeasures g hg ↔ IsDoeblinMeasure g hg (μ : Measure (ℕ → A)) :=
  Iff.rfl

/-- Integral characterization of Doeblin measures against bounded continuous functions. -/
theorem mem_doeblinProbMeasures_iff_forall_integral_eq {g : (ℕ → A) → ℝ}
    {hg : IsDoeblinFunction g} {μ : ProbabilityMeasure (ℕ → A)} :
    μ ∈ doeblinProbMeasures g hg ↔
      ∀ f : (ℕ → A) →ᵇ ℝ,
        ∫ x, transferOp g f x ∂(μ : Measure (ℕ → A)) = ∫ x, f x ∂(μ : Measure (ℕ → A)) := by
  rw [mem_doeblinProbMeasures_iff, isDoeblinMeasure_iff]
  refine ⟨fun ⟨_, hfix⟩ f ↦ ?_, fun hint ↦ ⟨inferInstance, ?_⟩⟩
  · rw [← integral_dualTransferOp g hg (μ : Measure (ℕ → A)) f.continuous, hfix]
  · refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    rw [integral_dualTransferOp g hg (μ : Measure (ℕ → A)) f.continuous]
    exact hint f

/-- `doeblinProbMeasures g hg` is weak-* closed in `ProbabilityMeasure (ℕ → A)`. -/
theorem isClosed_doeblinProbMeasures {g : (ℕ → A) → ℝ} (hg : IsDoeblinFunction g) :
    IsClosed (doeblinProbMeasures g hg) := by
  have heq : doeblinProbMeasures g hg =
      ⋂ f : (ℕ → A) →ᵇ ℝ,
        {μ : ProbabilityMeasure (ℕ → A) |
          ∫ x, transferOp g f x ∂(μ : Measure (ℕ → A)) = ∫ x, f x ∂(μ : Measure (ℕ → A))} := by
    ext μ
    simp [mem_doeblinProbMeasures_iff_forall_integral_eq]
  rw [heq]
  refine isClosed_iInter fun f ↦ ?_
  let Lf : (ℕ → A) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨transferOp g f, continuous_transferOp hg.continuous f.continuous⟩
  have hcontL : Continuous (fun μ : ProbabilityMeasure (ℕ → A) ↦
      ∫ x, transferOp g f x ∂(μ : Measure (ℕ → A))) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction Lf
  have hcontR : Continuous (fun μ : ProbabilityMeasure (ℕ → A) ↦
      ∫ x, f x ∂(μ : Measure (ℕ → A))) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  exact isClosed_eq hcontL hcontR

/-- `doeblinProbMeasures g hg` is weak-* compact in `ProbabilityMeasure (ℕ → A)`. -/
theorem isCompact_doeblinProbMeasures {g : (ℕ → A) → ℝ} (hg : IsDoeblinFunction g) :
    IsCompact (doeblinProbMeasures g hg) :=
  isCompact_probMeasure_univ.of_isClosed_subset
    (isClosed_doeblinProbMeasures hg) (Set.subset_univ _)

private theorem dualTransferOp_add_smul {g : (ℕ → A) → ℝ} (hg : IsDoeblinFunction g)
    (a b : ℝ≥0) (μ₁ μ₂ : Measure (ℕ → A)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    dualTransferOp g hg (a • μ₁ + b • μ₂) =
      a • dualTransferOp g hg μ₁ + b • dualTransferOp g hg μ₂ := by
  have : IsFiniteMeasure (a • μ₁ + b • μ₂) :=
    ⟨by simp [ENNReal.coe_lt_top]⟩
  have : IsFiniteMeasure (a • dualTransferOp g hg μ₁ + b • dualTransferOp g hg μ₂) :=
    ⟨by simp [ENNReal.coe_lt_top]⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  let Lf : (ℕ → A) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨transferOp g f, continuous_transferOp hg.continuous f.continuous⟩
  rw [integral_dualTransferOp g hg (a • μ₁ + b • μ₂) f.continuous]
  have h1 : Integrable (Lf : (ℕ → A) → ℝ) (a • μ₁) :=
    (BoundedContinuousFunction.integrable μ₁ Lf).smul_measure ENNReal.coe_ne_top
  have h2 : Integrable (Lf : (ℕ → A) → ℝ) (b • μ₂) :=
    (BoundedContinuousFunction.integrable μ₂ Lf).smul_measure ENNReal.coe_ne_top
  have h3 : Integrable (f : (ℕ → A) → ℝ) (a • dualTransferOp g hg μ₁) :=
    (BoundedContinuousFunction.integrable (dualTransferOp g hg μ₁) f).smul_measure
      ENNReal.coe_ne_top
  have h4 : Integrable (f : (ℕ → A) → ℝ) (b • dualTransferOp g hg μ₂) :=
    (BoundedContinuousFunction.integrable (dualTransferOp g hg μ₂) f).smul_measure
      ENNReal.coe_ne_top
  change ∫ x, Lf x ∂(a • μ₁ + b • μ₂) =
    ∫ x, f x ∂(a • dualTransferOp g hg μ₁ + b • dualTransferOp g hg μ₂)
  rw [integral_add_measure h1 h2, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_add_measure h3 h4, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_dualTransferOp g hg μ₁ f.continuous,
    integral_dualTransferOp g hg μ₂ f.continuous]
  rfl

/-- `doeblinProbMeasures g hg` is `ℝ≥0`-convex as a subset of `Measure (ℕ → A)`. -/
theorem convex_toMeasure_image_doeblinProbMeasures {g : (ℕ → A) → ℝ} (hg : IsDoeblinFunction g) :
    Convex ℝ≥0 (((↑) : ProbabilityMeasure (ℕ → A) → Measure (ℕ → A)) ''
      doeblinProbMeasures g hg) := by
  rintro _ ⟨μ₁, hμ₁, rfl⟩ _ ⟨μ₂, hμ₂, rfl⟩ a b _ _ hab
  have hprob : IsProbabilityMeasure (a • (μ₁ : Measure (ℕ → A)) + b • (μ₂ : Measure (ℕ → A))) :=
    ⟨by
      simp only [add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one,
        ← ENNReal.coe_add, hab, ENNReal.coe_one]⟩
  let ν : ProbabilityMeasure (ℕ → A) :=
    ⟨a • (μ₁ : Measure (ℕ → A)) + b • (μ₂ : Measure (ℕ → A)), hprob⟩
  refine ⟨ν, ⟨hprob, ?_⟩, rfl⟩
  change dualTransferOp g hg (a • (μ₁ : Measure (ℕ → A)) + b • (μ₂ : Measure (ℕ → A))) =
    a • (μ₁ : Measure (ℕ → A)) + b • (μ₂ : Measure (ℕ → A))
  rw [dualTransferOp_add_smul hg a b, hμ₁.2, hμ₂.2]

omit [DiscreteTopology A] in
private lemma dualTransferOp_restrict_doeblin_of_preimage_eq {g : (ℕ → A) → ℝ}
    (hg : IsDoeblinFunction g) {μ : Measure (ℕ → A)} (hμ : IsDoeblinMeasure g hg μ)
    {S : Set (ℕ → A)} (hS : MeasurableSet S) (hpre : TauCeti.Probability.shift A ⁻¹' S = S) :
    dualTransferOp g hg (μ.restrict S) = μ.restrict S := by
  rw [dualTransferOp_restrict_of_preimage_eq hg μ hS hpre, hμ.2]

/-- Every extreme point of `doeblinProbMeasures g hg` in `WeakDual` is `shift`-ergodic. -/
theorem ergodic_of_mem_extremePoints_doeblinProbMeasures {g : (ℕ → A) → ℝ}
    {hg : IsDoeblinFunction g} {μ : ProbabilityMeasure (ℕ → A)}
    (hμ : μ ∈ doeblinProbMeasures g hg)
    (hext : μ.toWeakDualBCF ∈
      (ProbabilityMeasure.toWeakDualBCF '' doeblinProbMeasures g hg).extremePoints ℝ) :
    Ergodic (TauCeti.Probability.shift A) (μ : Measure (ℕ → A)) := by
  have hmp : MeasurePreserving (TauCeti.Probability.shift A) (μ : Measure (ℕ → A))
      (μ : Measure (ℕ → A)) :=
    hμ.measurePreserving_shift
  refine ⟨hmp, PreErgodic.of_preimage_eq_of_measurable hmp.measurable
    hmp.quasiMeasurePreserving fun S hS hpre ↦ ?_⟩
  rw [Filter.eventuallyEmptyOrUniv_iff]
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨hne_in, hne_notin⟩ := hnot
  have hpos : 0 < (μ : Measure (ℕ → A)) S := by
    rw [pos_iff_ne_zero]
    intro h0
    apply hne_notin
    rw [ae_iff]
    have hset : {a : ℕ → A | ¬ a ∉ S} = S := by ext x; simp
    rwa [hset]
  have hpos_c : 0 < (μ : Measure (ℕ → A)) Sᶜ := by
    rw [pos_iff_ne_zero]
    intro h0
    apply hne_in
    rw [ae_iff]
    exact h0
  have hfin : (μ : Measure (ℕ → A)) S ≠ ⊤ := measure_ne_top _ S
  have hfin_c : (μ : Measure (ℕ → A)) Sᶜ ≠ ⊤ := measure_ne_top _ Sᶜ
  set a : ℝ := (μ : Measure (ℕ → A)).real S
  set b : ℝ := (μ : Measure (ℕ → A)).real Sᶜ
  have ha_pos : 0 < a := ENNReal.toReal_pos hpos.ne' hfin
  have hb_pos : 0 < b := ENNReal.toReal_pos hpos_c.ne' hfin_c
  have hab : a + b = 1 := by
    dsimp [a, b, Measure.real]
    rw [← ENNReal.toReal_add hfin hfin_c, measure_add_measure_compl hS, measure_univ,
      ENNReal.toReal_one]
  let a' : ℝ≥0 := ⟨a, ha_pos.le⟩
  let b' : ℝ≥0 := ⟨b, hb_pos.le⟩
  have ha_coe : (a' : ℝ≥0∞) = (μ : Measure (ℕ → A)) S := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_toReal hfin
  have hb_coe : (b' : ℝ≥0∞) = (μ : Measure (ℕ → A)) Sᶜ := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_toReal hfin_c
  have ha_ne0 : (a' : ℝ≥0∞) ≠ 0 := ha_coe ▸ hpos.ne'
  have hb_ne0 : (b' : ℝ≥0∞) ≠ 0 := hb_coe ▸ hpos_c.ne'
  let m₁ : Measure (ℕ → A) := (a' : ℝ≥0∞)⁻¹ • (μ : Measure (ℕ → A)).restrict S
  let m₂ : Measure (ℕ → A) := (b' : ℝ≥0∞)⁻¹ • (μ : Measure (ℕ → A)).restrict Sᶜ
  have hm₁_prob : IsProbabilityMeasure m₁ := ⟨by
    simp only [m₁, smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ha_coe]
    exact ENNReal.inv_mul_cancel hpos.ne' hfin⟩
  have hm₂_prob : IsProbabilityMeasure m₂ := ⟨by
    simp only [m₂, smul_apply, Measure.restrict_apply_univ, smul_eq_mul, hb_coe]
    exact ENNReal.inv_mul_cancel hpos_c.ne' hfin_c⟩
  have hpre_c : TauCeti.Probability.shift A ⁻¹' Sᶜ = Sᶜ := by
    rw [preimage_compl, hpre]
  have hm₁_doeb : IsDoeblinMeasure g hg m₁ := by
    refine ⟨hm₁_prob, ?_⟩
    have hsmul : dualTransferOp g hg m₁ = (a' : ℝ≥0∞)⁻¹ • dualTransferOp g hg
        ((μ : Measure (ℕ → A)).restrict S) := by
      ext E hE
      rw [← lintegral_indicator_one hE,
        lintegral_dualTransferOp g hg m₁ (measurable_one.indicator hE),
        smul_apply, smul_eq_mul, ← lintegral_indicator_one hE,
        lintegral_dualTransferOp g hg ((μ : Measure (ℕ → A)).restrict S)
          (measurable_one.indicator hE),
        lintegral_smul_measure, smul_eq_mul]
    rw [hsmul, dualTransferOp_restrict_doeblin_of_preimage_eq hg hμ hS hpre]
  have hm₂_doeb : IsDoeblinMeasure g hg m₂ := by
    refine ⟨hm₂_prob, ?_⟩
    have hsmul : dualTransferOp g hg m₂ = (b' : ℝ≥0∞)⁻¹ • dualTransferOp g hg
        ((μ : Measure (ℕ → A)).restrict Sᶜ) := by
      ext E hE
      rw [← lintegral_indicator_one hE,
        lintegral_dualTransferOp g hg m₂ (measurable_one.indicator hE),
        smul_apply, smul_eq_mul, ← lintegral_indicator_one hE,
        lintegral_dualTransferOp g hg ((μ : Measure (ℕ → A)).restrict Sᶜ)
          (measurable_one.indicator hE),
        lintegral_smul_measure, smul_eq_mul]
    rw [hsmul, dualTransferOp_restrict_doeblin_of_preimage_eq hg hμ hS.compl hpre_c]
  let μ₁ : ProbabilityMeasure (ℕ → A) := ⟨m₁, hm₁_prob⟩
  let μ₂ : ProbabilityMeasure (ℕ → A) := ⟨m₂, hm₂_prob⟩
  have hcomb_meas : a' • m₁ + b' • m₂ = (μ : Measure (ℕ → A)) := by
    have h1 : a' • m₁ = (μ : Measure (ℕ → A)).restrict S := by
      change (a' : ℝ≥0∞) • ((a' : ℝ≥0∞)⁻¹ • (μ : Measure (ℕ → A)).restrict S) = _
      rw [← mul_smul, ENNReal.mul_inv_cancel ha_ne0 ENNReal.coe_ne_top, one_smul]
    have h2 : b' • m₂ = (μ : Measure (ℕ → A)).restrict Sᶜ := by
      change (b' : ℝ≥0∞) • ((b' : ℝ≥0∞)⁻¹ • (μ : Measure (ℕ → A)).restrict Sᶜ) = _
      rw [← mul_smul, ENNReal.mul_inv_cancel hb_ne0 ENNReal.coe_ne_top, one_smul]
    rw [h1, h2, Measure.restrict_add_restrict_compl hS]
  have hcomb_dual : a • μ₁.toWeakDualBCF + b • μ₂.toWeakDualBCF = μ.toWeakDualBCF := by
    refine WeakDual.toStrongDual.injective ?_
    ext f
    simp only [map_add, map_smul, add_apply, smul_apply, WeakDual.toStrongDual_apply,
      ProbabilityMeasure.toWeakDualBCF_apply, smul_eq_mul]
    have hint₁ : Integrable (f : (ℕ → A) → ℝ) (a' • m₁) :=
      (BoundedContinuousFunction.integrable m₁ f).smul_measure ENNReal.coe_ne_top
    have hint₂ : Integrable (f : (ℕ → A) → ℝ) (b' • m₂) :=
      (BoundedContinuousFunction.integrable m₂ f).smul_measure ENNReal.coe_ne_top
    change a * ∫ x, f x ∂m₁ + b * ∫ x, f x ∂m₂ = ∫ x, f x ∂(μ : Measure (ℕ → A))
    rw [← hcomb_meas, integral_add_measure hint₁ hint₂, integral_smul_nnreal_measure,
      integral_smul_nnreal_measure]
    rfl
  rw [mem_extremePoints_iff_left] at hext
  have hseg : μ.toWeakDualBCF ∈ openSegment ℝ μ₁.toWeakDualBCF μ₂.toWeakDualBCF :=
    ⟨a, b, ha_pos, hb_pos, hab, hcomb_dual⟩
  have h1 : μ₁ = μ := injective_toWeakDualBCF
    (hext.2 μ₁.toWeakDualBCF ⟨μ₁, hm₁_doeb, rfl⟩ μ₂.toWeakDualBCF ⟨μ₂, hm₂_doeb, rfl⟩ hseg)
  have hS1 : m₁ S = 1 := by
    simp only [m₁, smul_apply, Measure.restrict_apply_self, smul_eq_mul, ha_coe]
    exact ENNReal.inv_mul_cancel hpos.ne' hfin
  have hSm_eq : m₁ S = (μ : Measure (ℕ → A)) S :=
    congrArg (fun ν : ProbabilityMeasure (ℕ → A) ↦ (ν : Measure (ℕ → A)) S) h1
  rw [hS1] at hSm_eq
  have hlt1 : (μ : Measure (ℕ → A)) S < 1 := by
    calc (μ : Measure (ℕ → A)) S < (μ : Measure (ℕ → A)) S + (μ : Measure (ℕ → A)) Sᶜ :=
          ENNReal.lt_add_right hfin hpos_c.ne'
      _ = 1 := by rw [measure_add_measure_compl hS, measure_univ]
  rw [← hSm_eq] at hlt1
  exact lt_irrefl 1 hlt1

/-- **Extremal reduction** (`main.tex:746-751`): if a Doeblin function `g` admits two distinct
Doeblin measures, then it admits two distinct `shift`-ergodic Doeblin measures. -/
theorem exists_ergodic_isDoeblinMeasure_ne_of_ne {g : (ℕ → A) → ℝ} (hg : IsDoeblinFunction g)
    {μ₁ μ₂ : Measure (ℕ → A)} (hμ₁ : IsDoeblinMeasure g hg μ₁) (hμ₂ : IsDoeblinMeasure g hg μ₂)
    (hne : μ₁ ≠ μ₂) :
    ∃ μ μ' : Measure (ℕ → A),
      IsDoeblinMeasure g hg μ ∧ IsDoeblinMeasure g hg μ' ∧
      Ergodic (TauCeti.Probability.shift A) μ ∧
      Ergodic (TauCeti.Probability.shift A) μ' ∧ μ ≠ μ' := by
  have : LocallyConvexSpace ℝ (WeakDual ℝ ((ℕ → A) →ᵇ ℝ)) :=
    weakDual_locallyConvexSpace ((ℕ → A) →ᵇ ℝ)
  let S : Set (ProbabilityMeasure (ℕ → A)) := doeblinProbMeasures g hg
  let K : Set (WeakDual ℝ ((ℕ → A) →ᵇ ℝ)) := ProbabilityMeasure.toWeakDualBCF '' S
  have hK_comp : IsCompact K :=
    (isCompact_doeblinProbMeasures hg).image continuous_toWeakDualBCF
  have hK_conv : Convex ℝ K :=
    convex_image_toWeakDualBCF_of_convex_toMeasure (convex_toMeasure_image_doeblinProbMeasures hg)
  have hkm : closure (convexHull ℝ (K.extremePoints ℝ)) = K :=
    closure_convexHull_extremePoints hK_comp hK_conv
  have hnot_sub : ¬ (K.extremePoints ℝ).Subsingleton := by
    intro hsub
    have hhull_sub : (convexHull ℝ (K.extremePoints ℝ)).Subsingleton := by
      rcases Set.subsingleton_or_nontrivial (K.extremePoints ℝ) with hs | hnt
      · rcases hs.eq_empty_or_singleton with hemp | ⟨e, he⟩
        · simp [hemp]
        · rw [he, convexHull_singleton]
          exact Set.subsingleton_singleton
      · exact False.elim (not_subsingleton_iff.mpr hnt hsub)
    have hK_sub : K.Subsingleton := by
      rw [← hkm]
      exact hhull_sub.closure
    let p₁ : ProbabilityMeasure (ℕ → A) := ⟨μ₁, hμ₁.1⟩
    let p₂ : ProbabilityMeasure (ℕ → A) := ⟨μ₂, hμ₂.1⟩
    have hp_eq : p₁ = p₂ := injective_toWeakDualBCF
      (hK_sub ⟨p₁, hμ₁, rfl⟩ ⟨p₂, hμ₂, rfl⟩)
    exact hne (congrArg ProbabilityMeasure.toMeasure hp_eq)
  rw [Set.not_subsingleton_iff] at hnot_sub
  obtain ⟨e₁, he₁, e₂, he₂, he_ne⟩ := hnot_sub
  obtain ⟨p₁, hp₁, rfl⟩ := he₁.1
  obtain ⟨p₂, hp₂, rfl⟩ := he₂.1
  refine ⟨(p₁ : Measure (ℕ → A)), (p₂ : Measure (ℕ → A)), hp₁, hp₂,
    ergodic_of_mem_extremePoints_doeblinProbMeasures hp₁ he₁,
    ergodic_of_mem_extremePoints_doeblinProbMeasures hp₂ he₂, ?_⟩
  intro hmeq
  exact he_ne
    (congrArg ProbabilityMeasure.toWeakDualBCF (ProbabilityMeasure.toMeasure_injective hmeq))

end ExtremalReduction

/-! ### Natural Extension Birkhoff Ergodic Theorem for Stationary `g`-Chains -/

section NaturalExtensionBirkhoff

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A]

/-- Map from Rokhlin's bilateral extension `BilateralExtension (TauCeti.Probability.shift A)`
to the forward trajectory space `ℕ → (ℕ → A)` via `z ↦ (i ↦ z (-i))`. -/
def bilateralToForward (z : BilateralExtension (TauCeti.Probability.shift A)) (i : ℕ) :
    ℕ → A :=
  bilateralProj (TauCeti.Probability.shift A) (-(i : ℤ)) z

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
theorem measurable_bilateralToForward :
    Measurable (bilateralToForward (A := A)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_bilateralProj (TauCeti.Probability.shift A) (-(i : ℤ))

/-- For any Doeblin measure `μ`, the backward coordinates `(z 0, z (-1), z (-2), ...)` of
Rokhlin's bilateral natural extension have the exact path law
`markovChainLaw μ (transferKernel g hg)` of the stationary `g`-chain
(`main.tex:250-255, 807-814`). -/
theorem map_bilateralToForward_eq {g : (ℕ → A) → ℝ} {hg : IsDoeblinFunction g}
    {μ : Measure (ℕ → A)} [IsProbabilityMeasure μ] (hμ : IsDoeblinMeasure g hg μ) :
    (bilateralExtensionMeasure hμ.measurePreserving_shift).map bilateralToForward =
      TauCeti.Probability.markovChainLaw μ (transferKernel g hg) := by
  let hmp := hμ.measurePreserving_shift
  let ν := bilateralExtensionMeasure hmp
  let κ := transferKernel g hg
  refine Measure.eq_markovChainLaw (ν := μ) (κ := κ) ?_ fun n ↦ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) measurable_bilateralToForward]
    have hcomp : (fun x : ℕ → (ℕ → A) ↦ x 0) ∘ bilateralToForward =
        bilateralProj (TauCeti.Probability.shift A) 0 := rfl
    rw [hcomp, (measurePreserving_bilateralProj hmp 0).map_eq]
  · let backTuple (m : ℕ) (w : ℕ → A) : Fin (m + 1) → (ℕ → A) :=
      fun i ↦ (TauCeti.Probability.shift A)^[m - i.1] w
    have hback_meas : ∀ m : ℕ, Measurable (backTuple m) := fun m ↦
      measurable_pi_iff.mpr fun i ↦ TauCeti.Probability.measurable_shift.iterate (m - i.1)
    have hν_pref : ∀ m : ℕ,
        (ν.map bilateralToForward).map (fun x (i : Fin (m + 1)) ↦ x i.1) =
          μ.map (backTuple m) := by
      intro m
      rw [Measure.map_map (by fun_prop) measurable_bilateralToForward]
      have hcomp : ((fun x : ℕ → (ℕ → A) ↦ fun i : Fin (m + 1) ↦ x i.1) ∘ bilateralToForward) =
          backTuple m ∘ bilateralProj (TauCeti.Probability.shift A) (-(m : ℤ)) := by
        refine funext fun z ↦ funext fun i ↦ ?_
        simp only [Function.comp_apply, bilateralToForward, backTuple]
        have hle : -(m : ℤ) ≤ -(i.1 : ℤ) := by omega
        have heq := bilateralProj_eq_iterate_of_le (T := TauCeti.Probability.shift A) hle z
        have hsub : (-(i.1 : ℤ) - -(m : ℤ)).toNat = m - i.1 := by omega
        rwa [hsub] at heq
      rw [hcomp, ← Measure.map_map (hback_meas m)
          (measurable_bilateralProj (TauCeti.Probability.shift A) (-(m : ℤ))),
        (measurePreserving_bilateralProj hmp (-(m : ℤ))).map_eq]
    have hν_succ :
        (ν.map bilateralToForward).map (fun x ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) =
          (μ.map (fun w : ℕ → A ↦ (backTuple n (TauCeti.Probability.shift A w), w))) := by
      have hmap_n1 := hν_pref (n + 1)
      let split : (Fin (n + 2) → (ℕ → A)) → (Fin (n + 1) → (ℕ → A)) × (ℕ → A) :=
        fun u ↦ (Fin.init u, u (Fin.last (n + 1)))
      have hsplit_meas : Measurable split := by fun_prop
      have h1 : (fun x : ℕ → (ℕ → A) ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) =
          split ∘ (fun x (i : Fin (n + 2)) ↦ x i.1) := by
        ext x <;> rfl
      have h2 : split ∘ backTuple (n + 1) =
          fun w : ℕ → A ↦ (backTuple n (TauCeti.Probability.shift A w), w) := by
        refine funext fun w ↦ Prod.ext (funext fun i ↦ ?_) ?_
        · simp only [Function.comp_apply, split, Fin.init_def, backTuple, Fin.val_castSucc]
          have hsub : n + 1 - i.1 = (n - i.1) + 1 := by omega
          rw [hsub, Function.iterate_succ_apply]
        · simp [split, backTuple]
      rw [h1, ← Measure.map_map hsplit_meas (by fun_prop), hmap_n1,
        Measure.map_map hsplit_meas (hback_meas (n + 1)), h2]
    rw [hν_succ, hν_pref n]
    let shiftPair : (ℕ → A) → (ℕ → A) × (ℕ → A) := fun w ↦ (TauCeti.Probability.shift A w, w)
    have hshiftPair_meas : Measurable shiftPair :=
      TauCeti.Probability.measurable_shift.prodMk measurable_id
    have hcomp_map : (fun w : ℕ → A ↦ (backTuple n (TauCeti.Probability.shift A w), w)) =
        Prod.map (backTuple n) id ∘ shiftPair := rfl
    rw [hcomp_map, ← Measure.map_map ((hback_meas n).prodMap measurable_id) hshiftPair_meas]
    have hfix : dualTransferOp g hg μ = μ := hμ.2
    conv_lhs => rw [← hfix]
    rw [dualTransferOp_pair_shift_id g hg μ]
    have hprod_eq : ((μ ⊗ₘ κ).map (Prod.map (backTuple n) id)) =
        (μ.map (backTuple n)) ⊗ₘ
          (κ.comap (fun w : Fin (n + 1) → (ℕ → A) ↦ w (Fin.last n))
            (measurable_pi_apply (Fin.last n))) := by
      refine Measure.ext_prod fun {E F} hE hF ↦ ?_
      have hpre_prod : Prod.map (backTuple n) id ⁻¹' (E ×ˢ F) = (backTuple n ⁻¹' E) ×ˢ F := by
        ext p; simp
      rw [Measure.map_apply ((hback_meas n).prodMap measurable_id) (hE.prod hF), hpre_prod,
        Measure.compProd_apply_prod (hE.preimage (hback_meas n)) hF,
        Measure.compProd_apply_prod hE hF,
        setLIntegral_map hE (Kernel.measurable_coe _ hF) (hback_meas n)]
      congr 1
      ext x
      simp [Kernel.comap_apply, backTuple]
    exact hprod_eq

private lemma ergodic_bilateralShiftInv {α : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    {T : α → α} {μ : Measure α} [IsProbabilityMeasure μ] (hErg : Ergodic T μ) :
    Ergodic (bilateralShiftInv T) (bilateralExtensionMeasure hErg.toMeasurePreserving) := by
  have hmp_inv := measurePreserving_bilateralShiftInv hErg.toMeasurePreserving
  have hErg_fwd := hErg.bilateralShift
  refine ⟨hmp_inv, PreErgodic.of_preimage_eq_of_measurable hmp_inv.measurable
    hmp_inv.quasiMeasurePreserving fun S hS hpre ↦ ?_⟩
  have hpre_fwd : bilateralShift T ⁻¹' S = S := by
    ext z
    have h1 : bilateralShiftInv T (bilateralShift T z) ∈ S ↔ bilateralShift T z ∈ S := by
      simpa using Set.ext_iff.mp hpre (bilateralShift T z)
    rw [bilateralShiftInv_bilateralShift] at h1
    exact h1.symm
  rw [Filter.eventuallyEmptyOrUniv_iff]
  rcases hErg_fwd.toPreErgodic.prob_eq_zero_or_one hS.nullMeasurableSet
      (ae_of_all _ fun z ↦ Set.ext_iff.mp hpre_fwd z) with h0 | h1
  · right
    rw [ae_iff]
    have hset : {a : BilateralExtension T | ¬ a ∉ S} = S := by ext z; simp
    rwa [hset]
  · left
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff
      (μ := bilateralExtensionMeasure hErg.toMeasurePreserving) hS).mpr h1

private def maxPosSum {X : Type*} (T : X → X) (g : X → ℝ) : ℕ → X → ℝ
  | 0, _ => 0
  | n + 1, x => max 0 (g x + maxPosSum T g n (T x))

private lemma maxPosSum_nonneg {X : Type*} (T : X → X) (g : X → ℝ) (n : ℕ) (x : X) :
    0 ≤ maxPosSum T g n x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

private lemma maxPosSum_mono {X : Type*} (T : X → X) (g : X → ℝ) :
    ∀ n x, maxPosSum T g n x ≤ maxPosSum T g (n + 1) x
  | 0, x => maxPosSum_nonneg T g 1 x
  | n + 1, x => max_le_max_left 0 (add_le_add le_rfl (maxPosSum_mono T g n (T x)))

private lemma birkhoffSum_le_maxPosSum {X : Type*} (T : X → X) (g : X → ℝ) :
    ∀ {k N : ℕ}, 1 ≤ k → k ≤ N → ∀ x : X, birkhoffSum T g k x ≤ maxPosSum T g N x
  | 0, _, hk, _, _ => absurd hk (by omega)
  | 1, 0, _, hN, _ => absurd hN (by omega)
  | 1, N + 1, _, _, x => by
    rw [birkhoffSum_one, maxPosSum]
    exact (le_add_of_nonneg_right (maxPosSum_nonneg T g N (T x))).trans (le_max_right _ _)
  | k + 2, 0, _, hN, _ => absurd hN (by omega)
  | k + 2, N + 1, _, hN, x => by
    have hrec : birkhoffSum T g (k + 2) x = g x + birkhoffSum T g (k + 1) (T x) := by
      simp only [birkhoffSum, Finset.sum_range_succ', Function.iterate_zero_apply,
        Function.iterate_succ_apply, add_comm]
    rw [hrec, maxPosSum]
    have ih := birkhoffSum_le_maxPosSum T g (Nat.succ_le_succ (Nat.zero_le k))
      (Nat.le_of_succ_le_succ hN) (T x)
    exact (add_le_add le_rfl ih).trans (le_max_right _ _)

private lemma maxPosSum_le_add_of_pos {X : Type*} (T : X → X) (g : X → ℝ) {N : ℕ} {x : X}
    (hpos : 0 < maxPosSum T g N x) :
    maxPosSum T g N x ≤ g x + maxPosSum T g N (T x) := by
  cases N with
  | zero => exact absurd hpos (lt_irrefl 0)
  | succ N =>
    have hge : 0 < g x + maxPosSum T g N (T x) := by
      rw [maxPosSum] at hpos
      exact (lt_max_iff.mp hpos).resolve_left (lt_irrefl 0)
    rw [maxPosSum, max_eq_right hge.le]
    exact add_le_add le_rfl (maxPosSum_mono T g N (T x))

private lemma measurable_maxPosSum {X : Type*} [MeasurableSpace X] {T : X → X}
    (hT : Measurable T) {g : X → ℝ} (hg : Measurable g) :
    ∀ n : ℕ, Measurable (maxPosSum T g n)
  | 0 => measurable_const
  | n + 1 => measurable_const.max (hg.add ((measurable_maxPosSum hT hg n).comp hT))

private lemma integrable_maxPosSum {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}
    (hT : MeasurePreserving T μ μ) {g : X → ℝ} (hg : Integrable g μ) :
    ∀ n : ℕ, Integrable (maxPosSum T g n) μ
  | 0 => integrable_zero X ℝ μ
  | n + 1 =>
    have ih := integrable_maxPosSum hT hg n
    (integrable_zero X ℝ μ).sup (hg.add ((hT.integrable_comp ih.aestronglyMeasurable).mpr ih))

private lemma setIntegral_maxPosSum_pos_nonneg {X : Type*} [MeasurableSpace X] {T : X → X}
    {μ : Measure X} (hT : MeasurePreserving T μ μ) {g : X → ℝ} (hg_meas : Measurable g)
    (hg : Integrable g μ) (N : ℕ) :
    0 ≤ ∫ x in {x : X | 0 < maxPosSum T g N x}, g x ∂μ := by
  let E : Set X := {x : X | 0 < maxPosSum T g N x}
  have hE : MeasurableSet E := (measurable_maxPosSum hT.measurable hg_meas N) measurableSet_Ioi
  have hM_int : Integrable (maxPosSum T g N) μ := integrable_maxPosSum hT hg N
  have hMT_int : Integrable (fun x ↦ maxPosSum T g N (T x)) μ :=
    (hT.integrable_comp hM_int.aestronglyMeasurable).mpr hM_int
  have hEg_int : Integrable (E.indicator g) μ := hg.indicator hE
  have hpt : ∀ x : X, maxPosSum T g N x ≤ E.indicator g x + maxPosSum T g N (T x) := fun x ↦ by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      exact maxPosSum_le_add_of_pos T g hx
    · rw [Set.indicator_of_notMem hx, zero_add]
      have h0 : maxPosSum T g N x = 0 :=
        le_antisymm (not_lt.mp hx) (maxPosSum_nonneg T g N x)
      rw [h0]
      exact maxPosSum_nonneg T g N (T x)
  have hint : ∫ x, maxPosSum T g N x ∂μ ≤
      ∫ x, (E.indicator g x + maxPosSum T g N (T x)) ∂μ :=
    integral_mono hM_int (hEg_int.add hMT_int) hpt
  have hT_eq : ∫ a, maxPosSum T g N (T a) ∂μ = ∫ x, maxPosSum T g N x ∂μ := by
    rw [← integral_map hT.measurable.aemeasurable
      (hT.map_eq.symm ▸ hM_int.aestronglyMeasurable), hT.map_eq]
  rw [integral_add hEg_int hMT_int, integral_indicator hE, hT_eq] at hint
  linarith

private lemma birkhoffAverage_succ_sub_comp_abs_le {X : Type*} (T : X → X) {f : X → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (n : ℕ) (hn : 1 ≤ n) (x : X) :
    |birkhoffAverage ℝ T f (n + 1) x - birkhoffAverage ℝ T f n (T x)| ≤
      (2 * C) / ((n + 1 : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hsum_rec : birkhoffSum T f (n + 1) x = f x + birkhoffSum T f n (T x) := by
    simp only [birkhoffSum, Finset.sum_range_succ', Function.iterate_zero_apply,
      Function.iterate_succ_apply, add_comm]
  have hsum_bd : |birkhoffSum T f n (T x)| ≤ n * C := by
    calc |birkhoffSum T f n (T x)|
        ≤ ∑ i ∈ Finset.range n, |f (T^[i] (T x))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range n, C := Finset.sum_le_sum fun i _ ↦ hC _
      _ = n * C := by simp
  have havg_bd : |birkhoffAverage ℝ T f n (T x)| ≤ C := by
    rw [birkhoffAverage, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hn_pos, inv_mul_le_iff₀ hn_pos]
    exact hsum_bd
  have hdiff : birkhoffAverage ℝ T f (n + 1) x - birkhoffAverage ℝ T f n (T x) =
      (f x - birkhoffAverage ℝ T f n (T x)) / ((n + 1 : ℕ) : ℝ) := by
    rw [birkhoffAverage, birkhoffAverage, smul_eq_mul, smul_eq_mul, hsum_rec]
    field_simp [hn_pos.ne', hn1_pos.ne']
    push_cast
    ring
  rw [hdiff, abs_div, abs_of_pos hn1_pos]
  refine div_le_div_of_nonneg_right ?_ hn1_pos.le
  calc |f x - birkhoffAverage ℝ T f n (T x)|
      ≤ |f x| + |birkhoffAverage ℝ T f n (T x)| := abs_sub _ _
    _ ≤ C + C := add_le_add (hC x) havg_bd
    _ = 2 * C := by ring

private lemma ae_not_freq_birkhoffAverage_gt {X : Type*} [MeasurableSpace X] {T : X → X}
    {μ : Measure X} [IsProbabilityMeasure μ] (hErg : Ergodic T μ) {f : X → ℝ}
    (hf_meas : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) {a : ℝ}
    (ha : ∫ y, f y ∂μ < a) :
    μ {x : X | ∃ k : ℕ, ∀ N : ℕ, ∃ n ≥ N,
        a + ((k + 1 : ℕ) : ℝ)⁻¹ < birkhoffAverage ℝ T f n x} = 0 := by
  let B : Set X := {x : X | ∃ k : ℕ, ∀ N : ℕ, ∃ n ≥ N,
      a + ((k + 1 : ℕ) : ℝ)⁻¹ < birkhoffAverage ℝ T f n x}
  have hB_meas : MeasurableSet B := by
    have heq : B = ⋃ k : ℕ, ⋂ N : ℕ, ⋃ n ≥ N,
        {x : X | a + ((k + 1 : ℕ) : ℝ)⁻¹ < birkhoffAverage ℝ T f n x} := by
      ext x; simp [B]
    rw [heq]
    refine MeasurableSet.iUnion fun k ↦ MeasurableSet.iInter fun N ↦
      MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ ?_
    have hm : Measurable (fun x : X ↦ birkhoffAverage ℝ T f n x) := by
      have : (fun x : X ↦ birkhoffAverage ℝ T f n x) =
          fun x ↦ ((n : ℝ)⁻¹) * ∑ i ∈ Finset.range n, f (T^[i] x) := by
        ext x; simp [birkhoffAverage, birkhoffSum]
      rw [this]
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        hf_meas.comp (hErg.measurable.iterate i))
    exact hm measurableSet_Ioi
  have hB_inv : T ⁻¹' B = B := by
    ext x
    simp only [mem_preimage, B, mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨2 * k + 1, fun N ↦ ?_⟩
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (max C 0) * (2 * (k + 1 : ℕ) : ℝ))
      obtain ⟨n, hn, hgt⟩ := hk (max (max N N₀) 1)
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hnN : N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
      have hnN0 : N₀ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
      refine ⟨n + 1, by omega, ?_⟩
      have hdiff := birkhoffAverage_succ_sub_comp_abs_le T hC n hn1 x
      have hC0 : 0 ≤ C := (abs_nonneg (f x)).trans (hC x)
      have hsmall : (2 * C) / ((n + 1 : ℕ) : ℝ) < (2 * (k + 1 : ℕ) : ℝ)⁻¹ := by
        have hpos_k : (0 : ℝ) < 2 * (k + 1 : ℕ) := by positivity
        have hpos_n1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        rw [div_lt_iff₀ hpos_n1, ← mul_lt_mul_iff_left₀ hpos_k]
        have hrhs : (2 * (k + 1 : ℕ) : ℝ)⁻¹ * ((n + 1 : ℕ) : ℝ) * (2 * (k + 1 : ℕ) : ℝ) =
            ((n + 1 : ℕ) : ℝ) := by field_simp [hpos_k.ne']
        rw [hrhs]
        have hle1 : (N₀ : ℝ) < ((n + 1 : ℕ) : ℝ) := by
          have : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN0
          have : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
          linarith
        rw [max_eq_left hC0] at hN₀
        linarith
      have hsub := (abs_le.mp hdiff).1
      have hhalf : ((2 * k + 1 + 1 : ℕ) : ℝ)⁻¹ = (2 * (k + 1 : ℕ) : ℝ)⁻¹ := by
        congr 1; push_cast; ring
      have hsplit : ((k + 1 : ℕ) : ℝ)⁻¹ - (2 * (k + 1 : ℕ) : ℝ)⁻¹ =
          (2 * (k + 1 : ℕ) : ℝ)⁻¹ := by
        have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hkpos]; ring
      linarith
    · rintro ⟨k, hk⟩
      refine ⟨2 * k + 1, fun N ↦ ?_⟩
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (max C 0) * (2 * (k + 1 : ℕ) : ℝ))
      obtain ⟨m, hm, hgt⟩ := hk (max (max N N₀) 1 + 1)
      have hm2 : 2 ≤ m := by omega
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hn1 : 1 ≤ n := by omega
      have hnN : N ≤ n := by omega
      have hnN0 : N₀ ≤ n := by omega
      refine ⟨n, hnN, ?_⟩
      have hdiff := birkhoffAverage_succ_sub_comp_abs_le T hC n hn1 x
      have hC0 : 0 ≤ C := (abs_nonneg (f x)).trans (hC x)
      have hsmall : (2 * C) / ((n + 1 : ℕ) : ℝ) < (2 * (k + 1 : ℕ) : ℝ)⁻¹ := by
        have hpos_k : (0 : ℝ) < 2 * (k + 1 : ℕ) := by positivity
        have hpos_n1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        rw [div_lt_iff₀ hpos_n1, ← mul_lt_mul_iff_left₀ hpos_k]
        have hrhs : (2 * (k + 1 : ℕ) : ℝ)⁻¹ * ((n + 1 : ℕ) : ℝ) * (2 * (k + 1 : ℕ) : ℝ) =
            ((n + 1 : ℕ) : ℝ) := by field_simp [hpos_k.ne']
        rw [hrhs]
        have hle1 : (N₀ : ℝ) < ((n + 1 : ℕ) : ℝ) := by
          have : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN0
          have : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
          linarith
        rw [max_eq_left hC0] at hN₀
        linarith
      have hsub := (abs_le.mp hdiff).2
      have hhalf : ((2 * k + 1 + 1 : ℕ) : ℝ)⁻¹ = (2 * (k + 1 : ℕ) : ℝ)⁻¹ := by
        congr 1; push_cast; ring
      have hsplit : ((k + 1 : ℕ) : ℝ)⁻¹ - (2 * (k + 1 : ℕ) : ℝ)⁻¹ =
          (2 * (k + 1 : ℕ) : ℝ)⁻¹ := by
        have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hkpos]; ring
      linarith
  rcases hErg.prob_eq_zero_or_one hB_meas.nullMeasurableSet
      (ae_of_all _ fun x ↦ Set.ext_iff.mp hB_inv x) with h0 | h1
  · exact h0
  · exfalso
    let g : X → ℝ := fun x ↦ f x - a
    have hg_meas : Measurable g := hf_meas.sub measurable_const
    have hg_bd : ∀ x, ‖g x‖ ≤ max C 0 + |a| := fun x ↦ by
      rw [Real.norm_eq_abs]
      calc |f x - a| ≤ |f x| + |a| := abs_sub _ _
        _ ≤ max C 0 + |a| := add_le_add ((hC x).trans (le_max_left _ _)) le_rfl
    have hg_int : Integrable g μ :=
      Integrable.of_bound hg_meas.aestronglyMeasurable (max C 0 + |a|) (ae_of_all _ hg_bd)
    have hf_int : Integrable f μ :=
      Integrable.of_bound hf_meas.aestronglyMeasurable (max C 0)
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact (hC x).trans (le_max_left _ _))
    let E : ℕ → Set X := fun N ↦ {x : X | 0 < maxPosSum T g N x}
    have hE_meas : ∀ N, MeasurableSet (E N) := fun N ↦
      (measurable_maxPosSum hErg.measurable hg_meas N) measurableSet_Ioi
    have hB_sub : B ⊆ ⋃ N : ℕ, E N := by
      rintro x ⟨k, hk⟩
      obtain ⟨n, hn, hgt⟩ := hk 1
      refine mem_iUnion.mpr ⟨n, ?_⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
      have hgt_a : a < birkhoffAverage ℝ T f n x :=
        lt_trans (lt_add_of_pos_right a (by positivity)) hgt
      have hsum_pos : 0 < birkhoffSum T g n x := by
        have hrew : birkhoffSum T g n x = birkhoffSum T f n x - (n : ℝ) * a := by
          simp only [birkhoffSum, g, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
        rw [hrew]
        rw [birkhoffAverage, smul_eq_mul, lt_inv_mul_iff₀ hn_pos] at hgt_a
        linarith
      exact hsum_pos.trans_le (birkhoffSum_le_maxPosSum T g hn le_rfl x)
    have hU_ae : ∀ᵐ x ∂μ, x ∈ ⋃ N : ℕ, E N := by
      have hBc : μ Bᶜ = 0 := by
        have hadd := measure_add_measure_compl hB_meas (μ := μ)
        rw [h1, measure_univ] at hadd
        exact ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using hadd)
      have hUc : μ (⋃ N : ℕ, E N)ᶜ = 0 :=
        measure_mono_null (Set.compl_subset_compl.mpr hB_sub) hBc
      rw [ae_iff]
      exact hUc
    have htend : Tendsto (fun N ↦ ∫ x, (E N).indicator g x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ max C 0 + |a|)
        (fun N ↦ (hg_meas.indicator (hE_meas N)).aestronglyMeasurable)
        (integrable_const _) (fun N ↦ ae_of_all _ fun x ↦ ?_) ?_
      · by_cases hx : x ∈ E N
        · rw [Set.indicator_of_mem hx]; exact hg_bd x
        · rw [Set.indicator_of_notMem hx, norm_zero]; positivity
      · filter_upwards [hU_ae] with x hx
        obtain ⟨N₀, hN₀⟩ := mem_iUnion.mp hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N₀] with N hN
        have hxN : x ∈ E N := by
          have hmono : ∀ m, N₀ ≤ m → maxPosSum T g N₀ x ≤ maxPosSum T g m x := by
            intro m hm
            induction hm with
            | refl => exact le_rfl
            | step _ ih => exact ih.trans (maxPosSum_mono T g _ x)
          exact hN₀.trans_le (hmono N hN)
        exact (Set.indicator_of_mem hxN g).symm
    have hnonneg : ∀ N, 0 ≤ ∫ x, (E N).indicator g x ∂μ := fun N ↦ by
      rw [integral_indicator (hE_meas N)]
      exact setIntegral_maxPosSum_pos_nonneg hErg.toMeasurePreserving hg_meas hg_int N
    have hg_nonneg : 0 ≤ ∫ x, g x ∂μ := ge_of_tendsto htend (Eventually.of_forall hnonneg)
    have hg_eq : ∫ x, g x ∂μ = (∫ y, f y ∂μ) - a := by
      change ∫ x, (f x - a) ∂μ = _
      rw [integral_sub hf_int (integrable_const a), integral_const]
      simp [measureReal_def]
    linarith

private lemma ergodic_ae_tendsto_birkhoffAverage_of_bdd {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ] (hErg : Ergodic T μ) {f : X → ℝ}
    (hf_meas : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 (∫ y, f y ∂μ)) := by
  let I : ℝ := ∫ y, f y ∂μ
  let badUp : ℕ → Set X := fun m ↦
    {x : X | ∃ k : ℕ, ∀ N : ℕ, ∃ n ≥ N,
      (I + ((m + 1 : ℕ) : ℝ)⁻¹) + ((k + 1 : ℕ) : ℝ)⁻¹ < birkhoffAverage ℝ T f n x}
  let badDn : ℕ → Set X := fun m ↦
    {x : X | ∃ k : ℕ, ∀ N : ℕ, ∃ n ≥ N,
      (-I + ((m + 1 : ℕ) : ℝ)⁻¹) + ((k + 1 : ℕ) : ℝ)⁻¹ < birkhoffAverage ℝ T (-f) n x}
  have hUp0 : ∀ m, μ (badUp m) = 0 := fun m ↦
    ae_not_freq_birkhoffAverage_gt hErg hf_meas hC (lt_add_of_pos_right I (by positivity))
  have hDn0 : ∀ m, μ (badDn m) = 0 := fun m ↦ by
    have hneg_int : ∫ y, (-f) y ∂μ = -I := by
      change ∫ y, -f y ∂μ = -I
      rw [integral_neg]
    exact ae_not_freq_birkhoffAverage_gt hErg hf_meas.neg (C := C)
      (fun x ↦ by simpa only [Pi.neg_apply, abs_neg] using hC x)
      (by rw [hneg_int]; exact lt_add_of_pos_right (-I) (by positivity))
  have hgoodUp : ∀ᵐ x ∂μ, ∀ m, x ∉ badUp m := by
    rw [ae_all_iff]
    intro m
    rw [ae_iff]
    simpa [badUp] using hUp0 m
  have hgoodDn : ∀ᵐ x ∂μ, ∀ m, x ∉ badDn m := by
    rw [ae_all_iff]
    intro m
    rw [ae_iff]
    simpa [badDn] using hDn0 m
  filter_upwards [hgoodUp, hgoodDn] with x hxUp hxDn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  have h2m : 2 * ((m + 1 : ℕ) : ℝ)⁻¹ < ε := by
    have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hlt : 2 / ε < (m + 1 : ℕ) := by
      have : (m : ℝ) < (m + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self m
      linarith
    rw [div_lt_iff₀ hε] at hlt
    rw [mul_comm, ← div_eq_inv_mul, div_lt_iff₀ hm_pos]
    linarith
  have hnotUp := hxUp m
  simp only [badUp, mem_ofPred_eq, not_exists, not_forall, not_and, not_lt] at hnotUp
  obtain ⟨N₁, hN₁⟩ := hnotUp m
  have hnotDn := hxDn m
  simp only [badDn, mem_ofPred_eq, not_exists, not_forall, not_and, not_lt] at hnotDn
  obtain ⟨N₂, hN₂⟩ := hnotDn m
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 : birkhoffAverage ℝ T f n x ≤ I + ((m + 1 : ℕ) : ℝ)⁻¹ + ((m + 1 : ℕ) : ℝ)⁻¹ :=
    hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 : -(birkhoffAverage ℝ T f n x) ≤ -I + ((m + 1 : ℕ) : ℝ)⁻¹ + ((m + 1 : ℕ) : ℝ)⁻¹ := by
    have h2' := hN₂ n (le_trans (le_max_right _ _) hn)
    rwa [birkhoffAverage_neg, Pi.neg_apply] at h2'
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Natural extension Birkhoff ergodic theorem** (`main.tex:764-815`): if `μ` is an ergodic
Doeblin measure and `f : (ℕ → A) → ℝ` is continuous, then for a stationary `g`-chain
`(x^(n))_{n ≥ 0}` with law `markovChainLaw μ (transferKernel g hg)`,
`n⁻¹ ∑_{i < n} f(x^(i)) → ∫ f dμ` almost surely. -/
theorem ae_tendsto_birkhoffAverage_markovChainLaw {g : (ℕ → A) → ℝ} {hg : IsDoeblinFunction g}
    {μ : Measure (ℕ → A)} (hμ : IsDoeblinMeasure g hg μ)
    (hErg : Ergodic (TauCeti.Probability.shift A) μ) {f : (ℕ → A) → ℝ} (hf : Continuous f) :
    ∀ᵐ x ∂TauCeti.Probability.markovChainLaw μ (transferKernel g hg),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (x i))
        atTop (nhds (∫ y, f y ∂μ)) := by
  have := hμ.1
  have hErg_inv : Ergodic (bilateralShiftInv (TauCeti.Probability.shift A))
      (bilateralExtensionMeasure hμ.measurePreserving_shift) :=
    ergodic_bilateralShiftInv hErg
  let F : BilateralExtension (TauCeti.Probability.shift A) → ℝ :=
    fun z ↦ f (bilateralProj (TauCeti.Probability.shift A) 0 z)
  have hF_cont : Continuous F :=
    hf.comp ((continuous_apply (0 : ℤ)).comp continuous_subtype_val)
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hf.norm.continuousOn
  have hF_bd : ∀ z, |F z| ≤ M := fun z ↦ by
    have hnorm : ‖F z‖ ≤ M :=
      hM ⟨bilateralProj (TauCeti.Probability.shift A) 0 z, mem_univ _, rfl⟩
    rwa [Real.norm_eq_abs] at hnorm
  have hint_eq : ∫ z, F z ∂(bilateralExtensionMeasure hμ.measurePreserving_shift) =
      ∫ y, f y ∂μ := by
    have hproj0 := measurePreserving_bilateralProj hμ.measurePreserving_shift 0
    calc ∫ z, f (bilateralProj (TauCeti.Probability.shift A) 0 z)
          ∂(bilateralExtensionMeasure hμ.measurePreserving_shift)
        = ∫ y, f y ∂((bilateralExtensionMeasure hμ.measurePreserving_shift).map
            (bilateralProj (TauCeti.Probability.shift A) 0)) :=
          (integral_map hproj0.measurable.aemeasurable hf.aestronglyMeasurable).symm
      _ = ∫ y, f y ∂μ := by rw [hproj0.map_eq]
  have hmeas_tend : MeasurableSet {x : ℕ → (ℕ → A) |
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (x i))
        atTop (nhds (∫ z, F z ∂(bilateralExtensionMeasure hμ.measurePreserving_shift)))} := by
    have hset : {x : ℕ → (ℕ → A) |
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (x i))
          atTop (nhds (∫ z, F z ∂(bilateralExtensionMeasure hμ.measurePreserving_shift)))} =
        ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n ≥ N,
          {x : ℕ → (ℕ → A) |
            |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (x i) -
              ∫ z, F z ∂(bilateralExtensionMeasure hμ.measurePreserving_shift)| <
              ((k + 1 : ℕ) : ℝ)⁻¹} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
      rw [Metric.tendsto_atTop]
      constructor
      · intro h k
        obtain ⟨N, hN⟩ := h ((k + 1 : ℕ) : ℝ)⁻¹ (by positivity)
        exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn⟩
      · intro h ε hε
        obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
        obtain ⟨N, hN⟩ := h k
        refine ⟨N, fun n hn ↦ ?_⟩
        have hlt := hN n hn
        rw [Real.dist_eq]
        have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        have hinv_lt : ((k + 1 : ℕ) : ℝ)⁻¹ < ε := by
          rw [inv_lt_comm₀ hk_pos hε]
          have : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
          linarith
        exact hlt.trans hinv_lt
    rw [hset]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hm_n : Measurable (fun x : ℕ → (ℕ → A) ↦
        |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (x i) -
          ∫ z, F z ∂(bilateralExtensionMeasure hμ.measurePreserving_shift)|) :=
      ((measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        hf.measurable.comp (measurable_pi_apply i))).sub measurable_const).norm
    exact hm_n measurableSet_Iio
  have hbirk := ergodic_ae_tendsto_birkhoffAverage_of_bdd hErg_inv hF_cont.measurable hF_bd
  rw [← hint_eq, ← map_bilateralToForward_eq hμ,
    ae_map_iff measurable_bilateralToForward.aemeasurable hmeas_tend]
  filter_upwards [hbirk] with z hz
  have havg_eq :
      (fun n : ℕ ↦ birkhoffAverage ℝ (bilateralShiftInv (TauCeti.Probability.shift A)) F n z) =
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (bilateralToForward z i)) := by
    ext n
    dsimp only [birkhoffAverage, birkhoffSum, F, bilateralToForward]
    rw [smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    simp only [bilateralProj_apply, bilateralShiftInv_iterate_val, zero_sub]
  rwa [havg_eq] at hz

end NaturalExtensionBirkhoff

end Papers.arxiv_2303_13891
