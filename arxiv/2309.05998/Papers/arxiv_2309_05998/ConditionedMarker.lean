module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Lukas Igelbrink, Jasper Ischebeck,
   "Ancestral reproductive bias in continuous time branching trees under various sampling
   schemes", arXiv:2309.05998, https://arxiv.org/abs/2309.05998, DOI:
   https://doi.org/10.1007/s00285-024-02105-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.BellmanHarrisMarkov
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2309_05998.AncestralLineage

import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.Probability.Independence.InfinitePi

/-!
# Conditioned Ancestral Lineages via Marked Bellman–Harris Trees

This module formalizes the general marked-tree framework of Section 5 of
Jan Lukas Igelbrink and Jasper Ischebeck, *Ancestral reproductive bias in continuous-time
branching trees under various sampling schemes* (`arXiv:2309.05998`,
`II.tex`), establishing the marked-tree Campbell measure, intensity
hypotheses `(M1)` and `(M2)`, the conditioned ancestral lineage disintegration theorem, its
exponential time-homogeneous specialization, and a deterministic-lifetime
boundary counterexample. (See `Papers/arxiv_2309_05998/ConditionedMarkerBBM.lean` for the
correlated branching Brownian motion witness.)

## Main declarations

- `Papers.arxiv_2309_05998.BhLineage`, `Papers.arxiv_2309_05998.bhLineageOf`,
  `Papers.arxiv_2309_05998.bhLineageSet`: canonical ancestral lineage space and cylinder sets.
- `Papers.arxiv_2309_05998.IsTreeIndependentMarker`,
  `Papers.arxiv_2309_05998.HasPairwiseDistinctAliveMarkers`:
  formalizations of marker hypotheses `(M1)` and `(M2)`.
- `Papers.arxiv_2309_05998.bhMarkerPointMeasure`, `Papers.arxiv_2309_05998.bhMarkedCampbell`,
  `Papers.arxiv_2309_05998.ae_bhMarkerPointMeasure_singleton_le_one`,
  `Papers.arxiv_2309_05998.isFiniteMeasure_bhMarkedCampbell`,
  `Papers.arxiv_2309_05998.fst_bhMarkedCampbell`,
  `Papers.arxiv_2309_05998.bhMarkedCampbell_prod_bhLineageSet`: random marker point measure,
  Campbell
  measure, finite total mass, intensity factorization, simplicity under `(M2)`, and the joint
  Campbell formula (`\eqref{fullformula3cw}`).
- `Papers.arxiv_2309_05998.condKernel_bhMarkedCampbell_eq`,
  `Papers.arxiv_2309_05998.condKernel_bhMarkedCampbell_condKernel_eq`: conditional lineage law
  given a
  prescribed marker value (`\label{th:CW}`, `\eqref{fullformula2cw}`).
- `Papers.arxiv_2309_05998.infinitePi_nnrealExpMeasure_bhRenewalSlice_inter`,
  `Papers.arxiv_2309_05998.condKernel_bhMarkedCampbell_nnrealExpMeasure_eq`: exponential lifetime
  specialization (`II.tex:333-335`) yielding a time-homogeneous Poisson process of rate
  `r * offspringMean ν_off`.
- `Papers.arxiv_2309_05998.bhMarkedCampbell_dirac_one_zero_counterexample`: deterministic lifetime
  boundary witness showing why `bhRenewalSlice` (`\tau_j \le T < \tau_{j+1}`) is sharp.

## Source correspondence

- `II.tex`:
  - Section 5 (`\label{secCRW}`, `II.tex:261-335`):
    `Papers.arxiv_2309_05998.IsTreeIndependentMarker`,
    `Papers.arxiv_2309_05998.HasPairwiseDistinctAliveMarkers`,
    `Papers.arxiv_2309_05998.bhMarkerPointMeasure`, `Papers.arxiv_2309_05998.bhMarkedCampbell`,
    `Papers.arxiv_2309_05998.fst_bhMarkedCampbell`,
    `Papers.arxiv_2309_05998.bhMarkedCampbell_prod_bhLineageSet`,
    `Papers.arxiv_2309_05998.condKernel_bhMarkedCampbell_eq`,
    `Papers.arxiv_2309_05998.condKernel_bhMarkedCampbell_nnrealExpMeasure_eq`.

## Formalization Notes

- In `II.tex:289-331` (`\label{th:CW}`, `\eqref{fullformula2cw}`, `\eqref{fullformula3cw}`),
  right-continuity of `bhPopSize` (`B_u \le T < D_u`) requires `bhRenewalSlice T j`
  (`\tau_j \le T < \tau_{j+1}`) rather than `\tau_{j+1} \ge T` or strict `t_j < T`, and at `j = 0`
  (`II.tex:312`) the survival event is `\tau_1 > T` rather than `\tau_1 \le T`;
  `Papers.arxiv_2309_05998.bhMarkedCampbell_dirac_one_zero_counterexample` witnesses the
  boundary at
  `\mu = Measure.dirac 1`, `T = 1`, `j = 0`.
- In `II.tex:317` (`\sum_{k=1}^{\ell_1} 1_{\{\mathcal{U}_k \cap ds \ne \emptyset\}}`), the equality
  for disjoint marker sets requires `1` to be interpreted on the event where `{s}` meets the
  union (implicit in the Campbell intensity of `II.tex:319`), which our `Measure.sum` formulation
  captures directly without set-intersection ambiguity.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2309_05998

open ProbabilityTheory

open TauCeti.Probability

private lemma measurable_measure_prodMk_left {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure β) [SFinite μ] {S : Set (α × β)} (hS : MeasurableSet S) :
    Measurable fun x : α ↦ μ (Prod.mk x ⁻¹' S) := by
  have heq : (fun x : α ↦ μ (Prod.mk x ⁻¹' S)) =
      fun x ↦ ∫⁻ y : β, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂μ := by
    funext x; rw [← lintegral_indicator_one (hS.preimage measurable_prodMk_left)]
    exact lintegral_congr fun y ↦ by by_cases hy : (x, y) ∈ S <;> simp [hy]
  rw [heq]; exact (measurable_const.indicator hS).lintegral_prod_right'

/-! ### 1. Ancestral lineage space and marker hypotheses (M1) and (M2) -/

section SetupAndHypotheses

/-- Canonical ancestral lineage space `Σ j : ℕ, (Fin j → ℝ≥0) × (Fin j → ℕ)`, encoding the
generation `j`, ancestral reproduction times `(T_1, ..., T_j)`, and ancestral offspring counts
`(L_1, ..., L_j)`. -/
abbrev BhLineage : Type := Σ j : ℕ, (Fin j → ℝ≥0) × (Fin j → ℕ)

private lemma sigma_mk_inj {ι : Type*} {α : ι → Type*} (i : ι) :
    Function.Injective (Sigma.mk i : α i → Σ k, α k) :=
  fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2

private lemma measurableSet_sigma_iff {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {s : Set (Σ i, α i)} :
    MeasurableSet s ↔ ∀ i, MeasurableSet (Sigma.mk i ⁻¹' s) := by
  change MeasurableSet[⨅ i, (‹∀ i, MeasurableSpace (α i)› i).map (Sigma.mk i)] s ↔ _
  rw [MeasurableSpace.measurableSet_iInf]; rfl

private lemma borelSpace_sigma {ι : Type*} [Countable ι] {α : ι → Type*}
    [∀ i, TopologicalSpace (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, BorelSpace (α i)] :
    BorelSpace (Σ i, α i) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · intro s hs; rw [measurableSet_sigma_iff] at hs
    let m_b : MeasurableSpace (Σ i, α i) := borel (Σ i, α i)
    have himage : ∀ (i : ι) (u : Set (α i)),
        MeasurableSet u → MeasurableSet[m_b] (Sigma.mk i '' u) := fun i u hu ↦ by
      induction u, hu using MeasurableSet.induction_on_open with
      | isOpen u huo =>
        exact @MeasurableSpace.measurableSet_generateFrom _ {s | IsOpen s} (Sigma.mk i '' u)
          (isOpenMap_sigmaMk u huo)
      | compl u _ ih =>
        have hcomp : Sigma.mk i '' uᶜ = Set.range (Sigma.mk i) \ (Sigma.mk i '' u) := by
          ext x
          refine ⟨fun ⟨y, hy, heq⟩ ↦ ⟨⟨y, heq⟩, fun ⟨z, hz, h⟩ ↦ ?_⟩,
            fun ⟨⟨y, heq⟩, hnot⟩ ↦ ⟨y, fun hy ↦ hnot ⟨y, hy, heq⟩, heq⟩⟩
          subst heq; exact hy (sigma_mk_inj i h ▸ hz)
        rw [hcomp]
        exact (@MeasurableSpace.measurableSet_generateFrom _ {s | IsOpen s}
          (Set.range (Sigma.mk i)) isOpen_range_sigmaMk).diff ih
      | iUnion f _ _ ih =>
        rw [Set.image_iUnion]; exact @MeasurableSet.iUnion _ _ m_b _ _ ih
    have hdecomp : s = ⋃ i : ι, Sigma.mk i '' (Sigma.mk i ⁻¹' s) := by
      ext ⟨i, x⟩
      exact ⟨fun h ↦ Set.mem_iUnion.mpr ⟨i, x, h, rfl⟩, fun h ↦ by
        rcases Set.mem_iUnion.mp h with ⟨j, y, hy, heq⟩
        obtain ⟨rfl, rfl⟩ := Sigma.ext_iff.mp heq; exact hy⟩
    rw [hdecomp]; exact @MeasurableSet.iUnion _ _ m_b _ _ fun i ↦ himage i (Sigma.mk i ⁻¹' s) (hs i)
  · refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
    rw [measurableSet_sigma_iff]; exact fun i ↦ (isOpen_sigma_iff.mp hs i).measurableSet

instance instStandardBorelSpaceBhLineage : StandardBorelSpace BhLineage := by
  have hpol_nn : PolishSpace ℝ≥0 := NNReal.isClosedEmbedding_coe.polishSpace
  have hpol_comp : ∀ j : ℕ, PolishSpace ((Fin j → ℝ≥0) × (Fin j → ℕ)) := fun _ ↦ inferInstance
  have hbor_comp : ∀ j : ℕ, BorelSpace ((Fin j → ℝ≥0) × (Fin j → ℕ)) := fun _ ↦ inferInstance
  have hbor : BorelSpace BhLineage := borelSpace_sigma
  exact @standardBorel_of_polish BhLineage _ _ hbor inferInstance

instance instNonemptyBhLineage : Nonempty BhLineage := ⟨⟨0, Fin.elim0, Fin.elim0⟩⟩

/-- Canonical ancestral lineage `(u.length, T_1, ..., T_j, L_1, ..., L_j)` of an Ulam–Harris
node `u` in Bellman–Harris configuration `ω`. -/
def bhLineageOf (ω : List ℕ → ℕ × ℝ≥0) (u : List ℕ) : BhLineage :=
  ⟨u.length, bhLineageTimesLen u.length ω u, bhLineageOffspringLen u.length ω u⟩

/-- Definitional unfolding of `Papers.arxiv_2309_05998.bhLineageOf`. -/
theorem bhLineageOf_def (ω : List ℕ → ℕ × ℝ≥0) (u : List ℕ) :
    bhLineageOf ω u =
      ⟨u.length, bhLineageTimesLen u.length ω u, bhLineageOffspringLen u.length ω u⟩ := rfl

/-- Measurability of `Papers.arxiv_2309_05998.bhLineageOf · u`. -/
@[fun_prop]
theorem measurable_bhLineageOf (u : List ℕ) : Measurable (fun ω ↦ bhLineageOf ω u) := by
  rw [show (fun ω ↦ bhLineageOf ω u) = fun ω ↦
      Sigma.mk u.length (bhLineageTimesLen u.length ω u, bhLineageOffspringLen u.length ω u) from
    funext fun ω ↦ bhLineageOf_def ω u]
  exact (Measurable.of_le_map (iInf_le _ u.length)).comp
    ((measurable_bhLineageTimesLen u.length u).prodMk (measurable_bhLineageOffspringLen u.length u))

/-- Cylinder event in `BhLineage` fixing generation `j`, ancestral reproduction-time set `A`, and
ancestral offspring tuple `ℓ`. -/
def bhLineageSet (j : ℕ) (A : Set (Fin j → ℝ≥0)) (ℓ : Fin j → ℕ) : Set BhLineage :=
  @Sigma.mk ℕ (fun n ↦ (Fin n → ℝ≥0) × (Fin n → ℕ)) j '' (A ×ˢ {ℓ})

/-- Definitional unfolding of `Papers.arxiv_2309_05998.bhLineageSet`. -/
theorem bhLineageSet_def (j : ℕ) (A : Set (Fin j → ℝ≥0)) (ℓ : Fin j → ℕ) :
    bhLineageSet j A ℓ =
      @Sigma.mk ℕ (fun n ↦ (Fin n → ℝ≥0) × (Fin n → ℕ)) j '' (A ×ˢ {ℓ}) := rfl

/-- Membership characterization for `Papers.arxiv_2309_05998.bhLineageSet`. -/
theorem mem_bhLineageSet_iff {j : ℕ} {A : Set (Fin j → ℝ≥0)} {ℓ : Fin j → ℕ} {z : BhLineage} :
    z ∈ bhLineageSet j A ℓ ↔ ∃ h : z.1 = j, (h ▸ z.2.1) ∈ A ∧ (h ▸ z.2.2) = ℓ := by
  rw [bhLineageSet_def]; rcases z with ⟨k, t, o⟩
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, heq⟩
    simp only [Set.mem_singleton_iff] at hy; subst hy
    obtain ⟨rfl, heq'⟩ := Sigma.mk.inj_iff.mp heq
    rw [heq_iff_eq] at heq'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq'; exact ⟨rfl, hx, rfl⟩
  · rintro ⟨rfl, ht, ho⟩; exact ⟨(t, o), ⟨ht, ho⟩, rfl⟩

/-- Explicit comprehension form of `Papers.arxiv_2309_05998.bhLineageSet`. -/
theorem bhLineageSet_eq_setOf (j : ℕ) (A : Set (Fin j → ℝ≥0)) (ℓ : Fin j → ℕ) :
    bhLineageSet j A ℓ =
      {z : BhLineage | z.1 = j ∧ ∃ h : z.1 = j, (h ▸ z.2.1) ∈ A ∧ (h ▸ z.2.2) = ℓ} := by
  ext z; simp only [mem_bhLineageSet_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h, ht, ho⟩ ↦ ⟨h, h, ht, ho⟩, fun ⟨_, h⟩ ↦ h⟩

private lemma cast_bhLineageTimesLen {j k : ℕ} (h : j = k) (ω : List ℕ → ℕ × ℝ≥0) (u : List ℕ) :
    h ▸ bhLineageTimesLen j ω u = bhLineageTimesLen k ω u := by subst h; rfl

private lemma cast_bhLineageOffspringLen {j k : ℕ} (h : j = k) (ω : List ℕ → ℕ × ℝ≥0)
    (u : List ℕ) : h ▸ bhLineageOffspringLen j ω u = bhLineageOffspringLen k ω u := by subst h; rfl

@[simp, grind =]
theorem bhLineageOf_mem_bhLineageSet_iff {ω : List ℕ → ℕ × ℝ≥0} {u : List ℕ}
    {j : ℕ} {A : Set (Fin j → ℝ≥0)} {ℓ : Fin j → ℕ} :
    bhLineageOf ω u ∈ bhLineageSet j A ℓ ↔
      u.length = j ∧ bhLineageTimesLen j ω u ∈ A ∧ bhLineageOffspringLen j ω u = ℓ := by
  rw [bhLineageOf_def, mem_bhLineageSet_iff]; dsimp only
  refine ⟨fun ⟨h, ht, ho⟩ ↦ ⟨h, cast_bhLineageTimesLen h ω u ▸ ht,
    cast_bhLineageOffspringLen h ω u ▸ ho⟩, fun ⟨h, ht, ho⟩ ↦ ⟨h, ?_, ?_⟩⟩
  · rwa [cast_bhLineageTimesLen h]
  · rwa [cast_bhLineageOffspringLen h]

/-- Measurability of `Papers.arxiv_2309_05998.bhLineageSet` when `A` is measurable. -/
theorem measurableSet_bhLineageSet {j : ℕ} {A : Set (Fin j → ℝ≥0)} (hA : MeasurableSet A)
    (ℓ : Fin j → ℕ) : MeasurableSet (bhLineageSet j A ℓ) := by
  rw [bhLineageSet_def, measurableSet_sigma_iff]; intro k
  by_cases hk : k = j
  · subst hk; rw [(sigma_mk_inj k).preimage_image _]; exact hA.prod (measurableSet_singleton ℓ)
  · have hpre : @Sigma.mk ℕ (fun n ↦ (Fin n → ℝ≥0) × (Fin n → ℕ)) k ⁻¹'
        (@Sigma.mk ℕ (fun n ↦ (Fin n → ℝ≥0) × (Fin n → ℕ)) j '' (A ×ˢ {ℓ})) = ∅ := by
      ext p; simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false,
        not_exists, not_and]
      rintro _ _ heq; exact hk (Sigma.mk.inj_iff.mp heq).1.symm
    rw [hpre]; exact MeasurableSet.empty

/-- Marker hypothesis `(M1)`: each node's mark is `P`-a.e. measurable and, on the event that `u`
is alive at time `T`, its conditional distribution given the Bellman–Harris tree `ω_BH` is `ν`. -/
def IsTreeIndependentMarker {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (ω_BH : Ω → (List ℕ → ℕ × ℝ≥0)) (M : Ω → List ℕ → E)
    (ν : Measure E) (T : ℝ≥0) : Prop :=
  (∀ u : List ℕ, AEMeasurable (fun ω ↦ M ω u) P) ∧
    ∀ (u : List ℕ) {S : Set (List ℕ → ℕ × ℝ≥0)} {B : Set E},
      MeasurableSet S → MeasurableSet B →
        P {ω | u ∈ bhAliveAtSet (ω_BH ω) T ∧ ω_BH ω ∈ S ∧ M ω u ∈ B} =
          P {ω | u ∈ bhAliveAtSet (ω_BH ω) T ∧ ω_BH ω ∈ S} * ν B

/-- Definitional characterization of `Papers.arxiv_2309_05998.IsTreeIndependentMarker`. -/
theorem isTreeIndependentMarker_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (ω_BH : Ω → (List ℕ → ℕ × ℝ≥0)) (M : Ω → List ℕ → E)
    (ν : Measure E) (T : ℝ≥0) :
    IsTreeIndependentMarker P ω_BH M ν T ↔
      (∀ u : List ℕ, AEMeasurable (fun ω ↦ M ω u) P) ∧
        ∀ (u : List ℕ) {S : Set (List ℕ → ℕ × ℝ≥0)} {B : Set E},
          MeasurableSet S → MeasurableSet B →
            P {ω | u ∈ bhAliveAtSet (ω_BH ω) T ∧ ω_BH ω ∈ S ∧ M ω u ∈ B} =
              P {ω | u ∈ bhAliveAtSet (ω_BH ω) T ∧ ω_BH ω ∈ S} * ν B := Iff.rfl

/-- Almost-everywhere measurability of individual marks under `(M1)`. -/
theorem IsTreeIndependentMarker.aemeasurable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {ω_BH : Ω → (List ℕ → ℕ × ℝ≥0)} {M : Ω → List ℕ → E}
    {ν : Measure E} {T : ℝ≥0} (hM1 : IsTreeIndependentMarker P ω_BH M ν T) (u : List ℕ) :
    AEMeasurable (fun ω ↦ M ω u) P :=
  ((isTreeIndependentMarker_iff P ω_BH M ν T).mp hM1).1 u

/-- Conditional product factorization under `(M1)`. -/
theorem IsTreeIndependentMarker.measure_inter {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {ω_BH : Ω → (List ℕ → ℕ × ℝ≥0)} {M : Ω → List ℕ → E}
    {ν : Measure E} {T : ℝ≥0} (hM1 : IsTreeIndependentMarker P ω_BH M ν T)
    (u : List ℕ) {S : Set (List ℕ → ℕ × ℝ≥0)} {B : Set E}
    (hS : MeasurableSet S) (hB : MeasurableSet B) :
    P {ω | u ∈ bhAliveAtSet (ω_BH ω) T ∧ ω_BH ω ∈ S ∧ M ω u ∈ B} =
      P {ω | u ∈ bhAliveAtSet (ω_BH ω) T ∧ ω_BH ω ∈ S} * ν B :=
  ((isTreeIndependentMarker_iff P ω_BH M ν T).mp hM1).2 u hS hB

/-- Marker hypothesis `(M2)`: almost surely all individuals alive at time `T` carry pairwise
distinct markers. -/
def HasPairwiseDistinctAliveMarkers {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ω_BH : Ω → (List ℕ → ℕ × ℝ≥0)) (M : Ω → List ℕ → E) (T : ℝ≥0) : Prop :=
  ∀ᵐ ω ∂P, ∀ u ∈ bhAliveAtSet (ω_BH ω) T, ∀ v ∈ bhAliveAtSet (ω_BH ω) T,
    u ≠ v → M ω u ≠ M ω v

/-- Definitional characterization of `Papers.arxiv_2309_05998.HasPairwiseDistinctAliveMarkers`. -/
theorem hasPairwiseDistinctAliveMarkers_iff {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ω_BH : Ω → (List ℕ → ℕ × ℝ≥0)) (M : Ω → List ℕ → E) (T : ℝ≥0) :
    HasPairwiseDistinctAliveMarkers P ω_BH M T ↔
      ∀ᵐ ω ∂P, ∀ u ∈ bhAliveAtSet (ω_BH ω) T, ∀ v ∈ bhAliveAtSet (ω_BH ω) T,
        u ≠ v → M ω u ≠ M ω v := Iff.rfl

end SetupAndHypotheses

/-! ### 2. Random marker point measure and Campbell measure -/

section PointAndCampbell

private lemma measurableSet_mem_bhAliveAtSet (u : List ℕ) (T : ℝ≥0) :
    MeasurableSet {ω : List ℕ → ℕ × ℝ≥0 | u ∈ bhAliveAtSet ω T} := by
  rw [show {ω : List ℕ → ℕ × ℝ≥0 | u ∈ bhAliveAtSet ω T} =
      {ω | ulamHarrisAlive (bhOffspring ω) u = true} ∩
        ({ω | bhBirthTime ω u ≤ T} ∩ {ω | T < bhDeathTime ω u}) by
    ext ω; simp [mem_bhAliveAtSet_iff]]
  exact (((measurable_ulamHarrisAlive u).comp measurable_bhOffspring)
      (measurableSet_singleton true)).inter
    ((measurableSet_le (measurable_bhBirthTime u) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_bhDeathTime u)))

/-- Random point measure formed by the markers of all individuals alive at time `T`. -/
def bhMarkerPointMeasure {Ω E : Type*} [MeasurableSpace E]
    (ω_BH : Ω → (List ℕ → ℕ × ℝ≥0)) (M : Ω → List ℕ → E) (T : ℝ≥0) (ω : Ω) : Measure E :=
  Measure.sum fun u : List ℕ ↦ (bhAliveAtSet (ω_BH ω) T).indicator (fun u ↦ Measure.dirac (M ω u)) u

/-- Definitional unfolding of `Papers.arxiv_2309_05998.bhMarkerPointMeasure`. -/
theorem bhMarkerPointMeasure_def {Ω E : Type*} [MeasurableSpace E]
    (ω_BH : Ω → (List ℕ → ℕ × ℝ≥0)) (M : Ω → List ℕ → E) (T : ℝ≥0) (ω : Ω) :
    bhMarkerPointMeasure ω_BH M T ω =
      Measure.sum fun u : List ℕ ↦
        (bhAliveAtSet (ω_BH ω) T).indicator (fun u ↦ Measure.dirac (M ω u)) u := rfl

@[simp]
theorem bhMarkerPointMeasure_apply {Ω E : Type*} [MeasurableSpace E]
    (ω_BH : Ω → (List ℕ → ℕ × ℝ≥0)) (M : Ω → List ℕ → E) (T : ℝ≥0) (ω : Ω) (B : Set E) :
    bhMarkerPointMeasure ω_BH M T ω B =
      ∑' u : List ℕ, (bhAliveAtSet (ω_BH ω) T).indicator (fun u ↦ Measure.dirac (M ω u) B) u := by
  rw [bhMarkerPointMeasure_def, Measure.sum_apply_of_countable]
  exact tsum_congr fun u ↦ by by_cases hu : u ∈ bhAliveAtSet (ω_BH ω) T <;> simp [hu]

/-- Under `(M2)`, almost surely `Papers.arxiv_2309_05998.bhMarkerPointMeasure` is simple (assigns
mass
at most `1` to every singleton `{s}`). -/
theorem ae_bhMarkerPointMeasure_singleton_le_one {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    {P : Measure Ω} {ω_BH : Ω → (List ℕ → ℕ × ℝ≥0)} {M : Ω → List ℕ → E} {T : ℝ≥0}
    (hM2 : HasPairwiseDistinctAliveMarkers P ω_BH M T) :
    ∀ᵐ ω ∂P, ∀ s : E, bhMarkerPointMeasure ω_BH M T ω {s} ≤ 1 := by
  classical
  filter_upwards [(hasPairwiseDistinctAliveMarkers_iff P ω_BH M T).mp hM2] with ω hω s
  rw [bhMarkerPointMeasure_apply]
  by_cases hex : ∃ u ∈ bhAliveAtSet (ω_BH ω) T, M ω u = s
  · obtain ⟨u₀, hu₀, hMu₀⟩ := hex
    rw [tsum_eq_single u₀]
    · simp [hu₀, hMu₀, Measure.dirac_apply' _ (measurableSet_singleton s)]
    · intro u hu
      by_cases hua : u ∈ bhAliveAtSet (ω_BH ω) T
      · rw [Set.indicator_of_mem hua, Measure.dirac_apply' _ (measurableSet_singleton s),
          Set.indicator_of_notMem (by simp [hMu₀ ▸ hω u hua u₀ hu₀ hu])]
      · rw [Set.indicator_of_notMem hua]
  · rw [tsum_eq_zero_iff.mpr fun u ↦ ?_]
    · exact zero_le_one
    · by_cases hua : u ∈ bhAliveAtSet (ω_BH ω) T
      · rw [Set.indicator_of_mem hua, Measure.dirac_apply' _ (measurableSet_singleton s),
          Set.indicator_of_notMem (show M ω u ∉ ({s} : Set E) from fun heq ↦ hex ⟨u, hua, heq⟩)]
      · rw [Set.indicator_of_notMem hua]

/-- Marked Campbell measure on `E × BhLineage`, summing over Ulam–Harris nodes `u` the pushforward
of `P` restricted to `{u ∈ bhAliveAtSet (ω_BH ω) T}` under `ω ↦ (M ω u, bhLineageOf (ω_BH ω) u)`.
-/
def bhMarkedCampbell {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (ω_BH : Ω → (List ℕ → ℕ × ℝ≥0)) (M : Ω → List ℕ → E)
    (T : ℝ≥0) : Measure (E × BhLineage) :=
  Measure.sum fun u : List ℕ ↦
    (P.restrict {ω | u ∈ bhAliveAtSet (ω_BH ω) T}).map
      (fun ω ↦ (M ω u, bhLineageOf (ω_BH ω) u))

/-- Definitional unfolding of `Papers.arxiv_2309_05998.bhMarkedCampbell`. -/
theorem bhMarkedCampbell_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (ω_BH : Ω → (List ℕ → ℕ × ℝ≥0)) (M : Ω → List ℕ → E) (T : ℝ≥0) :
    bhMarkedCampbell P ω_BH M T =
      Measure.sum fun u : List ℕ ↦
        (P.restrict {ω | u ∈ bhAliveAtSet (ω_BH ω) T}).map
          (fun ω ↦ (M ω u, bhLineageOf (ω_BH ω) u)) := rfl

/-- Evaluation of `Papers.arxiv_2309_05998.bhMarkedCampbell` on arbitrary sets. -/
theorem bhMarkedCampbell_apply {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (ω_BH : Ω → (List ℕ → ℕ × ℝ≥0)) (M : Ω → List ℕ → E) (T : ℝ≥0)
    (S : Set (E × BhLineage)) :
    bhMarkedCampbell P ω_BH M T S =
      ∑' u : List ℕ, ((P.restrict {ω | u ∈ bhAliveAtSet (ω_BH ω) T}).map
        (fun ω ↦ (M ω u, bhLineageOf (ω_BH ω) u))) S := by
  rw [bhMarkedCampbell_def, Measure.sum_apply_of_countable]

/-- Evaluation of `Papers.arxiv_2309_05998.bhMarkedCampbell` on measurable sets under a.e.
measurability
of `ω_BH` and `M`. -/
theorem bhMarkedCampbell_apply_measurable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {ω_BH : Ω → (List ℕ → ℕ × ℝ≥0)} {M : Ω → List ℕ → E} {T : ℝ≥0}
    (hω_meas : AEMeasurable ω_BH P) (hM_meas : ∀ u : List ℕ, AEMeasurable (fun ω ↦ M ω u) P)
    {S : Set (E × BhLineage)} (hS : MeasurableSet S) :
    bhMarkedCampbell P ω_BH M T S =
      ∑' u : List ℕ, P {ω | u ∈ bhAliveAtSet (ω_BH ω) T ∧
        (M ω u, bhLineageOf (ω_BH ω) u) ∈ S} := by
  rw [bhMarkedCampbell_apply]; refine tsum_congr fun u ↦ ?_
  have hm : AEMeasurable (fun ω ↦ (M ω u, bhLineageOf (ω_BH ω) u))
      (P.restrict {ω | u ∈ bhAliveAtSet (ω_BH ω) T}) :=
    ((hM_meas u).prodMk ((measurable_bhLineageOf u).comp_aemeasurable hω_meas)).restrict
  rw [Measure.map_apply_of_aemeasurable hm hS, Measure.restrict_apply₀ (hm.nullMeasurable hS)]
  congr 1; ext ω; simp [and_comm]

/-- Evaluation of `Papers.arxiv_2309_05998.bhMarkedCampbell` on measurable rectangles `B ×ˢ C`. -/
theorem bhMarkedCampbell_apply_prod {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {ω_BH : Ω → (List ℕ → ℕ × ℝ≥0)} {M : Ω → List ℕ → E} {T : ℝ≥0}
    (hω_meas : AEMeasurable ω_BH P) (hM_meas : ∀ u : List ℕ, AEMeasurable (fun ω ↦ M ω u) P)
    {B : Set E} {C : Set BhLineage} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    bhMarkedCampbell P ω_BH M T (B ×ˢ C) =
      ∑' u : List ℕ, P {ω | u ∈ bhAliveAtSet (ω_BH ω) T ∧
        bhLineageOf (ω_BH ω) u ∈ C ∧ M ω u ∈ B} := by
  rw [bhMarkedCampbell_apply_measurable hω_meas hM_meas (hB.prod hC)]
  exact tsum_congr fun u ↦ by congr 1; ext ω; simp [and_comm, and_left_comm]

private lemma lintegral_bhPopCount_eq_tsum_measure (ν_off : Measure ℕ) (μ : Measure ℝ≥0)
    (T : ℝ≥0) :
    (∫⁻ ω : List ℕ → ℕ × ℝ≥0, bhPopCount ω T ∂bhTreeMeasure ν_off μ) =
      ∑' u : List ℕ, (bhTreeMeasure ν_off μ) {ω | u ∈ bhAliveAtSet ω T} := by
  classical
  have heq : ∀ u : List ℕ, (fun ω : List ℕ → ℕ × ℝ≥0 ↦
        (bhAliveAtSet ω T).indicator (fun _ ↦ (1 : ℝ≥0∞)) u) =
      {ω : List ℕ → ℕ × ℝ≥0 | u ∈ bhAliveAtSet ω T}.indicator (fun _ ↦ (1 : ℝ≥0∞)) :=
    fun u ↦ by ext ω; simp [Set.indicator_apply]
  calc ∫⁻ ω, bhPopCount ω T ∂bhTreeMeasure ν_off μ
      = ∫⁻ ω, ∑' u : List ℕ, (bhAliveAtSet ω T).indicator (fun _ ↦ (1 : ℝ≥0∞)) u
          ∂bhTreeMeasure ν_off μ := lintegral_congr fun ω ↦ bhPopCount_def ω T
    _ = ∑' u : List ℕ, ∫⁻ ω, (bhAliveAtSet ω T).indicator (fun _ ↦ (1 : ℝ≥0∞)) u
          ∂bhTreeMeasure ν_off μ := lintegral_tsum fun u ↦ by
        rw [heq u]
        exact (measurable_const.indicator (measurableSet_mem_bhAliveAtSet u T)).aemeasurable
    _ = ∑' u : List ℕ, (bhTreeMeasure ν_off μ) {ω | u ∈ bhAliveAtSet ω T} := tsum_congr fun u ↦ by
        rw [heq u, lintegral_indicator (measurableSet_mem_bhAliveAtSet u T),
          setLIntegral_const, one_mul]

private lemma ofReal_bhMean_eq_lintegral_bhPopCount (ν_off : Measure ℕ) (μ : Measure ℝ≥0)
    [HasFiniteOffspringMean ν_off] [IsProbabilityMeasure μ]
    (h0 : offspringMean ν_off * μ.real {0} < 1) (T : ℝ≥0) :
    ENNReal.ofReal (bhMean ν_off μ T) =
      ∫⁻ ω : List ℕ → ℕ × ℝ≥0, bhPopCount ω T ∂bhTreeMeasure ν_off μ := by
  obtain ⟨θ, hθ, hr⟩ := exists_exp_decay_lt_one μ h0
  have hfin : ∫⁻ ω : List ℕ → ℕ × ℝ≥0, bhPopCount ω T ∂bhTreeMeasure ν_off μ < ⊤ :=
    (lintegral_mono fun ω ↦ bhPopCount_le_bhBornCount ω T).trans_lt
      ((lintegral_bhBornCount_le ν_off μ hθ.le hr T).trans_lt ENNReal.ofReal_lt_top)
  rw [bhMean_eq_toReal_lintegral_bhPopCount ν_off μ h0 T, ENNReal.ofReal_toReal hfin.ne]

/-- Exact total mass of `Papers.arxiv_2309_05998.bhMarkedCampbell`: `ENNReal.ofReal (bhMean ν_off
μ T)`.
-/
theorem bhMarkedCampbell_univ {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {ν_off : Measure ℕ} {μ : Measure ℝ≥0}
    [HasFiniteOffspringMean ν_off] [IsProbabilityMeasure μ]
    (h0 : offspringMean ν_off * μ.real {0} < 1)
    {ω_BH : Ω → (List ℕ → ℕ × ℝ≥0)} (hω : HasLaw ω_BH (bhTreeMeasure ν_off μ) P)
    {M : Ω → List ℕ → E} (hM_meas : ∀ u : List ℕ, AEMeasurable (fun ω ↦ M ω u) P)
    (T : ℝ≥0) :
    bhMarkedCampbell P ω_BH M T Set.univ = ENNReal.ofReal (bhMean ν_off μ T) := by
  rw [bhMarkedCampbell_apply_measurable hω.aemeasurable hM_meas MeasurableSet.univ]
  have htsum : (∑' u : List ℕ, P {ω | u ∈ bhAliveAtSet (ω_BH ω) T ∧
        (M ω u, bhLineageOf (ω_BH ω) u) ∈ (Set.univ : Set (E × BhLineage))}) =
      ∑' u : List ℕ, (bhTreeMeasure ν_off μ) {ω' | u ∈ bhAliveAtSet ω' T} := tsum_congr fun u ↦ by
    rw [show {ω : Ω | u ∈ bhAliveAtSet (ω_BH ω) T ∧
          (M ω u, bhLineageOf (ω_BH ω) u) ∈ (Set.univ : Set (E × BhLineage))} =
        ω_BH ⁻¹' {ω' | u ∈ bhAliveAtSet ω' T} from by ext ω; simp,
      ← Measure.map_apply_of_aemeasurable hω.aemeasurable
        (measurableSet_mem_bhAliveAtSet u T), hω.map_eq]
  rw [htsum, ← lintegral_bhPopCount_eq_tsum_measure,
    ofReal_bhMean_eq_lintegral_bhPopCount ν_off μ h0]

/-- Finiteness of `Papers.arxiv_2309_05998.bhMarkedCampbell` under the Bellman–Harris nonexplosion
condition. -/
theorem isFiniteMeasure_bhMarkedCampbell {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {ν_off : Measure ℕ} {μ : Measure ℝ≥0}
    [HasFiniteOffspringMean ν_off] [IsProbabilityMeasure μ]
    (h0 : offspringMean ν_off * μ.real {0} < 1)
    {ω_BH : Ω → (List ℕ → ℕ × ℝ≥0)} (hω : HasLaw ω_BH (bhTreeMeasure ν_off μ) P)
    {M : Ω → List ℕ → E} (hM_meas : ∀ u : List ℕ, AEMeasurable (fun ω ↦ M ω u) P) (T : ℝ≥0) :
    IsFiniteMeasure (bhMarkedCampbell P ω_BH M T) :=
  ⟨by rw [bhMarkedCampbell_univ h0 hω hM_meas T]; exact ENNReal.ofReal_lt_top⟩

/-- First marginal (`II.tex:300`) of `Papers.arxiv_2309_05998.bhMarkedCampbell`:
`(bhMarkedCampbell P ω_BH M T).fst = ENNReal.ofReal (bhMean ν_off μ T) • ν`. -/
theorem fst_bhMarkedCampbell {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {ν_off : Measure ℕ} {μ : Measure ℝ≥0} {ν : Measure E}
    [HasFiniteOffspringMean ν_off] [IsProbabilityMeasure μ]
    (h0 : offspringMean ν_off * μ.real {0} < 1)
    {ω_BH : Ω → (List ℕ → ℕ × ℝ≥0)} (hω : HasLaw ω_BH (bhTreeMeasure ν_off μ) P)
    {M : Ω → List ℕ → E} {T : ℝ≥0} (hM1 : IsTreeIndependentMarker P ω_BH M ν T) :
    (bhMarkedCampbell P ω_BH M T).fst = ENNReal.ofReal (bhMean ν_off μ T) • ν := by
  ext B hB
  rw [Measure.fst_apply hB, ← Set.prod_univ,
    bhMarkedCampbell_apply_prod hω.aemeasurable hM1.aemeasurable hB MeasurableSet.univ,
    smul_apply, smul_eq_mul]
  have hterm : ∀ u : List ℕ,
      P {ω | u ∈ bhAliveAtSet (ω_BH ω) T ∧
          bhLineageOf (ω_BH ω) u ∈ (Set.univ : Set BhLineage) ∧ M ω u ∈ B} =
        (bhTreeMeasure ν_off μ) {ω' | u ∈ bhAliveAtSet ω' T} * ν B := fun u ↦ by
    rw [show {ω : Ω | u ∈ bhAliveAtSet (ω_BH ω) T ∧
          bhLineageOf (ω_BH ω) u ∈ (Set.univ : Set BhLineage) ∧ M ω u ∈ B} =
        {ω | u ∈ bhAliveAtSet (ω_BH ω) T ∧ ω_BH ω ∈ Set.univ ∧ M ω u ∈ B} from by ext ω; simp,
      hM1.measure_inter u MeasurableSet.univ hB,
      show {ω : Ω | u ∈ bhAliveAtSet (ω_BH ω) T ∧ ω_BH ω ∈ Set.univ} =
        ω_BH ⁻¹' {ω' | u ∈ bhAliveAtSet ω' T} from by ext ω; simp,
      ← Measure.map_apply_of_aemeasurable hω.aemeasurable
        (measurableSet_mem_bhAliveAtSet u T), hω.map_eq]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, ← lintegral_bhPopCount_eq_tsum_measure,
    ofReal_bhMean_eq_lintegral_bhPopCount ν_off μ h0]

/-- Expected marker point-measure evaluation (`II.tex:300, 319`):
`∫⁻ ω, bhMarkerPointMeasure ω_BH M T ω B ∂P = ENNReal.ofReal (bhMean ν_off μ T) * ν B`. -/
theorem lintegral_bhMarkerPointMeasure_eq {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {ν_off : Measure ℕ} {μ : Measure ℝ≥0} {ν : Measure E}
    [HasFiniteOffspringMean ν_off] [IsProbabilityMeasure μ]
    (h0 : offspringMean ν_off * μ.real {0} < 1)
    {ω_BH : Ω → (List ℕ → ℕ × ℝ≥0)} (hω : HasLaw ω_BH (bhTreeMeasure ν_off μ) P)
    {M : Ω → List ℕ → E} {T : ℝ≥0} (hM1 : IsTreeIndependentMarker P ω_BH M ν T)
    {B : Set E} (hB : MeasurableSet B) :
    (∫⁻ ω, bhMarkerPointMeasure ω_BH M T ω B ∂P) = ENNReal.ofReal (bhMean ν_off μ T) * ν B := by
  classical
  have heq_ind : ∀ u : List ℕ, (fun ω : Ω ↦
        (bhAliveAtSet (ω_BH ω) T).indicator (fun u ↦ Measure.dirac (M ω u) B) u) =
      ({ω : Ω | u ∈ bhAliveAtSet (ω_BH ω) T ∧ ω_BH ω ∈ Set.univ ∧ M ω u ∈ B}).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) := fun u ↦ by
    ext ω; by_cases ha : u ∈ bhAliveAtSet (ω_BH ω) T <;>
      simp [ha, Measure.dirac_apply' _ hB, Set.indicator_apply]
  have hnull : ∀ u : List ℕ, NullMeasurableSet
      {ω : Ω | u ∈ bhAliveAtSet (ω_BH ω) T ∧ ω_BH ω ∈ Set.univ ∧ M ω u ∈ B} P := fun u ↦ by
    rw [show {ω : Ω | u ∈ bhAliveAtSet (ω_BH ω) T ∧ ω_BH ω ∈ Set.univ ∧ M ω u ∈ B} =
        ω_BH ⁻¹' {ω' | u ∈ bhAliveAtSet ω' T} ∩ (fun ω ↦ M ω u) ⁻¹' B from by ext ω; simp]
    exact (hω.aemeasurable.nullMeasurable (measurableSet_mem_bhAliveAtSet u T)).inter
      ((hM1.aemeasurable u).nullMeasurable hB)
  calc ∫⁻ ω, bhMarkerPointMeasure ω_BH M T ω B ∂P
      = ∫⁻ ω, ∑' u : List ℕ,
          (bhAliveAtSet (ω_BH ω) T).indicator (fun u ↦ Measure.dirac (M ω u) B) u ∂P :=
          lintegral_congr fun ω ↦ bhMarkerPointMeasure_apply ω_BH M T ω B
    _ = ∑' u : List ℕ, ∫⁻ ω,
          (bhAliveAtSet (ω_BH ω) T).indicator (fun u ↦ Measure.dirac (M ω u) B) u ∂P :=
          lintegral_tsum fun u ↦ by
            rw [heq_ind u]; exact (aemeasurable_const (b := (1 : ℝ≥0∞))).indicator₀ (hnull u)
    _ = ∑' u : List ℕ, P {ω | u ∈ bhAliveAtSet (ω_BH ω) T ∧ ω_BH ω ∈ Set.univ} * ν B :=
          tsum_congr fun u ↦ by
            rw [heq_ind u, lintegral_indicator₀ (hnull u), setLIntegral_const, one_mul,
              hM1.measure_inter u MeasurableSet.univ hB]
    _ = (∑' u : List ℕ, (bhTreeMeasure ν_off μ) {ω' | u ∈ bhAliveAtSet ω' T}) * ν B := by
          rw [ENNReal.tsum_mul_right]; congr 1; refine tsum_congr fun u ↦ ?_
          rw [show {ω : Ω | u ∈ bhAliveAtSet (ω_BH ω) T ∧ ω_BH ω ∈ Set.univ} =
              ω_BH ⁻¹' {ω' | u ∈ bhAliveAtSet ω' T} from by ext ω; simp,
            ← Measure.map_apply_of_aemeasurable hω.aemeasurable
              (measurableSet_mem_bhAliveAtSet u T), hω.map_eq]
    _ = ENNReal.ofReal (bhMean ν_off μ T) * ν B := by
          rw [← lintegral_bhPopCount_eq_tsum_measure,
            ofReal_bhMean_eq_lintegral_bhPopCount ν_off μ h0]

/-- Joint Campbell identity (`\eqref{fullformula3cw}`, `II.tex:303`) for
`Papers.arxiv_2309_05998.bhMarkedCampbell` on `B ×ˢ bhLineageSet j A ℓ`. -/
theorem bhMarkedCampbell_prod_bhLineageSet {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {ν_off : Measure ℕ} {μ : Measure ℝ≥0} {ν : Measure E}
    [IsProbabilityMeasure ν_off] [IsProbabilityMeasure μ]
    {ω_BH : Ω → (List ℕ → ℕ × ℝ≥0)} (hω : HasLaw ω_BH (bhTreeMeasure ν_off μ) P)
    {M : Ω → List ℕ → E} {T : ℝ≥0} (hM1 : IsTreeIndependentMarker P ω_BH M ν T)
    {B : Set E} (hB : MeasurableSet B) {j : ℕ} {A : Set (Fin j → ℝ≥0)} (hA : MeasurableSet A)
    (ℓ : Fin j → ℕ) :
    bhMarkedCampbell P ω_BH M T (B ×ˢ bhLineageSet j A ℓ) =
      ν B * ((∏ i : Fin j, (ℓ i : ℝ≥0∞) * ν_off {ℓ i}) *
        (Measure.infinitePi fun _ : ℕ ↦ μ) (bhRenewalSlice T j ∩ bhRenewalVec j ⁻¹' A)) := by
  classical
  rw [bhMarkedCampbell_apply_prod hω.aemeasurable hM1.aemeasurable hB
    (measurableSet_bhLineageSet hA ℓ)]
  have hterm : ∀ u : List ℕ,
      P {ω | u ∈ bhAliveAtSet (ω_BH ω) T ∧
          bhLineageOf (ω_BH ω) u ∈ bhLineageSet j A ℓ ∧ M ω u ∈ B} =
        ν B * (bhTreeMeasure ν_off μ)
          {ω' | u.length = j ∧ u ∈ bhAliveAtSet ω' T ∧ bhLineageTimesLen j ω' u ∈ A ∧
            bhLineageOffspringLen j ω' u = ℓ} := fun u ↦ by
    let Su : Set (List ℕ → ℕ × ℝ≥0) := (fun ω' ↦ bhLineageOf ω' u) ⁻¹' bhLineageSet j A ℓ
    have hSu_meas : MeasurableSet Su := (measurable_bhLineageOf u) (measurableSet_bhLineageSet hA ℓ)
    rw [show {ω : Ω | u ∈ bhAliveAtSet (ω_BH ω) T ∧
          bhLineageOf (ω_BH ω) u ∈ bhLineageSet j A ℓ ∧ M ω u ∈ B} =
        {ω | u ∈ bhAliveAtSet (ω_BH ω) T ∧ ω_BH ω ∈ Su ∧ M ω u ∈ B} from rfl,
      hM1.measure_inter u hSu_meas hB, mul_comm]
    congr 1
    have hset_eq : ({ω' : List ℕ → ℕ × ℝ≥0 | u ∈ bhAliveAtSet ω' T} ∩ Su) =
        {ω' | u.length = j ∧ u ∈ bhAliveAtSet ω' T ∧ bhLineageTimesLen j ω' u ∈ A ∧
          bhLineageOffspringLen j ω' u = ℓ} := by
      ext ω'; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Su, Set.mem_preimage,
        bhLineageOf_mem_bhLineageSet_iff]; tauto
    rw [show {ω : Ω | u ∈ bhAliveAtSet (ω_BH ω) T ∧ ω_BH ω ∈ Su} =
        ω_BH ⁻¹' ({ω' | u ∈ bhAliveAtSet ω' T} ∩ Su) from rfl,
      ← Measure.map_apply_of_aemeasurable hω.aemeasurable
        ((measurableSet_mem_bhAliveAtSet u T).inter hSu_meas), hω.map_eq, hset_eq]
  simp_rw [hterm, ENNReal.tsum_mul_left]; congr 1
  have hcond_meas : ∀ u : List ℕ,
      MeasurableSet {ω' : List ℕ → ℕ × ℝ≥0 |
        u.length = j ∧ u ∈ bhAliveAtSet ω' T ∧ bhLineageTimesLen j ω' u ∈ A ∧
          bhLineageOffspringLen j ω' u = ℓ} := fun u ↦
    (MeasurableSet.const (u.length = j)).inter ((measurableSet_mem_bhAliveAtSet u T).inter
      (((measurable_bhLineageTimesLen j u) hA).inter
        ((measurable_bhLineageOffspringLen j u) (measurableSet_singleton ℓ))))
  have hind : ∀ u : List ℕ, (fun ω' : List ℕ → ℕ × ℝ≥0 ↦
        @ite ℝ≥0∞ (u.length = j ∧ u ∈ bhAliveAtSet ω' T ∧ bhLineageTimesLen j ω' u ∈ A ∧
          bhLineageOffspringLen j ω' u = ℓ) (Classical.propDecidable _) (1 : ℝ≥0∞) 0) =
      {ω' | u.length = j ∧ u ∈ bhAliveAtSet ω' T ∧ bhLineageTimesLen j ω' u ∈ A ∧
        bhLineageOffspringLen j ω' u = ℓ}.indicator (fun _ ↦ (1 : ℝ≥0∞)) :=
    fun u ↦ by ext ω'; simp [Set.indicator_apply]
  have htsum_eq : (∑' u : List ℕ, (bhTreeMeasure ν_off μ)
        {ω' | u.length = j ∧ u ∈ bhAliveAtSet ω' T ∧ bhLineageTimesLen j ω' u ∈ A ∧
          bhLineageOffspringLen j ω' u = ℓ}) =
      ∫⁻ ω', ∑' u : List ℕ,
        (@ite ℝ≥0∞ (u.length = j ∧ u ∈ bhAliveAtSet ω' T ∧ bhLineageTimesLen j ω' u ∈ A ∧
          bhLineageOffspringLen j ω' u = ℓ) (Classical.propDecidable _) (1 : ℝ≥0∞) 0)
        ∂bhTreeMeasure ν_off μ := by
    rw [lintegral_tsum fun u ↦ by
      rw [hind u]; exact (measurable_const.indicator (hcond_meas u)).aemeasurable]
    exact tsum_congr fun u ↦ by rw [hind u, lintegral_indicator (hcond_meas u), setLIntegral_const,
      one_mul]
  rw [htsum_eq, lintegral_tsum_bhAliveAtSet_lineage ν_off μ T j hA ℓ]

/-- Explicit comprehension form of `Papers.arxiv_2309_05998.bhMarkedCampbell_prod_bhLineageSet`
(`\eqref{fullformula3cw}`, `II.tex:303`). -/
theorem bhMarkedCampbell_prod_setOf {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {ν_off : Measure ℕ} {μ : Measure ℝ≥0} {ν : Measure E}
    [IsProbabilityMeasure ν_off] [IsProbabilityMeasure μ]
    {ω_BH : Ω → (List ℕ → ℕ × ℝ≥0)} (hω : HasLaw ω_BH (bhTreeMeasure ν_off μ) P)
    {M : Ω → List ℕ → E} {T : ℝ≥0} (hM1 : IsTreeIndependentMarker P ω_BH M ν T)
    {B : Set E} (hB : MeasurableSet B) {j : ℕ} {A : Set (Fin j → ℝ≥0)} (hA : MeasurableSet A)
    (ℓ : Fin j → ℕ) :
    bhMarkedCampbell P ω_BH M T
        (B ×ˢ {z : BhLineage | z.1 = j ∧ ∃ h : z.1 = j, (h ▸ z.2.1) ∈ A ∧ (h ▸ z.2.2) = ℓ}) =
      ν B * ((∏ i : Fin j, (ℓ i : ℝ≥0∞) * ν_off {ℓ i}) *
        (Measure.infinitePi fun _ : ℕ ↦ μ) (bhRenewalSlice T j ∩ bhRenewalVec j ⁻¹' A)) := by
  rw [← bhLineageSet_eq_setOf j A ℓ]
  exact bhMarkedCampbell_prod_bhLineageSet hω hM1 hB hA ℓ

end PointAndCampbell

/-! ### 3. Conditioned ancestral lineage theorem and exponential specialization -/

section ConditionedLineage

/-- Product factorization of the Campbell measure `Papers.arxiv_2309_05998.bhMarkedCampbell` as
`ν.prod (bhMarkedCampbell P ω_BH M T).snd` under nonexplosion. -/
theorem bhMarkedCampbell_eq_prod_snd {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {ν_off : Measure ℕ} {μ : Measure ℝ≥0} {ν : Measure E}
    [HasFiniteOffspringMean ν_off] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h0 : offspringMean ν_off * μ.real {0} < 1)
    {ω_BH : Ω → (List ℕ → ℕ × ℝ≥0)} (hω : HasLaw ω_BH (bhTreeMeasure ν_off μ) P)
    {M : Ω → List ℕ → E} {T : ℝ≥0} (hM1 : IsTreeIndependentMarker P ω_BH M ν T) :
    bhMarkedCampbell P ω_BH M T = ν.prod (bhMarkedCampbell P ω_BH M T).snd := by
  have hfin := isFiniteMeasure_bhMarkedCampbell h0 hω hM1.aemeasurable T
  refine Measure.ext_prod fun {B C} hB hC ↦ ?_
  rw [Measure.prod_prod, Measure.snd_apply hC, ← Set.univ_prod,
    bhMarkedCampbell_apply_prod hω.aemeasurable hM1.aemeasurable hB hC,
    bhMarkedCampbell_apply_prod hω.aemeasurable hM1.aemeasurable MeasurableSet.univ hC]
  have hterm : ∀ (B' : Set E) (_ : MeasurableSet B') (u : List ℕ),
      P {ω | u ∈ bhAliveAtSet (ω_BH ω) T ∧ bhLineageOf (ω_BH ω) u ∈ C ∧ M ω u ∈ B'} =
        P {ω | u ∈ bhAliveAtSet (ω_BH ω) T ∧ bhLineageOf (ω_BH ω) u ∈ C} * ν B' :=
    fun B' hB' u ↦ hM1.measure_inter u ((measurable_bhLineageOf u) hC) hB'
  simp_rw [hterm B hB, hterm Set.univ MeasurableSet.univ, measure_univ, mul_one,
    ENNReal.tsum_mul_right, mul_comm _ (ν B)]

/-- **Conditioned ancestral lineage theorem** (`\label{th:CW}`, `\eqref{fullformula2cw}`,
repaired with `bhRenewalSlice`): for any Markov kernel `κ : Kernel E BhLineage` disintegrating
`bhMarkedCampbell P ω_BH M T`, for `ν`-almost all `s : E`, `κ s (bhLineageSet j A ℓ)` equals
`(bhMean ν_off μ T)⁻¹ * (∏ i, ℓ i * ν_off {ℓ i}) * (infinitePi μ) (bhRenewalSlice T j ∩ ...)`. -/
theorem condKernel_bhMarkedCampbell_eq {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {ν_off : Measure ℕ} {μ : Measure ℝ≥0} {ν : Measure E}
    [IsProbabilityMeasure ν_off] [HasFiniteOffspringMean ν_off] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (h0 : offspringMean ν_off * μ.real {0} < 1) {T : ℝ≥0} (hmean : 0 < bhMean ν_off μ T)
    {ω_BH : Ω → (List ℕ → ℕ × ℝ≥0)} (hω : HasLaw ω_BH (bhTreeMeasure ν_off μ) P)
    {M : Ω → List ℕ → E} (hM1 : IsTreeIndependentMarker P ω_BH M ν T)
    (κ : Kernel E BhLineage) [IsMarkovKernel κ]
    (hκ : bhMarkedCampbell P ω_BH M T = (bhMarkedCampbell P ω_BH M T).fst ⊗ₘ κ)
    {j : ℕ} {A : Set (Fin j → ℝ≥0)} (hA : MeasurableSet A) (ℓ : Fin j → ℕ) :
    ∀ᵐ s ∂ν, κ s (bhLineageSet j A ℓ) =
      (ENNReal.ofReal (bhMean ν_off μ T))⁻¹ *
        ((∏ i : Fin j, (ℓ i : ℝ≥0∞) * ν_off {ℓ i}) *
          (Measure.infinitePi fun _ : ℕ ↦ μ) (bhRenewalSlice T j ∩ bhRenewalVec j ⁻¹' A)) := by
  let ρ := bhMarkedCampbell P ω_BH M T
  have hfin := isFiniteMeasure_bhMarkedCampbell h0 hω hM1.aemeasurable T
  let c : ℝ≥0∞ := ENNReal.ofReal (bhMean ν_off μ T)
  have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr hmean
  let lam : Measure BhLineage := c⁻¹ • ρ.snd
  have hlam_prob : IsProbabilityMeasure lam := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.snd_apply MeasurableSet.univ, Set.preimage_univ,
      bhMarkedCampbell_univ h0 hω hM1.aemeasurable T]
    exact ENNReal.inv_mul_cancel hc_pos.ne' ENNReal.ofReal_lt_top.ne⟩
  have hfst : ρ.fst = c • ν := fst_bhMarkedCampbell h0 hω hM1
  have hconst_dis : ρ = ρ.fst ⊗ₘ Kernel.const E lam := by
    rw [Measure.compProd_const, hfst, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ENNReal.mul_inv_cancel hc_pos.ne' ENNReal.ofReal_lt_top.ne, one_smul]
    exact bhMarkedCampbell_eq_prod_snd h0 hω hM1
  have hsame_fst : ∀ᵐ s ∂ρ.fst, κ s = lam := by
    filter_upwards [eq_condKernel_of_measure_eq_compProd κ hκ,
      eq_condKernel_of_measure_eq_compProd (Kernel.const E lam) hconst_dis] with s hs1 hs2
    rw [hs1, ← hs2, Kernel.const_apply]
  rw [hfst, Measure.ae_ennreal_smul_measure_iff hc_pos.ne'] at hsame_fst
  filter_upwards [hsame_fst] with s hs
  rw [hs, smul_apply, smul_eq_mul, Measure.snd_apply (measurableSet_bhLineageSet hA ℓ),
    ← Set.univ_prod, bhMarkedCampbell_prod_bhLineageSet hω hM1 MeasurableSet.univ hA ℓ,
    measure_univ, one_mul]

/-- Canonical `Measure.condKernel` instantiation of
`Papers.arxiv_2309_05998.condKernel_bhMarkedCampbell_eq`. -/
theorem condKernel_bhMarkedCampbell_condKernel_eq {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {ν_off : Measure ℕ} {μ : Measure ℝ≥0} {ν : Measure E}
    [IsProbabilityMeasure ν_off] [HasFiniteOffspringMean ν_off] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (h0 : offspringMean ν_off * μ.real {0} < 1) {T : ℝ≥0} (hmean : 0 < bhMean ν_off μ T)
    {ω_BH : Ω → (List ℕ → ℕ × ℝ≥0)} (hω : HasLaw ω_BH (bhTreeMeasure ν_off μ) P)
    {M : Ω → List ℕ → E} (hM1 : IsTreeIndependentMarker P ω_BH M ν T)
    [IsFiniteMeasure (bhMarkedCampbell P ω_BH M T)]
    {j : ℕ} {A : Set (Fin j → ℝ≥0)} (hA : MeasurableSet A) (ℓ : Fin j → ℕ) :
    ∀ᵐ s ∂ν, (bhMarkedCampbell P ω_BH M T).condKernel s (bhLineageSet j A ℓ) =
      (ENNReal.ofReal (bhMean ν_off μ T))⁻¹ *
        ((∏ i : Fin j, (ℓ i : ℝ≥0∞) * ν_off {ℓ i}) *
          (Measure.infinitePi fun _ : ℕ ↦ μ) (bhRenewalSlice T j ∩ bhRenewalVec j ⁻¹' A)) :=
  condKernel_bhMarkedCampbell_eq h0 hmean hω hM1 (bhMarkedCampbell P ω_BH M T).condKernel
    ((bhMarkedCampbell P ω_BH M T).disintegrate _).symm hA ℓ

private def consShift {α : Type*} [Add α] (j : ℕ) (t : α) (x : Fin j → α) : Fin (j + 1) → α :=
  Fin.cons t (fun i ↦ t + x i)

private lemma measurable_consShift (j : ℕ) :
    Measurable (fun p : ℝ≥0 × (Fin j → ℝ≥0) ↦ consShift j p.1 p.2) := by
  refine measurable_pi_iff.mpr (Fin.cases ?_ fun i ↦ ?_)
  · simp only [consShift, Fin.cons_zero]; exact measurable_fst
  · simp only [consShift, Fin.cons_succ]
    exact measurable_fst.add ((measurable_pi_apply i).comp measurable_snd)

private lemma measurableSet_renewalStepShift (j : ℕ) (T : ℝ≥0) {A : Set (Fin (j + 1) → ℝ≥0)}
    (hA : MeasurableSet A) :
    MeasurableSet {q : ℝ≥0 × (ℕ → ℝ≥0) | q.2 ∈ bhRenewalSlice (T - q.1) j ∧
      consShift j q.1 (bhRenewalVec j q.2) ∈ A} := by
  have heq : {q : ℝ≥0 × (ℕ → ℝ≥0) | q.2 ∈ bhRenewalSlice (T - q.1) j} =
      {q | TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) j q.2 ≤ T - q.1} ∩
        {q | T - q.1 <
          TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) (j + 1) q.2} := by
    ext q; simp [mem_bhRenewalSlice_iff]
  have hm_sub : Measurable fun q : ℝ≥0 × (ℕ → ℝ≥0) ↦ T - q.1 :=
    measurable_const.sub measurable_fst
  have hm2 : MeasurableSet {q : ℝ≥0 × (ℕ → ℝ≥0) | q.2 ∈ bhRenewalSlice (T - q.1) j} := by
    rw [heq]
    exact (measurableSet_le ((TauCeti.Probability.measurable_arrival
        (fun n ↦ measurable_pi_apply n) j).comp measurable_snd) hm_sub).inter
      (measurableSet_lt hm_sub ((TauCeti.Probability.measurable_arrival
        (fun n ↦ measurable_pi_apply n) (j + 1)).comp measurable_snd))
  exact hm2.inter (((measurable_consShift j).comp
    (measurable_fst.prodMk ((measurable_bhRenewalVec j).comp measurable_snd))) hA)

private lemma infinitePi_map_headTail_nnreal (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun ξ : ℕ → ℝ≥0 ↦ (ξ 0, fun r ↦ ξ (r + 1))) =
      μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  let Pμ : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hdom := TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ μ)
    (by simp : Disjoint ({0} : Set ℕ) (Set.range fun r : ℕ ↦ r + 1))
  let φ : (↥({0} : Set ℕ) → ℝ≥0) → ℝ≥0 := fun y ↦ y ⟨0, Set.mem_singleton 0⟩
  let ψ : (↥(Set.range fun r : ℕ ↦ r + 1) → ℝ≥0) → (ℕ → ℝ≥0) := fun y r ↦ y ⟨r + 1, r, rfl⟩
  have hφ : Measurable φ := measurable_pi_apply (⟨0, Set.mem_singleton 0⟩ : ↥({0} : Set ℕ))
  have hψ : Measurable ψ :=
    measurable_pi_iff.mpr fun r ↦
      measurable_pi_apply (⟨r + 1, r, rfl⟩ : ↥(Set.range fun r : ℕ ↦ r + 1))
  have hind : IndepFun (fun ξ : ℕ → ℝ≥0 ↦ ξ 0) (fun ξ r ↦ ξ (r + 1)) Pμ := hdom.comp hφ hψ
  rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
      (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (r + 1)).aemeasurable,
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) 0,
    Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective]

private lemma bhRenewalSlice_succ_inter_preimage (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (T : ℝ≥0) (j : ℕ) {A : Set (Fin (j + 1) → ℝ≥0)} (hA : MeasurableSet A) :
    (Measure.infinitePi fun _ : ℕ ↦ μ)
        (bhRenewalSlice T (j + 1) ∩ bhRenewalVec (j + 1) ⁻¹' A) =
      ∫⁻ t in Iic T, (Measure.infinitePi fun _ : ℕ ↦ μ)
        (bhRenewalSlice (T - t) j ∩ bhRenewalVec j ⁻¹' {x | consShift j t x ∈ A}) ∂μ := by
  let Pμ := Measure.infinitePi fun _ : ℕ ↦ μ
  let E : Set (ℝ≥0 × (ℕ → ℝ≥0)) :=
    {q | q.1 ≤ T ∧ q.2 ∈ bhRenewalSlice (T - q.1) j ∧ consShift j q.1 (bhRenewalVec j q.2) ∈ A}
  have hE_meas : MeasurableSet E :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_renewalStepShift j T hA)
  let ht_map : (ℕ → ℝ≥0) → ℝ≥0 × (ℕ → ℝ≥0) := fun ξ ↦ (ξ 0, fun r ↦ ξ (r + 1))
  have hm_ht : Measurable ht_map :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (r + 1))
  have hpre : ht_map ⁻¹' E = bhRenewalSlice T (j + 1) ∩ bhRenewalVec (j + 1) ⁻¹' A := by
    ext ξ
    have hvec : bhRenewalVec (j + 1) ξ =
        consShift j (ξ 0) (bhRenewalVec j (fun r ↦ ξ (r + 1))) := by
      ext k; refine Fin.cases (by simp [consShift]) (fun i ↦ by simp [consShift]) k
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, E, ht_map,
      mem_bhRenewalSlice_succ_iff, hvec]; tauto
  rw [← hpre, ← Measure.map_apply hm_ht hE_meas, infinitePi_map_headTail_nnreal μ,
    Measure.prod_apply hE_meas]
  have hsec : ∀ t : ℝ≥0, Pμ (Prod.mk t ⁻¹' E) =
      (Iic T).indicator (fun t ↦ Pμ (bhRenewalSlice (T - t) j ∩ bhRenewalVec j ⁻¹'
        {x | consShift j t x ∈ A})) t := fun t ↦ by
    by_cases ht : t ≤ T
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr ht)]; congr 1; ext η; simp [E, ht]
    · rw [Set.indicator_of_notMem (fun h ↦ ht (Set.mem_Iic.mp h))]
      have hemp : Prod.mk t ⁻¹' E = ∅ := by
        ext η; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, E]; exact fun h ↦ ht h.1
      rw [hemp, measure_empty]
  rw [lintegral_congr hsec, lintegral_indicator measurableSet_Iic]

private lemma setLIntegral_Ioo_nnrealExpMeasure {r : ℝ} (hr : 0 < r) (T : ℝ≥0)
    {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ t in Iic T, g t ∂nnrealExpMeasure r) =
      ∫⁻ y in Ioo (0 : ℝ) (T : ℝ), ENNReal.ofReal (r * Real.exp (-r * y)) * g y.toNNReal := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  have hae_set : Iic T =ᵐ[nnrealExpMeasure r] Ioo (0 : ℝ≥0) T := by
    rw [ae_eq_set]
    refine ⟨?_, measure_mono_null (fun x hx ↦ hx.2 hx.1.2.le) measure_empty⟩
    have hsub : Iic T \ Ioo (0 : ℝ≥0) T ⊆ {0} ∪ {T} := fun x ⟨hx_le, hx_not⟩ ↦
      if hx0 : x = 0 then Or.inl hx0 else Or.inr (le_antisymm hx_le
        (not_lt.mp fun hlt ↦ hx_not ⟨pos_iff_ne_zero.mpr hx0, hlt⟩))
    exact measure_mono_null hsub (measure_union_null (measure_singleton 0) (measure_singleton T))
  rw [Measure.restrict_congr_set hae_set, ← lintegral_indicator measurableSet_Ioo,
    nnrealExpMeasure_def, lintegral_map (hg.indicator measurableSet_Ioo) measurable_real_toNNReal]
  have hcon : (fun y : ℝ ↦ (Ioo (0 : ℝ≥0) T).indicator g y.toNNReal) =
      (Ioo (0 : ℝ) (T : ℝ)).indicator (fun y ↦ g y.toNNReal) := by
    ext y; by_cases hy : 0 < y ∧ y < (T : ℝ)
    · have hnn : y.toNNReal ∈ Ioo (0 : ℝ≥0) T := ⟨Real.toNNReal_pos.mpr hy.1,
        by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal y hy.1.le]; exact hy.2⟩
      simp [hy, hnn]
    · have hnn : y.toNNReal ∉ Ioo (0 : ℝ≥0) T := fun h ↦ by
        have hy_pos : 0 < y := Real.toNNReal_pos.mp h.1
        exact hy ⟨hy_pos, by rw [← Real.coe_toNNReal y hy_pos.le]; exact h.2⟩
      simp [hy, hnn]
  have hexp_m : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  rw [hcon, lintegral_indicator measurableSet_Ioo, TauCeti.Probability.expMeasure_eq_withDensity,
    show (fun y : ℝ ↦ g y.toNNReal) = g ∘ Real.toNNReal from rfl,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hexp_m
      (hg.comp measurable_real_toNNReal) measurableSet_Ioo]
  exact setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
    simp [exponentialPDF_eq, hy.1.le, neg_mul]

private lemma measurableSet_openSimplex (T : ℝ≥0) (j : ℕ) {A : Set (Fin j → ℝ≥0)}
    (hA : MeasurableSet A) :
    MeasurableSet {t : Fin j → ℝ |
      StrictMono t ∧ (∀ i : Fin j, 0 < t i ∧ t i < (T : ℝ)) ∧
        (fun i : Fin j ↦ (t i).toNNReal) ∈ A} := by
  have h1 : MeasurableSet {t : Fin j → ℝ | StrictMono t} := by
    rw [show {t : Fin j → ℝ | StrictMono t} =
        ⋂ (a : Fin j), ⋂ (b : Fin j), ⋂ (_ : a < b), {t : Fin j → ℝ | t a < t b} by
      ext t; simp [StrictMono]]
    exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)
  have h2 : MeasurableSet {t : Fin j → ℝ | ∀ i : Fin j, 0 < t i ∧ t i < (T : ℝ)} := by
    rw [show {t : Fin j → ℝ | ∀ i : Fin j, 0 < t i ∧ t i < (T : ℝ)} =
        ⋂ i : Fin j, ({t : Fin j → ℝ | 0 < t i} ∩ {t : Fin j → ℝ | t i < (T : ℝ)}) by
      ext t; simp]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
        (measurableSet_lt (measurable_pi_apply i) measurable_const)
  exact h1.inter (h2.inter
    ((measurable_pi_iff.mpr fun i ↦ measurable_real_toNNReal.comp (measurable_pi_apply i)) hA))

private lemma volume_map_add_const {j : ℕ} (y : ℝ) :
    (volume : Measure (Fin j → ℝ)).map (fun s i ↦ y + s i) = volume := by
  change (Measure.pi fun _ : Fin j ↦ (volume : Measure ℝ)).map (fun s i ↦ y + s i) =
    Measure.pi fun _ : Fin j ↦ volume
  have hm : Measurable (fun s : Fin j → ℝ ↦ fun i ↦ y + s i) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_const_add y).comp (measurable_pi_apply i)
  refine (Measure.pi_eq fun S hS ↦ ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS),
    show (fun s : Fin j → ℝ ↦ fun i ↦ y + s i) ⁻¹' Set.univ.pi S =
      Set.univ.pi fun i ↦ (y + ·) ⁻¹' (S i) from by ext s; simp, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← Measure.map_apply (measurable_const_add y) (hS i), map_add_left_eq_self volume y]

private lemma volume_openSimplex_step {r : ℝ} (hr : 0 < r) (T : ℝ≥0) (j : ℕ)
    {A : Set (Fin (j + 1) → ℝ≥0)} (hA : MeasurableSet A)
    (ih : ∀ (T' : ℝ≥0) {A' : Set (Fin j → ℝ≥0)}, MeasurableSet A' →
      (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure r)
          (bhRenewalSlice T' j ∩ bhRenewalVec j ⁻¹' A') =
        ENNReal.ofReal (r ^ j * Real.exp (-r * (T' : ℝ))) *
          volume {t : Fin j → ℝ | StrictMono t ∧ (∀ i : Fin j, 0 < t i ∧ t i < (T' : ℝ)) ∧
            (fun i : Fin j ↦ (t i).toNNReal) ∈ A'}) :
    (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure r)
        (bhRenewalSlice T (j + 1) ∩ bhRenewalVec (j + 1) ⁻¹' A) =
      ENNReal.ofReal (r ^ (j + 1) * Real.exp (-r * (T : ℝ))) *
        volume {t : Fin (j + 1) → ℝ | StrictMono t ∧
          (∀ i : Fin (j + 1), 0 < t i ∧ t i < (T : ℝ)) ∧
          (fun i : Fin (j + 1) ↦ (t i).toNNReal) ∈ A} := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  let A_slice : ℝ≥0 → Set (Fin j → ℝ≥0) := fun t ↦ {x | consShift j t x ∈ A}
  have hA_slice : ∀ t : ℝ≥0, MeasurableSet (A_slice t) := fun t ↦
    ((measurable_consShift j).comp (measurable_const.prodMk measurable_id)) hA
  rw [bhRenewalSlice_succ_inter_preimage (nnrealExpMeasure r) T j hA]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) ↦ ℝ) 0
  have hset_m := measurableSet_openSimplex T (j + 1) hA
  let W : Set (ℝ × (Fin j → ℝ)) :=
    {p | (0 < p.1 ∧ p.1 < (T : ℝ)) ∧ StrictMono p.2 ∧
      (∀ i : Fin j, p.1 < p.2 i ∧ p.2 i < (T : ℝ)) ∧
      (fun i : Fin (j + 1) ↦ (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2 i).toNNReal) ∈ A}
  have hpre_e : e.symm ⁻¹' {t : Fin (j + 1) → ℝ |
      StrictMono t ∧ (∀ i : Fin (j + 1), 0 < t i ∧ t i < (T : ℝ)) ∧
        (fun i : Fin (j + 1) ↦ (t i).toNNReal) ∈ A} = W := by
    ext ⟨y, u⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, W, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero]
    constructor
    · rintro ⟨ht_mono, ht_bds, hA_mem⟩
      have hy0 := ht_bds 0; simp only [Fin.cons_zero] at hy0
      exact ⟨hy0, fun a b hab ↦ by simpa using ht_mono (Fin.succ_lt_succ_iff.mpr hab),
        fun i ↦ ⟨by simpa using ht_mono (Fin.succ_pos i), by simpa using (ht_bds i.succ).2⟩,
        hA_mem⟩
    · rintro ⟨hy0, hu_mono, hu_bds, hA_mem⟩
      refine ⟨?_, Fin.cases hy0 (fun i ↦ ⟨hy0.1.trans (hu_bds i).1, (hu_bds i).2⟩), hA_mem⟩
      intro a b hab
      refine Fin.cases (Fin.cases (fun h ↦ (lt_irrefl 0 h).elim)
        (fun k _ ↦ by simpa using (hu_bds k).1) b)
        (fun i ↦ Fin.cases (fun h ↦ (Fin.not_lt_zero _ h).elim)
          (fun k hk ↦ hu_mono (Fin.succ_lt_succ_iff.mp hk)) b) a hab
  have hW_meas : MeasurableSet W := hpre_e ▸ e.symm.measurable hset_m
  have hshift_vol : ∀ y ∈ Ioo (0 : ℝ) (T : ℝ),
      volume {s : Fin j → ℝ | StrictMono s ∧
          (∀ i : Fin j, 0 < s i ∧ s i < ((T - y.toNNReal : ℝ≥0) : ℝ)) ∧
          (fun i : Fin j ↦ (s i).toNNReal) ∈ A_slice y.toNNReal} =
        volume (Prod.mk y ⁻¹' W) := by
    intro y hy
    have hm_add : Measurable (fun s : Fin j → ℝ ↦ fun i ↦ y + s i) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_const_add y).comp (measurable_pi_apply i)
    have hpre_eq : (fun s : Fin j → ℝ ↦ fun i ↦ y + s i) ⁻¹' (Prod.mk y ⁻¹' W) =
        {s : Fin j → ℝ | StrictMono s ∧
          (∀ i : Fin j, 0 < s i ∧ s i < ((T - y.toNNReal : ℝ≥0) : ℝ)) ∧
          (fun i : Fin j ↦ (s i).toNNReal) ∈ A_slice y.toNNReal} := by
      ext s
      have hT_sub : ((T - y.toNNReal : ℝ≥0) : ℝ) = (T : ℝ) - y := by
        rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr hy.2.le), Real.coe_toNNReal y hy.1.le]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, W, hy.1, hy.2, and_self, true_and]
      have hvec_of : ∀ (hs_nonneg : ∀ i : Fin j, 0 ≤ s i),
          (Fin.cons (α := fun _ ↦ ℝ≥0) y.toNNReal fun i : Fin j ↦ y.toNNReal + (s i).toNNReal) =
            fun i : Fin (j + 1) ↦
              (Fin.cons (α := fun _ ↦ ℝ) y (fun i ↦ y + s i) i).toNNReal := fun hs_nn ↦ by
        funext k; refine Fin.cases rfl (fun i ↦ ?_) k; simp only [Fin.cons_succ]
        apply NNReal.coe_injective
        rw [NNReal.coe_add, Real.coe_toNNReal y hy.1.le, Real.coe_toNNReal (s i) (hs_nn i),
          Real.coe_toNNReal (y + s i) (add_nonneg hy.1.le (hs_nn i))]
      constructor
      · rintro ⟨hs_mono, hbds, hA_mem⟩
        refine ⟨fun a b hab ↦ by linarith [hs_mono hab],
          fun i ↦ ⟨by linarith [(hbds i).1], by rw [hT_sub]; linarith [(hbds i).2]⟩, ?_⟩
        change (Fin.cons y.toNNReal fun i ↦ y.toNNReal + (s i).toNNReal) ∈ A
        rwa [hvec_of fun i ↦ by linarith [(hbds i).1]]
      · rintro ⟨hs_mono, hbds, hA_mem⟩
        refine ⟨fun a b hab ↦ by linarith [hs_mono hab],
          fun i ↦ ⟨by linarith [(hbds i).1], by
            have hi2 := (hbds i).2; rw [hT_sub] at hi2; linarith⟩, ?_⟩
        change (Fin.cons y.toNNReal fun i ↦ y.toNNReal + (s i).toNNReal) ∈ A at hA_mem
        rwa [← hvec_of fun i ↦ (hbds i).1.le]
    rw [← hpre_eq, ← Measure.map_apply hm_add (hW_meas.preimage measurable_prodMk_left),
      volume_map_add_const]
  have hm_lhs : Measurable fun t : ℝ≥0 ↦
      (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure r)
        (bhRenewalSlice (T - t) j ∩ bhRenewalVec j ⁻¹' A_slice t) := by
    let E₀ := {q : ℝ≥0 × (ℕ → ℝ≥0) | q.2 ∈ bhRenewalSlice (T - q.1) j ∧
      consShift j q.1 (bhRenewalVec j q.2) ∈ A}
    change Measurable fun t : ℝ≥0 ↦
      (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure r) (Prod.mk t ⁻¹' E₀)
    exact measurable_measure_prodMk_left _ (measurableSet_renewalStepShift j T hA)
  rw [setLIntegral_Ioo_nnrealExpMeasure hr T hm_lhs]
  have hcon_y : EqOn
      (fun y : ℝ ↦ ENNReal.ofReal (r * Real.exp (-r * y)) *
        (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure r)
          (bhRenewalSlice (T - y.toNNReal) j ∩ bhRenewalVec j ⁻¹' A_slice y.toNNReal))
      (fun y : ℝ ↦ ENNReal.ofReal (r ^ (j + 1) * Real.exp (-r * (T : ℝ))) *
        volume (Prod.mk y ⁻¹' W)) (Ioo (0 : ℝ) (T : ℝ)) := fun y hy ↦ by
    dsimp only
    rw [ih (T - y.toNNReal) (hA_slice y.toNNReal), hshift_vol y hy, ← mul_assoc,
      ← ENNReal.ofReal_mul (mul_nonneg hr.le (Real.exp_pos _).le)]
    congr 2
    rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr hy.2.le), Real.coe_toNNReal y hy.1.le]
    calc (r * Real.exp (-r * y)) * (r ^ j * Real.exp (-r * ((T : ℝ) - y)))
        = (r * r ^ j) * (Real.exp (-r * y) * Real.exp (-r * ((T : ℝ) - y))) := by ring
      _ = r ^ (j + 1) * Real.exp (-r * (T : ℝ)) := by rw [← Real.exp_add, pow_succ']; congr 2; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hcon_y,
    lintegral_const_mul _ (measurable_measure_prodMk_left volume hW_meas)]
  congr 1
  have hind_eq : (Ioo (0 : ℝ) (T : ℝ)).indicator (fun y ↦ volume (Prod.mk y ⁻¹' W)) =
      fun y ↦ volume (Prod.mk y ⁻¹' W) := by
    ext y; by_cases hy : y ∈ Ioo (0 : ℝ) (T : ℝ)
    · rw [Set.indicator_of_mem hy]
    · have hemp : Prod.mk y ⁻¹' W = ∅ := by
        ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, W]
        exact fun h ↦ hy h.1
      rw [Set.indicator_of_notMem hy, hemp, measure_empty]
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (j + 1) ↦ ℝ) 0).symm
  rw [← lintegral_indicator measurableSet_Ioo, hind_eq, ← Measure.prod_apply hW_meas, ← hpre_e]
  exact hmp.measure_preimage hset_m.nullMeasurableSet

/-- Exponential lifetime specialization (Remark 5.2, `II.tex:333-335`): for `μ = nnrealExpMeasure r`
(`r > 0`), the renewal slice mass equals `ENNReal.ofReal (r ^ j * Real.exp (-r * T))` times the
Lebesgue volume of the open simplex `0 < t_1 < ... < t_j < T` intersected with `A`. -/
theorem infinitePi_nnrealExpMeasure_bhRenewalSlice_inter {r : ℝ} (hr : 0 < r) (T : ℝ≥0)
    (j : ℕ) {A : Set (Fin j → ℝ≥0)} (hA : MeasurableSet A) :
    (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure r)
        (bhRenewalSlice T j ∩ bhRenewalVec j ⁻¹' A) =
      ENNReal.ofReal (r ^ j * Real.exp (-r * (T : ℝ))) *
        volume {t : Fin j → ℝ |
          StrictMono t ∧ (∀ i : Fin j, 0 < t i ∧ t i < (T : ℝ)) ∧
            (fun i : Fin j ↦ (t i).toNNReal) ∈ A} := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  induction j generalizing T with
  | zero =>
    have hsub_r : ∀ ξ, bhRenewalVec 0 ξ = Fin.elim0 := fun _ ↦ funext fun i ↦ i.elim0
    by_cases hx : (Fin.elim0 : Fin 0 → ℝ≥0) ∈ A
    · have hpre : bhRenewalVec 0 ⁻¹' A = Set.univ := by ext ξ; simp [hsub_r ξ, hx]
      have hvol_set : {t : Fin 0 → ℝ |
          StrictMono t ∧ (∀ i : Fin 0, 0 < t i ∧ t i < (T : ℝ)) ∧
            (fun i : Fin 0 ↦ (t i).toNNReal) ∈ A} = Set.univ := by
        ext t; simp [Subsingleton.elim (fun i : Fin 0 ↦ (t i).toNNReal) Fin.elim0, hx, StrictMono]
      rw [hpre, Set.inter_univ, infinitePi_bhRenewalSlice_zero, hvol_set, MeasureTheory.volume_pi,
        Measure.pi_empty_univ, mul_one, pow_zero, one_mul,
        ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real_def,
        measureReal_Ioi_nnrealExpMeasure hr T]
    · have hpre : bhRenewalVec 0 ⁻¹' A = ∅ := by ext ξ; simp [hsub_r ξ, hx]
      have hvol_set : {t : Fin 0 → ℝ |
          StrictMono t ∧ (∀ i : Fin 0, 0 < t i ∧ t i < (T : ℝ)) ∧
            (fun i : Fin 0 ↦ (t i).toNNReal) ∈ A} = ∅ := by
        ext t; simp [Subsingleton.elim (fun i : Fin 0 ↦ (t i).toNNReal) Fin.elim0, hx]
      rw [hpre, Set.inter_empty, measure_empty, hvol_set, measure_empty, mul_zero]
  | succ j ih => exact volume_openSimplex_step hr T j hA (fun T' {A'} hA' ↦ ih T' hA')

/-- Exponential lifetime specialization of Theorem 5.1 (`II.tex:333-335`): when
`μ = nnrealExpMeasure r` (`r > 0`), the conditioned ancestral lineage kernel follows a
time-homogeneous Poisson process on `(0, T)` of rate `r * offspringMean ν_off` with size-biased
offspring marks. -/
theorem condKernel_bhMarkedCampbell_nnrealExpMeasure_eq {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {ν_off : Measure ℕ} {ν : Measure E}
    [IsProbabilityMeasure ν_off] [HasFiniteOffspringMean ν_off] [IsProbabilityMeasure ν]
    {r : ℝ} (hr : 0 < r) (T : ℝ≥0)
    {ω_BH : Ω → (List ℕ → ℕ × ℝ≥0)} (hω : HasLaw ω_BH (bhTreeMeasure ν_off (nnrealExpMeasure r)) P)
    {M : Ω → List ℕ → E} (hM1 : IsTreeIndependentMarker P ω_BH M ν T)
    (κ : Kernel E BhLineage) [IsMarkovKernel κ]
    (hκ : bhMarkedCampbell P ω_BH M T = (bhMarkedCampbell P ω_BH M T).fst ⊗ₘ κ)
    {j : ℕ} {A : Set (Fin j → ℝ≥0)} (hA : MeasurableSet A) (ℓ : Fin j → ℕ) :
    ∀ᵐ s ∂ν, κ s (bhLineageSet j A ℓ) =
      ENNReal.ofReal (Real.exp (-(offspringMean ν_off * r * (T : ℝ))) * r ^ j) *
        ((∏ i : Fin j, (ℓ i : ℝ≥0∞) * ν_off {ℓ i}) *
          volume {t : Fin j → ℝ |
            StrictMono t ∧ (∀ i : Fin j, 0 < t i ∧ t i < (T : ℝ)) ∧
              (fun i : Fin j ↦ (t i).toNNReal) ∈ A}) := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  have h0 : offspringMean ν_off * (nnrealExpMeasure r).real {0} < 1 := by simp [Measure.real]
  have hmean_eq : bhMean ν_off (nnrealExpMeasure r) T =
      Real.exp ((offspringMean ν_off - 1) * r * (T : ℝ)) := bhMean_nnrealExpMeasure ν_off hr T
  have hmean_pos : 0 < bhMean ν_off (nnrealExpMeasure r) T := by rw [hmean_eq]; exact Real.exp_pos _
  filter_upwards [condKernel_bhMarkedCampbell_eq h0 hmean_pos hω hM1 κ hκ hA ℓ] with s hs
  rw [hs, infinitePi_nnrealExpMeasure_bhRenewalSlice_inter hr T j hA, hmean_eq,
    ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
  calc ENNReal.ofReal (Real.exp (-((offspringMean ν_off - 1) * r * (T : ℝ)))) *
        ((∏ i : Fin j, (ℓ i : ℝ≥0∞) * ν_off {ℓ i}) *
          (ENNReal.ofReal (r ^ j * Real.exp (-r * (T : ℝ))) * volume _))
      = (ENNReal.ofReal (Real.exp (-((offspringMean ν_off - 1) * r * (T : ℝ)))) *
            ENNReal.ofReal (r ^ j * Real.exp (-r * (T : ℝ)))) *
          ((∏ i : Fin j, (ℓ i : ℝ≥0∞) * ν_off {ℓ i}) * volume _) := by ring
    _ = ENNReal.ofReal (Real.exp (-(offspringMean ν_off * r * (T : ℝ))) * r ^ j) *
          ((∏ i : Fin j, (ℓ i : ℝ≥0∞) * ν_off {ℓ i}) * volume _) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 2
        calc Real.exp (-((offspringMean ν_off - 1) * r * (T : ℝ))) *
              (r ^ j * Real.exp (-r * (T : ℝ)))
            = (Real.exp (-((offspringMean ν_off - 1) * r * (T : ℝ))) * Real.exp (-r * (T : ℝ))) *
                r ^ j := by ring
          _ = Real.exp (-(offspringMean ν_off * r * (T : ℝ))) * r ^ j := by
                rw [← Real.exp_add]; congr 2; ring

/-- Deterministic-lifetime boundary witness for the `bhRenewalSlice`
(`\tau_j \le T < \tau_{j+1}`) repair of `\label{th:CW}` (`II.tex:289-312`): for
`ν_off = binaryOffspringMeasure (1 / 4) 0 (3 / 4)`, `μ = Measure.dirac 1`, `T = 1`, `j = 0`, the
Campbell mass at `j = 0` is `0` (matching `\tau_1 > 1`), whereas `(Measure.dirac 1) (Ici 1) = 1`
and `(Measure.dirac 1) (Iic 1) = 1`. -/
theorem bhMarkedCampbell_dirac_one_zero_counterexample :
    let ν_off : Measure ℕ := binaryOffspringMeasure (1 / 4) 0 (3 / 4)
    let μ : Measure ℝ≥0 := Measure.dirac 1
    let P := (bhTreeMeasure ν_off μ).prod (Measure.infinitePi fun _ : List ℕ ↦ gaussianReal 0 1)
    let ω_BH : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) → (List ℕ → ℕ × ℝ≥0) := Prod.fst
    let M : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) → List ℕ → ℝ := fun ω u ↦ ω.2 u
    IsTreeIndependentMarker P ω_BH M (gaussianReal 0 1) 1 ∧
      bhMarkedCampbell P ω_BH M 1 (Set.univ ×ˢ bhLineageSet 0 Set.univ Fin.elim0) = 0 ∧
      (Measure.infinitePi fun _ : ℕ ↦ μ) (bhRenewalSlice 1 0) = 0 ∧
      μ (Ici 1) = 1 ∧ μ (Iic 1) = 1 := by
  intro ν_off μ P ω_BH M
  have hν_off : IsProbabilityMeasure ν_off :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hμ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hω : HasLaw ω_BH (bhTreeMeasure ν_off μ) P :=
    ⟨measurable_fst.aemeasurable, by simp [P, ω_BH, Measure.map_fst_prod]⟩
  have hM1 : IsTreeIndependentMarker P ω_BH M (gaussianReal 0 1) 1 := by
    refine ⟨fun u ↦ ((measurable_pi_apply u).comp measurable_snd).aemeasurable, fun u S B _ hB ↦ ?_⟩
    rw [show {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) |
          u ∈ bhAliveAtSet (ω_BH ω) 1 ∧ ω_BH ω ∈ S ∧ M ω u ∈ B} =
          ({ω₁ | u ∈ bhAliveAtSet ω₁ 1} ∩ S) ×ˢ {ω₂ | ω₂ u ∈ B} from by
        ext ⟨ω₁, ω₂⟩; simp [ω_BH, M, and_assoc],
      show {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) | u ∈ bhAliveAtSet (ω_BH ω) 1 ∧ ω_BH ω ∈ S} =
        ({ω₁ | u ∈ bhAliveAtSet ω₁ 1} ∩ S) ×ˢ Set.univ from by ext ⟨ω₁, ω₂⟩; simp [ω_BH],
      Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]
    congr 1
    rw [show {ω₂ : List ℕ → ℝ | ω₂ u ∈ B} = (fun ω₂ : List ℕ → ℝ ↦ ω₂ u) ⁻¹' B from rfl,
      ← Measure.map_apply (measurable_pi_apply u) hB, Measure.infinitePi_map_eval]
  have hcamp : bhMarkedCampbell P ω_BH M 1 (Set.univ ×ˢ bhLineageSet 0 Set.univ Fin.elim0) = 0 := by
    rw [bhMarkedCampbell_prod_bhLineageSet hω hM1 MeasurableSet.univ MeasurableSet.univ Fin.elim0,
      measure_univ, one_mul, Fin.prod_univ_zero, one_mul, Set.preimage_univ, Set.inter_univ,
      infinitePi_bhRenewalSlice_zero]
    simp [μ, Measure.dirac_apply' _ measurableSet_Ioi]
  exact ⟨hM1, hcamp, by
    rw [infinitePi_bhRenewalSlice_zero]; simp [μ, Measure.dirac_apply' _ measurableSet_Ioi],
    by simp [μ, Measure.dirac_apply' _ measurableSet_Ici],
    by simp [μ, Measure.dirac_apply' _ measurableSet_Iic]⟩

end ConditionedLineage

end Papers.arxiv_2309_05998
