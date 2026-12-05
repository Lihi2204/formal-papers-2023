module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. H. Haydarov, "Kolmogorov extension
   theorem for non-probability measures on Cayley trees", arXiv:2305.15443,
   https://arxiv.org/abs/2305.15443. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.AddContent
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Papers.arxiv_2305_15443.CylinderSets

import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Analogue of Kolmogorov's Extension Theorem for Probability Measures on Cayley Trees

This module formalizes the probability-measure extension theory on Cayley tree spin configuration
spaces under standard Lean axioms, developing:

1. **Countable additivity, compact inner regularity, and Carathéodory extension**:
   countable additivity of finitely additive `ℝ≥0∞`-valued contents on a field of sets from
   continuity from above at `∅` (without assuming finiteness), completeness and separability of the
   configuration metric space `(ConfigSpace enum Φ, configDist)`, compact inner regularity of every
   `σ`-finite Borel measure on `ConfigSpace enum Φ` for countable spin alphabets `Φ`, and unique
   `σ`-finite Carathéodory extension from a field of sets `F₀` to `MeasurableSpace.generateFrom F₀`.
2. **Finite-volume cylinders, marginal projections, and consistency**:
   finite-volume cylinder preimages `finsetCylinder`, local marginal projections `projectLocal`
   ($\pi_\Delta(\mu_\Lambda)$), global marginal projections `projectConfig` ($\pi_\Lambda(\mu)$),
   consistency of finite-subset measure families `IsConsistentFinsetFamily` (including equivalence
   with equality on co-representing cylinders), and ball-level consistency `IsConsistentBallFamily`
   along closed graph balls $V_n$.
3. **Kolmogorov's extension theorem and its Cayley tree analogue**:
   Kolmogorov's extension theorem `kolmogorov_extension_complete_separable` for consistent families
   of probability measures indexed by nonempty finite subsets over arbitrary products of complete
   separable Borel metric spaces, the Cayley tree ball-level extension theorem
   `existsUnique_probabilityMeasure_of_ballConsistent` (and unconditional uniqueness
   `existsUnique_measure_of_ballConsistent_prob`), the finite-subset extension theorem
   `existsUnique_probabilityMeasure_of_finsetConsistent`, and non-degenerate product instantiations
   on `cayleyTreeGraph k`.

## Main declarations

* `Papers.arxiv_2305_15443.countablyAdditive_of_tendsto_zero_on_field`,
  `Papers.arxiv_2305_15443.instCompleteSpaceConfigSpace`,
  `Papers.arxiv_2305_15443.instSeparableSpaceConfigSpace`,
  `Papers.arxiv_2305_15443.complete_and_separable_configSpace`,
  `Papers.arxiv_2305_15443.measure_eq_iSup_isCompact`,
  `Papers.arxiv_2305_15443.measure_eq_sSup_isCompact`,
  `Papers.arxiv_2305_15443.caratheodory_extension_unique`,
  `Papers.arxiv_2305_15443.sigmaFinite_of_caratheodory_extension`.
* `Papers.arxiv_2305_15443.finsetCylinder`, `Papers.arxiv_2305_15443.projectLocal`,
  `Papers.arxiv_2305_15443.projectConfig`, `Papers.arxiv_2305_15443.IsConsistentFinsetFamily`,
  `Papers.arxiv_2305_15443.isConsistentFinsetFamily_iff_cylinder_eq`,
  `Papers.arxiv_2305_15443.IsConsistentBallFamily`,
  `Papers.arxiv_2305_15443.isConsistentBallFamily_iff_le`.
* `Papers.arxiv_2305_15443.kolmogorov_extension_complete_separable`,
  `Papers.arxiv_2305_15443.existsUnique_probabilityMeasure_of_ballConsistent`,
  `Papers.arxiv_2305_15443.existsUnique_measure_of_ballConsistent_prob`,
  `Papers.arxiv_2305_15443.existsUnique_probabilityMeasure_of_ballConsistent_isTree`,
  `Papers.arxiv_2305_15443.existsUnique_probabilityMeasure_of_finsetConsistent`,
  `Papers.arxiv_2305_15443.existsUnique_probabilityMeasure_of_isConsistentFinsetFamily`,
  `Papers.arxiv_2305_15443.not_exists_measure_finset_of_ballConsistent_only`.

## Source correspondence

Corresponds to Section 3 ("Analogue of Kolmogorov's Extension Theorem", lines 202–333) of
`main.tex` (`arXiv:2305.15443v1`):
* Lemma 1 (`\label{1.2.8}`, line 205): `countablyAdditive_of_tendsto_zero_on_field`.
* Lemma 2 (`\label{1.4.11}`, line 210): `measure_eq_sSup_isCompact`, `measure_eq_iSup_isCompact`.
* Theorem 1 (`\label{cara}`, line 237): `caratheodory_extension_unique`,
  `sigmaFinite_of_caratheodory_extension`.
* Definition 2 (`\label{Kolm}`, line 240) and projection formulas (lines 248–254):
  `finsetCylinder`, `projectLocal`, `projectConfig`, `IsConsistentFinsetFamily`,
  `isConsistentFinsetFamily_iff_cylinder_eq`, `IsConsistentBallFamily`,
  `isConsistentBallFamily_iff_le`.
* Theorem 2 (`\label{Kol}`, lines 256–261): `kolmogorov_extension_complete_separable`.
* Proposition 2 (`\label{metric space}`, line 264): `instCompleteSpaceConfigSpace`,
  `instSeparableSpaceConfigSpace`, `complete_and_separable_configSpace`.
* Theorem 3 (`\label{main1}`, lines 273–332): `existsUnique_probabilityMeasure_of_ballConsistent`,
  `existsUnique_measure_of_ballConsistent_prob`,
  `existsUnique_probabilityMeasure_of_ballConsistent_isTree`,
  `existsUnique_probabilityMeasure_of_finsetConsistent`,
  `existsUnique_probabilityMeasure_of_isConsistentFinsetFamily`.

## Formalization Notes

* In `arXiv:2305.15443v1`, Section 3, Theorem 3 (`\label{main1}`, lines 273–274), the hypothesis
  specifies probability measures $\mu_n := \mu_{V_n}$ on $\mathcal{B}_{V_n}$ ($n \in \mathbb{N}_0$)
  satisfying ball consistency $\pi_{V_i}(\mu_j) = \mu_i$ for $i < j$, while the conclusion states
  $\pi_\Lambda(\mu) = \mu_\Lambda$ for all finite subsets $\Lambda \in \mathcal{N}$ without
  relating $\mu_\Lambda$ ($\Lambda \notin \{V_n : n \in \mathbb{N}_0\}$) to the ball marginals
  $\mu_{V_n}$ (whereas the proof on line 324 establishes $\pi_{V_n}(\mu) = \mu_n$ for all
  $n \in \mathbb{N}_0$). On the order-$2$ Cayley tree `cayleyTreeGraph 2` with binary spins
  `Fin 2`, `not_exists_measure_finset_of_ballConsistent_only` exhibits an explicit family
  $\{\mu_\Lambda\}_{\Lambda \in \mathcal{N}}$ of probability measures whose ball restrictions
  $\mu_n = \mu_{V_n}$ satisfy $\pi_{V_i}(\mu_j) = \mu_i$ for all $i < j$, yet no measure $P$ on
  $\mathcal{B}$ satisfies $\pi_\Lambda(P) = \mu_\Lambda$ for all $\Lambda \in \mathcal{N}$ because
  $\mu_{\{a_0\}} \ne \pi_{\{a_0\}}(\mu_{V_1})$ for a neighbor $a_0 \ne x_0$. Both sharp statements
  hold: `existsUnique_probabilityMeasure_of_ballConsistent` proves existence and uniqueness of $P$
  with $\pi_{V_n}(P) = \mu_n$ for all $n \in \mathbb{N}_0$, and
  `existsUnique_probabilityMeasure_of_finsetConsistent` proves $\pi_\Lambda(P) = \mu_\Lambda$ for
  all $\Lambda \in \mathcal{N}$ once $\pi_\Lambda(\mu_{V_n}) = \mu_\Lambda$ whenever
  $\Lambda \subseteq V_n$.
-/

@[expose] public section

namespace Papers.arxiv_2305_15443

open scoped ENNReal Function Topology

/-! ### 1. Countable additivity from continuity at `∅` and Carathéodory extension -/

section MeasureExtensionFoundations

/-- If a finitely additive `ℝ≥0∞`-valued content `μ` on a set ring `F` is continuous from above at
`∅`, then `μ` is countably additive on `F` (without requiring `μ` to be finite). -/
theorem countablyAdditive_of_tendsto_zero_on_ring {α : Type*} {F : Set (Set α)}
    (hF : MeasureTheory.IsSetRing F) (μ : MeasureTheory.AddContent ℝ≥0∞ F)
    (htendsto : ∀ ⦃A : ℕ → Set α⦄, (∀ n, A n ∈ F) → Antitone A → (⋂ n, A n) = ∅ →
      Filter.Tendsto (fun n ↦ μ (A n)) Filter.atTop (nhds 0)) :
    ∀ ⦃f : ℕ → Set α⦄, (∀ n, f n ∈ F) → (⋃ n, f n) ∈ F → Pairwise (Disjoint on f) →
      μ (⋃ n, f n) = ∑' n, μ (f n) := by
  intro f hf hUf hdisj
  let R : ℕ → Set α := fun n ↦ (⋃ i, f i) \ Set.accumulate f n
  have hR_mem : ∀ n, R n ∈ F := fun n ↦ hF.sdiff_mem hUf (hF.accumulate_mem hf n)
  have hR_anti : Antitone R := fun i j hij _ hx ↦
    ⟨hx.1, fun hxi ↦ hx.2 (Set.monotone_accumulate hij hxi)⟩
  have hR_inter : (⋂ n, R n) = ∅ := by
    ext x
    simp only [R, Set.mem_iInter, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_forall]
    by_cases hx : x ∈ ⋃ i, f i
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (Set.iUnion_accumulate (s := f) ▸ hx)
      exact ⟨n, fun h ↦ h.2 hn⟩
    · exact ⟨0, fun h ↦ hx h.1⟩
  have hsplit : ∀ n, μ (⋃ i, f i) = (∑ i ∈ Finset.range (n + 1), μ (f i)) + μ (R n) := fun n ↦ by
    have hunion : Set.accumulate f n ∪ R n = ⋃ i, f i := by
      rw [Set.union_sdiff_self, Set.union_eq_right.mpr (Set.accumulate_subset_iUnion n)]
    calc
      μ (⋃ i, f i) = μ (Set.accumulate f n ∪ R n) := by rw [hunion]
      _ = μ (Set.accumulate f n) + μ (R n) :=
        MeasureTheory.addContent_union hF (hF.accumulate_mem hf n) (hR_mem n)
          disjoint_sdiff_self_right
      _ = (∑ i ∈ Finset.range (n + 1), μ (f i)) + μ (R n) := by
        rw [MeasureTheory.addContent_accumulate μ hF hdisj hf n]
  have hsum_lim :
      Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range (n + 1), μ (f i))
        Filter.atTop (nhds (∑' i, μ (f i))) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr (ENNReal.tendsto_nat_tsum fun i ↦ μ (f i))
  have hrhs_lim :
      Filter.Tendsto (fun n ↦ (∑ i ∈ Finset.range (n + 1), μ (f i)) + μ (R n))
        Filter.atTop (nhds (∑' i, μ (f i))) := by
    simpa only [add_zero] using hsum_lim.add (htendsto hR_mem hR_anti hR_inter)
  have hlhs_lim :
      Filter.Tendsto (fun n ↦ (∑ i ∈ Finset.range (n + 1), μ (f i)) + μ (R n))
        Filter.atTop (nhds (μ (⋃ i, f i))) := by
    simp_rw [← hsplit]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlhs_lim hrhs_lim

/-- If a finitely additive `ℝ≥0∞`-valued set function `μ` on a field of sets `F` is continuous from
above at `∅` ($A_n \downarrow \emptyset \implies \mu(A_n) \to 0$), then `μ` is countably additive
on `F`. -/
theorem countablyAdditive_of_tendsto_zero_on_field {α : Type*} {F : Set (Set α)}
    (hF : MeasureTheory.IsSetAlgebra F) (μ : MeasureTheory.AddContent ℝ≥0∞ F)
    (htendsto : ∀ ⦃A : ℕ → Set α⦄, (∀ n, A n ∈ F) → Antitone A → (⋂ n, A n) = ∅ →
      Filter.Tendsto (fun n ↦ μ (A n)) Filter.atTop (nhds 0)) :
    ∀ ⦃f : ℕ → Set α⦄, (∀ n, f n ∈ F) → (⋃ n, f n) ∈ F → Pairwise (Disjoint on f) →
      μ (⋃ n, f n) = ∑' n, μ (f n) :=
  countablyAdditive_of_tendsto_zero_on_ring hF.isSetRing μ htendsto

/-- Any measure on `MeasurableSpace.generateFrom F₀` agreeing on `F₀` with a content `μ₀` that is
`σ`-finite on `F₀` is `SigmaFinite`. -/
theorem sigmaFinite_of_caratheodory_extension {α : Type*} {F₀ : Set (Set α)}
    (μ₀ : MeasureTheory.AddContent ℝ≥0∞ F₀)
    (hsigma : ∃ A : ℕ → Set α, (∀ n, A n ∈ F₀) ∧ (∀ n, μ₀ (A n) < ⊤) ∧
      (⋃ n, A n) = Set.univ)
    (μ : @MeasureTheory.Measure α (MeasurableSpace.generateFrom F₀))
    (hμ : ∀ E ∈ F₀, μ E = μ₀ E) :
    @MeasureTheory.SigmaFinite α (MeasurableSpace.generateFrom F₀) μ := by
  let _ : MeasurableSpace α := MeasurableSpace.generateFrom F₀
  obtain ⟨A, hA_mem, hA_lt, hA_univ⟩ := hsigma
  have hspan : μ.FiniteSpanningSetsIn F₀ :=
    { set := A
      set_mem := hA_mem
      finite := fun n ↦ by rw [hμ (A n) (hA_mem n)]; exact hA_lt n
      spanning := hA_univ }
  exact hspan.sigmaFinite

/-- **Carathéodory Extension Theorem**: a countably additive content `μ₀` on a field of sets `F₀`
that is `σ`-finite on `F₀` extends uniquely to a measure on `MeasurableSpace.generateFrom F₀`. -/
theorem caratheodory_extension_unique {α : Type*} {F₀ : Set (Set α)}
    (hF₀ : MeasureTheory.IsSetAlgebra F₀) (μ₀ : MeasureTheory.AddContent ℝ≥0∞ F₀)
    (hcount : ∀ ⦃f : ℕ → Set α⦄, (∀ n, f n ∈ F₀) → (⋃ n, f n) ∈ F₀ →
      Pairwise (Disjoint on f) → μ₀ (⋃ n, f n) = ∑' n, μ₀ (f n))
    (hsigma : ∃ A : ℕ → Set α, (∀ n, A n ∈ F₀) ∧ (∀ n, μ₀ (A n) < ⊤) ∧
      (⋃ n, A n) = Set.univ) :
    ∃! μ : @MeasureTheory.Measure α (MeasurableSpace.generateFrom F₀),
      ∀ E ∈ F₀, μ E = μ₀ E := by
  let _ : MeasurableSpace α := MeasurableSpace.generateFrom F₀
  have hsub : μ₀.IsSigmaSubadditive :=
    MeasureTheory.isSigmaSubadditive_of_addContent_iUnion_eq_tsum hF₀.isSetRing
      fun _ hf hUf hdisj ↦ hcount hf hUf hdisj
  let μ : MeasureTheory.Measure α := μ₀.measure hF₀.isSetRing.isSetSemiring le_rfl hsub
  have hμ : ∀ E ∈ F₀, μ E = μ₀ E := fun E hE ↦
    MeasureTheory.AddContent.measure_eq μ₀ hF₀.isSetRing.isSetSemiring rfl hsub hE
  refine ⟨μ, hμ, fun ν hν ↦ ?_⟩
  obtain ⟨A, hA_mem, hA_lt, hA_univ⟩ := hsigma
  have hspan : ν.FiniteSpanningSetsIn F₀ :=
    { set := A
      set_mem := hA_mem
      finite := fun n ↦ by rw [hν (A n) (hA_mem n)]; exact hA_lt n
      spanning := hA_univ }
  have hpi : IsPiSystem F₀ := fun _ hs _ ht _ ↦ hF₀.inter_mem hs ht
  exact hspan.ext rfl hpi fun E hE ↦ (hν E hE).trans (hμ E hE).symm

end MeasureExtensionFoundations

/-! ### 2. Completeness, separability, and compact inner regularity on `ConfigSpace` -/

section ConfigSpaceMetricAndRegularity

variable {V Φ : Type*}

private lemma exists_inv_two_pow_lt_pos {ε : ℝ} (hε : 0 < ε) : ∃ m : ℕ, (2 : ℝ)⁻¹ ^ m < ε := by
  have htend : Filter.Tendsto (fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp htend ε hε)
  refine ⟨m, ?_⟩
  simpa [Real.dist_eq, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m)] using hm m le_rfl

/-- `(ConfigSpace enum Φ, configDist)` is a complete metric space for every spin alphabet `Φ`. -/
instance instCompleteSpaceConfigSpace (enum : ℕ ≃ V) : CompleteSpace (ConfigSpace enum Φ) := by
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy := Metric.cauchySeq_iff.mp hu
  have hex : ∀ j : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, dist (u m) (u n) < (2 : ℝ)⁻¹ ^ j :=
    fun j ↦ hcauchy ((2 : ℝ)⁻¹ ^ j) (by positivity)
  choose N hN using hex
  let σLim : ConfigSpace enum Φ := ConfigSpace.ofFn enum fun x ↦ u (N (enum.symm x)) x
  refine ⟨σLim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨m, hm_lt⟩ := exists_inv_two_pow_lt_pos hε
  let M : ℕ := (Finset.range (m + 2)).sup N
  refine ⟨M, fun n hn ↦ ?_⟩
  rw [dist_configSpace_def]
  refine (configDist_lt_inv_two_pow_of_forall_le fun i hi ↦ ?_).trans hm_lt
  have hi_mem : i ∈ Finset.range (m + 2) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  have hNi_le : N i ≤ M := Finset.le_sup (f := N) hi_mem
  have hdist : configDist enum (u n) (u (N i)) < (2 : ℝ)⁻¹ ^ i := by
    rw [← dist_configSpace_def]
    exact hN i n (hNi_le.trans hn) (N i) le_rfl
  have heq : u n (enum i) = u (N i) (enum i) := eq_on_le_of_configDist_lt hdist i le_rfl
  simpa [σLim] using heq

/-- For countable spin space `Φ`, `(ConfigSpace enum Φ, configDist)` is separable. -/
instance instSeparableSpaceConfigSpace (enum : ℕ ≃ V) [Countable Φ] :
    TopologicalSpace.SeparableSpace (ConfigSpace enum Φ) :=
  inferInstance

/-- `(ConfigSpace enum Φ, configDist)` is both complete and separable for countable spin alphabets
`Φ`. -/
theorem complete_and_separable_configSpace (enum : ℕ ≃ V) (Φ : Type*) [Countable Φ] :
    CompleteSpace (ConfigSpace enum Φ) ∧ TopologicalSpace.SeparableSpace (ConfigSpace enum Φ) :=
  ⟨inferInstance, inferInstance⟩

/-- Compact inner regularity (`⨆`-form) for any `σ`-finite Borel measure `μ` on
`ConfigSpace enum Φ` when `Φ` is countable: every Borel set `B` satisfies
`μ B = ⨆ (K ⊆ B) (IsCompact K), μ K`. -/
theorem measure_eq_iSup_isCompact (enum : ℕ ≃ V) [Countable Φ]
    (μ : MeasureTheory.Measure (ConfigSpace enum Φ)) [MeasureTheory.SigmaFinite μ]
    {B : Set (ConfigSpace enum Φ)} (hB : MeasurableSet B) :
    μ B = ⨆ (K : Set (ConfigSpace enum Φ)) (_ : K ⊆ B) (_ : IsCompact K), μ K :=
  hB.measure_eq_iSup_isCompact μ

/-- Compact inner regularity (`sSup`-form) for any `σ`-finite Borel measure `μ` on
`ConfigSpace enum Φ` when `Φ` is countable:
$\mu(B) = \sup\{\mu(K) : K \subseteq B,\; K \text{ compact}\}$. -/
theorem measure_eq_sSup_isCompact (enum : ℕ ≃ V) [Countable Φ]
    (μ : MeasureTheory.Measure (ConfigSpace enum Φ)) [MeasureTheory.SigmaFinite μ]
    {B : Set (ConfigSpace enum Φ)} (hB : MeasurableSet B) :
    μ B = sSup {c : ℝ≥0∞ | ∃ K : Set (ConfigSpace enum Φ), K ⊆ B ∧ IsCompact K ∧ μ K = c} := by
  apply le_antisymm
  · rw [measure_eq_iSup_isCompact enum μ hB]
    exact iSup₂_le fun K hKB ↦ iSup_le fun hKc ↦ le_sSup ⟨K, hKB, hKc, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨K, hKB, _, rfl⟩
    exact μ.mono hKB

/-- Compact inner regularity (`sSup` over image form) for `σ`-finite Borel measures on
`ConfigSpace enum Φ`. -/
theorem measure_eq_sSup_image_isCompact (enum : ℕ ≃ V) [Countable Φ]
    (μ : MeasureTheory.Measure (ConfigSpace enum Φ)) [MeasureTheory.SigmaFinite μ]
    {B : Set (ConfigSpace enum Φ)} (hB : MeasurableSet B) :
    μ B = sSup ((fun K ↦ μ K) '' {K : Set (ConfigSpace enum Φ) | K ⊆ B ∧ IsCompact K}) := by
  rw [measure_eq_sSup_isCompact enum μ hB]
  congr 1
  ext c
  simp only [Set.mem_image, Set.mem_ofPred_eq, and_assoc]

end ConfigSpaceMetricAndRegularity

/-! ### 3. Finite-volume cylinders, marginal projections, and compatibility -/

section CylindersProjectionsAndConsistency

variable {V Φ : Type*}

/-- Sub-volume restriction composed with global finite-volume restriction equals direct restriction
to the smaller subset. -/
@[simp] theorem subfinsetRestrict_restrictFinset {enum : ℕ ≃ V} {Δ Λ : Finset V} (h : Δ ⊆ Λ)
    (σ : ConfigSpace enum Φ) :
    LocalConfig.subfinsetRestrict h (ConfigSpace.restrictFinset Λ σ) =
      ConfigSpace.restrictFinset Δ σ := by
  ext x; simp

/-- Composition identity `subfinsetRestrict h ∘ restrictFinset Λ = restrictFinset Δ`. -/
@[simp] theorem subfinsetRestrict_comp_restrictFinset {enum : ℕ ≃ V} {Δ Λ : Finset V} (h : Δ ⊆ Λ) :
    (LocalConfig.subfinsetRestrict (Φ := Φ) h) ∘ (ConfigSpace.restrictFinset (enum := enum) Λ) =
      ConfigSpace.restrictFinset Δ := by
  funext σ; exact subfinsetRestrict_restrictFinset h σ

/-- Sub-volume restriction along a reflexive inclusion `h : Λ ⊆ Λ` is the identity. -/
@[simp] theorem subfinsetRestrict_self {Λ : Finset V} (h : Λ ⊆ Λ) (σΛ : LocalConfig Λ Φ) :
    LocalConfig.subfinsetRestrict h σΛ = σΛ := by
  ext x; simp

/-- Transitivity of `LocalConfig.subfinsetRestrict` along nested finite subsets
$\Gamma \subseteq \Delta \subseteq \Lambda$. -/
@[simp] theorem subfinsetRestrict_subfinsetRestrict {Γ Δ Λ : Finset V} (h₁ : Γ ⊆ Δ) (h₂ : Δ ⊆ Λ)
    (σΛ : LocalConfig Λ Φ) :
    LocalConfig.subfinsetRestrict h₁ (LocalConfig.subfinsetRestrict h₂ σΛ) =
      LocalConfig.subfinsetRestrict (h₁.trans h₂) σΛ := by
  ext x; simp

/-- Surjectivity of global-to-local restriction `ConfigSpace.restrictFinset Λ` when `Φ` is
nonempty. -/
theorem surjective_restrictFinset (enum : ℕ ≃ V) (Λ : Finset V) [Nonempty Φ] :
    Function.Surjective (ConfigSpace.restrictFinset (enum := enum) (Φ := Φ) Λ) := by
  classical
  obtain ⟨q₀⟩ := ‹Nonempty Φ›
  intro σΛ
  refine ⟨ConfigSpace.ofFn enum fun x ↦ if hx : x ∈ Λ then σΛ ⟨x, hx⟩ else q₀, ?_⟩
  ext x
  simp [x.2]

/-- Surjectivity of local-to-local restriction `LocalConfig.subfinsetRestrict h` when `Φ` is
nonempty. -/
theorem surjective_subfinsetRestrict {Δ Λ : Finset V} (h : Δ ⊆ Λ) [Nonempty Φ] :
    Function.Surjective (LocalConfig.subfinsetRestrict (Φ := Φ) h) := by
  classical
  obtain ⟨q₀⟩ := ‹Nonempty Φ›
  intro σΔ
  refine ⟨LocalConfig.ofFn Λ fun x ↦ if hx : x.1 ∈ Δ then σΔ ⟨x.1, hx⟩ else q₀, ?_⟩
  ext x
  simp [x.2]

/-- Cylinder set $\{\sigma \in \Omega \mid \sigma|_\Lambda \in B\}$ over a finite subset
$\Lambda \subseteq V$ with base $B \subseteq \Omega_\Lambda$. -/
def finsetCylinder (enum : ℕ ≃ V) (Λ : Finset V) (B : Set (LocalConfig Λ Φ)) :
    Set (ConfigSpace enum Φ) :=
  ConfigSpace.restrictFinset Λ ⁻¹' B

/-- Definitional unfolding of `finsetCylinder`. -/
theorem finsetCylinder_def (enum : ℕ ≃ V) (Λ : Finset V) (B : Set (LocalConfig Λ Φ)) :
    finsetCylinder enum Λ B = ConfigSpace.restrictFinset Λ ⁻¹' B := rfl

/-- Membership characterization for `finsetCylinder`. -/
@[simp, grind =] theorem mem_finsetCylinder_iff {enum : ℕ ≃ V} {Λ : Finset V}
    {B : Set (LocalConfig Λ Φ)} {σ : ConfigSpace enum Φ} :
    σ ∈ finsetCylinder enum Λ B ↔ ConfigSpace.restrictFinset Λ σ ∈ B := Iff.rfl

@[simp] theorem finsetCylinder_empty (enum : ℕ ≃ V) (Λ : Finset V) :
    finsetCylinder enum Λ (∅ : Set (LocalConfig Λ Φ)) = ∅ := rfl

@[simp] theorem finsetCylinder_univ (enum : ℕ ≃ V) (Λ : Finset V) :
    finsetCylinder enum Λ (Set.univ : Set (LocalConfig Λ Φ)) = Set.univ := rfl

@[simp] theorem finsetCylinder_inter (enum : ℕ ≃ V) (Λ : Finset V)
    (A B : Set (LocalConfig Λ Φ)) :
    finsetCylinder enum Λ (A ∩ B) = finsetCylinder enum Λ A ∩ finsetCylinder enum Λ B := rfl

@[simp] theorem finsetCylinder_union (enum : ℕ ≃ V) (Λ : Finset V)
    (A B : Set (LocalConfig Λ Φ)) :
    finsetCylinder enum Λ (A ∪ B) = finsetCylinder enum Λ A ∪ finsetCylinder enum Λ B := rfl

@[simp] theorem finsetCylinder_sdiff (enum : ℕ ≃ V) (Λ : Finset V)
    (A B : Set (LocalConfig Λ Φ)) :
    finsetCylinder enum Λ (A \ B) = finsetCylinder enum Λ A \ finsetCylinder enum Λ B := rfl

@[simp] theorem finsetCylinder_compl (enum : ℕ ≃ V) (Λ : Finset V)
    (B : Set (LocalConfig Λ Φ)) :
    finsetCylinder enum Λ Bᶜ = (finsetCylinder enum Λ B)ᶜ := rfl

@[simp] theorem finsetCylinder_iUnion {ι : Sort*} (enum : ℕ ≃ V) (Λ : Finset V)
    (f : ι → Set (LocalConfig Λ Φ)) :
    finsetCylinder enum Λ (⋃ i, f i) = ⋃ i, finsetCylinder enum Λ (f i) :=
  Set.preimage_iUnion

/-- A singleton base cylinder equals the corresponding `thinFinsetCylinder`. -/
@[simp] theorem finsetCylinder_singleton (enum : ℕ ≃ V) (Λ : Finset V) (σΛ : LocalConfig Λ Φ) :
    finsetCylinder enum Λ {σΛ} = thinFinsetCylinder enum Λ σΛ :=
  (thinFinsetCylinder_eq_preimage_restrictFinset enum Λ σΛ).symm

/-- Re-expressing a cylinder over $\Delta \subseteq \Lambda$ as a cylinder over $\Lambda$. -/
theorem finsetCylinder_subfinsetRestrict (enum : ℕ ≃ V) {Δ Λ : Finset V} (h : Δ ⊆ Λ)
    (B : Set (LocalConfig Δ Φ)) :
    finsetCylinder enum Λ (LocalConfig.subfinsetRestrict h ⁻¹' B) = finsetCylinder enum Δ B := by
  rw [finsetCylinder_def, finsetCylinder_def, ← Set.preimage_comp,
    subfinsetRestrict_comp_restrictFinset]

/-- Injectivity of `finsetCylinder enum Λ` when the spin alphabet `Φ` is nonempty. -/
theorem finsetCylinder_injective (enum : ℕ ≃ V) (Λ : Finset V) [Nonempty Φ] :
    Function.Injective (finsetCylinder (Φ := Φ) enum Λ) :=
  Set.preimage_injective.mpr (surjective_restrictFinset enum Λ)

/-- Every finite-volume cylinder `finsetCylinder enum Λ B` belongs to the clopen cylinder field
`cylinderField enum Φ`. -/
theorem finsetCylinder_mem_cylinderField (enum : ℕ ≃ V) (Λ : Finset V)
    (B : Set (LocalConfig Λ Φ)) :
    finsetCylinder enum Λ B ∈ cylinderField enum Φ := by
  let m : ℕ := Λ.sup enum.symm
  let emb : (Fin (m + 1) → Φ) → LocalConfig Λ Φ :=
    fun u ↦ LocalConfig.ofFn Λ fun x ↦
      u ⟨enum.symm x.1, Nat.lt_succ_of_le (Finset.le_sup (f := enum.symm) x.2)⟩
  refine mem_cylinderField_iff.mpr ⟨m, mem_prefixCylinderField_iff.mpr ⟨emb ⁻¹' B, ?_⟩⟩
  ext σ
  simp only [Set.mem_preimage, mem_finsetCylinder_iff]
  have heq : emb (prefixProj enum m σ) = ConfigSpace.restrictFinset Λ σ := by
    ext x
    simp [emb]
  rw [heq]

/-- Every finite-volume cylinder `finsetCylinder enum Λ B` is clopen in `ConfigSpace enum Φ`. -/
theorem isClopen_finsetCylinder (enum : ℕ ≃ V) (Λ : Finset V) (B : Set (LocalConfig Λ Φ)) :
    IsClopen (finsetCylinder enum Λ B) :=
  isClopen_of_mem_cylinderField (finsetCylinder_mem_cylinderField enum Λ B)

/-- Every finite-volume cylinder `finsetCylinder enum Λ B` is Borel measurable. -/
theorem measurableSet_finsetCylinder (enum : ℕ ≃ V) (Λ : Finset V) (B : Set (LocalConfig Λ Φ)) :
    MeasurableSet (finsetCylinder enum Λ B) :=
  measurableSet_of_mem_cylinderField (finsetCylinder_mem_cylinderField enum Λ B)

/-- Characterization of the cylinder field $\mathcal{C}$ as the union of ball cylinder algebras
$\bigcup_{n \ge 0} \pi_{V_n}^{-1}(\mathcal{P}(\Omega_{V_n}))$. -/
theorem mem_cylinderField_iff_exists_cayleyBall {V Φ : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (hConn : G.Connected) (x₀ : V) (enum : ℕ ≃ V)
    {S : Set (ConfigSpace enum Φ)} :
    S ∈ cylinderField enum Φ ↔
      ∃ (n : ℕ) (B : Set (LocalConfig (cayleyBall G hConn x₀ n) Φ)),
        S = finsetCylinder enum (cayleyBall G hConn x₀ n) B := by
  constructor
  · intro hS
    obtain ⟨m, hm⟩ := mem_cylinderField_iff.mp hS
    obtain ⟨A, rfl⟩ := mem_prefixCylinderField_iff.mp hm
    let Λm : Finset V := (Finset.range (m + 1)).map enum.toEmbedding
    obtain ⟨n, hn⟩ := exists_cayleyBall_superset G hConn x₀ Λm
    let toPrefix : LocalConfig (cayleyBall G hConn x₀ n) Φ → (Fin (m + 1) → Φ) :=
      fun τ i ↦ τ ⟨enum i.1,
        hn (Finset.mem_map.mpr ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩)⟩
    refine ⟨n, toPrefix ⁻¹' A, ?_⟩
    ext σ
    simp only [Set.mem_preimage, mem_finsetCylinder_iff]
    have heq :
        toPrefix (ConfigSpace.restrictFinset (cayleyBall G hConn x₀ n) σ) =
          prefixProj enum m σ := by
      ext i
      simp [toPrefix]
    rw [heq]
  · rintro ⟨n, B, rfl⟩
    exact finsetCylinder_mem_cylinderField enum (cayleyBall G hConn x₀ n) B

/-- Projection $\pi_\Delta(\mu_\Lambda)$ of a local measure $\mu_\Lambda$ on $\Omega_\Lambda$ to a
sub-volume $\Delta \subseteq \Lambda$. -/
noncomputable def projectLocal {Δ Λ : Finset V} (h : Δ ⊆ Λ)
    (μΛ : MeasureTheory.Measure (LocalConfig Λ Φ)) :
    MeasureTheory.Measure (LocalConfig Δ Φ) :=
  μΛ.map (LocalConfig.subfinsetRestrict h)

/-- Definitional unfolding of `projectLocal`. -/
theorem projectLocal_def {Δ Λ : Finset V} (h : Δ ⊆ Λ)
    (μΛ : MeasureTheory.Measure (LocalConfig Λ Φ)) :
    projectLocal h μΛ = μΛ.map (LocalConfig.subfinsetRestrict h) := rfl

/-- Evaluation of `projectLocal h μΛ` on an arbitrary subset `B` of `LocalConfig Δ Φ`:
$[\pi_\Delta(\mu_\Lambda)](B) = \mu_\Lambda\{\sigma \in \Omega_\Lambda : \sigma|_\Delta \in B\}$. -/
@[simp, grind =] theorem projectLocal_apply {Δ Λ : Finset V} (h : Δ ⊆ Λ)
    (μΛ : MeasureTheory.Measure (LocalConfig Λ Φ)) (B : Set (LocalConfig Δ Φ)) :
    projectLocal h μΛ B = μΛ {σ : LocalConfig Λ Φ | LocalConfig.subfinsetRestrict h σ ∈ B} :=
  MeasureTheory.Measure.map_apply (measurable_subfinsetRestrict h) (measurableSet_localConfig B)

/-- Projecting a local measure along any self-inclusion `h : Λ ⊆ Λ` leaves it unchanged. -/
@[simp] theorem projectLocal_self {Λ : Finset V} (h : Λ ⊆ Λ)
    (μΛ : MeasureTheory.Measure (LocalConfig Λ Φ)) :
    projectLocal h μΛ = μΛ := by
  have hid : LocalConfig.subfinsetRestrict (Φ := Φ) h = id := by
    funext σ; exact subfinsetRestrict_self h σ
  rw [projectLocal_def, hid, MeasureTheory.Measure.map_id]

/-- Reflexivity of `projectLocal` for `Finset.Subset.refl Λ`. -/
theorem projectLocal_refl (Λ : Finset V) (μΛ : MeasureTheory.Measure (LocalConfig Λ Φ)) :
    projectLocal (Finset.Subset.refl Λ) μΛ = μΛ :=
  projectLocal_self (Finset.Subset.refl Λ) μΛ

/-- Functoriality (transitivity) of `projectLocal` along nested finite subsets
$\Gamma \subseteq \Delta \subseteq \Lambda$. -/
theorem projectLocal_trans {Γ Δ Λ : Finset V} (h₁ : Γ ⊆ Δ) (h₂ : Δ ⊆ Λ)
    (μΛ : MeasureTheory.Measure (LocalConfig Λ Φ)) :
    projectLocal h₁ (projectLocal h₂ μΛ) = projectLocal (h₁.trans h₂) μΛ := by
  rw [projectLocal_def, projectLocal_def,
    MeasureTheory.Measure.map_map (measurable_subfinsetRestrict h₁)
      (measurable_subfinsetRestrict h₂),
    projectLocal_def]
  rfl

/-- Scalar multiplication commutes with `projectLocal`. -/
@[simp] theorem projectLocal_smul {Δ Λ : Finset V} (h : Δ ⊆ Λ) (c : ℝ≥0∞)
    (μΛ : MeasureTheory.Measure (LocalConfig Λ Φ)) :
    projectLocal h (c • μΛ) = c • projectLocal h μΛ := by
  rw [projectLocal_def, projectLocal_def,
    MeasureTheory.Measure.map_smul c (measurable_subfinsetRestrict h).aemeasurable]

instance instIsFiniteMeasureProjectLocal {Δ Λ : Finset V} (h : Δ ⊆ Λ)
    (μΛ : MeasureTheory.Measure (LocalConfig Λ Φ)) [MeasureTheory.IsFiniteMeasure μΛ] :
    MeasureTheory.IsFiniteMeasure (projectLocal h μΛ) :=
  MeasureTheory.Measure.isFiniteMeasure_map μΛ _

instance instIsProbabilityMeasureProjectLocal {Δ Λ : Finset V} (h : Δ ⊆ Λ)
    (μΛ : MeasureTheory.Measure (LocalConfig Λ Φ)) [MeasureTheory.IsProbabilityMeasure μΛ] :
    MeasureTheory.IsProbabilityMeasure (projectLocal h μΛ) := by
  rw [projectLocal_def]
  infer_instance

/-- Projection $\pi_\Lambda(\mu)$ of a global Borel measure $\mu$ on `ConfigSpace enum Φ` to a
finite subset $\Lambda \subseteq V$. -/
noncomputable def projectConfig {enum : ℕ ≃ V} (Λ : Finset V)
    (μ : MeasureTheory.Measure (ConfigSpace enum Φ)) :
    MeasureTheory.Measure (LocalConfig Λ Φ) :=
  μ.map (ConfigSpace.restrictFinset Λ)

/-- Definitional unfolding of `projectConfig`. -/
theorem projectConfig_def {enum : ℕ ≃ V} (Λ : Finset V)
    (μ : MeasureTheory.Measure (ConfigSpace enum Φ)) :
    projectConfig Λ μ = μ.map (ConfigSpace.restrictFinset Λ) := rfl

/-- Evaluation of `projectConfig Λ μ` on any set `B : Set (LocalConfig Λ Φ)`:
$[\pi_\Lambda(\mu)](B) = \mu\{\sigma \in \Omega : \sigma|_\Lambda \in B\}$. -/
@[simp, grind =] theorem projectConfig_apply {enum : ℕ ≃ V} (Λ : Finset V)
    (μ : MeasureTheory.Measure (ConfigSpace enum Φ)) (B : Set (LocalConfig Λ Φ)) :
    projectConfig Λ μ B = μ (finsetCylinder enum Λ B) :=
  MeasureTheory.Measure.map_apply (measurable_restrictFinset enum Λ) (measurableSet_localConfig B)

/-- Total mass of `projectConfig Λ μ` equals `μ Set.univ`. -/
theorem projectConfig_univ {enum : ℕ ≃ V} (Λ : Finset V)
    (μ : MeasureTheory.Measure (ConfigSpace enum Φ)) :
    projectConfig Λ μ Set.univ = μ Set.univ := by
  rw [projectConfig_apply, finsetCylinder_univ]

/-- Evaluation of `projectConfig Λ μ` on a singleton configuration `{σΛ}` recovers the measure of
`thinFinsetCylinder enum Λ σΛ`. -/
theorem projectConfig_apply_singleton {enum : ℕ ≃ V} (Λ : Finset V)
    (μ : MeasureTheory.Measure (ConfigSpace enum Φ)) (σΛ : LocalConfig Λ Φ) :
    projectConfig Λ μ {σΛ} = μ (thinFinsetCylinder enum Λ σΛ) := by
  rw [projectConfig_apply, finsetCylinder_singleton]

/-- Compatibility between local and global projections:
$\pi_\Delta(\pi_\Lambda(\mu)) = \pi_\Delta(\mu)$ for $\Delta \subseteq \Lambda$. -/
@[simp] theorem projectLocal_projectConfig {enum : ℕ ≃ V} {Δ Λ : Finset V} (h : Δ ⊆ Λ)
    (μ : MeasureTheory.Measure (ConfigSpace enum Φ)) :
    projectLocal h (projectConfig Λ μ) = projectConfig Δ μ := by
  rw [projectLocal_def, projectConfig_def,
    MeasureTheory.Measure.map_map (measurable_subfinsetRestrict h)
      (measurable_restrictFinset enum Λ),
    subfinsetRestrict_comp_restrictFinset, projectConfig_def]

/-- Scalar multiplication commutes with `projectConfig`. -/
@[simp] theorem projectConfig_smul {enum : ℕ ≃ V} (Λ : Finset V) (c : ℝ≥0∞)
    (μ : MeasureTheory.Measure (ConfigSpace enum Φ)) :
    projectConfig Λ (c • μ) = c • projectConfig Λ μ := by
  rw [projectConfig_def, projectConfig_def,
    MeasureTheory.Measure.map_smul c (measurable_restrictFinset enum Λ).aemeasurable]

instance instIsFiniteMeasureProjectConfig {enum : ℕ ≃ V} (Λ : Finset V)
    (μ : MeasureTheory.Measure (ConfigSpace enum Φ)) [MeasureTheory.IsFiniteMeasure μ] :
    MeasureTheory.IsFiniteMeasure (projectConfig Λ μ) :=
  MeasureTheory.Measure.isFiniteMeasure_map μ _

instance instIsProbabilityMeasureProjectConfig {enum : ℕ ≃ V} (Λ : Finset V)
    (μ : MeasureTheory.Measure (ConfigSpace enum Φ)) [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (projectConfig Λ μ) := by
  rw [projectConfig_def]
  infer_instance

/-- Compatibility (consistency) of a family $\{\mu_\Lambda\}_{\Lambda \in \mathcal{N}}$ of finite-
volume measures: $\pi_\Lambda(\mu_\Delta) = \mu_\Lambda$ whenever $\Lambda \subseteq \Delta$. -/
def IsConsistentFinsetFamily
    (μ : ∀ Λ : Finset V, MeasureTheory.Measure (LocalConfig Λ Φ)) : Prop :=
  ∀ ⦃Λ Δ : Finset V⦄ (h : Λ ⊆ Δ), projectLocal h (μ Δ) = μ Λ

/-- Definitional unfolding of `IsConsistentFinsetFamily`. -/
theorem isConsistentFinsetFamily_def
    (μ : ∀ Λ : Finset V, MeasureTheory.Measure (LocalConfig Λ Φ)) :
    IsConsistentFinsetFamily μ =
      (∀ ⦃Λ Δ : Finset V⦄ (h : Λ ⊆ Δ), projectLocal h (μ Δ) = μ Λ) := rfl

/-- Characterization of `IsConsistentFinsetFamily`. -/
@[simp, grind =] theorem isConsistentFinsetFamily_iff
    (μ : ∀ Λ : Finset V, MeasureTheory.Measure (LocalConfig Λ Φ)) :
    IsConsistentFinsetFamily μ ↔
      ∀ ⦃Λ Δ : Finset V⦄ (h : Λ ⊆ Δ), projectLocal h (μ Δ) = μ Λ := Iff.rfl

/-- Equivalence between projection consistency $\pi_\Lambda(\mu_\Delta) = \mu_\Lambda$ and
agreement $\mu_\Lambda(F_\Lambda) = \mu_\Delta(F_\Delta)$ on all local events representing the same
global cylinder in `ConfigSpace enum Φ`. -/
theorem isConsistentFinsetFamily_iff_cylinder_eq (enum : ℕ ≃ V) [Nonempty Φ]
    (μ : ∀ Λ : Finset V, MeasureTheory.Measure (LocalConfig Λ Φ)) :
    IsConsistentFinsetFamily μ ↔
      ∀ ⦃Λ Δ : Finset V⦄, Λ ⊆ Δ → ∀ (FΛ : Set (LocalConfig Λ Φ)) (FΔ : Set (LocalConfig Δ Φ)),
        finsetCylinder enum Λ FΛ = finsetCylinder enum Δ FΔ → μ Λ FΛ = μ Δ FΔ := by
  constructor
  · intro hcons Λ Δ h FΛ FΔ hcyl
    rw [← finsetCylinder_subfinsetRestrict enum h FΛ] at hcyl
    have hpre : LocalConfig.subfinsetRestrict h ⁻¹' FΛ = FΔ :=
      finsetCylinder_injective enum Δ hcyl
    calc
      μ Λ FΛ = projectLocal h (μ Δ) FΛ := by rw [hcons h]
      _ = μ Δ (LocalConfig.subfinsetRestrict h ⁻¹' FΛ) := projectLocal_apply h (μ Δ) FΛ
      _ = μ Δ FΔ := by rw [hpre]
  · intro hcyl Λ Δ h
    ext B
    have heq :
        finsetCylinder enum Λ B =
          finsetCylinder enum Δ (LocalConfig.subfinsetRestrict h ⁻¹' B) :=
      (finsetCylinder_subfinsetRestrict enum h B).symm
    exact (projectLocal_apply h (μ Δ) B).trans (hcyl h B _ heq).symm

/-- Ball-level consistency of a sequence $\{\mu_n\}_{n \ge 0}$ of measures supported on closed
graph balls $V_n$: $\pi_{V_i}(\mu_j) = \mu_i$ for all $i < j$. -/
def IsConsistentBallFamily {V Φ : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hConn : G.Connected) (x₀ : V)
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ)) : Prop :=
  ∀ ⦃i j : ℕ⦄ (hij : i < j), projectLocal (cayleyBall_mono hij.le) (μ j) = μ i

/-- Definitional unfolding of `IsConsistentBallFamily`. -/
theorem isConsistentBallFamily_def {V Φ : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hConn : G.Connected) (x₀ : V)
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ)) :
    IsConsistentBallFamily G hConn x₀ μ =
      (∀ ⦃i j : ℕ⦄ (hij : i < j), projectLocal (cayleyBall_mono hij.le) (μ j) = μ i) := rfl

/-- Characterization of `IsConsistentBallFamily`. -/
@[simp, grind =] theorem isConsistentBallFamily_iff {V Φ : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (hConn : G.Connected) (x₀ : V)
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ)) :
    IsConsistentBallFamily G hConn x₀ μ ↔
      ∀ ⦃i j : ℕ⦄ (hij : i < j), projectLocal (cayleyBall_mono hij.le) (μ j) = μ i := Iff.rfl

/-- Strict-inequality ball consistency ($i < j$) is equivalent to non-strict ball consistency
($i \le j$). -/
theorem isConsistentBallFamily_iff_le {V Φ : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hConn : G.Connected) (x₀ : V)
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ)) :
    IsConsistentBallFamily G hConn x₀ μ ↔
      ∀ ⦃i j : ℕ⦄ (hij : i ≤ j), projectLocal (cayleyBall_mono hij) (μ j) = μ i := by
  constructor
  · intro hcons i j hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact projectLocal_self (cayleyBall_mono hij) (μ i)
    · exact hcons hlt
  · exact fun hle _ _ hij ↦ hle hij.le

/-- Any `IsConsistentFinsetFamily` restricts to an `IsConsistentBallFamily` along `cayleyBall`. -/
theorem IsConsistentFinsetFamily.ballFamily {G : SimpleGraph V} [G.LocallyFinite]
    {hConn : G.Connected} {x₀ : V}
    {μ : ∀ Λ : Finset V, MeasureTheory.Measure (LocalConfig Λ Φ)}
    (hμ : IsConsistentFinsetFamily μ) :
    IsConsistentBallFamily G hConn x₀ (fun n ↦ μ (cayleyBall G hConn x₀ n)) :=
  fun _ _ hij ↦ hμ (cayleyBall_mono hij.le)

/-- For any global measure `P` on `ConfigSpace enum Φ`, its finite-volume marginals form a
consistent family. -/
theorem isConsistentFinsetFamily_projectConfig {enum : ℕ ≃ V}
    (P : MeasureTheory.Measure (ConfigSpace enum Φ)) :
    IsConsistentFinsetFamily (fun Λ : Finset V ↦ projectConfig Λ P) :=
  fun _ _ h ↦ projectLocal_projectConfig h P

end CylindersProjectionsAndConsistency

/-! ### 4. Kolmogorov's extension theorem on complete separable metric spaces -/

section KolmogorovExtension

private lemma eq_of_isProbabilityMeasure_of_subsingleton {α : Type*} [MeasurableSpace α]
    [Subsingleton α] (x₀ : α) (μ ν : MeasureTheory.Measure α)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] :
    μ = ν := by
  ext S _
  by_cases hx : x₀ ∈ S
  · have hS : S = Set.univ := Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x x₀ ▸ hx
    rw [hS, MeasureTheory.measure_univ, MeasureTheory.measure_univ]
  · have hS : S = ∅ := Set.eq_empty_of_forall_notMem fun x hmem ↦
      hx (Subsingleton.elim x₀ x ▸ hmem)
    rw [hS, MeasureTheory.measure_empty, MeasureTheory.measure_empty]

/-- **Kolmogorov Extension Theorem**: for an arbitrary index type `T` and a family `Ω : T → Type*`
of complete separable Borel metric spaces, any consistent family of Borel probability measures
`P v hv` indexed by nonempty finite subsets `v : Finset T` extends to a unique probability measure
`μ` on the product space `∀ t, Ω t` whose marginals recover `P v hv` for all nonempty `v`. -/
theorem kolmogorov_extension_complete_separable {T : Type*} {Ω : T → Type*}
    [∀ t, MetricSpace (Ω t)] [∀ t, CompleteSpace (Ω t)]
    [∀ t, TopologicalSpace.SeparableSpace (Ω t)]
    [∀ t, MeasurableSpace (Ω t)] [∀ t, BorelSpace (Ω t)]
    (P : ∀ (v : Finset T), v.Nonempty → MeasureTheory.Measure (∀ t : v, Ω t))
    [∀ (v : Finset T) (hv : v.Nonempty), MeasureTheory.IsProbabilityMeasure (P v hv)]
    (hP : ∀ ⦃u v : Finset T⦄ (hu : u.Nonempty) (hv : v.Nonempty) (huv : u ⊆ v),
      (P v hv).map (Finset.restrict₂ huv) = P u hu) :
    ∃! μ : MeasureTheory.Measure (∀ t, Ω t),
      MeasureTheory.IsProbabilityMeasure μ ∧
      ∀ (v : Finset T) (hv : v.Nonempty), μ.map v.restrict = P v hv := by
  classical
  let emptyPt : ∀ (J : Finset T), ¬ J.Nonempty → (∀ j : J, Ω j) :=
    fun J hJ j ↦ (hJ ⟨j.1, j.2⟩).elim
  let Pfull : ∀ J : Finset T, MeasureTheory.Measure (∀ j : J, Ω j) :=
    fun J ↦ if hJ : J.Nonempty then P J hJ else MeasureTheory.Measure.dirac (emptyPt J hJ)
  have _ : ∀ J : Finset T, MeasureTheory.IsProbabilityMeasure (Pfull J) := fun J ↦ by
    dsimp only [Pfull]
    split_ifs with hJ <;> infer_instance
  have hPfull : MeasureTheory.IsProjectiveMeasureFamily Pfull := by
    intro I J hJI
    by_cases hJ : J.Nonempty
    · have hI : I.Nonempty := hJ.mono hJI
      have hPJ : Pfull J = P J hJ := dite_eq_left hJ
      have hPI : Pfull I = P I hI := dite_eq_left hI
      rw [hPJ, hPI]
      exact (hP hJ hI hJI).symm
    · have _ : Subsingleton (∀ j : J, Ω j) := ⟨fun f g ↦ funext fun j ↦ (hJ ⟨j.1, j.2⟩).elim⟩
      exact eq_of_isProbabilityMeasure_of_subsingleton (emptyPt J hJ)
        (Pfull J) ((Pfull I).map (Finset.restrict₂ hJI))
  obtain ⟨μ, hμ_lim, hμ_uniq⟩ := MeasureTheory.existsUnique_isProjectiveLimit Pfull hPfull
  refine ⟨μ, ⟨hμ_lim.isProbabilityMeasure, fun v hv ↦ ?_⟩, fun ν ⟨hν_prob, hν_map⟩ ↦ hμ_uniq ν ?_⟩
  · exact (hμ_lim v).trans (dite_eq_left hv)
  · intro J
    by_cases hJ : J.Nonempty
    · exact (hν_map J hJ).trans (dite_eq_left hJ).symm
    · have _ : Subsingleton (∀ j : J, Ω j) := ⟨fun f g ↦ funext fun j ↦ (hJ ⟨j.1, j.2⟩).elim⟩
      exact eq_of_isProbabilityMeasure_of_subsingleton (emptyPt J hJ) (ν.map J.restrict) (Pfull J)

end KolmogorovExtension

/-! ### 5. Analogue of Kolmogorov's extension theorem on Cayley trees -/

section CayleyTreeProbabilityExtension

variable {V : Type*}

/-- The family `ballThinCylinders G hConn x₀ enum Φ` of thin cylinders supported on closed balls
$V_n$ forms a $\pi$-system: if $\bar{\sigma}_{V_m} \cap \bar{\tau}_{V_n} \ne \emptyset$, their
intersection equals the cylinder of larger radius. -/
theorem isPiSystem_ballThinCylinders (G : SimpleGraph V) [G.LocallyFinite] (hConn : G.Connected)
    (x₀ : V) (enum : ℕ ≃ V) (Φ : Type*) :
    IsPiSystem (ballThinCylinders G hConn x₀ enum Φ) := by
  rintro _ ⟨m, σm, rfl⟩ _ ⟨n, τn, rfl⟩ ⟨ω, hωm, hωn⟩
  rcases le_total m n with hmn | hnm
  · have hsub :
        thinFinsetCylinder enum (cayleyBall G hConn x₀ n) τn ⊆
          thinFinsetCylinder enum (cayleyBall G hConn x₀ m) σm := by
      intro η hη
      rw [mem_thinFinsetCylinder_iff] at hωm hωn hη ⊢
      intro x
      have hx_n : x.1 ∈ cayleyBall G hConn x₀ n := cayleyBall_mono hmn x.2
      calc
        η x.1 = τn ⟨x.1, hx_n⟩ := hη ⟨x.1, hx_n⟩
        _ = ω x.1 := (hωn ⟨x.1, hx_n⟩).symm
        _ = σm x := hωm x
    rw [Set.inter_eq_self_of_subset_right hsub]
    exact ⟨n, τn, rfl⟩
  · have hsub :
        thinFinsetCylinder enum (cayleyBall G hConn x₀ m) σm ⊆
          thinFinsetCylinder enum (cayleyBall G hConn x₀ n) τn := by
      intro η hη
      rw [mem_thinFinsetCylinder_iff] at hωm hωn hη ⊢
      intro x
      have hx_m : x.1 ∈ cayleyBall G hConn x₀ m := cayleyBall_mono hnm x.2
      calc
        η x.1 = σm ⟨x.1, hx_m⟩ := hη ⟨x.1, hx_m⟩
        _ = ω x.1 := (hωm ⟨x.1, hx_m⟩).symm
        _ = τn x := hωn x
    rw [Set.inter_eq_self_of_subset_left hsub]
    exact ⟨m, σm, rfl⟩

/-- Two finite Borel measures on `ConfigSpace enum Φ` (for countable `Φ`) are equal as soon as
their projections onto all closed balls $V_n$ agree. -/
theorem ext_of_projectConfig_cayleyBall_eq (G : SimpleGraph V) [G.LocallyFinite]
    (hConn : G.Connected) (x₀ : V) (enum : ℕ ≃ V) {Φ : Type*} [Countable Φ]
    {P₁ P₂ : MeasureTheory.Measure (ConfigSpace enum Φ)} [MeasureTheory.IsFiniteMeasure P₁]
    (h_eq : ∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ n) P₁ =
      projectConfig (cayleyBall G hConn x₀ n) P₂) :
    P₁ = P₂ := by
  have huniv : P₁ Set.univ = P₂ Set.univ := by
    have h0 := congrArg (fun ν ↦ ν Set.univ) (h_eq 0)
    simpa only [projectConfig_apply, finsetCylinder_univ] using h0
  refine MeasureTheory.ext_of_generate_finite (ballThinCylinders G hConn x₀ enum Φ)
    (borel_eq_generateFrom_ballThinCylinders G hConn x₀ enum Φ)
    (isPiSystem_ballThinCylinders G hConn x₀ enum Φ) ?_ huniv
  rintro _ ⟨n, τ, rfl⟩
  simpa only [projectConfig_apply_singleton] using congrArg (fun ν ↦ ν {τ}) (h_eq n)

private noncomputable def localHomeomorphDiscretePi (J : Finset V) (Φ : Type*) :
    LocalConfig J Φ ≃ₜ (∀ _ : J, DiscreteSpin Φ) where
  toFun σ x := DiscreteSpin.ofSpin (σ x)
  invFun τ := LocalConfig.ofFn J fun x ↦ DiscreteSpin.toSpin (τ x)
  left_inv σ := by ext x; rfl
  right_inv τ := by funext x; rfl
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

private noncomputable def localMeasurableEquivDiscretePi (J : Finset V) (Φ : Type*)
    [Countable Φ] :
    LocalConfig J Φ ≃ᵐ (∀ _ : J, DiscreteSpin Φ) :=
  (localHomeomorphDiscretePi J Φ).toMeasurableEquiv

/-- Canonical extension of a ball-consistent family $\{\mu_n\}_{n \ge 0}$ to a consistent family
indexed by all finite subsets $\Lambda \subseteq V$. -/
noncomputable def finsetFamilyOfBallFamily (G : SimpleGraph V) [G.LocallyFinite]
    (hConn : G.Connected) (x₀ : V) {Φ : Type*}
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ))
    (Λ : Finset V) :
    MeasureTheory.Measure (LocalConfig Λ Φ) :=
  projectLocal
    (fun _ hx ↦ mem_cayleyBall_iff.mpr (Finset.le_sup (f := fun y ↦ G.dist y x₀) hx))
    (μ (Λ.sup fun y ↦ G.dist y x₀))

/-- Definitional unfolding of `finsetFamilyOfBallFamily`. -/
theorem finsetFamilyOfBallFamily_def (G : SimpleGraph V) [G.LocallyFinite]
    (hConn : G.Connected) (x₀ : V) {Φ : Type*}
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ))
    (Λ : Finset V) :
    finsetFamilyOfBallFamily G hConn x₀ μ Λ =
      projectLocal
        (fun _ hx ↦ mem_cayleyBall_iff.mpr (Finset.le_sup (f := fun y ↦ G.dist y x₀) hx))
        (μ (Λ.sup fun y ↦ G.dist y x₀)) := rfl

/-- For any ball $V_n$ containing $\Lambda$, projecting $\mu_n$ onto $\Lambda$ agrees with
`finsetFamilyOfBallFamily`. -/
theorem finsetFamilyOfBallFamily_eq_projectLocal (G : SimpleGraph V) [G.LocallyFinite]
    (hConn : G.Connected) (x₀ : V) {Φ : Type*}
    {μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ)}
    (hcompat : IsConsistentBallFamily G hConn x₀ μ)
    {Λ : Finset V} {n : ℕ} (hΛ : Λ ⊆ cayleyBall G hConn x₀ n) :
    finsetFamilyOfBallFamily G hConn x₀ μ Λ = projectLocal hΛ (μ n) := by
  have hle := (isConsistentBallFamily_iff_le G hConn x₀ μ).mp hcompat
  let n₀ : ℕ := Λ.sup fun y ↦ G.dist y x₀
  have hΛ₀ : Λ ⊆ cayleyBall G hConn x₀ n₀ :=
    fun _ hx ↦ mem_cayleyBall_iff.mpr (Finset.le_sup (f := fun y ↦ G.dist y x₀) hx)
  change projectLocal hΛ₀ (μ n₀) = projectLocal hΛ (μ n)
  rw [← hle (le_max_left n₀ n), ← hle (le_max_right n₀ n), projectLocal_trans, projectLocal_trans]

/-- On closed balls $V_n$, `finsetFamilyOfBallFamily` recovers $\mu_n$. -/
theorem finsetFamilyOfBallFamily_cayleyBall (G : SimpleGraph V) [G.LocallyFinite]
    (hConn : G.Connected) (x₀ : V) {Φ : Type*}
    {μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ)}
    (hcompat : IsConsistentBallFamily G hConn x₀ μ) (n : ℕ) :
    finsetFamilyOfBallFamily G hConn x₀ μ (cayleyBall G hConn x₀ n) = μ n := by
  rw [finsetFamilyOfBallFamily_eq_projectLocal G hConn x₀ hcompat
    (Finset.Subset.refl (cayleyBall G hConn x₀ n)), projectLocal_refl]

/-- `finsetFamilyOfBallFamily` is a consistent finite-subset measure family whenever `μ` is
ball-consistent. -/
theorem isConsistentFinsetFamily_finsetFamilyOfBallFamily (G : SimpleGraph V) [G.LocallyFinite]
    (hConn : G.Connected) (x₀ : V) {Φ : Type*}
    {μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ)}
    (hcompat : IsConsistentBallFamily G hConn x₀ μ) :
    IsConsistentFinsetFamily (finsetFamilyOfBallFamily G hConn x₀ μ) := by
  intro Λ Δ hΛΔ
  obtain ⟨n, hΔn⟩ := exists_cayleyBall_superset G hConn x₀ Δ
  rw [finsetFamilyOfBallFamily_eq_projectLocal G hConn x₀ hcompat hΔn,
    finsetFamilyOfBallFamily_eq_projectLocal G hConn x₀ hcompat (hΛΔ.trans hΔn),
    projectLocal_trans]

instance instIsFiniteMeasureFinsetFamilyOfBallFamily (G : SimpleGraph V) [G.LocallyFinite]
    (hConn : G.Connected) (x₀ : V) {Φ : Type*}
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ))
    [∀ n, MeasureTheory.IsFiniteMeasure (μ n)] (Λ : Finset V) :
    MeasureTheory.IsFiniteMeasure (finsetFamilyOfBallFamily G hConn x₀ μ Λ) := by
  rw [finsetFamilyOfBallFamily_def]
  infer_instance

instance instIsProbabilityMeasureFinsetFamilyOfBallFamily (G : SimpleGraph V) [G.LocallyFinite]
    (hConn : G.Connected) (x₀ : V) {Φ : Type*}
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ))
    [∀ n, MeasureTheory.IsProbabilityMeasure (μ n)] (Λ : Finset V) :
    MeasureTheory.IsProbabilityMeasure (finsetFamilyOfBallFamily G hConn x₀ μ Λ) := by
  rw [finsetFamilyOfBallFamily_def]
  infer_instance

/-- **Kolmogorov extension for `IsConsistentFinsetFamily`**: any consistent family
$\{\mu_\Lambda\}_{\Lambda \in \mathcal{N}}$ of finite-volume probability measures over a countable
spin alphabet `Φ` extends to a unique probability measure `P` on `ConfigSpace enum Φ` satisfying
$\pi_\Lambda(P) = \mu_\Lambda$ for all $\Lambda \in \mathcal{N}$. -/
theorem existsUnique_probabilityMeasure_of_isConsistentFinsetFamily
    (enum : ℕ ≃ V) {Φ : Type*} [Countable Φ]
    (μ : ∀ Λ : Finset V, MeasureTheory.Measure (LocalConfig Λ Φ))
    [∀ Λ, MeasureTheory.IsProbabilityMeasure (μ Λ)]
    (hcons : IsConsistentFinsetFamily μ) :
    ∃! P : MeasureTheory.Measure (ConfigSpace enum Φ),
      MeasureTheory.IsProbabilityMeasure P ∧
      ∀ Λ : Finset V, projectConfig Λ P = μ Λ := by
  let Ppi : ∀ J : Finset V, MeasureTheory.Measure (∀ _ : J, DiscreteSpin Φ) :=
    fun J ↦ (μ J).map (localMeasurableEquivDiscretePi J Φ)
  have _ : ∀ J : Finset V, MeasureTheory.IsProbabilityMeasure (Ppi J) := fun _ ↦ inferInstance
  have hPpi :
      MeasureTheory.IsProjectiveMeasureFamily (α := fun _ : V ↦ DiscreteSpin Φ) Ppi := by
    intro I J hJI
    dsimp only [Ppi]
    rw [← hcons hJI, projectLocal_def,
      MeasureTheory.Measure.map_map (localMeasurableEquivDiscretePi J Φ).measurable
        (measurable_subfinsetRestrict hJI),
      MeasureTheory.Measure.map_map
        (Finset.measurable_restrict₂ (X := fun _ : V ↦ DiscreteSpin Φ) hJI)
        (localMeasurableEquivDiscretePi I Φ).measurable]
    congr 1
  let Q : MeasureTheory.Measure (∀ _ : V, DiscreteSpin Φ) :=
    MeasureTheory.projectiveLimitExtension (α := fun _ : V ↦ DiscreteSpin Φ) Ppi hPpi
  let P : MeasureTheory.Measure (ConfigSpace enum Φ) :=
    Q.map (configMeasurableEquivPi enum Φ).symm
  have hP_prob : MeasureTheory.IsProbabilityMeasure P := inferInstance
  have hP_proj : ∀ Λ : Finset V, projectConfig Λ P = μ Λ := fun Λ ↦ by
    have hcomp1 :
        (ConfigSpace.restrictFinset (enum := enum) (Φ := Φ) Λ) ∘
          (configMeasurableEquivPi enum Φ).symm =
          (localMeasurableEquivDiscretePi Λ Φ).symm ∘ Λ.restrict := by
      funext τ; ext x; rfl
    calc
      projectConfig Λ P =
          (Q.map (configMeasurableEquivPi enum Φ).symm).map (ConfigSpace.restrictFinset Λ) := rfl
      _ = Q.map ((ConfigSpace.restrictFinset Λ) ∘ (configMeasurableEquivPi enum Φ).symm) :=
        MeasureTheory.Measure.map_map (measurable_restrictFinset enum Λ)
          (configMeasurableEquivPi enum Φ).symm.measurable
      _ = Q.map ((localMeasurableEquivDiscretePi Λ Φ).symm ∘ Λ.restrict) := by rw [hcomp1]
      _ = (Q.map Λ.restrict).map (localMeasurableEquivDiscretePi Λ Φ).symm :=
        (MeasureTheory.Measure.map_map (localMeasurableEquivDiscretePi Λ Φ).symm.measurable
          (Finset.measurable_restrict Λ)).symm
      _ = (Ppi Λ).map (localMeasurableEquivDiscretePi Λ Φ).symm := by
        rw [MeasureTheory.map_restrict_projectiveLimit
          (α := fun _ : V ↦ DiscreteSpin Φ) Ppi hPpi Λ]
      _ = μ Λ := by
        dsimp only [Ppi]
        rw [MeasureTheory.Measure.map_map (localMeasurableEquivDiscretePi Λ Φ).symm.measurable
          (localMeasurableEquivDiscretePi Λ Φ).measurable]
        have hid :
            (localMeasurableEquivDiscretePi Λ Φ).symm ∘ (localMeasurableEquivDiscretePi Λ Φ) =
              id := by
          funext σ; exact (localMeasurableEquivDiscretePi Λ Φ).symm_apply_apply σ
        rw [hid, MeasureTheory.Measure.map_id]
  refine ⟨P, ⟨hP_prob, hP_proj⟩, fun P' ⟨_, hP'_proj⟩ ↦ ?_⟩
  let Q' : MeasureTheory.Measure (∀ _ : V, DiscreteSpin Φ) :=
    P'.map (configMeasurableEquivPi enum Φ)
  have hQ'_lim :
      MeasureTheory.IsProjectiveLimit (α := fun _ : V ↦ DiscreteSpin Φ) Q' Ppi := fun J ↦ by
    have hcomp2 :
        J.restrict ∘ (configMeasurableEquivPi enum Φ) =
          (localMeasurableEquivDiscretePi J Φ) ∘ (ConfigSpace.restrictFinset J) := by
      funext σ; funext x; rfl
    calc
      Q'.map J.restrict = P'.map (J.restrict ∘ configMeasurableEquivPi enum Φ) :=
        MeasureTheory.Measure.map_map (Finset.measurable_restrict J)
          (configMeasurableEquivPi enum Φ).measurable
      _ = P'.map (localMeasurableEquivDiscretePi J Φ ∘ ConfigSpace.restrictFinset J) := by
        rw [hcomp2]
      _ = (projectConfig J P').map (localMeasurableEquivDiscretePi J Φ) :=
        (MeasureTheory.Measure.map_map (localMeasurableEquivDiscretePi J Φ).measurable
          (measurable_restrictFinset enum J)).symm
      _ = Ppi J := by rw [hP'_proj J]
  have hQ'_eq : Q' = Q :=
    MeasureTheory.projectiveLimit_eq_of_isProjectiveLimit
      (α := fun _ : V ↦ DiscreteSpin Φ) hPpi hQ'_lim
  calc
    P' = Q'.map (configMeasurableEquivPi enum Φ).symm := by
      dsimp only [Q']
      rw [MeasureTheory.Measure.map_map (configMeasurableEquivPi enum Φ).symm.measurable
        (configMeasurableEquivPi enum Φ).measurable]
      have hid :
          (configMeasurableEquivPi enum Φ).symm ∘ (configMeasurableEquivPi enum Φ) = id := by
        funext σ; exact (configMeasurableEquivPi enum Φ).symm_apply_apply σ
      rw [hid, MeasureTheory.Measure.map_id]
    _ = P := by rw [hQ'_eq]

/-- **Analogue of Kolmogorov's Extension Theorem (ball-consistent unconditional uniqueness form)**:
given probability measures $\mu_n$ on $\Omega_{V_n}$ ($n \in \mathbb{N}_0$) satisfying
$\pi_{V_i}(\mu_j) = \mu_i$ for all $i < j$, there is a unique Borel measure `P` on
`ConfigSpace enum Φ` such that $\pi_{V_n}(P) = \mu_n$ for all $n \in \mathbb{N}_0$. -/
theorem existsUnique_measure_of_ballConsistent_prob
    (G : SimpleGraph V) [G.LocallyFinite] (hConn : G.Connected)
    (x₀ : V) (enum : ℕ ≃ V) {Φ : Type*} [Countable Φ]
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ))
    [∀ n, MeasureTheory.IsProbabilityMeasure (μ n)]
    (hcompat : IsConsistentBallFamily G hConn x₀ μ) :
    ∃! P : MeasureTheory.Measure (ConfigSpace enum Φ),
      ∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ n) P = μ n := by
  obtain ⟨P, ⟨_, hP_all⟩, _⟩ :=
    existsUnique_probabilityMeasure_of_isConsistentFinsetFamily enum
      (finsetFamilyOfBallFamily G hConn x₀ μ)
      (isConsistentFinsetFamily_finsetFamilyOfBallFamily G hConn x₀ hcompat)
  have hP_ball : ∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ n) P = μ n := fun n ↦
    (hP_all (cayleyBall G hConn x₀ n)).trans
      (finsetFamilyOfBallFamily_cayleyBall G hConn x₀ hcompat n)
  refine ⟨P, hP_ball, fun P' hP'_ball ↦ ?_⟩
  have hP'_univ : P' Set.univ = 1 := by
    calc
      P' Set.univ =
          projectConfig (cayleyBall G hConn x₀ 0) P' Set.univ := by
        rw [projectConfig_apply, finsetCylinder_univ]
      _ = μ 0 Set.univ := by rw [hP'_ball 0]
      _ = 1 := MeasureTheory.measure_univ
  have _ : MeasureTheory.IsProbabilityMeasure P' := ⟨hP'_univ⟩
  exact ext_of_projectConfig_cayleyBall_eq G hConn x₀ enum fun n ↦
    (hP'_ball n).trans (hP_ball n).symm

/-- **Analogue of Kolmogorov's Extension Theorem (ball-consistent probability form)**:
for any connected locally finite graph `G` (in particular, any Cayley tree) and countable spin
space `Φ`, any ball-consistent sequence $\{\mu_n\}_{n \ge 0}$ of probability measures on
$\Omega_{V_n}$ extends to a unique probability measure `P` on `ConfigSpace enum Φ` satisfying
$\pi_{V_n}(P) = \mu_n$ for all $n \in \mathbb{N}_0$. -/
theorem existsUnique_probabilityMeasure_of_ballConsistent
    (G : SimpleGraph V) [G.LocallyFinite] (hConn : G.Connected)
    (x₀ : V) (enum : ℕ ≃ V) {Φ : Type*} [Countable Φ]
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hConn x₀ n) Φ))
    [∀ n, MeasureTheory.IsProbabilityMeasure (μ n)]
    (hcompat : IsConsistentBallFamily G hConn x₀ μ) :
    ∃! P : MeasureTheory.Measure (ConfigSpace enum Φ),
      MeasureTheory.IsProbabilityMeasure P ∧
      ∀ n : ℕ, projectConfig (cayleyBall G hConn x₀ n) P = μ n := by
  obtain ⟨P, hP_ball, hP_uniq⟩ :=
    existsUnique_measure_of_ballConsistent_prob G hConn x₀ enum μ hcompat
  have hP_prob : MeasureTheory.IsProbabilityMeasure P := ⟨by
    calc
      P Set.univ = projectConfig (cayleyBall G hConn x₀ 0) P Set.univ := by
        rw [projectConfig_apply, finsetCylinder_univ]
      _ = μ 0 Set.univ := by rw [hP_ball 0]
      _ = 1 := MeasureTheory.measure_univ⟩
  exact ⟨P, ⟨hP_prob, hP_ball⟩, fun P' ⟨_, hP'_ball⟩ ↦ hP_uniq P' hP'_ball⟩

/-- Tree specialization of `existsUnique_probabilityMeasure_of_ballConsistent` for any locally
finite combinatorial tree `G`. -/
theorem existsUnique_probabilityMeasure_of_ballConsistent_isTree
    (G : SimpleGraph V) [G.LocallyFinite] (hTree : G.IsTree)
    (x₀ : V) (enum : ℕ ≃ V) {Φ : Type*} [Countable Φ]
    (μ : ∀ n : ℕ, MeasureTheory.Measure (LocalConfig (cayleyBall G hTree.connected x₀ n) Φ))
    [∀ n, MeasureTheory.IsProbabilityMeasure (μ n)]
    (hcompat : IsConsistentBallFamily G hTree.connected x₀ μ) :
    ∃! P : MeasureTheory.Measure (ConfigSpace enum Φ),
      MeasureTheory.IsProbabilityMeasure P ∧
      ∀ n : ℕ, projectConfig (cayleyBall G hTree.connected x₀ n) P = μ n :=
  existsUnique_probabilityMeasure_of_ballConsistent G hTree.connected x₀ enum μ hcompat

/-- **Analogue of Kolmogorov's Extension Theorem ($\mathcal{N}$-indexed form)**:
if $\{\mu_\Lambda\}_{\Lambda \in \mathcal{N}}$ is a family of probability measures satisfying
$\pi_\Lambda(\mu_{V_n}) = \mu_\Lambda$ whenever $\Lambda \subseteq V_n$, then there is a unique
probability measure `P` on `ConfigSpace enum Φ` such that $\pi_\Lambda(P) = \mu_\Lambda$ for every
finite subset $\Lambda \subseteq V$. -/
theorem existsUnique_probabilityMeasure_of_finsetConsistent
    (G : SimpleGraph V) [G.LocallyFinite] (hConn : G.Connected)
    (x₀ : V) (enum : ℕ ≃ V) {Φ : Type*} [Countable Φ]
    (μ : ∀ Λ : Finset V, MeasureTheory.Measure (LocalConfig Λ Φ))
    [∀ Λ, MeasureTheory.IsProbabilityMeasure (μ Λ)]
    (hball : ∀ (Λ : Finset V) (n : ℕ) (h : Λ ⊆ cayleyBall G hConn x₀ n),
      projectLocal h (μ (cayleyBall G hConn x₀ n)) = μ Λ) :
    ∃! P : MeasureTheory.Measure (ConfigSpace enum Φ),
      MeasureTheory.IsProbabilityMeasure P ∧
      ∀ Λ : Finset V, projectConfig Λ P = μ Λ := by
  have hcompat : IsConsistentBallFamily G hConn x₀ (fun n ↦ μ (cayleyBall G hConn x₀ n)) :=
    fun i j hij ↦ hball (cayleyBall G hConn x₀ i) j (cayleyBall_mono hij.le)
  obtain ⟨P, ⟨hP_prob, hP_balls⟩, hP_uniq⟩ :=
    existsUnique_probabilityMeasure_of_ballConsistent G hConn x₀ enum
      (fun n ↦ μ (cayleyBall G hConn x₀ n)) hcompat
  refine ⟨P, ⟨hP_prob, fun Λ ↦ ?_⟩, fun P' ⟨hP'_prob, hP'_all⟩ ↦
    hP_uniq P' ⟨hP'_prob, fun n ↦ hP'_all (cayleyBall G hConn x₀ n)⟩⟩
  obtain ⟨n, hn⟩ := exists_cayleyBall_superset G hConn x₀ Λ
  rw [← projectLocal_projectConfig hn P, hP_balls n, hball Λ n hn]

/-- Non-degenerate instantiation on the canonical order-$k$ Cayley tree `cayleyTreeGraph k`
($k \ge 1$) with binary spins `Fin 2`: there exists a vertex numeration `enum` and an independent
fair-coin Bernoulli family assigning probability `1 / 2` to each single-root spin event while
satisfying both `IsConsistentFinsetFamily` and `IsConsistentBallFamily`. -/
theorem exists_nontrivial_consistent_family_cayleyTree {k : ℕ} (hk : 1 ≤ k) :
    let hConn := connected_cayleyTreeGraph k
    ∃ (enum : ℕ ≃ CayleyTreeVertex k)
      (μ : ∀ Λ : Finset (CayleyTreeVertex k),
        MeasureTheory.Measure (LocalConfig Λ (Fin 2))),
      (∀ Λ, MeasureTheory.IsProbabilityMeasure (μ Λ)) ∧
      IsConsistentFinsetFamily μ ∧
      IsConsistentBallFamily (cayleyTreeGraph k) hConn 1
        (fun n ↦ μ (cayleyBall (cayleyTreeGraph k) hConn 1 n)) ∧
      (∃ P : MeasureTheory.Measure (ConfigSpace enum (Fin 2)),
        MeasureTheory.IsProbabilityMeasure P ∧
        (∀ Λ, projectConfig Λ P = μ Λ) ∧
        P (singleCoordCylinder enum (enum.symm 1) 0) = (2 : ℝ≥0∞)⁻¹) := by
  intro hConn
  obtain ⟨enum⟩ := nonempty_equiv_nat_cayleyTreeVertex hk
  let s0 : DiscreteSpin (Fin 2) := DiscreteSpin.ofSpin 0
  let s1 : DiscreteSpin (Fin 2) := DiscreteSpin.ofSpin 1
  let coin : MeasureTheory.Measure (DiscreteSpin (Fin 2)) :=
    (2 : ℝ≥0∞)⁻¹ • (MeasureTheory.Measure.dirac s0 + MeasureTheory.Measure.dirac s1)
  have hcoin_univ : coin Set.univ = 1 := by
    simp only [coin, FunLike.coe_smul, FunLike.coe_add,
      Pi.smul_apply, Pi.add_apply, MeasureTheory.measure_univ, smul_eq_mul]
    have h11 : (1 : ℝ≥0∞) + 1 = 2 := by norm_num
    rw [h11, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have _ : MeasureTheory.IsProbabilityMeasure coin := ⟨hcoin_univ⟩
  let Q : MeasureTheory.Measure (∀ _ : CayleyTreeVertex k, DiscreteSpin (Fin 2)) :=
    MeasureTheory.Measure.infinitePi fun _ ↦ coin
  let P : MeasureTheory.Measure (ConfigSpace enum (Fin 2)) :=
    Q.map (configMeasurableEquivPi enum (Fin 2)).symm
  have hP_prob : MeasureTheory.IsProbabilityMeasure P := inferInstance
  let μ : ∀ Λ : Finset (CayleyTreeVertex k), MeasureTheory.Measure (LocalConfig Λ (Fin 2)) :=
    fun Λ ↦ projectConfig Λ P
  refine ⟨enum, μ, fun Λ ↦ inferInstance, isConsistentFinsetFamily_projectConfig P,
    (isConsistentFinsetFamily_projectConfig P).ballFamily, P, hP_prob, fun _ ↦ rfl, ?_⟩
  have hpre :
      (configMeasurableEquivPi enum (Fin 2)).symm ⁻¹'
        singleCoordCylinder enum (enum.symm (1 : CayleyTreeVertex k)) 0 =
        MeasureTheory.cylinder {(1 : CayleyTreeVertex k)}
          {f : ∀ _ : ({(1 : CayleyTreeVertex k)} : Finset (CayleyTreeVertex k)),
            DiscreteSpin (Fin 2) | f ⟨1, Finset.mem_singleton_self 1⟩ = s0} := by
    ext τ
    simp only [Set.mem_preimage, mem_singleCoordCylinder_iff, Equiv.apply_symm_apply,
      configMeasurableEquivPi_symm_apply, MeasureTheory.mem_cylinder, Finset.restrict_def,
      Set.mem_ofPred_eq, s0]
    exact ⟨fun h ↦ by rw [← h, DiscreteSpin.ofSpin_toSpin],
      fun h ↦ by rw [h, DiscreteSpin.toSpin_ofSpin]⟩
  let E1 : Set (∀ _ : ({(1 : CayleyTreeVertex k)} : Finset (CayleyTreeVertex k)),
      DiscreteSpin (Fin 2)) :=
    {f | f ⟨1, Finset.mem_singleton_self 1⟩ = s0}
  have hE1_meas : MeasurableSet E1 :=
    (isOpen_discrete ({s0} : Set (DiscreteSpin (Fin 2)))).measurableSet.preimage
      (measurable_pi_apply _)
  rw [MeasureTheory.Measure.map_apply (configMeasurableEquivPi enum (Fin 2)).symm.measurable
      (measurableSet_singleCoordCylinder _ _ _),
    hpre, (MeasureTheory.Measure.isProjectiveLimit_infinitePi (fun _ ↦ coin)).measure_cylinder
      {(1 : CayleyTreeVertex k)} hE1_meas]
  have hpi_eq :
      E1 = Set.univ.pi fun _ ↦ ({s0} : Set (DiscreteSpin (Fin 2))) := by
    ext f
    simp only [E1, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_singleton_iff,
      forall_true_left, Subtype.forall, Finset.mem_singleton]
    exact ⟨fun h a ha ↦ by subst ha; exact h, fun h ↦ h 1 rfl⟩
  rw [hpi_eq, MeasureTheory.Measure.pi_pi]
  simp only [Finset.univ_unique, Finset.prod_singleton, coin,
    FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    MeasureTheory.Measure.dirac_apply' _ (isOpen_discrete _).measurableSet,
    Set.indicator_of_mem (Set.mem_singleton s0), Pi.one_apply, smul_eq_mul]
  have hs10 : s1 ∉ ({s0} : Set (DiscreteSpin (Fin 2))) := by
    intro hmem
    have h01 : (1 : Fin 2) = 0 := congrArg DiscreteSpin.toSpin (Set.mem_singleton_iff.mp hmem)
    exact absurd h01 (by decide)
  rw [Set.indicator_of_notMem hs10, add_zero, mul_one]

/-- Concrete counterexample on the order-$2$ Cayley tree `cayleyTreeGraph 2` ($k = 2 \ge 1$) with
root `x₀ = 1` and binary spins `Fin 2`: there exists a family $\{\mu_\Lambda\}_{\Lambda \in
\mathcal{N}}$ of probability measures whose ball restrictions $\mu_n = \mu_{V_n}$ satisfy
`IsConsistentBallFamily`, yet no global measure $P$ on `ConfigSpace enum (Fin 2)` satisfies
$\pi_\Lambda(P) = \mu_\Lambda$ for all finite subsets $\Lambda$. -/
theorem not_exists_measure_finset_of_ballConsistent_only
    (enum : ℕ ≃ CayleyTreeVertex 2) :
    let hConn := connected_cayleyTreeGraph 2
    ∃ (μ : ∀ Λ : Finset (CayleyTreeVertex 2),
        MeasureTheory.Measure (LocalConfig Λ (Fin 2))),
      (∀ Λ, MeasureTheory.IsProbabilityMeasure (μ Λ)) ∧
      IsConsistentBallFamily (cayleyTreeGraph 2) hConn 1
        (fun n ↦ μ (cayleyBall (cayleyTreeGraph 2) hConn 1 n)) ∧
      ¬ ∃ P : MeasureTheory.Measure (ConfigSpace enum (Fin 2)),
        ∀ Λ : Finset (CayleyTreeVertex 2), projectConfig Λ P = μ Λ := by
  classical
  intro hConn
  let zeroCfg : ∀ Λ : Finset (CayleyTreeVertex 2), LocalConfig Λ (Fin 2) :=
    fun Λ ↦ LocalConfig.ofFn Λ fun _ ↦ 0
  let oneCfg : ∀ Λ : Finset (CayleyTreeVertex 2), LocalConfig Λ (Fin 2) :=
    fun Λ ↦ LocalConfig.ofFn Λ fun _ ↦ 1
  let μ : ∀ Λ : Finset (CayleyTreeVertex 2), MeasureTheory.Measure (LocalConfig Λ (Fin 2)) :=
    fun Λ ↦ if (1 : CayleyTreeVertex 2) ∈ Λ then MeasureTheory.Measure.dirac (zeroCfg Λ)
            else MeasureTheory.Measure.dirac (oneCfg Λ)
  have hprob : ∀ Λ, MeasureTheory.IsProbabilityMeasure (μ Λ) := fun Λ ↦ by
    dsimp only [μ]
    split_ifs <;> infer_instance
  have hball_eq : ∀ n : ℕ,
      μ (cayleyBall (cayleyTreeGraph 2) hConn 1 n) =
        MeasureTheory.Measure.dirac
          (zeroCfg (cayleyBall (cayleyTreeGraph 2) hConn 1 n)) :=
    fun n ↦ ite_eq_left_iff.mpr fun hnot ↦
      (hnot (center_mem_cayleyBall (cayleyTreeGraph 2) hConn 1 n)).elim
  have hcompat :
      IsConsistentBallFamily (cayleyTreeGraph 2) hConn 1
        (fun n ↦ μ (cayleyBall (cayleyTreeGraph 2) hConn 1 n)) := by
    intro i j hij
    dsimp only
    rw [hball_eq i, hball_eq j, projectLocal_def,
      MeasureTheory.Measure.map_dirac' (measurable_subfinsetRestrict _) _]
    congr 1
  refine ⟨μ, hprob, hcompat, ?_⟩
  rintro ⟨P, hP⟩
  let a₀ : CayleyTreeVertex 2 := Group.involutionGen (0 : Fin 3)
  have ha₀_ne : (1 : CayleyTreeVertex 2) ≠ a₀ := (Group.involutionGen_ne_one (0 : Fin 3)).symm
  let Λ₀ : Finset (CayleyTreeVertex 2) := {a₀}
  let Λ₁ : Finset (CayleyTreeVertex 2) := {1, a₀}
  have hsub : Λ₀ ⊆ Λ₁ := fun x hx ↦ by
    rw [Finset.mem_singleton.mp hx]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self a₀)
  have hμ₀ : μ Λ₀ = MeasureTheory.Measure.dirac (oneCfg Λ₀) :=
    ite_eq_right_iff.mpr fun hmem ↦ (ha₀_ne (Finset.mem_singleton.mp hmem)).elim
  have hμ₁ : μ Λ₁ = MeasureTheory.Measure.dirac (zeroCfg Λ₁) :=
    ite_eq_left_iff.mpr fun hnot ↦ (hnot (Finset.mem_insert_self 1 {a₀})).elim
  have hproj : μ Λ₀ = MeasureTheory.Measure.dirac (zeroCfg Λ₀) := by
    calc
      μ Λ₀ = projectConfig Λ₀ P := (hP Λ₀).symm
      _ = projectLocal hsub (projectConfig Λ₁ P) := (projectLocal_projectConfig hsub P).symm
      _ = projectLocal hsub (μ Λ₁) := by rw [hP Λ₁]
      _ = MeasureTheory.Measure.dirac (LocalConfig.subfinsetRestrict hsub (zeroCfg Λ₁)) := by
        rw [hμ₁, projectLocal_def,
          MeasureTheory.Measure.map_dirac' (measurable_subfinsetRestrict _) _]
      _ = MeasureTheory.Measure.dirac (zeroCfg Λ₀) := by congr 1
  have heval := congrArg (fun ν ↦ ν {zeroCfg Λ₀}) (hμ₀.symm.trans hproj)
  have hne_cfg : oneCfg Λ₀ ≠ zeroCfg Λ₀ := by
    intro heq
    have h10 : (1 : Fin 2) = 0 := by
      simpa [oneCfg, zeroCfg] using congrArg (fun σ : LocalConfig Λ₀ (Fin 2) ↦
        σ ⟨a₀, Finset.mem_singleton_self a₀⟩) heq
    exact absurd h10 (by decide)
  rw [MeasureTheory.Measure.dirac_apply' _ (measurableSet_localConfig _),
    MeasureTheory.Measure.dirac_apply' _ (measurableSet_localConfig _),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne_cfg),
    Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply] at heval
  exact zero_ne_one heval

end CayleyTreeProbabilityExtension

end Papers.arxiv_2305_15443
