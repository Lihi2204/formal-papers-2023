module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Caprio, Teddy Seidenfeld,
   "Constriction for sets of probabilities", arXiv:2301.05655, https://arxiv.org/abs/2301.05655.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2301_05655.Defs
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Generic No-Data Constriction, Topological Criteria, and Halmos' Extension

This module formalizes Section 2.2 (`\label{no_data}`, lines 346–395 and 804–831) of
`main.tex` (`arXiv:2301.05655`) inside
`namespace Papers.arxiv_2301_05655` under standard Lean axioms:

1. **Generic no-data constriction (`\label{generic-no-data}`, Theorem 3)**: `evalReal`,
   `countableConvexCombProbMeasure`, `credalExtremePoints`, extreme-point envelope identities
   `credalLowerProb_eq_sInf_extreme` and `credalUpperProb_eq_sSup_extreme`,
   `extreme_weakOrStrictConstricts`, `extreme_partition_weak_and_strictConstricts`,
   countable and finite strictly positive extreme-point mixtures
   (`strictPositiveCombo_countable_strictConstricts` and `strictPositiveCombo_strictConstricts`),
   and two counterexamples establishing the necessity of event nontriviality
   (`counterexample_genericNoData_empty_univ`) and extreme-point spanning
   (`counterexample_genericNoData_nonCompact`).
2. **Topological constriction criterion (`\label{generic-no-data-cor}`, Theorem 4) and Remark 1**:
   `weakConstrictsPrecise_of_mem_frontier_of_isClosed`,
   `strictConstrictsPrecise_of_mem_interior` (ambient Euclidean topology on `ℝ`),
   `measurableSet_probValues_of_convex`, and the `[0, 1]`-subspace interior counterexample
   `counterexample_subspace_interior_unitInterval`.
3. **Halmos' extension (lines 380–390)**: canonical product measure `halmosCompProd` via
   `MeasureTheory.Measure.compProd` (`(μ : Measure X) ⊗ₘ κ`), section measurability
   `measurable_halmos_section`, probability-measure preservation `isProbabilityMeasure_compProd`,
   Bochner integral evaluations `compProd_real_apply` and `compProd_univ_prod_measurable`,
   inner/outer measure sandwich bounds `compProd_univ_prod_mem_Icc_of_measurable`,
   `compProd_univ_prod_mem_Icc_inner_outer`, and `compProd_const_univ_prod_mem_Icc`,
   countably additive extension bounds `compProd_extension_univ_prod_mem_Icc` and
   `compProd_const_extension_univ_prod_mem_Icc`, and the concrete non-vacuity witness
   `halmos_nonvacuity_witness` on `Unit × Bool`.

## Main declarations

* `Papers.arxiv_2301_05655.evalReal`,
  `Papers.arxiv_2301_05655.evalReal_def`,
  `Papers.arxiv_2301_05655.evalReal_apply`,
  `Papers.arxiv_2301_05655.evalReal_convexCombProbMeasure`,
  `Papers.arxiv_2301_05655.countableConvexCombProbMeasure`,
  `Papers.arxiv_2301_05655.countableConvexCombProbMeasure_real_apply`.
* `Papers.arxiv_2301_05655.credalExtremePoints`,
  `Papers.arxiv_2301_05655.credalExtremePoints_def`,
  `Papers.arxiv_2301_05655.mem_credalExtremePoints_iff`,
  `Papers.arxiv_2301_05655.credalExtremePoints_subset_credalConvexHull`,
  `Papers.arxiv_2301_05655.evalReal_span_of_credalConvexHull_subset`,
  `Papers.arxiv_2301_05655.credalLowerProb_eq_sInf_extreme`,
  `Papers.arxiv_2301_05655.credalUpperProb_eq_sSup_extreme`.
* `Papers.arxiv_2301_05655.extreme_weakOrStrictConstricts`,
  `Papers.arxiv_2301_05655.extreme_partition_weak_and_strictConstricts`,
  `Papers.arxiv_2301_05655.strictPositiveCombo_countable_strictConstricts`,
  `Papers.arxiv_2301_05655.strictPositiveCombo_strictConstricts`,
  `Papers.arxiv_2301_05655.counterexample_genericNoData_empty_univ`,
  `Papers.arxiv_2301_05655.counterexample_genericNoData_nonCompact`.
* `Papers.arxiv_2301_05655.weakConstrictsPrecise_of_mem_frontier_of_isClosed`,
  `Papers.arxiv_2301_05655.strictConstrictsPrecise_of_mem_interior`,
  `Papers.arxiv_2301_05655.measurableSet_probValues_of_convex`,
  `Papers.arxiv_2301_05655.counterexample_subspace_interior_unitInterval`.
* `Papers.arxiv_2301_05655.halmosCompProd`,
  `Papers.arxiv_2301_05655.halmosCompProd_def`,
  `Papers.arxiv_2301_05655.measurable_halmos_section`,
  `Papers.arxiv_2301_05655.isProbabilityMeasure_compProd`,
  `Papers.arxiv_2301_05655.compProd_real_apply`,
  `Papers.arxiv_2301_05655.compProd_univ_prod_measurable`,
  `Papers.arxiv_2301_05655.compProd_univ_prod_mem_Icc_of_measurable`,
  `Papers.arxiv_2301_05655.compProd_univ_prod_mem_Icc_inner_outer`,
  `Papers.arxiv_2301_05655.compProd_const_univ_prod_mem_Icc`,
  `Papers.arxiv_2301_05655.compProd_extension_univ_prod_mem_Icc`,
  `Papers.arxiv_2301_05655.compProd_const_extension_univ_prod_mem_Icc`,
  `Papers.arxiv_2301_05655.halmos_nonvacuity_witness`.

## Source correspondence

Corresponds to Section 2.2 (`\label{no_data}`, lines 346–395) and Section 6 (lines 804–831) of
`main.tex` (`arXiv:2301.05655`):

* Theorem 3 (`\label{generic-no-data}`, lines 349–362 and 804–825):
  `credalLowerProb_eq_sInf_extreme`, `credalUpperProb_eq_sSup_extreme`,
  `extreme_weakOrStrictConstricts`, `extreme_partition_weak_and_strictConstricts`,
  `strictPositiveCombo_countable_strictConstricts`, `strictPositiveCombo_strictConstricts`.
* Theorem 4 (`\label{generic-no-data-cor}`, lines 366–372 and 827–831):
  `weakConstrictsPrecise_of_mem_frontier_of_isClosed`,
  `strictConstrictsPrecise_of_mem_interior`.
* Remark 1 (`\label{rem_topology}`, lines 374–378): `measurableSet_probValues_of_convex`.
* Halmos' extension (lines 380–390): `halmosCompProd`, `measurable_halmos_section`,
  `isProbabilityMeasure_compProd`, `compProd_real_apply`, `compProd_univ_prod_measurable`,
  `compProd_univ_prod_mem_Icc_of_measurable`, `compProd_univ_prod_mem_Icc_inner_outer`,
  `compProd_const_univ_prod_mem_Icc`, `compProd_extension_univ_prod_mem_Icc`,
  `compProd_const_extension_univ_prod_mem_Icc`, `halmos_nonvacuity_witness`.

## Formalization Notes

* Theorem 3 (`\label{generic-no-data}`, lines 358–361 and 810–824): strict constriction of an
  event `A` by a strictly positive mixture of extreme points requires
  `credalLowerProb 𝓟 A < credalUpperProb 𝓟 A` (`counterexample_genericNoData_empty_univ`
  exhibits failure at `∅` and `Set.univ`), and the extreme-point envelope representation requires
  `credalExtremePoints 𝓟` to span `credalConvexHull 𝓟`
  (`counterexample_genericNoData_nonCompact` exhibits a non-compact convex `𝓟` on `Fin 3` with
  nonempty `credalExtremePoints 𝓟 = {dirac 0}` where `credalLowerProb 𝓟 {0} = 0 ≠ 1`).
* Theorem 4 (`\label{generic-no-data-cor}`, lines 367–371): boundary and interior must be taken
  in the ambient Euclidean topology on `ℝ` rather than the `[0, 1]` subspace topology
  (`counterexample_subspace_interior_unitInterval` shows `0` lies in the `[0, 1]`-subspace
  interior of `[0, 1 / 2]` while `dirac false` fails strict constriction).
* Halmos' extension (lines 387–389): for a general `x`-dependent kernel `κ`, the measure of
  `Set.univ ×ˢ A` lies between the `μ`-integrals of measurable inner/outer envelopes
  (`compProd_univ_prod_mem_Icc_inner_outer`), specializing to `[1 - ν.real Aᶜ, ν.real A]` for a
  constant kernel `Kernel.const X ν` (`compProd_const_univ_prod_mem_Icc`).
-/

public section

namespace Papers.arxiv_2301_05655

open MeasureTheory Set
open scoped ENNReal Function NNReal ProbabilityTheory

/-! ### 1. Generic no-data constriction (`\label{generic-no-data}`, Theorem 3) -/

section GenericNoData

/-- Real-valued probability evaluation functional `P ↦ (A ↦ (P : Measure Ω).real A)`. -/
noncomputable def evalReal {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) :
    Set Ω → ℝ :=
  fun A ↦ (P : Measure Ω).real A

/-- Definitional unfolding of `evalReal`. -/
theorem evalReal_def {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) :
    evalReal P = fun A ↦ (P : Measure Ω).real A := by
  rfl

@[simp, grind =] theorem evalReal_apply {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (A : Set Ω) :
    evalReal P A = (P : Measure Ω).real A := by
  rfl

/-- `evalReal` preserves finite convex combinations `convexCombProbMeasure`. -/
theorem evalReal_convexCombProbMeasure {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (w : ι → ℝ) (hw₀ : ∀ i ∈ s, 0 ≤ w i) (hw₁ : ∑ i ∈ s, w i = 1)
    (F : ι → ProbabilityMeasure Ω) :
    evalReal (convexCombProbMeasure s w hw₀ hw₁ F) = ∑ i ∈ s, w i • evalReal (F i) := by
  ext A
  simp only [evalReal_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact convexCombProbMeasure_real_apply s w hw₀ hw₁ F A

/-- Countable convex combination `∑' j, α j • F j` of probability measures, packaged as a
`ProbabilityMeasure Ω`. -/
noncomputable def countableConvexCombProbMeasure {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (α : ι → ℝ) (hα₀ : ∀ j, 0 ≤ α j) (hαs : Summable α) (hα₁ : ∑' j, α j = 1)
    (F : ι → ProbabilityMeasure Ω) : ProbabilityMeasure Ω :=
  ⟨Measure.sum (fun j ↦ ENNReal.ofReal (α j) • (F j : Measure Ω)), ⟨by
    rw [Measure.sum_apply_of_countable]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hα₀ hαs, hα₁, ENNReal.ofReal_one]⟩⟩

/-- Real probability evaluation of `countableConvexCombProbMeasure` on any event `A`. -/
@[grind =] theorem countableConvexCombProbMeasure_real_apply {Ω ι : Type*}
    [MeasurableSpace Ω] [Countable ι] (α : ι → ℝ) (hα₀ : ∀ j, 0 ≤ α j) (hαs : Summable α)
    (hα₁ : ∑' j, α j = 1) (F : ι → ProbabilityMeasure Ω) (A : Set Ω) :
    (countableConvexCombProbMeasure α hα₀ hαs hα₁ F : Measure Ω).real A =
      ∑' j, α j * (F j : Measure Ω).real A := by
  have hs : Summable (fun j ↦ α j * (F j : Measure Ω).real A) :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hα₀ j) measureReal_nonneg)
      (fun j ↦ mul_le_of_le_one_right (hα₀ j)
        ((measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ)) hαs
  have hof : ENNReal.ofReal (∑' j, α j * (F j : Measure Ω).real A) =
      (countableConvexCombProbMeasure α hα₀ hαs hα₁ F : Measure Ω) A := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (hα₀ j) measureReal_nonneg) hs,
      countableConvexCombProbMeasure, ProbabilityMeasure.coe_mk, Measure.sum_apply_of_countable]
    refine tsum_congr fun j ↦ ?_
    rw [smul_apply, smul_eq_mul, ENNReal.ofReal_mul (hα₀ j),
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [measureReal_def, ← hof, ENNReal.toReal_ofReal
    (tsum_nonneg fun j ↦ mul_nonneg (hα₀ j) measureReal_nonneg)]

/-- **Extreme points of `credalConvexHull 𝓟`**: those `P ∈ credalConvexHull 𝓟` whose evaluation
functional `evalReal P` is an extreme point of `evalReal '' credalConvexHull 𝓟`. -/
noncomputable def credalExtremePoints {Ω : Type*} [MeasurableSpace Ω]
    (𝓟 : Set (ProbabilityMeasure Ω)) : Set (ProbabilityMeasure Ω) :=
  {P ∈ credalConvexHull 𝓟 | evalReal P ∈ (evalReal '' credalConvexHull 𝓟).extremePoints ℝ}

/-- Definitional unfolding of `credalExtremePoints`. -/
theorem credalExtremePoints_def {Ω : Type*} [MeasurableSpace Ω]
    (𝓟 : Set (ProbabilityMeasure Ω)) :
    credalExtremePoints 𝓟 =
      {P ∈ credalConvexHull 𝓟 |
        evalReal P ∈ (evalReal '' credalConvexHull 𝓟).extremePoints ℝ} := by
  rfl

@[simp, grind =] theorem mem_credalExtremePoints_iff {Ω : Type*} [MeasurableSpace Ω]
    {𝓟 : Set (ProbabilityMeasure Ω)} {P : ProbabilityMeasure Ω} :
    P ∈ credalExtremePoints 𝓟 ↔
      P ∈ credalConvexHull 𝓟 ∧
        evalReal P ∈ (evalReal '' credalConvexHull 𝓟).extremePoints ℝ := by
  rfl

/-- Every extreme point of `credalConvexHull 𝓟` belongs to `credalConvexHull 𝓟`. -/
theorem credalExtremePoints_subset_credalConvexHull {Ω : Type*} [MeasurableSpace Ω]
    (𝓟 : Set (ProbabilityMeasure Ω)) : credalExtremePoints 𝓟 ⊆ credalConvexHull 𝓟 :=
  fun _ hP ↦ hP.1

private lemma nonempty_of_mem_credalConvexHull {Ω : Type*} [MeasurableSpace Ω]
    {𝓟 : Set (ProbabilityMeasure Ω)} {P : ProbabilityMeasure Ω}
    (hP : P ∈ credalConvexHull 𝓟) : 𝓟.Nonempty := by
  rcases mem_credalConvexHull_iff.mp hP with ⟨s, w, _, hw₁, hs, _⟩
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  subst hne
  have hs_empty : s = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hs)
  subst hs_empty
  simp at hw₁

/-- If `credalConvexHull 𝓟 ⊆ credalConvexHull E`, then `evalReal '' credalConvexHull 𝓟` is
contained in `convexHull ℝ (evalReal '' E)`. -/
theorem evalReal_span_of_credalConvexHull_subset {Ω : Type*} [MeasurableSpace Ω]
    {𝓟 E : Set (ProbabilityMeasure Ω)} (hsub : credalConvexHull 𝓟 ⊆ credalConvexHull E) :
    evalReal '' credalConvexHull 𝓟 ⊆ convexHull ℝ (evalReal '' E) := by
  rintro _ ⟨P, hP, rfl⟩
  rcases mem_credalConvexHull_iff.mp (hsub hP) with ⟨s, w, hw₀, hw₁, hs, rfl⟩
  rw [evalReal_convexCombProbMeasure, mem_convexHull_iff_exists_fintype]
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  refine ⟨Fin (Fintype.card s), inferInstance, fun k ↦ w (e k).1, fun k ↦ evalReal (e k).1,
    fun k ↦ hw₀ (e k).1 (e k).2, ?_, fun k ↦ ⟨(e k).1, hs (e k).2, rfl⟩, ?_⟩
  · calc ∑ k : Fin (Fintype.card s), w (e k).1
        = ∑ Q : s, w Q.1 := Fintype.sum_equiv e (fun k ↦ w (e k).1) (fun Q ↦ w Q.1) fun _ ↦ rfl
      _ = ∑ Q ∈ s, w Q := Finset.sum_attach s w
      _ = 1 := hw₁
  · calc ∑ k : Fin (Fintype.card s), w (e k).1 • evalReal (e k).1
        = ∑ Q : s, w Q.1 • evalReal Q.1 :=
          Fintype.sum_equiv e _ (fun Q ↦ w Q.1 • evalReal Q.1) fun _ ↦ rfl
      _ = ∑ Q ∈ s, w Q • evalReal Q := Finset.sum_attach s (fun Q ↦ w Q • evalReal Q)
      _ = ∑ Q ∈ s, w Q • evalReal (id Q) := rfl

private lemma sInf_extreme_nonempty_of_span {Ω : Type*} [MeasurableSpace Ω]
    {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty)
    (hspan : evalReal '' credalConvexHull 𝓟 ⊆ convexHull ℝ (evalReal '' credalExtremePoints 𝓟)) :
    (credalExtremePoints 𝓟).Nonempty := by
  obtain ⟨P, hP⟩ := h𝓟
  have hmem := hspan ⟨P, subset_credalConvexHull 𝓟 hP, rfl⟩
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  rw [hne, Set.image_empty, convexHull_empty] at hmem
  exact hmem

/-- **Extreme-point lower-envelope identity**: when `credalExtremePoints 𝓟` spans
`credalConvexHull 𝓟` on a nonempty credal set `𝓟`, `credalLowerProb 𝓟 A` equals the infimum of
`(P : Measure Ω).real A` over `P ∈ credalExtremePoints 𝓟`. -/
theorem credalLowerProb_eq_sInf_extreme {Ω : Type*} [MeasurableSpace Ω]
    {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty)
    (hspan : evalReal '' credalConvexHull 𝓟 ⊆ convexHull ℝ (evalReal '' credalExtremePoints 𝓟))
    (A : Set Ω) :
    credalLowerProb 𝓟 A =
      sInf ((fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω).real A) ''
        credalExtremePoints 𝓟) := by
  let E := credalExtremePoints 𝓟
  have hE : E.Nonempty := sInf_extreme_nonempty_of_span h𝓟 hspan
  have hsub : (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω).real A) '' E ⊆
      probValues (credalConvexHull 𝓟) A := by
    rw [probValues_def]
    exact Set.image_mono (credalExtremePoints_subset_credalConvexHull 𝓟)
  have h1 : credalLowerProb 𝓟 A ≤
      sInf ((fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω).real A) '' E) := by
    rw [← credalLowerProb_credalConvexHull h𝓟 A, credalLowerProb_eq_sInf_probValues]
    exact csInf_le_csInf (bddBelow_probValues _ A) (Set.Nonempty.image _ hE) hsub
  have h2 : sInf ((fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω).real A) '' E) ≤
      credalLowerProb 𝓟 A := by
    rw [credalLowerProb_eq_sInf_probValues]
    refine le_csInf (probValues_nonempty.mpr h𝓟) fun r hr ↦ ?_
    rcases mem_probValues_iff.mp hr with ⟨P, hP, rfl⟩
    have hconv := hspan ⟨P, subset_credalConvexHull 𝓟 hP, rfl⟩
    rw [mem_convexHull_iff_exists_fintype] at hconv
    rcases hconv with ⟨κ, _, w, f, hw₀, hw₁, hf, hsum⟩
    have hval : (P : Measure Ω).real A = ∑ k : κ, w k * f k A := by
      have hev := congr_fun hsum A
      simp only [evalReal_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hev
      exact hev.symm
    have hbdd : BddBelow ((fun Q : ProbabilityMeasure Ω ↦ (Q : Measure Ω).real A) '' E) :=
      (bddBelow_probValues (credalConvexHull 𝓟) A).mono hsub
    have hterm : ∀ k : κ,
        w k * sInf ((fun Q : ProbabilityMeasure Ω ↦ (Q : Measure Ω).real A) '' E) ≤
          w k * f k A := fun k ↦ by
      rcases hf k with ⟨Q, hQ, hQk⟩
      rw [← hQk]
      exact mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨Q, hQ, rfl⟩) (hw₀ k)
    calc sInf ((fun Q : ProbabilityMeasure Ω ↦ (Q : Measure Ω).real A) '' E)
        = ∑ k : κ, w k * sInf ((fun Q : ProbabilityMeasure Ω ↦ (Q : Measure Ω).real A) '' E) := by
          rw [← Finset.sum_mul, hw₁, one_mul]
      _ ≤ ∑ k : κ, w k * f k A := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (P : Measure Ω).real A := hval.symm
  exact le_antisymm h1 h2

/-- **Extreme-point upper-envelope identity**: when `credalExtremePoints 𝓟` spans
`credalConvexHull 𝓟` on a nonempty credal set `𝓟`, `credalUpperProb 𝓟 A` equals the supremum of
`(P : Measure Ω).real A` over `P ∈ credalExtremePoints 𝓟`. -/
theorem credalUpperProb_eq_sSup_extreme {Ω : Type*} [MeasurableSpace Ω]
    {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty)
    (hspan : evalReal '' credalConvexHull 𝓟 ⊆ convexHull ℝ (evalReal '' credalExtremePoints 𝓟))
    (A : Set Ω) :
    credalUpperProb 𝓟 A =
      sSup ((fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω).real A) ''
        credalExtremePoints 𝓟) := by
  let E := credalExtremePoints 𝓟
  have hE : E.Nonempty := sInf_extreme_nonempty_of_span h𝓟 hspan
  have hsub : (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω).real A) '' E ⊆
      probValues (credalConvexHull 𝓟) A := by
    rw [probValues_def]
    exact Set.image_mono (credalExtremePoints_subset_credalConvexHull 𝓟)
  have h1 : sSup ((fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω).real A) '' E) ≤
      credalUpperProb 𝓟 A := by
    rw [← credalUpperProb_credalConvexHull h𝓟 A, credalUpperProb_eq_sSup_probValues]
    exact csSup_le_csSup (bddAbove_probValues _ A) (Set.Nonempty.image _ hE) hsub
  have h2 : credalUpperProb 𝓟 A ≤
      sSup ((fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω).real A) '' E) := by
    rw [credalUpperProb_eq_sSup_probValues]
    refine csSup_le (probValues_nonempty.mpr h𝓟) fun r hr ↦ ?_
    rcases mem_probValues_iff.mp hr with ⟨P, hP, rfl⟩
    have hconv := hspan ⟨P, subset_credalConvexHull 𝓟 hP, rfl⟩
    rw [mem_convexHull_iff_exists_fintype] at hconv
    rcases hconv with ⟨κ, _, w, f, hw₀, hw₁, hf, hsum⟩
    have hval : (P : Measure Ω).real A = ∑ k : κ, w k * f k A := by
      have hev := congr_fun hsum A
      simp only [evalReal_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hev
      exact hev.symm
    have hbdd : BddAbove ((fun Q : ProbabilityMeasure Ω ↦ (Q : Measure Ω).real A) '' E) :=
      (bddAbove_probValues (credalConvexHull 𝓟) A).mono hsub
    have hterm : ∀ k : κ,
        w k * f k A ≤
          w k * sSup ((fun Q : ProbabilityMeasure Ω ↦ (Q : Measure Ω).real A) '' E) := fun k ↦ by
      rcases hf k with ⟨Q, hQ, hQk⟩
      rw [← hQk]
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨Q, hQ, rfl⟩) (hw₀ k)
    calc (P : Measure Ω).real A
        = ∑ k : κ, w k * f k A := hval
      _ ≤ ∑ k : κ, w k * sSup ((fun Q : ProbabilityMeasure Ω ↦ (Q : Measure Ω).real A) '' E) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = sSup ((fun Q : ProbabilityMeasure Ω ↦ (Q : Measure Ω).real A) '' E) := by
          rw [← Finset.sum_mul, hw₁, one_mul]
  exact le_antisymm h2 h1

/-- **Extreme-point selection constriction**: any extreme point `Pstar ∈ credalExtremePoints 𝓟`
weakly uniformly constricts every event `A` with `credalLowerProb 𝓟 A < credalUpperProb 𝓟 A`,
and strictly uniformly constricts `A` whenever
`credalLowerProb 𝓟 A < (Pstar : Measure Ω).real A < credalUpperProb 𝓟 A`. -/
theorem extreme_weakOrStrictConstricts {Ω : Type*} [MeasurableSpace Ω]
    {𝓟 : Set (ProbabilityMeasure Ω)} {Pstar : ProbabilityMeasure Ω}
    (hPstar : Pstar ∈ credalExtremePoints 𝓟) :
    (∀ A : Set Ω, credalLowerProb 𝓟 A < credalUpperProb 𝓟 A →
      WeakConstrictsPrecise 𝓟 Pstar A) ∧
    (∀ A : Set Ω, credalLowerProb 𝓟 A < (Pstar : Measure Ω).real A →
      (Pstar : Measure Ω).real A < credalUpperProb 𝓟 A →
      StrictConstrictsPrecise 𝓟 Pstar A) := by
  have h𝓟 : 𝓟.Nonempty := nonempty_of_mem_credalConvexHull hPstar.1
  refine ⟨fun A hlt ↦ ?_, fun A hlo hhi ↦ strictConstrictsPrecise_iff.mpr ⟨hlo, hhi⟩⟩
  have hle1 : credalLowerProb 𝓟 A ≤ (Pstar : Measure Ω).real A := by
    rw [← credalLowerProb_credalConvexHull h𝓟 A]
    exact credalLowerProb_le_of_mem hPstar.1 A
  have hle2 : (Pstar : Measure Ω).real A ≤ credalUpperProb 𝓟 A := by
    rw [← credalUpperProb_credalConvexHull h𝓟 A]
    exact le_credalUpperProb_of_mem hPstar.1 A
  rw [weakConstrictsPrecise_iff]
  rcases eq_or_lt_of_le hle1 with heq1 | hlt1
  · exact Or.inr ⟨hle1, heq1 ▸ hlt⟩
  · exact Or.inl ⟨hlt1, hle2⟩

/-- **Boundary/interior partition for extreme-point selection**: for any extreme point
`Pstar ∈ credalExtremePoints 𝓟`, let `B` be the collection of events on which `Pstar` attains
`credalLowerProb 𝓟` or `credalUpperProb 𝓟`. On every `A ∈ B` with
`credalLowerProb 𝓟 A < credalUpperProb 𝓟 A`, `Pstar` weakly but not strictly constricts `A`,
whereas on every `A ∉ B`, `Pstar` strictly constricts `A`. -/
theorem extreme_partition_weak_and_strictConstricts {Ω : Type*} [MeasurableSpace Ω]
    {𝓟 : Set (ProbabilityMeasure Ω)} {Pstar : ProbabilityMeasure Ω}
    (hPstar : Pstar ∈ credalExtremePoints 𝓟) :
    let B : Set (Set Ω) :=
      {A : Set Ω | (Pstar : Measure Ω).real A = credalLowerProb 𝓟 A ∨
        (Pstar : Measure Ω).real A = credalUpperProb 𝓟 A}
    (∀ A ∈ B, credalLowerProb 𝓟 A < credalUpperProb 𝓟 A →
      WeakConstrictsPrecise 𝓟 Pstar A ∧ ¬ StrictConstrictsPrecise 𝓟 Pstar A) ∧
    (∀ A ∉ B, StrictConstrictsPrecise 𝓟 Pstar A) := by
  intro B
  have h𝓟 : 𝓟.Nonempty := nonempty_of_mem_credalConvexHull hPstar.1
  refine ⟨fun A hAB hlt ↦ ⟨(extreme_weakOrStrictConstricts hPstar).1 A hlt, fun hstr ↦ ?_⟩,
    fun A hAnB ↦ ?_⟩
  · rw [strictConstrictsPrecise_iff] at hstr
    rcases hAB with heq | heq
    · exact hstr.1.ne heq.symm
    · exact hstr.2.ne heq
  · have hle1 : credalLowerProb 𝓟 A ≤ (Pstar : Measure Ω).real A := by
      rw [← credalLowerProb_credalConvexHull h𝓟 A]
      exact credalLowerProb_le_of_mem hPstar.1 A
    have hle2 : (Pstar : Measure Ω).real A ≤ credalUpperProb 𝓟 A := by
      rw [← credalUpperProb_credalConvexHull h𝓟 A]
      exact le_credalUpperProb_of_mem hPstar.1 A
    have hne1 : (Pstar : Measure Ω).real A ≠ credalLowerProb 𝓟 A := fun h ↦ hAnB (Or.inl h)
    have hne2 : (Pstar : Measure Ω).real A ≠ credalUpperProb 𝓟 A := fun h ↦ hAnB (Or.inr h)
    exact (extreme_weakOrStrictConstricts hPstar).2 A
      (lt_of_le_of_ne hle1 hne1.symm) (lt_of_le_of_ne hle2 hne2)

/-- **Countable strictly positive extreme-point mixture constriction**: when
`credalExtremePoints 𝓟` spans `credalConvexHull 𝓟` on a nonempty credal set `𝓟`, any countable
strictly positive convex combination of an enumeration `F` of `credalExtremePoints 𝓟` strictly
uniformly constricts every event `A` satisfying `credalLowerProb 𝓟 A < credalUpperProb 𝓟 A`. -/
theorem strictPositiveCombo_countable_strictConstricts {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty)
    (hspan : evalReal '' credalConvexHull 𝓟 ⊆ convexHull ℝ (evalReal '' credalExtremePoints 𝓟))
    {α : ι → ℝ} (hα₀ : ∀ j, 0 < α j) (hαs : Summable α) (hα₁ : ∑' j, α j = 1)
    {F : ι → ProbabilityMeasure Ω} (hF : Set.range F = credalExtremePoints 𝓟) {A : Set Ω}
    (hA : credalLowerProb 𝓟 A < credalUpperProb 𝓟 A) :
    StrictConstrictsPrecise 𝓟
      (countableConvexCombProbMeasure α (fun j ↦ (hα₀ j).le) hαs hα₁ F) A := by
  let L := credalLowerProb 𝓟 A
  let U := credalUpperProb 𝓟 A
  have hL : L = sInf ((fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω).real A) ''
      credalExtremePoints 𝓟) := credalLowerProb_eq_sInf_extreme h𝓟 hspan A
  have hU : U = sSup ((fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω).real A) ''
      credalExtremePoints 𝓟) := credalUpperProb_eq_sSup_extreme h𝓟 hspan A
  have hE : (credalExtremePoints 𝓟).Nonempty := sInf_extreme_nonempty_of_span h𝓟 hspan
  have hmem : ∀ j : ι, F j ∈ credalExtremePoints 𝓟 := fun j ↦ hF ▸ ⟨j, rfl⟩
  have hmem_hull : ∀ j : ι, F j ∈ credalConvexHull 𝓟 :=
    fun j ↦ credalExtremePoints_subset_credalConvexHull 𝓟 (hmem j)
  have hle_low : ∀ j : ι, L ≤ (F j : Measure Ω).real A := fun j ↦ by
    dsimp only [L]; rw [← credalLowerProb_credalConvexHull h𝓟 A]
    exact credalLowerProb_le_of_mem (hmem_hull j) A
  have hle_up : ∀ j : ι, (F j : Measure Ω).real A ≤ U := fun j ↦ by
    dsimp only [U]; rw [← credalUpperProb_credalConvexHull h𝓟 A]
    exact le_credalUpperProb_of_mem (hmem_hull j) A
  have hj₀ : ∃ j₀ : ι, L < (F j₀ : Measure Ω).real A := by
    by_contra hnot
    push Not at hnot
    have hEq : ∀ j : ι, (F j : Measure Ω).real A = L := fun j ↦ le_antisymm (hnot j) (hle_low j)
    have hU_le : U ≤ L := by
      rw [hU]
      refine csSup_le (Set.Nonempty.image _ hE) ?_
      rintro _ ⟨P, hP, rfl⟩
      rw [← hF] at hP
      rcases hP with ⟨j, rfl⟩
      exact (hEq j).le
    exact (hA.trans_le hU_le).false
  have hj₁ : ∃ j₁ : ι, (F j₁ : Measure Ω).real A < U := by
    by_contra hnot
    push Not at hnot
    have hEq : ∀ j : ι, (F j : Measure Ω).real A = U := fun j ↦ le_antisymm (hle_up j) (hnot j)
    have hL_ge : U ≤ L := by
      rw [hL]
      refine le_csInf (Set.Nonempty.image _ hE) ?_
      rintro _ ⟨P, hP, rfl⟩
      rw [← hF] at hP
      rcases hP with ⟨j, rfl⟩
      exact (hEq j).ge
    exact (hA.trans_le hL_ge).false
  rcases hj₀ with ⟨j₀, hj₀⟩
  rcases hj₁ with ⟨j₁, hj₁⟩
  have hs_eval : Summable (fun j ↦ α j * (F j : Measure Ω).real A) :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hα₀ j).le measureReal_nonneg)
      (fun j ↦ mul_le_of_le_one_right (hα₀ j).le
        ((measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ)) hαs
  have hs_L : Summable (fun j ↦ α j * L) := hαs.mul_right L
  have hs_U : Summable (fun j ↦ α j * U) := hαs.mul_right U
  have hsum_L : ∑' j, α j * L = L := by rw [tsum_mul_right, hα₁, one_mul]
  have hsum_U : ∑' j, α j * U = U := by rw [tsum_mul_right, hα₁, one_mul]
  have hlow_diff : 0 < ∑' j, α j * ((F j : Measure Ω).real A - L) := by
    have hs_diff : Summable (fun j ↦ α j * ((F j : Measure Ω).real A - L)) := by
      simpa [mul_sub] using hs_eval.sub hs_L
    exact (mul_pos (hα₀ j₀) (sub_pos.mpr hj₀)).trans_le
      (hs_diff.le_tsum j₀ fun j _ ↦ mul_nonneg (hα₀ j).le (sub_nonneg.mpr (hle_low j)))
  have hup_diff : 0 < ∑' j, α j * (U - (F j : Measure Ω).real A) := by
    have hs_diff : Summable (fun j ↦ α j * (U - (F j : Measure Ω).real A)) := by
      simpa [mul_sub] using hs_U.sub hs_eval
    exact (mul_pos (hα₀ j₁) (sub_pos.mpr hj₁)).trans_le
      (hs_diff.le_tsum j₁ fun j _ ↦ mul_nonneg (hα₀ j).le (sub_nonneg.mpr (hle_up j)))
  have heq_low : ∑' j, α j * ((F j : Measure Ω).real A - L) =
      (∑' j, α j * (F j : Measure Ω).real A) - L := by
    simpa [mul_sub, hsum_L] using hs_eval.tsum_sub hs_L
  have heq_up : ∑' j, α j * (U - (F j : Measure Ω).real A) =
      U - ∑' j, α j * (F j : Measure Ω).real A := by
    simpa [mul_sub, hsum_U] using hs_U.tsum_sub hs_eval
  rw [strictConstrictsPrecise_iff, countableConvexCombProbMeasure_real_apply]
  exact ⟨by linarith, by linarith⟩

/-- **Arbitrary-index strictly positive extreme-point mixture constriction**: when
`credalExtremePoints 𝓟` spans `credalConvexHull 𝓟` on a nonempty credal set `𝓟`, any strictly
positive `tsum`-normalized family of weights over an arbitrary index type `ι` (whose support is
automatically countable by `Summable.countable_support`) yields a probability measure `Pstar` whose
evaluations match `∑' j, α j * (F j : Measure Ω).real B` and which strictly uniformly constricts
every event `A` satisfying `credalLowerProb 𝓟 A < credalUpperProb 𝓟 A`. -/
theorem strictPositiveCombo_tsum_strictConstricts {Ω ι : Type*} [MeasurableSpace Ω]
    {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty)
    (hspan : evalReal '' credalConvexHull 𝓟 ⊆ convexHull ℝ (evalReal '' credalExtremePoints 𝓟))
    {α : ι → ℝ} (hα₀ : ∀ j, 0 < α j) (hαs : Summable α) (hα₁ : ∑' j, α j = 1)
    {F : ι → ProbabilityMeasure Ω} (hF : Set.range F = credalExtremePoints 𝓟) {A : Set Ω}
    (hA : credalLowerProb 𝓟 A < credalUpperProb 𝓟 A) :
    ∃ Pstar : ProbabilityMeasure Ω,
      (∀ B : Set Ω, (Pstar : Measure Ω).real B = ∑' j, α j * (F j : Measure Ω).real B) ∧
      StrictConstrictsPrecise 𝓟 Pstar A := by
  have : Countable ι :=
    Set.countable_univ_iff.mp (hαs.countable_support.mono fun j _ ↦ (hα₀ j).ne')
  exact ⟨countableConvexCombProbMeasure α (fun j ↦ (hα₀ j).le) hαs hα₁ F,
    fun B ↦ countableConvexCombProbMeasure_real_apply α (fun j ↦ (hα₀ j).le) hαs hα₁ F B,
    strictPositiveCombo_countable_strictConstricts h𝓟 hspan hα₀ hαs hα₁ hF hA⟩

/-- **Finite strictly positive extreme-point mixture constriction**: when `credalExtremePoints 𝓟`
spans `credalConvexHull 𝓟` on a nonempty credal set `𝓟`, any finite strictly positive convex
combination of an enumeration of `credalExtremePoints 𝓟` strictly uniformly constricts every event
`A` satisfying `credalLowerProb 𝓟 A < credalUpperProb 𝓟 A`. -/
theorem strictPositiveCombo_strictConstricts {Ω ι : Type*} [MeasurableSpace Ω]
    {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty)
    (hspan : evalReal '' credalConvexHull 𝓟 ⊆ convexHull ℝ (evalReal '' credalExtremePoints 𝓟))
    {s : Finset ι} {α : ι → ℝ} (hα₀ : ∀ j ∈ s, 0 < α j) (hα₁ : ∑ j ∈ s, α j = 1)
    {F : ι → ProbabilityMeasure Ω} (hF_mem : ∀ j ∈ s, F j ∈ credalExtremePoints 𝓟)
    (hF_surj : credalExtremePoints 𝓟 ⊆ F '' ↑s) {A : Set Ω}
    (hA : credalLowerProb 𝓟 A < credalUpperProb 𝓟 A) :
    StrictConstrictsPrecise 𝓟
      (convexCombProbMeasure s α (fun j hj ↦ (hα₀ j hj).le) hα₁ F) A := by
  let α' : s → ℝ := fun j ↦ α j.1
  let F' : s → ProbabilityMeasure Ω := fun j ↦ F j.1
  have hα'₀ : ∀ j : s, 0 < α' j := fun j ↦ hα₀ j.1 j.2
  have hα's : Summable α' := (hasSum_fintype α').summable
  have hα'₁ : ∑' j : s, α' j = 1 := by
    rw [tsum_fintype]; simpa [α'] using (Finset.sum_attach s α).trans hα₁
  have hF' : Set.range F' = credalExtremePoints 𝓟 := by
    ext P
    constructor
    · rintro ⟨j, rfl⟩; exact hF_mem j.1 j.2
    · intro hP
      rcases hF_surj hP with ⟨i, hi, rfl⟩
      exact ⟨⟨i, Finset.mem_coe.mp hi⟩, rfl⟩
  have hcnt := strictPositiveCombo_countable_strictConstricts h𝓟 hspan hα'₀ hα's hα'₁ hF' hA
  have hreal : (countableConvexCombProbMeasure α' (fun j ↦ (hα'₀ j).le) hα's hα'₁ F' :
      Measure Ω).real A =
      (convexCombProbMeasure s α (fun j hj ↦ (hα₀ j hj).le) hα₁ F : Measure Ω).real A := by
    rw [countableConvexCombProbMeasure_real_apply, convexCombProbMeasure_real_apply, tsum_fintype]
    exact Finset.sum_attach s fun j ↦ α j * (F j : Measure Ω).real A
  rw [strictConstrictsPrecise_iff, ← hreal]
  exact strictConstrictsPrecise_iff.mp hcnt

private lemma bool_probMeasure_eq_dirac_false {Q : ProbabilityMeasure Bool}
    (hQ : (Q : Measure Bool).real {true} = 0) :
    Q = ⟨Measure.dirac false, inferInstance⟩ := by
  let δ₀ : ProbabilityMeasure Bool := ⟨Measure.dirac false, inferInstance⟩
  change Q = δ₀
  apply ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq
  intro T hT
  have hQ0 : (Q : Measure Bool) {true} = 0 := by
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hQ
    exact hQ.resolve_right (measure_ne_top _ _)
  have hQc : (Q : Measure Bool) {false} = 1 := by
    have hcomp : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> simp
    rw [hcomp, measure_compl MeasurableSet.of_discrete (measure_ne_top _ _),
      measure_univ, hQ0, tsub_zero]
  rw [ProbabilityMeasure.coe_mk, Measure.dirac_apply' false hT]
  by_cases hf : false ∈ T <;> by_cases ht : true ∈ T
  · have hTu : T = Set.univ := by ext b; cases b <;> simp [hf, ht]
    rw [hTu, measure_univ]; simp
  · have hTf : T = {false} := by ext b; cases b <;> simp [hf, ht]
    rw [hTf, hQc]; simp
  · have hTt : T = {true} := by ext b; cases b <;> simp [hf, ht]
    rw [hTt, hQ0]; simp
  · have hTe : T = ∅ := by ext b; cases b <;> simp [hf, ht]
    rw [hTe, measure_empty]; simp

private lemma bool_probMeasure_eq_dirac_true {Q : ProbabilityMeasure Bool}
    (hQ : (Q : Measure Bool).real {true} = 1) :
    Q = ⟨Measure.dirac true, inferInstance⟩ := by
  let δ₁ : ProbabilityMeasure Bool := ⟨Measure.dirac true, inferInstance⟩
  change Q = δ₁
  apply ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq
  intro T hT
  have hQ1 : (Q : Measure Bool) {true} = 1 := by
    rw [measureReal_def] at hQ
    rw [← ENNReal.ofReal_toReal (measure_ne_top (Q : Measure Bool) {true}), hQ,
      ENNReal.ofReal_one]
  have hQf : (Q : Measure Bool) {false} = 0 := by
    have hcomp : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> simp
    rw [hcomp, measure_compl MeasurableSet.of_discrete (measure_ne_top _ _),
      measure_univ, hQ1, tsub_self]
  rw [ProbabilityMeasure.coe_mk, Measure.dirac_apply' true hT]
  by_cases hf : false ∈ T <;> by_cases ht : true ∈ T
  · have hTu : T = Set.univ := by ext b; cases b <;> simp [hf, ht]
    rw [hTu, measure_univ]; simp
  · have hTf : T = {false} := by ext b; cases b <;> simp [hf, ht]
    rw [hTf, hQf]; simp
  · have hTt : T = {true} := by ext b; cases b <;> simp [hf, ht]
    rw [hTt, hQ1]; simp
  · have hTe : T = ∅ := by ext b; cases b <;> simp [hf, ht]
    rw [hTe, measure_empty]; simp

/-- **Counterexample to constriction on trivial events**: on `Bool` with the two-point credal set
`𝓟 = {dirac false, dirac true}`, the equal-weight strictly positive mixture `Pstar` of all extreme
points of `credalConvexHull 𝓟` fails even weak constriction at `∅` and `Set.univ`. -/
theorem counterexample_genericNoData_empty_univ :
    ∃ (𝓟 : Set (ProbabilityMeasure Bool)) (Pstar : ProbabilityMeasure Bool),
      𝓟.Nontrivial ∧
      (evalReal '' credalConvexHull 𝓟 ⊆ convexHull ℝ (evalReal '' credalExtremePoints 𝓟)) ∧
      (Pstar ∈ credalConvexHull (credalExtremePoints 𝓟)) ∧
      ¬ WeakConstrictsPrecise 𝓟 Pstar ∅ ∧
      ¬ WeakConstrictsPrecise 𝓟 Pstar Set.univ := by
  let δ₀ : ProbabilityMeasure Bool := ⟨Measure.dirac false, inferInstance⟩
  let δ₁ : ProbabilityMeasure Bool := ⟨Measure.dirac true, inferInstance⟩
  let 𝓟 : Set (ProbabilityMeasure Bool) := {δ₀, δ₁}
  have hne : δ₀ ≠ δ₁ := by
    intro h
    have h0 := congr_arg (fun P : ProbabilityMeasure Bool ↦ (P : Measure Bool) {false}) h
    simp [δ₀, δ₁, Measure.dirac_apply' _ MeasurableSet.of_discrete] at h0
  have h𝓟_ne : 𝓟.Nonempty := ⟨δ₀, Or.inl rfl⟩
  have hsub : 𝓟 ⊆ credalExtremePoints 𝓟 := by
    intro P hP
    refine ⟨subset_credalConvexHull 𝓟 hP, ?_⟩
    rw [mem_extremePoints]
    refine ⟨⟨P, subset_credalConvexHull 𝓟 hP, rfl⟩, ?_⟩
    rintro _ ⟨P₁, hP₁, rfl⟩ _ ⟨P₂, hP₂, rfl⟩ hseg
    rcases mem_openSegment_iff_div.mp hseg with ⟨a, b, ha, hb, hcomb⟩
    have htrue : (a / (a + b)) * (P₁ : Measure Bool).real {true} +
        (b / (a + b)) * (P₂ : Measure Bool).real {true} =
        (P : Measure Bool).real {true} := by
      have hc := congr_fun hcomb {true}
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, evalReal_apply] using hc
    have hpos : 0 < a + b := by linarith
    have ha' : 0 < a / (a + b) := div_pos ha hpos
    have hb' : 0 < b / (a + b) := div_pos hb hpos
    have hab' : a / (a + b) + b / (a + b) = 1 := by
      rw [← add_div, div_self hpos.ne']
    have h01 : ∀ Q : ProbabilityMeasure Bool,
        0 ≤ (Q : Measure Bool).real {true} ∧ (Q : Measure Bool).real {true} ≤ 1 := fun Q ↦
      ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
    rcases hP with rfl | rfl
    · have hδ₀ : (δ₀ : Measure Bool).real {true} = 0 := by
        rw [measureReal_def, ProbabilityMeasure.coe_mk,
          Measure.dirac_apply' _ MeasurableSet.of_discrete]
        simp
      rw [hδ₀] at htrue
      have h10 : (P₁ : Measure Bool).real {true} = 0 := by
        nlinarith [(h01 P₁).1, (h01 P₂).1]
      have h20 : (P₂ : Measure Bool).real {true} = 0 := by
        nlinarith [(h01 P₁).1, (h01 P₂).1]
      rw [bool_probMeasure_eq_dirac_false h10, bool_probMeasure_eq_dirac_false h20]
      exact ⟨rfl, rfl⟩
    · have hδ₁ : (δ₁ : Measure Bool).real {true} = 1 := by
        rw [measureReal_def, ProbabilityMeasure.coe_mk, Measure.dirac_apply_of_mem rfl]
        simp
      rw [hδ₁] at htrue
      have h11 : (P₁ : Measure Bool).real {true} = 1 := by
        nlinarith [(h01 P₁).2, (h01 P₂).2]
      have h21 : (P₂ : Measure Bool).real {true} = 1 := by
        nlinarith [(h01 P₁).2, (h01 P₂).2]
      rw [bool_probMeasure_eq_dirac_true h11, bool_probMeasure_eq_dirac_true h21]
      exact ⟨rfl, rfl⟩
  have hhull_sub : credalConvexHull 𝓟 ⊆ credalConvexHull (credalExtremePoints 𝓟) := by
    intro Q hQ
    rcases mem_credalConvexHull_iff.mp hQ with ⟨s, w, hw₀, hw₁, hs, rfl⟩
    exact convexCombProbMeasure_mem_credalConvexHull hw₀ hw₁ fun P hPs ↦ hsub (hs hPs)
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hw₀ : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i := fun i _ ↦ by
    fin_cases i <;> norm_num [w]
  have hw₁ : ∑ i ∈ (Finset.univ : Finset (Fin 2)), w i = 1 := by
    rw [Fin.sum_univ_two]; norm_num [w]
  let Pstar : ProbabilityMeasure Bool := convexCombProbMeasure Finset.univ w hw₀ hw₁ ![δ₀, δ₁]
  refine ⟨𝓟, Pstar, ⟨δ₀, Or.inl rfl, δ₁, Or.inr rfl, hne⟩,
    evalReal_span_of_credalConvexHull_subset hhull_sub, ?_, ?_, ?_⟩
  · exact convexCombProbMeasure_mem_credalConvexHull hw₀ hw₁ fun i _ ↦ by
      fin_cases i
      · exact hsub (Or.inl rfl)
      · exact hsub (Or.inr rfl)
  · simp [weakConstrictsPrecise_iff]
  · rw [weakConstrictsPrecise_iff, credalLowerProb_univ h𝓟_ne, credalUpperProb_univ h𝓟_ne,
      probReal_univ]
    simp

private lemma fin3_probMeasure_real_sum (P : ProbabilityMeasure (Fin 3)) (T : Set (Fin 3)) :
    (P : Measure (Fin 3)).real T =
      ∑ k : Fin 3, T.indicator (fun k ↦ (P : Measure (Fin 3)).real {k}) k := by
  classical
  have hT : T = ⋃ k ∈ Finset.univ.filter (· ∈ T), ({k} : Set (Fin 3)) := by
    ext x; simp
  conv_lhs => rw [hT]
  rw [measureReal_def, measure_biUnion_finset]
  · rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    simp_rw [← measureReal_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k ∈ T <;> simp [hk]
  · intro i _ j _ hij
    exact Set.disjoint_singleton.mpr hij
  · intro _ _; exact MeasurableSet.of_discrete

private lemma fin3_probMeasure_eq_dirac_zero {P : ProbabilityMeasure (Fin 3)}
    (h1 : (P : Measure (Fin 3)).real {1} = 0) (h2 : (P : Measure (Fin 3)).real {2} = 0) :
    P = ⟨Measure.dirac 0, inferInstance⟩ := by
  let e₀ : ProbabilityMeasure (Fin 3) := ⟨Measure.dirac 0, inferInstance⟩
  change P = e₀
  apply ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq
  intro T hT
  have hsum : (P : Measure (Fin 3)).real {0} + (P : Measure (Fin 3)).real {1} +
      (P : Measure (Fin 3)).real {2} = 1 := by
    have hu := fin3_probMeasure_real_sum P Set.univ
    rw [probReal_univ, Fin.sum_univ_three] at hu
    simpa [add_assoc] using hu.symm
  have h0 : (P : Measure (Fin 3)).real {0} = 1 := by linarith
  have hreal : (P : Measure (Fin 3)).real T = (e₀ : Measure (Fin 3)).real T := by
    rw [fin3_probMeasure_real_sum P T, Fin.sum_univ_three,
      measureReal_def, ProbabilityMeasure.coe_mk, Measure.dirac_apply' 0 hT]
    have h0' : P {0} = 1 := NNReal.coe_eq_one.mp (by simpa using h0)
    have h1' : P {1} = 0 := NNReal.coe_eq_zero.mp (by simpa using h1)
    have h2' : P {2} = 0 := NNReal.coe_eq_zero.mp (by simpa using h2)
    by_cases h0T : (0 : Fin 3) ∈ T <;>
      by_cases h1T : (1 : Fin 3) ∈ T <;>
      by_cases h2T : (2 : Fin 3) ∈ T <;>
      simp [h0T, h1T, h2T, h0', h1', h2']
  rwa [measureReal_def, measureReal_def,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hreal

/-- **Counterexample without extreme-point spanning**: on `Fin 3`, the non-compact convex credal
set `𝓟 = {dirac 0} ∪ {P | 0 < P({1}) ∧ 0 < P({2})}` satisfies `𝓟.Nontrivial`,
`credalConvexHull 𝓟 = 𝓟`, and `credalExtremePoints 𝓟 = {dirac 0}`, yet extreme points do not span
`credalConvexHull 𝓟` and `credalLowerProb 𝓟 {0} = 0 ≠ 1`. -/
theorem counterexample_genericNoData_nonCompact :
    ∃ 𝓟 : Set (ProbabilityMeasure (Fin 3)),
      𝓟.Nontrivial ∧
      credalConvexHull 𝓟 = 𝓟 ∧
      (credalExtremePoints 𝓟).Nonempty ∧
      credalLowerProb 𝓟 {0} ≠
        sInf ((fun P : ProbabilityMeasure (Fin 3) ↦ (P : Measure (Fin 3)).real {0}) ''
          credalExtremePoints 𝓟) := by
  let e₀ : ProbabilityMeasure (Fin 3) := ⟨Measure.dirac 0, inferInstance⟩
  let e₁ : ProbabilityMeasure (Fin 3) := ⟨Measure.dirac 1, inferInstance⟩
  let e₂ : ProbabilityMeasure (Fin 3) := ⟨Measure.dirac 2, inferInstance⟩
  let 𝓟 : Set (ProbabilityMeasure (Fin 3)) :=
    {P | P = e₀ ∨ (0 < (P : Measure (Fin 3)).real {1} ∧ 0 < (P : Measure (Fin 3)).real {2})}
  let w2 : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hw2₀ : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w2 i := fun i _ ↦ by
    fin_cases i <;> norm_num [w2]
  have hw2₁ : ∑ i ∈ (Finset.univ : Finset (Fin 2)), w2 i = 1 := by
    rw [Fin.sum_univ_two]; norm_num [w2]
  let Phalf : ProbabilityMeasure (Fin 3) :=
    convexCombProbMeasure Finset.univ w2 hw2₀ hw2₁ ![e₁, e₂]
  have hPhalf_0 : (Phalf : Measure (Fin 3)).real {0} = 0 := by
    rw [convexCombProbMeasure_real_apply, Fin.sum_univ_two]
    simp [w2, e₁, e₂, measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  have hPhalf_1 : (Phalf : Measure (Fin 3)).real {1} = 1 / 2 := by
    rw [convexCombProbMeasure_real_apply, Fin.sum_univ_two]
    simp [w2, e₁, e₂, measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  have hPhalf_2 : (Phalf : Measure (Fin 3)).real {2} = 1 / 2 := by
    rw [convexCombProbMeasure_real_apply, Fin.sum_univ_two]
    simp [w2, e₁, e₂, measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  have hPhalf_mem : Phalf ∈ 𝓟 := Or.inr ⟨by linarith, by linarith⟩
  have he₀_0 : (e₀ : Measure (Fin 3)).real {0} = 1 := by
    rw [measureReal_def, ProbabilityMeasure.coe_mk, Measure.dirac_apply_of_mem rfl]; simp
  have hne : e₀ ≠ Phalf := by
    intro h
    have h0 := congr_arg (fun P : ProbabilityMeasure (Fin 3) ↦ (P : Measure (Fin 3)).real {0}) h
    linarith
  have hconv : credalConvexHull 𝓟 = 𝓟 := by
    apply Set.Subset.antisymm _ (subset_credalConvexHull 𝓟)
    intro Q hQ
    rcases mem_credalConvexHull_iff.mp hQ with ⟨s, w, hw₀, hw₁, hs, rfl⟩
    by_cases hex : ∃ P ∈ s, 0 < w P ∧ P ≠ e₀
    · rcases hex with ⟨P, hPs, hwP, hPne⟩
      rcases hs hPs with rfl | ⟨hP1, hP2⟩
      · exact (hPne rfl).elim
      · refine Or.inr ⟨?_, ?_⟩
        · rw [convexCombProbMeasure_real_apply]
          exact (mul_pos hwP hP1).trans_le (Finset.single_le_sum
            (f := fun R ↦ w R * (R : Measure (Fin 3)).real {1})
            (fun R hR ↦ mul_nonneg (hw₀ R hR) measureReal_nonneg) hPs)
        · rw [convexCombProbMeasure_real_apply]
          exact (mul_pos hwP hP2).trans_le (Finset.single_le_sum
            (f := fun R ↦ w R * (R : Measure (Fin 3)).real {2})
            (fun R hR ↦ mul_nonneg (hw₀ R hR) measureReal_nonneg) hPs)
    · push Not at hex
      have hzero_1 : (convexCombProbMeasure s w hw₀ hw₁ id : Measure (Fin 3)).real {1} = 0 := by
        rw [convexCombProbMeasure_real_apply]
        refine Finset.sum_eq_zero fun P hPs ↦ ?_
        rcases eq_or_lt_of_le (hw₀ P hPs) with hw0 | hwpos
        · simp [← hw0]
        · have hPe₀ := hex P hPs hwpos
          rw [hPe₀]
          have he01 : (e₀ : Measure (Fin 3)).real {1} = 0 := by
            rw [measureReal_def, ProbabilityMeasure.coe_mk,
              Measure.dirac_apply' _ MeasurableSet.of_discrete]
            simp
          simp [he01]
      have hzero_2 : (convexCombProbMeasure s w hw₀ hw₁ id : Measure (Fin 3)).real {2} = 0 := by
        rw [convexCombProbMeasure_real_apply]
        refine Finset.sum_eq_zero fun P hPs ↦ ?_
        rcases eq_or_lt_of_le (hw₀ P hPs) with hw0 | hwpos
        · simp [← hw0]
        · have hPe₀ := hex P hPs hwpos
          rw [hPe₀]
          have he02 : (e₀ : Measure (Fin 3)).real {2} = 0 := by
            rw [measureReal_def, ProbabilityMeasure.coe_mk,
              Measure.dirac_apply' _ MeasurableSet.of_discrete]
            simp
          simp [he02]
      exact Or.inl (fin3_probMeasure_eq_dirac_zero hzero_1 hzero_2)
  have hex_eq : credalExtremePoints 𝓟 = {e₀} := by
    apply Set.Subset.antisymm
    · intro P hP
      rw [mem_credalExtremePoints_iff, hconv] at hP
      rcases hP.1 with rfl | ⟨hP1, hP2⟩
      · rfl
      · exfalso
        let ε : ℝ := min ((P : Measure (Fin 3)).real {1}) ((P : Measure (Fin 3)).real {2}) / 2
        have hε_pos : 0 < ε := by positivity
        have hε1 : ε < (P : Measure (Fin 3)).real {1} :=
          (div_lt_self (lt_min hP1 hP2) one_lt_two).trans_le (min_le_left _ _)
        have hε2 : ε < (P : Measure (Fin 3)).real {2} :=
          (div_lt_self (lt_min hP1 hP2) one_lt_two).trans_le (min_le_right _ _)
        have hsum_P : (P : Measure (Fin 3)).real {0} + (P : Measure (Fin 3)).real {1} +
            (P : Measure (Fin 3)).real {2} = 1 := by
          have hu := fin3_probMeasure_real_sum P Set.univ
          rw [probReal_univ, Fin.sum_univ_three] at hu
          simpa [add_assoc] using hu.symm
        let u₁ : Fin 3 → ℝ :=
          ![(P : Measure (Fin 3)).real {0}, (P : Measure (Fin 3)).real {1} - ε,
            (P : Measure (Fin 3)).real {2} + ε]
        let u₂ : Fin 3 → ℝ :=
          ![(P : Measure (Fin 3)).real {0}, (P : Measure (Fin 3)).real {1} + ε,
            (P : Measure (Fin 3)).real {2} - ε]
        have hu₁₀ : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ u₁ i := fun i _ ↦ by
          fin_cases i
          · exact measureReal_nonneg
          · exact (sub_pos.mpr hε1).le
          · exact add_nonneg measureReal_nonneg hε_pos.le
        have hu₂₀ : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ u₂ i := fun i _ ↦ by
          fin_cases i
          · exact measureReal_nonneg
          · exact add_nonneg measureReal_nonneg hε_pos.le
          · exact (sub_pos.mpr hε2).le
        have hu₁₁ : ∑ i ∈ (Finset.univ : Finset (Fin 3)), u₁ i = 1 := by
          rw [Fin.sum_univ_three]; simp only [u₁, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]; linarith
        have hu₂₁ : ∑ i ∈ (Finset.univ : Finset (Fin 3)), u₂ i = 1 := by
          rw [Fin.sum_univ_three]; simp only [u₂, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]; linarith
        let P₁ := convexCombProbMeasure Finset.univ u₁ hu₁₀ hu₁₁ ![e₀, e₁, e₂]
        let P₂ := convexCombProbMeasure Finset.univ u₂ hu₂₀ hu₂₁ ![e₀, e₁, e₂]
        have hP₁_mem : P₁ ∈ 𝓟 := Or.inr ⟨by
          rw [convexCombProbMeasure_real_apply, Fin.sum_univ_three]
          simp [u₁, e₀, e₁, e₂, measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete]
          simp only [measureReal_def] at hε1
          linarith [hε1], by
          rw [convexCombProbMeasure_real_apply, Fin.sum_univ_three]
          simp [u₁, e₀, e₁, e₂, measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete]
          simp only [measureReal_def] at hP2
          linarith [hP2, hε_pos]⟩
        have hP₂_mem : P₂ ∈ 𝓟 := Or.inr ⟨by
          rw [convexCombProbMeasure_real_apply, Fin.sum_univ_three]
          simp [u₂, e₀, e₁, e₂, measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete]
          simp only [measureReal_def] at hP1
          linarith [hP1, hε_pos], by
          rw [convexCombProbMeasure_real_apply, Fin.sum_univ_three]
          simp [u₂, e₀, e₁, e₂, measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete]
          simp only [measureReal_def] at hε2
          linarith [hε2]⟩
        have hseg : evalReal P ∈ openSegment ℝ (evalReal P₁) (evalReal P₂) := by
          rw [mem_openSegment_iff_div]
          refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, ?_⟩
          ext T
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, evalReal_apply]
          rw [convexCombProbMeasure_real_apply, convexCombProbMeasure_real_apply,
            fin3_probMeasure_real_sum P T, Fin.sum_univ_three, Fin.sum_univ_three,
            Fin.sum_univ_three]
          simp only [u₁, u₂, e₀, e₁, e₂, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, measureReal_def, ProbabilityMeasure.coe_mk]
          by_cases h0T : (0 : Fin 3) ∈ T <;>
            by_cases h1T : (1 : Fin 3) ∈ T <;>
            by_cases h2T : (2 : Fin 3) ∈ T <;>
            simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, h0T, h1T, h2T] <;>
            ring
        have hP₁_ne : evalReal P₁ ≠ evalReal P := by
          intro heq
          have h1 := congr_fun heq {1}
          rw [evalReal_apply, evalReal_apply, convexCombProbMeasure_real_apply,
            Fin.sum_univ_three] at h1
          simp only [u₁, e₀, e₁, e₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            measureReal_def, ProbabilityMeasure.coe_mk,
            Measure.dirac_apply' _ MeasurableSet.of_discrete] at h1
          simp only [Set.mem_singleton_iff, Fin.isValue, zero_ne_one,
            Set.indicator_of_notMem, not_false_eq_true, ENNReal.toReal_zero, mul_zero,
            Set.indicator_of_mem, Pi.one_apply, ENNReal.toReal_one, mul_one, Fin.reduceEq,
            zero_add, add_zero] at h1
          linarith
        have hmem := (mem_extremePoints.mp hP.2).2 (evalReal P₁) ⟨P₁, hconv ▸ hP₁_mem, rfl⟩
          (evalReal P₂) ⟨P₂, hconv ▸ hP₂_mem, rfl⟩ hseg
        exact hP₁_ne hmem.1
    · rintro P rfl
      refine ⟨subset_credalConvexHull 𝓟 (Or.inl rfl), ?_⟩
      rw [mem_extremePoints]
      refine ⟨⟨e₀, subset_credalConvexHull 𝓟 (Or.inl rfl), rfl⟩, ?_⟩
      rintro _ ⟨P₁, hP₁, rfl⟩ _ ⟨P₂, hP₂, rfl⟩ hseg
      rw [hconv] at hP₁ hP₂
      rcases mem_openSegment_iff_div.mp hseg with ⟨a, b, ha, hb, hcomb⟩
      have h0 : (a / (a + b)) * (P₁ : Measure (Fin 3)).real {0} +
          (b / (a + b)) * (P₂ : Measure (Fin 3)).real {0} = 1 := by
        have hc := congr_fun hcomb {0}
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, evalReal_apply, he₀_0] using hc
      have hpos : 0 < a + b := by linarith
      have ha' : 0 < a / (a + b) := div_pos ha hpos
      have hb' : 0 < b / (a + b) := div_pos hb hpos
      have hab' : a / (a + b) + b / (a + b) = 1 := by
        rw [← add_div, div_self hpos.ne']
      have hle1 : ∀ Q : ProbabilityMeasure (Fin 3), (Q : Measure (Fin 3)).real {0} ≤ 1 := fun Q ↦
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have h10 : (P₁ : Measure (Fin 3)).real {0} = 1 := by nlinarith [hle1 P₁, hle1 P₂]
      have h20 : (P₂ : Measure (Fin 3)).real {0} = 1 := by nlinarith [hle1 P₁, hle1 P₂]
      have huniq : ∀ Q ∈ 𝓟, (Q : Measure (Fin 3)).real {0} = 1 → Q = e₀ := fun Q hQ hQ0 ↦ by
        rcases hQ with rfl | ⟨hQ1, hQ2⟩
        · rfl
        · have hu := fin3_probMeasure_real_sum Q Set.univ
          rw [probReal_univ, Fin.sum_univ_three] at hu
          simp only [Set.indicator_univ] at hu
          linarith
      rw [huniq P₁ hP₁ h10, huniq P₂ hP₂ h20]
      exact ⟨rfl, rfl⟩
  have hlow0 : credalLowerProb 𝓟 {0} = 0 := by
    apply le_antisymm
    · exact (credalLowerProb_le_of_mem hPhalf_mem {0}).trans hPhalf_0.le
    · exact credalLowerProb_nonneg 𝓟 {0}
  refine ⟨𝓟, ⟨e₀, Or.inl rfl, Phalf, hPhalf_mem, hne⟩, hconv, ?_, ?_⟩
  · rw [hex_eq]; exact ⟨e₀, rfl⟩
  · rw [hlow0, hex_eq, Set.image_singleton, csInf_singleton, he₀_0]
    norm_num

end GenericNoData

/-! ### 2. Topological constriction (`\label{generic-no-data-cor}`, Theorem 4 & Remark 1) -/

section TopologicalConstriction

/-- **Topological boundary weak constriction**: if `(probValues 𝓟 A).Nontrivial`,
`probValues 𝓟 A` is closed in `ℝ`, and `(Pstar : Measure Ω).real A ∈ frontier (probValues 𝓟 A)`,
then `Pstar` weakly uniformly constricts `A`. -/
theorem weakConstrictsPrecise_of_mem_frontier_of_isClosed {Ω : Type*} [MeasurableSpace Ω]
    {𝓟 : Set (ProbabilityMeasure Ω)} {Pstar : ProbabilityMeasure Ω} {A : Set Ω}
    (hnt : (probValues 𝓟 A).Nontrivial) (hcl : IsClosed (probValues 𝓟 A))
    (hfr : (Pstar : Measure Ω).real A ∈ frontier (probValues 𝓟 A)) :
    WeakConstrictsPrecise 𝓟 Pstar A := by
  have h𝓟 : 𝓟.Nonempty := probValues_nonempty.mp hnt.nonempty
  have hmem : (Pstar : Measure Ω).real A ∈ probValues 𝓟 A := hcl.frontier_subset hfr
  have hle1 : credalLowerProb 𝓟 A ≤ (Pstar : Measure Ω).real A := by
    rw [credalLowerProb_eq_sInf_probValues]
    exact csInf_le (bddBelow_probValues 𝓟 A) hmem
  have hle2 : (Pstar : Measure Ω).real A ≤ credalUpperProb 𝓟 A := by
    rw [credalUpperProb_eq_sSup_probValues]
    exact le_csSup (bddAbove_probValues 𝓟 A) hmem
  have hlt : credalLowerProb 𝓟 A < credalUpperProb 𝓟 A :=
    (credalLowerProb_lt_credalUpperProb_iff_nontrivial h𝓟).mpr hnt
  rw [weakConstrictsPrecise_iff]
  rcases eq_or_lt_of_le hle1 with heq1 | hlt1
  · exact Or.inr ⟨hle1, heq1 ▸ hlt⟩
  · exact Or.inl ⟨hlt1, hle2⟩

/-- **Topological interior strict constriction**: if `(Pstar : Measure Ω).real A` lies in the
Euclidean `interior (probValues 𝓟 A)` in `ℝ`, then `Pstar` strictly uniformly constricts `A`. -/
theorem strictConstrictsPrecise_of_mem_interior {Ω : Type*} [MeasurableSpace Ω]
    {𝓟 : Set (ProbabilityMeasure Ω)} {Pstar : ProbabilityMeasure Ω} {A : Set Ω}
    (hint : (Pstar : Measure Ω).real A ∈ interior (probValues 𝓟 A)) :
    StrictConstrictsPrecise 𝓟 Pstar A := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hlo : (Pstar : Measure Ω).real A - ε / 2 ∈ probValues 𝓟 A :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
  have hhi : (Pstar : Measure Ω).real A + ε / 2 ∈ probValues 𝓟 A :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  rw [strictConstrictsPrecise_iff, credalLowerProb_eq_sInf_probValues,
    credalUpperProb_eq_sSup_probValues]
  exact ⟨(csInf_le (bddBelow_probValues 𝓟 A) hlo).trans_lt (by linarith),
    lt_of_lt_of_le (by linarith) (le_csSup (bddAbove_probValues 𝓟 A) hhi)⟩

/-- **Borel measurability of convex probability value sets**: whenever `evalReal '' 𝓟` is convex,
`probValues 𝓟 A` is order-connected in `ℝ`, and hence Borel-measurable
(`MeasurableSet (probValues 𝓟 A)`). -/
theorem measurableSet_probValues_of_convex {Ω : Type*} [MeasurableSpace Ω]
    {𝓟 : Set (ProbabilityMeasure Ω)} (hconv : Convex ℝ (evalReal '' 𝓟)) (A : Set Ω) :
    MeasurableSet (probValues 𝓟 A) := by
  let ev : (Set Ω → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ f A
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have himg : probValues 𝓟 A = ev '' (evalReal '' 𝓟) := by
    ext r
    simp [mem_probValues_iff, ev]
  have hconv' : Convex ℝ (probValues 𝓟 A) := himg ▸ hconv.linear_image ev
  exact hconv'.isPreconnected.ordConnected.measurableSet

/-- **Subspace-topology counterexample**: on `Bool` with `𝓟 = {P | P({true}) ≤ 1 / 2}`, we have
`probValues 𝓟 {true} = [0, 1 / 2]`. In the subspace topology on `[0, 1]`, `0` lies in the
subspace interior of `probValues 𝓟 {true}`, yet `Pstar = dirac false` fails
`StrictConstrictsPrecise 𝓟 Pstar {true}`. -/
theorem counterexample_subspace_interior_unitInterval :
    ∃ (𝓟 : Set (ProbabilityMeasure Bool)) (Pstar : ProbabilityMeasure Bool)
      (hP : (Pstar : Measure Bool).real {true} ∈ Set.Icc (0 : ℝ) 1),
      probValues 𝓟 {true} = Set.Icc (0 : ℝ) (1 / 2) ∧
      (⟨(Pstar : Measure Bool).real {true}, hP⟩ : Set.Icc (0 : ℝ) 1) ∈
        interior ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' probValues 𝓟 {true}) ∧
      ¬ StrictConstrictsPrecise 𝓟 Pstar {true} := by
  let δ₀ : ProbabilityMeasure Bool := ⟨Measure.dirac false, inferInstance⟩
  let δ₁ : ProbabilityMeasure Bool := ⟨Measure.dirac true, inferInstance⟩
  let 𝓟 : Set (ProbabilityMeasure Bool) :=
    {P : ProbabilityMeasure Bool | (P : Measure Bool).real {true} ≤ 1 / 2}
  have hvals : probValues 𝓟 {true} = Set.Icc (0 : ℝ) (1 / 2) := by
    apply Set.Subset.antisymm
    · intro r hr
      rcases mem_probValues_iff.mp hr with ⟨P, hP, rfl⟩
      exact ⟨measureReal_nonneg, hP⟩
    · intro t ht
      rw [mem_probValues_iff]
      let w : Fin 2 → ℝ := ![1 - t, t]
      have hw₀ : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i := fun i _ ↦ by
        fin_cases i <;> [exact sub_nonneg.mpr (ht.2.trans (by norm_num)); exact ht.1]
      have hw₁ : ∑ i ∈ (Finset.univ : Finset (Fin 2)), w i = 1 := by
        rw [Fin.sum_univ_two]; simp [w]
      let Pt : ProbabilityMeasure Bool := convexCombProbMeasure Finset.univ w hw₀ hw₁ ![δ₀, δ₁]
      have hPt_true : (Pt : Measure Bool).real {true} = t := by
        rw [convexCombProbMeasure_real_apply, Fin.sum_univ_two]
        simp [w, δ₀, δ₁, measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete]
      exact ⟨Pt, hPt_true.le.trans ht.2, hPt_true⟩
  have hδ₀_true : (δ₀ : Measure Bool).real {true} = 0 := by
    rw [measureReal_def, ProbabilityMeasure.coe_mk,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp
  have hP0 : (δ₀ : Measure Bool).real {true} ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hδ₀_true]; exact ⟨le_rfl, zero_le_one⟩
  refine ⟨𝓟, δ₀, hP0, hvals, ?_, ?_⟩
  · let U : Set (Set.Icc (0 : ℝ) 1) := (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' Set.Iio (1 / 2)
    have hU_open : IsOpen U := isOpen_Iio.preimage continuous_subtype_val
    have hU_sub : U ⊆ (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' probValues 𝓟 {true} := by
      intro x hx
      rw [hvals]
      exact ⟨x.2.1, hx.le⟩
    exact interior_mono hU_sub (hU_open.interior_eq.symm ▸ by simp [U, hδ₀_true])
  · rw [strictConstrictsPrecise_iff, credalLowerProb_eq_sInf_probValues, hvals,
      csInf_Icc (by norm_num), hδ₀_true]
    simp

/-- If `credalConvexHull 𝓟 = 𝓟`, then `evalReal '' 𝓟` is convex in `Set Ω → ℝ`. -/
theorem convex_evalReal_of_credalConvexHull_eq {Ω : Type*} [MeasurableSpace Ω]
    {𝓟 : Set (ProbabilityMeasure Ω)} (hconv : credalConvexHull 𝓟 = 𝓟) :
    Convex ℝ (evalReal '' 𝓟) := by
  rw [convex_iff_add_mem]; rintro _ ⟨P₁, hP₁, rfl⟩ _ ⟨P₂, hP₂, rfl⟩ a b ha hb hab
  have hw₀ : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ ![a, b] i :=
    fun i _ ↦ by fin_cases i <;> [exact ha; exact hb]
  refine ⟨convexCombProbMeasure Finset.univ ![a, b] hw₀ (by rw [Fin.sum_univ_two]; exact hab)
    ![P₁, P₂], hconv ▸ convexCombProbMeasure_mem_credalConvexHull hw₀ _ (fun i _ ↦ by fin_cases i
      <;> [exact hP₁; exact hP₂]), by rw [evalReal_convexCombProbMeasure, Fin.sum_univ_two]; rfl⟩

/-- Whenever `credalConvexHull 𝓟 = 𝓟`, `probValues 𝓟 A` is Borel-measurable in `ℝ`. -/
theorem measurableSet_probValues_of_credalConvexHull {Ω : Type*} [MeasurableSpace Ω]
    {𝓟 : Set (ProbabilityMeasure Ω)} (hconv : credalConvexHull 𝓟 = 𝓟) (A : Set Ω) :
    MeasurableSet (probValues 𝓟 A) :=
  measurableSet_probValues_of_convex (convex_evalReal_of_credalConvexHull_eq hconv) A

/-- Joint non-vacuity witness on `Bool` for generic no-data and topological constriction. -/
theorem genericNoData_and_topological_nonvacuity_witness :
    let δ₀ : ProbabilityMeasure Bool := ⟨Measure.dirac false, inferInstance⟩
    let δ₁ : ProbabilityMeasure Bool := ⟨Measure.dirac true, inferInstance⟩
    let 𝓟 := credalConvexHull {δ₀, δ₁}; let A : Set Bool := {true}; ∃ Pmid ∈ 𝓟, 𝓟.Nontrivial ∧
      credalConvexHull 𝓟 = 𝓟 ∧ IsClosed (probValues 𝓟 A) ∧ MeasurableSet (probValues 𝓟 A) ∧
      credalExtremePoints 𝓟 = {δ₀, δ₁} ∧ (evalReal '' credalConvexHull 𝓟 ⊆ convexHull ℝ
      (evalReal '' credalExtremePoints 𝓟)) ∧ (δ₀ : Measure Bool).real A ∈ frontier (probValues
      𝓟 A) ∧ WeakConstrictsPrecise 𝓟 δ₀ A ∧ ¬ StrictConstrictsPrecise 𝓟 δ₀ A ∧ (Pmid : Measure
      Bool).real A ∈ interior (probValues 𝓟 A) ∧ StrictConstrictsPrecise 𝓟 Pmid A := by
  intro δ₀ δ₁ 𝓟 A
  have hδ₀ : (δ₀ : Measure Bool).real A = 0 := by rw [measureReal_def]; simp [δ₀, A]
  have hδ₁ : (δ₁ : Measure Bool).real A = 1 := by rw [measureReal_def]; simp [δ₁, A]
  have h01 : ∀ Q : ProbabilityMeasure Bool, (Q : Measure Bool).real A ∈ Set.Icc (0 : ℝ) 1 :=
    fun Q ↦ ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  let mkP (t : ℝ) (ht : t ∈ Set.Icc 0 1) := convexCombProbMeasure Finset.univ ![1 - t, t]
    (fun i _ ↦ by fin_cases i <;> [exact sub_nonneg.mpr ht.2; exact ht.1])
    (by rw [Fin.sum_univ_two]; simp) ![δ₀, δ₁]
  have hmk t ht : mkP t ht ∈ 𝓟 ∧ (mkP t ht : Measure Bool).real A = t ∧ evalReal (mkP t ht) =
      (1 - t) • evalReal δ₀ + t • evalReal δ₁ := ⟨convexCombProbMeasure_mem_credalConvexHull _ _
    (fun i _ ↦ by fin_cases i <;> simp),
    by rw [convexCombProbMeasure_real_apply, Fin.sum_univ_two]; simp [hδ₀, hδ₁],
    by rw [evalReal_convexCombProbMeasure, Fin.sum_univ_two]; rfl⟩
  have hQ (Q : ProbabilityMeasure Bool) : Q = mkP ((Q : Measure Bool).real A) (h01 Q) :=
    ProbabilityMeasure.toMeasure_injective (Measure.ext_of_singleton fun b ↦ by
      rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
        ← measureReal_def, ← measureReal_def]
      cases b <;> [rw [show ({false} : Set Bool) = Aᶜ by ext x; cases x <;> simp [A],
        probReal_compl_eq_one_sub MeasurableSet.of_discrete, probReal_compl_eq_one_sub
        MeasurableSet.of_discrete, (hmk _ (h01 Q)).2.1]; exact (hmk _ (h01 Q)).2.1.symm])
  have hconv : credalConvexHull 𝓟 = 𝓟 := Set.Subset.antisymm
    (fun Q _ ↦ hQ Q ▸ (hmk _ (h01 Q)).1) (subset_credalConvexHull 𝓟)
  have hvals : probValues 𝓟 A = Set.Icc (0 : ℝ) 1 := Set.Subset.antisymm (probValues_subset_Icc 𝓟 A)
    fun t ht ↦ mem_probValues_iff.mpr ⟨mkP t ht, (hmk t ht).1, (hmk t ht).2.1⟩
  have hδ_mem : ∀ P ∈ ({δ₀, δ₁} : Set (ProbabilityMeasure Bool)), P ∈ credalConvexHull 𝓟 :=
    fun _ h ↦ subset_credalConvexHull 𝓟 (subset_credalConvexHull _ h)
  have hex : credalExtremePoints 𝓟 = {δ₀, δ₁} := Set.Subset.antisymm (fun P hP ↦ by
    rcases eq_or_lt_of_le (h01 P).1 with h0 | hp0
    · exact Or.inl (bool_probMeasure_eq_dirac_false h0.symm)
    · rcases eq_or_lt_of_le (h01 P).2 with h1 | hp1
      · exact Or.inr (bool_probMeasure_eq_dirac_true h1)
      · have hm := ((mem_extremePoints.mp hP.2).2 (evalReal δ₀) ⟨δ₀, hδ_mem _ (Or.inl rfl), rfl⟩
          (evalReal δ₁) ⟨δ₁, hδ_mem _ (Or.inr rfl), rfl⟩ (by rw [openSegment_eq_image]; exact
            ⟨_, ⟨hp0, hp1⟩, ((congr_arg evalReal (hQ P)).trans (hmk _ (h01 P)).2.2).symm⟩)).1
        exact absurd (by simpa [hδ₀] using (congr_fun hm A).symm) hp0.ne') (fun P hP ↦ by
    refine ⟨hδ_mem P hP, mem_extremePoints.mpr ⟨⟨_, hδ_mem P hP, rfl⟩, by
      rintro _ ⟨P₁, _, rfl⟩ _ ⟨P₂, _, rfl⟩ hseg; rw [openSegment_eq_image] at hseg; rcases hseg
        with ⟨θ, ⟨hθ0, hθ1⟩, hcomb⟩; have hp₁ := h01 P₁; have hp₂ := h01 P₂; have ht : (1 - θ) *
        (P₁ : Measure Bool).real A + θ * (P₂ : Measure Bool).real A = (P : Measure Bool).real A :=
        by simpa [evalReal_apply] using congr_fun hcomb A
      rcases hP with rfl | rfl <;> [rw [hδ₀] at ht; rw [hδ₁] at ht]
      · refine ⟨congr_arg evalReal (bool_probMeasure_eq_dirac_false ?_), congr_arg evalReal
          (bool_probMeasure_eq_dirac_false ?_)⟩ <;> nlinarith [hp₁.1, hp₂.1]
      · refine ⟨congr_arg evalReal (bool_probMeasure_eq_dirac_true ?_), congr_arg evalReal
          (bool_probMeasure_eq_dirac_true ?_)⟩ <;> nlinarith [hp₁.2, hp₂.2]⟩⟩)
  have hfr : (δ₀ : Measure Bool).real A ∈ frontier (probValues 𝓟 A) := by
    rw [hvals, frontier_Icc zero_le_one, hδ₀]; simp
  let hhalf : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hint : (mkP (1 / 2) hhalf : Measure Bool).real A ∈ interior (probValues 𝓟 A) := by
    rw [hvals, interior_Icc, (hmk _ hhalf).2.1]; exact ⟨by norm_num, by norm_num⟩
  refine ⟨mkP (1 / 2) hhalf, (hmk _ hhalf).1, ⟨δ₀, hconv ▸ hδ_mem _ (Or.inl rfl), δ₁, hconv ▸
    hδ_mem _ (Or.inr rfl), fun h ↦ zero_ne_one (hδ₀.symm.trans (h ▸ hδ₁))⟩, hconv, hvals ▸
    isClosed_Icc, measurableSet_probValues_of_credalConvexHull hconv A, hex,
    evalReal_span_of_credalConvexHull_subset (by rw [hconv, hex]), hfr,
    weakConstrictsPrecise_of_mem_frontier_of_isClosed (hvals ▸ ⟨0, by simp, 1, by simp,
      zero_ne_one⟩) (hvals ▸ isClosed_Icc) hfr,
    (by simp [credalLowerProb_eq_sInf_probValues, hvals, csInf_Icc zero_le_one, hδ₀]),
    hint, strictConstrictsPrecise_of_mem_interior hint⟩

end TopologicalConstriction

/-! ### 3. Halmos' extension via `MeasureTheory.Measure.compProd` (lines 380–390) -/

section HalmosExtension

/-- **Halmos' product measure** `(μ : Measure X) ⊗ₘ κ` for `μ : ProbabilityMeasure X` and a
Markov kernel `κ : ProbabilityTheory.Kernel X Y`. -/
noncomputable def halmosCompProd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (κ : ProbabilityTheory.Kernel X Y) : Measure (X × Y) :=
  (μ : Measure X) ⊗ₘ κ

/-- Definitional unfolding of `halmosCompProd`. -/
theorem halmosCompProd_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (κ : ProbabilityTheory.Kernel X Y) :
    halmosCompProd μ κ = (μ : Measure X) ⊗ₘ κ := by
  rfl

/-- For every measurable `E : Set (X × Y)` and Markov kernel `κ`, the section evaluation map
`x ↦ κ x (Prod.mk x ⁻¹' E)` is measurable. -/
theorem measurable_halmos_section {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    {E : Set (X × Y)} (hE : MeasurableSet E) :
    Measurable fun x ↦ κ x (Prod.mk x ⁻¹' E) :=
  ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hE

/-- `(μ : Measure X) ⊗ₘ κ` is a probability measure on `X × Y` whenever `μ` is a probability
measure and `κ` is a Markov kernel. -/
theorem isProbabilityMeasure_compProd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel κ] :
    IsProbabilityMeasure ((μ : Measure X) ⊗ₘ κ) :=
  ⟨by rw [Measure.compProd_apply_univ, measure_univ]⟩

/-- Evaluation of `((μ : Measure X) ⊗ₘ κ).real E` as a Bochner integral over `μ` for any
measurable `E : Set (X × Y)`. -/
theorem compProd_real_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel κ] {E : Set (X × Y)} (hE : MeasurableSet E) :
    ((μ : Measure X) ⊗ₘ κ).real E = ∫ x, (κ x).real (Prod.mk x ⁻¹' E) ∂(μ : Measure X) := by
  have hfin : ∀ᵐ x ∂(μ : Measure X), κ x (Prod.mk x ⁻¹' E) < ∞ :=
    Filter.Eventually.of_forall fun x ↦ measure_lt_top _ _
  have hm : AEMeasurable (fun x ↦ κ x (Prod.mk x ⁻¹' E)) (μ : Measure X) :=
    (measurable_halmos_section κ hE).aemeasurable
  rw [measureReal_def, Measure.compProd_apply hE, ← integral_toReal hm hfin]
  rfl

/-- Exact formula for `((μ : Measure X) ⊗ₘ κ).real (Set.univ ×ˢ A)` when `A : Set Y` is
measurable. -/
theorem compProd_univ_prod_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel κ] {A : Set Y} (hA : MeasurableSet A) :
    ((μ : Measure X) ⊗ₘ κ).real (Set.univ ×ˢ A) = ∫ x, (κ x).real A ∂(μ : Measure X) := by
  have hpre : ∀ x : X, Prod.mk x ⁻¹' (Set.univ ×ˢ A) = A := fun x ↦ by ext y; simp
  simpa [hpre] using compProd_real_apply μ κ (MeasurableSet.univ.prod hA)

/-- **Measurable-envelope sandwich for Halmos' extension**: for any arbitrary (possibly
non-measurable) subset `A : Set Y` and measurable envelopes `M₁ ⊆ A ⊆ M₂`,
`((μ : Measure X) ⊗ₘ κ).real (Set.univ ×ˢ A)` lies between `∫ x, (κ x).real M₁ ∂μ` and
`∫ x, (κ x).real M₂ ∂μ`. -/
theorem compProd_univ_prod_mem_Icc_of_measurable {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : ProbabilityMeasure X) (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel κ] {A M₁ M₂ : Set Y} (hM₁ : MeasurableSet M₁)
    (hM₂ : MeasurableSet M₂) (h₁ : M₁ ⊆ A) (h₂ : A ⊆ M₂) :
    ((μ : Measure X) ⊗ₘ κ).real (Set.univ ×ˢ A) ∈
      Set.Icc (∫ x, (κ x).real M₁ ∂(μ : Measure X))
        (∫ x, (κ x).real M₂ ∂(μ : Measure X)) := by
  have hprob : IsProbabilityMeasure ((μ : Measure X) ⊗ₘ κ) := isProbabilityMeasure_compProd μ κ
  have htop : ∀ S : Set (X × Y), ((μ : Measure X) ⊗ₘ κ) S ≠ ⊤ := fun S ↦
    ((measure_mono (Set.subset_univ S)).trans_eq hprob.measure_univ).trans_lt ENNReal.one_lt_top
      |>.ne
  rw [← compProd_univ_prod_measurable μ κ hM₁, ← compProd_univ_prod_measurable μ κ hM₂]
  exact ⟨measureReal_mono (Set.prod_mono Subset.rfl h₁) (htop _),
    measureReal_mono (Set.prod_mono Subset.rfl h₂) (htop _)⟩

/-- **Inner/outer measure sandwich for Halmos' extension**: for any `A : Set Y`,
`((μ : Measure X) ⊗ₘ κ).real (Set.univ ×ˢ A)` lies between the supremum of
`∫ x, (κ x).real M₁ ∂μ` over measurable `M₁ ⊆ A` and the infimum of `∫ x, (κ x).real M₂ ∂μ` over
measurable `M₂ ⊇ A`. -/
theorem compProd_univ_prod_mem_Icc_inner_outer {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : ProbabilityMeasure X) (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel κ] (A : Set Y) :
    ((μ : Measure X) ⊗ₘ κ).real (Set.univ ×ˢ A) ∈
      Set.Icc
        (sSup {r : ℝ | ∃ M₁ : Set Y, MeasurableSet M₁ ∧ M₁ ⊆ A ∧
          r = ∫ x, (κ x).real M₁ ∂(μ : Measure X)})
        (sInf {r : ℝ | ∃ M₂ : Set Y, MeasurableSet M₂ ∧ A ⊆ M₂ ∧
          r = ∫ x, (κ x).real M₂ ∂(μ : Measure X)}) := by
  have hne₁ : {r : ℝ | ∃ M₁ : Set Y, MeasurableSet M₁ ∧ M₁ ⊆ A ∧
      r = ∫ x, (κ x).real M₁ ∂(μ : Measure X)}.Nonempty :=
    ⟨0, ∅, MeasurableSet.empty, Set.empty_subset A, by simp⟩
  have hne₂ : {r : ℝ | ∃ M₂ : Set Y, MeasurableSet M₂ ∧ A ⊆ M₂ ∧
      r = ∫ x, (κ x).real M₂ ∂(μ : Measure X)}.Nonempty :=
    ⟨1, Set.univ, MeasurableSet.univ, Set.subset_univ A, by
      simp [probReal_univ, integral_const, smul_eq_mul]⟩
  constructor
  · refine csSup_le hne₁ ?_
    rintro _ ⟨M₁, hM₁, h₁, rfl⟩
    exact (compProd_univ_prod_mem_Icc_of_measurable μ κ hM₁ MeasurableSet.univ h₁
      (Set.subset_univ A)).1
  · refine le_csInf hne₂ ?_
    rintro _ ⟨M₂, hM₂, h₂, rfl⟩
    exact (compProd_univ_prod_mem_Icc_of_measurable μ κ MeasurableSet.empty hM₂
      (Set.empty_subset A) h₂).2

/-- For a constant Markov kernel `Kernel.const X ν` (`IsProbabilityMeasure ν`) and any arbitrary
subset `A : Set Y`, `((μ : Measure X) ⊗ₘ Kernel.const X ν).real (Set.univ ×ˢ A)` lies between the
`ν`-inner measure `1 - ν.real Aᶜ` and the `ν`-outer measure `ν.real A`. -/
theorem compProd_const_univ_prod_mem_Icc {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (ν : Measure Y) [IsProbabilityMeasure ν] (A : Set Y) :
    ((μ : Measure X) ⊗ₘ ProbabilityTheory.Kernel.const X ν).real (Set.univ ×ˢ A) ∈
      Set.Icc (1 - ν.real Aᶜ) (ν.real A) := by
  let M₁ : Set Y := (toMeasurable ν Aᶜ)ᶜ
  let M₂ : Set Y := toMeasurable ν A
  have hM₁ : MeasurableSet M₁ := (measurableSet_toMeasurable ν Aᶜ).compl
  have hM₂ : MeasurableSet M₂ := measurableSet_toMeasurable ν A
  have h₁ : M₁ ⊆ A := by
    intro y hy
    by_contra hya
    exact hy (subset_toMeasurable ν Aᶜ hya)
  have h₂ : A ⊆ M₂ := subset_toMeasurable ν A
  have hsand := compProd_univ_prod_mem_Icc_of_measurable μ
    (ProbabilityTheory.Kernel.const X ν) hM₁ hM₂ h₁ h₂
  have hI₁ : ∫ _x, (ProbabilityTheory.Kernel.const X ν _x).real M₁ ∂(μ : Measure X) =
      1 - ν.real Aᶜ := by
    simp only [ProbabilityTheory.Kernel.const_apply, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
    rw [measureReal_def, measure_compl (measurableSet_toMeasurable ν Aᶜ) (measure_ne_top _ _),
      measure_univ, measure_toMeasurable,
      ENNReal.toReal_sub_of_le (prob_le_one (μ := ν)) ENNReal.one_ne_top,
      ENNReal.toReal_one, measureReal_def]
  have hI₂ : ∫ _x, (ProbabilityTheory.Kernel.const X ν _x).real M₂ ∂(μ : Measure X) =
      ν.real A := by
    simp only [ProbabilityTheory.Kernel.const_apply, integral_const, smul_eq_mul, M₂,
      measureReal_def, measure_toMeasurable]
    rw [measure_univ, ENNReal.toReal_one, one_mul]
  exact ⟨hI₁ ▸ hsand.1, hI₂ ▸ hsand.2⟩

private lemma trim_extension_eq_compProd {X Y : Type*} [mX : MeasurableSpace X]
    [mY : MeasurableSpace Y] (μ : ProbabilityMeasure X) (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel κ]
    {m' : MeasurableSpace (X × Y)} (hm' : mX.prod mY ≤ m')
    (πtilde : @Measure (X × Y) m')
    (hagree : ∀ {S : Set X} {T : Set Y}, MeasurableSet S → MeasurableSet T →
      πtilde (S ×ˢ T) = ((μ : Measure X) ⊗ₘ κ) (S ×ˢ T)) :
    πtilde.trim hm' = (μ : Measure X) ⊗ₘ κ := by
  have hfin : @IsFiniteMeasure (X × Y) (mX.prod mY) (πtilde.trim hm') :=
    ⟨by
      rw [trim_measurableSet_eq hm' (@MeasurableSet.univ (X × Y) (mX.prod mY)),
        ← Set.univ_prod_univ, hagree MeasurableSet.univ MeasurableSet.univ, Set.univ_prod_univ]
      exact (isProbabilityMeasure_compProd μ κ).measure_univ.trans_lt ENNReal.one_lt_top⟩
  refine Measure.ext_prod fun {S T} hS hT ↦ ?_
  rw [trim_measurableSet_eq hm' (hS.prod hT), hagree hS hT]

/-- **Countably additive extension bounds for Halmos' product measure**: for any countably
additive measure `πtilde` on a larger measurable space `m' ≥ mX.prod mY` that agrees with
`(μ : Measure X) ⊗ₘ κ` on measurable product rectangles `S ×ˢ T` and makes `Set.univ ×ˢ A`
measurable, `πtilde.real (Set.univ ×ˢ A)` lies both in
`[1 - ((μ : Measure X) ⊗ₘ κ).real (Set.univ ×ˢ A)ᶜ, ((μ : Measure X) ⊗ₘ κ).real (Set.univ ×ˢ A)]`
and in `[∫ x, (κ x).real M₁ ∂μ, ∫ x, (κ x).real M₂ ∂μ]` for any measurable `M₁ ⊆ A ⊆ M₂`. -/
theorem compProd_extension_univ_prod_mem_Icc {X Y : Type*} [mX : MeasurableSpace X]
    [mY : MeasurableSpace Y] (μ : ProbabilityMeasure X) (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel κ]
    {m' : MeasurableSpace (X × Y)} (hm' : mX.prod mY ≤ m')
    (πtilde : @Measure (X × Y) m')
    (hagree : ∀ {S : Set X} {T : Set Y}, MeasurableSet S → MeasurableSet T →
      πtilde (S ×ˢ T) = ((μ : Measure X) ⊗ₘ κ) (S ×ˢ T))
    {A M₁ M₂ : Set Y} (hA' : MeasurableSet[m'] (Set.univ ×ˢ A))
    (hM₁ : MeasurableSet M₁) (hM₂ : MeasurableSet M₂)
    (h₁ : M₁ ⊆ A) (h₂ : A ⊆ M₂) :
    πtilde.real (Set.univ ×ˢ A) ∈
      Set.Icc (1 - ((μ : Measure X) ⊗ₘ κ).real (Set.univ ×ˢ A)ᶜ)
        (((μ : Measure X) ⊗ₘ κ).real (Set.univ ×ˢ A)) ∧
    πtilde.real (Set.univ ×ˢ A) ∈
      Set.Icc (∫ x, (κ x).real M₁ ∂(μ : Measure X))
        (∫ x, (κ x).real M₂ ∂(μ : Measure X)) := by
  let π₀ : @Measure (X × Y) (mX.prod mY) := (μ : Measure X) ⊗ₘ κ
  have hπ₀_prob : @IsProbabilityMeasure (X × Y) (mX.prod mY) π₀ :=
    isProbabilityMeasure_compProd μ κ
  have htrim : πtilde.trim hm' = π₀ := trim_extension_eq_compProd μ κ hm' πtilde hagree
  have hmeas_eq : ∀ {E : Set (X × Y)}, @MeasurableSet (X × Y) (mX.prod mY) E →
      πtilde E = π₀ E := fun hE ↦ by
    rw [← htrim, trim_measurableSet_eq hm' hE]
  have hπtilde_prob : @IsProbabilityMeasure (X × Y) m' πtilde :=
    ⟨(hmeas_eq (@MeasurableSet.univ (X × Y) (mX.prod mY))).trans
      (@measure_univ (X × Y) (mX.prod mY) π₀ hπ₀_prob)⟩
  have hub_set : ∀ F : Set (X × Y), πtilde.real F ≤ π₀.real F := fun F ↦ by
    have hle : πtilde F ≤ π₀ F :=
      (measure_mono (@subset_toMeasurable (X × Y) (mX.prod mY) π₀ F)).trans_eq
        ((hmeas_eq (@measurableSet_toMeasurable (X × Y) (mX.prod mY) π₀ F)).trans
          (@measure_toMeasurable (X × Y) (mX.prod mY) π₀ F))
    exact ENNReal.toReal_mono (@measure_ne_top (X × Y) (mX.prod mY) π₀ _ F) hle
  have hcompl_real : πtilde.real (Set.univ ×ˢ A) + πtilde.real (Set.univ ×ˢ A)ᶜ = 1 := by
    rw [measureReal_def, measureReal_def,
      @measure_compl (X × Y) m' πtilde (Set.univ ×ˢ A) hA' (@measure_ne_top _ m' πtilde _ _),
      @measure_univ (X × Y) m' πtilde hπtilde_prob,
      ENNReal.toReal_sub_of_le (by
        rw [← @measure_univ (X × Y) m' πtilde hπtilde_prob]
        exact measure_mono (Set.subset_univ _)) ENNReal.one_ne_top,
      ENNReal.toReal_one]
    ring
  have hI₁ : πtilde.real (Set.univ ×ˢ M₁) = ∫ x, (κ x).real M₁ ∂(μ : Measure X) := by
    rw [measureReal_def, hmeas_eq (MeasurableSet.univ.prod hM₁), ← measureReal_def,
      compProd_univ_prod_measurable μ κ hM₁]
  have hI₂ : πtilde.real (Set.univ ×ˢ M₂) = ∫ x, (κ x).real M₂ ∂(μ : Measure X) := by
    rw [measureReal_def, hmeas_eq (MeasurableSet.univ.prod hM₂), ← measureReal_def,
      compProd_univ_prod_measurable μ κ hM₂]
  have htop' : ∀ S : Set (X × Y), πtilde S ≠ ⊤ := fun S ↦ @measure_ne_top _ m' πtilde _ S
  refine ⟨⟨?_, hub_set (Set.univ ×ˢ A)⟩, ⟨?_, ?_⟩⟩
  · have hc := hub_set (Set.univ ×ˢ A)ᶜ
    have hlo : πtilde.real (Set.univ ×ˢ A)ᶜ ≤ ((μ : Measure X) ⊗ₘ κ).real (Set.univ ×ˢ A)ᶜ := hc
    linarith
  · rw [← hI₁]
    exact measureReal_mono (Set.prod_mono Subset.rfl h₁) (htop' _)
  · rw [← hI₂]
    exact measureReal_mono (Set.prod_mono Subset.rfl h₂) (htop' _)

/-- Specialization of `compProd_extension_univ_prod_mem_Icc` to a constant Markov kernel
`Kernel.const X ν` (`IsProbabilityMeasure ν`): any countably additive extension `πtilde` on
`m' ≥ mX.prod mY` making `Set.univ ×ˢ A` measurable assigns `πtilde.real (Set.univ ×ˢ A)` inside
`[1 - ν.real Aᶜ, ν.real A]`. -/
theorem compProd_const_extension_univ_prod_mem_Icc {X Y : Type*}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (ν : Measure Y) [IsProbabilityMeasure ν]
    {m' : MeasurableSpace (X × Y)} (hm' : mX.prod mY ≤ m')
    (πtilde : @Measure (X × Y) m')
    (hagree : ∀ {S : Set X} {T : Set Y}, MeasurableSet S → MeasurableSet T →
      πtilde (S ×ˢ T) = ((μ : Measure X) ⊗ₘ ProbabilityTheory.Kernel.const X ν) (S ×ˢ T))
    {A : Set Y} (hA' : MeasurableSet[m'] (Set.univ ×ˢ A)) :
    πtilde.real (Set.univ ×ˢ A) ∈ Set.Icc (1 - ν.real Aᶜ) (ν.real A) := by
  let M₁ : Set Y := (toMeasurable ν Aᶜ)ᶜ
  let M₂ : Set Y := toMeasurable ν A
  have hM₁ : MeasurableSet M₁ := (measurableSet_toMeasurable ν Aᶜ).compl
  have hM₂ : MeasurableSet M₂ := measurableSet_toMeasurable ν A
  have h₁ : M₁ ⊆ A := by
    intro y hy
    by_contra hya
    exact hy (subset_toMeasurable ν Aᶜ hya)
  have h₂ : A ⊆ M₂ := subset_toMeasurable ν A
  have hsand := (compProd_extension_univ_prod_mem_Icc μ (ProbabilityTheory.Kernel.const X ν)
    hm' πtilde hagree hA' hM₁ hM₂ h₁ h₂).2
  have hI₁ : ∫ _x, (ProbabilityTheory.Kernel.const X ν _x).real M₁ ∂(μ : Measure X) =
      1 - ν.real Aᶜ := by
    simp only [ProbabilityTheory.Kernel.const_apply, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
    rw [measureReal_def, measure_compl (measurableSet_toMeasurable ν Aᶜ) (measure_ne_top _ _),
      measure_univ, measure_toMeasurable,
      ENNReal.toReal_sub_of_le (prob_le_one (μ := ν)) ENNReal.one_ne_top,
      ENNReal.toReal_one, measureReal_def]
  have hI₂ : ∫ _x, (ProbabilityTheory.Kernel.const X ν _x).real M₂ ∂(μ : Measure X) =
      ν.real A := by
    simp only [ProbabilityTheory.Kernel.const_apply, integral_const, smul_eq_mul, M₂,
      measureReal_def, measure_toMeasurable]
    rw [measure_univ, ENNReal.toReal_one, one_mul]
  exact ⟨hI₁ ▸ hsand.1, hI₂ ▸ hsand.2⟩

private lemma trim_bot_dirac_of_nonempty (x₀ : Bool) {S : Set Bool} (hS : S.Nonempty) :
    ((@Measure.dirac Bool ⊥ x₀).trim (le_refl ⊥)).real S = 1 := by
  let ν : @Measure Bool ⊥ := (@Measure.dirac Bool ⊥ x₀).trim (le_refl ⊥)
  have hν_univ : ν Set.univ = 1 := by
    rw [trim_measurableSet_eq (le_refl ⊥) (@MeasurableSet.univ Bool ⊥),
      @Measure.dirac_apply_of_mem Bool ⊥ Set.univ x₀ (Set.mem_univ x₀)]
  obtain ⟨M, hSM, hM, hνM⟩ := @exists_measurable_superset Bool ⊥ ν S
  have hS1 : ν S = 1 := by
    rcases MeasurableSpace.measurableSet_bot_iff.mp hM with rfl | rfl
    · exact absurd (Set.subset_empty_iff.mp hSM) hS.ne_empty
    · exact hνM.symm.trans hν_univ
  rw [measureReal_def, hS1, ENNReal.toReal_one]

/-- **Non-vacuity witness for Halmos' extension**: on `Unit × Bool` where `Bool` carries the
trivial `σ`-algebra `⊥`, the non-measurable event `A = {true}` has strictly separated inner and
outer measures `1 - ν.real Aᶜ = 0 < 1 = ν.real A`, and the discrete extension `πtilde` on
`m' = ⊤` agrees with `(μ : Measure Unit) ⊗ₘ Kernel.const Unit ν` on all measurable product
rectangles while assigning `πtilde.real (Set.univ ×ˢ {true}) = 1 / 2 ∈ (0, 1)`. -/
theorem halmos_nonvacuity_witness :
    ∃ (μ : ProbabilityMeasure Unit) (ν : @Measure Bool ⊥) (_ : @IsProbabilityMeasure Bool ⊥ ν)
      (πtilde : @Measure (Unit × Bool) ⊤),
      @MeasurableSpace.prod Unit Bool inferInstance ⊥ ≤ (⊤ : MeasurableSpace (Unit × Bool)) ∧
      ¬ @MeasurableSet Bool ⊥ ({true} : Set Bool) ∧
      @MeasurableSet (Unit × Bool) ⊤ (Set.univ ×ˢ ({true} : Set Bool)) ∧
      (∀ {S : Set Unit} {T : Set Bool}, MeasurableSet S → @MeasurableSet Bool ⊥ T →
        πtilde (S ×ˢ T) =
          (@Measure.compProd Unit Bool inferInstance ⊥ (μ : Measure Unit)
            (@ProbabilityTheory.Kernel.const Unit Bool inferInstance ⊥ ν)) (S ×ˢ T)) ∧
      1 - ν.real ({true} : Set Bool)ᶜ < ν.real ({true} : Set Bool) ∧
      πtilde.real (Set.univ ×ˢ ({true} : Set Bool)) ∈
        Set.Icc (1 - ν.real ({true} : Set Bool)ᶜ) (ν.real ({true} : Set Bool)) := by
  let μ : ProbabilityMeasure Unit := ⟨Measure.dirac (), inferInstance⟩
  let ν : @Measure Bool ⊥ := (@Measure.dirac Bool ⊥ false).trim (le_refl ⊥)
  have hν_prob : @IsProbabilityMeasure Bool ⊥ ν :=
    ⟨by
      change ((@Measure.dirac Bool ⊥ false).trim (le_refl ⊥)) Set.univ = 1
      rw [trim_measurableSet_eq (le_refl ⊥) (@MeasurableSet.univ Bool ⊥),
        @Measure.dirac_apply_of_mem Bool ⊥ Set.univ false (Set.mem_univ false)]⟩
  let πtilde : @Measure (Unit × Bool) ⊤ :=
    (1 / 2 : ℝ≥0∞) • @Measure.dirac (Unit × Bool) ⊤ ((), true) +
      (1 / 2 : ℝ≥0∞) • @Measure.dirac (Unit × Bool) ⊤ ((), false)
  let κ : @ProbabilityTheory.Kernel Unit Bool inferInstance ⊥ :=
    @ProbabilityTheory.Kernel.const Unit Bool inferInstance ⊥ ν
  have hprob_cp : @IsProbabilityMeasure (Unit × Bool) (@MeasurableSpace.prod Unit Bool _ ⊥)
      (@Measure.compProd Unit Bool _ ⊥ (μ : Measure Unit) κ) :=
    @isProbabilityMeasure_compProd Unit Bool _ ⊥ μ κ _
  have hπ_univ : πtilde Set.univ = 1 := by
    dsimp only [πtilde]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      @Measure.dirac_apply_of_mem _ ⊤ Set.univ ((), true) (Set.mem_univ _),
      @Measure.dirac_apply_of_mem _ ⊤ Set.univ ((), false) (Set.mem_univ _),
      mul_one, one_div, ENNReal.inv_two_add_inv_two]
  have hν_true : ν.real ({true} : Set Bool) = 1 :=
    trim_bot_dirac_of_nonempty false ⟨true, rfl⟩
  have hν_compl : ν.real ({true} : Set Bool)ᶜ = 1 :=
    trim_bot_dirac_of_nonempty false ⟨false, by simp⟩
  have hπ_A : πtilde.real (Set.univ ×ˢ ({true} : Set Bool)) = 1 / 2 := by
    have hval : πtilde (Set.univ ×ˢ ({true} : Set Bool)) = 1 / 2 := by
      dsimp only [πtilde]
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        @Measure.dirac_apply_of_mem _ ⊤ (Set.univ ×ˢ ({true} : Set Bool)) ((), true) (by simp),
        @Measure.dirac_apply' _ ⊤ (Set.univ ×ˢ ({true} : Set Bool)) ((), false) trivial,
        Set.indicator_of_notMem (by simp), mul_one, mul_zero, add_zero]
    rw [measureReal_def, hval, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  refine ⟨μ, ν, hν_prob, πtilde, le_top, ?_, trivial, ?_, ?_, ?_⟩
  · intro hm
    rcases MeasurableSpace.measurableSet_bot_iff.mp hm with heq | heq
    · exact Set.singleton_ne_empty true heq
    · have : false ∈ ({true} : Set Bool) := heq ▸ trivial
      simp at this
  · intro S T hS hT
    rcases MeasurableSpace.measurableSet_bot_iff.mp hT with rfl | rfl
    · simp
    · by_cases h0 : () ∈ S
      · have hS_univ : S = Set.univ := by
          ext u
          cases u
          simp [h0]
        rw [hS_univ, Set.univ_prod_univ, hπ_univ,
          @measure_univ _ (@MeasurableSpace.prod Unit Bool _ ⊥) _ hprob_cp]
      · have hS_emp : S = ∅ := by
          ext u
          cases u
          simp [h0]
        simp [hS_emp]
  · rw [hν_true, hν_compl]
    norm_num
  · rw [hν_true, hν_compl, hπ_A]
    norm_num

end HalmosExtension

end Papers.arxiv_2301_05655
