module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Tong Harris, Pierre-David
   Letourneau, Dalton Jones, M. Harper Langston, "An Efficient Framework for Global Non-Convex
   Polynomial Optimization with Algebraic Constraints", arXiv:2311.02037,
   https://arxiv.org/abs/2311.02037. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.IntervalMoment
public import Papers.arxiv_2311_02037.MeasureSupport
public import Papers.arxiv_2311_02037.MomentFormulation

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Product-Measure Extensions on the Hypercube and Algebraic Subcubes

Realization of truncated moment sequences by regular Borel product probability measures on
`[-1, 1]^D` and on algebraic subsets `algebraicSubcube g`, single-component normalization, and
feasible-set equivalence for the full-rank Burer–Monteiro reformulation.

## Main declarations

* `integral_mvPolynomial_eq_singleMomentEval`: polynomial expectation identity for finite product
  measures concentrated on `[-1, 1]^D` matching truncated moments up to degree `2 * d`.
* `exists_product_measure_hypercube`: realization of coordinatewise normalized 1D moment
  vectors with positive semidefinite Hankel and `(1 - x_i^2)`-localizing matrices by regular
  Borel product probability measures on `[-1, 1]^D`.
* `exists_product_measure_algebraicSubcube`: concentration of the product measure on
  `algebraicSubcube g` when `singleMomentEval v (g j ^ 2) = 0` for `deg(g j) ≤ d`.
* `normalizedComponent`, `normalizedComponent_mem_reformulationFeasible`,
  `reformulationObj_normalizedComponent`, `reformulationObj_eq_sum_compMass_mul`, and
  `exists_component_measure_algebraicSubcube`: normalization and product-measure realization of
  positive-mass components in `ReformulationFeasible`.
* `singleMomentEval_sq_nonneg_of_posSemidef`,
  `momentEval_sq_eq_zero_iff_forall_singleMomentEval_sq_eq_zero`,
  `mem_reformulationFeasible_iff_exists_mem_burerMonteiroFeasible`, and
  `fst_image_burerMonteiroFeasible`: equivalence between the `J` summed algebraic constraints
  of the Burer–Monteiro formulation and `ReformulationFeasible`.

## Source correspondence

Formalizes `arXiv:2311.02037v1` (`main.tex`), Sections 2.3, 3.1,
and Appendix A:
* Proposition 6 (`\label{prop:measureextension}`, Appendix A):
  `exists_product_measure_hypercube`.
* Proposition 1 (`\label{prop:measure_extension_generalized}`, Section 2.3 and Appendix A):
  `exists_product_measure_algebraicSubcube`.
* Theorem 3 (`\label{thm:globalmin}`, Section 2.3): `normalizedComponent`,
  `normalizedComponent_mem_reformulationFeasible`, and `reformulationObj_eq_sum_compMass_mul`.
* Section 3.1, Problem (24) and Table 1:
  `mem_reformulationFeasible_iff_exists_mem_burerMonteiroFeasible` and
  `fst_image_burerMonteiroFeasible`.

## Formalization Notes

None.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2311_02037

open Filter MeasureTheory Set
open scoped Matrix Topology ENNReal

section MomentIntegration

private lemma le_two_mul_of_mem_supp_of_totalDegree_le {D d : ℕ}
    {q : MvPolynomial (Fin D) ℝ} (hq : q.totalDegree ≤ 2 * d)
    {n : Fin D →₀ ℕ} (hn : n ∈ q.support) (i : Fin D) :
    n i ≤ 2 * d := by
  have hi : n i ≤ n.degree := by
    rw [Finsupp.degree_eq_sum]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact hi.trans ((MvPolynomial.le_totalDegree hn).trans hq)

private lemma continuous_finset_prod_real {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- If a finite measure `π` on `Fin D → ℝ` is concentrated on `unitHypercube D` and matches all
monomial moments `∏ i, x i ^ n i` of a product-moment vector `v` for `n i ≤ 2 * d`, then for any
polynomial `q` of total degree at most `2 * d`, `∫ x, MvPolynomial.eval x q ∂π` equals
`singleMomentEval v q`. -/
theorem integral_mvPolynomial_eq_singleMomentEval {D d : ℕ} {π : Measure (Fin D → ℝ)}
    [IsFiniteMeasure π] (hπ_cube : π (unitHypercube D)ᶜ = 0)
    {v : Fin D → Fin (2 * d + 1) → ℝ}
    (hmom : ∀ n : Fin D → ℕ, (hn : ∀ i, n i ≤ 2 * d) →
      ∫ x : Fin D → ℝ, (∏ i, x i ^ n i) ∂π = ∏ i, v i ⟨n i, Nat.lt_succ_of_le (hn i)⟩)
    {q : MvPolynomial (Fin D) ℝ} (hq : q.totalDegree ≤ 2 * d) :
    ∫ x : Fin D → ℝ, MvPolynomial.eval x q ∂π = singleMomentEval v q := by
  have hmon_int : ∀ n : Fin D →₀ ℕ,
      Integrable (fun x : Fin D → ℝ ↦ q.coeff n * ∏ i : Fin D, x i ^ n i) π := by
    intro n
    have hcont : Continuous (fun x : Fin D → ℝ ↦ q.coeff n * ∏ i : Fin D, x i ^ n i) :=
      continuous_const.mul (continuous_finset_prod_real Finset.univ
        fun i _ ↦ (continuous_apply i).pow _)
    exact integrable_of_continuous_of_unitHypercube hπ_cube hcont
  have hq_eq : (fun x : Fin D → ℝ ↦ MvPolynomial.eval x q) =
      fun x : Fin D → ℝ ↦ ∑ n ∈ q.support, q.coeff n * ∏ i : Fin D, x i ^ n i := by
    ext x
    conv_lhs => rw [q.as_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rw [hq_eq, integral_finsetSum q.support fun n _ ↦ hmon_int n, singleMomentEval_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hdeg : ∀ i, n i ≤ 2 * d := le_two_mul_of_mem_supp_of_totalDegree_le hq hn
  rw [integral_const_mul, hmom n hdeg, prodMoment_eq_prod_of_le v hdeg]

/-- Set-integral version of `integral_mvPolynomial_eq_singleMomentEval` over `unitHypercube D`. -/
theorem setIntegral_unitHypercube_mvPolynomial_eq_singleMomentEval {D d : ℕ}
    {π : Measure (Fin D → ℝ)} [IsFiniteMeasure π] (hπ_cube : π (unitHypercube D)ᶜ = 0)
    {v : Fin D → Fin (2 * d + 1) → ℝ}
    (hmom : ∀ n : Fin D → ℕ, (hn : ∀ i, n i ≤ 2 * d) →
      ∫ x : Fin D → ℝ, (∏ i, x i ^ n i) ∂π = ∏ i, v i ⟨n i, Nat.lt_succ_of_le (hn i)⟩)
    {q : MvPolynomial (Fin D) ℝ} (hq : q.totalDegree ≤ 2 * d) :
    ∫ x in unitHypercube D, MvPolynomial.eval x q ∂π = singleMomentEval v q := by
  have hae : unitHypercube D =ᵐ[π] (Set.univ : Set (Fin D → ℝ)) := ae_eq_univ.2 hπ_cube
  rw [setIntegral_congr_set hae, setIntegral_univ]
  exact integral_mvPolynomial_eq_singleMomentEval hπ_cube hmom hq

/-- Set-integral version of `integral_mvPolynomial_eq_singleMomentEval` over `algebraicSubcube g`
when `π (algebraicSubcube g)ᶜ = 0`. -/
theorem setIntegral_algebraicSubcube_mvPolynomial_eq_singleMomentEval {D d J : ℕ}
    {π : Measure (Fin D → ℝ)} [IsFiniteMeasure π] (hπ_cube : π (unitHypercube D)ᶜ = 0)
    {g : Fin J → MvPolynomial (Fin D) ℝ} (hπ_sub : π (algebraicSubcube g)ᶜ = 0)
    {v : Fin D → Fin (2 * d + 1) → ℝ}
    (hmom : ∀ n : Fin D → ℕ, (hn : ∀ i, n i ≤ 2 * d) →
      ∫ x : Fin D → ℝ, (∏ i, x i ^ n i) ∂π = ∏ i, v i ⟨n i, Nat.lt_succ_of_le (hn i)⟩)
    {q : MvPolynomial (Fin D) ℝ} (hq : q.totalDegree ≤ 2 * d) :
    ∫ x in algebraicSubcube g, MvPolynomial.eval x q ∂π = singleMomentEval v q := by
  have hae : algebraicSubcube g =ᵐ[π] (Set.univ : Set (Fin D → ℝ)) := ae_eq_univ.2 hπ_sub
  rw [setIntegral_congr_set hae, setIntegral_univ]
  exact integral_mvPolynomial_eq_singleMomentEval hπ_cube hmom hq

end MomentIntegration

section MeasureExtensions

/-- Hypercube product-measure realization: if `v : Fin D → Fin (2 * d + 1) → ℝ` satisfies
`v i 0 = 1`, `momentMatrix1D d (v i) ⪰ 0`, and `localizingMomentMatrix1D d (v i) (1 - X ^ 2) ⪰ 0`
for all `i : Fin D`, then there exist regular Borel probability measures `μ i` on `ℝ`
concentrated on `[-1, 1]` whose product `Measure.pi μ` is a regular Borel probability measure
concentrated on `unitHypercube D` matching all multi-index moments up to coordinatewise degree
`2 * d`. -/
theorem exists_product_measure_hypercube {D d : ℕ} {v : Fin D → Fin (2 * d + 1) → ℝ}
    (hv0 : ∀ i, v i 0 = 1)
    (hM : ∀ i, (momentMatrix1D d (v i)).PosSemidef)
    (hL : ∀ i, (localizingMomentMatrix1D d (v i) (1 - Polynomial.X ^ 2)).PosSemidef) :
    ∃ μ : Fin D → Measure ℝ,
      (∀ i, IsProbabilityMeasure (μ i) ∧ (μ i).Regular ∧ μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0) ∧
        IsProbabilityMeasure (Measure.pi μ) ∧ (Measure.pi μ).Regular ∧
          Measure.pi μ (unitHypercube D) = 1 ∧
          Measure.pi μ (unitHypercube D)ᶜ = 0 ∧
          (Measure.pi μ).support ⊆ unitHypercube D ∧
            (∀ n : Fin D → ℕ, (hn : ∀ i, n i ≤ 2 * d) →
              ∫ x : Fin D → ℝ, (∏ i, x i ^ n i) ∂(Measure.pi μ) =
                ∏ i, v i ⟨n i, Nat.lt_succ_of_le (hn i)⟩) ∧
            (∀ q : MvPolynomial (Fin D) ℝ, q.totalDegree ≤ 2 * d →
              ∫ x in unitHypercube D, MvPolynomial.eval x q ∂(Measure.pi μ) =
                singleMomentEval v q) := by
  have hs0 : ∀ i, extendMomentSeq (v i) 0 = 1 := fun i ↦ by
    rw [extendMomentSeq_zero, hv0 i]
  have hM' : ∀ i, (MeasureTheory.hankelMatrix (extendMomentSeq (v i)) (d + 1)).PosSemidef :=
    fun i ↦ by simpa only [momentMatrix1D_def] using hM i
  have hL' : ∀ i,
      (Optimization.SumOfSquares.localizingHankelMatrix
        (extendMomentSeq (v i)) (1 - Polynomial.X ^ 2) d).PosSemidef :=
    fun i ↦ by simpa only [localizingMomentMatrix1D_def] using hL i
  obtain ⟨μ, hμ_i, hpi_prob, hpi_reg, hpi_compl, hpi_mom⟩ :=
    Optimization.SumOfSquares.exists_pi_probMeasure_negOne_one_moments_eq d hs0 hM' hL'
  rw [← unitHypercube_def] at hpi_compl
  have hpi_one : Measure.pi μ (unitHypercube D) = 1 := by
    have hcomp := measure_compl (measurableSet_unitHypercube D) (measure_ne_top (Measure.pi μ) _)
    have hle : Measure.pi μ (unitHypercube D) ≤ 1 :=
      (measure_mono (subset_univ _)).trans_eq measure_univ
    rw [hpi_compl, measure_univ, eq_comm, tsub_eq_zero_iff_le] at hcomp
    exact le_antisymm hle hcomp
  have hpi_supp : (Measure.pi μ).support ⊆ unitHypercube D :=
    Measure.support_subset_of_isClosed (isClosed_unitHypercube D) (mem_ae_iff.mpr hpi_compl)
  have hmom_fin : ∀ n : Fin D → ℕ, (hn : ∀ i, n i ≤ 2 * d) →
      ∫ x : Fin D → ℝ, (∏ i, x i ^ n i) ∂(Measure.pi μ) =
        ∏ i, v i ⟨n i, Nat.lt_succ_of_le (hn i)⟩ := by
    intro n hn
    rw [hpi_mom n hn]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact extendMomentSeq_of_le_two_mul (v i) (hn i)
  refine ⟨μ, hμ_i, hpi_prob, hpi_reg, hpi_one, hpi_compl, hpi_supp, hmom_fin, fun q hq ↦ ?_⟩
  exact setIntegral_unitHypercube_mvPolynomial_eq_singleMomentEval hpi_compl hmom_fin hq

/-- Algebraic-subcube product-measure realization: if `v : Fin D → Fin (2 * d + 1) → ℝ`
satisfies `v i 0 = 1`, `momentMatrix1D d (v i) ⪰ 0`,
`localizingMomentMatrix1D d (v i) (1 - X ^ 2) ⪰ 0`, and `singleMomentEval v (g j ^ 2) = 0` for
constraint polynomials `g j` of degree at most `d`, then there exist regular Borel probability
measures `μ i` on `ℝ` concentrated on `[-1, 1]` whose product `Measure.pi μ` is a regular Borel
probability measure supported on `algebraicSubcube g` with `Measure.pi μ (algebraicSubcube g) = 1`
and `(Measure.pi μ).support ⊆ algebraicSubcube g`, matching all multi-index moments up to
coordinatewise degree `2 * d`. -/
theorem exists_product_measure_algebraicSubcube {D d J : ℕ}
    {g : Fin J → MvPolynomial (Fin D) ℝ} (hg : ∀ j, (g j).totalDegree ≤ d)
    {v : Fin D → Fin (2 * d + 1) → ℝ} (hv0 : ∀ i, v i 0 = 1)
    (hM : ∀ i, (momentMatrix1D d (v i)).PosSemidef)
    (hL : ∀ i, (localizingMomentMatrix1D d (v i) (1 - Polynomial.X ^ 2)).PosSemidef)
    (hconstr : ∀ j, singleMomentEval v (g j ^ 2) = 0) :
    ∃ μ : Fin D → Measure ℝ,
      (∀ i, IsProbabilityMeasure (μ i) ∧ (μ i).Regular ∧ μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0) ∧
        IsProbabilityMeasure (Measure.pi μ) ∧ (Measure.pi μ).Regular ∧
          Measure.pi μ (algebraicSubcube g) = 1 ∧
          Measure.pi μ (algebraicSubcube g)ᶜ = 0 ∧
          (Measure.pi μ).support ⊆ algebraicSubcube g ∧
            (∀ n : Fin D → ℕ, (hn : ∀ i, n i ≤ 2 * d) →
              ∫ x : Fin D → ℝ, (∏ i, x i ^ n i) ∂(Measure.pi μ) =
                ∏ i, v i ⟨n i, Nat.lt_succ_of_le (hn i)⟩) ∧
            (∀ q : MvPolynomial (Fin D) ℝ, q.totalDegree ≤ 2 * d →
              ∫ x in unitHypercube D, MvPolynomial.eval x q ∂(Measure.pi μ) =
                singleMomentEval v q) ∧
            (∀ q : MvPolynomial (Fin D) ℝ, q.totalDegree ≤ 2 * d →
              ∫ x in algebraicSubcube g, MvPolynomial.eval x q ∂(Measure.pi μ) =
                singleMomentEval v q) := by
  obtain ⟨μ, hμ_i, hpi_prob, hpi_reg, _, hpi_compl, _, hmom_fin, hset_cube⟩ :=
    exists_product_measure_hypercube hv0 hM hL
  have hsq_zero :
      ∀ j : Fin J, ∫ x : Fin D → ℝ, MvPolynomial.eval x (g j) ^ 2 ∂(Measure.pi μ) = 0 := by
    intro j
    have hdeg : (g j ^ 2).totalDegree ≤ 2 * d :=
      (MvPolynomial.totalDegree_pow (g j) 2).trans (Nat.mul_le_mul_left 2 (hg j))
    have heval_sq :
        (fun x : Fin D → ℝ ↦ MvPolynomial.eval x (g j) ^ 2) =
          fun x : Fin D → ℝ ↦ MvPolynomial.eval x (g j ^ 2) := by
      ext x; simp
    rw [heval_sq, integral_mvPolynomial_eq_singleMomentEval hpi_compl hmom_fin hdeg, hconstr j]
  obtain ⟨hsub_one, hsub_supp⟩ :=
    measure_algebraicSubcube_eq_one_of_integral_sq_eq_zero hpi_compl g hsq_zero
  have hsub_compl : Measure.pi μ (algebraicSubcube g)ᶜ = 0 :=
    measure_compl_algebraicSubcube_eq_zero_of_integral_sq_eq_zero hpi_compl g hsq_zero
  refine ⟨μ, hμ_i, hpi_prob, hpi_reg, hsub_one, hsub_compl, hsub_supp, hmom_fin, hset_cube,
    fun q hq ↦ ?_⟩
  exact setIntegral_algebraicSubcube_mvPolynomial_eq_singleMomentEval hpi_compl hsub_compl
    hmom_fin hq

end MeasureExtensions

section ComponentNormalization

/-- The normalized single-component sum-of-product moment vector
`{scaleFirstCoord (compMass (μ l))⁻¹ (μ l), 0, ..., 0}` placed in slot `0`. -/
noncomputable def normalizedComponent {D d L : ℕ} [NeZero L]
    (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) (l : Fin L) :
    Fin L → Fin D → Fin (2 * d + 1) → ℝ :=
  fun m ↦ if m = 0 then scaleFirstCoord (compMass (μ l))⁻¹ (μ l) else 0

/-- Definitional unfolding of `normalizedComponent`. -/
theorem normalizedComponent_def {D d L : ℕ} [NeZero L]
    (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) (l : Fin L) :
    normalizedComponent μ l =
      fun m ↦ if m = 0 then scaleFirstCoord (compMass (μ l))⁻¹ (μ l) else 0 := by rfl

/-- Component evaluation formula for `normalizedComponent`. -/
@[simp, grind =]
theorem normalizedComponent_apply {D d L : ℕ} [NeZero L]
    (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) (l m : Fin L) :
    normalizedComponent μ l m =
      if m = 0 then scaleFirstCoord (compMass (μ l))⁻¹ (μ l) else 0 := by rfl

/-- Slot `0` of `normalizedComponent μ l` is `scaleFirstCoord (compMass (μ l))⁻¹ (μ l)`. -/
theorem normalizedComponent_zero {D d L : ℕ} [NeZero L]
    (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) (l : Fin L) :
    normalizedComponent μ l 0 = scaleFirstCoord (compMass (μ l))⁻¹ (μ l) := by
  simp

/-- Every nonzero slot `m ≠ 0` of `normalizedComponent μ l` vanishes. -/
theorem normalizedComponent_ne_zero {D d L : ℕ} [NeZero L]
    (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) (l : Fin L) {m : Fin L} (hm : m ≠ 0) :
    normalizedComponent μ l m = 0 := by
  simp [hm]

/-- If `μ ∈ ReformulationFeasible D d L J g`, `0 < D`, and `compMass (μ l) ≠ 0`, then
`normalizedComponent μ l` is also feasible in `ReformulationFeasible D d L J g`. -/
theorem normalizedComponent_mem_reformulationFeasible {D d L J : ℕ} [NeZero L] (hD : 0 < D)
    {g : Fin J → MvPolynomial (Fin D) ℝ} {μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ}
    (hμ : μ ∈ ReformulationFeasible D d L J g) {l : Fin L} (hα : compMass (μ l) ≠ 0) :
    normalizedComponent μ l ∈ ReformulationFeasible D d L J g := by
  rcases (mem_reformulationFeasible_iff g μ).mp hμ with ⟨hM, hL, hg, _⟩
  have hα_pos : 0 < compMass (μ l) :=
    lt_of_le_of_ne (compMass_nonneg (hM l)) (Ne.symm hα)
  have hinv_nonneg : 0 ≤ (compMass (μ l))⁻¹ := inv_nonneg.mpr hα_pos.le
  rw [mem_reformulationFeasible_iff]
  refine ⟨fun m i ↦ ?_, fun m i ↦ ?_, fun m j ↦ ?_, ?_⟩
  · by_cases hm : m = 0
    · subst hm
      rw [normalizedComponent_zero, scaleFirstCoord_apply]
      split_ifs
      · exact posSemidef_momentMatrix1D_smul hinv_nonneg (hM l i)
      · exact hM l i
    · rw [normalizedComponent_ne_zero μ l hm, Pi.zero_apply]
      exact posSemidef_momentMatrix1D_zero d
  · by_cases hm : m = 0
    · subst hm
      rw [normalizedComponent_zero, scaleFirstCoord_apply]
      split_ifs
      · exact posSemidef_localizingMomentMatrix1D_smul hinv_nonneg (hL l i)
      · exact hL l i
    · rw [normalizedComponent_ne_zero μ l hm, Pi.zero_apply]
      exact posSemidef_localizingMomentMatrix1D_zero d (1 - Polynomial.X ^ 2)
  · by_cases hm : m = 0
    · subst hm
      rw [normalizedComponent_zero, singleMomentEval_scaleFirstCoord hD, hg l j, mul_zero]
    · rw [normalizedComponent_ne_zero μ l hm, singleMomentEval_def]
      exact Finset.sum_eq_zero fun n _ ↦ by rw [prodMoment_zero_vec hD n, mul_zero]
  · rw [sumProdMoment_def, Finset.sum_eq_single 0]
    · rw [normalizedComponent_zero, ← compMass_eq_prodMoment_zero,
        compMass_scaleFirstCoord hD, inv_mul_cancel₀ hα]
    · intro m _ hm
      rw [normalizedComponent_ne_zero μ l hm, prodMoment_zero_vec hD]
    · intro h0
      exact absurd (Finset.mem_univ 0) h0

/-- For `0 < D` and `compMass (μ l) ≠ 0`, the objective at `normalizedComponent μ l` equals
`(compMass (μ l))⁻¹ * singleMomentEval (μ l) p`. -/
theorem reformulationObj_normalizedComponent {D d L : ℕ} [NeZero L] (hD : 0 < D)
    (p : MvPolynomial (Fin D) ℝ) (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) (l : Fin L) :
    reformulationObj p (normalizedComponent μ l) =
      (compMass (μ l))⁻¹ * singleMomentEval (μ l) p := by
  rw [reformulationObj_apply, momentEval_eq_sum_singleMomentEval, Finset.sum_eq_single 0]
  · rw [normalizedComponent_zero, singleMomentEval_scaleFirstCoord hD]
  · intro m _ hm
    rw [normalizedComponent_ne_zero μ l hm, singleMomentEval_def]
    exact Finset.sum_eq_zero fun n _ ↦ by rw [prodMoment_zero_vec hD n, mul_zero]
  · intro h0
    exact absurd (Finset.mem_univ 0) h0

/-- For any feasible point `μ ∈ ReformulationFeasible D d L J g` with `0 < D`, the objective
`reformulationObj p μ` decomposes as the convex combination of
`reformulationObj p (normalizedComponent μ l)` over all components `l` with `compMass (μ l) ≠ 0`. -/
theorem reformulationObj_eq_sum_compMass_mul {D d L J : ℕ} [NeZero L] (hD : 0 < D)
    {g : Fin J → MvPolynomial (Fin D) ℝ} (p : MvPolynomial (Fin D) ℝ)
    {μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ}
    (hμ : μ ∈ ReformulationFeasible D d L J g) :
    reformulationObj p μ =
      ∑ l : Fin L, if compMass (μ l) ≠ 0 then
        compMass (μ l) * reformulationObj p (normalizedComponent μ l) else 0 := by
  rcases (mem_reformulationFeasible_iff g μ).mp hμ with ⟨hM, hL, _, _⟩
  rw [reformulationObj_apply, momentEval_eq_sum_singleMomentEval]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs with hα
  · rw [reformulationObj_normalizedComponent hD p μ l, mul_inv_cancel_left₀ hα]
  · push Not at hα
    exact singleMomentEval_eq_zero_of_compMass_eq_zero (hM l) (hL l) hα p

/-- Coordinatewise normalization `w_i = (v_{i, 0})⁻¹ • v_i` of a product-measure moment vector
`v : Fin D → Fin (2 * d + 1) → ℝ`. -/
noncomputable def normalizeAllCoords {D d : ℕ} (v : Fin D → Fin (2 * d + 1) → ℝ) :
    Fin D → Fin (2 * d + 1) → ℝ :=
  fun i ↦ (v i 0)⁻¹ • v i

/-- Definitional unfolding of `normalizeAllCoords`. -/
theorem normalizeAllCoords_def {D d : ℕ} (v : Fin D → Fin (2 * d + 1) → ℝ) :
    normalizeAllCoords v = fun i ↦ (v i 0)⁻¹ • v i := by rfl

/-- Component evaluation formula for `normalizeAllCoords`. -/
@[simp, grind =]
theorem normalizeAllCoords_apply {D d : ℕ} (v : Fin D → Fin (2 * d + 1) → ℝ) (i : Fin D) :
    normalizeAllCoords v i = (v i 0)⁻¹ • v i := by rfl

/-- When `v i 0 ≠ 0`, `(normalizeAllCoords v i) 0 = 1`. -/
theorem normalizeAllCoords_zero_eq_one {D d : ℕ} {v : Fin D → Fin (2 * d + 1) → ℝ}
    {i : Fin D} (hi : v i 0 ≠ 0) :
    normalizeAllCoords v i 0 = 1 := by
  simp [inv_mul_cancel₀ hi]

/-- `prodMoment (normalizeAllCoords v) n = (compMass v)⁻¹ * prodMoment v n`. -/
theorem prodMoment_normalizeAllCoords {D d : ℕ} (v : Fin D → Fin (2 * d + 1) → ℝ)
    (n : Fin D →₀ ℕ) :
    prodMoment (normalizeAllCoords v) n = (compMass v)⁻¹ * prodMoment v n := by
  simp only [prodMoment_def, normalizeAllCoords_apply, extendMomentSeq_smul_apply,
    Finset.prod_mul_distrib, compMass_def, Finset.prod_inv_distrib]

/-- `singleMomentEval (normalizeAllCoords v) q = (compMass v)⁻¹ * singleMomentEval v q`. -/
theorem singleMomentEval_normalizeAllCoords {D d : ℕ} (v : Fin D → Fin (2 * d + 1) → ℝ)
    (q : MvPolynomial (Fin D) ℝ) :
    singleMomentEval (normalizeAllCoords v) q = (compMass v)⁻¹ * singleMomentEval v q := by
  simp only [singleMomentEval_def, prodMoment_normalizeAllCoords v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ by ring

/-- Every positive-mass component `l` of a feasible point `μ ∈ ReformulationFeasible D d L J g`
admits regular Borel probability measures `ν i` on `[-1, 1]` whose product `Measure.pi ν` is
concentrated on `algebraicSubcube g`, matches all normalized monomial moments up to degree
`2 * d`, and integrates `q` to `reformulationObj q (normalizedComponent μ l)`. -/
theorem exists_component_measure_algebraicSubcube {D d L J : ℕ} [NeZero L] (hD : 0 < D)
    {g : Fin J → MvPolynomial (Fin D) ℝ} (hg : ∀ j, (g j).totalDegree ≤ d)
    {μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ}
    (hμ : μ ∈ ReformulationFeasible D d L J g) {l : Fin L} (hα : compMass (μ l) ≠ 0) :
    ∃ ν : Fin D → Measure ℝ,
      (∀ i, IsProbabilityMeasure (ν i) ∧ (ν i).Regular ∧ ν i (Set.Icc (-1 : ℝ) 1)ᶜ = 0) ∧
        IsProbabilityMeasure (Measure.pi ν) ∧ (Measure.pi ν).Regular ∧
          Measure.pi ν (algebraicSubcube g) = 1 ∧
          Measure.pi ν (algebraicSubcube g)ᶜ = 0 ∧
          (Measure.pi ν).support ⊆ algebraicSubcube g ∧
            (∀ n : Fin D → ℕ, (hn : ∀ i, n i ≤ 2 * d) →
              ∫ x : Fin D → ℝ, (∏ i, x i ^ n i) ∂(Measure.pi ν) =
                (compMass (μ l))⁻¹ * ∏ i, μ l i ⟨n i, Nat.lt_succ_of_le (hn i)⟩) ∧
            ∀ q : MvPolynomial (Fin D) ℝ, q.totalDegree ≤ 2 * d →
              ∫ x in algebraicSubcube g, MvPolynomial.eval x q ∂(Measure.pi ν) =
                reformulationObj q (normalizedComponent μ l) := by
  rcases (mem_reformulationFeasible_iff g μ).mp hμ with ⟨hM, hL, hg_eq, _⟩
  have hvi0_ne : ∀ i : Fin D, μ l i 0 ≠ 0 := by
    intro i hi
    apply hα
    rw [compMass_def]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  have hvi0_pos : ∀ i : Fin D, 0 < μ l i 0 := by
    intro i
    have hdiag : 0 ≤ momentMatrix1D d (μ l i) 0 0 := (hM l i).diag_nonneg
    simp only [momentMatrix1D_apply] at hdiag
    exact lt_of_le_of_ne hdiag (Ne.symm (hvi0_ne i))
  let w : Fin D → Fin (2 * d + 1) → ℝ := normalizeAllCoords (μ l)
  have hw0 : ∀ i, w i 0 = 1 := fun i ↦ normalizeAllCoords_zero_eq_one (hvi0_ne i)
  have hwM : ∀ i, (momentMatrix1D d (w i)).PosSemidef := fun i ↦
    posSemidef_momentMatrix1D_smul (inv_nonneg.mpr (hvi0_pos i).le) (hM l i)
  have hwL : ∀ i, (localizingMomentMatrix1D d (w i) (1 - Polynomial.X ^ 2)).PosSemidef := fun i ↦
    posSemidef_localizingMomentMatrix1D_smul (inv_nonneg.mpr (hvi0_pos i).le) (hL l i)
  have hw_constr : ∀ j, singleMomentEval w (g j ^ 2) = 0 := fun j ↦ by
    rw [singleMomentEval_normalizeAllCoords, hg_eq l j, mul_zero]
  obtain ⟨ν, hν_i, hpi_prob, hpi_reg, hsub_one, hsub_compl, hsub_supp, hmom_w, _, hset_sub⟩ :=
    exists_product_measure_algebraicSubcube hg hw0 hwM hwL hw_constr
  refine ⟨ν, hν_i, hpi_prob, hpi_reg, hsub_one, hsub_compl, hsub_supp, fun n hn ↦ ?_, fun q hq ↦ ?_⟩
  · rw [hmom_w n hn]
    simp only [w, normalizeAllCoords_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      compMass_def, Finset.prod_inv_distrib]
  · rw [hset_sub q hq, singleMomentEval_normalizeAllCoords,
      reformulationObj_normalizedComponent hD q μ l]

end ComponentNormalization

section BurerMonteiroEquivalence

/-- For any product-moment vector `v` whose 1D moment and `(1 - X ^ 2)`-localizing matrices are
positive semidefinite and any polynomial `q` of total degree at most `d`,
`0 ≤ singleMomentEval v (q ^ 2)`. -/
theorem singleMomentEval_sq_nonneg_of_posSemidef {D d : ℕ}
    {v : Fin D → Fin (2 * d + 1) → ℝ}
    (hM : ∀ i, (momentMatrix1D d (v i)).PosSemidef)
    (hL : ∀ i, (localizingMomentMatrix1D d (v i) (1 - Polynomial.X ^ 2)).PosSemidef)
    {q : MvPolynomial (Fin D) ℝ} (hq : q.totalDegree ≤ d) :
    0 ≤ singleMomentEval v (q ^ 2) := by
  by_cases hα : compMass v = 0
  · rw [singleMomentEval_eq_zero_of_compMass_eq_zero hM hL hα (q ^ 2)]
  · have hα_pos : 0 < compMass v := lt_of_le_of_ne (compMass_nonneg hM) (Ne.symm hα)
    have hvi0_ne : ∀ i : Fin D, v i 0 ≠ 0 := by
      intro i hi
      apply hα
      rw [compMass_def]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    have hvi0_pos : ∀ i : Fin D, 0 < v i 0 := by
      intro i
      have hdiag : 0 ≤ momentMatrix1D d (v i) 0 0 := (hM i).diag_nonneg
      simp only [momentMatrix1D_apply] at hdiag
      exact lt_of_le_of_ne hdiag (Ne.symm (hvi0_ne i))
    let w : Fin D → Fin (2 * d + 1) → ℝ := normalizeAllCoords v
    have hw0 : ∀ i, w i 0 = 1 := fun i ↦ normalizeAllCoords_zero_eq_one (hvi0_ne i)
    have hwM : ∀ i, (momentMatrix1D d (w i)).PosSemidef := fun i ↦
      posSemidef_momentMatrix1D_smul (inv_nonneg.mpr (hvi0_pos i).le) (hM i)
    have hwL : ∀ i, (localizingMomentMatrix1D d (w i) (1 - Polynomial.X ^ 2)).PosSemidef := fun i ↦
      posSemidef_localizingMomentMatrix1D_smul (inv_nonneg.mpr (hvi0_pos i).le) (hL i)
    obtain ⟨ν, _, _, _, _, _, _, _, hset_cube⟩ := exists_product_measure_hypercube hw0 hwM hwL
    have hdeg : (q ^ 2).totalDegree ≤ 2 * d :=
      (MvPolynomial.totalDegree_pow q 2).trans (Nat.mul_le_mul_left 2 hq)
    have hw_nonneg : 0 ≤ singleMomentEval w (q ^ 2) := by
      rw [← hset_cube (q ^ 2) hdeg]
      refine setIntegral_nonneg (measurableSet_unitHypercube D) fun x _ ↦ ?_
      rw [map_pow]
      exact sq_nonneg _
    have heq : singleMomentEval v (q ^ 2) = compMass v * singleMomentEval w (q ^ 2) := by
      rw [singleMomentEval_normalizeAllCoords, mul_inv_cancel_left₀ hα]
    rw [heq]
    exact mul_nonneg hα_pos.le hw_nonneg

/-- Under the 1D Hankel and `(1 - X ^ 2)`-localizing PSD conditions and `q.totalDegree ≤ d`, the
summed constraint `momentEval μ (q ^ 2) = 0` holds if and only if every component satisfies
`singleMomentEval (μ l) (q ^ 2) = 0`. -/
theorem momentEval_sq_eq_zero_iff_forall_singleMomentEval_sq_eq_zero {D d L : ℕ}
    {μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ}
    (hM : ∀ l i, (momentMatrix1D d (μ l i)).PosSemidef)
    (hL : ∀ l i, (localizingMomentMatrix1D d (μ l i) (1 - Polynomial.X ^ 2)).PosSemidef)
    {q : MvPolynomial (Fin D) ℝ} (hq : q.totalDegree ≤ d) :
    momentEval μ (q ^ 2) = 0 ↔ ∀ l : Fin L, singleMomentEval (μ l) (q ^ 2) = 0 := by
  rw [momentEval_eq_sum_singleMomentEval,
    Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
      singleMomentEval_sq_nonneg_of_posSemidef (hM l) (hL l) hq]
  simp only [Finset.mem_univ, forall_true_left]

/-- Under `(g j).totalDegree ≤ d`, `μ` lies in `ReformulationFeasible D d L J g` if and only if
there exist full-rank factors `(X, Y)` making `(μ, X, Y)` feasible for `BurerMonteiroFeasible`
(with the `J` summed constraints `momentEval μ (g j ^ 2) = 0`). -/
theorem mem_reformulationFeasible_iff_exists_mem_burerMonteiroFeasible
    {D d L J : ℕ} {g : Fin J → MvPolynomial (Fin D) ℝ} (hg : ∀ j, (g j).totalDegree ≤ d)
    (μ : SumProductMomentVec D d L) :
    μ ∈ ReformulationFeasible D d L J g ↔
      ∃ (X : Fin L → Fin D → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
        (Y : Fin L → Fin D → Matrix (Fin d) (Fin d) ℝ),
        (μ, X, Y) ∈ BurerMonteiroFeasible D d L J g := by
  constructor
  · intro hμ
    rcases (mem_reformulationFeasible_iff g μ).mp hμ with ⟨hM, hL, hg_comp, hsum⟩
    have hX : ∀ l i, ∃ A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
        momentMatrix1D d (μ l i) = A * Aᵀ :=
      fun l i ↦ (posSemidef_iff_exists_mul_transpose _).mp (hM l i)
    have hY : ∀ l i, ∃ B : Matrix (Fin d) (Fin d) ℝ,
        localizingMomentMatrix1D d (μ l i) (1 - Polynomial.X ^ 2) = B * Bᵀ :=
      fun l i ↦ (posSemidef_iff_exists_mul_transpose _).mp (hL l i)
    choose X hXspec using hX
    choose Y hYspec using hY
    have hg_sum : ∀ j, momentEval μ (g j ^ 2) = 0 := fun j ↦
      (momentEval_sq_eq_zero_iff_forall_singleMomentEval_sq_eq_zero hM hL (hg j)).mpr
        fun l ↦ hg_comp l j
    exact ⟨X, Y, (mem_burerMonteiroFeasible_iff g μ X Y).mpr ⟨hXspec, hYspec, hg_sum, hsum⟩⟩
  · rintro ⟨X, Y, hBM⟩
    rcases (mem_burerMonteiroFeasible_iff g μ X Y).mp hBM with ⟨hX, hY, hg_sum, hsum⟩
    have hM : ∀ l i, (momentMatrix1D d (μ l i)).PosSemidef := fun l i ↦
      (posSemidef_iff_exists_mul_transpose _).mpr ⟨X l i, hX l i⟩
    have hL : ∀ l i, (localizingMomentMatrix1D d (μ l i) (1 - Polynomial.X ^ 2)).PosSemidef :=
      fun l i ↦ (posSemidef_iff_exists_mul_transpose _).mpr ⟨Y l i, hY l i⟩
    have hg_comp : ∀ l j, singleMomentEval (μ l) (g j ^ 2) = 0 := fun l j ↦
      (momentEval_sq_eq_zero_iff_forall_singleMomentEval_sq_eq_zero hM hL (hg j)).mp
        (hg_sum j) l
    exact (mem_reformulationFeasible_iff g μ).mpr ⟨hM, hL, hg_comp, hsum⟩

/-- Projection onto the first component sends `BurerMonteiroFeasible D d L J g` onto
`ReformulationFeasible D d L J g` when `(g j).totalDegree ≤ d` for all `j`. -/
theorem fst_image_burerMonteiroFeasible (D d L J : ℕ)
    {g : Fin J → MvPolynomial (Fin D) ℝ} (hg : ∀ j, (g j).totalDegree ≤ d) :
    Prod.fst '' BurerMonteiroFeasible D d L J g = ReformulationFeasible D d L J g := by
  ext μ
  rw [Set.mem_image, mem_reformulationFeasible_iff_exists_mem_burerMonteiroFeasible hg]
  constructor
  · rintro ⟨⟨μ', X, Y⟩, hz, rfl⟩
    exact ⟨X, Y, hz⟩
  · rintro ⟨X, Y, hz⟩
    exact ⟨(μ, X, Y), hz, rfl⟩

end BurerMonteiroEquivalence

end Papers.arxiv_2311_02037
