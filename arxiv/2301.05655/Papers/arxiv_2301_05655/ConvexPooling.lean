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
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Section 3: Constricting Based on Convex Pooling (DeGroot Consensus)

This module formalizes Section 3 (`\label{hybrid}`, lines 431–458) of Caprio–Seidenfeld
(`arXiv:2301.05655`) inside `namespace Papers.arxiv_2301_05655` under standard Lean axioms:

1. **Iterated DeGroot convex pooling**: `iteratedOpinion`, `iteratedCredalSet`,
   `consensusOpinion`, and the Markov semigroup law `isMatrixTransitionSemigroup_pow`.
2. **Doeblin oscillation contraction**: `vecOsc`, `vecOsc_mulVec_le_of_isStochasticMatrix`,
   `vecOsc_mulVec_pow_le_of_pos_col`, monotone envelope limits, and uniform geometric convergence.
3. **DeGroot consensus theorem (Theorem 5)**: existence and uniqueness of the
   stationary distribution (`existsUnique_stationary_of_exists_pos_col`), entrywise convergence
   (`tendsto_pow_apply_stationary_of_exists_pos_col`, `tendsto_iteratedOpinion_apply`), nested
   credal intersection (`iteratedCredalSet_antitone`, `iInter_iteratedCredalSet_eq_singleton`),
   monotone narrowing (`credalLowerProb_iteratedCredalSet_mono`,
   `credalUpperProb_iteratedCredalSet_anti`), weak/strict uniform constriction
   (`weakConstrictsPrecise_consensusOpinion`,
   `strictConstrictsPrecise_consensusOpinion_of_mem_Ioo`), and the link from matrix primitivity
   (`exists_pos_col_of_isPrimitive`).
4. **Aumann Bayesian comparison**: impossibility of uniform constriction under generalized Bayes'
   updating on finite-agent closed credal sets (`not_weakConstrictsCredal_bayes_of_isClosed`,
   `not_weakConstrictsCredal_bayes_initialCredalSet`).
5. **Concrete `Fin 2` witnesses**: primitive strict-constriction witness `deGroot_fin2_witness`
   and non-irreducible weak-constriction witness `deGroot_nonirreducible_weak_witness`.

## Source correspondence

Corresponds to Section 3 (`\label{hybrid}`, lines 431–458) of
`main.tex`:

* Equation `(3)` and iterated opinions `F^{(n)} = P^n F`:
  `iteratedOpinion`, `iteratedCredalSet`, `mem_credalConvexHull_range_iff`,
  `iteratedOpinion_succ`.
* Theorem 5: `existsUnique_stationary_of_exists_pos_col`,
  `tendsto_pow_apply_stationary_of_exists_pos_col`, `tendsto_iteratedOpinion_apply`,
  `iInter_iteratedCredalSet_eq_singleton`.
* Envelopes and weak/strict constriction remarks (line 447):
  `iteratedCredalSet_antitone`, `credalLowerProb_iteratedCredalSet_mono`,
  `credalUpperProb_iteratedCredalSet_anti`, `weakConstrictsPrecise_consensusOpinion`,
  `strictConstrictsPrecise_consensusOpinion_of_mem_Ioo`,
  `exists_strictConstrictsCredal_iteratedCredalSet_of_mem_Ioo`.
* Aumann Bayesian consensus comparison (line 457):
  `exists_bayesLowerProb_le_credalLowerProb_of_isClosed`,
  `exists_credalUpperProb_le_bayesUpperProb_of_isClosed`,
  `not_weakConstrictsCredal_bayes_of_isClosed`, `not_weakConstrictsCredal_bayes_initialCredalSet`.

## Formalization Notes

None in Section 3.
-/

public section

namespace Papers.arxiv_2301_05655

open MeasureTheory Set
open scoped ENNReal Function NNReal ProbabilityTheory Matrix

/-! ### 1. DeGroot Convex Pooling Setup -/

section DeGrootSetup

/-- Discrete-time matrix powers of a row-stochastic matrix form a transition semigroup. -/
theorem isMatrixTransitionSemigroup_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P) :
    ProbabilityTheory.IsMatrixTransitionSemigroup (fun n : ℕ ↦ P ^ n) :=
  ⟨pow_zero P, fun m n ↦ pow_add P m n, fun n ↦ hP.pow n⟩

section IteratedOpinions

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- Agent `i`'s DeGroot pooled probability measure after `n` rounds of updating with
row-stochastic matrix `P` from initial opinions `F`. -/
noncomputable def iteratedOpinion (P : Matrix ι ι ℝ) (hP : ProbabilityTheory.IsStochasticMatrix P)
    (F : ι → ProbabilityMeasure Ω) (n : ℕ) (i : ι) : ProbabilityMeasure Ω :=
  convexCombProbMeasure Finset.univ (fun j ↦ (P ^ n) i j)
    (fun j _ ↦ (hP.pow n).nonneg i j) ((hP.pow n).row_sum i) F

/-- Definitional unfolding of `iteratedOpinion`. -/
theorem iteratedOpinion_def (P : Matrix ι ι ℝ) (hP : ProbabilityTheory.IsStochasticMatrix P)
    (F : ι → ProbabilityMeasure Ω) (n : ℕ) (i : ι) :
    iteratedOpinion P hP F n i =
      convexCombProbMeasure Finset.univ (fun j ↦ (P ^ n) i j)
        (fun j _ ↦ (hP.pow n).nonneg i j) ((hP.pow n).row_sum i) F := by rfl

/-- Measure-valued evaluation of `iteratedOpinion` on an event `A`. -/
@[simp, grind =]
theorem iteratedOpinion_apply (P : Matrix ι ι ℝ) (hP : ProbabilityTheory.IsStochasticMatrix P)
    (F : ι → ProbabilityMeasure Ω) (n : ℕ) (i : ι) (A : Set Ω) :
    (iteratedOpinion P hP F n i : Measure Ω) A =
      ∑ j : ι, ENNReal.ofReal ((P ^ n) i j) * (F j : Measure Ω) A := by
  rw [iteratedOpinion_def, convexCombProbMeasure_apply]

/-- Real probability evaluation of `iteratedOpinion` on an event `A`. -/
@[grind =]
theorem iteratedOpinion_real_apply (P : Matrix ι ι ℝ)
    (hP : ProbabilityTheory.IsStochasticMatrix P) (F : ι → ProbabilityMeasure Ω) (n : ℕ) (i : ι)
    (A : Set Ω) :
    (iteratedOpinion P hP F n i : Measure Ω).real A =
      ∑ j : ι, (P ^ n) i j * (F j : Measure Ω).real A := by
  rw [iteratedOpinion_def, convexCombProbMeasure_real_apply]

/-- Matrix-vector form of the real event probabilities of `iteratedOpinion`. -/
theorem iteratedOpinion_real_apply_eq_mulVec (P : Matrix ι ι ℝ)
    (hP : ProbabilityTheory.IsStochasticMatrix P) (F : ι → ProbabilityMeasure Ω) (n : ℕ)
    (i : ι) (A : Set Ω) :
    (iteratedOpinion P hP F n i : Measure Ω).real A =
      ((P ^ n) *ᵥ fun j ↦ (F j : Measure Ω).real A) i := by
  rw [iteratedOpinion_real_apply, Matrix.mulVec, dotProduct]

/-- At round `0`, every agent retains their initial opinion `F i`. -/
@[simp]
theorem iteratedOpinion_zero (P : Matrix ι ι ℝ) (hP : ProbabilityTheory.IsStochasticMatrix P)
    (F : ι → ProbabilityMeasure Ω) (i : ι) :
    iteratedOpinion P hP F 0 i = F i := by
  apply ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq
  intro A _
  have hreal : (iteratedOpinion P hP F 0 i : Measure Ω).real A = (F i : Measure Ω).real A := by
    rw [iteratedOpinion_real_apply]; simp [Matrix.one_apply]
  rwa [measureReal_def, measureReal_def,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hreal

/-- One-step DeGroot update recurrence `F^{(n + 1)}_i = ∑_k P_{ik} F^{(n)}_k`. -/
theorem iteratedOpinion_succ (P : Matrix ι ι ℝ) (hP : ProbabilityTheory.IsStochasticMatrix P)
    (F : ι → ProbabilityMeasure Ω) (n : ℕ) (i : ι) :
    iteratedOpinion P hP F (n + 1) i =
      convexCombProbMeasure Finset.univ (fun k ↦ P i k)
        (fun k _ ↦ hP.nonneg i k) (hP.row_sum i) (iteratedOpinion P hP F n) := by
  apply ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq
  intro A _
  have hreal : (iteratedOpinion P hP F (n + 1) i : Measure Ω).real A =
      (convexCombProbMeasure Finset.univ (fun k ↦ P i k)
        (fun k _ ↦ hP.nonneg i k) (hP.row_sum i) (iteratedOpinion P hP F n) :
          Measure Ω).real A := by
    rw [iteratedOpinion_real_apply, convexCombProbMeasure_real_apply]
    simp_rw [iteratedOpinion_real_apply, pow_succ', Matrix.mul_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rwa [measureReal_def, measureReal_def,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hreal

/-- The `n`-th round DeGroot credal set `𝓟_n = Conv(F_{1n}, ..., F_{kn})`. -/
noncomputable def iteratedCredalSet (P : Matrix ι ι ℝ)
    (hP : ProbabilityTheory.IsStochasticMatrix P) (F : ι → ProbabilityMeasure Ω) (n : ℕ) :
    Set (ProbabilityMeasure Ω) :=
  credalConvexHull (Set.range (iteratedOpinion P hP F n))

/-- Definitional unfolding of `iteratedCredalSet`. -/
theorem iteratedCredalSet_def (P : Matrix ι ι ℝ) (hP : ProbabilityTheory.IsStochasticMatrix P)
    (F : ι → ProbabilityMeasure Ω) (n : ℕ) :
    iteratedCredalSet P hP F n = credalConvexHull (Set.range (iteratedOpinion P hP F n)) := by rfl

/-- At round `0`, `iteratedCredalSet P hP F 0` equals the initial convex hull `Conv(range F)`. -/
@[simp]
theorem iteratedCredalSet_zero (P : Matrix ι ι ℝ) (hP : ProbabilityTheory.IsStochasticMatrix P)
    (F : ι → ProbabilityMeasure Ω) :
    iteratedCredalSet P hP F 0 = credalConvexHull (Set.range F) := by
  rw [iteratedCredalSet_def]
  have hrange : Set.range (iteratedOpinion P hP F 0) = Set.range F := by
    ext Q; simp [iteratedOpinion_zero]
  rw [hrange]

/-- Every agent's `n`-th round opinion belongs to `iteratedCredalSet P hP F n`. -/
theorem iteratedOpinion_mem_iteratedCredalSet (P : Matrix ι ι ℝ)
    (hP : ProbabilityTheory.IsStochasticMatrix P) (F : ι → ProbabilityMeasure Ω)
    (n : ℕ) (i : ι) :
    iteratedOpinion P hP F n i ∈ iteratedCredalSet P hP F n :=
  subset_credalConvexHull _ (Set.mem_range_self i)

/-- When the agent index type is nonempty, `iteratedCredalSet P hP F n` is nonempty. -/
theorem iteratedCredalSet_nonempty [Nonempty ι] (P : Matrix ι ι ℝ)
    (hP : ProbabilityTheory.IsStochasticMatrix P) (F : ι → ProbabilityMeasure Ω) (n : ℕ) :
    (iteratedCredalSet P hP F n).Nonempty :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  ⟨iteratedOpinion P hP F n i₀, iteratedOpinion_mem_iteratedCredalSet P hP F n i₀⟩

end IteratedOpinions

section ConvexHullAndConsensus

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- Exact convex-combination characterization of `credalConvexHull (Set.range F)` on `ι`. -/
theorem mem_credalConvexHull_range_iff (F : ι → ProbabilityMeasure Ω)
    (Q : ProbabilityMeasure Ω) :
    Q ∈ credalConvexHull (Set.range F) ↔
      ∃ (w : ι → ℝ) (hw₀ : ∀ j, 0 ≤ w j) (hw₁ : ∑ j, w j = 1),
        Q = convexCombProbMeasure Finset.univ w (fun j _ ↦ hw₀ j) hw₁ F := by
  classical
  constructor
  · intro hQ
    rw [mem_credalConvexHull_iff] at hQ
    rcases hQ with ⟨s, u, hu₀, hu₁, hs, rfl⟩
    have hsne : s.Nonempty := by
      by_contra h; simp [Finset.not_nonempty_iff_eq_empty.mp h] at hu₁
    choose idx hidx using fun R (hR : R ∈ s) ↦ Set.mem_range.mp (hs (Finset.mem_coe.mpr hR))
    let f : ProbabilityMeasure Ω → ι := fun R ↦ if hR : R ∈ s then idx R hR else
      idx hsne.choose hsne.choose_spec
    let w : ι → ℝ := fun j ↦ ∑ R ∈ s with f R = j, u R
    have hw₀ : ∀ j, 0 ≤ w j := fun j ↦
      Finset.sum_nonneg fun R hR ↦ hu₀ R (Finset.mem_filter.mp hR).1
    have hw₁ : ∑ j : ι, w j = 1 := by
      simpa [w, hu₁] using Finset.sum_fiberwise_of_maps_to (s := s) (g := f) (t := Finset.univ)
        (fun R _ ↦ Finset.mem_univ (f R)) u
    refine ⟨w, hw₀, hw₁, ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq _ _ fun A _ ↦ ?_⟩
    have hreal : (convexCombProbMeasure s u hu₀ hu₁ id : Measure Ω).real A =
        (convexCombProbMeasure Finset.univ w (fun j _ ↦ hw₀ j) hw₁ F : Measure Ω).real A := by
      rw [convexCombProbMeasure_real_apply, convexCombProbMeasure_real_apply]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := s) (g := f) (t := Finset.univ)
        (fun R _ ↦ Finset.mem_univ (f R)) (fun R ↦ u R * (R : Measure Ω).real A)
      simp only [id_eq]; rw [← hfib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [w, Finset.sum_mul]
      refine Finset.sum_congr rfl fun R hR ↦ ?_
      have hRs : R ∈ s := (Finset.mem_filter.mp hR).1
      have hfj : f R = j := (Finset.mem_filter.mp hR).2
      have hFR : F j = R := by
        rw [← hfj]; dsimp only [f]; split_ifs; exact hidx R hRs
      rw [hFR]
    rwa [measureReal_def, measureReal_def,
      ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
  · rintro ⟨w, hw₀, hw₁, rfl⟩
    exact convexCombProbMeasure_mem_credalConvexHull (fun j _ ↦ hw₀ j) hw₁
      (fun j _ ↦ Set.mem_range_self j)

/-- If `𝓟₁ ⊆ credalConvexHull 𝓟₂`, then `credalConvexHull 𝓟₁ ⊆ credalConvexHull 𝓟₂`. -/
theorem credalConvexHull_subset_of_subset {𝓟₁ 𝓟₂ : Set (ProbabilityMeasure Ω)}
    (hsub : 𝓟₁ ⊆ credalConvexHull 𝓟₂) :
    credalConvexHull 𝓟₁ ⊆ credalConvexHull 𝓟₂ := by
  classical
  intro Q hQ
  rw [mem_credalConvexHull_iff] at hQ
  rcases hQ with ⟨s, w, hw₀, hw₁, hs, rfl⟩
  choose t u hu₀ hu₁ ht hPeq using fun P (hP : P ∈ s) ↦
    mem_credalConvexHull_iff.mp (hsub (hs (Finset.mem_coe.mpr hP)))
  let κ := (P : s) × (t P.1 (Finset.coe_mem P))
  let wBig : κ → ℝ := fun x ↦ w x.1.1 * u x.1.1 (Finset.coe_mem x.1) x.2.1
  have hwBig₀ : ∀ x ∈ Finset.univ, 0 ≤ wBig x := fun x _ ↦
    mul_nonneg (hw₀ x.1.1 (Finset.coe_mem x.1))
      (hu₀ x.1.1 (Finset.coe_mem x.1) x.2.1 (Finset.coe_mem x.2))
  have hwBig₁ : ∑ x : κ, wBig x = 1 := by
    rw [Fintype.sum_sigma]
    calc ∑ P : s, ∑ R : t P.1 (Finset.coe_mem P), w P.1 * u P.1 (Finset.coe_mem P) R.1
        = ∑ P : s, w P.1 * ∑ R ∈ t P.1 (Finset.coe_mem P), u P.1 (Finset.coe_mem P) R :=
          Finset.sum_congr rfl fun P _ ↦ by
            rw [← Finset.mul_sum]; congr 1
            exact Finset.sum_attach (t P.1 (Finset.coe_mem P)) (u P.1 (Finset.coe_mem P))
      _ = ∑ P ∈ s, w P := by
          simp_rw [hu₁, mul_one]; exact Finset.sum_attach s w
      _ = 1 := hw₁
  have hmem := convexCombProbMeasure_mem_credalConvexHull hwBig₀ hwBig₁ (F := fun x : κ ↦ x.2.1)
    fun x _ ↦ ht x.1.1 (Finset.coe_mem x.1) (Finset.coe_mem x.2)
  convert hmem using 1
  refine ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq _ _ fun A _ ↦ ?_
  have hreal : (convexCombProbMeasure s w hw₀ hw₁ id : Measure Ω).real A =
      (convexCombProbMeasure Finset.univ wBig hwBig₀ hwBig₁ (fun x : κ ↦ x.2.1) :
        Measure Ω).real A := by
    rw [convexCombProbMeasure_real_apply, convexCombProbMeasure_real_apply, Fintype.sum_sigma]
    simp only [wBig, id_eq]; symm
    calc ∑ P : s, ∑ R : t P.1 (Finset.coe_mem P),
          w P.1 * u P.1 (Finset.coe_mem P) R.1 * (R.1 : Measure Ω).real A
        = ∑ P : s, w P.1 * ∑ R : t P.1 (Finset.coe_mem P),
            u P.1 (Finset.coe_mem P) R.1 * (R.1 : Measure Ω).real A :=
          Finset.sum_congr rfl fun P _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun R _ ↦ by ring
      _ = ∑ P : s, w P.1 * (P.1 : Measure Ω).real A :=
          Finset.sum_congr rfl fun P _ ↦ by
            congr 1
            have hP' := congrArg (fun M : ProbabilityMeasure Ω ↦ (M : Measure Ω).real A)
              (hPeq P.1 (Finset.coe_mem P))
            rw [convexCombProbMeasure_real_apply] at hP'; simp only [id_eq] at hP'
            rw [hP']
            exact Finset.sum_attach (t P.1 (Finset.coe_mem P))
              (fun R ↦ u P.1 (Finset.coe_mem P) R * (R : Measure Ω).real A)
      _ = ∑ P ∈ s, w P * (P : Measure Ω).real A :=
          Finset.sum_attach s (fun P ↦ w P * (P : Measure Ω).real A)
  rwa [measureReal_def, measureReal_def,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hreal

/-- The sequence of DeGroot iterated credal sets `n ↦ iteratedCredalSet P hP F n` is
antitone (`𝓟_{n + 1} ⊆ 𝓟_n`). -/
theorem iteratedCredalSet_antitone [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : ProbabilityTheory.IsStochasticMatrix P) (F : ι → ProbabilityMeasure Ω) :
    Antitone (iteratedCredalSet P hP F) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [iteratedCredalSet_def, iteratedCredalSet_def]
  refine credalConvexHull_subset_of_subset ?_
  rintro _ ⟨i, rfl⟩
  rw [iteratedOpinion_succ]
  exact convexCombProbMeasure_mem_credalConvexHull (fun k _ ↦ hP.nonneg i k) (hP.row_sum i)
    (fun k _ ↦ Set.mem_range_self k)

/-- Consensus opinion `F^* = ∑_i π_i F_i` determined by weights `π`. -/
noncomputable def consensusOpinion (F : ι → ProbabilityMeasure Ω) (π : ι → ℝ)
    (hπ₀ : ∀ i, 0 ≤ π i) (hπ₁ : ∑ i, π i = 1) : ProbabilityMeasure Ω :=
  convexCombProbMeasure Finset.univ π (fun i _ ↦ hπ₀ i) hπ₁ F

/-- Definitional unfolding of `consensusOpinion`. -/
theorem consensusOpinion_def (F : ι → ProbabilityMeasure Ω) (π : ι → ℝ)
    (hπ₀ : ∀ i, 0 ≤ π i) (hπ₁ : ∑ i, π i = 1) :
    consensusOpinion F π hπ₀ hπ₁ =
      convexCombProbMeasure Finset.univ π (fun i _ ↦ hπ₀ i) hπ₁ F := by rfl

/-- Measure-valued evaluation of `consensusOpinion` on an event `A`. -/
@[simp, grind =]
theorem consensusOpinion_apply (F : ι → ProbabilityMeasure Ω) (π : ι → ℝ)
    (hπ₀ : ∀ i, 0 ≤ π i) (hπ₁ : ∑ i, π i = 1) (A : Set Ω) :
    (consensusOpinion F π hπ₀ hπ₁ : Measure Ω) A =
      ∑ i : ι, ENNReal.ofReal (π i) * (F i : Measure Ω) A := by
  rw [consensusOpinion_def, convexCombProbMeasure_apply]

/-- Real probability evaluation of `consensusOpinion` on an event `A`. -/
@[grind =]
theorem consensusOpinion_real_apply (F : ι → ProbabilityMeasure Ω) (π : ι → ℝ)
    (hπ₀ : ∀ i, 0 ≤ π i) (hπ₁ : ∑ i, π i = 1) (A : Set Ω) :
    (consensusOpinion F π hπ₀ hπ₁ : Measure Ω).real A =
      ∑ i : ι, π i * (F i : Measure Ω).real A := by
  rw [consensusOpinion_def, convexCombProbMeasure_real_apply]

/-- Any probability distribution `π` yields a consensus opinion inside the initial credal set. -/
theorem consensusOpinion_mem_initialCredalSet [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : ProbabilityTheory.IsStochasticMatrix P) (F : ι → ProbabilityMeasure Ω)
    {π : ι → ℝ} (hπ₀ : ∀ i, 0 ≤ π i) (hπ₁ : ∑ i, π i = 1) :
    consensusOpinion F π hπ₀ hπ₁ ∈ iteratedCredalSet P hP F 0 := by
  rw [iteratedCredalSet_zero, consensusOpinion_def]
  exact convexCombProbMeasure_mem_credalConvexHull (fun i _ ↦ hπ₀ i) hπ₁
    (fun i _ ↦ Set.mem_range_self i)

/-- A stationary probability distribution `π` produces a consensus opinion lying in
`iteratedCredalSet P hP F n` for every round `n : ℕ`. -/
theorem consensusOpinion_mem_iteratedCredalSet [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : ProbabilityTheory.IsStochasticMatrix P) (F : ι → ProbabilityMeasure Ω)
    {π : ι → ℝ} (hπ₀ : ∀ i, 0 ≤ π i) (hπ₁ : ∑ i, π i = 1)
    (hπ_stat : ProbabilityTheory.IsStationaryMeasure P π) (n : ℕ) :
    consensusOpinion F π hπ₀ hπ₁ ∈ iteratedCredalSet P hP F n := by
  have hpow : ProbabilityTheory.IsStationaryMeasure (P ^ n) π := hπ_stat.pow n
  have heq : consensusOpinion F π hπ₀ hπ₁ =
      convexCombProbMeasure Finset.univ π (fun i _ ↦ hπ₀ i) hπ₁ (iteratedOpinion P hP F n) := by
    refine ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq _ _ fun A _ ↦ ?_
    have hreal : (consensusOpinion F π hπ₀ hπ₁ : Measure Ω).real A =
        (convexCombProbMeasure Finset.univ π (fun i _ ↦ hπ₀ i) hπ₁
          (iteratedOpinion P hP F n) : Measure Ω).real A := by
      rw [consensusOpinion_real_apply, convexCombProbMeasure_real_apply]
      simp_rw [iteratedOpinion_real_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hstat_j : ∑ i : ι, π i * (P ^ n) i j = π j := by
        simpa only [Matrix.vecMul, dotProduct] using
          congr_fun ((ProbabilityTheory.isStationaryMeasure_iff (P ^ n) π).mp hpow) j
      calc π j * (F j : Measure Ω).real A
          = (∑ i : ι, π i * (P ^ n) i j) * (F j : Measure Ω).real A :=
            congrArg (· * (F j : Measure Ω).real A) hstat_j.symm
        _ = ∑ i : ι, π i * ((P ^ n) i j * (F j : Measure Ω).real A) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rwa [measureReal_def, measureReal_def,
      ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
  rw [heq, iteratedCredalSet_def]
  exact convexCombProbMeasure_mem_credalConvexHull (fun i _ ↦ hπ₀ i) hπ₁
    (fun i _ ↦ Set.mem_range_self i)

end ConvexHullAndConsensus

end DeGrootSetup

/-! ### 2. Doeblin Oscillation Contraction -/

section OscillationContraction

/-- If some power `P ^ n` has a strictly positive column, then a strictly positive power `n' > 0`
also has a strictly positive column. -/
theorem exists_pos_pow_pos_col_of_exists_pos_col {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P)
    (hcol : ∃ n : ℕ, ∃ j₀ : ι, ∀ i : ι, 0 < (P ^ n) i j₀) :
    ∃ n : ℕ, 0 < n ∧ ∃ j₀ : ι, ∀ i : ι, 0 < (P ^ n) i j₀ := by
  rcases hcol with ⟨n, j₀, hpos⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, Nat.one_pos, j₀, fun i ↦ ?_⟩
    have huniq : ∀ j : ι, j = j₀ := fun j ↦ by
      by_contra hne
      have hj := hpos j
      simp [hne] at hj
    have hsum : P i j₀ = ∑ j : ι, P i j :=
      (Finset.sum_eq_single j₀ (fun j _ hj ↦ absurd (huniq j) hj)
        (fun hj ↦ absurd (Finset.mem_univ j₀) hj)).symm
    rw [pow_one, hsum, hP.row_sum i]
    exact zero_lt_one
  · exact ⟨n, hn, j₀, hpos⟩

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Oscillation `max_i v i - min_i v i` of a vector `v : ι → ℝ` on a nonempty finite type. -/
def vecOsc (v : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty v - Finset.univ.inf' Finset.univ_nonempty v

/-- Definitional unfolding of `vecOsc`. -/
theorem vecOsc_def (v : ι → ℝ) :
    vecOsc v =
      Finset.univ.sup' Finset.univ_nonempty v - Finset.univ.inf' Finset.univ_nonempty v := by rfl

/-- Oscillation of any vector is nonnegative. -/
theorem vecOsc_nonneg (v : ι → ℝ) : 0 ≤ vecOsc v := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; rw [vecOsc_def]
  linarith [Finset.inf'_le v (Finset.mem_univ i₀), Finset.le_sup' v (Finset.mem_univ i₀)]

/-- Constant vectors have zero oscillation. -/
@[simp]
theorem vecOsc_const (c : ℝ) : vecOsc (fun _ : ι ↦ c) = 0 := by
  rw [vecOsc_def, Finset.sup'_const, Finset.inf'_const, sub_self]

/-- Coordinatewise difference is bounded by the oscillation. -/
theorem abs_sub_le_vecOsc (v : ι → ℝ) (i j : ι) : |v i - v j| ≤ vecOsc v := by
  rw [vecOsc_def, abs_sub_le_iff]
  constructor <;>
    linarith [Finset.le_sup' v (Finset.mem_univ i), Finset.inf'_le v (Finset.mem_univ i),
      Finset.le_sup' v (Finset.mem_univ j), Finset.inf'_le v (Finset.mem_univ j)]

/-- Any upper and lower bounds `a ≤ v i ≤ b` control `vecOsc v ≤ b - a`. -/
theorem vecOsc_le_of_bounds {v : ι → ℝ} {a b : ℝ} (hlo : ∀ i, a ≤ v i) (hhi : ∀ i, v i ≤ b) :
    vecOsc v ≤ b - a := by
  rw [vecOsc_def]
  linarith [(Finset.le_inf'_iff Finset.univ_nonempty v).mpr fun i _ ↦ hlo i,
    (Finset.sup'_le_iff Finset.univ_nonempty v).mpr fun i _ ↦ hhi i]

/-- Multiplication by a row-stochastic matrix does not increase the supremum of a vector. -/
theorem sup'_mulVec_le_sup' {M : Matrix ι ι ℝ} (hM : ProbabilityTheory.IsStochasticMatrix M)
    (v : ι → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (M *ᵥ v) ≤
      Finset.univ.sup' Finset.univ_nonempty v := by
  refine (Finset.sup'_le_iff Finset.univ_nonempty (M *ᵥ v)).mpr fun i _ ↦ ?_
  calc (M *ᵥ v) i = ∑ j : ι, M i j * v j := rfl
    _ ≤ ∑ j : ι, M i j * Finset.univ.sup' Finset.univ_nonempty v := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' v (Finset.mem_univ j)) (hM.nonneg i j)
    _ = Finset.univ.sup' Finset.univ_nonempty v := by rw [← Finset.sum_mul, hM.row_sum i, one_mul]

/-- Multiplication by a row-stochastic matrix does not decrease the infimum of a vector. -/
theorem inf'_le_inf'_mulVec {M : Matrix ι ι ℝ} (hM : ProbabilityTheory.IsStochasticMatrix M)
    (v : ι → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty v ≤
      Finset.univ.inf' Finset.univ_nonempty (M *ᵥ v) := by
  refine (Finset.le_inf'_iff Finset.univ_nonempty (M *ᵥ v)).mpr fun i _ ↦ ?_
  calc Finset.univ.inf' Finset.univ_nonempty v
      = ∑ j : ι, M i j * Finset.univ.inf' Finset.univ_nonempty v := by
        rw [← Finset.sum_mul, hM.row_sum i, one_mul]
    _ ≤ ∑ j : ι, M i j * v j := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (Finset.inf'_le v (Finset.mem_univ j)) (hM.nonneg i j)
    _ = (M *ᵥ v) i := rfl

/-- Row-stochastic multiplication is nonexpansive for `vecOsc`. -/
theorem vecOsc_mulVec_le_of_isStochasticMatrix {M : Matrix ι ι ℝ}
    (hM : ProbabilityTheory.IsStochasticMatrix M) (v : ι → ℝ) :
    vecOsc (M *ᵥ v) ≤ vecOsc v := by
  rw [vecOsc_def, vecOsc_def]; linarith [sup'_mulVec_le_sup' hM v, inf'_le_inf'_mulVec hM v]

/-- **Doeblin one-step oscillation contraction**: if column `j₀` of a row-stochastic matrix `M`
is bounded below by `δ`, then `vecOsc (M *ᵥ v) ≤ (1 - δ) * vecOsc v`. -/
theorem vecOsc_mulVec_le_of_pos_col {M : Matrix ι ι ℝ}
    (hM : ProbabilityTheory.IsStochasticMatrix M) {j₀ : ι} {δ : ℝ} (hδ : ∀ i, δ ≤ M i j₀)
    (v : ι → ℝ) :
    vecOsc (M *ᵥ v) ≤ (1 - δ) * vecOsc v := by
  classical
  let m := Finset.univ.inf' Finset.univ_nonempty v
  let M_hi := Finset.univ.sup' Finset.univ_nonempty v
  have hbounds : ∀ i : ι, δ * v j₀ + (1 - δ) * m ≤ (M *ᵥ v) i ∧
      (M *ᵥ v) i ≤ δ * v j₀ + (1 - δ) * M_hi := fun i ↦ by
    let R : ι → ℝ := fun j ↦ M i j - if j = j₀ then δ else 0
    have hR_nonneg : ∀ j : ι, 0 ≤ R j := fun j ↦ by
      dsimp only [R]; split_ifs with h
      · subst h; linarith [hδ i]
      · simpa using hM.nonneg i j
    have hR_sum : ∑ j : ι, R j = 1 - δ := by
      simp only [R, Finset.sum_sub_distrib, hM.row_sum i, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    have hMv : (M *ᵥ v) i = δ * v j₀ + ∑ j : ι, R j * v j := by
      have hsplit : ∑ j : ι, R j * v j = (∑ j : ι, M i j * v j) - δ * v j₀ := by
        simp only [R, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      have hsum : (M *ᵥ v) i = ∑ j : ι, M i j * v j := rfl
      linarith
    have hlo : (1 - δ) * m ≤ ∑ j : ι, R j * v j := by
      calc (1 - δ) * m = ∑ j : ι, R j * m := by rw [← Finset.sum_mul, hR_sum]
        _ ≤ ∑ j : ι, R j * v j := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (Finset.inf'_le v (Finset.mem_univ j)) (hR_nonneg j)
    have hhi : ∑ j : ι, R j * v j ≤ (1 - δ) * M_hi := by
      calc ∑ j : ι, R j * v j ≤ ∑ j : ι, R j * M_hi := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' v (Finset.mem_univ j)) (hR_nonneg j)
        _ = (1 - δ) * M_hi := by rw [← Finset.sum_mul, hR_sum]
    constructor <;> linarith
  have hosc := vecOsc_le_of_bounds (fun i ↦ (hbounds i).1) (fun i ↦ (hbounds i).2)
  have hrhs : (δ * v j₀ + (1 - δ) * M_hi) - (δ * v j₀ + (1 - δ) * m) = (1 - δ) * vecOsc v := by
    rw [vecOsc_def]; ring
  linarith

/-- Doeblin oscillation contraction for the `n`-th power `P ^ n` when `∀ i, δ ≤ (P ^ n) i j₀`. -/
theorem vecOsc_mulVec_pow_le_of_pos_col [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) {n : ℕ} {j₀ : ι} {δ : ℝ}
    (hδ : ∀ i, δ ≤ (P ^ n) i j₀) (v : ι → ℝ) :
    vecOsc ((P ^ n) *ᵥ v) ≤ (1 - δ) * vecOsc v :=
  vecOsc_mulVec_le_of_pos_col (hP.pow n) hδ v

private lemma vecOsc_mulVec_pow_mul_le [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) {n : ℕ} {j₀ : ι} {δ : ℝ}
    (hδ : ∀ i, δ ≤ (P ^ n) i j₀) (hδ₁ : δ ≤ 1) (q : ℕ) (v : ι → ℝ) :
    vecOsc ((P ^ (q * n)) *ᵥ v) ≤ (1 - δ) ^ q * vecOsc v := by
  induction q generalizing v with
  | zero => simp
  | succ q ih =>
    rw [add_mul, one_mul, pow_add, ← Matrix.mulVec_mulVec]
    calc vecOsc ((P ^ (q * n)) *ᵥ ((P ^ n) *ᵥ v))
        ≤ (1 - δ) ^ q * vecOsc ((P ^ n) *ᵥ v) := ih ((P ^ n) *ᵥ v)
      _ ≤ (1 - δ) ^ q * ((1 - δ) * vecOsc v) := mul_le_mul_of_nonneg_left
          (vecOsc_mulVec_pow_le_of_pos_col hP hδ v) (pow_nonneg (sub_nonneg.mpr hδ₁) q)
      _ = (1 - δ) ^ (q + 1) * vecOsc v := by rw [pow_succ]; ring

/-- Geometric convergence of `vecOsc ((P ^ m) *ᵥ v)` to `0` under DeGroot's positive-column
condition. -/
theorem tendsto_vecOsc_mulVec_pow_zero_of_exists_pos_col [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P)
    (hcol : ∃ n : ℕ, ∃ j₀ : ι, ∀ i : ι, 0 < (P ^ n) i j₀) (v : ι → ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ vecOsc ((P ^ m) *ᵥ v)) Filter.atTop (nhds 0) := by
  obtain ⟨n, hn, j₀, hpos⟩ := exists_pos_pow_pos_col_of_exists_pos_col hP hcol
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (P ^ n) i j₀)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hpos i
  have hδ_le : ∀ i : ι, δ ≤ (P ^ n) i j₀ := fun i ↦
    Finset.inf'_le (fun k ↦ (P ^ n) k j₀) (Finset.mem_univ i)
  have hδ_le_one : δ ≤ 1 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    calc δ ≤ (P ^ n) i₀ j₀ := hδ_le i₀
      _ ≤ ∑ j : ι, (P ^ n) i₀ j :=
        Finset.single_le_sum (fun j _ ↦ (hP.pow n).nonneg i₀ j) (Finset.mem_univ j₀)
      _ = 1 := (hP.pow n).row_sum i₀
  have hbound : ∀ m : ℕ, vecOsc ((P ^ m) *ᵥ v) ≤ (1 - δ) ^ (m / n) * vecOsc v := fun m ↦ by
    conv_lhs => rw [← Nat.div_add_mod' m n, pow_add, ← Matrix.mulVec_mulVec]
    calc vecOsc ((P ^ (m / n * n)) *ᵥ ((P ^ (m % n)) *ᵥ v))
        ≤ (1 - δ) ^ (m / n) * vecOsc ((P ^ (m % n)) *ᵥ v) :=
          vecOsc_mulVec_pow_mul_le hP hδ_le hδ_le_one (m / n) _
      _ ≤ (1 - δ) ^ (m / n) * vecOsc v := mul_le_mul_of_nonneg_left
          (vecOsc_mulVec_le_of_isStochasticMatrix (hP.pow (m % n)) v)
          (pow_nonneg (sub_nonneg.mpr hδ_le_one) (m / n))
  have hpow0 : Filter.Tendsto (fun m : ℕ ↦ (1 - δ) ^ (m / n)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hδ_le_one)
      (sub_lt_self 1 hδ_pos)).comp (Nat.tendsto_div_const_atTop hn.ne')
  have hupper : Filter.Tendsto (fun m : ℕ ↦ (1 - δ) ^ (m / n) * vecOsc v) Filter.atTop
      (nhds 0) := by simpa only [zero_mul] using hpow0.mul_const (vecOsc v)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun m ↦ vecOsc_nonneg _) hbound

/-- Uniform convergence of `(P ^ m) *ᵥ v` to a common limit independent of the row `i`. -/
theorem tendsto_mulVec_pow_const_of_exists_pos_col [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P)
    (hcol : ∃ n : ℕ, ∃ j₀ : ι, ∀ i : ι, 0 < (P ^ n) i j₀) (v : ι → ℝ) :
    ∃ c : ℝ, ∀ i : ι, Filter.Tendsto (fun m : ℕ ↦ ((P ^ m) *ᵥ v) i) Filter.atTop (nhds c) := by
  let Mseq : ℕ → ℝ := fun m ↦ Finset.univ.sup' Finset.univ_nonempty ((P ^ m) *ᵥ v)
  let mseq : ℕ → ℝ := fun m ↦ Finset.univ.inf' Finset.univ_nonempty ((P ^ m) *ᵥ v)
  have hM_anti : Antitone Mseq := antitone_nat_of_succ_le fun m ↦ by
    dsimp only [Mseq]; rw [pow_succ', ← Matrix.mulVec_mulVec]; exact sup'_mulVec_le_sup' hP _
  have hm_mono : Monotone mseq := monotone_nat_of_le_succ fun m ↦ by
    dsimp only [mseq]; rw [pow_succ', ← Matrix.mulVec_mulVec]; exact inf'_le_inf'_mulVec hP _
  have hm_le_M : ∀ m : ℕ, mseq m ≤ Mseq m := fun m ↦ by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (Finset.inf'_le _ (Finset.mem_univ i₀)).trans (Finset.le_sup' _ (Finset.mem_univ i₀))
  have hM_lim := tendsto_atTop_ciInf hM_anti
    ⟨mseq 0, by rintro _ ⟨m, rfl⟩; exact (hm_mono (Nat.zero_le m)).trans (hm_le_M m)⟩
  have hm_lim := tendsto_atTop_ciSup hm_mono
    ⟨Mseq 0, by rintro _ ⟨m, rfl⟩; exact (hm_le_M m).trans (hM_anti (Nat.zero_le m))⟩
  have hlim_eq : ⨅ m, Mseq m = ⨆ m, mseq m := by
    have heq := tendsto_nhds_unique (hM_lim.sub hm_lim)
      (tendsto_vecOsc_mulVec_pow_zero_of_exists_pos_col hP hcol v)
    linarith
  exact ⟨⨅ m, Mseq m, fun i ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le (hlim_eq ▸ hm_lim) hM_lim
    (fun m ↦ Finset.inf'_le _ (Finset.mem_univ i)) (fun m ↦ Finset.le_sup' _ (Finset.mem_univ i))⟩

end OscillationContraction

/-! ### 3. Theorem 5: DeGroot Consensus and Constriction -/

section DeGrootConsensus

private lemma mulVec_pi_single_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i j : ι) : (M *ᵥ Pi.single j (1 : ℝ)) i = M i j := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma stationary_entry_eq_of_col_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} {π : ι → ℝ} (hπ_prob : ProbabilityTheory.IsProbDist π)
    (hπ_stat : ProbabilityTheory.IsStationaryMeasure P π) {j : ι} {c : ℝ}
    (hcol : ∀ i : ι, Filter.Tendsto (fun m : ℕ ↦ (P ^ m) i j) Filter.atTop (nhds c)) :
    π j = c := by
  have hconst : Filter.Tendsto (fun _ : ℕ ↦ π j) Filter.atTop (nhds (π j)) := tendsto_const_nhds
  have hrhs : Filter.Tendsto (fun m : ℕ ↦ ∑ i : ι, π i * (P ^ m) i j) Filter.atTop
      (nhds ((∑ i : ι, π i) * c)) := by
    rw [Finset.sum_mul]
    exact tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_const_nhds.mul (hcol i)
  have heq : (fun _ : ℕ ↦ π j) = (fun m : ℕ ↦ ∑ i : ι, π i * (P ^ m) i j) := funext fun m ↦
    (congr_fun ((ProbabilityTheory.isStationaryMeasure_iff (P ^ m) π).mp
      (hπ_stat.pow m)) j).symm
  have h := tendsto_nhds_unique (heq ▸ hconst) hrhs
  rwa [hπ_prob.sum_eq_one, one_mul] at h

section PositiveColumn

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- Under DeGroot's positive-column condition, `P` admits a unique stationary probability
distribution `π`. -/
theorem existsUnique_stationary_of_exists_pos_col {P : Matrix ι ι ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P)
    (hcol : ∃ n : ℕ, ∃ j₀ : ι, ∀ i : ι, 0 < (P ^ n) i j₀) :
    ∃! π : ι → ℝ,
      ProbabilityTheory.IsProbDist π ∧ ProbabilityTheory.IsStationaryMeasure P π := by
  have hconv : ∀ j : ι, ∃ c : ℝ,
      ∀ i : ι, Filter.Tendsto (fun m : ℕ ↦ (P ^ m) i j) Filter.atTop (nhds c) := fun j ↦ by
    obtain ⟨c, hc⟩ := tendsto_mulVec_pow_const_of_exists_pos_col hP hcol (Pi.single j (1 : ℝ))
    exact ⟨c, fun i ↦ by simpa only [mulVec_pi_single_one] using hc i⟩
  choose π hπlim using hconv
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hπ_nonneg : ∀ j : ι, 0 ≤ π j := fun j ↦
    ge_of_tendsto (hπlim j i₀) (Filter.Eventually.of_forall fun m ↦ (hP.pow m).nonneg i₀ j)
  have hπ_sum : ∑ j : ι, π j = 1 := by
    have hsum_lim := tendsto_finsetSum Finset.univ fun j _ ↦ hπlim j i₀
    have hconst : Filter.Tendsto (fun m : ℕ ↦ ∑ j : ι, (P ^ m) i₀ j) Filter.atTop (nhds 1) := by
      simp_rw [(hP.pow _).row_sum i₀]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hsum_lim hconst
  have hπ_prob : ProbabilityTheory.IsProbDist π := by
    rw [ProbabilityTheory.isProbDist_iff]; exact ⟨hπ_nonneg, hπ_sum⟩
  have hπ_stat : ProbabilityTheory.IsStationaryMeasure P π := by
    rw [ProbabilityTheory.isStationaryMeasure_iff]; ext j
    have hlhs := (Filter.tendsto_add_atTop_iff_nat 1).mpr (hπlim j i₀)
    have hrhs : Filter.Tendsto (fun m : ℕ ↦ ∑ k : ι, (P ^ m) i₀ k * P k j) Filter.atTop
        (nhds ((π ᵥ* P) j)) := by
      simpa [Matrix.vecMul, dotProduct] using
        tendsto_finsetSum Finset.univ fun k _ ↦ (hπlim k i₀).mul_const (P k j)
    have heq : (fun m : ℕ ↦ (P ^ (m + 1)) i₀ j) = (fun m : ℕ ↦ ∑ k : ι, (P ^ m) i₀ k * P k j) :=
      funext fun m ↦ by rw [pow_succ, Matrix.mul_apply]
    exact (tendsto_nhds_unique (heq ▸ hlhs) hrhs).symm
  exact ⟨π, ⟨hπ_prob, hπ_stat⟩, fun π' ⟨hπ'_prob, hπ'_stat⟩ ↦
    funext fun j ↦ stationary_entry_eq_of_col_tendsto hπ'_prob hπ'_stat (hπlim j)⟩

/-- **Entrywise convergence to the stationary distribution** under DeGroot's positive-column
condition: `(P ^ m) i j → π j` as `m → ∞` for every `i, j : ι`. -/
theorem tendsto_pow_apply_stationary_of_exists_pos_col {P : Matrix ι ι ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P)
    (hcol : ∃ n : ℕ, ∃ j₀ : ι, ∀ i : ι, 0 < (P ^ n) i j₀) {π : ι → ℝ}
    (hπ_prob : ProbabilityTheory.IsProbDist π)
    (hπ_stat : ProbabilityTheory.IsStationaryMeasure P π) (i j : ι) :
    Filter.Tendsto (fun m : ℕ ↦ (P ^ m) i j) Filter.atTop (nhds (π j)) := by
  obtain ⟨c, hc⟩ := tendsto_mulVec_pow_const_of_exists_pos_col hP hcol (Pi.single j (1 : ℝ))
  have hcol_lim : ∀ k : ι, Filter.Tendsto (fun m : ℕ ↦ (P ^ m) k j) Filter.atTop (nhds c) :=
    fun k ↦ by simpa only [mulVec_pi_single_one] using hc k
  rw [stationary_entry_eq_of_col_tendsto hπ_prob hπ_stat hcol_lim]
  exact hcol_lim i

/-- Matrix primitivity implies DeGroot's positive-column condition. -/
theorem exists_pos_col_of_isPrimitive {P : Matrix ι ι ℝ} (hPrim : P.IsPrimitive) :
    ∃ n : ℕ, ∃ j₀ : ι, ∀ i : ι, 0 < (P ^ n) i j₀ := by
  obtain ⟨k, _, hpos⟩ := hPrim.exists_pos_pow
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  exact ⟨k, j₀, fun i ↦ hpos i j₀⟩

end PositiveColumn

section MeasureConvergence

private lemma sInf_range_eq_inf' {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ} :
    sInf (Set.range f) = Finset.univ.inf' Finset.univ_nonempty f := by
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty f)
    (by rintro _ ⟨j, rfl⟩; exact Finset.inf'_le f (Finset.mem_univ j)))
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  rw [hi]
  exact csInf_le ⟨Finset.univ.inf' Finset.univ_nonempty f,
    by rintro _ ⟨j, rfl⟩; exact Finset.inf'_le f (Finset.mem_univ j)⟩ (Set.mem_range_self i)

private lemma sSup_range_eq_sup' {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ} :
    sSup (Set.range f) = Finset.univ.sup' Finset.univ_nonempty f := by
  refine le_antisymm (csSup_le (Set.range_nonempty f)
    (by rintro _ ⟨j, rfl⟩; exact Finset.le_sup' f (Finset.mem_univ j))) ?_
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  rw [hi]
  exact le_csSup ⟨Finset.univ.sup' Finset.univ_nonempty f,
    by rintro _ ⟨j, rfl⟩; exact Finset.le_sup' f (Finset.mem_univ j)⟩ (Set.mem_range_self i)

variable {ι Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- **DeGroot consensus convergence (Theorem 5)**: for every agent `i` and
event `A`, `F^{(m)}_i(A) → F^*(A)` as `m → ∞`. -/
theorem tendsto_iteratedOpinion_apply {P : Matrix ι ι ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P)
    (hcol : ∃ n : ℕ, ∃ j₀ : ι, ∀ i : ι, 0 < (P ^ n) i j₀)
    (F : ι → ProbabilityMeasure Ω) {π : ι → ℝ} (hπ_prob : ProbabilityTheory.IsProbDist π)
    (hπ_stat : ProbabilityTheory.IsStationaryMeasure P π) (i : ι) (A : Set Ω) :
    Filter.Tendsto (fun m : ℕ ↦ (iteratedOpinion P hP F m i : Measure Ω).real A) Filter.atTop
      (nhds ((consensusOpinion F π hπ_prob.nonneg hπ_prob.sum_eq_one : Measure Ω).real A)) := by
  simp_rw [iteratedOpinion_real_apply, consensusOpinion_real_apply]
  exact tendsto_finsetSum Finset.univ fun j _ ↦
    (tendsto_pow_apply_stationary_of_exists_pos_col hP hcol hπ_prob hπ_stat i j).mul_const _

/-- Lower probability of the `n`-th round credal set equals the minimum agent probability at
round `n`. -/
theorem credalLowerProb_iteratedCredalSet_eq_inf' (P : Matrix ι ι ℝ)
    (hP : ProbabilityTheory.IsStochasticMatrix P) (F : ι → ProbabilityMeasure Ω) (n : ℕ)
    (A : Set Ω) :
    credalLowerProb (iteratedCredalSet P hP F n) A =
      Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ (iteratedOpinion P hP F n i : Measure Ω).real A) := by
  rw [iteratedCredalSet_def, credalLowerProb_credalConvexHull (Set.range_nonempty _),
    credalLowerProb_eq_sInf_probValues, probValues_def, ← Set.range_comp]
  exact sInf_range_eq_inf'

/-- Upper probability of the `n`-th round credal set equals the maximum agent probability at
round `n`. -/
theorem credalUpperProb_iteratedCredalSet_eq_sup' (P : Matrix ι ι ℝ)
    (hP : ProbabilityTheory.IsStochasticMatrix P) (F : ι → ProbabilityMeasure Ω) (n : ℕ)
    (A : Set Ω) :
    credalUpperProb (iteratedCredalSet P hP F n) A =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ (iteratedOpinion P hP F n i : Measure Ω).real A) := by
  rw [iteratedCredalSet_def, credalUpperProb_credalConvexHull (Set.range_nonempty _),
    credalUpperProb_eq_sSup_probValues, probValues_def, ← Set.range_comp]
  exact sSup_range_eq_sup'

/-- Diameter of `probValues (iteratedCredalSet P hP F n) A` equals the oscillation of
`(P ^ n) *ᵥ (fun j ↦ (F j).real A)`. -/
theorem credalUpperProb_sub_credalLowerProb_iteratedCredalSet (P : Matrix ι ι ℝ)
    (hP : ProbabilityTheory.IsStochasticMatrix P) (F : ι → ProbabilityMeasure Ω) (n : ℕ)
    (A : Set Ω) :
    credalUpperProb (iteratedCredalSet P hP F n) A -
      credalLowerProb (iteratedCredalSet P hP F n) A =
      vecOsc ((P ^ n) *ᵥ fun j ↦ (F j : Measure Ω).real A) := by
  have hfn : (fun i ↦ (iteratedOpinion P hP F n i : Measure Ω).real A) =
      ((P ^ n) *ᵥ fun j ↦ (F j : Measure Ω).real A) :=
    funext fun i ↦ iteratedOpinion_real_apply_eq_mulVec P hP F n i A
  rw [credalUpperProb_iteratedCredalSet_eq_sup', credalLowerProb_iteratedCredalSet_eq_inf',
    vecOsc_def, hfn]

/-- **Nested credal intersection (Theorem 5)**: under DeGroot's
positive-column condition, `⋂ m, iteratedCredalSet P hP F m = {consensusOpinion F π ...}`. -/
theorem iInter_iteratedCredalSet_eq_singleton {P : Matrix ι ι ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P)
    (hcol : ∃ n : ℕ, ∃ j₀ : ι, ∀ i : ι, 0 < (P ^ n) i j₀)
    (F : ι → ProbabilityMeasure Ω) {π : ι → ℝ} (hπ_prob : ProbabilityTheory.IsProbDist π)
    (hπ_stat : ProbabilityTheory.IsStationaryMeasure P π) :
    (⋂ m : ℕ, iteratedCredalSet P hP F m) =
      {consensusOpinion F π hπ_prob.nonneg hπ_prob.sum_eq_one} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨Set.mem_iInter.mpr fun m ↦
    consensusOpinion_mem_iteratedCredalSet P hP F hπ_prob.nonneg hπ_prob.sum_eq_one hπ_stat m, ?_⟩
  intro Q hQ
  refine ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq _ _ fun A _ ↦ ?_
  have hreal : (Q : Measure Ω).real A =
      (consensusOpinion F π hπ_prob.nonneg hπ_prob.sum_eq_one : Measure Ω).real A := by
    have hdiff_le : ∀ m : ℕ,
        |(Q : Measure Ω).real A -
          (consensusOpinion F π hπ_prob.nonneg hπ_prob.sum_eq_one : Measure Ω).real A| ≤
          vecOsc ((P ^ m) *ᵥ fun j ↦ (F j : Measure Ω).real A) := fun m ↦ by
      have hQm := Set.mem_iInter.mp hQ m
      have hFm := consensusOpinion_mem_iteratedCredalSet P hP F hπ_prob.nonneg hπ_prob.sum_eq_one
        hπ_stat m
      rw [← credalUpperProb_sub_credalLowerProb_iteratedCredalSet P hP F m A, abs_sub_le_iff]
      constructor <;> linarith [credalLowerProb_le_of_mem hQm A, le_credalUpperProb_of_mem hQm A,
        credalLowerProb_le_of_mem hFm A, le_credalUpperProb_of_mem hFm A]
    have hle0 := le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_vecOsc_mulVec_pow_zero_of_exists_pos_col hP hcol fun j ↦ (F j : Measure Ω).real A)
      hdiff_le
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
  rwa [measureReal_def, measureReal_def,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hreal

/-- The DeGroot lower probability `n ↦ credalLowerProb (iteratedCredalSet P hP F n) A` is
monotone nondecreasing (`r ≤ s → underline{F}_r(A) ≤ underline{F}_s(A)`). -/
theorem credalLowerProb_iteratedCredalSet_mono (P : Matrix ι ι ℝ)
    (hP : ProbabilityTheory.IsStochasticMatrix P) (F : ι → ProbabilityMeasure Ω) (A : Set Ω) :
    Monotone (fun n ↦ credalLowerProb (iteratedCredalSet P hP F n) A) :=
  fun _ _ hrs ↦ credalLowerProb_anti_credal (iteratedCredalSet_nonempty P hP F _)
    (iteratedCredalSet_antitone P hP F hrs) A

/-- The DeGroot upper probability `n ↦ credalUpperProb (iteratedCredalSet P hP F n) A` is
antitone nonincreasing (`r ≤ s → overline{F}_s(A) ≤ overline{F}_r(A)`). -/
theorem credalUpperProb_iteratedCredalSet_anti (P : Matrix ι ι ℝ)
    (hP : ProbabilityTheory.IsStochasticMatrix P) (F : ι → ProbabilityMeasure Ω) (A : Set Ω) :
    Antitone (fun n ↦ credalUpperProb (iteratedCredalSet P hP F n) A) :=
  fun _ _ hrs ↦ credalUpperProb_mono_credal (iteratedCredalSet_nonempty P hP F _)
    (iteratedCredalSet_antitone P hP F hrs) A

/-- Convergence of `credalLowerProb (iteratedCredalSet P hP F m) A` to `F^*(A)` as `m → ∞`. -/
theorem tendsto_credalLowerProb_iteratedCredalSet {P : Matrix ι ι ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P)
    (hcol : ∃ n : ℕ, ∃ j₀ : ι, ∀ i : ι, 0 < (P ^ n) i j₀)
    (F : ι → ProbabilityMeasure Ω) {π : ι → ℝ} (hπ_prob : ProbabilityTheory.IsProbDist π)
    (hπ_stat : ProbabilityTheory.IsStationaryMeasure P π) (A : Set Ω) :
    Filter.Tendsto (fun m : ℕ ↦ credalLowerProb (iteratedCredalSet P hP F m) A) Filter.atTop
      (nhds ((consensusOpinion F π hπ_prob.nonneg hπ_prob.sum_eq_one : Measure Ω).real A)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hF_lim := tendsto_iteratedOpinion_apply hP hcol F hπ_prob hπ_stat i₀ A
  have hosc0 := tendsto_vecOsc_mulVec_pow_zero_of_exists_pos_col hP hcol
    (fun j ↦ (F j : Measure Ω).real A)
  have hlo : Filter.Tendsto (fun m : ℕ ↦ (iteratedOpinion P hP F m i₀ : Measure Ω).real A -
      vecOsc ((P ^ m) *ᵥ fun j ↦ (F j : Measure Ω).real A)) Filter.atTop
      (nhds ((consensusOpinion F π hπ_prob.nonneg hπ_prob.sum_eq_one : Measure Ω).real A)) := by
    simpa only [sub_zero] using hF_lim.sub hosc0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hF_lim (fun m ↦ ?_) (fun m ↦ ?_)
  · have hmem := iteratedOpinion_mem_iteratedCredalSet P hP F m i₀
    linarith [le_credalUpperProb_of_mem hmem A,
      credalUpperProb_sub_credalLowerProb_iteratedCredalSet P hP F m A]
  · exact credalLowerProb_le_of_mem (iteratedOpinion_mem_iteratedCredalSet P hP F m i₀) A

/-- Convergence of `credalUpperProb (iteratedCredalSet P hP F m) A` to `F^*(A)` as `m → ∞`. -/
theorem tendsto_credalUpperProb_iteratedCredalSet {P : Matrix ι ι ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P)
    (hcol : ∃ n : ℕ, ∃ j₀ : ι, ∀ i : ι, 0 < (P ^ n) i j₀)
    (F : ι → ProbabilityMeasure Ω) {π : ι → ℝ} (hπ_prob : ProbabilityTheory.IsProbDist π)
    (hπ_stat : ProbabilityTheory.IsStationaryMeasure P π) (A : Set Ω) :
    Filter.Tendsto (fun m : ℕ ↦ credalUpperProb (iteratedCredalSet P hP F m) A) Filter.atTop
      (nhds ((consensusOpinion F π hπ_prob.nonneg hπ_prob.sum_eq_one : Measure Ω).real A)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hF_lim := tendsto_iteratedOpinion_apply hP hcol F hπ_prob hπ_stat i₀ A
  have hosc0 := tendsto_vecOsc_mulVec_pow_zero_of_exists_pos_col hP hcol
    (fun j ↦ (F j : Measure Ω).real A)
  have hhi : Filter.Tendsto (fun m : ℕ ↦ (iteratedOpinion P hP F m i₀ : Measure Ω).real A +
      vecOsc ((P ^ m) *ᵥ fun j ↦ (F j : Measure Ω).real A)) Filter.atTop
      (nhds ((consensusOpinion F π hπ_prob.nonneg hπ_prob.sum_eq_one : Measure Ω).real A)) := by
    simpa only [add_zero] using hF_lim.add hosc0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hF_lim hhi (fun m ↦ ?_) (fun m ↦ ?_)
  · exact le_credalUpperProb_of_mem (iteratedOpinion_mem_iteratedCredalSet P hP F m i₀) A
  · have hmem := iteratedOpinion_mem_iteratedCredalSet P hP F m i₀
    linarith [credalLowerProb_le_of_mem hmem A,
      credalUpperProb_sub_credalLowerProb_iteratedCredalSet P hP F m A]

/-- If `F^*(A)` lies strictly inside `(underline{F}_r(A), overline{F}_r(A))`, then there exists a
later round `s > r` whose credal envelopes strictly constrict `A` relative to `𝓟_r`. -/
theorem exists_strictConstrictsCredal_iteratedCredalSet_of_mem_Ioo {P : Matrix ι ι ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P)
    (hcol : ∃ n : ℕ, ∃ j₀ : ι, ∀ i : ι, 0 < (P ^ n) i j₀)
    (F : ι → ProbabilityMeasure Ω) {π : ι → ℝ} (hπ_prob : ProbabilityTheory.IsProbDist π)
    (hπ_stat : ProbabilityTheory.IsStationaryMeasure P π) (r : ℕ) {A : Set Ω}
    (hmem : (consensusOpinion F π hπ_prob.nonneg hπ_prob.sum_eq_one : Measure Ω).real A ∈
      Set.Ioo (credalLowerProb (iteratedCredalSet P hP F r) A)
        (credalUpperProb (iteratedCredalSet P hP F r) A)) :
    ∃ s : ℕ, r < s ∧
      StrictConstrictsCredal (iteratedCredalSet P hP F r)
        (fun B ↦ credalLowerProb (iteratedCredalSet P hP F s) B)
        (fun B ↦ credalUpperProb (iteratedCredalSet P hP F s) B) A := by
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_credalLowerProb_iteratedCredalSet hP hcol F hπ_prob hπ_stat A).eventually
      (Ioi_mem_nhds hmem.1))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_credalUpperProb_iteratedCredalSet hP hcol F hπ_prob hπ_stat A).eventually
      (Iio_mem_nhds hmem.2))
  refine ⟨max (r + 1) (max N₁ N₂), by omega, ?_⟩
  rw [strictConstrictsCredal_iff]
  exact ⟨hN₁ _ (le_trans (le_max_left N₁ N₂) (le_max_right _ _)),
    hN₂ _ (le_trans (le_max_right N₁ N₂) (le_max_right _ _))⟩

omit [Nonempty ι] in
/-- DeGroot's consensus opinion `F^*` weakly uniformly constricts every event `A` on which the
initial credal set has non-degenerate uncertainty `underline{F}_0(A) < overline{F}_0(A)`. -/
theorem weakConstrictsPrecise_consensusOpinion (P : Matrix ι ι ℝ)
    (hP : ProbabilityTheory.IsStochasticMatrix P) (F : ι → ProbabilityMeasure Ω)
    {π : ι → ℝ} (hπ_prob : ProbabilityTheory.IsProbDist π) {A : Set Ω}
    (hlt : credalLowerProb (iteratedCredalSet P hP F 0) A <
      credalUpperProb (iteratedCredalSet P hP F 0) A) :
    WeakConstrictsPrecise (iteratedCredalSet P hP F 0)
      (consensusOpinion F π hπ_prob.nonneg hπ_prob.sum_eq_one) A := by
  have hmem := consensusOpinion_mem_initialCredalSet P hP F hπ_prob.nonneg hπ_prob.sum_eq_one
  have hlo := credalLowerProb_le_of_mem hmem A
  have hhi := le_credalUpperProb_of_mem hmem A
  rw [weakConstrictsPrecise_iff]
  rcases lt_or_ge (credalLowerProb (iteratedCredalSet P hP F 0) A)
      ((consensusOpinion F π hπ_prob.nonneg hπ_prob.sum_eq_one : Measure Ω).real A) with h | h
  · exact Or.inl ⟨h, hhi⟩
  · exact Or.inr ⟨hlo, by linarith⟩

omit [Nonempty ι] in
/-- When `F^*(A)` lies strictly inside `(underline{F}_0(A), overline{F}_0(A))`, DeGroot's
consensus opinion strictly uniformly constricts `A`. -/
theorem strictConstrictsPrecise_consensusOpinion_of_mem_Ioo (P : Matrix ι ι ℝ)
    (hP : ProbabilityTheory.IsStochasticMatrix P) (F : ι → ProbabilityMeasure Ω)
    {π : ι → ℝ} (hπ_prob : ProbabilityTheory.IsProbDist π) {A : Set Ω}
    (hmem : (consensusOpinion F π hπ_prob.nonneg hπ_prob.sum_eq_one : Measure Ω).real A ∈
      Set.Ioo (credalLowerProb (iteratedCredalSet P hP F 0) A)
        (credalUpperProb (iteratedCredalSet P hP F 0) A)) :
    StrictConstrictsPrecise (iteratedCredalSet P hP F 0)
      (consensusOpinion F π hπ_prob.nonneg hπ_prob.sum_eq_one) A :=
  strictConstrictsPrecise_iff.mpr hmem

end MeasureConvergence

end DeGrootConsensus

/-! ### 4. Aumann Bayesian Consensus Impossibility on Closed Finite-Agent Credal Sets -/

section BayesianComparison

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For finitely many agents `F : ι → ProbabilityMeasure Ω`, `probValues (Set.range F) A` is
closed in `ℝ`. -/
theorem probValues_range_isClosed {ι : Type*} [Finite ι] (F : ι → ProbabilityMeasure Ω)
    (A : Set Ω) : IsClosed (probValues (Set.range F) A) := by
  rw [probValues_def]; exact ((Set.finite_range F).image _).isClosed

/-- For finitely many agents `F : ι → ProbabilityMeasure Ω`, `probValues (credalConvexHull
(Set.range F)) A` is closed in `ℝ`. -/
theorem probValues_credalConvexHull_range_isClosed {ι : Type*} [Finite ι]
    (F : ι → ProbabilityMeasure Ω) (A : Set Ω) :
    IsClosed (probValues (credalConvexHull (Set.range F)) A) := by
  rw [probValues_credalConvexHull, probValues_def]
  exact Set.Finite.isClosed_convexHull (𝕜 := ℝ) ((Set.finite_range F).image _)

private lemma partition_total_prob {κ : Type*} [Fintype κ] (P : ProbabilityMeasure Ω)
    {A : Set Ω} (hA : MeasurableSet A) {E : κ → Set Ω} (hEm : ∀ k, MeasurableSet (E k))
    (hEd : Pairwise (Disjoint on E)) (hEu : (⋃ k, E k) = Set.univ) :
    (∑ k : κ, (P : Measure Ω).real (E k) = 1) ∧
      (∑ k : κ, ((P : Measure Ω)[|E k]).real A * (P : Measure Ω).real (E k) =
        (P : Measure Ω).real A) := by
  have hdisj : Set.Pairwise (↑(Finset.univ : Finset κ)) (fun k₁ k₂ ↦ Disjoint (E k₁) (E k₂)) :=
    fun k₁ _ k₂ _ hne ↦ hEd hne
  have hsum1 : ∑ k : κ, (P : Measure Ω).real (E k) = 1 := by
    have hunion : (⋃ k ∈ (Finset.univ : Finset κ), E k) = Set.univ := by simpa using hEu
    rw [← MeasureTheory.measureReal_biUnion_finset hdisj (fun k _ ↦ hEm k), hunion, probReal_univ]
  have hinter : ∀ k : κ,
      ((P : Measure Ω)[|E k]).real A * (P : Measure Ω).real (E k) =
        (P : Measure Ω).real (A ∩ E k) := fun k ↦ by
    by_cases h0 : (P : Measure Ω).real (E k) = 0
    · have hA0 : (P : Measure Ω).real (A ∩ E k) = 0 :=
        le_antisymm ((measureReal_mono Set.inter_subset_right).trans h0.le) measureReal_nonneg
      rw [hA0, h0, mul_zero]
    · rw [cond_measureReal_eq_div P (hEm k) A, div_mul_cancel₀ _ h0]
  have hunionA : (⋃ k ∈ (Finset.univ : Finset κ), A ∩ E k) = A := by
    ext ω; simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun ⟨_, hωA, _⟩ ↦ hωA, fun hωA ↦ ?_⟩
    rcases Set.mem_iUnion.mp (hEu.symm ▸ Set.mem_univ ω) with ⟨k, hωk⟩
    exact ⟨k, hωA, hωk⟩
  have hdisjA : Set.Pairwise (↑(Finset.univ : Finset κ))
      (fun k₁ k₂ ↦ Disjoint (A ∩ E k₁) (A ∩ E k₂)) :=
    fun k₁ _ k₂ _ hne ↦ (hEd hne).mono Set.inter_subset_right Set.inter_subset_right
  refine ⟨hsum1, ?_⟩
  simp_rw [hinter]
  rw [← MeasureTheory.measureReal_biUnion_finset hdisjA (fun k _ ↦ hA.inter (hEm k)), hunionA]

/-- When `probValues 𝓟 A` is closed, no finite measurable partition makes all Bayes lower
conditional probabilities strictly exceed `credalLowerProb 𝓟 A` on non-null cells. -/
theorem exists_bayesLowerProb_le_credalLowerProb_of_isClosed {κ : Type*} [Finite κ]
    {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty) {A : Set Ω} (hA : MeasurableSet A)
    (hcl : IsClosed (probValues 𝓟 A)) {E : κ → Set Ω} (hEm : ∀ k, MeasurableSet (E k))
    (hEd : Pairwise (Disjoint on E)) (hEu : (⋃ k, E k) = Set.univ) :
    ∃ k : κ, (∃ P ∈ 𝓟, (P : Measure Ω) (E k) ≠ 0) ∧
      bayesLowerProb 𝓟 A (E k) ≤ credalLowerProb 𝓟 A := by
  let _ := Fintype.ofFinite κ
  obtain ⟨P_min, hP_min, hmin⟩ := exists_mem_eq_credalLowerProb_of_isClosed h𝓟 hcl
  obtain ⟨hsum1, htot⟩ := partition_total_prob P_min hA hEm hEd hEu
  by_contra hnot
  have hge : ∀ k : κ, ((P_min : Measure Ω).real (E k) = 0) ∨
      credalLowerProb 𝓟 A < ((P_min : Measure Ω)[|E k]).real A := fun k ↦ by
    by_cases h0 : (P_min : Measure Ω) (E k) = 0
    · exact Or.inl (by simp [measureReal_def, h0])
    · right
      have hk : credalLowerProb 𝓟 A < bayesLowerProb 𝓟 A (E k) := by
        by_contra hle; exact hnot ⟨k, ⟨P_min, hP_min, h0⟩, not_lt.mp hle⟩
      exact hk.trans_le (bayesLowerProb_le_cond_of_mem hP_min A (E k))
  have hpos_ex : ∃ k : κ, 0 < (P_min : Measure Ω).real (E k) := by
    by_contra hzero
    have h0 : ∀ k : κ, (P_min : Measure Ω).real (E k) = 0 := fun k ↦
      le_antisymm (not_lt.mp fun hlt ↦ hzero ⟨k, hlt⟩) measureReal_nonneg
    simp [h0] at hsum1
  obtain ⟨k₀, hk₀⟩ := hpos_ex
  have hstrict :
      ∑ k : κ, credalLowerProb 𝓟 A * (P_min : Measure Ω).real (E k) <
        ∑ k : κ, ((P_min : Measure Ω)[|E k]).real A * (P_min : Measure Ω).real (E k) :=
    Finset.sum_lt_sum
      (fun k _ ↦ (hge k).elim (fun h ↦ by simp [h]) (mul_le_mul_of_nonneg_right ·.le
        measureReal_nonneg))
      ⟨k₀, Finset.mem_univ k₀, (hge k₀).elim (fun h ↦ absurd h hk₀.ne')
        (mul_lt_mul_of_pos_right · hk₀)⟩
  have hL : ∑ k : κ, credalLowerProb 𝓟 A * (P_min : Measure Ω).real (E k) =
      credalLowerProb 𝓟 A := by rw [← Finset.mul_sum, hsum1, mul_one]
  linarith [htot, hmin, hL]

/-- When `probValues 𝓟 A` is closed, no finite measurable partition makes all Bayes upper
conditional probabilities strictly smaller than `credalUpperProb 𝓟 A` on non-null cells. -/
theorem exists_credalUpperProb_le_bayesUpperProb_of_isClosed {κ : Type*} [Finite κ]
    {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty) {A : Set Ω} (hA : MeasurableSet A)
    (hcl : IsClosed (probValues 𝓟 A)) {E : κ → Set Ω} (hEm : ∀ k, MeasurableSet (E k))
    (hEd : Pairwise (Disjoint on E)) (hEu : (⋃ k, E k) = Set.univ) :
    ∃ k : κ, (∃ P ∈ 𝓟, (P : Measure Ω) (E k) ≠ 0) ∧
      credalUpperProb 𝓟 A ≤ bayesUpperProb 𝓟 A (E k) := by
  let _ := Fintype.ofFinite κ
  obtain ⟨P_max, hP_max, hmax⟩ := exists_mem_eq_credalUpperProb_of_isClosed h𝓟 hcl
  obtain ⟨hsum1, htot⟩ := partition_total_prob P_max hA hEm hEd hEu
  by_contra hnot
  have hle : ∀ k : κ, ((P_max : Measure Ω).real (E k) = 0) ∨
      ((P_max : Measure Ω)[|E k]).real A < credalUpperProb 𝓟 A := fun k ↦ by
    by_cases h0 : (P_max : Measure Ω) (E k) = 0
    · exact Or.inl (by simp [measureReal_def, h0])
    · right
      have hk : bayesUpperProb 𝓟 A (E k) < credalUpperProb 𝓟 A := by
        by_contra hge; exact hnot ⟨k, ⟨P_max, hP_max, h0⟩, not_lt.mp hge⟩
      exact (cond_le_bayesUpperProb_of_mem hP_max A (E k)).trans_lt hk
  have hpos_ex : ∃ k : κ, 0 < (P_max : Measure Ω).real (E k) := by
    by_contra hzero
    have h0 : ∀ k : κ, (P_max : Measure Ω).real (E k) = 0 := fun k ↦
      le_antisymm (not_lt.mp fun hlt ↦ hzero ⟨k, hlt⟩) measureReal_nonneg
    simp [h0] at hsum1
  obtain ⟨k₀, hk₀⟩ := hpos_ex
  have hstrict :
      ∑ k : κ, ((P_max : Measure Ω)[|E k]).real A * (P_max : Measure Ω).real (E k) <
        ∑ k : κ, credalUpperProb 𝓟 A * (P_max : Measure Ω).real (E k) :=
    Finset.sum_lt_sum
      (fun k _ ↦ (hle k).elim (fun h ↦ by simp [h]) (mul_le_mul_of_nonneg_right ·.le
        measureReal_nonneg))
      ⟨k₀, Finset.mem_univ k₀, (hle k₀).elim (fun h ↦ absurd h hk₀.ne')
        (mul_lt_mul_of_pos_right · hk₀)⟩
  have hR : ∑ k : κ, credalUpperProb 𝓟 A * (P_max : Measure Ω).real (E k) =
      credalUpperProb 𝓟 A := by rw [← Finset.mul_sum, hsum1, mul_one]
  linarith [htot, hmax, hR]

/-- **Aumann / Proposition 1 impossibility remark**: when `probValues 𝓟 A` is closed, generalized
Bayes' updating across any finite measurable partition `(E k)` cannot even weakly uniformly
constrict `A`. -/
theorem not_weakConstrictsCredal_bayes_of_isClosed {κ : Type*} [Fintype κ] [Nonempty κ]
    {𝓟 : Set (ProbabilityMeasure Ω)} (h𝓟 : 𝓟.Nonempty) {A : Set Ω} (hA : MeasurableSet A)
    (hcl : IsClosed (probValues 𝓟 A)) {E : κ → Set Ω} (hEm : ∀ k, MeasurableSet (E k))
    (hEd : Pairwise (Disjoint on E)) (hEu : (⋃ k, E k) = Set.univ) :
    ¬ WeakConstrictsCredal 𝓟
      (fun B ↦ Finset.univ.inf' Finset.univ_nonempty (fun k ↦ bayesLowerProb 𝓟 B (E k)))
      (fun B ↦ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ bayesUpperProb 𝓟 B (E k))) A := by
  intro hweak
  obtain ⟨k₁, _, hk₁⟩ :=
    exists_bayesLowerProb_le_credalLowerProb_of_isClosed h𝓟 hA hcl hEm hEd hEu
  obtain ⟨k₂, _, hk₂⟩ :=
    exists_credalUpperProb_le_bayesUpperProb_of_isClosed h𝓟 hA hcl hEm hEd hEu
  have hlo : Finset.univ.inf' Finset.univ_nonempty (fun k ↦ bayesLowerProb 𝓟 A (E k)) ≤
      credalLowerProb 𝓟 A :=
    (Finset.inf'_le (fun k ↦ bayesLowerProb 𝓟 A (E k)) (Finset.mem_univ k₁)).trans hk₁
  have hhi : credalUpperProb 𝓟 A ≤
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ bayesUpperProb 𝓟 A (E k)) :=
    hk₂.trans (Finset.le_sup' (fun k ↦ bayesUpperProb 𝓟 A (E k)) (Finset.mem_univ k₂))
  rw [weakConstrictsCredal_iff] at hweak
  rcases hweak with ⟨hlt, _⟩ | ⟨_, hlt⟩ <;> linarith

/-- Specialization of `not_weakConstrictsCredal_bayes_of_isClosed` to the initial finite-agent
DeGroot credal set `iteratedCredalSet P hP F 0`. -/
theorem not_weakConstrictsCredal_bayes_initialCredalSet {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [Fintype κ] [Nonempty κ] (P : Matrix ι ι ℝ)
    (hP : ProbabilityTheory.IsStochasticMatrix P) (F : ι → ProbabilityMeasure Ω)
    {A : Set Ω} (hA : MeasurableSet A) {E : κ → Set Ω} (hEm : ∀ k, MeasurableSet (E k))
    (hEd : Pairwise (Disjoint on E)) (hEu : (⋃ k, E k) = Set.univ) :
    ¬ WeakConstrictsCredal (iteratedCredalSet P hP F 0)
      (fun B ↦ Finset.univ.inf' Finset.univ_nonempty
        (fun k ↦ bayesLowerProb (iteratedCredalSet P hP F 0) B (E k)))
      (fun B ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun k ↦ bayesUpperProb (iteratedCredalSet P hP F 0) B (E k))) A := by
  rw [iteratedCredalSet_zero]
  exact not_weakConstrictsCredal_bayes_of_isClosed
    ((iteratedCredalSet_nonempty P hP F 0).mono (by rw [iteratedCredalSet_zero])) hA
    (probValues_credalConvexHull_range_isClosed F A) hEm hEd hEu

end BayesianComparison

/-! ### 5. Concrete `Fin 2` Witnesses -/

section ConcreteWitnesses

private lemma boolDirac_credal_bounds (P : Matrix (Fin 2) (Fin 2) ℝ)
    (hP : ProbabilityTheory.IsStochasticMatrix P) :
    let F : Fin 2 → ProbabilityMeasure Bool := fun i ↦
      if i = 0 then ⟨Measure.dirac false, inferInstance⟩ else ⟨Measure.dirac true, inferInstance⟩
    credalLowerProb (iteratedCredalSet P hP F 0) ({true} : Set Bool) = 0 ∧
      credalUpperProb (iteratedCredalSet P hP F 0) ({true} : Set Bool) = 1 := by
  intro F
  have hF0 : (F 0 : Measure Bool).real ({true} : Set Bool) = 0 := by simp [F, Measure.real]
  have hF1 : (F 1 : Measure Bool).real ({true} : Set Bool) = 1 := by simp [F, Measure.real]
  refine ⟨?_, ?_⟩
  · rw [credalLowerProb_iteratedCredalSet_eq_inf']
    simp_rw [iteratedOpinion_zero]
    refine le_antisymm ?_
      ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ measureReal_nonneg)
    exact (Finset.inf'_le (fun i ↦ (F i : Measure Bool).real {true})
      (Finset.mem_univ (0 : Fin 2))).trans_eq hF0
  · rw [credalUpperProb_iteratedCredalSet_eq_sup']
    simp_rw [iteratedOpinion_zero]
    refine le_antisymm ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i _ ↦
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) ?_
    exact hF1.symm.trans_le (Finset.le_sup' (fun i ↦ (F i : Measure Bool).real {true})
      (Finset.mem_univ (1 : Fin 2)))

/-- Concrete two-agent primitive DeGroot consensus witness on `Bool` (`P = [[3/4, 1/4],
[1/2, 1/2]]`, `π = (2/3, 1/3)`), exhibiting strict uniform constriction on `{true}`. -/
theorem deGroot_fin2_witness :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (hP : ProbabilityTheory.IsStochasticMatrix P)
      (F : Fin 2 → ProbabilityMeasure Bool) (π : Fin 2 → ℝ) (hπ : ProbabilityTheory.IsProbDist π),
      ProbabilityTheory.IsStationaryMeasure P π ∧
      P.IsPrimitive ∧
      (∃ n : ℕ, ∃ j₀ : Fin 2, ∀ i : Fin 2, 0 < (P ^ n) i j₀) ∧
      (⋂ m : ℕ, iteratedCredalSet P hP F m) =
        {consensusOpinion F π hπ.nonneg hπ.sum_eq_one} ∧
      StrictConstrictsPrecise (iteratedCredalSet P hP F 0)
        (consensusOpinion F π hπ.nonneg hπ.sum_eq_one) ({true} : Set Bool) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 3 / 4 else 1 / 4) else 1 / 2
  have hP : ProbabilityTheory.IsStochasticMatrix P :=
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P],
      fun i ↦ by fin_cases i <;> norm_num [P, Fin.sum_univ_two]⟩
  let F : Fin 2 → ProbabilityMeasure Bool := fun i ↦
    if i = 0 then ⟨Measure.dirac false, inferInstance⟩ else ⟨Measure.dirac true, inferInstance⟩
  let π : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 / 3 else 1 / 3
  have hπ : ProbabilityTheory.IsProbDist π := by
    rw [ProbabilityTheory.isProbDist_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [π], by norm_num [π, Fin.sum_univ_two]⟩
  have hπ_stat : ProbabilityTheory.IsStationaryMeasure P π := by
    rw [ProbabilityTheory.isStationaryMeasure_iff]
    ext j; fin_cases j <;> norm_num [P, π, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hPrim : P.IsPrimitive :=
    ⟨hP.nonneg, 1, Nat.one_pos, fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P]⟩
  have hcol := exists_pos_col_of_isPrimitive hPrim
  obtain ⟨hlo, hhi⟩ := boolDirac_credal_bounds P hP
  have hstar :
      (consensusOpinion F π hπ.nonneg hπ.sum_eq_one : Measure Bool).real ({true} : Set Bool) =
        1 / 3 := by
    rw [consensusOpinion_real_apply, Fin.sum_univ_two]; simp [F, π, Measure.real]
  refine ⟨P, hP, F, π, hπ, hπ_stat, hPrim, hcol,
    iInter_iteratedCredalSet_eq_singleton hP hcol F hπ hπ_stat, ?_⟩
  apply strictConstrictsPrecise_consensusOpinion_of_mem_Ioo P hP F hπ
  rw [hlo, hhi, hstar]; norm_num

/-- Concrete non-irreducible DeGroot consensus witness (`P = [[1, 0], [1/2, 1/2]]`, `π = (1, 0)`),
demonstrating that DeGroot's positive-column condition applies beyond irreducible chains and can
yield weak-but-not-strict uniform constriction on `{true}`. -/
theorem deGroot_nonirreducible_weak_witness :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (hP : ProbabilityTheory.IsStochasticMatrix P)
      (F : Fin 2 → ProbabilityMeasure Bool) (π : Fin 2 → ℝ) (hπ : ProbabilityTheory.IsProbDist π),
      ProbabilityTheory.IsStationaryMeasure P π ∧
      ¬ P.IsIrreducible ∧
      (∃ n : ℕ, ∃ j₀ : Fin 2, ∀ i : Fin 2, 0 < (P ^ n) i j₀) ∧
      (⋂ m : ℕ, iteratedCredalSet P hP F m) =
        {consensusOpinion F π hπ.nonneg hπ.sum_eq_one} ∧
      WeakConstrictsPrecise (iteratedCredalSet P hP F 0)
        (consensusOpinion F π hπ.nonneg hπ.sum_eq_one) ({true} : Set Bool) ∧
      ¬ StrictConstrictsPrecise (iteratedCredalSet P hP F 0)
        (consensusOpinion F π hπ.nonneg hπ.sum_eq_one) ({true} : Set Bool) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else 1 / 2
  have hP : ProbabilityTheory.IsStochasticMatrix P :=
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [P],
      fun i ↦ by fin_cases i <;> norm_num [P, Fin.sum_univ_two]⟩
  have hpow01 : ∀ k : ℕ, 0 < k → (P ^ k) 0 1 = 0 := fun k hk ↦ by
    induction k with
    | zero => exact absurd hk (Nat.not_lt_zero 0)
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp [P]
      · rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two]
        have h00 : P 0 0 = 1 := by simp [P]
        have h01 : P 0 1 = 0 := by simp [P]
        rw [h00, h01, ih hkpos]; norm_num
  have hnotIrr : ¬ P.IsIrreducible := fun hIrr ↦ by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hP.nonneg] at hIrr
    obtain ⟨k, hk, hpos⟩ := hIrr 0 1
    rw [hpow01 k hk] at hpos; exact lt_irrefl (0 : ℝ) hpos
  have hcol : ∃ n : ℕ, ∃ j₀ : Fin 2, ∀ i : Fin 2, 0 < (P ^ n) i j₀ :=
    ⟨1, 0, fun i ↦ by fin_cases i <;> norm_num [P]⟩
  let F : Fin 2 → ProbabilityMeasure Bool := fun i ↦
    if i = 0 then ⟨Measure.dirac false, inferInstance⟩ else ⟨Measure.dirac true, inferInstance⟩
  let π : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hπ : ProbabilityTheory.IsProbDist π := by
    rw [ProbabilityTheory.isProbDist_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [π], by norm_num [π, Fin.sum_univ_two]⟩
  have hπ_stat : ProbabilityTheory.IsStationaryMeasure P π := by
    rw [ProbabilityTheory.isStationaryMeasure_iff]
    ext j; fin_cases j <;> norm_num [P, π, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  obtain ⟨hlo, hhi⟩ := boolDirac_credal_bounds P hP
  have hstar :
      (consensusOpinion F π hπ.nonneg hπ.sum_eq_one : Measure Bool).real ({true} : Set Bool) =
        0 := by
    rw [consensusOpinion_real_apply, Fin.sum_univ_two]; simp [F, π, Measure.real]
  refine ⟨P, hP, F, π, hπ, hπ_stat, hnotIrr, hcol,
    iInter_iteratedCredalSet_eq_singleton hP hcol F hπ hπ_stat,
    weakConstrictsPrecise_consensusOpinion P hP F hπ (by rw [hlo, hhi]; exact zero_lt_one), ?_⟩
  rw [strictConstrictsPrecise_iff, hlo, hstar]
  intro h; exact lt_irrefl (0 : ℝ) h.1

end ConcreteWitnesses

end Papers.arxiv_2301_05655
