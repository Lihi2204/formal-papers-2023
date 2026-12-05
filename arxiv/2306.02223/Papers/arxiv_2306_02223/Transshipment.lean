module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long He, Ho-Yin Mak, "Prescriptive PCA:
   Dimensionality Reduction for Two-stage Stochastic Optimization", arXiv:2306.02223 (v1),
   https://arxiv.org/abs/2306.02223, DOI: https://doi.org/10.1145/3580305.3599474. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02223.Recourse

/-!
# Joint Production-Inventory Transshipment, Synthetic Demand, and NYC Taxi Pre-Allocation

Formalization of the application models and case studies from Sections 3.1–3.2 and Section 4 of He
and Mak (`arXiv:2306.02223v1`):

1. Two-stage joint production-inventory allocation with transshipment (`TransshipmentProblem`,
   `transshipmentFlowMatrix`, `transshipmentMatrix`, `transshipmentCost`, `transshipmentRhs`,
   `TransshipmentFirstStageFeasible`, `TransshipmentSecondStageFeasible`,
   `transshipmentSecondStageCost`, `transshipmentFirstStageObj`).
2. Complete recourse (`isCompleteRecourse_transshipmentMatrix`), dual feasibility
   (`nonempty_dualPolyhedron_transshipment`), and exact equivalence to the general recourse LP
   (`transshipmentSecondStageCost_eq_recourseValue`).
3. Synthetic demand generators (`syntheticDemand`, `syntheticDemandNoisy`) from primitive
   uncertainties.
4. NYC Manhattan taxi pre-allocation specialization (`nycTaxiProblem`,
   `nonempty_dualPolyhedron_nycTaxi`) and a non-degenerate two-node witness
   (`sampleTransshipmentProblem`).

## Main declarations

- `TransshipmentProblem`, `transshipmentFlowMatrix`, `transshipmentFlowMatrix_mulVec`,
  `transshipmentMatrix`, `transshipmentCost`, `transshipmentRhs`,
  `TransshipmentFirstStageFeasible`, `transshipmentFirstStageObj`,
  `TransshipmentSecondStageFeasible`, `transshipmentSecondStageObj`,
  `transshipmentSecondStageCost`, `isCompleteRecourse_transshipmentMatrix`,
  `nonempty_dualPolyhedron_transshipment`, `transshipmentSecondStageCost_eq_recourseValue`.
- `syntheticDemand`, `syntheticDemandNoisy`, `syntheticDemand_nonneg`,
  `syntheticDemandNoisy_nonneg`, `syntheticDemandNoisy_zero`.
- `nycTaxiProblem`, `nonempty_dualPolyhedron_nycTaxi`, `nycTaxiProblem_secondStageCost_eq`,
  `sampleTransshipmentProblem`, `isCompleteRecourse_sampleTransshipmentProblem`,
  `nonempty_dualPolyhedron_sampleTransshipmentProblem`,
  `sampleTransshipmentProblem_firstStageFeasible_zero`,
  `sampleTransshipmentProblem_secondStageCost_eq_recourseValue`.

## Source correspondence

Formalizes Sections 3.1–3.2 and 4 of `main.tex`
(`arXiv:2306.02223v1`):
- Section 3.1, `\eqref{eq:experiment}` & Section 3.2: `TransshipmentProblem`,
  `transshipmentMatrix`, `transshipmentCost`, `transshipmentRhs`,
  `transshipmentSecondStageCost`, `transshipmentSecondStageCost_eq_recourseValue`,
  `isCompleteRecourse_transshipmentMatrix`, `nonempty_dualPolyhedron_transshipment`,
  `syntheticDemand`, `syntheticDemandNoisy`.
- Section 4: `nycTaxiProblem`, `nonempty_dualPolyhedron_nycTaxi`,
  `nycTaxiProblem_secondStageCost_eq`, `sampleTransshipmentProblem`.
-/

@[expose] public section

open scoped Matrix NNReal
open MeasureTheory

namespace Papers.arxiv_2306_02223

section TransshipmentAndCaseStudies

/-- Data of a two-stage joint production-inventory allocation problem with transshipment
over demand nodes `I` and production sites `I'`. -/
@[ext]
structure TransshipmentProblem (I I' : Type*) where
  /-- Production capacity at each production site `i ∈ I'`. -/
  S : I' → ℝ
  /-- Unit production cost at each production site `i ∈ I'`. -/
  f : I' → ℝ
  /-- Unit first-stage shipment cost from production site `i ∈ I'` to demand node `j ∈ I`. -/
  c : I' → I → ℝ
  /-- Unit second-stage transshipment cost between demand nodes `i, j ∈ I`. -/
  cbar : I → I → ℝ
  /-- Unit shortage penalty cost for unmet demand at demand node `i ∈ I`. -/
  p : I → ℝ

/-- Second-stage flow-balance matrix on demand nodes `I` for transshipment and shortage
variables `(I × I) ⊕ I`. -/
def transshipmentFlowMatrix (I : Type*) [DecidableEq I] : Matrix I ((I × I) ⊕ I) ℝ :=
  Matrix.of fun k col ↦
    match col with
    | .inl (i, j) => (if j = k then (1 : ℝ) else 0) - (if i = k then (1 : ℝ) else 0)
    | .inr i => if i = k then (1 : ℝ) else 0

lemma transshipmentFlowMatrix_def (I : Type*) [DecidableEq I] :
    transshipmentFlowMatrix I =
      Matrix.of fun k col ↦
        match col with
        | .inl (i, j) => (if j = k then (1 : ℝ) else 0) - (if i = k then (1 : ℝ) else 0)
        | .inr i => if i = k then (1 : ℝ) else 0 := rfl

@[simp, grind =] lemma transshipmentFlowMatrix_apply_inl {I : Type*} [DecidableEq I] (k i j : I) :
    transshipmentFlowMatrix I k (Sum.inl (i, j)) =
      (if j = k then (1 : ℝ) else 0) - (if i = k then (1 : ℝ) else 0) := rfl

@[simp, grind =] lemma transshipmentFlowMatrix_apply_inr {I : Type*} [DecidableEq I] (k i : I) :
    transshipmentFlowMatrix I k (Sum.inr i) = if i = k then (1 : ℝ) else 0 := rfl

/-- Evaluation of `transshipmentFlowMatrix I *ᵥ u` at demand node `k`. -/
theorem transshipmentFlowMatrix_mulVec {I : Type*} [DecidableEq I] [Fintype I]
    (u : (I × I) ⊕ I → ℝ) (k : I) :
    (transshipmentFlowMatrix I *ᵥ u) k =
      -(∑ j : I, u (Sum.inl (k, j))) + (∑ j : I, u (Sum.inl (j, k))) + u (Sum.inr k) := by
  simp only [transshipmentFlowMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type, sub_mul, Finset.sum_sub_distrib]
  have h1 : (∑ x : I, ∑ y : I, (if y = k then (1 : ℝ) else 0) * u (Sum.inl (x, y))) =
      ∑ j : I, u (Sum.inl (j, k)) := Finset.sum_congr rfl fun x _ ↦ by simp
  have h2 : (∑ x : I, ∑ y : I, (if x = k then (1 : ℝ) else 0) * u (Sum.inl (x, y))) =
      ∑ j : I, u (Sum.inl (k, j)) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ ↦ by simp
  have h3 : (∑ x : I, (if x = k then (1 : ℝ) else 0) * u (Sum.inr x)) = u (Sum.inr k) := by simp
  rw [h1, h2, h3]
  ring

/-- Full second-stage technology matrix stacking flow-balance rows over `I` and nonnegativity
rows over `(I × I) ⊕ I`. -/
def transshipmentMatrix (I : Type*) [DecidableEq I] :
    Matrix (I ⊕ ((I × I) ⊕ I)) ((I × I) ⊕ I) ℝ :=
  Matrix.fromRows (transshipmentFlowMatrix I) 1

lemma transshipmentMatrix_def (I : Type*) [DecidableEq I] :
    transshipmentMatrix I = Matrix.fromRows (transshipmentFlowMatrix I) 1 := rfl

@[simp, grind =] lemma transshipmentMatrix_apply_inl {I : Type*} [DecidableEq I]
    (k : I) (col : (I × I) ⊕ I) :
    transshipmentMatrix I (Sum.inl k) col = transshipmentFlowMatrix I k col := rfl

@[simp, grind =] lemma transshipmentMatrix_apply_inr {I : Type*} [DecidableEq I]
    (row col : (I × I) ⊕ I) :
    transshipmentMatrix I (Sum.inr row) col =
      (1 : Matrix ((I × I) ⊕ I) ((I × I) ⊕ I) ℝ) row col := rfl

/-- Second-stage cost vector combining transshipment costs `cbar` and shortage penalties `p`. -/
def transshipmentCost {I : Type*} (cbar : I → I → ℝ) (p : I → ℝ) : (I × I) ⊕ I → ℝ :=
  Sum.elim (fun ij ↦ cbar ij.1 ij.2) p

lemma transshipmentCost_def {I : Type*} (cbar : I → I → ℝ) (p : I → ℝ) :
    transshipmentCost cbar p = Sum.elim (fun ij ↦ cbar ij.1 ij.2) p := rfl

@[simp, grind =] lemma transshipmentCost_inl {I : Type*} (cbar : I → I → ℝ) (p : I → ℝ)
    (ij : I × I) : transshipmentCost cbar p (Sum.inl ij) = cbar ij.1 ij.2 := rfl

@[simp, grind =] lemma transshipmentCost_inr {I : Type*} (cbar : I → I → ℝ) (p : I → ℝ)
    (i : I) : transshipmentCost cbar p (Sum.inr i) = p i := rfl

/-- Second-stage right-hand side vector encoding net residual demand `z_i - ∑_{j ∈ I'} X_{ji}`
and zero lower bounds on `(Y, w)`. -/
noncomputable def transshipmentRhs {I I' : Type*} [Fintype I']
    (X : I' → I → ℝ) (z : I → ℝ) : EuclideanSpace ℝ (I ⊕ ((I × I) ⊕ I)) :=
  WithLp.toLp 2 (Sum.elim (fun i ↦ z i - ∑ j : I', X j i) 0)

lemma transshipmentRhs_def {I I' : Type*} [Fintype I'] (X : I' → I → ℝ) (z : I → ℝ) :
    transshipmentRhs X z =
      WithLp.toLp 2 (Sum.elim (fun i ↦ z i - ∑ j : I', X j i) 0) := rfl

@[simp, grind =] lemma ofLp_transshipmentRhs_inl {I I' : Type*} [Fintype I']
    (X : I' → I → ℝ) (z : I → ℝ) (i : I) :
    (transshipmentRhs X z).ofLp (Sum.inl i) = z i - ∑ j : I', X j i := rfl

@[simp, grind =] lemma ofLp_transshipmentRhs_inr {I I' : Type*} [Fintype I']
    (X : I' → I → ℝ) (z : I → ℝ) (col : (I × I) ⊕ I) :
    (transshipmentRhs X z).ofLp (Sum.inr col) = 0 := rfl

/-- First-stage feasibility for `TransshipmentProblem`: `X ≥ 0` and capacity `∑_j X_{ij} ≤ S_i`. -/
def TransshipmentFirstStageFeasible {I I' : Type*} [Fintype I]
    (prob : TransshipmentProblem I I') (X : I' → I → ℝ) : Prop :=
  (∀ i j, 0 ≤ X i j) ∧ ∀ i, ∑ j : I, X i j ≤ prob.S i

lemma transshipmentFirstStageFeasible_def {I I' : Type*} [Fintype I]
    (prob : TransshipmentProblem I I') (X : I' → I → ℝ) :
    TransshipmentFirstStageFeasible prob X =
      ((∀ i j, 0 ≤ X i j) ∧ ∀ i, ∑ j : I, X i j ≤ prob.S i) := rfl

@[simp, grind =] lemma transshipmentFirstStageFeasible_iff {I I' : Type*} [Fintype I]
    {prob : TransshipmentProblem I I'} {X : I' → I → ℝ} :
    TransshipmentFirstStageFeasible prob X ↔
      (∀ i j, 0 ≤ X i j) ∧ ∀ i, ∑ j : I, X i j ≤ prob.S i := .rfl

/-- Second-stage feasibility for transshipment quantities `Y ≥ 0` and unmet demand `w ≥ 0`. -/
def TransshipmentSecondStageFeasible {I I' : Type*} [Fintype I] [Fintype I']
    (X : I' → I → ℝ) (z : I → ℝ) (Y : I → I → ℝ) (w : I → ℝ) : Prop :=
  (∀ i j, 0 ≤ Y i j) ∧ (∀ i, 0 ≤ w i) ∧
    ∀ i, z i - ∑ j : I', X j i ≤ -(∑ j : I, Y i j) + (∑ j : I, Y j i) + w i

lemma transshipmentSecondStageFeasible_def {I I' : Type*} [Fintype I] [Fintype I']
    (X : I' → I → ℝ) (z : I → ℝ) (Y : I → I → ℝ) (w : I → ℝ) :
    TransshipmentSecondStageFeasible X z Y w =
      ((∀ i j, 0 ≤ Y i j) ∧ (∀ i, 0 ≤ w i) ∧
        ∀ i, z i - ∑ j : I', X j i ≤ -(∑ j : I, Y i j) + (∑ j : I, Y j i) + w i) := rfl

@[simp, grind =] lemma transshipmentSecondStageFeasible_iff {I I' : Type*}
    [Fintype I] [Fintype I'] {X : I' → I → ℝ} {z : I → ℝ} {Y : I → I → ℝ} {w : I → ℝ} :
    TransshipmentSecondStageFeasible X z Y w ↔
      (∀ i j, 0 ≤ Y i j) ∧ (∀ i, 0 ≤ w i) ∧
        ∀ i, z i - ∑ j : I', X j i ≤ -(∑ j : I, Y i j) + (∑ j : I, Y j i) + w i := .rfl

/-- Second-stage objective value `∑_{i, j} cbar_{ij} Y_{ij} + ∑_i w_i p_i`. -/
def transshipmentSecondStageObj {I : Type*} [Fintype I]
    (cbar : I → I → ℝ) (p : I → ℝ) (Y : I → I → ℝ) (w : I → ℝ) : ℝ :=
  (∑ i : I, ∑ j : I, cbar i j * Y i j) + ∑ i : I, w i * p i

lemma transshipmentSecondStageObj_def {I : Type*} [Fintype I]
    (cbar : I → I → ℝ) (p : I → ℝ) (Y : I → I → ℝ) (w : I → ℝ) :
    transshipmentSecondStageObj cbar p Y w =
      (∑ i : I, ∑ j : I, cbar i j * Y i j) + ∑ i : I, w i * p i := rfl

@[simp, grind =] lemma transshipmentSecondStageObj_apply {I : Type*} [Fintype I]
    (cbar : I → I → ℝ) (p : I → ℝ) (Y : I → I → ℝ) (w : I → ℝ) :
    transshipmentSecondStageObj cbar p Y w =
      (∑ i : I, ∑ j : I, cbar i j * Y i j) + ∑ i : I, w i * p i := rfl

/-- Second-stage optimal recourse cost `h(X, z)` for the transshipment problem. -/
noncomputable def transshipmentSecondStageCost {I I' : Type*} [Fintype I] [Fintype I']
    (prob : TransshipmentProblem I I') (X : I' → I → ℝ) (z : I → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ Y w, TransshipmentSecondStageFeasible X z Y w ∧
    transshipmentSecondStageObj prob.cbar prob.p Y w = v}

lemma transshipmentSecondStageCost_def {I I' : Type*} [Fintype I] [Fintype I']
    (prob : TransshipmentProblem I I') (X : I' → I → ℝ) (z : I → ℝ) :
    transshipmentSecondStageCost prob X z =
      sInf {v : ℝ | ∃ Y w, TransshipmentSecondStageFeasible X z Y w ∧
        transshipmentSecondStageObj prob.cbar prob.p Y w = v} := rfl

@[simp, grind =] lemma transshipmentSecondStageCost_apply {I I' : Type*} [Fintype I] [Fintype I']
    (prob : TransshipmentProblem I I') (X : I' → I → ℝ) (z : I → ℝ) :
    transshipmentSecondStageCost prob X z =
      sInf {v : ℝ | ∃ Y w, TransshipmentSecondStageFeasible X z Y w ∧
        transshipmentSecondStageObj prob.cbar prob.p Y w = v} := rfl

/-- First-stage total expected cost objective for the transshipment problem. -/
noncomputable def transshipmentFirstStageObj {I I' : Type*} [Fintype I] [Fintype I']
    (prob : TransshipmentProblem I I') (μ : Measure (I → ℝ)) (X : I' → I → ℝ) : ℝ :=
  (∑ i : I', ∑ j : I, (prob.f i + prob.c i j) * X i j) +
    ∫ z, transshipmentSecondStageCost prob X z ∂μ

lemma transshipmentFirstStageObj_def {I I' : Type*} [Fintype I] [Fintype I']
    (prob : TransshipmentProblem I I') (μ : Measure (I → ℝ)) (X : I' → I → ℝ) :
    transshipmentFirstStageObj prob μ X =
      (∑ i : I', ∑ j : I, (prob.f i + prob.c i j) * X i j) +
        ∫ z, transshipmentSecondStageCost prob X z ∂μ := rfl

@[simp, grind =] lemma transshipmentFirstStageObj_apply {I I' : Type*} [Fintype I] [Fintype I']
    (prob : TransshipmentProblem I I') (μ : Measure (I → ℝ)) (X : I' → I → ℝ) :
    transshipmentFirstStageObj prob μ X =
      (∑ i : I', ∑ j : I, (prob.f i + prob.c i j) * X i j) +
        ∫ z, transshipmentSecondStageCost prob X z ∂μ := rfl

/-- The second-stage transshipment technology matrix satisfies complete recourse. -/
theorem isCompleteRecourse_transshipmentMatrix (I : Type*) [DecidableEq I] [Fintype I] :
    IsCompleteRecourse (transshipmentMatrix I) := by
  intro rhs
  let rFlow : I → ℝ := fun k ↦ rhs.ofLp (Sum.inl k)
  let rNonneg : (I × I) ⊕ I → ℝ := fun col ↦ rhs.ofLp (Sum.inr col)
  let y : I → I → ℝ := fun i j ↦ max (rNonneg (Sum.inl (i, j))) 0
  let w : I → ℝ := fun k ↦
    max (rNonneg (Sum.inr k)) (rFlow k + (∑ j : I, y k j) - ∑ j : I, y j k)
  refine ⟨Sum.elim (fun ij ↦ y ij.1 ij.2) w, ?_⟩
  rw [mem_recoursePrimalFeasible_iff, LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]
  rintro (k | col)
  · simp only [transshipmentMatrix, Matrix.fromRows_mulVec, Sum.elim_inl,
      transshipmentFlowMatrix_mulVec]
    have hw : rFlow k + (∑ j : I, y k j) - ∑ j : I, y j k ≤ w k := le_max_right _ _
    change rFlow k ≤ -(∑ j : I, y k j) + (∑ j : I, y j k) + w k
    linarith
  · simp only [transshipmentMatrix, Matrix.fromRows_mulVec, Sum.elim_inr, Matrix.one_mulVec]
    rcases col with ⟨i, j⟩ | k
    · exact le_max_left _ _
    · exact le_max_left _ _

/-- When `cbar ≥ 0` and `p ≥ 0`, the dual polyhedron of the transshipment LP is nonempty. -/
theorem nonempty_dualPolyhedron_transshipment {I : Type*} [DecidableEq I] [Fintype I]
    {cbar : I → I → ℝ} {p : I → ℝ}
    (hcbar : ∀ i j, 0 ≤ cbar i j) (hp : ∀ i, 0 ≤ p i) :
    (dualPolyhedron (transshipmentMatrix I) (transshipmentCost cbar p)).Nonempty := by
  refine ⟨Sum.elim 0 (transshipmentCost cbar p), ?_⟩
  rw [mem_dualPolyhedron_iff, transshipmentMatrix_def,
    LinearProgramming.isUnrestrictedIneqDualFeasible_fromRows_iff]
  refine ⟨?_, fun _ ↦ le_rfl, ?_⟩
  · rw [Matrix.mulVec_zero, zero_add, Matrix.transpose_one, Matrix.one_mulVec]
  · rintro (⟨i, j⟩ | k)
    · exact hcbar i j
    · exact hp k

private lemma transshipment_feasible_iff_recourse {I I' : Type*}
    [DecidableEq I] [Fintype I] [Fintype I']
    (X : I' → I → ℝ) (z : I → ℝ) (u : (I × I) ⊕ I → ℝ) :
    u ∈ recoursePrimalFeasible (transshipmentMatrix I) (transshipmentRhs X z) ↔
      TransshipmentSecondStageFeasible X z (fun i j ↦ u (Sum.inl (i, j)))
        (fun i ↦ u (Sum.inr i)) := by
  rw [mem_recoursePrimalFeasible_iff, LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff,
    transshipmentSecondStageFeasible_iff]
  constructor
  · intro hu
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · simpa [transshipmentMatrix, Matrix.fromRows_mulVec] using hu (Sum.inr (Sum.inl (i, j)))
    · simpa [transshipmentMatrix, Matrix.fromRows_mulVec] using hu (Sum.inr (Sum.inr i))
    · simpa [transshipmentMatrix, Matrix.fromRows_mulVec, transshipmentFlowMatrix_mulVec]
        using hu (Sum.inl i)
  · rintro ⟨hY, hw, hbal⟩ (k | (⟨i, j⟩ | k))
    · simpa [transshipmentMatrix, Matrix.fromRows_mulVec, transshipmentFlowMatrix_mulVec]
        using hbal k
    · simpa [transshipmentMatrix, Matrix.fromRows_mulVec] using hY i j
    · simpa [transshipmentMatrix, Matrix.fromRows_mulVec] using hw k

private lemma transshipment_obj_eq_recourse {I : Type*} [Fintype I]
    (cbar : I → I → ℝ) (p : I → ℝ) (u : (I × I) ⊕ I → ℝ) :
    recoursePrimalObj (transshipmentCost cbar p) u =
      transshipmentSecondStageObj cbar p (fun i j ↦ u (Sum.inl (i, j)))
        (fun i ↦ u (Sum.inr i)) := by
  simp only [recoursePrimalObj_apply, transshipmentSecondStageObj_apply, dotProduct,
    Fintype.sum_sum_type, Fintype.sum_prod_type, transshipmentCost_inl, transshipmentCost_inr]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Equivalence between `transshipmentSecondStageCost` and `recourseValue`. -/
theorem transshipmentSecondStageCost_eq_recourseValue {I I' : Type*}
    [DecidableEq I] [Fintype I] [Fintype I']
    (prob : TransshipmentProblem I I')
    (hcbar : ∀ i j, 0 ≤ prob.cbar i j) (hp : ∀ i, 0 ≤ prob.p i)
    (X : I' → I → ℝ) (z : I → ℝ) :
    transshipmentSecondStageCost prob X z =
      recourseValue (transshipmentMatrix I) (transshipmentCost prob.cbar prob.p)
        (transshipmentRhs X z) := by
  rw [recourseValue_eq_sInf_primal (isCompleteRecourse_transshipmentMatrix I)
    (nonempty_dualPolyhedron_transshipment hcbar hp), transshipmentSecondStageCost_apply]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨Y, w, hfeas, rfl⟩
    let u : (I × I) ⊕ I → ℝ := Sum.elim (fun ij ↦ Y ij.1 ij.2) w
    exact ⟨u, (transshipment_feasible_iff_recourse X z u).mpr hfeas,
      transshipment_obj_eq_recourse prob.cbar prob.p u⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨fun i j ↦ u (Sum.inl (i, j)), fun i ↦ u (Sum.inr i),
      (transshipment_feasible_iff_recourse X z u).mp hu,
      (transshipment_obj_eq_recourse prob.cbar prob.p u).symm⟩

/-- Synthetic demand model `z_i = φ_i * max(0, (ξ *ᵥ ζ)_i)` from primitive uncertainties `ζ`. -/
def syntheticDemand {I K : Type*} [Fintype K]
    (φ : I → ℝ) (ξ : Matrix I K ℝ) (ζ : K → ℝ) : I → ℝ :=
  fun i ↦ φ i * max 0 ((ξ *ᵥ ζ) i)

lemma syntheticDemand_def {I K : Type*} [Fintype K]
    (φ : I → ℝ) (ξ : Matrix I K ℝ) (ζ : K → ℝ) :
    syntheticDemand φ ξ ζ = fun i ↦ φ i * max 0 ((ξ *ᵥ ζ) i) := rfl

@[simp, grind =] lemma syntheticDemand_apply {I K : Type*} [Fintype K]
    (φ : I → ℝ) (ξ : Matrix I K ℝ) (ζ : K → ℝ) (i : I) :
    syntheticDemand φ ξ ζ i = φ i * max 0 ((ξ *ᵥ ζ) i) := rfl

/-- Noisy synthetic demand model `z_i = φ_i * max(0, (ξ *ᵥ ζ)_i + ε_i)`. -/
def syntheticDemandNoisy {I K : Type*} [Fintype K]
    (φ : I → ℝ) (ξ : Matrix I K ℝ) (ζ : K → ℝ) (ε : I → ℝ) : I → ℝ :=
  fun i ↦ φ i * max 0 ((ξ *ᵥ ζ) i + ε i)

lemma syntheticDemandNoisy_def {I K : Type*} [Fintype K]
    (φ : I → ℝ) (ξ : Matrix I K ℝ) (ζ : K → ℝ) (ε : I → ℝ) :
    syntheticDemandNoisy φ ξ ζ ε = fun i ↦ φ i * max 0 ((ξ *ᵥ ζ) i + ε i) := rfl

@[simp, grind =] lemma syntheticDemandNoisy_apply {I K : Type*} [Fintype K]
    (φ : I → ℝ) (ξ : Matrix I K ℝ) (ζ : K → ℝ) (ε : I → ℝ) (i : I) :
    syntheticDemandNoisy φ ξ ζ ε i = φ i * max 0 ((ξ *ᵥ ζ) i + ε i) := rfl

/-- When `φ ≥ 0`, `syntheticDemand` is coordinatewise nonnegative. -/
theorem syntheticDemand_nonneg {I K : Type*} [Fintype K]
    {φ : I → ℝ} (hφ : ∀ i, 0 ≤ φ i) (ξ : Matrix I K ℝ) (ζ : K → ℝ) (i : I) :
    0 ≤ syntheticDemand φ ξ ζ i :=
  mul_nonneg (hφ i) (le_max_left 0 _)

/-- When `φ ≥ 0`, `syntheticDemandNoisy` is coordinatewise nonnegative. -/
theorem syntheticDemandNoisy_nonneg {I K : Type*} [Fintype K]
    {φ : I → ℝ} (hφ : ∀ i, 0 ≤ φ i) (ξ : Matrix I K ℝ) (ζ : K → ℝ) (ε : I → ℝ) (i : I) :
    0 ≤ syntheticDemandNoisy φ ξ ζ ε i :=
  mul_nonneg (hφ i) (le_max_left 0 _)

/-- Zero perturbation reduces `syntheticDemandNoisy` to `syntheticDemand`. -/
theorem syntheticDemandNoisy_zero {I K : Type*} [Fintype K]
    (φ : I → ℝ) (ξ : Matrix I K ℝ) (ζ : K → ℝ) :
    syntheticDemandNoisy φ ξ ζ 0 = syntheticDemand φ ξ ζ := by
  ext i; simp

/-- NYC Manhattan taxi pre-allocation problem (`I' = I`, `f = 0`, `cbar = c`). -/
def nycTaxiProblem {I : Type*} (S : I → ℝ) (c : I → I → ℝ) (p : I → ℝ) :
    TransshipmentProblem I I where
  S := S
  f := 0
  c := c
  cbar := c
  p := p

lemma nycTaxiProblem_def {I : Type*} (S : I → ℝ) (c : I → I → ℝ) (p : I → ℝ) :
    nycTaxiProblem S c p = { S := S, f := 0, c := c, cbar := c, p := p } := rfl

@[simp, grind =] lemma nycTaxiProblem_f {I : Type*} (S : I → ℝ) (c : I → I → ℝ) (p : I → ℝ) :
    (nycTaxiProblem S c p).f = 0 := rfl

@[simp, grind =] lemma nycTaxiProblem_cbar {I : Type*} (S : I → ℝ) (c : I → I → ℝ) (p : I → ℝ) :
    (nycTaxiProblem S c p).cbar = c := rfl

/-- When `c ≥ 0` and `p ≥ 0`, the NYC taxi pre-allocation problem has a nonempty dual polyhedron. -/
theorem nonempty_dualPolyhedron_nycTaxi {I : Type*} [DecidableEq I] [Fintype I]
    {S : I → ℝ} {c : I → I → ℝ} {p : I → ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (hp : ∀ i, 0 ≤ p i) :
    (dualPolyhedron (transshipmentMatrix I)
      (transshipmentCost (nycTaxiProblem S c p).cbar (nycTaxiProblem S c p).p)).Nonempty :=
  nonempty_dualPolyhedron_transshipment hc hp

/-- Second-stage recourse equivalence specialized to the NYC taxi pre-allocation problem. -/
theorem nycTaxiProblem_secondStageCost_eq {I : Type*} [DecidableEq I] [Fintype I]
    (S : I → ℝ) (c : I → I → ℝ) (p : I → ℝ)
    (hc : ∀ i j, 0 ≤ c i j) (hp : ∀ i, 0 ≤ p i)
    (X : I → I → ℝ) (z : I → ℝ) :
    transshipmentSecondStageCost (nycTaxiProblem S c p) X z =
      recourseValue (transshipmentMatrix I) (transshipmentCost c p) (transshipmentRhs X z) :=
  transshipmentSecondStageCost_eq_recourseValue (nycTaxiProblem S c p) hc hp X z

/-- Concrete non-degenerate two-node joint production-inventory transshipment instance. -/
def sampleTransshipmentProblem : TransshipmentProblem (Fin 2) (Fin 2) where
  S := fun i ↦ if i = 0 then 10 else 12
  f := fun i ↦ if i = 0 then 2 else 3
  c := Matrix.of fun i j ↦ if i = j then 1 else 4
  cbar := Matrix.of fun i j ↦ if i = j then 0 else 2
  p := fun i ↦ if i = 0 then 10 else 12

/-- Complete recourse holds for `sampleTransshipmentProblem`. -/
theorem isCompleteRecourse_sampleTransshipmentProblem :
    IsCompleteRecourse (transshipmentMatrix (Fin 2)) :=
  isCompleteRecourse_transshipmentMatrix (Fin 2)

/-- Dual feasibility holds for `sampleTransshipmentProblem`. -/
theorem nonempty_dualPolyhedron_sampleTransshipmentProblem :
    (dualPolyhedron (transshipmentMatrix (Fin 2))
      (transshipmentCost sampleTransshipmentProblem.cbar
        sampleTransshipmentProblem.p)).Nonempty := by
  refine nonempty_dualPolyhedron_transshipment (fun i j ↦ ?_) (fun i ↦ ?_)
  · dsimp only [sampleTransshipmentProblem, Matrix.of_apply]; split_ifs <;> norm_num
  · dsimp only [sampleTransshipmentProblem]; split_ifs <;> norm_num

/-- Zero first-stage shipment is feasible for `sampleTransshipmentProblem`. -/
theorem sampleTransshipmentProblem_firstStageFeasible_zero :
    TransshipmentFirstStageFeasible sampleTransshipmentProblem 0 := by
  refine ⟨fun _ _ ↦ le_rfl, fun i ↦ ?_⟩
  dsimp only [sampleTransshipmentProblem]
  simp only [Pi.zero_apply, Finset.sum_const_zero]
  split_ifs <;> norm_num

/-- Strong duality holds between `transshipmentSecondStageCost` and `recourseValue` on
`sampleTransshipmentProblem`. -/
theorem sampleTransshipmentProblem_secondStageCost_eq_recourseValue
    (X : Fin 2 → Fin 2 → ℝ) (z : Fin 2 → ℝ) :
    transshipmentSecondStageCost sampleTransshipmentProblem X z =
      recourseValue (transshipmentMatrix (Fin 2))
        (transshipmentCost sampleTransshipmentProblem.cbar sampleTransshipmentProblem.p)
        (transshipmentRhs X z) := by
  refine transshipmentSecondStageCost_eq_recourseValue sampleTransshipmentProblem
    (fun i j ↦ ?_) (fun i ↦ ?_) X z
  · dsimp only [sampleTransshipmentProblem, Matrix.of_apply]; split_ifs <;> norm_num
  · dsimp only [sampleTransshipmentProblem]; split_ifs <;> norm_num

end TransshipmentAndCaseStudies

end Papers.arxiv_2306_02223
