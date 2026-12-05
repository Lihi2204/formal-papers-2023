module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, "Polynomial-Time Solvers for
   the Discrete $\infty$-Optimal Transport Problems", arXiv:2304.13467 (v1),
   https://arxiv.org/abs/2304.13467v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.BipartiteCoupling
public import PaperLib.Combinatorics.Optimization.PushRelabel
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteSupremal
public import PaperLib.Optimization.LinearProgramming.StandardForm
public import Papers.arxiv_2304_13467.Defs

import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3: General Kantorovich $\infty$-Optimal Transport Solver (`alg-solver-gene`)

Formalizes Section 3 of Meyer Scetbon (2023), covering the general discrete Kantorovich
$\infty$-optimal transport problem (`eq-general-wass`), lower semicontinuity and attainment of its
supremal objective, the support-restricted linear program `check-coup(P_temp, a, b)` together with
its standard-form LP representation and constructive $O(\max(n, m)^3)$ push--relabel realization via
`Combinatorics.Network.checkCoup`, Remark 1 (`rmq`) on permutation extreme points under both
unnormalized unit marginals and normalized uniform marginals, Algorithm 2 (`alg-solver-gene`)
`kantInfOTSolver` with its termination, optimality, measure-theoretic `OTInf` bridge, and
$O(nm \max(n, m)^3)$ operation / $O(nm)$ memory bounds, and an explicit $2 \times 3$ asymmetric
Kantorovich witness.

## Main declarations

- `Papers.arxiv_2304_13467.kantDiscreteObj_lowerSemicontinuousOn`,
  `exists_isDiscreteCoupling_kantDiscreteOpt`, `kantDiscreteOpt_le_of_isDiscreteCoupling`,
  `le_kantDiscreteOpt`.
- `Papers.arxiv_2304_13467.SupportCouplingSet`, `checkCoupLPVal`, `supportCells`,
  `checkCoupLPMat`, `supportCouplingSet_nonempty_iff_exists_isPrimalFeasible`,
  `supportCouplingSet_nonempty_iff_exists_isPrimalOptimal`, `checkCoupLPVal_ne_top_iff`,
  `checkCoupLP_eq_one_or_top`, `supportCouplingSet_nonempty_iff_edgeSupported`,
  `supportCouplingSet_nonempty_iff_checkCoup`, `checkCoupLPVal_eq_top_iff_checkCoup_eq_none`.
- `Papers.arxiv_2304_13467.isExtreme_supportCouplingSet`,
  `extremePoints_supportCouplingSet_ones`, `extremePoints_supportCouplingSet_uniform`,
  `supportCouplingSet_uniform_nonempty_iff`, `kantDiscreteOpt_uniform_eq_mongeDiscreteOpt`.
- `Papers.arxiv_2304_13467.KantSolverResult`, `kantInfOTSolverAux`, `kantInfOTSolver`,
  `kantInfOTSolver_step_bounds`, `kantInfOTSolver_coupling_pos_at_step`,
  `kantInfOTSolver_correct`, `otInf_discreteMeasure_eq_kantInfOTSolver`,
  `kantInfOTSolver_ops_le_nat`, `kantInfOTSolver_ops_le_real`,
  `kantInfOTSolver_ops_le_real_mul`, `kantInfOTSolver_mem_cells_eq`.
- `Papers.arxiv_2304_13467.asymWitnessA`, `asymWitnessB`, `asymWitnessCost`,
  `kantDiscreteOpt_asymWitness_eq`, `kantInfOTSolver_asymWitness`.

## Source correspondence

- `neurips_2023.tex` (`arXiv:2304.13467v1`), Section 3
  (, lines 175–215):
  - Equation: `kantDiscreteObj_lowerSemicontinuousOn`,
    `exists_isDiscreteCoupling_kantDiscreteOpt`.
  - Linear program `\tag{check-coup(P_temp, a, b)}` (lines 184–188): `SupportCouplingSet`,
    `checkCoupLPVal`, `supportCouplingSet_nonempty_iff_exists_isPrimalFeasible`,
    `checkCoupLPVal_ne_top_iff`, `supportCouplingSet_nonempty_iff_checkCoup`.
  - Remark 1 (lines 190–192): `extremePoints_supportCouplingSet_ones`,
    `extremePoints_supportCouplingSet_uniform`, `supportCouplingSet_uniform_nonempty_iff`,
    `kantDiscreteOpt_uniform_eq_mongeDiscreteOpt`.
  - Algorithm 2 (, lines 194–215): `KantSolverResult`,
    `kantInfOTSolverAux`, `kantInfOTSolver`, `kantInfOTSolver_step_bounds`,
    `kantInfOTSolver_correct`, `otInf_discreteMeasure_eq_kantInfOTSolver`,
    `kantInfOTSolver_ops_le_nat`, `kantInfOTSolver_ops_le_real`, `kantInfOTSolver_mem_cells_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_13467

open Finset MeasureTheory Set
open scoped ENNReal Matrix Topology

/-! ### 1. Well-Posedness and Attainment of Discrete Kantorovich $\infty$-OT (`eq-general-wass`) -/

section WellPosedness

private lemma kantDiscreteObj_eq {n m : ℕ} (C P : Fin n → Fin m → ℝ) :
    kantDiscreteObj C P = discreteSupCost C P := rfl

private lemma kantDiscreteOpt_eq {n m : ℕ} (C : Fin n → Fin m → ℝ) (a : Fin n → ℝ)
    (b : Fin m → ℝ) :
    kantDiscreteOpt C a b =
      sInf ((discreteSupCost C) '' {P : Fin n → Fin m → ℝ | IsDiscreteCoupling a b P}) := rfl

private lemma mongeDiscreteOpt_eq {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) :
    mongeDiscreteOpt C = minMongeSupCost C := rfl

/-- Lower semicontinuity of the discrete Kantorovich $\infty$-OT objective
`P ↦ max_{(i, j) : P_{i, j} > 0} C_{i, j}` on nonnegative matrices with a positive entry. -/
theorem kantDiscreteObj_lowerSemicontinuousOn {n m : ℕ} (C : Fin n → Fin m → ℝ) :
    LowerSemicontinuousOn (kantDiscreteObj C)
      {P : Fin n → Fin m → ℝ | (∀ i j, 0 ≤ P i j) ∧ ∃ i j, 0 < P i j} :=
  discreteSupCost_lowerSemicontinuousOn C

/-- Existence of an optimal discrete coupling attaining `kantDiscreteOpt C a b` whenever
`a ∈ Δ_n^+` and `b ∈ Δ_m^+`. -/
theorem exists_isDiscreteCoupling_kantDiscreteOpt {n m : ℕ} (C : Fin n → Fin m → ℝ)
    {a : Fin n → ℝ} {b : Fin m → ℝ} (ha : IsPositiveSimplex a) (hb : IsPositiveSimplex b) :
    ∃ P₀ : Fin n → Fin m → ℝ, IsDiscreteCoupling a b P₀ ∧
      (∀ P : Fin n → Fin m → ℝ, IsDiscreteCoupling a b P →
        kantDiscreteObj C P₀ ≤ kantDiscreteObj C P) ∧
      kantDiscreteObj C P₀ = kantDiscreteOpt C a b := by
  obtain ⟨P₀, hP₀, hmin⟩ :=
    exists_isDiscreteCoupling_discreteSupCost_isMin C ha.isWeightVec hb.isWeightVec
  refine ⟨P₀, hP₀, hmin, ?_⟩
  rw [kantDiscreteObj_eq, kantDiscreteOpt_eq]
  exact le_antisymm
    (le_csInf ⟨_, P₀, hP₀, rfl⟩ (by rintro _ ⟨P, hP, rfl⟩; exact hmin P hP))
    (csInf_le ⟨discreteSupCost C P₀, by rintro _ ⟨P, hP, rfl⟩; exact hmin P hP⟩ ⟨P₀, hP₀, rfl⟩)

/-- Every feasible discrete coupling `P` between positive-simplex marginals bounds
`kantDiscreteOpt C a b` from above. -/
theorem kantDiscreteOpt_le_of_isDiscreteCoupling {n m : ℕ} (C : Fin n → Fin m → ℝ)
    {a : Fin n → ℝ} {b : Fin m → ℝ} (ha : IsPositiveSimplex a) (hb : IsPositiveSimplex b)
    {P : Fin n → Fin m → ℝ} (hP : IsDiscreteCoupling a b P) :
    kantDiscreteOpt C a b ≤ kantDiscreteObj C P := by
  obtain ⟨P₀, _, hmin, heq⟩ := exists_isDiscreteCoupling_kantDiscreteOpt C ha hb
  exact heq.symm.trans_le (hmin P hP)

/-- Any uniform lower bound on `kantDiscreteObj C P` over all discrete couplings `P` of `a` and `b`
bounds `kantDiscreteOpt C a b` from below. -/
theorem le_kantDiscreteOpt {n m : ℕ} (C : Fin n → Fin m → ℝ)
    {a : Fin n → ℝ} {b : Fin m → ℝ} (ha : IsPositiveSimplex a) (hb : IsPositiveSimplex b)
    {r : ℝ} (hr : ∀ P : Fin n → Fin m → ℝ, IsDiscreteCoupling a b P → r ≤ kantDiscreteObj C P) :
    r ≤ kantDiscreteOpt C a b := by
  obtain ⟨P₀, hP₀, _, heq⟩ := exists_isDiscreteCoupling_kantDiscreteOpt C ha hb
  exact (hr P₀ hP₀).trans_eq heq

end WellPosedness

/-! ### 2. Support-Restricted LP `check-coup(P_temp, a, b)` and `checkCoup` Bridge -/

section CheckCoupLP

/-- Constraint set of the linear program `check-coup(P_temp, a, b)`: discrete couplings `P` of `a`
and `b` satisfying `P i j = 0` whenever `P_temp i j = 0`. -/
def SupportCouplingSet {n m : ℕ} (P_temp : Fin n → Fin m → ℝ) (a : Fin n → ℝ)
    (b : Fin m → ℝ) : Set (Fin n → Fin m → ℝ) :=
  {P | IsDiscreteCoupling a b P ∧ ∀ i j, P_temp i j = 0 → P i j = 0}

@[simp]
theorem mem_supportCouplingSet_iff {n m : ℕ} {P_temp : Fin n → Fin m → ℝ}
    {a : Fin n → ℝ} {b : Fin m → ℝ} {P : Fin n → Fin m → ℝ} :
    P ∈ SupportCouplingSet P_temp a b ↔
      IsDiscreteCoupling a b P ∧ ∀ i j, P_temp i j = 0 → P i j = 0 :=
  Iff.rfl

/-- Extended-real optimal value `inf_{P ∈ SupportCouplingSet P_temp a b} ∑_{i,j} P_{i,j}` in
`WithTop ℝ`, evaluating to `⊤` (`+∞`) when `SupportCouplingSet P_temp a b` is empty. -/
noncomputable def checkCoupLPVal {n m : ℕ} (P_temp : Fin n → Fin m → ℝ) (a : Fin n → ℝ)
    (b : Fin m → ℝ) : WithTop ℝ :=
  sInf ((fun P : Fin n → Fin m → ℝ ↦ ((∑ i, ∑ j, P i j : ℝ) : WithTop ℝ)) ''
    SupportCouplingSet P_temp a b)

/-- When `SupportCouplingSet P_temp a b` is empty, `checkCoupLPVal P_temp a b = ⊤`. -/
theorem checkCoupLPVal_eq_top_of_empty {n m : ℕ} {P_temp : Fin n → Fin m → ℝ}
    {a : Fin n → ℝ} {b : Fin m → ℝ} (hempty : SupportCouplingSet P_temp a b = ∅) :
    checkCoupLPVal P_temp a b = ⊤ := by
  simp [checkCoupLPVal, hempty]

/-- When `SupportCouplingSet P_temp a b` is nonempty, every feasible `P` has total mass `∑ i, a i`,
so `checkCoupLPVal P_temp a b = ((∑ i, a i : ℝ) : WithTop ℝ)`. -/
theorem checkCoupLPVal_eq_coe_of_nonempty {n m : ℕ} {P_temp : Fin n → Fin m → ℝ}
    {a : Fin n → ℝ} {b : Fin m → ℝ} (hne : (SupportCouplingSet P_temp a b).Nonempty) :
    checkCoupLPVal P_temp a b = ((∑ i, a i : ℝ) : WithTop ℝ) := by
  have himg : ((fun P : Fin n → Fin m → ℝ ↦ ((∑ i, ∑ j, P i j : ℝ) : WithTop ℝ)) ''
      SupportCouplingSet P_temp a b) =
      ((fun r : ℝ ↦ (r : WithTop ℝ)) '' ({∑ i, a i} : Set ℝ)) := by
    ext z
    simp only [Set.mem_image, Set.mem_singleton_iff, exists_eq_left]
    refine ⟨fun ⟨P, hP, hz⟩ ↦ by rwa [← hP.1.sum_sum_eq_sum_left], fun hz ↦ ?_⟩
    obtain ⟨P₀, hP₀⟩ := hne
    exact ⟨P₀, hP₀, by rwa [hP₀.1.sum_sum_eq_sum_left]⟩
  rw [checkCoupLPVal, himg, ← WithTop.coe_sInf' (Set.singleton_nonempty _) bddBelow_singleton,
    csInf_singleton]

/-- `checkCoupLPVal P_temp a b` is finite (`≠ ⊤`) if and only if `SupportCouplingSet P_temp a b` is
nonempty. -/
theorem checkCoupLPVal_ne_top_iff {n m : ℕ} (P_temp : Fin n → Fin m → ℝ) (a : Fin n → ℝ)
    (b : Fin m → ℝ) :
    checkCoupLPVal P_temp a b ≠ ⊤ ↔ (SupportCouplingSet P_temp a b).Nonempty := by
  rcases (SupportCouplingSet P_temp a b).eq_empty_or_nonempty with hempty | hne
  · simp [checkCoupLPVal_eq_top_of_empty hempty, hempty]
  · simp [checkCoupLPVal_eq_coe_of_nonempty hne, hne]

/-- For `a ∈ Δ_n^+`, `checkCoupLPVal P_temp a b` equals `(1 : WithTop ℝ)` when feasible and `⊤`
when infeasible. -/
theorem checkCoupLP_eq_one_or_top {n m : ℕ} (P_temp : Fin n → Fin m → ℝ)
    {a : Fin n → ℝ} (ha : IsPositiveSimplex a) (b : Fin m → ℝ) :
    (checkCoupLPVal P_temp a b = 1 ↔ (SupportCouplingSet P_temp a b).Nonempty) ∧
      (checkCoupLPVal P_temp a b = 1 ∨ checkCoupLPVal P_temp a b = ⊤) := by
  rcases (SupportCouplingSet P_temp a b).eq_empty_or_nonempty with hempty | hne
  · simp [checkCoupLPVal_eq_top_of_empty hempty, hempty]
  · have hval : checkCoupLPVal P_temp a b = 1 := by
      rw [checkCoupLPVal_eq_coe_of_nonempty hne, ha.2, WithTop.coe_one]
    exact ⟨by simp [hval, hne], Or.inl hval⟩

/-- Active index cells `{(i, j) | P_temp i j ≠ 0}` of `P_temp` (zero-eliminated LP variables). -/
noncomputable def supportCells {n m : ℕ} (P_temp : Fin n → Fin m → ℝ) :
    Finset (Fin n × Fin m) :=
  let _ : DecidablePred (fun p : Fin n × Fin m ↦ P_temp p.1 p.2 ≠ 0) :=
    fun _ ↦ Classical.propDecidable _
  Finset.univ.filter fun p ↦ P_temp p.1 p.2 ≠ 0

@[simp]
theorem mem_supportCells_iff {n m : ℕ} {P_temp : Fin n → Fin m → ℝ} {p : Fin n × Fin m} :
    p ∈ supportCells P_temp ↔ P_temp p.1 p.2 ≠ 0 := by
  classical
  change p ∈ @Finset.filter (Fin n × Fin m) (fun q ↦ P_temp q.1 q.2 ≠ 0)
    (fun _ ↦ Classical.propDecidable _) Finset.univ ↔ P_temp p.1 p.2 ≠ 0
  simp

/-- Standard-form LP equality matrix `A` on active cells `supportCells P_temp` encoding row sums
`Sum.inl i` and column sums `Sum.inr j`. -/
noncomputable def checkCoupLPMat {n m : ℕ} (P_temp : Fin n → Fin m → ℝ) :
    Matrix (Fin n ⊕ Fin m) (supportCells P_temp) ℝ :=
  Matrix.of fun row col ↦
    match row with
    | Sum.inl i => if col.1.1 = i then 1 else 0
    | Sum.inr j => if col.1.2 = j then 1 else 0

/-- Extend an active-variable vector `x : supportCells P_temp → ℝ` by `0` outside
`supportCells P_temp` to a full `Fin n → Fin m → ℝ` matrix. -/
noncomputable def extendSupportCoupling {n m : ℕ} (P_temp : Fin n → Fin m → ℝ)
    (x : supportCells P_temp → ℝ) : Fin n → Fin m → ℝ :=
  let _ : DecidablePred (fun p : Fin n × Fin m ↦ p ∈ supportCells P_temp) :=
    fun _ ↦ Classical.propDecidable _
  fun i j ↦ if h : (i, j) ∈ supportCells P_temp then x ⟨(i, j), h⟩ else 0

private lemma extendSupportCoupling_eq_of_mem {n m : ℕ} {P_temp : Fin n → Fin m → ℝ}
    (x : supportCells P_temp → ℝ) {i : Fin n} {j : Fin m} (h : (i, j) ∈ supportCells P_temp) :
    extendSupportCoupling P_temp x i j = x ⟨(i, j), h⟩ :=
  dite_eq_left h

private lemma extendSupportCoupling_eq_zero_of_notMem {n m : ℕ} {P_temp : Fin n → Fin m → ℝ}
    (x : supportCells P_temp → ℝ) {i : Fin n} {j : Fin m} (h : (i, j) ∉ supportCells P_temp) :
    extendSupportCoupling P_temp x i j = 0 :=
  dite_eq_right h

private lemma sum_supportCells_eq_univ {n m : ℕ} (P_temp : Fin n → Fin m → ℝ)
    (x : supportCells P_temp → ℝ) (w : Fin n × Fin m → ℝ) :
    (∑ col : supportCells P_temp, w col.1 * x col) =
      ∑ p : Fin n × Fin m, w p * extendSupportCoupling P_temp x p.1 p.2 := by
  classical
  have hsub : (∑ col : supportCells P_temp, w col.1 * x col) =
      ∑ p ∈ supportCells P_temp, w p * extendSupportCoupling P_temp x p.1 p.2 := by
    rw [← Finset.sum_coe_sort (supportCells P_temp)]
    exact Finset.sum_congr rfl fun ⟨⟨i, j⟩, hm⟩ _ ↦ by
      rw [extendSupportCoupling_eq_of_mem x hm]
  rw [hsub]
  exact Finset.sum_subset (Finset.subset_univ _) fun ⟨i, j⟩ _ hnot ↦ by
    rw [extendSupportCoupling_eq_zero_of_notMem x hnot, mul_zero]

private lemma mulVec_checkCoupLPMat_inl {n m : ℕ} (P_temp : Fin n → Fin m → ℝ)
    (x : supportCells P_temp → ℝ) (i : Fin n) :
    (checkCoupLPMat P_temp *ᵥ x) (Sum.inl i) = ∑ j : Fin m, extendSupportCoupling P_temp x i j := by
  change (∑ col : supportCells P_temp, (if col.1.1 = i then (1 : ℝ) else 0) * x col) = _
  rw [sum_supportCells_eq_univ P_temp x (fun p ↦ if p.1 = i then 1 else 0),
    Fintype.sum_prod_type]
  simp

private lemma mulVec_checkCoupLPMat_inr {n m : ℕ} (P_temp : Fin n → Fin m → ℝ)
    (x : supportCells P_temp → ℝ) (j : Fin m) :
    (checkCoupLPMat P_temp *ᵥ x) (Sum.inr j) = ∑ i : Fin n, extendSupportCoupling P_temp x i j := by
  change (∑ col : supportCells P_temp, (if col.1.2 = j then (1 : ℝ) else 0) * x col) = _
  rw [sum_supportCells_eq_univ P_temp x (fun p ↦ if p.2 = j then 1 else 0),
    Fintype.sum_prod_type_right]
  simp

private lemma isPrimalFeasible_checkCoupLPMat_iff {n m : ℕ} (P_temp : Fin n → Fin m → ℝ)
    (a : Fin n → ℝ) (b : Fin m → ℝ) (x : supportCells P_temp → ℝ) :
    LinearProgramming.IsPrimalFeasible (checkCoupLPMat P_temp) (Sum.elim a b) x ↔
      extendSupportCoupling P_temp x ∈ SupportCouplingSet P_temp a b := by
  rw [LinearProgramming.isPrimalFeasible_iff, mem_supportCouplingSet_iff, isDiscreteCoupling_iff]
  refine ⟨fun ⟨heq, hnn⟩ ↦ ⟨⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩, fun i j hz ↦ ?_⟩,
      fun ⟨⟨hnn, hrow, hcol⟩, _⟩ ↦ ⟨?_, fun ⟨⟨i, j⟩, hmem⟩ ↦ ?_⟩⟩
  · by_cases hmem : (i, j) ∈ supportCells P_temp
    · rw [extendSupportCoupling_eq_of_mem x hmem]; exact hnn ⟨(i, j), hmem⟩
    · rw [extendSupportCoupling_eq_zero_of_notMem x hmem]
  · rw [← mulVec_checkCoupLPMat_inl, congrFun heq (Sum.inl i)]; rfl
  · rw [← mulVec_checkCoupLPMat_inr, congrFun heq (Sum.inr j)]; rfl
  · refine extendSupportCoupling_eq_zero_of_notMem x ?_
    rw [mem_supportCells_iff]
    exact not_not.mpr hz
  · ext row
    rcases row with i | j
    · rw [mulVec_checkCoupLPMat_inl, Sum.elim_inl, hrow i]
    · rw [mulVec_checkCoupLPMat_inr, Sum.elim_inr, hcol j]
  · rw [← extendSupportCoupling_eq_of_mem x hmem]
    exact hnn i j

private lemma one_dotProduct_eq_sum_left {n m : ℕ} {P_temp : Fin n → Fin m → ℝ}
    {a : Fin n → ℝ} {b : Fin m → ℝ} {x : supportCells P_temp → ℝ}
    (hx : LinearProgramming.IsPrimalFeasible (checkCoupLPMat P_temp) (Sum.elim a b) x) :
    (1 : supportCells P_temp → ℝ) ⬝ᵥ x = ∑ i : Fin n, a i := by
  have hmem := ((isPrimalFeasible_checkCoupLPMat_iff P_temp a b x).mp hx).1
  change (∑ col : supportCells P_temp, (1 : ℝ) * x col) = ∑ i : Fin n, a i
  rw [sum_supportCells_eq_univ P_temp x (fun _ ↦ 1), Fintype.sum_prod_type]
  simpa using hmem.sum_sum_eq_sum_left

/-- Exact standard-form LP feasibility characterization of `SupportCouplingSet P_temp a b` via
`LinearProgramming.IsPrimalFeasible` on active support variables `supportCells P_temp`. -/
theorem supportCouplingSet_nonempty_iff_exists_isPrimalFeasible {n m : ℕ}
    (P_temp : Fin n → Fin m → ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ) :
    (SupportCouplingSet P_temp a b).Nonempty ↔
      ∃ x : supportCells P_temp → ℝ,
        LinearProgramming.IsPrimalFeasible (checkCoupLPMat P_temp) (Sum.elim a b) x := by
  refine ⟨fun ⟨P, hP⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨extendSupportCoupling P_temp x,
      (isPrimalFeasible_checkCoupLPMat_iff P_temp a b x).mp hx⟩⟩
  let x : supportCells P_temp → ℝ := fun col ↦ P col.1.1 col.1.2
  refine ⟨x, (isPrimalFeasible_checkCoupLPMat_iff P_temp a b x).mpr ?_⟩
  have hext : extendSupportCoupling P_temp x = P := by
    ext i j
    by_cases hm : (i, j) ∈ supportCells P_temp
    · exact extendSupportCoupling_eq_of_mem x hm
    · rw [extendSupportCoupling_eq_zero_of_notMem x hm]
      rw [mem_supportCells_iff, not_not] at hm
      exact (hP.2 i j hm).symm
  rwa [hext]

/-- Exact standard-form LP optimality characterization of `SupportCouplingSet P_temp a b` with unit
objective `c = 1` via `LinearProgramming.IsPrimalOptimal`. -/
theorem supportCouplingSet_nonempty_iff_exists_isPrimalOptimal {n m : ℕ}
    (P_temp : Fin n → Fin m → ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ) :
    (SupportCouplingSet P_temp a b).Nonempty ↔
      ∃ x : supportCells P_temp → ℝ,
        LinearProgramming.IsPrimalOptimal (checkCoupLPMat P_temp) (Sum.elim a b) 1 x := by
  rw [supportCouplingSet_nonempty_iff_exists_isPrimalFeasible]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, LinearProgramming.isPrimalOptimal_iff.mpr ⟨hx, fun x' hx' ↦ ?_⟩⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, hx.isPrimalFeasible⟩⟩
  rw [one_dotProduct_eq_sum_left hx, one_dotProduct_eq_sum_left hx']

/-- When `P_temp` is nonnegative, membership in `SupportCouplingSet P_temp a b` coincides with
`TauCeti.IsEdgeSupportedCoupling (fun i j ↦ 0 < P_temp i j) a b`. -/
theorem mem_supportCouplingSet_iff_isEdgeSupportedCoupling {n m : ℕ}
    {P_temp : Fin n → Fin m → ℝ} (hP_temp : ∀ i j, 0 ≤ P_temp i j)
    (a : Fin n → ℝ) (b : Fin m → ℝ) (P : Fin n → Fin m → ℝ) :
    P ∈ SupportCouplingSet P_temp a b ↔
      TauCeti.IsEdgeSupportedCoupling (fun i j ↦ 0 < P_temp i j) a b P := by
  rw [mem_supportCouplingSet_iff, isDiscreteCoupling_iff, TauCeti.isEdgeSupportedCoupling_iff]
  refine ⟨fun ⟨⟨hnn, hrow, hcol⟩, hsupp⟩ ↦ ⟨hnn, fun i j hnot ↦ ?_, hrow, hcol⟩,
      fun ⟨hnn, hsupp, hrow, hcol⟩ ↦ ⟨⟨hnn, hrow, hcol⟩, fun i j hz ↦ ?_⟩⟩
  · exact hsupp i j (le_antisymm (not_lt.mp hnot) (hP_temp i j))
  · exact hsupp i j (by simp [hz])

/-- Nonemptiness of `SupportCouplingSet P_temp a b` for `P_temp ≥ 0` is equivalent to existence of
a `TauCeti.IsEdgeSupportedCoupling` along `(fun i j ↦ 0 < P_temp i j)`. -/
theorem supportCouplingSet_nonempty_iff_edgeSupported {n m : ℕ}
    {P_temp : Fin n → Fin m → ℝ} (hP_temp : ∀ i j, 0 ≤ P_temp i j)
    (a : Fin n → ℝ) (b : Fin m → ℝ) :
    (SupportCouplingSet P_temp a b).Nonempty ↔
      ∃ P, TauCeti.IsEdgeSupportedCoupling (fun i j ↦ 0 < P_temp i j) a b P :=
  exists_congr fun P ↦ mem_supportCouplingSet_iff_isEdgeSupportedCoupling hP_temp a b P

/-- Constructive $O(\max(n, m)^3)$ bridge: for `P_temp ≥ 0`, `SupportCouplingSet P_temp a b` is
nonempty if and only if `Combinatorics.Network.checkCoup (fun i j ↦ 0 < P_temp i j) a b` returns
`some _`. -/
theorem supportCouplingSet_nonempty_iff_checkCoup {n m : ℕ}
    {P_temp : Fin n → Fin m → ℝ} (hP_temp : ∀ i j, 0 ≤ P_temp i j)
    (a : Fin n → ℝ) (b : Fin m → ℝ) :
    (SupportCouplingSet P_temp a b).Nonempty ↔
      (Combinatorics.Network.checkCoup (fun i j ↦ 0 < P_temp i j) a b).isSome :=
  (supportCouplingSet_nonempty_iff_edgeSupported hP_temp a b).trans
    (Combinatorics.Network.exists_isEdgeSupportedCoupling_iff_checkCoup
      (fun i j ↦ 0 < P_temp i j) a b)

/-- Whenever `Combinatorics.Network.checkCoup` returns `some P` on `P_temp ≥ 0`, `P` belongs to
`SupportCouplingSet P_temp a b`. -/
theorem mem_supportCouplingSet_of_checkCoup_eq_some {n m : ℕ}
    {P_temp : Fin n → Fin m → ℝ} (hP_temp : ∀ i j, 0 ≤ P_temp i j)
    {a : Fin n → ℝ} {b : Fin m → ℝ} {P : Fin n → Fin m → ℝ}
    (h : Combinatorics.Network.checkCoup (fun i j ↦ 0 < P_temp i j) a b = some P) :
    P ∈ SupportCouplingSet P_temp a b :=
  (mem_supportCouplingSet_iff_isEdgeSupportedCoupling hP_temp a b P).mpr
    (Combinatorics.Network.isEdgeSupportedCoupling_checkCoupMatrix _ a b h)

/-- Exact equivalence between the paper's loop guard `check-coup(P_temp, a, b) = +∞` and
`Combinatorics.Network.checkCoup ... = none` for `P_temp ≥ 0`. -/
theorem checkCoupLPVal_eq_top_iff_checkCoup_eq_none {n m : ℕ}
    {P_temp : Fin n → Fin m → ℝ} (hP_temp : ∀ i j, 0 ≤ P_temp i j)
    (a : Fin n → ℝ) (b : Fin m → ℝ) :
    checkCoupLPVal P_temp a b = ⊤ ↔
      Combinatorics.Network.checkCoup (fun i j ↦ 0 < P_temp i j) a b = none := by
  rw [← not_ne_iff, checkCoupLPVal_ne_top_iff, supportCouplingSet_nonempty_iff_checkCoup hP_temp,
    Option.not_isSome_iff_eq_none]

end CheckCoupLP

/-! ### 3. Remark 1: Uniform Marginals, Extreme Points, and Monge Equivalence -/

section RemarkUniform

/-- `SupportCouplingSet P_temp a b` is an extreme subset (`IsExtreme ℝ`) of the transportation
polytope `{P | IsDiscreteCoupling a b P}`, as it is cut out by zero constraints on nonnegative
coordinates. -/
theorem isExtreme_supportCouplingSet {n m : ℕ} (P_temp : Fin n → Fin m → ℝ)
    (a : Fin n → ℝ) (b : Fin m → ℝ) :
    IsExtreme ℝ {P : Fin n → Fin m → ℝ | IsDiscreteCoupling a b P}
      (SupportCouplingSet P_temp a b) := by
  refine ⟨fun _ hP ↦ hP.1, fun P₁ hP₁ P₂ hP₂ P hP hseg ↦ ⟨hP₁, fun i j hzero ↦ ?_⟩⟩
  rcases hseg with ⟨t₁, t₂, ht₁, ht₂, _, hcomb⟩
  have hij : t₁ * P₁ i j + t₂ * P₂ i j = 0 := by
    have hval := congrFun (congrFun hcomb i) j
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hP.2 i j hzero] using hval
  have h1 : 0 ≤ t₁ * P₁ i j := mul_nonneg ht₁.le (hP₁.nonneg i j)
  have h2 : 0 ≤ t₂ * P₂ i j := mul_nonneg ht₂.le (hP₂.nonneg i j)
  have ht₁P₁ : t₁ * P₁ i j = 0 := le_antisymm (by linarith) h1
  exact (mul_eq_zero.mp ht₁P₁).resolve_left ht₁.ne'

/-- **Extreme points of `SupportCouplingSet` for unit marginals `a = b = 1`.**
For any `n : ℕ` and `P_temp : Fin n → Fin n → ℝ`, the extreme points of
`SupportCouplingSet P_temp 1 1` are precisely the permutation matrices `Equiv.Perm.permMatrix ℝ σ`
whose permutation `σ ∈ S_n` satisfies `P_temp i (σ i) ≠ 0` for all `i`. -/
theorem extremePoints_supportCouplingSet_ones {n : ℕ} (P_temp : Fin n → Fin n → ℝ) :
    Set.extremePoints ℝ
        (SupportCouplingSet P_temp (fun _ : Fin n ↦ (1 : ℝ)) (fun _ : Fin n ↦ (1 : ℝ))) =
      {fun i j ↦ Equiv.Perm.permMatrix ℝ σ i j |
        (σ : Equiv.Perm (Fin n)) (_ : ∀ i, P_temp i (σ i) ≠ 0)} := by
  let S : Set (Fin n → Fin n → ℝ) :=
    {W : Fin n → Fin n → ℝ |
      IsDiscreteCoupling (fun _ : Fin n ↦ (1 : ℝ)) (fun _ : Fin n ↦ (1 : ℝ)) W}
  let e : (Fin n → Fin n → ℝ) ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ := Matrix.ofLinearEquiv ℝ
  have he_map : e '' S = (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    ext M
    simp only [Set.mem_image, S, SetLike.mem_coe]
    constructor
    · rintro ⟨W, hW, rfl⟩
      exact mem_doublyStochastic_iff_sum.2 ((isDiscreteCoupling_iff _ _ _).1 hW)
    · intro hM
      exact ⟨e.symm M, (isDiscreteCoupling_iff _ _ _).2 (mem_doublyStochastic_iff_sum.1 hM),
        e.apply_symm_apply M⟩
  have himg := image_extremePoints e S
  rw [he_map, extremePoints_doublyStochastic] at himg
  have hextr_ones :
      Set.extremePoints ℝ S =
      {fun i j ↦ Equiv.Perm.permMatrix ℝ σ i j | σ : Equiv.Perm (Fin n)} := by
    ext W
    constructor
    · intro hW
      have hm : e W ∈ {σ.permMatrix ℝ | σ : Equiv.Perm (Fin n)} :=
        himg ▸ Set.mem_image_of_mem e hW
      obtain ⟨σ, hσ⟩ := hm
      exact ⟨σ, ((e.symm_apply_apply W).symm.trans (congrArg e.symm hσ.symm)).symm⟩
    · rintro ⟨σ, rfl⟩
      have hm : e (fun i j ↦ σ.permMatrix ℝ i j) ∈ e '' Set.extremePoints ℝ S := by
        rw [himg]
        exact ⟨σ, rfl⟩
      obtain ⟨W', hW', hWeq⟩ := hm
      rwa [← e.injective hWeq]
  rw [(isExtreme_supportCouplingSet P_temp _ _).extremePoints_eq, hextr_ones]
  ext P
  simp only [Set.mem_inter_iff, mem_supportCouplingSet_iff, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨_, hsupp⟩, ⟨σ, rfl⟩⟩
    refine ⟨σ, fun i h0 ↦ ?_, rfl⟩
    have hval := hsupp i (σ i) h0
    dsimp only at hval
    have hp : Equiv.Perm.permMatrix ℝ σ i (σ i) = (1 : ℝ) := by simp [Equiv.toPEquiv_apply]
    rw [hp] at hval
    exact one_ne_zero hval
  · rintro ⟨σ, hσ, rfl⟩
    have hmem_ext :
        (fun i j ↦ Equiv.Perm.permMatrix ℝ σ i j) ∈
          Set.extremePoints ℝ {W : Fin n → Fin n → ℝ |
            IsDiscreteCoupling (fun _ : Fin n ↦ (1 : ℝ)) (fun _ : Fin n ↦ (1 : ℝ)) W} := by
      rw [hextr_ones]
      exact ⟨σ, rfl⟩
    refine ⟨⟨extremePoints_subset hmem_ext, fun i j hz ↦ ?_⟩, ⟨σ, rfl⟩⟩
    have hj : j ≠ σ i := fun heq ↦ hσ i (heq ▸ hz)
    simp [Equiv.toPEquiv_apply, Ne.symm hj]

/-- **Extreme points of `SupportCouplingSet` for uniform probability marginals.**
When `n ≥ 1` and both marginals equal `(1/n, …, 1/n)`, the extreme points of
`SupportCouplingSet P_temp unif unif` are precisely the scaled permutation matrices `(1/n) P_σ`
whose permutation `σ ∈ S_n` satisfies `P_temp i (σ i) ≠ 0` for all `i`. -/
theorem extremePoints_supportCouplingSet_uniform {n : ℕ} [NeZero n]
    (P_temp : Fin n → Fin n → ℝ) :
    Set.extremePoints ℝ
        (SupportCouplingSet P_temp (fun _ : Fin n ↦ (n : ℝ)⁻¹)
          (fun _ : Fin n ↦ (n : ℝ)⁻¹)) =
      {fun i j ↦ (n : ℝ)⁻¹ * (Equiv.Perm.permMatrix ℝ σ i j) |
        (σ : Equiv.Perm (Fin n)) (_ : ∀ i, P_temp i (σ i) ≠ 0)} := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hextr := extremePoints_setOf_isDiscreteCoupling_uniform (ι := Fin n)
  simp only [Fintype.card_fin] at hextr
  rw [(isExtreme_supportCouplingSet P_temp _ _).extremePoints_eq, hextr]
  ext P
  simp only [Set.mem_inter_iff, mem_supportCouplingSet_iff, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨_, hsupp⟩, ⟨σ, rfl⟩⟩
    refine ⟨σ, fun i h0 ↦ ?_, rfl⟩
    have hval := hsupp i (σ i) h0
    dsimp only at hval
    have hp : Equiv.Perm.permMatrix ℝ σ i (σ i) = (1 : ℝ) := by simp [Equiv.toPEquiv_apply]
    rw [hp, mul_one] at hval
    exact (inv_pos.mpr hn_pos).ne' hval
  · rintro ⟨σ, hσ, rfl⟩
    have hmem_ext :
        (fun i j ↦ (n : ℝ)⁻¹ * Equiv.Perm.permMatrix ℝ σ i j) ∈
          Set.extremePoints ℝ
            {W : Fin n → Fin n → ℝ |
              IsDiscreteCoupling (fun _ : Fin n ↦ (n : ℝ)⁻¹)
                (fun _ : Fin n ↦ (n : ℝ)⁻¹) W} := by
      rw [hextr]
      exact ⟨σ, rfl⟩
    refine ⟨⟨extremePoints_subset hmem_ext, fun i j hz ↦ ?_⟩, ⟨σ, rfl⟩⟩
    have hj : j ≠ σ i := fun heq ↦ hσ i (heq ▸ hz)
    simp [Equiv.toPEquiv_apply, Ne.symm hj]

/-- For uniform probability marginals `(1/n, …, 1/n)`, `SupportCouplingSet P_temp unif unif` is
nonempty if and only if `P_temp` supports a permutation `σ ∈ S_n` (`∀ i, P_temp i (σ i) ≠ 0`). -/
theorem supportCouplingSet_uniform_nonempty_iff {n : ℕ} [NeZero n]
    (P_temp : Fin n → Fin n → ℝ) :
    (SupportCouplingSet P_temp (fun _ : Fin n ↦ (n : ℝ)⁻¹)
        (fun _ : Fin n ↦ (n : ℝ)⁻¹)).Nonempty ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i, P_temp i (σ i) ≠ 0 := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  refine ⟨fun ⟨P, hP_coup, hP_supp⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · have hds : ((n : ℝ) • Matrix.of P) ∈ doublyStochastic ℝ (Fin n) := by
      have hiff := isDiscreteCoupling_uniform_iff_mem_doublyStochastic (ι := Fin n) P
      simp only [Fintype.card_fin] at hiff
      exact hiff.mp hP_coup
    obtain ⟨α, hα0, hαsum, hαeq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hds
    have hex_σ : ∃ σ : Equiv.Perm (Fin n), 0 < α σ := by
      by_contra h
      push Not at h
      have h0 : ∑ σ : Equiv.Perm (Fin n), α σ = 0 :=
        Finset.sum_eq_zero fun σ _ ↦ le_antisymm (h σ) (hα0 σ)
      linarith
    obtain ⟨σ, hσ_pos⟩ := hex_σ
    refine ⟨σ, fun i h0 ↦ ?_⟩
    have hPi0 : P i (σ i) = 0 := hP_supp i (σ i) h0
    have hle : α σ ≤ ((n : ℝ) • Matrix.of P) i (σ i) := by
      have h1 : (α σ • σ.permMatrix ℝ) i (σ i) = α σ := by simp [Equiv.toPEquiv_apply]
      have h2 : (α σ • σ.permMatrix ℝ) i (σ i) ≤
          ∑ τ : Equiv.Perm (Fin n), (α τ • τ.permMatrix ℝ) i (σ i) :=
        Finset.single_le_sum (f := fun τ : Equiv.Perm (Fin n) ↦ (α τ • τ.permMatrix ℝ) i (σ i))
          (fun τ _ ↦ mul_nonneg (hα0 τ) (by simp [Equiv.toPEquiv_apply]; split_ifs <;> norm_num))
          (Finset.mem_univ σ)
      have h3 : (∑ τ : Equiv.Perm (Fin n), (α τ • τ.permMatrix ℝ) i (σ i)) =
          ((n : ℝ) • Matrix.of P) i (σ i) := by
        rw [← Matrix.sum_apply, hαeq]
      exact (h1.symm.trans_le h2).trans_eq h3
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hPi0, mul_zero] at hle
    linarith
  · have hmem : (fun i j ↦ (n : ℝ)⁻¹ * (Equiv.Perm.permMatrix ℝ σ i j)) ∈
        Set.extremePoints ℝ
          (SupportCouplingSet P_temp (fun _ : Fin n ↦ (n : ℝ)⁻¹)
            (fun _ : Fin n ↦ (n : ℝ)⁻¹)) := by
      rw [extremePoints_supportCouplingSet_uniform]
      exact ⟨σ, hσ, rfl⟩
    exact ⟨_, extremePoints_subset hmem⟩

/-- **Uniform Kantorovich $\infty$-OT equals Monge $\infty$-OT.**
When `n ≥ 1` and both marginals are uniform `(1/n, …, 1/n)`, `kantDiscreteOpt` coincides with
`mongeDiscreteOpt`. -/
theorem kantDiscreteOpt_uniform_eq_mongeDiscreteOpt {n : ℕ} [NeZero n]
    (C : Fin n → Fin n → ℝ) :
    kantDiscreteOpt C (fun _ : Fin n ↦ (n : ℝ)⁻¹) (fun _ : Fin n ↦ (n : ℝ)⁻¹) =
      mongeDiscreteOpt C := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rw [kantDiscreteOpt_eq, mongeDiscreteOpt_eq]
  simpa [Fintype.card_fin] using sInf_discreteSupCost_uniform_eq_minMongeSupCost (ι := Fin n) C

end RemarkUniform

/-! ### 4. Constructive Kantorovich $\infty$-OT Solver -/

section Solver

/-- Output record of the constructive discrete Kantorovich $\infty$-OT solver `kantInfOTSolver`:
optimal supremal cost `val`, optimal discrete coupling matrix `coupling`, stopping iteration `step`,
and cumulative step counter `ops` (`argsortMatrix` comparisons plus `checkCoupState` transition
steps). -/
@[ext]
structure KantSolverResult (n m : ℕ) where
  /-- Returned supremal transport cost `C[I[k], J[k]]`. -/
  val : ℝ
  /-- Feasible discrete coupling supported on the first `step` sorted entries of `C`. -/
  coupling : Fin n → Fin m → ℝ
  /-- Loop iteration `k` at which `checkCoup` succeeds (`1 ≤ step ≤ n * m`). -/
  step : ℕ
  /-- Cumulative step count (`argsortMatrix` comparisons + `checkCoupState` transition steps). -/
  ops : ℕ

/-- Tail-recursive loop body of `kantInfOTSolver`, advancing `k ← k + 1` while
`Combinatorics.Network.checkCoup` returns `none` on `prefixSupport pairs k` and accumulating
`(checkCoupState ...).ops + 1`. -/
noncomputable def kantInfOTSolverAux {n m : ℕ} (C : Fin n → Fin m → ℝ)
    (a : Fin n → ℝ) (b : Fin m → ℝ) (pairs : List (Fin n × Fin m))
    (k : ℕ) (ops : ℕ) : KantSolverResult n m :=
  let R : Fin n → Fin m → Prop := fun i j ↦ 0 < prefixSupport pairs k i j
  let ops' := ops + (Combinatorics.Network.checkCoupState R a b).ops + 1
  match Combinatorics.Network.checkCoup R a b with
  | some P =>
      { val := if hk : 0 < k ∧ k - 1 < pairs.length then
            C pairs[k - 1].1 pairs[k - 1].2
          else 0
        coupling := P
        step := k
        ops := ops' }
  | none =>
      if k < pairs.length then
        kantInfOTSolverAux C a b pairs (k + 1) ops'
      else
        { val := 0
          coupling := fun i j ↦ a i * b j
          step := k
          ops := ops' }
termination_by pairs.length + 1 - k
decreasing_by omega

/-- **Polynomial-time Kantorovich $\infty$-OT Solver.**
Ranks the entries of `C` in non-decreasing order via `argsortMatrix` and increments `k` until
`Combinatorics.Network.checkCoup` finds a discrete coupling of `a` and `b` supported on the first
`k` sorted entries. -/
noncomputable def kantInfOTSolver {n m : ℕ}
    (C : Fin n → Fin m → ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ) : KantSolverResult n m :=
  let sorted := argsortMatrix C
  kantInfOTSolverAux C a b sorted.1 0 sorted.2

private lemma checkCoup_prefixSupport_zero_eq_none {n m : ℕ}
    (pairs : List (Fin n × Fin m)) {a : Fin n → ℝ} (ha : IsPositiveSimplex a) (b : Fin m → ℝ) :
    Combinatorics.Network.checkCoup (fun i j ↦ 0 < prefixSupport pairs 0 i j) a b = none := by
  by_contra hne
  obtain ⟨P, hP_eq⟩ := Option.ne_none_iff_exists'.mp hne
  have hmem := mem_supportCouplingSet_of_checkCoup_eq_some (prefixSupport_nonneg pairs 0) hP_eq
  have hP0 : ∀ i j, P i j = 0 := fun i j ↦
    hmem.2 i j ((prefixSupport_eq_zero_iff pairs 0 i j).mpr (by simp))
  have hsum0 : ∑ i, ∑ j, P i j = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ hP0 i j
  linarith [hmem.1.sum_sum_eq_one ha.isWeightVec]

private lemma checkCoup_prefixSupport_full_isSome {n m : ℕ}
    (C : Fin n → Fin m → ℝ) {a : Fin n → ℝ} {b : Fin m → ℝ}
    (ha : IsPositiveSimplex a) (hb : IsPositiveSimplex b) :
    (Combinatorics.Network.checkCoup
      (fun i j ↦ 0 < prefixSupport (argsortMatrix C).1 (n * m) i j) a b).isSome := by
  rw [← supportCouplingSet_nonempty_iff_checkCoup
    (prefixSupport_nonneg (argsortMatrix C).1 (n * m))]
  refine ⟨fun i j ↦ a i * b j, isDiscreteCoupling_mul ha.isWeightVec hb.isWeightVec,
    fun i j hz ↦ ?_⟩
  rw [prefixSupport_eq_zero_iff, ← argsortMatrix_length C, List.take_length] at hz
  exact False.elim (hz (mem_argsortMatrix C (i, j)))

private lemma kantInfOTSolverAux_spec {n m : ℕ} (C : Fin n → Fin m → ℝ)
    (a : Fin n → ℝ) (b : Fin m → ℝ) (pairs : List (Fin n × Fin m)) (k ops : ℕ)
    (h_before : ∀ j < k,
      Combinatorics.Network.checkCoup (fun i j' ↦ 0 < prefixSupport pairs j i j') a b = none)
    (h_exists : ∃ m₀ ≤ pairs.length, k ≤ m₀ ∧
      (Combinatorics.Network.checkCoup (fun i j ↦ 0 < prefixSupport pairs m₀ i j) a b).isSome) :
    let res := kantInfOTSolverAux C a b pairs k ops
    k ≤ res.step ∧ res.step ≤ pairs.length ∧
      (∀ j < res.step,
        Combinatorics.Network.checkCoup (fun i j' ↦ 0 < prefixSupport pairs j i j') a b = none) ∧
      Combinatorics.Network.checkCoup (fun i j ↦ 0 < prefixSupport pairs res.step i j) a b =
        some res.coupling ∧
      (∀ hk : 0 < res.step ∧ res.step - 1 < pairs.length,
        res.val = C (pairs[res.step - 1]'hk.2).1 (pairs[res.step - 1]'hk.2).2) := by
  unfold kantInfOTSolverAux
  dsimp only
  rcases hchk : Combinatorics.Network.checkCoup (fun i j ↦ 0 < prefixSupport pairs k i j) a b with
    _ | P <;> dsimp only
  · obtain ⟨m₀, hm₀_len, hkm₀, hm₀_some⟩ := h_exists
    have hne : k ≠ m₀ := fun heq ↦ by subst heq; rw [hchk] at hm₀_some; simp at hm₀_some
    have hk_lt : k < pairs.length := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne hkm₀ hne) hm₀_len
    rw [ite_eq_left hk_lt]
    have ih := kantInfOTSolverAux_spec C a b pairs (k + 1)
      (ops + (Combinatorics.Network.checkCoupState
        (fun i j ↦ 0 < prefixSupport pairs k i j) a b).ops + 1)
      (fun j hj ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact h_before j hj'
        · exact hchk)
      ⟨m₀, hm₀_len, by omega, hm₀_some⟩
    exact ⟨by omega, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2⟩
  · obtain ⟨m₀, hm₀_len, hkm₀, _⟩ := h_exists
    exact ⟨le_rfl, hkm₀.trans hm₀_len, h_before, hchk, fun hk ↦ dite_eq_left hk⟩
termination_by pairs.length + 1 - k
decreasing_by omega

private lemma kantInfOTSolver_spec {n m : ℕ}
    (C : Fin n → Fin m → ℝ) {a : Fin n → ℝ} {b : Fin m → ℝ}
    (ha : IsPositiveSimplex a) (hb : IsPositiveSimplex b) :
    let res := kantInfOTSolver C a b
    let pairs := (argsortMatrix C).1
    1 ≤ res.step ∧ res.step ≤ n * m ∧
      (∀ j < res.step,
        Combinatorics.Network.checkCoup (fun i j' ↦ 0 < prefixSupport pairs j i j') a b = none) ∧
      res.coupling ∈ SupportCouplingSet (prefixSupport pairs res.step) a b ∧
      ∃ hk : res.step - 1 < pairs.length,
        res.val = C (pairs[res.step - 1]'hk).1 (pairs[res.step - 1]'hk).2 := by
  have hlen := argsortMatrix_length C
  have haux := kantInfOTSolverAux_spec C a b (argsortMatrix C).1 0 (argsortMatrix C).2
    (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim)
    ⟨n * m, hlen.symm.le, Nat.zero_le _, checkCoup_prefixSupport_full_isSome C ha hb⟩
  dsimp only at haux
  have hdef : kantInfOTSolver C a b =
      kantInfOTSolverAux C a b (argsortMatrix C).1 0 (argsortMatrix C).2 := rfl
  rw [← hdef] at haux
  rcases haux with ⟨_, hle_len, h_before, h_some, h_val⟩
  have h0_none := checkCoup_prefixSupport_zero_eq_none (argsortMatrix C).1 ha b
  have hstep_ne_zero : (kantInfOTSolver C a b).step ≠ 0 := fun h0 ↦ by
    rw [h0, h0_none] at h_some
    cases h_some
  have hstep_pos : 1 ≤ (kantInfOTSolver C a b).step := Nat.one_le_iff_ne_zero.mpr hstep_ne_zero
  have hk_lt : (kantInfOTSolver C a b).step - 1 < (argsortMatrix C).1.length := by omega
  refine ⟨hstep_pos, hle_len.trans_eq hlen, h_before, ?_, hk_lt,
    h_val ⟨by omega, hk_lt⟩⟩
  exact mem_supportCouplingSet_of_checkCoup_eq_some
    (prefixSupport_nonneg (argsortMatrix C).1 (kantInfOTSolver C a b).step) h_some

/-- **Termination bound for `kantInfOTSolver`:** for `a ∈ Δ_n^+` and `b ∈ Δ_m^+`,
`kantInfOTSolver C a b` halts at an iteration `1 ≤ step ≤ n * m`. -/
theorem kantInfOTSolver_step_bounds {n m : ℕ}
    (C : Fin n → Fin m → ℝ) {a : Fin n → ℝ} {b : Fin m → ℝ}
    (ha : IsPositiveSimplex a) (hb : IsPositiveSimplex b) :
    1 ≤ (kantInfOTSolver C a b).step ∧ (kantInfOTSolver C a b).step ≤ n * m := by
  obtain ⟨h1, h2, _⟩ := kantInfOTSolver_spec C ha hb
  exact ⟨h1, h2⟩

/-- At termination step `k = (kantInfOTSolver C a b).step`, the newly added pair
`pairs[k - 1] = (I[k], J[k])` must carry strictly positive mass in
`(kantInfOTSolver C a b).coupling` (otherwise `checkCoup` would have succeeded at step `k - 1`). -/
theorem kantInfOTSolver_coupling_pos_at_step {n m : ℕ}
    (C : Fin n → Fin m → ℝ) {a : Fin n → ℝ} {b : Fin m → ℝ}
    (ha : IsPositiveSimplex a) (hb : IsPositiveSimplex b) :
    ∃ hk : (kantInfOTSolver C a b).step - 1 < (argsortMatrix C).1.length,
      0 < (kantInfOTSolver C a b).coupling
        ((argsortMatrix C).1[(kantInfOTSolver C a b).step - 1]'hk).1
        ((argsortMatrix C).1[(kantInfOTSolver C a b).step - 1]'hk).2 := by
  obtain ⟨h1, _, h_before, h_mem, hk_lt, _⟩ := kantInfOTSolver_spec C ha hb
  refine ⟨hk_lt, ?_⟩
  set pairs := (argsortMatrix C).1
  set k := (kantInfOTSolver C a b).step
  set P := (kantInfOTSolver C a b).coupling
  refine lt_of_le_of_ne (h_mem.1.nonneg _ _) (Ne.symm fun hzero ↦ ?_)
  have hprev_none := h_before (k - 1) (by omega)
  have hprev_mem : P ∈ SupportCouplingSet (prefixSupport pairs (k - 1)) a b := by
    refine ⟨h_mem.1, fun i j hz ↦ ?_⟩
    rw [prefixSupport_eq_zero_iff] at hz
    by_cases hmem_k : (i, j) ∈ pairs.take k
    · obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_k
      have hlen_k : (pairs.take k).length = k := List.length_take_of_le (by omega)
      rw [List.getElem_take] at hidx_eq
      rcases Nat.lt_or_eq_of_le (by omega : idx ≤ k - 1) with hlt' | rfl
      · have hmem_prev : pairs[idx] ∈ pairs.take (k - 1) := by
          have hget : (pairs.take (k - 1))[idx]'(by rw [List.length_take]; omega) = pairs[idx] :=
            List.getElem_take
          rw [← hget]
          exact List.getElem_mem _
        rw [hidx_eq] at hmem_prev
        exact (hz hmem_prev).elim
      · have hij1 : (pairs[k - 1]'hk_lt).1 = i := congrArg Prod.fst hidx_eq
        have hij2 : (pairs[k - 1]'hk_lt).2 = j := congrArg Prod.snd hidx_eq
        rw [← hij1, ← hij2]
        exact hzero
    · exact h_mem.2 i j ((prefixSupport_eq_zero_iff pairs k i j).mpr hmem_k)
  have hsome := (supportCouplingSet_nonempty_iff_checkCoup
    (prefixSupport_nonneg pairs (k - 1)) a b).mp ⟨P, hprev_mem⟩
  rw [hprev_none] at hsome
  simp at hsome

/-- **Exact optimality of `kantInfOTSolver`:** for `a ∈ Δ_n^+` and `b ∈ Δ_m^+`,
`kantInfOTSolver C a b` outputs the exact optimal value `kantDiscreteOpt C a b` together with an
optimal discrete coupling attaining it. -/
theorem kantInfOTSolver_correct {n m : ℕ}
    (C : Fin n → Fin m → ℝ) {a : Fin n → ℝ} {b : Fin m → ℝ}
    (ha : IsPositiveSimplex a) (hb : IsPositiveSimplex b) :
    (kantInfOTSolver C a b).val = kantDiscreteOpt C a b ∧
      IsDiscreteCoupling a b (kantInfOTSolver C a b).coupling ∧
      kantDiscreteObj C (kantInfOTSolver C a b).coupling = kantDiscreteOpt C a b := by
  obtain ⟨h1, _, h_before, h_mem, hk_lt, h_val⟩ := kantInfOTSolver_spec C ha hb
  set pairs := (argsortMatrix C).1
  set k := (kantInfOTSolver C a b).step
  set P_star := (kantInfOTSolver C a b).coupling
  have hprev_none := h_before (k - 1) (by omega)
  have hlb : ∀ P : Fin n → Fin m → ℝ, IsDiscreteCoupling a b P →
      (kantInfOTSolver C a b).val ≤ kantDiscreteObj C P := fun P hP ↦ by
    by_contra hlt
    push Not at hlt
    rw [h_val] at hlt
    have hprev_mem : P ∈ SupportCouplingSet (prefixSupport pairs (k - 1)) a b := by
      refine ⟨hP, fun i j hz ↦ ?_⟩
      by_contra hne
      have hpos : 0 < P i j := lt_of_le_of_ne (hP.nonneg i j) (Ne.symm hne)
      have hCij_lt : C i j < C (pairs[k - 1]'hk_lt).1 (pairs[k - 1]'hk_lt).2 :=
        (le_discreteSupCost C hpos).trans_lt (kantDiscreteObj_eq C P ▸ hlt)
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp (mem_argsortMatrix C (i, j))
      by_cases hidx_prev : idx < k - 1
      · have hmem_prev : (i, j) ∈ pairs.take (k - 1) := by
          have hget : (pairs.take (k - 1))[idx]'(by rw [List.length_take]; omega) = pairs[idx] :=
            List.getElem_take
          rw [← hidx_eq, ← hget]
          exact List.getElem_mem _
        exact ((prefixSupport_eq_zero_iff pairs (k - 1) i j).mp hz) hmem_prev
      · have hmono := argsortMatrix_mono C (Nat.le_of_not_lt hidx_prev) hidx_lt
        have hij1 : pairs[idx].1 = i := congrArg Prod.fst hidx_eq
        have hij2 : pairs[idx].2 = j := congrArg Prod.snd hidx_eq
        change C (pairs[k - 1]'hk_lt).1 (pairs[k - 1]'hk_lt).2 ≤
          C pairs[idx].1 pairs[idx].2 at hmono
        rw [hij1, hij2] at hmono
        linarith
    have hsome := (supportCouplingSet_nonempty_iff_checkCoup
      (prefixSupport_nonneg pairs (k - 1)) a b).mp ⟨P, hprev_mem⟩
    rw [hprev_none] at hsome
    simp at hsome
  have hub_star : kantDiscreteObj C P_star ≤ (kantInfOTSolver C a b).val := by
    rw [kantDiscreteObj_eq, discreteSupCost_le_iff (h_mem.1.exists_pos ha.isWeightVec), h_val]
    intro i j hpos
    have hnot0 : prefixSupport pairs k i j ≠ 0 := fun hz ↦ hpos.ne' (h_mem.2 i j hz)
    have hmem_k : (i, j) ∈ pairs.take k := by
      by_contra hnot
      exact hnot0 ((prefixSupport_eq_zero_iff pairs k i j).mpr hnot)
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_k
    have hlen_k : (pairs.take k).length = k := List.length_take_of_le (by omega)
    rw [List.getElem_take] at hidx_eq
    have hmono := argsortMatrix_mono C (by omega : idx ≤ k - 1) hk_lt
    have hij1 : pairs[idx].1 = i := congrArg Prod.fst hidx_eq
    have hij2 : pairs[idx].2 = j := congrArg Prod.snd hidx_eq
    change C pairs[idx].1 pairs[idx].2 ≤ C (pairs[k - 1]'hk_lt).1 (pairs[k - 1]'hk_lt).2 at hmono
    rwa [hij1, hij2] at hmono
  have hobj_eq : kantDiscreteObj C P_star = (kantInfOTSolver C a b).val :=
    le_antisymm hub_star (hlb P_star h_mem.1)
  have hval_eq : (kantInfOTSolver C a b).val = kantDiscreteOpt C a b :=
    le_antisymm
      (le_kantDiscreteOpt C ha hb hlb)
      ((kantDiscreteOpt_le_of_isDiscreteCoupling C ha hb h_mem.1).trans_eq hobj_eq)
  exact ⟨hval_eq, h_mem.1, hobj_eq.trans hval_eq⟩

/-- Exact bridge from continuous `OTInf` on discrete probability measures `discreteMeasure x a` and
`discreteMeasure y b` to the output of `kantInfOTSolver`, together with optimality of the induced
measure-theoretic coupling `discreteCouplingMeasure`. -/
theorem otInf_discreteMeasure_eq_kantInfOTSolver {X Y : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {n m : ℕ}
    (x : Fin n → X) (y : Fin m → Y) {a : Fin n → ℝ} {b : Fin m → ℝ}
    (ha : IsPositiveSimplex a) (hb : IsPositiveSimplex b) {c : X × Y → ℝ}
    (hc : ∀ i j, 0 ≤ c (x i, y j)) :
    OTInf (costENN c) (discreteMeasure x a) (discreteMeasure y b) =
        ENNReal.ofReal (kantInfOTSolver (costMatrix c x y) a b).val ∧
      TauCeti.IsCoupling
        (discreteCouplingMeasure x y (kantInfOTSolver (costMatrix c x y) a b).coupling)
        (discreteMeasure x a) (discreteMeasure y b) ∧
      essSup (costENN c)
          (discreteCouplingMeasure x y (kantInfOTSolver (costMatrix c x y) a b).coupling) =
        OTInf (costENN c) (discreteMeasure x a) (discreteMeasure y b) := by
  obtain ⟨hval, hcoup, hobj⟩ := kantInfOTSolver_correct (costMatrix c x y) ha hb
  have hot := otInf_discreteMeasure_eq x y ha.isWeightVec hb.isWeightVec hc
  refine ⟨hot.trans (by rw [hval]), isCoupling_discreteCouplingMeasure x y hcoup, ?_⟩
  have hess := essSup_discreteCouplingMeasure_ofReal x y (hcoup.exists_pos ha.isWeightVec) c
  exact hess.trans ((congrArg ENNReal.ofReal hobj).trans hot.symm)

/-! ### 5. Algebraic Time and Memory Complexity of Algorithm 2 -/

private lemma sum_range_filter_prStepKind_le (k : ℕ)
    (f : ℕ → Combinatorics.Network.PRStepKind) :
    ((Finset.range k).filter fun i ↦ f i = .idxAdvance).card +
      ((Finset.range k).filter fun i ↦ f i = .satPush).card +
      ((Finset.range k).filter fun i ↦ f i = .nonSatPush).card +
      ((Finset.range k).filter fun i ↦ f i = .curAdvance).card +
      ((Finset.range k).filter fun i ↦ f i = .relabel).card ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      simp only [Finset.range_add_one, Finset.filter_insert]
      cases f k <;> simp_all <;> omega

private lemma checkCoupState_ops_le_any {n m : ℕ} (R : Fin n → Fin m → Prop)
    (a : Fin n → ℝ) (b : Fin m → ℝ) :
    (Combinatorics.Network.checkCoupState R a b).ops ≤ 82 * (max n m + 1) ^ 3 := by
  have heq : (Combinatorics.Network.checkCoupState R a b).ops =
      (n + m + 2) +
        (Combinatorics.Network.prCountKind (Combinatorics.Network.coupCap R a b) 0 1
            .idxAdvance (10 * (n + m + 2) ^ 3) +
          Combinatorics.Network.prCountKind (Combinatorics.Network.coupCap R a b) 0 1
            .satPush (10 * (n + m + 2) ^ 3) +
          Combinatorics.Network.prCountKind (Combinatorics.Network.coupCap R a b) 0 1
            .nonSatPush (10 * (n + m + 2) ^ 3) +
          Combinatorics.Network.prCountKind (Combinatorics.Network.coupCap R a b) 0 1
            .curAdvance (10 * (n + m + 2) ^ 3) +
          Combinatorics.Network.prCountKind (Combinatorics.Network.coupCap R a b) 0 1
            .relabel (10 * (n + m + 2) ^ 3)) :=
    Combinatorics.Network.prRun_ops_eq (Combinatorics.Network.coupCap R a b) 0 1
      (10 * (n + m + 2) ^ 3)
  have hcnt :
      Combinatorics.Network.prCountKind (Combinatorics.Network.coupCap R a b) 0 1
          .idxAdvance (10 * (n + m + 2) ^ 3) +
        Combinatorics.Network.prCountKind (Combinatorics.Network.coupCap R a b) 0 1
          .satPush (10 * (n + m + 2) ^ 3) +
        Combinatorics.Network.prCountKind (Combinatorics.Network.coupCap R a b) 0 1
          .nonSatPush (10 * (n + m + 2) ^ 3) +
        Combinatorics.Network.prCountKind (Combinatorics.Network.coupCap R a b) 0 1
          .curAdvance (10 * (n + m + 2) ^ 3) +
        Combinatorics.Network.prCountKind (Combinatorics.Network.coupCap R a b) 0 1
          .relabel (10 * (n + m + 2) ^ 3) ≤ 10 * (n + m + 2) ^ 3 :=
    sum_range_filter_prStepKind_le (10 * (n + m + 2) ^ 3)
      (fun i ↦ Combinatorics.Network.prStepKind (Combinatorics.Network.coupCap R a b) 0 1
        (Combinatorics.Network.prRun (Combinatorics.Network.coupCap R a b) 0 1 i))
  have hops : (Combinatorics.Network.checkCoupState R a b).ops ≤
      10 * (n + m + 2) ^ 3 + (n + m + 2) := by linarith
  let M := max n m
  have hle : n + m + 2 ≤ 2 * (M + 1) := by
    dsimp only [M]; have := le_max_left n m; have := le_max_right n m; omega
  calc (Combinatorics.Network.checkCoupState R a b).ops
      ≤ 10 * (n + m + 2) ^ 3 + (n + m + 2) := hops
    _ ≤ 10 * (2 * (M + 1)) ^ 3 + 2 * (M + 1) := by gcongr
    _ = 80 * (M + 1) ^ 3 + 2 * (M + 1) := by ring
    _ ≤ 80 * (M + 1) ^ 3 + 2 * (M + 1) ^ 3 := by
        gcongr; exact Nat.le_self_pow (by decide : 3 ≠ 0) (M + 1)
    _ = 82 * (M + 1) ^ 3 := by ring

private lemma kantInfOTSolverAux_ops_le {n m : ℕ} (C : Fin n → Fin m → ℝ)
    (a : Fin n → ℝ) (b : Fin m → ℝ) (pairs : List (Fin n × Fin m)) (k ops : ℕ) :
    (kantInfOTSolverAux C a b pairs k ops).ops ≤
      ops + (pairs.length - k + 1) * (82 * (max n m + 1) ^ 3 + 1) := by
  unfold kantInfOTSolverAux
  dsimp only
  have hstep : (Combinatorics.Network.checkCoupState
      (fun i j ↦ 0 < prefixSupport pairs k i j) a b).ops + 1 ≤
      82 * (max n m + 1) ^ 3 + 1 :=
    Nat.succ_le_succ (checkCoupState_ops_le_any (fun i j ↦ 0 < prefixSupport pairs k i j) a b)
  rcases hchk : Combinatorics.Network.checkCoup (fun i j ↦ 0 < prefixSupport pairs k i j) a b with
    _ | P <;> dsimp only
  · split_ifs with hk_lt
    · have ih := kantInfOTSolverAux_ops_le C a b pairs (k + 1)
        (ops + (Combinatorics.Network.checkCoupState
          (fun i j ↦ 0 < prefixSupport pairs k i j) a b).ops + 1)
      have hsub : pairs.length - k + 1 = 1 + (pairs.length - (k + 1) + 1) := by omega
      calc (kantInfOTSolverAux C a b pairs (k + 1) _).ops
          ≤ (ops + (Combinatorics.Network.checkCoupState
              (fun i j ↦ 0 < prefixSupport pairs k i j) a b).ops + 1) +
              (pairs.length - (k + 1) + 1) * (82 * (max n m + 1) ^ 3 + 1) := ih
        _ ≤ ops + (82 * (max n m + 1) ^ 3 + 1) +
              (pairs.length - (k + 1) + 1) * (82 * (max n m + 1) ^ 3 + 1) := by linarith
        _ = ops + (pairs.length - k + 1) * (82 * (max n m + 1) ^ 3 + 1) := by rw [hsub]; ring
    · have h1 : 1 * (82 * (max n m + 1) ^ 3 + 1) ≤
          (pairs.length - k + 1) * (82 * (max n m + 1) ^ 3 + 1) := by gcongr; omega
      linarith
  · have h1 : 1 * (82 * (max n m + 1) ^ 3 + 1) ≤
        (pairs.length - k + 1) * (82 * (max n m + 1) ^ 3 + 1) := by gcongr; omega
    linarith
termination_by pairs.length + 1 - k
decreasing_by omega

private lemma clog_two_le_self (N : ℕ) : Nat.clog 2 N ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp
  · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le

/-- **Explicit `ℕ` step bound for `kantInfOTSolver`** (`argsortMatrix` comparisons plus
`checkCoupState` Relabel-to-Front transition steps):
`(kantInfOTSolver C a b).ops ≤ 128 * (n * m + 1) * (max n m + 1) ^ 3`. -/
theorem kantInfOTSolver_ops_le_nat {n m : ℕ}
    (C : Fin n → Fin m → ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ) :
    (kantInfOTSolver C a b).ops ≤ 128 * (n * m + 1) * (max n m + 1) ^ 3 := by
  have haux := kantInfOTSolverAux_ops_le C a b (argsortMatrix C).1 0 (argsortMatrix C).2
  rw [argsortMatrix_length C, Nat.sub_zero] at haux
  have hsort := argsortMatrix_ops_le C
  set M := max n m
  have hnm_le : n * m ≤ M ^ 2 := by
    calc n * m ≤ M * M := Nat.mul_le_mul (le_max_left n m) (le_max_right n m)
      _ = M ^ 2 := (sq M).symm
  have hclog : Nat.clog 2 (n * m) ≤ M ^ 2 := (clog_two_le_self (n * m)).trans hnm_le
  have hM_cube : 1 + 2 * M ^ 2 ≤ 2 * (M + 1) ^ 3 := by
    have hdiff : 2 * (M + 1) ^ 3 = (1 + 2 * M ^ 2) + (2 * M ^ 3 + 4 * M ^ 2 + 6 * M + 1) := by
      ring
    omega
  have hsort_bound : (argsortMatrix C).2 ≤ 2 * (n * m + 1) * (M + 1) ^ 3 := by
    calc (argsortMatrix C).2
        ≤ n * m + 2 * (n * m) * Nat.clog 2 (n * m) := hsort
      _ ≤ n * m + 2 * (n * m) * M ^ 2 := by gcongr
      _ = (n * m) * (1 + 2 * M ^ 2) := by ring
      _ ≤ (n * m + 1) * (2 * (M + 1) ^ 3) := Nat.mul_le_mul (Nat.le_succ _) hM_cube
      _ = 2 * (n * m + 1) * (M + 1) ^ 3 := by ring
  have h1_le : 1 ≤ (M + 1) ^ 3 := one_le_pow₀ (Nat.succ_pos M)
  have hloop_bound :
      (n * m + 1) * (82 * (M + 1) ^ 3 + 1) ≤ 83 * (n * m + 1) * (M + 1) ^ 3 := by
    have h83 : 82 * (M + 1) ^ 3 + 1 ≤ 83 * (M + 1) ^ 3 := by linarith
    calc (n * m + 1) * (82 * (M + 1) ^ 3 + 1)
        ≤ (n * m + 1) * (83 * (M + 1) ^ 3) := Nat.mul_le_mul_left _ h83
      _ = 83 * (n * m + 1) * (M + 1) ^ 3 := by ring
  change (kantInfOTSolver C a b).ops ≤ 128 * (n * m + 1) * (M + 1) ^ 3
  calc (kantInfOTSolver C a b).ops
      ≤ (argsortMatrix C).2 + (n * m + 1) * (82 * (M + 1) ^ 3 + 1) := haux
    _ ≤ 2 * (n * m + 1) * (M + 1) ^ 3 + 83 * (n * m + 1) * (M + 1) ^ 3 :=
        Nat.add_le_add hsort_bound hloop_bound
    _ = 85 * (n * m + 1) * (M + 1) ^ 3 := by ring
    _ ≤ 128 * (n * m + 1) * (M + 1) ^ 3 := by gcongr; decide

/-- **Real-valued $O(nm \max(n, m)^3)$ step bound for `kantInfOTSolver`.** -/
theorem kantInfOTSolver_ops_le_real {n m : ℕ}
    (C : Fin n → Fin m → ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ) :
    ((kantInfOTSolver C a b).ops : ℝ) ≤
      128 * ((n * m + 1 : ℕ) : ℝ) * ((max n m + 1 : ℕ) : ℝ) ^ 3 := by
  exact_mod_cast kantInfOTSolver_ops_le_nat C a b

/-- Pure homogeneous $O(nm \max(n, m)^3)$ real step bound for `kantInfOTSolver` when `n, m ≥ 1`. -/
theorem kantInfOTSolver_ops_le_real_mul {n m : ℕ} [NeZero n] [NeZero m]
    (C : Fin n → Fin m → ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ) :
    ((kantInfOTSolver C a b).ops : ℝ) ≤
      2048 * ((n : ℝ) * (m : ℝ)) * (max (n : ℝ) (m : ℝ)) ^ 3 := by
  have hn : 1 ≤ n := NeZero.pos n
  have hm : 1 ≤ m := NeZero.pos m
  have hnm : n * m + 1 ≤ 2 * (n * m) := by
    have : 1 ≤ n * m := Nat.mul_pos hn hm
    omega
  have hmax : max n m + 1 ≤ 2 * max n m := by
    have : 1 ≤ max n m := hn.trans (le_max_left n m)
    omega
  have hnat : (kantInfOTSolver C a b).ops ≤ 2048 * (n * m) * (max n m) ^ 3 := by
    calc (kantInfOTSolver C a b).ops
        ≤ 128 * (n * m + 1) * (max n m + 1) ^ 3 := kantInfOTSolver_ops_le_nat C a b
      _ ≤ 128 * (2 * (n * m)) * (2 * max n m) ^ 3 := by gcongr
      _ = 2048 * (n * m) * (max n m) ^ 3 := by ring
  have hreal : ((kantInfOTSolver C a b).ops : ℝ) ≤
      ((2048 * (n * m) * (max n m) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hnat
  refine hreal.trans_eq ?_
  push_cast
  rfl

/-- **Quadratic $O(nm)$ memory cell count** for the sorted index array `(argsortMatrix C).1` in
`kantInfOTSolver`. -/
theorem kantInfOTSolver_mem_cells_eq {n m : ℕ} (C : Fin n → Fin m → ℝ) :
    (argsortMatrix C).1.length = n * m :=
  argsortMatrix_length C

end Solver

/-! ### 6. Concrete Non-Trivial Asymmetric $2 \times 3$ Kantorovich Witness -/

section AsymmetricWitness

/-- Asymmetric source marginal `a = (1/3, 2/3) ∈ Δ_2^+`. -/
noncomputable def asymWitnessA : Fin 2 → ℝ := ![1 / 3, 2 / 3]

/-- Asymmetric target marginal `b = (1/2, 1/4, 1/4) ∈ Δ_3^+`. -/
noncomputable def asymWitnessB : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]

/-- Asymmetric `2 × 3` cost matrix with six distinct entries `{1, 2, 3, 4, 5, 6}`:
row `0` has `(3, 1, 6)` and row `1` has `(4, 5, 2)`. -/
def asymWitnessCost (i : Fin 2) (j : Fin 3) : ℝ :=
  match i, j with
  | 0, 0 => 3
  | 0, 1 => 1
  | 0, 2 => 6
  | 1, 0 => 4
  | 1, 1 => 5
  | 1, 2 => 2

/-- `asymWitnessA = ![1/3, 2/3]` belongs to the positive probability simplex `Δ_2^+`. -/
theorem isPositiveSimplex_asymWitnessA : IsPositiveSimplex asymWitnessA := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [asymWitnessA], ?_⟩
  norm_num [Fin.sum_univ_two, asymWitnessA]

/-- `asymWitnessB = ![1/2, 1/4, 1/4]` belongs to the positive probability simplex `Δ_3^+`. -/
theorem isPositiveSimplex_asymWitnessB : IsPositiveSimplex asymWitnessB := by
  refine ⟨fun j ↦ by fin_cases j <;> norm_num [asymWitnessB], ?_⟩
  norm_num [Fin.sum_univ_three, asymWitnessB]

/-- Explicit optimal `2 × 3` discrete coupling `P*` with row `0` equal to `(1/12, 1/4, 0)` and
row `1` equal to `(5/12, 0, 1/4)`, splitting mass across four cells with maximum cost `4`. -/
noncomputable def asymWitnessCoupling (i : Fin 2) (j : Fin 3) : ℝ :=
  match i, j with
  | 0, 0 => 1 / 12
  | 0, 1 => 1 / 4
  | 0, 2 => 0
  | 1, 0 => 5 / 12
  | 1, 1 => 0
  | 1, 2 => 1 / 4

/-- `asymWitnessCoupling` is a valid discrete coupling of `asymWitnessA` and `asymWitnessB`. -/
theorem isDiscreteCoupling_asymWitnessCoupling :
    IsDiscreteCoupling asymWitnessA asymWitnessB asymWitnessCoupling := by
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [asymWitnessCoupling],
    fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_three, asymWitnessA, asymWitnessCoupling],
    fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_two, asymWitnessB, asymWitnessCoupling]⟩

/-- The exact discrete Kantorovich $\infty$-OT value on `(asymWitnessCost, asymWitnessA,
asymWitnessB)` equals `4`. -/
theorem kantDiscreteOpt_asymWitness_eq :
    kantDiscreteOpt asymWitnessCost asymWitnessA asymWitnessB = 4 := by
  have ha := isPositiveSimplex_asymWitnessA
  have hb := isPositiveSimplex_asymWitnessB
  refine le_antisymm ?_ (le_kantDiscreteOpt asymWitnessCost ha hb fun P hP ↦ ?_)
  · refine (kantDiscreteOpt_le_of_isDiscreteCoupling asymWitnessCost ha hb
      isDiscreteCoupling_asymWitnessCoupling).trans ?_
    rw [kantDiscreteObj_eq,
      discreteSupCost_le_iff ⟨0, 0, by norm_num [asymWitnessCoupling]⟩]
    intro i j hpos
    fin_cases i <;> fin_cases j <;>
      (dsimp [asymWitnessCoupling, asymWitnessCost] at hpos ⊢; linarith)
  · have hr1 : P 1 0 + P 1 1 + P 1 2 = 2 / 3 := by
      simpa [Fin.sum_univ_three, asymWitnessA] using hP.sum_snd 1
    have hc2 : P 0 2 + P 1 2 = 1 / 4 := by
      simpa [Fin.sum_univ_two, asymWitnessB] using hP.sum_fst 2
    have hn02 : 0 ≤ P 0 2 := hP.nonneg 0 2
    have hsum_pos : 0 < P 1 0 + P 1 1 := by linarith
    rw [kantDiscreteObj_eq]
    by_cases h10 : 0 < P 1 0
    · exact (by norm_num [asymWitnessCost] : (4 : ℝ) ≤ asymWitnessCost 1 0).trans
        (le_discreteSupCost asymWitnessCost h10)
    · have h11 : 0 < P 1 1 := by linarith [not_lt.mp h10]
      exact (by norm_num [asymWitnessCost] : (4 : ℝ) ≤ asymWitnessCost 1 1).trans
        (le_discreteSupCost asymWitnessCost h11)

/-- Explicit verification of `kantInfOTSolver` on the asymmetric `2 × 3` witness:
`kantInfOTSolver` returns exact optimal value `4`, produces a feasible optimal discrete coupling,
and halts at exact iteration `step = 4`. -/
theorem kantInfOTSolver_asymWitness :
    let res := kantInfOTSolver asymWitnessCost asymWitnessA asymWitnessB
    res.val = kantDiscreteOpt asymWitnessCost asymWitnessA asymWitnessB ∧
      res.val = 4 ∧
      IsDiscreteCoupling asymWitnessA asymWitnessB res.coupling ∧
      kantDiscreteObj asymWitnessCost res.coupling = 4 ∧
      res.step = 4 := by
  have ha := isPositiveSimplex_asymWitnessA
  have hb := isPositiveSimplex_asymWitnessB
  obtain ⟨hval_opt, hcoup, hobj_opt⟩ := kantInfOTSolver_correct asymWitnessCost ha hb
  have hopt4 := kantDiscreteOpt_asymWitness_eq
  have hval4 : (kantInfOTSolver asymWitnessCost asymWitnessA asymWitnessB).val = 4 :=
    hval_opt.trans hopt4
  refine ⟨hval_opt, hval4, hcoup, hobj_opt.trans hopt4, ?_⟩
  obtain ⟨h1, hle6, _, _, hk_lt, hval_cell⟩ := kantInfOTSolver_spec asymWitnessCost ha hb
  set pairs := (argsortMatrix asymWitnessCost).1
  set k := (kantInfOTSolver asymWitnessCost asymWitnessA asymWitnessB).step
  have hcell4 : asymWitnessCost (pairs[k - 1]'hk_lt).1 (pairs[k - 1]'hk_lt).2 = 4 :=
    hval_cell.symm.trans hval4
  have hpair_eq : pairs[k - 1]'hk_lt = (1, 0) := by
    rcases hp : pairs[k - 1]'hk_lt with ⟨i, j⟩
    have hij4 : asymWitnessCost i j = 4 := by simpa [hp] using hcell4
    fin_cases i <;> fin_cases j <;>
      (dsimp [asymWitnessCost] at hij4; first | rfl | norm_num at hij4)
  have hfinset_eq : (pairs.take k).toFinset =
      ({(0, 1), (1, 2), (0, 0), (1, 0)} : Finset (Fin 2 × Fin 3)) := by
    ext ⟨i, j⟩
    rw [List.mem_toFinset]
    constructor
    · intro hmem
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
      have hlen_k : (pairs.take k).length = k := List.length_take_of_le (by omega)
      rw [List.getElem_take] at hidx_eq
      have hmono := argsortMatrix_mono asymWitnessCost (by omega : idx ≤ k - 1) hk_lt
      change asymWitnessCost pairs[idx].1 pairs[idx].2 ≤
        asymWitnessCost (pairs[k - 1]'hk_lt).1 (pairs[k - 1]'hk_lt).2 at hmono
      have hij1 : pairs[idx].1 = i := congrArg Prod.fst hidx_eq
      have hij2 : pairs[idx].2 = j := congrArg Prod.snd hidx_eq
      rw [hij1, hij2, hcell4] at hmono
      fin_cases i <;> fin_cases j <;>
        (dsimp [asymWitnessCost] at hmono; first | decide | norm_num at hmono)
    · intro hmem
      have hcost_le : asymWitnessCost i j ≤ 3 ∨ (i, j) = (1, 0) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          norm_num [asymWitnessCost]
      rcases hcost_le with hle3 | heq10
      · obtain ⟨idx, hidx_lt, hidx_eq⟩ :=
          List.mem_iff_getElem.mp (mem_argsortMatrix asymWitnessCost (i, j))
        have hidx_lt_k : idx < k := by
          by_contra hge
          have hmono := argsortMatrix_mono asymWitnessCost (by omega : k - 1 ≤ idx) hidx_lt
          change asymWitnessCost (pairs[k - 1]'hk_lt).1 (pairs[k - 1]'hk_lt).2 ≤
            asymWitnessCost pairs[idx].1 pairs[idx].2 at hmono
          have hij1 : pairs[idx].1 = i := congrArg Prod.fst hidx_eq
          have hij2 : pairs[idx].2 = j := congrArg Prod.snd hidx_eq
          rw [hij1, hij2, hcell4] at hmono
          linarith
        have hget : (pairs.take k)[idx]'(by rw [List.length_take]; omega) = pairs[idx] :=
          List.getElem_take
        rw [← hidx_eq, ← hget]
        exact List.getElem_mem _
      · rw [heq10, ← hpair_eq]
        have hget : (pairs.take k)[k - 1]'(by rw [List.length_take]; omega) = pairs[k - 1]'hk_lt :=
          List.getElem_take
        rw [← hget]
        exact List.getElem_mem _
  have hcard1 : (pairs.take k).toFinset.card = k := by
    rw [List.toFinset_card_of_nodup ((argsortMatrix_nodup asymWitnessCost).take),
      List.length_take_of_le (by rw [argsortMatrix_length]; omega)]
  have hcard2 : ({(0, 1), (1, 2), (0, 0), (1, 0)} : Finset (Fin 2 × Fin 3)).card = 4 := by decide
  rw [hfinset_eq, hcard2] at hcard1
  exact hcard1.symm

end AsymmetricWitness

end Papers.arxiv_2304_13467
