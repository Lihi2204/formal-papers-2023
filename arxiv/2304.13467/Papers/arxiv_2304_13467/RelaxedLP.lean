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

public import PaperLib.Optimization.LinearProgramming.StandardForm
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2304_13467.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2: Relaxed Bistochastic Min-Max Formulation and Epigraph Linear Program

Formalizes the relaxed formulation of the discrete Monge $\infty$-optimal transport problem and its
epigraph linear program from Section 2 (lines 161–174) of Meyer Scetbon (2023):

1. **Relaxed bistochastic min-max problem (`eq-relaxed`)**: `relaxedBistochasticSet`,
   `relaxedObj`, and `relaxedOpt` over Mathlib's `doublyStochastic ℝ (Fin n)`; exact equivalence
   between `{0, 1}`-valued doubly stochastic matrices and permutation matrices
   (`isZeroOneDoublyStochastic_iff_exists_permMatrix`); equivalence of `{0, 1}`-restricted
   `relaxedObj` / `relaxedOpt` with `mongeDiscreteObj` / `mongeDiscreteOpt` under the standing
   Section 1 cost nonnegativity (`relaxedObj_permMatrix_eq`,
   `relaxedZeroOneOpt_eq_mongeDiscreteOpt`); and a signed-matrix sharpness witness
   (`exists_neg_cost_relaxedObj_permMatrix_ne`).
2. **Epigraph linear program (`eq-relaxed-lp`) and canonical `LinearProgramming` bridge**:
   `relaxedLPFeasible`, optimal-value equality `relaxedLP_eq_relaxedOpt`, minimizer equivalence
   `isOptimal_relaxedLP_iff`, and exact primal feasibility, primal optimality, and strong-duality
   attainment bridges via `LinearProgramming.IsIneqPrimalFeasible` and
   `LinearProgramming.IsIneqPrimalOptimal` (`mem_relaxedLPFeasible_iff_isIneqPrimalFeasible`,
   `isOptimal_relaxedLP_iff_isIneqPrimalOptimal`, `sInf_ineqPrimalObj_eq_relaxedOpt`,
   `exists_mem_doublyStochastic_relaxedObj_eq_relaxedOpt`).
3. **Fractional extreme points of (`eq-relaxed-lp`)**: on `n = 2` with all-ones cost `onesCost`,
   the fractional pair `(halfBistochastic, 2⁻¹)` is an extreme point of
   `relaxedLPFeasible 2 onesCost` (and in fact its unique optimal solution) while `halfBistochastic`
   is not a permutation matrix (`halfBistochastic_mem_extremePoints_relaxedLP`,
   `exists_extremePoint_relaxedLP_not_permMatrix`).
4. **Strict non-equivalence to $\mathrm{OT}_\infty$ and $\mathcal{M}_\infty$**: concrete `n = 2`
   witnesses establishing `relaxedOpt < kantDiscreteOpt = mongeDiscreteOpt` and strict inequality
   against continuous `OTInf` and `MongeOTInf` (`relaxedOpt_lt_kantDiscreteOpt_witness`,
   `relaxedOpt_lt_otInf_injective_witness`).

## Main declarations

- `Papers.arxiv_2304_13467.relaxedBistochasticSet`, `relaxedObj`, `relaxedOpt`,
  `isZeroOneDoublyStochastic_iff_exists_permMatrix`, `relaxedObj_permMatrix_eq`,
  `relaxedZeroOneOpt_eq_mongeDiscreteOpt`, `exists_neg_cost_relaxedObj_permMatrix_ne`.
- `Papers.arxiv_2304_13467.relaxedLPFeasible`, `relaxedLP_eq_relaxedOpt`,
  `isOptimal_relaxedLP_iff`, `relaxedLPIneqA`, `relaxedLPIneqB`, `relaxedLPIneqCost`,
  `relaxedLPToIneqVec`, `relaxedLPFromIneqVec`,
  `mem_relaxedLPFeasible_iff_isIneqPrimalFeasible`,
  `isOptimal_relaxedLP_iff_isIneqPrimalOptimal`, `sInf_ineqPrimalObj_eq_relaxedOpt`,
  `exists_mem_doublyStochastic_relaxedObj_eq_relaxedOpt`.
- `Papers.arxiv_2304_13467.onesCost`, `halfBistochastic`,
  `halfBistochastic_mem_extremePoints_relaxedLP`,
  `exists_extremePoint_relaxedLP_not_permMatrix`.
- `Papers.arxiv_2304_13467.relaxedOpt_lt_kantDiscreteOpt_witness`,
  `relaxedOpt_lt_otInf_injective_witness`.

## Source correspondence

- `neurips_2023.tex` (`arXiv:2304.13467v1`), Section 2, paragraph
  *A relaxed formulation of (4)* (lines 161–174, eqs.  and
  ).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_13467

open MeasureTheory Set
open scoped ENNReal Matrix

/-! ### 1. Relaxed Bistochastic Min-Max Problem (`eq-relaxed`) -/

section RelaxedMinMax

/-- The bistochastic constraint set `{P ≥ 0 : P 1 = Pᵀ 1 = 1}` of the relaxed problem, represented
by Mathlib's canonical `doublyStochastic ℝ (Fin n)`. -/
def relaxedBistochasticSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))

/-- Definitional unfolding of `relaxedBistochasticSet` as `doublyStochastic ℝ (Fin n)`. -/
theorem relaxedBistochasticSet_def (n : ℕ) :
    relaxedBistochasticSet n = (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) :=
  rfl

@[simp]
theorem mem_relaxedBistochasticSet_iff {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    P ∈ relaxedBistochasticSet n ↔ P ∈ doublyStochastic ℝ (Fin n) :=
  Iff.rfl

/-- Objective `max_{1 ≤ i, j ≤ n} P[i, j] C[i, j]` of the relaxed bistochastic problem. -/
noncomputable def relaxedObj {n : ℕ} [NeZero n] (C P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin n × Fin n ↦ P p.1 p.2 * C p.1 p.2

/-- Definitional unfolding of `relaxedObj`. -/
theorem relaxedObj_def {n : ℕ} [NeZero n] (C P : Matrix (Fin n) (Fin n) ℝ) :
    relaxedObj C P =
      Finset.univ.sup' Finset.univ_nonempty fun p : Fin n × Fin n ↦ P p.1 p.2 * C p.1 p.2 :=
  rfl

/-- Every entrywise product `P i j * C i j` is bounded above by `relaxedObj C P`. -/
theorem le_relaxedObj {n : ℕ} [NeZero n] (C P : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    P i j * C i j ≤ relaxedObj C P :=
  Finset.le_sup' (fun p : Fin n × Fin n ↦ P p.1 p.2 * C p.1 p.2) (Finset.mem_univ (i, j))

/-- `relaxedObj C P ≤ r` holds if and only if `P i j * C i j ≤ r` for all `i, j : Fin n`. -/
@[simp]
theorem relaxedObj_le_iff {n : ℕ} [NeZero n] {C P : Matrix (Fin n) (Fin n) ℝ} {r : ℝ} :
    relaxedObj C P ≤ r ↔ ∀ i j : Fin n, P i j * C i j ≤ r := by
  rw [relaxedObj_def, Finset.sup'_le_iff]
  exact ⟨fun h i j ↦ h (i, j) (Finset.mem_univ _), fun h p _ ↦ h p.1 p.2⟩

/-- Some index pair `(i, j)` attains `relaxedObj C P`. -/
theorem exists_relaxedObj_eq {n : ℕ} [NeZero n] (C P : Matrix (Fin n) (Fin n) ℝ) :
    ∃ i j : Fin n, P i j * C i j = relaxedObj C P := by
  obtain ⟨⟨i, j⟩, _, h⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun p : Fin n × Fin n ↦ P p.1 p.2 * C p.1 p.2)
  exact ⟨i, j, h.symm⟩

/-- Optimal value `inf_{P ∈ doublyStochastic} max_{i, j} P[i, j] C[i, j]` of the relaxed
bistochastic problem. -/
noncomputable def relaxedOpt {n : ℕ} [NeZero n] (C : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf (relaxedObj C '' (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)))

/-- Definitional unfolding of `relaxedOpt`. -/
theorem relaxedOpt_def {n : ℕ} [NeZero n] (C : Matrix (Fin n) (Fin n) ℝ) :
    relaxedOpt C =
      sInf (relaxedObj C '' (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))) :=
  rfl

/-- The image of `doublyStochastic ℝ (Fin n)` under `relaxedObj C` is bounded below. -/
theorem bddBelow_image_relaxedObj {n : ℕ} [NeZero n] (C : Matrix (Fin n) (Fin n) ℝ) :
    BddBelow (relaxedObj C '' (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))) := by
  refine ⟨-|C 0 0|, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have hP0 : 0 ≤ P 0 0 := nonneg_of_mem_doublyStochastic hP
  have hP1 : P 0 0 ≤ 1 := le_one_of_mem_doublyStochastic hP
  have hlow : -|C 0 0| ≤ P 0 0 * C 0 0 := by
    calc -|C 0 0| ≤ -(P 0 0 * |C 0 0|) := by
          nlinarith [abs_nonneg (C 0 0)]
      _ = P 0 0 * -|C 0 0| := by ring
      _ ≤ P 0 0 * C 0 0 := mul_le_mul_of_nonneg_left (neg_abs_le (C 0 0)) hP0
  exact hlow.trans (le_relaxedObj C P 0 0)

/-- Any doubly stochastic matrix `P` upper-bounds `relaxedOpt C`. -/
theorem relaxedOpt_le_relaxedObj {n : ℕ} [NeZero n] (C : Matrix (Fin n) (Fin n) ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ doublyStochastic ℝ (Fin n)) :
    relaxedOpt C ≤ relaxedObj C P :=
  csInf_le (bddBelow_image_relaxedObj C) ⟨P, hP, rfl⟩

/-- `r ≤ relaxedOpt C` iff `r ≤ relaxedObj C P` for every `P ∈ doublyStochastic ℝ (Fin n)`. -/
theorem le_relaxedOpt_iff {n : ℕ} [NeZero n] {C : Matrix (Fin n) (Fin n) ℝ} {r : ℝ} :
    r ≤ relaxedOpt C ↔ ∀ P ∈ doublyStochastic ℝ (Fin n), r ≤ relaxedObj C P := by
  have hne :
      (relaxedObj C '' (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))).Nonempty :=
    ⟨relaxedObj C 1, 1, Submonoid.one_mem _, rfl⟩
  rw [relaxedOpt_def, le_csInf_iff (bddBelow_image_relaxedObj C) hne]
  exact ⟨fun h P hP ↦ h _ ⟨P, hP, rfl⟩, by rintro h _ ⟨P, hP, rfl⟩; exact h P hP⟩

/-- A matrix `P` is doubly stochastic with entries in `{0, 1}` if and only if `P` is a permutation
matrix `σ.permMatrix ℝ`. -/
theorem isZeroOneDoublyStochastic_iff_exists_permMatrix {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) :
    P ∈ doublyStochastic ℝ (Fin n) ∧ (∀ i j, P i j = 0 ∨ P i j = 1) ↔
      ∃ σ : Equiv.Perm (Fin n), P = σ.permMatrix ℝ := by
  constructor
  · rintro ⟨hP, h01⟩
    have hex : ∀ i : Fin n, ∃ j : Fin n, P i j = 1 := fun i ↦ by
      by_contra hnone
      push Not at hnone
      have hzero : ∑ j : Fin n, P i j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ (h01 i j).resolve_right (hnone j)
      linarith [sum_row_of_mem_doublyStochastic hP i]
    have hrow_uniq : ∀ i j₁ j₂ : Fin n, P i j₁ = 1 → P i j₂ = 1 → j₁ = j₂ := by
      intro i j₁ j₂ hj₁ hj₂
      by_contra hne
      have hsplit := (Finset.add_sum_erase Finset.univ (fun j ↦ P i j) (Finset.mem_univ j₁)).symm
      have hrem : P i j₂ ≤ ∑ j ∈ Finset.univ.erase j₁, P i j :=
        Finset.single_le_sum (f := fun j ↦ P i j) (fun j _ ↦ nonneg_of_mem_doublyStochastic hP)
          (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j₂⟩)
      linarith [sum_row_of_mem_doublyStochastic hP i]
    have hcol_uniq : ∀ j i₁ i₂ : Fin n, P i₁ j = 1 → P i₂ j = 1 → i₁ = i₂ := by
      intro j i₁ i₂ hi₁ hi₂
      by_contra hne
      have hsplit := (Finset.add_sum_erase Finset.univ (fun i ↦ P i j) (Finset.mem_univ i₁)).symm
      have hrem : P i₂ j ≤ ∑ i ∈ Finset.univ.erase i₁, P i j :=
        Finset.single_le_sum (f := fun i ↦ P i j) (fun i _ ↦ nonneg_of_mem_doublyStochastic hP)
          (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ i₂⟩)
      linarith [sum_col_of_mem_doublyStochastic hP j]
    let f : Fin n → Fin n := fun i ↦ (hex i).choose
    have hf : ∀ i : Fin n, P i (f i) = 1 := fun i ↦ (hex i).choose_spec
    have hf_inj : Function.Injective f := fun i₁ i₂ heq ↦
      hcol_uniq (f i₂) i₁ i₂ (heq ▸ hf i₁) (hf i₂)
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨σ, ?_⟩
    ext i j
    have hσi : σ i = f i := rfl
    by_cases hij : j = σ i
    · subst hij
      have hperm : (σ.permMatrix ℝ) i (σ i) = 1 := by simp [Equiv.toPEquiv_apply]
      rw [hperm, hσi, hf i]
    · have hperm : (σ.permMatrix ℝ) i j = 0 := by simp [Equiv.toPEquiv_apply, Ne.symm hij]
      have hne1 : P i j ≠ 1 := fun hp1 ↦ hij (hrow_uniq i j (f i) hp1 (hf i))
      rw [hperm, (h01 i j).resolve_right hne1]
  · rintro ⟨σ, rfl⟩
    refine ⟨permMatrix_mem_doublyStochastic, fun i j ↦ ?_⟩
    by_cases hij : j = σ i
    · subst hij
      exact Or.inr (by simp [Equiv.toPEquiv_apply])
    · exact Or.inl (by simp [Equiv.toPEquiv_apply, Ne.symm hij])

/-- For any cost matrix `C` and permutation `σ`, `mongeDiscreteObj C σ` is at most
`relaxedObj C (σ.permMatrix ℝ)`. -/
theorem mongeDiscreteObj_le_relaxedObj_permMatrix {n : ℕ} [NeZero n]
    (C : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    mongeDiscreteObj C σ ≤ relaxedObj C (σ.permMatrix ℝ) := by
  refine mongeSupCost_le_iff.mpr fun i ↦ ?_
  have h1 : (σ.permMatrix ℝ) i (σ i) * C i (σ i) = C i (σ i) := by
    simp [Equiv.toPEquiv_apply]
  exact h1 ▸ le_relaxedObj C (σ.permMatrix ℝ) i (σ i)

/-- Under nonnegative costs `∀ i j, 0 ≤ C i j`, evaluating `relaxedObj C` on the permutation matrix
`σ.permMatrix ℝ` recovers the discrete Monge objective `mongeDiscreteObj C σ`. -/
theorem relaxedObj_permMatrix_eq {n : ℕ} [NeZero n] {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (σ : Equiv.Perm (Fin n)) :
    relaxedObj C (σ.permMatrix ℝ) = mongeDiscreteObj C σ := by
  refine le_antisymm ?_ (mongeDiscreteObj_le_relaxedObj_permMatrix C σ)
  rw [relaxedObj_le_iff]
  intro i j
  by_cases hij : j = σ i
  · subst hij
    have h1 : (σ.permMatrix ℝ) i (σ i) * C i (σ i) = C i (σ i) := by
      simp [Equiv.toPEquiv_apply]
    rw [h1]
    exact le_mongeSupCost C σ i
  · have h0 : (σ.permMatrix ℝ) i j * C i j = 0 := by
      simp [Equiv.toPEquiv_apply, Ne.symm hij]
    rw [h0]
    exact (hC 0 (σ 0)).trans (le_mongeSupCost C σ 0)

/-- Under nonnegative costs `∀ i j, 0 ≤ C i j`, restricting the relaxed problem to `{0, 1}`-valued
doubly stochastic matrices yields the exact optimal value `mongeDiscreteOpt C`. -/
theorem relaxedZeroOneOpt_eq_mongeDiscreteOpt {n : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : ∀ i j, 0 ≤ C i j) :
    sInf (relaxedObj C ''
      {P ∈ doublyStochastic ℝ (Fin n) | ∀ i j, P i j = 0 ∨ P i j = 1}) =
      mongeDiscreteOpt C := by
  have himg :
      relaxedObj C '' {P ∈ doublyStochastic ℝ (Fin n) | ∀ i j, P i j = 0 ∨ P i j = 1} =
        Set.range (mongeSupCost C) := by
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, isZeroOneDoublyStochastic_iff_exists_permMatrix,
      Set.mem_range]
    constructor
    · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
      exact ⟨σ, (relaxedObj_permMatrix_eq hC σ).symm⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.permMatrix ℝ, ⟨σ, rfl⟩, relaxedObj_permMatrix_eq hC σ⟩
  rw [himg]
  exact minMongeSupCost_def C |>.symm

/-- Under nonnegative costs, the relaxed optimum lower-bounds the discrete Monge optimum. -/
theorem relaxedOpt_le_mongeDiscreteOpt {n : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : ∀ i j, 0 ≤ C i j) :
    relaxedOpt C ≤ mongeDiscreteOpt C := by
  obtain ⟨σ, hσ⟩ := exists_perm_mongeSupCost_eq_minMongeSupCost C
  calc relaxedOpt C
      ≤ relaxedObj C (σ.permMatrix ℝ) :=
        relaxedOpt_le_relaxedObj C permMatrix_mem_doublyStochastic
    _ = mongeDiscreteObj C σ := relaxedObj_permMatrix_eq hC σ
    _ = mongeDiscreteOpt C := hσ

/-- Explicit negative-cost counterexample on `n = 2`: for `C = Matrix.of fun _ _ ↦ (-1 : ℝ)`,
`relaxedObj C (Equiv.Perm.permMatrix ℝ (Equiv.refl (Fin 2))) = 0 ≠ -1 =
mongeDiscreteObj C (Equiv.refl _)`, and the `{0, 1}`-restricted relaxed infimum `0` differs from
`mongeDiscreteOpt C = -1`. -/
theorem exists_neg_cost_relaxedObj_permMatrix_ne :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (-1 : ℝ)
    relaxedObj C (Equiv.Perm.permMatrix ℝ (Equiv.refl (Fin 2))) = 0 ∧
      mongeDiscreteObj C (Equiv.refl (Fin 2)) = -1 ∧
      relaxedObj C (Equiv.Perm.permMatrix ℝ (Equiv.refl (Fin 2))) ≠
        mongeDiscreteObj C (Equiv.refl (Fin 2)) ∧
      sInf (relaxedObj C ''
        {P ∈ doublyStochastic ℝ (Fin 2) | ∀ i j, P i j = 0 ∨ P i j = 1}) ≠
        mongeDiscreteOpt C := by
  intro C
  have hrel_perm : ∀ σ : Equiv.Perm (Fin 2), relaxedObj C (σ.permMatrix ℝ) = 0 := fun σ ↦ by
    refine le_antisymm ?_ ?_
    · rw [relaxedObj_le_iff]
      intro i j
      by_cases hij : j = σ i
      · subst hij
        simp [C, Equiv.toPEquiv_apply]
      · simp [C, Equiv.toPEquiv_apply, Ne.symm hij]
    · have hne : σ 1 ≠ σ 0 := fun h ↦ by
        have h10 : (1 : Fin 2) = 0 := σ.injective h
        exact (by decide : (1 : Fin 2) ≠ 0) h10
      have h01 : (σ.permMatrix ℝ) 0 (σ 1) * C 0 (σ 1) = 0 := by
        simp [C, Equiv.toPEquiv_apply, hne.symm]
      exact h01 ▸ le_relaxedObj C (σ.permMatrix ℝ) 0 (σ 1)
  have hmonge_perm : ∀ σ : Equiv.Perm (Fin 2), mongeDiscreteObj C σ = -1 := fun σ ↦ by
    refine le_antisymm ?_ ?_
    · refine mongeSupCost_le_iff.mpr fun i ↦ ?_
      simp [C]
    · have h0 : C 0 (σ 0) = -1 := by simp [C]
      exact h0 ▸ le_mongeSupCost C σ 0
  have hsInf0 :
      sInf (relaxedObj C ''
        {P ∈ doublyStochastic ℝ (Fin 2) | ∀ i j, P i j = 0 ∨ P i j = 1}) = 0 := by
    have himg :
        relaxedObj C '' {P ∈ doublyStochastic ℝ (Fin 2) | ∀ i j, P i j = 0 ∨ P i j = 1} = {0} := by
      ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, isZeroOneDoublyStochastic_iff_exists_permMatrix,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
        exact hrel_perm σ
      · rintro rfl
        exact ⟨1, ⟨Equiv.refl (Fin 2), by simp⟩, hrel_perm (Equiv.refl (Fin 2))⟩
    rw [himg, csInf_singleton]
  have hmonge_opt : mongeDiscreteOpt C = -1 := by
    refine le_antisymm ?_ ?_
    · exact (minMongeSupCost_le C (Equiv.refl (Fin 2))).trans_eq (hmonge_perm (Equiv.refl (Fin 2)))
    · exact le_minMongeSupCost fun σ ↦ (hmonge_perm σ).symm.le
  refine ⟨hrel_perm (Equiv.refl (Fin 2)), hmonge_perm (Equiv.refl (Fin 2)), ?_, ?_⟩
  · rw [hrel_perm (Equiv.refl (Fin 2)), hmonge_perm (Equiv.refl (Fin 2))]; norm_num
  · rw [hsInf0, hmonge_opt]; norm_num

end RelaxedMinMax

/-! ### 2. Epigraph Linear Program (`eq-relaxed-lp`) and Canonical LP Bridge -/

section EpigraphLP

/-- Feasible region `{(P, t) : P ∈ doublyStochastic ℝ (Fin n), ∀ i j, C[i, j] P[i, j] ≤ t}` of the
epigraph linear program. -/
def relaxedLPFeasible (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ × ℝ) :=
  {pt | pt.1 ∈ doublyStochastic ℝ (Fin n) ∧ ∀ i j, C i j * pt.1 i j ≤ pt.2}

/-- Definitional unfolding of `relaxedLPFeasible`. -/
theorem relaxedLPFeasible_def (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) :
    relaxedLPFeasible n C =
      {pt | pt.1 ∈ doublyStochastic ℝ (Fin n) ∧ ∀ i j, C i j * pt.1 i j ≤ pt.2} :=
  rfl

@[simp]
theorem mem_relaxedLPFeasible_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {pt : Matrix (Fin n) (Fin n) ℝ × ℝ} :
    pt ∈ relaxedLPFeasible n C ↔
      pt.1 ∈ doublyStochastic ℝ (Fin n) ∧ ∀ i j, C i j * pt.1 i j ≤ pt.2 :=
  Iff.rfl

/-- Convexity of the epigraph LP feasible region `relaxedLPFeasible n C`. -/
theorem convex_relaxedLPFeasible (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) :
    Convex ℝ (relaxedLPFeasible n C) := by
  rintro ⟨P₁, t₁⟩ ⟨hP₁, ht₁⟩ ⟨P₂, t₂⟩ ⟨hP₂, ht₂⟩ a b ha hb hab
  refine ⟨convex_doublyStochastic hP₁ hP₂ ha hb hab, fun i j ↦ ?_⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  calc C i j * (a * P₁ i j + b * P₂ i j)
      = a * (C i j * P₁ i j) + b * (C i j * P₂ i j) := by ring
    _ ≤ a * t₁ + b * t₂ := add_le_add (mul_le_mul_of_nonneg_left (ht₁ i j) ha)
        (mul_le_mul_of_nonneg_left (ht₂ i j) hb)

/-- Every epigraph-feasible pair `(P, t)` satisfies `relaxedObj C P ≤ t`. -/
theorem relaxedObj_le_of_mem_relaxedLPFeasible {n : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} {pt : Matrix (Fin n) (Fin n) ℝ × ℝ}
    (hpt : pt ∈ relaxedLPFeasible n C) :
    relaxedObj C pt.1 ≤ pt.2 :=
  relaxedObj_le_iff.mpr fun i j ↦ by rw [mul_comm]; exact hpt.2 i j

/-- For any doubly stochastic `P`, `(P, relaxedObj C P)` lies in `relaxedLPFeasible n C`. -/
theorem mk_relaxedObj_mem_relaxedLPFeasible {n : ℕ} [NeZero n] (C : Matrix (Fin n) (Fin n) ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ doublyStochastic ℝ (Fin n)) :
    (P, relaxedObj C P) ∈ relaxedLPFeasible n C :=
  ⟨hP, fun i j ↦ by rw [mul_comm]; exact le_relaxedObj C P i j⟩

/-- The projection `Prod.snd '' relaxedLPFeasible n C` is bounded below. -/
theorem bddBelow_snd_image_relaxedLPFeasible {n : ℕ} [NeZero n] (C : Matrix (Fin n) (Fin n) ℝ) :
    BddBelow (Prod.snd '' relaxedLPFeasible n C) := by
  obtain ⟨δ, hδ⟩ := bddBelow_image_relaxedObj C
  refine ⟨δ, ?_⟩
  rintro _ ⟨pt, hpt, rfl⟩
  exact (hδ ⟨pt.1, hpt.1, rfl⟩).trans (relaxedObj_le_of_mem_relaxedLPFeasible hpt)

/-- Optimal-value equivalence between the epigraph linear program and `relaxedOpt C`. -/
theorem relaxedLP_eq_relaxedOpt {n : ℕ} [NeZero n] (C : Matrix (Fin n) (Fin n) ℝ) :
    sInf (Prod.snd '' relaxedLPFeasible n C) = relaxedOpt C := by
  have hne_lp : (Prod.snd '' relaxedLPFeasible n C).Nonempty :=
    ⟨relaxedObj C 1, (1, relaxedObj C 1),
      mk_relaxedObj_mem_relaxedLPFeasible C (Submonoid.one_mem _), rfl⟩
  have hne_rel :
      (relaxedObj C '' (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))).Nonempty :=
    ⟨relaxedObj C 1, 1, Submonoid.one_mem _, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hne_rel ?_
    rintro _ ⟨P, hP, rfl⟩
    exact csInf_le (bddBelow_snd_image_relaxedLPFeasible C)
      ⟨(P, relaxedObj C P), mk_relaxedObj_mem_relaxedLPFeasible C hP, rfl⟩
  · refine le_csInf hne_lp ?_
    rintro _ ⟨pt, hpt, rfl⟩
    exact (relaxedOpt_le_relaxedObj C hpt.1).trans (relaxedObj_le_of_mem_relaxedLPFeasible hpt)

/-- Exact minimizer equivalence between the epigraph linear program and the relaxed bistochastic
min-max problem. -/
theorem isOptimal_relaxedLP_iff {n : ℕ} [NeZero n] (C : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    ((P, t) ∈ relaxedLPFeasible n C ∧ ∀ pt ∈ relaxedLPFeasible n C, t ≤ pt.2) ↔
      P ∈ doublyStochastic ℝ (Fin n) ∧ t = relaxedObj C P ∧
        ∀ Q ∈ doublyStochastic ℝ (Fin n), relaxedObj C P ≤ relaxedObj C Q := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    have hle : relaxedObj C P ≤ t := relaxedObj_le_of_mem_relaxedLPFeasible hfeas
    have hge : t ≤ relaxedObj C P :=
      hmin (P, relaxedObj C P) (mk_relaxedObj_mem_relaxedLPFeasible C hfeas.1)
    have ht : t = relaxedObj C P := le_antisymm hge hle
    refine ⟨hfeas.1, ht, fun Q hQ ↦ ?_⟩
    exact ht ▸ hmin (Q, relaxedObj C Q) (mk_relaxedObj_mem_relaxedLPFeasible C hQ)
  · rintro ⟨hP, rfl, hopt⟩
    refine ⟨mk_relaxedObj_mem_relaxedLPFeasible C hP, fun pt hpt ↦ ?_⟩
    exact (hopt pt.1 hpt.1).trans (relaxedObj_le_of_mem_relaxedLPFeasible hpt)

/-- Primal variable index type `(Fin n × Fin n) ⊕ Unit ⊕ Unit` for the canonical inequality-form LP
representation of `(P, t⁺, t⁻)` with `P ≥ 0`, `t⁺ ≥ 0`, `t⁻ ≥ 0`, and `t = t⁺ - t⁻`. -/
abbrev RelaxedLPVar (n : ℕ) : Type :=
  (Fin n × Fin n) ⊕ Unit ⊕ Unit

/-- Constraint index type `(Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) ⊕ (Fin n × Fin n)` encoding opposite
row-sum inequalities, opposite column-sum inequalities, and epigraph bounds
`t - C_{i,j} P_{i,j} ≥ 0`. -/
abbrev RelaxedLPCon (n : ℕ) : Type :=
  (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) ⊕ (Fin n × Fin n)

/-- Constraint matrix `A` for the canonical inequality-form LP `A *ᵥ x ≥ b, x ≥ 0` representing the
bistochastic epigraph linear program. -/
def relaxedLPIneqA {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (RelaxedLPCon n) (RelaxedLPVar n) ℝ :=
  Matrix.of fun r k ↦
    match r, k with
    | .inl (.inl i), .inl p => if p.1 = i then 1 else 0
    | .inl (.inl _), .inr _ => 0
    | .inl (.inr i), .inl p => if p.1 = i then -1 else 0
    | .inl (.inr _), .inr _ => 0
    | .inr (.inl (.inl j)), .inl p => if p.2 = j then 1 else 0
    | .inr (.inl (.inl _)), .inr _ => 0
    | .inr (.inl (.inr j)), .inl p => if p.2 = j then -1 else 0
    | .inr (.inl (.inr _)), .inr _ => 0
    | .inr (.inr q), .inl p => if p = q then -C q.1 q.2 else 0
    | .inr (.inr _), .inr (.inl ()) => 1
    | .inr (.inr _), .inr (.inr ()) => -1

/-- Right-hand side vector `b` for the canonical inequality-form LP `A *ᵥ x ≥ b, x ≥ 0`. -/
def relaxedLPIneqB (n : ℕ) : RelaxedLPCon n → ℝ
  | .inl (.inl _) => 1
  | .inl (.inr _) => -1
  | .inr (.inl (.inl _)) => 1
  | .inr (.inl (.inr _)) => -1
  | .inr (.inr _) => 0

/-- Objective vector `c` minimizing `t = t⁺ - t⁻` in the canonical inequality-form LP. -/
def relaxedLPIneqCost (n : ℕ) : RelaxedLPVar n → ℝ
  | .inl _ => 0
  | .inr (.inl ()) => 1
  | .inr (.inr ()) => -1

/-- Canonical embedding of `(P, t)` into nonnegative inequality-LP coordinates
`(P, max t 0, max (-t) 0)`. -/
def relaxedLPToIneqVec {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : RelaxedLPVar n → ℝ
  | .inl p => P p.1 p.2
  | .inr (.inl ()) => max t 0
  | .inr (.inr ()) => max (-t) 0

/-- Projection from inequality-LP coordinates `(P, t⁺, t⁻)` back to `(P, t⁺ - t⁻)`. -/
def relaxedLPFromIneqVec {n : ℕ} (x : RelaxedLPVar n → ℝ) : Matrix (Fin n) (Fin n) ℝ × ℝ :=
  (Matrix.of fun i j ↦ x (.inl (i, j)), x (.inr (.inl ())) - x (.inr (.inr ())))

private lemma max_sub_max_neg_eq (t : ℝ) : max t 0 - max (-t) 0 = t := by
  rcases le_total 0 t with ht | ht
  · have h1 : max t 0 = t := max_eq_left ht
    have h2 : max (-t) 0 = 0 := max_eq_right (neg_nonpos.mpr ht)
    linarith
  · have h1 : max t 0 = 0 := max_eq_right ht
    have h2 : max (-t) 0 = -t := max_eq_left (neg_nonneg.mpr ht)
    linarith

/-- Left-inverse identity `relaxedLPFromIneqVec (relaxedLPToIneqVec P t) = (P, t)`. -/
@[simp]
theorem relaxedLPFromIneqVec_toIneqVec {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    relaxedLPFromIneqVec (relaxedLPToIneqVec P t) = (P, t) := by
  ext i j
  · rfl
  · exact max_sub_max_neg_eq t

/-- Evaluation of the inequality-LP objective `relaxedLPIneqCost n ⬝ᵥ x`. -/
@[simp]
theorem relaxedLPIneqCost_dotProduct {n : ℕ} (x : RelaxedLPVar n → ℝ) :
    relaxedLPIneqCost n ⬝ᵥ x = (relaxedLPFromIneqVec x).2 := by
  simp [relaxedLPIneqCost, relaxedLPFromIneqVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]

/-- Evaluation of `relaxedLPIneqCost n` on `relaxedLPToIneqVec P t`. -/
theorem relaxedLPIneqCost_dotProduct_toIneqVec {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    relaxedLPIneqCost n ⬝ᵥ relaxedLPToIneqVec P t = t := by
  rw [relaxedLPIneqCost_dotProduct, relaxedLPFromIneqVec_toIneqVec]

private lemma sum_prod_fst_ite {n : ℕ} (f : Fin n × Fin n → ℝ) (i : Fin n) :
    (∑ p : Fin n × Fin n, if p.1 = i then f p else 0) = ∑ j : Fin n, f (i, j) := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : Fin n,
      (∑ b : Fin n, if a = i then f (a, b) else 0) =
        if a = i then ∑ b : Fin n, f (a, b) else 0 := fun a ↦ by
    by_cases ha : a = i <;> simp [ha]
  simp_rw [hinner]
  simp

private lemma sum_prod_snd_ite {n : ℕ} (f : Fin n × Fin n → ℝ) (j : Fin n) :
    (∑ p : Fin n × Fin n, if p.2 = j then f p else 0) = ∑ i : Fin n, f (i, j) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ b : Fin n,
      (∑ a : Fin n, if b = j then f (a, b) else 0) =
        if b = j then ∑ a : Fin n, f (a, b) else 0 := fun b ↦ by
    by_cases hb : b = j <;> simp [hb]
  simp_rw [hinner]
  simp

private lemma relaxedLPIneqA_mulVec_row_pos {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : RelaxedLPVar n → ℝ) (i : Fin n) :
    (relaxedLPIneqA C *ᵥ x) (.inl (.inl i)) = ∑ j : Fin n, x (.inl (i, j)) := by
  simp only [relaxedLPIneqA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    Matrix.of_apply, ite_mul, one_mul, zero_mul, add_zero]
  exact sum_prod_fst_ite (fun p ↦ x (.inl p)) i

private lemma relaxedLPIneqA_mulVec_row_neg {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : RelaxedLPVar n → ℝ) (i : Fin n) :
    (relaxedLPIneqA C *ᵥ x) (.inl (.inr i)) = -∑ j : Fin n, x (.inl (i, j)) := by
  simp only [relaxedLPIneqA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    Matrix.of_apply, ite_mul, neg_mul, one_mul, zero_mul, add_zero]
  have h := sum_prod_fst_ite (fun p ↦ -x (.inl p)) i
  rw [Finset.sum_neg_distrib] at h
  exact h

private lemma relaxedLPIneqA_mulVec_col_pos {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : RelaxedLPVar n → ℝ) (j : Fin n) :
    (relaxedLPIneqA C *ᵥ x) (.inr (.inl (.inl j))) = ∑ i : Fin n, x (.inl (i, j)) := by
  simp only [relaxedLPIneqA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    Matrix.of_apply, ite_mul, one_mul, zero_mul, add_zero]
  exact sum_prod_snd_ite (fun p ↦ x (.inl p)) j

private lemma relaxedLPIneqA_mulVec_col_neg {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : RelaxedLPVar n → ℝ) (j : Fin n) :
    (relaxedLPIneqA C *ᵥ x) (.inr (.inl (.inr j))) = -∑ i : Fin n, x (.inl (i, j)) := by
  simp only [relaxedLPIneqA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    Matrix.of_apply, ite_mul, neg_mul, one_mul, zero_mul, add_zero]
  have h := sum_prod_snd_ite (fun p ↦ -x (.inl p)) j
  rw [Finset.sum_neg_distrib] at h
  exact h

private lemma relaxedLPIneqA_mulVec_epi {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : RelaxedLPVar n → ℝ) (q : Fin n × Fin n) :
    (relaxedLPIneqA C *ᵥ x) (.inr (.inr q)) =
      x (.inr (.inl ())) - x (.inr (.inr ())) - C q.1 q.2 * x (.inl q) := by
  simp only [relaxedLPIneqA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    Matrix.of_apply, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  ring

/-- Any inequality-LP feasible vector `x` projects via `relaxedLPFromIneqVec` into
`relaxedLPFeasible n C`. -/
theorem relaxedLPFromIneqVec_mem_relaxedLPFeasible {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {x : RelaxedLPVar n → ℝ}
    (hx : LinearProgramming.IsIneqPrimalFeasible (relaxedLPIneqA C) (relaxedLPIneqB n) x) :
    relaxedLPFromIneqVec x ∈ relaxedLPFeasible n C := by
  rw [mem_relaxedLPFeasible_iff, mem_doublyStochastic_iff_sum]
  refine ⟨⟨fun i j ↦ hx.nonneg (.inl (i, j)), fun i ↦ ?_, fun j ↦ ?_⟩, fun i j ↦ ?_⟩
  · have h1 := hx.le_mulVec (.inl (.inl i))
    have h2 := hx.le_mulVec (.inl (.inr i))
    rw [relaxedLPIneqA_mulVec_row_pos, relaxedLPIneqB] at h1
    rw [relaxedLPIneqA_mulVec_row_neg, relaxedLPIneqB] at h2
    simp only [relaxedLPFromIneqVec, Matrix.of_apply]
    linarith
  · have h1 := hx.le_mulVec (.inr (.inl (.inl j)))
    have h2 := hx.le_mulVec (.inr (.inl (.inr j)))
    rw [relaxedLPIneqA_mulVec_col_pos, relaxedLPIneqB] at h1
    rw [relaxedLPIneqA_mulVec_col_neg, relaxedLPIneqB] at h2
    simp only [relaxedLPFromIneqVec, Matrix.of_apply]
    linarith
  · have he := hx.le_mulVec (.inr (.inr (i, j)))
    rw [relaxedLPIneqA_mulVec_epi, relaxedLPIneqB] at he
    simp only [relaxedLPFromIneqVec, Matrix.of_apply]
    linarith

/-- **Exact canonical LP feasibility bridge**: `(P, t)` belongs to `relaxedLPFeasible n C` if and
only if `relaxedLPToIneqVec P t` is primal feasible for the canonical inequality-form linear program
`LinearProgramming.IsIneqPrimalFeasible (relaxedLPIneqA C) (relaxedLPIneqB n)`. -/
theorem mem_relaxedLPFeasible_iff_isIneqPrimalFeasible {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (P, t) ∈ relaxedLPFeasible n C ↔
      LinearProgramming.IsIneqPrimalFeasible (relaxedLPIneqA C) (relaxedLPIneqB n)
        (relaxedLPToIneqVec P t) := by
  constructor
  · rintro ⟨hP, ht⟩
    rw [mem_doublyStochastic_iff_sum] at hP
    refine ⟨?_, ?_⟩
    · rintro ((i | i) | (j | j) | ⟨i, j⟩)
      · rw [relaxedLPIneqA_mulVec_row_pos, relaxedLPIneqB]
        simpa [relaxedLPToIneqVec] using (hP.2.1 i).ge
      · rw [relaxedLPIneqA_mulVec_row_neg, relaxedLPIneqB]
        have hr := hP.2.1 i
        simp only [relaxedLPToIneqVec]
        linarith
      · rw [relaxedLPIneqA_mulVec_col_pos, relaxedLPIneqB]
        simpa [relaxedLPToIneqVec] using (hP.2.2 j).ge
      · rw [relaxedLPIneqA_mulVec_col_neg, relaxedLPIneqB]
        have hc := hP.2.2 j
        simp only [relaxedLPToIneqVec]
        linarith
      · rw [relaxedLPIneqA_mulVec_epi, relaxedLPIneqB]
        simp only [relaxedLPToIneqVec]
        linarith [max_sub_max_neg_eq t, ht i j]
    · rintro (⟨i, j⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩)
      · exact hP.1 i j
      · exact le_max_right t 0
      · exact le_max_right (-t) 0
  · intro hx
    simpa [relaxedLPFromIneqVec_toIneqVec] using relaxedLPFromIneqVec_mem_relaxedLPFeasible hx

/-- **Exact canonical LP optimality bridge**: `(P, t)` minimizes `pt.2` over `relaxedLPFeasible n C`
if and only if `relaxedLPToIneqVec P t` satisfies `LinearProgramming.IsIneqPrimalOptimal`. -/
theorem isOptimal_relaxedLP_iff_isIneqPrimalOptimal {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    ((P, t) ∈ relaxedLPFeasible n C ∧ ∀ pt ∈ relaxedLPFeasible n C, t ≤ pt.2) ↔
      LinearProgramming.IsIneqPrimalOptimal (relaxedLPIneqA C) (relaxedLPIneqB n)
        (relaxedLPIneqCost n) (relaxedLPToIneqVec P t) := by
  rw [LinearProgramming.isIneqPrimalOptimal_iff,
    ← mem_relaxedLPFeasible_iff_isIneqPrimalFeasible]
  refine and_congr_right fun _ ↦ ⟨fun hmin x' hx' ↦ ?_, fun hopt pt hpt ↦ ?_⟩
  · rw [relaxedLPIneqCost_dotProduct_toIneqVec, relaxedLPIneqCost_dotProduct]
    exact hmin (relaxedLPFromIneqVec x') (relaxedLPFromIneqVec_mem_relaxedLPFeasible hx')
  · have h := hopt (relaxedLPToIneqVec pt.1 pt.2)
      ((mem_relaxedLPFeasible_iff_isIneqPrimalFeasible C pt.1 pt.2).mp hpt)
    simpa [relaxedLPIneqCost_dotProduct_toIneqVec] using h

/-- By strong linear programming duality, the canonical inequality-form LP for the bistochastic
epigraph problem attains simultaneous primal and dual optimality, and `relaxedOpt C` is attained by
some doubly stochastic matrix `P`. -/
theorem exists_mem_doublyStochastic_relaxedObj_eq_relaxedOpt {n : ℕ} [NeZero n]
    (C : Matrix (Fin n) (Fin n) ℝ) :
    ∃ P ∈ doublyStochastic ℝ (Fin n),
      relaxedObj C P = relaxedOpt C ∧
        LinearProgramming.IsIneqPrimalOptimal (relaxedLPIneqA C) (relaxedLPIneqB n)
          (relaxedLPIneqCost n) (relaxedLPToIneqVec P (relaxedObj C P)) := by
  have hfeas :
      ∃ x, LinearProgramming.IsIneqPrimalFeasible (relaxedLPIneqA C) (relaxedLPIneqB n) x :=
    ⟨relaxedLPToIneqVec 1 (relaxedObj C 1),
      (mem_relaxedLPFeasible_iff_isIneqPrimalFeasible C 1 (relaxedObj C 1)).mp
        (mk_relaxedObj_mem_relaxedLPFeasible C (Submonoid.one_mem _))⟩
  obtain ⟨δ, hδ⟩ := bddBelow_snd_image_relaxedLPFeasible C
  have hbdd :
      BddBelow ((relaxedLPIneqCost n ⬝ᵥ ·) ''
        {x | LinearProgramming.IsIneqPrimalFeasible (relaxedLPIneqA C) (relaxedLPIneqB n) x}) := by
    refine ⟨δ, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    change δ ≤ relaxedLPIneqCost n ⬝ᵥ x
    rw [relaxedLPIneqCost_dotProduct]
    exact hδ ⟨relaxedLPFromIneqVec x, relaxedLPFromIneqVec_mem_relaxedLPFeasible hx, rfl⟩
  obtain ⟨x, _, hxOpt, _, _⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hfeas hbdd
  let pt := relaxedLPFromIneqVec x
  have hpt_feas : pt ∈ relaxedLPFeasible n C := relaxedLPFromIneqVec_mem_relaxedLPFeasible hxOpt.1
  have hpt_min : ∀ q ∈ relaxedLPFeasible n C, pt.2 ≤ q.2 := fun q hq ↦ by
    have hle := hxOpt.le_dotProduct
      ((mem_relaxedLPFeasible_iff_isIneqPrimalFeasible C q.1 q.2).mp hq)
    simpa [pt, relaxedLPIneqCost_dotProduct, relaxedLPIneqCost_dotProduct_toIneqVec] using hle
  obtain ⟨hP, ht_eq, hminP⟩ := (isOptimal_relaxedLP_iff C pt.1 pt.2).mp ⟨hpt_feas, hpt_min⟩
  have hval : relaxedObj C pt.1 = relaxedOpt C :=
    le_antisymm (relaxedOpt_le_relaxedObj C hP) (le_relaxedOpt_iff.mpr hminP) |>.symm
  have hlpOpt :
      LinearProgramming.IsIneqPrimalOptimal (relaxedLPIneqA C) (relaxedLPIneqB n)
        (relaxedLPIneqCost n) (relaxedLPToIneqVec pt.1 (relaxedObj C pt.1)) :=
    (isOptimal_relaxedLP_iff_isIneqPrimalOptimal C pt.1 (relaxedObj C pt.1)).mp
      ((isOptimal_relaxedLP_iff C pt.1 (relaxedObj C pt.1)).mpr ⟨hP, rfl, hminP⟩)
  exact ⟨pt.1, hP, hval, hlpOpt⟩

/-- The infimal objective value of the canonical inequality-form LP equals `relaxedOpt C`. -/
theorem sInf_ineqPrimalObj_eq_relaxedOpt {n : ℕ} [NeZero n] (C : Matrix (Fin n) (Fin n) ℝ) :
    sInf ((relaxedLPIneqCost n ⬝ᵥ ·) ''
      {x | LinearProgramming.IsIneqPrimalFeasible (relaxedLPIneqA C) (relaxedLPIneqB n) x}) =
      relaxedOpt C := by
  obtain ⟨P, _, hval, hlpOpt⟩ := exists_mem_doublyStochastic_relaxedObj_eq_relaxedOpt C
  rw [← hlpOpt.dotProduct_eq_sInf, relaxedLPIneqCost_dotProduct_toIneqVec, hval]

end EpigraphLP

/-! ### 3. Extreme-Point Non-Integrality of the Epigraph LP -/

section ExtremePointCounterexample

/-- All-ones `2 × 2` cost matrix `C_{i, j} = 1`. -/
def onesCost : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ (1 : ℝ)

/-- Uniform fractional `2 × 2` doubly stochastic matrix `P_{i, j} = 1 / 2`. -/
noncomputable def halfBistochastic : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ (2 : ℝ)⁻¹

/-- `halfBistochastic` is doubly stochastic. -/
theorem halfBistochastic_mem_doublyStochastic :
    halfBistochastic ∈ doublyStochastic ℝ (Fin 2) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ by norm_num [halfBistochastic],
    fun i ↦ by fin_cases i <;> norm_num [halfBistochastic, Fin.sum_univ_two],
    fun j ↦ by fin_cases j <;> norm_num [halfBistochastic, Fin.sum_univ_two]⟩

/-- Every feasible point `pt ∈ relaxedLPFeasible 2 onesCost` satisfies `2⁻¹ ≤ pt.2`. -/
theorem half_le_snd_of_mem_relaxedLPFeasible_onesCost {pt : Matrix (Fin 2) (Fin 2) ℝ × ℝ}
    (hpt : pt ∈ relaxedLPFeasible 2 onesCost) :
    (2 : ℝ)⁻¹ ≤ pt.2 := by
  have hrow0 := sum_row_of_mem_doublyStochastic hpt.1 0
  rw [Fin.sum_univ_two] at hrow0
  have h00 := hpt.2 0 0
  have h01 := hpt.2 0 1
  simp only [onesCost, Matrix.of_apply, one_mul] at h00 h01
  linarith

/-- `(halfBistochastic, 2⁻¹)` is the unique point in `relaxedLPFeasible 2 onesCost` with
`pt.2 ≤ 2⁻¹`. -/
theorem eq_halfBistochastic_of_mem_relaxedLPFeasible_onesCost_le
    {pt : Matrix (Fin 2) (Fin 2) ℝ × ℝ}
    (hpt : pt ∈ relaxedLPFeasible 2 onesCost) (hle : pt.2 ≤ (2 : ℝ)⁻¹) :
    pt = (halfBistochastic, (2 : ℝ)⁻¹) := by
  have ht : pt.2 = (2 : ℝ)⁻¹ :=
    le_antisymm hle (half_le_snd_of_mem_relaxedLPFeasible_onesCost hpt)
  have hrow0 := sum_row_of_mem_doublyStochastic hpt.1 0
  have hrow1 := sum_row_of_mem_doublyStochastic hpt.1 1
  rw [Fin.sum_univ_two] at hrow0 hrow1
  have h00 := hpt.2 0 0
  have h01 := hpt.2 0 1
  have h10 := hpt.2 1 0
  have h11 := hpt.2 1 1
  simp only [onesCost, Matrix.of_apply, one_mul, ht] at h00 h01 h10 h11
  ext i j
  · fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, halfBistochastic, Matrix.of_apply] <;>
      linarith
  · exact ht

/-- Exact evaluation `relaxedOpt onesCost = 1 / 2`. -/
theorem relaxedOpt_onesCost : relaxedOpt onesCost = 1 / 2 := by
  rw [← relaxedLP_eq_relaxedOpt]
  have hmem : (halfBistochastic, (2 : ℝ)⁻¹) ∈ relaxedLPFeasible 2 onesCost :=
    ⟨halfBistochastic_mem_doublyStochastic, fun i j ↦ by
      norm_num [onesCost, halfBistochastic]⟩
  refine le_antisymm ?_ ?_
  · have hle := csInf_le (bddBelow_snd_image_relaxedLPFeasible onesCost)
      ⟨(halfBistochastic, (2 : ℝ)⁻¹), hmem, rfl⟩
    linarith
  · refine le_csInf ⟨(2 : ℝ)⁻¹, (halfBistochastic, (2 : ℝ)⁻¹), hmem, rfl⟩ ?_
    rintro _ ⟨pt, hpt, rfl⟩
    linarith [half_le_snd_of_mem_relaxedLPFeasible_onesCost hpt]

/-- On `n = 2` with `onesCost`, `(halfBistochastic, 2⁻¹)` is an optimal extreme point of
`relaxedLPFeasible 2 onesCost` whose matrix component `halfBistochastic` is not a permutation
matrix. -/
theorem halfBistochastic_mem_extremePoints_relaxedLP :
    (halfBistochastic, (2 : ℝ)⁻¹) ∈ Set.extremePoints ℝ (relaxedLPFeasible 2 onesCost) ∧
      (∀ pt ∈ relaxedLPFeasible 2 onesCost, (2 : ℝ)⁻¹ ≤ pt.2) ∧
      ¬ ∃ σ : Equiv.Perm (Fin 2), halfBistochastic = σ.permMatrix ℝ := by
  have hmem : (halfBistochastic, (2 : ℝ)⁻¹) ∈ relaxedLPFeasible 2 onesCost :=
    ⟨halfBistochastic_mem_doublyStochastic, fun i j ↦ by
      norm_num [onesCost, halfBistochastic]⟩
  refine ⟨?_, fun pt hpt ↦ half_le_snd_of_mem_relaxedLPFeasible_onesCost hpt, ?_⟩
  · rw [mem_extremePoints_iff_left]
    refine ⟨hmem, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    have hsnd : a * x₁.2 + b * x₂.2 = (2 : ℝ)⁻¹ := congrArg Prod.snd hcomb
    have hx₁_ge : (2 : ℝ)⁻¹ ≤ x₁.2 := half_le_snd_of_mem_relaxedLPFeasible_onesCost hx₁
    have hx₂_ge : (2 : ℝ)⁻¹ ≤ x₂.2 := half_le_snd_of_mem_relaxedLPFeasible_onesCost hx₂
    have hx₁_le : x₁.2 ≤ (2 : ℝ)⁻¹ := by
      by_contra hlt
      push Not at hlt
      have h1 : a * (2 : ℝ)⁻¹ < a * x₁.2 := mul_lt_mul_of_pos_left hlt ha
      have h2 : b * (2 : ℝ)⁻¹ ≤ b * x₂.2 := mul_le_mul_of_nonneg_left hx₂_ge hb.le
      linarith
    exact eq_halfBistochastic_of_mem_relaxedLPFeasible_onesCost_le hx₁ hx₁_le
  · rintro ⟨σ, hσ⟩
    have hentry : halfBistochastic 0 (σ 0) = (σ.permMatrix ℝ) 0 (σ 0) :=
      congrFun (congrFun hσ 0) (σ 0)
    simp only [halfBistochastic, Matrix.of_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, ↓reduceIte] at hentry
    norm_num at hentry

/-- **Extreme-point non-integrality of the epigraph LP**: for `C = Matrix.of fun _ _ ↦ (1 : ℝ)`
and `P = Matrix.of fun _ _ ↦ (2 : ℝ)⁻¹` on `n = 2`, `(P, 2⁻¹)` is an extreme point and global
minimizer of `relaxedLPFeasible 2 C`, yet `P` is not of the form `σ.permMatrix ℝ`. -/
theorem exists_extremePoint_relaxedLP_not_permMatrix :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (2 : ℝ)⁻¹
    (P, (2 : ℝ)⁻¹) ∈ Set.extremePoints ℝ (relaxedLPFeasible 2 C) ∧
      (∀ pt ∈ relaxedLPFeasible 2 C, (2 : ℝ)⁻¹ ≤ pt.2) ∧
      ¬ ∃ σ : Equiv.Perm (Fin 2), P = σ.permMatrix ℝ :=
  halfBistochastic_mem_extremePoints_relaxedLP

end ExtremePointCounterexample

/-! ### 4. Strict Non-Equivalence to $\mathrm{OT}_\infty$ and $\mathcal{M}_\infty$ -/

section NonEquivalenceToOTInf

/-- On `n = 2`, `mongeDiscreteOpt onesCost = 1`. -/
theorem mongeDiscreteOpt_onesCost : mongeDiscreteOpt onesCost = 1 := by
  have hperm : ∀ σ : Equiv.Perm (Fin 2), mongeDiscreteObj onesCost σ = 1 := fun σ ↦ by
    refine le_antisymm ?_ ?_
    · refine mongeSupCost_le_iff.mpr fun _ ↦ ?_
      simp [onesCost]
    · have h0 : onesCost 0 (σ 0) = 1 := by simp [onesCost]
      exact h0 ▸ le_mongeSupCost onesCost σ 0
  refine le_antisymm ?_ ?_
  · exact (minMongeSupCost_le onesCost (Equiv.refl (Fin 2))).trans_eq
      (hperm (Equiv.refl (Fin 2)))
  · exact le_minMongeSupCost fun σ ↦ (hperm σ).symm.le

/-- On `n = 2` with uniform marginals `(1/2, 1/2)`, `kantDiscreteOpt onesCost = 1`. -/
theorem kantDiscreteOpt_onesCost_uniform :
    kantDiscreteOpt onesCost (fun _ ↦ (2 : ℝ)⁻¹) (fun _ ↦ (2 : ℝ)⁻¹) = 1 := by
  have hcard : (fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹) = fun _ : Fin 2 ↦ (2 : ℝ)⁻¹ := by
    ext; norm_num
  have h := sInf_discreteSupCost_uniform_eq_minMongeSupCost (ι := Fin 2) onesCost
  rw [hcard] at h
  exact h.trans mongeDiscreteOpt_onesCost

/-- **Strict gap between the relaxed epigraph LP and discrete/continuous $\infty$-OT**:
for `onesCost` on `n = 2` with uniform weights `(1/2, 1/2)`, `relaxedOpt onesCost = 1 / 2 < 1 =
kantDiscreteOpt onesCost (fun _ ↦ 2⁻¹) (fun _ ↦ 2⁻¹) = mongeDiscreteOpt onesCost`, and on real
points `![0, 0]` and `![1, 1]` under `|x - y|`, `ENNReal.ofReal (relaxedOpt onesCost) <
OTInf (costENN fun p : ℝ × ℝ ↦ |p.1 - p.2|) (uniformMeasure ![0, 0]) (uniformMeasure ![1, 1])`. -/
theorem relaxedOpt_lt_kantDiscreteOpt_witness :
    relaxedOpt onesCost = 1 / 2 ∧
      kantDiscreteOpt onesCost (fun _ ↦ (2 : ℝ)⁻¹) (fun _ ↦ (2 : ℝ)⁻¹) = 1 ∧
      mongeDiscreteOpt onesCost = 1 ∧
      relaxedOpt onesCost <
        kantDiscreteOpt onesCost (fun _ ↦ (2 : ℝ)⁻¹) (fun _ ↦ (2 : ℝ)⁻¹) ∧
      relaxedOpt onesCost < mongeDiscreteOpt onesCost ∧
      ENNReal.ofReal (relaxedOpt onesCost) <
        OTInf (costENN fun p : ℝ × ℝ ↦ |p.1 - p.2|)
          (uniformMeasure (![0, 0] : Fin 2 → ℝ)) (uniformMeasure (![1, 1] : Fin 2 → ℝ)) := by
  have hcost_eq :
      costMatrix (fun p : ℝ × ℝ ↦ |p.1 - p.2|) (![0, 0] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ) =
        onesCost := by
    ext i j
    fin_cases i <;> fin_cases j <;> (change |(0 : ℝ) - 1| = 1; norm_num)
  have hcard : (fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹) = fun _ : Fin 2 ↦ (2 : ℝ)⁻¹ := by
    ext; norm_num
  have hunif : ∀ x : Fin 2 → ℝ, uniformMeasure x = discreteMeasure x (fun _ ↦ (2 : ℝ)⁻¹) := by
    intro x
    change uniformProbMeasure x = finiteProbMeasure x (fun _ ↦ (2 : ℝ)⁻¹)
    rw [uniformProbMeasure_def, hcard]
  have hw : IsWeightVec (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) := by
    have h := (isPositiveSimplex_uniform (n := 2)).isWeightVec
    simpa only [Nat.cast_ofNat] using h
  have hot :
      OTInf (costENN fun p : ℝ × ℝ ↦ |p.1 - p.2|)
          (uniformMeasure (![0, 0] : Fin 2 → ℝ)) (uniformMeasure (![1, 1] : Fin 2 → ℝ)) = 1 := by
    rw [hunif, hunif, otInf_discreteMeasure_eq _ _ hw hw (fun _ _ ↦ abs_nonneg _), hcost_eq,
      kantDiscreteOpt_onesCost_uniform, ENNReal.ofReal_one]
  refine ⟨relaxedOpt_onesCost, kantDiscreteOpt_onesCost_uniform, mongeDiscreteOpt_onesCost,
    ?_, ?_, ?_⟩
  · rw [relaxedOpt_onesCost, kantDiscreteOpt_onesCost_uniform]; norm_num
  · rw [relaxedOpt_onesCost, mongeDiscreteOpt_onesCost]; norm_num
  · rw [relaxedOpt_onesCost, hot]
    simp

/-- **Strict gap on injective real supports**: for `x = ![0, 2]` and `y = ![1, 3]` in `ℝ` with
metric cost `c(x, y) = |x - y|`, both `x` and `y` are injective, `OTInf = MongeOTInf = 1`, and
`relaxedOpt = 3 / 4 < 1`. -/
theorem relaxedOpt_lt_otInf_injective_witness :
    let x : Fin 2 → ℝ := ![0, 2]
    let y : Fin 2 → ℝ := ![1, 3]
    let c : ℝ × ℝ → ℝ := fun p ↦ |p.1 - p.2|
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (costMatrix c x y)
    Function.Injective x ∧ Function.Injective y ∧
      relaxedOpt C = 3 / 4 ∧
      OTInf (costENN c) (uniformMeasure x) (uniformMeasure y) = 1 ∧
      MongeOTInf (costENN c) (uniformMeasure x) (uniformMeasure y) = 1 ∧
      ENNReal.ofReal (relaxedOpt C) <
        OTInf (costENN c) (uniformMeasure x) (uniformMeasure y) ∧
      ENNReal.ofReal (relaxedOpt C) <
        MongeOTInf (costENN c) (uniformMeasure x) (uniformMeasure y) := by
  intro x y c C
  have hx : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x]
  have hy : Function.Injective y := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [y]
  have hC00 : C 0 0 = 1 := by change |(0 : ℝ) - 1| = 1; norm_num
  have hC01 : C 0 1 = 3 := by change |(0 : ℝ) - 3| = 3; norm_num
  have hC10 : C 1 0 = 1 := by change |(2 : ℝ) - 1| = 1; norm_num
  have hC11 : C 1 1 = 1 := by change |(2 : ℝ) - 3| = 1; norm_num
  have hrel : relaxedOpt C = 3 / 4 := by
    let P₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (3 / 4 : ℝ) else (1 / 4 : ℝ)
    have hP₀ : P₀ ∈ doublyStochastic ℝ (Fin 2) := by
      rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P₀],
        fun i ↦ by fin_cases i <;> norm_num [P₀, Fin.sum_univ_two],
        fun j ↦ by fin_cases j <;> norm_num [P₀, Fin.sum_univ_two]⟩
    have hobj₀ : relaxedObj C P₀ ≤ 3 / 4 := by
      rw [relaxedObj_le_iff]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte, P₀, Matrix.of_apply] <;>
        linarith
    refine le_antisymm ((relaxedOpt_le_relaxedObj C hP₀).trans hobj₀) ?_
    rw [le_relaxedOpt_iff]
    intro P hP
    have hrow0 := sum_row_of_mem_doublyStochastic hP 0
    rw [Fin.sum_univ_two] at hrow0
    have h1 := le_relaxedObj C P 0 0
    have h2 := le_relaxedObj C P 0 1
    rw [hC00] at h1
    rw [hC01] at h2
    linarith
  have hmonge : mongeDiscreteOpt (costMatrix c x y) = 1 := by
    have hrefl : mongeDiscreteObj (costMatrix c x y) (Equiv.refl (Fin 2)) = 1 := by
      refine le_antisymm ?_ ?_
      · refine mongeSupCost_le_iff.mpr fun i ↦ ?_
        fin_cases i
        · exact hC00.le
        · exact hC11.le
      · exact hC00 ▸ le_mongeSupCost (costMatrix c x y) (Equiv.refl (Fin 2)) 0
    refine le_antisymm ?_ ?_
    · exact (minMongeSupCost_le (costMatrix c x y) (Equiv.refl (Fin 2))).trans_eq hrefl
    · refine le_minMongeSupCost fun σ ↦ ?_
      have h0 : 1 ≤ costMatrix c x y 0 (σ 0) := by
        generalize σ 0 = j
        fin_cases j
        · exact hC00.ge
        · exact le_trans (by norm_num) hC01.ge
      exact h0.trans (le_mongeSupCost (costMatrix c x y) σ 0)
  have hmongeOT : MongeOTInf (costENN c) (uniformMeasure x) (uniformMeasure y) = 1 := by
    rw [mongeOTInf_uniformMeasure_eq hx y c, hmonge, ENNReal.ofReal_one]
  have hot : OTInf (costENN c) (uniformMeasure x) (uniformMeasure y) = 1 := by
    rw [otInf_uniformMeasure_eq_mongeOTInf hx y (fun _ _ ↦ abs_nonneg _), hmongeOT]
  have hlt : ENNReal.ofReal (relaxedOpt C) < 1 := by
    rw [hrel]
    have hlt_real : ENNReal.ofReal (3 / 4) < ENNReal.ofReal 1 :=
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    simpa only [ENNReal.ofReal_one] using hlt_real
  exact ⟨hx, hy, hrel, hot, hmongeOT, hot ▸ hlt, hmongeOT ▸ hlt⟩

end NonEquivalenceToOTInf

end Papers.arxiv_2304_13467
