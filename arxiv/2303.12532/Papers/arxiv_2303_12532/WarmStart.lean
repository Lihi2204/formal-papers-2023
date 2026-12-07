module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Pablo Burgard, Maria Eduarda Pinheiro,
   Martin Schmidt, "Mixed-Integer Quadratic Optimization and Iterative Clustering Techniques for
   Semi-Supervised Support Vector Machines", arXiv:2303.12532, https://arxiv.org/abs/2303.12532.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12532.ReClustering

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Warm-Start Variable Fixing, Problem `(P6)`, and Algorithm 3 (`WIRCM`)

Formalizes Section 5 (`C2S3VM-as-warm-start.tex`) of Burgard, Pinheiro, and Schmidt
(`arXiv:2303.12532`) over an arbitrary real inner product feature space `H` under standard Lean
axioms:

1. **Unlabeled side sets**: `posUnlabeledSet` (`P_u`), `negUnlabeledSet` (`N_u`), `p5ExtendZ`.
2. **Problems `(P5)` & `(P5')`**: `IsSideFixedCore`,
   `IsP5Feasible`, `IsP5Optimal`, `IsP5PosFeasible`, `IsP5PosOptimal`.
3. **Lemma 8 & adaptation**: `lemma2_p5_upper_bound`,
   `p5_infeasible_le_imp_neg`, `lemma2_p5_fix_neg`, and positive-side counterparts.
4. **Problem `(P6)` — mixed-sign discrepancy & repair**: counterexample to literal
   mixed-sign `(P6)` (`IsP6LiteralFeasible`, `p6_literal_mixed_sign_erratum_counterexample`) and
   equivalence with repaired `(P6)` (`IsP6Feasible`, `IsP6Optimal`,
   `theorem_p6_repaired_equivalence`).
5. **Algorithm 3 (`WIRCM`)**: `WIRCMStep`, `WIRCMTrace`, and
   `wircm_invariant_and_optimality`.

## Formalization Notes

- **Problem `(P6)` bias sign (`C2S3VM-as-warm-start.tex:121`)**: literal `(P6)` uses
  `y_i (⟪ω, x^i⟫ - b) ≥ 1 - ξ_i` alongside `+ b` on unlabeled constraints
  (`C2S3VM-as-warm-start.tex:124-132`), giving strictly larger optimal value than `(P3)` when
  `S_n ≠ ∅` (`p6_literal_mixed_sign_erratum_counterexample`). Repaired to `+ b` in
  `IsP6Feasible` (`theorem_p6_repaired_equivalence`).
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2303_12532

open Optimization

section UnlabeledSideSets

variable {ιU H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Unlabeled indices `P_u = {i ∈ [n+1, N] : ⟪ω, x^i⟫ + b > 0}`. -/
noncomputable def posUnlabeledSet [Fintype ιU] (xU : ιU → H) (w : H) (b : ℝ) : Finset ιU :=
  @Finset.filter ιU (fun i ↦ 0 < svmScore w b (xU i)) (fun _ ↦ Classical.propDecidable _)
    Finset.univ

lemma posUnlabeledSet_def [Fintype ιU] (xU : ιU → H) (w : H) (b : ℝ) :
    posUnlabeledSet xU w b = @Finset.filter ιU (fun i ↦ 0 < svmScore w b (xU i))
      (fun _ ↦ Classical.propDecidable _) Finset.univ := by unfold posUnlabeledSet; rfl

@[simp, grind =] lemma mem_posUnlabeledSet [Fintype ιU] {xU : ιU → H} {w : H} {b : ℝ} {i : ιU} :
    i ∈ posUnlabeledSet xU w b ↔ 0 < svmScore w b (xU i) := by
  unfold posUnlabeledSet; exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

/-- Unlabeled indices `N_u = {i ∈ [n+1, N] : ⟪ω, x^i⟫ + b < 0}`. -/
noncomputable def negUnlabeledSet [Fintype ιU] (xU : ιU → H) (w : H) (b : ℝ) : Finset ιU :=
  @Finset.filter ιU (fun i ↦ svmScore w b (xU i) < 0) (fun _ ↦ Classical.propDecidable _)
    Finset.univ

lemma negUnlabeledSet_def [Fintype ιU] (xU : ιU → H) (w : H) (b : ℝ) :
    negUnlabeledSet xU w b = @Finset.filter ιU (fun i ↦ svmScore w b (xU i) < 0)
      (fun _ ↦ Classical.propDecidable _) Finset.univ := by unfold negUnlabeledSet; rfl

@[simp, grind =] lemma mem_negUnlabeledSet [Fintype ιU] {xU : ιU → H} {w : H} {b : ℝ} {i : ιU} :
    i ∈ negUnlabeledSet xU w b ↔ svmScore w b (xU i) < 0 := by
  unfold negUnlabeledSet; exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

/-- `posUnlabeledSet` and `negUnlabeledSet` are disjoint for every hyperplane `(w, b)`. -/
lemma disjoint_posUnlabeledSet_negUnlabeledSet [Fintype ιU] (xU : ιU → H) (w : H) (b : ℝ) :
    Disjoint (posUnlabeledSet xU w b) (negUnlabeledSet xU w b) :=
  Finset.disjoint_left.mpr fun _ hp hn ↦ by
    linarith [mem_posUnlabeledSet.mp hp, mem_negUnlabeledSet.mp hn]

/-- Extension of `z` from `[n+1, N] \ (S_p ∪ S_n)` to `[n+1, N]`: `1` on `S_p`, `0` on `S_n`. -/
noncomputable def p5ExtendZ (S_p S_n : Finset ιU) (z : ιU → ℝ) (i : ιU) : ℝ :=
  @ite ℝ (i ∈ S_p) (Classical.propDecidable _) 1
    (@ite ℝ (i ∈ S_n) (Classical.propDecidable _) 0 (z i))

lemma p5ExtendZ_def (S_p S_n : Finset ιU) (z : ιU → ℝ) :
    p5ExtendZ S_p S_n z = fun i ↦ @ite ℝ (i ∈ S_p) (Classical.propDecidable _) 1
      (@ite ℝ (i ∈ S_n) (Classical.propDecidable _) 0 (z i)) := by unfold p5ExtendZ; rfl

@[simp, grind =] lemma p5ExtendZ_of_mem_left {S_p S_n : Finset ιU} {z : ιU → ℝ} {i : ιU}
    (hi : i ∈ S_p) : p5ExtendZ S_p S_n z i = 1 := by unfold p5ExtendZ; split_ifs; rfl

@[simp, grind =] lemma p5ExtendZ_of_mem_right {S_p S_n : Finset ιU} {z : ιU → ℝ} {i : ιU}
    (hnp : i ∉ S_p) (hi : i ∈ S_n) :
    p5ExtendZ S_p S_n z i = 0 := by unfold p5ExtendZ; split_ifs; rfl

@[simp, grind =] lemma p5ExtendZ_of_not_mem {S_p S_n : Finset ιU} {z : ιU → ℝ} {i : ιU}
    (hnp : i ∉ S_p) (hnn : i ∉ S_n) :
    p5ExtendZ S_p S_n z i = z i := by unfold p5ExtendZ; split_ifs; rfl

lemma p5ExtendZ_of_disjoint_mem_right {S_p S_n : Finset ιU} {z : ιU → ℝ} {i : ιU}
    (hdisj : Disjoint S_p S_n) (hi : i ∈ S_n) : p5ExtendZ S_p S_n z i = 0 :=
  p5ExtendZ_of_mem_right (Finset.disjoint_right.mp hdisj hi) hi

lemma isBinaryVec_p5ExtendZ [Fintype ιU] [DecidableEq ιU] {S_p S_n : Finset ιU} {z : ιU → ℝ}
    (hz : ∀ i ∈ Finset.univ \ (S_p ∪ S_n), IsBinary (z i)) :
    IsBinaryVec (p5ExtendZ S_p S_n z) := fun i ↦ by
  by_cases hp : i ∈ S_p; · simp [hp]
  · by_cases hn : i ∈ S_n; · simp [hp, hn]
    · simpa [hp, hn] using hz i (by simp [hp, hn])

lemma sum_p5ExtendZ [Fintype ιU] [DecidableEq ιU] {S_p S_n : Finset ιU}
    (hdisj : Disjoint S_p S_n) (z : ιU → ℝ) : ∑ i : ιU, p5ExtendZ S_p S_n z i =
      (S_p.card : ℝ) + ∑ i ∈ Finset.univ \ (S_p ∪ S_n), z i := by
  have hsp := Finset.sum_sdiff (Finset.subset_univ (S_p ∪ S_n)) (f := p5ExtendZ S_p S_n z)
  have hp : ∑ i ∈ S_p, p5ExtendZ S_p S_n z i = (S_p.card : ℝ) := by
    rw [Finset.sum_congr rfl fun _ hi ↦ p5ExtendZ_of_mem_left hi]; simp
  have hn : ∑ i ∈ S_n, p5ExtendZ S_p S_n z i = 0 :=
    Finset.sum_eq_zero fun _ hi ↦ p5ExtendZ_of_disjoint_mem_right hdisj hi
  have hr : ∑ i ∈ Finset.univ \ (S_p ∪ S_n), p5ExtendZ S_p S_n z i =
      ∑ i ∈ Finset.univ \ (S_p ∪ S_n), z i := Finset.sum_congr rfl fun i hi ↦ by
    have h := Finset.notMem_union.mp (Finset.mem_sdiff.mp hi).2
    exact p5ExtendZ_of_not_mem h.1 h.2
  rw [Finset.sum_union hdisj, hp, hn, add_zero, hr] at hsp; linarith

end UnlabeledSideSets

section WarmStartSubproblems

variable {ιL ιU H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Side-fixing, cardinality-balance, slack-nonnegativity, and binary constraints shared by
`(P5)`, `(P5')`, and `(P6)` for fixed sets `S_p`, `S_n` and cardinality target `τ`. -/
def IsSideFixedCore [Fintype ιU] [DecidableEq ιU] (xU : ιU → H) (S_p S_n : Finset ιU)
    (τ : ℕ) (w : H) (b : ℝ) (η : ℝ × ℝ) (z : ιU → ℝ) : Prop :=
  (∀ i ∈ S_p, 0 ≤ svmScore w b (xU i)) ∧ (∀ i ∈ S_n, svmScore w b (xU i) ≤ 0) ∧
  ((τ : ℝ) - η.1 ≤ (S_p.card : ℝ) + ∑ i ∈ Finset.univ \ (S_p ∪ S_n), z i ∧
    (S_p.card : ℝ) + ∑ i ∈ Finset.univ \ (S_p ∪ S_n), z i ≤ (τ : ℝ) + η.2) ∧
  (0 ≤ η.1 ∧ 0 ≤ η.2) ∧ (∀ i ∈ Finset.univ \ (S_p ∪ S_n), IsBinary (z i))

lemma isSideFixedCore_def [Fintype ιU] [DecidableEq ιU] (xU : ιU → H) (S_p S_n : Finset ιU)
    (τ : ℕ) (w : H) (b : ℝ) (η : ℝ × ℝ) (z : ιU → ℝ) : IsSideFixedCore xU S_p S_n τ w b η z =
      ((∀ i ∈ S_p, 0 ≤ svmScore w b (xU i)) ∧ (∀ i ∈ S_n, svmScore w b (xU i) ≤ 0) ∧
      ((τ : ℝ) - η.1 ≤ (S_p.card : ℝ) + ∑ i ∈ Finset.univ \ (S_p ∪ S_n), z i ∧
        (S_p.card : ℝ) + ∑ i ∈ Finset.univ \ (S_p ∪ S_n), z i ≤ (τ : ℝ) + η.2) ∧
      (0 ≤ η.1 ∧ 0 ≤ η.2) ∧ (∀ i ∈ Finset.univ \ (S_p ∪ S_n), IsBinary (z i))) := by
  unfold IsSideFixedCore; rfl

@[simp, grind =] lemma isSideFixedCore_iff [Fintype ιU] [DecidableEq ιU] {xU : ιU → H}
    {S_p S_n : Finset ιU} {τ : ℕ} {w : H} {b : ℝ} {η : ℝ × ℝ} {z : ιU → ℝ} :
    IsSideFixedCore xU S_p S_n τ w b η z ↔
      (∀ i ∈ S_p, 0 ≤ svmScore w b (xU i)) ∧ (∀ i ∈ S_n, svmScore w b (xU i) ≤ 0) ∧
      ((τ : ℝ) - η.1 ≤ (S_p.card : ℝ) + ∑ i ∈ Finset.univ \ (S_p ∪ S_n), z i ∧
        (S_p.card : ℝ) + ∑ i ∈ Finset.univ \ (S_p ∪ S_n), z i ≤ (τ : ℝ) + η.2) ∧
      (0 ≤ η.1 ∧ 0 ≤ η.2) ∧ (∀ i ∈ Finset.univ \ (S_p ∪ S_n), IsBinary (z i)) := by
  rw [isSideFixedCore_def]

/-- Feasibility predicate for Problem `(P5)`. -/
def IsP5Feasible [Fintype ιU] [DecidableEq ιU] (xL : ιL → H) (yL : ιL → ℝ) (xU : ιU → H)
    (S_p S_n : Finset ιU) (s : ιU) (τ : ℕ) (M : ℝ) (w : H) (b : ℝ) (ξ : ιL → ℝ)
    (η : ℝ × ℝ) (z : ιU → ℝ) : Prop :=
  IsSVMPrimalFeasible xL yL w b ξ ∧ (∀ i ∈ Finset.univ \ ({s} ∪ S_p ∪ S_n),
    svmScore w b (xU i) ≤ z i * M ∧ -(1 - z i) * M ≤ svmScore w b (xU i)) ∧
  (0 ≤ svmScore w b (xU s) ∧ svmScore w b (xU s) ≤ z s * M) ∧
  IsSideFixedCore xU S_p S_n τ w b η z

lemma isP5Feasible_def [Fintype ιU] [DecidableEq ιU] (xL : ιL → H) (yL : ιL → ℝ) (xU : ιU → H)
    (S_p S_n : Finset ιU) (s : ιU) (τ : ℕ) (M : ℝ) (w : H) (b : ℝ) (ξ : ιL → ℝ) (η : ℝ × ℝ)
    (z : ιU → ℝ) : IsP5Feasible xL yL xU S_p S_n s τ M w b ξ η z =
      (IsSVMPrimalFeasible xL yL w b ξ ∧ (∀ i ∈ Finset.univ \ ({s} ∪ S_p ∪ S_n),
        svmScore w b (xU i) ≤ z i * M ∧ -(1 - z i) * M ≤ svmScore w b (xU i)) ∧
      (0 ≤ svmScore w b (xU s) ∧ svmScore w b (xU s) ≤ z s * M) ∧
      IsSideFixedCore xU S_p S_n τ w b η z) := by unfold IsP5Feasible; rfl

@[simp, grind =] lemma isP5Feasible_iff [Fintype ιU] [DecidableEq ιU] {xL : ιL → H}
    {yL : ιL → ℝ} {xU : ιU → H} {S_p S_n : Finset ιU} {s : ιU} {τ : ℕ} {M : ℝ} {w : H} {b : ℝ}
    {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ} : IsP5Feasible xL yL xU S_p S_n s τ M w b ξ η z ↔
      IsSVMPrimalFeasible xL yL w b ξ ∧ (∀ i ∈ Finset.univ \ ({s} ∪ S_p ∪ S_n),
        svmScore w b (xU i) ≤ z i * M ∧ -(1 - z i) * M ≤ svmScore w b (xU i)) ∧
      (0 ≤ svmScore w b (xU s) ∧ svmScore w b (xU s) ≤ z s * M) ∧
      IsSideFixedCore xU S_p S_n τ w b η z := by rw [isP5Feasible_def]

/-- Global optimality predicate for Problem `(P5)`. -/
def IsP5Optimal [Fintype ιL] [Fintype ιU] [DecidableEq ιU] (xL : ιL → H) (yL : ιL → ℝ)
    (xU : ιU → H) (S_p S_n : Finset ιU) (s : ιU) (C₁ C₂ : ℝ) (τ : ℕ) (M : ℝ) (w : H) (b : ℝ)
    (ξ : ιL → ℝ) (η : ℝ × ℝ) (z : ιU → ℝ) : Prop :=
  IsP5Feasible xL yL xU S_p S_n s τ M w b ξ η z ∧ ∀ w' b' ξ' η' z',
    IsP5Feasible xL yL xU S_p S_n s τ M w' b' ξ' η' z' →
    cs3vmObj C₁ C₂ w ξ η ≤ cs3vmObj C₁ C₂ w' ξ' η'

lemma isP5Optimal_def [Fintype ιL] [Fintype ιU] [DecidableEq ιU] (xL : ιL → H) (yL : ιL → ℝ)
    (xU : ιU → H) (S_p S_n : Finset ιU) (s : ιU) (C₁ C₂ : ℝ) (τ : ℕ) (M : ℝ) (w : H) (b : ℝ)
    (ξ : ιL → ℝ) (η : ℝ × ℝ) (z : ιU → ℝ) :
    IsP5Optimal xL yL xU S_p S_n s C₁ C₂ τ M w b ξ η z =
      (IsP5Feasible xL yL xU S_p S_n s τ M w b ξ η z ∧ ∀ w' b' ξ' η' z',
        IsP5Feasible xL yL xU S_p S_n s τ M w' b' ξ' η' z' →
        cs3vmObj C₁ C₂ w ξ η ≤ cs3vmObj C₁ C₂ w' ξ' η') := by unfold IsP5Optimal; rfl

@[simp, grind =] lemma isP5Optimal_iff [Fintype ιL] [Fintype ιU] [DecidableEq ιU] {xL : ιL → H}
    {yL : ιL → ℝ} {xU : ιU → H} {S_p S_n : Finset ιU} {s : ιU} {C₁ C₂ : ℝ} {τ : ℕ} {M : ℝ}
    {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ} :
    IsP5Optimal xL yL xU S_p S_n s C₁ C₂ τ M w b ξ η z ↔
      IsP5Feasible xL yL xU S_p S_n s τ M w b ξ η z ∧ ∀ w' b' ξ' η' z',
        IsP5Feasible xL yL xU S_p S_n s τ M w' b' ξ' η' z' →
        cs3vmObj C₁ C₂ w ξ η ≤ cs3vmObj C₁ C₂ w' ξ' η' := by rw [isP5Optimal_def]

/-- Feasibility predicate for the positive-side adapted Problem `(P5')`. -/
def IsP5PosFeasible [Fintype ιU] [DecidableEq ιU] (xL : ιL → H) (yL : ιL → ℝ) (xU : ιU → H)
    (S_p S_n : Finset ιU) (s : ιU) (τ : ℕ) (M : ℝ) (w : H) (b : ℝ) (ξ : ιL → ℝ)
    (η : ℝ × ℝ) (z : ιU → ℝ) : Prop :=
  IsSVMPrimalFeasible xL yL w b ξ ∧ (∀ i ∈ Finset.univ \ ({s} ∪ S_p ∪ S_n),
    svmScore w b (xU i) ≤ z i * M ∧ -(1 - z i) * M ≤ svmScore w b (xU i)) ∧
  (-(1 - z s) * M ≤ svmScore w b (xU s) ∧ svmScore w b (xU s) ≤ 0) ∧
  IsSideFixedCore xU S_p S_n τ w b η z

lemma isP5PosFeasible_def [Fintype ιU] [DecidableEq ιU] (xL : ιL → H) (yL : ιL → ℝ)
    (xU : ιU → H) (S_p S_n : Finset ιU) (s : ιU) (τ : ℕ) (M : ℝ) (w : H) (b : ℝ) (ξ : ιL → ℝ)
    (η : ℝ × ℝ) (z : ιU → ℝ) : IsP5PosFeasible xL yL xU S_p S_n s τ M w b ξ η z =
      (IsSVMPrimalFeasible xL yL w b ξ ∧ (∀ i ∈ Finset.univ \ ({s} ∪ S_p ∪ S_n),
        svmScore w b (xU i) ≤ z i * M ∧ -(1 - z i) * M ≤ svmScore w b (xU i)) ∧
      (-(1 - z s) * M ≤ svmScore w b (xU s) ∧ svmScore w b (xU s) ≤ 0) ∧
      IsSideFixedCore xU S_p S_n τ w b η z) := by unfold IsP5PosFeasible; rfl

@[simp, grind =] lemma isP5PosFeasible_iff [Fintype ιU] [DecidableEq ιU] {xL : ιL → H}
    {yL : ιL → ℝ} {xU : ιU → H} {S_p S_n : Finset ιU} {s : ιU} {τ : ℕ} {M : ℝ} {w : H} {b : ℝ}
    {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ} :
    IsP5PosFeasible xL yL xU S_p S_n s τ M w b ξ η z ↔
      IsSVMPrimalFeasible xL yL w b ξ ∧ (∀ i ∈ Finset.univ \ ({s} ∪ S_p ∪ S_n),
        svmScore w b (xU i) ≤ z i * M ∧ -(1 - z i) * M ≤ svmScore w b (xU i)) ∧
      (-(1 - z s) * M ≤ svmScore w b (xU s) ∧ svmScore w b (xU s) ≤ 0) ∧
      IsSideFixedCore xU S_p S_n τ w b η z := by rw [isP5PosFeasible_def]

/-- Global optimality predicate for Problem `(P5')`. -/
def IsP5PosOptimal [Fintype ιL] [Fintype ιU] [DecidableEq ιU] (xL : ιL → H) (yL : ιL → ℝ)
    (xU : ιU → H) (S_p S_n : Finset ιU) (s : ιU) (C₁ C₂ : ℝ) (τ : ℕ) (M : ℝ) (w : H) (b : ℝ)
    (ξ : ιL → ℝ) (η : ℝ × ℝ) (z : ιU → ℝ) : Prop :=
  IsP5PosFeasible xL yL xU S_p S_n s τ M w b ξ η z ∧ ∀ w' b' ξ' η' z',
    IsP5PosFeasible xL yL xU S_p S_n s τ M w' b' ξ' η' z' →
    cs3vmObj C₁ C₂ w ξ η ≤ cs3vmObj C₁ C₂ w' ξ' η'

lemma isP5PosOptimal_def [Fintype ιL] [Fintype ιU] [DecidableEq ιU] (xL : ιL → H) (yL : ιL → ℝ)
    (xU : ιU → H) (S_p S_n : Finset ιU) (s : ιU) (C₁ C₂ : ℝ) (τ : ℕ) (M : ℝ) (w : H) (b : ℝ)
    (ξ : ιL → ℝ) (η : ℝ × ℝ) (z : ιU → ℝ) :
    IsP5PosOptimal xL yL xU S_p S_n s C₁ C₂ τ M w b ξ η z =
      (IsP5PosFeasible xL yL xU S_p S_n s τ M w b ξ η z ∧ ∀ w' b' ξ' η' z',
        IsP5PosFeasible xL yL xU S_p S_n s τ M w' b' ξ' η' z' →
        cs3vmObj C₁ C₂ w ξ η ≤ cs3vmObj C₁ C₂ w' ξ' η') := by unfold IsP5PosOptimal; rfl

@[simp, grind =] lemma isP5PosOptimal_iff [Fintype ιL] [Fintype ιU] [DecidableEq ιU]
    {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {S_p S_n : Finset ιU} {s : ιU} {C₁ C₂ : ℝ} {τ : ℕ}
    {M : ℝ} {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ} :
    IsP5PosOptimal xL yL xU S_p S_n s C₁ C₂ τ M w b ξ η z ↔
      IsP5PosFeasible xL yL xU S_p S_n s τ M w b ξ η z ∧ ∀ w' b' ξ' η' z',
        IsP5PosFeasible xL yL xU S_p S_n s τ M w' b' ξ' η' z' →
        cs3vmObj C₁ C₂ w ξ η ≤ cs3vmObj C₁ C₂ w' ξ' η' := by rw [isP5PosOptimal_def]

private lemma abs_svmScore_le_bigMBound [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    {xL : ιL → H} {xU : ιU → H} {f : ℝ} {w : H} {b : ℝ} {x : H}
    (hw : ‖w‖ ≤ Real.sqrt (2 * f)) (hb : |b| ≤ ‖w‖ * dataMaxNorm xL xU + 1)
    (hx : ‖x‖ ≤ dataMaxNorm xL xU) : |svmScore w b x| ≤ bigMBound xL xU f := by
  rw [svmScore_apply, bigMBound_def]
  linarith [(abs_real_inner_le_norm w x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg w)),
    abs_add_le ⟪w, x⟫_ℝ b, mul_le_mul_of_nonneg_right hw (dataMaxNorm_nonneg xL xU)]

private lemma isBinary_eq_one_of_pos_le_mul {z s M : ℝ} (hz : IsBinary z) (hs : 0 < s)
    (hup : s ≤ z * M) : z = 1 := by rcases hz with rfl | rfl <;> [linarith [zero_mul M]; rfl]

private lemma isBinary_eq_zero_of_neg_le_neg {z s M : ℝ} (hz : IsBinary z)
    (hlo : -(1 - z) * M ≤ s) (hs : s < 0) : z = 0 := by
  rcases hz with rfl | rfl <;> [rfl; linarith]

private lemma mem_sdiff_insert_of_ne [Fintype ιU] [DecidableEq ιU] {S_p S_n : Finset ιU}
    {s i : ιU} (hi : i ∈ Finset.univ \ (S_p ∪ S_n)) (his : i ≠ s) :
    i ∈ Finset.univ \ ({s} ∪ S_p ∪ S_n) := by
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
    true_and, not_or] at hi ⊢; exact ⟨⟨his, hi.1⟩, hi.2⟩

private lemma clamp_pos_bias_primal [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hy : ∀ i, yL i = 1 ∨ yL i = -1) {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ}
    (hprim : IsSVMPrimalFeasible xL yL w b ξ) (hb : ‖w‖ * dataMaxNorm xL xU + 1 < b) :
    let b' : ℝ := ‖w‖ * dataMaxNorm xL xU + 1
    let ξ' : ιL → ℝ := fun i ↦ if yL i = 1 then ξ i else 1 + svmScore w b' (xL i)
    (∀ x : H, ‖x‖ ≤ dataMaxNorm xL xU → 1 ≤ svmScore w b' x ∧ 1 < svmScore w b x) ∧
    IsSVMPrimalFeasible xL yL w b' ξ' ∧ cs3vmObj C₁ C₂ w ξ' η ≤ cs3vmObj C₁ C₂ w ξ η ∧
    (0 < C₁ → (∃ i, yL i = -1) → cs3vmObj C₁ C₂ w ξ' η < cs3vmObj C₁ C₂ w ξ η) := by
  classical
  intro b' ξ'
  have hsc (x : H) (hx : ‖x‖ ≤ dataMaxNorm xL xU) :
      1 ≤ svmScore w b' x ∧ 1 < svmScore w b x := by
    rw [svmScore_apply, svmScore_apply]
    have := real_inner_le_norm (-w) x; rw [inner_neg_left, norm_neg] at this
    have := mul_le_mul_of_nonneg_left hx (norm_nonneg w)
    exact ⟨by dsimp [b']; linarith, by linarith⟩
  have hξ' : IsSVMPrimalFeasible xL yL w b' ξ' := fun i ↦ by
    have := (hsc (xL i) (norm_left_le_dataMaxNorm xL xU i)).1
    rcases hy i with hi | hi <;> simp only [ξ', hi, (by norm_num : (-1 : ℝ) ≠ 1), ↓reduceIte]
    · exact ⟨(hprim i).1, by linarith [(hprim i).1]⟩
    · exact ⟨by linarith, by linarith⟩
  have hneg {i : ιL} (hi : yL i = -1) : ξ' i < ξ i := by
    have hp := (hprim i).2; rw [hi, neg_one_mul, svmScore_apply] at hp
    simp only [ξ', hi, (by norm_num : (-1 : ℝ) ≠ 1), ↓reduceIte, svmScore_apply, b']; linarith
  have hle (i : ιL) : ξ' i ≤ ξ i := (hy i).elim (fun h ↦ by simp [ξ', h]) (fun h ↦ (hneg h).le)
  refine ⟨hsc, hξ', ?_, fun _ ⟨i₀, hi₀⟩ ↦ ?_⟩ <;> rw [cs3vmObj_apply, cs3vmObj_apply]
  · nlinarith [Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hle i]
  · nlinarith [Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hneg hi₀⟩]

private lemma clamp_neg_bias_primal [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hy : ∀ i, yL i = 1 ∨ yL i = -1) {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ}
    (hprim : IsSVMPrimalFeasible xL yL w b ξ) (hb : ‖w‖ * dataMaxNorm xL xU + 1 < -b) :
    let b' : ℝ := -(‖w‖ * dataMaxNorm xL xU + 1)
    let ξ' : ιL → ℝ := fun i ↦ if yL i = -1 then ξ i else 1 - svmScore w b' (xL i)
    (∀ x : H, ‖x‖ ≤ dataMaxNorm xL xU → svmScore w b' x ≤ -1 ∧ svmScore w b x < -1) ∧
    IsSVMPrimalFeasible xL yL w b' ξ' ∧ cs3vmObj C₁ C₂ w ξ' η ≤ cs3vmObj C₁ C₂ w ξ η ∧
    (0 < C₁ → (∃ i, yL i = 1) → cs3vmObj C₁ C₂ w ξ' η < cs3vmObj C₁ C₂ w ξ η) := by
  classical
  intro b' ξ'
  have hy' (i) : (-yL) i = 1 ∨ (-yL) i = -1 :=
    (hy i).elim (fun h ↦ Or.inr (by simp [h])) (fun h ↦ Or.inl (by simp [h]))
  have hprim' : IsSVMPrimalFeasible xL (-yL) (-w) (-b) ξ := fun i ↦ ⟨(hprim i).1, by
    have h2 := (hprim i).2; rw [svmScore_apply] at h2
    simp only [Pi.neg_apply, svmScore_apply, inner_neg_left]; linarith⟩
  obtain ⟨hsc, hfeas, hle, hlt⟩ := clamp_pos_bias_primal (C₁ := C₁) (C₂ := C₂) (η := η)
    hC₁ hy' hprim' (by rw [norm_neg]; exact hb)
  have hξ_eq : (fun i ↦ if (-yL) i = 1 then ξ i
      else 1 + svmScore (-w) (‖-w‖ * dataMaxNorm xL xU + 1) (xL i)) = ξ' := by
    ext i; simp only [ξ', b', Pi.neg_apply, neg_eq_iff_eq_neg, norm_neg, svmScore_apply,
      inner_neg_left]; split_ifs <;> linarith
  have hobj (ζ : ιL → ℝ) : cs3vmObj C₁ C₂ (-w) ζ η = cs3vmObj C₁ C₂ w ζ η := by
    simp [cs3vmObj_apply, norm_neg]
  rw [hξ_eq] at hfeas hle hlt; rw [hobj, hobj] at hle hlt
  refine ⟨fun x hx ↦ ?_, fun i ↦ ⟨(hfeas i).1, ?_⟩, hle,
    fun hC ⟨i₀, hi₀⟩ ↦ hlt hC ⟨i₀, by simp [hi₀]⟩⟩
  · have h1 := hsc x hx; simp only [b', svmScore_apply, inner_neg_left, norm_neg] at h1 ⊢
    exact ⟨by linarith, by linarith⟩
  · have h2 := (hfeas i).2
    simp only [b', Pi.neg_apply, svmScore_apply, inner_neg_left, norm_neg] at h2 ⊢; linarith

private lemma isSideFixedCore_clamp_pos [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    [DecidableEq ιU] {xL : ιL → H} {xU : ιU → H} {S_p S_n : Finset ιU} {τ : ℕ} {w : H}
    {b b' : ℝ} {η : ℝ × ℝ} {z : ιU → ℝ} (hc : IsSideFixedCore xU S_p S_n τ w b η z)
    (hsc : ∀ x : H, ‖x‖ ≤ dataMaxNorm xL xU → 1 ≤ svmScore w b' x ∧ 1 < svmScore w b x) :
    IsSideFixedCore xU S_p S_n τ w b' η z := by
  rw [isSideFixedCore_iff] at hc ⊢
  exact ⟨fun i _ ↦ zero_le_one.trans (hsc (xU i) (norm_right_le_dataMaxNorm xL xU i)).1,
    fun i hi ↦ by linarith [(hsc (xU i) (norm_right_le_dataMaxNorm xL xU i)).2, hc.2.1 i hi],
    hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩

private lemma isSideFixedCore_clamp_neg [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    [DecidableEq ιU] {xL : ιL → H} {xU : ιU → H} {S_p S_n : Finset ιU} {τ : ℕ} {w : H}
    {b b' : ℝ} {η : ℝ × ℝ} {z : ιU → ℝ} (hc : IsSideFixedCore xU S_p S_n τ w b η z)
    (hsc : ∀ x : H, ‖x‖ ≤ dataMaxNorm xL xU → svmScore w b' x ≤ -1 ∧ svmScore w b x < -1) :
    IsSideFixedCore xU S_p S_n τ w b' η z := by
  rw [isSideFixedCore_iff] at hc ⊢
  exact ⟨fun i hi ↦ by linarith [(hsc (xU i) (norm_right_le_dataMaxNorm xL xU i)).2, hc.1 i hi],
    fun i _ ↦ (hsc (xU i) (norm_right_le_dataMaxNorm xL xU i)).1.trans (by norm_num),
    hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩

private lemma isCS3VMFeasible_of_core_of_abs_score_le [Fintype ιU] [DecidableEq ιU]
    {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {S_p S_n : Finset ιU}
    (hdisj : Disjoint S_p S_n) {τ : ℕ} {M : ℝ} {w : H} {b : ℝ} {ξ : ιL → ℝ}
    {η : ℝ × ℝ} {z : ιU → ℝ} (hprim : IsSVMPrimalFeasible xL yL w b ξ)
    (hU : ∀ i ∈ Finset.univ \ (S_p ∪ S_n),
      svmScore w b (xU i) ≤ z i * M ∧ -(1 - z i) * M ≤ svmScore w b (xU i))
    (hcore : IsSideFixedCore xU S_p S_n τ w b η z)
    (hscore_M : ∀ j : ιU, |svmScore w b (xU j)| ≤ M) :
    IsCS3VMFeasible xL yL xU τ M w b ξ η (p5ExtendZ S_p S_n z) := by
  rw [isSideFixedCore_iff] at hcore; rw [isCS3VMFeasible_iff]
  refine ⟨hprim, fun j ↦ ?_, fun j ↦ ?_, by rw [sum_p5ExtendZ hdisj z]; exact hcore.2.2.1,
    hcore.2.2.2.1, isBinaryVec_p5ExtendZ hcore.2.2.2.2⟩
    <;> have hj := abs_le.mp (hscore_M j) <;> by_cases hp : j ∈ S_p
  · rw [p5ExtendZ_of_mem_left hp, one_mul]; exact hj.2
  · by_cases hn : j ∈ S_n
    · rw [p5ExtendZ_of_mem_right hp hn, zero_mul]; exact hcore.2.1 j hn
    · rw [p5ExtendZ_of_not_mem hp hn]; exact (hU j (by simp [hp, hn])).1
  · rw [p5ExtendZ_of_mem_left hp, sub_self, neg_zero, zero_mul]; exact hcore.1 j hp
  · by_cases hn : j ∈ S_n
    · rw [p5ExtendZ_of_mem_right hp hn, sub_zero, neg_one_mul]; exact hj.1
    · rw [p5ExtendZ_of_not_mem hp hn]; exact (hU j (by simp [hp, hn])).2

private lemma clamp_core_to_cs3vmFeasible [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    [DecidableEq ιU] {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hy : ∀ i, yL i = 1 ∨ yL i = -1)
    {S_p S_n : Finset ιU} (hdisj : Disjoint S_p S_n) {τ : ℕ} {M f : ℝ}
    (hM : bigMBound xL xU f ≤ M) {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ}
    (hprim : IsSVMPrimalFeasible xL yL w b ξ) (hU : ∀ i ∈ Finset.univ \ (S_p ∪ S_n),
      svmScore w b (xU i) ≤ z i * M ∧ -(1 - z i) * M ≤ svmScore w b (xU i))
    (hcore : IsSideFixedCore xU S_p S_n τ w b η z) (hobj : cs3vmObj C₁ C₂ w ξ η ≤ f) :
    ∃ b' ξ', IsCS3VMFeasible xL yL xU τ M w b' ξ' η (p5ExtendZ S_p S_n z) ∧
      cs3vmObj C₁ C₂ w ξ' η ≤ cs3vmObj C₁ C₂ w ξ η := by
  have hc := isSideFixedCore_iff.mp hcore
  have hw := norm_le_sqrt_of_cs3vmObj_le hC₁ hC₂ (fun i ↦ (hprim i).1) hc.2.2.2.1 hobj
  have hnn : 0 ≤ ‖w‖ * dataMaxNorm xL xU + 1 :=
    add_nonneg (mul_nonneg (norm_nonneg w) (dataMaxNorm_nonneg xL xU)) zero_le_one
  by_cases hb_le : b ≤ ‖w‖ * dataMaxNorm xL xU + 1
  · by_cases hnb_le : -b ≤ ‖w‖ * dataMaxNorm xL xU + 1
    · exact ⟨b, ξ, isCS3VMFeasible_of_core_of_abs_score_le hdisj hprim hU hcore
        (fun j ↦ (abs_svmScore_le_bigMBound hw (abs_le.mpr ⟨by linarith, hb_le⟩)
          (norm_right_le_dataMaxNorm xL xU j)).trans hM), le_rfl⟩
    · obtain ⟨hsc, hξ', hobj_le, _⟩ := clamp_neg_bias_primal (C₁ := C₁) (C₂ := C₂) (η := η) hC₁
        hy hprim (lt_of_not_ge hnb_le)
      have hM' (j : ιU) : |svmScore w (-(‖w‖ * dataMaxNorm xL xU + 1)) (xU j)| ≤ M :=
        (abs_svmScore_le_bigMBound hw (by rw [abs_neg, abs_of_nonneg hnn])
          (norm_right_le_dataMaxNorm xL xU j)).trans hM
      refine ⟨_, _, isCS3VMFeasible_of_core_of_abs_score_le hdisj hξ' (fun i hi ↦ ?_)
        (isSideFixedCore_clamp_neg hcore hsc) hM', hobj_le⟩
      have hsi := hsc (xU i) (norm_right_le_dataMaxNorm xL xU i)
      rw [isBinary_eq_zero_of_neg_le_neg (hc.2.2.2.2 i hi) (hU i hi).2 (by linarith),
        zero_mul, sub_zero]
      exact ⟨hsi.1.trans (by norm_num), by linarith [(abs_le.mp (hM' i)).1]⟩
  · obtain ⟨hsc, hξ', hobj_le, _⟩ := clamp_pos_bias_primal (C₁ := C₁) (C₂ := C₂) (η := η) hC₁ hy
      hprim (lt_of_not_ge hb_le)
    have hM' (j : ιU) : |svmScore w (‖w‖ * dataMaxNorm xL xU + 1) (xU j)| ≤ M :=
      (abs_svmScore_le_bigMBound hw (abs_of_nonneg hnn).le
        (norm_right_le_dataMaxNorm xL xU j)).trans hM
    refine ⟨_, _, isCS3VMFeasible_of_core_of_abs_score_le hdisj hξ' (fun i hi ↦ ?_)
      (isSideFixedCore_clamp_pos hcore hsc) hM', hobj_le⟩
    have hsi := hsc (xU i) (norm_right_le_dataMaxNorm xL xU i)
    rw [isBinary_eq_one_of_pos_le_mul (hc.2.2.2.2 i hi) (by linarith) (hU i hi).1,
      one_mul, sub_self, neg_zero, zero_mul]
    exact ⟨(abs_le.mp (hM' i)).2, zero_le_one.trans hsi.1⟩

private lemma isP5Feasible_unlabeled_core [Fintype ιU] [DecidableEq ιU] {xL : ιL → H}
    {yL : ιL → ℝ} {xU : ιU → H} {S_p S_n : Finset ιU} {s : ιU} {τ : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ}
    (h : IsP5Feasible xL yL xU S_p S_n s τ M w b ξ η z) : ∀ i ∈ Finset.univ \ (S_p ∪ S_n),
      svmScore w b (xU i) ≤ z i * M ∧ -(1 - z i) * M ≤ svmScore w b (xU i) := fun i hi ↦ by
  rw [isP5Feasible_iff] at h
  by_cases his : i = s
  · subst his; refine ⟨h.2.2.1.2, ?_⟩
    rcases (isSideFixedCore_iff.mp h.2.2.2).2.2.2.2 i hi with hz | hz <;>
      [rw [hz]; rw [hz, sub_self, neg_zero, zero_mul]] <;> linarith [h.2.2.1.1, hM]
  · exact h.2.1 i (mem_sdiff_insert_of_ne hi his)

private lemma isP5PosFeasible_unlabeled_core [Fintype ιU] [DecidableEq ιU] {xL : ιL → H}
    {yL : ιL → ℝ} {xU : ιU → H} {S_p S_n : Finset ιU} {s : ιU} {τ : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ}
    (h : IsP5PosFeasible xL yL xU S_p S_n s τ M w b ξ η z) : ∀ i ∈ Finset.univ \ (S_p ∪ S_n),
      svmScore w b (xU i) ≤ z i * M ∧ -(1 - z i) * M ≤ svmScore w b (xU i) := fun i hi ↦ by
  rw [isP5PosFeasible_iff] at h
  by_cases his : i = s
  · subst his; refine ⟨?_, h.2.2.1.1⟩
    rcases (isSideFixedCore_iff.mp h.2.2.2).2.2.2.2 i hi with hz | hz <;>
      [rw [hz, zero_mul]; rw [hz, one_mul]] <;> linarith [h.2.2.1.2, hM]
  · exact h.2.1 i (mem_sdiff_insert_of_ne hi his)

private lemma cs3vmFeasible_card_eq_of_subsets [Fintype ιU] [DecidableEq ιU]
    {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {S_p S_n : Finset ιU} {τ : ℕ} {M : ℝ}
    {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ}
    (hfeas : IsCS3VMFeasible xL yL xU τ M w b ξ η z)
    (hSp : S_p ⊆ posUnlabeledSet xU w b) (hSn : S_n ⊆ negUnlabeledSet xU w b) :
    (S_p.card : ℝ) + ∑ i ∈ Finset.univ \ (S_p ∪ S_n), z i = ∑ i : ιU, z i := by
  rw [← sum_p5ExtendZ ((disjoint_posUnlabeledSet_negUnlabeledSet xU w b).mono hSp hSn) z]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hp : i ∈ S_p
  · exact (p5ExtendZ_of_mem_left hp).trans
      (hfeas.z_eq_one_of_score_pos (mem_posUnlabeledSet.mp (hSp hp))).symm
  · by_cases hn : i ∈ S_n
    · exact (p5ExtendZ_of_mem_right hp hn).trans
        (hfeas.z_eq_zero_of_score_neg (mem_negUnlabeledSet.mp (hSn hn))).symm
    · exact p5ExtendZ_of_not_mem hp hn

private lemma cs3vmFeasible_core_of_subsets [Fintype ιU] [DecidableEq ιU] {xL : ιL → H}
    {yL : ιL → ℝ} {xU : ιU → H} {S_p S_n : Finset ιU} {τ : ℕ} {M : ℝ} {w : H} {b : ℝ}
    {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ} (hfeas : IsCS3VMFeasible xL yL xU τ M w b ξ η z)
    (hSp : S_p ⊆ posUnlabeledSet xU w b) (hSn : S_n ⊆ negUnlabeledSet xU w b) :
    IsSideFixedCore xU S_p S_n τ w b η z := by
  have hsum := cs3vmFeasible_card_eq_of_subsets hfeas hSp hSn; rw [isCS3VMFeasible_iff] at hfeas
  exact isSideFixedCore_iff.mpr ⟨fun i hi ↦ (mem_posUnlabeledSet.mp (hSp hi)).le,
    fun i hi ↦ (mem_negUnlabeledSet.mp (hSn hi)).le, by rw [hsum]; exact hfeas.2.2.2.1,
    hfeas.2.2.2.2.1, fun i _ ↦ hfeas.2.2.2.2.2 i⟩

/-- Clamping bias `b` turns any `(P5)`-feasible point of objective `≤ f` into a `(P3)`-feasible
point at any `M ≥ bigMBound f` without increasing the objective. -/
theorem exists_cs3vmFeasible_of_isP5Feasible_le [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    [DecidableEq ιU] {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hy : ∀ i, yL i = 1 ∨ yL i = -1) {S_p S_n : Finset ιU}
    (hdisj : Disjoint S_p S_n) {s : ιU} {τ : ℕ} {M f : ℝ} (hM : bigMBound xL xU f ≤ M)
    {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ}
    (hfeas : IsP5Feasible xL yL xU S_p S_n s τ M w b ξ η z) (hobj : cs3vmObj C₁ C₂ w ξ η ≤ f) :
    ∃ b' ξ', IsCS3VMFeasible xL yL xU τ M w b' ξ' η (p5ExtendZ S_p S_n z) ∧
      cs3vmObj C₁ C₂ w ξ' η ≤ cs3vmObj C₁ C₂ w ξ η :=
  clamp_core_to_cs3vmFeasible hC₁ hC₂ hy hdisj hM (isP5Feasible_iff.mp hfeas).1
    (isP5Feasible_unlabeled_core ((zero_le_one.trans (one_le_bigMBound xL xU f)).trans hM) hfeas)
    (isP5Feasible_iff.mp hfeas).2.2.2 hobj

/-- **Lemma 8 part (a)**: for `M = bigMBound xL xU fBar`, every `(P5)`-feasible
point has objective at least `f*`. -/
theorem lemma2_p5_upper_bound [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)] [DecidableEq ιU]
    {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hy : ∀ i, yL i = 1 ∨ yL i = -1) {S_p S_n : Finset ιU} {s : ιU} {τ : ℕ} {fBar : ℝ}
    {wBar : H} {bBar : ℝ} {ξBar : ιL → ℝ} {ηBar : ℝ × ℝ} {zBar : ιU → ℝ}
    (hbar : IsCS3VMFeasible xL yL xU τ (bigMBound xL xU fBar) wBar bBar ξBar ηBar zBar)
    (hfbar : cs3vmObj C₁ C₂ wBar ξBar ηBar ≤ fBar) {wStar : H} {bStar : ℝ} {ξStar : ιL → ℝ}
    {ηStar : ℝ × ℝ} {zStar : ιU → ℝ}
    (hopt : IsCS3VMOptimal xL yL xU C₁ C₂ τ (bigMBound xL xU fBar) wStar bStar ξStar ηStar zStar)
    (hSp : S_p ⊆ posUnlabeledSet xU wStar bStar) (hSn : S_n ⊆ negUnlabeledSet xU wStar bStar)
    {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ}
    (hfeas : IsP5Feasible xL yL xU S_p S_n s τ (bigMBound xL xU fBar) w b ξ η z) :
    cs3vmObj C₁ C₂ wStar ξStar ηStar ≤ cs3vmObj C₁ C₂ w ξ η := by
  rw [isCS3VMOptimal_iff] at hopt
  by_cases hgt : fBar < cs3vmObj C₁ C₂ w ξ η
  · exact (hopt.2 wBar bBar ξBar ηBar zBar hbar).trans (hfbar.trans hgt.le)
  · obtain ⟨_, _, hfeas', hobj'⟩ := exists_cs3vmFeasible_of_isP5Feasible_le hC₁ hC₂ hy
      ((disjoint_posUnlabeledSet_negUnlabeledSet _ _ _).mono hSp hSn) le_rfl hfeas
      (le_of_not_gt hgt)
    exact (hopt.2 w _ _ η (p5ExtendZ S_p S_n z) hfeas').trans hobj'

/-- If no `(P5)`-feasible point has objective `≤ fBar` and `f* ≤ fBar`, then `s ∈ N_u`. -/
theorem p5_infeasible_le_imp_neg [Fintype ιL] [Fintype ιU] [DecidableEq ιU] {xL : ιL → H}
    {yL : ιL → ℝ} {xU : ιU → H} {S_p S_n : Finset ιU} {s : ιU} {C₁ C₂ : ℝ} {τ : ℕ}
    {M fBar : ℝ} {wStar : H} {bStar : ℝ} {ξStar : ιL → ℝ} {ηStar : ℝ × ℝ} {zStar : ιU → ℝ}
    (hfeasStar : IsCS3VMFeasible xL yL xU τ M wStar bStar ξStar ηStar zStar)
    (hfStar : cs3vmObj C₁ C₂ wStar ξStar ηStar ≤ fBar)
    (hSp : S_p ⊆ posUnlabeledSet xU wStar bStar) (hSn : S_n ⊆ negUnlabeledSet xU wStar bStar)
    (hno : ¬ ∃ w b ξ η z, IsP5Feasible xL yL xU S_p S_n s τ M w b ξ η z ∧
      cs3vmObj C₁ C₂ w ξ η ≤ fBar) : s ∈ negUnlabeledSet xU wStar bStar := by
  by_contra hnot
  have hc := cs3vmFeasible_core_of_subsets hfeasStar hSp hSn
  rw [isCS3VMFeasible_iff] at hfeasStar
  exact hno ⟨wStar, bStar, ξStar, ηStar, zStar, isP5Feasible_iff.mpr ⟨hfeasStar.1,
    fun i _ ↦ ⟨hfeasStar.2.1 i, hfeasStar.2.2.1 i⟩,
    ⟨le_of_not_gt (mem_negUnlabeledSet.not.mp hnot), hfeasStar.2.1 s⟩, hc⟩, hfStar⟩

/-- **Lemma 8 part (b)**: if `f* ≤ fBar` and the optimal value `fTilde` of
`(P5)` satisfies `fBar < fTilde`, then `s ∈ negUnlabeledSet xU w* b*`. -/
theorem lemma2_p5_fix_neg [Fintype ιL] [Fintype ιU] [DecidableEq ιU] {xL : ιL → H} {yL : ιL → ℝ}
    {xU : ιU → H} {S_p S_n : Finset ιU} {s : ιU} {C₁ C₂ : ℝ} {τ : ℕ} {M fBar : ℝ} {wStar : H}
    {bStar : ℝ} {ξStar : ιL → ℝ} {ηStar : ℝ × ℝ} {zStar : ιU → ℝ}
    (hopt : IsCS3VMOptimal xL yL xU C₁ C₂ τ M wStar bStar ξStar ηStar zStar)
    (hfStar : cs3vmObj C₁ C₂ wStar ξStar ηStar ≤ fBar)
    (hSp : S_p ⊆ posUnlabeledSet xU wStar bStar) (hSn : S_n ⊆ negUnlabeledSet xU wStar bStar)
    {wTilde : H} {bTilde : ℝ} {ξTilde : ιL → ℝ} {ηTilde : ℝ × ℝ} {zTilde : ιU → ℝ}
    (hp5opt : IsP5Optimal xL yL xU S_p S_n s C₁ C₂ τ M wTilde bTilde ξTilde ηTilde zTilde)
    (hfTilde : fBar < cs3vmObj C₁ C₂ wTilde ξTilde ηTilde) :
    s ∈ negUnlabeledSet xU wStar bStar := by
  rw [isCS3VMOptimal_iff] at hopt; rw [isP5Optimal_iff] at hp5opt
  exact p5_infeasible_le_imp_neg hopt.1 hfStar hSp hSn fun ⟨w, b, ξ, η, z, hf, hle⟩ ↦
    not_le_of_gt hfTilde ((hp5opt.2 w b ξ η z hf).trans hle)

/-- Symmetric bias-clamping reduction for `(P5')`. -/
theorem exists_cs3vmFeasible_of_isP5PosFeasible_le [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    [DecidableEq ιU] {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hy : ∀ i, yL i = 1 ∨ yL i = -1) {S_p S_n : Finset ιU}
    (hdisj : Disjoint S_p S_n) {s : ιU} {τ : ℕ} {M f : ℝ} (hM : bigMBound xL xU f ≤ M)
    {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ}
    (hfeas : IsP5PosFeasible xL yL xU S_p S_n s τ M w b ξ η z) (hobj : cs3vmObj C₁ C₂ w ξ η ≤ f) :
    ∃ b' ξ', IsCS3VMFeasible xL yL xU τ M w b' ξ' η (p5ExtendZ S_p S_n z) ∧
      cs3vmObj C₁ C₂ w ξ' η ≤ cs3vmObj C₁ C₂ w ξ η :=
  clamp_core_to_cs3vmFeasible hC₁ hC₂ hy hdisj hM (isP5PosFeasible_iff.mp hfeas).1
    (isP5PosFeasible_unlabeled_core ((zero_le_one.trans (one_le_bigMBound xL xU f)).trans hM)
      hfeas) (isP5PosFeasible_iff.mp hfeas).2.2.2 hobj

/-- Positive-side adaptation of Lemma 8 part (a). -/
theorem lemma2_p5Pos_upper_bound [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)] [DecidableEq ιU]
    {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hy : ∀ i, yL i = 1 ∨ yL i = -1) {S_p S_n : Finset ιU} {s : ιU} {τ : ℕ} {fBar : ℝ}
    {wBar : H} {bBar : ℝ} {ξBar : ιL → ℝ} {ηBar : ℝ × ℝ} {zBar : ιU → ℝ}
    (hbar : IsCS3VMFeasible xL yL xU τ (bigMBound xL xU fBar) wBar bBar ξBar ηBar zBar)
    (hfbar : cs3vmObj C₁ C₂ wBar ξBar ηBar ≤ fBar) {wStar : H} {bStar : ℝ} {ξStar : ιL → ℝ}
    {ηStar : ℝ × ℝ} {zStar : ιU → ℝ}
    (hopt : IsCS3VMOptimal xL yL xU C₁ C₂ τ (bigMBound xL xU fBar) wStar bStar ξStar ηStar zStar)
    (hSp : S_p ⊆ posUnlabeledSet xU wStar bStar) (hSn : S_n ⊆ negUnlabeledSet xU wStar bStar)
    {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ}
    (hfeas : IsP5PosFeasible xL yL xU S_p S_n s τ (bigMBound xL xU fBar) w b ξ η z) :
    cs3vmObj C₁ C₂ wStar ξStar ηStar ≤ cs3vmObj C₁ C₂ w ξ η := by
  rw [isCS3VMOptimal_iff] at hopt
  by_cases hgt : fBar < cs3vmObj C₁ C₂ w ξ η
  · exact (hopt.2 wBar bBar ξBar ηBar zBar hbar).trans (hfbar.trans hgt.le)
  · obtain ⟨_, _, hfeas', hobj'⟩ := exists_cs3vmFeasible_of_isP5PosFeasible_le hC₁ hC₂ hy
      ((disjoint_posUnlabeledSet_negUnlabeledSet _ _ _).mono hSp hSn) le_rfl hfeas
      (le_of_not_gt hgt)
    exact (hopt.2 w _ _ η (p5ExtendZ S_p S_n z) hfeas').trans hobj'

/-- If no `(P5')`-feasible point has objective `≤ fBar` and `f* ≤ fBar`, then `s ∈ P_u`. -/
theorem p5Pos_infeasible_le_imp_pos [Fintype ιL] [Fintype ιU] [DecidableEq ιU] {xL : ιL → H}
    {yL : ιL → ℝ} {xU : ιU → H} {S_p S_n : Finset ιU} {s : ιU} {C₁ C₂ : ℝ} {τ : ℕ}
    {M fBar : ℝ} {wStar : H} {bStar : ℝ} {ξStar : ιL → ℝ} {ηStar : ℝ × ℝ} {zStar : ιU → ℝ}
    (hfeasStar : IsCS3VMFeasible xL yL xU τ M wStar bStar ξStar ηStar zStar)
    (hfStar : cs3vmObj C₁ C₂ wStar ξStar ηStar ≤ fBar)
    (hSp : S_p ⊆ posUnlabeledSet xU wStar bStar) (hSn : S_n ⊆ negUnlabeledSet xU wStar bStar)
    (hno : ¬ ∃ w b ξ η z, IsP5PosFeasible xL yL xU S_p S_n s τ M w b ξ η z ∧
      cs3vmObj C₁ C₂ w ξ η ≤ fBar) : s ∈ posUnlabeledSet xU wStar bStar := by
  by_contra hnot
  have hc := cs3vmFeasible_core_of_subsets hfeasStar hSp hSn
  rw [isCS3VMFeasible_iff] at hfeasStar
  exact hno ⟨wStar, bStar, ξStar, ηStar, zStar, isP5PosFeasible_iff.mpr ⟨hfeasStar.1,
    fun i _ ↦ ⟨hfeasStar.2.1 i, hfeasStar.2.2.1 i⟩,
    ⟨hfeasStar.2.2.1 s, le_of_not_gt (mem_posUnlabeledSet.not.mp hnot)⟩, hc⟩, hfStar⟩

/-- Positive-side adaptation of Lemma 8 part (b). -/
theorem lemma2_p5Pos_fix_pos [Fintype ιL] [Fintype ιU] [DecidableEq ιU] {xL : ιL → H}
    {yL : ιL → ℝ} {xU : ιU → H} {S_p S_n : Finset ιU} {s : ιU} {C₁ C₂ : ℝ} {τ : ℕ} {M fBar : ℝ}
    {wStar : H} {bStar : ℝ} {ξStar : ιL → ℝ} {ηStar : ℝ × ℝ} {zStar : ιU → ℝ}
    (hopt : IsCS3VMOptimal xL yL xU C₁ C₂ τ M wStar bStar ξStar ηStar zStar)
    (hfStar : cs3vmObj C₁ C₂ wStar ξStar ηStar ≤ fBar)
    (hSp : S_p ⊆ posUnlabeledSet xU wStar bStar) (hSn : S_n ⊆ negUnlabeledSet xU wStar bStar)
    {wTilde : H} {bTilde : ℝ} {ξTilde : ιL → ℝ} {ηTilde : ℝ × ℝ} {zTilde : ιU → ℝ}
    (hp5opt : IsP5PosOptimal xL yL xU S_p S_n s C₁ C₂ τ M wTilde bTilde ξTilde ηTilde zTilde)
    (hfTilde : fBar < cs3vmObj C₁ C₂ wTilde ξTilde ηTilde) :
    s ∈ posUnlabeledSet xU wStar bStar := by
  rw [isCS3VMOptimal_iff] at hopt; rw [isP5PosOptimal_iff] at hp5opt
  exact p5Pos_infeasible_le_imp_pos hopt.1 hfStar hSp hSn fun ⟨w, b, ξ, η, z, hf, hle⟩ ↦
    not_le_of_gt hfTilde ((hp5opt.2 w b ξ η z hf).trans hle)

end WarmStartSubproblems

section ProblemP6ErratumAndRepair

variable {ιL ιU H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Literal Problem `(P6)` as printed at `C2S3VM-as-warm-start.tex:121`, using `-b` on labeled
samples alongside `+b` on unlabeled samples. -/
def IsP6LiteralFeasible [Fintype ιU] [DecidableEq ιU] (xL : ιL → H) (yL : ιL → ℝ) (xU : ιU → H)
    (S_p S_n : Finset ιU) (τ : ℕ) (M : ℝ) (w : H) (b : ℝ) (ξ : ιL → ℝ) (η : ℝ × ℝ)
    (z : ιU → ℝ) : Prop :=
  IsSVMPrimalFeasible xL yL w (-b) ξ ∧ (∀ i ∈ Finset.univ \ (S_p ∪ S_n),
    svmScore w b (xU i) ≤ z i * M ∧ -(1 - z i) * M ≤ svmScore w b (xU i)) ∧
  IsSideFixedCore xU S_p S_n τ w b η z

lemma isP6LiteralFeasible_def [Fintype ιU] [DecidableEq ιU] (xL : ιL → H) (yL : ιL → ℝ)
    (xU : ιU → H) (S_p S_n : Finset ιU) (τ : ℕ) (M : ℝ) (w : H) (b : ℝ) (ξ : ιL → ℝ)
    (η : ℝ × ℝ) (z : ιU → ℝ) : IsP6LiteralFeasible xL yL xU S_p S_n τ M w b ξ η z =
      (IsSVMPrimalFeasible xL yL w (-b) ξ ∧ (∀ i ∈ Finset.univ \ (S_p ∪ S_n),
        svmScore w b (xU i) ≤ z i * M ∧ -(1 - z i) * M ≤ svmScore w b (xU i)) ∧
      IsSideFixedCore xU S_p S_n τ w b η z) := by unfold IsP6LiteralFeasible; rfl

@[simp, grind =] lemma isP6LiteralFeasible_iff [Fintype ιU] [DecidableEq ιU] {xL : ιL → H}
    {yL : ιL → ℝ} {xU : ιU → H} {S_p S_n : Finset ιU} {τ : ℕ} {M : ℝ} {w : H} {b : ℝ}
    {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ} :
    IsP6LiteralFeasible xL yL xU S_p S_n τ M w b ξ η z ↔
      IsSVMPrimalFeasible xL yL w (-b) ξ ∧ (∀ i ∈ Finset.univ \ (S_p ∪ S_n),
        svmScore w b (xU i) ≤ z i * M ∧ -(1 - z i) * M ≤ svmScore w b (xU i)) ∧
      IsSideFixedCore xU S_p S_n τ w b η z := by rw [isP6LiteralFeasible_def]

/-- Optimality predicate for the literal mixed-sign formulation `(P6)`. -/
def IsP6LiteralOptimal [Fintype ιL] [Fintype ιU] [DecidableEq ιU] (xL : ιL → H) (yL : ιL → ℝ)
    (xU : ιU → H) (S_p S_n : Finset ιU) (C₁ C₂ : ℝ) (τ : ℕ) (M : ℝ) (w : H) (b : ℝ)
    (ξ : ιL → ℝ) (η : ℝ × ℝ) (z : ιU → ℝ) : Prop :=
  IsP6LiteralFeasible xL yL xU S_p S_n τ M w b ξ η z ∧ ∀ w' b' ξ' η' z',
    IsP6LiteralFeasible xL yL xU S_p S_n τ M w' b' ξ' η' z' →
    cs3vmObj C₁ C₂ w ξ η ≤ cs3vmObj C₁ C₂ w' ξ' η'

lemma isP6LiteralOptimal_def [Fintype ιL] [Fintype ιU] [DecidableEq ιU] (xL : ιL → H)
    (yL : ιL → ℝ) (xU : ιU → H) (S_p S_n : Finset ιU) (C₁ C₂ : ℝ) (τ : ℕ) (M : ℝ)
    (w : H) (b : ℝ) (ξ : ιL → ℝ) (η : ℝ × ℝ) (z : ιU → ℝ) :
    IsP6LiteralOptimal xL yL xU S_p S_n C₁ C₂ τ M w b ξ η z =
      (IsP6LiteralFeasible xL yL xU S_p S_n τ M w b ξ η z ∧ ∀ w' b' ξ' η' z',
        IsP6LiteralFeasible xL yL xU S_p S_n τ M w' b' ξ' η' z' →
        cs3vmObj C₁ C₂ w ξ η ≤ cs3vmObj C₁ C₂ w' ξ' η') := by unfold IsP6LiteralOptimal; rfl

@[simp, grind =] lemma isP6LiteralOptimal_iff [Fintype ιL] [Fintype ιU] [DecidableEq ιU]
    {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {S_p S_n : Finset ιU} {C₁ C₂ : ℝ} {τ : ℕ}
    {M : ℝ} {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ} :
    IsP6LiteralOptimal xL yL xU S_p S_n C₁ C₂ τ M w b ξ η z ↔
      IsP6LiteralFeasible xL yL xU S_p S_n τ M w b ξ η z ∧ ∀ w' b' ξ' η' z',
        IsP6LiteralFeasible xL yL xU S_p S_n τ M w' b' ξ' η' z' →
        cs3vmObj C₁ C₂ w ξ η ≤ cs3vmObj C₁ C₂ w' ξ' η' := by rw [isP6LiteralOptimal_def]

/-- **Counterexample for literal `(P6)` (`C2S3VM-as-warm-start.tex:121`)**:
on `EuclideanSpace ℝ (Fin 2)` with `xL = ![!₂[2, 0], !₂[0, 0]]`, `yL = ![1, -1]`,
`xU = ![!₂[0, 0]]`, `τ = 0`, `C₁ = 1`, `C₂ = 1`, `M = validBigM`, `S_p = ∅`, `S_n = {0}`,
`(w* = !₂[1, 0], b* = -1)` is optimal for `(P3)` with objective `1 / 2` and `S_n ⊆ N_u`, yet every
feasible point of literal `(P6)` has objective at least `1 > 1 / 2`. -/
theorem p6_literal_mixed_sign_erratum_counterexample :
    let xL : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[2, 0], !₂[0, 0]]
    let yL : Fin 2 → ℝ := ![1, -1]; let xU : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0]]
    let M := validBigM xL yL xU 1 1 0
    let S_p : Finset (Fin 1) := ∅; let S_n : Finset (Fin 1) := {0}
    let wStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]; let bStar : ℝ := -1
    let ξStar : Fin 2 → ℝ := 0; let ηStar : ℝ × ℝ := (0, 0); let zStar : Fin 1 → ℝ := 0
    IsCS3VMOptimal xL yL xU 1 1 0 M wStar bStar ξStar ηStar zStar ∧
    cs3vmObj 1 1 wStar ξStar ηStar = 1 / 2 ∧ S_n ⊆ negUnlabeledSet xU wStar bStar ∧
    (∃ w b ξ η z, IsP6LiteralFeasible xL yL xU S_p S_n 0 M w b ξ η z) ∧
    (∀ w b ξ η z, IsP6LiteralFeasible xL yL xU S_p S_n 0 M w b ξ η z →
      1 ≤ cs3vmObj 1 1 w ξ η) := by
  intro xL yL xU M S_p S_n wStar bStar ξStar ηStar zStar
  have hin (u v : EuclideanSpace ℝ (Fin 2)) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring
  have hns (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hin u u]; ring
  have hM1 := one_le_validBigM xL yL xU 1 1 0
  have hobj : cs3vmObj 1 1 wStar ξStar ηStar = 1 / 2 := by
    rw [cs3vmObj_apply, hns]; simp [wStar, ξStar, ηStar]
  have hfeas : IsCS3VMFeasible xL yL xU 0 M wStar bStar ξStar ηStar zStar := by
    rw [isCS3VMFeasible_iff]
    refine ⟨fun i ↦ ?_, fun _ ↦ by simp [xU, wStar, bStar, zStar, svmScore_apply, hin],
      fun _ ↦ by simp [xU, wStar, bStar, zStar, svmScore_apply, hin]; linarith,
      by simp [zStar, ηStar], ⟨le_rfl, le_rfl⟩, fun _ ↦ Or.inl rfl⟩
    fin_cases i <;> simp [xL, yL, wStar, bStar, ξStar, svmScore_apply, hin]; norm_num
  refine ⟨isCS3VMOptimal_iff.mpr ⟨hfeas, fun w b ξ η z hf ↦ ?_⟩, hobj, fun j hj ↦ ?_,
    ⟨0, 0, ![1, 1], (0, 0), 0, ?_⟩, fun w b ξ η z hlit ↦ ?_⟩
  · rw [isCS3VMFeasible_iff] at hf
    have h0 := (hf.1 0).2; have h1 := (hf.1 1).2
    have h0_nn := (hf.1 0).1; have h1_nn := (hf.1 1).1
    simp only [xL, yL, Matrix.cons_val_zero, Matrix.cons_val_one, svmScore_apply, hin] at h0 h1
    rw [hobj, cs3vmObj_apply, hns, Fin.sum_univ_two]
    have he := add_nonneg hf.2.2.2.2.1.1 hf.2.2.2.2.1.2
    by_cases hs : 1 ≤ ξ 0 + ξ 1
    · nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    · nlinarith [sq_nonneg (w 0 - (1 - (ξ 0 + ξ 1) / 2)), sq_nonneg (w 1), lt_of_not_ge hs]
  · rw [Finset.mem_singleton.mp hj, mem_negUnlabeledSet, svmScore_apply, hin]
    simp [xU, wStar, bStar]
  · have hmem (i : Fin 1) : i ∉ Finset.univ \ (S_p ∪ S_n) := by simp [S_p, S_n, Fin.eq_zero i]
    exact isP6LiteralFeasible_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [xL, yL, svmScore_apply],
      fun i hi ↦ False.elim (hmem i hi), isSideFixedCore_iff.mpr ⟨fun i hi ↦ by simp [S_p] at hi,
      fun _ _ ↦ by simp [xU, svmScore_apply], by simp [S_p, S_n], ⟨le_rfl, le_rfl⟩,
      fun i hi ↦ False.elim (hmem i hi)⟩⟩
  · rw [isP6LiteralFeasible_iff] at hlit; have hc := isSideFixedCore_iff.mp hlit.2.2
    have h1 := (hlit.1 1).2; have h0_nn := (hlit.1 0).1
    have hsn := hc.2.1 0 (Finset.mem_singleton_self 0)
    simp only [xL, yL, xU, Matrix.cons_val_one, Matrix.cons_val_zero, svmScore_apply,
      hin] at h1 hsn
    rw [cs3vmObj_apply, Fin.sum_univ_two]
    have he := add_nonneg hc.2.2.2.1.1 hc.2.2.2.1.2; nlinarith [sq_nonneg ‖w‖]

/-- Repaired feasibility predicate for Problem `(P6)` using `+b` on labeled
samples (`IsSVMPrimalFeasible xL yL w b ξ`). -/
def IsP6Feasible [Fintype ιU] [DecidableEq ιU] (xL : ιL → H) (yL : ιL → ℝ) (xU : ιU → H)
    (S_p S_n : Finset ιU) (τ : ℕ) (M : ℝ) (w : H) (b : ℝ) (ξ : ιL → ℝ) (η : ℝ × ℝ)
    (z : ιU → ℝ) : Prop :=
  IsSVMPrimalFeasible xL yL w b ξ ∧ (∀ i ∈ Finset.univ \ (S_p ∪ S_n),
    svmScore w b (xU i) ≤ z i * M ∧ -(1 - z i) * M ≤ svmScore w b (xU i)) ∧
  IsSideFixedCore xU S_p S_n τ w b η z

lemma isP6Feasible_def [Fintype ιU] [DecidableEq ιU] (xL : ιL → H) (yL : ιL → ℝ) (xU : ιU → H)
    (S_p S_n : Finset ιU) (τ : ℕ) (M : ℝ) (w : H) (b : ℝ) (ξ : ιL → ℝ) (η : ℝ × ℝ)
    (z : ιU → ℝ) : IsP6Feasible xL yL xU S_p S_n τ M w b ξ η z =
      (IsSVMPrimalFeasible xL yL w b ξ ∧ (∀ i ∈ Finset.univ \ (S_p ∪ S_n),
        svmScore w b (xU i) ≤ z i * M ∧ -(1 - z i) * M ≤ svmScore w b (xU i)) ∧
      IsSideFixedCore xU S_p S_n τ w b η z) := by unfold IsP6Feasible; rfl

@[simp, grind =] lemma isP6Feasible_iff [Fintype ιU] [DecidableEq ιU] {xL : ιL → H} {yL : ιL → ℝ}
    {xU : ιU → H} {S_p S_n : Finset ιU} {τ : ℕ} {M : ℝ} {w : H} {b : ℝ} {ξ : ιL → ℝ}
    {η : ℝ × ℝ} {z : ιU → ℝ} : IsP6Feasible xL yL xU S_p S_n τ M w b ξ η z ↔
      IsSVMPrimalFeasible xL yL w b ξ ∧ (∀ i ∈ Finset.univ \ (S_p ∪ S_n),
        svmScore w b (xU i) ≤ z i * M ∧ -(1 - z i) * M ≤ svmScore w b (xU i)) ∧
      IsSideFixedCore xU S_p S_n τ w b η z := by rw [isP6Feasible_def]

/-- Global optimality predicate for repaired Problem `(P6)`. -/
def IsP6Optimal [Fintype ιL] [Fintype ιU] [DecidableEq ιU] (xL : ιL → H) (yL : ιL → ℝ)
    (xU : ιU → H) (S_p S_n : Finset ιU) (C₁ C₂ : ℝ) (τ : ℕ) (M : ℝ) (w : H) (b : ℝ)
    (ξ : ιL → ℝ) (η : ℝ × ℝ) (z : ιU → ℝ) : Prop :=
  IsP6Feasible xL yL xU S_p S_n τ M w b ξ η z ∧ ∀ w' b' ξ' η' z',
    IsP6Feasible xL yL xU S_p S_n τ M w' b' ξ' η' z' →
    cs3vmObj C₁ C₂ w ξ η ≤ cs3vmObj C₁ C₂ w' ξ' η'

lemma isP6Optimal_def [Fintype ιL] [Fintype ιU] [DecidableEq ιU] (xL : ιL → H) (yL : ιL → ℝ)
    (xU : ιU → H) (S_p S_n : Finset ιU) (C₁ C₂ : ℝ) (τ : ℕ) (M : ℝ) (w : H) (b : ℝ)
    (ξ : ιL → ℝ) (η : ℝ × ℝ) (z : ιU → ℝ) :
    IsP6Optimal xL yL xU S_p S_n C₁ C₂ τ M w b ξ η z =
      (IsP6Feasible xL yL xU S_p S_n τ M w b ξ η z ∧ ∀ w' b' ξ' η' z',
        IsP6Feasible xL yL xU S_p S_n τ M w' b' ξ' η' z' →
        cs3vmObj C₁ C₂ w ξ η ≤ cs3vmObj C₁ C₂ w' ξ' η') := by unfold IsP6Optimal; rfl

@[simp, grind =] lemma isP6Optimal_iff [Fintype ιL] [Fintype ιU] [DecidableEq ιU] {xL : ιL → H}
    {yL : ιL → ℝ} {xU : ιU → H} {S_p S_n : Finset ιU} {C₁ C₂ : ℝ} {τ : ℕ} {M : ℝ} {w : H}
    {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ} :
    IsP6Optimal xL yL xU S_p S_n C₁ C₂ τ M w b ξ η z ↔
      IsP6Feasible xL yL xU S_p S_n τ M w b ξ η z ∧ ∀ w' b' ξ' η' z',
        IsP6Feasible xL yL xU S_p S_n τ M w' b' ξ' η' z' →
        cs3vmObj C₁ C₂ w ξ η ≤ cs3vmObj C₁ C₂ w' ξ' η' := by rw [isP6Optimal_def]

lemma IsP6Feasible.z_eq_one_of_score_pos [Fintype ιU] [DecidableEq ιU] {xL : ιL → H}
    {yL : ιL → ℝ} {xU : ιU → H} {S_p S_n : Finset ιU} {τ : ℕ} {M : ℝ} {w : H} {b : ℝ}
    {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ} (h : IsP6Feasible xL yL xU S_p S_n τ M w b ξ η z)
    {j : ιU} (hj : j ∈ Finset.univ \ (S_p ∪ S_n)) (hs : 0 < svmScore w b (xU j)) : z j = 1 :=
  isBinary_eq_one_of_pos_le_mul ((isSideFixedCore_iff.mp (isP6Feasible_iff.mp h).2.2).2.2.2.2 j
    hj) hs ((isP6Feasible_iff.mp h).2.1 j hj).1

lemma IsP6Feasible.z_eq_zero_of_score_neg [Fintype ιU] [DecidableEq ιU] {xL : ιL → H}
    {yL : ιL → ℝ} {xU : ιU → H} {S_p S_n : Finset ιU} {τ : ℕ} {M : ℝ} {w : H} {b : ℝ}
    {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ} (h : IsP6Feasible xL yL xU S_p S_n τ M w b ξ η z)
    {j : ιU} (hj : j ∈ Finset.univ \ (S_p ∪ S_n)) (hs : svmScore w b (xU j) < 0) : z j = 0 :=
  isBinary_eq_zero_of_neg_le_neg ((isSideFixedCore_iff.mp (isP6Feasible_iff.mp h).2.2).2.2.2.2 j
    hj) ((isP6Feasible_iff.mp h).2.1 j hj).2 hs

private lemma p6Feasible_of_cs3vmFeasible [Fintype ιU] [DecidableEq ιU] {xL : ιL → H}
    {yL : ιL → ℝ} {xU : ιU → H} {S_p S_n : Finset ιU} {τ : ℕ} {M : ℝ} {w : H} {b : ℝ}
    {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ} (hfeas : IsCS3VMFeasible xL yL xU τ M w b ξ η z)
    (hSp : S_p ⊆ posUnlabeledSet xU w b) (hSn : S_n ⊆ negUnlabeledSet xU w b) :
    IsP6Feasible xL yL xU S_p S_n τ M w b ξ η z := by
  have hcore := cs3vmFeasible_core_of_subsets hfeas hSp hSn; rw [isCS3VMFeasible_iff] at hfeas
  exact isP6Feasible_iff.mpr ⟨hfeas.1, fun i _ ↦ ⟨hfeas.2.1 i, hfeas.2.2.1 i⟩, hcore⟩

private lemma p6_bias_le_of_optimal [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    [DecidableEq ιU] {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {S_p S_n : Finset ιU}
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hy : ∀ i, yL i = 1 ∨ yL i = -1) (hneg : ∃ i, yL i = -1)
    {τ : ℕ} {M : ℝ} {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ}
    (hopt : IsP6Optimal xL yL xU S_p S_n C₁ C₂ τ M w b ξ η z) :
    b ≤ ‖w‖ * dataMaxNorm xL xU + 1 := by
  classical
  rw [isP6Optimal_iff] at hopt; by_contra hgt; have hf₁ := isP6Feasible_iff.mp hopt.1
  let b' := ‖w‖ * dataMaxNorm xL xU + 1
  let ξ' : ιL → ℝ := fun i ↦ if yL i = 1 then ξ i else 1 + svmScore w b' (xL i)
  obtain ⟨hsc, hξ', _, hlt⟩ :=
    clamp_pos_bias_primal (C₁ := C₁) (C₂ := C₂) (η := η) hC₁.le hy hf₁.1 (lt_of_not_ge hgt)
  have hf' : IsP6Feasible xL yL xU S_p S_n τ M w b' ξ' η z := isP6Feasible_iff.mpr ⟨hξ',
    fun j hj ↦ by
      have hscj := hsc (xU j) (norm_right_le_dataMaxNorm xL xU j)
      have hup := (hf₁.2.1 j hj).1; rw [svmScore_apply] at hup ⊢
      have hz1 := hopt.1.z_eq_one_of_score_pos hj (by rw [svmScore_apply] at hscj; linarith)
      have h1 := hscj.1; rw [svmScore_apply] at h1
      rw [hz1, one_mul] at hup; rw [hz1, sub_self, neg_zero, zero_mul]
      exact ⟨by linarith, by linarith⟩, isSideFixedCore_clamp_pos hf₁.2.2 hsc⟩
  linarith [hopt.2 w b' ξ' η z hf', hlt hC₁ hneg]

private lemma p6_neg_bias_le_of_optimal [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    [DecidableEq ιU] {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {S_p S_n : Finset ιU}
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hy : ∀ i, yL i = 1 ∨ yL i = -1) (hpos : ∃ i, yL i = 1)
    {τ : ℕ} {M : ℝ} {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ}
    (hopt : IsP6Optimal xL yL xU S_p S_n C₁ C₂ τ M w b ξ η z) :
    -b ≤ ‖w‖ * dataMaxNorm xL xU + 1 := by
  classical
  rw [isP6Optimal_iff] at hopt; by_contra hgt; have hf₁ := isP6Feasible_iff.mp hopt.1
  let b' := -(‖w‖ * dataMaxNorm xL xU + 1)
  let ξ' : ιL → ℝ := fun i ↦ if yL i = -1 then ξ i else 1 - svmScore w b' (xL i)
  obtain ⟨hsc, hξ', _, hlt⟩ :=
    clamp_neg_bias_primal (C₁ := C₁) (C₂ := C₂) (η := η) hC₁.le hy hf₁.1 (lt_of_not_ge hgt)
  have hf' : IsP6Feasible xL yL xU S_p S_n τ M w b' ξ' η z := isP6Feasible_iff.mpr ⟨hξ',
    fun j hj ↦ by
      have hscj := hsc (xU j) (norm_right_le_dataMaxNorm xL xU j)
      have hz0 := hopt.1.z_eq_zero_of_score_neg hj (by linarith)
      have hlo := (hf₁.2.1 j hj).2; rw [svmScore_apply] at hlo
      exact ⟨by rw [hz0, zero_mul]; exact hscj.1.trans (by norm_num),
        by rw [svmScore_apply]; linarith⟩,
    isSideFixedCore_clamp_neg hf₁.2.2 hsc⟩
  linarith [hopt.2 w b' ξ' η z hf', hlt hC₁ hpos]

lemma abs_bias_le_of_p6_optimal [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)] [DecidableEq ιU]
    {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {S_p S_n : Finset ιU} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hy : ∀ i, yL i = 1 ∨ yL i = -1) (hpos : ∃ i, yL i = 1) (hneg : ∃ i, yL i = -1)
    {τ : ℕ} {M : ℝ} {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ}
    (hopt : IsP6Optimal xL yL xU S_p S_n C₁ C₂ τ M w b ξ η z) :
    |b| ≤ ‖w‖ * dataMaxNorm xL xU + 1 :=
  abs_le.mpr ⟨neg_le.mp (p6_neg_bias_le_of_optimal hC₁ hy hpos hopt),
    p6_bias_le_of_optimal hC₁ hy hneg hopt⟩

/-- **Repaired `(P6)` equivalence**: when `(w*, b*, ξ*, η*, z*)` is optimal
for `(P3)` at `M` with `bigMBound xL xU f* ≤ M` and `S_p ⊆ P_u`, `S_n ⊆ N_u`:
1. `(w*, b*, ξ*, η*, z*)` is optimal for repaired `(P6)`, and
2. every optimal solution `(w, b, ξ, η, z)` of repaired `(P6)` satisfies
   `|b| ≤ ‖w‖ * dataMaxNorm + 1`, `‖w‖ ≤ √(2 f*)`, and extends via `p5ExtendZ` to an optimal
   solution of `(P3)` with objective `f*`. -/
theorem theorem_p6_repaired_equivalence [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    [DecidableEq ιU] {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂) (hy : ∀ i, yL i = 1 ∨ yL i = -1) (hpos : ∃ i, yL i = 1)
    (hneg : ∃ i, yL i = -1) {S_p S_n : Finset ιU} {τ : ℕ} {M : ℝ}
    {wStar : H} {bStar : ℝ} {ξStar : ιL → ℝ} {ηStar : ℝ × ℝ} {zStar : ιU → ℝ}
    (hopt : IsCS3VMOptimal xL yL xU C₁ C₂ τ M wStar bStar ξStar ηStar zStar)
    (hM : bigMBound xL xU (cs3vmObj C₁ C₂ wStar ξStar ηStar) ≤ M)
    (hSp : S_p ⊆ posUnlabeledSet xU wStar bStar) (hSn : S_n ⊆ negUnlabeledSet xU wStar bStar) :
    IsP6Optimal xL yL xU S_p S_n C₁ C₂ τ M wStar bStar ξStar ηStar zStar ∧
    (∀ {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ},
      IsP6Optimal xL yL xU S_p S_n C₁ C₂ τ M w b ξ η z →
        |b| ≤ ‖w‖ * dataMaxNorm xL xU + 1 ∧
        ‖w‖ ≤ Real.sqrt (2 * cs3vmObj C₁ C₂ wStar ξStar ηStar) ∧
        IsCS3VMOptimal xL yL xU C₁ C₂ τ M w b ξ η (p5ExtendZ S_p S_n z) ∧
        cs3vmObj C₁ C₂ w ξ η = cs3vmObj C₁ C₂ wStar ξStar ηStar) := by
  have hdisj := (disjoint_posUnlabeledSet_negUnlabeledSet xU wStar bStar).mono hSp hSn
  have hopt' := isCS3VMOptimal_iff.mp hopt
  have hfeasStar := p6Feasible_of_cs3vmFeasible hopt'.1 hSp hSn
  have hoptStar : IsP6Optimal xL yL xU S_p S_n C₁ C₂ τ M wStar bStar ξStar ηStar zStar := by
    rw [isP6Optimal_iff]; refine ⟨hfeasStar, fun w b ξ η z hf ↦ ?_⟩
    by_cases hgt : cs3vmObj C₁ C₂ wStar ξStar ηStar < cs3vmObj C₁ C₂ w ξ η
    · exact hgt.le
    · rw [isP6Feasible_iff] at hf
      obtain ⟨b', ξ', hp3, hle⟩ := clamp_core_to_cs3vmFeasible hC₁.le hC₂.le hy hdisj hM
        hf.1 hf.2.1 hf.2.2 (le_of_not_gt hgt)
      exact (hopt'.2 w b' ξ' η (p5ExtendZ S_p S_n z) hp3).trans hle
  refine ⟨hoptStar, fun {w b ξ η z} hp6opt ↦ ?_⟩
  have hp6opt' := isP6Optimal_iff.mp hp6opt
  have hobj_eq : cs3vmObj C₁ C₂ w ξ η = cs3vmObj C₁ C₂ wStar ξStar ηStar := le_antisymm
    (hp6opt'.2 wStar bStar ξStar ηStar zStar hfeasStar)
    ((isP6Optimal_iff.mp hoptStar).2 w b ξ η z hp6opt'.1)
  have hfp6 := isP6Feasible_iff.mp hp6opt'.1
  have hw := norm_le_sqrt_of_cs3vmObj_le hC₁.le hC₂.le (fun i ↦ (hfp6.1 i).1)
    (isSideFixedCore_iff.mp hfp6.2.2).2.2.2.1 hobj_eq.le
  have hb := abs_bias_le_of_p6_optimal hC₁ hy hpos hneg hp6opt
  have hp3 := isCS3VMFeasible_of_core_of_abs_score_le hdisj hfp6.1 hfp6.2.1 hfp6.2.2
    (fun j ↦ (abs_svmScore_le_bigMBound hw hb (norm_right_le_dataMaxNorm xL xU j)).trans hM)
  exact ⟨hb, hw, isCS3VMOptimal_iff.mpr ⟨hp3, fun w' b' ξ' η' z' hf' ↦ by
    rw [hobj_eq]; exact hopt'.2 w' b' ξ' η' z' hf'⟩, hobj_eq⟩

end ProblemP6ErratumAndRepair

section WIRCMAlgorithm

variable {ιL ιU H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Single iteration transition of Algorithm 3 (`WIRCM`) testing
unlabeled index `s` at `(w, b, ξ, η, z)` and `(S_p, S_n)` under budget `B_max`. -/
def WIRCMStep [Fintype ιL] [Fintype ιU] [DecidableEq ιU] (xL : ιL → H) (yL : ιL → ℝ)
    (xU : ιU → H) (C₁ C₂ : ℝ) (τ B_max : ℕ) (M : ℝ) (s : ιU) (w : H) (b : ℝ) (ξ : ιL → ℝ)
    (η : ℝ × ℝ) (z : ιU → ℝ) (S_p S_n : Finset ιU) (w' : H) (b' : ℝ) (ξ' : ιL → ℝ)
    (η' : ℝ × ℝ) (z' : ιU → ℝ) (S_p' S_n' : Finset ιU) : Prop :=
  let unchanged := w' = w ∧ b' = b ∧ ξ' = ξ ∧ η' = η ∧ z' = z ∧ S_p' = S_p ∧ S_n' = S_n
  if S_p.card + S_n.card ≤ B_max then
    if svmScore w b (xU s) < 0 then
      (IsP5Feasible xL yL xU S_p S_n s τ M w' b' ξ' η' z' ∧
        cs3vmObj C₁ C₂ w' ξ' η' ≤ cs3vmObj C₁ C₂ w ξ η ∧ S_p' = S_p ∧ S_n' = S_n) ∨
      ((¬ ∃ w₁ b₁ ξ₁ η₁ z₁, IsP5Feasible xL yL xU S_p S_n s τ M w₁ b₁ ξ₁ η₁ z₁ ∧
          cs3vmObj C₁ C₂ w₁ ξ₁ η₁ ≤ cs3vmObj C₁ C₂ w ξ η) ∧ w' = w ∧ b' = b ∧ ξ' = ξ ∧
        η' = η ∧ z' = z ∧ S_p' = S_p ∧ S_n' = insert s S_n) ∨ unchanged
    else if 0 < svmScore w b (xU s) then
      (IsP5PosFeasible xL yL xU S_p S_n s τ M w' b' ξ' η' z' ∧
        cs3vmObj C₁ C₂ w' ξ' η' ≤ cs3vmObj C₁ C₂ w ξ η ∧ S_p' = S_p ∧ S_n' = S_n) ∨
      ((¬ ∃ w₁ b₁ ξ₁ η₁ z₁, IsP5PosFeasible xL yL xU S_p S_n s τ M w₁ b₁ ξ₁ η₁ z₁ ∧
          cs3vmObj C₁ C₂ w₁ ξ₁ η₁ ≤ cs3vmObj C₁ C₂ w ξ η) ∧ w' = w ∧ b' = b ∧ ξ' = ξ ∧
        η' = η ∧ z' = z ∧ S_p' = insert s S_p ∧ S_n' = S_n) ∨ unchanged
    else unchanged
  else unchanged

lemma wircmStep_def [Fintype ιL] [Fintype ιU] [DecidableEq ιU] (xL : ιL → H) (yL : ιL → ℝ)
    (xU : ιU → H) (C₁ C₂ : ℝ) (τ B_max : ℕ) (M : ℝ) (s : ιU) (w : H) (b : ℝ) (ξ : ιL → ℝ)
    (η : ℝ × ℝ) (z : ιU → ℝ) (S_p S_n : Finset ιU) (w' : H) (b' : ℝ) (ξ' : ιL → ℝ)
    (η' : ℝ × ℝ) (z' : ιU → ℝ) (S_p' S_n' : Finset ιU) :
    WIRCMStep xL yL xU C₁ C₂ τ B_max M s w b ξ η z S_p S_n w' b' ξ' η' z' S_p' S_n' =
      (let unchanged := w' = w ∧ b' = b ∧ ξ' = ξ ∧ η' = η ∧ z' = z ∧ S_p' = S_p ∧ S_n' = S_n
      if S_p.card + S_n.card ≤ B_max then
        if svmScore w b (xU s) < 0 then
          (IsP5Feasible xL yL xU S_p S_n s τ M w' b' ξ' η' z' ∧
            cs3vmObj C₁ C₂ w' ξ' η' ≤ cs3vmObj C₁ C₂ w ξ η ∧ S_p' = S_p ∧ S_n' = S_n) ∨
          ((¬ ∃ w₁ b₁ ξ₁ η₁ z₁, IsP5Feasible xL yL xU S_p S_n s τ M w₁ b₁ ξ₁ η₁ z₁ ∧
              cs3vmObj C₁ C₂ w₁ ξ₁ η₁ ≤ cs3vmObj C₁ C₂ w ξ η) ∧ w' = w ∧ b' = b ∧ ξ' = ξ ∧
            η' = η ∧ z' = z ∧ S_p' = S_p ∧ S_n' = insert s S_n) ∨ unchanged
        else if 0 < svmScore w b (xU s) then
          (IsP5PosFeasible xL yL xU S_p S_n s τ M w' b' ξ' η' z' ∧
            cs3vmObj C₁ C₂ w' ξ' η' ≤ cs3vmObj C₁ C₂ w ξ η ∧ S_p' = S_p ∧ S_n' = S_n) ∨
          ((¬ ∃ w₁ b₁ ξ₁ η₁ z₁, IsP5PosFeasible xL yL xU S_p S_n s τ M w₁ b₁ ξ₁ η₁ z₁ ∧
              cs3vmObj C₁ C₂ w₁ ξ₁ η₁ ≤ cs3vmObj C₁ C₂ w ξ η) ∧ w' = w ∧ b' = b ∧ ξ' = ξ ∧
            η' = η ∧ z' = z ∧ S_p' = insert s S_p ∧ S_n' = S_n) ∨ unchanged
        else unchanged
      else unchanged) := by unfold WIRCMStep; rfl

/-- Finite `T`-step execution trace of Algorithm 3 (`WIRCM`). -/
structure WIRCMTrace [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)] [DecidableEq ιU]
    (xL : ιL → H) (yL : ιL → ℝ) (xU : ιU → H) (C₁ C₂ : ℝ) (τ B_max T : ℕ) where
  /-- Hyperplane normal iterate at step `t`. -/ w : ℕ → H
  /-- Hyperplane bias iterate at step `t`. -/ b : ℕ → ℝ
  /-- Labeled slack iterate at step `t`. -/ ξ : ℕ → (ιL → ℝ)
  /-- Cardinality slack pair iterate at step `t`. -/ η : ℕ → ℝ × ℝ
  /-- Unlabeled binary variable iterate at step `t`. -/ z : ℕ → (ιU → ℝ)
  /-- Positive fixed-side index set at step `t`. -/ Sp : ℕ → Finset ιU
  /-- Negative fixed-side index set at step `t`. -/ Sn : ℕ → Finset ιU
  /-- Candidate unlabeled index tested at step `t`. -/ s : ℕ → ιU
  init_feasible : IsCS3VMFeasible xL yL xU τ
    (bigMBound xL xU (cs3vmObj C₁ C₂ (w 0) (ξ 0) (η 0))) (w 0) (b 0) (ξ 0) (η 0) (z 0)
  init_Sp : Sp 0 = ∅
  init_Sn : Sn 0 = ∅
  s_fresh : ∀ t < T, s t ∉ Sp t ∪ Sn t
  step : ∀ t < T, WIRCMStep xL yL xU C₁ C₂ τ B_max
    (bigMBound xL xU (cs3vmObj C₁ C₂ (w 0) (ξ 0) (η 0))) (s t) (w t) (b t) (ξ t) (η t) (z t)
    (Sp t) (Sn t) (w (t + 1)) (b (t + 1)) (ξ (t + 1)) (η (t + 1)) (z (t + 1))
    (Sp (t + 1)) (Sn (t + 1))

private lemma p6Feasible_insert_Sn [Fintype ιU] [DecidableEq ιU] {xL : ιL → H} {yL : ιL → ℝ}
    {xU : ιU → H} {S_p S_n : Finset ιU} {s : ιU} {τ : ℕ} {M : ℝ} {w : H} {b : ℝ} {ξ : ιL → ℝ}
    {η : ℝ × ℝ} {z : ιU → ℝ} (hs_fresh : s ∉ S_p ∪ S_n) (hs_neg : svmScore w b (xU s) < 0)
    (h : IsP6Feasible xL yL xU S_p S_n τ M w b ξ η z) :
    IsP6Feasible xL yL xU S_p (insert s S_n) τ M w b ξ η z := by
  have hs_mem : s ∈ Finset.univ \ (S_p ∪ S_n) := by simp [hs_fresh]
  have her : Finset.univ \ (S_p ∪ insert s S_n) = (Finset.univ \ (S_p ∪ S_n)).erase s := by
    ext i; simp [Finset.mem_sdiff, Finset.mem_insert]
  have hsub := her ▸ Finset.erase_subset s (Finset.univ \ (S_p ∪ S_n))
  have hsum := Finset.add_sum_erase (Finset.univ \ (S_p ∪ S_n)) z hs_mem
  rw [h.z_eq_zero_of_score_neg hs_mem hs_neg, zero_add, ← her] at hsum
  rw [isP6Feasible_iff] at h ⊢; have hc := isSideFixedCore_iff.mp h.2.2
  exact ⟨h.1, fun i hi ↦ h.2.1 i (hsub hi), isSideFixedCore_iff.mpr ⟨hc.1,
    fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun e ↦ e ▸ hs_neg.le) (hc.2.1 i),
    by rw [hsum]; exact hc.2.2.1, hc.2.2.2.1, fun i hi ↦ hc.2.2.2.2 i (hsub hi)⟩⟩

private lemma p6Feasible_insert_Sp [Fintype ιU] [DecidableEq ιU] {xL : ιL → H} {yL : ιL → ℝ}
    {xU : ιU → H} {S_p S_n : Finset ιU} {s : ιU} {τ : ℕ} {M : ℝ} {w : H} {b : ℝ} {ξ : ιL → ℝ}
    {η : ℝ × ℝ} {z : ιU → ℝ} (hs_fresh : s ∉ S_p ∪ S_n) (hs_pos : 0 < svmScore w b (xU s))
    (h : IsP6Feasible xL yL xU S_p S_n τ M w b ξ η z) :
    IsP6Feasible xL yL xU (insert s S_p) S_n τ M w b ξ η z := by
  have hs_mem : s ∈ Finset.univ \ (S_p ∪ S_n) := by simp [hs_fresh]
  have her : Finset.univ \ (insert s S_p ∪ S_n) = (Finset.univ \ (S_p ∪ S_n)).erase s := by
    ext i; simp [Finset.mem_sdiff, Finset.mem_insert]
  have hsub := her ▸ Finset.erase_subset s (Finset.univ \ (S_p ∪ S_n))
  have hsum := Finset.add_sum_erase (Finset.univ \ (S_p ∪ S_n)) z hs_mem
  rw [h.z_eq_one_of_score_pos hs_mem hs_pos, ← her] at hsum
  have hcard : ((insert s S_p).card : ℝ) + ∑ i ∈ Finset.univ \ (insert s S_p ∪ S_n), z i =
      (S_p.card : ℝ) + ∑ i ∈ Finset.univ \ (S_p ∪ S_n), z i := by
    rw [Finset.card_insert_of_notMem fun hp ↦ hs_fresh (Finset.mem_union_left S_n hp),
      Nat.cast_add, Nat.cast_one]; linarith
  rw [isP6Feasible_iff] at h ⊢; have hc := isSideFixedCore_iff.mp h.2.2
  exact ⟨h.1, fun i hi ↦ h.2.1 i (hsub hi), isSideFixedCore_iff.mpr
    ⟨fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun e ↦ e ▸ hs_pos.le) (hc.1 i),
    hc.2.1, by rw [hcard]; exact hc.2.2.1, hc.2.2.2.1, fun i hi ↦ hc.2.2.2.2 i (hsub hi)⟩⟩

/-- **Algorithm 3 (`WIRCM`) invariants and global optimality**:
along any `WIRCMTrace` starting from `(P3)`-feasible `(w₀, b₀, ξ₀, η₀, z₀)` at `M = bigMBound f₀`:
1. at every step `t ≤ T`, `S_p t ⊆ P_u`, `S_n t ⊆ N_u`, `Disjoint (S_p t) (S_n t)`,
   `f* ≤ f_t ≤ f₀`, and `(w t, b t, ξ t, η t, z t)` is feasible for repaired `(P6)` on
   `(S_p t, S_n t, M)`;
2. every optimal solution `(w, b, ξ, η, z)` of repaired `(P6)` on `(S_p T, S_n T, M)` extends via
   `p5ExtendZ` to a global optimal solution of `(P3)` with objective `f*`. -/
theorem wircm_invariant_and_optimality [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    [DecidableEq ιU] {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂) (hy : ∀ i, yL i = 1 ∨ yL i = -1) (hpos : ∃ i, yL i = 1)
    (hneg : ∃ i, yL i = -1) {τ B_max T : ℕ} (tr : WIRCMTrace xL yL xU C₁ C₂ τ B_max T)
    {wStar : H} {bStar : ℝ} {ξStar : ιL → ℝ} {ηStar : ℝ × ℝ} {zStar : ιU → ℝ}
    (hopt : IsCS3VMOptimal xL yL xU C₁ C₂ τ
      (bigMBound xL xU (cs3vmObj C₁ C₂ (tr.w 0) (tr.ξ 0) (tr.η 0)))
      wStar bStar ξStar ηStar zStar) :
    let f₀ := cs3vmObj C₁ C₂ (tr.w 0) (tr.ξ 0) (tr.η 0)
    let M := bigMBound xL xU f₀
    let fStar := cs3vmObj C₁ C₂ wStar ξStar ηStar
    (∀ t ≤ T, tr.Sp t ⊆ posUnlabeledSet xU wStar bStar ∧
      tr.Sn t ⊆ negUnlabeledSet xU wStar bStar ∧ Disjoint (tr.Sp t) (tr.Sn t) ∧
      fStar ≤ cs3vmObj C₁ C₂ (tr.w t) (tr.ξ t) (tr.η t) ∧
      cs3vmObj C₁ C₂ (tr.w t) (tr.ξ t) (tr.η t) ≤ f₀ ∧ IsP6Feasible xL yL xU (tr.Sp t)
        (tr.Sn t) τ M (tr.w t) (tr.b t) (tr.ξ t) (tr.η t) (tr.z t)) ∧
    (∀ {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ},
      IsP6Optimal xL yL xU (tr.Sp T) (tr.Sn T) C₁ C₂ τ M w b ξ η z →
        IsCS3VMOptimal xL yL xU C₁ C₂ τ M w b ξ η (p5ExtendZ (tr.Sp T) (tr.Sn T) z) ∧
        cs3vmObj C₁ C₂ w ξ η = fStar) := by
  intro f₀ M fStar
  have hM_nn : 0 ≤ M := zero_le_one.trans (one_le_bigMBound xL xU f₀)
  have hopt' := isCS3VMOptimal_iff.mp hopt
  let Inv (t : ℕ) : Prop := tr.Sp t ⊆ posUnlabeledSet xU wStar bStar ∧
    tr.Sn t ⊆ negUnlabeledSet xU wStar bStar ∧ Disjoint (tr.Sp t) (tr.Sn t) ∧
    fStar ≤ cs3vmObj C₁ C₂ (tr.w t) (tr.ξ t) (tr.η t) ∧
    cs3vmObj C₁ C₂ (tr.w t) (tr.ξ t) (tr.η t) ≤ f₀ ∧
    IsP6Feasible xL yL xU (tr.Sp t) (tr.Sn t) τ M (tr.w t) (tr.b t) (tr.ξ t) (tr.η t) (tr.z t)
  have hinv : ∀ t ≤ T, Inv t := fun t ht ↦ by
    induction t with
    | zero =>
      refine ⟨tr.init_Sp ▸ Finset.empty_subset _, tr.init_Sn ▸ Finset.empty_subset _,
        tr.init_Sp ▸ tr.init_Sn ▸ Finset.disjoint_empty_left _,
        hopt'.2 _ _ _ _ _ tr.init_feasible, le_rfl, ?_⟩
      rw [tr.init_Sp, tr.init_Sn]
      exact p6Feasible_of_cs3vmFeasible tr.init_feasible (Finset.empty_subset _)
        (Finset.empty_subset _)
    | succ t ih =>
      have ht_lt : t < T := ht
      obtain ⟨hSp_t, hSn_t, hdisj_t, hfStar_t, hft_le, hp6_t⟩ := ih ht_lt.le
      have hstep := tr.step t ht_lt; rw [wircmStep_def] at hstep; dsimp only at hstep
      have hunch (h : tr.w (t + 1) = tr.w t ∧ tr.b (t + 1) = tr.b t ∧ tr.ξ (t + 1) = tr.ξ t ∧
          tr.η (t + 1) = tr.η t ∧ tr.z (t + 1) = tr.z t ∧ tr.Sp (t + 1) = tr.Sp t ∧
          tr.Sn (t + 1) = tr.Sn t) : Inv (t + 1) := by
        dsimp only [Inv]; rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
          h.2.2.2.2.2.2]; exact ⟨hSp_t, hSn_t, hdisj_t, hfStar_t, hft_le, hp6_t⟩
      split_ifs at hstep with hbudget hneg_s hpos_s
      · rcases hstep with ⟨hp5, hdec, hSp_eq, hSn_eq⟩ |
            ⟨hno, hw_eq, hb_eq, hξ_eq, hη_eq, hz_eq, hSp_eq, hSn_eq⟩ | h
        · obtain ⟨b', ξ', hp3', hobj'⟩ := exists_cs3vmFeasible_of_isP5Feasible_le
            hC₁.le hC₂.le hy hdisj_t le_rfl hp5 (hdec.trans hft_le)
          exact ⟨hSp_eq ▸ hSp_t, hSn_eq ▸ hSn_t, hSp_eq ▸ hSn_eq ▸ hdisj_t,
            (hopt'.2 _ _ _ _ _ hp3').trans hobj', hdec.trans hft_le, hSp_eq ▸ hSn_eq ▸
            isP6Feasible_iff.mpr ⟨(isP5Feasible_iff.mp hp5).1,
              isP5Feasible_unlabeled_core hM_nn hp5, (isP5Feasible_iff.mp hp5).2.2.2⟩⟩
        · have hSn_s := hSn_eq ▸ Finset.insert_subset
            (p5_infeasible_le_imp_neg hopt'.1 hfStar_t hSp_t hSn_t hno) hSn_t
          have hSp_s := hSp_eq ▸ hSp_t
          exact ⟨hSp_s, hSn_s, (disjoint_posUnlabeledSet_negUnlabeledSet _ _ _).mono hSp_s hSn_s,
            hw_eq ▸ hξ_eq ▸ hη_eq ▸ hfStar_t, hw_eq ▸ hξ_eq ▸ hη_eq ▸ hft_le,
            hw_eq ▸ hb_eq ▸ hξ_eq ▸ hη_eq ▸ hz_eq ▸ hSp_eq ▸ hSn_eq ▸
              p6Feasible_insert_Sn (tr.s_fresh t ht_lt) hneg_s hp6_t⟩
        · exact hunch h
      · rcases hstep with ⟨hp5, hdec, hSp_eq, hSn_eq⟩ |
            ⟨hno, hw_eq, hb_eq, hξ_eq, hη_eq, hz_eq, hSp_eq, hSn_eq⟩ | h
        · obtain ⟨b', ξ', hp3', hobj'⟩ := exists_cs3vmFeasible_of_isP5PosFeasible_le
            hC₁.le hC₂.le hy hdisj_t le_rfl hp5 (hdec.trans hft_le)
          exact ⟨hSp_eq ▸ hSp_t, hSn_eq ▸ hSn_t, hSp_eq ▸ hSn_eq ▸ hdisj_t,
            (hopt'.2 _ _ _ _ _ hp3').trans hobj', hdec.trans hft_le, hSp_eq ▸ hSn_eq ▸
            isP6Feasible_iff.mpr ⟨(isP5PosFeasible_iff.mp hp5).1,
              isP5PosFeasible_unlabeled_core hM_nn hp5, (isP5PosFeasible_iff.mp hp5).2.2.2⟩⟩
        · have hSp_s := hSp_eq ▸ Finset.insert_subset
            (p5Pos_infeasible_le_imp_pos hopt'.1 hfStar_t hSp_t hSn_t hno) hSp_t
          have hSn_s := hSn_eq ▸ hSn_t
          exact ⟨hSp_s, hSn_s, (disjoint_posUnlabeledSet_negUnlabeledSet _ _ _).mono hSp_s hSn_s,
            hw_eq ▸ hξ_eq ▸ hη_eq ▸ hfStar_t, hw_eq ▸ hξ_eq ▸ hη_eq ▸ hft_le,
            hw_eq ▸ hb_eq ▸ hξ_eq ▸ hη_eq ▸ hz_eq ▸ hSp_eq ▸ hSn_eq ▸
              p6Feasible_insert_Sp (tr.s_fresh t ht_lt) hpos_s hp6_t⟩
        · exact hunch h
      · exact hunch hstep
      · exact hunch hstep
  refine ⟨hinv, fun {w b ξ η z} hp6opt ↦ ?_⟩
  obtain ⟨hSp_T, hSn_T, _⟩ := hinv T le_rfl
  have heq := (theorem_p6_repaired_equivalence hC₁ hC₂ hy hpos hneg hopt
    (bigMBound_mono xL xU (hinv 0 (Nat.zero_le T)).2.2.2.1) hSp_T hSn_T).2 hp6opt
  exact ⟨heq.2.2.1, heq.2.2.2⟩

end WIRCMAlgorithm

end Papers.arxiv_2303_12532
