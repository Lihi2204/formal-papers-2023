module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Arpino, Daniil Dmitriev, Nicolo
   Grometto, "Greedy Heuristics and Linear Relaxations for the Random Hitting Set Problem",
   arXiv:2305.05565 (v1), https://arxiv.org/abs/2305.05565v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Binomial

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Foundations of the Random Hitting Set Problem and Relaxations

Combinatorial, optimization, and probabilistic foundations for the Bernoulli random hitting set
problem on binary incidence matrices `Matrix (Fin m) (Fin n) (Fin 2)`:
inclusion sets and degrees (`inclusionSet`, `colDeg`, `rowDeg`, `dMax`); hitting sets, IP/LP
feasible regions and values, fixed-size counts, `k`-regular integrality gaps, and the `3 × 3`
circulant witness (`IsHittingSet`, `ipFeasibleSet`, `lpFeasibleSet`, `valIP`, `valLP`,
`hittingCount`, `circulantTwoThree`); and the i.i.d. Bernoulli matrix model, polynomial-aspect
regime, `w.h.p.` predicate, and sparse/threshold/dense witnesses (`bernoulliMatrixMeasure`,
`colMeasure`, `expectedDMax`, `IsBernoulliHSRegime`, `HoldsWHP`).

## Main declarations

- `Papers.arxiv_2305_05565.inclusionSet`, `Papers.arxiv_2305_05565.colDeg`,
  `Papers.arxiv_2305_05565.rowDeg`, `Papers.arxiv_2305_05565.dMax`
- `Papers.arxiv_2305_05565.IsHittingSet`, `Papers.arxiv_2305_05565.ipFeasibleSet`,
  `Papers.arxiv_2305_05565.lpFeasibleSet`, `Papers.arxiv_2305_05565.valIP`,
  `Papers.arxiv_2305_05565.valLP`, `Papers.arxiv_2305_05565.hittingCount`,
  `Papers.arxiv_2305_05565.valLP_lt_valIP_of_regular_of_not_dvd`,
  `Papers.arxiv_2305_05565.circulantTwoThree`
- `Papers.arxiv_2305_05565.bernoulliMatrixMeasure`, `Papers.arxiv_2305_05565.colMeasure`,
  `Papers.arxiv_2305_05565.expectedDMax`, `Papers.arxiv_2305_05565.IsBernoulliHSRegime`,
  `Papers.arxiv_2305_05565.HoldsWHP`

## Source correspondence

- `arXiv:2305.05565v1`, Sections 1–2 and Section 4.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory unitInterval NNReal ENNReal

namespace Papers.arxiv_2305_05565

/-! ### Section 1: Incidence Matrices, Inclusion Sets, and Degrees -/

section IncidenceAndDegrees

variable {m n : ℕ}
private lemma fin_two_val_eq_ite (a : Fin 2) : a.val = if a = 1 then 1 else 0 := by
  fin_cases a <;> rfl
private lemma fin_two_val_eq_zero_iff (a : Fin 2) : a.val = 0 ↔ a ≠ 1 := by fin_cases a <;> decide

/-- Inclusion set `I_j = {i : A_{i,j} = 1}` of column `j` in a binary `m × n` matrix `A`. -/
def inclusionSet (A : Matrix (Fin m) (Fin n) (Fin 2)) (j : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun i ↦ A i j = 1)
theorem inclusionSet_def (A : Matrix (Fin m) (Fin n) (Fin 2)) (j : Fin n) :
    inclusionSet A j = Finset.univ.filter (fun i ↦ A i j = 1) := by rfl
@[simp, grind =]
theorem mem_inclusionSet_iff {A : Matrix (Fin m) (Fin n) (Fin 2)} {j : Fin n} {i : Fin m} :
    i ∈ inclusionSet A j ↔ A i j = 1 := by simp [inclusionSet]

/-- Column degree `X_j = ∑_i A_{i,j}` of column `j` in `A`. -/
def colDeg (A : Matrix (Fin m) (Fin n) (Fin 2)) (j : Fin n) : ℕ := ∑ i : Fin m, (A i j).val
theorem colDeg_def (A : Matrix (Fin m) (Fin n) (Fin 2)) (j : Fin n) :
    colDeg A j = ∑ i : Fin m, (A i j).val := by rfl
@[simp, grind =]
theorem card_inclusionSet_eq_colDeg (A : Matrix (Fin m) (Fin n) (Fin 2)) (j : Fin n) :
    (inclusionSet A j).card = colDeg A j := by
  simp only [inclusionSet, colDeg, Finset.card_filter, fin_two_val_eq_ite]
/-- Every column degree in an `m × n` binary matrix is at most `m`. -/
theorem colDeg_le (A : Matrix (Fin m) (Fin n) (Fin 2)) (j : Fin n) : colDeg A j ≤ m := by
  rw [← card_inclusionSet_eq_colDeg]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

/-- Row degree `∑_j A_{i,j}` of row `i` in `A`. -/
def rowDeg (A : Matrix (Fin m) (Fin n) (Fin 2)) (i : Fin m) : ℕ := ∑ j : Fin n, (A i j).val
theorem rowDeg_def (A : Matrix (Fin m) (Fin n) (Fin 2)) (i : Fin m) :
    rowDeg A i = ∑ j : Fin n, (A i j).val := by rfl
/-- Row `i` has positive degree iff some column hits row `i`. -/
theorem rowDeg_pos_iff {A : Matrix (Fin m) (Fin n) (Fin 2)} {i : Fin m} :
    0 < rowDeg A i ↔ ∃ j : Fin n, A i j = 1 := by
  rw [rowDeg_def, Nat.pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, forall_true_left, fin_two_val_eq_zero_iff, not_forall, not_not]

/-- Maximum column degree `d_max = max_j colDeg A j` (`0` when `n = 0`). -/
def dMax (A : Matrix (Fin m) (Fin n) (Fin 2)) : ℕ := Finset.univ.sup (colDeg A)
theorem dMax_def (A : Matrix (Fin m) (Fin n) (Fin 2)) : dMax A = Finset.univ.sup (colDeg A) := by
  rfl
/-- Every column degree is bounded above by `dMax A`. -/
theorem colDeg_le_dMax (A : Matrix (Fin m) (Fin n) (Fin 2)) (j : Fin n) : colDeg A j ≤ dMax A :=
  Finset.le_sup (f := colDeg A) (Finset.mem_univ j)
/-- Characterization of upper bounds on `dMax A`. -/
theorem dMax_le_iff {k : ℕ} {A : Matrix (Fin m) (Fin n) (Fin 2)} :
    dMax A ≤ k ↔ ∀ j : Fin n, colDeg A j ≤ k := by simp [dMax_def]
/-- `dMax A` is at most the number of rows `m`. -/
theorem dMax_le_m (A : Matrix (Fin m) (Fin n) (Fin 2)) : dMax A ≤ m :=
  Finset.sup_le fun j _ ↦ colDeg_le A j
/-- When `0 < n`, some column `j` attains `colDeg A j = dMax A`. -/
theorem exists_colDeg_eq_dMax (A : Matrix (Fin m) (Fin n) (Fin 2)) (hn : 0 < n) :
    ∃ j : Fin n, colDeg A j = dMax A :=
  let ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (colDeg A)
  ⟨j, hj.symm⟩
@[simp]
theorem dMax_zero_cols (A : Matrix (Fin m) (Fin 0) (Fin 2)) : dMax A = 0 := by simp [dMax_def]

end IncidenceAndDegrees

/-! ### Section 2: Hitting Sets, Integer Program, LP Relaxation, and Integrality Gap -/

section HittingSetAndRelaxations

variable {m n : ℕ}

/-- `S ⊆ Fin n` is a hitting set of `A` if every row `i` has `A i j = 1` for some `j ∈ S`. -/
def IsHittingSet (A : Matrix (Fin m) (Fin n) (Fin 2)) (S : Finset (Fin n)) : Prop :=
  ∀ i : Fin m, ∃ j ∈ S, A i j = 1
theorem isHittingSet_def (A : Matrix (Fin m) (Fin n) (Fin 2)) (S : Finset (Fin n)) :
    IsHittingSet A S = (∀ i : Fin m, ∃ j ∈ S, A i j = 1) := by rfl
@[simp, grind =]
theorem isHittingSet_iff {A : Matrix (Fin m) (Fin n) (Fin 2)} {S : Finset (Fin n)} :
    IsHittingSet A S ↔ ∀ i : Fin m, ∃ j ∈ S, A i j = 1 := by rfl
/-- Computable decidability of `IsHittingSet A S`. -/
instance instDecidableIsHittingSet (A : Matrix (Fin m) (Fin n) (Fin 2)) (S : Finset (Fin n)) :
    Decidable (IsHittingSet A S) :=
  decidable_of_iff (S.biUnion (inclusionSet A) = Finset.univ)
    (by simp [IsHittingSet, Finset.eq_univ_iff_forall])
/-- Any superset of a hitting set of `A` is a hitting set of `A`. -/
theorem IsHittingSet.mono {A : Matrix (Fin m) (Fin n) (Fin 2)} {S T : Finset (Fin n)}
    (hS : IsHittingSet A S) (hST : S ⊆ T) : IsHittingSet A T :=
  fun i ↦ let ⟨j, hjS, hij⟩ := hS i; ⟨j, hST hjS, hij⟩
/-- `S` is a hitting set of `A` iff `⋃_{j ∈ S} I_j = Finset.univ`. -/
theorem isHittingSet_iff_biUnion_inclusionSet {A : Matrix (Fin m) (Fin n) (Fin 2)}
    {S : Finset (Fin n)} : IsHittingSet A S ↔ S.biUnion (inclusionSet A) = Finset.univ := by
  simp [IsHittingSet, Finset.eq_univ_iff_forall]

/-- Binary feasible set `{x ∈ {0, 1}^n : A x ≥ 1}` of the hitting-set integer program. -/
def ipFeasibleSet (A : Matrix (Fin m) (Fin n) (Fin 2)) : Set (Fin n → ℝ) :=
  {x | (∀ j, x j = 0 ∨ x j = 1) ∧ ∀ i : Fin m, 1 ≤ ∑ j : Fin n, ((A i j).val : ℝ) * x j}
theorem ipFeasibleSet_def (A : Matrix (Fin m) (Fin n) (Fin 2)) : ipFeasibleSet A =
    {x | (∀ j, x j = 0 ∨ x j = 1) ∧ ∀ i : Fin m, 1 ≤ ∑ j : Fin n, ((A i j).val : ℝ) * x j} := by
  rfl
@[simp, grind =]
theorem mem_ipFeasibleSet_iff {A : Matrix (Fin m) (Fin n) (Fin 2)} {x : Fin n → ℝ} :
    x ∈ ipFeasibleSet A ↔
      (∀ j, x j = 0 ∨ x j = 1) ∧ ∀ i : Fin m, 1 ≤ ∑ j : Fin n, ((A i j).val : ℝ) * x j := by rfl

/-- Fractional feasible set `{x ∈ [0, 1]^n : A x ≥ 1}` of the hitting-set LP relaxation. -/
def lpFeasibleSet (A : Matrix (Fin m) (Fin n) (Fin 2)) : Set (Fin n → ℝ) :=
  {x | (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i : Fin m, 1 ≤ ∑ j : Fin n, ((A i j).val : ℝ) * x j}
theorem lpFeasibleSet_def (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    lpFeasibleSet A = {x | (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ i : Fin m, 1 ≤ ∑ j : Fin n, ((A i j).val : ℝ) * x j} := by rfl
@[simp, grind =]
theorem mem_lpFeasibleSet_iff {A : Matrix (Fin m) (Fin n) (Fin 2)} {x : Fin n → ℝ} :
    x ∈ lpFeasibleSet A ↔
      (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i : Fin m, 1 ≤ ∑ j : Fin n, ((A i j).val : ℝ) * x j := by
  rfl

/-- Feasibility predicate for the hitting-set integer program. -/
def IsIPFeasible (A : Matrix (Fin m) (Fin n) (Fin 2)) : Prop := (ipFeasibleSet A).Nonempty
theorem isIPFeasible_def (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    IsIPFeasible A = (ipFeasibleSet A).Nonempty := by rfl

/-- Feasibility predicate for the hitting-set LP relaxation. -/
def IsLPFeasible (A : Matrix (Fin m) (Fin n) (Fin 2)) : Prop := (lpFeasibleSet A).Nonempty
theorem isLPFeasible_def (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    IsLPFeasible A = (lpFeasibleSet A).Nonempty := by rfl
/-- Every IP-feasible vector is LP-feasible. -/
theorem ipFeasibleSet_subset_lpFeasibleSet (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    ipFeasibleSet A ⊆ lpFeasibleSet A :=
  fun _ ⟨hx01, hxrow⟩ ↦ ⟨fun j ↦ by rcases hx01 j with h0 | h1 <;> simp [*], hxrow⟩

/-- Real `{0, 1}` indicator vector of `S : Finset (Fin n)`. -/
def hittingIndicator (S : Finset (Fin n)) : Fin n → ℝ := fun j ↦ if j ∈ S then 1 else 0
theorem hittingIndicator_def (S : Finset (Fin n)) :
    hittingIndicator S = fun j ↦ if j ∈ S then (1 : ℝ) else 0 := by rfl
@[simp, grind =] theorem hittingIndicator_apply (S : Finset (Fin n)) (j : Fin n) :
    hittingIndicator S j = if j ∈ S then 1 else 0 := by rfl
/-- The coordinate sum of `hittingIndicator S` equals `(S.card : ℝ)`. -/
@[grind =] theorem sum_hittingIndicator (S : Finset (Fin n)) :
    (∑ j : Fin n, hittingIndicator S j) = (S.card : ℝ) := by simp [hittingIndicator]
/-- `hittingIndicator S` belongs to `ipFeasibleSet A` if and only if `IsHittingSet A S`. -/
@[grind =] theorem hittingIndicator_mem_ipFeasibleSet_iff {A : Matrix (Fin m) (Fin n) (Fin 2)}
    {S : Finset (Fin n)} : hittingIndicator S ∈ ipFeasibleSet A ↔ IsHittingSet A S := by
  rw [mem_ipFeasibleSet_iff, isHittingSet_iff]
  refine ⟨fun ⟨_, hrow⟩ i ↦ ?_,
    fun hhit ↦ ⟨fun j ↦ by by_cases hj : j ∈ S <;> simp [hj], fun i ↦ ?_⟩⟩
  · by_contra hno; push Not at hno
    have hzero : (∑ j : Fin n, ((A i j).val : ℝ) * hittingIndicator S j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        by_cases hj : j ∈ S
        · simp [hj, (fin_two_val_eq_zero_iff _).mpr (hno j hj)]
        · simp [hj]
    linarith [hrow i]
  · obtain ⟨j₀, hj₀S, hij₀⟩ := hhit i
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        (0 : ℝ) ≤ ((A i j).val : ℝ) * hittingIndicator S j := fun j _ ↦
      mul_nonneg (Nat.cast_nonneg _) (by by_cases hj : j ∈ S <;> simp [hj])
    simpa [hj₀S, hij₀] using Finset.single_le_sum hnn (Finset.mem_univ j₀)
private lemma exists_hittingIndicator_eq_of_mem_ipFeasibleSet
    {A : Matrix (Fin m) (Fin n) (Fin 2)} {x : Fin n → ℝ} (hx : x ∈ ipFeasibleSet A) :
    ∃ S : Finset (Fin n), IsHittingSet A S ∧ x = hittingIndicator S := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun j ↦ x j = 1)
  have hxS : x = hittingIndicator S := by ext j; rcases hx.1 j with h0 | h1 <;> simp [S, *]
  exact ⟨S, hittingIndicator_mem_ipFeasibleSet_iff.mp (hxS ▸ hx), hxS⟩
/-- `IsIPFeasible A` holds iff every row of `A` contains at least one `1`. -/
theorem isIPFeasible_iff_forall_row_exists_one {A : Matrix (Fin m) (Fin n) (Fin 2)} :
    IsIPFeasible A ↔ ∀ i : Fin m, ∃ j : Fin n, A i j = 1 := by
  refine ⟨fun ⟨x, _, hrow⟩ i ↦ ?_, fun hall ↦ ⟨hittingIndicator Finset.univ,
    hittingIndicator_mem_ipFeasibleSet_iff.mpr fun i ↦
      let ⟨j, hj⟩ := hall i; ⟨j, Finset.mem_univ j, hj⟩⟩⟩
  by_contra hno; push Not at hno
  have hzero : (∑ j : Fin n, ((A i j).val : ℝ) * x j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [(fin_two_val_eq_zero_iff _).mpr (hno j)]
  linarith [hrow i]
/-- Computable decidability of `IsIPFeasible A`. -/
instance instDecidableIsIPFeasible (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    Decidable (IsIPFeasible A) :=
  decidable_of_iff (IsHittingSet A Finset.univ)
    (by simp [IsHittingSet, isIPFeasible_iff_forall_row_exists_one])
/-- IP feasibility and LP feasibility coincide on binary incidence matrices. -/
theorem isIPFeasible_iff_isLPFeasible {A : Matrix (Fin m) (Fin n) (Fin 2)} :
    IsIPFeasible A ↔ IsLPFeasible A := by
  refine ⟨fun h ↦ h.mono (ipFeasibleSet_subset_lpFeasibleSet A), fun ⟨x, _, hrow⟩ ↦ ?_⟩
  rw [isIPFeasible_iff_forall_row_exists_one]; intro i
  by_contra hno; push Not at hno
  have hzero : (∑ j : Fin n, ((A i j).val : ℝ) * x j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [(fin_two_val_eq_zero_iff _).mpr (hno j)]
  linarith [hrow i]
/-- `IsIPFeasible A` holds iff `A` admits a hitting set. -/
theorem isIPFeasible_iff_exists_isHittingSet {A : Matrix (Fin m) (Fin n) (Fin 2)} :
    IsIPFeasible A ↔ ∃ S : Finset (Fin n), IsHittingSet A S :=
  ⟨fun ⟨_, hx⟩ ↦ let ⟨S, hS, _⟩ := exists_hittingIndicator_eq_of_mem_ipFeasibleSet hx; ⟨S, hS⟩,
    fun ⟨S, hS⟩ ↦ ⟨hittingIndicator S, hittingIndicator_mem_ipFeasibleSet_iff.mpr hS⟩⟩

/-- Optimal value `val_IP(A)` of the hitting-set integer program in `ℝ≥0∞` (`⊤` if infeasible). -/
noncomputable def valIP (A : Matrix (Fin m) (Fin n) (Fin 2)) : ℝ≥0∞ :=
  ⨅ x ∈ ipFeasibleSet A, ENNReal.ofReal (∑ j, x j)
theorem valIP_def (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    valIP A = ⨅ x ∈ ipFeasibleSet A, ENNReal.ofReal (∑ j, x j) := by rfl

/-- Optimal value `val_LP(A)` of the hitting-set LP relaxation in `ℝ≥0∞` (`⊤` if infeasible). -/
noncomputable def valLP (A : Matrix (Fin m) (Fin n) (Fin 2)) : ℝ≥0∞ :=
  ⨅ x ∈ lpFeasibleSet A, ENNReal.ofReal (∑ j, x j)
theorem valLP_def (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    valLP A = ⨅ x ∈ lpFeasibleSet A, ENNReal.ofReal (∑ j, x j) := by rfl
/-- Upper bound on `valIP A` from any IP-feasible vector `x`. -/
theorem valIP_le_of_mem_ipFeasibleSet {A : Matrix (Fin m) (Fin n) (Fin 2)} {x : Fin n → ℝ}
    (hx : x ∈ ipFeasibleSet A) : valIP A ≤ ENNReal.ofReal (∑ j, x j) := iInf₂_le x hx
/-- Upper bound on `valLP A` from any LP-feasible vector `x`. -/
theorem valLP_le_of_mem_lpFeasibleSet {A : Matrix (Fin m) (Fin n) (Fin 2)} {x : Fin n → ℝ}
    (hx : x ∈ lpFeasibleSet A) : valLP A ≤ ENNReal.ofReal (∑ j, x j) := iInf₂_le x hx
/-- The LP relaxation lower-bounds the integer program (`valLP A ≤ valIP A`). -/
theorem valLP_le_valIP (A : Matrix (Fin m) (Fin n) (Fin 2)) : valLP A ≤ valIP A :=
  le_iInf₂ fun _ hx ↦ valLP_le_of_mem_lpFeasibleSet (ipFeasibleSet_subset_lpFeasibleSet A hx)
/-- `valIP A < ⊤` iff `IsIPFeasible A`. -/
theorem valIP_lt_top_iff {A : Matrix (Fin m) (Fin n) (Fin 2)} : valIP A < ⊤ ↔ IsIPFeasible A := by
  refine ⟨fun hlt ↦ ?_, fun ⟨x, hx⟩ ↦ (valIP_le_of_mem_ipFeasibleSet hx).trans_lt
    ENNReal.ofReal_lt_top⟩
  by_contra hemp; rw [IsIPFeasible, Set.not_nonempty_iff_eq_empty] at hemp
  simp [valIP, hemp] at hlt
/-- `valIP A = ⊤` iff `¬ IsIPFeasible A`. -/
theorem valIP_eq_top_iff {A : Matrix (Fin m) (Fin n) (Fin 2)} : valIP A = ⊤ ↔ ¬ IsIPFeasible A := by
  rw [← valIP_lt_top_iff, lt_top_iff_ne_top, not_not]
/-- `valLP A < ⊤` iff `IsLPFeasible A`. -/
theorem valLP_lt_top_iff {A : Matrix (Fin m) (Fin n) (Fin 2)} : valLP A < ⊤ ↔ IsLPFeasible A := by
  refine ⟨fun hlt ↦ ?_, fun ⟨x, hx⟩ ↦ (valLP_le_of_mem_lpFeasibleSet hx).trans_lt
    ENNReal.ofReal_lt_top⟩
  by_contra hemp; rw [IsLPFeasible, Set.not_nonempty_iff_eq_empty] at hemp
  simp [valLP, hemp] at hlt
/-- `valLP A = ⊤` iff `¬ IsLPFeasible A`. -/
theorem valLP_eq_top_iff {A : Matrix (Fin m) (Fin n) (Fin 2)} : valLP A = ⊤ ↔ ¬ IsLPFeasible A := by
  rw [← valLP_lt_top_iff, lt_top_iff_ne_top, not_not]
/-- Combinatorial formula `valIP A = ⨅ (S : IsHittingSet A S), S.card`. -/
theorem valIP_eq_iInf_isHittingSet (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    valIP A = ⨅ (S : Finset (Fin n)) (_ : IsHittingSet A S), (S.card : ℝ≥0∞) := by
  refine le_antisymm (le_iInf₂ fun S hS ↦ ?_) (le_iInf₂ fun x hx ↦ ?_)
  · simpa using valIP_le_of_mem_ipFeasibleSet (hittingIndicator_mem_ipFeasibleSet_iff.mpr hS)
  · obtain ⟨S, hS, rfl⟩ := exists_hittingIndicator_eq_of_mem_ipFeasibleSet hx
    simpa using (iInf₂_le S hS :
      (⨅ (T : Finset (Fin n)) (_ : IsHittingSet A T), (T.card : ℝ≥0∞)) ≤ S.card)
/-- Upper bound `valIP A ≤ S.card` for any hitting set `S`. -/
theorem valIP_le_card_of_isHittingSet {A : Matrix (Fin m) (Fin n) (Fin 2)} {S : Finset (Fin n)}
    (hS : IsHittingSet A S) : valIP A ≤ (S.card : ℝ≥0∞) := by
  rw [valIP_eq_iInf_isHittingSet]; exact iInf₂_le S hS
/-- When `IsIPFeasible A`, some hitting set `S` attains `(S.card : ℝ≥0∞) = valIP A`. -/
theorem exists_isHittingSet_card_eq_valIP {A : Matrix (Fin m) (Fin n) (Fin 2)}
    (h : IsIPFeasible A) : ∃ S : Finset (Fin n), IsHittingSet A S ∧ (S.card : ℝ≥0∞) = valIP A := by
  obtain ⟨S₀, hS₀⟩ := isIPFeasible_iff_exists_isHittingSet.mp h
  obtain ⟨S, hSH, hmin⟩ := Finset.exists_min_image (Finset.univ.filter (IsHittingSet A)) Finset.card
    ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, hS₀⟩⟩
  have hS : IsHittingSet A S := (Finset.mem_filter.mp hSH).2
  refine ⟨S, hS, le_antisymm ?_ (valIP_le_card_of_isHittingSet hS)⟩
  rw [valIP_eq_iInf_isHittingSet]
  exact le_iInf₂ fun T hT ↦ Nat.cast_le.mpr (hmin T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩))
/-- Compactness of the fractional hitting-set polytope `lpFeasibleSet A`. -/
theorem isCompact_lpFeasibleSet (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    IsCompact (lpFeasibleSet A) := by
  have heq : lpFeasibleSet A = (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) ∩
      ⋂ i : Fin m, {x : Fin n → ℝ | 1 ≤ ∑ j : Fin n, ((A i j).val : ℝ) * x j} := by
    ext x; simp only [lpFeasibleSet, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_iInter fun _ ↦ isClosed_le continuous_const (by fun_prop))
/-- When `IsLPFeasible A`, some `x ∈ lpFeasibleSet A` attains
`ENNReal.ofReal (∑ j, x j) = valLP A`. -/
theorem exists_mem_lpFeasibleSet_eq_valLP {A : Matrix (Fin m) (Fin n) (Fin 2)}
    (h : IsLPFeasible A) : ∃ x ∈ lpFeasibleSet A, ENNReal.ofReal (∑ j, x j) = valLP A := by
  have hcont : Continuous (fun x : Fin n → ℝ ↦ ∑ j : Fin n, x j) := by fun_prop
  obtain ⟨x, hx, hmin⟩ := (isCompact_lpFeasibleSet A).exists_isMinOn h hcont.continuousOn
  exact ⟨x, hx, le_antisymm (le_iInf₂ fun _ hy ↦ ENNReal.ofReal_le_ofReal (hmin hy))
    (valLP_le_of_mem_lpFeasibleSet hx)⟩

/-- Number `Z_k` of hitting sets of `A` of cardinality `k`. -/
def hittingCount (A : Matrix (Fin m) (Fin n) (Fin 2)) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = k ∧ IsHittingSet A S)).card
theorem hittingCount_def (A : Matrix (Fin m) (Fin n) (Fin 2)) (k : ℕ) : hittingCount A k =
      (Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = k ∧ IsHittingSet A S)).card := by rfl
/-- If `k ≤ n` and `valIP A ≤ k`, then `0 < hittingCount A k`. -/
theorem hittingCount_pos_of_valIP_le {k : ℕ} {A : Matrix (Fin m) (Fin n) (Fin 2)}
    (hk : k ≤ n) (hval : valIP A ≤ (k : ℝ≥0∞)) : 0 < hittingCount A k := by
  obtain ⟨S₀, hS₀, hcard₀⟩ := exists_isHittingSet_card_eq_valIP
    (valIP_lt_top_iff.mp (hval.trans_lt (ENNReal.natCast_lt_top k)))
  obtain ⟨S, hS₀S, hScard⟩ := Finset.exists_superset_card_eq
    (Nat.cast_le.mp (hcard₀.trans_le hval)) (by simpa using hk : k ≤ Fintype.card (Fin n))
  rw [hittingCount_def, Finset.card_pos]
  exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hScard, hS₀.mono hS₀S⟩⟩

/-- `3 × 3` `2`-regular circulant matrix with zeros on the diagonal and ones off the diagonal. -/
def circulantTwoThree : Matrix (Fin 3) (Fin 3) (Fin 2) := Matrix.of fun i j ↦ if i = j then 0 else 1
/-- `valLP circulantTwoThree = 3 / 2`, attained at `(1 / 2, 1 / 2, 1 / 2)`. -/
theorem valLP_circulantTwoThree : valLP circulantTwoThree = ENNReal.ofReal (3 / 2) := by
  apply le_antisymm
  · let x : Fin 3 → ℝ := fun _ ↦ 1 / 2
    have hx : x ∈ lpFeasibleSet circulantTwoThree := by
      rw [mem_lpFeasibleSet_iff]; refine ⟨fun _ ↦ by simp [x]; norm_num, fun i ↦ ?_⟩
      rw [Fin.sum_univ_three]; fin_cases i <;> simp [circulantTwoThree, x] <;> norm_num
    refine (valLP_le_of_mem_lpFeasibleSet hx).trans_eq ?_
    congr 1; rw [Fin.sum_univ_three]; norm_num [x]
  · refine le_iInf₂ fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    have h0 := hx.2 0; have h1 := hx.2 1; have h2 := hx.2 2
    simp only [Fin.sum_univ_three, circulantTwoThree, Matrix.of_apply] at h0 h1 h2
    norm_num at h0 h1 h2; rw [Fin.sum_univ_three]; linarith
/-- `valIP circulantTwoThree = 2`. -/
theorem valIP_circulantTwoThree : valIP circulantTwoThree = 2 := by
  apply le_antisymm
  · have hhit : IsHittingSet circulantTwoThree ({0, 1} : Finset (Fin 3)) := by decide
    have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    simpa [hcard] using valIP_le_card_of_isHittingSet hhit
  · rw [valIP_eq_iInf_isHittingSet]
    refine le_iInf₂ fun S hS ↦ ?_
    have h2 : 2 ≤ S.card := by revert hS S; decide
    exact_mod_cast h2
/-- Strict integrality gap: `valLP circulantTwoThree < valIP circulantTwoThree`. -/
theorem valLP_circulantTwoThree_lt_valIP : valLP circulantTwoThree < valIP circulantTwoThree := by
  rw [valLP_circulantTwoThree, valIP_circulantTwoThree,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)


/-- For a `k`-regular `n × n` binary incidence matrix (`0 < k`), the uniform vector
`x_j = 1 / k` attains `valLP A = ENNReal.ofReal (n / k)`. -/
theorem valLP_eq_div_of_regular {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Fin 2)}
    (hk0 : 0 < k) (hrow : ∀ i : Fin n, rowDeg A i = k)
    (hcol : ∀ j : Fin n, colDeg A j = k) :
    valLP A = ENNReal.ofReal ((n : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
  apply le_antisymm
  · let x : Fin n → ℝ := fun _ ↦ 1 / (k : ℝ)
    have hx : x ∈ lpFeasibleSet A := by
      rw [mem_lpFeasibleSet_iff]
      refine ⟨fun _ ↦ ⟨by positivity, div_le_one_of_le₀ hk1 hk_pos.le⟩, fun i ↦ ?_⟩
      have hr : (∑ j : Fin n, ((A i j).val : ℝ) * x j) = (rowDeg A i : ℝ) * (1 / (k : ℝ)) := by
        rw [rowDeg_def, Nat.cast_sum, Finset.sum_mul]
      rw [hr, hrow i]
      field_simp [hk_pos.ne']
      exact le_rfl
    refine (valLP_le_of_mem_lpFeasibleSet hx).trans_eq ?_
    congr 1
    simp only [x, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div]
  · refine le_iInf₂ fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    obtain ⟨_, hxrow⟩ := mem_lpFeasibleSet_iff.mp hx
    have hsum : (n : ℝ) ≤ (k : ℝ) * ∑ j : Fin n, x j := by
      calc
        (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, ((A i j).val : ℝ) * x j :=
          Finset.sum_le_sum fun i _ ↦ hxrow i
        _ = ∑ j : Fin n, x j * (colDeg A j : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [colDeg_def, Nat.cast_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ = (k : ℝ) * ∑ j : Fin n, x j := by
          simp_rw [hcol]; rw [← Finset.sum_mul, mul_comm]
    exact (div_le_iff₀' hk_pos).mpr hsum

/-- Strict integrality gap `valLP A < valIP A` on any `k`-regular `n × n` binary incidence matrix
when `0 < k` and `¬ k ∣ n`. -/
theorem valLP_lt_valIP_of_regular_of_not_dvd {n k : ℕ} {A : Matrix (Fin n) (Fin n) (Fin 2)}
    (hk0 : 0 < k) (hndvd : ¬ k ∣ n)
    (hrow : ∀ i : Fin n, rowDeg A i = k) (hcol : ∀ j : Fin n, colDeg A j = k) :
    valLP A < valIP A := by
  rw [valLP_eq_div_of_regular hk0 hrow hcol]
  by_cases hfeas : IsIPFeasible A
  · obtain ⟨S, hS, hcard⟩ := exists_isHittingSet_card_eq_valIP hfeas
    rw [← hcard, ← ENNReal.ofReal_natCast]
    refine (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr ?_)).mpr ?_
    · by_contra h0
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
      have hn0 : 0 < n := Nat.pos_of_ne_zero fun hn ↦ hndvd (hn ▸ dvd_zero k)
      obtain ⟨j, hj, _⟩ := hS ⟨0, hn0⟩
      simp [hS0] at hj
    · have hle : (n : ℝ) / (k : ℝ) ≤ (S.card : ℝ) := by
        have hx := hittingIndicator_mem_ipFeasibleSet_iff.mpr hS
        have hlp := valLP_le_of_mem_lpFeasibleSet (ipFeasibleSet_subset_lpFeasibleSet A hx)
        rw [valLP_eq_div_of_regular hk0 hrow hcol, sum_hittingIndicator] at hlp
        exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp hlp
      refine lt_of_le_of_ne hle fun heq ↦ hndvd ⟨S.card, ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
      have hmul : (n : ℝ) = (k : ℝ) * (S.card : ℝ) :=
        ((div_eq_iff hk_pos.ne').mp heq).trans (mul_comm _ _)
      exact_mod_cast hmul
  · rw [valIP_eq_top_iff.mpr hfeas]
    exact ENNReal.ofReal_lt_top

end HittingSetAndRelaxations

/-! ### Section 3: Bernoulli Random Matrix Measure, Asymptotic Regime, and `w.h.p.` -/

section BernoulliMatrixModel
/-- Measurable-singleton instance on finite matrices over `Fin k`. -/
scoped instance instMeasurableSingletonClassMatrixFin (m n k : ℕ) :
    MeasurableSingletonClass (Matrix (Fin m) (Fin n) (Fin k)) :=
  inferInstanceAs (MeasurableSingletonClass (Fin m → Fin n → Fin k))
/-- Discrete measurable-space instance on finite matrices over `Fin k`. -/
scoped instance instDiscreteMeasurableSpaceMatrixFin (m n k : ℕ) :
    DiscreteMeasurableSpace (Matrix (Fin m) (Fin n) (Fin k)) :=
  inferInstanceAs (DiscreteMeasurableSpace (Fin m → Fin n → Fin k))

/-- Product Bernoulli measure on `Matrix (Fin m) (Fin n) (Fin 2)` with i.i.d. `Ber(1, 0, p)`
entries. -/
noncomputable def bernoulliMatrixMeasure (m n : ℕ) (p : unitInterval) :
    Measure (Matrix (Fin m) (Fin n) (Fin 2)) :=
  Measure.pi (fun _ : Fin m ↦ Measure.pi (fun _ : Fin n ↦ Ber((1 : Fin 2), 0, p)))
theorem bernoulliMatrixMeasure_def (m n : ℕ) (p : unitInterval) : bernoulliMatrixMeasure m n p =
      Measure.pi (fun _ : Fin m ↦ Measure.pi (fun _ : Fin n ↦ Ber((1 : Fin 2), 0, p))) := by rfl
/-- `bernoulliMatrixMeasure m n p` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliMatrixMeasure (m n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (bernoulliMatrixMeasure m n p) :=
  inferInstanceAs (IsProbabilityMeasure
    (Measure.pi (fun _ : Fin m ↦ Measure.pi (fun _ : Fin n ↦ Ber((1 : Fin 2), 0, p)))))

/-- Single-column product Bernoulli measure on `Fin m → Fin 2`. -/
noncomputable def colMeasure (m : ℕ) (p : unitInterval) : Measure (Fin m → Fin 2) :=
  Measure.pi (fun _ : Fin m ↦ Ber((1 : Fin 2), 0, p))
theorem colMeasure_def (m : ℕ) (p : unitInterval) :
    colMeasure m p = Measure.pi (fun _ : Fin m ↦ Ber((1 : Fin 2), 0, p)) := by rfl
/-- `colMeasure m p` is a probability measure. -/
instance instIsProbabilityMeasureColMeasure (m : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (colMeasure m p) := by rw [colMeasure_def]; infer_instance
/-- Mass of `{1}` under `Ber((1 : Fin 2), 0, p)`. -/
theorem bernoulliMeasure_fin_two_real_singleton_one (p : unitInterval) :
    Ber((1 : Fin 2), 0, p).real ({1} : Set (Fin 2)) = (p : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl (by decide)
/-- Mass of `{0}` under `Ber((1 : Fin 2), 0, p)`. -/
theorem bernoulliMeasure_fin_two_real_singleton_zero (p : unitInterval) :
    Ber((1 : Fin 2), 0, p).real ({0} : Set (Fin 2)) = 1 - (p : ℝ) :=
  bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0) (by decide) rfl
/-- `Fin.val : Fin 2 → ℕ` pushes `Ber((1 : Fin 2), 0, p)` to `Ber((1 : ℕ), 0, p)`. -/
theorem hasLaw_val_bernoulliMeasure_fin_two (p : unitInterval) :
    HasLaw (Fin.val : Fin 2 → ℕ) Ber((1 : ℕ), 0, p) Ber((1 : Fin 2), 0, p) :=
  ⟨Measurable.of_discrete.aemeasurable, by simp⟩
private lemma bernoulliMatrixMeasure_singleton {m n : ℕ} {p : unitInterval}
    (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    bernoulliMatrixMeasure m n p {A} =
      ∏ i : Fin m, ∏ j : Fin n, Ber((1 : Fin 2), 0, p) {A i j} := by
  let μ : Measure (Fin m → Fin n → Fin 2) :=
    Measure.pi (fun _ : Fin m ↦ Measure.pi (fun _ : Fin n ↦ Ber((1 : Fin 2), 0, p)))
  change μ ({Matrix.of.symm A} : Set (Fin m → Fin n → Fin 2)) = _
  rw [Measure.pi_singleton]; exact Finset.prod_congr rfl fun i _ ↦ Measure.pi_singleton _ (A i)
private lemma map_uncurry_bernoulliMatrixMeasure (m n : ℕ) (p : unitInterval) :
    (bernoulliMatrixMeasure m n p).map
        (fun (A : Matrix (Fin m) (Fin n) (Fin 2)) (ij : Fin m × Fin n) ↦ A ij.1 ij.2) =
      Measure.pi (fun _ : Fin m × Fin n ↦ Ber((1 : Fin 2), 0, p)) := by
  apply Measure.ext_of_singleton; intro g
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton g), Measure.pi_singleton]
  have hpre : (fun (A : Matrix (Fin m) (Fin n) (Fin 2)) (ij : Fin m × Fin n) ↦ A ij.1 ij.2) ⁻¹'
      ({g} : Set (Fin m × Fin n → Fin 2)) = {Matrix.of fun i j ↦ g (i, j)} := by
    ext A; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Prod.forall]
    exact ⟨fun h ↦ Matrix.ext fun i j ↦ h i j, fun h i j ↦ by simp [h]⟩
  rw [hpre, bernoulliMatrixMeasure_singleton]
  simpa [Matrix.of_apply] using
    (Fintype.prod_prod_type (fun ij : Fin m × Fin n ↦ Ber((1 : Fin 2), 0, p) {g ij})).symm
private lemma map_col_bernoulliMatrixMeasure (m n : ℕ) (p : unitInterval) :
    (bernoulliMatrixMeasure m n p).map
        (fun (A : Matrix (Fin m) (Fin n) (Fin 2)) (j : Fin n) (i : Fin m) ↦ A i j) =
      Measure.pi (fun _ : Fin n ↦ Measure.pi (fun _ : Fin m ↦ Ber((1 : Fin 2), 0, p))) := by
  apply Measure.ext_of_singleton; intro B
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton B), Measure.pi_singleton]
  have hpre : (fun (A : Matrix (Fin m) (Fin n) (Fin 2)) (j : Fin n) (i : Fin m) ↦ A i j) ⁻¹'
      ({B} : Set (Fin n → Fin m → Fin 2)) = {Matrix.of fun i j ↦ B j i} := by
    ext A; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
    exact ⟨fun h ↦ Matrix.ext fun i j ↦ h j i, fun h j i ↦ by simp [h]⟩
  rw [hpre, bernoulliMatrixMeasure_singleton]
  simp only [Matrix.of_apply, Measure.pi_singleton]; exact Finset.prod_comm
/-- Each entry `A i j` has law `Ber((1 : Fin 2), 0, p)` under `bernoulliMatrixMeasure m n p`. -/
theorem hasLaw_entry (m n : ℕ) (p : unitInterval) (i : Fin m) (j : Fin n) :
    HasLaw (fun A : Matrix (Fin m) (Fin n) (Fin 2) ↦ A i j) Ber((1 : Fin 2), 0, p)
      (bernoulliMatrixMeasure m n p) := by
  simpa [Function.comp_def] using
    ((measurePreserving_eval (fun _ : Fin m × Fin n ↦ Ber((1 : Fin 2), 0, p)) (i, j)).hasLaw).comp
      ⟨Measurable.of_discrete.aemeasurable, map_uncurry_bernoulliMatrixMeasure m n p⟩
/-- Mutual independence of all entries `(i, j) ↦ A i j` under `bernoulliMatrixMeasure m n p`. -/
theorem iIndepFun_entry (m n : ℕ) (p : unitInterval) :
    iIndepFun (fun (ij : Fin m × Fin n) (A : Matrix (Fin m) (Fin n) (Fin 2)) ↦ A ij.1 ij.2)
      (bernoulliMatrixMeasure m n p) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun _ ↦ Measurable.of_discrete.aemeasurable),
    map_uncurry_bernoulliMatrixMeasure]
  congr 1; ext ij : 1; exact ((hasLaw_entry m n p ij.1 ij.2).map_eq).symm
/-- Each column `A ↦ (fun i ↦ A i j)` has law
`Measure.pi fun _ : Fin m ↦ Ber((1 : Fin 2), 0, p)`. -/
theorem hasLaw_col (m n : ℕ) (p : unitInterval) (j : Fin n) :
    HasLaw (fun (A : Matrix (Fin m) (Fin n) (Fin 2)) (i : Fin m) ↦ A i j)
      (Measure.pi fun _ : Fin m ↦ Ber((1 : Fin 2), 0, p)) (bernoulliMatrixMeasure m n p) := by
  simpa [Function.comp_def] using ((measurePreserving_eval
      (fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ Ber((1 : Fin 2), 0, p)) j).hasLaw).comp
      ⟨Measurable.of_discrete.aemeasurable, map_col_bernoulliMatrixMeasure m n p⟩
/-- Mutual independence of all columns `j ↦ (fun i ↦ A i j)` under
`bernoulliMatrixMeasure m n p`. -/
theorem iIndepFun_col (m n : ℕ) (p : unitInterval) :
    iIndepFun (fun (j : Fin n) (A : Matrix (Fin m) (Fin n) (Fin 2)) (i : Fin m) ↦ A i j)
      (bernoulliMatrixMeasure m n p) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun _ ↦ Measurable.of_discrete.aemeasurable),
    map_col_bernoulliMatrixMeasure]
  congr 1; ext j : 1; exact ((hasLaw_col m n p j).map_eq).symm
/-- Single-column slice law: on `colMeasure m p`, the count of ones in `U` has law
`Bin(U.card, p)`. -/
theorem hasLaw_card_filter_colMeasure (m : ℕ) (p : unitInterval) (U : Finset (Fin m)) :
    HasLaw (fun c : Fin m → Fin 2 ↦ (Finset.univ.filter fun i : Fin m ↦ i ∈ U ∧ c i = 1).card)
      Bin(U.card, p) (colMeasure m p) := by
  rw [colMeasure_def]
  have hindep : iIndepFun (fun (x : ↥U) (c : Fin m → Fin 2) ↦ (c x.1).val)
      (Measure.pi fun _ : Fin m ↦ Ber((1 : Fin 2), 0, p)) := by
    simpa [Function.comp_def] using ((iIndepFun_pi (μ := fun _ : Fin m ↦ Ber((1 : Fin 2), 0, p))
        fun _ ↦ aemeasurable_id).precomp Subtype.val_injective).comp
        (fun _ ↦ Fin.val) (fun _ ↦ Measurable.of_discrete)
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep fun x ↦ by
    simpa [Function.comp_def] using (hasLaw_val_bernoulliMeasure_fin_two p).comp
      ((measurePreserving_eval (fun _ : Fin m ↦ Ber((1 : Fin 2), 0, p)) x.1).hasLaw)
  rw [Fintype.card_coe] at hsum
  have hfun : (fun c : Fin m → Fin 2 ↦ ∑ x : ↥U, (c x.1).val) =
      (fun c : Fin m → Fin 2 ↦ (Finset.univ.filter fun i : Fin m ↦ i ∈ U ∧ c i = 1).card) := by
    ext c
    rw [show (Finset.univ.filter fun i : Fin m ↦ i ∈ U ∧ c i = 1) = U.filter (c · = 1) by
      ext i; simp, Finset.card_filter, Finset.sum_coe_sort U (fun i ↦ (c i).val)]
    exact Finset.sum_congr rfl fun i _ ↦ fin_two_val_eq_ite (c i)
  rwa [hfun] at hsum
/-- On `bernoulliMatrixMeasure m n p`, `(inclusionSet A j ∩ U).card` has law `Bin(U.card, p)`. -/
theorem hasLaw_card_inclusionSet_inter (m n : ℕ) (p : unitInterval) (j : Fin n)
    (U : Finset (Fin m)) :
    HasLaw (fun A : Matrix (Fin m) (Fin n) (Fin 2) ↦ (inclusionSet A j ∩ U).card)
      Bin(U.card, p) (bernoulliMatrixMeasure m n p) := by
  have hcomp := (hasLaw_card_filter_colMeasure m p U).comp
    (by rw [colMeasure_def]; exact hasLaw_col m n p j)
  have hfun : ((fun c : Fin m → Fin 2 ↦ (Finset.univ.filter fun i : Fin m ↦ i ∈ U ∧ c i = 1).card) ∘
      fun (A : Matrix (Fin m) (Fin n) (Fin 2)) (i : Fin m) ↦ A i j) =
      (fun A : Matrix (Fin m) (Fin n) (Fin 2) ↦ (inclusionSet A j ∩ U).card) := by
    ext A; simp only [Function.comp_apply]; congr 1; ext i; simp [and_comm]
  rwa [hfun] at hcomp
/-- Mutual independence of `(inclusionSet A j ∩ U).card` across columns `j : Fin n`. -/
theorem iIndepFun_card_inclusionSet_inter (m n : ℕ) (p : unitInterval) (U : Finset (Fin m)) :
    iIndepFun (fun (j : Fin n) (A : Matrix (Fin m) (Fin n) (Fin 2)) ↦ (inclusionSet A j ∩ U).card)
      (bernoulliMatrixMeasure m n p) := by
  have h := (iIndepFun_col m n p).comp (fun (_ : Fin n) (c : Fin m → Fin 2) ↦
      (Finset.univ.filter fun i : Fin m ↦ i ∈ U ∧ c i = 1).card) (fun _ ↦ Measurable.of_discrete)
  have hfun : (fun (j : Fin n) (A : Matrix (Fin m) (Fin n) (Fin 2)) ↦
      (Finset.univ.filter fun i : Fin m ↦ i ∈ U ∧ A i j = 1).card) =
      (fun (j : Fin n) (A : Matrix (Fin m) (Fin n) (Fin 2)) ↦ (inclusionSet A j ∩ U).card) := by
    ext j A; congr 1; ext i; simp [and_comm]
  simpa [Function.comp_def, hfun] using h
/-- Each column degree `colDeg A j` has law `Bin(m, p)` under `bernoulliMatrixMeasure m n p`. -/
theorem hasLaw_colDeg (m n : ℕ) (p : unitInterval) (j : Fin n) :
    HasLaw (fun A : Matrix (Fin m) (Fin n) (Fin 2) ↦ colDeg A j) Bin(m, p)
      (bernoulliMatrixMeasure m n p) := by
  simpa [Finset.inter_univ, card_inclusionSet_eq_colDeg, Finset.card_fin] using
    hasLaw_card_inclusionSet_inter m n p j Finset.univ
/-- Mutual independence of `colDeg A j` across `j : Fin n`. -/
theorem iIndepFun_colDeg (m n : ℕ) (p : unitInterval) :
    iIndepFun (fun (j : Fin n) (A : Matrix (Fin m) (Fin n) (Fin 2)) ↦ colDeg A j)
      (bernoulliMatrixMeasure m n p) := by
  simpa [Function.comp_def, colDeg_def] using
    (iIndepFun_col m n p).comp (fun (_ : Fin n) (c : Fin m → Fin 2) ↦ ∑ i : Fin m, (c i).val)
      (fun _ ↦ Measurable.of_discrete)
/-- Each row degree `rowDeg A i` has law `Bin(n, p)` under `bernoulliMatrixMeasure m n p`. -/
theorem hasLaw_rowDeg (m n : ℕ) (p : unitInterval) (i : Fin m) :
    HasLaw (fun A : Matrix (Fin m) (Fin n) (Fin 2) ↦ rowDeg A i) Bin(n, p)
      (bernoulliMatrixMeasure m n p) := by
  have hrow : HasLaw (fun (A : Matrix (Fin m) (Fin n) (Fin 2)) (j : Fin n) ↦ A i j)
      (colMeasure n p) (bernoulliMatrixMeasure m n p) := by
    rw [colMeasure_def, bernoulliMatrixMeasure_def]
    exact (measurePreserving_eval
      (fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ Ber((1 : Fin 2), 0, p)) i).hasLaw
  have hcomp := (hasLaw_card_filter_colMeasure n p Finset.univ).comp hrow
  rw [Finset.card_fin n] at hcomp
  have hfun : ((fun c : Fin n → Fin 2 ↦
        (Finset.univ.filter fun j : Fin n ↦ j ∈ (Finset.univ : Finset (Fin n)) ∧ c j = 1).card) ∘
      fun (A : Matrix (Fin m) (Fin n) (Fin 2)) (j : Fin n) ↦ A i j) =
      (fun A : Matrix (Fin m) (Fin n) (Fin 2) ↦ rowDeg A i) := by
    ext A; simp only [Function.comp_apply, Finset.mem_univ, true_and, Finset.card_filter,
      rowDeg_def]
    exact Finset.sum_congr rfl fun j _ ↦ (fin_two_val_eq_ite (A i j)).symm
  rwa [hfun] at hcomp

/-- Expected maximum column degree `𝔼[d_max]` under `bernoulliMatrixMeasure m n p`. -/
noncomputable def expectedDMax (m n : ℕ) (p : unitInterval) : ℝ :=
  ∫ A, (dMax A : ℝ) ∂bernoulliMatrixMeasure m n p
theorem expectedDMax_def (m n : ℕ) (p : unitInterval) :
    expectedDMax m n p = ∫ A, (dMax A : ℝ) ∂bernoulliMatrixMeasure m n p := by rfl
/-- Nonnegativity `0 ≤ expectedDMax m n p`. -/
theorem expectedDMax_nonneg (m n : ℕ) (p : unitInterval) : 0 ≤ expectedDMax m n p :=
  integral_nonneg fun A ↦ Nat.cast_nonneg (dMax A)
/-- Upper bound `expectedDMax m n p ≤ m`. -/
theorem expectedDMax_le_m (m n : ℕ) (p : unitInterval) : expectedDMax m n p ≤ m :=
  (integral_mono Integrable.of_finite (integrable_const (m : ℝ))
    fun A ↦ Nat.cast_le.mpr (dMax_le_m A)).trans_eq (by simp)

/-- Standing polynomial-aspect Bernoulli hitting-set regime (`m = poly(n)`, `δ ∈ (0, 1)`,
`n^{-δ} ≤ p ≤ 1 / 2` eventually). -/
def IsBernoulliHSRegime (m : ℕ → ℕ) (p : ℕ → unitInterval) (δ : ℝ) : Prop :=
  (∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ᶠ n : ℕ in Filter.atTop, c * (n : ℝ) ^ c ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ C * (n : ℝ) ^ C) ∧
    δ ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ᶠ n : ℕ in Filter.atTop, 1 / (n : ℝ) ^ δ ≤ (p n : ℝ) ∧ (p n : ℝ) ≤ 1 / 2
theorem isBernoulliHSRegime_def (m : ℕ → ℕ) (p : ℕ → unitInterval) (δ : ℝ) :
    IsBernoulliHSRegime m p δ = ((∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
          ∀ᶠ n : ℕ in Filter.atTop, c * (n : ℝ) ^ c ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ C * (n : ℝ) ^ C) ∧
        δ ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ᶠ n : ℕ in Filter.atTop, 1 / (n : ℝ) ^ δ ≤ (p n : ℝ) ∧ (p n : ℝ) ≤ 1 / 2) := by rfl
/-- Positivity `0 < δ` in `IsBernoulliHSRegime m p δ`. -/
theorem IsBernoulliHSRegime.δ_pos {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ}
    (h : IsBernoulliHSRegime m p δ) : 0 < δ := h.2.1.1
/-- Strict bound `δ < 1` in `IsBernoulliHSRegime m p δ`. -/
theorem IsBernoulliHSRegime.δ_lt_one {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ}
    (h : IsBernoulliHSRegime m p δ) : δ < 1 := h.2.1.2
/-- Eventual positivity `0 < p n` in `IsBernoulliHSRegime m p δ`. -/
theorem IsBernoulliHSRegime.eventually_p_pos {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ}
    (h : IsBernoulliHSRegime m p δ) : ∀ᶠ n : ℕ in Filter.atTop, 0 < (p n : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop 1, h.2.2] with n hn hp
  exact (div_pos one_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn) δ)).trans_le hp.1
/-- Eventual positivity `0 < m n` in `IsBernoulliHSRegime m p δ`. -/
theorem IsBernoulliHSRegime.eventually_m_pos {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ}
    (h : IsBernoulliHSRegime m p δ) : ∀ᶠ n : ℕ in Filter.atTop, 0 < m n := by
  obtain ⟨c, hc, _, _, hm⟩ := h.1
  filter_upwards [Filter.eventually_ge_atTop 1, hm] with n hn hmn
  exact_mod_cast (mul_pos hc (Real.rpow_pos_of_pos (by exact_mod_cast hn) c)).trans_le hmn.1
/-- Divergence `m n → ∞` in `IsBernoulliHSRegime m p δ`. -/
theorem IsBernoulliHSRegime.tendsto_m_atTop {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ}
    (h : IsBernoulliHSRegime m p δ) : Filter.Tendsto m Filter.atTop Filter.atTop := by
  obtain ⟨c, hc, _, _, hm⟩ := h.1
  exact tendsto_natCast_atTop_iff.mp (Filter.tendsto_atTop_mono' Filter.atTop
    (hm.mono fun _ hn ↦ hn.1)
    (Filter.Tendsto.const_mul_atTop hc ((tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop)))
/-- Divergence `n * p n → ∞` in `IsBernoulliHSRegime m p δ`. -/
theorem IsBernoulliHSRegime.tendsto_np_atTop {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ}
    (h : IsBernoulliHSRegime m p δ) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    ((tendsto_rpow_atTop (sub_pos.mpr h.δ_lt_one)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [Filter.eventually_ge_atTop 1, h.2.2] with n hn hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmul : (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ δ = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
  exact ((eq_div_of_mul_eq (Real.rpow_pos_of_pos hn_pos δ).ne' hmul).trans
    (mul_one_div _ _).symm).le.trans (mul_le_mul_of_nonneg_left hp.1 hn_pos.le)

/-- Polynomial high-probability predicate (`w.h.p.`): `∃ c > 0`, `(μ n).real (E n) ≥ 1 - n^{-c}`
eventually. -/
def HoldsWHP {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (E : ∀ n, Set (Ω n)) : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, 1 - (n : ℝ) ^ (-c) ≤ (μ n).real (E n)
theorem holdsWHP_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (E : ∀ n, Set (Ω n)) :
    HoldsWHP μ E =
      (∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, 1 - (n : ℝ) ^ (-c) ≤ (μ n).real (E n)) := by rfl
private lemma two_le_rpow_quarter {n : ℕ} (hn : 16 ≤ n) : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
  have h16 : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  exact h16.le.trans (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by norm_num))

/-- Explicit probability schedule `p(n) = n^{-1/4}` for `n ≥ 16` (`1 / 2` for `n < 16`). -/
noncomputable def pQuarterWitness (n : ℕ) : unitInterval :=
  ⟨if n < 16 then (1 / 2 : ℝ) else 1 / (n : ℝ) ^ (1 / 4 : ℝ), by
    split_ifs with hn
    · constructor <;> norm_num
    · exact ⟨by positivity,
        (one_div_le_one_div_of_le (by norm_num) (two_le_rpow_quarter (not_lt.mp hn))).trans
          (by norm_num)⟩⟩
private lemma isBernoulliHSRegime_of_pQuarter {m : ℕ → ℕ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hm : ∀ᶠ n : ℕ in Filter.atTop, c * (n : ℝ) ^ c ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ C * (n : ℝ) ^ C) :
    IsBernoulliHSRegime m pQuarterWitness (1 / 4) ∧ (1 / 4 : ℝ) < 1 / 2 := by
  refine ⟨⟨⟨c, hc, C, hC, hm⟩, by norm_num [Set.mem_Ioo], ?_⟩, by norm_num⟩
  filter_upwards [Filter.eventually_ge_atTop 16] with n hn
  have heq : (pQuarterWitness n : ℝ) = 1 / (n : ℝ) ^ (1 / 4 : ℝ) := by
    simp [pQuarterWitness, not_lt.mpr hn]
  exact ⟨heq.symm.le, heq ▸ one_div_le_one_div_of_le (by norm_num) (two_le_rpow_quarter hn)⟩
private lemma one_le_log_of_ge_sixteen {n : ℕ} (hn : 16 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (Real.log_exp 1).symm.le.trans
    (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))

/-- Explicit sparse-regime row schedule `m(n) = ⌈n^{1/8}⌉₊`. -/
noncomputable def mSparseWitness (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (1 / 8 : ℝ)⌉₊

/-- Explicit threshold-regime row schedule `m(n) = ⌈n^{1/4} log n⌉₊`. -/
noncomputable def mThresholdWitness (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ)⌉₊

/-- Explicit dense-regime row schedule `m(n) = n^2`. -/
def mDenseWitness (n : ℕ) : ℕ := n ^ 2
/-- Intended-domain sparse witness (`δ = 1 / 4 < 1 / 2` and `m p / log n → 0`). -/
theorem isBernoulliHSRegime_sparse_witness :
    IsBernoulliHSRegime mSparseWitness pQuarterWitness (1 / 4) ∧ (1 / 4 : ℝ) < 1 / 2 ∧
      Filter.Tendsto (fun n : ℕ ↦ (mSparseWitness n : ℝ) * (pQuarterWitness n : ℝ) / Real.log n)
        Filter.atTop (nhds 0) := by
  have hreg := isBernoulliHSRegime_of_pQuarter (m := mSparseWitness) (c := 1 / 8) (C := 2)
    (by norm_num) (by norm_num) (by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have := Nat.le_ceil ((n : ℝ) ^ (1 / 8 : ℝ))
      have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ (1 / 8 : ℝ))).le
      have := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 8 : ℝ) ≤ 2)
      have := Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 2)
      exact ⟨by unfold mSparseWitness; linarith, by unfold mSparseWitness; linarith⟩)
  have hup : Filter.Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-(1 / 8 : ℝ))) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      tendsto_natCast_atTop_atTop).const_mul 2
  refine ⟨hreg.1, hreg.2, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 16] with n hn
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg _))
      (lt_of_lt_of_le one_pos (one_le_log_of_ge_sixteen hn)).le
  · filter_upwards [Filter.eventually_ge_atTop 16] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn1
    have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ (1 / 8 : ℝ))).le
    have h1r := Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 1 / 8)
    have hm_le : (mSparseWitness n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 8 : ℝ) := by
      unfold mSparseWitness; linarith
    have hp : (pQuarterWitness n : ℝ) = 1 / (n : ℝ) ^ (1 / 4 : ℝ) := by
      simp [pQuarterWitness, not_lt.mpr hn]
    have hsub : (1 / 8 : ℝ) + -(1 / 4 : ℝ) = -(1 / 8 : ℝ) := by norm_num
    have hexp : (2 * (n : ℝ) ^ (1 / 8 : ℝ)) * (1 / (n : ℝ) ^ (1 / 4 : ℝ)) =
        2 * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [one_div ((n : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_neg hn_pos.le, mul_assoc,
        ← Real.rpow_add hn_pos, hsub]
    refine (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg _))
      one_pos (one_le_log_of_ge_sixteen hn)).trans ?_
    rw [div_one, hp]; exact (mul_le_mul_of_nonneg_right hm_le (by positivity)).trans_eq hexp
/-- Intended-domain threshold witness (`δ = 1 / 4 < 1 / 2` and `log n ≤ m p ≤ 2 log n`). -/
theorem isBernoulliHSRegime_threshold_witness :
    IsBernoulliHSRegime mThresholdWitness pQuarterWitness (1 / 4) ∧ (1 / 4 : ℝ) < 1 / 2 ∧
      ∀ᶠ n : ℕ in Filter.atTop, Real.log n ≤ (mThresholdWitness n : ℝ) * (pQuarterWitness n : ℝ) ∧
        (mThresholdWitness n : ℝ) * (pQuarterWitness n : ℝ) ≤ 2 * Real.log n := by
  have hreg := isBernoulliHSRegime_of_pQuarter (m := mThresholdWitness) (c := 1 / 4) (C := 2)
    (by norm_num) (by norm_num) (by
      filter_upwards [Filter.eventually_ge_atTop 16] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn1
      have hlog1 := one_le_log_of_ge_sixteen hn
      have hlog_le : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
      have hle_m : (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n ≤ mThresholdWitness n := Nat.le_ceil _
      have hm_le : (mThresholdWitness n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hr1 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ n := by
        simpa using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
      have hup_prod : (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n ≤ (n : ℝ) ^ (2 : ℝ) := by
        rw [Real.rpow_two, sq]; exact mul_le_mul hr1 hlog_le (by positivity) hn_pos.le
      have hr_nn : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
      have := Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 2)
      exact ⟨by nlinarith, by linarith⟩)
  refine ⟨hreg.1, hreg.2, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 16] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hr_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hle_m : (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n ≤ mThresholdWitness n := Nat.le_ceil _
  have hceil : (mThresholdWitness n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 1 / 4)) (one_le_log_of_ge_sixteen hn)
  have hm_le : (mThresholdWitness n : ℝ) ≤ 2 * ((n : ℝ) ^ (1 / 4 : ℝ) * Real.log n) := by linarith
  have hp : (pQuarterWitness n : ℝ) = 1 / (n : ℝ) ^ (1 / 4 : ℝ) := by
    simp [pQuarterWitness, not_lt.mpr hn]
  rw [hp]
  exact ⟨(by field_simp [hr_pos.ne'] : Real.log (n : ℝ) = _).le.trans
      (mul_le_mul_of_nonneg_right hle_m (by positivity)),
    (mul_le_mul_of_nonneg_right hm_le (by positivity)).trans_eq (by field_simp [hr_pos.ne'])⟩
/-- Intended-domain dense witness (`δ = 1 / 4 < 1 / 2` and `m p / log n → ∞`). -/
theorem isBernoulliHSRegime_dense_witness :
    IsBernoulliHSRegime mDenseWitness pQuarterWitness (1 / 4) ∧ (1 / 4 : ℝ) < 1 / 2 ∧
      Filter.Tendsto (fun n : ℕ ↦ (mDenseWitness n : ℝ) * (pQuarterWitness n : ℝ) / Real.log n)
        Filter.atTop Filter.atTop := by
  have hreg := isBernoulliHSRegime_of_pQuarter (m := mDenseWitness) (c := 1) (C := 2)
    (by norm_num) (by norm_num) (by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      simp only [mDenseWitness, Nat.cast_pow, Real.rpow_one, Real.rpow_two, one_mul]
      exact ⟨by nlinarith, by nlinarith⟩)
  have hlow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 4 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
  refine ⟨hreg.1, hreg.2, Filter.tendsto_atTop_mono' Filter.atTop ?_ hlow⟩
  filter_upwards [Filter.eventually_ge_atTop 16] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log n := lt_of_lt_of_le one_pos (one_le_log_of_ge_sixteen hn)
  have hlog_le : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  have hr_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hp : (pQuarterWitness n : ℝ) = 1 / (n : ℝ) ^ (1 / 4 : ℝ) := by
    simp [pQuarterWitness, not_lt.mpr hn]
  have hsum : (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = n := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hid : (n : ℝ) ^ (3 / 4 : ℝ) = ((n : ℝ) ^ 2 * (1 / (n : ℝ) ^ (1 / 4 : ℝ))) / n := by
    field_simp [hn_pos.ne', hr_pos.ne']; nlinarith
  rw [hid, mDenseWitness, Nat.cast_pow, hp]
  exact div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le

end BernoulliMatrixModel

end Papers.arxiv_2305_05565
