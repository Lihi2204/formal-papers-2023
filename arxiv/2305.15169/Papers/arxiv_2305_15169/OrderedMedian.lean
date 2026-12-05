/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Concepción Domínguez, Ricardo Gázquez, Juan
   Miguel Morales, Salvador Pineda, "The Cooperative Maximal Covering Location Problem with
   ordered partial attractions", arXiv:2305.15169, https://arxiv.org/abs/2305.15169, DOI:
   https://doi.org/10.1016/j.cor.2024.106782. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2305_15169.Basic
public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Matrix.VonNeumannTrace

import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Tactic.Linarith

/-!
# Ordered Median Evaluation and Assignment Reformulations

Exact evaluation of the ordered median function (OMf) `Φ_λ(u) = ∑_r λ_r u_{(r)}` and its three
optimization formulations appearing in OCMCLP:

1. **Ordered integer assignment `\eqref{OMf}`** (`Papers.arxiv_2305_15169.IsOrderedAssignment`):
   equivalent to `orderedMedian` for arbitrary weight vectors `λ` and attraction vectors `u`.
2. **Unordered binary assignment `\eqref{BL1_OF3}`–`\eqref{BL1_sigmabinary}`**
   (`Papers.arxiv_2305_15169.IsBinaryAssignment`): equivalent to `orderedMedian` whenever `λ` is
   antitone.
3. **Continuous doubly-substochastic assignment
   `\eqref{SingleLevelNoLineal_U}`–`\eqref{SingleLevelNoLineal_sigmacontinuas}`**
   (`Papers.arxiv_2305_15169.IsSubstochasticAssignment`): equivalent to `orderedMedian` whenever
   `λ` is nonnegative and antitone and `u` is nonnegative, proved via
   `Matrix.sum_mul_mul_le_of_isDoublySubstochastic_eq`.

## Main declarations

- **Ordered median & weighted assignment**: `Papers.arxiv_2305_15169.orderedMedian`,
  `Papers.arxiv_2305_15169.assignmentWeightedSum`, `Papers.arxiv_2305_15169.permAssignment`,
  `Papers.arxiv_2305_15169.sortDescAssignment`, `Papers.arxiv_2305_15169.orderedMedian_nonneg`,
  `Papers.arxiv_2305_15169.orderedMedian_mono`,
  `Papers.arxiv_2305_15169.orderedMedian_eq_sum_comp_perm`.
- **Assignment feasibility predicates**: `Papers.arxiv_2305_15169.IsOrderedAssignment`,
  `Papers.arxiv_2305_15169.IsBinaryAssignment`,
  `Papers.arxiv_2305_15169.IsSubstochasticAssignment`,
  `Papers.arxiv_2305_15169.isBinaryAssignment_iff_exists_perm`,
  `Papers.arxiv_2305_15169.IsSubstochasticAssignment.isDoublySubstochastic`,
  `Papers.arxiv_2305_15169.isOrderedAssignment_sortDescAssignment`.
- **Equivalence theorems**:
  `Papers.arxiv_2305_15169.assignmentWeightedSum_eq_orderedMedian_of_isOrderedAssignment`,
  `Papers.arxiv_2305_15169.sSup_isOrderedAssignment_eq_orderedMedian`,
  `Papers.arxiv_2305_15169.assignmentWeightedSum_le_orderedMedian_of_isBinaryAssignment`,
  `Papers.arxiv_2305_15169.sSup_isBinaryAssignment_eq_orderedMedian`,
  `Papers.arxiv_2305_15169.assignmentWeightedSum_le_orderedMedian_of_isSubstochasticAssignment`,
  `Papers.arxiv_2305_15169.sSup_isSubstochasticAssignment_eq_orderedMedian`.

## Source correspondence

Section 2 and proof of Proposition 1 of
`04_arxiv.tex` (`arXiv:2305.15169`):
- `\eqref{BL1_Totalcovering}`: `Papers.arxiv_2305_15169.orderedMedian`.
- `\eqref{OMf}` (`\eqref{OMf_OF3}`–`\eqref{OMf_sigmabinary}`):
  `Papers.arxiv_2305_15169.IsOrderedAssignment`,
  `Papers.arxiv_2305_15169.sSup_isOrderedAssignment_eq_orderedMedian`.
- `\eqref{BL1_OF3}`–`\eqref{BL1_sigmabinary}`: `Papers.arxiv_2305_15169.IsBinaryAssignment`,
  `Papers.arxiv_2305_15169.sSup_isBinaryAssignment_eq_orderedMedian`.
- `\eqref{SingleLevelNoLineal_U}`–`\eqref{SingleLevelNoLineal_sigmacontinuas}`:
  `Papers.arxiv_2305_15169.IsSubstochasticAssignment`,
  `Papers.arxiv_2305_15169.sSup_isSubstochasticAssignment_eq_orderedMedian`.
-/

@[expose] public section

namespace Papers.arxiv_2305_15169

open scoped Matrix
open Optimization

/-! ### 1. Ordered median functional and permutation assignments -/

section OrderedMedianDefs

/-- Ordered median functional `Φ_λ(u) = ∑_{r ∈ 𝒥} λ_r u_{(r)}`, where `u_{(1)} ≥ ... ≥ u_{(|𝒥|)}`
is the decreasing rearrangement `TauCeti.decSort u`. -/
noncomputable def orderedMedian {n : ℕ} (lam u : Fin n → ℝ) : ℝ :=
  ∑ r : Fin n, lam r * TauCeti.decSort u r

theorem orderedMedian_def {n : ℕ} (lam u : Fin n → ℝ) :
    orderedMedian lam u = ∑ r : Fin n, lam r * TauCeti.decSort u r := rfl

@[simp, grind =]
theorem orderedMedian_apply {n : ℕ} (lam u : Fin n → ℝ) :
    orderedMedian lam u = ∑ r : Fin n, lam r * TauCeti.decSort u r := rfl

/-- Linear objective `∑_{j,r} λ_r u_j σ_{jr}` of the assignment formulation of `Φ_λ(u)`. -/
def assignmentWeightedSum {n : ℕ} (lam u : Fin n → ℝ) (σ : Fin n → Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, ∑ r : Fin n, lam r * u j * σ j r

theorem assignmentWeightedSum_def {n : ℕ} (lam u : Fin n → ℝ) (σ : Fin n → Fin n → ℝ) :
    assignmentWeightedSum lam u σ = ∑ j : Fin n, ∑ r : Fin n, lam r * u j * σ j r := rfl

@[simp, grind =]
theorem assignmentWeightedSum_apply {n : ℕ} (lam u : Fin n → ℝ) (σ : Fin n → Fin n → ℝ) :
    assignmentWeightedSum lam u σ = ∑ j : Fin n, ∑ r : Fin n, lam r * u j * σ j r := rfl

/-- Indicator assignment matrix `σ_{jr} = 1` iff `π r = j` for a permutation `π : Perm (Fin n)`. -/
def permAssignment {n : ℕ} (π : Equiv.Perm (Fin n)) (j r : Fin n) : ℝ :=
  if π r = j then 1 else 0

theorem permAssignment_def {n : ℕ} (π : Equiv.Perm (Fin n)) (j r : Fin n) :
    permAssignment π j r = if π r = j then 1 else 0 := rfl

@[simp, grind =]
theorem permAssignment_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (j r : Fin n) :
    permAssignment π j r = if π r = j then 1 else 0 := rfl

/-- Canonical descending-order assignment matrix matching rank `r` to `Tuple.sortDesc u r`. -/
noncomputable def sortDescAssignment {n : ℕ} (u : Fin n → ℝ) : Fin n → Fin n → ℝ :=
  permAssignment (Tuple.sortDesc u)

theorem sortDescAssignment_def {n : ℕ} (u : Fin n → ℝ) :
    sortDescAssignment u = permAssignment (Tuple.sortDesc u) := rfl

/-- Each column of a permutation matrix sums to `1`. -/
theorem sum_permAssignment_left {n : ℕ} (π : Equiv.Perm (Fin n)) (r : Fin n) :
    ∑ j : Fin n, permAssignment π j r = 1 := by
  simp

/-- Each row of a permutation matrix sums to `1`. -/
theorem sum_permAssignment_right {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    ∑ r : Fin n, permAssignment π j r = 1 := by
  rw [Finset.sum_eq_single (π.symm j)]
  · simp
  · intro r _ hne
    have hneq : π r ≠ j := fun h ↦ hne (π.eq_symm_apply.mpr h)
    simp [hneq]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Evaluating `assignmentWeightedSum` on `permAssignment π` gives `∑ r, lam r * u (π r)`. -/
theorem assignmentWeightedSum_permAssignment {n : ℕ} (lam u : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) :
    assignmentWeightedSum lam u (permAssignment π) = ∑ r : Fin n, lam r * u (π r) := by
  rw [assignmentWeightedSum_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single (π r)]
  · simp
  · intro j _ hne
    simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Evaluating `assignmentWeightedSum` on `sortDescAssignment u` equals `orderedMedian lam u`. -/
theorem assignmentWeightedSum_sortDescAssignment {n : ℕ} (lam u : Fin n → ℝ) :
    assignmentWeightedSum lam u (sortDescAssignment u) = orderedMedian lam u := by
  rw [sortDescAssignment_def, assignmentWeightedSum_permAssignment, orderedMedian_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [TauCeti.decSort_eq_comp_sortDesc]; rfl

/-- Nonnegativity of `orderedMedian` when both weights `lam` and values `u` are nonnegative. -/
theorem orderedMedian_nonneg {n : ℕ} {lam u : Fin n → ℝ}
    (hlam : ∀ r, 0 ≤ lam r) (hu : ∀ j, 0 ≤ u j) :
    0 ≤ orderedMedian lam u := by
  refine Finset.sum_nonneg fun r _ ↦ mul_nonneg (hlam r) ?_
  rw [TauCeti.decSort_eq_comp_sortDesc]
  exact hu _

/-- Coordinatewise monotonicity of `orderedMedian` in `u` when weights `lam` are nonnegative. -/
theorem orderedMedian_mono {n : ℕ} {lam u v : Fin n → ℝ}
    (hlam : ∀ r, 0 ≤ lam r) (hle : ∀ j, u j ≤ v j) :
    orderedMedian lam u ≤ orderedMedian lam v :=
  Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (TauCeti.decSort_mono hle r) (hlam r)

/-- Any permutation `π` making `u ∘ π` antitone evaluates `orderedMedian lam u` as
`∑ r, lam r * u (π r)`. -/
theorem orderedMedian_eq_sum_comp_perm {n : ℕ} {lam u : Fin n → ℝ}
    {π : Equiv.Perm (Fin n)} (hanti : Antitone (u ∘ π)) :
    orderedMedian lam u = ∑ r : Fin n, lam r * u (π r) := by
  rw [orderedMedian_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [TauCeti.decSort_eq_comp_sortDesc]
  exact congrArg (lam r * ·)
    (congrFun (Tuple.unique_antitone (Tuple.antitone_sortDesc u) hanti) r)

end OrderedMedianDefs

/-! ### 2. Feasibility predicates for the three assignment formulations -/

section AssignmentPredicates

/-- Ordered binary assignment constraints: column sums `1`, row sums `1`, non-increasing
`u`-weighted column totals, and binary entries. -/
def IsOrderedAssignment {n : ℕ} (u : Fin n → ℝ) (σ : Fin n → Fin n → ℝ) : Prop :=
  (∀ r : Fin n, ∑ j : Fin n, σ j r = 1) ∧
  (∀ j : Fin n, ∑ r : Fin n, σ j r = 1) ∧
  (∀ (r : Fin n), 0 < r.val →
    ∑ j : Fin n, u j * σ j r ≤
      ∑ j : Fin n, u j * σ j ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩) ∧
  (∀ j r : Fin n, IsBinary (σ j r))

theorem isOrderedAssignment_def {n : ℕ} (u : Fin n → ℝ) (σ : Fin n → Fin n → ℝ) :
    IsOrderedAssignment u σ =
      ((∀ r, ∑ j, σ j r = 1) ∧
       (∀ j, ∑ r, σ j r = 1) ∧
       (∀ (r : Fin n), 0 < r.val →
         ∑ j, u j * σ j r ≤
           ∑ j, u j * σ j ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩) ∧
       (∀ j r, IsBinary (σ j r))) := rfl

@[simp, grind =]
theorem isOrderedAssignment_iff {n : ℕ} (u : Fin n → ℝ) (σ : Fin n → Fin n → ℝ) :
    IsOrderedAssignment u σ ↔
      (∀ r, ∑ j, σ j r = 1) ∧
      (∀ j, ∑ r, σ j r = 1) ∧
      (∀ (r : Fin n), 0 < r.val →
        ∑ j, u j * σ j r ≤
          ∑ j, u j * σ j ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩) ∧
      (∀ j r, IsBinary (σ j r)) := Iff.rfl

/-- Unordered binary assignment constraints: column sums `1`, row sums `1`, and binary entries. -/
def IsBinaryAssignment {n : ℕ} (σ : Fin n → Fin n → ℝ) : Prop :=
  (∀ r : Fin n, ∑ j : Fin n, σ j r = 1) ∧
  (∀ j : Fin n, ∑ r : Fin n, σ j r = 1) ∧
  (∀ j r : Fin n, IsBinary (σ j r))

theorem isBinaryAssignment_def {n : ℕ} (σ : Fin n → Fin n → ℝ) :
    IsBinaryAssignment σ =
      ((∀ r, ∑ j, σ j r = 1) ∧ (∀ j, ∑ r, σ j r = 1) ∧ (∀ j r, IsBinary (σ j r))) := rfl

@[simp, grind =]
theorem isBinaryAssignment_iff {n : ℕ} (σ : Fin n → Fin n → ℝ) :
    IsBinaryAssignment σ ↔
      (∀ r, ∑ j, σ j r = 1) ∧ (∀ j, ∑ r, σ j r = 1) ∧ (∀ j r, IsBinary (σ j r)) := Iff.rfl

/-- Continuous doubly-substochastic assignment constraints: column and row sums at most `1`,
and entries in `[0, 1]`. -/
def IsSubstochasticAssignment {n : ℕ} (σ : Fin n → Fin n → ℝ) : Prop :=
  (∀ r : Fin n, ∑ j : Fin n, σ j r ≤ 1) ∧
  (∀ j : Fin n, ∑ r : Fin n, σ j r ≤ 1) ∧
  (∀ j r : Fin n, σ j r ∈ Set.Icc (0 : ℝ) 1)

theorem isSubstochasticAssignment_def {n : ℕ} (σ : Fin n → Fin n → ℝ) :
    IsSubstochasticAssignment σ =
      ((∀ r, ∑ j, σ j r ≤ 1) ∧ (∀ j, ∑ r, σ j r ≤ 1) ∧
       (∀ j r, σ j r ∈ Set.Icc (0 : ℝ) 1)) := rfl

@[simp, grind =]
theorem isSubstochasticAssignment_iff {n : ℕ} (σ : Fin n → Fin n → ℝ) :
    IsSubstochasticAssignment σ ↔
      (∀ r, ∑ j, σ j r ≤ 1) ∧ (∀ j, ∑ r, σ j r ≤ 1) ∧
      (∀ j r, σ j r ∈ Set.Icc (0 : ℝ) 1) := Iff.rfl

/-- Every ordered binary assignment is an unordered binary assignment. -/
theorem IsOrderedAssignment.isBinaryAssignment {n : ℕ} {u : Fin n → ℝ}
    {σ : Fin n → Fin n → ℝ} (h : IsOrderedAssignment u σ) :
    IsBinaryAssignment σ := ⟨h.1, h.2.1, h.2.2.2⟩

/-- Every unordered binary assignment is doubly substochastic. -/
theorem IsBinaryAssignment.isSubstochasticAssignment {n : ℕ} {σ : Fin n → Fin n → ℝ}
    (h : IsBinaryAssignment σ) :
    IsSubstochasticAssignment σ :=
  ⟨fun r ↦ (h.1 r).le, fun j ↦ (h.2.1 j).le, fun j r ↦ (h.2.2 j r).mem_Icc⟩

/-- Any permutation matrix `permAssignment π` satisfies `IsBinaryAssignment`. -/
theorem isBinaryAssignment_permAssignment {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsBinaryAssignment (permAssignment π) :=
  ⟨sum_permAssignment_left π, sum_permAssignment_right π, fun _ _ ↦ isBinary_ite _⟩

private lemma existsUnique_eq_one_of_binary_sum_eq_one {n : ℕ} {v : Fin n → ℝ}
    (hbin : ∀ i, IsBinary (v i)) (hsum : ∑ i, v i = 1) :
    ∃! i : Fin n, v i = 1 := by
  by_contra h
  have hex : ∃ i, v i = 1 := by
    by_contra hno
    push Not at hno
    have h0 : ∀ i, v i = 0 := fun i ↦ (hbin i).eq_zero_of_ne_one (hno i)
    simp [h0] at hsum
  obtain ⟨i₀, hi₀⟩ := hex
  apply h
  refine ⟨i₀, hi₀, fun i hi ↦ ?_⟩
  by_contra hne
  have hpair : v i₀ + v i ≤ ∑ k, v k :=
    Finset.add_le_sum (fun k _ ↦ (hbin k).nonneg) (Finset.mem_univ i₀) (Finset.mem_univ i)
      (Ne.symm hne)
  linarith

/-- Every `IsBinaryAssignment` matrix is the indicator matrix of a unique permutation of `Fin n`. -/
theorem isBinaryAssignment_iff_exists_perm {n : ℕ} (σ : Fin n → Fin n → ℝ) :
    IsBinaryAssignment σ ↔ ∃ π : Equiv.Perm (Fin n), σ = permAssignment π := by
  classical
  refine ⟨fun ⟨hcol, hrow, hbin⟩ ↦ ?_, fun ⟨π, hπ⟩ ↦ hπ ▸ isBinaryAssignment_permAssignment π⟩
  have hcolU : ∀ r, ∃! j, σ j r = 1 := fun r ↦
    existsUnique_eq_one_of_binary_sum_eq_one (fun j ↦ hbin j r) (hcol r)
  have hrowU : ∀ j, ∃! r, σ j r = 1 := fun j ↦
    existsUnique_eq_one_of_binary_sum_eq_one (fun r ↦ hbin j r) (hrow j)
  let f : Fin n → Fin n := fun r ↦ Classical.choose (hcolU r).exists
  let g : Fin n → Fin n := fun j ↦ Classical.choose (hrowU j).exists
  have hf1 : ∀ r, σ (f r) r = 1 := fun r ↦ Classical.choose_spec (hcolU r).exists
  have hg1 : ∀ j, σ j (g j) = 1 := fun j ↦ Classical.choose_spec (hrowU j).exists
  have hfg : ∀ j, f (g j) = j := fun j ↦ (hcolU (g j)).unique (hf1 (g j)) (hg1 j)
  have hgf : ∀ r, g (f r) = r := fun r ↦ (hrowU (f r)).unique (hg1 (f r)) (hf1 r)
  let π : Equiv.Perm (Fin n) := ⟨f, g, hgf, hfg⟩
  refine ⟨π, ?_⟩
  ext j r
  rw [permAssignment_apply]
  change σ j r = if f r = j then 1 else 0
  split_ifs with heq
  · rw [← heq, hf1 r]
  · refine (hbin j r).eq_zero_of_ne_one fun h1 ↦ ?_
    exact heq ((hcolU r).unique (hf1 r) h1)

/-- Bridge between `IsSubstochasticAssignment` and `Matrix.IsDoublySubstochastic`. -/
theorem IsSubstochasticAssignment.isDoublySubstochastic {n : ℕ} {σ : Fin n → Fin n → ℝ}
    (h : IsSubstochasticAssignment σ) :
    (Matrix.of σ).IsDoublySubstochastic :=
  ⟨fun j r ↦ (h.2.2 j r).1, fun j ↦ h.2.1 j, fun r ↦ h.1 r⟩

/-- The canonical descending-order permutation matrix `sortDescAssignment u` satisfies
`IsOrderedAssignment u`. -/
theorem isOrderedAssignment_sortDescAssignment {n : ℕ} (u : Fin n → ℝ) :
    IsOrderedAssignment u (sortDescAssignment u) := by
  refine ⟨sum_permAssignment_left _, sum_permAssignment_right _, fun r hr ↦ ?_,
    fun _ _ ↦ isBinary_ite _⟩
  have hsum : ∀ q : Fin n, ∑ j : Fin n, u j * sortDescAssignment u j q = TauCeti.decSort u q := by
    intro q
    rw [sortDescAssignment_def, Finset.sum_eq_single (Tuple.sortDesc u q)]
    · simp [TauCeti.decSort_eq_comp_sortDesc]
    · intro j _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum r, hsum ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩]
  exact TauCeti.decSort_antitone u (Fin.mk_le_mk.mpr (Nat.sub_le r.val 1))

end AssignmentPredicates

/-! ### 3. Equivalence of ordered median and assignment formulations -/

section AssignmentEquivalence

private lemma antitone_of_step {n : ℕ} {f : Fin n → ℝ}
    (h : ∀ (r : Fin n), 0 < r.val →
      f r ≤ f ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩) :
    Antitone f := by
  intro i j hij
  have hdiff : ∀ d (a b : Fin n), b.val = a.val + d → f b ≤ f a := by
    intro d
    induction d with
    | zero => intro a b heq; obtain rfl := Fin.ext heq; exact le_rfl
    | succ d ih =>
      intro a b heq
      have hb0 : 0 < b.val := by omega
      have hprev := ih a ⟨b.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩ (by simp; omega)
      exact (h b hb0).trans hprev
  exact hdiff (j.val - i.val) i j (Nat.add_sub_cancel' (Fin.le_def.mp hij)).symm

/-- Every ordered binary assignment attains `assignmentWeightedSum lam u σ = orderedMedian lam u`,
for arbitrary `lam` and `u`. -/
theorem assignmentWeightedSum_eq_orderedMedian_of_isOrderedAssignment {n : ℕ}
    (lam u : Fin n → ℝ) {σ : Fin n → Fin n → ℝ} (hσ : IsOrderedAssignment u σ) :
    assignmentWeightedSum lam u σ = orderedMedian lam u := by
  obtain ⟨π, rfl⟩ := (isBinaryAssignment_iff_exists_perm σ).mp hσ.isBinaryAssignment
  have hsum : ∀ q : Fin n, ∑ j : Fin n, u j * permAssignment π j q = u (π q) := fun q ↦ by
    rw [Finset.sum_eq_single (π q)]
    · simp
    · intro j _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hanti : Antitone (u ∘ π) := antitone_of_step fun r hr ↦ by
    simpa [hsum] using hσ.2.2.1 r hr
  rw [assignmentWeightedSum_permAssignment]
  exact (orderedMedian_eq_sum_comp_perm hanti).symm

/-- Supremum of `assignmentWeightedSum lam u` over `IsOrderedAssignment u` equals
`orderedMedian lam u` for arbitrary `lam` and `u`. -/
theorem sSup_isOrderedAssignment_eq_orderedMedian {n : ℕ} (lam u : Fin n → ℝ) :
    sSup (assignmentWeightedSum lam u '' {σ | IsOrderedAssignment u σ}) =
      orderedMedian lam u := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨orderedMedian lam u, sortDescAssignment u,
        isOrderedAssignment_sortDescAssignment u, assignmentWeightedSum_sortDescAssignment lam u⟩ ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact (assignmentWeightedSum_eq_orderedMedian_of_isOrderedAssignment lam u hσ).le
  · refine le_csSup ⟨orderedMedian lam u, ?_⟩
      ⟨sortDescAssignment u, isOrderedAssignment_sortDescAssignment u,
        assignmentWeightedSum_sortDescAssignment lam u⟩
    rintro _ ⟨σ, hσ, rfl⟩
    exact (assignmentWeightedSum_eq_orderedMedian_of_isOrderedAssignment lam u hσ).le

/-- When `lam` is antitone, every `IsBinaryAssignment` has `assignmentWeightedSum lam u σ` at
most `orderedMedian lam u`. -/
theorem assignmentWeightedSum_le_orderedMedian_of_isBinaryAssignment {n : ℕ}
    {lam u : Fin n → ℝ} (hlam : Antitone lam) {σ : Fin n → Fin n → ℝ}
    (hσ : IsBinaryAssignment σ) :
    assignmentWeightedSum lam u σ ≤ orderedMedian lam u := by
  obtain ⟨π, rfl⟩ := (isBinaryAssignment_iff_exists_perm σ).mp hσ
  rw [assignmentWeightedSum_permAssignment, orderedMedian_apply]
  have hmono : Monovary lam (TauCeti.decSort u) := fun r₁ r₂ hlt ↦
    hlam ((TauCeti.decSort_antitone u).reflect_lt hlt).le
  let π' : Equiv.Perm (Fin n) := (Tuple.sortDesc u).symm * π
  have hcomp : ∀ r : Fin n, lam r * u (π r) = lam r * TauCeti.decSort u (π' r) := fun r ↦ by
    rw [TauCeti.decSort_eq_comp_sortDesc]
    simp [π', Function.comp_apply]
  simp_rw [hcomp]
  exact hmono.sum_mul_comp_perm_le_sum_mul

/-- Supremum of `assignmentWeightedSum lam u` over `IsBinaryAssignment` equals
`orderedMedian lam u` whenever `lam` is antitone. -/
theorem sSup_isBinaryAssignment_eq_orderedMedian {n : ℕ} {lam : Fin n → ℝ}
    (hlam : Antitone lam) (u : Fin n → ℝ) :
    sSup (assignmentWeightedSum lam u '' {σ | IsBinaryAssignment σ}) = orderedMedian lam u := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨orderedMedian lam u, sortDescAssignment u,
        (isOrderedAssignment_sortDescAssignment u).isBinaryAssignment,
        assignmentWeightedSum_sortDescAssignment lam u⟩ ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact assignmentWeightedSum_le_orderedMedian_of_isBinaryAssignment hlam hσ
  · refine le_csSup ⟨orderedMedian lam u, ?_⟩
      ⟨sortDescAssignment u, (isOrderedAssignment_sortDescAssignment u).isBinaryAssignment,
        assignmentWeightedSum_sortDescAssignment lam u⟩
    rintro _ ⟨σ, hσ, rfl⟩
    exact assignmentWeightedSum_le_orderedMedian_of_isBinaryAssignment hlam hσ

/-- When `lam` is nonnegative and antitone and `u` is nonnegative, every continuous doubly
substochastic assignment has weighted sum at most `orderedMedian lam u`. -/
theorem assignmentWeightedSum_le_orderedMedian_of_isSubstochasticAssignment {n : ℕ}
    {lam u : Fin n → ℝ} (hlam0 : ∀ r, 0 ≤ lam r) (hlam : Antitone lam) (hu0 : ∀ j, 0 ≤ u j)
    {σ : Fin n → Fin n → ℝ} (hσ : IsSubstochasticAssignment σ) :
    assignmentWeightedSum lam u σ ≤ orderedMedian lam u := by
  let e : Equiv.Perm (Fin n) := Tuple.sortDesc u
  let W : Matrix (Fin n) (Fin n) ℝ := (Matrix.of σ).submatrix e (Equiv.refl (Fin n))
  have hW : W.IsDoublySubstochastic := by
    rw [Matrix.isDoublySubstochastic_submatrix_equiv]
    exact hσ.isDoublySubstochastic
  have hdec0 : ∀ r', 0 ≤ TauCeti.decSort u r' := fun r' ↦ by
    rw [TauCeti.decSort_eq_comp_sortDesc]; exact hu0 (e r')
  have hsum : assignmentWeightedSum lam u σ =
      ∑ r' : Fin n, ∑ r : Fin n, TauCeti.decSort u r' * lam r * W r' r := by
    rw [assignmentWeightedSum_apply]
    refine (Equiv.sum_comp e fun j ↦ ∑ r : Fin n, lam r * u j * σ j r).symm.trans ?_
    refine Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [TauCeti.decSort_eq_comp_sortDesc]
    simp only [W, Matrix.submatrix_apply, Matrix.of_apply, Equiv.refl_apply,
      Function.comp_apply, e]
    ring
  rw [hsum]
  calc ∑ r' : Fin n, ∑ r : Fin n, TauCeti.decSort u r' * lam r * W r' r
      ≤ ∑ r : Fin n, TauCeti.decSort u r * lam r :=
        Matrix.sum_mul_mul_le_of_isDoublySubstochastic_eq hdec0 (TauCeti.decSort_antitone u)
          hlam0 hlam hW
    _ = orderedMedian lam u := by
        rw [orderedMedian_apply]
        exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- Supremum of `assignmentWeightedSum lam u` over `IsSubstochasticAssignment` equals
`orderedMedian lam u` when `lam` is nonnegative antitone and `u` is nonnegative. -/
theorem sSup_isSubstochasticAssignment_eq_orderedMedian {n : ℕ}
    {lam u : Fin n → ℝ} (hlam0 : ∀ r, 0 ≤ lam r) (hlam : Antitone lam) (hu0 : ∀ j, 0 ≤ u j) :
    sSup (assignmentWeightedSum lam u '' {σ | IsSubstochasticAssignment σ}) =
      orderedMedian lam u := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨orderedMedian lam u, sortDescAssignment u,
        (isOrderedAssignment_sortDescAssignment u).isBinaryAssignment.isSubstochasticAssignment,
        assignmentWeightedSum_sortDescAssignment lam u⟩ ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact assignmentWeightedSum_le_orderedMedian_of_isSubstochasticAssignment hlam0 hlam hu0 hσ
  · refine le_csSup ⟨orderedMedian lam u, ?_⟩
      ⟨sortDescAssignment u,
        (isOrderedAssignment_sortDescAssignment u).isBinaryAssignment.isSubstochasticAssignment,
        assignmentWeightedSum_sortDescAssignment lam u⟩
    rintro _ ⟨σ, hσ, rfl⟩
    exact assignmentWeightedSum_le_orderedMedian_of_isSubstochasticAssignment hlam0 hlam hu0 hσ

end AssignmentEquivalence

end Papers.arxiv_2305_15169
