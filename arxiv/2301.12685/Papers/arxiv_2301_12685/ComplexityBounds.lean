module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Bijoy Das, Aditya Ramamoorthy,
   David J. Love, Christopher G. Brinton, "Distributed Matrix Computations with Low-weight
   Encodings", arXiv:2301.12685 (v1), https://arxiv.org/abs/2301.12685v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Probability.Copula.Measure
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2301_12685.HeterogeneousMatrixMatrix
public import Papers.arxiv_2301_12685.HeterogeneousMatrixVector
public import Papers.arxiv_2301_12685.MatrixMatrix
public import Papers.arxiv_2301_12685.MatrixVector
public import Papers.arxiv_2301_12685.RandomCoefficients

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin

/-!
# Spectral Condition Number, Trial Complexity, and Decoding Cost

This module formalizes Section V-B, Remark 5, and the analytical condition-number,
trial-complexity, and heterogeneous partition benchmarks from Section VI of Anindya Bijoy Das,
Aditya Ramamoorthy, David J. Love, and Christopher G. Brinton, *"Distributed Matrix Computations
with Low-weight Encodings"* (`arXiv:2301.12685v1`), proved under standard Lean axioms.

(Section V-A sparsity preservation, Equation (4) `\label{eq:prob}`, Equation (5) `\label{eq:ratio}`,
Examples 5--6, Remarks 3--4, and Section VI-B transmitted non-zero counts live in
`Papers.arxiv_2301_12685.SparsityComplexity`.)

## Main declarations

* `worstCaseConditionNumber`, `l2CondNumber_submatrix_eq_of_map_eq`, `subsetConditionNumber`,
  `worstCaseConditionNumber_eq_sup_survivingSubsets`, `card_survivingSubsets`,
  `one_le_worstCaseConditionNumber`, `ae_one_le_worstCaseConditionNumber_matVec`,
  `ae_one_le_worstCaseConditionNumber_matVec_unitInterval`,
  `matVec_worstCaseConditionNumber_unitInterval_witness`,
  `ae_one_le_worstCaseConditionNumber_matMat`,
  `ae_one_le_worstCaseConditionNumber_matMat_unitInterval`,
  `matMat_worstCaseConditionNumber_unitInterval_witness`: worst-case Euclidean spectral condition
  number `κ_worst` (`Matrix.l2CondNumber`), permutation invariance, almost-sure lower bounds, and
  joint `[0, 1]` non-vacuity witnesses.
* `heteroWorstCaseConditionNumber`, `heteroWorstCaseConditionNumber_eq_worstCaseConditionNumber`,
  `section6HeteroCapacities`, `section6_hetero_profile_n19`, `section6_matmat_hetero_n19`:
  heterogeneous worst-case condition number `\bar{κ}_worst` and the Section VI `n_bar = 19`
  (`n = 30, Q = 24, s = 6`) benchmark.
* `proposedTrialComplexity`, `lcmPartitionCount`, `lcmSchemeTrialComplexity`,
  `lcmSchemeTrialComplexity_eq_mul_proposedTrialComplexity`,
  `proposedTrialComplexity_lt_lcmSchemeTrialComplexity`, `lcmSchemeTrialComplexity_of_coprime`,
  `proposedTrialComplexity_matVec`, `lcmSchemeTrialComplexity_matVec`,
  `proposedDecodingComplexity`, `lcmSchemeDecodingComplexity`,
  `proposedDecodingComplexity_lt_lcmSchemeDecodingComplexity`, `section6_lcmPartitionCount_n30_s2`,
  `section6_lcmPartitionCount_n30_s3`, `section6_trial_speedups`: per-trial condition-number
  search and central decoding complexities, strict speedups over LCM schemes, and Section VI
  partition/speedup counts.

## Source correspondence

* `\label{sec:trialtime}` (Section V-B), Remark 5 -> `survivingSubsets_univ_nonempty`,
  `survivingEmbeddings_univ_nonempty`, `worstCaseConditionNumber`,
  `l2CondNumber_submatrix_eq_of_map_eq`, `subsetConditionNumber`,
  `worstCaseConditionNumber_eq_sup_survivingSubsets`, `card_survivingSubsets`,
  `worstCaseConditionNumber_nonneg`, `le_worstCaseConditionNumber`,
  `worstCaseConditionNumber_le_iff`, `exists_eq_worstCaseConditionNumber`,
  `one_le_worstCaseConditionNumber`, `ae_one_le_worstCaseConditionNumber_matVec`,
  `ae_one_le_worstCaseConditionNumber_matVec_unitInterval`,
  `matVec_worstCaseConditionNumber_unitInterval_witness`,
  `ae_one_le_worstCaseConditionNumber_matMat`,
  `ae_one_le_worstCaseConditionNumber_matMat_unitInterval`,
  `matMat_worstCaseConditionNumber_unitInterval_witness`, `proposedTrialComplexity`,
  `lcmPartitionCount`, `lcmSchemeTrialComplexity`, `le_lcmPartitionCount`,
  `lt_lcmPartitionCount_of_lt`, `proposedTrialComplexity_le_lcmSchemeTrialComplexity`,
  `lcmSchemeTrialComplexity_eq_mul_proposedTrialComplexity`,
  `proposedTrialComplexity_lt_lcmSchemeTrialComplexity`, `lcmPartitionCount_of_coprime`,
  `lcmSchemeTrialComplexity_of_coprime`, `proposedTrialComplexity_matVec`,
  `lcmSchemeTrialComplexity_matVec`, `proposedDecodingComplexity`, `lcmSchemeDecodingComplexity`,
  `proposedDecodingComplexity_le_lcmSchemeDecodingComplexity`,
  `proposedDecodingComplexity_lt_lcmSchemeDecodingComplexity`, `proposedDecodingComplexity_matVec`.
* `\label{sec:numexp}`, `\label{sec:numexp_matmat}` (Section VI) ->
  `heteroWorstCaseConditionNumber`, `heteroWorstCaseConditionNumber_eq_worstCaseConditionNumber`,
  `section6HeteroCapacities`, `section6_hetero_profile_n19`, `section6_matmat_hetero_n19`,
  `section6_lcmPartitionCount_n30_s2`, `section6_lcmPartitionCount_n30_s3`,
  `section6_trial_speedups`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_12685

open MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### Section V-B: Worst-Case Spectral Condition Number -/

/-- When `Fintype.card ι ≤ n`, the finite set of `(Fintype.card ι)`-element surviving-worker
subsets of `Fin n` is nonempty. -/
theorem survivingSubsets_univ_nonempty {n : ℕ} {ι : Type*} [Fintype ι] (hτ : Fintype.card ι ≤ n) :
    (Finset.univ : Finset {S : Finset (Fin n) // S.card = Fintype.card ι}).Nonempty := by
  have hcard : Fintype.card ι ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hτ
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq hcard
  have : Nonempty {S : Finset (Fin n) // S.card = Fintype.card ι} := ⟨⟨S, hS⟩⟩
  exact Finset.univ_nonempty

/-- When `Fintype.card ι ≤ n`, the finite set of embeddings `ι ↪ Fin n` is nonempty. -/
theorem survivingEmbeddings_univ_nonempty {n : ℕ} {ι : Type*} [Fintype ι]
    (hτ : Fintype.card ι ≤ n) : (Finset.univ : Finset (ι ↪ Fin n)).Nonempty := by
  have : Nonempty (ι ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using hτ)
  exact Finset.univ_nonempty

/-- Worst-case Euclidean spectral condition number `κ_worst` of `M : Matrix (Fin n) ι ℝ` across all
surviving-worker submatrices `M.submatrix e id` for `e : ι ↪ Fin n`. -/
noncomputable def worstCaseConditionNumber {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin n) ι ℝ) (hτ : Fintype.card ι ≤ n) : ℝ :=
  Finset.univ.sup' (survivingEmbeddings_univ_nonempty hτ)
    (fun e : ι ↪ Fin n ↦ (M.submatrix e id).l2CondNumber)

/-- Definitional expansion of `worstCaseConditionNumber`. -/
theorem worstCaseConditionNumber_def {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin n) ι ℝ) (hτ : Fintype.card ι ≤ n) :
    worstCaseConditionNumber M hτ = Finset.univ.sup' (survivingEmbeddings_univ_nonempty hτ)
      (fun e : ι ↪ Fin n ↦ (M.submatrix e id).l2CondNumber) := by rfl

private lemma permMatrix_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) : (1 : Matrix ι ι ℝ).submatrix σ id ∈ Matrix.unitaryGroup ι ℝ := by
  refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
  · ext a b
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, id_eq, Matrix.one_apply, star_trivial, mul_ite, mul_one, mul_zero]
    rw [Equiv.sum_comp σ (fun k : ι ↦ if k = b then if k = a then (1 : ℝ) else 0 else 0)]
    rcases eq_or_ne a b with rfl | hab; · simp
    simp [hab, hab.symm]
  · ext a b
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, id_eq, Matrix.one_apply, star_trivial, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ (σ a)]
    rcases eq_or_ne a b with rfl | hab; · simp
    simp [hab, hab.symm, σ.injective.eq_iff]

/-- Row-permutation invariance: embeddings `e₁, e₂ : ι ↪ Fin n` enumerating the same surviving
subset (`Finset.univ.map e₁ = Finset.univ.map e₂`) give identical `Matrix.l2CondNumber`. -/
theorem l2CondNumber_submatrix_eq_of_map_eq {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin n) ι ℝ) {e₁ e₂ : ι ↪ Fin n}
    (hmap : Finset.univ.map e₁ = Finset.univ.map e₂) :
    (M.submatrix e₁ id).l2CondNumber = (M.submatrix e₂ id).l2CondNumber := by
  classical
  have hex : ∀ a : ι, ∃ b : ι, e₁ b = e₂ a := fun a ↦ by
    have hmem : e₂ a ∈ Finset.univ.map e₁ := hmap ▸ Finset.mem_map_of_mem e₂ (Finset.mem_univ a)
    rcases Finset.mem_map.mp hmem with ⟨b, -, hb⟩; exact ⟨b, hb⟩
  let g : ι → ι := fun a ↦ (hex a).choose
  have hg : ∀ a : ι, e₁ (g a) = e₂ a := fun a ↦ (hex a).choose_spec
  have hg_inj : Function.Injective g := fun a₁ a₂ h ↦ e₂.injective (by rw [← hg a₁, ← hg a₂, h])
  let σ : Equiv.Perm ι := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  let P : Matrix ι ι ℝ := (1 : Matrix ι ι ℝ).submatrix σ id
  have hmul : P * M.submatrix e₁ id * 1 = M.submatrix e₂ id := by
    rw [Matrix.mul_one]; ext a b; simp [P, σ, Matrix.mul_apply, Matrix.one_apply, hg a]
  have hunit := Matrix.l2CondNumber_unitary_mul_mul (M.submatrix e₁ id)
    (permMatrix_mem_unitary σ) (one_mem _)
  rw [hmul] at hunit; exact hunit.symm

/-- Spectral condition number of the submatrix of `M` on an unordered subset `S` of `Fin n`. -/
noncomputable def subsetConditionNumber {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin n) ι ℝ) (S : {S : Finset (Fin n) // S.card = Fintype.card ι}) : ℝ :=
  (M.submatrix (Function.Embedding.exists_of_card_eq_finset S.property.symm).choose id).l2CondNumber

/-- Definitional expansion of `subsetConditionNumber`. -/
theorem subsetConditionNumber_def {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin n) ι ℝ) (S : {S : Finset (Fin n) // S.card = Fintype.card ι}) :
    subsetConditionNumber M S = (M.submatrix
      (Function.Embedding.exists_of_card_eq_finset S.property.symm).choose id).l2CondNumber :=
  by rfl

/-- For `e` mapping onto `S.val`, `subsetConditionNumber M S = (M.submatrix e id).l2CondNumber`. -/
theorem subsetConditionNumber_eq_of_map_eq {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin n) ι ℝ) (S : {S : Finset (Fin n) // S.card = Fintype.card ι})
    (e : ι ↪ Fin n) (he : Finset.univ.map e = S.val) :
    subsetConditionNumber M S = (M.submatrix e id).l2CondNumber := by
  rw [subsetConditionNumber_def]
  exact l2CondNumber_submatrix_eq_of_map_eq M
    ((Function.Embedding.exists_of_card_eq_finset S.property.symm).choose_spec.trans he.symm)

/-- `worstCaseConditionNumber M hτ` equals the supremum of `subsetConditionNumber M` over `S`. -/
theorem worstCaseConditionNumber_eq_sup_survivingSubsets {n : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : Matrix (Fin n) ι ℝ) (hτ : Fintype.card ι ≤ n) :
    worstCaseConditionNumber M hτ =
      Finset.univ.sup' (survivingSubsets_univ_nonempty hτ) (subsetConditionNumber M) := by
  rw [worstCaseConditionNumber_def]
  refine le_antisymm (Finset.sup'_le _ _ fun e _ ↦ ?_) (Finset.sup'_le _ _ fun S _ ↦ ?_)
  · let S : {S : Finset (Fin n) // S.card = Fintype.card ι} := ⟨Finset.univ.map e, by simp⟩
    rw [← subsetConditionNumber_eq_of_map_eq M S e rfl]
    exact Finset.le_sup' (subsetConditionNumber M) (Finset.mem_univ S)
  · rw [subsetConditionNumber_def]
    exact Finset.le_sup' (fun e : ι ↪ Fin n ↦ (M.submatrix e id).l2CondNumber) (Finset.mem_univ _)

/-- Surviving-worker subsets have cardinality `n.choose |ι| = n.choose (n - |ι|)`. -/
theorem card_survivingSubsets {n : ℕ} {ι : Type*} [Fintype ι] (hτ : Fintype.card ι ≤ n) :
    Fintype.card {S : Finset (Fin n) // S.card = Fintype.card ι} =
        n.choose (Fintype.card ι) ∧
      n.choose (Fintype.card ι) = n.choose (n - Fintype.card ι) := by
  refine ⟨?_, (Nat.choose_symm hτ).symm⟩
  rw [Fintype.card_of_subtype
    (Finset.powersetCard (Fintype.card ι) (Finset.univ : Finset (Fin n)))
    (fun S ↦ by simp [Finset.mem_powersetCard])]
  simp [Finset.card_powersetCard]

/-- Submatrix condition number at `e` never exceeds `worstCaseConditionNumber M hτ`. -/
theorem le_worstCaseConditionNumber {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin n) ι ℝ) (hτ : Fintype.card ι ≤ n) (e : ι ↪ Fin n) :
    (M.submatrix e id).l2CondNumber ≤ worstCaseConditionNumber M hτ :=
  Finset.le_sup' (fun e' : ι ↪ Fin n ↦ (M.submatrix e' id).l2CondNumber) (Finset.mem_univ e)

/-- The worst-case condition number `worstCaseConditionNumber M hτ` is always non-negative. -/
theorem worstCaseConditionNumber_nonneg {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin n) ι ℝ) (hτ : Fintype.card ι ≤ n) :
    0 ≤ worstCaseConditionNumber M hτ := by
  obtain ⟨e, -⟩ := survivingEmbeddings_univ_nonempty hτ
  exact (M.submatrix e id).l2CondNumber_nonneg.trans (le_worstCaseConditionNumber M hτ e)

/-- Upper-bound characterization of `worstCaseConditionNumber M hτ`. -/
@[simp] theorem worstCaseConditionNumber_le_iff {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin n) ι ℝ) (hτ : Fintype.card ι ≤ n) (c : ℝ) :
    worstCaseConditionNumber M hτ ≤ c ↔
      ∀ e : ι ↪ Fin n, (M.submatrix e id).l2CondNumber ≤ c := by
  rw [worstCaseConditionNumber_def, Finset.sup'_le_iff]; simp

/-- Attainment of `worstCaseConditionNumber M hτ` on some surviving-worker embedding `e`. -/
theorem exists_eq_worstCaseConditionNumber {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin n) ι ℝ) (hτ : Fintype.card ι ≤ n) :
    ∃ e : ι ↪ Fin n, (M.submatrix e id).l2CondNumber = worstCaseConditionNumber M hτ := by
  obtain ⟨e, -, he⟩ := Finset.exists_mem_eq_sup' (survivingEmbeddings_univ_nonempty hτ)
    (fun e' : ι ↪ Fin n ↦ (M.submatrix e' id).l2CondNumber)
  exact ⟨e, he.symm⟩

/-- On `[Nonempty ι]`, if some `M.submatrix e id` has unit determinant, `1 ≤ κ_worst`. -/
theorem one_le_worstCaseConditionNumber {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (M : Matrix (Fin n) ι ℝ) (hτ : Fintype.card ι ≤ n)
    (hdet : ∃ e : ι ↪ Fin n, IsUnit (M.submatrix e id).det) :
    1 ≤ worstCaseConditionNumber M hτ := by
  obtain ⟨e, he⟩ := hdet
  exact (Matrix.one_le_l2CondNumber ((M.submatrix e id).isUnit_iff_isUnit_det.mpr he)).trans
    (le_worstCaseConditionNumber M hτ e)

/-- Under independent atomless distributions on `R_mat`, almost every `M = matVecSystemMatrix k_A s
R_mat` satisfies `1 ≤ (M.submatrix e id).l2CondNumber` for all `e` and `1 ≤ κ_worst`. -/
theorem ae_one_le_worstCaseConditionNumber_matVec (k_A s : ℕ) [NeZero k_A]
    (μ : Fin (k_A + s) × Fin k_A → MeasureTheory.Measure ℝ)
    [∀ p, MeasureTheory.IsProbabilityMeasure (μ p)]
    [∀ p, MeasureTheory.NullSingletonClass (μ p)] :
    ∀ᵐ r ∂(MeasureTheory.Measure.pi μ),
      let M := matVecSystemMatrix k_A s (Matrix.of fun i q ↦ r (i, q))
      (∀ e : Fin k_A ↪ Fin (k_A + s), 1 ≤ (M.submatrix e id).l2CondNumber) ∧
        1 ≤ worstCaseConditionNumber M (by simp) := by
  let _ : Nonempty (Fin k_A) := ⟨⟨0, NeZero.pos k_A⟩⟩
  have hτ : Fintype.card (Fin k_A) ≤ k_A + s := by simp
  obtain ⟨e₀, -⟩ := survivingEmbeddings_univ_nonempty hτ
  filter_upwards [thm_matvec_ae_straggler_resilience k_A s μ] with r hr
  dsimp only; let M := matVecSystemMatrix k_A s (Matrix.of fun i q ↦ r (i, q))
  exact ⟨fun e ↦ Matrix.one_le_l2CondNumber
    ((M.submatrix e id).isUnit_iff_isUnit_det.mpr (hr.1 e).1),
    one_le_worstCaseConditionNumber M hτ ⟨e₀, (hr.1 e₀).1⟩⟩

/-- Under independent atomless distributions on `(R_A, R_B)` and valid low-weight coding parameters,
almost every `M = matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B` satisfies
`1 ≤ (M.submatrix e id).l2CondNumber` for all `e` and `1 ≤ worstCaseConditionNumber M _`. -/
theorem ae_one_le_worstCaseConditionNumber_matMat {k_A k_B s ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    (hk_AB : k_B ≤ k_A) (hs : s ≤ k_A) (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A)
    (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B) (hω_AB : ω_B ≤ ω_A) (hs_ω : s < ω_A * ω_B)
    (μA : Fin (k_A * k_B + s) × Fin k_A → MeasureTheory.Measure ℝ)
    (μB : Fin (k_A * k_B + s) × Fin k_B → MeasureTheory.Measure ℝ)
    [∀ i, MeasureTheory.IsProbabilityMeasure (μA i)]
    [∀ i, MeasureTheory.NullSingletonClass (μA i)]
    [∀ j, MeasureTheory.IsProbabilityMeasure (μB j)]
    [∀ j, MeasureTheory.NullSingletonClass (μB j)] :
    ∀ᵐ r ∂((MeasureTheory.Measure.pi μA).prod (MeasureTheory.Measure.pi μB)),
      let R_A := Matrix.of fun w u ↦ r.1 (w, u)
      let R_B := Matrix.of fun w v ↦ r.2 (w, v)
      let M := matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B
      (∀ e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s), 1 ≤ (M.submatrix e id).l2CondNumber) ∧
        1 ≤ worstCaseConditionNumber M (by simp [Fintype.card_prod]) := by
  let _ : Nonempty (Fin k_A × Fin k_B) := ⟨(⟨0, NeZero.pos k_A⟩, ⟨0, NeZero.pos k_B⟩)⟩
  have hτ : Fintype.card (Fin k_A × Fin k_B) ≤ k_A * k_B + s := by simp [Fintype.card_prod]
  obtain ⟨e₀, -⟩ := survivingEmbeddings_univ_nonempty hτ
  filter_upwards [thm_matmat_ae_straggler_resilience
    hk_AB hs hω_A_gt hω_A_lt hω_B_gt hω_B_lt hω_AB hs_ω μA μB] with r hr
  dsimp only
  let R_A := Matrix.of fun w u ↦ r.1 (w, u)
  let R_B := Matrix.of fun w v ↦ r.2 (w, v)
  let M := matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B
  exact ⟨fun e ↦ Matrix.one_le_l2CondNumber
    ((M.submatrix e id).isUnit_iff_isUnit_det.mpr (hr.1 e).1),
    one_le_worstCaseConditionNumber M hτ ⟨e₀, (hr.1 e₀).1⟩⟩

/-- Almost-sure condition-number lower bound `1 ≤ κ_worst` and entry range `[0, 1]` under i.i.d.
uniform `[0, 1]` random coefficients for Algorithm 1 matrix-vector multiplication. -/
theorem ae_one_le_worstCaseConditionNumber_matVec_unitInterval (k_A s : ℕ) [NeZero k_A] :
    ∀ᵐ r ∂(Measure.pi fun _ : Fin (k_A + s) × Fin k_A ↦ ProbabilityTheory.unitUniformMeasure),
      let M := matVecSystemMatrix k_A s (Matrix.of fun i q ↦ r (i, q))
      (∀ p, r p ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ e : Fin k_A ↪ Fin (k_A + s), 1 ≤ (M.submatrix e id).l2CondNumber) ∧
        1 ≤ worstCaseConditionNumber M (by simp) := by
  have haeIcc := ae_pi_mem_Icc_unitUniformMeasure (Fin (k_A + s) × Fin k_A)
  have haeκ := ae_one_le_worstCaseConditionNumber_matVec k_A s
    (fun _ ↦ ProbabilityTheory.unitUniformMeasure)
  filter_upwards [haeIcc, haeκ] with r hIcc hκ
  exact ⟨hIcc, hκ.1, hκ.2⟩

/-- Explicit `[0, 1]` product witness extracted from
`ae_one_le_worstCaseConditionNumber_matVec_unitInterval`, showing joint non-vacuity of `κ_worst ≥ 1`
for Algorithm 1. -/
theorem matVec_worstCaseConditionNumber_unitInterval_witness (k_A s : ℕ) [NeZero k_A] :
    ∃ r : Fin (k_A + s) × Fin k_A → ℝ,
      let M := matVecSystemMatrix k_A s (Matrix.of fun i q ↦ r (i, q))
      (∀ p, r p ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ e : Fin k_A ↪ Fin (k_A + s), 1 ≤ (M.submatrix e id).l2CondNumber) ∧
        1 ≤ worstCaseConditionNumber M (by simp) :=
  (ae_one_le_worstCaseConditionNumber_matVec_unitInterval k_A s).exists

/-- Almost-sure condition-number lower bound `1 ≤ κ_worst` and entry range `[0, 1]` under i.i.d.
uniform `[0, 1]` random coefficients for Algorithm 2 matrix-matrix multiplication. -/
theorem ae_one_le_worstCaseConditionNumber_matMat_unitInterval {k_A k_B s ω_A ω_B : ℕ}
    [NeZero k_A] [NeZero k_B] (hk_AB : k_B ≤ k_A) (hs : s ≤ k_A) (hω_A_gt : 1 < ω_A)
    (hω_A_lt : ω_A < k_A) (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B) (hω_AB : ω_B ≤ ω_A)
    (hs_ω : s < ω_A * ω_B) :
    ∀ᵐ r ∂((Measure.pi fun _ : Fin (k_A * k_B + s) × Fin k_A ↦
        ProbabilityTheory.unitUniformMeasure).prod
        (Measure.pi fun _ : Fin (k_A * k_B + s) × Fin k_B ↦
          ProbabilityTheory.unitUniformMeasure)),
      let M := matMatSystemMatrix k_A k_B s ω_A ω_B
        (Matrix.of fun w u ↦ r.1 (w, u)) (Matrix.of fun w v ↦ r.2 (w, v))
      (∀ p, r.1 p ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ q, r.2 q ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s), 1 ≤ (M.submatrix e id).l2CondNumber) ∧
        1 ≤ worstCaseConditionNumber M (by simp [Fintype.card_prod]) := by
  have haeA :
      ∀ᵐ r ∂((Measure.pi fun _ : Fin (k_A * k_B + s) × Fin k_A ↦
          ProbabilityTheory.unitUniformMeasure).prod
          (Measure.pi fun _ : Fin (k_A * k_B + s) × Fin k_B ↦
            ProbabilityTheory.unitUniformMeasure)),
        ∀ p, r.1 p ∈ Set.Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae
      (ae_pi_mem_Icc_unitUniformMeasure (Fin (k_A * k_B + s) × Fin k_A))
  have haeB :
      ∀ᵐ r ∂((Measure.pi fun _ : Fin (k_A * k_B + s) × Fin k_A ↦
          ProbabilityTheory.unitUniformMeasure).prod
          (Measure.pi fun _ : Fin (k_A * k_B + s) × Fin k_B ↦
            ProbabilityTheory.unitUniformMeasure)),
        ∀ q, r.2 q ∈ Set.Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_pi_mem_Icc_unitUniformMeasure (Fin (k_A * k_B + s) × Fin k_B))
  have haeκ := ae_one_le_worstCaseConditionNumber_matMat hk_AB hs hω_A_gt hω_A_lt hω_B_gt
    hω_B_lt hω_AB hs_ω (fun _ ↦ ProbabilityTheory.unitUniformMeasure)
    (fun _ ↦ ProbabilityTheory.unitUniformMeasure)
  filter_upwards [haeA, haeB, haeκ] with r hA hB hκ
  exact ⟨hA, hB, hκ.1, hκ.2⟩

/-- Explicit `[0, 1]` product witness extracted from
`ae_one_le_worstCaseConditionNumber_matMat_unitInterval`, showing joint non-vacuity of `κ_worst ≥ 1`
for Algorithm 2. -/
theorem matMat_worstCaseConditionNumber_unitInterval_witness {k_A k_B s ω_A ω_B : ℕ}
    [NeZero k_A] [NeZero k_B] (hk_AB : k_B ≤ k_A) (hs : s ≤ k_A) (hω_A_gt : 1 < ω_A)
    (hω_A_lt : ω_A < k_A) (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B) (hω_AB : ω_B ≤ ω_A)
    (hs_ω : s < ω_A * ω_B) :
    ∃ r : (Fin (k_A * k_B + s) × Fin k_A → ℝ) × (Fin (k_A * k_B + s) × Fin k_B → ℝ),
      let M := matMatSystemMatrix k_A k_B s ω_A ω_B
        (Matrix.of fun w u ↦ r.1 (w, u)) (Matrix.of fun w v ↦ r.2 (w, v))
      (∀ p, r.1 p ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ q, r.2 q ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s), 1 ≤ (M.submatrix e id).l2CondNumber) ∧
        1 ≤ worstCaseConditionNumber M (by simp [Fintype.card_prod]) :=
  (ae_one_le_worstCaseConditionNumber_matMat_unitInterval hk_AB hs hω_A_gt hω_A_lt hω_B_gt
    hω_B_lt hω_AB hs_ω).exists

/-! ### Heterogeneous Worst-Case Condition Number (`\bar{κ}_worst`, Section VI) -/

/-- Worst-case Euclidean spectral condition number `\bar{κ}_worst` in a heterogeneous system of
node capacities `c : Fin n_bar → ℕ`, defined as the supremum of `Matrix.l2CondNumber` over all
`(Fintype.card ι)`-element surviving task embeddings `ι ↪ ((i : Fin n_bar) × Fin (c i))`. -/
noncomputable def heteroWorstCaseConditionNumber {n_bar n : ℕ} (c : Fin n_bar → ℕ)
    (hn : heteroTotalTasks c = n) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin n) ι ℝ) (hτ : Fintype.card ι ≤ n) : ℝ :=
  have hne : (Finset.univ : Finset (ι ↪ ((i : Fin n_bar) × Fin (c i)))).Nonempty := by
    have : Nonempty (ι ↪ ((i : Fin n_bar) × Fin (c i))) :=
      Function.Embedding.nonempty_of_card_le
        (by simpa only [Fintype.card_sigma, Fintype.card_fin, ← heteroTotalTasks_def, hn] using hτ)
    exact Finset.univ_nonempty
  Finset.univ.sup' hne (fun e : ι ↪ ((i : Fin n_bar) × Fin (c i)) ↦
    ((M.submatrix ((heteroTaskIndex c).trans (finCongr hn)) id).submatrix e id).l2CondNumber)

/-- Definitional expansion of `heteroWorstCaseConditionNumber`. -/
theorem heteroWorstCaseConditionNumber_def {n_bar n : ℕ} (c : Fin n_bar → ℕ)
    (hn : heteroTotalTasks c = n) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin n) ι ℝ) (hτ : Fintype.card ι ≤ n) :
    heteroWorstCaseConditionNumber c hn M hτ =
      Finset.univ.sup' (by
        have : Nonempty (ι ↪ ((i : Fin n_bar) × Fin (c i))) :=
          Function.Embedding.nonempty_of_card_le
            (by
              simpa only [Fintype.card_sigma, Fintype.card_fin, ← heteroTotalTasks_def, hn]
                using hτ)
        exact Finset.univ_nonempty)
        (fun e : ι ↪ ((i : Fin n_bar) × Fin (c i)) ↦
          ((M.submatrix ((heteroTaskIndex c).trans (finCongr hn)) id).submatrix e
            id).l2CondNumber) := by rfl

/-- Invariance of worst-case condition number under the heterogeneous worker-task bijection
`heteroTaskIndex c`: `heteroWorstCaseConditionNumber c hn M hτ = worstCaseConditionNumber M hτ`. -/
theorem heteroWorstCaseConditionNumber_eq_worstCaseConditionNumber {n_bar n : ℕ} (c : Fin n_bar → ℕ)
    (hn : heteroTotalTasks c = n) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin n) ι ℝ) (hτ : Fintype.card ι ≤ n) :
    heteroWorstCaseConditionNumber c hn M hτ = worstCaseConditionNumber M hτ := by
  rw [heteroWorstCaseConditionNumber_def, worstCaseConditionNumber_def]
  let idx := (heteroTaskIndex c).trans (finCongr hn)
  refine le_antisymm (Finset.sup'_le _ _ fun e _ ↦ ?_) (Finset.sup'_le _ _ fun e' _ ↦ ?_)
  · have hsub : (M.submatrix idx id).submatrix e id = M.submatrix (e.trans idx.toEmbedding) id :=
      by ext a b; rfl
    rw [hsub]
    exact Finset.le_sup' (fun e'' : ι ↪ Fin n ↦ (M.submatrix e'' id).l2CondNumber)
      (Finset.mem_univ (e.trans idx.toEmbedding))
  · let e : ι ↪ ((i : Fin n_bar) × Fin (c i)) := e'.trans idx.symm.toEmbedding
    have hsub : (M.submatrix idx id).submatrix e id = M.submatrix e' id := by
      ext a b; simp [e, idx]
    rw [← hsub]
    exact Finset.le_sup' (fun f : ι ↪ ((i : Fin n_bar) × Fin (c i)) ↦
      ((M.submatrix idx id).submatrix f id).l2CondNumber) (Finset.mem_univ e)

/-- Section VI heterogeneous worker profile (`n_bar = 19`): `11` nodes of capacity `1`, `5` nodes
of capacity `2`, and `3` nodes of capacity `3` (`heteroTotalTasks = 30`). -/
def section6HeteroCapacities : Fin 19 → ℕ :=
  fun i ↦ if i.val < 11 then 1 else if i.val < 16 then 2 else 3

/-- Definitional expansion of `section6HeteroCapacities`. -/
theorem section6HeteroCapacities_def :
    section6HeteroCapacities =
      fun i : Fin 19 ↦ if i.val < 11 then 1 else if i.val < 16 then 2 else 3 := by rfl

/-- Exact task and surviving-subset profile for Section VI `n_bar = 19` with `k_bar = 17`:
`heteroTotalTasks = 30`, `heteroActiveTasks = 24 = 6 * 4` (`Q = 24`), `heteroStragglerTasks = 6`,
and `30.choose 6 = 30.choose 24 = 593775`. -/
theorem section6_hetero_profile_n19 :
    heteroTotalTasks section6HeteroCapacities = 30 ∧
      heteroActiveTasks section6HeteroCapacities 17 = 6 * 4 ∧
      heteroStragglerTasks section6HeteroCapacities 17 = 6 ∧
      Nat.choose 30 6 = 593775 ∧ Nat.choose 30 24 = 593775 := by
  have htot : heteroTotalTasks section6HeteroCapacities = 30 := by
    rw [heteroTotalTasks_def, section6HeteroCapacities_def]; decide
  have hact : heteroActiveTasks section6HeteroCapacities 17 = 6 * 4 := by
    rw [heteroActiveTasks_def, section6HeteroCapacities_def]; decide
  have hstr : heteroStragglerTasks section6HeteroCapacities 17 = 6 := by
    rw [heteroStragglerTasks_def, section6HeteroCapacities_def]; decide
  have hc6 : Nat.choose 30 6 = 593775 := by
    norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ,
      Nat.factorial_succ]
  have hc24 : Nat.choose 30 24 = 593775 := by
    rw [← Nat.choose_symm (by omega : 24 ≤ 30)]; simpa using hc6
  exact ⟨htot, hact, hstr, hc6, hc24⟩

/-- Section VI heterogeneous matrix-matrix benchmark (`\label{sec:numexp_matmat}`, `n_bar = 19`,
`n = 30, Q = 24, s = 6`, `k_A = 6, k_B = 4, ω_A = 3, ω_B = 3`): Corollary 3
yields real low-weight matrices `(R_A, R_B)` with exact supports, full `(assembleBlockCols A)^T *
assembleBlockCols B` recovery from any `24` virtual tasks or physical stragglers of weight `≤ 6`
(such as the two capacity-`3` nodes `{17, 18}`), optimal `Q / Δ = 1`, and `\bar{κ}_worst ≥ 1`. -/
theorem section6_matmat_hetero_n19 :
    let htot : heteroTotalTasks section6HeteroCapacities = 6 * 4 + 6 :=
      by rw [heteroTotalTasks_def, section6HeteroCapacities_def]; decide
    ∃ (R_A : Matrix (Fin (6 * 4 + 6)) (Fin 6) ℝ) (R_B : Matrix (Fin (6 * 4 + 6)) (Fin 4) ℝ),
      let M := matMatSystemMatrix 6 4 6 3 3 R_A R_B
      (∀ w u, R_A w u ≠ 0 ↔ u ∈ matMatSupportA 6 4 6 3 w) ∧
      (∀ w v, R_B w v ≠ 0 ↔ v ∈ matMatSupportB 6 4 6 3 w) ∧
      (∀ e : (Fin 6 × Fin 4) ↪ Fin (6 * 4 + 6), IsUnit (M.submatrix e id).det ∧
        ∀ {t r_A w_B : ℕ} (A : Fin 6 → Matrix (Fin t) (Fin r_A) ℝ)
          (B : Fin 4 → Matrix (Fin t) (Fin w_B) ℝ),
          decodeMatMatMatrix M e
            (fun q ↦ workerMatMatOutput 6 4 6 3 3 A B R_A R_B (e q)) =
            (assembleBlockCols A).transpose * assembleBlockCols B) ∧
      (∀ F : Finset (Fin 19), ∑ i ∈ F, section6HeteroCapacities i ≤ 6 →
        ∃ e : (Fin 6 × Fin 4) ↪ Fin (6 * 4 + 6),
          (∀ p, e p ∉ (F.biUnion (heteroWorkerTaskSet section6HeteroCapacities)).map
            (finCongr htot).toEmbedding) ∧
          ∀ {t r_A w_B : ℕ} (A : Fin 6 → Matrix (Fin t) (Fin r_A) ℝ)
            (B : Fin 4 → Matrix (Fin t) (Fin w_B) ℝ),
            decodeMatMatMatrix M e
              (fun q ↦ workerMatMatOutput 6 4 6 3 3 A B R_A R_B (e q)) =
              (assembleBlockCols A).transpose * assembleBlockCols B) ∧
      IsLeast {q : ℕ | GuaranteesTaskRecovery M q} 24 ∧
      (∀ Q : ℕ, IsLeast {q : ℕ | GuaranteesTaskRecovery M q} Q →
        partialComputationRatio Q 24 = 1) ∧
      1 ≤ heteroWorstCaseConditionNumber section6HeteroCapacities htot M
        (by simp [Fintype.card_prod]) := by
  dsimp only
  have hact : heteroActiveTasks section6HeteroCapacities 17 = 6 * 4 := by
    rw [heteroActiveTasks_def, section6HeteroCapacities_def]; decide
  have hstr : heteroStragglerTasks section6HeteroCapacities 17 = 6 := by
    rw [heteroStragglerTasks_def, section6HeteroCapacities_def]; decide
  let htot : heteroTotalTasks section6HeteroCapacities = 6 * 4 + 6 := by
    rw [heteroTotalTasks_def, section6HeteroCapacities_def]; decide
  let P : ∀ s : ℕ, heteroTotalTasks section6HeteroCapacities = 6 * 4 + s → Prop := fun s ht ↦
    ∃ (R_A : Matrix (Fin (6 * 4 + s)) (Fin 6) ℝ) (R_B : Matrix (Fin (6 * 4 + s)) (Fin 4) ℝ),
      let M := matMatSystemMatrix 6 4 s 3 3 R_A R_B
      (∀ w u, R_A w u ≠ 0 ↔ u ∈ matMatSupportA 6 4 s 3 w) ∧
      (∀ w v, R_B w v ≠ 0 ↔ v ∈ matMatSupportB 6 4 s 3 w) ∧
      (∀ e : (Fin 6 × Fin 4) ↪ Fin (6 * 4 + s), IsUnit (M.submatrix e id).det ∧
        ∀ {t r_A w_B : ℕ} (A : Fin 6 → Matrix (Fin t) (Fin r_A) ℝ)
          (B : Fin 4 → Matrix (Fin t) (Fin w_B) ℝ),
          decodeMatMatMatrix M e
            (fun q ↦ workerMatMatOutput 6 4 s 3 3 A B R_A R_B (e q)) =
            (assembleBlockCols A).transpose * assembleBlockCols B) ∧
      (∀ F : Finset (Fin 19), ∑ i ∈ F, section6HeteroCapacities i ≤ s →
        ∃ e : (Fin 6 × Fin 4) ↪ Fin (6 * 4 + s),
          (∀ p, e p ∉ (F.biUnion (heteroWorkerTaskSet section6HeteroCapacities)).map
            (finCongr ht).toEmbedding) ∧
          ∀ {t r_A w_B : ℕ} (A : Fin 6 → Matrix (Fin t) (Fin r_A) ℝ)
            (B : Fin 4 → Matrix (Fin t) (Fin w_B) ℝ),
            decodeMatMatMatrix M e
              (fun q ↦ workerMatMatOutput 6 4 s 3 3 A B R_A R_B (e q)) =
              (assembleBlockCols A).transpose * assembleBlockCols B) ∧
      IsLeast {q : ℕ | GuaranteesTaskRecovery M q} 24 ∧
      (∀ Q : ℕ, IsLeast {q : ℕ | GuaranteesTaskRecovery M q} Q →
        partialComputationRatio Q 24 = 1) ∧
      1 ≤ heteroWorstCaseConditionNumber section6HeteroCapacities ht M
        (by simp [Fintype.card_prod])
  change P 6 htot
  have htrans : ∀ {s : ℕ} (hs : s = 6) (ht : heteroTotalTasks section6HeteroCapacities = 6 * 4 + s),
      P s ht → P 6 htot := by rintro s rfl ht H; exact H
  refine htrans hstr (heteroMatMatTotalTasks_eq section6HeteroCapacities 17 hact) ?_
  have hres := cor_matmat_hetero_resilience ℝ section6HeteroCapacities 17 (k_A := 6) (k_B := 4)
    (ω_A := 3) (ω_B := 3) hact (by decide) (by omega) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)
  dsimp only at hres
  obtain ⟨-, R_A, R_B, hA, hB, -, hall, hphys, -, hleast, -⟩ := hres
  refine ⟨R_A, R_B, hA, hB, fun e ↦ ⟨(hall e).1, fun A B ↦ (hall e).2.2 A B⟩,
    hphys, hleast, fun Q hQ ↦ partialComputationRatio_eq_one (by decide)
      (le_antisymm (hQ.2 hleast.1) (hleast.2 hQ.1)), ?_⟩
  let _ : Nonempty (Fin 6 × Fin 4) := ⟨(0, 0)⟩
  have hτ : Fintype.card (Fin 6 × Fin 4) ≤
      6 * 4 + heteroStragglerTasks section6HeteroCapacities 17 := by simp [Fintype.card_prod]
  obtain ⟨e₀, -⟩ := survivingEmbeddings_univ_nonempty hτ
  rw [heteroWorstCaseConditionNumber_eq_worstCaseConditionNumber]
  exact one_le_worstCaseConditionNumber _ hτ ⟨e₀, (hall e₀).1⟩

/-! ### Section V-B, Section VI-A & Remark 5: Trial Complexity and Decoding Cost -/

/-- Per-trial condition-number search complexity `Nat.choose n (k_A * k_B) * (k_A * k_B) ^ 3`. -/
def proposedTrialComplexity (n k_A k_B : ℕ) : ℕ := Nat.choose n (k_A * k_B) * (k_A * k_B) ^ 3

/-- Definitional expansion of `proposedTrialComplexity`. -/
theorem proposedTrialComplexity_def (n k_A k_B : ℕ) :
    proposedTrialComplexity n k_A k_B = Nat.choose n (k_A * k_B) * (k_A * k_B) ^ 3 := by rfl

/-- Least-common-multiple block-column partition count `Δ_A = Nat.lcm n k_A` of matrix `A`. -/
def lcmPartitionCount (n k_A : ℕ) : ℕ := Nat.lcm n k_A

/-- Definitional expansion of `lcmPartitionCount`. -/
theorem lcmPartitionCount_def (n k_A : ℕ) : lcmPartitionCount n k_A = Nat.lcm n k_A := by rfl

/-- Per-trial search complexity `Nat.choose n (k_A * k_B) * (lcmPartitionCount n k_A * k_B) ^ 3`. -/
def lcmSchemeTrialComplexity (n k_A k_B : ℕ) : ℕ :=
  Nat.choose n (k_A * k_B) * (lcmPartitionCount n k_A * k_B) ^ 3

/-- Definitional expansion of `lcmSchemeTrialComplexity`. -/
theorem lcmSchemeTrialComplexity_def (n k_A k_B : ℕ) :
    lcmSchemeTrialComplexity n k_A k_B =
      Nat.choose n (k_A * k_B) * (lcmPartitionCount n k_A * k_B) ^ 3 := by rfl

/-- When `0 < n` and `0 < k_A`, `k_A ≤ lcmPartitionCount n k_A`. -/
theorem le_lcmPartitionCount {n k_A : ℕ} (hn : 0 < n) (hkA : 0 < k_A) :
    k_A ≤ lcmPartitionCount n k_A := Nat.le_of_dvd (Nat.lcm_pos hn hkA) (Nat.dvd_lcm_right n k_A)

/-- Whenever `0 < k_A < n`, `k_A < lcmPartitionCount n k_A`. -/
theorem lt_lcmPartitionCount_of_lt {n k_A : ℕ} (hkA : 0 < k_A) (hlt : k_A < n) :
    k_A < lcmPartitionCount n k_A :=
  lt_of_lt_of_le hlt (Nat.le_of_dvd (Nat.lcm_pos (hkA.trans hlt) hkA) (Nat.dvd_lcm_left n k_A))

/-- For `0 < n` and `0 < k_A`, `proposedTrialComplexity ≤ lcmSchemeTrialComplexity`. -/
theorem proposedTrialComplexity_le_lcmSchemeTrialComplexity {n k_A k_B : ℕ}
    (hn : 0 < n) (hkA : 0 < k_A) :
    proposedTrialComplexity n k_A k_B ≤ lcmSchemeTrialComplexity n k_A k_B := by
  rw [proposedTrialComplexity_def, lcmSchemeTrialComplexity_def]
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right k_B (le_lcmPartitionCount hn hkA)) 3)

/-- Exact cube speedup identity `lcmSchemeTrialComplexity = (Δ_A / k_A)^3 * proposedTrialComplexity`
for arbitrary `n, k_A, k_B`. -/
theorem lcmSchemeTrialComplexity_eq_mul_proposedTrialComplexity (n k_A k_B : ℕ) :
    lcmSchemeTrialComplexity n k_A k_B =
      (lcmPartitionCount n k_A / k_A) ^ 3 * proposedTrialComplexity n k_A k_B := by
  rw [lcmSchemeTrialComplexity_def, proposedTrialComplexity_def, lcmPartitionCount_def]
  have hmul : (Nat.lcm n k_A / k_A) * k_A = Nat.lcm n k_A :=
    Nat.div_mul_cancel (Nat.dvd_lcm_right n k_A)
  calc Nat.choose n (k_A * k_B) * (Nat.lcm n k_A * k_B) ^ 3
    _ = Nat.choose n (k_A * k_B) * (((Nat.lcm n k_A / k_A) * k_A) * k_B) ^ 3 := by rw [hmul]
    _ = (Nat.lcm n k_A / k_A) ^ 3 * (Nat.choose n (k_A * k_B) * (k_A * k_B) ^ 3) := by ring

/-- Strict per-trial search speedup: whenever `0 < k_A < n`, `0 < k_B`, and `k_A * k_B ≤ n`,
`proposedTrialComplexity n k_A k_B < lcmSchemeTrialComplexity n k_A k_B`. -/
theorem proposedTrialComplexity_lt_lcmSchemeTrialComplexity {n k_A k_B : ℕ}
    (hkA : 0 < k_A) (hkB : 0 < k_B) (hlt : k_A < n) (hkn : k_A * k_B ≤ n) :
    proposedTrialComplexity n k_A k_B < lcmSchemeTrialComplexity n k_A k_B := by
  rw [proposedTrialComplexity_def, lcmSchemeTrialComplexity_def]
  have hchoose : 0 < Nat.choose n (k_A * k_B) := Nat.choose_pos hkn
  have hbase : k_A * k_B < lcmPartitionCount n k_A * k_B :=
    Nat.mul_lt_mul_of_pos_right (lt_lcmPartitionCount_of_lt hkA hlt) hkB
  have hcube : (k_A * k_B) ^ 3 < (lcmPartitionCount n k_A * k_B) ^ 3 :=
    Nat.pow_lt_pow_left hbase (by omega)
  exact Nat.mul_lt_mul_of_pos_left hcube hchoose

/-- Matrix-vector (`k_B = 1`) specialization of `proposedTrialComplexity`. -/
theorem proposedTrialComplexity_matVec (n k_A : ℕ) :
    proposedTrialComplexity n k_A 1 = Nat.choose n k_A * k_A ^ 3 := by
  simp [proposedTrialComplexity_def]

/-- Matrix-vector (`k_B = 1`) specialization of `lcmSchemeTrialComplexity`. -/
theorem lcmSchemeTrialComplexity_matVec (n k_A : ℕ) :
    lcmSchemeTrialComplexity n k_A 1 = Nat.choose n k_A * (lcmPartitionCount n k_A) ^ 3 := by
  simp [lcmSchemeTrialComplexity_def]

/-- When `n` and `k_A` are coprime, `lcmPartitionCount n k_A = n * k_A`. -/
theorem lcmPartitionCount_of_coprime {n k_A : ℕ} (h : Nat.Coprime n k_A) :
    lcmPartitionCount n k_A = n * k_A := by
  rw [lcmPartitionCount_def, ← Nat.gcd_mul_lcm n k_A, h.gcd_eq_one, one_mul]

/-- When `n` and `k_A` are coprime, `lcmSchemeTrialComplexity = n ^ 3 * proposedTrialComplexity`. -/
theorem lcmSchemeTrialComplexity_of_coprime {n k_A k_B : ℕ} (h : Nat.Coprime n k_A) :
    lcmSchemeTrialComplexity n k_A k_B = n ^ 3 * proposedTrialComplexity n k_A k_B := by
  rw [lcmSchemeTrialComplexity_def, proposedTrialComplexity_def, lcmPartitionCount_of_coprime h]
  ring

/-- For `n = 30` workers and `k_A = 28` (`s = 2`), `lcmPartitionCount 30 28 = 420 > 28`. -/
theorem section6_lcmPartitionCount_n30_s2 :
    lcmPartitionCount 30 28 = 420 ∧ 28 < lcmPartitionCount 30 28 := by decide

/-- For `n = 30` workers and `k_A = 27` (`s = 3`), `lcmPartitionCount 30 27 = 270 > 27`. -/
theorem section6_lcmPartitionCount_n30_s3 :
    lcmPartitionCount 30 27 = 270 ∧ 27 < lcmPartitionCount 30 27 := by decide

/-- Section VI trial-complexity speedups (`> 100×`) across Tables `table:kappa` and
`table:kappamatmat`:
MV `(30, 28, 1)` (`15 ^ 3 = 3375`), MV `(30, 27, 1)` (`10 ^ 3 = 1000`),
MM `(33, 6, 5)` (`11 ^ 3 = 1331`), and MM `(39, 6, 6)` (`13 ^ 3 = 2197`). -/
theorem section6_trial_speedups :
    (lcmPartitionCount 30 28 / 28) ^ 3 = 3375 ∧
      (lcmPartitionCount 30 27 / 27) ^ 3 = 1000 ∧
      (lcmPartitionCount 33 6 / 6) ^ 3 = 1331 ∧
      (lcmPartitionCount 39 6 / 6) ^ 3 = 2197 ∧
      100 * proposedTrialComplexity 30 28 1 < lcmSchemeTrialComplexity 30 28 1 ∧
      100 * proposedTrialComplexity 30 27 1 < lcmSchemeTrialComplexity 30 27 1 ∧
      100 * proposedTrialComplexity 33 6 5 < lcmSchemeTrialComplexity 33 6 5 ∧
      100 * proposedTrialComplexity 39 6 6 < lcmSchemeTrialComplexity 39 6 6 := by
  have h1 : (lcmPartitionCount 30 28 / 28) ^ 3 = 3375 := by decide
  have h2 : (lcmPartitionCount 30 27 / 27) ^ 3 = 1000 := by decide
  have h3 : (lcmPartitionCount 33 6 / 6) ^ 3 = 1331 := by decide
  have h4 : (lcmPartitionCount 39 6 / 6) ^ 3 = 2197 := by decide
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩
  · rw [lcmSchemeTrialComplexity_eq_mul_proposedTrialComplexity, h1]
    exact Nat.mul_lt_mul_of_pos_right (by omega)
      (Nat.mul_pos (Nat.choose_pos (by decide)) (by decide))
  · rw [lcmSchemeTrialComplexity_eq_mul_proposedTrialComplexity, h2]
    exact Nat.mul_lt_mul_of_pos_right (by omega)
      (Nat.mul_pos (Nat.choose_pos (by decide)) (by decide))
  · rw [lcmSchemeTrialComplexity_eq_mul_proposedTrialComplexity, h3]
    refine Nat.mul_lt_mul_of_pos_right (by omega) ?_
    rw [proposedTrialComplexity_def]
    exact Nat.mul_pos (Nat.choose_pos (by decide)) (by decide)
  · rw [lcmSchemeTrialComplexity_eq_mul_proposedTrialComplexity, h4]
    refine Nat.mul_lt_mul_of_pos_right (by omega) ?_
    rw [proposedTrialComplexity_def]
    exact Nat.mul_pos (Nat.choose_pos (by decide)) (by decide)

/-- Central decoding complexity `(k_A * k_B) ^ 3 + r * w * (k_A * k_B)` of low-weight coding. -/
def proposedDecodingComplexity (k_A k_B r w : ℕ) : ℕ := (k_A * k_B) ^ 3 + r * w * (k_A * k_B)

/-- Definitional expansion of `proposedDecodingComplexity`. -/
theorem proposedDecodingComplexity_def (k_A k_B r w : ℕ) :
    proposedDecodingComplexity k_A k_B r w = (k_A * k_B) ^ 3 + r * w * (k_A * k_B) := by rfl

/-- Central-node decoding complexity `(Δ_A * k_B) ^ 3 + r * w * (Δ_A * k_B)` of LCM schemes. -/
def lcmSchemeDecodingComplexity (n k_A k_B r w : ℕ) : ℕ :=
  (lcmPartitionCount n k_A * k_B) ^ 3 + r * w * (lcmPartitionCount n k_A * k_B)

/-- Definitional expansion of `lcmSchemeDecodingComplexity`. -/
theorem lcmSchemeDecodingComplexity_def (n k_A k_B r w : ℕ) :
    lcmSchemeDecodingComplexity n k_A k_B r w =
      (lcmPartitionCount n k_A * k_B) ^ 3 + r * w * (lcmPartitionCount n k_A * k_B) := by rfl

/-- For `0 < n` and `0 < k_A`, `proposedDecodingComplexity ≤ lcmSchemeDecodingComplexity`. -/
theorem proposedDecodingComplexity_le_lcmSchemeDecodingComplexity {n k_A k_B r w : ℕ}
    (hn : 0 < n) (hkA : 0 < k_A) :
    proposedDecodingComplexity k_A k_B r w ≤ lcmSchemeDecodingComplexity n k_A k_B r w := by
  rw [proposedDecodingComplexity_def, lcmSchemeDecodingComplexity_def]
  have hle : k_A * k_B ≤ lcmPartitionCount n k_A * k_B :=
    Nat.mul_le_mul_right k_B (le_lcmPartitionCount hn hkA)
  exact Nat.add_le_add (Nat.pow_le_pow_left hle 3) (Nat.mul_le_mul_left (r * w) hle)

/-- Strict central decoding speedup: whenever `0 < k_A < n` and `0 < k_B`,
`proposedDecodingComplexity k_A k_B r w < lcmSchemeDecodingComplexity n k_A k_B r w`. -/
theorem proposedDecodingComplexity_lt_lcmSchemeDecodingComplexity {n k_A k_B : ℕ} (r w : ℕ)
    (hkA : 0 < k_A) (hkB : 0 < k_B) (hlt : k_A < n) :
    proposedDecodingComplexity k_A k_B r w < lcmSchemeDecodingComplexity n k_A k_B r w := by
  rw [proposedDecodingComplexity_def, lcmSchemeDecodingComplexity_def]
  have hlt_prod : k_A * k_B < lcmPartitionCount n k_A * k_B :=
    Nat.mul_lt_mul_of_pos_right (lt_lcmPartitionCount_of_lt hkA hlt) hkB
  exact Nat.add_lt_add_of_lt_of_le (Nat.pow_lt_pow_left hlt_prod (by omega))
    (Nat.mul_le_mul_left (r * w) hlt_prod.le)

/-- Matrix-vector (`k_B = 1, w = 1`) specialization of `proposedDecodingComplexity`. -/
theorem proposedDecodingComplexity_matVec (k_A r : ℕ) :
    proposedDecodingComplexity k_A 1 r 1 = k_A ^ 3 + r * k_A := by
  simp [proposedDecodingComplexity_def]

end Papers.arxiv_2301_12685
