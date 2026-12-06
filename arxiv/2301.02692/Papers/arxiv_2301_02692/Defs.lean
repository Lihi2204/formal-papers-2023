module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario V. Wüthrich, Johanna Ziegel,
   "Isotonic Recalibration under a Low Signal-to-Noise Ratio", arXiv:2301.02692 (v1),
   https://arxiv.org/abs/2301.02692v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.IsotonicRegression.Bregman
public import PaperLib.Statistics.IsotonicRegression.Pava
public import PaperLib.Statistics.Estimation.ProperScore.AutoCalibration
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Foundational Definitions and APIs for Isotonic Recalibration

Foundational carriers, matrix formulations, PAVA block accessors, left-endpoint covariate-space
step extension, tie-averaging operators, and location-scale response structure for
Wüthrich–Ziegel (`arXiv:2301.02692v1`).
-/

public section

namespace Papers.arxiv_2301_02692

open MeasureTheory
open scoped Matrix

/-! ### Weighted empirical distribution -/

section WeightedEmpiricalMeasure

/-- Weighted empirical measure on `Fin n` assigning mass proportional to `w i` at `i`. -/
@[nolint defsWithUnderscore]
noncomputable def weightedEmpiricalMeasure {n : ℕ} (w : Fin n → ℝ) : Measure (Fin n) :=
  Measure.sum (fun i : Fin n ↦ ENNReal.ofReal (w i / ∑ j, w j) • Measure.dirac i)
theorem weightedEmpiricalMeasure_def {n : ℕ} (w : Fin n → ℝ) :
    weightedEmpiricalMeasure w =
      Measure.sum (fun i : Fin n ↦ ENNReal.ofReal (w i / ∑ j, w j) • Measure.dirac i) := by rfl
theorem weightedEmpiricalMeasure_apply {n : ℕ} (w : Fin n → ℝ) (s : Set (Fin n)) :
    weightedEmpiricalMeasure w s =
      ∑ i : Fin n, s.indicator (fun j ↦ ENNReal.ofReal (w j / ∑ k, w k)) i := by
  rw [weightedEmpiricalMeasure_def, Measure.sum_apply _ (MeasurableSet.of_discrete), tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
  by_cases hi : i ∈ s <;> simp [hi]
@[simp, grind =] theorem weightedEmpiricalMeasure_singleton {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    weightedEmpiricalMeasure w {i} = ENNReal.ofReal (w i / ∑ j, w j) := by
  rw [weightedEmpiricalMeasure_def]; exact Measure.sum_smul_dirac_singleton
theorem weightedEmpiricalMeasure_singleton_toReal {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ j, 0 ≤ w j) (i : Fin n) :
    (weightedEmpiricalMeasure w {i}).toReal = w i / ∑ j, w j := by
  rw [weightedEmpiricalMeasure_singleton, ENNReal.toReal_ofReal]
  exact div_nonneg (hw i) (Finset.sum_nonneg fun j _ ↦ hw j)
theorem weightedEmpiricalMeasure_apply_toReal {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ j, 0 ≤ w j) (s : Set (Fin n)) :
    (weightedEmpiricalMeasure w s).toReal = (∑ i : Fin n, s.indicator w i) / ∑ j, w j := by
  rw [weightedEmpiricalMeasure_apply,
    ENNReal.toReal_sum (fun i _ ↦ by by_cases hi : i ∈ s <;> simp [hi]), Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ s
  · simp only [Set.indicator_of_mem hi]
    exact ENNReal.toReal_ofReal (div_nonneg (hw i) (Finset.sum_nonneg fun j _ ↦ hw j))
  · simp [hi]
theorem isFiniteMeasure_weightedEmpiricalMeasure {n : ℕ} (w : Fin n → ℝ) :
    IsFiniteMeasure (weightedEmpiricalMeasure w) :=
  ⟨by rw [weightedEmpiricalMeasure_apply]; exact ENNReal.sum_lt_top.mpr fun i _ ↦ by simp⟩
theorem weightedEmpiricalMeasure_univ {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) : weightedEmpiricalMeasure w Set.univ = 1 := by
  have hpos : 0 < ∑ j : Fin n, w j :=
    Finset.sum_pos (fun j _ ↦ hw j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [weightedEmpiricalMeasure_apply]; simp only [Set.indicator_univ]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ div_nonneg (hw i).le hpos.le),
    ← Finset.sum_div, div_self hpos.ne', ENNReal.ofReal_one]
/-- `weightedEmpiricalMeasure w` is a probability measure when `0 < n` and `∀ i, 0 < w i`. -/
theorem isProbabilityMeasure_weightedEmpiricalMeasure {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) : IsProbabilityMeasure (weightedEmpiricalMeasure w) :=
  ⟨weightedEmpiricalMeasure_univ hn hw⟩
theorem isProbabilityMeasure_weightedEmpiricalMeasure_neZero {n : ℕ} [NeZero n]
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) :
    IsProbabilityMeasure (weightedEmpiricalMeasure w) :=
  isProbabilityMeasure_weightedEmpiricalMeasure (Nat.pos_of_neZero n) hw
/-- Bochner integral with respect to `weightedEmpiricalMeasure w`. -/
theorem integral_weightedEmpiricalMeasure {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ j, 0 ≤ w j) (f : Fin n → ℝ) :
    ∫ i, f i ∂weightedEmpiricalMeasure w = (∑ i, w i * f i) / ∑ j, w j := by
  rw [weightedEmpiricalMeasure_def,
    MeasureTheory.integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top), tsum_fintype]
  have hsum : ∑ i : Fin n, (ENNReal.ofReal (w i / ∑ j, w j)).toReal • f i =
      ∑ i : Fin n, (w i * f i) / ∑ j, w j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.toReal_ofReal (div_nonneg (hw i) (Finset.sum_nonneg fun j _ ↦ hw j)),
      smul_eq_mul, div_mul_eq_mul_div]
  rw [hsum, ← Finset.sum_div]
/-- Set Bochner integral on `s : Set (Fin n)` with respect to `weightedEmpiricalMeasure w`. -/
theorem setIntegral_weightedEmpiricalMeasure {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ j, 0 ≤ w j) (s : Set (Fin n)) (f : Fin n → ℝ) :
    ∫ i in s, f i ∂weightedEmpiricalMeasure w =
      (∑ i : Fin n, s.indicator (fun j ↦ w j * f j) i) / ∑ j, w j := by
  rw [← MeasureTheory.integral_indicator (MeasurableSet.of_discrete),
    integral_weightedEmpiricalMeasure hw]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hi : i ∈ s <;> simp [hi]
theorem setIntegral_finset_weightedEmpiricalMeasure {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ j, 0 ≤ w j) (S : Finset (Fin n)) (f : Fin n → ℝ) :
    ∫ i in (S : Set (Fin n)), f i ∂weightedEmpiricalMeasure w =
      (∑ i ∈ S, w i * f i) / ∑ j, w j := by
  rw [setIntegral_weightedEmpiricalMeasure hw]
  congr 1; simp_rw [Set.indicator_apply, Finset.mem_coe, Finset.sum_ite_mem, Finset.univ_inter]

end WeightedEmpiricalMeasure

/-! ### Finite-difference constraint matrix and diagonal weight matrix -/

section Matrices

/-- The `(n - 1) × n` finite-difference matrix encoding `μ i ≤ μ (i + 1)` as `A *ᵥ μ ≥ 0`. -/
@[nolint defsWithUnderscore]
def diffConstraintMatrix (n : ℕ) : Matrix (Fin (n - 1)) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (if i.1 + 1 = j.1 then 1 else 0) - (if i.1 = j.1 then 1 else 0)
theorem diffConstraintMatrix_def (n : ℕ) :
    diffConstraintMatrix n =
      Matrix.of fun i j ↦ (if i.1 + 1 = j.1 then 1 else 0) - (if i.1 = j.1 then 1 else 0) := by
  rfl
@[simp, grind =] theorem diffConstraintMatrix_apply (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    diffConstraintMatrix n i j =
      (if i.1 + 1 = j.1 then 1 else 0) - (if i.1 = j.1 then 1 else 0) := by rfl
theorem diffConstraintMatrix_mulVec_apply (n : ℕ) (μ : Fin n → ℝ) (i : Fin (n - 1)) :
    (diffConstraintMatrix n *ᵥ μ) i = μ ⟨i.1 + 1, by omega⟩ - μ ⟨i.1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  have hsum : (∑ j : Fin n, diffConstraintMatrix n i j * μ j) =
      (∑ j : Fin n, if j = ⟨i.1 + 1, by omega⟩ then μ j else 0) -
        (∑ j : Fin n, if j = ⟨i.1, by omega⟩ then μ j else 0) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [diffConstraintMatrix_apply]
    have h1 : (i.1 + 1 = j.1) ↔ (j = (⟨i.1 + 1, by omega⟩ : Fin n)) := by
      simp [Fin.ext_iff, eq_comm]
    have h2 : (i.1 = j.1) ↔ (j = (⟨i.1, by omega⟩ : Fin n)) := by simp [Fin.ext_iff, eq_comm]
    simp only [h1, h2]; split_ifs <;> ring
  rw [hsum, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp
theorem diffConstraintMatrix_transpose_mulVec_apply (n : ℕ) (η : Fin (n - 1) → ℝ) (j : Fin n) :
    ((diffConstraintMatrix n)ᵀ *ᵥ η) j =
      (if h : 0 < j.1 then η ⟨j.1 - 1, by omega⟩ else 0) -
        (if h : j.1 + 1 < n then η ⟨j.1, by omega⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hsum : (∑ i : Fin (n - 1), (diffConstraintMatrix n)ᵀ j i * η i) =
      (∑ i : Fin (n - 1), if i.1 + 1 = j.1 then η i else 0) -
        (∑ i : Fin (n - 1), if i.1 = j.1 then η i else 0) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply, diffConstraintMatrix_apply]; split_ifs <;> ring
  rw [hsum]; congr 1
  · split_ifs with hj
    · have hu : ∀ i : Fin (n - 1), (i.1 + 1 = j.1) ↔ i = ⟨j.1 - 1, by omega⟩ := fun i ↦ by
        simp only [Fin.ext_iff]; omega
      simp_rw [hu, Finset.sum_ite_eq']; simp
    · exact Finset.sum_eq_zero fun i _ ↦ by split_ifs with hi <;> [omega; rfl]
  · split_ifs with hj
    · have hu : ∀ i : Fin (n - 1), (i.1 = j.1) ↔ i = ⟨j.1, by omega⟩ := fun i ↦ by
        simp only [Fin.ext_iff]
      simp_rw [hu, Finset.sum_ite_eq']; simp
    · exact Finset.sum_eq_zero fun i _ ↦ by split_ifs with hi <;> [omega; rfl]
/-- `A *ᵥ μ ≥ 0` holds iff `μ` lies in the isotonic cone on `Fin n`. -/
theorem diffConstraintMatrix_mulVec_nonneg_iff {n : ℕ} (μ : Fin n → ℝ) :
    (∀ i : Fin (n - 1), 0 ≤ (diffConstraintMatrix n *ᵥ μ) i) ↔
      μ ∈ ProbabilityTheory.isotoneCone (id : Fin n → Fin n) := by
  simp only [diffConstraintMatrix_mulVec_apply, sub_nonneg,
    ProbabilityTheory.mem_isotoneCone_iff, id_eq]
  refine ⟨fun h i j hij ↦ ?_, fun h i ↦ h (Fin.mk_le_mk.mpr (Nat.le_succ i.1))⟩
  change i.1 ≤ j.1 at hij
  suffices hstep : ∀ d : ℕ, ∀ hjd : i.1 + d < n, μ i ≤ μ ⟨i.1 + d, hjd⟩ by
    have hfin : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin n) = j := Fin.ext (Nat.add_sub_of_le hij)
    exact hfin ▸ hstep (j.1 - i.1) (by omega)
  intro d; induction d with
  | zero => intro _; exact le_rfl
  | succ d ih => intro hjd; exact le_trans (ih (by omega)) (h ⟨i.1 + d, by omega⟩)

/-- The diagonal weight matrix `diag(w)`. -/
@[nolint defsWithUnderscore]
def weightDiagMatrix {n : ℕ} (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal w
theorem weightDiagMatrix_def {n : ℕ} (w : Fin n → ℝ) :
    weightDiagMatrix w = Matrix.diagonal w := by rfl
@[simp, grind =] theorem weightDiagMatrix_apply {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) :
    weightDiagMatrix w i j = if i = j then w i else 0 := by
  rw [weightDiagMatrix_def, Matrix.diagonal_apply]
theorem weightDiagMatrix_mulVec_apply {n : ℕ} (w v : Fin n → ℝ) (i : Fin n) :
    (weightDiagMatrix w *ᵥ v) i = w i * v i := by rw [weightDiagMatrix_def, Matrix.mulVec_diagonal]
/-- Quadratic-form identification `(y - μ)ᵀ W (y - μ) = weightedSqLoss w y μ`. -/
theorem quadForm_weightDiagMatrix_eq {n : ℕ} (w y μ : Fin n → ℝ) :
    dotProduct (y - μ) (weightDiagMatrix w *ᵥ (y - μ)) =
      ProbabilityTheory.weightedSqLoss w y μ := by
  rw [dotProduct, ProbabilityTheory.weightedSqLoss_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [weightDiagMatrix_mulVec_apply, Pi.sub_apply]; ring

end Matrices

/-! ### Complexity number and PAVA block accessors -/

section ComplexityAndBlocks

/-- The number of maximal constant blocks in the isotonic PAVA solution. -/
@[nolint defsWithUnderscore]
noncomputable def complexityNumber {n : ℕ} (w y : Fin n → ℝ) : ℕ :=
  (ProbabilityTheory.isotoneStandardPavaStack w y).length
theorem complexityNumber_def {n : ℕ} (w y : Fin n → ℝ) :
    complexityNumber w y = (ProbabilityTheory.isotoneStandardPavaStack w y).length := by rfl
@[simp, grind =] theorem complexityNumber_zero (w y : Fin 0 → ℝ) : complexityNumber w y = 0 := by
  rw [complexityNumber_def, ProbabilityTheory.isotoneStandardPavaStack_eq_map_negMean,
    ProbabilityTheory.standardPavaStack_def, ProbabilityTheory.singletonPavaBlocks_def,
    List.finRange_zero, List.map_nil, ProbabilityTheory.pavaRunBlocks_nil, List.map_nil,
    List.length_nil]

private theorem isPavaBlockChain_pavaPoolRev {a : ℕ} :
    ∀ (rev : List ProbabilityTheory.PavaBlock) (B : ProbabilityTheory.PavaBlock),
      ProbabilityTheory.IsPavaBlockChain a B.left rev.reverse →
      (∀ A ∈ rev, A.left < A.right) → B.left < B.right →
      ProbabilityTheory.IsPavaBlockChain a B.right (ProbabilityTheory.pavaPoolRev rev B).reverse
  | [], B, hch, _, hB => by
    rw [List.reverse_nil, ProbabilityTheory.isPavaBlockChain_nil_iff] at hch
    rw [ProbabilityTheory.pavaPoolRev_nil, List.reverse_singleton,
      ProbabilityTheory.isPavaBlockChain_cons_iff, ProbabilityTheory.isPavaBlockChain_nil_iff]
    exact ⟨hch.symm, hB, rfl⟩
  | prev :: rest, B, hch, hrev, hB => by
    rw [List.reverse_cons, ProbabilityTheory.isPavaBlockChain_append_singleton_iff] at hch
    obtain ⟨hadj, hpl, hrc⟩ := hch; rw [ProbabilityTheory.pavaPoolRev_cons]
    split_ifs
    · have hmlt : (prev.merge B).left < (prev.merge B).right := by
        rw [ProbabilityTheory.PavaBlock.merge_left, ProbabilityTheory.PavaBlock.merge_right]
        exact lt_trans hpl (hadj ▸ hB)
      rw [← ProbabilityTheory.PavaBlock.merge_right prev B]
      exact isPavaBlockChain_pavaPoolRev rest (prev.merge B)
        (ProbabilityTheory.PavaBlock.merge_left prev B ▸ hrc)
        (fun A hA ↦ hrev A (List.mem_cons_of_mem prev hA)) hmlt
    · rw [List.reverse_cons, List.reverse_cons]
      have hs : ∀ X : ProbabilityTheory.PavaBlock,
          X.left < X.right → ProbabilityTheory.IsPavaBlockChain X.left X.right [X] :=
        fun X hX ↦ ProbabilityTheory.IsPavaBlockChain.cons X [] rfl hX
          (ProbabilityTheory.IsPavaBlockChain.nil X.right)
      exact (hrc.append (hs prev hpl)).append (hadj ▸ hs B hB)

private theorem isPavaBlockChain_pavaRunBlocks {b : ℕ} {blocks : List ProbabilityTheory.PavaBlock}
    (hchain : ProbabilityTheory.IsPavaBlockChain 0 b blocks) :
    ProbabilityTheory.IsPavaBlockChain 0 b (ProbabilityTheory.pavaRunBlocks blocks) := by
  induction blocks using List.reverseRecOn generalizing b with
  | nil =>
    rw [ProbabilityTheory.isPavaBlockChain_nil_iff] at hchain; subst hchain
    rw [ProbabilityTheory.pavaRunBlocks_nil]; exact ProbabilityTheory.IsPavaBlockChain.nil 0
  | append_singleton bs B ih =>
    rw [ProbabilityTheory.isPavaBlockChain_append_singleton_iff] at hchain
    obtain ⟨rfl, hB, hbs⟩ := hchain; have ih' := ih hbs
    rw [ProbabilityTheory.pavaRunBlocks_append_singleton, ProbabilityTheory.pavaPushBlock_def]
    refine isPavaBlockChain_pavaPoolRev (ProbabilityTheory.pavaRunBlocks bs).reverse B
      (by rw [List.reverse_reverse]; exact ih') (fun A hA ↦ ?_) hB
    rw [List.mem_reverse] at hA; exact (ih'.bounds_of_mem hA).2.1

private theorem isPavaBlockChain_map_negMean {a b : ℕ} {stk : List ProbabilityTheory.PavaBlock}
    (h : ProbabilityTheory.IsPavaBlockChain a b stk) :
    ProbabilityTheory.IsPavaBlockChain a b (stk.map ProbabilityTheory.PavaBlock.negMean) := by
  induction h with
  | nil _ => simp
  | cons _ _ h1 h2 _ ih =>
    rw [List.map_cons, ProbabilityTheory.isPavaBlockChain_cons_iff]; exact ⟨h1, h2, ih⟩

/-- The isotonic PAVA stack forms a contiguous block chain partitioning `[0, n)`. -/
theorem isPavaBlockChain_isotoneStandardPavaStack {n : ℕ} (w y : Fin n → ℝ) :
    ProbabilityTheory.IsPavaBlockChain 0 n (ProbabilityTheory.isotoneStandardPavaStack w y) := by
  rw [ProbabilityTheory.isotoneStandardPavaStack_eq_map_negMean]
  refine isPavaBlockChain_map_negMean ?_; rw [ProbabilityTheory.standardPavaStack_def]
  exact isPavaBlockChain_pavaRunBlocks
    (ProbabilityTheory.isPavaBlockChain_singletonPavaBlocks w (-y))
theorem mem_isotoneStandardPavaStack_bounds {n : ℕ} {w y : Fin n → ℝ}
    {B : ProbabilityTheory.PavaBlock} (hB : B ∈ ProbabilityTheory.isotoneStandardPavaStack w y) :
    0 ≤ B.left ∧ B.left < B.right ∧ B.right ≤ n :=
  (isPavaBlockChain_isotoneStandardPavaStack w y).bounds_of_mem hB
theorem complexityNumber_pos {n : ℕ} (hn : 0 < n) (w y : Fin n → ℝ) :
    0 < complexityNumber w y := by
  rw [complexityNumber_def]; by_contra h0
  have hlen : (ProbabilityTheory.isotoneStandardPavaStack w y).length = 0 := by omega
  rw [List.length_eq_zero_iff] at hlen
  have hch := isPavaBlockChain_isotoneStandardPavaStack w y
  rw [hlen, ProbabilityTheory.isPavaBlockChain_nil_iff] at hch; omega
theorem complexityNumber_le {n : ℕ} (w y : Fin n → ℝ) : complexityNumber w y ≤ n := by
  rw [complexityNumber_def, ProbabilityTheory.isotoneStandardPavaStack_eq_map_negMean,
    List.length_map, ProbabilityTheory.standardPavaStack_def]
  refine le_trans (ProbabilityTheory.pavaRunBlocks_length_le _) ?_
  rw [ProbabilityTheory.singletonPavaBlocks_def, List.length_map, List.length_finRange]
theorem pos_of_fin_complexityNumber {n : ℕ} {w y : Fin n → ℝ}
    (k : Fin (complexityNumber w y)) : 0 < n :=
  lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le k.1) k.isLt) (complexityNumber_le w y)

/-- Inclusive left endpoint of the `k`-th PAVA block. -/
@[nolint defsWithUnderscore]
noncomputable def blockLeft {n : ℕ} (w y : Fin n → ℝ) (k : Fin (complexityNumber w y)) : ℕ :=
  ((ProbabilityTheory.isotoneStandardPavaStack w y)[k.1]'(complexityNumber_def w y ▸ k.isLt)).left
theorem blockLeft_def {n : ℕ} (w y : Fin n → ℝ) (k : Fin (complexityNumber w y)) :
    blockLeft w y k =
      ((ProbabilityTheory.isotoneStandardPavaStack w y)[k.1]'(complexityNumber_def w y ▸
        k.isLt)).left := by rfl
/-- Exclusive right endpoint of the `k`-th PAVA block. -/
@[nolint defsWithUnderscore]
noncomputable def blockRight {n : ℕ} (w y : Fin n → ℝ) (k : Fin (complexityNumber w y)) : ℕ :=
  ((ProbabilityTheory.isotoneStandardPavaStack w y)[k.1]'(complexityNumber_def w y ▸
    k.isLt)).right
theorem blockRight_def {n : ℕ} (w y : Fin n → ℝ) (k : Fin (complexityNumber w y)) :
    blockRight w y k =
      ((ProbabilityTheory.isotoneStandardPavaStack w y)[k.1]'(complexityNumber_def w y ▸
        k.isLt)).right := by rfl
/-- Finite index set `[blockLeft k, blockRight k)` in `Fin n` of the `k`-th PAVA block. -/
@[nolint defsWithUnderscore]
noncomputable def blockFinset {n : ℕ} (w y : Fin n → ℝ)
    (k : Fin (complexityNumber w y)) : Finset (Fin n) :=
  ((ProbabilityTheory.isotoneStandardPavaStack w y)[k.1]'(complexityNumber_def w y ▸
    k.isLt)).finset n
theorem blockFinset_def {n : ℕ} (w y : Fin n → ℝ) (k : Fin (complexityNumber w y)) :
    blockFinset w y k =
      ((ProbabilityTheory.isotoneStandardPavaStack w y)[k.1]'(complexityNumber_def w y ▸
        k.isLt)).finset n := by rfl
/-- Weighted response mean on the `k`-th PAVA block. -/
@[nolint defsWithUnderscore]
noncomputable def blockMean {n : ℕ} (w y : Fin n → ℝ) (k : Fin (complexityNumber w y)) : ℝ :=
  ((ProbabilityTheory.isotoneStandardPavaStack w y)[k.1]'(complexityNumber_def w y ▸
    k.isLt)).mean
theorem blockMean_def {n : ℕ} (w y : Fin n → ℝ) (k : Fin (complexityNumber w y)) :
    blockMean w y k =
      ((ProbabilityTheory.isotoneStandardPavaStack w y)[k.1]'(complexityNumber_def w y ▸
        k.isLt)).mean := by rfl

theorem blockLeft_lt_blockRight {n : ℕ} (w y : Fin n → ℝ) (k : Fin (complexityNumber w y)) :
    blockLeft w y k < blockRight w y k :=
  (mem_isotoneStandardPavaStack_bounds (List.getElem_mem _)).2.1
theorem blockRight_le {n : ℕ} (w y : Fin n → ℝ) (k : Fin (complexityNumber w y)) :
    blockRight w y k ≤ n := (mem_isotoneStandardPavaStack_bounds (List.getElem_mem _)).2.2
theorem blockLeft_lt {n : ℕ} (w y : Fin n → ℝ) (k : Fin (complexityNumber w y)) :
    blockLeft w y k < n := lt_of_lt_of_le (blockLeft_lt_blockRight w y k) (blockRight_le w y k)

private theorem isPavaBlockChain_head_left {a b : ℕ} {stk : List ProbabilityTheory.PavaBlock}
    (h : ProbabilityTheory.IsPavaBlockChain a b stk) (hpos : 0 < stk.length) :
    (stk[0]'hpos).left = a := by
  cases h with | nil _ => simp at hpos | cons _ _ h1 _ _ => exact h1

private theorem isPavaBlockChain_last_right {a b : ℕ} {stk : List ProbabilityTheory.PavaBlock}
    (h : ProbabilityTheory.IsPavaBlockChain a b stk) (hpos : 0 < stk.length) :
    (stk[stk.length - 1]'(Nat.sub_lt hpos Nat.one_pos)).right = b := by
  induction h with
  | nil _ => simp at hpos
  | cons _ rest _ _ h3 ih =>
    cases rest with
    | nil => rw [ProbabilityTheory.isPavaBlockChain_nil_iff] at h3; simpa using h3
    | cons _ _ => simpa using ih (by simp)

private theorem isPavaBlockChain_succ_left {a b : ℕ} {stk : List ProbabilityTheory.PavaBlock}
    (h : ProbabilityTheory.IsPavaBlockChain a b stk) :
    ∀ k : ℕ, ∀ hk : k + 1 < stk.length,
      (stk[k]'(Nat.lt_of_succ_lt hk)).right = (stk[k + 1]'hk).left := by
  induction h with
  | nil _ => intro k hk; simp at hk
  | cons _ rest _ _ h3 ih =>
    intro k hk; cases k with
    | zero => simpa using (isPavaBlockChain_head_left h3 (by simpa using hk)).symm
    | succ k' => simpa using ih k' (by simpa using hk)

theorem blockLeft_zero {n : ℕ} (hn : 0 < n) (w y : Fin n → ℝ) :
    blockLeft w y ⟨0, complexityNumber_pos hn w y⟩ = 0 :=
  isPavaBlockChain_head_left (isPavaBlockChain_isotoneStandardPavaStack w y)
    (complexityNumber_pos hn w y)
theorem blockRight_last {n : ℕ} (hn : 0 < n) (w y : Fin n → ℝ) :
    blockRight w y ⟨complexityNumber w y - 1,
      Nat.sub_lt (complexityNumber_pos hn w y) Nat.one_pos⟩ = n :=
  isPavaBlockChain_last_right (isPavaBlockChain_isotoneStandardPavaStack w y)
    (complexityNumber_pos hn w y)
theorem blockRight_eq_blockLeft_succ {n : ℕ} (w y : Fin n → ℝ) (k : ℕ)
    (hk : k + 1 < complexityNumber w y) :
    blockRight w y ⟨k, Nat.lt_of_succ_lt hk⟩ = blockLeft w y ⟨k + 1, hk⟩ :=
  isPavaBlockChain_succ_left (isPavaBlockChain_isotoneStandardPavaStack w y) k hk
theorem blockRight_le_blockLeft_of_lt {n : ℕ} (w y : Fin n → ℝ)
    {i j : Fin (complexityNumber w y)} (hij : i < j) :
    blockRight w y i ≤ blockLeft w y j := by
  have hdiff : ∀ d : ℕ, ∀ hid : i.1 + 1 + d < complexityNumber w y,
      blockRight w y i ≤ blockLeft w y ⟨i.1 + 1 + d, hid⟩ := by
    intro d; induction d with
    | zero => intro hid; exact le_of_eq (blockRight_eq_blockLeft_succ w y i.1 hid)
    | succ d ih =>
      intro hid; have hmid : i.1 + 1 + d < complexityNumber w y := by omega
      exact le_trans (ih hmid) (le_trans (blockLeft_lt_blockRight w y ⟨i.1 + 1 + d, hmid⟩).le
        (blockRight_eq_blockLeft_succ w y (i.1 + 1 + d) hid).le)
  have hlt : i.1 < j.1 := hij
  have hj : i.1 + 1 + (j.1 - i.1 - 1) < complexityNumber w y := by omega
  have hfin : (⟨i.1 + 1 + (j.1 - i.1 - 1), hj⟩ : Fin (complexityNumber w y)) = j :=
    Fin.ext (by dsimp; omega)
  exact hfin ▸ hdiff (j.1 - i.1 - 1) hj
theorem strictMono_blockLeft {n : ℕ} (w y : Fin n → ℝ) : StrictMono (blockLeft w y) :=
  fun _ _ hij ↦
    lt_of_lt_of_le (blockLeft_lt_blockRight w y _) (blockRight_le_blockLeft_of_lt w y hij)
theorem strictMono_blockRight {n : ℕ} (w y : Fin n → ℝ) : StrictMono (blockRight w y) :=
  fun _ _ hij ↦
    lt_of_le_of_lt (blockRight_le_blockLeft_of_lt w y hij) (blockLeft_lt_blockRight w y _)
/-- Block means are strictly increasing across PAVA blocks under positive weights. -/
theorem strictMono_blockMean {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j) (y : Fin n → ℝ) :
    StrictMono (blockMean w y) := by
  intro i j hij
  have hpair := ProbabilityTheory.pairwise_lt_isotoneStandardPavaStack_mean (z := y) hw
  rw [List.pairwise_iff_getElem] at hpair
  have hres := hpair i.1 j.1 (by simp [← complexityNumber_def, i.isLt])
    (by simp [← complexityNumber_def, j.isLt]) hij
  rw [List.getElem_map, List.getElem_map] at hres; simpa only [blockMean_def] using hres
theorem blockFinset_eq_finInterval {n : ℕ} (w y : Fin n → ℝ) (k : Fin (complexityNumber w y)) :
    blockFinset w y k =
      ProbabilityTheory.finInterval n (blockLeft w y k) (blockRight w y k) := by rfl
@[simp, grind =] theorem mem_blockFinset_iff {n : ℕ} (w y : Fin n → ℝ)
    (k : Fin (complexityNumber w y)) (j : Fin n) :
    j ∈ blockFinset w y k ↔ blockLeft w y k ≤ j.1 ∧ j.1 < blockRight w y k := by
  rw [blockFinset_def, ProbabilityTheory.PavaBlock.mem_finset_iff, blockLeft_def, blockRight_def]
theorem blockFinset_nonempty {n : ℕ} (w y : Fin n → ℝ) (k : Fin (complexityNumber w y)) :
    (blockFinset w y k).Nonempty := by
  rw [blockFinset_eq_finInterval]
  exact ProbabilityTheory.finInterval_nonempty (blockLeft_lt_blockRight w y k)
    (blockRight_le w y k)
theorem disjoint_blockFinset {n : ℕ} (w y : Fin n → ℝ) {k₁ k₂ : Fin (complexityNumber w y)}
    (hne : k₁ ≠ k₂) : Disjoint (blockFinset w y k₁) (blockFinset w y k₂) := by
  rw [blockFinset_eq_finInterval, blockFinset_eq_finInterval]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ProbabilityTheory.disjoint_finInterval (blockRight_le_blockLeft_of_lt w y hlt)
  · exact (ProbabilityTheory.disjoint_finInterval (blockRight_le_blockLeft_of_lt w y hgt)).symm
theorem exists_mem_blockFinset {n : ℕ} (w y : Fin n → ℝ) (j : Fin n) :
    ∃ k : Fin (complexityNumber w y), j ∈ blockFinset w y k := by
  obtain ⟨B, hB, hj⟩ :=
    (isPavaBlockChain_isotoneStandardPavaStack w y).exists_mem_finset (Nat.zero_le j.1) j.isLt
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hB
  exact ⟨⟨k, complexityNumber_def w y ▸ hk⟩, hj⟩
/-- `isotoneLSE id w y` equals `blockMean w y k` on `blockFinset w y k`. -/
theorem isotoneLSE_eq_blockMean_of_mem {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y : Fin n → ℝ) {k : Fin (complexityNumber w y)} {j : Fin n}
    (hj : j ∈ blockFinset w y k) :
    ProbabilityTheory.isotoneLSE (id : Fin n → Fin n) w y j = blockMean w y k := by
  rw [← ProbabilityTheory.isotoneStandardPava_eq_isotoneLSE hw,
    ← ProbabilityTheory.pavaEvalStack_isotoneStandardPavaStack, blockMean_def]
  exact (isPavaBlockChain_isotoneStandardPavaStack w y).pavaEvalStack_eq_mean
    (List.getElem_mem _) hj
/-- `blockMean w y k` equals the weighted mean of `y` over `blockFinset w y k`. -/
theorem weightedMean_blockFinset_eq_blockMean {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y : Fin n → ℝ) (k : Fin (complexityNumber w y)) :
    ProbabilityTheory.weightedMean w y (blockFinset w y k) = blockMean w y k := by
  rw [blockFinset_def, blockMean_def]
  exact (ProbabilityTheory.isDualSplitBlock_of_mem_isotoneStandardPavaStack hw
    (List.getElem_mem _)).2.2.2.1.symm
theorem blockFinset_eq_levelFinset {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y : Fin n → ℝ) (k : Fin (complexityNumber w y)) :
    blockFinset w y k =
      ProbabilityTheory.levelFinset
        (ProbabilityTheory.isotoneLSE (id : Fin n → Fin n) w y) (blockMean w y k) := by
  rw [blockFinset_def, blockMean_def]
  exact ProbabilityTheory.finset_eq_levelFinset_of_mem_isotoneStandardPavaStack hw
    (List.getElem_mem _)

end ComplexityAndBlocks

/-! ### Left-endpoint covariate-space step extension and partition -/

section StepExtensionAndPartition

/-- The maximal PAVA block index whose left threshold does not exceed `π ξ`. -/
@[nolint defsWithUnderscore]
noncomputable def stepBlockIndex {n : ℕ} {χ : Type*} (w : Fin n → ℝ) (x : Fin n → χ)
    (π : χ → ℝ) (y : Fin n → ℝ) (ξ : χ) (hn : 0 < n) : Fin (complexityNumber w y) :=
  (@Finset.filter (Fin (complexityNumber w y))
    (fun k ↦ k.1 = 0 ∨ π (x ⟨blockLeft w y k, blockLeft_lt w y k⟩) ≤ π ξ)
    (Classical.decPred _) Finset.univ).max'
    ⟨⟨0, complexityNumber_pos hn w y⟩, by simp⟩
theorem stepBlockIndex_def {n : ℕ} {χ : Type*} (w : Fin n → ℝ) (x : Fin n → χ)
    (π : χ → ℝ) (y : Fin n → ℝ) (ξ : χ) (hn : 0 < n) :
    stepBlockIndex w x π y ξ hn =
      (@Finset.filter (Fin (complexityNumber w y))
        (fun k ↦ k.1 = 0 ∨ π (x ⟨blockLeft w y k, blockLeft_lt w y k⟩) ≤ π ξ)
        (Classical.decPred _) Finset.univ).max'
        ⟨⟨0, complexityNumber_pos hn w y⟩, by simp⟩ := by rfl
/-- Characterization of `stepBlockIndex w x π y ξ hn = k`. -/
theorem stepBlockIndex_eq_iff {n : ℕ} {χ : Type*} (w : Fin n → ℝ) (x : Fin n → χ)
    (π : χ → ℝ) (y : Fin n → ℝ) (ξ : χ) (hn : 0 < n) (k : Fin (complexityNumber w y)) :
    stepBlockIndex w x π y ξ hn = k ↔
      (k.1 = 0 ∨ π (x ⟨blockLeft w y k, blockLeft_lt w y k⟩) ≤ π ξ) ∧
        ∀ j : Fin (complexityNumber w y), k < j →
          π ξ < π (x ⟨blockLeft w y j, blockLeft_lt w y j⟩) := by
  let S : Finset (Fin (complexityNumber w y)) :=
    @Finset.filter (Fin (complexityNumber w y))
      (fun m ↦ m.1 = 0 ∨ π (x ⟨blockLeft w y m, blockLeft_lt w y m⟩) ≤ π ξ)
      (Classical.decPred _) Finset.univ
  have hmem : ∀ m, m ∈ S ↔ m.1 = 0 ∨ π (x ⟨blockLeft w y m, blockLeft_lt w y m⟩) ≤ π ξ := by
    intro m; simp [S]
  have hne : S.Nonempty := ⟨⟨0, complexityNumber_pos hn w y⟩, (hmem _).mpr (Or.inl rfl)⟩
  have hstep : stepBlockIndex w x π y ξ hn = S.max' hne := by rw [stepBlockIndex_def]
  rw [hstep, Finset.max'_eq_iff, hmem]
  refine ⟨fun ⟨hk, hmax⟩ ↦ ⟨hk, fun j hkj ↦ ?_⟩, fun ⟨hk, hgt⟩ ↦ ⟨hk, fun j hj ↦ ?_⟩⟩
  · by_contra hle; exact (not_le_of_gt hkj) (hmax j ((hmem j).mpr (Or.inr (not_lt.mp hle))))
  · rw [hmem] at hj; by_contra hlt; have hkj : k < j := lt_of_not_ge hlt
    rcases hj with hj0 | hle
    · change k.1 < j.1 at hkj; omega
    · exact (not_le_of_gt (hgt j hkj)) hle
theorem stepBlockIndex_mono_of_le {n : ℕ} {χ : Type*} (w : Fin n → ℝ) (x : Fin n → χ)
    (π : χ → ℝ) (y : Fin n → ℝ) {ξ₁ ξ₂ : χ} (hn : 0 < n) (hξ : π ξ₁ ≤ π ξ₂) :
    stepBlockIndex w x π y ξ₁ hn ≤ stepBlockIndex w x π y ξ₂ hn := by
  rw [stepBlockIndex_def, stepBlockIndex_def]
  refine Finset.max'_le _ _ _ fun j hj ↦ Finset.le_max' _ _ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.imp id (fun h ↦ le_trans h hξ)

/-- Left-endpoint step-function extension of the isotonic regression estimator to `χ`. -/
@[nolint defsWithUnderscore]
noncomputable def isotonicStepExtension {n : ℕ} {χ : Type*} (w : Fin n → ℝ) (x : Fin n → χ)
    (π : χ → ℝ) (y : Fin n → ℝ) (ξ : χ) : ℝ :=
  @dite ℝ (0 < n ∧ ∀ j, 0 < w j) (Classical.propDecidable _)
    (fun h ↦ blockMean w y (stepBlockIndex w x π y ξ h.1)) (fun _ ↦ 0)
theorem isotonicStepExtension_def {n : ℕ} {χ : Type*} (w : Fin n → ℝ) (x : Fin n → χ)
    (π : χ → ℝ) (y : Fin n → ℝ) (ξ : χ) :
    isotonicStepExtension w x π y ξ =
      @dite ℝ (0 < n ∧ ∀ j, 0 < w j) (Classical.propDecidable _)
        (fun h ↦ blockMean w y (stepBlockIndex w x π y ξ h.1)) (fun _ ↦ 0) := by rfl
theorem isotonicStepExtension_eq_blockMean {n : ℕ} {χ : Type*} {w : Fin n → ℝ}
    (hn : 0 < n) (hw : ∀ j, 0 < w j) (x : Fin n → χ) (π : χ → ℝ) (y : Fin n → ℝ) (ξ : χ) :
    isotonicStepExtension w x π y ξ = blockMean w y (stepBlockIndex w x π y ξ hn) := by
  rw [isotonicStepExtension_def]; split_ifs with h
  · rfl
  · exact absurd ⟨hn, hw⟩ h
theorem isotonicStepExtension_of_zero {χ : Type*} (w : Fin 0 → ℝ) (x : Fin 0 → χ)
    (π : χ → ℝ) (y : Fin 0 → ℝ) (ξ : χ) : isotonicStepExtension w x π y ξ = 0 := by
  rw [isotonicStepExtension_def]; split_ifs with h
  · exact absurd h.1 (Nat.lt_irrefl 0)
  · rfl
theorem isotonicStepExtension_of_not_forall_pos {n : ℕ} {χ : Type*} {w : Fin n → ℝ}
    (hw : ¬ ∀ j, 0 < w j) (x : Fin n → χ) (π : χ → ℝ) (y : Fin n → ℝ) (ξ : χ) :
    isotonicStepExtension w x π y ξ = 0 := by
  rw [isotonicStepExtension_def]; split_ifs with h
  · exact absurd h.2 hw
  · rfl
theorem isotonicStepExtension_of_complexity_one {n : ℕ} {χ : Type*} {w : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (x : Fin n → χ) (π : χ → ℝ) (y : Fin n → ℝ)
    (hc : complexityNumber w y = 1) (ξ : χ) :
    isotonicStepExtension w x π y ξ = blockMean w y ⟨0, by omega⟩ := by
  have hn : 0 < n := pos_of_fin_complexityNumber (w := w) (y := y) ⟨0, by omega⟩
  rw [isotonicStepExtension_eq_blockMean hn hw]; congr 1; exact Fin.ext (by omega)
/-- Below the second block's left threshold, `isotonicStepExtension` takes the first block mean. -/
theorem isotonicStepExtension_of_lt_second {n : ℕ} {χ : Type*} {w : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) {x : Fin n → χ} {π : χ → ℝ} (hmono : Monotone (π ∘ x))
    (y : Fin n → ℝ) (h1 : 1 < complexityNumber w y) {ξ : χ}
    (hξ : π ξ < π (x ⟨blockLeft w y ⟨1, h1⟩, blockLeft_lt w y ⟨1, h1⟩⟩)) :
    isotonicStepExtension w x π y ξ = blockMean w y ⟨0, lt_trans Nat.zero_lt_one h1⟩ := by
  have hn : 0 < n := pos_of_fin_complexityNumber (w := w) (y := y) ⟨1, h1⟩
  rw [isotonicStepExtension_eq_blockMean hn hw]
  have hind : stepBlockIndex w x π y ξ hn = ⟨0, lt_trans Nat.zero_lt_one h1⟩ := by
    rw [stepBlockIndex_eq_iff]; refine ⟨Or.inl rfl, fun j hj ↦ ?_⟩
    have hle : blockLeft w y ⟨1, h1⟩ ≤ blockLeft w y j :=
      (strictMono_blockLeft w y).monotone (Fin.mk_le_mk.mpr (by change 0 < j.1 at hj; omega))
    exact lt_of_lt_of_le hξ (hmono (Fin.mk_le_mk.mpr hle))
  rw [hind]
/-- On `[π(x_{left k}), π(x_{left (k+1)}))`, `isotonicStepExtension` equals `blockMean w y k`. -/
theorem isotonicStepExtension_of_mem_interval {n : ℕ} {χ : Type*} {w : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) {x : Fin n → χ} {π : χ → ℝ} (hmono : Monotone (π ∘ x))
    (y : Fin n → ℝ) (k : ℕ) (hk1 : k + 1 < complexityNumber w y) {ξ : χ}
    (hlo : π (x ⟨blockLeft w y ⟨k, Nat.lt_of_succ_lt hk1⟩,
      blockLeft_lt w y ⟨k, Nat.lt_of_succ_lt hk1⟩⟩) ≤ π ξ)
    (hhi : π ξ < π (x ⟨blockLeft w y ⟨k + 1, hk1⟩, blockLeft_lt w y ⟨k + 1, hk1⟩⟩)) :
    isotonicStepExtension w x π y ξ = blockMean w y ⟨k, Nat.lt_of_succ_lt hk1⟩ := by
  have hn : 0 < n := pos_of_fin_complexityNumber (w := w) (y := y) ⟨k + 1, hk1⟩
  rw [isotonicStepExtension_eq_blockMean hn hw]
  have hind : stepBlockIndex w x π y ξ hn = ⟨k, Nat.lt_of_succ_lt hk1⟩ := by
    rw [stepBlockIndex_eq_iff]; refine ⟨Or.inr hlo, fun j hj ↦ ?_⟩
    have hle : blockLeft w y ⟨k + 1, hk1⟩ ≤ blockLeft w y j :=
      (strictMono_blockLeft w y).monotone (Fin.mk_le_mk.mpr (by change k < j.1 at hj; omega))
    exact lt_of_lt_of_le hhi (hmono (Fin.mk_le_mk.mpr hle))
  rw [hind]
/-- Above the last block's left threshold, `isotonicStepExtension` equals the last block mean. -/
theorem isotonicStepExtension_of_ge_last {n : ℕ} {χ : Type*} (hn : 0 < n) {w : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (x : Fin n → χ) (π : χ → ℝ) (y : Fin n → ℝ) {ξ : χ}
    (hlast : π (x ⟨blockLeft w y ⟨complexityNumber w y - 1,
        Nat.sub_lt (complexityNumber_pos hn w y) Nat.one_pos⟩,
      blockLeft_lt w y ⟨complexityNumber w y - 1,
        Nat.sub_lt (complexityNumber_pos hn w y) Nat.one_pos⟩⟩) ≤ π ξ) :
    isotonicStepExtension w x π y ξ =
      blockMean w y ⟨complexityNumber w y - 1,
        Nat.sub_lt (complexityNumber_pos hn w y) Nat.one_pos⟩ := by
  rw [isotonicStepExtension_eq_blockMean hn hw]
  have hind : stepBlockIndex w x π y ξ hn =
      ⟨complexityNumber w y - 1, Nat.sub_lt (complexityNumber_pos hn w y) Nat.one_pos⟩ := by
    rw [stepBlockIndex_eq_iff]
    exact ⟨Or.inr hlast, fun j hj ↦ absurd hj (not_lt_of_ge (by
      change j.1 ≤ complexityNumber w y - 1; omega))⟩
  rw [hind]
/-- On sample points `x j` under `StrictMono (π ∘ x)`, `isotonicStepExtension` equals
`ProbabilityTheory.isotoneLSE id w y j`. -/
theorem isotonicStepExtension_sample_eq {n : ℕ} {χ : Type*} {w : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) {x : Fin n → χ} {π : χ → ℝ} (hs : StrictMono (π ∘ x))
    (y : Fin n → ℝ) (j : Fin n) :
    isotonicStepExtension w x π y (x j) = ProbabilityTheory.isotoneLSE id w y j := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le j.1) j.isLt
  obtain ⟨k, hk⟩ := exists_mem_blockFinset w y j
  have hmem := (mem_blockFinset_iff w y k j).mp hk
  have hind : stepBlockIndex w x π y (x j) hn = k := by
    rw [stepBlockIndex_eq_iff]
    refine ⟨Or.inr (hs.monotone (Fin.mk_le_mk.mpr hmem.1)), fun k' hk' ↦ ?_⟩
    exact hs (Fin.mk_lt_mk.mpr (lt_of_lt_of_le hmem.2 (blockRight_le_blockLeft_of_lt w y hk')))
  rw [isotonicStepExtension_eq_blockMean hn hw, hind, isotoneLSE_eq_blockMean_of_mem hw y hk]
theorem isotonicStepExtension_mono_of_le {n : ℕ} {χ : Type*} (w : Fin n → ℝ) (x : Fin n → χ)
    (π : χ → ℝ) (y : Fin n → ℝ) {ξ₁ ξ₂ : χ} (hξ : π ξ₁ ≤ π ξ₂) :
    isotonicStepExtension w x π y ξ₁ ≤ isotonicStepExtension w x π y ξ₂ := by
  by_cases h : 0 < n ∧ ∀ j, 0 < w j
  · rw [isotonicStepExtension_eq_blockMean h.1 h.2, isotonicStepExtension_eq_blockMean h.1 h.2]
    exact (strictMono_blockMean h.2 y).monotone (stepBlockIndex_mono_of_le w x π y h.1 hξ)
  · rw [isotonicStepExtension_def, isotonicStepExtension_def]; split_ifs; simp_all

/-- Covariate-space partition cell `{ξ : χ | isotonicStepExtension w x π y ξ = blockMean k}`. -/
@[nolint defsWithUnderscore]
def covariatePartition {n : ℕ} {χ : Type*} (w : Fin n → ℝ) (x : Fin n → χ) (π : χ → ℝ)
    (y : Fin n → ℝ) (k : Fin (complexityNumber w y)) : Set χ :=
  {ξ : χ | isotonicStepExtension w x π y ξ = blockMean w y k}
theorem covariatePartition_def {n : ℕ} {χ : Type*} (w : Fin n → ℝ) (x : Fin n → χ)
    (π : χ → ℝ) (y : Fin n → ℝ) (k : Fin (complexityNumber w y)) :
    covariatePartition w x π y k =
      {ξ : χ | isotonicStepExtension w x π y ξ = blockMean w y k} := by rfl
@[simp, grind =] theorem mem_covariatePartition_iff {n : ℕ} {χ : Type*} (w : Fin n → ℝ)
    (x : Fin n → χ) (π : χ → ℝ) (y : Fin n → ℝ) (k : Fin (complexityNumber w y)) (ξ : χ) :
    ξ ∈ covariatePartition w x π y k ↔
      isotonicStepExtension w x π y ξ = blockMean w y k := by rfl
theorem mem_covariatePartition_iff_stepBlockIndex {n : ℕ} {χ : Type*} {w : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (x : Fin n → χ) (π : χ → ℝ) (y : Fin n → ℝ)
    (k : Fin (complexityNumber w y)) (ξ : χ) :
    ξ ∈ covariatePartition w x π y k ↔
      stepBlockIndex w x π y ξ (pos_of_fin_complexityNumber k) = k := by
  rw [mem_covariatePartition_iff,
    isotonicStepExtension_eq_blockMean (pos_of_fin_complexityNumber k) hw]
  exact (strictMono_blockMean hw y).injective.eq_iff
theorem pairwise_disjoint_covariatePartition {n : ℕ} {χ : Type*} {w : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (x : Fin n → χ) (π : χ → ℝ) (y : Fin n → ℝ) :
    Pairwise fun k₁ k₂ ↦
      Disjoint (covariatePartition w x π y k₁) (covariatePartition w x π y k₂) := by
  intro k₁ k₂ hne; rw [Set.disjoint_left]; intro ξ h1 h2
  rw [mem_covariatePartition_iff] at h1 h2
  exact hne ((strictMono_blockMean hw y).injective (h1.symm.trans h2))
theorem iUnion_covariatePartition {n : ℕ} {χ : Type*} (hn : 0 < n) {w : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (x : Fin n → χ) (π : χ → ℝ) (y : Fin n → ℝ) :
    (⋃ k, covariatePartition w x π y k) = Set.univ := by
  ext ξ; simp only [Set.mem_iUnion, mem_covariatePartition_iff, Set.mem_univ, iff_true]
  exact ⟨stepBlockIndex w x π y ξ hn, isotonicStepExtension_eq_blockMean hn hw x π y ξ⟩
theorem sample_mem_covariatePartition_of_mem_blockFinset {n : ℕ} {χ : Type*} {w : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) {x : Fin n → χ} {π : χ → ℝ} (hs : StrictMono (π ∘ x))
    (y : Fin n → ℝ) {k : Fin (complexityNumber w y)} {j : Fin n} (hj : j ∈ blockFinset w y k) :
    x j ∈ covariatePartition w x π y k := by
  rw [mem_covariatePartition_iff, isotonicStepExtension_sample_eq hw hs y j,
    isotoneLSE_eq_blockMean_of_mem hw y hj]

end StepExtensionAndPartition

/-! ### Tie averaging and location-scale responses -/

section TieAveragingAndLocationScale

/-- Equivalence class `{j : Fin n | r j = r i}` of indices tied with `i` under `r`. -/
@[nolint defsWithUnderscore]
noncomputable def tieClass {n : ℕ} (r : Fin n → ℝ) (i : Fin n) : Finset (Fin n) :=
  ProbabilityTheory.levelFinset r (r i)
theorem tieClass_def {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    tieClass r i = ProbabilityTheory.levelFinset r (r i) := by rfl
@[simp, grind =] theorem mem_tieClass_iff {n : ℕ} (r : Fin n → ℝ) (i j : Fin n) :
    j ∈ tieClass r i ↔ r j = r i := by rw [tieClass_def, ProbabilityTheory.mem_levelFinset_iff]
theorem self_mem_tieClass {n : ℕ} (r : Fin n → ℝ) (i : Fin n) : i ∈ tieClass r i :=
  (mem_tieClass_iff r i i).mpr rfl
theorem tieClass_nonempty {n : ℕ} (r : Fin n → ℝ) (i : Fin n) : (tieClass r i).Nonempty :=
  ⟨i, self_mem_tieClass r i⟩
theorem tieClass_eq_of_eq {n : ℕ} {r : Fin n → ℝ} {i j : Fin n} (h : r i = r j) :
    tieClass r i = tieClass r j := by rw [tieClass_def, tieClass_def, h]

/-- Tie-averaged case weights assigning `(∑_{j : r j = r i} w j) / #{j : r j = r i}` to `i`. -/
@[nolint defsWithUnderscore]
noncomputable def tieAveragedWeights {n : ℕ} (r w : Fin n → ℝ) (i : Fin n) : ℝ :=
  ProbabilityTheory.setWeight w (tieClass r i) / (tieClass r i).card
theorem tieAveragedWeights_def {n : ℕ} (r w : Fin n → ℝ) :
    tieAveragedWeights r w =
      fun i ↦ ProbabilityTheory.setWeight w (tieClass r i) / (tieClass r i).card := by rfl
@[simp, grind =] theorem tieAveragedWeights_apply {n : ℕ} (r w : Fin n → ℝ) (i : Fin n) :
    tieAveragedWeights r w i =
      ProbabilityTheory.setWeight w (tieClass r i) / (tieClass r i).card := by rfl
theorem tieAveragedWeights_pos {n : ℕ} (r : Fin n → ℝ) {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (i : Fin n) : 0 < tieAveragedWeights r w i :=
  div_pos (ProbabilityTheory.setWeight_pos hw (tieClass_nonempty r i))
    (Nat.cast_pos.mpr (tieClass_nonempty r i).card_pos)

/-- Tie-averaged responses assigning the weighted mean over `tieClass r i` to `i`. -/
@[nolint defsWithUnderscore]
noncomputable def tieAveragedResponses {n : ℕ} (r w y : Fin n → ℝ) (i : Fin n) : ℝ :=
  ProbabilityTheory.weightedMean w y (tieClass r i)
theorem tieAveragedResponses_def {n : ℕ} (r w y : Fin n → ℝ) :
    tieAveragedResponses r w y =
      fun i ↦ ProbabilityTheory.weightedMean w y (tieClass r i) := by rfl
@[simp, grind =] theorem tieAveragedResponses_apply {n : ℕ} (r w y : Fin n → ℝ) (i : Fin n) :
    tieAveragedResponses r w y i = ProbabilityTheory.weightedMean w y (tieClass r i) := by rfl

theorem tieAveragedWeights_eq_of_eq {n : ℕ} {r : Fin n → ℝ} (w : Fin n → ℝ) {i j : Fin n}
    (h : r i = r j) : tieAveragedWeights r w i = tieAveragedWeights r w j := by
  rw [tieAveragedWeights_apply, tieAveragedWeights_apply, tieClass_eq_of_eq h]
theorem tieAveragedResponses_eq_of_eq {n : ℕ} {r : Fin n → ℝ} (w y : Fin n → ℝ) {i j : Fin n}
    (h : r i = r j) : tieAveragedResponses r w y i = tieAveragedResponses r w y j := by
  rw [tieAveragedResponses_apply, tieAveragedResponses_apply, tieClass_eq_of_eq h]
theorem sum_tieClass_tieAveragedWeights {n : ℕ} (r w : Fin n → ℝ) (i : Fin n) :
    ∑ j ∈ tieClass r i, tieAveragedWeights r w j =
      ProbabilityTheory.setWeight w (tieClass r i) := by
  have hconst : ∀ j ∈ tieClass r i, tieAveragedWeights r w j = tieAveragedWeights r w i :=
    fun j hj ↦ tieAveragedWeights_eq_of_eq w ((mem_tieClass_iff r i j).mp hj)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, tieAveragedWeights_apply]
  have hne : ((tieClass r i).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (tieClass_nonempty r i).card_pos.ne'
  field_simp [hne]
theorem sum_tieClass_tieAveragedWeights_mul_responses {n : ℕ} (r : Fin n → ℝ) {w : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (y : Fin n → ℝ) (i : Fin n) :
    ∑ j ∈ tieClass r i, tieAveragedWeights r w j * tieAveragedResponses r w y j =
      ∑ j ∈ tieClass r i, w j * y j := by
  have hconst : ∀ j ∈ tieClass r i,
      tieAveragedWeights r w j * tieAveragedResponses r w y j =
        tieAveragedWeights r w i * tieAveragedResponses r w y i := fun j hj ↦ by
    rw [tieAveragedWeights_eq_of_eq w ((mem_tieClass_iff r i j).mp hj),
      tieAveragedResponses_eq_of_eq w y ((mem_tieClass_iff r i j).mp hj)]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, tieAveragedWeights_apply,
    tieAveragedResponses_apply]
  have hne : ((tieClass r i).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (tieClass_nonempty r i).card_pos.ne'
  rw [← mul_assoc, mul_div_cancel₀ _ hne,
    ProbabilityTheory.setWeight_mul_weightedMean hw y (tieClass r i)]

/-- Location-scale response vector `μ + σ • ε`. -/
@[nolint defsWithUnderscore]
def locationScaleY {n : ℕ} (μ ε : Fin n → ℝ) (σ : ℝ) : Fin n → ℝ := fun i ↦ μ i + σ * ε i
theorem locationScaleY_def {n : ℕ} (μ ε : Fin n → ℝ) (σ : ℝ) :
    locationScaleY μ ε σ = fun i ↦ μ i + σ * ε i := by rfl
@[simp, grind =] theorem locationScaleY_apply {n : ℕ} (μ ε : Fin n → ℝ) (σ : ℝ) (i : Fin n) :
    locationScaleY μ ε σ i = μ i + σ * ε i := by rfl

end TieAveragingAndLocationScale

/-! ### General subgradient Bregman loss -/

section BregmanSubgradLoss

/-- Pointwise Bregman loss generated by `φ : ℝ → ℝ` with subgradient selection `φ' : ℝ → ℝ`:
`bregmanSubgradLoss φ φ' y μ = φ y - φ μ - φ' μ * (y - μ)`. -/
@[nolint defsWithUnderscore]
def bregmanSubgradLoss (φ φ' : ℝ → ℝ) (y μ : ℝ) : ℝ :=
  φ y - φ μ - φ' μ * (y - μ)

/-- Definitional expansion of `bregmanSubgradLoss`. -/
theorem bregmanSubgradLoss_def (φ φ' : ℝ → ℝ) (y μ : ℝ) :
    bregmanSubgradLoss φ φ' y μ = φ y - φ μ - φ' μ * (y - μ) := by rfl

/-- Vanishing of `bregmanSubgradLoss` on the diagonal `y = μ`. -/
@[simp, grind =]
theorem bregmanSubgradLoss_self (φ φ' : ℝ → ℝ) (y : ℝ) :
    bregmanSubgradLoss φ φ' y y = 0 := by
  rw [bregmanSubgradLoss_def]
  ring

/-- Three-point identity for `bregmanSubgradLoss` with arbitrary subgradient `φ'`. -/
theorem bregmanSubgradLoss_three_point (φ φ' : ℝ → ℝ) (y μ g : ℝ) :
    bregmanSubgradLoss φ φ' y g =
      bregmanSubgradLoss φ φ' y μ + bregmanSubgradLoss φ φ' μ g +
        (y - μ) * (φ' μ - φ' g) := by
  simp only [bregmanSubgradLoss_def]
  ring

/-- Compatibility with `ProbabilityTheory.bregmanPointwiseLoss` when `φ' = deriv φ`. -/
theorem bregmanSubgradLoss_eq_bregmanPointwiseLoss (φ : ℝ → ℝ) (y μ : ℝ) :
    bregmanSubgradLoss φ (deriv φ) y μ = ProbabilityTheory.bregmanPointwiseLoss φ y μ := by
  rw [bregmanSubgradLoss_def, ProbabilityTheory.bregmanPointwiseLoss_def]

end BregmanSubgradLoss

end Papers.arxiv_2301_02692
