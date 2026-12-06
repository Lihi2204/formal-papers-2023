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

public import Papers.arxiv_2301_02692.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# KKT Characterization and Arbitrary-Order PAVA (Appendix A.1)

Formalizes Appendix A.1 (`Manuscript.tex:1115-1195`) of Wüthrich–Ziegel (`arXiv:2301.02692v1`)
under standard Lean axioms:

1. Isotonic regression Lagrangian `isotonicLagrangian`, exact Fréchet derivatives
   `hasFDerivAt_isotonicLagrangian` and `hasFDerivAt_isotonicLagrangian_dual`, KKT predicate
   `IsIsotonicKKT` (`KKT1`–`KKT4`), and full equivalence `isIsotonicKKT_iff_eq_isotoneLSE`.
2. Arbitrary-order PAVA states `IsValidPavaState`, `stateEstimate`, `stateMultiplier`, and
   `Remarks (0)–(2)`: singleton initialization (`singletonPavaBlocks_length`, `init_kkt134`),
   arbitrary adjacent-violator merging (`mergeViolating`) preserving `IsValidPavaState` and `KKT1`,
   `KKT3`, `KKT4` while terminating in at most `n - 1` steps, and terminal equal-mean coalescing
   (`coalesceEqualMeans`) recovering `isotoneLSE id w y` and `isotoneStandardPavaStack w y`.
-/

public section
namespace Papers.arxiv_2301_02692
open ProbabilityTheory
open scoped Matrix

/-! ### Lagrangian, Fréchet derivatives, and KKT conditions -/
section LagrangianAndKKT

/-- Continuous linear map `(Fin n → ℝ) →L[ℝ] ℝ` given by `v ↦ dotProduct g v`. -/
@[nolint defsWithUnderscore]
def dotProductCLM {n : ℕ} (g : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin n, g j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
theorem dotProductCLM_def {n : ℕ} (g : Fin n → ℝ) : dotProductCLM g =
    ∑ j : Fin n, g j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j := by rfl
@[simp, grind =] theorem dotProductCLM_apply {n : ℕ} (g v : Fin n → ℝ) :
    dotProductCLM g v = dotProduct g v := by rw [dotProductCLM_def]; simp [dotProduct]
theorem dotProductCLM_eq_zero_iff {n : ℕ} (g : Fin n → ℝ) : dotProductCLM g = 0 ↔ g = 0 := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ by subst h; ext v; simp⟩
  have hj := DFunLike.congr_fun h (Pi.single j 1)
  simp only [dotProductCLM_apply, dotProduct_single, mul_one, zero_apply] at hj; exact hj

/-- Isotonic regression Lagrangian `L(μ, η) = (y - μ)ᵀ W (y - μ) - ηᵀ A μ`. -/
@[nolint defsWithUnderscore]
def isotonicLagrangian {n : ℕ} (w y μ : Fin n → ℝ) (η : Fin (n - 1) → ℝ) : ℝ :=
  dotProduct (y - μ) (weightDiagMatrix w *ᵥ (y - μ)) - dotProduct η (diffConstraintMatrix n *ᵥ μ)
theorem isotonicLagrangian_def {n : ℕ} (w y μ : Fin n → ℝ) (η : Fin (n - 1) → ℝ) :
    isotonicLagrangian w y μ η = dotProduct (y - μ) (weightDiagMatrix w *ᵥ (y - μ)) -
      dotProduct η (diffConstraintMatrix n *ᵥ μ) := by rfl
theorem isotonicLagrangian_eq_weightedSqLoss {n : ℕ} (w y μ : Fin n → ℝ) (η : Fin (n - 1) → ℝ) :
    isotonicLagrangian w y μ η =
      weightedSqLoss w y μ - dotProduct η (diffConstraintMatrix n *ᵥ μ) := by
  rw [isotonicLagrangian_def, quadForm_weightDiagMatrix_eq]

/-- Exact Fréchet derivative of `μ ↦ L(μ, η)` with gradient `-2 • (W *ᵥ (y - μ)) - Aᵀ *ᵥ η`. -/
theorem hasFDerivAt_isotonicLagrangian {n : ℕ} (w y μ : Fin n → ℝ) (η : Fin (n - 1) → ℝ) :
    HasFDerivAt (fun μ' ↦ isotonicLagrangian w y μ' η) (dotProductCLM
      ((-2 : ℝ) • (weightDiagMatrix w *ᵥ (y - μ)) - (diffConstraintMatrix n)ᵀ *ᵥ η)) μ := by
  have hobj : (fun μ' ↦ isotonicLagrangian w y μ' η) = (fun μ' ↦ (∑ j : Fin n,
      w j * (y j - μ' j) ^ 2) - dotProductCLM ((diffConstraintMatrix n)ᵀ *ᵥ η) μ') := by
    funext μ'; rw [isotonicLagrangian_eq_weightedSqLoss, weightedSqLoss_def,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProductCLM_apply]
  have hsum : HasFDerivAt (fun μ' : Fin n → ℝ ↦ ∑ j : Fin n, w j * (y j - μ' j) ^ 2)
      (∑ j : Fin n, (w j * (2 * (y j - μ j))) •
        (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j)) μ :=
    .fun_sum fun j _ ↦ by
      have hp := (hasFDerivAt_const (𝕜 := ℝ) (y j) μ).fun_sub (hasFDerivAt_apply (𝕜 := ℝ) j μ)
      convert ((hp.pow 2).const_mul (w j)).congr_fderiv _ using 1; ext v; simp [smul_eq_mul]; ring
  rw [hobj]
  convert hsum.fun_sub (dotProductCLM ((diffConstraintMatrix n)ᵀ *ᵥ η)).hasFDerivAt using 1; ext v
  simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, neg_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, dotProductCLM_apply, dotProduct, Pi.sub_apply,
    Pi.smul_apply, weightDiagMatrix_mulVec_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem fderiv_isotonicLagrangian {n : ℕ} (w y μ : Fin n → ℝ) (η : Fin (n - 1) → ℝ) :
    fderiv ℝ (fun μ' ↦ isotonicLagrangian w y μ' η) μ = dotProductCLM
      ((-2 : ℝ) • (weightDiagMatrix w *ᵥ (y - μ)) - (diffConstraintMatrix n)ᵀ *ᵥ η) :=
  (hasFDerivAt_isotonicLagrangian w y μ η).fderiv

/-- Exact Fréchet derivative of `η ↦ L(μ, η)` with gradient `-A *ᵥ μ`. -/
theorem hasFDerivAt_isotonicLagrangian_dual {n : ℕ} (w y μ : Fin n → ℝ) (η : Fin (n - 1) → ℝ) :
    HasFDerivAt (fun η' ↦ isotonicLagrangian w y μ η')
      (dotProductCLM (-(diffConstraintMatrix n *ᵥ μ))) η := by
  have hobj : (fun η' ↦ isotonicLagrangian w y μ η') = (fun η' ↦ dotProduct (y - μ)
      (weightDiagMatrix w *ᵥ (y - μ)) - dotProductCLM (diffConstraintMatrix n *ᵥ μ) η') := by
    funext η'; rw [isotonicLagrangian_def, dotProduct_comm η', dotProductCLM_apply]
  rw [hobj]; exact ((hasFDerivAt_const (𝕜 := ℝ) _ η).fun_sub
    (dotProductCLM (diffConstraintMatrix n *ᵥ μ)).hasFDerivAt).congr_fderiv (by ext v; simp)
theorem fderiv_isotonicLagrangian_dual {n : ℕ} (w y μ : Fin n → ℝ) (η : Fin (n - 1) → ℝ) :
    fderiv ℝ (fun η' ↦ isotonicLagrangian w y μ η') η =
      dotProductCLM (-(diffConstraintMatrix n *ᵥ μ)) :=
  (hasFDerivAt_isotonicLagrangian_dual w y μ η).fderiv

/-- Equivalence between `-(W *ᵥ (y - μ)) - Aᵀ *ᵥ η = 0` and vanishing gradient of `L(μ, 2η)`. -/
theorem neg_weightDiagMatrix_sub_transpose_eq_zero_iff_fderiv {n : ℕ} (w y μ : Fin n → ℝ)
    (η : Fin (n - 1) → ℝ) :
    -(weightDiagMatrix w *ᵥ (y - μ)) - (diffConstraintMatrix n)ᵀ *ᵥ η = 0 ↔
      fderiv ℝ (fun μ' ↦ isotonicLagrangian w y μ' ((2 : ℝ) • η)) μ = 0 := by
  rw [fderiv_isotonicLagrangian, dotProductCLM_eq_zero_iff, Matrix.mulVec_smul]
  constructor <;> intro h <;> ext j <;> have hj := congrFun h j <;>
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢ <;>
    linarith
theorem weightDiagMatrix_add_transpose_eq_zero_iff_fderiv {n : ℕ} (w y μ : Fin n → ℝ)
    (η : Fin (n - 1) → ℝ) : (weightDiagMatrix w *ᵥ (y - μ)) + (diffConstraintMatrix n)ᵀ *ᵥ η = 0 ↔
      fderiv ℝ (fun μ' ↦ isotonicLagrangian w y μ' ((2 : ℝ) • η)) μ = 0 := by
  rw [← neg_weightDiagMatrix_sub_transpose_eq_zero_iff_fderiv]
  constructor <;> intro h <;> ext j <;> have hj := congrFun h j <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hj ⊢ <;> linarith

/-- Karush–Kuhn–Tucker conditions (`KKT1`–`KKT4`) for isotonic least squares. -/
@[nolint defsWithUnderscore]
def IsIsotonicKKT {n : ℕ} (w y μ : Fin n → ℝ) (η : Fin (n - 1) → ℝ) : Prop :=
  (weightDiagMatrix w *ᵥ (y - μ)) + (diffConstraintMatrix n)ᵀ *ᵥ η = 0 ∧
    (∀ i : Fin (n - 1), 0 ≤ (diffConstraintMatrix n *ᵥ μ) i) ∧ (∀ i : Fin (n - 1), 0 ≤ η i) ∧
    (∀ i : Fin (n - 1), η i * (μ ⟨i.1, by omega⟩ - μ ⟨i.1 + 1, by omega⟩) = 0)
theorem isIsotonicKKT_def {n : ℕ} (w y μ : Fin n → ℝ) (η : Fin (n - 1) → ℝ) :
    IsIsotonicKKT w y μ η ↔ (weightDiagMatrix w *ᵥ (y - μ)) + (diffConstraintMatrix n)ᵀ *ᵥ η = 0 ∧
      (∀ i : Fin (n - 1), 0 ≤ (diffConstraintMatrix n *ᵥ μ) i) ∧ (∀ i : Fin (n - 1), 0 ≤ η i) ∧
      (∀ i : Fin (n - 1), η i * (μ ⟨i.1, by omega⟩ - μ ⟨i.1 + 1, by omega⟩) = 0) := by rfl
/-- Formulation of `IsIsotonicKKT` with stationarity `fderiv ℝ (L(·, 2η)) μ = 0`. -/
theorem isIsotonicKKT_iff_fderiv {n : ℕ} (w y μ : Fin n → ℝ) (η : Fin (n - 1) → ℝ) :
    IsIsotonicKKT w y μ η ↔ fderiv ℝ (fun μ' ↦ isotonicLagrangian w y μ' ((2 : ℝ) • η)) μ = 0 ∧
      (∀ i : Fin (n - 1), 0 ≤ (diffConstraintMatrix n *ᵥ μ) i) ∧ (∀ i : Fin (n - 1), 0 ≤ η i) ∧
      (∀ i : Fin (n - 1), η i * (μ ⟨i.1, by omega⟩ - μ ⟨i.1 + 1, by omega⟩) = 0) := by
  rw [isIsotonicKKT_def, weightDiagMatrix_add_transpose_eq_zero_iff_fderiv]
theorem isIsotonicKKT_succ_iff {m : ℕ} (w y μ : Fin (m + 1) → ℝ) (η : Fin m → ℝ) :
    IsIsotonicKKT w y μ η ↔
      (weightDiagMatrix w *ᵥ (y - μ)) + (diffConstraintMatrix (m + 1))ᵀ *ᵥ η = 0 ∧
        (∀ i : Fin m, 0 ≤ (diffConstraintMatrix (m + 1) *ᵥ μ) i) ∧
        (∀ i : Fin m, 0 ≤ η i) ∧ (∀ i : Fin m, η i * (μ i.castSucc - μ i.succ) = 0) := by
  rw [isIsotonicKKT_def]; rfl

/-- Explicit canonical KKT multiplier `η_i = ∑_{j ≤ i} w_j (y_j - μ_j)`. -/
@[nolint defsWithUnderscore]
def canonicalDualMultiplier {n : ℕ} (w y μ : Fin n → ℝ) (i : Fin (n - 1)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1), w j * (y j - μ j)
theorem canonicalDualMultiplier_def {n : ℕ} (w y μ : Fin n → ℝ) : canonicalDualMultiplier w y μ =
    fun i ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1), w j * (y j - μ j) := by rfl
@[simp, grind =] theorem canonicalDualMultiplier_apply {n : ℕ} (w y μ : Fin n → ℝ)
    (i : Fin (n - 1)) : canonicalDualMultiplier w y μ i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1), w j * (y j - μ j) := by rfl
private theorem finInterval_zero_succ_eq_filter_le {n : ℕ} (i : Fin (n - 1)) :
    finInterval n 0 (i.1 + 1) = Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1) := by
  ext j; simp only [mem_finInterval_iff, Finset.mem_filter, Finset.mem_univ, true_and]; omega

/-- Any globally balanced vector `μ` satisfies `KKT1` with `canonicalDualMultiplier w y μ`. -/
theorem add_diffConstraintMatrix_transpose_mulVec_canonicalDualMultiplier {n : ℕ}
    (w y μ : Fin n → ℝ) (hbal : ∑ j : Fin n, w j * (y j - μ j) = 0) :
    (weightDiagMatrix w *ᵥ (y - μ)) +
      (diffConstraintMatrix n)ᵀ *ᵥ canonicalDualMultiplier w y μ = 0 := by
  ext j; simp only [Pi.add_apply, Pi.zero_apply, weightDiagMatrix_mulVec_apply, Pi.sub_apply,
    diffConstraintMatrix_transpose_mulVec_apply]
  have hpref : ∀ m : ℕ, ∀ hm : m < n - 1, canonicalDualMultiplier w y μ ⟨m, hm⟩ =
      ∑ k ∈ finInterval n 0 (m + 1), w k * (y k - μ k) := fun m hm ↦ by
    rw [canonicalDualMultiplier_apply, ← finInterval_zero_succ_eq_filter_le ⟨m, hm⟩]
  have hprev : (if h : 0 < j.1 then canonicalDualMultiplier w y μ ⟨j.1 - 1, by omega⟩ else 0) =
      ∑ k ∈ finInterval n 0 j.1, w k * (y k - μ k) := by
    split_ifs with hj
    · rw [hpref (j.1 - 1) (by omega), Nat.sub_add_cancel hj]
    · rw [Nat.eq_zero_of_not_pos hj, finInterval_self, Finset.sum_empty]
  have hsplit : ∑ k ∈ finInterval n 0 (j.1 + 1), w k * (y k - μ k) =
      (∑ k ∈ finInterval n 0 j.1, w k * (y k - μ k)) + w j * (y j - μ j) := by
    rw [finInterval_insert_succ (Nat.zero_le j.1) j.isLt, Finset.sum_insert
      (fun hm ↦ lt_irrefl j.1 (mem_finInterval_iff.mp hm).2)]; ring
  rw [hprev]; split_ifs with hj
  · rw [hpref j.1 (by omega)]; linarith
  · rw [show j.1 + 1 = n by omega, finInterval_zero_eq_univ, hbal] at hsplit; linarith

/-- Forward KKT sufficiency: any `(μ, η)` satisfying `IsIsotonicKKT` equals
`isotoneLSE id w y`. -/
theorem eq_isotoneLSE_of_isIsotonicKKT {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    {y μ : Fin n → ℝ} {η : Fin (n - 1) → ℝ} (hkkt : IsIsotonicKKT w y μ η) :
    μ = isotoneLSE (id : Fin n → Fin n) w y := by
  rw [isIsotonicKKT_def] at hkkt; obtain ⟨hkkt1, hkkt2, hkkt3, hkkt4⟩ := hkkt
  rw [eq_isotoneLSE_iff_variational hw]
  refine ⟨(diffConstraintMatrix_mulVec_nonneg_iff μ).mp hkkt2, fun g hg ↦ ?_⟩
  have hdot1 : (∑ j : Fin n, w j * (y j - μ j) * (g j - μ j)) =
      - dotProduct ((diffConstraintMatrix n)ᵀ *ᵥ η) (g - μ) := by
    rw [dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := congrFun hkkt1 j
    simp only [Pi.add_apply, Pi.zero_apply, weightDiagMatrix_mulVec_apply, Pi.sub_apply] at hj ⊢
    rw [show w j * (y j - μ j) = -(((diffConstraintMatrix n)ᵀ *ᵥ η) j) by linarith]; ring
  rw [hdot1, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct, neg_nonpos]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hcomp : η i * (diffConstraintMatrix n *ᵥ μ) i = 0 := by
    rw [diffConstraintMatrix_mulVec_apply]; linarith [hkkt4 i]
  have hmul : (diffConstraintMatrix n *ᵥ (g - μ)) i =
      (diffConstraintMatrix n *ᵥ g) i - (diffConstraintMatrix n *ᵥ μ) i := by
    simp only [diffConstraintMatrix_mulVec_apply, Pi.sub_apply]; ring
  rw [hmul, mul_sub, hcomp, sub_zero]
  exact mul_nonneg (hkkt3 i) ((diffConstraintMatrix_mulVec_nonneg_iff g).mpr hg i)

/-- Converse KKT necessity: `μ = isotoneLSE id w y` satisfies `IsIsotonicKKT` with
`canonicalDualMultiplier w y μ`. -/
theorem isIsotonicKKT_canonicalDualMultiplier_of_eq_isotoneLSE {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (y : Fin n → ℝ) : IsIsotonicKKT w y
      (isotoneLSE (id : Fin n → Fin n) w y)
      (canonicalDualMultiplier w y (isotoneLSE (id : Fin n → Fin n) w y)) := by
  let μ := isotoneLSE (id : Fin n → Fin n) w y
  have hvar := (eq_isotoneLSE_iff_variational (x := (id : Fin n → Fin n))
    (w := w) (z := y) (f := μ) hw).mp rfl
  have hmono : ∀ ⦃a b : Fin n⦄, a ≤ b → μ a ≤ μ b := fun _ _ h ↦ (mem_isotoneCone_iff.mp hvar.1) h
  have hbal : ∑ j : Fin n, w j * (y j - μ j) = 0 := by
    have hμ : ∑ j : Fin n, w j * μ j = ∑ j : Fin n, w j * y j := calc
      ∑ j : Fin n, w j * μ j = -∑ j : Fin n, w j * antitoneLSE id w (-y) j := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp [μ]; rw [isotoneLSE_apply]; ring
      _ = -∑ j : Fin n, w j * (-y) j :=
        congrArg Neg.neg (sum_mul_antitoneLSE_eq (x := (id : Fin n → Fin n)) hw (-y))
      _ = ∑ j : Fin n, w j * y j := by rw [← Finset.sum_neg_distrib]; simp
    simp_rw [mul_sub, Finset.sum_sub_distrib, hμ, sub_self]
  have hpert : ∀ (i : Fin (n - 1)) (c : ℝ), c ≤ μ ⟨i.1 + 1, by omega⟩ - μ ⟨i.1, by omega⟩ →
      (fun j : Fin n ↦ if j.1 ≤ i.1 then μ j + c else μ j) ∈ isotoneCone (id : Fin n → Fin n) ∧
        ∑ j : Fin n, w j * (y j - μ j) * ((if j.1 ≤ i.1 then μ j + c else μ j) - μ j) =
          c * canonicalDualMultiplier w y μ i := fun i c hc ↦
    ⟨mem_isotoneCone_iff.mpr fun a b hab ↦
      by have hle := hmono (show a ≤ b from hab); split_ifs with ha hb1 hb2
         · linarith
         · have h1 := hmono (show a ≤ ⟨i.1, by omega⟩ from Fin.mk_le_mk.mpr ha)
           have h2 := hmono (show (⟨i.1 + 1, by omega⟩ : Fin n) ≤ b from
             Fin.mk_le_mk.mpr (by omega))
           linarith
         · exact absurd (le_trans (Fin.val_le_of_le (show a ≤ b from hab)) hb2) ha
         · exact hle,
      by rw [canonicalDualMultiplier_apply, Finset.sum_filter, Finset.mul_sum]
         exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring⟩
  have hkkt3 : ∀ i : Fin (n - 1), 0 ≤ canonicalDualMultiplier w y μ i := fun i ↦ by
    have hp := hpert i (-1) (by
      have := hmono (Fin.mk_le_mk.mpr (Nat.le_succ i.1) :
        (⟨i.1, by omega⟩ : Fin n) ≤ ⟨i.1 + 1, by omega⟩); linarith)
    linarith [hvar.2 _ hp.1, hp.2]
  have hkkt4 : ∀ i : Fin (n - 1), canonicalDualMultiplier w y μ i *
      (μ ⟨i.1, by omega⟩ - μ ⟨i.1 + 1, by omega⟩) = 0 := fun i ↦ by
    by_cases heq : μ ⟨i.1, by omega⟩ = μ ⟨i.1 + 1, by omega⟩
    · rw [heq, sub_self, mul_zero]
    · have hlt := lt_of_le_of_ne (hmono (Fin.mk_le_mk.mpr (Nat.le_succ i.1))) heq
      have hp := hpert i (μ ⟨i.1 + 1, by omega⟩ - μ ⟨i.1, by omega⟩) le_rfl
      have hle0 : canonicalDualMultiplier w y μ i ≤ 0 := by
        by_contra hpos; push Not at hpos
        linarith [hvar.2 _ hp.1, hp.2, mul_pos (sub_pos.mpr hlt) hpos]
      rw [le_antisymm hle0 (hkkt3 i), zero_mul]
  exact ⟨add_diffConstraintMatrix_transpose_mulVec_canonicalDualMultiplier w y μ hbal,
    (diffConstraintMatrix_mulVec_nonneg_iff μ).mpr hvar.1, hkkt3, hkkt4⟩

/-- Full KKT characterization of `ProbabilityTheory.isotoneLSE id w y` under positive weights. -/
theorem isIsotonicKKT_iff_eq_isotoneLSE {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y μ : Fin n → ℝ) :
    (∃ η : Fin (n - 1) → ℝ, IsIsotonicKKT w y μ η) ↔ μ = isotoneLSE (id : Fin n → Fin n) w y :=
  ⟨fun ⟨_, hkkt⟩ ↦ eq_isotoneLSE_of_isIsotonicKKT hw hkkt, fun hμ ↦
    ⟨canonicalDualMultiplier w y μ,
      hμ ▸ isIsotonicKKT_canonicalDualMultiplier_of_eq_isotoneLSE hw y⟩⟩

end LagrangianAndKKT

/-! ### Arbitrary-order PAVA state invariant and Remarks (0)–(2) -/
section ArbitraryOrderPava

/-- Single-block calibration and dual interior-split invariant on `[B.left, B.right)`. -/
@[nolint defsWithUnderscore]
def IsDualSplitBlock {n : ℕ} (w y : Fin n → ℝ) (B : PavaBlock) : Prop :=
  B.left < B.right ∧ B.right ≤ n ∧ B.weight = setWeight w (B.finset n) ∧
    B.mean = weightedMean w y (B.finset n) ∧ ∀ r, B.left < r → r < B.right →
      weightedMean w y (finInterval n r B.right) ≤ B.mean ∧
        B.mean ≤ weightedMean w y (finInterval n B.left r)
theorem isDualSplitBlock_def {n : ℕ} (w y : Fin n → ℝ) (B : PavaBlock) :
    IsDualSplitBlock w y B ↔ B.left < B.right ∧ B.right ≤ n ∧
      B.weight = setWeight w (B.finset n) ∧ B.mean = weightedMean w y (B.finset n) ∧
      ∀ r, B.left < r → r < B.right → weightedMean w y (finInterval n r B.right) ≤ B.mean ∧
        B.mean ≤ weightedMean w y (finInterval n B.left r) := by rfl
private theorem weightedMean_neg_response {n : ℕ} (w y : Fin n → ℝ) (S : Finset (Fin n)) :
    weightedMean w (-y) S = -weightedMean w y S := by
  simp only [weightedMean_def, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_div]
/-- Duality equivalence `IsDualSplitBlock w y B ↔ IsExactSplitBlock w (-y) B.negMean`. -/
theorem isDualSplitBlock_iff_isExactSplitBlock_negMean {n : ℕ} {w y : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) {B : PavaBlock} :
    IsDualSplitBlock w y B ↔ IsExactSplitBlock w (-y) B.negMean := by
  rw [isDualSplitBlock_def, isExactSplitBlock_def, PavaBlock.negMean_left,
    PavaBlock.negMean_right, PavaBlock.negMean_weight, PavaBlock.negMean_mean,
    PavaBlock.finset_negMean, weightedMean_neg_response]
  refine and_congr_right fun _ ↦ and_congr_right fun h2 ↦ and_congr_right fun _ ↦
    ⟨fun ⟨h4, h5⟩ ↦ ⟨congrArg Neg.neg h4, fun r har hrb ↦ by
      rw [weightedMean_neg_response, neg_le_neg_iff]; exact (h5 r har hrb).2⟩,
    fun ⟨h4, h5⟩ ↦ ⟨neg_inj.mp h4, fun r har hrb ↦ ?_⟩⟩
  have h5' : B.mean ≤ weightedMean w y (finInterval n B.left r) :=
    neg_le_neg_iff.mp (by rw [← weightedMean_neg_response]; exact h5 r har hrb)
  refine ⟨?_, h5'⟩
  rw [neg_inj.mp h4, PavaBlock.finset_eq_finInterval] at h5' ⊢
  rw [← neg_le_neg_iff, ← weightedMean_neg_response, ← weightedMean_neg_response] at h5' ⊢
  exact (weightedMean_finInterval_left_le_iff_le_right hw (-y) har hrb h2).mp h5'
theorem IsDualSplitBlock.weight_pos {n : ℕ} {w y : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    {B : PavaBlock} (hB : IsDualSplitBlock w y B) : 0 < B.weight := by
  rw [isDualSplitBlock_def] at hB; rw [hB.2.2.1, PavaBlock.finset_eq_finInterval]
  exact setWeight_pos hw (finInterval_nonempty hB.1 hB.2.1)
/-- Merging adjacent `IsDualSplitBlock` blocks with `B₂.mean ≤ B₁.mean` preserves the
invariant. -/
theorem IsDualSplitBlock.merge {n : ℕ} {w y : Fin n → ℝ} (hw : ∀ j, 0 < w j) {B₁ B₂ : PavaBlock}
    (h₁ : IsDualSplitBlock w y B₁) (h₂ : IsDualSplitBlock w y B₂) (hadj : B₁.right = B₂.left)
    (hviol : B₂.mean ≤ B₁.mean) : IsDualSplitBlock w y (B₁.merge B₂) ∧
      B₂.mean ≤ (B₁.merge B₂).mean ∧ (B₁.merge B₂).mean ≤ B₁.mean := by
  have hm := ((isDualSplitBlock_iff_isExactSplitBlock_negMean hw).mp h₁).merge hw
    ((isDualSplitBlock_iff_isExactSplitBlock_negMean hw).mp h₂) hadj
    (by simp only [PavaBlock.negMean_mean]; linarith)
  rw [← PavaBlock.negMean_merge] at hm
  refine ⟨(isDualSplitBlock_iff_isExactSplitBlock_negMean hw).mpr hm.1, ?_, ?_⟩ <;>
    · simp only [PavaBlock.negMean_mean] at hm; linarith
/-- Any singleton block `⟨j.1, j.1 + 1, w j, y j⟩` satisfies `IsDualSplitBlock`. -/
theorem isDualSplitBlock_singleton {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y : Fin n → ℝ) (j : Fin n) : IsDualSplitBlock w y ⟨j.1, j.1 + 1, w j, y j⟩ := by
  have hneg : (⟨j.1, j.1 + 1, w j, y j⟩ : PavaBlock).negMean = ⟨j.1, j.1 + 1, w j, (-y) j⟩ := by
    ext <;> simp
  rw [isDualSplitBlock_iff_isExactSplitBlock_negMean hw, hneg]
  exact isExactSplitBlock_singleton hw (-y) j

/-- Invariant of an intermediate PAVA partition `blocks` covering `[0, n)`. -/
@[nolint defsWithUnderscore]
def IsValidPavaState (n : ℕ) (w y : Fin n → ℝ) (blocks : List PavaBlock) : Prop :=
  IsPavaBlockChain 0 n blocks ∧ ∀ B ∈ blocks, IsDualSplitBlock w y B
theorem isValidPavaState_def (n : ℕ) (w y : Fin n → ℝ) (blocks : List PavaBlock) :
    IsValidPavaState n w y blocks ↔
      IsPavaBlockChain 0 n blocks ∧ ∀ B ∈ blocks, IsDualSplitBlock w y B := by rfl
/-- Piecewise-constant estimate `μ̂^(t)` associated with block partition `blocks`. -/
@[nolint defsWithUnderscore]
def stateEstimate (n : ℕ) (blocks : List PavaBlock) : Fin n → ℝ := pavaEvalStack blocks
theorem stateEstimate_def (n : ℕ) (blocks : List PavaBlock) :
    stateEstimate n blocks = pavaEvalStack blocks := by rfl
@[simp, grind =] theorem stateEstimate_apply (n : ℕ) (blocks : List PavaBlock) (j : Fin n) :
    stateEstimate n blocks j = pavaEvalStack blocks j := by rfl
/-- Cumulative dual multiplier `η^(t)` associated with `blocks`. -/
@[nolint defsWithUnderscore]
def stateMultiplier (n : ℕ) (w y : Fin n → ℝ) (blocks : List PavaBlock) (i : Fin (n - 1)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1), w j * (y j - pavaEvalStack blocks j)
theorem stateMultiplier_def (n : ℕ) (w y : Fin n → ℝ) (blocks : List PavaBlock) :
    stateMultiplier n w y blocks = fun i ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1),
      w j * (y j - pavaEvalStack blocks j) := by rfl
@[simp, grind =] theorem stateMultiplier_apply (n : ℕ) (w y : Fin n → ℝ)
    (blocks : List PavaBlock) (i : Fin (n - 1)) : stateMultiplier n w y blocks i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ i.1),
        w j * (y j - pavaEvalStack blocks j) := by rfl
theorem stateMultiplier_eq_canonicalDualMultiplier (n : ℕ) (w y : Fin n → ℝ)
    (blocks : List PavaBlock) :
    stateMultiplier n w y blocks = canonicalDualMultiplier w y (stateEstimate n blocks) := by rfl

private theorem sum_finset_residual_eq_zero {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    {y μ : Fin n → ℝ} {B : PavaBlock} (hB : IsDualSplitBlock w y B)
    (hμ : ∀ j ∈ B.finset n, μ j = B.mean) : ∑ j ∈ B.finset n, w j * (y j - μ j) = 0 := by
  have h1 : ∑ j ∈ B.finset n, w j * (y j - B.mean) =
      (∑ j ∈ B.finset n, w j * y j) - setWeight w (B.finset n) * B.mean := by
    rw [setWeight_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [hμ j hj], h1, hB.2.2.2.1,
    setWeight_mul_weightedMean hw y (B.finset n), sub_self]

private theorem sum_finInterval_prefix_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    {y μ : Fin n → ℝ} : ∀ {a b : ℕ} {stk : List PavaBlock},
      IsPavaBlockChain a b stk → (∀ B ∈ stk, IsDualSplitBlock w y B) →
      (∀ B ∈ stk, ∀ j ∈ B.finset n, μ j = B.mean) → ∀ r, a ≤ r → r ≤ b →
      0 ≤ ∑ j ∈ finInterval n a r, w j * (y j - μ j)
  | a, _, [], hch, _, _, r, _, _ => by
    rw [isPavaBlockChain_nil_iff] at hch
    rw [show r = a by omega, finInterval_self, Finset.sum_empty]
  | a, b, B :: rest, hch, hds, hμ, r, har, hrb => by
    rw [isPavaBlockChain_cons_iff] at hch; obtain ⟨hleft, hlt, hrest⟩ := hch
    have hB := hds B List.mem_cons_self; have hμB := hμ B List.mem_cons_self
    by_cases hrB : r ≤ B.right
    · rcases eq_or_lt_of_le har with rfl | hgt
      · rw [finInterval_self, Finset.sum_empty]
      · rcases eq_or_lt_of_le hrB with rfl | hrlt
        · rw [← hleft, ← PavaBlock.finset_eq_finInterval]
          exact (sum_finset_residual_eq_zero hw hB hμB).ge
        · have heq : ∑ j ∈ finInterval n a r, w j * (y j - μ j) =
              setWeight w (finInterval n a r) *
                (weightedMean w y (finInterval n a r) - B.mean) := by
            rw [Finset.sum_congr rfl fun j hj ↦ by
              rw [hμB j (PavaBlock.mem_finset_iff.mpr
                ⟨hleft ▸ (mem_finInterval_iff.mp hj).1,
                  lt_trans (mem_finInterval_iff.mp hj).2 hrlt⟩)],
              mul_sub, setWeight_mul_weightedMean hw y, setWeight_def, Finset.sum_mul,
              ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [heq, ← hleft]
          exact mul_nonneg (setWeight_pos hw (finInterval_nonempty (hleft ▸ hgt)
            (le_trans hrlt.le hB.2.1))).le (sub_nonneg.mpr (hB.2.2.2.2 r (hleft ▸ hgt) hrlt).2)
    · have hgt : B.right < r := lt_of_not_ge hrB
      rw [← finInterval_union_finInterval (hleft ▸ hlt.le) hgt.le,
        Finset.sum_union (disjoint_finInterval le_rfl), ← hleft,
        ← PavaBlock.finset_eq_finInterval, sum_finset_residual_eq_zero hw hB hμB, zero_add]
      exact sum_finInterval_prefix_nonneg hw hrest (fun C hC ↦ hds C (List.mem_cons_of_mem B hC))
        (fun C hC ↦ hμ C (List.mem_cons_of_mem B hC)) r hgt.le hrb

private theorem sum_finInterval_kkt4 {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    {y μ : Fin n → ℝ} : ∀ {a b : ℕ} {stk : List PavaBlock},
      IsPavaBlockChain a b stk → (∀ B ∈ stk, IsDualSplitBlock w y B) →
      (∀ B ∈ stk, ∀ j ∈ B.finset n, μ j = B.mean) →
      ∀ (i : Fin (n - 1)), a ≤ i.1 → i.1 + 1 < b →
      (∑ j ∈ finInterval n a (i.1 + 1), w j * (y j - μ j)) *
        (μ ⟨i.1, by omega⟩ - μ ⟨i.1 + 1, by omega⟩) = 0
  | _, _, [], hch, _, _, _, _, _ => by rw [isPavaBlockChain_nil_iff] at hch; omega
  | a, _, B :: rest, hch, hds, hμ, i, hai, hib => by
    rw [isPavaBlockChain_cons_iff] at hch; obtain ⟨hleft, hlt, hrest⟩ := hch
    have hB := hds B List.mem_cons_self; have hBn : B.right ≤ n := hB.2.1
    have hi_lt : i.1 < n - 1 := i.isLt; have hμB := hμ B List.mem_cons_self
    rcases lt_trichotomy (i.1 + 1) B.right with hltB | heqB | hgtB
    · rw [hμB _ (PavaBlock.mem_finset_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩), hμB _
        (PavaBlock.mem_finset_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩), sub_self, mul_zero]
    · rw [show finInterval n a (i.1 + 1) = B.finset n by
          rw [← hleft, heqB, PavaBlock.finset_eq_finInterval],
        sum_finset_residual_eq_zero hw hB hμB, zero_mul]
    · rw [← finInterval_union_finInterval (hleft ▸ hlt.le) hgtB.le,
        Finset.sum_union (disjoint_finInterval le_rfl), ← hleft,
        ← PavaBlock.finset_eq_finInterval, sum_finset_residual_eq_zero hw hB hμB, zero_add]
      exact sum_finInterval_kkt4 hw hrest (fun C hC ↦ hds C (List.mem_cons_of_mem B hC))
        (fun C hC ↦ hμ C (List.mem_cons_of_mem B hC)) i (by omega) hib

/-- Any `IsValidPavaState` satisfies `KKT1`, `KKT3`, and `KKT4`. -/
theorem isValidPavaState_kkt134 {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j) (y : Fin n → ℝ)
    {blocks : List PavaBlock} (hval : IsValidPavaState n w y blocks) :
    ((weightDiagMatrix w *ᵥ (y - stateEstimate n blocks)) +
        (diffConstraintMatrix n)ᵀ *ᵥ stateMultiplier n w y blocks = 0) ∧
      (∀ i : Fin (n - 1), 0 ≤ stateMultiplier n w y blocks i) ∧
      (∀ i : Fin (n - 1), stateMultiplier n w y blocks i *
        (stateEstimate n blocks ⟨i.1, by omega⟩ -
          stateEstimate n blocks ⟨i.1 + 1, by omega⟩) = 0) := by
  rw [isValidPavaState_def] at hval; obtain ⟨hch, hds⟩ := hval
  have hμ : ∀ B ∈ blocks, ∀ j ∈ B.finset n, stateEstimate n blocks j = B.mean := fun _ hB _ hj ↦
    hch.pavaEvalStack_eq_mean hB hj
  have hbal : ∑ j : Fin n, w j * (y j - stateEstimate n blocks j) = 0 := by
    rw [← finInterval_zero_eq_univ n, hch.sum_finInterval_eq]
    exact List.sum_eq_zero fun x hx ↦ by
      rw [List.mem_map] at hx; obtain ⟨B, hB, rfl⟩ := hx
      exact sum_finset_residual_eq_zero hw (hds B hB) (hμ B hB)
  refine ⟨stateMultiplier_eq_canonicalDualMultiplier n w y blocks ▸
      add_diffConstraintMatrix_transpose_mulVec_canonicalDualMultiplier w y _ hbal,
    fun i ↦ ?_, fun i ↦ ?_⟩ <;> rw [stateMultiplier_apply, ← finInterval_zero_succ_eq_filter_le]
  · exact sum_finInterval_prefix_nonneg hw hch hds hμ (i.1 + 1) (Nat.zero_le _) (by omega)
  · exact sum_finInterval_kkt4 hw hch hds hμ i (Nat.zero_le _) (by omega)

/-! #### Remarks (0): Initialization at singleton blocks -/

/-- `Remarks (0)`: `singletonPavaBlocks w y` is a valid PAVA state. -/
theorem init_isValidPavaState {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j) (y : Fin n → ℝ) :
    IsValidPavaState n w y (singletonPavaBlocks w y) := by
  rw [isValidPavaState_def]
  refine ⟨isPavaBlockChain_singletonPavaBlocks w y, fun B hB ↦ ?_⟩
  rw [singletonPavaBlocks_def, List.mem_map] at hB; obtain ⟨j, _, rfl⟩ := hB
  exact isDualSplitBlock_singleton hw y j
theorem singletonPavaBlocks_length {n : ℕ} (w y : Fin n → ℝ) :
    (singletonPavaBlocks w y).length = n := by
  rw [singletonPavaBlocks_def, List.length_map, List.length_finRange]
theorem stateEstimate_singletonPavaBlocks {n : ℕ} (w y : Fin n → ℝ) :
    stateEstimate n (singletonPavaBlocks w y) = y := by
  ext j; have hmem : (⟨j.1, j.1 + 1, w j, y j⟩ : PavaBlock) ∈ singletonPavaBlocks w y := by
    rw [singletonPavaBlocks_def, List.mem_map]; exact ⟨j, List.mem_finRange j, rfl⟩
  exact (isPavaBlockChain_singletonPavaBlocks w y).pavaEvalStack_eq_mean hmem
    (PavaBlock.mem_finset_iff.mpr ⟨le_rfl, Nat.lt_succ_self j.1⟩)
theorem stateMultiplier_singletonPavaBlocks {n : ℕ} (w y : Fin n → ℝ) :
    stateMultiplier n w y (singletonPavaBlocks w y) = 0 := by
  ext i; rw [stateMultiplier_apply, ← stateEstimate_def, stateEstimate_singletonPavaBlocks]
  simp only [sub_self, mul_zero, Finset.sum_const_zero, Pi.zero_apply]
/-- `Remarks (0)`: singleton initialization gives `μ̂^(0) = y`, `η^(0) = 0`, and `KKT1`, `KKT3`,
`KKT4`. -/
theorem init_kkt134 {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j) (y : Fin n → ℝ) :
    ((weightDiagMatrix w *ᵥ (y - stateEstimate n (singletonPavaBlocks w y))) +
        (diffConstraintMatrix n)ᵀ *ᵥ stateMultiplier n w y (singletonPavaBlocks w y) = 0) ∧
      (∀ i : Fin (n - 1), 0 ≤ stateMultiplier n w y (singletonPavaBlocks w y) i) ∧
      (∀ i : Fin (n - 1), stateMultiplier n w y (singletonPavaBlocks w y) i *
        (stateEstimate n (singletonPavaBlocks w y) ⟨i.1, by omega⟩ -
          stateEstimate n (singletonPavaBlocks w y) ⟨i.1 + 1, by omega⟩) = 0) :=
  isValidPavaState_kkt134 hw y (init_isValidPavaState hw y)

/-! #### Remarks (1a)–(1c): Arbitrary adjacent-violator merging and termination -/

/-- Merge adjacent blocks at positions `k` and `k + 1` in `blocks`. -/
@[nolint defsWithUnderscore]
noncomputable def mergeViolating : List PavaBlock → ℕ → List PavaBlock
  | [], _ => []
  | [A], _ => [A]
  | A :: B :: rest, 0 => A.merge B :: rest
  | A :: B :: rest, k + 1 => A :: mergeViolating (B :: rest) k
@[simp, grind =] theorem mergeViolating_nil (k : ℕ) : mergeViolating [] k = [] := by rfl
@[simp, grind =] theorem mergeViolating_singleton (A : PavaBlock) (k : ℕ) :
    mergeViolating [A] k = [A] := by rfl
@[simp, grind =] theorem mergeViolating_cons_cons_zero (A B : PavaBlock) (rest : List PavaBlock) :
    mergeViolating (A :: B :: rest) 0 = A.merge B :: rest := by rfl
theorem mergeViolating_cons_cons_succ (A B : PavaBlock) (rest : List PavaBlock) (k : ℕ) :
    mergeViolating (A :: B :: rest) (k + 1) = A :: mergeViolating (B :: rest) k := by rfl

theorem mergeViolating_length : ∀ (blocks : List PavaBlock) (k : ℕ),
    k + 1 < blocks.length → (mergeViolating blocks k).length + 1 = blocks.length
  | [], _, hk | [_], _, hk => absurd hk (by simp)
  | _ :: _ :: _, 0, _ => by simp
  | _ :: B :: rest, k + 1, hk => by
    rw [mergeViolating_cons_cons_succ, List.length_cons, List.length_cons]
    have ih := mergeViolating_length (B :: rest) k (by simpa using hk); omega
private theorem mem_mergeViolating_of_mem :
    ∀ {blocks : List PavaBlock} {k : ℕ} (hk : k + 1 < blocks.length) {X : PavaBlock},
      X ∈ mergeViolating blocks k →
      X ∈ blocks ∨ X = (blocks[k]'(Nat.lt_of_succ_lt hk)).merge (blocks[k + 1]'hk)
  | [], _, hk, _, _ | [_], _, hk, _, _ => absurd hk (by simp)
  | A :: B :: _, 0, _, _, hX => (List.mem_cons.mp (mergeViolating_cons_cons_zero A B _ ▸ hX)).elim
      Or.inr (fun h ↦ Or.inl (List.mem_cons_of_mem A (List.mem_cons_of_mem B h)))
  | A :: B :: rest, k + 1, hk, _, hX =>
    (List.mem_cons.mp (mergeViolating_cons_cons_succ A B rest k ▸ hX)).elim
      (fun h ↦ Or.inl (by subst h; exact List.mem_cons_self))
      (fun h ↦ (mem_mergeViolating_of_mem (by simpa using hk) h).imp (List.mem_cons_of_mem A) id)
private theorem merge_mem_mergeViolating : ∀ (blocks : List PavaBlock) (k : ℕ)
    (hk : k + 1 < blocks.length),
    (blocks[k]'(Nat.lt_of_succ_lt hk)).merge (blocks[k + 1]'hk) ∈ mergeViolating blocks k
  | [], _, hk | [_], _, hk => absurd hk (by simp)
  | _ :: _ :: _, 0, _ => List.mem_cons_self
  | A :: B :: rest, k + 1, hk =>
    List.mem_cons_of_mem A (merge_mem_mergeViolating (B :: rest) k (by simpa using hk))
private theorem getElem_mem_mergeViolating_of_ne :
    ∀ (blocks : List PavaBlock) (k : ℕ), k + 1 < blocks.length →
      ∀ (m : ℕ) (_hm : m < blocks.length), m ≠ k → m ≠ k + 1 → blocks[m] ∈ mergeViolating blocks k
  | [], _, hk, _, _, _, _ | [_], _, hk, _, _, _, _ => absurd hk (by simp)
  | _ :: _ :: _, 0, _, 0, _, h0, _ => absurd rfl h0
  | _ :: _ :: _, 0, _, 1, _, _, h1 => absurd rfl h1
  | A :: B :: _, 0, _, _ + 2, _, _, _ => List.mem_cons_of_mem (A.merge B) (List.getElem_mem _)
  | _ :: _ :: _, _ + 1, _, 0, _, _, _ => List.mem_cons_self
  | A :: B :: rest, k + 1, hk, m + 1, hm, _, _ => List.mem_cons_of_mem A
      (getElem_mem_mergeViolating_of_ne (B :: rest) k (by simpa using hk) m (by simpa using hm)
        (by omega) (by omega))
private theorem isPavaBlockChain_mergeViolating :
    ∀ {a b : ℕ} {blocks : List PavaBlock}, IsPavaBlockChain a b blocks →
      ∀ (k : ℕ), k + 1 < blocks.length → IsPavaBlockChain a b (mergeViolating blocks k)
  | _, _, [], _, _, hk | _, _, [_], _, _, hk => absurd hk (by simp)
  | _, _, _ :: _ :: _, hch, 0, _ => by
    rw [isPavaBlockChain_cons_iff, isPavaBlockChain_cons_iff] at hch
    obtain ⟨hA1, hA2, hB1, hB2, hrest⟩ := hch
    rw [mergeViolating_cons_cons_zero, isPavaBlockChain_cons_iff]
    exact ⟨hA1, lt_trans hA2 (hB1 ▸ hB2), hrest⟩
  | _, _, _ :: B :: rest, hch, k + 1, hk => by
    rw [isPavaBlockChain_cons_iff] at hch
    rw [mergeViolating_cons_cons_succ, isPavaBlockChain_cons_iff]
    exact ⟨hch.1, hch.2.1, isPavaBlockChain_mergeViolating hch.2.2 k (by simpa using hk)⟩
private theorem isPavaBlockChain_succ_adj :
    ∀ {a b : ℕ} {blocks : List PavaBlock}, IsPavaBlockChain a b blocks →
      ∀ (k : ℕ) (hk : k + 1 < blocks.length),
      (blocks[k]'(Nat.lt_of_succ_lt hk)).right = (blocks[k + 1]'hk).left
  | _, _, [], _, _, hk | _, _, [_], _, _, hk => absurd hk (by simp)
  | _, _, _ :: _ :: _, hch, 0, _ =>
    (isPavaBlockChain_cons_iff.mp (isPavaBlockChain_cons_iff.mp hch).2.2).1.symm
  | _, _, _ :: B :: rest, hch, k + 1, hk =>
    isPavaBlockChain_succ_adj (isPavaBlockChain_cons_iff.mp hch).2.2 k (by simpa using hk)
private theorem isPavaBlockChain_last_right {a b : ℕ} {stk : List PavaBlock}
    (hs : IsPavaBlockChain a b stk) (p : 0 < stk.length) :
    (stk[stk.length - 1]'(Nat.sub_lt p Nat.one_pos)).right = b := by
  induction hs with
  | nil _ => simp at p
  | cons _ rest _ _ h3 ih => cases rest with
    | nil => rw [isPavaBlockChain_nil_iff] at h3; simpa using h3
    | cons _ _ => simpa using ih (by simp)

/-- `Remarks (1a)`: any violation `μ̂^(t)_i > μ̂^(t)_{i+1}` identifies adjacent violating blocks
`k` and `k + 1`. -/
theorem exists_adjacent_violator_blocks_of_est_gt {n : ℕ} {blocks : List PavaBlock}
    (hch : IsPavaBlockChain 0 n blocks) (i : Fin (n - 1))
    (hgt : stateEstimate n blocks ⟨i.1, by omega⟩ > stateEstimate n blocks ⟨i.1 + 1, by omega⟩) :
    ∃ (k : ℕ) (hk : k + 1 < blocks.length),
      (⟨i.1, by omega⟩ : Fin n) ∈ (blocks[k]'(Nat.lt_of_succ_lt hk)).finset n ∧
        (⟨i.1 + 1, by omega⟩ : Fin n) ∈ (blocks[k + 1]'hk).finset n ∧
        (blocks[k]'(Nat.lt_of_succ_lt hk)).mean > (blocks[k + 1]'hk).mean := by
  obtain ⟨B₀, hB₀, hi0⟩ :=
    hch.exists_mem_finset (j := (⟨i.1, by omega⟩ : Fin n)) (Nat.zero_le _) (by omega)
  obtain ⟨k, hk0, rfl⟩ := List.mem_iff_getElem.mp hB₀
  have hbd0_r : blocks[k].right ≤ n := (hch.bounds_of_mem (List.getElem_mem hk0)).2.2
  have hi0_bd := PavaBlock.mem_finset_iff.mp hi0
  have hi0_r : i.1 < blocks[k].right := hi0_bd.2; have hi_lt : i.1 < n - 1 := i.isLt
  have hlt_i1 : ¬ (i.1 + 1 < blocks[k].right) := fun hlt ↦ by
    have hi1 : (⟨i.1 + 1, by omega⟩ : Fin n) ∈ blocks[k].finset n :=
      PavaBlock.mem_finset_iff.mpr ⟨le_trans hi0_bd.1 (Nat.le_succ _), hlt⟩
    rw [stateEstimate_apply, hch.pavaEvalStack_eq_mean (List.getElem_mem hk0) hi0,
      stateEstimate_apply, hch.pavaEvalStack_eq_mean (List.getElem_mem hk0) hi1] at hgt
    exact lt_irrefl _ hgt
  have heq_right : blocks[k].right = i.1 + 1 := by omega
  have hk1 : k + 1 < blocks.length := by
    by_contra hnot; have hlast : k = blocks.length - 1 := by omega
    have hrn := isPavaBlockChain_last_right hch (by omega); simp only [← hlast] at hrn; omega
  have hadj := isPavaBlockChain_succ_adj hch k hk1
  have hbd1_lt : blocks[k + 1].left < blocks[k + 1].right :=
    (hch.bounds_of_mem (List.getElem_mem hk1)).2.1
  have hi1 : (⟨i.1 + 1, by omega⟩ : Fin n) ∈ (blocks[k + 1]'hk1).finset n := by
    rw [PavaBlock.mem_finset_iff]; constructor <;> dsimp <;> omega
  refine ⟨k, hk1, hi0, hi1, ?_⟩
  rw [stateEstimate_apply, hch.pavaEvalStack_eq_mean (List.getElem_mem hk0) hi0,
    stateEstimate_apply, hch.pavaEvalStack_eq_mean (List.getElem_mem hk1) hi1] at hgt; exact hgt

/-- Merging adjacent blocks with `blocks[k + 1].mean ≤ blocks[k].mean` preserves
`IsValidPavaState`. -/
theorem mergeAdjacent_isValidPavaState {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j) (y : Fin n → ℝ)
    {blocks : List PavaBlock} (hval : IsValidPavaState n w y blocks) {k : ℕ}
    (hk : k + 1 < blocks.length)
    (hviol : (blocks[k + 1]'hk).mean ≤ (blocks[k]'(Nat.lt_of_succ_lt hk)).mean) :
    IsValidPavaState n w y (mergeViolating blocks k) := by
  rw [isValidPavaState_def] at hval ⊢
  refine ⟨isPavaBlockChain_mergeViolating hval.1 k hk, fun X hX ↦ ?_⟩
  rcases mem_mergeViolating_of_mem hk hX with hmem | rfl
  · exact hval.2 X hmem
  · exact (hval.2 _ (List.getElem_mem (Nat.lt_of_succ_lt hk)) |>.merge hw
      (hval.2 _ (List.getElem_mem hk)) (isPavaBlockChain_succ_adj hval.1 k hk) hviol).1
/-- `Remarks (1b)`: merging an adjacent violating pair preserves `IsValidPavaState`. -/
theorem mergeViolating_isValidPavaState {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y : Fin n → ℝ) {blocks : List PavaBlock} (hval : IsValidPavaState n w y blocks)
    {k : ℕ} (hk : k + 1 < blocks.length)
    (hviol : (blocks[k]'(Nat.lt_of_succ_lt hk)).mean > (blocks[k + 1]'hk).mean) :
    IsValidPavaState n w y (mergeViolating blocks k) :=
  mergeAdjacent_isValidPavaState hw y hval hk hviol.le
/-- `Remarks (1b)`: merging an adjacent violating pair preserves `KKT1`, `KKT3`, and `KKT4`. -/
theorem mergeViolating_kkt134 {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j) (y : Fin n → ℝ)
    {blocks : List PavaBlock} (hval : IsValidPavaState n w y blocks)
    {k : ℕ} (hk : k + 1 < blocks.length)
    (hviol : (blocks[k]'(Nat.lt_of_succ_lt hk)).mean > (blocks[k + 1]'hk).mean) :
    ((weightDiagMatrix w *ᵥ (y - stateEstimate n (mergeViolating blocks k))) +
        (diffConstraintMatrix n)ᵀ *ᵥ stateMultiplier n w y (mergeViolating blocks k) = 0) ∧
      (∀ i : Fin (n - 1), 0 ≤ stateMultiplier n w y (mergeViolating blocks k) i) ∧
      (∀ i : Fin (n - 1), stateMultiplier n w y (mergeViolating blocks k) i *
        (stateEstimate n (mergeViolating blocks k) ⟨i.1, by omega⟩ -
          stateEstimate n (mergeViolating blocks k) ⟨i.1 + 1, by omega⟩) = 0) :=
  isValidPavaState_kkt134 hw y (mergeViolating_isValidPavaState hw y hval hk hviol)

/-- After merging blocks `k` and `k + 1`, the estimate on the merged block equals the weighted
sample mean over the union block. -/
theorem stateEstimate_mergeViolating_mem_merged {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y : Fin n → ℝ) {blocks : List PavaBlock} (hval : IsValidPavaState n w y blocks)
    {k : ℕ} (hk : k + 1 < blocks.length)
    (hviol : (blocks[k]'(Nat.lt_of_succ_lt hk)).mean > (blocks[k + 1]'hk).mean) {j : Fin n}
    (hj : j ∈ (blocks[k]'(Nat.lt_of_succ_lt hk)).finset n ∪ (blocks[k + 1]'hk).finset n) :
    stateEstimate n (mergeViolating blocks k) j = weightedMean w y
      ((blocks[k]'(Nat.lt_of_succ_lt hk)).finset n ∪ (blocks[k + 1]'hk).finset n) := by
  have hval' := mergeViolating_isValidPavaState hw y hval hk hviol
  have hm := merge_mem_mergeViolating blocks k hk
  have hfin : ((blocks[k]'(Nat.lt_of_succ_lt hk)).merge (blocks[k + 1]'hk)).finset n =
      (blocks[k]'(Nat.lt_of_succ_lt hk)).finset n ∪ (blocks[k + 1]'hk).finset n :=
    PavaBlock.finset_merge (hval.1.bounds_of_mem (List.getElem_mem _)).2.1.le
      (isPavaBlockChain_succ_adj hval.1 k hk) (hval.1.bounds_of_mem (List.getElem_mem hk)).2.1.le
  rw [stateEstimate_apply, hval'.1.pavaEvalStack_eq_mean hm (hfin ▸ hj),
    (hval'.2 _ hm).2.2.2.1, hfin]
/-- After merging blocks `k` and `k + 1`, the estimate on all other blocks is unchanged. -/
theorem stateEstimate_mergeViolating_eq_of_not_mem {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y : Fin n → ℝ) {blocks : List PavaBlock} (hval : IsValidPavaState n w y blocks)
    {k : ℕ} (hk : k + 1 < blocks.length)
    (hviol : (blocks[k]'(Nat.lt_of_succ_lt hk)).mean > (blocks[k + 1]'hk).mean) {j : Fin n}
    (hj : j ∉ (blocks[k]'(Nat.lt_of_succ_lt hk)).finset n ∪ (blocks[k + 1]'hk).finset n) :
    stateEstimate n (mergeViolating blocks k) j = stateEstimate n blocks j := by
  have hval' := mergeViolating_isValidPavaState hw y hval hk hviol
  obtain ⟨B, hB, hjB⟩ := hval.1.exists_mem_finset (Nat.zero_le j.1) j.isLt
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hB
  rw [stateEstimate_apply, hval'.1.pavaEvalStack_eq_mean
    (getElem_mem_mergeViolating_of_ne blocks k hk m hm (fun h ↦ hj (Finset.mem_union_left _
      (h ▸ hjB))) (fun h ↦ hj (Finset.mem_union_right _ (h ▸ hjB)))) hjB,
    stateEstimate_apply, hval.1.pavaEvalStack_eq_mean (List.getElem_mem hm) hjB]
/-- `Remarks (1b)`: `KKT2` holds with equality (`A_i μ̂ = 0`) at every adjacent pair inside a
block. -/
theorem diffConstraintMatrix_stateEstimate_eq_zero_of_mem {n : ℕ} {blocks : List PavaBlock}
    (hch : IsPavaBlockChain 0 n blocks) {B : PavaBlock} (hB : B ∈ blocks) (i : Fin (n - 1))
    (hi0 : (⟨i.1, by omega⟩ : Fin n) ∈ B.finset n)
    (hi1 : (⟨i.1 + 1, by omega⟩ : Fin n) ∈ B.finset n) :
    (diffConstraintMatrix n *ᵥ stateEstimate n blocks) i = 0 := by
  rw [diffConstraintMatrix_mulVec_apply, stateEstimate_apply, stateEstimate_apply,
    hch.pavaEvalStack_eq_mean hB hi1, hch.pavaEvalStack_eq_mean hB hi0, sub_self]

theorem isValidPavaState_length_pos {n : ℕ} (hn : 0 < n) {w y : Fin n → ℝ}
    {blocks : List PavaBlock} (hval : IsValidPavaState n w y blocks) : 1 ≤ blocks.length := by
  by_contra hlt; have h0 : blocks = [] := List.length_eq_zero_iff.mp (by omega)
  have hch := hval.1; rw [h0, isPavaBlockChain_nil_iff] at hch; omega
private theorem isPavaBlockChain_length_le :
    ∀ {a b : ℕ} {blocks : List PavaBlock}, IsPavaBlockChain a b blocks → a + blocks.length ≤ b
  | _, _, [], hch => by rw [isPavaBlockChain_nil_iff] at hch; simp [hch]
  | _, _, _ :: _, hch => by
    rw [isPavaBlockChain_cons_iff] at hch
    have ih := isPavaBlockChain_length_le hch.2.2; simp only [List.length_cons]; omega
theorem isValidPavaState_length_le {n : ℕ} {w y : Fin n → ℝ}
    {blocks : List PavaBlock} (hval : IsValidPavaState n w y blocks) : blocks.length ≤ n := by
  simpa using isPavaBlockChain_length_le hval.1
/-- `Remarks (1c)`: any sequence of valid adjacent merges terminates in at most `n - 1` steps. -/
theorem pava_merge_steps_le {n : ℕ} {blocks : ℕ → List PavaBlock} {k : ℕ → ℕ}
    (hch0 : IsPavaBlockChain 0 n (blocks 0)) (t : ℕ)
    (hstep : ∀ m < t, k m + 1 < (blocks m).length ∧
      blocks (m + 1) = mergeViolating (blocks m) (k m)) : t ≤ n - 1 := by
  have hinv : ∀ m ≤ t, IsPavaBlockChain 0 n (blocks m) ∧
      (blocks m).length + m = (blocks 0).length := fun m hm ↦ by
    induction m with
    | zero => exact ⟨hch0, rfl⟩
    | succ m ih =>
      have hm' := ih (Nat.le_of_succ_le hm); obtain ⟨hk, heq⟩ := hstep m hm; rw [heq]
      exact ⟨isPavaBlockChain_mergeViolating hm'.1 (k m) hk,
        by have hlen := mergeViolating_length (blocks m) (k m) hk; omega⟩
  obtain ⟨hcht, hlent⟩ := hinv t le_rfl
  have h0 : (blocks 0).length ≤ n := by simpa using isPavaBlockChain_length_le hch0
  by_cases hn : n = 0
  · subst hn; rw [isPavaBlockChain_self_iff] at hcht; rw [hcht, List.length_nil] at hlent; omega
  · have hpos : 1 ≤ (blocks t).length := Nat.succ_le_of_lt (List.length_pos_iff_ne_nil.mpr
      fun hnil ↦ hn ((isPavaBlockChain_nil_iff.mp (hnil ▸ hcht)).symm))
    omega

/-! #### Remarks (2): Coalescing adjacent equal-mean blocks and order-independence -/

/-- Prepend block `A` onto a strictly-increasing stack, merging if `A.mean = head.mean`. -/
@[nolint defsWithUnderscore]
noncomputable def coalesceCons (A : PavaBlock) : List PavaBlock → List PavaBlock
  | [] => [A]
  | B :: rest =>
    @ite _ (A.mean = B.mean) (Classical.propDecidable _) (A.merge B :: rest) (A :: B :: rest)
@[simp, grind =] theorem coalesceCons_nil (A : PavaBlock) : coalesceCons A [] = [A] := by rfl
theorem coalesceCons_cons (A B : PavaBlock) (rest : List PavaBlock) :
    coalesceCons A (B :: rest) = @ite _ (A.mean = B.mean) (Classical.propDecidable _)
      (A.merge B :: rest) (A :: B :: rest) := by rfl
/-- Coalesce all adjacent equal-mean blocks in a PAVA state. -/
@[nolint defsWithUnderscore]
noncomputable def coalesceEqualMeans : List PavaBlock → List PavaBlock
  | [] => []
  | A :: rest => coalesceCons A (coalesceEqualMeans rest)
@[simp, grind =] theorem coalesceEqualMeans_nil : coalesceEqualMeans [] = [] := by rfl
theorem coalesceEqualMeans_cons (A : PavaBlock) (rest : List PavaBlock) :
    coalesceEqualMeans (A :: rest) = coalesceCons A (coalesceEqualMeans rest) := by rfl

private theorem coalesceCons_invariant {n b : ℕ} {w y : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    {A : PavaBlock} {stk : List PavaBlock} (hA : IsDualSplitBlock w y A)
    (hch : IsPavaBlockChain A.right b stk) (hds : ∀ B ∈ stk, IsDualSplitBlock w y B)
    (hp : (stk.map PavaBlock.mean).Pairwise (· < ·)) (hle : ∀ B ∈ stk, A.mean ≤ B.mean) :
    IsPavaBlockChain A.left b (coalesceCons A stk) ∧
      (∀ B ∈ coalesceCons A stk, IsDualSplitBlock w y B) ∧
      ((coalesceCons A stk).map PavaBlock.mean).Pairwise (· < ·) ∧
      (∀ m₀, (∀ B ∈ stk, m₀ ≤ B.mean) → m₀ ≤ A.mean →
        ∀ B ∈ coalesceCons A stk, m₀ ≤ B.mean) ∧
      (∀ j : Fin n, pavaEvalStack (coalesceCons A stk) j = pavaEvalStack (A :: stk) j) := by
  cases stk with
  | nil =>
    rw [isPavaBlockChain_nil_iff] at hch; rw [coalesceCons_nil]
    exact ⟨isPavaBlockChain_cons_iff.mpr ⟨rfl, hA.1, isPavaBlockChain_nil_iff.mpr hch⟩,
      fun B hB ↦ (List.mem_singleton.mp hB) ▸ hA, List.pairwise_singleton _ _,
      fun m₀ _ hm₀ B hB ↦ (List.mem_singleton.mp hB) ▸ hm₀, fun _ ↦ rfl⟩
  | cons B rest =>
    rw [isPavaBlockChain_cons_iff] at hch; obtain ⟨hBleft, hBlt, hrest⟩ := hch
    rw [List.map_cons, List.pairwise_cons] at hp
    have hB := hds B List.mem_cons_self; have hAB_le := hle B List.mem_cons_self
    rw [coalesceCons_cons]; split_ifs with hmeq
    · have hm_merge : (A.merge B).mean = B.mean := by
        have hwsum := add_pos (hA.weight_pos hw) (hB.weight_pos hw)
        rw [PavaBlock.merge_mean, hmeq, ← add_mul, mul_div_cancel_left₀ _ hwsum.ne']
      refine ⟨isPavaBlockChain_cons_iff.mpr ⟨rfl, lt_trans hA.1 (hBleft ▸ hBlt), hrest⟩,
        fun C hC ↦ (List.mem_cons.mp hC).elim (fun h ↦ h ▸ (hA.merge hw hB hBleft.symm
          (le_of_eq hmeq.symm)).1) (fun h ↦ hds C (List.mem_cons_of_mem B h)),
        by rw [List.map_cons, List.pairwise_cons, hm_merge]; exact hp,
        fun m₀ hm_stk _ C hC ↦ (List.mem_cons.mp hC).elim (fun h ↦ h ▸ hm_merge ▸ hm_stk B
          List.mem_cons_self) (fun h ↦ hm_stk C (List.mem_cons_of_mem B h)), fun j ↦ ?_⟩
      rw [pavaEvalStack_cons, pavaEvalStack_cons, pavaEvalStack_cons, PavaBlock.merge_left,
        PavaBlock.merge_right, hm_merge]
      have hA_lt := hA.1; split_ifs <;> first | rfl | exact hmeq.symm | omega
    · have hlt : A.mean < B.mean := lt_of_le_of_ne hAB_le hmeq
      refine ⟨isPavaBlockChain_cons_iff.mpr ⟨rfl, hA.1, isPavaBlockChain_cons_iff.mpr
          ⟨hBleft, hBlt, hrest⟩⟩,
        fun C hC ↦ (List.mem_cons.mp hC).elim (fun h ↦ h ▸ hA) (hds C), ?_,
        fun m₀ hm_stk hm₀ C hC ↦ (List.mem_cons.mp hC).elim (fun h ↦ h ▸ hm₀) (hm_stk C),
        fun _ ↦ rfl⟩
      rw [List.map_cons, List.pairwise_cons]; refine ⟨fun μ hμ ↦ ?_, List.pairwise_cons.mpr hp⟩
      rw [List.mem_map] at hμ; obtain ⟨C, hC, rfl⟩ := hμ
      exact (List.mem_cons.mp hC).elim (fun h ↦ h ▸ hlt)
        (fun h ↦ lt_trans hlt (hp.1 C.mean (List.mem_map_of_mem h)))

private theorem coalesceEqualMeans_invariant {n : ℕ} {w y : Fin n → ℝ} (hw : ∀ j, 0 < w j) :
    ∀ {a b : ℕ} {blocks : List PavaBlock}, IsPavaBlockChain a b blocks →
      (∀ B ∈ blocks, IsDualSplitBlock w y B) → (blocks.map PavaBlock.mean).Pairwise (· ≤ ·) →
      IsPavaBlockChain a b (coalesceEqualMeans blocks) ∧
        (∀ B ∈ coalesceEqualMeans blocks, IsDualSplitBlock w y B) ∧
        ((coalesceEqualMeans blocks).map PavaBlock.mean).Pairwise (· < ·) ∧
        (∀ m₀, (∀ B ∈ blocks, m₀ ≤ B.mean) → ∀ B ∈ coalesceEqualMeans blocks, m₀ ≤ B.mean) ∧
        (∀ j : Fin n, pavaEvalStack (coalesceEqualMeans blocks) j = pavaEvalStack blocks j)
  | _, _, [], hch, _, _ => by
    rw [coalesceEqualMeans_nil]; exact ⟨hch, fun _ h ↦ absurd h List.not_mem_nil, .nil,
      fun _ _ _ h ↦ absurd h List.not_mem_nil, fun _ ↦ rfl⟩
  | _, _, A :: rest, hch, hds, hp => by
    rw [isPavaBlockChain_cons_iff] at hch; obtain ⟨hleft, _, hrest⟩ := hch; subst hleft
    rw [List.map_cons, List.pairwise_cons] at hp
    have ih := coalesceEqualMeans_invariant hw hrest
      (fun B hB ↦ hds B (List.mem_cons_of_mem A hB)) hp.2
    have hcons := coalesceCons_invariant hw (hds A List.mem_cons_self) ih.1 ih.2.1 ih.2.2.1
      (ih.2.2.2.1 A.mean fun B hB ↦ hp.1 B.mean (List.mem_map_of_mem hB))
    rw [coalesceEqualMeans_cons]
    exact ⟨hcons.1, hcons.2.1, hcons.2.2.1, fun m₀ hm₀ B hB ↦ hcons.2.2.2.1 m₀
      (ih.2.2.2.1 m₀ fun C hC ↦ hm₀ C (List.mem_cons_of_mem A hC)) (hm₀ A List.mem_cons_self)
      B hB, fun j ↦ by rw [hcons.2.2.2.2 j, pavaEvalStack_cons, pavaEvalStack_cons, ih.2.2.2.2 j]⟩

private theorem pairwise_le_mean_of_kkt2 {n : ℕ} {blocks : List PavaBlock}
    (hch : IsPavaBlockChain 0 n blocks)
    (hkkt2 : ∀ i : Fin (n - 1), 0 ≤ (diffConstraintMatrix n *ᵥ stateEstimate n blocks) i) :
    (blocks.map PavaBlock.mean).Pairwise (· ≤ ·) := by
  have hadj : ∀ k : ℕ, ∀ hk : k + 1 < blocks.length,
      (blocks[k]'(Nat.lt_of_succ_lt hk)).mean ≤ (blocks[k + 1]'hk).mean := fun k hk ↦ by
    have hbd0 := hch.bounds_of_mem (List.getElem_mem (Nat.lt_of_succ_lt hk))
    have hbd1 := hch.bounds_of_mem (List.getElem_mem hk)
    have heq := isPavaBlockChain_succ_adj hch k hk
    let i : Fin (n - 1) := ⟨blocks[k].right - 1, by omega⟩
    have hdiff := hkkt2 i
    rw [diffConstraintMatrix_mulVec_apply, stateEstimate_apply, stateEstimate_apply,
      hch.pavaEvalStack_eq_mean (List.getElem_mem hk) (PavaBlock.mem_finset_iff.mpr
        ⟨by dsimp [i]; omega, by dsimp [i]; omega⟩),
      hch.pavaEvalStack_eq_mean (List.getElem_mem (Nat.lt_of_succ_lt hk))
        (PavaBlock.mem_finset_iff.mpr ⟨by dsimp [i]; omega, by dsimp [i]; omega⟩)] at hdiff
    linarith
  rw [List.pairwise_iff_getElem]; intro i j hi hj hij
  simp only [List.length_map] at hi hj; simp only [List.getElem_map]
  have hstep : ∀ d : ℕ, ∀ hid : i + d < blocks.length,
      (blocks[i]'hi).mean ≤ (blocks[i + d]'hid).mean := fun d ↦ by
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih => intro hid; exact le_trans (ih (by omega)) (hadj (i + d) hid)
  simpa only [Nat.add_sub_of_le hij.le] using hstep (j - i) (by omega)

/-- `Remarks (2)`: given any `IsValidPavaState` satisfying `KKT2`, `coalesceEqualMeans blocks`
preserves `IsValidPavaState`. -/
theorem coalesceEqualMeans_isValidPavaState {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y : Fin n → ℝ) {blocks : List PavaBlock} (hval : IsValidPavaState n w y blocks)
    (hkkt2 : ∀ i : Fin (n - 1), 0 ≤ (diffConstraintMatrix n *ᵥ stateEstimate n blocks) i) :
    IsValidPavaState n w y (coalesceEqualMeans blocks) :=
  have hinv := coalesceEqualMeans_invariant hw hval.1 hval.2
    (pairwise_le_mean_of_kkt2 hval.1 hkkt2)
  ⟨hinv.1, hinv.2.1⟩
/-- `Remarks (2)`: `coalesceEqualMeans blocks` has strictly increasing block means. -/
theorem coalesceEqualMeans_pairwise_lt {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y : Fin n → ℝ) {blocks : List PavaBlock} (hval : IsValidPavaState n w y blocks)
    (hkkt2 : ∀ i : Fin (n - 1), 0 ≤ (diffConstraintMatrix n *ᵥ stateEstimate n blocks) i) :
    ((coalesceEqualMeans blocks).map PavaBlock.mean).Pairwise (· < ·) :=
  (coalesceEqualMeans_invariant hw hval.1 hval.2 (pairwise_le_mean_of_kkt2 hval.1 hkkt2)).2.2.1
/-- `Remarks (2)`: `coalesceEqualMeans` leaves `stateEstimate` unchanged. -/
theorem stateEstimate_coalesceEqualMeans {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y : Fin n → ℝ) {blocks : List PavaBlock} (hval : IsValidPavaState n w y blocks)
    (hkkt2 : ∀ i : Fin (n - 1), 0 ≤ (diffConstraintMatrix n *ᵥ stateEstimate n blocks) i) :
    stateEstimate n (coalesceEqualMeans blocks) = stateEstimate n blocks :=
  funext (coalesceEqualMeans_invariant hw hval.1 hval.2
    (pairwise_le_mean_of_kkt2 hval.1 hkkt2)).2.2.2.2
/-- `Remarks (2)`: `coalesceEqualMeans blocks` satisfies all four KKT conditions `KKT1`–`KKT4`. -/
theorem coalesceEqualMeans_isIsotonicKKT {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y : Fin n → ℝ) {blocks : List PavaBlock} (hval : IsValidPavaState n w y blocks)
    (hkkt2 : ∀ i : Fin (n - 1), 0 ≤ (diffConstraintMatrix n *ᵥ stateEstimate n blocks) i) :
    IsIsotonicKKT w y (stateEstimate n (coalesceEqualMeans blocks))
      (stateMultiplier n w y (coalesceEqualMeans blocks)) :=
  have hk134 := isValidPavaState_kkt134 hw y (coalesceEqualMeans_isValidPavaState hw y hval hkkt2)
  have hest := stateEstimate_coalesceEqualMeans hw y hval hkkt2
  ⟨hk134.1, fun i ↦ hest ▸ hkkt2 i, hk134.2.1, hk134.2.2⟩
/-- `Remarks (2)`: the terminal estimate equals `ProbabilityTheory.isotoneLSE id w y`. -/
theorem stateEstimate_coalesceEqualMeans_eq_isotoneLSE {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y : Fin n → ℝ) {blocks : List PavaBlock} (hval : IsValidPavaState n w y blocks)
    (hkkt2 : ∀ i : Fin (n - 1), 0 ≤ (diffConstraintMatrix n *ᵥ stateEstimate n blocks) i) :
    stateEstimate n (coalesceEqualMeans blocks) = isotoneLSE (id : Fin n → Fin n) w y :=
  eq_isotoneLSE_of_isIsotonicKKT hw (coalesceEqualMeans_isIsotonicKKT hw y hval hkkt2)

private theorem isPavaBlockChain_map_negMean {a b : ℕ} {stk : List PavaBlock}
    (h : IsPavaBlockChain a b stk) : IsPavaBlockChain a b (stk.map PavaBlock.negMean) := by
  induction h with
  | nil _ => simp
  | cons _ _ h1 h2 _ ih => rw [List.map_cons, isPavaBlockChain_cons_iff]; exact ⟨h1, h2, ih⟩
private theorem pavaEvalStack_map_negMean {n : ℕ} (stk : List PavaBlock) (j : Fin n) :
    pavaEvalStack (stk.map PavaBlock.negMean) j = -pavaEvalStack stk j := by
  induction stk with
  | nil => simp
  | cons _ _ ih =>
    rw [List.map_cons, pavaEvalStack_cons, pavaEvalStack_cons, PavaBlock.negMean_left,
      PavaBlock.negMean_right, PavaBlock.negMean_mean]
    split_ifs <;> [rfl; exact ih]

/-- `Remarks (2)` (order-independence of PAVA): coalescing any terminal `IsValidPavaState`
satisfying `KKT2` yields `ProbabilityTheory.isotoneStandardPavaStack w y`. -/
theorem coalesceEqualMeans_eq_isotoneStandardPavaStack {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y : Fin n → ℝ) {blocks : List PavaBlock} (hval : IsValidPavaState n w y blocks)
    (hkkt2 : ∀ i : Fin (n - 1), 0 ≤ (diffConstraintMatrix n *ᵥ stateEstimate n blocks) i) :
    coalesceEqualMeans blocks = isotoneStandardPavaStack w y := by
  have hinv := coalesceEqualMeans_invariant hw hval.1 hval.2
    (pairwise_le_mean_of_kkt2 hval.1 hkkt2)
  have hneg_cal : ∀ B ∈ (coalesceEqualMeans blocks).map PavaBlock.negMean,
      B.weight = setWeight w (B.finset n) ∧ B.mean = weightedMean w (-y) (B.finset n) := by
    intro B hB; rw [List.mem_map] at hB; obtain ⟨A, hA, rfl⟩ := hB; have hA_ds := hinv.2.1 A hA
    rw [PavaBlock.negMean_weight, PavaBlock.negMean_mean, PavaBlock.finset_negMean,
      weightedMean_neg_response]
    exact ⟨hA_ds.2.2.1, congrArg Neg.neg hA_ds.2.2.2.1⟩
  have hneg_pair : (((coalesceEqualMeans blocks).map PavaBlock.negMean).map
      PavaBlock.mean).Pairwise (· > ·) := by
    rw [List.map_map, show PavaBlock.mean ∘ PavaBlock.negMean = (fun x ↦ -x) ∘ PavaBlock.mean from
      funext PavaBlock.negMean_mean, ← List.map_map]
    exact hinv.2.2.1.map _ fun _ _ hab ↦ neg_lt_neg hab
  have hneg_eval : pavaEvalStack ((coalesceEqualMeans blocks).map PavaBlock.negMean) =
      antitoneLSE (id : Fin n → Fin n) w (-y) := by
    ext j; rw [pavaEvalStack_map_negMean, ← stateEstimate_apply,
      stateEstimate_coalesceEqualMeans_eq_isotoneLSE hw y hval hkkt2, isotoneLSE_apply, neg_neg]
  have hmap := congrArg (List.map PavaBlock.negMean) (eq_standardPavaStack_of_eval_eq hw
    (isPavaBlockChain_map_negMean hinv.1) hneg_cal hneg_pair hneg_eval)
  rw [List.map_map, show PavaBlock.negMean ∘ PavaBlock.negMean = id from funext
      PavaBlock.negMean_negMean, List.map_id, ← isotoneStandardPavaStack_eq_map_negMean] at hmap
  exact hmap

end ArbitraryOrderPava
end Papers.arxiv_2301_02692
