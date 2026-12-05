module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Bharadwaj, Osman Asif Malik, Riley
   Murray, Laura Grigori, Aydin Buluc, James Demmel, "Fast Exact Leverage Score Sampling from
   Khatri-Rao Products with Applications to Tensor Decomposition", arXiv:2301.12584,
   https://arxiv.org/abs/2301.12584. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.HierarchicalTucker.HSVD
public import Papers.arxiv_2301_12584.Preliminaries

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

/-!
# CP Tensor Decomposition, Mode-`j` Matricization, and Sketched Alternating Least Squares

This module formalizes CANDECOMP/PARAFAC (CP) tensor representations, tensor fit, mixed-radix
mode-`j` matricization, leave-one-out Khatri-Rao products, exact CP-ALS updates (Algorithm 6),
and the leverage-score sketched mode-`j` ALS subproblem guarantee of Bharadwaj, Malik, Murray,
Grigori, Buluc, and Demmel (`arXiv:2301.12584`) under standard Lean axioms:

1. **Tensors, CP decomposition, Frobenius norm, and tensor fit (`TensorFin`, `cpTensor`,
   `tensorFrobeniusNormSq`, `tensorFrobeniusNorm`, `tensorFit`)**: `N`-mode real tensors via
   `HierarchicalTucker.TensorSpace`, rank-`R` weighted outer-product expansion and `genInnerFin`
   representation (Eq. 1684), tensor Frobenius norm, and low-rank approximation fit
   `1 - ‖T_tilde - T‖_F / ‖T‖_F` (Section 4.3).
2. **Mixed-radix mode-`j` matricization and leave-one-out Khatri-Rao products (`OtherModes`,
   `matricizeLinearIdx`, `matricizeColEquiv`, `tupleInsert`, `matricize`, `krpLeaveOneOut`,
   `subfamilyFactors`, `otherModesEmbedding`, `leaveOneOutRowEquiv`)**: exact 0-indexed Kolda–Bader
   mixed-radix column bijection (Eq. 1706), mode-`j` flattening `mat(T, j)`, reversed-order
   leave-one-out Khatri-Rao product `U_{≠ j}`, subfamily reindexing to `krpFin` on the `N - 1`
   remaining modes, and row-permutation invariance of `rowLeverageScore` and `rowLeveragePMF`.
3. **CP-matricization identities, column renormalization, exact CP-ALS, and sketched ALS
   (`matricize_cpTensor_transpose`, `frobenius_krpLeaveOneOut_eq_tensorFrobeniusNorm`,
   `alsColNorms`, `alsRenormalizeMatrix`, `cpAlsExactUpdate`, `sketched_cpAls_mode_guarantee`)**:
   transposed matricization identity `(mat(cpTensor σ U, j))ᵀ = U_{≠ j} * diag(σ) * U_jᵀ`,
   Frobenius residual isometry `‖U_{≠ j} * Xᵀ - mat(T, j)ᵀ‖_F = ‖cpTensor 1 (U[j := X]) - T‖_F`,
   Algorithm 6 column renormalization and step monotonicity, and the `(1 + ε)` leverage-score
   sketched ALS mode-`j` guarantee.
4. **Concrete `2 × 2 × 2` rank-2 tensor witness (`tensorCP_three_mode_witness`)**: explicit 3-mode
   verification of Eq. (1706) mixed-radix indexing, CP matricization, Frobenius isometry, column
   renormalization, and sketched ALS non-vacuity.

## Main declarations

- `Papers.arxiv_2301_12584.TensorFin`, `cpTensor`, `cpTensor_eq_genInnerFin`,
  `tensorFrobeniusNormSq`, `tensorFrobeniusNorm`, `tensorFit`, `tensorFit_self`,
  `tensorFit_le_one`.
- `Papers.arxiv_2301_12584.OtherModes`, `matricizeLinearIdx`, `matricizeLinearIdx_lt`,
  `matricizeColEquiv`, `tupleInsert`, `tupleInsert_eta`, `matricize`, `krpLeaveOneOut`,
  `subfamilyFactors`, `otherModesEmbedding`, `leaveOneOutRowEquiv`,
  `krpLeaveOneOut_eq_reindex_krpFin`, `rowLeverageScore_reindex`, `map_rowLeveragePMF_reindex`,
  `map_leaveOneOutRowEquiv_rowLeveragePMF`.
- `Papers.arxiv_2301_12584.matricize_cpTensor_transpose`, `matricize_cpTensor_one_transpose`,
  `frobenius_krpLeaveOneOut_eq_tensorFrobeniusNorm`, `alsColNorms`, `alsRenormalizeMatrix`,
  `sum_sq_alsRenormalizeMatrix`, `cpTensor_alsRenormalizeMatrix`, `cpAlsExactUpdate`,
  `isMatrixLeastSquaresSol_cpAlsExactUpdate`, `tensorFrobeniusNorm_cpAlsExactUpdate_le`,
  `tensorFrobeniusNorm_cpAlsStep_le`, `sketched_cpAls_mode_guarantee`.
- `Papers.arxiv_2301_12584.tensorCP_three_mode_witness`.

## Source correspondence

- `neurips_2023.tex`, Section 3.3 (Eq. 766 and Corollary 3.3
  `\label{cor:downsampled_cpals_complexity}`), Section 4.3 (line 926 `tensorFit`), Appendix A.1,
  and Appendix A.10 (`\label{appendix:als_cp_decomp}`, Eq. 1684 `cpTensor`, Eq. 1706
  `matricizeLinearIdx` / `matricize`, Algorithm 6 `\label{alg:als_algorithm}` `alsColNorms`,
  `alsRenormalizeMatrix`, `cpAlsExactUpdate`, and `sketched_cpAls_mode_guarantee`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2301_12584

/-! ### 1. Tensors, CP decomposition, Frobenius norm, and tensor fit -/

section TensorAndCP

/-- An `N`-mode real tensor of shape `I : Fin N → ℕ`, represented via
`HierarchicalTucker.TensorSpace I ℝ`. -/
abbrev TensorFin {N : ℕ} (I : Fin N → ℕ) : Type := HierarchicalTucker.TensorSpace I ℝ

/-- Rank-`R` CP tensor `T[i₁, ..., i_N] = ∑ r, σ r * ∏ k, U k (i k) r` generated by weight vector
`σ : Fin R → ℝ` and factor matrices `U k : Matrix (Fin (I k)) (Fin R) ℝ` (Eq. 1684). -/
def cpTensor {N R : ℕ} {I : Fin N → ℕ} (σ : Fin R → ℝ)
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) : TensorFin I :=
  fun i ↦ ∑ r : Fin R, σ r * ∏ k : Fin N, U k (i k) r

/-- Definitional expansion of `cpTensor`. -/
theorem cpTensor_def {N R : ℕ} {I : Fin N → ℕ} (σ : Fin R → ℝ)
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) :
    cpTensor σ U = fun i ↦ ∑ r : Fin R, σ r * ∏ k : Fin N, U k (i k) r := by rfl

/-- Entrywise evaluation of `cpTensor`. -/
@[simp, grind =]
theorem cpTensor_apply {N R : ℕ} {I : Fin N → ℕ} (σ : Fin R → ℝ)
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (i : ∀ k : Fin N, Fin (I k)) :
    cpTensor σ U i = ∑ r : Fin R, σ r * ∏ k : Fin N, U k (i k) r := by rfl

/-- Entry `i` of `cpTensor σ U` equals the dot product of `σ` with row `i` of `krpFin U`. -/
theorem cpTensor_apply_eq_dotProduct_krpFin {N R : ℕ} {I : Fin N → ℕ} (σ : Fin R → ℝ)
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (i : ∀ k : Fin N, Fin (I k)) :
    cpTensor σ U i = σ ⬝ᵥ krpFin U i := by simp [cpTensor_apply, dotProduct, krpFin_apply]

/-- Generalized inner-product representation of `cpTensor` on `1 × R` row matrices
`⟨σᵀ, U₁[i₁, :], ..., U_N[i_N, :]⟩` matching Appendix A.10, Eq. (1684). -/
theorem cpTensor_eq_genInnerFin {N R : ℕ} {I : Fin N → ℕ} (σ : Fin R → ℝ)
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (i : ∀ k : Fin N, Fin (I k)) :
    cpTensor σ U i =
      genInnerFin (Fin.cons (Matrix.of fun (_ : Fin 1) r ↦ σ r)
        fun k : Fin N ↦ Matrix.of fun (_ : Fin 1) r ↦ U k (i k) r) := by
  simp [cpTensor_apply, genInnerFin_apply, Fin.prod_univ_succ]

/-- Absorbing the CP weight vector `σ` into mode `j` via `U j * Matrix.diagonal σ` leaves the
represented tensor unchanged under unit weights `1`. -/
theorem cpTensor_one_update_mul_diagonal {N R : ℕ} {I : Fin N → ℕ} (σ : Fin R → ℝ)
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin N) :
    cpTensor 1 (Function.update U j (U j * Matrix.diagonal σ)) = cpTensor σ U := by
  ext i; simp only [cpTensor_apply, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ
    (fun k ↦ Function.update U j (U j * Matrix.diagonal σ) k (i k) r) (Finset.mem_univ j),
    Function.update_self, Matrix.mul_diagonal]
  have hrest : (∏ k ∈ Finset.univ.erase j,
      Function.update U j (U j * Matrix.diagonal σ) k (i k) r) =
      ∏ k ∈ Finset.univ.erase j, U k (i k) r :=
    Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hrest, show U j (i j) r * σ r * ∏ k ∈ Finset.univ.erase j, U k (i k) r =
    σ r * (U j (i j) r * ∏ k ∈ Finset.univ.erase j, U k (i k) r) by ring,
    Finset.mul_prod_erase Finset.univ (fun k ↦ U k (i k) r) (Finset.mem_univ j)]

/-- Squared Frobenius norm `‖T‖_F² = ∑ i, (T i)²` of a tensor `T : TensorFin I`. -/
def tensorFrobeniusNormSq {N : ℕ} {I : Fin N → ℕ} (T : TensorFin I) : ℝ :=
  ∑ i : ∀ k : Fin N, Fin (I k), (T i) ^ 2

/-- Definitional expansion of `tensorFrobeniusNormSq`. -/
theorem tensorFrobeniusNormSq_def {N : ℕ} {I : Fin N → ℕ} (T : TensorFin I) :
    tensorFrobeniusNormSq T = ∑ i : ∀ k : Fin N, Fin (I k), (T i) ^ 2 := by rfl

/-- The squared Frobenius norm of the zero tensor vanishes. -/
@[simp, grind =]
theorem tensorFrobeniusNormSq_zero {N : ℕ} {I : Fin N → ℕ} :
    tensorFrobeniusNormSq (0 : TensorFin I) = 0 := by simp [tensorFrobeniusNormSq_def]

/-- Nonnegativity of `tensorFrobeniusNormSq`. -/
theorem tensorFrobeniusNormSq_nonneg {N : ℕ} {I : Fin N → ℕ} (T : TensorFin I) :
    0 ≤ tensorFrobeniusNormSq T := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `tensorFrobeniusNormSq T = 0` if and only if `T = 0`. -/
theorem tensorFrobeniusNormSq_eq_zero_iff {N : ℕ} {I : Fin N → ℕ} {T : TensorFin I} :
    tensorFrobeniusNormSq T = 0 ↔ T = 0 := by
  rw [tensorFrobeniusNormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h ↦ funext fun i ↦ sq_eq_zero_iff.mp (h i (Finset.mem_univ i)),
    fun h i _ ↦ by simp [h]⟩

/-- Frobenius norm `‖T‖_F = √(∑ i, (T i)²)` of a tensor `T : TensorFin I`. -/
noncomputable def tensorFrobeniusNorm {N : ℕ} {I : Fin N → ℕ} (T : TensorFin I) : ℝ :=
  Real.sqrt (tensorFrobeniusNormSq T)

/-- Definitional expansion of `tensorFrobeniusNorm`. -/
theorem tensorFrobeniusNorm_def {N : ℕ} {I : Fin N → ℕ} (T : TensorFin I) :
    tensorFrobeniusNorm T = Real.sqrt (tensorFrobeniusNormSq T) := by rfl

/-- The Frobenius norm of the zero tensor vanishes. -/
@[simp, grind =]
theorem tensorFrobeniusNorm_zero {N : ℕ} {I : Fin N → ℕ} :
    tensorFrobeniusNorm (0 : TensorFin I) = 0 := by simp [tensorFrobeniusNorm_def]

/-- Nonnegativity of `tensorFrobeniusNorm`. -/
theorem tensorFrobeniusNorm_nonneg {N : ℕ} {I : Fin N → ℕ} (T : TensorFin I) :
    0 ≤ tensorFrobeniusNorm T := Real.sqrt_nonneg _

/-- Squaring `tensorFrobeniusNorm T` recovers `tensorFrobeniusNormSq T`. -/
theorem sq_tensorFrobeniusNorm {N : ℕ} {I : Fin N → ℕ} (T : TensorFin I) :
    tensorFrobeniusNorm T ^ 2 = tensorFrobeniusNormSq T :=
  Real.sq_sqrt (tensorFrobeniusNormSq_nonneg T)

/-- `tensorFrobeniusNorm T = 0` if and only if `T = 0`. -/
theorem tensorFrobeniusNorm_eq_zero_iff {N : ℕ} {I : Fin N → ℕ} {T : TensorFin I} :
    tensorFrobeniusNorm T = 0 ↔ T = 0 := by
  rw [tensorFrobeniusNorm_def, Real.sqrt_eq_zero (tensorFrobeniusNormSq_nonneg T),
    tensorFrobeniusNormSq_eq_zero_iff]

/-- Symmetry `‖T₁ - T₂‖_F = ‖T₂ - T₁‖_F` of tensor Frobenius distance. -/
theorem tensorFrobeniusNorm_sub_comm {N : ℕ} {I : Fin N → ℕ} (T₁ T₂ : TensorFin I) :
    tensorFrobeniusNorm (T₁ - T₂) = tensorFrobeniusNorm (T₂ - T₁) := by
  simp only [tensorFrobeniusNorm_def, tensorFrobeniusNormSq_def, Pi.sub_apply]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Tensor fit accuracy metric `fit(T_tilde, T) = 1 - ‖T_tilde - T‖_F / ‖T‖_F` (Section 4.3,
line 926). -/
noncomputable def tensorFit {N : ℕ} {I : Fin N → ℕ} (T_tilde T : TensorFin I) : ℝ :=
  1 - tensorFrobeniusNorm (T_tilde - T) / tensorFrobeniusNorm T

/-- Definitional expansion of `tensorFit`. -/
theorem tensorFit_def {N : ℕ} {I : Fin N → ℕ} (T_tilde T : TensorFin I) :
    tensorFit T_tilde T = 1 - tensorFrobeniusNorm (T_tilde - T) / tensorFrobeniusNorm T := by rfl

/-- Exact reconstruction gives unit tensor fit `tensorFit T T = 1`. -/
@[simp, grind =]
theorem tensorFit_self {N : ℕ} {I : Fin N → ℕ} (T : TensorFin I) : tensorFit T T = 1 := by
  simp [tensorFit_def]

/-- Tensor fit never exceeds `1`: `tensorFit T_tilde T ≤ 1`. -/
theorem tensorFit_le_one {N : ℕ} {I : Fin N → ℕ} (T_tilde T : TensorFin I) :
    tensorFit T_tilde T ≤ 1 := by
  rw [tensorFit_def, sub_le_self_iff]
  exact div_nonneg (tensorFrobeniusNorm_nonneg _) (tensorFrobeniusNorm_nonneg _)

/-- For a nonzero target tensor `T ≠ 0`, `tensorFit T_tilde T = 1` holds if and only if
`T_tilde = T`. -/
theorem tensorFit_eq_one_iff {N : ℕ} {I : Fin N → ℕ} {T_tilde T : TensorFin I} (hT : T ≠ 0) :
    tensorFit T_tilde T = 1 ↔ T_tilde = T := by
  rw [tensorFit_def, sub_eq_self, div_eq_zero_iff,
    or_iff_left (mt tensorFrobeniusNorm_eq_zero_iff.mp hT),
    tensorFrobeniusNorm_eq_zero_iff, sub_eq_zero]

end TensorAndCP

/-! ### 2. Mixed-radix mode-`j` matricization and leave-one-out Khatri-Rao products -/

section MatricizationAndLeaveOneOut

/-- Mode indices excluding a fixed mode `j : Fin N`. -/
abbrev OtherModes (N : ℕ) (j : Fin N) : Type := {k : Fin N // k ≠ j}

/-- Zero-indexed mixed-radix column index for mode-`j` matricization matching Appendix A.10,
Eq. (1706) (`u - 1` in 1-indexed notation): `∑_{k ≠ j} i_k * ∏_{m < k, m ≠ j} I_m`. -/
def matricizeLinearIdx {N : ℕ} (I : Fin N → ℕ) (j : Fin N)
    (i_rem : ∀ k : OtherModes N j, Fin (I k.1)) : ℕ :=
  ∑ k : OtherModes N j,
    (i_rem k).1 * ∏ m ∈ Finset.univ.filter (fun m : OtherModes N j ↦ m.1 < k.1), I m.1

/-- Definitional expansion of `matricizeLinearIdx`. -/
theorem matricizeLinearIdx_def {N : ℕ} (I : Fin N → ℕ) (j : Fin N)
    (i_rem : ∀ k : OtherModes N j, Fin (I k.1)) :
    matricizeLinearIdx I j i_rem =
      ∑ k : OtherModes N j,
        (i_rem k).1 *
          ∏ m ∈ Finset.univ.filter (fun m : OtherModes N j ↦ m.1 < k.1), I m.1 := by rfl

/-- Equivalence of the stride product in `matricizeLinearIdx` with the product over
`(Finset.univ.erase j).filter (· < k.1)`. -/
theorem prod_otherModes_lt_eq_erase {N : ℕ} (I : Fin N → ℕ) (j : Fin N) (k : OtherModes N j) :
    (∏ m ∈ Finset.univ.filter (fun m : OtherModes N j ↦ m.1 < k.1), I m.1) =
      ∏ m ∈ (Finset.univ.erase j).filter (· < k.1), I m := by
  symm
  refine Finset.prod_bij (fun m hm ↦ ⟨m, (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1⟩)
    (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun m hm ↦ ⟨m.1, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨m.2, Finset.mem_univ _⟩,
      (Finset.mem_filter.mp hm).2⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private def otherPrefixSet {N : ℕ} (j : Fin N) (n : ℕ) : Finset (OtherModes N j) :=
  Finset.univ.filter fun k : OtherModes N j ↦ k.1.1 < n

private def otherPrefixProd {N : ℕ} (I : Fin N → ℕ) (j : Fin N) (n : ℕ) : ℕ :=
  ∏ k ∈ otherPrefixSet j n, I k.1

private def otherPrefixSum {N : ℕ} (I : Fin N → ℕ) (j : Fin N)
    (i_rem : ∀ k : OtherModes N j, Fin (I k.1)) (n : ℕ) : ℕ :=
  ∑ k ∈ otherPrefixSet j n,
    (i_rem k).1 * ∏ m ∈ Finset.univ.filter (fun m : OtherModes N j ↦ m.1 < k.1), I m.1

private lemma otherPrefixSet_zero {N : ℕ} (j : Fin N) : otherPrefixSet j 0 = ∅ := by
  ext k; simp [otherPrefixSet]

private lemma otherPrefixSet_full {N : ℕ} (j : Fin N) : otherPrefixSet j N = Finset.univ := by
  ext k; simp [otherPrefixSet]

private lemma otherPrefixSet_step_eq {N : ℕ} (j : Fin N) {n : ℕ} (hn : n = j.1) :
    otherPrefixSet j (n + 1) = otherPrefixSet j n := by
  ext k; simp only [otherPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ (Nat.lt_succ_iff_lt_or_eq.mp h).resolve_right fun heq ↦
    k.2 (Fin.ext (heq.trans hn)), Nat.lt_succ_of_lt⟩

private lemma otherPrefixSet_step_ne {N : ℕ} (j : Fin N) {n : ℕ} (hn : n < N) (hne : n ≠ j.1) :
    let u₀ : OtherModes N j := ⟨⟨n, hn⟩, fun h ↦ hne (congrArg Fin.val h)⟩
    u₀ ∉ otherPrefixSet j n ∧ otherPrefixSet j (n + 1) = insert u₀ (otherPrefixSet j n) := by
  intro u₀; refine ⟨by simp [otherPrefixSet, u₀], ?_⟩
  ext k; simp only [otherPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  exact ⟨fun h ↦ (Nat.lt_succ_iff_lt_or_eq.mp h).elim Or.inr (fun heq ↦ Or.inl
    (Subtype.ext (Fin.ext heq))), fun h ↦ h.elim (fun hr ↦ hr ▸ Nat.lt_succ_self n)
      Nat.lt_succ_of_lt⟩

private lemma otherPrefixSum_step_ne {N : ℕ} (I : Fin N → ℕ) (j : Fin N)
    (i_rem : ∀ k : OtherModes N j, Fin (I k.1)) {n : ℕ} (hn : n < N) (hne : n ≠ j.1) :
    let u₀ : OtherModes N j := ⟨⟨n, hn⟩, fun h ↦ hne (congrArg Fin.val h)⟩
    otherPrefixSum I j i_rem (n + 1) =
      otherPrefixSum I j i_rem n + (i_rem u₀).1 * otherPrefixProd I j n ∧
    otherPrefixProd I j (n + 1) = I u₀.1 * otherPrefixProd I j n := by
  intro u₀; obtain ⟨hnotmem, hset⟩ := otherPrefixSet_step_ne j hn hne
  have hfilt : Finset.univ.filter (fun m : OtherModes N j ↦ m.1 < u₀.1) = otherPrefixSet j n := by
    ext m; simp [otherPrefixSet, u₀, Fin.lt_def]
  exact ⟨by rw [otherPrefixSum, hset, Finset.sum_insert hnotmem, hfilt, add_comm]; rfl,
    by rw [otherPrefixProd, hset, Finset.prod_insert hnotmem]; rfl⟩

private lemma otherPrefixSum_lt {N : ℕ} (I : Fin N → ℕ) (j : Fin N)
    (i_rem : ∀ k : OtherModes N j, Fin (I k.1)) :
    ∀ n ≤ N, otherPrefixSum I j i_rem n < otherPrefixProd I j n := by
  intro n hn; induction n with
  | zero => simp [otherPrefixSum, otherPrefixProd, otherPrefixSet_zero]
  | succ n ih =>
    have hn_lt : n < N := Nat.lt_of_succ_le hn
    have ih_n := ih (Nat.le_of_lt hn_lt)
    by_cases hnj : n = j.1
    · simpa [otherPrefixSum, otherPrefixProd, otherPrefixSet_step_eq j hnj] using ih_n
    · obtain ⟨hsum, hprod⟩ := otherPrefixSum_step_ne I j i_rem hn_lt hnj
      let u₀ : OtherModes N j := ⟨⟨n, hn_lt⟩, fun h ↦ hnj (congrArg Fin.val h)⟩
      rw [hsum, hprod]
      calc otherPrefixSum I j i_rem n + (i_rem u₀).1 * otherPrefixProd I j n
          < otherPrefixProd I j n + (i_rem u₀).1 * otherPrefixProd I j n :=
            Nat.add_lt_add_right ih_n _
        _ = ((i_rem u₀).1 + 1) * otherPrefixProd I j n := by ring
        _ ≤ I u₀.1 * otherPrefixProd I j n :=
            Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (i_rem u₀).2)

private lemma prod_otherModes_eq_prod_erase {N : ℕ} (I : Fin N → ℕ) (j : Fin N) :
    (∏ k : OtherModes N j, I k.1) = ∏ k ∈ Finset.univ.erase j, I k :=
  (Finset.prod_subtype (Finset.univ.erase j) (fun k ↦ by simp [Finset.mem_erase]) I).symm

/-- Every mixed-radix index `matricizeLinearIdx I j i_rem` lies strictly below
`∏ k ∈ Finset.univ.erase j, I k`. -/
theorem matricizeLinearIdx_lt {N : ℕ} (I : Fin N → ℕ) (j : Fin N)
    (i_rem : ∀ k : OtherModes N j, Fin (I k.1)) :
    matricizeLinearIdx I j i_rem < ∏ k ∈ Finset.univ.erase j, I k := by
  simpa only [otherPrefixSum, otherPrefixProd, otherPrefixSet_full, matricizeLinearIdx_def,
    prod_otherModes_eq_prod_erase] using otherPrefixSum_lt I j i_rem N le_rfl

private lemma mixed_radix_digit_lt_impossible {r₁ r₂ d₁ d₂ p : ℕ}
    (hr₁ : r₁ < p) (hd : d₁ < d₂) : r₁ + d₁ * p < r₂ + d₂ * p :=
  calc r₁ + d₁ * p < p + d₁ * p := Nat.add_lt_add_right hr₁ _
    _ = (d₁ + 1) * p := by ring
    _ ≤ d₂ * p := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hd)
    _ ≤ r₂ + d₂ * p := Nat.le_add_left _ _

private lemma otherPrefixSum_inj {N : ℕ} (I : Fin N → ℕ) (j : Fin N)
    (a b : ∀ k : OtherModes N j, Fin (I k.1)) :
    ∀ n ≤ N, otherPrefixSum I j a n = otherPrefixSum I j b n →
      ∀ k ∈ otherPrefixSet j n, a k = b k := by
  intro n hn; induction n with
  | zero => intro _ k hk; simp [otherPrefixSet_zero] at hk
  | succ n ih =>
    have hn_lt : n < N := Nat.lt_of_succ_le hn
    by_cases hnj : n = j.1
    · intro heq k hk; rw [otherPrefixSet_step_eq j hnj] at hk
      exact ih (Nat.le_of_lt hn_lt)
        (by simpa [otherPrefixSum, otherPrefixSet_step_eq j hnj] using heq) k hk
    · obtain ⟨hsum_a, _⟩ := otherPrefixSum_step_ne I j a hn_lt hnj
      obtain ⟨hsum_b, _⟩ := otherPrefixSum_step_ne I j b hn_lt hnj
      obtain ⟨_, hset⟩ := otherPrefixSet_step_ne j hn_lt hnj
      let u₀ : OtherModes N j := ⟨⟨n, hn_lt⟩, fun h ↦ hnj (congrArg Fin.val h)⟩
      have ha_lt := otherPrefixSum_lt I j a n (Nat.le_of_lt hn_lt)
      have hb_lt := otherPrefixSum_lt I j b n (Nat.le_of_lt hn_lt)
      intro heq; rw [hsum_a, hsum_b] at heq
      have hau_eq : (a u₀).1 = (b u₀).1 := by
        by_contra hne_ab
        rcases lt_or_gt_of_ne hne_ab with hlt | hgt
        · exact (mixed_radix_digit_lt_impossible ha_lt hlt).ne heq
        · exact (mixed_radix_digit_lt_impossible hb_lt hgt).ne heq.symm
      rw [hau_eq] at heq
      intro k hk; rw [hset] at hk
      rcases Finset.mem_insert.mp hk with rfl | hk_prev
      · exact Fin.ext hau_eq
      · exact ih (Nat.le_of_lt hn_lt) (Nat.add_right_cancel heq) k hk_prev

/-- Injectivity of the mixed-radix column map `matricizeLinearIdx I j`. -/
theorem matricizeLinearIdx_injective {N : ℕ} (I : Fin N → ℕ) (j : Fin N) :
    Function.Injective (matricizeLinearIdx I j) := fun a b hab ↦
  funext fun k ↦ otherPrefixSum_inj I j a b N le_rfl
    (by simpa only [otherPrefixSum, otherPrefixSet_full, matricizeLinearIdx_def] using hab)
    k (by simp [otherPrefixSet_full])

/-- Bijection `(∀ k : OtherModes N j, Fin (I k.1)) ≃ Fin (∏ k ∈ Finset.univ.erase j, I k)`
induced by the Eq. (1706) mixed-radix column index `matricizeLinearIdx I j`. -/
noncomputable def matricizeColEquiv {N : ℕ} (I : Fin N → ℕ) (j : Fin N) :
    (∀ k : OtherModes N j, Fin (I k.1)) ≃ Fin (∏ k ∈ Finset.univ.erase j, I k) :=
  Equiv.ofBijective
    (fun i_rem ↦ ⟨matricizeLinearIdx I j i_rem, matricizeLinearIdx_lt I j i_rem⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ matricizeLinearIdx_injective I j (congrArg Fin.val h), by
        simp [Fintype.card_pi, prod_otherModes_eq_prod_erase]⟩)

/-- The underlying natural number of `matricizeColEquiv I j i_rem` is
`matricizeLinearIdx I j i_rem`. -/
@[simp, grind =]
theorem matricizeColEquiv_val {N : ℕ} (I : Fin N → ℕ) (j : Fin N)
    (i_rem : ∀ k : OtherModes N j, Fin (I k.1)) :
    (matricizeColEquiv I j i_rem : ℕ) = matricizeLinearIdx I j i_rem := by
  simp [matricizeColEquiv]

/-- Reconstructs a full multi-index `∀ k : Fin N, Fin (I k)` from mode-`j` coordinate `i_j` and
remaining coordinates `i_rem : ∀ k : OtherModes N j, Fin (I k.1)`. -/
def tupleInsert {N : ℕ} {I : Fin N → ℕ} (j : Fin N) (i_j : Fin (I j))
    (i_rem : ∀ k : OtherModes N j, Fin (I k.1)) (k : Fin N) : Fin (I k) :=
  if h : k = j then h ▸ i_j else i_rem ⟨k, h⟩

/-- Definitional expansion of `tupleInsert`. -/
theorem tupleInsert_def {N : ℕ} {I : Fin N → ℕ} (j : Fin N) (i_j : Fin (I j))
    (i_rem : ∀ k : OtherModes N j, Fin (I k.1)) (k : Fin N) :
    tupleInsert j i_j i_rem k = if h : k = j then h ▸ i_j else i_rem ⟨k, h⟩ := by rfl

/-- Evaluating `tupleInsert j i_j i_rem` at mode `j` returns `i_j`. -/
@[simp, grind =]
theorem tupleInsert_self {N : ℕ} {I : Fin N → ℕ} (j : Fin N) (i_j : Fin (I j))
    (i_rem : ∀ k : OtherModes N j, Fin (I k.1)) : tupleInsert j i_j i_rem j = i_j := by
  simp [tupleInsert]

/-- Evaluating `tupleInsert j i_j i_rem` at any mode `k ≠ j` returns `i_rem ⟨k, hk⟩`. -/
theorem tupleInsert_of_ne {N : ℕ} {I : Fin N → ℕ} (j : Fin N) (i_j : Fin (I j))
    (i_rem : ∀ k : OtherModes N j, Fin (I k.1)) {k : Fin N} (hk : k ≠ j) :
    tupleInsert j i_j i_rem k = i_rem ⟨k, hk⟩ := by simp [tupleInsert, hk]

/-- Evaluating `tupleInsert j i_j i_rem` at `k.1` for `k : OtherModes N j` returns `i_rem k`. -/
@[simp, grind =]
theorem tupleInsert_other {N : ℕ} {I : Fin N → ℕ} (j : Fin N) (i_j : Fin (I j))
    (i_rem : ∀ k : OtherModes N j, Fin (I k.1)) (k : OtherModes N j) :
    tupleInsert j i_j i_rem k.1 = i_rem k := tupleInsert_of_ne j i_j i_rem k.2

/-- Re-inserting `i j` and `fun k ↦ i k.1` recovers the original multi-index `i`. -/
@[simp]
theorem tupleInsert_eta {N : ℕ} {I : Fin N → ℕ} (j : Fin N) (i : ∀ k : Fin N, Fin (I k)) :
    tupleInsert j (i j) (fun k ↦ i k.1) = i := by
  ext k; by_cases h : k = j
  · subst h; simp
  · simp [tupleInsert_of_ne j _ _ h]

/-- Equivalence splitting a multi-index `∀ k : Fin N, Fin (I k)` into `(i j, fun k ↦ i k.1)`. -/
def tupleSplitEquiv {N : ℕ} (I : Fin N → ℕ) (j : Fin N) :
    (∀ k : Fin N, Fin (I k)) ≃ Fin (I j) × (∀ k : OtherModes N j, Fin (I k.1)) where
  toFun i := (i j, fun k ↦ i k.1)
  invFun p := tupleInsert j p.1 p.2
  left_inv i := tupleInsert_eta j i
  right_inv p := Prod.ext (tupleInsert_self j p.1 p.2) (funext (tupleInsert_other j p.1 p.2))

/-- Mode-`j` matricization `mat(T, j)` of shape `I j × ∏_{k ≠ j} I k` (Appendix A.10, Eq. 1706). -/
noncomputable def matricize {N : ℕ} {I : Fin N → ℕ} (T : TensorFin I) (j : Fin N) :
    Matrix (Fin (I j)) (Fin (∏ k ∈ Finset.univ.erase j, I k)) ℝ :=
  Matrix.of fun i_j u ↦ T (tupleInsert j i_j ((matricizeColEquiv I j).symm u))

/-- Definitional expansion of `matricize`. -/
theorem matricize_def {N : ℕ} {I : Fin N → ℕ} (T : TensorFin I) (j : Fin N) :
    matricize T j =
      Matrix.of fun i_j u ↦ T (tupleInsert j i_j ((matricizeColEquiv I j).symm u)) := by rfl

/-- Entry of `matricize T j` at `(i_j, matricizeColEquiv I j i_rem)` equals
`T (tupleInsert j i_j i_rem)`. -/
@[simp, grind =]
theorem matricize_colEquiv {N : ℕ} {I : Fin N → ℕ} (T : TensorFin I) (j : Fin N)
    (i_j : Fin (I j)) (i_rem : ∀ k : OtherModes N j, Fin (I k.1)) :
    matricize T j i_j (matricizeColEquiv I j i_rem) = T (tupleInsert j i_j i_rem) := by
  simp [matricize]

/-- Exact Eq. (1706) identity: for every multi-index `i` and column index `u` with
`u.1 = matricizeLinearIdx I j (fun k ↦ i k.1)`, `matricize T j (i j) u = T i`. -/
theorem matricize_apply_of_linearIdx {N : ℕ} {I : Fin N → ℕ} (T : TensorFin I) (j : Fin N)
    (i : ∀ k : Fin N, Fin (I k)) {u : Fin (∏ k ∈ Finset.univ.erase j, I k)}
    (hu : u.1 = matricizeLinearIdx I j (fun k ↦ i k.1)) :
    matricize T j (i j) u = T i := by
  rw [Fin.ext (hu.trans (matricizeColEquiv_val I j _).symm), matricize_colEquiv, tupleInsert_eta]

/-- Linearity of mode-`j` matricization under subtraction. -/
theorem matricize_sub {N : ℕ} {I : Fin N → ℕ} (T₁ T₂ : TensorFin I) (j : Fin N) :
    matricize (T₁ - T₂) j = matricize T₁ j - matricize T₂ j := by ext i_j u; simp [matricize]

/-- Leave-one-out Khatri-Rao product `U_{≠ j} = ⨀_{k=N, k ≠ j}^1 U_k` of shape
`(∏_{k ≠ j} I k) × R`, row-indexed via `matricizeColEquiv I j` to match `matricize`. -/
noncomputable def krpLeaveOneOut {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin N) :
    Matrix (Fin (∏ k ∈ Finset.univ.erase j, I k)) (Fin R) ℝ :=
  Matrix.of fun u r ↦ ∏ k : OtherModes N j, U k.1 ((matricizeColEquiv I j).symm u k) r

/-- Definitional expansion of `krpLeaveOneOut`. -/
theorem krpLeaveOneOut_def {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin N) :
    krpLeaveOneOut U j =
      Matrix.of fun u r ↦
        ∏ k : OtherModes N j, U k.1 ((matricizeColEquiv I j).symm u k) r := by rfl

/-- Entry of `krpLeaveOneOut U j` at row `matricizeColEquiv I j i_rem` and column `r`. -/
@[simp, grind =]
theorem krpLeaveOneOut_colEquiv {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin N)
    (i_rem : ∀ k : OtherModes N j, Fin (I k.1)) (r : Fin R) :
    krpLeaveOneOut U j (matricizeColEquiv I j i_rem) r =
      ∏ k : OtherModes N j, U k.1 (i_rem k) r := by simp [krpLeaveOneOut]

/-- Updating factor matrix `j` leaves `krpLeaveOneOut U j` unchanged. -/
@[simp]
theorem krpLeaveOneOut_update_self {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin N)
    (X : Matrix (Fin (I j)) (Fin R) ℝ) :
    krpLeaveOneOut (Function.update U j X) j = krpLeaveOneOut U j := by
  ext u r; obtain ⟨i_rem, rfl⟩ := (matricizeColEquiv I j).surjective u
  simp only [krpLeaveOneOut_colEquiv]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [Function.update_of_ne k.2]

/-- Gram identity for `krpLeaveOneOut`:
`(krpLeaveOneOut U j)ᵀ * krpLeaveOneOut U j = ⊛_{k ≠ j} (U_kᵀ * U_k)`. -/
theorem transpose_krpLeaveOneOut_mul_self {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin N) :
    (krpLeaveOneOut U j)ᵀ * krpLeaveOneOut U j =
      Matrix.of fun r₁ r₂ ↦ ∏ k ∈ Finset.univ.erase j, ((U k)ᵀ * U k) r₁ r₂ := by
  ext r₁ r₂
  rw [Matrix.mul_apply, Matrix.of_apply, ← (matricizeColEquiv I j).sum_comp]
  simp only [Matrix.transpose_apply, krpLeaveOneOut_colEquiv, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun (k : OtherModes N j) s ↦ U k.1 s r₁ * U k.1 s r₂]
  exact (Finset.prod_subtype (Finset.univ.erase j) (fun k ↦ by simp [Finset.mem_erase])
    fun k ↦ ((U k)ᵀ * U k) r₁ r₂).symm

/-- Subfamily of factor matrices selected by an injection `e : Fin M ↪ Fin N`. -/
def subfamilyFactors {M N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (e : Fin M ↪ Fin N) :
    ∀ m : Fin M, Matrix (Fin (I (e m))) (Fin R) ℝ := fun m ↦ U (e m)

/-- Definitional expansion of `subfamilyFactors`. -/
theorem subfamilyFactors_def {M N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (e : Fin M ↪ Fin N) :
    subfamilyFactors U e = fun m ↦ U (e m) := by rfl

/-- Evaluation of `subfamilyFactors`. -/
@[simp, grind =]
theorem subfamilyFactors_apply {M N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (e : Fin M ↪ Fin N) (m : Fin M) :
    subfamilyFactors U e m = U (e m) := by rfl

/-- Equivalence between `Fin (N - 1)` and `OtherModes N j` preserving mode order. -/
def otherModesEquiv {N : ℕ} (j : Fin N) : Fin (N - 1) ≃ OtherModes N j where
  toFun m :=
    if h : m.1 < j.1 then
      ⟨⟨m.1, by omega⟩, fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega⟩
    else
      ⟨⟨m.1 + 1, by omega⟩, fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega⟩
  invFun k :=
    if h : k.1.1 < j.1 then ⟨k.1.1, by omega⟩
    else ⟨k.1.1 - 1, by have : k.1.1 ≠ j.1 := fun heq ↦ k.2 (Fin.ext heq); omega⟩
  left_inv m := by
    by_cases h : m.1 < j.1
    · simp [h]
    · have hnot : ¬ m.1 + 1 < j.1 := by omega
      ext; simp [h, hnot]
  right_inv k := by
    by_cases h : k.1.1 < j.1
    · ext; simp [h]
    · have hne : k.1.1 ≠ j.1 := fun heq ↦ k.2 (Fin.ext heq)
      have hnot : ¬ k.1.1 - 1 < j.1 := by omega
      exact Subtype.ext (Fin.ext (by simp [h, hnot]; omega))

/-- Order-preserving embedding `Fin (N - 1) ↪ Fin N` enumerating all modes except `j`. -/
def otherModesEmbedding {N : ℕ} (j : Fin N) : Fin (N - 1) ↪ Fin N where
  toFun m := (otherModesEquiv j m).1
  inj' _ _ h := (otherModesEquiv j).injective (Subtype.ext h)

/-- Row-index equivalence between the `(N - 1)`-mode Khatri-Rao product on
`subfamilyFactors U (otherModesEmbedding j)` and `krpLeaveOneOut U j`. -/
noncomputable def leaveOneOutRowEquiv {N : ℕ} (I : Fin N → ℕ) (j : Fin N) :
    (∀ m : Fin (N - 1), Fin (I (otherModesEmbedding j m))) ≃
      Fin (∏ k ∈ Finset.univ.erase j, I k) :=
  (Equiv.piCongrLeft' (fun k : OtherModes N j ↦ Fin (I k.1)) (otherModesEquiv j).symm).symm.trans
    (matricizeColEquiv I j)

/-- Reindexing the rows of `krpFin (subfamilyFactors U (otherModesEmbedding j))` along
`leaveOneOutRowEquiv I j` yields `krpLeaveOneOut U j`. -/
theorem krpLeaveOneOut_eq_reindex_krpFin {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin N) :
    Matrix.reindex (leaveOneOutRowEquiv I j) (Equiv.refl (Fin R))
        (krpFin (subfamilyFactors U (otherModesEmbedding j))) =
      krpLeaveOneOut U j := by
  ext u r; obtain ⟨idx, rfl⟩ := (leaveOneOutRowEquiv I j).surjective u
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.refl_symm, Equiv.refl_apply, krpFin_apply]
  let e := Equiv.piCongrLeft' (fun k : OtherModes N j ↦ Fin (I k.1)) (otherModesEquiv j).symm
  change (∏ m : Fin (N - 1), U (otherModesEquiv j m).1 (idx m) r) =
    krpLeaveOneOut U j (matricizeColEquiv I j (e.symm idx)) r
  rw [krpLeaveOneOut_colEquiv, ← (otherModesEquiv j).prod_comp]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  have hm : (e.symm idx) (otherModesEquiv j m) = idx m := congrFun (e.apply_symm_apply idx) m
  rw [hm]

/-- Gram matrix invariance `(Matrix.reindex e (Equiv.refl n) A)ᵀ * (...) = Aᵀ * A` under any row
permutation `e : m₁ ≃ m₂`. -/
theorem transpose_reindex_rows_mul_self {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    (e : m₁ ≃ m₂) (A : Matrix m₁ n ℝ) :
    (Matrix.reindex e (Equiv.refl n) A)ᵀ * Matrix.reindex e (Equiv.refl n) A = Aᵀ * A := by
  ext r₁ r₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
  exact e.symm.sum_comp fun i ↦ A i r₁ * A i r₂

/-- Row-permutation invariance of statistical leverage scores:
`rowLeverageScore (Matrix.reindex e (Equiv.refl n) A) (e i) = rowLeverageScore A i`. -/
theorem rowLeverageScore_reindex {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    (e : m₁ ≃ m₂) (A : Matrix m₁ n ℝ) (i : m₁) :
    rowLeverageScore (Matrix.reindex e (Equiv.refl n) A) (e i) = rowLeverageScore A i := by
  have hrow : Matrix.reindex e (Equiv.refl n) A (e i) = A i := by ext r; simp
  rw [rowLeverageScore_def, rowLeverageScore_def, transpose_reindex_rows_mul_self, hrow]

/-- Row-permutation invariance of matrix rank:
`(Matrix.reindex e (Equiv.refl n) A).rank = A.rank`. -/
theorem rank_reindex_rows {m₁ m₂ n : Type*} [Finite m₁] [Finite m₂] [Fintype n]
    (e : m₁ ≃ m₂) (A : Matrix m₁ n ℝ) :
    (Matrix.reindex e (Equiv.refl n) A).rank = A.rank := by
  cases nonempty_fintype m₁; cases nonempty_fintype m₂
  refine Nat.cast_injective (R := ℝ) ?_
  rw [← sum_rowLeverageScore_eq_rank, ← sum_rowLeverageScore_eq_rank, ← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ rowLeverageScore_reindex e A i

/-- Nonzero preservation under row permutation `Matrix.reindex e (Equiv.refl n)`. -/
theorem reindex_rows_ne_zero_iff {m₁ m₂ n : Type*} (e : m₁ ≃ m₂) (A : Matrix m₁ n ℝ) :
    Matrix.reindex e (Equiv.refl n) A ≠ 0 ↔ A ≠ 0 :=
  not_congr ⟨fun h ↦ by ext i r; simpa using congrFun (congrFun h (e i)) r,
    fun h ↦ by simp [h]⟩

/-- Pushing forward `rowLeveragePMF hA` along a row equivalence `e : m₁ ≃ m₂` gives the
leverage-score PMF of `Matrix.reindex e (Equiv.refl n) A`. -/
theorem map_rowLeveragePMF_reindex {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    (e : m₁ ≃ m₂) {A : Matrix m₁ n ℝ} (hA : A ≠ 0) :
    (rowLeveragePMF hA).map e =
      rowLeveragePMF ((reindex_rows_ne_zero_iff e A).mpr hA) := by
  classical
  ext u
  rw [PMF.map_apply, tsum_eq_single (e.symm u) fun i hi ↦
    ite_eq_right_iff.mpr fun h ↦ False.elim (hi (by rw [h, e.symm_apply_apply]))]
  simp only [e.apply_symm_apply, ↓reduceIte, rowLeveragePMF_apply, rank_reindex_rows]
  have hlev := rowLeverageScore_reindex e A (e.symm u)
  rw [e.apply_symm_apply] at hlev; rw [hlev]

/-- Leverage scores of `krpLeaveOneOut U j` agree with those of the `(N - 1)`-mode `krpFin` on
`subfamilyFactors U (otherModesEmbedding j)` under `leaveOneOutRowEquiv I j`. -/
theorem rowLeverageScore_krpLeaveOneOut {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin N)
    (idx : ∀ m : Fin (N - 1), Fin (I (otherModesEmbedding j m))) :
    rowLeverageScore (krpLeaveOneOut U j) (leaveOneOutRowEquiv I j idx) =
      rowLeverageScore (krpFin (subfamilyFactors U (otherModesEmbedding j))) idx := by
  rw [← krpLeaveOneOut_eq_reindex_krpFin U j, rowLeverageScore_reindex]

/-- Nonzero equivalence between `krpLeaveOneOut U j` and
`krpFin (subfamilyFactors U (otherModesEmbedding j))`. -/
theorem krpLeaveOneOut_ne_zero_iff {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin N) :
    krpLeaveOneOut U j ≠ 0 ↔ krpFin (subfamilyFactors U (otherModesEmbedding j)) ≠ 0 := by
  rw [← krpLeaveOneOut_eq_reindex_krpFin U j, reindex_rows_ne_zero_iff]

/-- Mapping `rowLeveragePMF` of the `(N - 1)`-mode `krpFin` on
`subfamilyFactors U (otherModesEmbedding j)` through `leaveOneOutRowEquiv I j` yields
`rowLeveragePMF` of `krpLeaveOneOut U j`. -/
theorem map_leaveOneOutRowEquiv_rowLeveragePMF {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin N)
    (hU : krpLeaveOneOut U j ≠ 0) :
    (rowLeveragePMF ((krpLeaveOneOut_ne_zero_iff U j).mp hU)).map (leaveOneOutRowEquiv I j) =
      rowLeveragePMF hU := by
  have hmap := map_rowLeveragePMF_reindex (leaveOneOutRowEquiv I j)
    ((krpLeaveOneOut_ne_zero_iff U j).mp hU)
  ext u; rw [hmap]; simp only [rowLeveragePMF_apply, krpLeaveOneOut_eq_reindex_krpFin]

end MatricizationAndLeaveOneOut

/-! ### 3. CP-matricization identities, column renormalization, exact CP-ALS, and sketched ALS -/

section CPALSAndSketching

open scoped Matrix.Norms.Frobenius

/-- **CP mode-`j` matricization identity**:
`(matricize (cpTensor σ U) j)ᵀ = krpLeaveOneOut U j * Matrix.diagonal σ * (U j)ᵀ`. -/
theorem matricize_cpTensor_transpose {N R : ℕ} {I : Fin N → ℕ} (σ : Fin R → ℝ)
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin N) :
    (matricize (cpTensor σ U) j)ᵀ =
      krpLeaveOneOut U j * Matrix.diagonal σ * (U j)ᵀ := by
  ext u i_j; obtain ⟨i_rem, rfl⟩ := (matricizeColEquiv I j).surjective u
  rw [Matrix.transpose_apply, matricize_colEquiv, cpTensor_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, krpLeaveOneOut_colEquiv,
    ← Finset.mul_prod_erase Finset.univ
      (fun k ↦ U k (tupleInsert j i_j i_rem k) r) (Finset.mem_univ j), tupleInsert_self]
  have herase : (∏ k ∈ Finset.univ.erase j, U k (tupleInsert j i_j i_rem k) r) =
      ∏ k : OtherModes N j, U k.1 (i_rem k) r := by
    rw [Finset.prod_subtype (p := (· ≠ j)) (Finset.univ.erase j)
      (fun k ↦ by simp [Finset.mem_erase]) (fun k ↦ U k (tupleInsert j i_j i_rem k) r)]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [tupleInsert_other]
  rw [herase]; ring

/-- **Unit-weight CP mode-`j` matricization identity**:
`(matricize (cpTensor 1 U) j)ᵀ = krpLeaveOneOut U j * (U j)ᵀ`. -/
theorem matricize_cpTensor_one_transpose {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin N) :
    (matricize (cpTensor 1 U) j)ᵀ = krpLeaveOneOut U j * (U j)ᵀ := by
  have hdiag : Matrix.diagonal (1 : Fin R → ℝ) = 1 := Matrix.diagonal_one
  rw [matricize_cpTensor_transpose, hdiag, Matrix.mul_one]

/-- Mode-`j` matricization preserves the Frobenius norm:
`‖matricize T j‖_F = tensorFrobeniusNorm T`. -/
theorem frobenius_norm_matricize {N : ℕ} {I : Fin N → ℕ} (T : TensorFin I) (j : Fin N) :
    ‖matricize T j‖ = tensorFrobeniusNorm T := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, tensorFrobeniusNorm_def,
    tensorFrobeniusNormSq_def]
  congr 1; simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hsum : (∑ i_j : Fin (I j), ∑ u : Fin (∏ k ∈ Finset.univ.erase j, I k),
      matricize T j i_j u ^ 2) =
      ∑ i_j : Fin (I j), ∑ i_rem : ∀ k : OtherModes N j, Fin (I k.1),
        T (tupleInsert j i_j i_rem) ^ 2 :=
    Finset.sum_congr rfl fun i_j _ ↦ by
      rw [← (matricizeColEquiv I j).sum_comp]
      exact Finset.sum_congr rfl fun i_rem _ ↦ by rw [matricize_colEquiv]
  rw [hsum, ← Fintype.sum_prod_type', ← (tupleSplitEquiv I j).symm.sum_comp]; rfl

/-- Transposed mode-`j` matricization preserves the Frobenius norm:
`‖(matricize T j)ᵀ‖_F = tensorFrobeniusNorm T`. -/
theorem frobenius_norm_matricize_transpose {N : ℕ} {I : Fin N → ℕ} (T : TensorFin I) (j : Fin N) :
    ‖(matricize T j)ᵀ‖ = tensorFrobeniusNorm T := by
  rw [Matrix.frobenius_norm_transpose, frobenius_norm_matricize]

/-- **CP-ALS mode-`j` Frobenius residual isometry** (Section 3.3, Eq. 766):
`‖krpLeaveOneOut U j * Xᵀ - (matricize T j)ᵀ‖_F = ‖cpTensor 1 (Function.update U j X) - T‖_F`. -/
theorem frobenius_krpLeaveOneOut_eq_tensorFrobeniusNorm {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (T : TensorFin I) (j : Fin N)
    (X : Matrix (Fin (I j)) (Fin R) ℝ) :
    ‖krpLeaveOneOut U j * Xᵀ - (matricize T j)ᵀ‖ =
      tensorFrobeniusNorm (cpTensor 1 (Function.update U j X) - T) := by
  have hprod : krpLeaveOneOut U j * Xᵀ = (matricize (cpTensor 1 (Function.update U j X)) j)ᵀ := by
    rw [matricize_cpTensor_one_transpose, krpLeaveOneOut_update_self, Function.update_self]
  rw [hprod, ← Matrix.transpose_sub, ← matricize_sub, frobenius_norm_matricize_transpose]

/-- Euclidean column norms `σ[r] = √(∑ i, X[i, r]²)` computed on line 7 of Algorithm 6
(`CP-ALS`). -/
noncomputable def alsColNorms {I_j R : ℕ} (X : Matrix (Fin I_j) (Fin R) ℝ) (r : Fin R) : ℝ :=
  Real.sqrt (∑ i : Fin I_j, (X i r) ^ 2)

/-- Definitional expansion of `alsColNorms`. -/
theorem alsColNorms_def {I_j R : ℕ} (X : Matrix (Fin I_j) (Fin R) ℝ) (r : Fin R) :
    alsColNorms X r = Real.sqrt (∑ i : Fin I_j, (X i r) ^ 2) := by rfl

/-- Nonnegativity `0 ≤ alsColNorms X r` of the CP-ALS column norm vector. -/
theorem alsColNorms_nonneg {I_j R : ℕ} (X : Matrix (Fin I_j) (Fin R) ℝ) (r : Fin R) :
    0 ≤ alsColNorms X r := Real.sqrt_nonneg _

/-- Squaring `alsColNorms X r` yields `∑ i, (X i r)²`. -/
theorem sq_alsColNorms {I_j R : ℕ} (X : Matrix (Fin I_j) (Fin R) ℝ) (r : Fin R) :
    alsColNorms X r ^ 2 = ∑ i : Fin I_j, (X i r) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Positivity characterization `0 < alsColNorms X r ↔ ∃ i, X i r ≠ 0`. -/
theorem alsColNorms_pos_iff {I_j R : ℕ} (X : Matrix (Fin I_j) (Fin R) ℝ) (r : Fin R) :
    0 < alsColNorms X r ↔ ∃ i : Fin I_j, X i r ≠ 0 := by
  rw [alsColNorms_def, Real.sqrt_pos, Finset.sum_pos_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [sq_pos_iff]

/-- Column-renormalized factor matrix `X[i, r] / ‖X[:, r]‖₂` computed on line 8 of Algorithm 6
(`CP-ALS`). -/
noncomputable def alsRenormalizeMatrix {I_j R : ℕ} (X : Matrix (Fin I_j) (Fin R) ℝ) :
    Matrix (Fin I_j) (Fin R) ℝ :=
  Matrix.of fun i r ↦ X i r / alsColNorms X r

/-- Definitional expansion of `alsRenormalizeMatrix`. -/
theorem alsRenormalizeMatrix_def {I_j R : ℕ} (X : Matrix (Fin I_j) (Fin R) ℝ) :
    alsRenormalizeMatrix X = Matrix.of fun i r ↦ X i r / alsColNorms X r := by rfl

/-- Entrywise evaluation of `alsRenormalizeMatrix`. -/
@[simp, grind =]
theorem alsRenormalizeMatrix_apply {I_j R : ℕ} (X : Matrix (Fin I_j) (Fin R) ℝ)
    (i : Fin I_j) (r : Fin R) : alsRenormalizeMatrix X i r = X i r / alsColNorms X r := by rfl

/-- Every nonzero column (`0 < alsColNorms X r`) of `alsRenormalizeMatrix X` has unit squared
Euclidean norm `∑ i, (alsRenormalizeMatrix X i r)² = 1`. -/
theorem sum_sq_alsRenormalizeMatrix {I_j R : ℕ} {X : Matrix (Fin I_j) (Fin R) ℝ} {r : Fin R}
    (hr : 0 < alsColNorms X r) : ∑ i : Fin I_j, (alsRenormalizeMatrix X i r) ^ 2 = 1 := by
  simp_rw [alsRenormalizeMatrix_apply, div_pow, ← Finset.sum_div, ← sq_alsColNorms]
  exact div_self (pow_ne_zero 2 hr.ne')

/-- Multiplying `alsRenormalizeMatrix X` on the right by `Matrix.diagonal (alsColNorms X)`
recovers `X` (even when some columns vanish). -/
theorem alsRenormalizeMatrix_mul_diagonal {I_j R : ℕ} (X : Matrix (Fin I_j) (Fin R) ℝ) :
    alsRenormalizeMatrix X * Matrix.diagonal (alsColNorms X) = X := by
  ext i r; rw [Matrix.mul_diagonal, alsRenormalizeMatrix_apply]
  by_cases h0 : alsColNorms X r = 0
  · have hsum : ∑ a : Fin I_j, (X a r) ^ 2 = 0 := by
      rw [← sq_alsColNorms, h0, zero_pow two_ne_zero]
    have hX0 : X i r = 0 :=
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        hsum i (Finset.mem_univ i))
    rw [h0, hX0, mul_zero]
  · exact div_mul_cancel₀ (X i r) h0

/-- **Algorithm 6 column renormalization invariance**: storing `σ := alsColNorms X` and replacing
`X` by `alsRenormalizeMatrix X` preserves the represented CP tensor
`cpTensor (alsColNorms X) (Function.update U j (alsRenormalizeMatrix X)) =
cpTensor 1 (Function.update U j X)`. -/
theorem cpTensor_alsRenormalizeMatrix {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin N)
    (X : Matrix (Fin (I j)) (Fin R) ℝ) :
    cpTensor (alsColNorms X) (Function.update U j (alsRenormalizeMatrix X)) =
      cpTensor 1 (Function.update U j X) := by
  rw [← cpTensor_one_update_mul_diagonal (alsColNorms X)
    (Function.update U j (alsRenormalizeMatrix X)) j,
    Function.update_self, Function.update_idem, alsRenormalizeMatrix_mul_diagonal]

/-- Combined Algorithm 6 lines 7–8 renormalization guarantee: when every column `r` of `X` is
nonzero (`0 < alsColNorms X r`), every column of `alsRenormalizeMatrix X` has unit Euclidean norm
and `cpTensor` is preserved. -/
theorem alsRenormalizeMatrix_unit_cols_and_cpTensor {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin N)
    {X : Matrix (Fin (I j)) (Fin R) ℝ} (hcol : ∀ r : Fin R, 0 < alsColNorms X r) :
    (∀ r : Fin R, ∑ i : Fin (I j), (alsRenormalizeMatrix X i r) ^ 2 = 1) ∧
      cpTensor (alsColNorms X) (Function.update U j (alsRenormalizeMatrix X)) =
        cpTensor 1 (Function.update U j X) :=
  ⟨fun r ↦ sum_sq_alsRenormalizeMatrix (hcol r), cpTensor_alsRenormalizeMatrix U j X⟩

/-- Exact mode-`j` CP-ALS factor update `X := ((krpLeaveOneOut U j).pinv * (matricize T j)ᵀ)ᵀ`
(Algorithm 6, line 6). -/
noncomputable def cpAlsExactUpdate {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (T : TensorFin I) (j : Fin N) :
    Matrix (Fin (I j)) (Fin R) ℝ :=
  ((krpLeaveOneOut U j).pinv * (matricize T j)ᵀ)ᵀ

/-- Definitional expansion of `cpAlsExactUpdate`. -/
theorem cpAlsExactUpdate_def {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (T : TensorFin I) (j : Fin N) :
    cpAlsExactUpdate U T j = ((krpLeaveOneOut U j).pinv * (matricize T j)ᵀ)ᵀ := by rfl

/-- Equivalence between Frobenius matrix least-squares optimality of `X_optᵀ` for
`(krpLeaveOneOut U j, (matricize T j)ᵀ)` and mode-`j` CP tensor residual optimality of `X_opt`. -/
theorem isMatrixLeastSquaresSol_krpLeaveOneOut_iff {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (T : TensorFin I) (j : Fin N)
    (X_opt : Matrix (Fin (I j)) (Fin R) ℝ) :
    (krpLeaveOneOut U j).IsMatrixLeastSquaresSol (matricize T j)ᵀ X_optᵀ ↔
      ∀ X : Matrix (Fin (I j)) (Fin R) ℝ,
        tensorFrobeniusNorm (cpTensor 1 (Function.update U j X_opt) - T) ≤
          tensorFrobeniusNorm (cpTensor 1 (Function.update U j X) - T) := by
  rw [Matrix.isMatrixLeastSquaresSol_iff]
  refine ⟨fun h X ↦ by simpa only [frobenius_krpLeaveOneOut_eq_tensorFrobeniusNorm] using h Xᵀ,
    fun h M ↦ ?_⟩
  simpa only [← frobenius_krpLeaveOneOut_eq_tensorFrobeniusNorm, Matrix.transpose_transpose]
    using h Mᵀ

/-- `(cpAlsExactUpdate U T j)ᵀ` solves the Frobenius matrix least-squares problem
`min_Y ‖krpLeaveOneOut U j * Y - (matricize T j)ᵀ‖_F`. -/
theorem isMatrixLeastSquaresSol_cpAlsExactUpdate {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (T : TensorFin I) (j : Fin N) :
    (krpLeaveOneOut U j).IsMatrixLeastSquaresSol (matricize T j)ᵀ
      (cpAlsExactUpdate U T j)ᵀ := by
  rw [cpAlsExactUpdate_def, Matrix.transpose_transpose]
  exact Matrix.isMatrixLeastSquaresSol_pinv_mul _ _

/-- **Exact CP-ALS mode-`j` optimality**: `cpAlsExactUpdate U T j` globally minimizes
`tensorFrobeniusNorm (cpTensor 1 (Function.update U j X) - T)` over all
`X : Matrix (Fin (I j)) (Fin R) ℝ`. -/
theorem tensorFrobeniusNorm_cpAlsExactUpdate_le {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (T : TensorFin I) (j : Fin N)
    (X : Matrix (Fin (I j)) (Fin R) ℝ) :
    tensorFrobeniusNorm (cpTensor 1 (Function.update U j (cpAlsExactUpdate U T j)) - T) ≤
      tensorFrobeniusNorm (cpTensor 1 (Function.update U j X) - T) :=
  (isMatrixLeastSquaresSol_krpLeaveOneOut_iff U T j (cpAlsExactUpdate U T j)).mp
    (isMatrixLeastSquaresSol_cpAlsExactUpdate U T j) X

/-- Specializing `tensorFrobeniusNorm_cpAlsExactUpdate_le` to `X := U j`: an exact CP-ALS mode-`j`
update never increases `tensorFrobeniusNorm (cpTensor 1 U - T)`. -/
theorem tensorFrobeniusNorm_cpAlsExactUpdate_le_self {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (T : TensorFin I) (j : Fin N) :
    tensorFrobeniusNorm (cpTensor 1 (Function.update U j (cpAlsExactUpdate U T j)) - T) ≤
      tensorFrobeniusNorm (cpTensor 1 U - T) := by
  simpa only [Function.update_eq_self] using tensorFrobeniusNorm_cpAlsExactUpdate_le U T j (U j)

/-- **Full Algorithm 6 mode-`j` step monotonicity (lines 6–8)**: starting from any CP state
`(σ, U)`, solving line 6 via `X_star := cpAlsExactUpdate U T j` and renormalizing via lines 7–8
never increases the tensor approximation error `tensorFrobeniusNorm (cpTensor σ U - T)`. -/
theorem tensorFrobeniusNorm_cpAlsStep_le {N R : ℕ} {I : Fin N → ℕ} (σ : Fin R → ℝ)
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (T : TensorFin I) (j : Fin N) :
    let X_star := cpAlsExactUpdate U T j
    tensorFrobeniusNorm
        (cpTensor (alsColNorms X_star) (Function.update U j (alsRenormalizeMatrix X_star)) - T) ≤
      tensorFrobeniusNorm (cpTensor σ U - T) := by
  intro X_star
  rw [cpTensor_alsRenormalizeMatrix U j X_star, ← cpTensor_one_update_mul_diagonal σ U j]
  exact tensorFrobeniusNorm_cpAlsExactUpdate_le U T j (U j * Matrix.diagonal σ)

/-- **Sketched mode-`j` CP-ALS subproblem guarantee** (Section 3.3 & Appendix A.10, combining
Theorem 2.1 with CP mode-`j` matricization): for nonzero `krpLeaveOneOut U j`, `ε, δ ∈ (0, 1)`,
and `36 * R * max (Real.log (R / δ)) (1 / (ε * δ)) ≤ J`, with probability at least `1 - δ` under
`J` i.i.d. draws from `rowLeveragePMF hU`, any sketched least-squares minimizer `X_hat` of
`‖S * krpLeaveOneOut U j * X_hatᵀ - S * (matricize T j)ᵀ‖_F` achieves `(1 + ε)`-optimal mode-`j`
CP tensor residual across all `X : Matrix (Fin (I j)) (Fin R) ℝ`. -/
theorem sketched_cpAls_mode_guarantee {N R : ℕ} {I : Fin N → ℕ}
    {U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ} {j : Fin N}
    (hU : krpLeaveOneOut U j ≠ 0) (T : TensorFin I)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) {J : ℕ}
    (hJ : 36 * (R : ℝ) * max (Real.log ((R : ℝ) / δ)) (1 / (ε * δ)) ≤ J) :
    let q : Fin (∏ k ∈ Finset.univ.erase j, I k) → ℝ := fun u ↦ (rowLeveragePMF hU u).toReal
    1 - δ ≤ (Measure.pi fun _ : Fin J ↦ (rowLeveragePMF hU).toMeasure).real
      {x : Fin J → Fin (∏ k ∈ Finset.univ.erase j, I k) |
        ∀ X_hat : Matrix (Fin (I j)) (Fin R) ℝ,
          (leverageSamplingMatrix q x * krpLeaveOneOut U j).IsMatrixLeastSquaresSol
            (leverageSamplingMatrix q x * (matricize T j)ᵀ) X_hatᵀ →
          ∀ X : Matrix (Fin (I j)) (Fin R) ℝ,
            tensorFrobeniusNorm (cpTensor 1 (Function.update U j X_hat) - T) ≤
              (1 + ε) * tensorFrobeniusNorm (cpTensor 1 (Function.update U j X) - T)} := by
  intro q
  have hJ' : 36 * (Fintype.card (Fin R) : ℝ) *
      max (Real.log ((Fintype.card (Fin R) : ℝ) / δ)) (1 / (ε * δ)) ≤ J := by
    simpa only [Fintype.card_fin] using hJ
  have hls := leverage_score_least_squares_guarantee hU (matricize T j)ᵀ hε0 hε1 hδ0 hδ1 hJ'
  have hset :
      {x : Fin J → Fin (∏ k ∈ Finset.univ.erase j, I k) |
        ∀ M_hat : Matrix (Fin R) (Fin (I j)) ℝ,
          (leverageSamplingMatrix q x * krpLeaveOneOut U j).IsMatrixLeastSquaresSol
            (leverageSamplingMatrix q x * (matricize T j)ᵀ) M_hat →
          ∀ M : Matrix (Fin R) (Fin (I j)) ℝ,
            ‖krpLeaveOneOut U j * M_hat - (matricize T j)ᵀ‖ ≤
              (1 + ε) * ‖krpLeaveOneOut U j * M - (matricize T j)ᵀ‖} =
      {x : Fin J → Fin (∏ k ∈ Finset.univ.erase j, I k) |
        ∀ X_hat : Matrix (Fin (I j)) (Fin R) ℝ,
          (leverageSamplingMatrix q x * krpLeaveOneOut U j).IsMatrixLeastSquaresSol
            (leverageSamplingMatrix q x * (matricize T j)ᵀ) X_hatᵀ →
          ∀ X : Matrix (Fin (I j)) (Fin R) ℝ,
            tensorFrobeniusNorm (cpTensor 1 (Function.update U j X_hat) - T) ≤
              (1 + ε) * tensorFrobeniusNorm (cpTensor 1 (Function.update U j X) - T)} := by
    ext x; refine ⟨fun hx X_hat hX_hat X ↦ ?_, fun hx M_hat hM_hat M ↦ ?_⟩
    · simpa only [frobenius_krpLeaveOneOut_eq_tensorFrobeniusNorm] using hx X_hatᵀ hX_hat Xᵀ
    · have hbound := hx M_hatᵀ (by simpa only [Matrix.transpose_transpose] using hM_hat) Mᵀ
      simpa only [← frobenius_krpLeaveOneOut_eq_tensorFrobeniusNorm, Matrix.transpose_transpose]
        using hbound
  rwa [← hset]

end CPALSAndSketching

/-! ### 4. Concrete non-degenerate `2 × 2 × 2` rank-2 tensor witness -/

section ConcreteTensorWitness

open scoped Matrix.Norms.Frobenius

private lemma sum_otherModes_three_one (f : OtherModes 3 1 → ℕ) :
    (∑ k : OtherModes 3 1, f k) = f ⟨0, by decide⟩ + f ⟨2, by decide⟩ := by
  have huniv : (Finset.univ : Finset (OtherModes 3 1)) = {⟨0, by decide⟩, ⟨2, by decide⟩} := by
    decide
  rw [huniv]; simp

private lemma filt_zero_otherModes_three_one :
    Finset.univ.filter (fun m : OtherModes 3 1 ↦ m.1 < (0 : Fin 3)) = ∅ := by decide

private lemma filt_two_otherModes_three_one :
    Finset.univ.filter (fun m : OtherModes 3 1 ↦ m.1 < (2 : Fin 3)) = {⟨0, by decide⟩} := by
  decide

/-- Non-degenerate 3-mode `2 × 2 × 2` rank-2 CP tensor witness (`N = 3`, `I = ![2, 2, 2]`, `R = 2`)
verifying Eq. (1706) mixed-radix column ordering on mode `j = 1` (`(1, 0) ↦ 1` vs `(0, 1) ↦ 2`),
transposed CP matricization, Frobenius residual isometry, exact rational column renormalization
(`alsColNorms U₀ = ![5, 13]`), and non-vacuity of `sketched_cpAls_mode_guarantee`. -/
theorem tensorCP_three_mode_witness :
    let I : Fin 3 → ℕ := ![2, 2, 2]
    let U : ∀ k : Fin 3, Matrix (Fin (I k)) (Fin 2) ℝ :=
      Fin.cons (Matrix.of ![![3, 5], ![4, 12]])
        (Fin.cons (Matrix.of ![![1, 2], ![2, -1]])
          (Fin.cons (Matrix.of ![![1, 4], ![2, -2]]) fun i ↦ i.elim0))
    let pair : Fin 2 → Fin 2 → (∀ k : OtherModes 3 1, Fin (I k.1)) :=
      fun a b k ↦
        (Fin.cons a (Fin.cons (0 : Fin 2) (Fin.cons b fun i ↦ i.elim0)) :
          ∀ m : Fin 3, Fin (I m)) k.1
    let σ : Fin 2 → ℝ := ![2, 3]
    let T : TensorFin I := cpTensor σ U
    let X : Matrix (Fin (I 1)) (Fin 2) ℝ := Matrix.of ![![2, 1], ![-1, 3]]
    have hU1 : krpLeaveOneOut U 1 ≠ 0 := fun h ↦ by
      have h0 : krpLeaveOneOut U 1 (matricizeColEquiv I 1 (pair 0 0)) 0 = 0 := by rw [h]; rfl
      rw [krpLeaveOneOut_colEquiv] at h0
      have huniv : (Finset.univ : Finset (OtherModes 3 1)) =
          {⟨0, by decide⟩, ⟨2, by decide⟩} := by decide
      rw [huniv, Finset.prod_pair (by decide)] at h0
      have h00 : U 0 (pair 0 0 ⟨0, by decide⟩) 0 = 3 := by
        change (Matrix.of ![![3, 5], ![4, 12]] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 3; norm_num
      have h20 : U 2 (pair 0 0 ⟨2, by decide⟩) 0 = 1 := by
        change (Matrix.of ![![1, 4], ![2, -2]] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1; norm_num
      rw [h00, h20] at h0; norm_num at h0
    let q : Fin (∏ k ∈ Finset.univ.erase 1, I k) → ℝ := fun u ↦ (rowLeveragePMF hU1 u).toReal
    (matricizeLinearIdx I 1 (pair 0 0) = 0 ∧
      matricizeLinearIdx I 1 (pair 1 0) = 1 ∧
      matricizeLinearIdx I 1 (pair 0 1) = 2 ∧
      matricizeLinearIdx I 1 (pair 1 1) = 3) ∧
    ((matricize T 1)ᵀ = krpLeaveOneOut U 1 * Matrix.diagonal σ * (U 1)ᵀ) ∧
    (‖krpLeaveOneOut U 1 * Xᵀ - (matricize T 1)ᵀ‖ =
      tensorFrobeniusNorm (cpTensor 1 (Function.update U 1 X) - T)) ∧
    (alsColNorms (U 0) = ![5, 13] ∧
      (∀ r : Fin 2, ∑ i : Fin (I 0), (alsRenormalizeMatrix (U 0) i r) ^ 2 = 1) ∧
      cpTensor (alsColNorms (U 0)) (Function.update U 0 (alsRenormalizeMatrix (U 0))) =
        cpTensor 1 U) ∧
    ((1 : ℝ) / 2 ≤ (Measure.pi fun _ : Fin 288 ↦ (rowLeveragePMF hU1).toMeasure).real
      {x : Fin 288 → Fin (∏ k ∈ Finset.univ.erase 1, I k) |
        ∀ X_hat : Matrix (Fin (I 1)) (Fin 2) ℝ,
          (leverageSamplingMatrix q x * krpLeaveOneOut U 1).IsMatrixLeastSquaresSol
            (leverageSamplingMatrix q x * (matricize T 1)ᵀ) X_hatᵀ →
          ∀ X' : Matrix (Fin (I 1)) (Fin 2) ℝ,
            tensorFrobeniusNorm (cpTensor 1 (Function.update U 1 X_hat) - T) ≤
              (1 + 1 / 2) * tensorFrobeniusNorm (cpTensor 1 (Function.update U 1 X') - T)}) := by
  intro I U pair σ T X hU1 q
  have hidx (a b : Fin 2) : matricizeLinearIdx I 1 (pair a b) = a.1 + 2 * b.1 := by
    rw [matricizeLinearIdx_def, sum_otherModes_three_one,
      filt_zero_otherModes_three_one, filt_two_otherModes_three_one]
    have h0 : (pair a b ⟨0, by decide⟩).1 = a.1 := rfl
    have h2 : (pair a b ⟨2, by decide⟩).1 = b.1 := rfl
    have hI0 : I 0 = 2 := rfl
    simp only [Finset.prod_empty, mul_one, Finset.prod_singleton, h0, h2, hI0]; ring
  have hcol_norms : alsColNorms (U 0) = ![5, 13] := by
    change alsColNorms (Matrix.of ![![3, 5], ![4, 12]]) = ![5, 13]
    ext r; fin_cases r <;>
      · rw [alsColNorms_def, Fin.sum_univ_two]
        exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have hcol_pos : ∀ r : Fin 2, 0 < alsColNorms (U 0) r := by
    intro r; rw [hcol_norms]; fin_cases r <;> norm_num
  refine ⟨⟨by simpa using hidx 0 0, by simpa using hidx 1 0,
      by simpa using hidx 0 1, by simpa using hidx 1 1⟩,
    matricize_cpTensor_transpose σ U 1,
    frobenius_krpLeaveOneOut_eq_tensorFrobeniusNorm U T 1 X,
    ⟨hcol_norms, fun r ↦ sum_sq_alsRenormalizeMatrix (hcol_pos r),
      by simpa only [Function.update_eq_self] using cpTensor_alsRenormalizeMatrix U 0 (U 0)⟩, ?_⟩
  have hlog : Real.log ((2 : ℝ) / (1 / 2)) ≤ 4 := by
    rw [show ((2 : ℝ) / (1 / 2)) = 4 by norm_num]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hJ : 36 * (2 : ℝ) *
      max (Real.log ((2 : ℝ) / (1 / 2))) (1 / ((1 / 2 : ℝ) * (1 / 2))) ≤ (288 : ℕ) := by
    rw [show (1 / ((1 / 2 : ℝ) * (1 / 2))) = 4 by norm_num, max_eq_right hlog]; norm_num
  simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
    sketched_cpAls_mode_guarantee hU1 T
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hJ

end ConcreteTensorWitness

end Papers.arxiv_2301_12584
