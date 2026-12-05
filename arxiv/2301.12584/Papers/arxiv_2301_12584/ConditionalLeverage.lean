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

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2301_12584.Preliminaries
public import Papers.arxiv_2301_12584.RowSampler

import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
import Mathlib.Tactic.FinCases

/-!
# Conditional Khatri-Rao Leverage Distributions and Two-Stage Spectral Mixture

This module formalizes Section 3, Section 3.2, Appendix A.4, and the
conditional mixture identity of Appendix A.6 (`\eqref{eq:corr_condition}`) from Bharadwaj,
Malik, Murray, Grigori, Buluc, and Demmel (`arXiv:2301.12584`) under standard Lean axioms:

1. **Gram matrices and positive semidefiniteness (`krpFactorGram`, `krpTotalGram`,
   `krpTotalGram_pinv_posSemidef`)**: factor Gram matrices `G_k = U_kᵀ * U_k`,
   total Hadamard Gram matrix `G = ⊛_k G_k = (krpFin U)ᵀ * krpFin U`, and positive
   semidefiniteness of `G⁺`.
2. **History vector and future Gram matrix (`KRPPrefix`, `krpHistory`, `krpFutureGram`)**:
   prefix multi-indices `s_{<k}`, history product `h_{<k}`, and future Gram matrix `G_{>k}` with
   positive semidefiniteness and backward Hadamard recurrence `G_{>k} = G_{k+1} ⊙ G_{>k+1}`.
3. **Conditional leverage score distribution and sequential PMF (`malik2022_conditional_leverage`,
   `krpPrefixPMF`, `krpSequentialPMF`, `krpSequentialPMF_eq_rowLeveragePMF`)**: complete
   derivation of Theorem 3.1 (Appendix A.4 Eqs. `\eqref{eq:malik_deriv_1}`,
   `\eqref{eq:malik_thm_deriv2}`, (1215)–(1244)), positivity of `C`, and equivalence between the
   `N`-step `PMF.bindOnSupport` sequential sampler and `rowLeveragePMF`.
4. **Two-stage spectral mixture (`psdEigenvectorMatrix`, `psdEigenvalues`,
   `psdScaledEigTranspose`, `mixtureMatrix`, `mixtureWeightVec`,
   `mixtureWeightVec_eq_firstStage_rowDist`, `secondStage_conditional_eq_rowDist`,
   `twoStage_bindOnSupport_eq_rowDistPMF`)**: symmetric eigendecomposition `Y = V Λ Vᵀ`,
   first-stage distribution `q_{h, √Λ Vᵀ, Uᵀ U}`, second-stage rank-1 distribution
   `q_{V[:, u] ⊙ h, U, (1)}`, and exact `PMF.bindOnSupport` recovery of `rowDistPMF`.
5. **Non-degenerate concrete witness (`conditional_leverage_rank_two_witness`)**: rank-2 `2 × 2`
   Khatri-Rao product with non-uniform conditional probabilities `17 / 25` and `8 / 25`.

## Main declarations

- `Papers.arxiv_2301_12584.krpFactorGram`, `krpFactorGram_posSemidef`, `krpTotalGram`,
  `krpTotalGram_eq_transpose_krpFin_mul_self`, `krpTotalGram_pinv_posSemidef`.
- `Papers.arxiv_2301_12584.KRPPrefix`, `prefixZero`, `prefixSnoc`, `prefixProj`, `krpHistory`,
  `krpHistory_zero`, `krpHistory_snoc`, `krpFutureGram`, `krpFutureGram_posSemidef`,
  `krpFutureGram_last`, `krpFutureGram_step`.
- `Papers.arxiv_2301_12584.rowLeverageScore_krpFin_eq_genInner`,
  `sum_tail_rowLeverageScore_eq_rowQuadWeight`, `sum_prefix_rowLeverageScore_eq_rowNormConst`,
  `rowNormConst_zero_eq_rank`, `rowNormConst_zero_pos`, `rowNormConst_snoc_eq_rowQuadWeight`,
  `rowNormConst_snoc_pos`, `krpPrefixProb`, `krpCondProb`, `malik2022_conditional_leverage`,
  `krpPrefixPMF`, `krpSequentialPMF`, `krpSequentialPMF_eq_rowLeveragePMF`.
- `Papers.arxiv_2301_12584.psdEigenvectorMatrix`, `psdEigenvalues`, `psdEigenvalues_nonneg`,
  `psd_eq_sum_eigenvalues_vecMulVec`, `psdScaledEigTranspose`,
  `transpose_psdScaledEigTranspose_mul_self`, `mixtureMatrix`, `mixtureWeightVec`,
  `firstStage_rowNormConst_eq`, `mixtureWeightVec_eq_firstStage_rowDist`,
  `secondStage_conditional_eq_rowDist`, `secondStage_tildeH_comm`,
  `secondStage_rowNormConst_pos_of_mem_support`, `twoStage_bindOnSupport_eq_rowDistPMF`.
- `Papers.arxiv_2301_12584.conditional_leverage_rank_two_witness`.

## Source correspondence

- `neurips_2023.tex`, Section 3 (`\eqref{eq:h_leq_k_defn}`, `\eqref{eq:G_geq_k_defn}`, Theorem 3.1
  `\label{thm:malik2022}`, `\eqref{eq:malik_equation}`) & Appendix A.4
  (`\label{appendix:malik_reproof}`, `\eqref{eq:malik_deriv_1}`, `\eqref{eq:malik_thm_deriv2}`).
- `neurips_2023.tex`, Section 3.2 (Eqs. (618)–(632), `\eqref{eq:first_dist}`,
  `\eqref{eq:second_conditional_dist}`) & Appendix A.6 (`\eqref{eq:corr_condition}`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2301_12584

/-! ### 1. Bridge identities and Gram positive semidefiniteness -/

private lemma vecMulVec_self_posSemidef {n : Type*} [Finite n] (v : n → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  let M : Matrix (Fin 1) n ℝ := Matrix.of fun _ ↦ v
  have heq : Matrix.vecMulVec v v = Mᴴ * M := by
    ext i j; simp [M, Matrix.mul_apply, Matrix.vecMulVec_apply]
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self M

private lemma allOnes_eq_vecMulVec {R : ℕ} :
    (Matrix.of 1 : Matrix (Fin R) (Fin R) ℝ) = Matrix.vecMulVec 1 1 := by
  ext i j; simp [Matrix.vecMulVec_apply]

private lemma posSemidef_pinv {n : Type*} [Fintype n] {C : Matrix n n ℝ} (hC : C.PosSemidef) :
    C.pinv.PosSemidef := by
  have hH : C.pinv.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.pinv_conjTranspose, hC.isHermitian.eq]
  have heq : C.pinv = C.pinvᴴ * C * C.pinv := by rw [hH.eq, Matrix.pinv_mul_self_mul_pinv]
  exact heq ▸ hC.conjTranspose_mul_mul_same C.pinv

private lemma finset_prod_hadamard_posSemidef {α : Type*} {R : ℕ} (s : Finset α)
    (M : α → Matrix (Fin R) (Fin R) ℝ) (hM : ∀ a ∈ s, (M a).PosSemidef) :
    (Matrix.of fun r₁ r₂ ↦ ∏ a ∈ s, M a r₁ r₂).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (Matrix.of fun r₁ r₂ : Fin R ↦ ∏ a ∈ (∅ : Finset α), M a r₁ r₂) = Matrix.of 1 := by
      ext r₁ r₂; simp
    exact h0 ▸ allOnes_posSemidef
  | insert a t ha ih =>
    have heq : (Matrix.of fun r₁ r₂ ↦ ∏ b ∈ insert a t, M b r₁ r₂) =
        M a ⊙ Matrix.of fun r₁ r₂ ↦ ∏ b ∈ t, M b r₁ r₂ := by
      ext r₁ r₂; simp [Finset.prod_insert ha]
    exact heq ▸ (hM a (Finset.mem_insert_self a t)).hadamard
      (ih fun b hb ↦ hM b (Finset.mem_insert_of_mem hb))

/-- Factor Gram matrix `G_k = U_kᵀ * U_k ∈ ℝ^{R × R}` of the `k`-th Khatri-Rao factor. -/
def krpFactorGram {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (k : Fin N) : Matrix (Fin R) (Fin R) ℝ :=
  (U k)ᵀ * U k

/-- Definitional expansion of `krpFactorGram`. -/
theorem krpFactorGram_def {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (k : Fin N) :
    krpFactorGram U k = (U k)ᵀ * U k := by rfl

/-- Entrywise inner-product formula for `krpFactorGram`. -/
@[simp, grind =]
theorem krpFactorGram_apply {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (k : Fin N) (r₁ r₂ : Fin R) :
    krpFactorGram U k r₁ r₂ = ∑ s : Fin (I k), U k s r₁ * U k s r₂ := by
  simp [krpFactorGram, Matrix.mul_apply]

/-- Sum-of-outer-products decomposition of `krpFactorGram U k`. -/
theorem krpFactorGram_eq_sum_vecMulVec {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (k : Fin N) :
    krpFactorGram U k = ∑ s : Fin (I k), Matrix.vecMulVec (U k s) (U k s) :=
  transpose_mul_self_eq_sum_vecMulVec (U k)

/-- Each factor Gram matrix `krpFactorGram U k` is positive semidefinite. -/
theorem krpFactorGram_posSemidef {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (k : Fin N) :
    (krpFactorGram U k).PosSemidef := posSemidef_transpose_mul_self (U k)

/-- Total Khatri-Rao Gram matrix `G = ⊛_{k=0}^{N-1} G_k ∈ ℝ^{R × R}`. -/
def krpTotalGram {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) : Matrix (Fin R) (Fin R) ℝ :=
  hadamardFin (krpFactorGram U)

/-- Definitional expansion of `krpTotalGram`. -/
theorem krpTotalGram_def {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) :
    krpTotalGram U = hadamardFin (krpFactorGram U) := by rfl

/-- Entrywise product formula for `krpTotalGram`. -/
@[simp, grind =]
theorem krpTotalGram_apply {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (r₁ r₂ : Fin R) :
    krpTotalGram U r₁ r₂ = ∏ k : Fin N, krpFactorGram U k r₁ r₂ := by
  rw [krpTotalGram_def, hadamardFin_apply]

/-- Identity `G = Aᵀ * A` connecting `krpTotalGram U` to `krpFin U`. -/
theorem krpTotalGram_eq_transpose_krpFin_mul_self {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) :
    krpTotalGram U = (krpFin U)ᵀ * krpFin U := (transpose_krpFin_mul_self U).symm

/-- Positive semidefiniteness of `krpTotalGram U`. -/
theorem krpTotalGram_posSemidef {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) : (krpTotalGram U).PosSemidef := by
  rw [krpTotalGram_eq_transpose_krpFin_mul_self]; exact posSemidef_transpose_mul_self (krpFin U)

/-- Positive semidefiniteness of `(krpTotalGram U).pinv`. -/
theorem krpTotalGram_pinv_posSemidef {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) : (krpTotalGram U).pinv.PosSemidef :=
  posSemidef_pinv (krpTotalGram_posSemidef U)

/-! ### 2. Prefix tuples, history vector `h_{<k}`, and future Gram matrix `G_{>k}` -/

/-- Prefix multi-index tuple `s_{<k}` storing row selections for modes `a < k`. -/
abbrev KRPPrefix {N : ℕ} (I : Fin N → ℕ) (k : ℕ) : Type :=
  ∀ a : {a : Fin N // a.1 < k}, Fin (I a.1)

/-- Empty prefix tuple at step `k = 0`. -/
def prefixZero {N : ℕ} {I : Fin N → ℕ} : KRPPrefix I 0 :=
  fun a ↦ absurd a.2 (Nat.not_lt_zero _)

/-- Appends mode-`k` row selection `s_k` to prefix `s_lt : KRPPrefix I k`. -/
def prefixSnoc {N : ℕ} {I : Fin N → ℕ} {k : ℕ} (hk : k < N)
    (s_lt : KRPPrefix I k) (s_k : Fin (I ⟨k, hk⟩)) : KRPPrefix I (k + 1) :=
  fun a ↦ if hlt : a.1.1 < k then s_lt ⟨a.1, hlt⟩
    else Fin.cast (congrArg I (Fin.ext (by omega : k = a.1.1))) s_k

/-- Evaluating `prefixSnoc` strictly before `k` recovers `s_lt`. -/
@[simp, grind =]
theorem prefixSnoc_lt {N : ℕ} {I : Fin N → ℕ} {k : ℕ} (hk : k < N)
    (s_lt : KRPPrefix I k) (s_k : Fin (I ⟨k, hk⟩)) (a : Fin N) (hlt : a.1 < k) :
    prefixSnoc hk s_lt s_k ⟨a, Nat.lt_succ_of_lt hlt⟩ = s_lt ⟨a, hlt⟩ := by simp [prefixSnoc, hlt]

/-- Evaluating `prefixSnoc` at mode `k` recovers `s_k`. -/
@[simp, grind =]
theorem prefixSnoc_self {N : ℕ} {I : Fin N → ℕ} {k : ℕ} (hk : k < N)
    (s_lt : KRPPrefix I k) (s_k : Fin (I ⟨k, hk⟩)) :
    prefixSnoc hk s_lt s_k ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩ = s_k := by simp [prefixSnoc]

/-- Projects a full Khatri-Rao multi-index `s` onto its length-`k` prefix `s_{<k}`. -/
def prefixProj {N : ℕ} {I : Fin N → ℕ} (k : ℕ) (s : ∀ a : Fin N, Fin (I a)) : KRPPrefix I k :=
  fun a ↦ s a.1

/-- Definitional expansion of `prefixProj`. -/
theorem prefixProj_def {N : ℕ} {I : Fin N → ℕ} (k : ℕ) (s : ∀ a : Fin N, Fin (I a)) :
    prefixProj k s = fun a : {a : Fin N // a.1 < k} ↦ s a.1 := by rfl

/-- Coordinate evaluation of `prefixProj`. -/
@[simp, grind =]
theorem prefixProj_apply {N : ℕ} {I : Fin N → ℕ} (k : ℕ) (s : ∀ a : Fin N, Fin (I a))
    (a : {a : Fin N // a.1 < k}) : prefixProj k s a = s a.1 := by rfl

/-- Every full multi-index projects to `prefixZero` at `k = 0`. -/
@[simp]
theorem prefixProj_zero {N : ℕ} {I : Fin N → ℕ} (s : ∀ a : Fin N, Fin (I a)) :
    prefixProj 0 s = prefixZero := by ext a; exact absurd a.2 (Nat.not_lt_zero _)

/-- Any `s_lt : KRPPrefix I 0` equals `prefixZero`. -/
theorem eq_prefixZero {N : ℕ} {I : Fin N → ℕ} (s_lt : KRPPrefix I 0) : s_lt = prefixZero := by
  ext a; exact absurd a.2 (Nat.not_lt_zero _)

/-- Projecting to length `k + 1` appends `s ⟨k, hk⟩` to `prefixProj k s`. -/
theorem prefixProj_succ {N : ℕ} {I : Fin N → ℕ} {k : ℕ} (hk : k < N)
    (s : ∀ a : Fin N, Fin (I a)) :
    prefixProj (k + 1) s = prefixSnoc hk (prefixProj k s) (s ⟨k, hk⟩) := by
  ext ⟨a, ha⟩
  by_cases hlt : a.1 < k
  · simp [prefixSnoc, hlt]
  · have ha_eq : k = a.1 := by omega
    have heq : (⟨k, hk⟩ : Fin N) = a := Fin.ext ha_eq
    subst heq; simp [prefixSnoc]

/-- Equivalence between `(KRPPrefix I k × Fin (I ⟨k, hk⟩))` and `KRPPrefix I (k + 1)`. -/
def prefixSnocEquiv {N : ℕ} {I : Fin N → ℕ} {k : ℕ} (hk : k < N) :
    (KRPPrefix I k × Fin (I ⟨k, hk⟩)) ≃ KRPPrefix I (k + 1) where
  toFun p := prefixSnoc hk p.1 p.2
  invFun s := (fun a ↦ s ⟨a.1, Nat.lt_succ_of_lt a.2⟩, s ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩)
  left_inv p := by
    rcases p with ⟨s_lt, s_k⟩
    refine Prod.ext (funext fun ⟨a, ha⟩ ↦ prefixSnoc_lt hk s_lt s_k a ha)
      (prefixSnoc_self hk s_lt s_k)
  right_inv s := by
    ext ⟨a, ha⟩
    by_cases hlt : a.1 < k
    · simp [prefixSnoc, hlt]
    · have ha_eq : k = a.1 := by omega
      have heq : (⟨k, hk⟩ : Fin N) = a := Fin.ext ha_eq
      subst heq; simp [prefixSnoc]

/-- Injectivity characterization of `prefixProj (k.1 + 1) s = prefixSnoc k.2 s_lt s_k`. -/
theorem prefixProj_succ_eq_prefixSnoc_iff {N : ℕ} {I : Fin N → ℕ} (k : Fin N)
    (s : ∀ a : Fin N, Fin (I a)) (s_lt : KRPPrefix I k.1) (s_k : Fin (I k)) :
    prefixProj (k.1 + 1) s = prefixSnoc k.2 s_lt s_k ↔
      prefixProj k.1 s = s_lt ∧ s k = s_k := by
  rw [prefixProj_succ k.2 s]
  change prefixSnocEquiv k.2 (prefixProj k.1 s, s k) = prefixSnocEquiv k.2 (s_lt, s_k) ↔ _
  rw [(prefixSnocEquiv k.2).apply_eq_iff_eq, Prod.mk.injEq]

/-- Equivalence between length-`N` prefixes `KRPPrefix I N` and full tuples `∀ a, Fin (I a)`. -/
def prefixFullEquiv {N : ℕ} {I : Fin N → ℕ} : KRPPrefix I N ≃ (∀ a : Fin N, Fin (I a)) where
  toFun s_N a := s_N ⟨a, a.2⟩
  invFun s := prefixProj N s
  left_inv _ := by ext ⟨_, _⟩; rfl
  right_inv _ := by ext _; rfl

/-- History vector `h_{<k} = ⊛_{a < k} U_a[s_a, :]ᵀ ∈ ℝ^R`, equal to `1` at `k = 0`. -/
def krpHistory {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) {k : ℕ} (s_lt : KRPPrefix I k) : Fin R → ℝ :=
  fun r ↦ ∏ a : {a : Fin N // a.1 < k}, U a.1 (s_lt a) r

/-- Definitional expansion of `krpHistory`. -/
theorem krpHistory_def {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) {k : ℕ} (s_lt : KRPPrefix I k) :
    krpHistory U s_lt = fun r ↦ ∏ a : {a : Fin N // a.1 < k}, U a.1 (s_lt a) r := by rfl

/-- Coordinatewise product formula for `krpHistory`. -/
@[simp, grind =]
theorem krpHistory_apply {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) {k : ℕ} (s_lt : KRPPrefix I k) (r : Fin R) :
    krpHistory U s_lt r = ∏ a : {a : Fin N // a.1 < k}, U a.1 (s_lt a) r := by rfl

/-- At `k = 0`, `krpHistory U prefixZero` is the all-ones vector `1`. -/
@[simp]
theorem krpHistory_zero {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) :
    krpHistory U (prefixZero (I := I)) = 1 := by
  ext r
  have : IsEmpty {a : Fin N // a.1 < 0} := ⟨fun a ↦ Nat.not_lt_zero _ a.2⟩
  simp [krpHistory_apply]

/-- Step update `krpHistory U (prefixSnoc hk s_lt s_k) = krpHistory U s_lt * U ⟨k, hk⟩ s_k`. -/
theorem krpHistory_snoc {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) {k : ℕ} (hk : k < N)
    (s_lt : KRPPrefix I k) (s_k : Fin (I ⟨k, hk⟩)) :
    krpHistory U (prefixSnoc hk s_lt s_k) = krpHistory U s_lt * U ⟨k, hk⟩ s_k := by
  ext r
  simp only [krpHistory_apply, Pi.mul_apply]
  let a_top : {a : Fin N // a.1 < k + 1} := ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ a_top)]
  have htop : U a_top.1 (prefixSnoc hk s_lt s_k a_top) r = U ⟨k, hk⟩ s_k r := by simp [a_top]
  rw [htop]
  refine congrArg (· * U ⟨k, hk⟩ s_k r) (Finset.prod_bij
    (fun b hb ↦ (⟨b.1, by
      have hne : b.1.1 ≠ k := fun h ↦ (Finset.mem_erase.mp hb).1 (Subtype.ext (Fin.ext h))
      omega⟩ : {a : Fin N // a.1 < k}))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun c _ ↦ ⟨⟨c.1, Nat.lt_succ_of_lt c.2⟩, Finset.mem_erase.mpr
      ⟨fun h ↦ (Nat.ne_of_lt c.2) (congrArg (fun x ↦ x.1.1) h), Finset.mem_univ _⟩, rfl⟩)
    (fun b hb ↦ ?_))
  have hlt : b.1.1 < k := by
    have hne : b.1.1 ≠ k := fun h ↦ (Finset.mem_erase.mp hb).1 (Subtype.ext (Fin.ext h))
    omega
  exact congrArg (fun idx ↦ U b.1 idx r) (prefixSnoc_lt hk s_lt s_k b.1 hlt)

/-- At `k = N`, `krpHistory U (prefixProj N s)` equals row `s` of `krpFin U`. -/
theorem krpHistory_full {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (s : ∀ a : Fin N, Fin (I a)) :
    krpHistory U (prefixProj N s) = krpFin U s := by
  ext r; simp only [krpHistory_apply, prefixProj_apply, krpFin_apply]
  exact Finset.prod_bij (fun a _ ↦ a.1) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun a _ ↦ ⟨⟨a, a.2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Outer product of `krpHistory U s_lt` equals the entrywise product of factor outer products. -/
theorem vecMulVec_krpHistory {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) {k : ℕ} (s_lt : KRPPrefix I k) :
    Matrix.vecMulVec (krpHistory U s_lt) (krpHistory U s_lt) =
      Matrix.of fun r₁ r₂ ↦
        ∏ a : {a : Fin N // a.1 < k}, U a.1 (s_lt a) r₁ * U a.1 (s_lt a) r₂ := by
  ext r₁ r₂; simp [Matrix.vecMulVec_apply, krpHistory_apply, Finset.prod_mul_distrib]

/-- Future Gram matrix `G_{>k} = G⁺ ⊙ ⊛_{a > k} G_a ∈ ℝ^{R × R}`. -/
noncomputable def krpFutureGram {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (k : Fin N) : Matrix (Fin R) (Fin R) ℝ :=
  (krpTotalGram U).pinv ⊙
    Matrix.of fun r₁ r₂ ↦ ∏ a ∈ Finset.univ.filter (fun a : Fin N ↦ k < a), krpFactorGram U a r₁ r₂

/-- Definitional expansion of `krpFutureGram`. -/
theorem krpFutureGram_def {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (k : Fin N) :
    krpFutureGram U k = (krpTotalGram U).pinv ⊙ Matrix.of fun r₁ r₂ ↦
      ∏ a ∈ Finset.univ.filter (fun a : Fin N ↦ k < a), krpFactorGram U a r₁ r₂ := by rfl

/-- Entrywise formula for `krpFutureGram`. -/
@[simp, grind =]
theorem krpFutureGram_apply {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (k : Fin N) (r₁ r₂ : Fin R) :
    krpFutureGram U k r₁ r₂ = (krpTotalGram U).pinv r₁ r₂ *
      ∏ a ∈ Finset.univ.filter (fun a : Fin N ↦ k < a), krpFactorGram U a r₁ r₂ := by rfl

/-- Every future Gram matrix `krpFutureGram U k` is positive semidefinite. -/
theorem krpFutureGram_posSemidef {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (k : Fin N) :
    (krpFutureGram U k).PosSemidef := by
  rw [krpFutureGram_def]
  exact (krpTotalGram_pinv_posSemidef U).hadamard
    (finset_prod_hadamard_posSemidef _ _ fun a _ ↦ krpFactorGram_posSemidef U a)

/-- At the final mode `k.1 + 1 = N`, `krpFutureGram U k = (krpTotalGram U).pinv`. -/
theorem krpFutureGram_last {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (k : Fin N) (hk : k.1 + 1 = N) :
    krpFutureGram U k = (krpTotalGram U).pinv := by
  ext r₁ r₂; rw [krpFutureGram_apply]
  have hempty : Finset.univ.filter (fun a : Fin N ↦ k < a) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun a _ hlt ↦ absurd a.2 (by have : k.1 < a.1 := hlt; omega)
  rw [hempty, Finset.prod_empty, mul_one]

/-- Backward Hadamard recurrence `G_{>k} = G_{k+1} ⊙ G_{>k+1}`. -/
theorem krpFutureGram_step {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) {k : ℕ} (hk : k < N) (hk1 : k + 1 < N) :
    krpFutureGram U ⟨k, hk⟩ = krpFactorGram U ⟨k + 1, hk1⟩ ⊙ krpFutureGram U ⟨k + 1, hk1⟩ := by
  ext r₁ r₂; simp only [krpFutureGram_apply, Matrix.hadamard_apply]
  have hfilt : Finset.univ.filter (fun a : Fin N ↦ (⟨k, hk⟩ : Fin N) < a) =
      insert (⟨k + 1, hk1⟩ : Fin N)
        (Finset.univ.filter (fun a : Fin N ↦ (⟨k + 1, hk1⟩ : Fin N) < a)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff]
    omega
  have hnotmem : (⟨k + 1, hk1⟩ : Fin N) ∉
      Finset.univ.filter (fun a : Fin N ↦ (⟨k + 1, hk1⟩ : Fin N) < a) := by simp
  rw [hfilt, Finset.prod_insert hnotmem]; ring

/-! ### 3. Conditional leverage score derivation and sequential joint PMF -/

private abbrev KRPTail {N : ℕ} (I : Fin N → ℕ) (k : ℕ) : Type :=
  ∀ a : {a : Fin N // k ≤ a.1}, Fin (I a.1)

private def joinPrefixTail {N : ℕ} {I : Fin N → ℕ} {k : ℕ}
    (s_lt : KRPPrefix I k) (s_ge : KRPTail I k) : ∀ a : Fin N, Fin (I a) :=
  fun a ↦ if h : a.1 < k then s_lt ⟨a, h⟩ else s_ge ⟨a, Nat.le_of_not_lt h⟩

private lemma prefixProj_joinPrefixTail {N : ℕ} {I : Fin N → ℕ} {k : ℕ}
    (s_lt : KRPPrefix I k) (s_ge : KRPTail I k) :
    prefixProj k (joinPrefixTail s_lt s_ge) = s_lt := by
  ext ⟨a, ha⟩; simp [prefixProj_apply, joinPrefixTail, ha]

private lemma joinPrefixTail_lt {N : ℕ} {I : Fin N → ℕ} {k : ℕ}
    (s_lt : KRPPrefix I k) (s_ge : KRPTail I k) (a : Fin N) (ha : a.1 < k) :
    joinPrefixTail s_lt s_ge a = s_lt ⟨a, ha⟩ := by simp [joinPrefixTail, ha]

private lemma joinPrefixTail_ge {N : ℕ} {I : Fin N → ℕ} {k : ℕ}
    (s_lt : KRPPrefix I k) (s_ge : KRPTail I k) (a : Fin N) (ha : k ≤ a.1) :
    joinPrefixTail s_lt s_ge a = s_ge ⟨a, ha⟩ := by
  simp [joinPrefixTail, Nat.not_lt.mpr ha]

private lemma sum_filter_prefixProj_eq {N : ℕ} {I : Fin N → ℕ} {M : Type*} [AddCommMonoid M]
    (k : ℕ) (s_lt : KRPPrefix I k) (f : (∀ a : Fin N, Fin (I a)) → M) :
    (∑ s ∈ Finset.univ.filter (fun s ↦ prefixProj k s = s_lt), f s) =
      ∑ s_ge : KRPTail I k, f (joinPrefixTail s_lt s_ge) := by
  symm
  refine Finset.sum_bij (fun s_ge _ ↦ joinPrefixTail s_lt s_ge)
    (fun s_ge _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, prefixProj_joinPrefixTail s_lt s_ge⟩)
    (fun _ _ _ _ h ↦ funext fun ⟨a, ha⟩ ↦ by
      simpa only [joinPrefixTail_ge s_lt _ a ha] using congrFun h a)
    (fun s hs ↦ ⟨fun a ↦ s a.1, Finset.mem_univ _, funext fun a ↦ by
      have hp : prefixProj k s = s_lt := (Finset.mem_filter.mp hs).2
      by_cases hlt : a.1 < k
      · rw [joinPrefixTail_lt _ _ a hlt, ← hp, prefixProj_apply]
      · rw [joinPrefixTail_ge _ _ a (Nat.le_of_not_lt hlt)]⟩)
    (fun _ _ ↦ rfl)

private lemma prod_fin_split_lt_eq_gt {N : ℕ} (k : Fin N) (f : Fin N → ℝ) :
    (∏ a : Fin N, f a) = (∏ a : {a : Fin N // a.1 < k.1}, f a.1) * f k *
      ∏ a ∈ Finset.univ.filter (fun a : Fin N ↦ k < a), f a := by
  have hunion : (Finset.univ : Finset (Fin N)) =
      Finset.univ.filter (fun a : Fin N ↦ a < k) ∪
        insert k (Finset.univ.filter (fun a : Fin N ↦ k < a)) := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, Finset.mem_insert,
      true_iff]
    exact lt_trichotomy a k
  have hdisj : Disjoint (Finset.univ.filter (fun a : Fin N ↦ a < k))
      (insert k (Finset.univ.filter (fun a : Fin N ↦ k < a))) := by
    rw [Finset.disjoint_left]; intro a ha₁ ha₂
    have hlt : a < k := (Finset.mem_filter.mp ha₁).2
    rcases Finset.mem_insert.mp ha₂ with rfl | hgt
    · exact lt_irrefl a hlt
    · exact lt_asymm hlt (Finset.mem_filter.mp hgt).2
  have hnotmem : k ∉ Finset.univ.filter (fun a : Fin N ↦ k < a) := by simp
  conv_lhs => rw [hunion]
  rw [Finset.prod_union hdisj, Finset.prod_insert hnotmem, ← mul_assoc]
  refine congrArg (fun x ↦ x * f k * _) ?_
  exact Finset.prod_subtype (Finset.univ.filter (fun a : Fin N ↦ a < k))
    (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl) f

/-- Decomposes `rowLeverageScore (krpFin U) s` at mode `k` into `genInner` of `h_{<k} h_{<k}ᵀ`,
`U_k[s_k, :]ᵀ U_k[s_k, :]`, and `(krpTotalGram U).pinv` Hadamard-multiplied by future row outer
products. -/
theorem rowLeverageScore_krpFin_eq_genInner {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (k : Fin N) (s : ∀ a : Fin N, Fin (I a)) :
    rowLeverageScore (krpFin U) s =
      genInner
        (Matrix.vecMulVec (krpHistory U (prefixProj k.1 s)) (krpHistory U (prefixProj k.1 s)))
        (Matrix.vecMulVec (U k (s k)) (U k (s k)))
        ((krpTotalGram U).pinv ⊙ Matrix.of fun r₁ r₂ ↦
          ∏ a ∈ Finset.univ.filter (fun a : Fin N ↦ k < a),
            Matrix.vecMulVec (U a (s a)) (U a (s a)) r₁ r₂) := by
  rw [rowLeverageScore_def, ← krpTotalGram_eq_transpose_krpFin_mul_self]
  simp only [dotProduct, Matrix.mulVec, genInner_apply, Matrix.hadamard_apply, Matrix.of_apply,
    Matrix.vecMulVec_apply, vecMulVec_krpHistory, prefixProj_apply, krpFin_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  have hprod : (∏ a : Fin N, U a (s a) r₁) * (∏ a : Fin N, U a (s a) r₂) =
      ∏ a : Fin N, (U a (s a) r₁ * U a (s a) r₂) := Finset.prod_mul_distrib.symm
  have hsplit := prod_fin_split_lt_eq_gt k (fun a ↦ U a (s a) r₁ * U a (s a) r₂)
  calc (∏ a : Fin N, U a (s a) r₁) * ((krpTotalGram U).pinv r₁ r₂ * ∏ a : Fin N, U a (s a) r₂)
      = ((∏ a : Fin N, U a (s a) r₁) * ∏ a : Fin N, U a (s a) r₂) *
          (krpTotalGram U).pinv r₁ r₂ := by ring
    _ = (∏ a : Fin N, (U a (s a) r₁ * U a (s a) r₂)) * (krpTotalGram U).pinv r₁ r₂ := by rw [hprod]
    _ = _ := by rw [hsplit]; ring

/-- Summing `rowLeverageScore (krpFin U) s` over all tail indices `s_{>k}` matching `(s_lt, s_k)`
on modes `≤ k` yields `rowQuadWeight (krpHistory U s_lt) (U k) (krpFutureGram U k) s_k`. -/
theorem sum_tail_rowLeverageScore_eq_rowQuadWeight {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (k : Fin N)
    (s_lt : KRPPrefix I k.1) (s_k : Fin (I k)) :
    (∑ s ∈ Finset.univ.filter (fun s ↦ prefixProj (k.1 + 1) s = prefixSnoc k.2 s_lt s_k),
        rowLeverageScore (krpFin U) s) =
      rowQuadWeight (krpHistory U s_lt) (U k) (krpFutureGram U k) s_k := by
  rw [sum_filter_prefixProj_eq (k.1 + 1) (prefixSnoc k.2 s_lt s_k)]
  simp_rw [rowLeverageScore_krpFin_eq_genInner U k, genInner_apply]
  let c (r₁ r₂ : Fin R) : ℝ :=
    Matrix.vecMulVec (krpHistory U s_lt) (krpHistory U s_lt) r₁ r₂ *
      Matrix.vecMulVec (U k s_k) (U k s_k) r₁ r₂ * (krpTotalGram U).pinv r₁ r₂
  have hterm (s_gt : KRPTail I (k.1 + 1)) (r₁ r₂ : Fin R) :
      Matrix.vecMulVec (krpHistory U (prefixProj k.1 (joinPrefixTail (prefixSnoc k.2 s_lt s_k)
          s_gt)))
        (krpHistory U (prefixProj k.1 (joinPrefixTail (prefixSnoc k.2 s_lt s_k) s_gt))) r₁ r₂ *
      Matrix.vecMulVec (U k (joinPrefixTail (prefixSnoc k.2 s_lt s_k) s_gt k))
        (U k (joinPrefixTail (prefixSnoc k.2 s_lt s_k) s_gt k)) r₁ r₂ *
      (((krpTotalGram U).pinv ⊙ Matrix.of fun r₁ r₂ ↦
        ∏ a ∈ Finset.univ.filter (fun a : Fin N ↦ k < a),
          Matrix.vecMulVec (U a (joinPrefixTail (prefixSnoc k.2 s_lt s_k) s_gt a))
            (U a (joinPrefixTail (prefixSnoc k.2 s_lt s_k) s_gt a)) r₁ r₂) r₁ r₂) =
      c r₁ r₂ * ∏ a : {a : Fin N // k.1 + 1 ≤ a.1}, (U a.1 (s_gt a) r₁ * U a.1 (s_gt a) r₂) := by
    have hp : prefixProj k.1 (joinPrefixTail (prefixSnoc k.2 s_lt s_k) s_gt) = s_lt := by
      ext ⟨a, ha⟩; rw [prefixProj_apply, joinPrefixTail_lt _ _ a (Nat.lt_succ_of_lt ha),
        prefixSnoc_lt]
    have hk_eq : joinPrefixTail (prefixSnoc k.2 s_lt s_k) s_gt k = s_k := by
      rw [joinPrefixTail_lt _ _ k (Nat.lt_succ_self k.1)]; exact prefixSnoc_self k.2 s_lt s_k
    have hprod : (∏ a ∈ Finset.univ.filter (fun a : Fin N ↦ k < a),
        Matrix.vecMulVec (U a (joinPrefixTail (prefixSnoc k.2 s_lt s_k) s_gt a))
          (U a (joinPrefixTail (prefixSnoc k.2 s_lt s_k) s_gt a)) r₁ r₂) =
        ∏ a : {a : Fin N // k.1 + 1 ≤ a.1}, (U a.1 (s_gt a) r₁ * U a.1 (s_gt a) r₂) := by
      refine (Finset.prod_bij (fun a _ ↦ a.1)
        (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
        (fun ⟨a, ha⟩ _ ↦ ?_)).symm
      rw [Matrix.vecMulVec_apply, joinPrefixTail_ge _ _ a ha]
    rw [hp, hk_eq, Matrix.hadamard_apply, Matrix.of_apply, hprod]; dsimp only [c]; ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  rw [rowQuadWeight_def, genInner_apply]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
  have hps : (∑ s_gt : KRPTail I (k.1 + 1),
      ∏ a : {a : Fin N // k.1 + 1 ≤ a.1}, (U a.1 (s_gt a) r₁ * U a.1 (s_gt a) r₂)) =
      ∏ a : {a : Fin N // k.1 + 1 ≤ a.1}, ∑ i_a : Fin (I a.1), U a.1 i_a r₁ * U a.1 i_a r₂ :=
    (Fintype.prod_sum fun (a : {a : Fin N // k.1 + 1 ≤ a.1}) (i_a : Fin (I a.1)) ↦
      U a.1 i_a r₁ * U a.1 i_a r₂).symm
  have hfg : (∏ a : {a : Fin N // k.1 + 1 ≤ a.1},
      ∑ i_a : Fin (I a.1), U a.1 i_a r₁ * U a.1 i_a r₂) =
      ∏ a ∈ Finset.univ.filter (fun a : Fin N ↦ k < a), krpFactorGram U a r₁ r₂ :=
    Finset.prod_bij (fun a _ ↦ a.1)
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
      (fun a _ ↦ (krpFactorGram_apply U a.1 r₁ r₂).symm)
  rw [← Finset.mul_sum, hps, hfg, krpFutureGram_apply]; dsimp only [c]; ring

/-- Equivalent form of `sum_tail_rowLeverageScore_eq_rowQuadWeight` filtering on
`prefixProj k.1 s = s_lt ∧ s k = s_k`. -/
theorem sum_filter_lt_and_eq_rowLeverageScore {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (k : Fin N)
    (s_lt : KRPPrefix I k.1) (s_k : Fin (I k)) :
    (∑ s ∈ Finset.univ.filter (fun s ↦ prefixProj k.1 s = s_lt ∧ s k = s_k),
        rowLeverageScore (krpFin U) s) =
      rowQuadWeight (krpHistory U s_lt) (U k) (krpFutureGram U k) s_k := by
  simp_rw [← prefixProj_succ_eq_prefixSnoc_iff]
  exact sum_tail_rowLeverageScore_eq_rowQuadWeight U k s_lt s_k

/-- Summing `rowLeverageScore (krpFin U) s` over all `s` matching `s_lt` on `{a < k}` yields
`rowNormConst (krpHistory U s_lt) (U k) (krpFutureGram U k)`. -/
theorem sum_prefix_rowLeverageScore_eq_rowNormConst {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (k : Fin N) (s_lt : KRPPrefix I k.1) :
    (∑ s ∈ Finset.univ.filter (fun s ↦ prefixProj k.1 s = s_lt), rowLeverageScore (krpFin U) s) =
      rowNormConst (krpHistory U s_lt) (U k) (krpFutureGram U k) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun s ↦ s k) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  simp_rw [Finset.filter_filter, sum_filter_lt_and_eq_rowLeverageScore,
    ← rowNormConst_eq_sum_rowQuadWeight]

/-- At `k = 0`, `rowNormConst` reduces to `genInner (Matrix.of 1) G_0 G_{>0}`. -/
theorem rowNormConst_zero_eq_genInner_allOnes {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (hN : 0 < N) :
    rowNormConst (krpHistory U prefixZero) (U ⟨0, hN⟩) (krpFutureGram U ⟨0, hN⟩) =
      genInner (Matrix.of 1) (krpFactorGram U ⟨0, hN⟩) (krpFutureGram U ⟨0, hN⟩) := by
  rw [rowNormConst_def, krpHistory_zero, ← allOnes_eq_vecMulVec, krpFactorGram_def]

/-- At `k = 0`, the normalizing constant `rowNormConst` equals `((krpFin U).rank : ℝ)`. -/
theorem rowNormConst_zero_eq_rank {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (hN : 0 < N) :
    rowNormConst (krpHistory U prefixZero) (U ⟨0, hN⟩) (krpFutureGram U ⟨0, hN⟩) =
      ((krpFin U).rank : ℝ) := by
  rw [← sum_prefix_rowLeverageScore_eq_rowNormConst U ⟨0, hN⟩ prefixZero]
  have hfilt : Finset.univ.filter (fun s : ∀ a : Fin N, Fin (I a) ↦
      prefixProj 0 s = prefixZero) = Finset.univ := by ext s; simp
  rw [hfilt, sum_rowLeverageScore_eq_rank]

private lemma matrix_rank_pos_of_ne_zero {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    (hA : A ≠ 0) : 0 < A.rank := by
  classical
  refine Nat.pos_of_ne_zero fun h ↦ hA ?_
  have hbot : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
  ext i j
  have hmem : A.mulVecLin (Pi.single j 1) ∈ LinearMap.range A.mulVecLin := ⟨Pi.single j 1, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  simpa using congrFun hmem i

/-- When `krpFin U ≠ 0` and `0 < N`, the `k = 0` normalizing constant is strictly positive. -/
theorem rowNormConst_zero_pos {N R : ℕ} {I : Fin N → ℕ}
    {U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ} (hA : krpFin U ≠ 0) (hN : 0 < N) :
    0 < rowNormConst (krpHistory U prefixZero) (U ⟨0, hN⟩) (krpFutureGram U ⟨0, hN⟩) := by
  rw [rowNormConst_zero_eq_rank]; exact Nat.cast_pos.mpr (matrix_rank_pos_of_ne_zero hA)

/-- The step-`(k + 1)` normalizing constant after extending `s_lt` by `s_k` equals the step-`k`
unnormalized quadratic weight `rowQuadWeight` at `s_k`. -/
theorem rowNormConst_snoc_eq_rowQuadWeight {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) {k : ℕ} (hk : k < N) (hk1 : k + 1 < N)
    (s_lt : KRPPrefix I k) (s_k : Fin (I ⟨k, hk⟩)) :
    rowNormConst (krpHistory U (prefixSnoc hk s_lt s_k)) (U ⟨k + 1, hk1⟩)
        (krpFutureGram U ⟨k + 1, hk1⟩) =
      rowQuadWeight (krpHistory U s_lt) (U ⟨k, hk⟩) (krpFutureGram U ⟨k, hk⟩) s_k := by
  rw [rowNormConst_def, rowQuadWeight_def, krpHistory_snoc, krpFutureGram_step U hk hk1,
    ← krpFactorGram_def]
  simp only [genInner_apply, Matrix.vecMulVec_apply, Pi.mul_apply, Matrix.hadamard_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Ratio identity expressing `rowDist` at step `k` as `C_k⁻¹ * C_{k+1}`. -/
theorem rowDist_eq_inv_mul_rowNormConst_snoc {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) {k : ℕ} (hk : k < N) (hk1 : k + 1 < N)
    (s_lt : KRPPrefix I k) (s_k : Fin (I ⟨k, hk⟩)) :
    rowDist (krpHistory U s_lt) (U ⟨k, hk⟩) (krpFutureGram U ⟨k, hk⟩) s_k =
      (rowNormConst (krpHistory U s_lt) (U ⟨k, hk⟩) (krpFutureGram U ⟨k, hk⟩))⁻¹ *
        rowNormConst (krpHistory U (prefixSnoc hk s_lt s_k)) (U ⟨k + 1, hk1⟩)
          (krpFutureGram U ⟨k + 1, hk1⟩) := by
  rw [rowDist_def, rowNormConst_snoc_eq_rowQuadWeight]

/-- Inductive positivity of `C_{k+1}` whenever `0 < C_k` and `0 < rowDist` at `s_k`. -/
theorem rowNormConst_snoc_pos {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) {k : ℕ} (hk : k < N) (hk1 : k + 1 < N)
    {s_lt : KRPPrefix I k} {s_k : Fin (I ⟨k, hk⟩)}
    (hCk : 0 < rowNormConst (krpHistory U s_lt) (U ⟨k, hk⟩) (krpFutureGram U ⟨k, hk⟩))
    (hq : 0 < rowDist (krpHistory U s_lt) (U ⟨k, hk⟩) (krpFutureGram U ⟨k, hk⟩) s_k) :
    0 < rowNormConst (krpHistory U (prefixSnoc hk s_lt s_k)) (U ⟨k + 1, hk1⟩)
      (krpFutureGram U ⟨k + 1, hk1⟩) := by
  have heq : rowNormConst (krpHistory U (prefixSnoc hk s_lt s_k)) (U ⟨k + 1, hk1⟩)
      (krpFutureGram U ⟨k + 1, hk1⟩) =
      rowNormConst (krpHistory U s_lt) (U ⟨k, hk⟩) (krpFutureGram U ⟨k, hk⟩) *
        rowDist (krpHistory U s_lt) (U ⟨k, hk⟩) (krpFutureGram U ⟨k, hk⟩) s_k := by
    rw [rowDist_eq_inv_mul_rowNormConst_snoc U hk hk1 s_lt s_k, ← mul_assoc,
      mul_inv_cancel₀ hCk.ne', one_mul]
  exact heq ▸ mul_pos hCk hq

/-- Marginal probability `p(ŝ_{<k} = s_{<k})` under `rowLeveragePMF hA`. -/
noncomputable def krpPrefixProb {N R : ℕ} {I : Fin N → ℕ}
    {U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ} (hA : krpFin U ≠ 0)
    {k : ℕ} (s_lt : KRPPrefix I k) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s ↦ prefixProj k s = s_lt), (rowLeveragePMF hA s).toReal

/-- Definitional expansion of `krpPrefixProb`. -/
theorem krpPrefixProb_def {N R : ℕ} {I : Fin N → ℕ}
    {U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ} (hA : krpFin U ≠ 0)
    {k : ℕ} (s_lt : KRPPrefix I k) :
    krpPrefixProb hA s_lt =
      ∑ s ∈ Finset.univ.filter (fun s ↦ prefixProj k s = s_lt), (rowLeveragePMF hA s).toReal := by
  rfl

/-- Nonnegativity of `krpPrefixProb hA s_lt`. -/
theorem krpPrefixProb_nonneg {N R : ℕ} {I : Fin N → ℕ}
    {U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ} (hA : krpFin U ≠ 0)
    {k : ℕ} (s_lt : KRPPrefix I k) : 0 ≤ krpPrefixProb hA s_lt :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- At `k = 0`, `krpPrefixProb hA prefixZero = 1`. -/
@[simp]
theorem krpPrefixProb_zero {N R : ℕ} {I : Fin N → ℕ}
    {U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ} (hA : krpFin U ≠ 0) :
    krpPrefixProb hA (prefixZero (I := I)) = 1 := by
  rw [krpPrefixProb_def]
  have hfilt : Finset.univ.filter (fun s : ∀ a : Fin N, Fin (I a) ↦
      prefixProj 0 s = prefixZero) = Finset.univ := by ext s; simp
  have hrank : ((krpFin U).rank : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (matrix_rank_pos_of_ne_zero hA).ne'
  rw [hfilt]; simp_rw [rowLeveragePMF_toReal]
  rw [← Finset.sum_div, sum_rowLeverageScore_eq_rank, div_self hrank]

/-- At `k = N`, `krpPrefixProb hA (prefixProj N s)` equals `(rowLeveragePMF hA s).toReal`. -/
theorem krpPrefixProb_full {N R : ℕ} {I : Fin N → ℕ}
    {U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ} (hA : krpFin U ≠ 0)
    (s : ∀ a : Fin N, Fin (I a)) :
    krpPrefixProb hA (prefixProj N s) = (rowLeveragePMF hA s).toReal := by
  rw [krpPrefixProb_def]
  have hfilt : Finset.univ.filter (fun s' : ∀ a : Fin N, Fin (I a) ↦
      prefixProj N s' = prefixProj N s) = {s} := by
    ext s'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact prefixFullEquiv.symm.apply_eq_iff_eq
  rw [hfilt, Finset.sum_singleton]

/-- Expresses `krpPrefixProb hA s_lt` at `k : Fin N` as `C_k / rank(krpFin U)`. -/
theorem krpPrefixProb_eq_div_rank {N R : ℕ} {I : Fin N → ℕ}
    {U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ} (hA : krpFin U ≠ 0)
    (k : Fin N) (s_lt : KRPPrefix I k.1) :
    krpPrefixProb hA s_lt =
      rowNormConst (krpHistory U s_lt) (U k) (krpFutureGram U k) / ((krpFin U).rank : ℝ) := by
  rw [krpPrefixProb_def]
  simp_rw [rowLeveragePMF_toReal, ← Finset.sum_div, sum_prefix_rowLeverageScore_eq_rowNormConst]

/-- Expresses `krpPrefixProb hA (prefixSnoc k.2 s_lt s_k)` as `rowQuadWeight / rank(krpFin U)`. -/
theorem krpPrefixProb_snoc_eq_div_rank {N R : ℕ} {I : Fin N → ℕ}
    {U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ} (hA : krpFin U ≠ 0)
    (k : Fin N) (s_lt : KRPPrefix I k.1) (s_k : Fin (I k)) :
    krpPrefixProb hA (prefixSnoc k.2 s_lt s_k) =
      rowQuadWeight (krpHistory U s_lt) (U k) (krpFutureGram U k) s_k / ((krpFin U).rank : ℝ) := by
  rw [krpPrefixProb_def]
  simp_rw [rowLeveragePMF_toReal, ← Finset.sum_div, sum_tail_rowLeverageScore_eq_rowQuadWeight]

/-- Conditional leverage probability `p(ŝ_k = s_k | ŝ_{<k} = s_{<k})`. -/
noncomputable def krpCondProb {N R : ℕ} {I : Fin N → ℕ}
    {U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ} (hA : krpFin U ≠ 0)
    (k : Fin N) (s_lt : KRPPrefix I k.1) (s_k : Fin (I k)) : ℝ :=
  krpPrefixProb hA (prefixSnoc k.2 s_lt s_k) / krpPrefixProb hA s_lt

/-- Definitional expansion of `krpCondProb`. -/
theorem krpCondProb_def {N R : ℕ} {I : Fin N → ℕ}
    {U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ} (hA : krpFin U ≠ 0)
    (k : Fin N) (s_lt : KRPPrefix I k.1) (s_k : Fin (I k)) :
    krpCondProb hA k s_lt s_k =
      krpPrefixProb hA (prefixSnoc k.2 s_lt s_k) / krpPrefixProb hA s_lt := by rfl

/-- **Conditional Khatri-Rao leverage score formula**: for nonzero `krpFin U`, mode `k : Fin N`,
prefix `s_lt` with `0 < krpPrefixProb hA s_lt`, and `s_k : Fin (I k)`, the normalizing constant
`rowNormConst (krpHistory U s_lt) (U k) (krpFutureGram U k)` is strictly positive and
`krpCondProb hA k s_lt s_k = rowDist (krpHistory U s_lt) (U k) (krpFutureGram U k) s_k`. -/
theorem malik2022_conditional_leverage {N R : ℕ} {I : Fin N → ℕ}
    {U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ} (hA : krpFin U ≠ 0)
    (k : Fin N) {s_lt : KRPPrefix I k.1} (hprob : 0 < krpPrefixProb hA s_lt) (s_k : Fin (I k)) :
    0 < rowNormConst (krpHistory U s_lt) (U k) (krpFutureGram U k) ∧
      krpCondProb hA k s_lt s_k = rowDist (krpHistory U s_lt) (U k) (krpFutureGram U k) s_k := by
  have hrank_pos : 0 < ((krpFin U).rank : ℝ) := Nat.cast_pos.mpr (matrix_rank_pos_of_ne_zero hA)
  have hC_pos : 0 < rowNormConst (krpHistory U s_lt) (U k) (krpFutureGram U k) :=
    (div_pos_iff_of_pos_right hrank_pos).mp (krpPrefixProb_eq_div_rank hA k s_lt ▸ hprob)
  refine ⟨hC_pos, ?_⟩
  rw [krpCondProb_def, krpPrefixProb_snoc_eq_div_rank, krpPrefixProb_eq_div_rank,
    div_div_div_cancel_right₀ hrank_pos.ne', rowDist_def, div_eq_inv_mul]

private noncomputable def krpPrefixPMFAux {N R : ℕ} {I : Fin N → ℕ}
    {U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ} (hA : krpFin U ≠ 0) :
    ∀ k : ℕ, k ≤ N → {p : PMF (KRPPrefix I k) //
      ∀ s_lt ∈ p.support, ∀ hk_lt : k < N,
        0 < rowNormConst (krpHistory U s_lt) (U ⟨k, hk_lt⟩) (krpFutureGram U ⟨k, hk_lt⟩)}
  | 0, _ => ⟨PMF.pure prefixZero, fun s_lt _ hk_lt ↦
      eq_prefixZero s_lt ▸ rowNormConst_zero_pos hA hk_lt⟩
  | k + 1, hk1 =>
    let hk_lt : k < N := hk1
    let prev := krpPrefixPMFAux hA k hk_lt.le
    ⟨prev.1.bindOnSupport (fun s_lt hs_lt ↦
      (rowDistPMF (krpFutureGram_posSemidef U ⟨k, hk_lt⟩)
        (prev.2 s_lt hs_lt hk_lt)).map (prefixSnoc hk_lt s_lt)),
      fun s_next hs_next hk1_lt ↦ by
        rcases (PMF.mem_support_bindOnSupport_iff _ s_next).mp hs_next with ⟨s_lt, hs_lt, hmap⟩
        rcases (PMF.mem_support_map_iff _ _ s_next).mp hmap with ⟨s_k, hs_k, rfl⟩
        have hq_ne : ENNReal.ofReal (rowDist (krpHistory U s_lt) (U ⟨k, hk_lt⟩)
            (krpFutureGram U ⟨k, hk_lt⟩) s_k) ≠ 0 := by
          simpa only [PMF.mem_support_iff, rowDistPMF_apply] using hs_k
        exact rowNormConst_snoc_pos U hk_lt hk1_lt (prev.2 s_lt hs_lt hk_lt)
          (ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hq_ne))⟩

/-- Sequential `k`-step prefix PMF constructed via `PMF.bindOnSupport` and `rowDistPMF`. -/
noncomputable def krpPrefixPMF {N R : ℕ} {I : Fin N → ℕ}
    {U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ} (hA : krpFin U ≠ 0) (k : ℕ) (hk : k ≤ N) :
    PMF (KRPPrefix I k) := (krpPrefixPMFAux hA k hk).1

/-- Every prefix in the support of `krpPrefixPMF hA k hk.le` has positive normalizing constant. -/
theorem krpPrefixPMF_rowNormConst_pos {N R : ℕ} {I : Fin N → ℕ}
    {U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ} (hA : krpFin U ≠ 0)
    {k : ℕ} (hk : k < N) {s_lt : KRPPrefix I k} (hs_lt : s_lt ∈ (krpPrefixPMF hA k hk.le).support) :
    0 < rowNormConst (krpHistory U s_lt) (U ⟨k, hk⟩) (krpFutureGram U ⟨k, hk⟩) :=
  (krpPrefixPMFAux hA k hk.le).2 s_lt hs_lt hk

/-- Base case `krpPrefixPMF hA 0 (Nat.zero_le N) = PMF.pure prefixZero`. -/
@[simp]
theorem krpPrefixPMF_zero {N R : ℕ} {I : Fin N → ℕ}
    {U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ} (hA : krpFin U ≠ 0) :
    krpPrefixPMF hA 0 (Nat.zero_le N) = PMF.pure prefixZero := by rfl

/-- Step equation expressing `krpPrefixPMF hA (k + 1) hk1` via `PMF.bindOnSupport`. -/
theorem krpPrefixPMF_succ {N R : ℕ} {I : Fin N → ℕ}
    {U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ} (hA : krpFin U ≠ 0)
    {k : ℕ} (hk1 : k + 1 ≤ N) :
    krpPrefixPMF hA (k + 1) hk1 =
      (krpPrefixPMF hA k (Nat.le_of_succ_le hk1)).bindOnSupport (fun s_lt hs_lt ↦
        (rowDistPMF (krpFutureGram_posSemidef U ⟨k, hk1⟩)
          (krpPrefixPMF_rowNormConst_pos hA hk1 hs_lt)).map (prefixSnoc hk1 s_lt)) := by rfl

/-- Exact marginal mass `(krpPrefixPMF hA k hk) s_lt = ENNReal.ofReal (krpPrefixProb hA s_lt)`. -/
theorem krpPrefixPMF_apply {N R : ℕ} {I : Fin N → ℕ}
    {U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ} (hA : krpFin U ≠ 0)
    (k : ℕ) (hk : k ≤ N) (s_lt : KRPPrefix I k) :
    krpPrefixPMF hA k hk s_lt = ENNReal.ofReal (krpPrefixProb hA s_lt) := by
  induction k with
  | zero =>
    rw [krpPrefixPMF_zero, eq_prefixZero s_lt, PMF.pure_apply_self, krpPrefixProb_zero,
      ENNReal.ofReal_one]
  | succ k ih =>
    have hk_lt : k < N := hk
    obtain ⟨⟨s_prev, s_k⟩, rfl⟩ := (prefixSnocEquiv hk_lt).surjective s_lt
    change (krpPrefixPMF hA (k + 1) hk) (prefixSnoc hk_lt s_prev s_k) =
      ENNReal.ofReal (krpPrefixProb hA (prefixSnoc hk_lt s_prev s_k))
    rw [krpPrefixPMF_succ hA hk, PMF.bindOnSupport_apply]
    have hsingle : (∑' a : KRPPrefix I k, krpPrefixPMF hA k hk_lt.le a *
        if h : krpPrefixPMF hA k hk_lt.le a = 0 then 0
        else ((rowDistPMF (krpFutureGram_posSemidef U ⟨k, hk_lt⟩)
          (krpPrefixPMF_rowNormConst_pos hA hk_lt h)).map (prefixSnoc hk_lt a))
            (prefixSnoc hk_lt s_prev s_k)) =
        krpPrefixPMF hA k hk_lt.le s_prev *
          if h : krpPrefixPMF hA k hk_lt.le s_prev = 0 then 0
          else ((rowDistPMF (krpFutureGram_posSemidef U ⟨k, hk_lt⟩)
            (krpPrefixPMF_rowNormConst_pos hA hk_lt h)).map (prefixSnoc hk_lt s_prev))
              (prefixSnoc hk_lt s_prev s_k) := by
      refine tsum_eq_single s_prev fun a ha ↦ ?_
      split_ifs with h0
      · exact mul_zero _
      · rw [PMF.map_apply, tsum_fintype]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ ↦ ?_)
        split_ifs with heq
        · exact absurd (Prod.mk.inj ((prefixSnocEquiv hk_lt).injective
            (heq : prefixSnocEquiv hk_lt _ = _))).1.symm ha
        · rfl
    rw [hsingle]
    split_ifs with h0
    · rw [mul_zero]
      have hp0 : krpPrefixProb hA s_prev ≤ 0 := by
        rw [ih hk_lt.le s_prev, ENNReal.ofReal_eq_zero] at h0; exact h0
      have hle : krpPrefixProb hA (prefixSnoc hk_lt s_prev s_k) ≤ krpPrefixProb hA s_prev :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ((prefixProj_succ_eq_prefixSnoc_iff ⟨k, hk_lt⟩ s s_prev s_k).mp
            (Finset.mem_filter.mp hs).2).1⟩) (fun _ _ _ ↦ ENNReal.toReal_nonneg)
      rw [le_antisymm (hle.trans hp0) (krpPrefixProb_nonneg hA _), ENNReal.ofReal_zero]
    · have hmap_val : ((rowDistPMF (krpFutureGram_posSemidef U ⟨k, hk_lt⟩)
          (krpPrefixPMF_rowNormConst_pos hA hk_lt h0)).map (prefixSnoc hk_lt s_prev))
            (prefixSnoc hk_lt s_prev s_k) =
          ENNReal.ofReal (rowDist (krpHistory U s_prev) (U ⟨k, hk_lt⟩)
            (krpFutureGram U ⟨k, hk_lt⟩) s_k) := by
        rw [PMF.map_apply, tsum_eq_single s_k]
        · simp
        · intro b hb
          split_ifs with heq
          · exact absurd (Prod.mk.inj ((prefixSnocEquiv hk_lt).injective
              (heq : prefixSnocEquiv hk_lt _ = _))).2.symm hb
          · rfl
      rw [hmap_val, ih hk_lt.le s_prev]
      have hprob_pos : 0 < krpPrefixProb hA s_prev := by
        rw [ih hk_lt.le s_prev] at h0; exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h0)
      rw [← (malik2022_conditional_leverage hA ⟨k, hk_lt⟩ hprob_pos s_k).2,
        ← ENNReal.ofReal_mul hprob_pos.le, krpCondProb_def, mul_div_cancel₀ _ hprob_pos.ne']

/-- Full `N`-step sequential Khatri-Rao leverage sampler `PMF (∀ k : Fin N, Fin (I k))`. -/
noncomputable def krpSequentialPMF {N R : ℕ} {I : Fin N → ℕ}
    {U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ} (hA : krpFin U ≠ 0) :
    PMF (∀ k : Fin N, Fin (I k)) :=
  (krpPrefixPMF hA N le_rfl).map prefixFullEquiv

/-- Definitional expansion of `krpSequentialPMF`. -/
theorem krpSequentialPMF_def {N R : ℕ} {I : Fin N → ℕ}
    {U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ} (hA : krpFin U ≠ 0) :
    krpSequentialPMF hA = (krpPrefixPMF hA N le_rfl).map prefixFullEquiv := by rfl

/-- **Exact joint correctness of sequential Khatri-Rao conditional leverage sampling**:
`krpSequentialPMF hA = rowLeveragePMF hA`. -/
theorem krpSequentialPMF_eq_rowLeveragePMF {N R : ℕ} {I : Fin N → ℕ}
    {U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ} (hA : krpFin U ≠ 0) :
    krpSequentialPMF hA = rowLeveragePMF hA := by
  ext s
  rw [krpSequentialPMF_def, PMF.map_apply, tsum_eq_single (prefixProj N s)]
  · have heq : s = prefixFullEquiv (prefixProj N s) := (prefixFullEquiv.right_inv s).symm
    split_ifs
    rw [krpPrefixPMF_apply, krpPrefixProb_full,
      ENNReal.ofReal_toReal (PMF.apply_ne_top (rowLeveragePMF hA) s)]
  · intro s_N hs_N
    split_ifs with h
    · exact absurd (by
        have h1 := congrArg prefixFullEquiv.symm h.symm
        rw [Equiv.symm_apply_apply] at h1
        exact h1) hs_N
    · rfl

/-! ### 4. Two-stage spectral mixture and conditional PMF identity -/

/-- Orthogonal eigenvector matrix `V ∈ ℝ^{R × R}` of a positive semidefinite `Y`. -/
noncomputable def psdEigenvectorMatrix {R : ℕ} {Y : Matrix (Fin R) (Fin R) ℝ}
    (hY : Y.PosSemidef) : Matrix (Fin R) (Fin R) ℝ :=
  (hY.isHermitian.eigenvectorUnitary : Matrix (Fin R) (Fin R) ℝ)

/-- Definitional expansion of `psdEigenvectorMatrix`. -/
theorem psdEigenvectorMatrix_def {R : ℕ} {Y : Matrix (Fin R) (Fin R) ℝ} (hY : Y.PosSemidef) :
    psdEigenvectorMatrix hY = (hY.isHermitian.eigenvectorUnitary : Matrix (Fin R) (Fin R) ℝ) := by
  rfl

/-- Column orthogonality `Vᵀ * V = 1` of `psdEigenvectorMatrix hY`. -/
theorem psdEigenvectorMatrix_transpose_mul_self {R : ℕ} {Y : Matrix (Fin R) (Fin R) ℝ}
    (hY : Y.PosSemidef) : (psdEigenvectorMatrix hY)ᵀ * psdEigenvectorMatrix hY = 1 := by
  simpa only [psdEigenvectorMatrix, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self hY.isHermitian.eigenvectorUnitary

/-- Row orthogonality `V * Vᵀ = 1` of `psdEigenvectorMatrix hY`. -/
theorem psdEigenvectorMatrix_mul_transpose_self {R : ℕ} {Y : Matrix (Fin R) (Fin R) ℝ}
    (hY : Y.PosSemidef) : psdEigenvectorMatrix hY * (psdEigenvectorMatrix hY)ᵀ = 1 :=
  mul_eq_one_comm.mp (psdEigenvectorMatrix_transpose_mul_self hY)

/-- Eigenvalue vector `λ ∈ ℝ^R` of a positive semidefinite matrix `Y`. -/
noncomputable def psdEigenvalues {R : ℕ} {Y : Matrix (Fin R) (Fin R) ℝ} (hY : Y.PosSemidef) :
    Fin R → ℝ := hY.isHermitian.eigenvalues

/-- Definitional expansion of `psdEigenvalues`. -/
theorem psdEigenvalues_def {R : ℕ} {Y : Matrix (Fin R) (Fin R) ℝ} (hY : Y.PosSemidef) :
    psdEigenvalues hY = hY.isHermitian.eigenvalues := by rfl

/-- Nonnegativity `0 ≤ psdEigenvalues hY u` for positive semidefinite `Y`. -/
theorem psdEigenvalues_nonneg {R : ℕ} {Y : Matrix (Fin R) (Fin R) ℝ}
    (hY : Y.PosSemidef) (u : Fin R) : 0 ≤ psdEigenvalues hY u := hY.eigenvalues_nonneg u

/-- Symmetric eigendecomposition `Y = V * diagonal(λ) * Vᵀ`. -/
theorem psd_spectral_decomposition {R : ℕ} {Y : Matrix (Fin R) (Fin R) ℝ} (hY : Y.PosSemidef) :
    Y = psdEigenvectorMatrix hY * Matrix.diagonal (psdEigenvalues hY) *
      (psdEigenvectorMatrix hY)ᵀ := by
  simpa only [psdEigenvectorMatrix, psdEigenvalues, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, Function.id_comp] using hY.isHermitian.spectral_theorem

/-- Rank-1 spectral expansion `Y = ∑_u λ_u • (V[:, u] V[:, u]ᵀ)`. -/
theorem psd_eq_sum_eigenvalues_vecMulVec {R : ℕ} {Y : Matrix (Fin R) (Fin R) ℝ}
    (hY : Y.PosSemidef) :
    Y = ∑ u : Fin R, (psdEigenvalues hY u) •
      Matrix.vecMulVec (fun r ↦ psdEigenvectorMatrix hY r u)
        (fun r ↦ psdEigenvectorMatrix hY r u) := by
  conv_lhs => rw [psd_spectral_decomposition hY]
  ext r₁ r₂
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scaled transposed eigenvector matrix `√Λ * Vᵀ ∈ ℝ^{R × R}` for first-stage sampling. -/
noncomputable def psdScaledEigTranspose {R : ℕ} {Y : Matrix (Fin R) (Fin R) ℝ}
    (hY : Y.PosSemidef) : Matrix (Fin R) (Fin R) ℝ :=
  Matrix.diagonal (fun u ↦ Real.sqrt (psdEigenvalues hY u)) * (psdEigenvectorMatrix hY)ᵀ

/-- Definitional expansion of `psdScaledEigTranspose`. -/
theorem psdScaledEigTranspose_def {R : ℕ} {Y : Matrix (Fin R) (Fin R) ℝ} (hY : Y.PosSemidef) :
    psdScaledEigTranspose hY =
      Matrix.diagonal (fun u ↦ Real.sqrt (psdEigenvalues hY u)) * (psdEigenvectorMatrix hY)ᵀ := by
  rfl

/-- Entrywise evaluation `(√Λ * Vᵀ)[u, r] = √(λ_u) * V[r, u]`. -/
@[simp, grind =]
theorem psdScaledEigTranspose_apply {R : ℕ} {Y : Matrix (Fin R) (Fin R) ℝ}
    (hY : Y.PosSemidef) (u r : Fin R) :
    psdScaledEigTranspose hY u r = Real.sqrt (psdEigenvalues hY u) * psdEigenvectorMatrix hY r u :=
  by simp [psdScaledEigTranspose, Matrix.diagonal_mul]

/-- Row outer product of `psdScaledEigTranspose hY` at `u` equals `λ_u • (V[:, u] V[:, u]ᵀ)`. -/
theorem vecMulVec_psdScaledEigTranspose_row {R : ℕ} {Y : Matrix (Fin R) (Fin R) ℝ}
    (hY : Y.PosSemidef) (u : Fin R) :
    Matrix.vecMulVec (psdScaledEigTranspose hY u) (psdScaledEigTranspose hY u) =
      (psdEigenvalues hY u) • Matrix.vecMulVec (fun r ↦ psdEigenvectorMatrix hY r u)
        (fun r ↦ psdEigenvectorMatrix hY r u) := by
  ext r₁ r₂
  simp only [Matrix.vecMulVec_apply, psdScaledEigTranspose_apply, Matrix.smul_apply, smul_eq_mul]
  calc (Real.sqrt (psdEigenvalues hY u) * psdEigenvectorMatrix hY r₁ u) *
        (Real.sqrt (psdEigenvalues hY u) * psdEigenvectorMatrix hY r₂ u)
      = (Real.sqrt (psdEigenvalues hY u) * Real.sqrt (psdEigenvalues hY u)) *
          (psdEigenvectorMatrix hY r₁ u * psdEigenvectorMatrix hY r₂ u) := by ring
    _ = psdEigenvalues hY u * (psdEigenvectorMatrix hY r₁ u * psdEigenvectorMatrix hY r₂ u) := by
          rw [Real.mul_self_sqrt (psdEigenvalues_nonneg hY u)]

/-- Gram identity `(√Λ * Vᵀ)ᵀ * (√Λ * Vᵀ) = Y`. -/
theorem transpose_psdScaledEigTranspose_mul_self {R : ℕ} {Y : Matrix (Fin R) (Fin R) ℝ}
    (hY : Y.PosSemidef) : (psdScaledEigTranspose hY)ᵀ * psdScaledEigTranspose hY = Y := by
  rw [transpose_mul_self_eq_sum_vecMulVec]
  simp_rw [vecMulVec_psdScaledEigTranspose_row hY]
  exact (psd_eq_sum_eigenvalues_vecMulVec hY).symm

/-- Nonnegative spectral mixture matrix `W ∈ ℝ^{I_k × R}` with entries
`W[t, u] = ⟨h hᵀ, U_mat[t, :]ᵀ U_mat[t, :], V[:, u] V[:, u]ᵀ⟩`. -/
noncomputable def mixtureMatrix {I_k R : ℕ} (h : Fin R → ℝ) (U_mat : Matrix (Fin I_k) (Fin R) ℝ)
    {Y : Matrix (Fin R) (Fin R) ℝ} (hY : Y.PosSemidef) : Matrix (Fin I_k) (Fin R) ℝ :=
  Matrix.of fun t u ↦ genInner (Matrix.vecMulVec h h) (Matrix.vecMulVec (U_mat t) (U_mat t))
    (Matrix.vecMulVec (fun r ↦ psdEigenvectorMatrix hY r u) (fun r ↦ psdEigenvectorMatrix hY r u))

/-- Definitional expansion of `mixtureMatrix`. -/
theorem mixtureMatrix_def {I_k R : ℕ} (h : Fin R → ℝ) (U_mat : Matrix (Fin I_k) (Fin R) ℝ)
    {Y : Matrix (Fin R) (Fin R) ℝ} (hY : Y.PosSemidef) :
    mixtureMatrix h U_mat hY = Matrix.of fun t u ↦
      genInner (Matrix.vecMulVec h h) (Matrix.vecMulVec (U_mat t) (U_mat t))
        (Matrix.vecMulVec (fun r ↦ psdEigenvectorMatrix hY r u)
          (fun r ↦ psdEigenvectorMatrix hY r u)) := by rfl

/-- Entrywise evaluation of `mixtureMatrix`. -/
@[simp, grind =]
theorem mixtureMatrix_apply {I_k R : ℕ} (h : Fin R → ℝ) (U_mat : Matrix (Fin I_k) (Fin R) ℝ)
    {Y : Matrix (Fin R) (Fin R) ℝ} (hY : Y.PosSemidef) (t : Fin I_k) (u : Fin R) :
    mixtureMatrix h U_mat hY t u =
      genInner (Matrix.vecMulVec h h) (Matrix.vecMulVec (U_mat t) (U_mat t))
        (Matrix.vecMulVec (fun r ↦ psdEigenvectorMatrix hY r u)
          (fun r ↦ psdEigenvectorMatrix hY r u)) := by rfl

/-- Nonnegativity `0 ≤ W[t, u]` of every entry of `mixtureMatrix`. -/
theorem mixtureMatrix_nonneg {I_k R : ℕ} (h : Fin R → ℝ) (U_mat : Matrix (Fin I_k) (Fin R) ℝ)
    {Y : Matrix (Fin R) (Fin R) ℝ} (hY : Y.PosSemidef) (t : Fin I_k) (u : Fin R) :
    0 ≤ mixtureMatrix h U_mat hY t u := by
  rw [mixtureMatrix_apply]
  exact genInner_posSemidef_nonneg h (U_mat t) (vecMulVec_self_posSemidef _)

/-- Spectral expansion of `rowDist h U_mat Y s` across eigenvalues and `mixtureMatrix`. -/
theorem rowDist_eq_sum_eigenvalues_mixtureMatrix {I_k R : ℕ} (h : Fin R → ℝ)
    (U_mat : Matrix (Fin I_k) (Fin R) ℝ) {Y : Matrix (Fin R) (Fin R) ℝ}
    (hY : Y.PosSemidef) (s : Fin I_k) :
    rowDist h U_mat Y s = (rowNormConst h U_mat Y)⁻¹ *
      ∑ u : Fin R, psdEigenvalues hY u * mixtureMatrix h U_mat hY s u := by
  rw [rowDist_def, rowQuadWeight_def]
  conv_lhs => rhs; rw [psd_eq_sum_eigenvalues_vecMulVec hY]
  rw [genInner_sum_right]
  refine congrArg ((rowNormConst h U_mat Y)⁻¹ * ·) (Finset.sum_congr rfl fun u _ ↦ ?_)
  rw [genInner_smul_right, mixtureMatrix_apply]

/-- First-stage mixture weight vector `w[u] = C⁻¹ * λ_u * ∑_t W[t, u]`. -/
noncomputable def mixtureWeightVec {I_k R : ℕ} (h : Fin R → ℝ) (U_mat : Matrix (Fin I_k) (Fin R) ℝ)
    {Y : Matrix (Fin R) (Fin R) ℝ} (hY : Y.PosSemidef) : Fin R → ℝ :=
  fun u ↦ (rowNormConst h U_mat Y)⁻¹ * psdEigenvalues hY u *
    ∑ t : Fin I_k, mixtureMatrix h U_mat hY t u

/-- Definitional expansion of `mixtureWeightVec`. -/
theorem mixtureWeightVec_def {I_k R : ℕ} (h : Fin R → ℝ) (U_mat : Matrix (Fin I_k) (Fin R) ℝ)
    {Y : Matrix (Fin R) (Fin R) ℝ} (hY : Y.PosSemidef) :
    mixtureWeightVec h U_mat hY = fun u ↦ (rowNormConst h U_mat Y)⁻¹ * psdEigenvalues hY u *
      ∑ t : Fin I_k, mixtureMatrix h U_mat hY t u := by rfl

/-- Coordinatewise evaluation of `mixtureWeightVec`. -/
@[simp, grind =]
theorem mixtureWeightVec_apply {I_k R : ℕ} (h : Fin R → ℝ) (U_mat : Matrix (Fin I_k) (Fin R) ℝ)
    {Y : Matrix (Fin R) (Fin R) ℝ} (hY : Y.PosSemidef) (u : Fin R) :
    mixtureWeightVec h U_mat hY u = (rowNormConst h U_mat Y)⁻¹ * psdEigenvalues hY u *
      ∑ t : Fin I_k, mixtureMatrix h U_mat hY t u := by rfl

/-- Nonnegativity `0 ≤ w[u]` of every mixture component weight. -/
theorem mixtureWeightVec_nonneg {I_k R : ℕ} (h : Fin R → ℝ) (U_mat : Matrix (Fin I_k) (Fin R) ℝ)
    {Y : Matrix (Fin R) (Fin R) ℝ} (hY : Y.PosSemidef) (u : Fin R) :
    0 ≤ mixtureWeightVec h U_mat hY u := by
  rw [mixtureWeightVec_apply]
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (rowNormConst_nonneg hY))
    (psdEigenvalues_nonneg hY u)) (Finset.sum_nonneg fun t _ ↦ mixtureMatrix_nonneg h U_mat hY t u)

/-- Decomposes `rowDist h U_mat Y t` as the `w`-weighted mixture of column-normalized
probability vectors `W[:, u] / ∑_{t'} W[t', u]`. -/
theorem rowDist_eq_mixture_sum {I_k R : ℕ} (h : Fin R → ℝ) (U_mat : Matrix (Fin I_k) (Fin R) ℝ)
    {Y : Matrix (Fin R) (Fin R) ℝ} (hY : Y.PosSemidef) (t : Fin I_k) :
    rowDist h U_mat Y t = ∑ u : Fin R, mixtureWeightVec h U_mat hY u *
      (mixtureMatrix h U_mat hY t u / ∑ t' : Fin I_k, mixtureMatrix h U_mat hY t' u) := by
  rw [rowDist_eq_sum_eigenvalues_mixtureMatrix h U_mat hY t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [mixtureWeightVec_apply]
  by_cases hS : (∑ t' : Fin I_k, mixtureMatrix h U_mat hY t' u) = 0
  · have ht0 : mixtureMatrix h U_mat hY t u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun t' _ ↦
        mixtureMatrix_nonneg h U_mat hY t' u).mp hS t (Finset.mem_univ t)
    rw [hS, ht0]; ring
  · rw [mul_assoc ((rowNormConst h U_mat Y)⁻¹ * psdEigenvalues hY u),
      mul_div_cancel₀ _ hS, mul_assoc]

/-- Equality of normalizing constants between `q_{h, √Λ Vᵀ, Uᵀ U}` and `q_{h, U, Y}`. -/
theorem firstStage_rowNormConst_eq {I_k R : ℕ} (h : Fin R → ℝ)
    (U_mat : Matrix (Fin I_k) (Fin R) ℝ) {Y : Matrix (Fin R) (Fin R) ℝ} (hY : Y.PosSemidef) :
    rowNormConst h (psdScaledEigTranspose hY) (U_matᵀ * U_mat) = rowNormConst h U_mat Y := by
  rw [rowNormConst_def, rowNormConst_def, transpose_psdScaledEigTranspose_mul_self hY,
    genInner_comm_mid_right]

/-- Column sum `∑_t W[t, u]` equals `⟨h hᵀ, V[:, u] V[:, u]ᵀ, U_matᵀ * U_mat⟩`. -/
theorem sum_mixtureMatrix_col_eq {I_k R : ℕ} (h : Fin R → ℝ) (U_mat : Matrix (Fin I_k) (Fin R) ℝ)
    {Y : Matrix (Fin R) (Fin R) ℝ} (hY : Y.PosSemidef) (u : Fin R) :
    (∑ t : Fin I_k, mixtureMatrix h U_mat hY t u) =
      genInner (Matrix.vecMulVec h h) (Matrix.vecMulVec (fun r ↦ psdEigenvectorMatrix hY r u)
        (fun r ↦ psdEigenvectorMatrix hY r u)) (U_matᵀ * U_mat) := by
  simp_rw [mixtureMatrix_apply]
  rw [← genInner_sum_mid, ← transpose_mul_self_eq_sum_vecMulVec, genInner_comm_mid_right]

/-- First-stage distribution identity equating `mixtureWeightVec h U_mat hY u` with
`rowDist h (psdScaledEigTranspose hY) (U_matᵀ * U_mat) u`. -/
theorem mixtureWeightVec_eq_firstStage_rowDist {I_k R : ℕ} (h : Fin R → ℝ)
    (U_mat : Matrix (Fin I_k) (Fin R) ℝ) {Y : Matrix (Fin R) (Fin R) ℝ}
    (hY : Y.PosSemidef) (u : Fin R) :
    mixtureWeightVec h U_mat hY u = rowDist h (psdScaledEigTranspose hY) (U_matᵀ * U_mat) u := by
  rw [mixtureWeightVec_apply, sum_mixtureMatrix_col_eq, rowDist_def, firstStage_rowNormConst_eq,
    rowQuadWeight_def, vecMulVec_psdScaledEigTranspose_row, genInner_smul_mid, mul_assoc]

/-- Entrywise identity `W[t, u] = rowQuadWeight (V[:, u] ⊙ h) U_mat (Matrix.of 1) t`. -/
theorem mixtureMatrix_eq_secondStage_rowQuadWeight {I_k R : ℕ} (h : Fin R → ℝ)
    (U_mat : Matrix (Fin I_k) (Fin R) ℝ) {Y : Matrix (Fin R) (Fin R) ℝ}
    (hY : Y.PosSemidef) (t : Fin I_k) (u : Fin R) :
    mixtureMatrix h U_mat hY t u =
      rowQuadWeight (fun r ↦ psdEigenvectorMatrix hY r u * h r) U_mat (Matrix.of 1) t := by
  simp only [mixtureMatrix_apply, rowQuadWeight_def, genInner_apply, Matrix.vecMulVec_apply,
    Matrix.of_apply, Pi.one_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Column sum `∑_{t'} W[t', u]` equals `rowNormConst (V[:, u] ⊙ h) U_mat (Matrix.of 1)`. -/
theorem sum_mixtureMatrix_col_eq_secondStage_rowNormConst {I_k R : ℕ} (h : Fin R → ℝ)
    (U_mat : Matrix (Fin I_k) (Fin R) ℝ) {Y : Matrix (Fin R) (Fin R) ℝ}
    (hY : Y.PosSemidef) (u : Fin R) :
    (∑ t' : Fin I_k, mixtureMatrix h U_mat hY t' u) =
      rowNormConst (fun r ↦ psdEigenvectorMatrix hY r u * h r) U_mat (Matrix.of 1) := by
  simp_rw [mixtureMatrix_eq_secondStage_rowQuadWeight, ← rowNormConst_eq_sum_rowQuadWeight]

/-- Second-stage conditional distribution identity: whenever `u` has positive first-stage
probability `0 < rowDist h (psdScaledEigTranspose hY) (U_matᵀ * U_mat) u`, the second-stage
normalizing constant for `tilde_h = fun r ↦ psdEigenvectorMatrix hY r u * h r` is positive and
`W[t, u] / ∑_{t'} W[t', u] = rowDist tilde_h U_mat (Matrix.of 1) t`. -/
theorem secondStage_conditional_eq_rowDist {I_k R : ℕ} {h : Fin R → ℝ}
    {U_mat : Matrix (Fin I_k) (Fin R) ℝ} {Y : Matrix (Fin R) (Fin R) ℝ}
    (hY : Y.PosSemidef) {u : Fin R}
    (hu : 0 < rowDist h (psdScaledEigTranspose hY) (U_matᵀ * U_mat) u) (t : Fin I_k) :
    let tilde_h : Fin R → ℝ := fun r ↦ psdEigenvectorMatrix hY r u * h r
    0 < rowNormConst tilde_h U_mat (Matrix.of 1) ∧
      mixtureMatrix h U_mat hY t u / (∑ t' : Fin I_k, mixtureMatrix h U_mat hY t' u) =
        rowDist tilde_h U_mat (Matrix.of 1) t := by
  intro tilde_h
  have hS_ne : (∑ t' : Fin I_k, mixtureMatrix h U_mat hY t' u) ≠ 0 := fun hS ↦ by
    have hw : mixtureWeightVec h U_mat hY u = 0 := by rw [mixtureWeightVec_apply, hS, mul_zero]
    rw [mixtureWeightVec_eq_firstStage_rowDist] at hw
    exact hu.ne' hw
  have hS_nonneg : 0 ≤ ∑ t' : Fin I_k, mixtureMatrix h U_mat hY t' u :=
    Finset.sum_nonneg fun t' _ ↦ mixtureMatrix_nonneg h U_mat hY t' u
  refine ⟨sum_mixtureMatrix_col_eq_secondStage_rowNormConst h U_mat hY u ▸
    lt_of_le_of_ne hS_nonneg (Ne.symm hS_ne), ?_⟩
  rw [mixtureMatrix_eq_secondStage_rowQuadWeight,
    sum_mixtureMatrix_col_eq_secondStage_rowNormConst, rowDist_def, div_eq_inv_mul]

/-- Commutativity `h ⊙ V[:, u] = V[:, u] ⊙ h` for the second-stage projected history vector. -/
theorem secondStage_tildeH_comm {R : ℕ} (h : Fin R → ℝ) {Y : Matrix (Fin R) (Fin R) ℝ}
    (hY : Y.PosSemidef) (u : Fin R) :
    (fun r ↦ h r * psdEigenvectorMatrix hY r u) = fun r ↦ psdEigenvectorMatrix hY r u * h r :=
  funext fun r ↦ mul_comm (h r) (psdEigenvectorMatrix hY r u)

/-- Positivity of the second-stage normalizing constant on the support of the first-stage PMF. -/
theorem secondStage_rowNormConst_pos_of_mem_support {I_k R : ℕ} {h : Fin R → ℝ}
    {U_mat : Matrix (Fin I_k) (Fin R) ℝ} {Y : Matrix (Fin R) (Fin R) ℝ}
    (hY : Y.PosSemidef) (hGk : (U_matᵀ * U_mat).PosSemidef)
    (hC1 : 0 < rowNormConst h (psdScaledEigTranspose hY) (U_matᵀ * U_mat))
    (u : Fin R) (hu : u ∈ (rowDistPMF hGk hC1).support) :
    0 < rowNormConst (fun r ↦ psdEigenvectorMatrix hY r u * h r) U_mat (Matrix.of 1) := by
  have hne : ENNReal.ofReal (rowDist h (psdScaledEigTranspose hY) (U_matᵀ * U_mat) u) ≠ 0 := by
    simpa only [PMF.mem_support_iff, rowDistPMF_apply] using hu
  have hu_pos : 0 < rowDist h (psdScaledEigTranspose hY) (U_matᵀ * U_mat) u :=
    ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hne)
  exact (secondStage_conditional_eq_rowDist hY (t := ⟨0, by
    by_contra hI0
    have hI_eq : I_k = 0 := Nat.eq_zero_of_not_pos hI0
    subst hI_eq
    simp [rowDist_def, rowQuadWeight_def, genInner_apply] at hu_pos⟩) hu_pos).1

/-- **Two-stage spectral mixture sampling identity**: composing the first-stage eigenvector draw
`rowDistPMF hGk hC1` with the second-stage rank-1 row draw via `PMF.bindOnSupport` recovers
`rowDistPMF hY hC`. -/
theorem twoStage_bindOnSupport_eq_rowDistPMF {I_k R : ℕ} {h : Fin R → ℝ}
    {U_mat : Matrix (Fin I_k) (Fin R) ℝ} {Y : Matrix (Fin R) (Fin R) ℝ}
    (hY : Y.PosSemidef) (hC : 0 < rowNormConst h U_mat Y) :
    let hGk : (U_matᵀ * U_mat).PosSemidef := posSemidef_transpose_mul_self U_mat
    let hC1 : 0 < rowNormConst h (psdScaledEigTranspose hY) (U_matᵀ * U_mat) :=
      lt_of_lt_of_eq hC (firstStage_rowNormConst_eq h U_mat hY).symm
    PMF.bindOnSupport (rowDistPMF hGk hC1)
      (fun u hu ↦ rowDistPMF allOnes_posSemidef
        (secondStage_rowNormConst_pos_of_mem_support hY hGk hC1 u hu)) =
      rowDistPMF hY hC := by
  intro hGk hC1
  ext t
  rw [PMF.bindOnSupport_apply, tsum_fintype, rowDistPMF_apply, rowDist_eq_mixture_sum h U_mat hY t]
  have hterm_nonneg (u : Fin R) :
      0 ≤ mixtureWeightVec h U_mat hY u *
        (mixtureMatrix h U_mat hY t u / ∑ t' : Fin I_k, mixtureMatrix h U_mat hY t' u) :=
    mul_nonneg (mixtureWeightVec_nonneg h U_mat hY u)
      (div_nonneg (mixtureMatrix_nonneg h U_mat hY t u)
        (Finset.sum_nonneg fun t' _ ↦ mixtureMatrix_nonneg h U_mat hY t' u))
  rw [ENNReal.ofReal_sum_of_nonneg fun u _ ↦ hterm_nonneg u]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs with h0
  · rw [mul_zero]
    have hw_le : mixtureWeightVec h U_mat hY u ≤ 0 := by
      rw [rowDistPMF_apply, ← mixtureWeightVec_eq_firstStage_rowDist, ENNReal.ofReal_eq_zero] at h0
      exact h0
    have hw0 : mixtureWeightVec h U_mat hY u = 0 :=
      le_antisymm hw_le (mixtureWeightVec_nonneg h U_mat hY u)
    rw [hw0, zero_mul, ENNReal.ofReal_zero]
  · have hu_pos : 0 < rowDist h (psdScaledEigTranspose hY) (U_matᵀ * U_mat) u := by
      rw [rowDistPMF_apply] at h0; exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h0)
    have h1 : rowDistPMF hGk hC1 u = ENNReal.ofReal (mixtureWeightVec h U_mat hY u) := by
      rw [rowDistPMF_apply, mixtureWeightVec_eq_firstStage_rowDist]
    have h2 : rowDistPMF allOnes_posSemidef
        (secondStage_rowNormConst_pos_of_mem_support hY hGk hC1 u h0) t =
        ENNReal.ofReal
          (mixtureMatrix h U_mat hY t u / ∑ t', mixtureMatrix h U_mat hY t' u) := by
      rw [rowDistPMF_apply, (secondStage_conditional_eq_rowDist hY hu_pos t).2]
    rw [h1, h2, ← ENNReal.ofReal_mul (mixtureWeightVec_nonneg h U_mat hY u)]

/-! ### 5. Non-degenerate concrete rank-2 witness -/

private lemma witness_forall_fin2_pi (P : (∀ _k : Fin 2, Fin 2) → Prop)
    (h00 : P ![0, 0]) (h01 : P ![0, 1]) (h10 : P ![1, 0]) (h11 : P ![1, 1]) :
    ∀ s : ∀ _k : Fin 2, Fin 2, P s := by
  intro s
  have huniv : (Finset.univ : Finset (∀ _k : Fin 2, Fin 2)) =
      {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by decide
  have hmem : s ∈ ({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset _) := huniv ▸ Finset.mem_univ s
  rcases Finset.mem_insert.mp hmem with rfl | hmem
  · exact h00
  · rcases Finset.mem_insert.mp hmem with rfl | hmem
    · exact h01
    · rcases Finset.mem_insert.mp hmem with rfl | hmem
      · exact h10
      · rw [Finset.mem_singleton.mp hmem]; exact h11

/-- Non-degenerate rank-2 witness (`N = 2`, `R = 2`, `I = ![2, 2]`,
`U₀ = Matrix.of ![![1, 2], ![2, -1]]`, `U₁ = Matrix.of ![![1, 4], ![2, -2]]`) verifying
`malik2022_conditional_leverage`, `krpSequentialPMF_eq_rowLeveragePMF`, non-uniform mode-1
conditional probabilities (`17 / 25` and `8 / 25`), and `twoStage_bindOnSupport_eq_rowDistPMF`. -/
theorem conditional_leverage_rank_two_witness :
    let U : ∀ _k : Fin 2, Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.of ![![1, 2], ![2, -1]], Matrix.of ![![1, 4], ![2, -2]]]
    have hA : krpFin U ≠ 0 := fun h ↦ by
      have h0 : krpFin U ![0, 0] 0 = 0 := by rw [h]; rfl
      norm_num [krpFin_apply, U, Fin.prod_univ_two] at h0
    let s_lt1 : KRPPrefix (fun _ : Fin 2 ↦ 2) 1 := prefixSnoc (by decide : 0 < 2) prefixZero 0
    let h1 : Fin 2 → ℝ := krpHistory U s_lt1
    let Y1 : Matrix (Fin 2) (Fin 2) ℝ := krpFutureGram U 1
    let hY1 : Y1.PosSemidef := krpFutureGram_posSemidef U 1
    rowNormConst (krpHistory U prefixZero) (U 0) (krpFutureGram U 0) = 2 ∧
      krpCondProb hA 0 prefixZero 0 = 1 / 2 ∧
      krpPrefixProb hA s_lt1 = 1 / 2 ∧
      0 < rowNormConst h1 (U 1) Y1 ∧
      krpCondProb hA 1 s_lt1 0 = 17 / 25 ∧
      krpCondProb hA 1 s_lt1 1 = 8 / 25 ∧
      rowDist h1 (U 1) Y1 0 = 17 / 25 ∧
      rowDist h1 (U 1) Y1 1 = 8 / 25 ∧
      krpSequentialPMF hA = rowLeveragePMF hA ∧
      (∃ (hC1 : 0 < rowNormConst h1 (U 1) Y1)
          (hC1' : 0 < rowNormConst h1 (psdScaledEigTranspose hY1) ((U 1)ᵀ * U 1)),
        PMF.bindOnSupport (rowDistPMF (posSemidef_transpose_mul_self (U 1)) hC1')
          (fun u hu ↦ rowDistPMF allOnes_posSemidef
            (secondStage_rowNormConst_pos_of_mem_support hY1
              (posSemidef_transpose_mul_self (U 1)) hC1' u hu)) =
          rowDistPMF hY1 hC1) := by
  intro U hA s_lt1 h1 Y1 hY1
  obtain ⟨_, _, hrank, h00, h01, _, _, _⟩ := krpFin_rank_two_witness
  change (krpFin U).rank = 2 at hrank
  change rowLeverageScore (krpFin U) ![0, 0] = 17 / 25 at h00
  change rowLeverageScore (krpFin U) ![0, 1] = 8 / 25 at h01
  have hC0 : rowNormConst (krpHistory U prefixZero) (U 0) (krpFutureGram U 0) = 2 := by
    have h := rowNormConst_zero_eq_rank U (by decide : 0 < 2)
    change rowNormConst (krpHistory U prefixZero) (U 0) (krpFutureGram U 0) = _ at h
    rw [h, hrank]; norm_num
  have hp_s1 : krpPrefixProb hA s_lt1 = 1 / 2 := by
    rw [krpPrefixProb_def]
    have hp00 : prefixProj 1 (![0, 0] : Fin 2 → Fin 2) = s_lt1 := by
      ext ⟨a, ha⟩; have ha0 : a = 0 := Fin.ext (Nat.lt_one_iff.mp ha); subst ha0
      simp [prefixProj_apply, s_lt1, prefixSnoc]
    have hp01 : prefixProj 1 (![0, 1] : Fin 2 → Fin 2) = s_lt1 := by
      ext ⟨a, ha⟩; have ha0 : a = 0 := Fin.ext (Nat.lt_one_iff.mp ha); subst ha0
      simp [prefixProj_apply, s_lt1, prefixSnoc]
    have hp10 : prefixProj 1 (![1, 0] : Fin 2 → Fin 2) ≠ s_lt1 := fun h ↦ by
      have h0 := congrFun h ⟨0, by decide⟩
      simp [prefixProj_apply, s_lt1, prefixSnoc] at h0
    have hp11 : prefixProj 1 (![1, 1] : Fin 2 → Fin 2) ≠ s_lt1 := fun h ↦ by
      have h0 := congrFun h ⟨0, by decide⟩
      simp [prefixProj_apply, s_lt1, prefixSnoc] at h0
    have hfilt : Finset.univ.filter (fun s : ∀ _k : Fin 2, Fin 2 ↦ prefixProj 1 s = s_lt1) =
        {![0, 0], ![0, 1]} := by
      ext s; revert s
      refine witness_forall_fin2_pi _ ?_ ?_ ?_ ?_
      · simp [hp00]
      · simp [hp01]
      · simp [hp10]
      · simp [hp11]
    have hne01 : (![0, 0] : ∀ _k : Fin 2, Fin 2) ≠ ![0, 1] := by decide
    rw [hfilt, Finset.sum_pair hne01, rowLeveragePMF_toReal, rowLeveragePMF_toReal, h00, h01, hrank]
    norm_num
  have hcond0 : krpCondProb hA 0 prefixZero 0 = 1 / 2 := by
    rw [krpCondProb_def, krpPrefixProb_zero]
    change krpPrefixProb hA s_lt1 / 1 = 1 / 2; rw [hp_s1]; norm_num
  have hp1_pos : 0 < krpPrefixProb hA s_lt1 := by rw [hp_s1]; norm_num
  obtain ⟨hC1_pos, hmalik0⟩ := malik2022_conditional_leverage hA 1 hp1_pos 0
  obtain ⟨_, hmalik1⟩ := malik2022_conditional_leverage hA 1 hp1_pos 1
  have hsnoc10 : prefixSnoc (by decide : 1 < 2) s_lt1 0 = prefixProj 2 (![0, 0] : Fin 2 → Fin 2) :=
    by ext ⟨a, _⟩; fin_cases a <;> simp [prefixProj_apply, s_lt1, prefixSnoc]
  have hsnoc11 : prefixSnoc (by decide : 1 < 2) s_lt1 1 = prefixProj 2 (![0, 1] : Fin 2 → Fin 2) :=
    by ext ⟨a, _⟩; fin_cases a <;> simp [prefixProj_apply, s_lt1, prefixSnoc]
  have hcond10 : krpCondProb hA 1 s_lt1 0 = 17 / 25 := by
    rw [krpCondProb_def]
    change krpPrefixProb hA (prefixSnoc (by decide : 1 < 2) s_lt1 0) / krpPrefixProb hA s_lt1 = _
    rw [hsnoc10, krpPrefixProb_full, rowLeveragePMF_toReal, h00, hrank, hp_s1]; norm_num
  have hcond11 : krpCondProb hA 1 s_lt1 1 = 8 / 25 := by
    rw [krpCondProb_def]
    change krpPrefixProb hA (prefixSnoc (by decide : 1 < 2) s_lt1 1) / krpPrefixProb hA s_lt1 = _
    rw [hsnoc11, krpPrefixProb_full, rowLeveragePMF_toReal, h01, hrank, hp_s1]; norm_num
  refine ⟨hC0, hcond0, hp_s1, hC1_pos, hcond10, hcond11, hmalik0 ▸ hcond10, hmalik1 ▸ hcond11,
    krpSequentialPMF_eq_rowLeveragePMF hA, ⟨hC1_pos,
      lt_of_lt_of_eq hC1_pos (firstStage_rowNormConst_eq h1 (U 1) hY1).symm,
      twoStage_bindOnSupport_eq_rowDistPMF hY1 hC1_pos⟩⟩

end Papers.arxiv_2301_12584
