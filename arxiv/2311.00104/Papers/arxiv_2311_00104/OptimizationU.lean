module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Sundar Aditya, Bruno Clerckx,
   "Multi-functional OFDM Signal Design for Integrated Sensing, Communications, and Power
   Transfer", arXiv:2311.00104 (v1), https://arxiv.org/abs/2311.00104. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00104.ChannelMatrices
public import Papers.arxiv_2311_00104.PoweringMoments
public import Papers.arxiv_2311_00104.SensingAndComm
public import Papers.arxiv_2311_00104.SignalModel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Optimization Subproblem for `(U, σ)` and ADMM Rank-1 Extraction

This module formalizes the `U`-subproblem of the ADMM-SCA-PSCA waveform design algorithm from
`RadComPow_double_column.tex` (§III-B.2 and Algorithms 2–3) under standard Lean axioms:
* DC splitting of `-z_DC(P, U)` (`zDC_split_in_U`), convexity (`convexOn_zDCConvexPartInU`,
  `convexOn_zDCNonNegQuadLinearInU`), linearizer `gradU_J`, global upper bound
  `neg_zDC_le_neg_TaylorU`, and `convexOn_neg_zDC_TaylorU`;
* scalar sensing reduction `aISPLDRadicalScalar`, strict antitonicity, and equivalence
  `aISPLDMat_le_iff_diagSq_ge`;
* PSCA Cauchy–Schwarz bound (`psca_cauchy_schwarz_ge`, `psca_cauchy_schwarz_eq_iff`), convexity
  of `(P8)` (`convex_feasibleSetP8`, `convexOn_objP8`), and Algorithm 3 rank-1 extraction
  (`posSemidef_rank_one_eq_vecMulVec`, `admm_rank1_extraction`);
* Source discrepancy witnesses (`zDC_TaylorU_typo_counterexample`, `gradU_J_typo_counterexample`,
  `r_l_typo_counterexample`, `psca_norm_typo_counterexample`).
-/

public section
noncomputable section

namespace Papers.arxiv_2311_00104

open Matrix Finset
open scoped NNReal

/-! ### Private Convexity and Rank-2 Matrix Helpers -/

private lemma convex_isSymm (ι : Type*) : Convex ℝ {S : Matrix ι ι ℝ | S.IsSymm} :=
  fun _ h₁ _ h₂ a b _ _ _ ↦ (h₁.smul a).add (h₂.smul b)

private lemma convexOn_affine_sq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Set E) (hs : Convex ℝ s) (L : E →ₗ[ℝ] ℝ) (c : ℝ) :
    ConvexOn ℝ s (fun x ↦ (c + L x) ^ 2) := by
  refine ⟨hs, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only; simp only [map_add, map_smul, smul_eq_mul]
  have hdiff : (a + b) * (a * (c + L x) ^ 2 + b * (c + L y) ^ 2) -
      ((a + b) * c + a * L x + b * L y) ^ 2 = a * b * (L x - L y) ^ 2 := by ring
  rw [hab, one_mul, one_mul] at hdiff
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (L x - L y))]

private def traceMulLin {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ →ₗ[ℝ] ℝ where
  toFun U := (A * U).trace
  map_add' U V := by rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' c U := by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl

private def quadFormLin {ι : Type*} [Fintype ι] (u v : ι → ℝ) : Matrix ι ι ℝ →ₗ[ℝ] ℝ where
  toFun S := u ⬝ᵥ (S *ᵥ v)
  map_add' S₁ S₂ := by rw [Matrix.add_mulVec, dotProduct_add]
  map_smul' c S := by rw [Matrix.smul_mulVec, dotProduct_smul]; rfl

private def offDiagBlockLin (ι : Type*) : Matrix ι ι ℝ →ₗ[ℝ] Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ where
  toFun U := Matrix.fromBlocks 0 U U 0
  map_add' U V := by ext (i | i) (j | j) <;> simp
  map_smul' c U := by ext (i | i) (j | j) <;> simp

private lemma isSymm_offDiagBlock {ι : Type*} {U : Matrix ι ι ℝ} (hU : U.IsSymm) :
    (offDiagBlockLin ι U).IsSymm := by
  ext (i | i) (j | j) <;> simp [offDiagBlockLin, hU.apply]

private lemma vecMulVec_mul_eq {ι : Type*} [Fintype ι] (x y : ι → ℝ) (S : Matrix ι ι ℝ) :
    Matrix.vecMulVec x y * S = Matrix.vecMulVec x (Sᵀ *ᵥ y) := by
  ext i k; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma vecMulVec_mul_vecMulVec {ι : Type*} [Fintype ι] (x y z w : ι → ℝ) :
    Matrix.vecMulVec x y * Matrix.vecMulVec z w = (y ⬝ᵥ z) • Matrix.vecMulVec x w := by
  ext i k; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_mulVec_symm {ι : Type*} [Fintype ι] (u v : ι → ℝ)
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) : u ⬝ᵥ (S *ᵥ v) = v ⬝ᵥ (S *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hS.apply]; ring

private lemma trace_rank2_mul_symm_sq {ι : Type*} [Fintype ι] (u v : ι → ℝ)
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) :
    ((Matrix.vecMulVec u u + Matrix.vecMulVec v v) * S *
      (Matrix.vecMulVec u u + Matrix.vecMulVec v v) * S).trace =
      (u ⬝ᵥ (S *ᵥ u)) ^ 2 + 2 * (u ⬝ᵥ (S *ᵥ v)) ^ 2 + (v ⬝ᵥ (S *ᵥ v)) ^ 2 := by
  have h1 : ∀ a b : ι → ℝ,
      (Matrix.vecMulVec a a * S * Matrix.vecMulVec b b * S).trace = (a ⬝ᵥ (S *ᵥ b)) ^ 2 :=
    fun a b ↦ by
      rw [vecMulVec_mul_eq, hS.eq, vecMulVec_mul_vecMulVec, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul, vecMulVec_mul_eq, hS.eq, show (Matrix.vecMulVec a (S *ᵥ b)).trace =
          a ⬝ᵥ (S *ᵥ b) by simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct],
        dotProduct_comm, dotProduct_mulVec_symm b a hS, sq]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  rw [h1 u u, h1 u v, h1 v u, h1 v v, dotProduct_mulVec_symm v u hS]; ring

private lemma convexOn_trace_rank2_mul_symm {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    ConvexOn ℝ {S : Matrix ι ι ℝ | S.IsSymm}
      (fun S ↦ ((Matrix.vecMulVec u u + Matrix.vecMulVec v v) * S *
        (Matrix.vecMulVec u u + Matrix.vecMulVec v v) * S).trace) := by
  refine ⟨convex_isSymm ι, fun S₁ h₁ S₂ h₂ a b ha hb hab ↦ ?_⟩
  dsimp only; rw [smul_eq_mul, smul_eq_mul, trace_rank2_mul_symm_sq u v h₁,
    trace_rank2_mul_symm_sq u v h₂,
    trace_rank2_mul_symm_sq u v (convex_isSymm ι h₁ h₂ ha hb hab)]
  have h1 := (convexOn_affine_sq _ (convex_isSymm ι) (quadFormLin u u) 0).2 h₁ h₂ ha hb hab
  have h2 := (convexOn_affine_sq _ (convex_isSymm ι) (quadFormLin u v) 0).2 h₁ h₂ ha hb hab
  have h3 := (convexOn_affine_sq _ (convex_isSymm ι) (quadFormLin v v) 0).2 h₁ h₂ ha hb hab
  simp only [quadFormLin, LinearMap.coe_mk, AddHom.coe_mk, zero_add, smul_eq_mul] at h1 h2 h3
  linarith

/-! ### 1. DC Decomposition of `-z_DC(P, U)` in `U` and Linearizer `J^{(t)}` -/

section DCDecomposition

/-- Convex part of `-z_DC(P, U)` in `U` (negative quadratic data/ECP terms negated). -/
def zDCConvexPartInU (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₄ : ℝ)
    (U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) : ℝ :=
  (3 * k₄ / 4) *
    ((∑ n ∈ Finset.Ico K_G (K + K_G), 2 *
      ((AData K a (n - K_G) * U * AData K a (n - K_G) * U).trace +
        (ADataTilde K a (n - K_G) * U * ADataTilde K a (n - K_G) * U).trace)) +
    ∑ n ∈ Finset.range K_G, 2 *
      ((ECP K K_G a n * U * (ECP K K_G a n)ᵀ * U).trace +
        (ECPTilde K K_G a n * U * (ECPTilde K K_G a n)ᵀ * U).trace))

/-- Definitional unfolding of `zDCConvexPartInU`. -/
theorem zDCConvexPartInU_def (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₄ : ℝ)
    (U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    zDCConvexPartInU K K_G a k₄ U = (3 * k₄ / 4) *
      ((∑ n ∈ Finset.Ico K_G (K + K_G), 2 *
        ((AData K a (n - K_G) * U * AData K a (n - K_G) * U).trace +
          (ADataTilde K a (n - K_G) * U * ADataTilde K a (n - K_G) * U).trace)) +
      ∑ n ∈ Finset.range K_G, 2 *
        ((ECP K K_G a n * U * (ECP K K_G a n)ᵀ * U).trace +
          (ECPTilde K K_G a n * U * (ECPTilde K K_G a n)ᵀ * U).trace)) := by rfl

/-- `U`-dependent convex part of `+z_DC(P, U)` coming from the CP-duration terms. -/
def zDCNonNegQuadLinearInU (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) : ℝ :=
  ∑ n ∈ Finset.range K_G,
    let B := BCP K K_G a n; let B₁ := BCP1 K K_G a n; let B₂ := BCP2 K K_G a n
    let D := DCP K K_G a n; let BT := BCPTilde K K_G a n
    let B₁T := BCP1Tilde K K_G a n; let B₂T := BCP2Tilde K K_G a n; let DT := DCPTilde K K_G a n
    k₂ * (2 * (D * U).trace) + (3 * k₄ / 4) *
      ((B * P + 2 • (D * U)).trace ^ 2 + 4 * σnP * (2 * (D * U).trace) +
        4 * (D * U * D * U + B₁ * U * B₂ * U).trace +
        4 * (B₁ * P * D * U + B₂ * P * Dᵀ * U + B₁ * U * Dᵀ * P + B₂ * U * D * P).trace +
        ((BT * P + 2 • (DT * U)).trace ^ 2 + 4 * σnP * (2 * (DT * U).trace) +
          4 * (DT * U * DT * U + B₁T * U * B₂T * U).trace +
          4 * (B₁T * P * DT * U + B₂T * P * DTᵀ * U +
            B₁T * U * DTᵀ * P + B₂T * U * DT * P).trace))

/-- Definitional unfolding of `zDCNonNegQuadLinearInU`. -/
theorem zDCNonNegQuadLinearInU_def (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    zDCNonNegQuadLinearInU K K_G a k₂ k₄ σnP P U = ∑ n ∈ Finset.range K_G,
      let B := BCP K K_G a n; let B₁ := BCP1 K K_G a n; let B₂ := BCP2 K K_G a n
      let D := DCP K K_G a n; let BT := BCPTilde K K_G a n
      let B₁T := BCP1Tilde K K_G a n; let B₂T := BCP2Tilde K K_G a n
      let DT := DCPTilde K K_G a n
      k₂ * (2 * (D * U).trace) + (3 * k₄ / 4) *
        ((B * P + 2 • (D * U)).trace ^ 2 + 4 * σnP * (2 * (D * U).trace) +
          4 * (D * U * D * U + B₁ * U * B₂ * U).trace +
          4 * (B₁ * P * D * U + B₂ * P * Dᵀ * U + B₁ * U * Dᵀ * P + B₂ * U * D * P).trace +
          ((BT * P + 2 • (DT * U)).trace ^ 2 + 4 * σnP * (2 * (DT * U).trace) +
            4 * (DT * U * DT * U + B₁T * U * B₂T * U).trace +
            4 * (B₁T * P * DT * U + B₂T * P * DTᵀ * U +
              B₁T * U * DTᵀ * P + B₂T * U * DT * P).trace)) := by rfl

/-- Terms of `z_DC(P, U)` independent of `U`. -/
def zDCConstInU (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) : ℝ :=
  (∑ n ∈ Finset.range K_G,
    let B := BCP K K_G a n; let B₁ := BCP1 K K_G a n; let B₂ := BCP2 K K_G a n
    let D := DCP K K_G a n; let BT := BCPTilde K K_G a n
    let B₁T := BCP1Tilde K K_G a n; let B₂T := BCP2Tilde K K_G a n; let DT := DCPTilde K K_G a n
    k₂ * ((B * P).trace + σnP) + (3 * k₄ / 4) *
      (4 * σnP * (B * P).trace + 2 * (B₁ * P * B₁ * P + B₂ * P * B₂ * P).trace +
        4 * (D * P * Dᵀ * P).trace + 2 * σnP ^ 2 +
        (4 * σnP * (BT * P).trace + 2 * (B₁T * P * B₁T * P + B₂T * P * B₂T * P).trace +
          4 * (DT * P * DTᵀ * P).trace + 2 * σnP ^ 2))) +
  ∑ n ∈ Finset.Ico K_G (K + K_G),
    let A := AData K a (n - K_G); let AT := ADataTilde K a (n - K_G)
    k₂ * zData2 K a σnP (n - K_G) P + (3 * k₄ / 4) *
      ((A * P).trace ^ 2 + 4 * σnP * (A * P).trace + 2 * (A * P * A * P).trace + 2 * σnP ^ 2 +
        ((AT * P).trace ^ 2 + 4 * σnP * (AT * P).trace +
          2 * (AT * P * AT * P).trace + 2 * σnP ^ 2))

/-- Definitional unfolding of `zDCConstInU`. -/
theorem zDCConstInU_def (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    zDCConstInU K K_G a k₂ k₄ σnP P =
      (∑ n ∈ Finset.range K_G,
        let B := BCP K K_G a n; let B₁ := BCP1 K K_G a n; let B₂ := BCP2 K K_G a n
        let D := DCP K K_G a n; let BT := BCPTilde K K_G a n
        let B₁T := BCP1Tilde K K_G a n; let B₂T := BCP2Tilde K K_G a n
        let DT := DCPTilde K K_G a n
        k₂ * ((B * P).trace + σnP) + (3 * k₄ / 4) *
          (4 * σnP * (B * P).trace + 2 * (B₁ * P * B₁ * P + B₂ * P * B₂ * P).trace +
            4 * (D * P * Dᵀ * P).trace + 2 * σnP ^ 2 +
            (4 * σnP * (BT * P).trace + 2 * (B₁T * P * B₁T * P + B₂T * P * B₂T * P).trace +
              4 * (DT * P * DTᵀ * P).trace + 2 * σnP ^ 2))) +
      ∑ n ∈ Finset.Ico K_G (K + K_G),
        let A := AData K a (n - K_G); let AT := ADataTilde K a (n - K_G)
        k₂ * zData2 K a σnP (n - K_G) P + (3 * k₄ / 4) *
          ((A * P).trace ^ 2 + 4 * σnP * (A * P).trace + 2 * (A * P * A * P).trace + 2 * σnP ^ 2 +
            ((AT * P).trace ^ 2 + 4 * σnP * (AT * P).trace +
              2 * (AT * P * AT * P).trace + 2 * σnP ^ 2)) := by rfl

private def cp4U (K K_G : ℕ) {L : ℕ} (c : Fin L → ℂ) (n : ℕ) (σnP : ℝ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) : ℝ :=
  let B := BCP K K_G c n; let B₁ := BCP1 K K_G c n; let B₂ := BCP2 K K_G c n
  let D := DCP K K_G c n
  (B * P + 2 • (D * U)).trace ^ 2 + 4 * σnP * (2 * (D * U).trace) +
    4 * (D * U * D * U + B₁ * U * B₂ * U).trace +
    4 * (B₁ * P * D * U + B₂ * P * Dᵀ * U + B₁ * U * Dᵀ * P + B₂ * U * D * P).trace

private def cp4Const (K K_G : ℕ) {L : ℕ} (c : Fin L → ℂ) (n : ℕ) (σnP : ℝ)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) : ℝ :=
  let B := BCP K K_G c n; let B₁ := BCP1 K K_G c n; let B₂ := BCP2 K K_G c n
  let D := DCP K K_G c n
  4 * σnP * (B * P).trace + 2 * (B₁ * P * B₁ * P + B₂ * P * B₂ * P).trace +
    4 * (D * P * Dᵀ * P).trace + 2 * σnP ^ 2

private lemma zCP4_split (K K_G : ℕ) {L : ℕ} (c : Fin L → ℂ) (n : ℕ) (σnP : ℝ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    zCP4 K K_G c σnP n P U = cp4U K K_G c n σnP P U + cp4Const K K_G c n σnP P -
      2 * (ECP K K_G c n * U * (ECP K K_G c n)ᵀ * U).trace := by
  simp only [zCP4_def, cp4U, cp4Const, two_nsmul, Matrix.trace_add]; ring

/-- Exact DC decomposition of `-z_DC(P, U)` into concave (`-zDCNonNegQuadLinearInU`), convex
(`+zDCConvexPartInU`), and `U`-constant (`-zDCConstInU`) parts. -/
theorem zDC_split_in_U (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    -zDC K K_G a k₂ k₄ σnP P U =
      -(zDCNonNegQuadLinearInU K K_G a k₂ k₄ σnP P U) +
        zDCConvexPartInU K K_G a k₄ U - zDCConstInU K K_G a k₂ k₄ σnP P := by
  rw [zDC_def, zDCNonNegQuadLinearInU_def, zDCConvexPartInU_def, zDCConstInU_def]
  have hCP : ∀ n, k₂ * zCP2 K K_G a σnP n P U +
      (3 * k₄ / 4) * (zCP4 K K_G a σnP n P U + zCP4Tilde K K_G a σnP n P U) =
      (k₂ * (2 * (DCP K K_G a n * U).trace) + (3 * k₄ / 4) *
        (cp4U K K_G a n σnP P U + cp4U K K_G (aTildeVec a) n σnP P U)) -
      (3 * k₄ / 4) * (2 * ((ECP K K_G a n * U * (ECP K K_G a n)ᵀ * U).trace +
        (ECPTilde K K_G a n * U * (ECPTilde K K_G a n)ᵀ * U).trace)) +
      (k₂ * ((BCP K K_G a n * P).trace + σnP) + (3 * k₄ / 4) *
        (cp4Const K K_G a n σnP P + cp4Const K K_G (aTildeVec a) n σnP P)) := fun n ↦ by
    rw [zCP2_def, zCP4Tilde_def, zCP4_split, zCP4_split, ECPTilde_def, Matrix.trace_add,
      Matrix.trace_smul, nsmul_eq_mul, Nat.cast_ofNat]; ring
  have hData : ∀ n, k₂ * zData2 K a σnP (n - K_G) P +
      (3 * k₄ / 4) * (zData4 K a σnP (n - K_G) P U + zData4Tilde K a σnP (n - K_G) P U) =
      -(3 * k₄ / 4 * (2 * ((AData K a (n - K_G) * U * AData K a (n - K_G) * U).trace +
        (ADataTilde K a (n - K_G) * U * ADataTilde K a (n - K_G) * U).trace))) +
      (k₂ * zData2 K a σnP (n - K_G) P + (3 * k₄ / 4) *
        ((AData K a (n - K_G) * P).trace ^ 2 + 4 * σnP * (AData K a (n - K_G) * P).trace +
          2 * (AData K a (n - K_G) * P * AData K a (n - K_G) * P).trace + 2 * σnP ^ 2 +
          ((ADataTilde K a (n - K_G) * P).trace ^ 2 +
            4 * σnP * (ADataTilde K a (n - K_G) * P).trace +
            2 * (ADataTilde K a (n - K_G) * P * ADataTilde K a (n - K_G) * P).trace +
            2 * σnP ^ 2))) := fun n ↦ by
    rw [zData4_def, zData4Tilde_eq_trace]; ring
  rw [Finset.sum_congr rfl fun n _ ↦ hCP n, Finset.sum_congr rfl fun n _ ↦ hData n]
  simp only [cp4U, cp4Const, ← BCP1Tilde_def, ← BCP2Tilde_def, ← BCPTilde_def, ← DCPTilde_def,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_add, ← mul_sum]
  ring

/-- Convexity of `zDCConvexPartInU` on symmetric matrices `{U | U.IsSymm}` for `0 ≤ k₄`. -/
theorem convexOn_zDCConvexPartInU (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) {k₄ : ℝ}
    (hk₄ : 0 ≤ k₄) :
    ConvexOn ℝ {U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ | U.IsSymm}
      (zDCConvexPartInU K K_G a k₄) := by
  let S : Set (Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) := {U | U.IsSymm}
  refine ⟨convex_isSymm _, fun U₁ h₁ U₂ h₂ x y hx hy hxy ↦ ?_⟩
  rw [zDCConvexPartInU_def, zDCConvexPartInU_def, zDCConvexPartInU_def, smul_eq_mul, smul_eq_mul]
  have h1 : ∀ r, ConvexOn ℝ S (fun U ↦ (AData K a r * U * AData K a r * U).trace) := fun r ↦
    (convexOn_trace_rank2_mul_symm (aDataR K a r) (aDataI K a r)).congr fun _ _ ↦ by
      rw [AData_def]
  have h2 : ∀ r, ConvexOn ℝ S (fun U ↦ (ADataTilde K a r * U * ADataTilde K a r * U).trace) :=
    fun r ↦ (convexOn_trace_rank2_mul_symm _ _).congr fun _ _ ↦ by rw [ADataTilde_def, AData_def]
  have h3 : ∀ n, ConvexOn ℝ S (fun U ↦ (ECP K K_G a n * U * (ECP K K_G a n)ᵀ * U).trace) :=
    fun n ↦ (convexOn_trace_rank2_mul_symm _ _).congr fun _ _ ↦ by
      rw [(ECP_isSymm K K_G a n).eq, ECP_eq_vecMulVec]
  have h4 : ∀ n, ConvexOn ℝ S
      (fun U ↦ (ECPTilde K K_G a n * U * (ECPTilde K K_G a n)ᵀ * U).trace) :=
    fun n ↦ (convexOn_trace_rank2_mul_symm _ _).congr fun _ _ ↦ by
      rw [(ECPTilde_isSymm K K_G a n).eq, ECPTilde_eq_vecMulVec]
  have hsI : ∀ n, 2 * ((AData K a (n - K_G) * (x • U₁ + y • U₂) * AData K a (n - K_G) *
        (x • U₁ + y • U₂)).trace + (ADataTilde K a (n - K_G) * (x • U₁ + y • U₂) *
        ADataTilde K a (n - K_G) * (x • U₁ + y • U₂)).trace) ≤
      x * (2 * ((AData K a (n - K_G) * U₁ * AData K a (n - K_G) * U₁).trace +
        (ADataTilde K a (n - K_G) * U₁ * ADataTilde K a (n - K_G) * U₁).trace)) +
      y * (2 * ((AData K a (n - K_G) * U₂ * AData K a (n - K_G) * U₂).trace +
        (ADataTilde K a (n - K_G) * U₂ * ADataTilde K a (n - K_G) * U₂).trace)) := fun n ↦ by
    have ha := (h1 (n - K_G)).2 h₁ h₂ hx hy hxy; have hb := (h2 (n - K_G)).2 h₁ h₂ hx hy hxy
    simp only [smul_eq_mul] at ha hb; linarith
  have hsR : ∀ n, 2 * ((ECP K K_G a n * (x • U₁ + y • U₂) * (ECP K K_G a n)ᵀ *
        (x • U₁ + y • U₂)).trace + (ECPTilde K K_G a n * (x • U₁ + y • U₂) *
        (ECPTilde K K_G a n)ᵀ * (x • U₁ + y • U₂)).trace) ≤
      x * (2 * ((ECP K K_G a n * U₁ * (ECP K K_G a n)ᵀ * U₁).trace +
        (ECPTilde K K_G a n * U₁ * (ECPTilde K K_G a n)ᵀ * U₁).trace)) +
      y * (2 * ((ECP K K_G a n * U₂ * (ECP K K_G a n)ᵀ * U₂).trace +
        (ECPTilde K K_G a n * U₂ * (ECPTilde K K_G a n)ᵀ * U₂).trace)) := fun n ↦ by
    have ha := (h3 n).2 h₁ h₂ hx hy hxy; have hb := (h4 n).2 h₁ h₂ hx hy hxy
    simp only [smul_eq_mul] at ha hb; linarith
  have hI := Finset.sum_le_sum (s := Finset.Ico K_G (K + K_G)) fun n _ ↦ hsI n
  have hR := Finset.sum_le_sum (s := Finset.range K_G) fun n _ ↦ hsR n
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hI hR ⊢
  nlinarith [show 0 ≤ 3 * k₄ / 4 by positivity]

private lemma convexOn_cp4U (K K_G : ℕ) {L : ℕ} (c : Fin L → ℂ) (n : ℕ) (σnP : ℝ)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    ConvexOn ℝ {U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ | U.IsSymm}
      (cp4U K K_G c n σnP P) := by
  let S : Set (Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) := {U | U.IsSymm}
  let B := BCP K K_G c n; let B₁ := BCP1 K K_G c n; let B₂ := BCP2 K K_G c n
  let D := DCP K K_G c n
  have htrSq := convexOn_affine_sq S (convex_isSymm _) (2 • traceMulLin D) (B * P).trace
  have hquad : ConvexOn ℝ S (fun U ↦ 4 * (D * U * D * U + B₁ * U * B₂ * U).trace) := by
    have hconv := convexOn_trace_rank2_mul_symm
      (Sum.elim (bCP1R K K_G c n) (bCP2R K K_G c n))
      (Sum.elim (bCP1I K K_G c n) (bCP2I K K_G c n))
    rw [← BPrime_eq_vecMulVec] at hconv
    refine ⟨convex_isSymm _, fun U₁ h₁ U₂ h₂ x y hx hy hxy ↦ ?_⟩
    have hU := convex_isSymm _ h₁ h₂ hx hy hxy
    have heq : ∀ U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ, U.IsSymm →
        4 * (D * U * D * U + B₁ * U * B₂ * U).trace = 2 * (BPrime K K_G c n *
          offDiagBlockLin _ U * BPrime K K_G c n * offDiagBlockLin _ U).trace := fun U hUi ↦ by
      have htr := trace_BPrime_blockP K K_G c n 0 hUi
      simp only [zero_mul, mul_zero, trace_zero, add_zero, zero_add] at htr
      rw [offDiagBlockLin, LinearMap.coe_mk, AddHom.coe_mk, htr, Matrix.trace_add]; ring
    dsimp only; rw [smul_eq_mul, smul_eq_mul, heq U₁ h₁, heq U₂ h₂, heq _ hU]
    have hc := hconv.2 (isSymm_offDiagBlock h₁) (isSymm_offDiagBlock h₂) hx hy hxy
    simp only [← map_smul, ← map_add, smul_eq_mul] at hc; linarith
  refine ⟨convex_isSymm _, fun U₁ h₁ U₂ h₂ x y hx hy hxy ↦ ?_⟩
  dsimp only [cp4U]; rw [smul_eq_mul, smul_eq_mul]
  have hs := htrSq.2 h₁ h₂ hx hy hxy
  simp only [traceMulLin, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] at hs
  have hq := hquad.2 h₁ h₂ hx hy hxy
  dsimp only at hq; rw [smul_eq_mul, smul_eq_mul] at hq
  dsimp only [B, B₁, B₂, D] at hs hq
  simp only [two_nsmul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at hs hq ⊢
  linarith

private lemma zDCNonNegQuadLinearInU_eq_cp4U (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    zDCNonNegQuadLinearInU K K_G a k₂ k₄ σnP P U = ∑ n ∈ Finset.range K_G,
      (k₂ * (2 * (DCP K K_G a n * U).trace) +
        (3 * k₄ / 4) * (cp4U K K_G a n σnP P U + cp4U K K_G (aTildeVec a) n σnP P U)) := by
  rw [zDCNonNegQuadLinearInU_def]
  simp only [cp4U, ← BCPTilde_def, ← BCP1Tilde_def, ← BCP2Tilde_def, ← DCPTilde_def]

/-- Convexity of `zDCNonNegQuadLinearInU` on symmetric matrices `{U | U.IsSymm}` for `0 ≤ k₄`. -/
theorem convexOn_zDCNonNegQuadLinearInU (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ)
    (k₂ : ℝ) {k₄ : ℝ} (σnP : ℝ) (hk₄ : 0 ≤ k₄)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    ConvexOn ℝ {U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ | U.IsSymm}
      (zDCNonNegQuadLinearInU K K_G a k₂ k₄ σnP P) := by
  refine ⟨convex_isSymm _, fun U₁ h₁ U₂ h₂ x y hx hy hxy ↦ ?_⟩
  simp only [zDCNonNegQuadLinearInU_eq_cp4U, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hca := (convexOn_cp4U K K_G a n σnP P).2 h₁ h₂ hx hy hxy
  have hct := (convexOn_cp4U K K_G (aTildeVec a) n σnP P).2 h₁ h₂ hx hy hxy
  simp only [smul_eq_mul] at hca hct
  have hD : (DCP K K_G a n * (x • U₁ + y • U₂)).trace =
      x * (DCP K K_G a n * U₁).trace + y * (DCP K K_G a n * U₂).trace := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  rw [hD]; nlinarith [show 0 ≤ 3 * k₄ / 4 by positivity]

/-- Exact first-order matrix linearizer `J^{(t)}` of `zDCNonNegQuadLinearInU` in symmetric `U`
(`eq_taylor_coeff_u`, repaired). -/
def gradU_J (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    (P U_t : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ :=
  ∑ n ∈ Finset.range K_G,
    let B := BCP K K_G a n; let B₁ := BCP1 K K_G a n; let B₂ := BCP2 K K_G a n
    let D := DCP K K_G a n; let BT := BCPTilde K K_G a n
    let B₁T := BCP1Tilde K K_G a n; let B₂T := BCP2Tilde K K_G a n; let DT := DCPTilde K K_G a n
    (2 * k₂) • Dᵀ + (3 * k₄) • (
      (B * P + 2 • (D * U_t)).trace • Dᵀ + (BT * P + 2 • (DT * U_t)).trace • DTᵀ +
      (2 * σnP) • Dᵀ + (2 * σnP) • DTᵀ +
      (2 • (Dᵀ * U_t * Dᵀ) + B₁ * U_t * B₂ + B₂ * U_t * B₁ +
        Dᵀ * P * B₁ + D * P * B₂ + B₁ * P * D + B₂ * P * Dᵀ) +
      (2 • (DTᵀ * U_t * DTᵀ) + B₁T * U_t * B₂T + B₂T * U_t * B₁T +
        DTᵀ * P * B₁T + DT * P * B₂T + B₁T * P * DT + B₂T * P * DTᵀ))

/-- Definitional unfolding of `gradU_J`. -/
theorem gradU_J_def (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    (P U_t : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    gradU_J K K_G a k₂ k₄ σnP P U_t = ∑ n ∈ Finset.range K_G,
      let B := BCP K K_G a n; let B₁ := BCP1 K K_G a n; let B₂ := BCP2 K K_G a n
      let D := DCP K K_G a n; let BT := BCPTilde K K_G a n
      let B₁T := BCP1Tilde K K_G a n; let B₂T := BCP2Tilde K K_G a n
      let DT := DCPTilde K K_G a n
      (2 * k₂) • Dᵀ + (3 * k₄) • (
        (B * P + 2 • (D * U_t)).trace • Dᵀ + (BT * P + 2 • (DT * U_t)).trace • DTᵀ +
        (2 * σnP) • Dᵀ + (2 * σnP) • DTᵀ +
        (2 • (Dᵀ * U_t * Dᵀ) + B₁ * U_t * B₂ + B₂ * U_t * B₁ +
          Dᵀ * P * B₁ + D * P * B₂ + B₁ * P * D + B₂ * P * Dᵀ) +
        (2 • (DTᵀ * U_t * DTᵀ) + B₁T * U_t * B₂T + B₂T * U_t * B₁T +
          DTᵀ * P * B₁T + DT * P * B₂T + B₁T * P * DT + B₂T * P * DTᵀ)) := by rfl

/-- First-order Taylor surrogate `z_{DC}^{(t)}(U)` for `+z_DC(P, U)` at `U_t` (`eq_SCP_P`,
repaired with `3 k_4 / 4` and `\tilde{A}_n`). -/
def zDC_TaylorU (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    (P U_t U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) : ℝ :=
  (zDCNonNegQuadLinearInU K K_G a k₂ k₄ σnP P U_t + zDCConstInU K K_G a k₂ k₄ σnP P -
    ((gradU_J K K_G a k₂ k₄ σnP P U_t)ᵀ * U_t).trace) +
    ((gradU_J K K_G a k₂ k₄ σnP P U_t)ᵀ * U).trace - zDCConvexPartInU K K_G a k₄ U

/-- Definitional unfolding of `zDC_TaylorU`. -/
theorem zDC_TaylorU_def (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    (P U_t U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    zDC_TaylorU K K_G a k₂ k₄ σnP P U_t U =
      (zDCNonNegQuadLinearInU K K_G a k₂ k₄ σnP P U_t + zDCConstInU K K_G a k₂ k₄ σnP P -
        ((gradU_J K K_G a k₂ k₄ σnP P U_t)ᵀ * U_t).trace) +
        ((gradU_J K K_G a k₂ k₄ σnP P U_t)ᵀ * U).trace - zDCConvexPartInU K K_G a k₄ U := by rfl

/-- Exact agreement of `zDC_TaylorU` with `zDC` at the expansion point `U = U_t`. -/
theorem zDC_TaylorU_self (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    zDC_TaylorU K K_G a k₂ k₄ σnP P U U = zDC K K_G a k₂ k₄ σnP P U := by
  have h := zDC_split_in_U K K_G a k₂ k₄ σnP P U; rw [zDC_TaylorU_def]; linarith

private def cp4Grad (K K_G : ℕ) {L : ℕ} (c : Fin L → ℂ) (n : ℕ) (σnP : ℝ)
    (P U_t : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ :=
  let B := BCP K K_G c n; let B₁ := BCP1 K K_G c n; let B₂ := BCP2 K K_G c n
  let D := DCP K K_G c n
  (B * P + 2 • (D * U_t)).trace • Dᵀ + (2 * σnP) • Dᵀ +
    (2 • (Dᵀ * U_t * Dᵀ) + B₁ * U_t * B₂ + B₂ * U_t * B₁ +
      Dᵀ * P * B₁ + D * P * B₂ + B₁ * P * D + B₂ * P * Dᵀ)

private lemma cp4_taylor_gap (K K_G : ℕ) {L : ℕ} (c : Fin L → ℂ) (n : ℕ) (σnP : ℝ)
    {P U_t U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ}
    (hP : P.IsSymm) (hUt : U_t.IsSymm) (hU : U.IsSymm) :
    4 * ((cp4Grad K K_G c n σnP P U_t)ᵀ * (U - U_t)).trace ≤
      cp4U K K_G c n σnP P U - cp4U K K_G c n σnP P U_t := by
  set B := BCP K K_G c n; set B₁ := BCP1 K K_G c n; set B₂ := BCP2 K K_G c n
  set D := DCP K K_G c n; set Δ := U - U_t
  have hΔ : Δ.IsSymm := hU.sub hUt
  have hQ : 0 ≤ (D * Δ * D * Δ + B₁ * Δ * B₂ * Δ).trace := by
    have htr := trace_BPrime_blockP K K_G c n 0 hΔ
    simp only [zero_mul, mul_zero, trace_zero, add_zero, zero_add] at htr
    have hn : 0 ≤ (BPrime K K_G c n * offDiagBlockLin _ Δ *
        BPrime K K_G c n * offDiagBlockLin _ Δ).trace := by
      rw [BPrime_eq_vecMulVec, trace_rank2_mul_symm_sq _ _ (isSymm_offDiagBlock hΔ)]; positivity
    rw [offDiagBlockLin, LinearMap.coe_mk, AddHom.coe_mk, htr,
      show 2 * (D * Δ * D * Δ).trace + 2 * (B₁ * Δ * B₂ * Δ).trace =
        2 * (D * Δ * D * Δ + B₁ * Δ * B₂ * Δ).trace by rw [Matrix.trace_add]; ring] at hn
    linarith
  have hB₁T : B₁ᵀ = B₁ := (BCP1_isSymm K K_G c n).eq
  have hB₂T : B₂ᵀ = B₂ := (BCP2_isSymm K K_G c n).eq
  have hT : (2 • (Dᵀ * U_t * Dᵀ) + B₁ * U_t * B₂ + B₂ * U_t * B₁ +
      Dᵀ * P * B₁ + D * P * B₂ + B₁ * P * D + B₂ * P * Dᵀ)ᵀ =
      2 • (D * U_t * D) + B₂ * U_t * B₁ + B₁ * U_t * B₂ +
        B₁ * P * D + B₂ * P * Dᵀ + Dᵀ * P * B₁ + D * P * B₂ := by
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hB₁T, hB₂T, hP.eq, hUt.eq]
    simp only [Matrix.mul_assoc]
  have hC1 : (D * Δ * D * U_t).trace = (D * U_t * D * Δ).trace := by
    rw [Matrix.mul_assoc (D * Δ) D U_t, Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
  have hC2 : (B₁ * Δ * B₂ * U_t).trace = (B₂ * U_t * B₁ * Δ).trace := by
    rw [Matrix.mul_assoc (B₁ * Δ) B₂ U_t, Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
  have hC3 : (Dᵀ * P * B₁ * Δ).trace = (B₁ * Δ * Dᵀ * P).trace := by
    rw [Matrix.mul_assoc (Dᵀ * P) B₁ Δ, Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
  have hC4 : (D * P * B₂ * Δ).trace = (B₂ * Δ * D * P).trace := by
    rw [Matrix.mul_assoc (D * P) B₂ Δ, Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
  have hU_eq : U = U_t + Δ := by simp [Δ]
  have hDL : (D * U).trace - (D * U_t).trace = (D * Δ).trace := by
    rw [← Matrix.trace_sub, ← Matrix.mul_sub]
  rw [cp4Grad, cp4U, cp4U]
  have hGap : 4 * (((B * P + 2 • (D * U_t)).trace • Dᵀ + (2 * σnP) • Dᵀ +
      (2 • (Dᵀ * U_t * Dᵀ) + B₁ * U_t * B₂ + B₂ * U_t * B₁ +
        Dᵀ * P * B₁ + D * P * B₂ + B₁ * P * D + B₂ * P * Dᵀ))ᵀ * Δ).trace =
      ((B * P + 2 • (D * U)).trace ^ 2 + 4 * σnP * (2 * (D * U).trace) +
        4 * (D * U * D * U + B₁ * U * B₂ * U).trace +
        4 * (B₁ * P * D * U + B₂ * P * Dᵀ * U + B₁ * U * Dᵀ * P + B₂ * U * D * P).trace) -
      ((B * P + 2 • (D * U_t)).trace ^ 2 + 4 * σnP * (2 * (D * U_t).trace) +
        4 * (D * U_t * D * U_t + B₁ * U_t * B₂ * U_t).trace +
        4 * (B₁ * P * D * U_t + B₂ * P * Dᵀ * U_t + B₁ * U_t * Dᵀ * P + B₂ * U_t * D * P).trace) -
      (4 * (D * Δ).trace ^ 2 + 4 * (D * Δ * D * Δ + B₁ * Δ * B₂ * Δ).trace) := by
    conv_rhs => rw [hU_eq]
    simp only [Matrix.transpose_add, hT]
    simp only [two_nsmul, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.add_mul,
      Matrix.mul_add, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hC1,
      hC2, hC3, hC4]
    ring
  rw [hGap]; nlinarith [sq_nonneg (D * Δ).trace]

/-- Global convex upper bound (minorization of `z_DC`): `-z_DC(P, U) ≤ -z_DC^{(t)}(U)` for all
symmetric `U, U_t, P` and `0 ≤ k₄`. -/
theorem neg_zDC_le_neg_TaylorU (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ)
    (k₂ : ℝ) {k₄ : ℝ} (σnP : ℝ) (hk₄ : 0 ≤ k₄)
    {P U_t U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ}
    (hP : P.IsSymm) (hUt : U_t.IsSymm) (hU : U.IsSymm) :
    -zDC K K_G a k₂ k₄ σnP P U ≤ -zDC_TaylorU K K_G a k₂ k₄ σnP P U_t U := by
  rw [zDC_split_in_U K K_G a k₂ k₄ σnP P U, zDC_TaylorU_def]
  have htr : ((gradU_J K K_G a k₂ k₄ σnP P U_t)ᵀ * (U - U_t)).trace =
      ((gradU_J K K_G a k₂ k₄ σnP P U_t)ᵀ * U).trace -
        ((gradU_J K K_G a k₂ k₄ σnP P U_t)ᵀ * U_t).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub]
  have hJ : gradU_J K K_G a k₂ k₄ σnP P U_t = ∑ n ∈ Finset.range K_G,
      ((2 * k₂) • (DCP K K_G a n)ᵀ + (3 * k₄) • (cp4Grad K K_G a n σnP P U_t +
        cp4Grad K K_G (aTildeVec a) n σnP P U_t)) := by
    rw [gradU_J_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [cp4Grad, ← BCPTilde_def, ← BCP1Tilde_def, ← BCP2Tilde_def, ← DCPTilde_def]
    abel_nf
  have hgap : ((gradU_J K K_G a k₂ k₄ σnP P U_t)ᵀ * (U - U_t)).trace ≤
      zDCNonNegQuadLinearInU K K_G a k₂ k₄ σnP P U -
        zDCNonNegQuadLinearInU K K_G a k₂ k₄ σnP P U_t := by
    rw [hJ, zDCNonNegQuadLinearInU_eq_cp4U, zDCNonNegQuadLinearInU_eq_cp4U,
      ← Finset.sum_sub_distrib, Matrix.transpose_sum, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have h1 := cp4_taylor_gap K K_G a n σnP hP hUt hU
    have h2 := cp4_taylor_gap K K_G (aTildeVec a) n σnP hP hUt hU
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.transpose_transpose, smul_eq_mul,
      show (DCP K K_G a n * (U - U_t)).trace =
        (DCP K K_G a n * U).trace - (DCP K K_G a n * U_t).trace by
        rw [Matrix.mul_sub, Matrix.trace_sub]]
    nlinarith [show 0 ≤ 3 * k₄ / 4 by positivity]
  linarith

/-- Convexity of `-z_DC^{(t)}(U)` on symmetric matrices `{U | U.IsSymm}` for `0 ≤ k₄`. -/
theorem convexOn_neg_zDC_TaylorU (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ)
    (k₂ : ℝ) {k₄ : ℝ} (σnP : ℝ) (hk₄ : 0 ≤ k₄)
    (P U_t : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    ConvexOn ℝ {U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ | U.IsSymm}
      (fun U ↦ -zDC_TaylorU K K_G a k₂ k₄ σnP P U_t U) := by
  refine ⟨convex_isSymm _, fun U₁ h₁ U₂ h₂ x y hx hy hxy ↦ ?_⟩
  have hc := (convexOn_zDCConvexPartInU K K_G a hk₄).2 h₁ h₂ hx hy hxy
  have htr : ((gradU_J K K_G a k₂ k₄ σnP P U_t)ᵀ * (x • U₁ + y • U₂)).trace =
      x * ((gradU_J K K_G a k₂ k₄ σnP P U_t)ᵀ * U₁).trace +
        y * ((gradU_J K K_G a k₂ k₄ σnP P U_t)ᵀ * U₂).trace := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  dsimp only; simp only [zDC_TaylorU_def, smul_eq_mul] at hc ⊢; rw [htr]
  linear_combination hc + (zDCNonNegQuadLinearInU K K_G a k₂ k₄ σnP P U_t +
    zDCConstInU K K_G a k₂ k₄ σnP P - ((gradU_J K K_G a k₂ k₄ σnP P U_t)ᵀ * U_t).trace) * hxy

end DCDecomposition

/-! ### 2. Equivalent Sensing Norm Constraint `‖diag(U)‖² ≥ r^{(l)}` -/

section SensingConstraint

/-- Scalar-argument sensing metric `t ↦ aISPLDMat P U` evaluated at `t = ‖diag(U)‖²`. -/
def aISPLDRadicalScalar (K K_G M : ℕ)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (t : ℝ) : ℝ :=
  -(M : ℝ) * ((K_G : ℝ) * (M : ℝ) - 1) * P.trace +
    ∑ rv ∈ (Finset.univ ×ˢ velRange M).filter
      (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
      Real.sqrt (gTildeRV K M rv.1 rv.2 P - 2 * (M : ℝ) * t)

/-- Definitional unfolding of `aISPLDRadicalScalar`. -/
theorem aISPLDRadicalScalar_def (K K_G M : ℕ)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (t : ℝ) :
    aISPLDRadicalScalar K K_G M P t =
      -(M : ℝ) * ((K_G : ℝ) * (M : ℝ) - 1) * P.trace +
        ∑ rv ∈ (Finset.univ ×ˢ velRange M).filter
          (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
          Real.sqrt (gTildeRV K M rv.1 rv.2 P - 2 * (M : ℝ) * t) := by rfl

/-- Reduction of `aISPLDMat K K_G M P U` to `aISPLDRadicalScalar` at `t = ∑ i, U.diag i ^ 2`. -/
theorem aISPLDMat_eq_aISPLDRadicalScalar (K K_G M : ℕ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    aISPLDMat K K_G M P U = aISPLDRadicalScalar K K_G M P (∑ i, U.diag i ^ 2) := by
  rw [aISPLDMat_def, aISPLDRadicalScalar_def]; simp_rw [gTilde2_def, sub_eq_add_neg]

/-- `aISPLDRadicalScalar` is antitone on the nonnegative-radicand domain. -/
theorem antitoneOn_aISPLDRadicalScalar (K K_G M : ℕ)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    AntitoneOn (aISPLDRadicalScalar K K_G M P)
      {t : ℝ | ∀ rv ∈ (Finset.univ ×ˢ velRange M).filter
        (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
        2 * (M : ℝ) * t ≤ gTildeRV K M rv.1 rv.2 P} := by
  intro t₁ _ t₂ _ hle
  rw [aISPLDRadicalScalar_def, aISPLDRadicalScalar_def]
  refine add_le_add le_rfl (Finset.sum_le_sum fun rv _ ↦ Real.sqrt_le_sqrt ?_)
  have hM : 0 ≤ (M : ℝ) := Nat.cast_nonneg M; nlinarith

private lemma sensing_filter_nonempty {K_G M : ℕ} (hM : 1 ≤ M) (hKM : 2 ≤ K_G * M) :
    ((Finset.univ ×ˢ velRange M).filter
      (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0)).Nonempty := by
  by_cases hKG : 2 ≤ K_G
  · exact ⟨(⟨1, by omega⟩, 0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_univ _, zero_mem_velRange hM⟩, Or.inl (by simp)⟩⟩
  · have hKG1 : K_G = 1 := by nlinarith
    have hM2 : 2 ≤ M := by nlinarith
    refine ⟨(⟨0, by omega⟩, -(M / 2 : ℤ)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_univ _, ?_⟩, Or.inr (by omega)⟩⟩
    rw [velRange_def, Finset.mem_Ico]; omega

/-- `aISPLDRadicalScalar` is strictly antitone on its nonnegative-radicand domain when
`1 ≤ M` and `2 ≤ K_G * M`. -/
theorem strictAntiOn_aISPLDRadicalScalar {K K_G M : ℕ} (hM : 1 ≤ M) (hKM : 2 ≤ K_G * M)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    StrictAntiOn (aISPLDRadicalScalar K K_G M P)
      {t : ℝ | ∀ rv ∈ (Finset.univ ×ˢ velRange M).filter
        (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
        2 * (M : ℝ) * t ≤ gTildeRV K M rv.1 rv.2 P} := by
  intro t₁ _ t₂ ht₂ hlt
  obtain ⟨rv₀, hrv₀⟩ := sensing_filter_nonempty hM hKM
  rw [aISPLDRadicalScalar_def, aISPLDRadicalScalar_def]
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hsum := Finset.sum_lt_sum (f := fun rv : Fin K_G × ℤ ↦
      Real.sqrt (gTildeRV K M rv.1 rv.2 P - 2 * (M : ℝ) * t₂))
    (g := fun rv : Fin K_G × ℤ ↦
      Real.sqrt (gTildeRV K M rv.1 rv.2 P - 2 * (M : ℝ) * t₁))
    (fun rv _ ↦ Real.sqrt_le_sqrt (by nlinarith))
    ⟨rv₀, hrv₀, Real.sqrt_lt_sqrt (sub_nonneg.mpr (ht₂ rv₀ hrv₀)) (by nlinarith)⟩
  linarith

/-- Exact equivalence (`eq_UB_U_transform`, repaired) between `aISPLDMat ≤ Smax` and
`r_l ≤ ∑ i, U.diag i ^ 2` on the nonnegative-radicand domain. -/
theorem aISPLDMat_le_iff_diagSq_ge {K K_G M : ℕ} (hM : 1 ≤ M) (hKM : 2 ≤ K_G * M)
    {P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ} {r_l Smax : ℝ}
    (hU_dom : ∀ rv ∈ (Finset.univ ×ˢ velRange M).filter
      (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
      2 * (M : ℝ) * (∑ i, U.diag i ^ 2) ≤ gTildeRV K M rv.1 rv.2 P)
    (hr_dom : ∀ rv ∈ (Finset.univ ×ˢ velRange M).filter
      (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
      2 * (M : ℝ) * r_l ≤ gTildeRV K M rv.1 rv.2 P)
    (hr_eq : aISPLDRadicalScalar K K_G M P r_l = Smax) :
    aISPLDMat K K_G M P U ≤ Smax ↔ r_l ≤ ∑ i, U.diag i ^ 2 := by
  rw [aISPLDMat_eq_aISPLDRadicalScalar, ← hr_eq]
  refine ⟨fun hle ↦ ?_, fun hle ↦ (antitoneOn_aISPLDRadicalScalar K K_G M P) hr_dom hU_dom hle⟩
  by_contra hlt
  exact absurd hle (not_le.mpr
    ((strictAntiOn_aISPLDRadicalScalar hM hKM P) hU_dom hr_dom (not_le.mp hlt)))

end SensingConstraint

/-! ### 3. PSCA Cauchy–Schwarz Bound, Convexity of `(P8)`, and Rank-1 Extraction -/

section PSCAAndExtraction

private lemma sum_sq_pos_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) :
    0 < ∑ i : ι, v i ^ 2 := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun heq ↦ hv ?_
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp heq.symm
  ext i; exact sq_eq_zero_iff.mp (hz i (Finset.mem_univ i))

private lemma sum_sub_proj_sq {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) (d : ι → ℝ) :
    let c : ℝ := (v ⬝ᵥ d) / ∑ i : ι, v i ^ 2
    ∑ i : ι, (d i - c * v i) ^ 2 = ∑ i : ι, d i ^ 2 - (v ⬝ᵥ d) ^ 2 / ∑ i : ι, v i ^ 2 := by
  intro c; have hV : ∑ i : ι, v i ^ 2 ≠ 0 := (sum_sq_pos_of_ne_zero hv).ne'
  calc ∑ i : ι, (d i - c * v i) ^ 2
      = ∑ i : ι, (d i ^ 2 - 2 * c * (v i * d i) + c ^ 2 * v i ^ 2) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ i : ι, d i ^ 2 - 2 * c * (v ⬝ᵥ d) + c ^ 2 * ∑ i : ι, v i ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, dotProduct]
    _ = ∑ i : ι, d i ^ 2 - (v ⬝ᵥ d) ^ 2 / ∑ i : ι, v i ^ 2 := by
        dsimp only [c]; field_simp [hV]; ring

/-- PSCA Cauchy–Schwarz lower bound `(v ⬝ᵥ d)² / ‖v‖² ≤ ‖d‖²` for nonzero `v`. -/
theorem psca_cauchy_schwarz_ge {K : ℕ} {v : Fin 2 × Fin K → ℝ} (hv : v ≠ 0)
    (d : Fin 2 × Fin K → ℝ) :
    (v ⬝ᵥ d) ^ 2 / ∑ i, v i ^ 2 ≤ ∑ i, d i ^ 2 := by
  have hnn : 0 ≤ ∑ i, (d i - ((v ⬝ᵥ d) / ∑ j, v j ^ 2) * v i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [sum_sub_proj_sq hv d] at hnn; linarith

/-- Equality holds in `psca_cauchy_schwarz_ge` if and only if `d = c • v` for some `c : ℝ`. -/
theorem psca_cauchy_schwarz_eq_iff {K : ℕ} {v : Fin 2 × Fin K → ℝ} (hv : v ≠ 0)
    (d : Fin 2 × Fin K → ℝ) :
    (v ⬝ᵥ d) ^ 2 / ∑ i, v i ^ 2 = ∑ i, d i ^ 2 ↔ ∃ c : ℝ, ∀ i, d i = c * v i := by
  constructor
  · intro heq; let c : ℝ := (v ⬝ᵥ d) / ∑ j, v j ^ 2
    have h0 : ∑ i, (d i - c * v i) ^ 2 = 0 := by rw [sum_sub_proj_sq hv d]; linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0
    exact ⟨c, fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hi i (Finset.mem_univ i)))⟩
  · rintro ⟨c, hc⟩; have hV : ∑ i, v i ^ 2 ≠ 0 := (sum_sq_pos_of_ne_zero hv).ne'
    have hdot : v ⬝ᵥ d = c * ∑ i, v i ^ 2 := by
      simp only [dotProduct, hc, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdsq : ∑ i, d i ^ 2 = c ^ 2 * ∑ i, v i ^ 2 := by simp only [hc, mul_pow, ← Finset.mul_sum]
    rw [hdot, hdsq]; field_simp [hV]

/-- Soundness of the linearized PSCA constraint `(v ⬝ᵥ U.diag) / ‖v‖ ≥ √r_l → r_l ≤ ‖diag(U)‖²`
when `0 ≤ r_l` and `v ≠ 0`. -/
theorem psca_linear_constraint_implies_diagSq_ge {K : ℕ} {v : Fin 2 × Fin K → ℝ} (hv : v ≠ 0)
    {r_l : ℝ} (hr : 0 ≤ r_l) (U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ)
    (hlin : Real.sqrt r_l ≤ (v ⬝ᵥ U.diag) / Real.sqrt (∑ i, v i ^ 2)) :
    r_l ≤ ∑ i, U.diag i ^ 2 := by
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg r_l) hlin 2
  rw [Real.sq_sqrt hr, div_pow, Real.sq_sqrt (sum_sq_pos_of_ne_zero hv).le] at hsq
  exact hsq.trans (psca_cauchy_schwarz_ge hv U.diag)

/-- Objective function of the convexified `(U, σ)` PSCA subproblem `(P8)`. -/
def objP8 (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP ρ : ℝ)
    (P U_t V U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ : Fin 2 × Fin K → ℝ) : ℝ :=
  -zDC_TaylorU K K_G a k₂ k₄ σnP P U_t U +
    (ρ / 2) * ∑ i : Fin 2 × Fin K, ∑ j : Fin 2 × Fin K,
      (-P + U + Matrix.diagonal σ - V) i j ^ 2

/-- Definitional unfolding of `objP8`. -/
theorem objP8_def (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP ρ : ℝ)
    (P U_t V U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ : Fin 2 × Fin K → ℝ) :
    objP8 K K_G a k₂ k₄ σnP ρ P U_t V U σ =
      -zDC_TaylorU K K_G a k₂ k₄ σnP P U_t U +
        (ρ / 2) * ∑ i : Fin 2 × Fin K, ∑ j : Fin 2 × Fin K,
          (-P + U + Matrix.diagonal σ - V) i j ^ 2 := by rfl

/-- Feasible set of the convexified `(U, σ)` PSCA subproblem `(P8)`. -/
def FeasibleSetP8 (K : ℕ) (B σnC Cmin r_l : ℝ) (hC : Fin K → ℂ)
    (v_t : Fin 2 × Fin K → ℝ) :
    Set (Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ × (Fin 2 × Fin K → ℝ)) :=
  {x | x.1.PosSemidef ∧ (∀ i, 0 ≤ x.2 i) ∧ Cmin ≤ commRateMat K B σnC hC x.2 ∧
    Real.sqrt r_l ≤ (v_t ⬝ᵥ x.1.diag) / Real.sqrt (∑ i, v_t i ^ 2)}

/-- Definitional unfolding of `FeasibleSetP8`. -/
theorem FeasibleSetP8_def (K : ℕ) (B σnC Cmin r_l : ℝ) (hC : Fin K → ℂ)
    (v_t : Fin 2 × Fin K → ℝ) :
    FeasibleSetP8 K B σnC Cmin r_l hC v_t =
      {x | x.1.PosSemidef ∧ (∀ i, 0 ≤ x.2 i) ∧ Cmin ≤ commRateMat K B σnC hC x.2 ∧
        Real.sqrt r_l ≤ (v_t ⬝ᵥ x.1.diag) / Real.sqrt (∑ i, v_t i ^ 2)} := by rfl

/-- Convexity of the feasible set `FeasibleSetP8` of subproblem `(P8)`. -/
theorem convex_feasibleSetP8 {K : ℕ} (hK : 1 ≤ K) {B σnC : ℝ} (hB : 0 < B) (hσnC : 0 < σnC)
    (Cmin r_l : ℝ) (hC : Fin K → ℂ) (v_t : Fin 2 × Fin K → ℝ) :
    Convex ℝ (FeasibleSetP8 K B σnC Cmin r_l hC v_t) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hxU, hxσ, hxR, hxv⟩; rcases hy with ⟨hyU, hyσ, hyR, hyv⟩
  refine ⟨(hxU.smul ha).add (hyU.smul hb),
    fun i ↦ add_nonneg (mul_nonneg ha (hxσ i)) (mul_nonneg hb (hyσ i)), ?_, ?_⟩
  · have hcc := (concaveOn_commRateMat hK hB hσnC hC).2 hxσ hyσ ha hb hab
    simp only [smul_eq_mul] at hcc
    have hcmin : Cmin ≤ a * commRateMat K B σnC hC x.2 + b * commRateMat K B σnC hC y.2 := by
      calc Cmin = a * Cmin + b * Cmin := by linear_combination -Cmin * hab
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hxR ha) (mul_le_mul_of_nonneg_left hyR hb)
    exact hcmin.trans hcc
  · have hdot : v_t ⬝ᵥ (a • x.1 + b • y.1).diag =
        a * (v_t ⬝ᵥ x.1.diag) + b * (v_t ⬝ᵥ y.1.diag) := by
      simp only [dotProduct, Matrix.diag_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
    change Real.sqrt r_l ≤ (v_t ⬝ᵥ (a • x.1 + b • y.1).diag) / Real.sqrt (∑ i, v_t i ^ 2)
    rw [hdot, add_div, mul_div_assoc, mul_div_assoc]
    calc Real.sqrt r_l = a * Real.sqrt r_l + b * Real.sqrt r_l := by
            linear_combination -Real.sqrt r_l * hab
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hxv ha) (mul_le_mul_of_nonneg_left hyv hb)

/-- Every feasible pair `(U, σ) ∈ FeasibleSetP8` has symmetric `U`. -/
theorem feasibleSetP8_subset_isSymm (K : ℕ) (B σnC Cmin r_l : ℝ) (hC : Fin K → ℂ)
    (v_t : Fin 2 × Fin K → ℝ) :
    FeasibleSetP8 K B σnC Cmin r_l hC v_t ⊆
      {U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ | U.IsSymm} ×ˢ Set.univ :=
  fun _ hx ↦ ⟨hx.1.isHermitian.isSymm, Set.mem_univ _⟩

/-- Convexity of the `(P8)` objective function on `{U | U.IsSymm} ×ˢ Set.univ` for
`0 ≤ ρ` and `0 ≤ k₄`. -/
theorem convexOn_objP8 (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ)
    (k₂ : ℝ) {k₄ : ℝ} (σnP : ℝ) {ρ : ℝ} (hk₄ : 0 ≤ k₄) (hρ : 0 ≤ ρ)
    (P U_t V : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    ConvexOn ℝ ({U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ | U.IsSymm} ×ˢ Set.univ)
      (fun x ↦ objP8 K K_G a k₂ k₄ σnP ρ P U_t V x.1 x.2) := by
  let S : Set (Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ × (Fin 2 × Fin K → ℝ)) :=
    {U | U.IsSymm} ×ˢ Set.univ
  have hS : Convex ℝ S := (convex_isSymm _).prod convex_univ
  have hentry : ∀ i j : Fin 2 × Fin K, ConvexOn ℝ S
      (fun x ↦ (-P i j - V i j + (x.1 i j + if i = j then x.2 i else 0)) ^ 2) := fun i j ↦
    convexOn_affine_sq S hS
      { toFun := fun x ↦ x.1 i j + if i = j then x.2 i else 0
        map_add' := fun x y ↦ by by_cases hij : i = j <;> simp [hij]; ring
        map_smul' := fun c x ↦ by by_cases hij : i = j <;> simp [hij]; ring } (-P i j - V i j)
  refine ⟨hS, fun x hx y hy a₁ b₁ ha₁ hb₁ hab ↦ ?_⟩
  have h1 := (convexOn_neg_zDC_TaylorU K K_G a k₂ σnP hk₄ P U_t).2 hx.1 hy.1 ha₁ hb₁ hab
  have hsq : ∀ z : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ × (Fin 2 × Fin K → ℝ),
      ∀ i j, (-P + z.1 + Matrix.diagonal z.2 - V) i j ^ 2 =
        (-P i j - V i j + (z.1 i j + if i = j then z.2 i else 0)) ^ 2 := fun z i j ↦ by
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.diagonal_apply]; ring
  have h2 : ∑ i, ∑ j, (-P + (a₁ • x.1 + b₁ • y.1) +
        Matrix.diagonal (a₁ • x.2 + b₁ • y.2) - V) i j ^ 2 ≤
      a₁ * ∑ i, ∑ j, (-P + x.1 + Matrix.diagonal x.2 - V) i j ^ 2 +
        b₁ * ∑ i, ∑ j, (-P + y.1 + Matrix.diagonal y.2 - V) i j ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hev := (hentry i j).2 hx hy ha₁ hb₁ hab
    simp only [smul_eq_mul] at hev
    rw [hsq x i j, hsq y i j, hsq (a₁ • x.1 + b₁ • y.1, a₁ • x.2 + b₁ • y.2) i j]
    exact hev
  dsimp only; simp only [objP8_def, smul_eq_mul] at h1 ⊢
  change -zDC_TaylorU K K_G a k₂ k₄ σnP P U_t (a₁ • x.1 + b₁ • y.1) +
      (ρ / 2) * ∑ i, ∑ j, (-P + (a₁ • x.1 + b₁ • y.1) +
        Matrix.diagonal (a₁ • x.2 + b₁ • y.2) - V) i j ^ 2 ≤ _
  have hρ2 : 0 ≤ ρ / 2 := by positivity
  nlinarith

private lemma posSemidef_diag_zero_implies_row_zero {ι : Type*} [Finite ι] {U : Matrix ι ι ℝ}
    (hU : U.PosSemidef) {i : ι} (hii : U i i = 0) (j : ι) : U i j = 0 := by
  classical
  cases nonempty_fintype ι
  by_contra hij
  let t : ℝ := -(U j j + 1) / (2 * U i j)
  let x : ι → ℝ := t • Pi.single i 1 + Pi.single j 1
  have hnn : 0 ≤ x ⬝ᵥ (U *ᵥ x) := hU.dotProduct_mulVec_nonneg x
  have hsingle : ∀ a b : ι, Pi.single a (1 : ℝ) ⬝ᵥ (U *ᵥ Pi.single b 1) = U a b := fun a b ↦ by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hquad : x ⬝ᵥ (U *ᵥ x) = t ^ 2 * U i i + 2 * t * U i j + U j j := by
    simp only [x, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hsingle, hU.isHermitian.isSymm.apply j i]
    ring
  rw [hquad, hii, mul_zero, zero_add] at hnn
  have hval : 2 * t * U i j + U j j = -1 := by dsimp only [t]; field_simp [hij]; ring
  linarith

/-- Any rank-one real positive semidefinite matrix factors as `Matrix.vecMulVec μ μ`. -/
theorem posSemidef_rank_one_eq_vecMulVec {ι : Type*} [Fintype ι] {U : Matrix ι ι ℝ}
    (hU : U.PosSemidef) (hrank : U.rank = 1) : ∃ μ : ι → ℝ, U = Matrix.vecMulVec μ μ := by
  classical
  have hne : U ≠ 0 := fun h0 ↦ by rw [h0, Matrix.rank_zero] at hrank; exact Nat.zero_ne_one hrank
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j, U i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Matrix.ext hall)
  have hii₀_ne : U i₀ i₀ ≠ 0 := fun h0 ↦ hij₀ (posSemidef_diag_zero_implies_row_zero hU h0 j₀)
  have hii₀_nn : 0 ≤ U i₀ i₀ := by
    have h0 := hU.dotProduct_mulVec_nonneg (Pi.single i₀ (1 : ℝ))
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h0
  have hii₀_pos : 0 < U i₀ i₀ := lt_of_le_of_ne hii₀_nn hii₀_ne.symm
  let col₀ : ι → ℝ := U *ᵥ Pi.single i₀ 1
  have hcol₀_ne : col₀ ≠ 0 := fun h0 ↦
    hii₀_ne (by simpa [col₀, Matrix.mulVec] using congrFun h0 i₀)
  have hspan_eq : Submodule.span ℝ {col₀} = LinearMap.range U.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨Pi.single i₀ 1, rfl⟩))
      (by rw [finrank_span_singleton hcol₀_ne, ← hrank]; rfl)
  refine ⟨fun j ↦ U i₀ j / Real.sqrt (U i₀ i₀), Matrix.ext fun k j ↦ ?_⟩
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp
    (hspan_eq ▸ ⟨Pi.single j 1, rfl⟩ : U *ᵥ Pi.single j 1 ∈ Submodule.span ℝ {col₀})
  have hcol_at : ∀ r, α * U r i₀ = U r j := fun r ↦ by
    simpa [col₀, Matrix.mulVec] using congrFun hα r
  rw [← hcol_at k, eq_div_of_mul_eq hii₀_ne (hcol_at i₀), Matrix.vecMulVec_apply,
    hU.isHermitian.isSymm.apply i₀ k, div_mul_div_comm, Real.mul_self_sqrt hii₀_pos.le]; ring

/-- Algorithm 3 exact rank-1 power extraction: for `U = Matrix.vecMulVec μ μ` and `σ ≥ 0`,
`(U + Matrix.diagonal σ).diag` recovers `ofdmPowerVec` and `fun i ↦ μ i ^ 2 + σ i`. -/
theorem admm_rank1_extraction {K : ℕ} {U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ}
    {μ σ : Fin 2 × Fin K → ℝ} (hU : U = Matrix.vecMulVec μ μ) (hσ : ∀ i, 0 ≤ σ i) :
    let μR : Fin K → ℝ := fun k ↦ μ (0, k)
    let μI : Fin K → ℝ := fun k ↦ μ (1, k)
    let vR : Fin K → ℝ≥0 := fun k ↦ ⟨σ (0, k), hσ (0, k)⟩
    let vI : Fin K → ℝ≥0 := fun k ↦ ⟨σ (1, k), hσ (1, k)⟩
    U = ofdmUMat μR μI ∧
      U + Matrix.diagonal σ = ofdmPMat μR μI vR vI ∧
      (U + Matrix.diagonal σ).diag = (fun i ↦ μ i ^ 2 + σ i) ∧
      (U + Matrix.diagonal σ).diag = ofdmPowerVec μR μI vR vI := by
  intro μR μI vR vI
  have hμ : ofdmMeanVec μR μI = μ := by
    ext ⟨j, k⟩; fin_cases j <;> [exact ofdmMeanVec_zero _ _ _; exact ofdmMeanVec_one _ _ _]
  have hvar : ofdmVarRealVec vR vI = σ := by
    ext ⟨j, k⟩; fin_cases j
    · rw [ofdmVarRealVec_apply]; exact congrArg NNReal.toReal (ofdmVarVec_zero vR vI k)
    · rw [ofdmVarRealVec_apply]; exact congrArg NNReal.toReal (ofdmVarVec_one vR vI k)
  have hUeq : U = ofdmUMat μR μI := by rw [hU, ofdmUMat_def, hμ]
  have hPeq : U + Matrix.diagonal σ = ofdmPMat μR μI vR vI := by rw [hUeq, ofdmPMat_def, hvar]
  refine ⟨hUeq, hPeq, by ext i; simp [hU, Matrix.vecMulVec_apply, sq], by rw [hPeq, ofdmPMat_diag]⟩

/-- Combined Algorithm 3 extraction from `U.PosSemidef` and `U.rank = 1`. -/
theorem admm_rank1_extraction_of_rank_one {K : ℕ}
    {U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ}
    (hU : U.PosSemidef) (hrank : U.rank = 1) {σ : Fin 2 × Fin K → ℝ} (hσ : ∀ i, 0 ≤ σ i) :
    ∃ (μ : Fin 2 × Fin K → ℝ) (μR μI : Fin K → ℝ) (vR vI : Fin K → ℝ≥0),
      U = ofdmUMat μR μI ∧ U + Matrix.diagonal σ = ofdmPMat μR μI vR vI ∧
      (U + Matrix.diagonal σ).diag = (fun i ↦ μ i ^ 2 + σ i) ∧
      (U + Matrix.diagonal σ).diag = ofdmPowerVec μR μI vR vI := by
  obtain ⟨μ, hμ⟩ := posSemidef_rank_one_eq_vecMulVec hU hrank
  exact ⟨μ, _, _, fun k ↦ ⟨σ (0, k), hσ _⟩, fun k ↦ ⟨σ (1, k), hσ _⟩,
    admm_rank1_extraction hμ hσ⟩

end PSCAAndExtraction

/-! ### 4. Source Discrepancy Counterexamples -/

section Counterexamples

private lemma sincPi_half : sincPi (2⁻¹ : ℝ) = 2 / Real.pi := by
  rw [sincPi_def, Real.sinc_of_ne_zero (by positivity),
    show Real.pi * (2⁻¹ : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; ring

private lemma sincPi_neg_half : sincPi (-(2⁻¹ : ℝ)) = 2 / Real.pi := by
  rw [sincPi_def, show Real.pi * (-(2⁻¹ : ℝ)) = -(Real.pi / 2) by ring, Real.sinc_neg,
    Real.sinc_of_ne_zero (by positivity), Real.sin_pi_div_two]; ring

private lemma sincPi_three_halves : sincPi (3 / 2 : ℝ) = -2 / (3 * Real.pi) := by
  rw [sincPi_def, Real.sinc_of_ne_zero (by positivity),
    show Real.pi * (3 / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_div_two]; ring

private lemma rank2_real_const_eq_smul_one (r : ℝ) :
    Matrix.vecMulVec (cRealPart (fun _ : Fin 1 ↦ (r : ℂ)))
        (cRealPart (fun _ : Fin 1 ↦ (r : ℂ))) +
      Matrix.vecMulVec (cImagPart (fun _ : Fin 1 ↦ (r : ℂ)))
        (cImagPart (fun _ : Fin 1 ↦ (r : ℂ))) =
      (r ^ 2) • (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) := by
  ext ⟨j₁, k₁⟩ ⟨j₂, k₂⟩; fin_cases k₁; fin_cases k₂; fin_cases j₁ <;> fin_cases j₂ <;>
    simp [Matrix.vecMulVec_apply, cRealPart_apply, cImagPart_apply, sq]

private lemma diag_vecMulVec_real {K : ℕ} (r₁ r₂ : Fin K → ℝ) (j : Fin 2) (k : Fin K) :
    (Matrix.vecMulVec (cRealPart (fun t ↦ (r₁ t : ℂ))) (cRealPart (fun t ↦ (r₂ t : ℂ))) +
      Matrix.vecMulVec (cImagPart (fun t ↦ (r₁ t : ℂ))) (cImagPart (fun t ↦ (r₂ t : ℂ))))
      (j, k) (j, k) = r₁ k * r₂ k := by
  fin_cases j <;> simp [Matrix.vecMulVec_apply, cRealPart_apply, cImagPart_apply]

/-- Concrete witness (`K = 1, K_G = 1, L = 1, a = ![1], P = 1, U_t = 0, U = 1`) showing:
(1) dropping `3 * k₄ / 4` and `\tilde{A}_n` in `eq_SCP_P` violates `-z_DC ≤ -z_DC^{(t)}`
at `k₄ = 2`;
(2) dropping `\tilde{A}_n` alone violates `-z_DC ≤ -z_DC^{(t)}` at `k₄ = 1`;
(3) minimizing `+z_DC^{(t)}(U)` in `eq_optimization_P8` moves opposite to maximizing `z_DC`. -/
theorem zDC_TaylorU_typo_counterexample :
    let K : ℕ := 1; let K_G : ℕ := 1; let L : ℕ := 1
    let a : Fin L → ℂ := ![1]
    let P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ := 1
    let U_t : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ := 0
    let U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ := 1
    let zPaper (k₄ : ℝ) (W : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) : ℝ :=
      zDC K K_G a 0 k₄ 0 P U_t -
        ∑ n ∈ Finset.Ico K_G (K + K_G),
          2 * (AData K a (n - K_G) * W * AData K a (n - K_G) * W).trace -
        ∑ n ∈ Finset.range K_G, 2 * ((ECP K K_G a n * W * ECP K K_G a n * W).trace +
          (ECPTilde K K_G a n * W * ECPTilde K K_G a n * W).trace)
    let zNoATilde (W : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) : ℝ :=
      zDC K K_G a 0 1 0 P U_t - (3 / 4) * ((∑ n ∈ Finset.Ico K_G (K + K_G),
        2 * (AData K a (n - K_G) * W * AData K a (n - K_G) * W).trace) +
        ∑ n ∈ Finset.range K_G, 2 * ((ECP K K_G a n * W * ECP K K_G a n * W).trace +
          (ECPTilde K K_G a n * W * ECPTilde K K_G a n * W).trace))
    ¬ (-zDC K K_G a 0 2 0 P U ≤ -zPaper 2 U) ∧
      ¬ (-zDC K K_G a 0 1 0 P U ≤ -zNoATilde U) ∧
      (zDC_TaylorU K K_G a 0 1 0 P U_t U < zDC_TaylorU K K_G a 0 1 0 P U_t U_t ∧
        zDC K K_G a 0 1 0 P U < zDC K K_G a 0 1 0 P U_t) := by
  intro K K_G L a P U_t U zPaper zNoATilde
  have ha0 : (fun k ↦ fRow K ((0 : ℕ) : ℤ) k * hFreq K a k) = fun _ ↦ ((1 : ℝ) : ℂ) := by
    ext k; fin_cases k; rw [hFreq_eq_sum (K := K) (L := L) le_rfl]; simp [fRow_def, a, K, L]
  have hat0 : (fun k ↦ fRow K ((0 : ℕ) : ℤ) k * hFreq K (aTildeVec a) k) =
      fun _ ↦ ((2 / Real.pi : ℝ) : ℂ) := by
    ext k; fin_cases k; rw [hFreq_eq_sum (K := K) (L := L) le_rfl]
    suffices ((sincPi (2⁻¹ : ℝ) : ℝ) : ℂ) = 2 / (Real.pi : ℂ) by
      simpa [fRow_def, aTilde_def, a, K, L]
    rw [sincPi_half]; push_cast; ring
  have hAD : AData K a 0 = 1 := by
    rw [AData_def, aDataR_def, aDataI_def, ha0]; simpa using rank2_real_const_eq_smul_one 1
  have hAT : ADataTilde K a 0 =
      ((2 / Real.pi) ^ 2) • (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) := by
    rw [ADataTilde_def, AData_def, aDataR_def, aDataI_def, hat0]
    exact rank2_real_const_eq_smul_one (2 / Real.pi)
  have hb1 : bCP1 K K_G a 0 = fun _ ↦ ((1 : ℝ) : ℂ) := by
    ext k; fin_cases k
    simp [bCP1_apply, idftVec_apply, aCP1_apply, a, K, K_G, L, Matrix.unnormalizedDftMatrix_apply]
  have hb2 : bCP2 K K_G a 0 = 0 := by ext k; fin_cases k; simp [bCP2_apply, idftVec_apply, K, K_G]
  have hb1T : bCP1 K K_G (aTildeVec a) 0 = fun _ ↦ ((2 / Real.pi : ℝ) : ℂ) := by
    ext k; fin_cases k
    suffices ((sincPi (2⁻¹ : ℝ) : ℝ) : ℂ) = 2 / (Real.pi : ℂ) by
      simpa [bCP1_apply, idftVec_apply, aCP1_apply, aTilde_def, a, K, K_G, L,
        Matrix.unnormalizedDftMatrix_apply]
    rw [sincPi_half]; push_cast; ring
  have hb2T : bCP2 K K_G (aTildeVec a) 0 = 0 := by
    ext k; fin_cases k; simp [bCP2_apply, idftVec_apply, aCP2_apply, K, K_G]
  have hD : DCP K K_G a 0 = 0 := by
    ext i j; simp [DCP_def, bCP2R_def, bCP2I_def, hb2, Matrix.vecMulVec_apply]
  have hDT' : DCP K K_G (aTildeVec a) 0 = 0 := by
    ext i j; simp [DCP_def, bCP2R_def, bCP2I_def, hb2T, Matrix.vecMulVec_apply]
  have hDT : DCPTilde K K_G a 0 = 0 := by rw [DCPTilde_def]; exact hDT'
  have hB2 : BCP2 K K_G a 0 = 0 := by
    ext i j; simp [BCP2_def, bCP2R_def, bCP2I_def, hb2, Matrix.vecMulVec_apply]
  have hB2T : BCP2Tilde K K_G a 0 = 0 := by
    rw [BCP2Tilde_def]; ext i j; simp [BCP2_def, bCP2R_def, bCP2I_def, hb2T, Matrix.vecMulVec_apply]
  have hE : ECP K K_G a 0 = 1 := by
    rw [ECP_def, hB2, hD, Matrix.transpose_zero, add_zero, add_zero, BCP1_def, bCP1R_def,
      bCP1I_def, hb1]
    simpa using rank2_real_const_eq_smul_one 1
  have hET : ECPTilde K K_G a 0 =
      ((2 / Real.pi) ^ 2) • (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) := by
    have hB2T' : BCP2 K K_G (aTildeVec a) 0 = 0 := by
      ext i j; simp [BCP2_def, bCP2R_def, bCP2I_def, hb2T, Matrix.vecMulVec_apply]
    rw [ECPTilde_def, ECP_def, hB2T', hDT', Matrix.transpose_zero, add_zero, add_zero, BCP1_def,
      bCP1R_def, bCP1I_def, hb1T, add_zero]
    exact rank2_real_const_eq_smul_one (2 / Real.pi)
  have htr1 : ((1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ)).trace = 2 := by simp [Matrix.trace]
  have hcpos : 0 < (2 / Real.pi) ^ 4 := pow_pos (div_pos two_pos Real.pi_pos) 4
  have hgrad0 : gradU_J K K_G a 0 1 0 P U_t = 0 := by
    simp [gradU_J_def, K_G, U_t, hD, hDT]
  have hIco : Finset.Ico K_G (K + K_G) = {1} := by dsimp [K, K_G]; decide
  have hz_diff : ∀ k₄ : ℝ, zDC K K_G a 0 k₄ 0 P U - zDC K K_G a 0 k₄ 0 P U_t =
      -((3 * k₄ / 4) * (8 + 8 * (2 / Real.pi) ^ 4)) := fun k₄ ↦ by
    rw [neg_eq_iff_eq_neg.mp (zDC_split_in_U K K_G a 0 k₄ 0 P U),
      neg_eq_iff_eq_neg.mp (zDC_split_in_U K K_G a 0 k₄ 0 P U_t)]
    simp only [zDCNonNegQuadLinearInU_def, zDCConvexPartInU_def, hIco, K, K_G, Finset.range_one,
      Finset.sum_singleton, Nat.sub_self, hD, hDT, hB2, hB2T, hAD, hAT, hE, hET, U_t, U,
      Matrix.zero_mul, trace_zero, mul_zero, add_zero, zero_add, Matrix.transpose_zero,
      Matrix.transpose_one, Matrix.transpose_smul, Matrix.mul_one, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, htr1]
    ring
  have hp2 : zPaper 2 U - zDC K K_G a 0 2 0 P U_t = -(8 + 4 * (2 / Real.pi) ^ 4) := by
    simp only [zPaper, hIco, K, K_G, Finset.range_one, Finset.sum_singleton, Nat.sub_self, hAD,
      hE, hET, U, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, htr1]; ring
  have hna1 : zNoATilde U - zDC K K_G a 0 1 0 P U_t = -(6 + 3 * (2 / Real.pi) ^ 4) := by
    simp only [zNoATilde, hIco, K, K_G, Finset.range_one, Finset.sum_singleton, Nat.sub_self, hAD,
      hE, hET, U, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, htr1]; ring
  have hTay : zDC_TaylorU K K_G a 0 1 0 P U_t U - zDC_TaylorU K K_G a 0 1 0 P U_t U_t =
      -(6 + 6 * (2 / Real.pi) ^ 4) := by
    rw [zDC_TaylorU_self, zDC_TaylorU_def,
      neg_eq_iff_eq_neg.mp (zDC_split_in_U K K_G a 0 1 0 P U_t)]
    simp only [zDCNonNegQuadLinearInU_def, zDCConvexPartInU_def, hIco, K, K_G, Finset.range_one,
      Finset.sum_singleton, Nat.sub_self, hAD, hAT, hE, hET, U_t, U, Matrix.zero_mul, trace_zero,
      mul_zero, add_zero, zero_add, hgrad0, Matrix.transpose_zero, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, htr1]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> [have := hz_diff 2; have := hz_diff 1; skip; have := hz_diff 1] <;>
    linarith

/-- Concrete witness (`K = 2, K_G = 2, L = 2, a = ![1, 1], P = 1, U_t = 0`) showing that using
`D_nᵀ` on the tilde trace term and `3 σnP` instead of `2 σnP` in `eq_taylor_coeff_u` produces the
wrong linearizer of `zDCNonNegQuadLinearInU`. -/
theorem gradU_J_typo_counterexample :
    let K : ℕ := 2; let K_G : ℕ := 2; let L : ℕ := 2
    let a : Fin L → ℂ := ![1, 1]
    let P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ := 1
    let U_t : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ := 0
    let U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ :=
      Matrix.diagonal (fun i : Fin 2 × Fin K ↦ if i.2 = 0 then 1 else 0)
    let J_typo := ∑ n ∈ Finset.range K_G,
      let B := BCP K K_G a n; let B₁ := BCP1 K K_G a n; let B₂ := BCP2 K K_G a n
      let D := DCP K K_G a n; let BT := BCPTilde K K_G a n
      let B₁T := BCP1Tilde K K_G a n; let B₂T := BCP2Tilde K K_G a n; let DT := DCPTilde K K_G a n
      (3 : ℝ) • ((B * P + 2 • (D * U_t)).trace • Dᵀ + (BT * P + 2 • (DT * U_t)).trace • Dᵀ +
        (3 : ℝ) • Dᵀ + (3 : ℝ) • DTᵀ +
        (2 • (Dᵀ * U_t * Dᵀ) + B₁ * U_t * B₂ + B₂ * U_t * B₁ +
          Dᵀ * P * B₁ + D * P * B₂ + B₁ * P * D + B₂ * P * Dᵀ) +
        (2 • (DTᵀ * U_t * DTᵀ) + B₁T * U_t * B₂T + B₂T * U_t * B₁T +
          DTᵀ * P * B₁T + DT * P * B₂T + B₁T * P * DT + B₂T * P * DTᵀ))
    (J_typoᵀ * U).trace ≠ ((gradU_J K K_G a 0 1 1 P U_t)ᵀ * U).trace := by
  intro K K_G L a P U_t U J_typo
  have hD1_gen : ∀ c : Fin L → ℂ, DCP K K_G c 1 = 0 := fun c ↦ by
    have hb : bCP2 K K_G c 1 = 0 := by
      ext k; fin_cases k <;> simp [bCP2_apply, idftVec_apply, aCP2_apply, K, K_G]
    ext i j; simp [DCP_def, bCP2R_def, bCP2I_def, hb, Matrix.vecMulVec_apply]
  have hD1 : DCP K K_G a 1 = 0 := hD1_gen a
  have hDT1 : DCPTilde K K_G a 1 = 0 := by rw [DCPTilde_def]; exact hD1_gen (aTildeVec a)
  have hexp : Complex.exp (2 * Real.pi * Complex.I / 2) = -1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I / 2 = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
  have hb1_0 : bCP1 K K_G a 0 = fun k ↦ ((![(1 : ℝ), 1] k : ℝ) : ℂ) := by
    ext k; fin_cases k <;>
      simp [bCP1_apply, idftVec_apply, aCP1_apply, a, K, K_G, L, Matrix.unnormalizedDftMatrix_apply]
  have hb2_0 : bCP2 K K_G a 0 = fun k ↦ ((![(1 : ℝ), -1] k : ℝ) : ℂ) := by
    ext k; fin_cases k <;>
      simp [bCP2_apply, idftVec_apply, aCP2_apply, a, K, K_G, L,
        Matrix.unnormalizedDftMatrix_apply, hexp]
  have haT0 : aTilde a 0 = ((4 / Real.pi : ℝ) : ℂ) := by
    rw [aTilde_def, Fin.sum_univ_two]
    suffices ((sincPi (2⁻¹ : ℝ) : ℝ) : ℂ) +
        ((sincPi (2⁻¹ - 1 : ℝ) : ℝ) : ℂ) = 4 / (Real.pi : ℂ) by
      simpa [a, L]
    rw [show (2⁻¹ : ℝ) - 1 = -(2⁻¹ : ℝ) by norm_num, sincPi_half, sincPi_neg_half]; push_cast; ring
  have haT1 : aTilde a 1 = ((4 / (3 * Real.pi) : ℝ) : ℂ) := by
    rw [aTilde_def, Fin.sum_univ_two]
    suffices ((sincPi (1 + 2⁻¹ : ℝ) : ℝ) : ℂ) +
        ((sincPi (2⁻¹ : ℝ) : ℝ) : ℂ) = 4 / (3 * (Real.pi : ℂ)) by
      simpa [a, L]
    rw [show (1 : ℝ) + 2⁻¹ = 3 / 2 by norm_num, sincPi_three_halves, sincPi_half]; push_cast; ring
  have hb1T_0 : bCP1 K K_G (aTildeVec a) 0 =
      fun k ↦ ((![4 / Real.pi, 4 / Real.pi] k : ℝ) : ℂ) := by
    ext k; fin_cases k <;>
      simp [bCP1_apply, idftVec_apply, aCP1_apply, aTildeVec_apply, haT0, K, K_G, L,
        Matrix.unnormalizedDftMatrix_apply]
  have hb2T_0 : bCP2 K K_G (aTildeVec a) 0 =
      fun k ↦ ((![4 / (3 * Real.pi), -(4 / (3 * Real.pi))] k : ℝ) : ℂ) := by
    ext k; fin_cases k <;>
      simp [bCP2_apply, idftVec_apply, aCP2_apply, aTildeVec_apply, haT1, K, K_G, L,
        Matrix.unnormalizedDftMatrix_apply, hexp]
  have hdiagU : ∀ (M : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ),
      (M * U).trace = M (0, 0) (0, 0) + M (1, 0) (1, 0) := fun M ↦ by
    simp [Matrix.trace, U, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hDU : (DCP K K_G a 0 * U).trace = 2 := by
    rw [hdiagU, DCP_def, bCP1R_def, bCP1I_def, bCP2R_def, bCP2I_def, hb1_0, hb2_0,
      diag_vecMulVec_real _ _ 0 0, diag_vecMulVec_real _ _ 1 0]; norm_num
  have hDTU : (DCPTilde K K_G a 0 * U).trace = 32 / (3 * Real.pi ^ 2) := by
    rw [hdiagU, DCPTilde_def, DCP_def, bCP1R_def, bCP1I_def, bCP2R_def, bCP2I_def, hb1T_0, hb2T_0,
      diag_vecMulVec_real _ _ 0 0, diag_vecMulVec_real _ _ 1 0]; norm_num; ring
  have hBTP : (BCPTilde K K_G a 0 * P).trace = 640 / (9 * Real.pi ^ 2) := by
    simp only [P, Matrix.mul_one, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two,
      BCPTilde_def, BCP_def, BCP1_def, BCP2_def, bCP1R_def, bCP1I_def, bCP2R_def, bCP2I_def,
      hb1T_0, hb2T_0]
    dsimp only [K]
    simp only [Fin.sum_univ_two, Matrix.diag_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      cRealPart_apply, cImagPart_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue, ↓reduceIte, one_ne_zero, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have htr_D_symm : ∀ (M : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ),
      (Mᵀ * U).trace = (M * U).trace := fun M ↦ by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      (Matrix.isSymm_diagonal _).eq, Matrix.trace_mul_comm]
  have h_gap : (J_typoᵀ * U).trace - ((gradU_J K K_G a 0 1 1 P U_t)ᵀ * U).trace =
      3 * ((BCPTilde K K_G a 0 * P).trace * ((DCP K K_G a 0 * U).trace -
        (DCPTilde K K_G a 0 * U).trace) +
        ((DCP K K_G a 0 * U).trace + (DCPTilde K K_G a 0 * U).trace)) := by
    simp only [J_typo, gradU_J_def, K_G, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, U_t, hD1, hDT1, Matrix.transpose_zero, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, smul_zero, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      htr_D_symm, Matrix.transpose_transpose]
    ring
  rw [hDU, hDTU, hBTP] at h_gap
  have hpi : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h1 : 32 / (3 * Real.pi ^ 2) < 2 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hmul : 0 < 640 / (9 * Real.pi ^ 2) * (2 - 32 / (3 * Real.pi ^ 2)) :=
    mul_pos (by positivity) (sub_pos.mpr h1)
  intro h; linarith [show 0 < 2 + 32 / (3 * Real.pi ^ 2) by positivity]

/-- Concrete witness (`M = 2, K = 1, K_G = 1, P = 1`) showing that placing `-Tr(P)` inside the
sum and omitting `M` in `2 r^{(l)}` in `eq_UB_U_transform` disagrees with `aISPLDMat = Smax`. -/
theorem r_l_typo_counterexample :
    let K : ℕ := 1; let K_G : ℕ := 1; let M : ℕ := 2
    let P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ := 1
    let U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ :=
      Matrix.diagonal (fun i : Fin 2 × Fin K ↦ if i.1 = 0 then 1 else 0)
    let r_l : ℝ := 1; let Smax : ℝ := -2
    let S := (Finset.univ ×ˢ velRange M).filter
      (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0)
    let paperLHS (r : ℝ) : ℝ :=
      ∑ rv ∈ S, (-P.trace + Real.sqrt (gTildeRV K M rv.1 rv.2 P - 2 * r))
    aISPLDRadicalScalar K K_G M P r_l = Smax ∧ aISPLDMat K K_G M P U = Smax ∧
      paperLHS r_l = -2 + Real.sqrt 6 ∧ paperLHS r_l ≠ Smax ∧
      paperLHS 4 = Smax ∧ ¬ (4 ≤ ∑ i, U.diag i ^ 2) := by
  intro K K_G M P U r_l Smax S paperLHS
  have hS : (Finset.univ ×ˢ velRange M).filter
      (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0) = {((0 : Fin 1), (-1 : ℤ))} := by
    dsimp [K_G, M]; rw [velRange_def]; decide
  have hP_tr : P.trace = 2 := by simp [Matrix.trace, P]
  have hg : gTildeRV K M 0 (-1) P = 8 := by
    simp [gTildeRV_def, fSensingR_def, fSensingI_def, P, K, M]; norm_num
  have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hr_eq : aISPLDRadicalScalar K K_G M P r_l = Smax := by
    rw [aISPLDRadicalScalar_def, hS, Finset.sum_singleton, hP_tr]
    dsimp only [Fin.val_zero]; rw [hg]; norm_num [M, K_G, r_l, Smax, h4]
  have hUsum : ∑ i : Fin 2 × Fin K, U.diag i ^ 2 = 1 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]; simp [U, K]
  have hp1 : paperLHS r_l = -2 + Real.sqrt 6 := by
    dsimp only [paperLHS, S]; rw [hS, Finset.sum_singleton, hP_tr]
    dsimp only [Fin.val_zero]; rw [hg]; norm_num [r_l]
  have hp4 : paperLHS 4 = Smax := by
    dsimp only [paperLHS, S]; rw [hS, Finset.sum_singleton, hP_tr]
    dsimp only [Fin.val_zero]; rw [hg]; norm_num [Smax]
  refine ⟨hr_eq, by rw [aISPLDMat_eq_aISPLDRadicalScalar, hUsum]; exact hr_eq, hp1, ?_, hp4, ?_⟩
  · rw [hp1]; intro h; have hsq : Real.sqrt 6 = 0 := by linarith
    have : (6 : ℝ) = 0 := by
      have h2 := congrArg (fun x : ℝ ↦ x ^ 2) hsq
      rwa [Real.sq_sqrt (by norm_num), zero_pow (by norm_num)] at h2
    norm_num at this
  · rw [hUsum]; norm_num

/-- Concrete PSD witness (`K = 1, v = (1, 1), U = I_2`) showing that interpreting the literal
`‖diag(U)‖` norm typo in `eq_UB_U_radar` as broadcasting the scalar `l₂`-norm `‖diag(U)‖₂` against
`v` yields `((∑ v_i) ‖diag(U)‖₂)² / ‖v‖² = 4 > 2 = ‖diag(U)‖²`, violating the inequality on a
strictly positive-definite feasible `U` with `v ≠ 0`. -/
theorem psca_norm_typo_counterexample :
    let K : ℕ := 1
    let v : Fin 2 × Fin K → ℝ := fun _ ↦ 1
    let U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ := 1
    U.PosSemidef ∧ v ≠ 0 ∧ ∑ i, U.diag i ^ 2 = 2 ∧
      ((∑ i, v i) * Real.sqrt (∑ i, U.diag i ^ 2)) ^ 2 / ∑ i, v i ^ 2 = 4 ∧
      ¬ (((∑ i, v i) * Real.sqrt (∑ i, U.diag i ^ 2)) ^ 2 / ∑ i, v i ^ 2 ≤
        ∑ i, U.diag i ^ 2) := by
  intro K v U
  have hv_ne : v ≠ 0 := fun h ↦ by have := congrFun h (0, 0); norm_num [v] at this
  have hU_sq : ∑ i : Fin 2 × Fin K, U.diag i ^ 2 = 2 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]; simp [U, K]; norm_num
  have hv_sum : ∑ i : Fin 2 × Fin K, v i = 2 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]; simp [v, K]; norm_num
  have hv_sq : ∑ i : Fin 2 × Fin K, v i ^ 2 = 2 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]; simp [v, K]; norm_num
  have hlhs : ((∑ i, v i) * Real.sqrt (∑ i, U.diag i ^ 2)) ^ 2 / ∑ i, v i ^ 2 = 4 := by
    rw [hv_sum, hU_sq, hv_sq, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact ⟨Matrix.PosSemidef.one, hv_ne, hU_sq, hlhs, by rw [hlhs, hU_sq]; norm_num⟩

end Counterexamples

end Papers.arxiv_2311_00104

end
