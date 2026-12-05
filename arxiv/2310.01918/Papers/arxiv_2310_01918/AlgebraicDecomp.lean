module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiming Jiang, Johann A. Gagnon-Bartsch,
   Terence P. Speed, "Building A Theoretical Foundation for Combining Negative Controls and
   Replicates", arXiv:2310.01918 (v2), https://arxiv.org/abs/2310.01918. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2310_01918.Model

import all Papers.arxiv_2310_01918.Model
import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Deterministic Matrix Decompositions for RUV-III and PRPS
Main declarations: `ruvWHat_mul_ruvAlphaHat_decomp`, `g_pop`, `g_pop_sub_ge`,
`frobNormSq_leadingTerm_sub_g_pop_eq_sum_d`, `projMat`, `schur_proj_and_Q_decomp`,
`l2_opNorm_sq_centeringPerp_mul_Q_Lambda_le`, `IsAveragingMatrix`,
`prps_eigendecomp_and_estimator_reduction` (`aism.tex`,
`arXiv:2310.01918v2`, `eq:equ1`–`eq:prps_Wahat`; source discrepancies: None).
-/
public section
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
namespace Papers.arxiv_2310_01918
section ModelDefs
variable {m s n n_c k₀ k : ℕ}
private lemma onesCol_apply (m : ℕ) (i : Fin m) (j : Fin 1) : onesCol m i j = 1 := rfl
private lemma repProj_def (M : Matrix (Fin m) (Fin s) ℝ) : repProj M = M * (Mᵀ * M)⁻¹ * Mᵀ := rfl
private lemma repPerp_def (M : Matrix (Fin m) (Fin s) ℝ) : repPerp M = 1 - repProj M := rfl
private lemma firstCols_apply (U : Matrix (Fin m) (Fin m) ℝ) (hk : k ≤ m) (i : Fin m) (j : Fin k) :
    firstCols U hk i j = U i ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := rfl
private lemma extraCols_apply (U : Matrix (Fin m) (Fin m) ℝ) (hk : k ≤ m) (i : Fin m)
    (j : Fin (k - k₀)) : extraCols U (k₀ := k₀) hk i j = U i ⟨k₀ + j.1, by omega⟩ := rfl
private lemma negControlSubmatrix_apply (hnc : n_c ≤ n) (Y : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (j : Fin n_c) : negControlSubmatrix hnc Y i j = Y i ⟨j.1, lt_of_lt_of_le j.2 hnc⟩ := rfl
private lemma nonControlSubmatrix_apply (hnc : n_c ≤ n) (Y : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (j : Fin (n - n_c)) : nonControlSubmatrix hnc Y i j = Y i ⟨n_c + j.1, by omega⟩ := rfl
private lemma ruvAlphaHat_def (U : Matrix (Fin m) (Fin m) ℝ) (hk : k ≤ m)
    (Y : Matrix (Fin m) (Fin n) ℝ) : ruvAlphaHat U hk Y = (firstCols U hk)ᵀ * Y := rfl
private lemma ruvWHat_def (hnc : n_c ≤ n) (U : Matrix (Fin m) (Fin m) ℝ) (hk : k ≤ m)
    (Y : Matrix (Fin m) (Fin n) ℝ) : ruvWHat hnc U hk Y = centeringPerp m *
      negControlSubmatrix hnc Y * (negControlSubmatrix hnc Y)ᵀ * firstCols U hk *
      ((firstCols U hk)ᵀ * negControlSubmatrix hnc Y * (negControlSubmatrix hnc Y)ᵀ *
        firstCols U hk)⁻¹ := rfl
end ModelDefs
private lemma centeringPerp_mul_onesCol_all (m : ℕ) : centeringPerp m * onesCol m = 0 :=
  m.eq_zero_or_pos.elim (fun h ↦ by subst h; ext i; exact Fin.elim0 i) centeringPerp_mul_onesCol
private lemma symm_nonsing_inv {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (h : Aᵀ = A) : A⁻¹ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, h]
private lemma posDef_det {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (h : A.PosDef) : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit
@[simp] private lemma castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m j := by simp [Fin.ext_iff]; omega
@[simp] private lemma natAdd_ne_castAdd {m n : ℕ} (i : Fin n) (j : Fin m) :
    Fin.natAdd m i ≠ Fin.castAdd n j := (castAdd_ne_natAdd j i).symm
/-- Canonical index equivalence `Fin k₀ ⊕ Fin (k - k₀) ≃ Fin k` when `k₀ ≤ k`. -/
def splitFinEquiv {k₀ k : ℕ} (hk₀ : k₀ ≤ k) : Fin k₀ ⊕ Fin (k - k₀) ≃ Fin k :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk₀))
theorem splitFinEquiv_def {k₀ k : ℕ} (hk₀ : k₀ ≤ k) :
    splitFinEquiv hk₀ = finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk₀)) := by rfl
private lemma splitFinEquiv_inl {k₀ k : ℕ} (hk₀ : k₀ ≤ k) (j : Fin k₀) :
    splitFinEquiv hk₀ (Sum.inl j) = ⟨j.1, lt_of_lt_of_le j.2 hk₀⟩ := by ext; simp [splitFinEquiv]
private lemma splitFinEquiv_inr {k₀ k : ℕ} (hk₀ : k₀ ≤ k) (j : Fin (k - k₀)) :
    splitFinEquiv hk₀ (Sum.inr j) = ⟨k₀ + j.1, by omega⟩ := by ext; simp [splitFinEquiv]
/-- Orthogonal column-space projection matrix `projMat Z = Z (Zᵀ Z)⁻¹ Zᵀ`. -/
noncomputable def projMat {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (Z : Matrix n k ℝ) : Matrix n n ℝ := Z * (Zᵀ * Z)⁻¹ * Zᵀ
theorem projMat_def {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] (Z : Matrix n k ℝ) :
    projMat Z = Z * (Zᵀ * Z)⁻¹ * Zᵀ := by rfl
private lemma projMat_transpose {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (Z : Matrix n k ℝ) : (projMat Z)ᵀ = projMat Z := by
  simp [projMat, Matrix.transpose_mul, symm_nonsing_inv (by simp : (Zᵀ * Z)ᵀ = Zᵀ * Z),
    Matrix.mul_assoc]
private lemma projMat_idem_and_trace {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {Z : Matrix n k ℝ} (hu : IsUnit (Zᵀ * Z).det) :
    projMat Z * projMat Z = projMat Z ∧ (projMat Z).trace = Fintype.card k :=
  ⟨by rw [projMat, Matrix.mul_assoc (Z * (Zᵀ * Z)⁻¹) Zᵀ, ← Matrix.mul_assoc Zᵀ,
        ← Matrix.mul_assoc Zᵀ Z, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul],
   by rw [projMat, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu]; simp⟩
/-- When `Zᵀ * Z` is positive definite, `projMat Z` is symmetric, idempotent, PSD, and `‖·‖ ≤ 1`. -/
theorem projMat_symm_idempotent_norm_le_one {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {Z : Matrix n k ℝ} (hZ : (Zᵀ * Z).PosDef) :
    (projMat Z)ᵀ = projMat Z ∧ projMat Z * projMat Z = projMat Z ∧
      (projMat Z).PosSemidef ∧ (1 - projMat Z).PosSemidef ∧ ‖projMat Z‖ ≤ 1 := by
  have hidem := (projMat_idem_and_trace (posDef_det hZ)).1
  obtain ⟨h1, h2, h3, _⟩ := isSymm_idempotent_posSemidef_and_norm_le_one (projMat_transpose Z) hidem
  exact ⟨projMat_transpose Z, hidem, h1, h2, h3⟩

/-! ### 1. Orthogonal Annihilation and `T₁..T₄` Perturbation Expansion -/
section PerturbationExpansion
variable {m s p n n_c k₀ k : ℕ} {M : Matrix (Fin m) (Fin s) ℝ} {Y ε : Matrix (Fin m) (Fin n) ℝ}
  {μ : Matrix (Fin 1) (Fin n) ℝ} {X : Matrix (Fin s) (Fin p) ℝ} {β : Matrix (Fin p) (Fin n) ℝ}
  {W : Matrix (Fin m) (Fin k₀) ℝ} {α : Matrix (Fin k₀) (Fin n) ℝ} {U : Matrix (Fin m) (Fin m) ℝ}
  {Y_c ε_c : Matrix (Fin m) (Fin n_c) ℝ} {μ_c : Matrix (Fin 1) (Fin n_c) ℝ}
  {α_c : Matrix (Fin k₀) (Fin n_c) ℝ} {d : Fin m → ℝ}
/-- Orthogonal annihilation `U_{(k)}ᵀ 1_m = 0` under positive leading eigenvalues. -/
theorem firstCols_transpose_mul_onesCol (hM : IsMappingMatrix M) (Y : Matrix (Fin m) (Fin n) ℝ)
    (hU : IsRuvEigendecomp (repPerp M * Y * Yᵀ * repPerp M) U d) (hk : k ≤ m)
    (hd_pos : ∀ j : Fin k, 0 < d ⟨j.1, lt_of_lt_of_le j.2 hk⟩) :
    (firstCols U hk)ᵀ * onesCol m = 0 := (hU.repPerp_orthogonality hM Y hd_pos).2.2
/-- Orthogonal annihilation `U_{(k)}ᵀ M = 0` under positive leading eigenvalues. -/
theorem firstCols_transpose_mul_mapping (hM : IsMappingMatrix M) (Y : Matrix (Fin m) (Fin n) ℝ)
    (hU : IsRuvEigendecomp (repPerp M * Y * Yᵀ * repPerp M) U d) (hk : k ≤ m)
    (hd_pos : ∀ j : Fin k, 0 < d ⟨j.1, lt_of_lt_of_le j.2 hk⟩) :
    (firstCols U hk)ᵀ * M = 0 := (hU.repPerp_orthogonality hM Y hd_pos).2.1
/-- Centered negative-control identity `P_{1⊥} Y_c = W α_c + P_{1⊥} ε_c`. -/
theorem centeringPerp_mul_Yc (hW : (onesCol m)ᵀ * W = 0)
    (hYc : Y_c = onesCol m * μ_c + W * α_c + ε_c) :
    centeringPerp m * Y_c = W * α_c + centeringPerp m * ε_c := by
  rw [hYc]; simp only [Matrix.mul_add, ← Matrix.mul_assoc, centeringPerp_mul_onesCol_all m,
    centeringPerp_mul_of_onesCol_transpose_mul_eq_zero hW, Matrix.zero_mul, zero_add]
/-- Projected negative-control identity `U_{(k)}ᵀ Y_c = U_{(k)}ᵀ W α_c + U_{(k)}ᵀ ε_c`. -/
theorem firstCols_transpose_mul_Yc (hM : IsMappingMatrix M) (Y : Matrix (Fin m) (Fin n) ℝ)
    (hU : IsRuvEigendecomp (repPerp M * Y * Yᵀ * repPerp M) U d) (hk : k ≤ m)
    (hd_pos : ∀ j : Fin k, 0 < d ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
    (hYc : Y_c = onesCol m * μ_c + W * α_c + ε_c) :
    (firstCols U hk)ᵀ * Y_c = (firstCols U hk)ᵀ * W * α_c + (firstCols U hk)ᵀ * ε_c := by
  rw [hYc]; simp only [Matrix.mul_add, ← Matrix.mul_assoc,
    firstCols_transpose_mul_onesCol hM Y hU hk hd_pos, Matrix.zero_mul, zero_add]
/-- Estimated factor-loading identity `\hat{α}_{(k)} = U_{(k)}ᵀ W α + U_{(k)}ᵀ ε`. -/
theorem ruvAlphaHat_eq (hM : IsMappingMatrix M) (hY : Y = onesCol m * μ + M * X * β + W * α + ε)
    (hU : IsRuvEigendecomp (repPerp M * Y * Yᵀ * repPerp M) U d) (hk : k ≤ m)
    (hd_pos : ∀ j : Fin k, 0 < d ⟨j.1, lt_of_lt_of_le j.2 hk⟩) :
    ruvAlphaHat U hk Y = (firstCols U hk)ᵀ * W * α + (firstCols U hk)ᵀ * ε := by
  rw [ruvAlphaHat_def, hY]; simp only [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.zero_mul,
    firstCols_transpose_mul_onesCol hM Y hU hk hd_pos,
    firstCols_transpose_mul_mapping hM Y hU hk hd_pos, zero_add]
/-- Negative-control Gram decomposition `U_{(k)}ᵀ Y_c Y_cᵀ U_{(k)} = G + Δ`. -/
theorem gram_Yc_eq_add (hM : IsMappingMatrix M) (Y : Matrix (Fin m) (Fin n) ℝ)
    (hU : IsRuvEigendecomp (repPerp M * Y * Yᵀ * repPerp M) U d) (hk : k ≤ m)
    (hd_pos : ∀ j : Fin k, 0 < d ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
    (hYc : Y_c = onesCol m * μ_c + W * α_c + ε_c) :
    let B := (firstCols U hk)ᵀ * W; let G := B * (α_c * α_cᵀ) * Bᵀ
    let ξ_c := (firstCols U hk)ᵀ * ε_c; let Δ₁ := B * α_c * ξ_cᵀ; let Δ₂ := ξ_c * ξ_cᵀ
    (firstCols U hk)ᵀ * Y_c * Y_cᵀ * firstCols U hk = G + (Δ₁ + Δ₁ᵀ + Δ₂) := by
  intro B G ξ_c Δ₁ Δ₂; rw [show (firstCols U hk)ᵀ * Y_c * Y_cᵀ * firstCols U hk =
    ((firstCols U hk)ᵀ * Y_c) * ((firstCols U hk)ᵀ * Y_c)ᵀ by simp [Matrix.mul_assoc],
    firstCols_transpose_mul_Yc hM Y hU hk hd_pos hYc]
  simp only [B, G, ξ_c, Δ₁, Δ₂, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
/-- Centered negative-control cross-product decomposition `P_{1⊥} Y_c Y_cᵀ U_{(k)} = H + Γ`. -/
theorem cross_Yc_eq_add (hM : IsMappingMatrix M) (Y : Matrix (Fin m) (Fin n) ℝ)
    (hU : IsRuvEigendecomp (repPerp M * Y * Yᵀ * repPerp M) U d) (hk : k ≤ m)
    (hd_pos : ∀ j : Fin k, 0 < d ⟨j.1, lt_of_lt_of_le j.2 hk⟩) (hW : (onesCol m)ᵀ * W = 0)
    (hYc : Y_c = onesCol m * μ_c + W * α_c + ε_c) :
    let B := (firstCols U hk)ᵀ * W; let H := W * (α_c * α_cᵀ) * Bᵀ
    let ξ_c := (firstCols U hk)ᵀ * ε_c; let η_c := centeringPerp m * ε_c
    centeringPerp m * Y_c * Y_cᵀ * firstCols U hk =
      H + (W * α_c * ξ_cᵀ + η_c * α_cᵀ * Bᵀ + η_c * ξ_cᵀ) := by
  intro B H ξ_c η_c; rw [show centeringPerp m * Y_c * Y_cᵀ * firstCols U hk =
    (centeringPerp m * Y_c) * ((firstCols U hk)ᵀ * Y_c)ᵀ by simp [Matrix.mul_assoc],
    centeringPerp_mul_Yc hW hYc, firstCols_transpose_mul_Yc hM Y hU hk hd_pos hYc]
  simp only [B, H, ξ_c, η_c, Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_assoc]; abel
/-- Perturbation expansion `\hat{W}_{(k)} \hat{α}_{(k)} = H G⁻¹ B α + T₁ + T₂ + T₃ + T₄`. -/
theorem ruvWHat_mul_ruvAlphaHat_decomp (hnc : n_c ≤ n) (hM : IsMappingMatrix M)
    (hW : (onesCol m)ᵀ * W = 0) (hY : Y = onesCol m * μ + M * X * β + W * α + ε)
    (hYc : negControlSubmatrix hnc Y = onesCol m * μ_c + W * α_c + ε_c)
    (hU : IsRuvEigendecomp (repPerp M * Y * Yᵀ * repPerp M) U d) (hk : k ≤ m)
    (hd_pos : ∀ j : Fin k, 0 < d ⟨j.1, lt_of_lt_of_le j.2 hk⟩) :
    let B := (firstCols U hk)ᵀ * W; let A_c := α_c * α_cᵀ; let G := B * A_c * Bᵀ
    let H := W * A_c * Bᵀ; let ξ := (firstCols U hk)ᵀ * ε; let ξ_c := (firstCols U hk)ᵀ * ε_c
    let η_c := centeringPerp m * ε_c; let Δ₁ := B * α_c * ξ_cᵀ; let Δ := Δ₁ + Δ₁ᵀ + ξ_c * ξ_cᵀ
    let Q := (1 + Δ * G⁻¹)⁻¹; let Γ := W * α_c * ξ_cᵀ + η_c * α_cᵀ * Bᵀ + η_c * ξ_cᵀ
    let T₁ := H * G⁻¹ * (Q - 1) * B * α; let T₂ := Γ * G⁻¹ * Q * B * α
    let T₃ := H * G⁻¹ * Q * ξ; let T₄ := Γ * G⁻¹ * Q * ξ
    IsUnit G.det → IsUnit (1 + Δ * G⁻¹).det →
      ruvWHat hnc U hk Y * ruvAlphaHat U hk Y = H * G⁻¹ * B * α + T₁ + T₂ + T₃ + T₄ := by
  intro B A_c G H ξ ξ_c η_c Δ₁ Δ Q Γ T₁ T₂ T₃ T₄ hG hQ
  have hgram : _ = G + Δ := gram_Yc_eq_add hM Y hU hk hd_pos hYc
  have hcross : _ = H + Γ := cross_Yc_eq_add hM Y hU hk hd_pos hW hYc
  have hGΔ : (G + Δ)⁻¹ = G⁻¹ * Q := Matrix.inv_eq_left_inv (by
    rw [show G + Δ = (1 + Δ * G⁻¹) * G by rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hG, Matrix.mul_one], Matrix.mul_assoc G⁻¹, ← Matrix.mul_assoc Q,
      Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul, Matrix.nonsing_inv_mul _ hG])
  rw [ruvWHat_def, hcross, hgram, hGΔ, show ruvAlphaHat U hk Y = B * α + ξ by
    simpa [B, ξ, Matrix.mul_assoc] using ruvAlphaHat_eq hM hY hU hk hd_pos]
  simp only [T₁, T₂, T₃, T₄, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_one, Matrix.mul_assoc]; abel
/-- Square nonsingularity specialization (`k = k₀`): `H G⁻¹ B α = W α`. -/
theorem leadingTerm_eq_W_mul_alpha (W : Matrix (Fin m) (Fin k₀) ℝ) (α : Matrix (Fin k₀) (Fin n) ℝ)
    {B A_c : Matrix (Fin k₀) (Fin k₀) ℝ} (hB : IsUnit B.det) (hAc : IsUnit A_c.det) :
    (W * A_c * Bᵀ) * (B * A_c * Bᵀ)⁻¹ * B * α = W * α := by
  have hG : IsUnit (B * A_c * Bᵀ).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; exact (hB.mul hAc).mul hB
  rw [← show W * B⁻¹ * (B * A_c * Bᵀ) = W * A_c * Bᵀ by rw [Matrix.mul_assoc W B⁻¹,
      ← Matrix.mul_assoc B⁻¹, ← Matrix.mul_assoc B⁻¹, Matrix.nonsing_inv_mul _ hB, Matrix.one_mul,
      ← Matrix.mul_assoc], Matrix.mul_assoc (W * B⁻¹), Matrix.mul_nonsing_inv _ hG, Matrix.mul_one,
    Matrix.mul_assoc W, Matrix.nonsing_inv_mul _ hB, Matrix.mul_one]
end PerturbationExpansion
/-! ### 2. Frobenius Trace Functional, Projection Gap, and `d₁..d₅` Expansion -/
section Theorem2Algebra
variable {m s n n_c k₀ k : ℕ}
/-- Squared Frobenius norm of `H G⁻¹ B α` as a cyclic trace. -/
theorem frobNormSq_leadingTerm_eq_trace (W : Matrix (Fin m) (Fin k₀) ℝ)
    (α : Matrix (Fin k₀) (Fin n) ℝ) (α_c : Matrix (Fin k₀) (Fin n_c) ℝ)
    (B : Matrix (Fin k) (Fin k₀) ℝ) :
    let A_c := α_c * α_cᵀ; let G := B * A_c * Bᵀ; let H := W * A_c * Bᵀ
    frobNormSq (H * G⁻¹ * B * α) =
      (G⁻¹ * B * A_c * Wᵀ * W * A_c * Bᵀ * G⁻¹ * B * (α * αᵀ) * Bᵀ).trace := by
  intro A_c G H; have hAc : A_cᵀ = A_c := by simp [A_c]
  have hGi := symm_nonsing_inv (by simp [G, Matrix.transpose_mul, hAc, Matrix.mul_assoc] : Gᵀ = G)
  rw [frobNormSq_def, Matrix.transpose_mul, Matrix.mul_assoc αᵀ, Matrix.trace_mul_comm]
  simp only [H, Matrix.transpose_mul, Matrix.transpose_transpose, hAc, hGi, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Bᵀ]; simp only [Matrix.mul_assoc]
/-- Population trace functional `g_pop n W Sigma B`. -/
noncomputable def g_pop (n : ℕ) (W : Matrix (Fin m) (Fin k₀) ℝ) (Sigma : Matrix (Fin k₀) (Fin k₀) ℝ)
    (B : Matrix (Fin k) (Fin k₀) ℝ) : ℝ :=
  (n : ℝ) * (W * Sigma * Bᵀ * (B * Sigma * Bᵀ)⁻¹ * B * Sigma * Wᵀ).trace
theorem g_pop_def (n : ℕ) (W : Matrix (Fin m) (Fin k₀) ℝ)
    (Sigma : Matrix (Fin k₀) (Fin k₀) ℝ) (B : Matrix (Fin k) (Fin k₀) ℝ) : g_pop n W Sigma B =
      (n : ℝ) * (W * Sigma * Bᵀ * (B * Sigma * Bᵀ)⁻¹ * B * Sigma * Wᵀ).trace := by rfl
/-- When `k = k₀` and `B`, `Sigma` are nonsingular, `g_pop n W Sigma B = n * tr(W Sigma Wᵀ)`. -/
theorem g_pop_k0_eq (n : ℕ) (W : Matrix (Fin m) (Fin k₀) ℝ) {Sigma B : Matrix (Fin k₀) (Fin k₀) ℝ}
    (hB : IsUnit B.det) (hSigma : IsUnit Sigma.det) :
    g_pop n W Sigma B = (n : ℝ) * (W * Sigma * Wᵀ).trace := by
  rw [g_pop_def]; congr 2
  simpa only [Matrix.mul_assoc] using leadingTerm_eq_W_mul_alpha W (Sigma * Wᵀ) hB hSigma
/-- Symmetry, idempotence, trace `k₀ - k`, and eigenvalue lower bound on the `g_pop` gap. -/
theorem g_pop_sub_ge (hk₀ : 0 < k₀) (n : ℕ) {M : Matrix (Fin m) (Fin s) ℝ} (hM : IsMappingMatrix M)
    (W : Matrix (Fin m) (Fin k₀) ℝ) {Sigma : Matrix (Fin k₀) (Fin k₀) ℝ} (hSigma : Sigma.PosDef)
    {B : Matrix (Fin k) (Fin k₀) ℝ} (hBSB : IsUnit (B * Sigma * Bᵀ).det) :
    let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩; let R := CFC.sqrt Sigma
    let P_perp : Matrix (Fin k₀) (Fin k₀) ℝ := 1 - R * Bᵀ * (B * Sigma * Bᵀ)⁻¹ * B * R
    P_perpᵀ = P_perp ∧ P_perp * P_perp = P_perp ∧ P_perp.trace = (k₀ : ℝ) - (k : ℝ) ∧
      (n : ℝ) * (W * Sigma * Wᵀ).trace - g_pop n W Sigma B =
        (n : ℝ) * (W * R * P_perp * R * Wᵀ).trace ∧
      hSigma.isHermitian.minEigenvalue * ((k₀ : ℝ) - (k : ℝ)) * lambdaMinWithin hk₀ hM W * (n : ℝ) ≤
        (n : ℝ) * (W * Sigma * Wᵀ).trace - g_pop n W Sigma B := by
  intro _ R P_perp; let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
  have hR_symm : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hSigma.posDef_cfc_sqrt.isHermitian.eq]
  have hR_sq : R * R = Sigma := CFC.sqrt_mul_sqrt_self Sigma hSigma.posSemidef.nonneg
  have hRR : ∀ {q : ℕ} (Z : Matrix (Fin k₀) (Fin q) ℝ), R * (R * Z) = Sigma * Z :=
    fun Z ↦ by rw [← Matrix.mul_assoc, hR_sq]
  have hgram : (R * Bᵀ)ᵀ * (R * Bᵀ) = B * Sigma * Bᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hR_symm, Matrix.mul_assoc, hRR]
  have hP_eq : P_perp = 1 - projMat (R * Bᵀ) := by
    dsimp only [P_perp]; rw [← hgram]
    simp only [projMat, Matrix.transpose_mul, Matrix.transpose_transpose, hR_symm, Matrix.mul_assoc]
  obtain ⟨hPB_idem, hPB_tr⟩ := projMat_idem_and_trace (hgram ▸ hBSB)
  have hP_symm : P_perpᵀ = P_perp := by rw [hP_eq]; simp [projMat_transpose]
  have hP_idem : P_perp * P_perp = P_perp := by
    rw [hP_eq]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      hPB_idem]; abel
  have hP_tr : P_perp.trace = (k₀ : ℝ) - (k : ℝ) := by rw [hP_eq, Matrix.trace_sub, hPB_tr]; simp
  have hdiff : (n : ℝ) * (W * Sigma * Wᵀ).trace - g_pop n W Sigma B =
      (n : ℝ) * (W * R * P_perp * R * Wᵀ).trace := by
    simp only [P_perp, g_pop_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc,
      hRR, Matrix.trace_sub, mul_sub]
  have hP_psd := (isSymm_idempotent_posSemidef_and_norm_le_one hP_symm hP_idem).1
  have hRPR_psd : (R * P_perp * R).PosSemidef := by
    simpa [hR_symm] using posSemidef_mul_mul_transpose hP_psd R
  have hlb : ∀ {A C : Matrix (Fin k₀) (Fin k₀) ℝ} (hA : A.IsHermitian), C.PosSemidef →
      hA.minEigenvalue * C.trace ≤ (A * C).trace := fun hA hC ↦ by
    simpa [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul] using
      trace_mul_le_trace_mul_of_posSemidef_sub (posSemidef_sub_minEigenvalue_smul_one hA) hC
  have hWtW := posSemidef_transpose_mul W
  have hlam := minEigenvalue_repPerp_le_minEigenvalue hk₀ hM W
  have hlb1 := hlb hSigma.isHermitian hP_psd; have hlb2 := hlb hWtW.isHermitian hRPR_psd
  refine ⟨hP_symm, hP_idem, hP_tr, hdiff, ?_⟩
  rw [hdiff, mul_comm (n : ℝ)]; refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)
  rw [Matrix.mul_assoc W, Matrix.mul_assoc W, Matrix.mul_assoc W, Matrix.trace_mul_comm W,
    Matrix.mul_assoc (R * P_perp * R) Wᵀ W, Matrix.trace_mul_comm (R * P_perp * R) (Wᵀ * W),
    ← hP_tr]
  exact (mul_le_mul_of_nonneg_left hlam (mul_nonneg
      (hSigma.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hSigma.posSemidef)
      hP_psd.trace_nonneg)).trans
    ((mul_le_mul_of_nonneg_right hlb1 ((lambdaMinWithin_nonneg hk₀ hM W).trans hlam)).trans
      (by rwa [Matrix.trace_mul_comm (R * P_perp) R, ← Matrix.mul_assoc, hR_sq, mul_comm] at hlb2))
/-- Telescoping trace expansion `frobNormSq (H G⁻¹ B α) - g_pop n W Sigma B = d₁ + ... + d₅`. -/
theorem frobNormSq_leadingTerm_sub_g_pop_eq_sum_d (hnc : n_c ≠ 0) (W : Matrix (Fin m) (Fin k₀) ℝ)
    (α : Matrix (Fin k₀) (Fin n) ℝ) (α_c : Matrix (Fin k₀) (Fin n_c) ℝ)
    (Sigma : Matrix (Fin k₀) (Fin k₀) ℝ) (B : Matrix (Fin k) (Fin k₀) ℝ) :
    let A_c := α_c * α_cᵀ; let G := B * A_c * Bᵀ; let H := W * A_c * Bᵀ
    let S_c := (n_c : ℝ) • Sigma; let G_c := B * S_c * Bᵀ
    let d₁ := ((G⁻¹ - G_c⁻¹) * B * A_c * Wᵀ * W * A_c * Bᵀ * G⁻¹ * B * (α * αᵀ) * Bᵀ).trace
    let d₂ := (G_c⁻¹ * B * (A_c - S_c) * Wᵀ * W * A_c * Bᵀ * G⁻¹ * B * (α * αᵀ) * Bᵀ).trace
    let d₃ := (G_c⁻¹ * B * S_c * Wᵀ * W * (A_c - S_c) * Bᵀ * G⁻¹ * B * (α * αᵀ) * Bᵀ).trace
    let d₄ := (G_c⁻¹ * B * S_c * Wᵀ * W * S_c * Bᵀ * (G⁻¹ - G_c⁻¹) * B * (α * αᵀ) * Bᵀ).trace
    let d₅ := (G_c⁻¹ * B * S_c * Wᵀ * W * S_c * Bᵀ * G_c⁻¹ * B * (α * αᵀ - (n : ℝ) • Sigma) *
      Bᵀ).trace
    frobNormSq (H * G⁻¹ * B * α) - g_pop n W Sigma B = d₁ + d₂ + d₃ + d₄ + d₅ := by
  intro A_c G H S_c G_c d₁ d₂ d₃ d₄ d₅; have hnc_r : (n_c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnc
  set X₀ := G⁻¹ * B * A_c * Wᵀ * W * A_c * Bᵀ * G⁻¹ * B * (α * αᵀ) * Bᵀ
  set X₅ := G_c⁻¹ * B * S_c * Wᵀ * W * S_c * Bᵀ * G_c⁻¹ * B * ((n : ℝ) • Sigma) * Bᵀ
  have hX0 : frobNormSq (H * G⁻¹ * B * α) = X₀.trace := frobNormSq_leadingTerm_eq_trace W α α_c B
  have hX5 : X₅.trace = g_pop n W Sigma B := by
    set A := B * Sigma * Bᵀ
    have hGc_eq : G_c = (n_c : ℝ) • A := by simp [G_c, S_c, A, Matrix.mul_smul, Matrix.smul_mul]
    by_cases hA : IsUnit A.det
    · have hGc : G_c⁻¹ = (n_c : ℝ)⁻¹ • A⁻¹ := Matrix.inv_eq_left_inv (by
        rw [hGc_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hnc_r, one_smul,
          Matrix.nonsing_inv_mul _ hA])
      have hX5' : X₅ = (n : ℝ) • (A⁻¹ * (B * Sigma * Wᵀ * W * Sigma * Bᵀ) * (A⁻¹ * A)) := by
        simp only [X₅, hGc, S_c, A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        congr 1; field_simp [hnc_r]
      rw [hX5', Matrix.nonsing_inv_mul _ hA, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
        g_pop_def]; congr 1; symm
      rw [Matrix.mul_assoc (W * Sigma * Bᵀ), Matrix.mul_assoc (W * Sigma * Bᵀ),
        Matrix.mul_assoc (W * Sigma * Bᵀ), Matrix.trace_mul_comm]; simp only [A, Matrix.mul_assoc]
    · have hGc0 : ¬ IsUnit G_c.det := by
        rw [hGc_eq, Matrix.det_smul, Classical.not_not.mp (mt isUnit_iff_ne_zero.mpr hA),
          mul_zero]; simp
      simp [X₅, g_pop_def, A, Matrix.nonsing_inv_apply_not_isUnit _ hA,
        Matrix.nonsing_inv_apply_not_isUnit _ hGc0]
  rw [hX0, ← hX5, ← Matrix.trace_sub]; simp only [d₁, d₂, d₃, d₄, d₅, ← Matrix.trace_add]
  congr 1; simp only [X₀, X₅, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
end Theorem2Algebra
/-! ### 3. Schur-Complement Projections and Operator-Norm Squeeze -/
section Theorem3Algebra
variable {m s p n n_c n_d k₀ k : ℕ}
/-- Cross-projection matrix `crossProjMat Y_c Y_d Z = Y_cᵀ Z (Zᵀ Y_c Y_cᵀ Z)⁻¹ Zᵀ Y_d`. -/
noncomputable def crossProjMat {k : Type*} [Fintype k] [DecidableEq k]
    (Y_c : Matrix (Fin m) (Fin n_c) ℝ) (Y_d : Matrix (Fin m) (Fin n_d) ℝ) (Z : Matrix (Fin m) k ℝ) :
    Matrix (Fin n_c) (Fin n_d) ℝ := Y_cᵀ * Z * (Zᵀ * Y_c * Y_cᵀ * Z)⁻¹ * Zᵀ * Y_d
theorem crossProjMat_def {k : Type*} [Fintype k] [DecidableEq k] (Y_c : Matrix (Fin m) (Fin n_c) ℝ)
    (Y_d : Matrix (Fin m) (Fin n_d) ℝ) (Z : Matrix (Fin m) k ℝ) :
    crossProjMat Y_c Y_d Z = Y_cᵀ * Z * (Zᵀ * Y_c * Y_cᵀ * Z)⁻¹ * Zᵀ * Y_d := by rfl
/-- Schur-complement residual columns `Λ = U₁ - U₀ (U₀ᵀ Y_c Y_cᵀ U₀)⁻¹ (U₀ᵀ Y_c Y_cᵀ U₁)`. -/
noncomputable def schurCols {k₀ k₁ : Type*} [Fintype k₀] [DecidableEq k₀]
    (Y_c : Matrix (Fin m) (Fin n_c) ℝ) (U₀ : Matrix (Fin m) k₀ ℝ) (U₁ : Matrix (Fin m) k₁ ℝ) :
    Matrix (Fin m) k₁ ℝ := U₁ - U₀ * (U₀ᵀ * Y_c * Y_cᵀ * U₀)⁻¹ * (U₀ᵀ * Y_c * Y_cᵀ * U₁)
theorem schurCols_def {k₀ k₁ : Type*} [Fintype k₀] [DecidableEq k₀]
    (Y_c : Matrix (Fin m) (Fin n_c) ℝ) (U₀ : Matrix (Fin m) k₀ ℝ) (U₁ : Matrix (Fin m) k₁ ℝ) :
    schurCols Y_c U₀ U₁ = U₁ - U₀ * (U₀ᵀ * Y_c * Y_cᵀ * U₀)⁻¹ * (U₀ᵀ * Y_c * Y_cᵀ * U₁) := by rfl
private lemma negControl_mul {l q : ℕ} (hnc : n_c ≤ n) (A : Matrix (Fin l) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin n) ℝ) :
    negControlSubmatrix hnc (A * B) = A * negControlSubmatrix hnc B := by
  ext; simp [negControlSubmatrix_apply, Matrix.mul_apply]
private lemma nonControl_mul {l q : ℕ} (hnc : n_c ≤ n) (A : Matrix (Fin l) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin n) ℝ) :
    nonControlSubmatrix hnc (A * B) = A * nonControlSubmatrix hnc B := by
  ext; simp [nonControlSubmatrix_apply, Matrix.mul_apply]
/-- Negative-control submatrix of `\hat{W}_{(k)} \hat{α}_{(k)}` equals `P_{1⊥} Y_c P`. -/
theorem negControlSubmatrix_ruvWHat_mul_ruvAlphaHat (hnc : n_c ≤ n) (U : Matrix (Fin m) (Fin m) ℝ)
    (hk : k ≤ m) (Y : Matrix (Fin m) (Fin n) ℝ) :
    let Y_c := negControlSubmatrix hnc Y
    negControlSubmatrix hnc (ruvWHat hnc U hk Y * ruvAlphaHat U hk Y) =
      centeringPerp m * Y_c * projMat (Y_cᵀ * firstCols U hk) := by
  intro Y_c; rw [negControl_mul, ruvWHat_def, ruvAlphaHat_def, negControl_mul]
  simp only [Y_c, projMat, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
/-- Non-control submatrix of `\hat{W}_{(k)} \hat{α}_{(k)}` equals `P_{1⊥} Y_c Q`. -/
theorem nonControlSubmatrix_ruvWHat_mul_ruvAlphaHat (hnc : n_c ≤ n) (U : Matrix (Fin m) (Fin m) ℝ)
    (hk : k ≤ m) (Y : Matrix (Fin m) (Fin n) ℝ) :
    let Y_c := negControlSubmatrix hnc Y; let Y_d := nonControlSubmatrix hnc Y
    nonControlSubmatrix hnc (ruvWHat hnc U hk Y * ruvAlphaHat U hk Y) =
      centeringPerp m * Y_c * crossProjMat Y_c Y_d (firstCols U hk) := by
  intro Y_c Y_d; rw [nonControl_mul, ruvWHat_def, ruvAlphaHat_def, nonControl_mul]
  simp only [Y_c, Y_d, crossProjMat, Matrix.mul_assoc]
/-- Column-partitioned identity `(\hat{W}_{(k)} \hat{α}_{(k)}) = P_{1⊥} Y_c [P  Q]`. -/
theorem ruvWHat_mul_ruvAlphaHat_submatrix_eq_fromCols (hnc : n_c ≤ n)
    (U : Matrix (Fin m) (Fin m) ℝ) (hk : k ≤ m) (Y : Matrix (Fin m) (Fin n) ℝ) :
    let Y_c := negControlSubmatrix hnc Y; let Y_d := nonControlSubmatrix hnc Y
    (ruvWHat hnc U hk Y * ruvAlphaHat U hk Y).submatrix id (splitFinEquiv hnc) =
      centeringPerp m * Y_c * Matrix.fromCols (projMat (Y_cᵀ * firstCols U hk))
        (crossProjMat Y_c Y_d (firstCols U hk)) := by
  intro Y_c Y_d; rw [show ∀ Z : Matrix (Fin m) (Fin n) ℝ, Z.submatrix id (splitFinEquiv hnc) =
      Matrix.fromCols (negControlSubmatrix hnc Z) (nonControlSubmatrix hnc Z) from fun Z ↦ by
    ext i (j | j) <;> simp [splitFinEquiv_inl, splitFinEquiv_inr, negControlSubmatrix_apply,
      nonControlSubmatrix_apply],
    negControlSubmatrix_ruvWHat_mul_ruvAlphaHat, nonControlSubmatrix_ruvWHat_mul_ruvAlphaHat,
    Matrix.mul_fromCols]
/-- Schur-complement identity and mutual orthogonality of `P₀` and `P_Λ` when `Q₀₀.PosDef`. -/
theorem schur_orthogonality_and_complement {k₀ k₁ : Type*} [Fintype k₀] [DecidableEq k₀]
    [Fintype k₁] [DecidableEq k₁] (Y_c : Matrix (Fin m) (Fin n_c) ℝ) (U₀ : Matrix (Fin m) k₀ ℝ)
    (U₁ : Matrix (Fin m) k₁ ℝ) (hQ₀₀ : (U₀ᵀ * Y_c * Y_cᵀ * U₀).PosDef) :
    let P₀ := projMat (Y_cᵀ * U₀); let Λ := schurCols Y_c U₀ U₁; let P_Λ := projMat (Y_cᵀ * Λ)
    Λᵀ * Y_c * Y_cᵀ * Λ = U₁ᵀ * Y_c * (1 - P₀) * Y_cᵀ * U₁ ∧
      U₀ᵀ * Y_c * Y_cᵀ * Λ = 0 ∧ P₀ * P_Λ = 0 ∧ P_Λ * P₀ = 0 := by
  intro P₀ Λ P_Λ; set Q₀₀ := U₀ᵀ * Y_c * Y_cᵀ * U₀; set Q₀₁ := U₀ᵀ * Y_c * Y_cᵀ * U₁
  have hQi := symm_nonsing_inv (by simp [Q₀₀, Matrix.transpose_mul, Matrix.mul_assoc] : Q₀₀ᵀ = Q₀₀)
  have horth : U₀ᵀ * Y_c * Y_cᵀ * Λ = 0 := by
    rw [show U₀ᵀ * Y_c * Y_cᵀ * Λ = Q₀₁ - (Q₀₀ * Q₀₀⁻¹) * Q₀₁ by
      simp only [Λ, schurCols, Q₀₀, Q₀₁, Matrix.mul_sub, Matrix.mul_assoc],
      Matrix.mul_nonsing_inv _ (posDef_det hQ₀₀), Matrix.one_mul, sub_self]
  have horth' : ∀ Z : Matrix k₁ (Fin n_c) ℝ, U₀ᵀ * (Y_c * (Y_cᵀ * (Λ * Z))) = 0 := fun Z ↦ by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, horth, Matrix.zero_mul]
  have hP0PΛ : P₀ * P_Λ = 0 := by
    simp only [P₀, P_Λ, projMat, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      horth', Matrix.mul_zero]
  refine ⟨?_, horth, hP0PΛ, ?_⟩
  · have hL : Λ = U₁ - U₀ * Q₀₀⁻¹ * Q₀₁ := rfl
    nth_rw 1 [hL]; simp only [Matrix.transpose_sub, Matrix.transpose_mul, hQi, Matrix.sub_mul,
      Matrix.mul_assoc, show U₀ᵀ * (Y_c * (Y_cᵀ * Λ)) = 0 by simpa [Matrix.mul_assoc] using horth,
      Matrix.mul_zero, sub_zero]
    simp only [Λ, schurCols, P₀, projMat, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
  · change projMat (Y_cᵀ * Λ) * projMat (Y_cᵀ * U₀) = 0
    rw [← projMat_transpose (Y_cᵀ * Λ), ← projMat_transpose (Y_cᵀ * U₀), ← Matrix.transpose_mul,
      hP0PΛ, Matrix.transpose_zero]
private lemma schur_block_bridge (hk₀k : k₀ ≤ k) (hk : k ≤ m) (Y_c : Matrix (Fin m) (Fin n_c) ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ) :
    let U_k := firstCols U hk; let U₀ := firstCols U (hk₀k.trans hk)
    let Λ := schurCols Y_c U₀ (extraCols U (k₀ := k₀) hk)
    let Q₀₀ := U₀ᵀ * Y_c * Y_cᵀ * U₀; let S_Λ := Λᵀ * Y_c * Y_cᵀ * Λ
    ((U_kᵀ * Y_c * Y_cᵀ * U_k).PosDef ↔ Q₀₀.PosDef ∧ S_Λ.PosDef) ∧ (Q₀₀.PosDef → S_Λ.PosDef →
      U_k * (U_kᵀ * Y_c * Y_cᵀ * U_k)⁻¹ * U_kᵀ = U₀ * Q₀₀⁻¹ * U₀ᵀ + Λ * S_Λ⁻¹ * Λᵀ) := by
  intro U_k U₀ Λ Q₀₀ S_Λ; let U₁ := extraCols U (k₀ := k₀) hk; let e := splitFinEquiv hk₀k
  let F := Matrix.fromCols U₀ U₁; let F_Λ := Matrix.fromCols U₀ Λ; let Q₀₁ := U₀ᵀ * Y_c * Y_cᵀ * U₁
  let G_k := U_kᵀ * Y_c * Y_cᵀ * U_k; let G_F := Fᵀ * Y_c * Y_cᵀ * F
  let G_Λ := F_Λᵀ * Y_c * Y_cᵀ * F_Λ
  have hUk_sub : U_k.submatrix id e = F := by
    ext i (j | j) <;> simp [U_k, U₀, U₁, F, e, splitFinEquiv_inl, splitFinEquiv_inr,
      firstCols_apply, extraCols_apply]
  have hG_sub : G_F = G_k.submatrix e e := by
    dsimp only [G_F, G_k]; rw [← hUk_sub]; ext; simp [Matrix.mul_apply]
  have hpd1 : G_F.PosDef ↔ G_k.PosDef :=
    ⟨fun h ↦ by simpa [hG_sub] using h.submatrix e.symm.injective,
      fun h ↦ hG_sub ▸ h.submatrix e.injective⟩
  let blk (X : Matrix (Fin k₀) (Fin (k - k₀)) ℝ) :=
    Matrix.fromBlocks (1 : Matrix (Fin k₀) (Fin k₀) ℝ) X 0
      (1 : Matrix (Fin (k - k₀)) (Fin (k - k₀)) ℝ)
  have hblk : ∀ A B, blk A * blk B = blk (A + B) := fun A B ↦ by
    simp [blk, Matrix.fromBlocks_multiply, add_comm]
  let T := blk (-(Q₀₀⁻¹ * Q₀₁)); let T' := blk (Q₀₀⁻¹ * Q₀₁)
  have hTT' : T * T' = 1 := by simp [T, T', hblk, blk, Matrix.fromBlocks_one]
  have hT'T : T' * T = 1 := by simp [T, T', hblk, blk, Matrix.fromBlocks_one]
  have hFT : F * T = F_Λ := by
    dsimp only [F, T, blk, F_Λ, Λ, U₁, schurCols, Q₀₀, Q₀₁]; rw [Matrix.fromCols_mul_fromBlocks]
    congr 1; · simp
    · simp only [Matrix.mul_neg, Matrix.mul_one, Matrix.mul_assoc]; abel
  have hTGT : Tᵀ * G_F * T = G_Λ := by
    dsimp only [G_F, G_Λ]; rw [← hFT]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hpd2 : G_Λ.PosDef ↔ G_F.PosDef := by
    rw [← hTGT, ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact Matrix.IsUnit.posDef_star_left_conjugate_iff ⟨⟨T, T', hTT', hT'T⟩, rfl⟩
  have hdiag : Q₀₀.PosDef → G_Λ = Matrix.fromBlocks Q₀₀ 0 0 S_Λ := fun hQ ↦ by
    have horth := (schur_orthogonality_and_complement Y_c U₀ U₁ hQ).2.1
    have horth_t : Λᵀ * Y_c * Y_cᵀ * U₀ = 0 := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero,
        Matrix.mul_assoc] using congrArg Matrix.transpose horth
    dsimp only [G_Λ, F_Λ, Q₀₀, S_Λ]; rw [Matrix.transpose_fromCols,
      show Matrix.fromRows U₀ᵀ Λᵀ * Y_c * Y_cᵀ * Matrix.fromCols U₀ Λ =
        Matrix.fromRows (U₀ᵀ * Y_c * Y_cᵀ) (Λᵀ * Y_c * Y_cᵀ) * Matrix.fromCols U₀ Λ by
          simp only [Matrix.fromRows_mul, Matrix.mul_assoc],
      Matrix.fromRows_mul_fromCols, horth, horth_t]
  have hpd_iff : G_Λ.PosDef ↔ Q₀₀.PosDef ∧ S_Λ.PosDef := by
    refine ⟨fun h ↦ ?_, fun ⟨hQ, hS⟩ ↦ ?_⟩
    · have h0 : G_Λ.submatrix Sum.inl Sum.inl = Q₀₀ := by
        ext; simp [G_Λ, F_Λ, Q₀₀, Matrix.mul_apply]
      have h1 : G_Λ.submatrix Sum.inr Sum.inr = S_Λ := by
        ext; simp [G_Λ, F_Λ, S_Λ, Matrix.mul_apply]
      exact ⟨h0 ▸ h.submatrix Sum.inl_injective, h1 ▸ h.submatrix Sum.inr_injective⟩
    · have hpsd : G_Λ.PosSemidef := by
        rw [show G_Λ = (Y_cᵀ * F_Λ)ᵀ * (Y_cᵀ * F_Λ) by
          simp only [G_Λ, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]]
        exact posSemidef_transpose_mul _
      refine hpsd.posDef_iff_det_ne_zero.mpr ?_; rw [hdiag hQ, Matrix.det_fromBlocks_zero₂₁]
      exact mul_ne_zero hQ.det_pos.ne' hS.det_pos.ne'
  refine ⟨hpd1.symm.trans (hpd2.symm.trans hpd_iff), fun hQ₀₀ hSΛ ↦ ?_⟩
  have huGk := posDef_det (hpd1.mp (hpd2.mp (hpd_iff.mpr ⟨hQ₀₀, hSΛ⟩)))
  have huGΛ := posDef_det (hpd_iff.mpr ⟨hQ₀₀, hSΛ⟩)
  have hGF_inv : G_F⁻¹ = G_k⁻¹.submatrix e e := Matrix.inv_eq_left_inv (by
    rw [hG_sub, Matrix.submatrix_mul_equiv, Matrix.nonsing_inv_mul _ huGk,
      Matrix.submatrix_one_equiv])
  have hGF_inv2 : G_F⁻¹ = T * G_Λ⁻¹ * Tᵀ := Matrix.inv_eq_left_inv (by
    have hGF_eq : T'ᵀ * G_Λ * T' = G_F := by
      rw [← hTGT, ← Matrix.mul_assoc T'ᵀ, ← Matrix.mul_assoc T'ᵀ, ← Matrix.transpose_mul, hTT',
        Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, hTT', Matrix.mul_one]
    rw [← hGF_eq, show (T * G_Λ⁻¹ * Tᵀ) * (T'ᵀ * G_Λ * T') = T * G_Λ⁻¹ * (T' * T)ᵀ * G_Λ * T' by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc], hT'T, Matrix.transpose_one,
      Matrix.mul_one, Matrix.mul_assoc T G_Λ⁻¹, Matrix.nonsing_inv_mul _ huGΛ, Matrix.mul_one,
      hTT'])
  have hGΛ_inv : G_Λ⁻¹ = Matrix.fromBlocks Q₀₀⁻¹ 0 0 S_Λ⁻¹ := by
    rw [hdiag hQ₀₀]; exact Matrix.inv_eq_left_inv (by
      rw [Matrix.fromBlocks_multiply, Matrix.nonsing_inv_mul _ (posDef_det hQ₀₀),
        Matrix.nonsing_inv_mul _ (posDef_det hSΛ), ← Matrix.fromBlocks_one]; simp)
  calc U_k * G_k⁻¹ * U_kᵀ = F * G_F⁻¹ * Fᵀ := by
        rw [hGF_inv, ← hUk_sub, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
          Matrix.submatrix_mul_equiv]; rfl
    _ = F_Λ * G_Λ⁻¹ * F_Λᵀ := by
        rw [hGF_inv2, ← hFT]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = U₀ * Q₀₀⁻¹ * U₀ᵀ + Λ * S_Λ⁻¹ * Λᵀ := by
        simp [hGΛ_inv, F_Λ, Q₀₀, S_Λ, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
          Matrix.fromCols_mul_fromRows, Matrix.mul_assoc]
/-- Positive-definiteness equivalence for the block-partitioned negative-control Gram matrix. -/
theorem posDef_gram_firstCols_iff (hk₀k : k₀ ≤ k) (hk : k ≤ m)
    (Y_c : Matrix (Fin m) (Fin n_c) ℝ) (U : Matrix (Fin m) (Fin m) ℝ) :
    let U_k := firstCols U hk; let U₀ := firstCols U (hk₀k.trans hk)
    let Λ := schurCols Y_c U₀ (extraCols U (k₀ := k₀) hk)
    (U_kᵀ * Y_c * Y_cᵀ * U_k).PosDef ↔
      (U₀ᵀ * Y_c * Y_cᵀ * U₀).PosDef ∧ (Λᵀ * Y_c * Y_cᵀ * Λ).PosDef :=
  (schur_block_bridge hk₀k hk Y_c U).1
/-- Schur-complement block decompositions `P = P₀ + P_Λ` and `Q = Q₀ + Q_Λ`. -/
theorem schur_proj_and_Q_decomp (hk₀k : k₀ ≤ k) (hk : k ≤ m) (Y_c : Matrix (Fin m) (Fin n_c) ℝ)
    (Y_d : Matrix (Fin m) (Fin n_d) ℝ) (U : Matrix (Fin m) (Fin m) ℝ) :
    let U_k := firstCols U hk; let U₀ := firstCols U (hk₀k.trans hk)
    let Λ := schurCols Y_c U₀ (extraCols U (k₀ := k₀) hk)
    (U₀ᵀ * Y_c * Y_cᵀ * U₀).PosDef → (Λᵀ * Y_c * Y_cᵀ * Λ).PosDef →
      projMat (Y_cᵀ * U_k) = projMat (Y_cᵀ * U₀) + projMat (Y_cᵀ * Λ) ∧
        crossProjMat Y_c Y_d U_k = crossProjMat Y_c Y_d U₀ + crossProjMat Y_c Y_d Λ := by
  intro U_k U₀ Λ hQ₀₀ hSΛ; have hout := (schur_block_bridge hk₀k hk Y_c U).2 hQ₀₀ hSΛ
  have hp := congrArg (fun M ↦ Y_cᵀ * M * Y_c) hout
  have hq := congrArg (fun M ↦ Y_cᵀ * M * Y_d) hout
  exact ⟨by simpa [U_k, U₀, Λ, projMat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] using hp,
    by simpa [U_k, U₀, Λ, crossProjMat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] using hq⟩
/-- Full-control case (`Y_c = Y`): `U_{(k₀)}ᵀ Y Yᵀ U_{(+)} = 0`, `Λ = U_{(+)}`, `P = P₀ + P_+`. -/
theorem proj_decomp_of_full_controls (hk₀k : k₀ ≤ k) (hk : k ≤ m) {M : Matrix (Fin m) (Fin s) ℝ}
    (hM : IsMappingMatrix M) (Y : Matrix (Fin m) (Fin n) ℝ) {U : Matrix (Fin m) (Fin m) ℝ}
    {d : Fin m → ℝ} (hU : IsRuvEigendecomp (repPerp M * Y * Yᵀ * repPerp M) U d)
    (hd_pos : ∀ j : Fin k, 0 < d ⟨j.1, lt_of_lt_of_le j.2 hk⟩) :
    let U_k := firstCols U hk; let U₀ := firstCols U (hk₀k.trans hk)
    let U₁ := extraCols U (k₀ := k₀) hk
    U₀ᵀ * Y * Yᵀ * U₁ = 0 ∧ schurCols Y U₀ U₁ = U₁ ∧ ((U_kᵀ * Y * Yᵀ * U_k).PosDef →
      projMat (Yᵀ * U_k) = projMat (Yᵀ * U₀) + projMat (Yᵀ * U₁)) := by
  intro U_k U₀ U₁; have hPUk : repPerp M * U_k = U_k := (hU.repPerp_orthogonality hM Y hd_pos).1
  have hPU₀ : repPerp M * U₀ = U₀ := Matrix.ext fun r j ↦
    congrFun (congrFun hPUk r) ⟨j.1, lt_of_lt_of_le j.2 hk₀k⟩
  have hPU₁ : repPerp M * U₁ = U₁ := Matrix.ext fun r j ↦
    congrFun (congrFun hPUk r) ⟨k₀ + j.1, by omega⟩
  have horth : U₀ᵀ * Y * Yᵀ * U₁ = 0 := by
    calc U₀ᵀ * Y * Yᵀ * U₁ = (repPerp M * U₀)ᵀ * Y * Yᵀ * (repPerp M * U₁) := by rw [hPU₀, hPU₁]
      _ = U₀ᵀ * (repPerp M * Y * Yᵀ * repPerp M) * U₁ := by
          rw [Matrix.transpose_mul, repPerp_transpose]; simp only [Matrix.mul_assoc]
      _ = 0 := hU.firstCols_transpose_mul_S_mul_extraCols (hk₀k.trans hk) hk
  have hΛ : schurCols Y U₀ U₁ = U₁ := by rw [schurCols, horth, Matrix.mul_zero, sub_zero]
  refine ⟨horth, hΛ, fun hpd ↦ ?_⟩
  obtain ⟨hQ₀₀, hSΛ⟩ := (posDef_gram_firstCols_iff hk₀k hk Y U).mp hpd
  have hP := (schur_proj_and_Q_decomp hk₀k hk Y Y U hQ₀₀ hSΛ).1; rwa [hΛ] at hP
/-- Loewner spectral-norm squeeze for `‖P_{1⊥} Y_c Q_Λ‖²` in terms of `‖P_{1⊥} Y_c P_Λ‖²`. -/
theorem l2_opNorm_sq_centeringPerp_mul_Q_Lambda_le (hk₀k : k₀ ≤ k) (hk : k ≤ m)
    {M : Matrix (Fin m) (Fin s) ℝ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hUk_ones : (firstCols U hk)ᵀ * onesCol m = 0) (hUk_M : (firstCols U hk)ᵀ * M = 0)
    {Y_c ξ_c : Matrix (Fin m) (Fin n_c) ℝ} {μ_c : Matrix (Fin 1) (Fin n_c) ℝ}
    (hYc : Y_c = onesCol m * μ_c + ξ_c) {Y_d ξ_d : Matrix (Fin m) (Fin n_d) ℝ}
    {μ_d : Matrix (Fin 1) (Fin n_d) ℝ} {X : Matrix (Fin s) (Fin p) ℝ}
    {β_d : Matrix (Fin p) (Fin n_d) ℝ} (hYd : Y_d = onesCol m * μ_d + M * X * β_d + ξ_d)
    (hξc : (ξ_c * ξ_cᵀ).PosDef) :
    let Λ := schurCols Y_c (firstCols U (hk₀k.trans hk)) (extraCols U (k₀ := k₀) hk)
    let S := CFC.sqrt (ξ_c * ξ_cᵀ)
    ‖centeringPerp m * Y_c * crossProjMat Y_c Y_d Λ‖ ^ 2 ≤
      ‖S⁻¹ * (ξ_d * ξ_dᵀ) * S⁻¹‖ * ‖centeringPerp m * Y_c * projMat (Y_cᵀ * Λ)‖ ^ 2 := by
  intro Λ S
  have hann : ∀ {r : ℕ} {A : Matrix (Fin m) (Fin r) ℝ},
      (firstCols U hk)ᵀ * A = 0 → Λᵀ * A = 0 := fun {_} {A} hA ↦ by
    have h0 : (firstCols U (hk₀k.trans hk))ᵀ * A = 0 :=
      Matrix.ext fun i j ↦ congrFun (congrFun hA ⟨i.1, lt_of_lt_of_le i.2 hk₀k⟩) j
    have h1 : (extraCols U (k₀ := k₀) hk)ᵀ * A = 0 :=
      Matrix.ext fun i j ↦ congrFun (congrFun hA ⟨k₀ + i.1, by omega⟩) j
    dsimp only [Λ, schurCols]; rw [Matrix.transpose_sub, Matrix.sub_mul]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, h0, h1,
      Matrix.mul_zero, sub_zero]
  set K := centeringPerp m * Y_c * Y_cᵀ * Λ * (Λᵀ * Y_c * Y_cᵀ * Λ)⁻¹; let L := K * Λᵀ
  have hΛ_Yc : Λᵀ * Y_c = Λᵀ * ξ_c := by
    rw [hYc, Matrix.mul_add, ← Matrix.mul_assoc, hann hUk_ones, Matrix.zero_mul, zero_add]
  have hΛ_Yd : Λᵀ * Y_d = Λᵀ * ξ_d := by
    rw [hYd]; simp only [Matrix.mul_add, ← Matrix.mul_assoc, hann hUk_ones, hann hUk_M,
      Matrix.zero_mul, zero_add]
  have hQ_eq : centeringPerp m * Y_c * crossProjMat Y_c Y_d Λ = L * ξ_d := by
    simp only [crossProjMat, L, K, Matrix.mul_assoc]; rw [hΛ_Yd]
  have hP_eq : centeringPerp m * Y_c * projMat (Y_cᵀ * Λ) = L * ξ_c := by
    simp only [projMat, L, K, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hΛ_Yc]
  rw [hQ_eq, hP_eq]; have hS_pd := hξc.posDef_cfc_sqrt; have hS_unit := posDef_det hS_pd
  have hS_symm : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hS_pd.isHermitian.eq]
  have hS_sq : S * S = ξ_c * ξ_cᵀ := CFC.sqrt_mul_sqrt_self _ hξc.posSemidef.nonneg
  let M_mid := S⁻¹ * (ξ_d * ξ_dᵀ) * S⁻¹
  have hM_herm : M_mid.IsHermitian := by
    simpa only [M_mid, symm_nonsing_inv hS_symm] using
      (posSemidef_mul_mul_transpose (posSemidef_mul_transpose ξ_d) S⁻¹).isHermitian
  have hconj := posSemidef_mul_mul_transpose (posSemidef_norm_smul_one_sub hM_herm) (L * S)
  replace hconj : (‖M_mid‖ • ((L * ξ_c) * (L * ξ_c)ᵀ) - (L * ξ_d) * (L * ξ_d)ᵀ).PosSemidef := by
    convert hconj using 1; symm
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_mul L S, hS_symm]; congr 1
    · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc L S,
        ← Matrix.mul_assoc S S, hS_sq]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    · rw [show (L * S) * M_mid * (S * Lᵀ) = L * (S * S⁻¹) * (ξ_d * ξ_dᵀ) * (S⁻¹ * S) * Lᵀ by
        simp only [M_mid, Matrix.mul_assoc], Matrix.mul_nonsing_inv _ hS_unit,
        Matrix.nonsing_inv_mul _ hS_unit]; simp only [Matrix.mul_one, Matrix.transpose_mul,
        Matrix.mul_assoc]
  have hle := l2_opNorm_le_of_posSemidef_sub (posSemidef_mul_transpose (L * ξ_d)) hconj
  rwa [l2_opNorm_mul_transpose_self, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg M_mid), l2_opNorm_mul_transpose_self] at hle
end Theorem3Algebra
/-! ### 4. PRPS Averaging Matrices, Stacking Bounds, and Block-Diagonal Reduction -/
section PRPSAlgebra
variable {m_pa m₀ m₁ m₂ n₁ n₂ m_r s_r s_nr n n_c b₁ b₂ k : ℕ}
/-- An `m_pa × m₀` PRPS averaging matrix `A_a` with bounds `b₁` and `b₂`. -/
def IsAveragingMatrix (b₁ b₂ : ℕ) (A_a : Matrix (Fin m_pa) (Fin m₀) ℝ) : Prop :=
  ∃ S : Fin m_pa → Finset (Fin m₀), (∀ g, 2 ≤ (S g).card ∧ (S g).card ≤ b₁) ∧
    (∀ i : Fin m₀, (Finset.univ.filter fun g : Fin m_pa ↦ i ∈ S g).card ≤ b₂) ∧
    ∀ g i, A_a g i = if i ∈ S g then ((S g).card : ℝ)⁻¹ else 0
theorem isAveragingMatrix_def (b₁ b₂ : ℕ) (A_a : Matrix (Fin m_pa) (Fin m₀) ℝ) :
    IsAveragingMatrix b₁ b₂ A_a ↔
      ∃ S : Fin m_pa → Finset (Fin m₀), (∀ g, 2 ≤ (S g).card ∧ (S g).card ≤ b₁) ∧
        (∀ i : Fin m₀, (Finset.univ.filter fun g : Fin m_pa ↦ i ∈ S g).card ≤ b₂) ∧
        ∀ g i, A_a g i = if i ∈ S g then ((S g).card : ℝ)⁻¹ else 0 := by rfl
/-- Row-sum identity `A_a * onesCol m₀ = onesCol m_pa` for any PRPS averaging matrix. -/
theorem IsAveragingMatrix.mul_onesCol {A_a : Matrix (Fin m_pa) (Fin m₀) ℝ}
    (hA : IsAveragingMatrix b₁ b₂ A_a) : A_a * onesCol m₀ = onesCol m_pa := by
  rcases hA with ⟨S, hcard, _, hA_eq⟩; ext g j
  have hne : ((S g).card : ℝ) ≠ 0 := by have := (hcard g).1; exact Nat.cast_ne_zero.mpr (by omega)
  simp [Matrix.mul_apply, hA_eq, onesCol_apply, hne]
/-- Cauchy–Schwarz spectral-norm bound `‖A_a‖ ≤ √(b₁ b₂) / 2`. -/
theorem IsAveragingMatrix.l2_opNorm_le {A_a : Matrix (Fin m_pa) (Fin m₀) ℝ}
    (hA : IsAveragingMatrix b₁ b₂ A_a) : ‖A_a‖ ≤ Real.sqrt ((b₁ : ℝ) * (b₂ : ℝ)) / 2 := by
  rcases hA with ⟨S, hcard, hcol, hA_eq⟩
  have hb_nn : 0 ≤ Real.sqrt ((b₁ : ℝ) * (b₂ : ℝ)) / 2 := by positivity
  rw [← Matrix.spectralNorm_eq_l2OpNorm]
  refine (Matrix.spectralNorm_le_iff hb_nn).mpr fun v ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb_nn (norm_nonneg _))).mp ?_
  rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), show (2 : ℝ) ^ 2 = 4 by norm_num,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hrow : ∀ g : Fin m_pa, ‖(A_a.toEuclideanLin v) g‖ ^ 2 ≤
      (b₁ : ℝ) / 4 * ∑ i : Fin m₀, (if i ∈ S g then (v.ofLp i) ^ 2 else 0) := fun g ↦ by
    have ⟨hc2, hcb⟩ : (2 : ℝ) ≤ (S g).card ∧ ((S g).card : ℝ) ≤ b₁ := by exact_mod_cast hcard g
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (S g) (fun _ ↦ (1 : ℝ)) v.ofLp
    rw [show ∑ _ ∈ S g, (1 : ℝ) ^ 2 = ((S g).card : ℝ) by simp] at hcs
    have hval : ‖(A_a.toEuclideanLin v) g‖ ^ 2 =
        (((S g).card : ℝ)⁻¹) ^ 2 * (∑ i ∈ S g, (1 : ℝ) * v.ofLp i) ^ 2 := by
      change ‖(A_a *ᵥ v.ofLp) g‖ ^ 2 = _; rw [Real.norm_eq_abs, sq_abs, ← mul_pow]; congr 1
      simp only [Matrix.mulVec, dotProduct, hA_eq, one_mul, ite_mul, zero_mul, Finset.mul_sum,
        ← Finset.sum_filter, Finset.filter_univ_mem]
    have hcinv : (((S g).card : ℝ)⁻¹) ^ 2 * ((S g).card : ℝ) ≤ (b₁ : ℝ) / 4 := by
      rw [sq, mul_assoc, inv_mul_cancel₀ (by linarith), mul_one]
      exact (inv_anti₀ (by norm_num) hc2).trans (by linarith)
    rw [hval, ← Finset.sum_filter, Finset.filter_univ_mem]
    exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcinv
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  calc ∑ g : Fin m_pa, ‖(A_a.toEuclideanLin v) g‖ ^ 2
      ≤ (b₁ : ℝ) / 4 * ∑ g, ∑ i, (if i ∈ S g then (v.ofLp i) ^ 2 else 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun g _ ↦ hrow g
    _ = (b₁ : ℝ) / 4 * ∑ i, (∑ g, if i ∈ S g then (1 : ℝ) else 0) * (v.ofLp i) ^ 2 := by
        rw [Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g _ ↦ ?_; split_ifs <;> ring
    _ ≤ (b₁ : ℝ) / 4 * ∑ i, (b₂ : ℝ) * (v.ofLp i) ^ 2 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ by
          rw [Finset.sum_boole]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcol i)) (sq_nonneg _)) (by positivity)
    _ = (b₁ : ℝ) * (b₂ : ℝ) / 4 * ∑ i : Fin m₀, ‖v i‖ ^ 2 := by
        rw [← Finset.mul_sum]; simp only [Real.norm_eq_abs, sq_abs]; ring
/-- Vertical row concatenation `[A; B] : Matrix (Fin (m₁ + m₂)) (Fin n) ℝ`. -/
def stackRows (A : Matrix (Fin m₁) (Fin n) ℝ) (B : Matrix (Fin m₂) (Fin n) ℝ) :
    Matrix (Fin (m₁ + m₂)) (Fin n) ℝ := (Matrix.fromRows A B).submatrix finSumFinEquiv.symm id
theorem stackRows_def (A : Matrix (Fin m₁) (Fin n) ℝ) (B : Matrix (Fin m₂) (Fin n) ℝ) :
    stackRows A B = (Matrix.fromRows A B).submatrix finSumFinEquiv.symm id := by rfl
/-- Leading `m₁` rows `Y_r` of `Y : Matrix (Fin (m₁ + m₂)) (Fin n) ℝ`. -/
def firstRows (Y : Matrix (Fin (m₁ + m₂)) (Fin n) ℝ) : Matrix (Fin m₁) (Fin n) ℝ :=
  Y.submatrix (Fin.castAdd m₂) id
theorem firstRows_def (Y : Matrix (Fin (m₁ + m₂)) (Fin n) ℝ) :
    firstRows Y = Y.submatrix (Fin.castAdd m₂) id := by rfl
/-- Block-diagonal matrix `diag(A, B) : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℝ`. -/
def blockDiag (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ) :
    Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℝ :=
  (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
theorem blockDiag_def (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ) :
    blockDiag A B =
      (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by rfl
/-- Extension of `d_r : Fin m_r → ℝ` by `0` on the trailing `s_nr` coordinates. -/
def extendZero (d_r : Fin m_r → ℝ) : Fin (m_r + s_nr) → ℝ := Sum.elim d_r 0 ∘ finSumFinEquiv.symm
theorem extendZero_def (d_r : Fin m_r → ℝ) :
    extendZero (s_nr := s_nr) d_r = Sum.elim d_r (0 : Fin s_nr → ℝ) ∘ finSumFinEquiv.symm := by rfl
/-- Spectral norm of `[A; B]` satisfies `‖[A; B]‖ ≤ ‖A‖ + ‖B‖`. -/
theorem l2_opNorm_stackRows_le (A : Matrix (Fin m₁) (Fin n) ℝ) (B : Matrix (Fin m₂) (Fin n) ℝ) :
    ‖stackRows A B‖ ≤ ‖A‖ + ‖B‖ := by
  rw [← Matrix.spectralNorm_eq_l2OpNorm]
  refine (Matrix.spectralNorm_le_iff (by positivity)).mpr fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hsum : ‖(stackRows A B).toEuclideanLin x‖ ^ 2 =
      ‖A.toEuclideanLin x‖ ^ 2 + ‖B.toEuclideanLin x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_add]; congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · change ‖((stackRows A B) *ᵥ x.ofLp) (Fin.castAdd m₂ i)‖ ^ 2 = ‖(A *ᵥ x.ofLp) i‖ ^ 2
      simp [stackRows, Matrix.mulVec, dotProduct, ← finSumFinEquiv_apply_left]
    · change ‖((stackRows A B) *ᵥ x.ofLp) (Fin.natAdd m₁ i)‖ ^ 2 = ‖(B *ᵥ x.ofLp) i‖ ^ 2
      simp [stackRows, Matrix.mulVec, dotProduct, ← finSumFinEquiv_apply_right]
  have hle {q} (M : Matrix (Fin q) (Fin n) ℝ) : ‖M.toEuclideanLin x‖ ^ 2 ≤ (‖M‖ * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by
      simpa [Matrix.spectralNorm_eq_l2OpNorm] using M.norm_toEuclideanLin_le_spectralNorm x) 2
  rw [hsum]; nlinarith [hle A, hle B, show 0 ≤ 2 * ‖A‖ * ‖B‖ * ‖x‖ ^ 2 by positivity]
/-- Vertical stack bound `‖[A_a; I_{m₀}]‖ ≤ ‖A_a‖ + 1`. -/
theorem l2_opNorm_vertStack_le (A_a : Matrix (Fin m_pa) (Fin m₀) ℝ) :
    ‖stackRows A_a (1 : Matrix (Fin m₀) (Fin m₀) ℝ)‖ ≤ ‖A_a‖ + 1 :=
  (l2_opNorm_stackRows_le A_a 1).trans (add_le_add_right Matrix.l2_opNorm_one_le _)
private lemma blockDiag_mul {p₁ p₂ : ℕ} (A₁ : Matrix (Fin m₁) (Fin n₁) ℝ)
    (B₁ : Matrix (Fin m₂) (Fin n₂) ℝ) (A₂ : Matrix (Fin n₁) (Fin p₁) ℝ)
    (B₂ : Matrix (Fin n₂) (Fin p₂) ℝ) :
    blockDiag A₁ B₁ * blockDiag A₂ B₂ = blockDiag (A₁ * A₂) (B₁ * B₂) := by
  simp [blockDiag, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
private lemma blockDiag_transpose (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) : (blockDiag A B)ᵀ = blockDiag Aᵀ Bᵀ := by
  simp [blockDiag, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose]
private lemma blockDiag_one :
    blockDiag (1 : Matrix (Fin m₁) (Fin m₁) ℝ) (1 : Matrix (Fin m₂) (Fin m₂) ℝ) = 1 := by
  simp [blockDiag, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
/-- Block-diagonal combination of two mapping matrices is a mapping matrix. -/
theorem IsMappingMatrix.blockDiag {M₁ : Matrix (Fin m₁) (Fin n₁) ℝ}
    {M₂ : Matrix (Fin m₂) (Fin n₂) ℝ} (hM₁ : IsMappingMatrix M₁) (hM₂ : IsMappingMatrix M₂) :
    IsMappingMatrix (Papers.arxiv_2310_01918.blockDiag M₁ M₂) := by
  rcases hM₁ with ⟨a₁, hs₁, h₁⟩; rcases hM₂ with ⟨a₂, hs₂, h₂⟩
  refine ⟨finSumFinEquiv ∘ Sum.map a₁ a₂ ∘ finSumFinEquiv.symm,
    finSumFinEquiv.surjective.comp ((hs₁.sumMap hs₂).comp finSumFinEquiv.symm.surjective),
    fun i h ↦ ?_⟩
  obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective h <;>
    simp [Papers.arxiv_2310_01918.blockDiag, h₁, h₂]
/-- The identity matrix `I_s` is a mapping matrix. -/
theorem IsMappingMatrix.one (s : ℕ) : IsMappingMatrix (1 : Matrix (Fin s) (Fin s) ℝ) :=
  ⟨id, Function.surjective_id, fun i h ↦ by simp [Matrix.one_apply]⟩
/-- PRPS block-diagonal replicate residual and Gram reduction. -/
theorem prps_repPerp_and_gram_eq_blockDiag {M_r : Matrix (Fin m_r) (Fin s_r) ℝ}
    (hM_r : IsMappingMatrix M_r) (Y : Matrix (Fin (m_r + s_nr)) (Fin n) ℝ) :
    let M := blockDiag M_r (1 : Matrix (Fin s_nr) (Fin s_nr) ℝ); let Y_r := firstRows Y
    repPerp M = blockDiag (repPerp M_r) 0 ∧
      repPerp M * Y * Yᵀ * repPerp M = blockDiag (repPerp M_r * Y_r * Y_rᵀ * repPerp M_r) 0 := by
  intro M Y_r; have hu := posDef_det hM_r.transpose_mul_posDef
  have hinv : (Mᵀ * M)⁻¹ = blockDiag (M_rᵀ * M_r)⁻¹ (1 : Matrix (Fin s_nr) (Fin s_nr) ℝ) :=
    Matrix.inv_eq_left_inv (by
      simp [M, blockDiag_transpose, blockDiag_mul, Matrix.nonsing_inv_mul _ hu, blockDiag_one])
  have hProj : repProj M = blockDiag (repProj M_r) 1 := by
    rw [repProj_def, repProj_def, hinv]; simp [M, blockDiag_transpose, blockDiag_mul]
  have hPerp : repPerp M = blockDiag (repPerp M_r) 0 := by
    rw [repPerp_def, repPerp_def, hProj, ← blockDiag_one (m₁ := m_r) (m₂ := s_nr)]
    ext i j; obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective i <;>
      obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective j <;> simp [blockDiag, Matrix.one_apply]
  refine ⟨hPerp, ?_⟩
  set X := repPerp M_r * Y_r; let Z := stackRows X (0 : Matrix (Fin s_nr) (Fin n) ℝ)
  have hMY : repPerp M * Y = Z := by
    conv_lhs => rw [← show stackRows Y_r (Y.submatrix (Fin.natAdd m_r) id) = Y by
      ext i j; obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective i <;>
        simp [stackRows, Y_r, firstRows]]
    rw [hPerp, blockDiag, stackRows, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_mul_fromRows]
    simp [Z, X, stackRows]
  rw [show repPerp M * Y * Yᵀ * repPerp M = (repPerp M * Y) * (repPerp M * Y)ᵀ by
    nth_rw 2 [← repPerp_transpose M]; simp only [Matrix.transpose_mul, Matrix.mul_assoc], hMY,
    show Z * Zᵀ = blockDiag (X * Xᵀ) 0 by
      ext i j; obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective i <;>
        obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective j <;>
        simp [Z, stackRows, blockDiag, Matrix.mul_apply]]
  simp only [X, Matrix.transpose_mul, repPerp_transpose M_r, Matrix.mul_assoc]
/-- PRPS block-diagonal eigendecomposition and estimator reduction. -/
theorem prps_eigendecomp_and_estimator_reduction (hnc : n_c ≤ n) (hk_r : k ≤ m_r)
    {S_r U_r : Matrix (Fin m_r) (Fin m_r) ℝ} {d_r : Fin m_r → ℝ}
    (hU_r : IsRuvEigendecomp S_r U_r d_r) (hd_nn : ∀ i : Fin m_r, 0 ≤ d_r i)
    (Y : Matrix (Fin (m_r + s_nr)) (Fin n) ℝ) :
    let U := blockDiag U_r (1 : Matrix (Fin s_nr) (Fin s_nr) ℝ)
    let hk : k ≤ m_r + s_nr := hk_r.trans (Nat.le_add_right m_r s_nr)
    let Y_c := negControlSubmatrix hnc Y; let Y_r := firstRows Y
    let Y_rc := negControlSubmatrix hnc Y_r; let Y_rd := nonControlSubmatrix hnc Y_r
    let U_rk := firstCols U_r hk_r
    IsRuvEigendecomp (blockDiag S_r 0) U (extendZero d_r) ∧
      firstCols U hk = stackRows U_rk 0 ∧ ruvAlphaHat U hk Y = ruvAlphaHat U_r hk_r Y_r ∧
      (firstCols U hk)ᵀ * Y_c = U_rkᵀ * Y_rc ∧
      (ruvWHat hnc U hk Y * ruvAlphaHat U hk Y).submatrix id (splitFinEquiv hnc) =
        centeringPerp (m_r + s_nr) * Y_c *
          Matrix.fromCols (projMat (Y_rcᵀ * U_rk)) (crossProjMat Y_rc Y_rd U_rk) := by
  intro U hk Y_c Y_r Y_rc Y_rd U_rk
  have hU_orth : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; simp [U, blockDiag_transpose, blockDiag_mul,
      Matrix.isOrthonormalCols_iff.mp hU_r.1, blockDiag_one]
  have hd_anti : Antitone (extendZero (s_nr := s_nr) d_r) := fun i j hij ↦ by
    obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective i <;>
      obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective j <;>
      simp only [Fin.le_def, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.val_castAdd, Fin.val_natAdd] at hij
    · simpa [extendZero] using hU_r.2.2.1 (Fin.le_def.mpr hij)
    · simpa [extendZero] using hd_nn a
    · omega
    · simp [extendZero]
  have hS_eq : blockDiag S_r 0 = U * Matrix.diagonal (extendZero d_r) * Uᵀ := by
    rw [show Matrix.diagonal (extendZero (s_nr := s_nr) d_r) = blockDiag (Matrix.diagonal d_r) 0 by
      ext i j; obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective i <;>
        obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective j <;>
        simp [extendZero, blockDiag, Matrix.diagonal_apply], hU_r.2.2.2]
    simp only [U, blockDiag_transpose, blockDiag_mul, Matrix.mul_zero, Matrix.zero_mul]
  have hfirst : firstCols U hk = stackRows U_rk 0 := by
    ext i j; have hj : finSumFinEquiv.symm (⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin (m_r + s_nr)) =
        Sum.inl ⟨j.1, lt_of_lt_of_le j.2 hk_r⟩ := finSumFinEquiv.injective (by simp)
    obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective i <;>
      simp [U, U_rk, firstCols_apply, blockDiag, stackRows, hj]
  have hmul : ∀ {q : ℕ} (Z : Matrix (Fin (m_r + s_nr)) (Fin q) ℝ),
      (firstCols U hk)ᵀ * Z = U_rkᵀ * firstRows Z := fun Z ↦ by
    ext i j; simp [hfirst, stackRows, firstRows, Matrix.mul_apply, Fin.sum_univ_add,
      ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]
  have hUtYc : (firstCols U hk)ᵀ * Y_c = U_rkᵀ * Y_rc := hmul Y_c
  refine ⟨⟨hU_orth, by simp [U, blockDiag_transpose, blockDiag_mul, hU_r.2.1, blockDiag_one],
    hd_anti, hS_eq⟩, hfirst, by rw [ruvAlphaHat_def, ruvAlphaHat_def, hmul], hUtYc, ?_⟩
  rw [ruvWHat_mul_ruvAlphaHat_submatrix_eq_fromCols]
  have hYcUt : Y_cᵀ * firstCols U hk = Y_rcᵀ * U_rk := by
    simpa using congrArg Matrix.transpose hUtYc
  rw [hYcUt, show crossProjMat Y_c (nonControlSubmatrix hnc Y) (firstCols U hk) =
      crossProjMat Y_rc Y_rd U_rk by
    dsimp only [crossProjMat]; rw [Matrix.mul_assoc ((firstCols U hk)ᵀ * Y_c), hUtYc, hYcUt,
      ← Matrix.mul_assoc (U_rkᵀ * Y_rc), Matrix.mul_assoc _ (firstCols U hk)ᵀ, hmul,
      ← Matrix.mul_assoc]; rfl]
end PRPSAlgebra
end Papers.arxiv_2310_01918
