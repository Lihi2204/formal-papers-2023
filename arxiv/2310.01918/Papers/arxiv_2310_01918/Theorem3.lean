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

public import Papers.arxiv_2310_01918.Theorem1

import all Papers.arxiv_2310_01918.Model
import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky

/-!
# Theorem 3 and Corollary 2: Over-Fitted RUV-III Consistency (`k ≥ k₀` and `k = m - s`)

Formalizes Section 3.2 (`eq:add_cond`, Theorem 3, and Corollary 2) and Section 6 (`Proof of
Theorem 3`) of `aism.tex` (`arXiv:2310.01918v2`), together with
reusable two-tier operator-norm squeeze lemmas (`l2_opNorm_sq_mul_crossProjMat_le` and
`l2_opNorm_sq_mul_projMat_Lambda_le`) shared with PRPS (Theorem 5).

Key exported results:
- `pos_eigenvalues_of_repPerp_and_posDef_gram` and `posDef_gram_of_isOrthonormalCols`:
  strict positivity of the leading `m - s` eigenvalues of `P_{M⊥} Y Yᵀ P_{M⊥}` and simultaneous
  positive definiteness of `U_{(k)}ᵀ Y_c Y_cᵀ U_{(k)}` for all `k ≤ m - s` when `ξ_c ξ_cᵀ > 0`.
- `l2_opNorm_sq_mul_crossProjMat_le` and `l2_opNorm_sq_mul_projMat_Lambda_le`:
  two-tier Schur-complement operator-norm bounds uniform in `k` (reusable in PRPS).
- `theorem3_uniform_ge_k0_general_noise`, `theorem3_uniform_ge_k0`, `theorem3_seq_k`,
  `theorem3_tendsto_seq_k`, `theorem3_fixed_k`, and `corollary2_k_max`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2310_01918

section ModelAPI
private lemma negControlSubmatrix_eq {m n n_c : ℕ} (hnc : n_c ≤ n)
    (Y : Matrix (Fin m) (Fin n) ℝ) :
    negControlSubmatrix hnc Y = Matrix.of fun i j ↦ Y i ⟨j.1, lt_of_lt_of_le j.2 hnc⟩ := rfl
private lemma nonControlSubmatrix_eq {m n n_c : ℕ} (hnc : n_c ≤ n)
    (Y : Matrix (Fin m) (Fin n) ℝ) :
    nonControlSubmatrix hnc Y = Matrix.of fun i j ↦ Y i ⟨n_c + j.1, by omega⟩ := rfl
private lemma repProj_def {m s : ℕ} (M : Matrix (Fin m) (Fin s) ℝ) :
    repProj M = M * (Mᵀ * M)⁻¹ * Mᵀ := rfl
private lemma repPerp_def {m s : ℕ} (M : Matrix (Fin m) (Fin s) ℝ) :
    repPerp M = 1 - repProj M := rfl
private lemma firstCols_apply {m k : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (hk : k ≤ m)
    (i : Fin m) (j : Fin k) : firstCols U hk i j = U i ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := rfl
private lemma extraCols_apply {m k₀ k : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (hk : k ≤ m)
    (i : Fin m) (j : Fin (k - k₀)) :
    extraCols U (k₀ := k₀) hk i j = U i ⟨k₀ + j.1, by omega⟩ := rfl
private lemma splitFinEquiv_inl {k₀ k : ℕ} (hk₀ : k₀ ≤ k) (j : Fin k₀) :
    splitFinEquiv hk₀ (Sum.inl j) = ⟨j.1, lt_of_lt_of_le j.2 hk₀⟩ := by
  ext; simp [splitFinEquiv_def]
private lemma splitFinEquiv_inr {k₀ k : ℕ} (hk₀ : k₀ ≤ k) (j : Fin (k - k₀)) :
    splitFinEquiv hk₀ (Sum.inr j) = ⟨k₀ + j.1, by omega⟩ := by
  ext; simp [splitFinEquiv_def]
private lemma symm_nonsing_inv {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (h : Aᵀ = A) : A⁻¹ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, h]
private lemma posDef_det {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (h : A.PosDef) : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit
end ModelAPI

/-! ### 1. Deterministic Eigenvalue, Gram, and Two-Tier Schur Operator-Norm Bounds -/

section DeterministicAlgebra

/-- If `M` is an `m × s` mapping matrix, `Y = 1_m μ + M X β + ξ`, and `ξ_c ξ_cᵀ` is positive
definite, then the leading `m - s` ordered eigenvalues of `P_{M⊥} Y Yᵀ P_{M⊥}` are strictly
positive. -/
theorem pos_eigenvalues_of_repPerp_and_posDef_gram {m s p n n_c : ℕ} (hnc : n_c ≤ n)
    {M : Matrix (Fin m) (Fin s) ℝ} (hM : IsMappingMatrix M)
    {Y xi : Matrix (Fin m) (Fin n) ℝ} {mu : Matrix (Fin 1) (Fin n) ℝ}
    {X : Matrix (Fin s) (Fin p) ℝ} {beta : Matrix (Fin p) (Fin n) ℝ}
    (hY : Y = onesCol m * mu + M * X * beta + xi)
    (hxic : (negControlSubmatrix hnc xi * (negControlSubmatrix hnc xi)ᵀ).PosDef)
    {U : Matrix (Fin m) (Fin m) ℝ} {d : Fin m → ℝ}
    (hU : IsRuvEigendecomp (repPerp M * Y * Yᵀ * repPerp M) U d) :
    ∀ j : Fin m, j.1 < m - s → 0 < d j := by
  intro j hj
  set S : Matrix (Fin m) (Fin m) ℝ := repPerp M * Y * Yᵀ * repPerp M
  let xi_c := negControlSubmatrix hnc xi
  let xi_d := nonControlSubmatrix hnc xi
  have hPY : repPerp M * Y = repPerp M * xi := by
    rw [hY]; simp only [Matrix.mul_add, ← Matrix.mul_assoc, repPerp_mul_onesCol hM,
      repPerp_mul_M hM, Matrix.zero_mul, zero_add]
  have hS_eq : S = repPerp M * (xi * xiᵀ) * repPerp M := by
    calc S = (repPerp M * Y) * (repPerp M * Y)ᵀ := by
          rw [Matrix.transpose_mul, repPerp_transpose]; simp only [S, Matrix.mul_assoc]
      _ = (repPerp M * xi) * (repPerp M * xi)ᵀ := by rw [hPY]
      _ = repPerp M * (xi * xiᵀ) * repPerp M := by
          simp only [Matrix.transpose_mul, repPerp_transpose, Matrix.mul_assoc]
  have hxi_split : xi * xiᵀ = xi_c * xi_cᵀ + xi_d * xi_dᵀ := by
    ext a b; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [← (splitFinEquiv hnc).sum_comp fun r ↦ xi a r * xi b r, Fintype.sum_sum_type]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ ?_
    · simp [xi_c, negControlSubmatrix_eq, splitFinEquiv_inl]
    · simp [xi_d, nonControlSubmatrix_eq, splitFinEquiv_inr]
  let V : Submodule ℝ (Fin m → ℝ) := LinearMap.ker (repProj M).mulVecLin
  have hrange : LinearMap.range (repProj M).mulVecLin ≤ LinearMap.range M.mulVecLin := by
    rintro _ ⟨x, rfl⟩; refine ⟨((Mᵀ * M)⁻¹ * Mᵀ) *ᵥ x, ?_⟩
    change M *ᵥ (((Mᵀ * M)⁻¹ * Mᵀ) *ᵥ x) = repProj M *ᵥ x
    rw [Matrix.mulVec_mulVec, repProj_def, Matrix.mul_assoc]
  have hrank : Module.finrank ℝ (LinearMap.range (repProj M).mulVecLin) ≤ s :=
    (Submodule.finrank_mono hrange).trans
      ((LinearMap.finrank_range_le M.mulVecLin).trans_eq (by simp))
  have hV_dim : m - s ≤ Module.finrank ℝ V := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (repProj M).mulVecLin
    have hm_eq : Module.finrank ℝ (Fin m → ℝ) = m := by simp
    dsimp only [V] at *; omega
  have hV_pos : ∀ v ∈ V, v ≠ 0 → 0 < v ⬝ᵥ S *ᵥ v := fun v hvV hv0 ↦ by
    have hPMv : repProj M *ᵥ v = 0 := LinearMap.mem_ker.mp hvV
    have hPv : repPerp M *ᵥ v = v := by
      rw [repPerp_def, Matrix.sub_mulVec, Matrix.one_mulVec, hPMv, sub_zero]
    have hvP : v ᵥ* repPerp M = v := by
      rw [← repPerp_transpose M, Matrix.vecMul_transpose, hPv]
    have hquad : v ⬝ᵥ S *ᵥ v = v ⬝ᵥ (xi_c * xi_cᵀ) *ᵥ v + v ⬝ᵥ (xi_d * xi_dᵀ) *ᵥ v := by
      rw [hS_eq, Matrix.mul_assoc (repPerp M), ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, hvP, hPv, hxi_split, Matrix.add_mulVec, dotProduct_add]
    have h1 : 0 < v ⬝ᵥ (xi_c * xi_cᵀ) *ᵥ v := by
      simpa only [star_trivial] using hxic.dotProduct_mulVec_pos hv0
    have h2 : 0 ≤ v ⬝ᵥ (xi_d * xi_dᵀ) *ᵥ v := by
      simpa only [star_trivial] using (posSemidef_mul_transpose xi_d).dotProduct_mulVec_nonneg v
    linarith
  by_contra hle; push Not at hle
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin j.1 → ℝ) :=
    { toFun := fun v i ↦ (Uᵀ *ᵥ v) ⟨i.1, lt_trans i.2 j.2⟩
      map_add' := fun u v ↦ by funext i; simp [Matrix.mulVec_add]
      map_smul' := fun c v ↦ by funext i; simp [Matrix.mulVec_smul] }
  let K : Submodule ℝ (Fin m → ℝ) := LinearMap.ker L
  have hL_rank : Module.finrank ℝ (LinearMap.range L) ≤ j.1 :=
    (Submodule.finrank_le (LinearMap.range L)).trans_eq (by simp)
  have hK_dim : m - j.1 ≤ Module.finrank ℝ K := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hm_eq : Module.finrank ℝ (Fin m → ℝ) = m := by simp
    dsimp only [K] at *; omega
  have hinf : 0 < Module.finrank ℝ ↥(V ⊓ K) := by
    have hfin := Submodule.finrank_sup_add_finrank_inf_eq V K
    have hsup : Module.finrank ℝ ↥(V ⊔ K) ≤ m :=
      (Submodule.finrank_le (V ⊔ K)).trans_eq (by simp)
    omega
  have hne : V ⊓ K ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hinf; omega
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hpos := hV_pos v hv_mem.1 hv0
  have hker : ∀ i : Fin m, i.1 < j.1 → (Uᵀ *ᵥ v) i = 0 := fun i hi ↦ by
    simpa [L] using congrFun (LinearMap.mem_ker.mp hv_mem.2) ⟨i.1, hi⟩
  have hnonpos : v ⬝ᵥ S *ᵥ v ≤ 0 := by
    have hquad : v ⬝ᵥ S *ᵥ v = ∑ i : Fin m, d i * ((Uᵀ *ᵥ v) i) ^ 2 := by
      have hSU : S = U * (Matrix.diagonal d * Uᵀ) := by rw [hU.2.2.2, Matrix.mul_assoc]
      rw [hSU, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        ← Matrix.mulVec_mulVec]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hquad]; refine Finset.sum_nonpos fun i _ ↦ ?_
    by_cases hi : i.1 < j.1
    · rw [hker i hi]; simp
    · have hdi : d i ≤ 0 := (hU.2.2.1 (Fin.le_def.mpr (Nat.le_of_not_lt hi))).trans hle
      exact mul_nonpos_of_nonpos_of_nonneg hdi (sq_nonneg _)
  linarith

/-- Whenever `U_k` has orthonormal columns orthogonal to `1_m`, `Y_c = 1_m μ_c + ξ_c`, and
`ξ_c ξ_cᵀ` is positive definite, the negative-control Gram matrix `U_kᵀ Y_c Y_cᵀ U_k` is positive
definite. -/
theorem posDef_gram_of_isOrthonormalCols {m n_c k : ℕ}
    {Y_c xi_c : Matrix (Fin m) (Fin n_c) ℝ} {mu_c : Matrix (Fin 1) (Fin n_c) ℝ}
    (hYc : Y_c = onesCol m * mu_c + xi_c) (hxic : (xi_c * xi_cᵀ).PosDef)
    {U_k : Matrix (Fin m) (Fin k) ℝ} (hUk_orth : U_k.IsOrthonormalCols)
    (hUk_ones : U_kᵀ * onesCol m = 0) :
    (U_kᵀ * Y_c * Y_cᵀ * U_k).PosDef := by
  have hUY : U_kᵀ * Y_c = U_kᵀ * xi_c := by
    rw [hYc, Matrix.mul_add, ← Matrix.mul_assoc, hUk_ones, Matrix.zero_mul, zero_add]
  have hgram : U_kᵀ * Y_c * Y_cᵀ * U_k = U_kᴴ * (xi_c * xi_cᵀ) * U_k := by
    calc U_kᵀ * Y_c * Y_cᵀ * U_k = (U_kᵀ * Y_c) * (U_kᵀ * Y_c)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (U_kᵀ * xi_c) * (U_kᵀ * xi_c)ᵀ := by rw [hUY]
      _ = U_kᴴ * (xi_c * xi_cᵀ) * U_k := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial]
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hUk_inj : Function.Injective U_k.mulVec := fun x y hxy ↦ by
    have hmul : (U_kᵀ * U_k) *ᵥ x = (U_kᵀ * U_k) *ᵥ y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
    simpa only [Matrix.isOrthonormalCols_iff.mp hUk_orth, Matrix.one_mulVec] using hmul
  exact hgram ▸ hxic.conjTranspose_mul_mul_same hUk_inj

/-- Two-tier Schur cross-projection spectral-norm squeeze for arbitrary left factor
`Z : Matrix (Fin m_full) (Fin n_c) ℝ`:
`‖Z * crossProjMat Y_rc Y_rd Λ‖ ^ 2 ≤`
`‖S⁻¹ * (xi_rd * xi_rdᵀ) * S⁻¹‖ * ‖Z * projMat (Y_rcᵀ * Λ)‖ ^ 2`,
where `S = (xi_rc * xi_rcᵀ)^{1/2}`. -/
theorem l2_opNorm_sq_mul_crossProjMat_le {m_full m_r s_r p n_c n_d k₀ k : ℕ}
    (hk₀k : k₀ ≤ k) (hk : k ≤ m_r)
    (Z : Matrix (Fin m_full) (Fin n_c) ℝ)
    {M_r : Matrix (Fin m_r) (Fin s_r) ℝ} {U_r : Matrix (Fin m_r) (Fin m_r) ℝ}
    (hUk_ones : (firstCols U_r hk)ᵀ * onesCol m_r = 0)
    (hUk_M : (firstCols U_r hk)ᵀ * M_r = 0)
    {Y_rc xi_rc : Matrix (Fin m_r) (Fin n_c) ℝ} {μ_c : Matrix (Fin 1) (Fin n_c) ℝ}
    (hYrc : Y_rc = onesCol m_r * μ_c + xi_rc)
    {Y_rd xi_rd : Matrix (Fin m_r) (Fin n_d) ℝ} {μ_d : Matrix (Fin 1) (Fin n_d) ℝ}
    {X_r : Matrix (Fin s_r) (Fin p) ℝ} {β_d : Matrix (Fin p) (Fin n_d) ℝ}
    (hYrd : Y_rd = onesCol m_r * μ_d + M_r * X_r * β_d + xi_rd)
    (hxic : (xi_rc * xi_rcᵀ).PosDef) :
    let Λ := schurCols Y_rc (firstCols U_r (hk₀k.trans hk)) (extraCols U_r (k₀ := k₀) hk)
    let S := CFC.sqrt (xi_rc * xi_rcᵀ)
    ‖Z * crossProjMat Y_rc Y_rd Λ‖ ^ 2 ≤
      ‖S⁻¹ * (xi_rd * xi_rdᵀ) * S⁻¹‖ * ‖Z * projMat (Y_rcᵀ * Λ)‖ ^ 2 := by
  intro Λ S
  have hann : ∀ {r : ℕ} {A : Matrix (Fin m_r) (Fin r) ℝ},
      (firstCols U_r hk)ᵀ * A = 0 → Λᵀ * A = 0 := fun {_} {A} hA ↦ by
    have h0 : (firstCols U_r (hk₀k.trans hk))ᵀ * A = 0 := Matrix.ext fun i j ↦ by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, firstCols_apply,
        Matrix.zero_apply] using congrFun (congrFun hA ⟨i.1, lt_of_lt_of_le i.2 hk₀k⟩) j
    have h1 : (extraCols U_r (k₀ := k₀) hk)ᵀ * A = 0 := Matrix.ext fun i j ↦ by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, firstCols_apply, extraCols_apply,
        Matrix.zero_apply] using congrFun (congrFun hA ⟨k₀ + i.1, by omega⟩) j
    dsimp only [Λ]; rw [schurCols_def, Matrix.transpose_sub, Matrix.sub_mul]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, h0, h1,
      Matrix.mul_zero, sub_zero]
  set K := Z * Y_rcᵀ * Λ * (Λᵀ * Y_rc * Y_rcᵀ * Λ)⁻¹
  let L := K * Λᵀ
  have hΛ_Yrc : Λᵀ * Y_rc = Λᵀ * xi_rc := by
    rw [hYrc, Matrix.mul_add, ← Matrix.mul_assoc, hann hUk_ones, Matrix.zero_mul, zero_add]
  have hΛ_Yrd : Λᵀ * Y_rd = Λᵀ * xi_rd := by
    rw [hYrd]; simp only [Matrix.mul_add, ← Matrix.mul_assoc, hann hUk_ones, hann hUk_M,
      Matrix.zero_mul, zero_add]
  have hQ_eq : Z * crossProjMat Y_rc Y_rd Λ = L * xi_rd := by
    simp only [crossProjMat_def, L, K, Matrix.mul_assoc]; rw [hΛ_Yrd]
  have hP_eq : Z * projMat (Y_rcᵀ * Λ) = L * xi_rc := by
    simp only [projMat_def, L, K, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
    rw [hΛ_Yrc]
  rw [hQ_eq, hP_eq]
  have hS_pd := hxic.posDef_cfc_sqrt
  have hS_unit := posDef_det hS_pd
  have hS_symm : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hS_pd.isHermitian.eq]
  have hS_sq : S * S = xi_rc * xi_rcᵀ := CFC.sqrt_mul_sqrt_self _ hxic.posSemidef.nonneg
  let M_mid := S⁻¹ * (xi_rd * xi_rdᵀ) * S⁻¹
  have hM_herm : M_mid.IsHermitian := by
    simpa only [M_mid, symm_nonsing_inv hS_symm] using
      (posSemidef_mul_mul_transpose (posSemidef_mul_transpose xi_rd) S⁻¹).isHermitian
  have hconj := posSemidef_mul_mul_transpose (posSemidef_norm_smul_one_sub hM_herm) (L * S)
  replace hconj :
      (‖M_mid‖ • ((L * xi_rc) * (L * xi_rc)ᵀ) - (L * xi_rd) * (L * xi_rd)ᵀ).PosSemidef := by
    convert hconj using 1; symm
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_mul L S, hS_symm]; congr 1
    · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc L S,
        ← Matrix.mul_assoc S S, hS_sq]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    · rw [show (L * S) * M_mid * (S * Lᵀ) =
          L * (S * S⁻¹) * (xi_rd * xi_rdᵀ) * (S⁻¹ * S) * Lᵀ by
            simp only [M_mid, Matrix.mul_assoc],
        Matrix.mul_nonsing_inv _ hS_unit, Matrix.nonsing_inv_mul _ hS_unit]
      simp only [Matrix.mul_one, Matrix.transpose_mul, Matrix.mul_assoc]
  have hle := l2_opNorm_le_of_posSemidef_sub (posSemidef_mul_transpose (L * xi_rd)) hconj
  rwa [l2_opNorm_mul_transpose_self, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg M_mid), l2_opNorm_mul_transpose_self] at hle

/-- Uniform-in-`k` Schur projection operator-norm squeeze: for any `Z` and orthogonal symmetric
projections `P = P₀ + P_Λ` with `Pᵀ = P`, `P * P = P`, `P₀ᵀ = P₀`, `P_Λᵀ = P_Λ`, and
`P₀ * P_Λ = P_Λ * P₀ = 0`, we have `‖Z * P_Λ‖ ^ 2 ≤ ‖Z * Zᵀ - (Z * P₀) * (Z * P₀)ᵀ‖`. -/
theorem l2_opNorm_sq_mul_projMat_Lambda_le {m_full n_c : ℕ}
    (Z : Matrix (Fin m_full) (Fin n_c) ℝ) {P P₀ P_Λ : Matrix (Fin n_c) (Fin n_c) ℝ}
    (hP_symm : Pᵀ = P) (hP_idem : P * P = P)
    (hP0_symm : P₀ᵀ = P₀) (hPL_symm : P_Λᵀ = P_Λ)
    (hsum : P = P₀ + P_Λ) (h0L : P₀ * P_Λ = 0) (hL0 : P_Λ * P₀ = 0) :
    ‖Z * P_Λ‖ ^ 2 ≤ ‖Z * Zᵀ - (Z * P₀) * (Z * P₀)ᵀ‖ := by
  have h1P_psd : (1 - P).PosSemidef :=
    (isSymm_idempotent_posSemidef_and_norm_le_one hP_symm hP_idem).2.1
  have hquad_psd : (Z * (1 - P) * Zᵀ).PosSemidef := posSemidef_mul_mul_transpose h1P_psd Z
  have hsplit : Z * P * Zᵀ = (Z * P₀) * (Z * P₀)ᵀ + (Z * P_Λ) * (Z * P_Λ)ᵀ := by
    calc Z * P * Zᵀ = Z * (P * Pᵀ) * Zᵀ := by rw [hP_symm, hP_idem]
      _ = (Z * P) * (Z * P)ᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Z * P₀ + Z * P_Λ) * (Z * P₀ + Z * P_Λ)ᵀ := by rw [hsum, Matrix.mul_add]
      _ = (Z * P₀) * (Z * P₀)ᵀ + Z * (P₀ * P_Λ) * Zᵀ + Z * (P_Λ * P₀) * Zᵀ +
            (Z * P_Λ) * (Z * P_Λ)ᵀ := by
          simp only [Matrix.transpose_add, Matrix.transpose_mul, hP0_symm, hPL_symm,
            Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
      _ = (Z * P₀) * (Z * P₀)ᵀ + (Z * P_Λ) * (Z * P_Λ)ᵀ := by
          rw [h0L, hL0, Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero]
  have hsub_eq : Z * (1 - P) * Zᵀ =
      (Z * Zᵀ - (Z * P₀) * (Z * P₀)ᵀ) - (Z * P_Λ) * (Z * P_Λ)ᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hsplit]; abel
  rw [← l2_opNorm_mul_transpose_self (Z * P_Λ)]
  exact l2_opNorm_le_of_posSemidef_sub (posSemidef_mul_transpose (Z * P_Λ)) (hsub_eq ▸ hquad_psd)

end DeterministicAlgebra

/-! ### 2. Probabilistic Helpers for Condition `(17)` and Uniform Error Aggregation -/

section PrivateProbHelpers

private lemma l2_opNorm_add_mul_transpose_sub_le {m n : ℕ}
    (A E R : Matrix (Fin m) (Fin n) ℝ) :
    ‖(A + E) * (A + E)ᵀ - (A + R) * (A + R)ᵀ‖ ≤
      2 * ‖A‖ * ‖E‖ + ‖E‖ ^ 2 + (2 * ‖A‖ * ‖R‖ + ‖R‖ ^ 2) := by
  have heq : (A + E) * (A + E)ᵀ - (A + R) * (A + R)ᵀ =
      (A * Eᵀ + E * Aᵀ + E * Eᵀ) + (-(A * Rᵀ) + -(R * Aᵀ) + -(R * Rᵀ)) := by
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
  have hbound : ∀ X Y : Matrix (Fin m) (Fin n) ℝ,
      ‖X * Yᵀ + Y * Xᵀ + Y * Yᵀ‖ ≤ 2 * ‖X‖ * ‖Y‖ + ‖Y‖ ^ 2 := fun X Y ↦ by
    have h1 : ‖X * Yᵀ‖ ≤ ‖X‖ * ‖Y‖ :=
      (l2_opNorm_mul_le _ _).trans_eq (by rw [l2_opNorm_transpose])
    have h2 : ‖Y * Xᵀ‖ ≤ ‖X‖ * ‖Y‖ :=
      (l2_opNorm_mul_le _ _).trans_eq (by rw [l2_opNorm_transpose, mul_comm])
    have h3 : ‖Y * Yᵀ‖ = ‖Y‖ ^ 2 := l2_opNorm_mul_transpose_self Y
    exact ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3.le)).trans_eq (by ring)
  rw [heq]
  have hneg : ‖-(A * Rᵀ) + -(R * Aᵀ) + -(R * Rᵀ)‖ = ‖A * Rᵀ + R * Aᵀ + R * Rᵀ‖ := by
    rw [← neg_add, ← neg_add, norm_neg]
  exact (norm_add_le _ _).trans (by rw [hneg]; exact add_le_add (hbound A E) (hbound A R))

private lemma isBigO_nn {ι : Type*} {Ω : ι → Type*} [∀ q, MeasurableSpace (Ω q)]
    {μ : ∀ q, Measure (Ω q)} [∀ q, IsFiniteMeasure (μ q)] {l : Filter ι}
    {X Y : ∀ q, Ω q → ℝ} {r : ι → ℝ} (hX : IsBigOInProb μ l X r)
    (hYn : ∀ᶠ q in l, ∀ ω, 0 ≤ Y q ω) (hYX : ∀ᶠ q in l, ∀ ω, Y q ω ≤ X q ω) :
    IsBigOInProb μ l Y r := hX.mono_le (C := 1) (by
  filter_upwards [hYn, hYX] with q h1 h2 ω
  rw [one_mul, abs_of_nonneg (h1 ω), abs_of_nonneg ((h1 ω).trans (h2 ω))]; exact h2 ω)

private lemma isLittleO_nn {ι : Type*} {Ω : ι → Type*} [∀ q, MeasurableSpace (Ω q)]
    {μ : ∀ q, Measure (Ω q)} [∀ q, IsFiniteMeasure (μ q)] {l : Filter ι}
    {X Y : ∀ q, Ω q → ℝ} {r : ι → ℝ} (hX : IsLittleOInProb μ l X r)
    (hYn : ∀ᶠ q in l, ∀ ω, 0 ≤ Y q ω) (hYX : ∀ᶠ q in l, ∀ ω, Y q ω ≤ X q ω) :
    IsLittleOInProb μ l Y r := hX.mono_le (C := 1) (by
  filter_upwards [hYn, hYX] with q h1 h2 ω
  rw [one_mul, abs_of_nonneg (h1 ω), abs_of_nonneg ((h1 ω).trans (h2 ω))]; exact h2 ω)

private lemma isLittleO_sqrt_of_sq {ι : Type*} {Ω : ι → Type*} [∀ q, MeasurableSpace (Ω q)]
    {μ : ∀ q, Measure (Ω q)} [∀ q, IsFiniteMeasure (μ q)] {l : Filter ι}
    {X : ∀ q, Ω q → ℝ} {r : ι → ℝ}
    (hXn : ∀ᶠ q in l, ∀ ω, 0 ≤ X q ω) (hrn : ∀ᶠ q in l, 0 ≤ r q)
    (hX : IsLittleOInProb μ l X (fun q ↦ r q ^ 2)) :
    IsLittleOInProb μ l (fun q ω ↦ Real.sqrt (X q ω)) r := by
  rw [isLittleOInProb_def] at hX ⊢; intro δ hδ
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (hX (δ ^ 2) (sq_pos_of_pos hδ))
  filter_upwards [hXn, hrn] with q hqX hqr; refine measureReal_mono fun ω hω ↦ ?_
  have h1 : δ * r q < Real.sqrt (X q ω) := by
    simpa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hqr] using hω
  have h2 := pow_lt_pow_left₀ h1 (mul_nonneg hδ.le hqr) (by norm_num : 2 ≠ 0)
  rw [mul_pow, Real.sq_sqrt (hqX ω)] at h2
  simpa [abs_of_nonneg (hqX ω), abs_of_nonneg (sq_nonneg (r q))] using h2

private lemma isBigO_sqrt_one_of_isBigO_one {ι : Type*} {Ω : ι → Type*}
    [∀ q, MeasurableSpace (Ω q)] {μ : ∀ q, Measure (Ω q)} [∀ q, IsFiniteMeasure (μ q)]
    {l : Filter ι} {X : ∀ q, Ω q → ℝ} (hX : IsBigOInProb μ l X (fun _ ↦ 1)) :
    IsBigOInProb μ l (fun q ω ↦ Real.sqrt (X q ω)) (fun _ ↦ 1) := by
  rw [isBigOInProb_def] at hX ⊢; intro ε hε
  obtain ⟨M, hM, htail⟩ := hX ε hε
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), ?_⟩
  filter_upwards [htail] with q hq
  refine (measureReal_mono fun ω hω ↦ ?_).trans hq
  have hlt : max M 1 < Real.sqrt (X q ω) := by
    simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using hω
  have h1 : (1 : ℝ) ≤ max M 1 := le_max_right M 1
  have hXpos : 0 < X q ω := Real.sqrt_pos.mp (lt_of_le_of_lt (by positivity) hlt)
  have hsq : (max M 1) ^ 2 < X q ω := by
    simpa [Real.sq_sqrt hXpos.le] using
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 2 ≠ 0)
  have hMlt : M * |1| < |X q ω| := by
    have hMle : M ≤ (max M 1) ^ 2 := (le_max_left M 1).trans (le_self_pow₀ h1 (by norm_num))
    rw [abs_one, mul_one, abs_of_pos (lt_trans (by positivity) hsq)]
    exact hMle.trans_lt hsq
  exact hMlt

private lemma negControlSubmatrix_Y_eq' {m s p n n_c k₀ : ℕ} (hnc : n_c ≤ n)
    {Y ε : Matrix (Fin m) (Fin n) ℝ} {mu : Matrix (Fin 1) (Fin n) ℝ}
    {M : Matrix (Fin m) (Fin s) ℝ} {X : Matrix (Fin s) (Fin p) ℝ}
    {beta : Matrix (Fin p) (Fin n) ℝ} {W : Matrix (Fin m) (Fin k₀) ℝ}
    {α : Matrix (Fin k₀) (Fin n) ℝ}
    (hY : Y = onesCol m * mu + M * X * beta + W * α + ε)
    (hβ : negControlSubmatrix hnc beta = 0) :
    negControlSubmatrix hnc Y =
      onesCol m * negControlSubmatrix hnc mu +
        (W * negControlSubmatrix hnc α + negControlSubmatrix hnc ε) := by
  ext i j
  have hβj : ∀ r : Fin p, beta r ⟨j.1, lt_of_lt_of_le j.2 hnc⟩ = 0 := fun r ↦ by
    simpa [negControlSubmatrix_eq] using congrFun (congrFun hβ r) j
  simp [negControlSubmatrix_eq, hY, Matrix.mul_apply, hβj, add_assoc]

private lemma nonControlSubmatrix_Y_eq' {m s p n n_c k₀ : ℕ} (hnc : n_c ≤ n)
    {Y ε : Matrix (Fin m) (Fin n) ℝ} {mu : Matrix (Fin 1) (Fin n) ℝ}
    {M : Matrix (Fin m) (Fin s) ℝ} {X : Matrix (Fin s) (Fin p) ℝ}
    {beta : Matrix (Fin p) (Fin n) ℝ} {W : Matrix (Fin m) (Fin k₀) ℝ}
    {α : Matrix (Fin k₀) (Fin n) ℝ}
    (hY : Y = onesCol m * mu + M * X * beta + W * α + ε) :
    nonControlSubmatrix hnc Y =
      onesCol m * nonControlSubmatrix hnc mu + M * X * nonControlSubmatrix hnc beta +
        (W * nonControlSubmatrix hnc α + nonControlSubmatrix hnc ε) := by
  ext i j; simp [nonControlSubmatrix_eq, hY, Matrix.mul_apply, add_assoc]

private lemma negControlSubmatrix_mul_eq {a b n n_c : ℕ} (hnc : n_c ≤ n)
    (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin n) ℝ) :
    negControlSubmatrix hnc (A * B) = A * negControlSubmatrix hnc B := by
  ext i j; simp [negControlSubmatrix_eq, Matrix.mul_apply]

private lemma nonControlSubmatrix_mul_eq {a b n n_c : ℕ} (hnc : n_c ≤ n)
    (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin n) ℝ) :
    nonControlSubmatrix hnc (A * B) = A * nonControlSubmatrix hnc B := by
  ext i j; simp [nonControlSubmatrix_eq, Matrix.mul_apply]

private lemma negControlSubmatrix_sub_eq {m n n_c : ℕ} (hnc : n_c ≤ n)
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    negControlSubmatrix hnc (A - B) = negControlSubmatrix hnc A - negControlSubmatrix hnc B := by
  ext i j; simp [negControlSubmatrix_eq]

private lemma nonControlSubmatrix_sub_eq {m n n_c : ℕ} (hnc : n_c ≤ n)
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    nonControlSubmatrix hnc (A - B) = nonControlSubmatrix hnc A - nonControlSubmatrix hnc B := by
  ext i j; simp [nonControlSubmatrix_eq]

end PrivateProbHelpers

/-! ### 3. Main Theorem 3 and Corollary 2 -/

section MainTheorem3

variable {ι : Type*} {Ω : ι → Type*} [∀ q, MeasurableSpace (Ω q)] {μ : ∀ q, Measure (Ω q)}
  {l : Filter ι} {k₀ : ℕ} {m s p n n_c : ι → ℕ}
  {M : ∀ q, Matrix (Fin (m q)) (Fin (s q)) ℝ} {mu : ∀ q, Matrix (Fin 1) (Fin (n q)) ℝ}
  {X : ∀ q, Matrix (Fin (s q)) (Fin (p q)) ℝ} {beta : ∀ q, Matrix (Fin (p q)) (Fin (n q)) ℝ}
  {W : ∀ q, Matrix (Fin (m q)) (Fin k₀) ℝ} {α : ∀ q, Ω q → Matrix (Fin k₀) (Fin (n q)) ℝ}
  {ε Y : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (n q)) ℝ}
  {U : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (m q)) ℝ} {d : ∀ q, Ω q → Fin (m q) → ℝ}
  {Sigma : Matrix (Fin k₀) (Fin k₀) ℝ} {M₄ : ℝ}
  (hk₀ : 0 < k₀) (hnc_le : ∀ q, n_c q ≤ n q)
  (hnc_pos : ∃ c_nc > 0, ∀ᶠ q in l, c_nc * (n q : ℝ) ≤ (n_c q : ℝ))
  (hM : ∀ q, IsMappingMatrix (M q)) (hn : Tendsto n l atTop)
  (hms : Tendsto (fun q ↦ m q - s q) l atTop) (hW_orth : ∀ᶠ q in l, (onesCol (m q))ᵀ * W q = 0)
  (hW_cond1 : ∃ C_W > 0, ∀ᶠ q in l,
    lambdaMaxTotal hk₀ (W q) ≤ C_W * lambdaMinWithin hk₀ (hM q) (W q))
  (hW_cond2 : Tendsto (fun q ↦ lambdaMinWithin hk₀ (hM q) (W q)) l atTop)
  (hSigma : Sigma.PosDef) (hα : ∀ᶠ q in l, IsZeroMeanCovFourthMomentCols (α q) (μ q) Sigma M₄)
  (hβ_nc : ∀ᶠ q in l, negControlSubmatrix (hnc_le q) (beta q) = 0)
  (hU : ∀ᶠ q in l, ∀ ω, IsRuvEigendecomp
    (repPerp (M q) * Y q ω * (Y q ω)ᵀ * repPerp (M q)) (U q ω) (d q ω))

section GeneralNoiseMain

variable (hε_op : IsLittleOInProb μ l (fun q ω ↦ ‖ε q ω‖)
    (fun q ↦ Real.sqrt (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))))
  (hY : ∀ᶠ q in l, ∀ ω, Y q ω = onesCol (m q) * mu q + M q * X q * beta q + W q * α q ω + ε q ω)
  (hxic_pd : WithProbTendstoOne μ l fun q ω ↦
    ((W q * negControlSubmatrix (hnc_le q) (α q ω) + negControlSubmatrix (hnc_le q) (ε q ω)) *
     (W q * negControlSubmatrix (hnc_le q) (α q ω) +
       negControlSubmatrix (hnc_le q) (ε q ω))ᵀ).PosDef)
  (hadd_cond : IsBigOInProb μ l (fun q ω ↦
    let ξ_c := W q * negControlSubmatrix (hnc_le q) (α q ω) +
      negControlSubmatrix (hnc_le q) (ε q ω)
    let ξ_d := W q * nonControlSubmatrix (hnc_le q) (α q ω) +
      nonControlSubmatrix (hnc_le q) (ε q ω)
    ‖(CFC.sqrt (ξ_c * ξ_cᵀ))⁻¹ * (ξ_d * ξ_dᵀ) * (CFC.sqrt (ξ_c * ξ_cᵀ))⁻¹‖) (fun _ ↦ 1))
include hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc hU hε_op hY
  hxic_pd hadd_cond

/-- **General-noise uniform Theorem 3 (`aism.tex` Section 3.2 & Section 6)**: under general noise
`‖ε‖ = o_P(√(λ_m n))`, Conditions (I), (II), (IV), `(17)`, and `ξ_c ξ_cᵀ > 0` w.p. → 1,
`ruvEstimate` approximates `W α` simultaneously over **all** `k₀ ≤ k ≤ m - s` without any union
bound over `k`. -/
theorem theorem3_uniform_ge_k0_general_noise [∀ q, IsProbabilityMeasure (μ q)] :
    ∀ δ : ℝ, 0 < δ → WithProbTendstoOne μ l fun q ω ↦ ∀ k, k₀ ≤ k → k ≤ m q - s q →
      ‖ruvEstimate (hnc_le q) (U q ω) k (Y q ω) - W q * α q ω‖ ≤ δ * ‖W q * α q ω‖ := by
  let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
  let r : ι → ℝ := fun q ↦ lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ)
  let sr : ι → ℝ := fun q ↦ Real.sqrt (r q)
  have hr_nn : ∀ᶠ q in l, 0 ≤ r q := Eventually.of_forall fun q ↦
    mul_nonneg (lambdaMinWithin_nonneg hk₀ (hM q) (W q)) (Nat.cast_nonneg _)
  let Y_c := fun q ω ↦ negControlSubmatrix (hnc_le q) (Y q ω)
  let Y_d := fun q ω ↦ nonControlSubmatrix (hnc_le q) (Y q ω)
  let α_c := fun q ω ↦ negControlSubmatrix (hnc_le q) (α q ω)
  let α_d := fun q ω ↦ nonControlSubmatrix (hnc_le q) (α q ω)
  let ε_c := fun q ω ↦ negControlSubmatrix (hnc_le q) (ε q ω)
  let ε_d := fun q ω ↦ nonControlSubmatrix (hnc_le q) (ε q ω)
  let ξ_c := fun q ω ↦ W q * α_c q ω + ε_c q ω
  let ξ_d := fun q ω ↦ W q * α_d q ω + ε_d q ω
  let Z := fun q ω ↦ centeringPerp (m q) * Y_c q ω
  let E_z := fun q ω ↦ centeringPerp (m q) * ε_c q ω
  let P₀ := fun q ω ↦ projMat ((Y_c q ω)ᵀ * safeFirstCols (U q ω) k₀)
  let Q₀ := fun q ω ↦ crossProjMat (Y_c q ω) (Y_d q ω) (safeFirstCols (U q ω) k₀)
  let R₀ := fun q ω ↦ ‖ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω) - W q * α q ω‖
  let RP₀ := fun q ω ↦ ‖Z q ω * P₀ q ω - W q * α_c q ω‖
  let RQ₀ := fun q ω ↦ ‖Z q ω * Q₀ q ω - W q * α_d q ω‖
  let D := fun q ω ↦ Z q ω * (Z q ω)ᵀ - (Z q ω * P₀ q ω) * (Z q ω * P₀ q ω)ᵀ
  let RP := fun q ω ↦ Real.sqrt ‖D q ω‖
  let Cadd := fun q ω ↦
    ‖(CFC.sqrt (ξ_c q ω * (ξ_c q ω)ᵀ))⁻¹ * (ξ_d q ω * (ξ_d q ω)ᵀ) *
      (CFC.sqrt (ξ_c q ω * (ξ_c q ω)ᵀ))⁻¹‖
  let RQ := fun q ω ↦ Real.sqrt (Cadd q ω) * RP q ω
  have hWα_bounds := opNorm_W_mul_alpha_bounds hk₀ hM hn hW_cond1 hSigma hα
  have hWαc_bigO : IsBigOInProb μ l (fun q ω ↦ ‖W q * α_c q ω‖) sr :=
    isBigO_nn hWα_bounds.1 (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
      (Eventually.of_forall fun q ω ↦ by
        rw [← negControlSubmatrix_mul_eq (hnc_le q)]
        exact l2_opNorm_negControlSubmatrix_le (hnc_le q) _)
  have hEz_o : IsLittleOInProb μ l (fun q ω ↦ ‖E_z q ω‖) sr :=
    isLittleO_nn hε_op (Eventually.of_forall fun _ _ ↦ norm_nonneg _) (by
      filter_upwards [hms.eventually (eventually_ge_atTop k₀)] with q hqm ω
      have hm_pos : 0 < m q := lt_of_lt_of_le hk₀ (by omega)
      exact (l2_opNorm_mul_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (l2_opNorm_centeringPerp_le_one hm_pos)).trans
          (l2_opNorm_negControlSubmatrix_le (hnc_le q) _)))
  have hR₀_o : IsLittleOInProb μ l R₀ sr :=
    ruvEstimate_k0_sub_isLittleOInProb hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2
      hSigma hα hβ_nc hU hε_op hY
  have hRP₀_o : IsLittleOInProb μ l RP₀ sr :=
    centeringPerp_Yc_P0_sub_isLittleOInProb hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2
      hSigma hα hβ_nc hU hε_op hY
  have hRQ₀_o : IsLittleOInProb μ l RQ₀ sr :=
    centeringPerp_Yc_Q0_sub_isLittleOInProb hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2
      hSigma hα hβ_nc hU hε_op hY
  have hD_o : IsLittleOInProb μ l (fun q ω ↦ ‖D q ω‖) (fun q ↦ sr q ^ 2) := by
    have hEz2 : IsLittleOInProb μ l (fun q ω ↦ ‖E_z q ω‖ ^ 2) (fun q ↦ sr q * sr q) :=
      (hEz_o.pow 2 (by norm_num)).mono (C := 1) (Eventually.of_forall fun _ ↦ by simp [sq])
    have hRP02 : IsLittleOInProb μ l (fun q ω ↦ RP₀ q ω ^ 2) (fun q ↦ sr q * sr q) :=
      (hRP₀_o.pow 2 (by norm_num)).mono (C := 1) (Eventually.of_forall fun _ ↦ by simp [sq])
    have h1 := ((hWαc_bigO.mul_isLittleOInProb hEz_o).smul 2).add hEz2
    have h2 := ((hWαc_bigO.mul_isLittleOInProb hRP₀_o).smul 2).add hRP02
    have h12 : IsLittleOInProb μ l
        (fun q ω ↦ 2 * ‖W q * α_c q ω‖ * ‖E_z q ω‖ + ‖E_z q ω‖ ^ 2 +
          (2 * ‖W q * α_c q ω‖ * RP₀ q ω + RP₀ q ω ^ 2)) (fun q ↦ sr q ^ 2) :=
      ((h1.add h2).congr_withProb (WithProbTendstoOne.eventually_forall
        (Eventually.of_forall fun _ _ ↦ by ring))).mono (C := 1)
        (Eventually.of_forall fun _ ↦ by simp [sq])
    refine isLittleO_nn h12 (Eventually.of_forall fun _ _ ↦ norm_nonneg _) ?_
    filter_upwards [hY, hβ_nc, hW_orth] with q hYq hβq hWq ω
    have hZ_eq : Z q ω = W q * α_c q ω + E_z q ω := by
      dsimp only [Z, Y_c, E_z, α_c, ε_c]
      rw [negControlSubmatrix_Y_eq' (hnc_le q) (hYq ω) hβq, ← add_assoc,
        centeringPerp_mul_Yc hWq rfl]
    have hZP_eq : Z q ω * P₀ q ω = W q * α_c q ω + (Z q ω * P₀ q ω - W q * α_c q ω) := by abel
    have hD_eq : D q ω = (W q * α_c q ω + E_z q ω) * (W q * α_c q ω + E_z q ω)ᵀ -
        (W q * α_c q ω + (Z q ω * P₀ q ω - W q * α_c q ω)) *
          (W q * α_c q ω + (Z q ω * P₀ q ω - W q * α_c q ω))ᵀ := by
      dsimp only [D]; rw [← hZ_eq, ← hZP_eq]
    exact hD_eq ▸ (l2_opNorm_add_mul_transpose_sub_le (W q * α_c q ω) (E_z q ω)
      (Z q ω * P₀ q ω - W q * α_c q ω)).trans_eq (by dsimp only [RP₀])
  have hRP_o : IsLittleOInProb μ l RP sr :=
    isLittleO_sqrt_of_sq (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) hD_o
  have hRQ_o : IsLittleOInProb μ l RQ sr := by
    simpa only [one_mul] using (isBigO_sqrt_one_of_isBigO_one hadd_cond).mul_isLittleOInProb hRP_o
  let Rall := fun q ω ↦ R₀ q ω + RP₀ q ω + RP q ω + RQ₀ q ω + RQ q ω
  have hRall_o : IsLittleOInProb μ l Rall sr :=
    (((hR₀_o.add hRP₀_o).add hRP_o).add hRQ₀_o).add hRQ_o
  have hbound_wp : WithProbTendstoOne μ l fun q ω ↦ ∀ k, k₀ ≤ k → k ≤ m q - s q →
      ‖ruvEstimate (hnc_le q) (U q ω) k (Y q ω) - W q * α q ω‖ ≤ Rall q ω := by
    refine hxic_pd.mono ?_
    filter_upwards [hms.eventually (eventually_ge_atTop k₀), hY, hβ_nc, hW_orth, hU]
      with q hk₀_ms hYq hβq hWq hUq ω hxic k hk₀k hk_ms
    have hRP0_nn : 0 ≤ RP₀ q ω := norm_nonneg _
    have hRP_nn : 0 ≤ RP q ω := Real.sqrt_nonneg _
    have hRQ0_nn : 0 ≤ RQ₀ q ω := norm_nonneg _
    have hRQ_nn : 0 ≤ RQ q ω := mul_nonneg (Real.sqrt_nonneg _) hRP_nn
    have hR0_nn : 0 ≤ R₀ q ω := norm_nonneg _
    rcases eq_or_lt_of_le hk₀k with rfl | hk_gt
    · change R₀ q ω ≤ Rall q ω; dsimp only [Rall]; linarith
    · have hk : k ≤ m q := le_trans hk_ms (Nat.sub_le _ _)
      have hk₀m : k₀ ≤ m q := le_trans hk₀k hk
      have hξ_sub : negControlSubmatrix (hnc_le q) (W q * α q ω + ε q ω) = ξ_c q ω := by
        ext i j; simp [ξ_c, α_c, ε_c, negControlSubmatrix_eq, Matrix.mul_apply]
      have hd_all : ∀ j : Fin (m q), j.1 < m q - s q → 0 < d q ω j :=
        pos_eigenvalues_of_repPerp_and_posDef_gram (hnc_le q) (hM q)
          (show Y q ω = onesCol (m q) * mu q + M q * X q * beta q + (W q * α q ω + ε q ω) by
            rw [hYq ω, add_assoc]) (hξ_sub ▸ hxic) (hUq ω)
      have hd_k : ∀ j : Fin k, 0 < d q ω ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := fun j ↦
        hd_all ⟨j.1, lt_of_lt_of_le j.2 hk⟩ (lt_of_lt_of_le j.2 hk_ms)
      let U_k := firstCols (U q ω) hk
      let U_0 := firstCols (U q ω) hk₀m
      let Λ := schurCols (Y_c q ω) (firstCols (U q ω) (hk₀k.trans hk))
        (extraCols (U q ω) (k₀ := k₀) hk)
      have hUk_ones : U_kᵀ * onesCol (m q) = 0 :=
        firstCols_transpose_mul_onesCol (hM q) (Y q ω) (hUq ω) hk hd_k
      have hUk_M : U_kᵀ * M q = 0 :=
        firstCols_transpose_mul_mapping (hM q) (Y q ω) (hUq ω) hk hd_k
      have hYc_eq : Y_c q ω = onesCol (m q) * negControlSubmatrix (hnc_le q) (mu q) + ξ_c q ω :=
        negControlSubmatrix_Y_eq' (hnc_le q) (hYq ω) hβq
      have hYd_eq : Y_d q ω = onesCol (m q) * nonControlSubmatrix (hnc_le q) (mu q) +
          M q * X q * nonControlSubmatrix (hnc_le q) (beta q) + ξ_d q ω :=
        nonControlSubmatrix_Y_eq' (hnc_le q) (hYq ω)
      have hGk_pd : (U_kᵀ * Y_c q ω * (Y_c q ω)ᵀ * U_k).PosDef :=
        posDef_gram_of_isOrthonormalCols hYc_eq hxic ((hUq ω).isOrthonormalCols_firstCols hk)
          hUk_ones
      obtain ⟨hQ₀₀, hSΛ⟩ := (posDef_gram_firstCols_iff hk₀k hk (Y_c q ω) (U q ω)).mp hGk_pd
      have hP0_eq : projMat ((Y_c q ω)ᵀ * firstCols (U q ω) (hk₀k.trans hk)) = P₀ q ω := by
        dsimp only [P₀]; rw [safeFirstCols_eq_of_le hk₀m]
      have hQ0_eq : crossProjMat (Y_c q ω) (Y_d q ω) (firstCols (U q ω) (hk₀k.trans hk)) =
          Q₀ q ω := by
        dsimp only [Q₀]; rw [safeFirstCols_eq_of_le hk₀m]
      obtain ⟨hP_decomp, hQ_decomp⟩ :=
        schur_proj_and_Q_decomp hk₀k (Y_d := Y_d q ω) hk (Y_c q ω) (U q ω) hQ₀₀ hSΛ
      rw [hP0_eq] at hP_decomp; rw [hQ0_eq] at hQ_decomp
      have hP_prop := projMat_symm_idempotent_norm_le_one (Z := (Y_c q ω)ᵀ * U_k) (by
        simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_assoc] using hGk_pd)
      have hP0_prop := projMat_symm_idempotent_norm_le_one (Z := (Y_c q ω)ᵀ * U_0) (by
        simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_assoc] using hQ₀₀)
      have hPL_prop := projMat_symm_idempotent_norm_le_one (Z := (Y_c q ω)ᵀ * Λ) (by
        simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_assoc] using hSΛ)
      obtain ⟨_, _, h0L, hL0⟩ := schur_orthogonality_and_complement (Y_c q ω)
        (firstCols (U q ω) (hk₀k.trans hk)) (extraCols (U q ω) (k₀ := k₀) hk) hQ₀₀
      rw [hP0_eq] at h0L hL0
      have hPL_sq : ‖Z q ω * projMat ((Y_c q ω)ᵀ * Λ)‖ ^ 2 ≤ ‖D q ω‖ :=
        l2_opNorm_sq_mul_projMat_Lambda_le (Z q ω) hP_prop.1 hP_prop.2.1
          (by simpa only [P₀, safeFirstCols_eq_of_le hk₀m] using hP0_prop.1) hPL_prop.1
          hP_decomp h0L hL0
      have hPL_le : ‖Z q ω * projMat ((Y_c q ω)ᵀ * Λ)‖ ≤ RP q ω :=
        (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt hPL_sq)
      have hQL_sq : ‖Z q ω * crossProjMat (Y_c q ω) (Y_d q ω) Λ‖ ^ 2 ≤
          Cadd q ω * ‖Z q ω * projMat ((Y_c q ω)ᵀ * Λ)‖ ^ 2 :=
        l2_opNorm_sq_mul_crossProjMat_le hk₀k hk (Z q ω) hUk_ones hUk_M hYc_eq hYd_eq hxic
      have hQL_le : ‖Z q ω * crossProjMat (Y_c q ω) (Y_d q ω) Λ‖ ≤ RQ q ω := by
        calc ‖Z q ω * crossProjMat (Y_c q ω) (Y_d q ω) Λ‖
            = Real.sqrt (‖Z q ω * crossProjMat (Y_c q ω) (Y_d q ω) Λ‖ ^ 2) :=
              (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (Cadd q ω * ‖Z q ω * projMat ((Y_c q ω)ᵀ * Λ)‖ ^ 2) :=
              Real.sqrt_le_sqrt hQL_sq
          _ = Real.sqrt (Cadd q ω) * ‖Z q ω * projMat ((Y_c q ω)ᵀ * Λ)‖ := by
              rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
          _ ≤ RQ q ω := mul_le_mul_of_nonneg_left hPL_le (Real.sqrt_nonneg _)
      have hnc_err : ‖negControlSubmatrix (hnc_le q)
          (ruvEstimate (hnc_le q) (U q ω) k (Y q ω) - W q * α q ω)‖ ≤ RP₀ q ω + RP q ω := by
        rw [negControlSubmatrix_sub_eq, ruvEstimate_eq_of_le hk,
          negControlSubmatrix_ruvWHat_mul_ruvAlphaHat, negControlSubmatrix_mul_eq]
        change ‖Z q ω * projMat ((Y_c q ω)ᵀ * U_k) - W q * α_c q ω‖ ≤ _
        rw [hP_decomp, Matrix.mul_add,
          show Z q ω * P₀ q ω + Z q ω * projMat ((Y_c q ω)ᵀ * Λ) - W q * α_c q ω =
            (Z q ω * P₀ q ω - W q * α_c q ω) + Z q ω * projMat ((Y_c q ω)ᵀ * Λ) by abel]
        exact (norm_add_le _ _).trans (add_le_add le_rfl hPL_le)
      have hnd_err : ‖nonControlSubmatrix (hnc_le q)
          (ruvEstimate (hnc_le q) (U q ω) k (Y q ω) - W q * α q ω)‖ ≤ RQ₀ q ω + RQ q ω := by
        rw [nonControlSubmatrix_sub_eq, ruvEstimate_eq_of_le hk,
          nonControlSubmatrix_ruvWHat_mul_ruvAlphaHat, nonControlSubmatrix_mul_eq]
        change ‖Z q ω * crossProjMat (Y_c q ω) (Y_d q ω) U_k - W q * α_d q ω‖ ≤ _
        rw [hQ_decomp, Matrix.mul_add,
          show Z q ω * Q₀ q ω + Z q ω * crossProjMat (Y_c q ω) (Y_d q ω) Λ - W q * α_d q ω =
            (Z q ω * Q₀ q ω - W q * α_d q ω) + Z q ω * crossProjMat (Y_c q ω) (Y_d q ω) Λ by abel]
        exact (norm_add_le _ _).trans (add_le_add le_rfl hQL_le)
      have htot := (l2_opNorm_le_negControl_add_nonControl (hnc_le q) _).trans
        (add_le_add hnc_err hnd_err)
      dsimp only [Rall]; linarith
  intro δ hδ
  have hc : 0 < Real.sqrt (hSigma.isHermitian.maxEigenvalue / 2) :=
    Real.sqrt_pos.mpr (half_pos (lt_of_lt_of_le hSigma.minEigenvalue_pos
      hSigma.isHermitian.minEigenvalue_le_maxEigenvalue))
  refine (hbound_wp.and ((hRall_o.withProbTendstoOne_le (mul_pos hδ hc)).and
    hWα_bounds.2)).mono ?_
  filter_upwards [hr_nn] with q hqr ω ⟨hbd, hR, hT⟩ k hk₀k hk_ms
  have hR_le : Rall q ω ≤ δ * Real.sqrt (hSigma.isHermitian.maxEigenvalue / 2) * sr q := by
    have hRall_nn : 0 ≤ Rall q ω := by
      dsimp only [Rall]
      exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (Real.sqrt_nonneg _)) (norm_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    simpa only [abs_of_nonneg hRall_nn,
      abs_of_nonneg (show 0 ≤ sr q from Real.sqrt_nonneg _)] using hR
  dsimp only [sr, r] at hR_le
  exact (hbd k hk₀k hk_ms).trans (hR_le.trans (by nlinarith))

end GeneralNoiseMain

section KnownKMain

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
  {X₀ : Ω₀ → ℝ} (hm_rate : Tendsto (fun q ↦ (m q : ℝ) /
    (lambdaMinWithin hk₀ (hM q) (W q) * (n q : ℝ))) l (𝓝 0))
  (hX₀_meas : AEStronglyMeasurable X₀ μ₀) (hX₀_mean : ∫ x, X₀ x ∂μ₀ = 0)
  (hX₀_int4 : Integrable (fun x ↦ (X₀ x) ^ 4) μ₀)
  (hε : ∀ᶠ q in l, IsIIDZeroMeanFourthMomentEntries (μ q) (ε q))
  (hε_id : ∀ᶠ q in l, ∀ i j, IdentDistrib (fun ω ↦ ε q ω i j) X₀ (μ q) μ₀)
  (hY : ∀ᶠ q in l, ∀ ω, Y q ω = onesCol (m q) * mu q + M q * X q * beta q + W q * α q ω + ε q ω)
  (hxic_pd : WithProbTendstoOne μ l fun q ω ↦
    ((W q * negControlSubmatrix (hnc_le q) (α q ω) + negControlSubmatrix (hnc_le q) (ε q ω)) *
     (W q * negControlSubmatrix (hnc_le q) (α q ω) +
       negControlSubmatrix (hnc_le q) (ε q ω))ᵀ).PosDef)
  (hadd_cond : IsBigOInProb μ l (fun q ω ↦
    let ξ_c := W q * negControlSubmatrix (hnc_le q) (α q ω) +
      negControlSubmatrix (hnc_le q) (ε q ω)
    let ξ_d := W q * nonControlSubmatrix (hnc_le q) (α q ω) +
      nonControlSubmatrix (hnc_le q) (ε q ω)
    ‖(CFC.sqrt (ξ_c * ξ_cᵀ))⁻¹ * (ξ_d * ξ_dᵀ) * (CFC.sqrt (ξ_c * ξ_cᵀ))⁻¹‖) (fun _ ↦ 1))
include hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc hU hm_rate
  hX₀_meas hX₀_mean hX₀_int4 hε hε_id hY hxic_pd hadd_cond

/-- **Uniform Theorem 3 (`aism.tex` Section 3.2 & Section 6, with `m / (λ_m n) → 0` and
`ξ_c ξ_cᵀ > 0`)**: under Conditions (I)–(IV), `m / (λ_m n) → 0`, `(17)`, and `ξ_c ξ_cᵀ > 0`
w.p. → 1, `ruvEstimate` approximates `W α` simultaneously for all `k₀ ≤ k ≤ m - s`. -/
theorem theorem3_uniform_ge_k0 [∀ q, IsProbabilityMeasure (μ q)] :
    ∀ δ : ℝ, 0 < δ → WithProbTendstoOne μ l fun q ω ↦ ∀ k, k₀ ≤ k → k ≤ m q - s q →
      ‖ruvEstimate (hnc_le q) (U q ω) k (Y q ω) - W q * α q ω‖ ≤ δ * ‖W q * α q ω‖ :=
  theorem3_uniform_ge_k0_general_noise hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2
    hSigma hα hβ_nc hU (opNorm_eps_isLittleOInProb_of_iid hk₀ hM hX₀_meas hX₀_mean hX₀_int4 hε
      hε_id hW_cond2 hn hm_rate) hY hxic_pd hadd_cond

/-- **Theorem 3 (arbitrary deterministic sequence `k₀ ≤ k_N ≤ m - s`)**: for any deterministic
sequence `k_N` eventually in `[k₀, m - s]`, `ruvEstimate` achieves `ApproxUnwantedVariation`. -/
theorem theorem3_seq_k [∀ q, IsProbabilityMeasure (μ q)] (k_N : ι → ℕ)
    (hk_N : ∀ᶠ q in l, k₀ ≤ k_N q ∧ k_N q ≤ m q - s q) :
    ApproxUnwantedVariation μ l
      (fun q ω ↦ ruvEstimate (hnc_le q) (U q ω) (k_N q) (Y q ω)) (fun q ω ↦ W q * α q ω) :=
  fun δ hδ ↦ (theorem3_uniform_ge_k0 hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma
    hα hβ_nc hU hm_rate hX₀_meas hX₀_mean hX₀_int4 hε hε_id hY hxic_pd hadd_cond δ hδ).mono
    (hk_N.mono fun _ hq _ hbd ↦ hbd _ hq.1 hq.2)

/-- **Theorem 3 (divergent deterministic sequence `k_N → ∞`, `k_N ≤ m - s`)**: matches the exact
sequence formulation in `aism.tex` Section 3.2. -/
theorem theorem3_tendsto_seq_k [∀ q, IsProbabilityMeasure (μ q)] (k_N : ι → ℕ)
    (hk_top : Tendsto k_N l atTop) (hk_le : ∀ᶠ q in l, k_N q ≤ m q - s q) :
    ApproxUnwantedVariation μ l
      (fun q ω ↦ ruvEstimate (hnc_le q) (U q ω) (k_N q) (Y q ω)) (fun q ω ↦ W q * α q ω) :=
  theorem3_seq_k hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc hU hm_rate
    hX₀_meas hX₀_mean hX₀_int4 hε hε_id hY hxic_pd hadd_cond k_N
    ((hk_top.eventually (eventually_ge_atTop k₀)).and hk_le)

/-- **Theorem 3 (fixed `k ≥ k₀`)**: for every fixed `k ≥ k₀`, `ruvEstimate` achieves
`ApproxUnwantedVariation`. -/
theorem theorem3_fixed_k [∀ q, IsProbabilityMeasure (μ q)] {k : ℕ} (hk : k₀ ≤ k) :
    ApproxUnwantedVariation μ l
      (fun q ω ↦ ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) (fun q ω ↦ W q * α q ω) :=
  theorem3_seq_k hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc hU hm_rate
    hX₀_meas hX₀_mean hX₀_int4 hε hε_id hY hxic_pd hadd_cond (fun _ ↦ k)
    ((hms.eventually (eventually_ge_atTop k)).mono fun _ hq ↦ ⟨hk, hq⟩)

/-- **Corollary 2 (`aism.tex` Section 3.2, `k = m - s`)**: under the conditions of Theorem 3,
RUV-III at the maximal dimension `k = m - s` achieves `ApproxUnwantedVariation`. -/
theorem corollary2_k_max [∀ q, IsProbabilityMeasure (μ q)] :
    ApproxUnwantedVariation μ l
      (fun q ω ↦ ruvEstimate (hnc_le q) (U q ω) (m q - s q) (Y q ω)) (fun q ω ↦ W q * α q ω) :=
  theorem3_seq_k hk₀ hnc_le hnc_pos hM hn hms hW_orth hW_cond1 hW_cond2 hSigma hα hβ_nc hU hm_rate
    hX₀_meas hX₀_mean hX₀_int4 hε hε_id hY hxic_pd hadd_cond (fun q ↦ m q - s q)
    ((hms.eventually (eventually_ge_atTop k₀)).mono fun _ hq ↦ ⟨hq, le_rfl⟩)

end KnownKMain

end MainTheorem3

end Papers.arxiv_2310_01918
