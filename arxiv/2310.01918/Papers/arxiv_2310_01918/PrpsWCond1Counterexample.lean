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

public import Papers.arxiv_2310_01918.PrpsWCond1Remainder

import all Papers.arxiv_2310_01918.Model
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# PRPS Counterexample: Necessity of Full-`W` Signal Ratio `λ_M(W) = O(λ_{m,r})` (`hW_cond1`)

Completes the stochastic PRPS counterexample (`wCe*`, `k₀ = 2`) from `PrpsWCond1Model.lean`,
`PrpsWCond1Tail.lean`, and `PrpsWCond1Remainder.lean`, proving that `λ_M(W) / λ_{m,r} → ∞` makes
`frobNormSq (est 2) < frobNormSq (est 1)` with positive probability `≥ (1/8) * (1/96)^16`
eventually, refuting `theorem5_prps_theorem2`, `theorem5_prps_theorem2_inf`,
`theorem5_prps_corollary1`, and `theorem5_prps_corollary1_ruvDimHat` without `hW_cond1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2310_01918

section Helpers
private lemma repProj_eq {m s : ℕ} (M : Matrix (Fin m) (Fin s) ℝ) :
    repProj M = M * (Mᵀ * M)⁻¹ * Mᵀ := rfl
private lemma repPerp_eq {m s : ℕ} (M : Matrix (Fin m) (Fin s) ℝ) :
    repPerp M = 1 - repProj M := rfl
private lemma negCtrl_eq {m n nc : ℕ} (hnc : nc ≤ n) (Y : Matrix (Fin m) (Fin n) ℝ) :
    negControlSubmatrix hnc Y =
      Matrix.of fun i j ↦ Y i ⟨j.1, lt_of_lt_of_le j.2 hnc⟩ := rfl
private lemma prpsStack_add' {m_pa m_rr s_nr n : ℕ}
    (A_a : Matrix (Fin m_pa) (Fin (m_rr + s_nr)) ℝ)
    (Z₁ Z₂ : Matrix (Fin (m_rr + s_nr)) (Fin n) ℝ) :
    prpsStack A_a (Z₁ + Z₂) = prpsStack A_a Z₁ + prpsStack A_a Z₂ := by
  have h1 : stackRows (A_a * Z₁ + A_a * Z₂) (Z₁ + Z₂) =
      stackRows (A_a * Z₁) Z₁ + stackRows (A_a * Z₂) Z₂ := by
    ext i j; obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective i <;> simp [stackRows_def]
  rw [prpsStack_def, prpsStack_def, prpsStack_def, Matrix.mul_add, h1]; ext i j; simp
private lemma prpsStack_mul' {m_pa m_rr s_nr q n : ℕ}
    (A_a : Matrix (Fin m_pa) (Fin (m_rr + s_nr)) ℝ)
    (Z₀ : Matrix (Fin (m_rr + s_nr)) (Fin q) ℝ) (B : Matrix (Fin q) (Fin n) ℝ) :
    prpsStack A_a (Z₀ * B) = prpsStack A_a Z₀ * B := by
  have hsm : stackRows (A_a * Z₀ * B) (Z₀ * B) = stackRows (A_a * Z₀) Z₀ * B := by
    ext i j; obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective i <;>
      simp [stackRows_def, Matrix.mul_apply]
  rw [prpsStack_def, prpsStack_def, ← Matrix.mul_assoc, hsm]; ext i j; simp [Matrix.mul_apply]
private lemma firstRows_add' {m₁ m₂ n : ℕ} (A B : Matrix (Fin (m₁ + m₂)) (Fin n) ℝ) :
    firstRows (A + B) = firstRows A + firstRows B := by ext i j; simp [firstRows_def]
private lemma firstRows_mul' {m₁ m₂ q n : ℕ} (A : Matrix (Fin (m₁ + m₂)) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin n) ℝ) : firstRows (A * B) = firstRows A * B := by
  ext i j; simp [firstRows_def, Matrix.mul_apply]
private lemma firstCols_apply {m k : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (hk : k ≤ m)
    (i : Fin m) (j : Fin k) : firstCols U hk i j = U i ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := rfl
end Helpers

/-! ### 1. Deterministic `k = 1` vs `k = 2` Leading Frobenius Gap on the Good Event -/

section DeterministicGap

private lemma abs_dot_mulVec_le_norm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {x y : Fin m → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) : |x ⬝ᵥ A *ᵥ y| ≤ ‖A‖ := by
  let x' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 x
  let y' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 y
  have hx1 : ‖x'‖ = 1 := by
    have hsq : ‖x'‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simpa [x', dotProduct, Real.norm_eq_abs, sq] using hx
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith only [norm_nonneg x'])
  have hy1 : ‖y'‖ = 1 := by
    have hsq : ‖y'‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simpa [y', dotProduct, Real.norm_eq_abs, sq] using hy
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith only [norm_nonneg y'])
  have hinner : x ⬝ᵥ A *ᵥ y = @inner ℝ _ _ (A.toEuclideanLin y') x' := by
    rw [PiLp.inner_apply]; simp [dotProduct, x', y']
  rw [hinner]
  refine (abs_real_inner_le_norm (A.toEuclideanLin y') x').trans ?_
  rw [hx1, mul_one, ← Matrix.spectralNorm_eq_l2OpNorm]
  exact (Matrix.norm_toEuclideanLin_le_spectralNorm A y').trans_eq (by rw [hy1, mul_one])

private def symm2x2 (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, b], ![b, a]]

private lemma rademacher_cross_gram_entries (q : ℕ) (ω : RademacherArraySpace)
    (hα : ∀ a j, (wCeAlpha q ω a j) ^ 2 = 1) :
    let α_c := negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω)
    (α_c * α_cᵀ = symm2x2 (16 * (q + 2 : ℝ) ^ 4) (4 * (q + 2 : ℝ) ^ 2 * wCeZc q ω)) ∧
    (wCeAlpha q ω * (wCeAlpha q ω)ᵀ =
      symm2x2 (32 * (q + 2 : ℝ) ^ 4) (4 * (q + 2 : ℝ) ^ 2 * (wCeZc q ω + wCeZd q ω))) := by
  have hdiag_c : ∀ a : Fin 2, (negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω) *
      (negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω))ᵀ) a a = 16 * (q + 2 : ℝ) ^ 4 :=
    fun a ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, negCtrl_eq, Matrix.of_apply, ← sq]
      simp_rw [hα a _]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      rw [wCeNc_def]; push_cast; ring
  have hdiag_all : ∀ a : Fin 2, (wCeAlpha q ω * (wCeAlpha q ω)ᵀ) a a = 32 * (q + 2 : ℝ) ^ 4 :=
    fun a ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
      simp_rw [hα a _]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      rw [wCeN_def, wCeNc_def, wCeNd_def]; push_cast; ring
  have hoff_c : (negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω) *
      (negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω))ᵀ) 0 1 =
      4 * (q + 2 : ℝ) ^ 2 * wCeZc q ω := by
    rw [wCeZc_def, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    simp [Matrix.mul_apply, negCtrl_eq, wCeProd_def, Function.swap]
  have hoff_all : (wCeAlpha q ω * (wCeAlpha q ω)ᵀ) 0 1 =
      4 * (q + 2 : ℝ) ^ 2 * (wCeZc q ω + wCeZd q ω) := by
    rw [mul_add, wCeZc_def, wCeZd_eq_sum_nonControl, ← mul_assoc, mul_inv_cancel₀ (by positivity),
      one_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    change ∑ j : Fin (wCeN q), wCeAlpha q ω 0 j * wCeAlpha q ω 1 j = _
    simp_rw [wCeAlpha_apply]
    have hsp := Fin.sum_univ_add (a := wCeNc q) (b := wCeNd q)
      (fun j ↦ ω (0, 0, j.1) * ω (0, 1, j.1))
    simpa only [Fin.val_zero, Fin.val_one, Fin.val_castAdd, Fin.val_natAdd, wCeProd_def] using hsp
  refine ⟨?_, ?_⟩
  · ext a b; fin_cases a <;> fin_cases b
    · simpa [symm2x2] using hdiag_c 0
    · simpa [symm2x2] using hoff_c
    · have hcomm : (negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω) *
          (negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω))ᵀ) 1 0 =
          (negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω) *
          (negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω))ᵀ) 0 1 := by
        simp [Matrix.mul_apply, mul_comm]
      simpa [symm2x2, hcomm] using hoff_c
    · simpa [symm2x2] using hdiag_c 1
  · ext a b; fin_cases a <;> fin_cases b
    · simpa [symm2x2] using hdiag_all 0
    · simpa [symm2x2] using hoff_all
    · have hcomm : (wCeAlpha q ω * (wCeAlpha q ω)ᵀ) 1 0 = (wCeAlpha q ω * (wCeAlpha q ω)ᵀ) 0 1 := by
        simp [Matrix.mul_apply, mul_comm]
      simpa [symm2x2, hcomm] using hoff_all
    · simpa [symm2x2] using hdiag_all 1

private lemma wCe_Sr_quad_bounds (M_ε Z_max : ℝ) (hMε : 0 < M_ε) (_hZmax : 0 ≤ Z_max)
    (q : ℕ) (ω : RademacherArraySpace)
    (U_r : Matrix (Fin (wCeMpa q + wCeMrr q)) (Fin (wCeMpa q + wCeMrr q)) ℝ)
    (d_r : Fin (wCeMpa q + wCeMrr q) → ℝ)
    (hZc : -2 ≤ wCeZc q ω ∧ wCeZc q ω ≤ 0)
    (hZd : 2 * Real.sqrt 3 ≤ wCeZd q ω ∧ wCeZd q ω ≤ Z_max)
    (hα_sq : ∀ a j, (wCeAlpha q ω a j) ^ 2 = 1)
    (hε : ‖firstRows (prpsStack (wCeAa q) (wCeEps0 q ω))‖ ≤ M_ε * (q + 2 : ℝ) ^ 2)
    (hU_r : IsRuvEigendecomp
      (repPerp (prpsMr (wCeMpr q) (wCeMrrMat q)) *
        firstRows (prpsStack (wCeAa q) (wCeY0 q ω)) *
        (firstRows (prpsStack (wCeAa q) (wCeY0 q ω)))ᵀ *
        repPerp (prpsMr (wCeMpr q) (wCeMrrMat q))) U_r d_r) :
    let Q : ℝ := q + 2
    let γ₀ := wCeV0 q ⬝ᵥ fun i ↦ U_r i 0
    let γ₁ := wCeV1 q ⬝ᵥ fun i ↦ U_r i 0
    let σ := 4 * Q ^ 2 * (wCeZc q ω + wCeZd q ω)
    γ₀ ^ 2 + γ₁ ^ 2 ≤ 1 ∧
      |σ| ≤ 4 * (2 + Z_max) * Q ^ 2 ∧
      128 * Q ^ 16 - (32 * M_ε + M_ε ^ 2) * Q ^ 10 ≤ d_r 0 ∧
      d_r 0 ≤ 128 * Q ^ 16 * γ₀ ^ 2 + 32 * Q ^ 16 * γ₁ ^ 2 +
        4 * σ * Q ^ 12 * γ₀ * γ₁ + (32 * M_ε + M_ε ^ 2) * Q ^ 10 ∧
      |(d_r 0 - 32 * Q ^ 16) * γ₁ - 2 * σ * Q ^ 12 * γ₀| ≤
        (32 * M_ε + M_ε ^ 2) * Q ^ 10 := by
  let Q : ℝ := q + 2
  have hQ_pos : 0 < Q := by dsimp [Q]; positivity
  have hQ_ge1 : (1 : ℝ) ≤ Q := by dsimp [Q]; linarith only [Nat.cast_nonneg (α := ℝ) q]
  let W_r := firstRows (wCeW q)
  let α := wCeAlpha q ω
  let ε_r := firstRows (prpsStack (wCeAa q) (wCeEps0 q ω))
  let M_r := prpsMr (wCeMpr q) (wCeMrrMat q)
  have hM_r : IsMappingMatrix M_r := isMappingMatrix_prpsMr
    (by rw [wCeMpr_def]; exact isMap_pairMap _) (by rw [wCeMrrMat_def]; exact isMap_pairMap _)
  let ε_rp := repPerp M_r * ε_r
  let S_r := repPerp M_r * firstRows (prpsStack (wCeAa q) (wCeY0 q ω)) *
    (firstRows (prpsStack (wCeAa q) (wCeY0 q ω)))ᵀ * repPerp M_r
  let E_S := W_r * α * ε_rpᵀ + ε_rp * (W_r * α)ᵀ + ε_rp * ε_rpᵀ
  have hPW_r : repPerp M_r * W_r = W_r := by
    rw [repPerp_eq, Matrix.sub_mul, Matrix.one_mul, repProj_eq, Matrix.mul_assoc, Matrix.mul_assoc,
      wCeMr_transpose_mul_Wr, Matrix.mul_zero, Matrix.mul_zero, sub_zero]
  have hPY_r : repPerp M_r * firstRows (prpsStack (wCeAa q) (wCeY0 q ω)) = W_r * α + ε_rp := by
    rw [wCeY0_def, prpsStack_add', prpsStack_mul', ← wCeW_def]
    dsimp only [W_r, α, ε_rp, ε_r]
    rw [firstRows_add', firstRows_mul', Matrix.mul_add, ← Matrix.mul_assoc, hPW_r]
  have hS_decomp : S_r = W_r * (α * αᵀ) * W_rᵀ + E_S := by
    have h1 : S_r = (repPerp M_r * firstRows (prpsStack (wCeAa q) (wCeY0 q ω))) *
        (repPerp M_r * firstRows (prpsStack (wCeAa q) (wCeY0 q ω)))ᵀ := by
      simp only [S_r, Matrix.transpose_mul, repPerp_transpose, Matrix.mul_assoc]
    rw [h1, hPY_r]
    simp only [E_S, Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc]
    abel
  have hWr_norm : ‖W_r‖ ≤ 2 * Q ^ 6 := by
    have hsq : ‖W_r‖ ^ 2 = (2 * Q ^ 6) ^ 2 := by
      rw [← lambdaMaxTotal_eq_sq_l2_opNorm Nat.two_pos, (wCe_eigs q).2.1, wCeLam_def]
      dsimp [Q]; ring
    nlinarith only [hsq, norm_nonneg W_r, pow_nonneg hQ_pos.le 6]
  have hα_norm : ‖α‖ ≤ 8 * Q ^ 2 := by
    have hf : frobNormSq α = (8 * Q ^ 2) ^ 2 := by
      rw [frobNormSq_eq_sum_sq]
      simp_rw [show ∀ a j, (α a j) ^ 2 = 1 from hα_sq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [wCeN_def, wCeNc_def, wCeNd_def]; dsimp only [Q]; push_cast; ring
    exact (l2_opNorm_le_sqrt_frobNormSq α).trans_eq (by rw [hf, Real.sqrt_sq (by positivity)])
  have hεp_norm : ‖ε_rp‖ ≤ M_ε * Q ^ 2 :=
    (l2_opNorm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (l2_opNorm_repPerp_le_one hM_r)).trans hε)
  have hES_norm : ‖E_S‖ ≤ (32 * M_ε + M_ε ^ 2) * Q ^ 10 := by
    have hWα : ‖W_r * α‖ ≤ 16 * Q ^ 8 :=
      (l2_opNorm_mul_le _ _).trans ((mul_le_mul hWr_norm hα_norm (norm_nonneg _)
        (by positivity)).trans_eq (by ring))
    have h1 : ‖W_r * α * ε_rpᵀ‖ ≤ 16 * M_ε * Q ^ 10 :=
      (l2_opNorm_mul_le _ _).trans (by
        rw [l2_opNorm_transpose]
        exact (mul_le_mul hWα hεp_norm (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have h2 : ‖ε_rp * (W_r * α)ᵀ‖ ≤ 16 * M_ε * Q ^ 10 :=
      (l2_opNorm_mul_le _ _).trans (by
        rw [l2_opNorm_transpose]
        exact (mul_le_mul hεp_norm hWα (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have h3 : ‖ε_rp * ε_rpᵀ‖ ≤ M_ε ^ 2 * Q ^ 10 := by
      rw [l2_opNorm_mul_transpose_self]
      have h4 : ‖ε_rp‖ ^ 2 ≤ M_ε ^ 2 * Q ^ 4 :=
        (pow_le_pow_left₀ (norm_nonneg _) hεp_norm 2).trans_eq (by ring)
      exact h4.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hQ_ge1 (by omega : 4 ≤ 10)) (sq_nonneg _))
    exact ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)).trans
      (le_of_eq (by ring))
  let v₀ := wCeV0 q; let v₁ := wCeV1 q
  let u₀ : Fin (wCeMpa q + wCeMrr q) → ℝ := fun i ↦ U_r i 0
  let γ₀ := v₀ ⬝ᵥ u₀; let γ₁ := v₁ ⬝ᵥ u₀
  obtain ⟨hv0, hv1, hv01⟩ := wCeV_orthonormal q
  have hu0 : u₀ ⬝ᵥ u₀ = 1 := by
    have h11 := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hU_r.1) 0) 0
    simpa [u₀, dotProduct, Matrix.mul_apply, Matrix.transpose_apply] using h11
  have hBessel : γ₀ ^ 2 + γ₁ ^ 2 ≤ 1 := by
    let w := u₀ - γ₀ • v₀ - γ₁ • v₁
    have hnn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
    have hww : w ⬝ᵥ w = 1 - γ₀ ^ 2 - γ₁ ^ 2 := by
      have hv0' : v₀ ⬝ᵥ v₀ = 1 := hv0
      have hv1' : v₁ ⬝ᵥ v₁ = 1 := hv1
      have hv01' : v₀ ⬝ᵥ v₁ = 0 := hv01
      have hcomm0 : u₀ ⬝ᵥ v₀ = γ₀ := dotProduct_comm _ _
      have hcomm1 : u₀ ⬝ᵥ v₁ = γ₁ := dotProduct_comm _ _
      have hcomm01 : v₁ ⬝ᵥ v₀ = 0 := (dotProduct_comm _ _).trans hv01
      simp only [w, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hu0, hv0', hv1', hv01', hcomm0, hcomm1, hcomm01]
      dsimp only [γ₀, γ₁]; ring
    linarith only [hnn, hww]
  have hSU : S_r * U_r = U_r * Matrix.diagonal d_r := by
    calc S_r * U_r = (U_r * Matrix.diagonal d_r * U_rᵀ) * U_r := by
          dsimp only [S_r]; rw [hU_r.2.2.2]
      _ = U_r * Matrix.diagonal d_r * (U_rᵀ * U_r) := Matrix.mul_assoc _ _ _
      _ = U_r * Matrix.diagonal d_r := by
          rw [Matrix.isOrthonormalCols_iff.mp hU_r.1, Matrix.mul_one]
  have hS_u0 : S_r *ᵥ u₀ = d_r 0 • u₀ := by
    ext i
    have h0 := congrFun (congrFun hSU i) 0
    rw [Matrix.mul_diagonal] at h0
    simpa [u₀, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using h0
  have hmax_v0 : v₀ ⬝ᵥ S_r *ᵥ v₀ ≤ d_r 0 := by
    let y := U_rᵀ *ᵥ v₀
    have hvU : v₀ ᵥ* U_r = y := by
      ext j; simp [y, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    have hy1 : y ⬝ᵥ y = 1 := by
      have h1 : y ⬝ᵥ y = v₀ ⬝ᵥ (U_r * U_rᵀ) *ᵥ v₀ := by
        calc y ⬝ᵥ y = (v₀ ᵥ* U_r) ⬝ᵥ (U_rᵀ *ᵥ v₀) := by rw [hvU]
          _ = v₀ ⬝ᵥ U_r *ᵥ (U_rᵀ *ᵥ v₀) := (Matrix.dotProduct_mulVec _ _ _).symm
          _ = v₀ ⬝ᵥ (U_r * U_rᵀ) *ᵥ v₀ := by rw [Matrix.mulVec_mulVec]
      rw [h1, hU_r.2.1, Matrix.one_mulVec, hv0]
    have hquad : v₀ ⬝ᵥ S_r *ᵥ v₀ = y ⬝ᵥ Matrix.diagonal d_r *ᵥ y := by
      dsimp only [S_r]; rw [hU_r.2.2.2]
      calc v₀ ⬝ᵥ (U_r * Matrix.diagonal d_r * U_rᵀ) *ᵥ v₀
          = v₀ ⬝ᵥ U_r *ᵥ (Matrix.diagonal d_r *ᵥ y) := by
            dsimp only [y]; simp only [← Matrix.mulVec_mulVec]
        _ = (v₀ ᵥ* U_r) ⬝ᵥ Matrix.diagonal d_r *ᵥ y := Matrix.dotProduct_mulVec _ _ _
        _ = y ⬝ᵥ Matrix.diagonal d_r *ᵥ y := by rw [hvU]
    rw [hquad]
    calc ∑ i, y i * (Matrix.diagonal d_r *ᵥ y) i
        = ∑ i, d_r i * (y i) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
          simp [Matrix.mulVec_diagonal]; ring
      _ ≤ ∑ i, d_r 0 * (y i) ^ 2 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (hU_r.2.2.1 (Fin.zero_le i)) (sq_nonneg _)
      _ = d_r 0 * (y ⬝ᵥ y) := by rw [← Finset.mul_sum]; simp [dotProduct, sq]
      _ = d_r 0 := by rw [hy1, mul_one]
  have hWrv0 : W_rᵀ *ᵥ v₀ = ![2 * Q ^ 6, 0] := by
    ext a; fin_cases a
    · change ∑ x, W_r x 0 * v₀ x = 2 * Q ^ 6
      simp only [W_r, firstRows_wCeW_col0, mul_assoc, ← Finset.mul_sum]
      change 2 * (Q ^ 6 * (wCeV0 q ⬝ᵥ v₀)) = 2 * Q ^ 6
      have hv0' : wCeV0 q ⬝ᵥ v₀ = 1 := hv0
      rw [hv0', mul_one]
    · change ∑ x, W_r x 1 * v₀ x = 0
      simp only [W_r, firstRows_wCeW_col1, mul_assoc, ← Finset.mul_sum]
      change Q ^ 6 * (wCeV1 q ⬝ᵥ v₀) = 0
      have hv10 : wCeV1 q ⬝ᵥ v₀ = 0 := (dotProduct_comm _ _).trans hv01
      rw [hv10, mul_zero]
  have hWrv1 : W_rᵀ *ᵥ v₁ = ![0, Q ^ 6] := by
    ext a; fin_cases a
    · change ∑ x, W_r x 0 * v₁ x = 0
      simp only [W_r, firstRows_wCeW_col0, mul_assoc, ← Finset.mul_sum]
      change 2 * (Q ^ 6 * (wCeV0 q ⬝ᵥ v₁)) = 0
      have hv01' : wCeV0 q ⬝ᵥ v₁ = 0 := hv01
      rw [hv01', mul_zero, mul_zero]
    · change ∑ x, W_r x 1 * v₁ x = Q ^ 6
      simp only [W_r, firstRows_wCeW_col1, mul_assoc, ← Finset.mul_sum]
      change Q ^ 6 * (wCeV1 q ⬝ᵥ v₁) = Q ^ 6
      have hv1' : wCeV1 q ⬝ᵥ v₁ = 1 := hv1
      rw [hv1', mul_one]
  have hWru0 : W_rᵀ *ᵥ u₀ = ![2 * Q ^ 6 * γ₀, Q ^ 6 * γ₁] := by
    ext a; fin_cases a
    · change ∑ x, W_r x 0 * u₀ x = 2 * Q ^ 6 * γ₀
      simp only [W_r, firstRows_wCeW_col0, mul_assoc, ← Finset.mul_sum]; rfl
    · change ∑ x, W_r x 1 * u₀ x = Q ^ 6 * γ₁
      simp only [W_r, firstRows_wCeW_col1, mul_assoc, ← Finset.mul_sum]; rfl
  have hαα := (rademacher_cross_gram_entries q ω hα_sq).2
  let σ : ℝ := 4 * Q ^ 2 * (wCeZc q ω + wCeZd q ω)
  have hZ_bd : |wCeZc q ω + wCeZd q ω| ≤ 2 + Z_max := by
    have hZd_nn : 0 ≤ wCeZd q ω := le_trans (by positivity) hZd.1
    exact (abs_add_le _ _).trans (add_le_add (abs_le.mpr ⟨hZc.1, by linarith only [hZc.2]⟩)
      (by rw [abs_of_nonneg hZd_nn]; exact hZd.2))
  have hσ_bd : |σ| ≤ 4 * (2 + Z_max) * Q ^ 2 := by
    dsimp [σ]; rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * Q ^ 2)]
    exact (mul_le_mul_of_nonneg_left hZ_bd (by positivity)).trans_eq (by ring)
  have hquad_main : ∀ x y : Fin (wCeMpa q + wCeMrr q) → ℝ,
      x ⬝ᵥ (W_r * (α * αᵀ) * W_rᵀ) *ᵥ y = (W_rᵀ *ᵥ x) ⬝ᵥ (α * αᵀ) *ᵥ (W_rᵀ *ᵥ y) := by
    intro x y
    have hxW : x ᵥ* W_r = W_rᵀ *ᵥ x := by
      ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    calc x ⬝ᵥ (W_r * (α * αᵀ) * W_rᵀ) *ᵥ y
        = x ⬝ᵥ W_r *ᵥ ((α * αᵀ) *ᵥ (W_rᵀ *ᵥ y)) := by simp only [← Matrix.mulVec_mulVec]
      _ = (x ᵥ* W_r) ⬝ᵥ (α * αᵀ) *ᵥ (W_rᵀ *ᵥ y) := Matrix.dotProduct_mulVec _ _ _
      _ = (W_rᵀ *ᵥ x) ⬝ᵥ (α * αᵀ) *ᵥ (W_rᵀ *ᵥ y) := by rw [hxW]
  have hv0_main : v₀ ⬝ᵥ (W_r * (α * αᵀ) * W_rᵀ) *ᵥ v₀ = 128 * Q ^ 16 := by
    rw [hquad_main, hWrv0]; dsimp only [α]; rw [hαα]
    simp [symm2x2, dotProduct, Matrix.mulVec, Q]; ring
  have hu0_main : u₀ ⬝ᵥ (W_r * (α * αᵀ) * W_rᵀ) *ᵥ u₀ =
      128 * Q ^ 16 * γ₀ ^ 2 + 32 * Q ^ 16 * γ₁ ^ 2 + 4 * σ * Q ^ 12 * γ₀ * γ₁ := by
    rw [hquad_main, hWru0]; dsimp only [α]; rw [hαα]
    simp only [symm2x2, Matrix.of_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, σ, Q]; ring
  have hv1u0_main : v₁ ⬝ᵥ (W_r * (α * αᵀ) * W_rᵀ) *ᵥ u₀ =
      2 * σ * Q ^ 12 * γ₀ + 32 * Q ^ 16 * γ₁ := by
    rw [hquad_main, hWrv1, hWru0]; dsimp only [α]; rw [hαα]
    simp only [symm2x2, Matrix.of_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, σ, Q]; ring
  have hEv0 : |v₀ ⬝ᵥ E_S *ᵥ v₀| ≤ (32 * M_ε + M_ε ^ 2) * Q ^ 10 :=
    (abs_dot_mulVec_le_norm E_S hv0 hv0).trans hES_norm
  have hEu0 : |u₀ ⬝ᵥ E_S *ᵥ u₀| ≤ (32 * M_ε + M_ε ^ 2) * Q ^ 10 :=
    (abs_dot_mulVec_le_norm E_S hu0 hu0).trans hES_norm
  have hEv1u0 : |v₁ ⬝ᵥ E_S *ᵥ u₀| ≤ (32 * M_ε + M_ε ^ 2) * Q ^ 10 :=
    (abs_dot_mulVec_le_norm E_S hv1 hu0).trans hES_norm
  have hd0_eq : d_r 0 = u₀ ⬝ᵥ S_r *ᵥ u₀ := by
    rw [hS_u0, dotProduct_smul, smul_eq_mul, hu0, mul_one]
  have hd0_lb : 128 * Q ^ 16 - (32 * M_ε + M_ε ^ 2) * Q ^ 10 ≤ d_r 0 := by
    have h1 : v₀ ⬝ᵥ S_r *ᵥ v₀ = 128 * Q ^ 16 + v₀ ⬝ᵥ E_S *ᵥ v₀ := by
      rw [hS_decomp, Matrix.add_mulVec, dotProduct_add, hv0_main]
    linarith only [hmax_v0, h1, (abs_le.mp hEv0).1]
  have hquad_ub : d_r 0 ≤ 128 * Q ^ 16 * γ₀ ^ 2 + 32 * Q ^ 16 * γ₁ ^ 2 +
      4 * σ * Q ^ 12 * γ₀ * γ₁ + (32 * M_ε + M_ε ^ 2) * Q ^ 10 := by
    have h1 : d_r 0 = 128 * Q ^ 16 * γ₀ ^ 2 + 32 * Q ^ 16 * γ₁ ^ 2 +
        4 * σ * Q ^ 12 * γ₀ * γ₁ + u₀ ⬝ᵥ E_S *ᵥ u₀ := by
      rw [hd0_eq, hS_decomp, Matrix.add_mulVec, dotProduct_add, hu0_main]
    linarith only [h1, (abs_le.mp hEu0).2]
  have heig1_sub : |(d_r 0 - 32 * Q ^ 16) * γ₁ - 2 * σ * Q ^ 12 * γ₀| ≤
      (32 * M_ε + M_ε ^ 2) * Q ^ 10 := by
    have h1 : v₁ ⬝ᵥ S_r *ᵥ u₀ = d_r 0 * γ₁ := by
      rw [hS_u0, dotProduct_smul, smul_eq_mul]
    have h2 : v₁ ⬝ᵥ S_r *ᵥ u₀ = 2 * σ * Q ^ 12 * γ₀ + 32 * Q ^ 16 * γ₁ + v₁ ⬝ᵥ E_S *ᵥ u₀ := by
      rw [hS_decomp, Matrix.add_mulVec, dotProduct_add, hv1u0_main]
    rw [show (d_r 0 - 32 * Q ^ 16) * γ₁ - 2 * σ * Q ^ 12 * γ₀ = v₁ ⬝ᵥ E_S *ᵥ u₀ by
      linarith only [h1, h2]]
    exact hEv1u0
  exact ⟨hBessel, hσ_bd, hd0_lb, hquad_ub, heig1_sub⟩

private lemma wCeQ_pos (q : ℕ) : 0 < (q + 2 : ℝ) := by positivity

private lemma wCeQ_ge1 (q : ℕ) : (1 : ℝ) ≤ (q + 2 : ℝ) := by
  linarith only [Nat.cast_nonneg (α := ℝ) q]

private lemma wCe_k1_gamma_bounds (M_ε Z_max : ℝ) (hMε : 0 < M_ε) (hZmax : 0 ≤ Z_max) :
    ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ (ω : RademacherArraySpace)
      (U_r : Matrix (Fin (wCeMpa q + wCeMrr q)) (Fin (wCeMpa q + wCeMrr q)) ℝ)
      (d_r : Fin (wCeMpa q + wCeMrr q) → ℝ),
      (-2 ≤ wCeZc q ω ∧ wCeZc q ω ≤ 0) →
      (2 * Real.sqrt 3 ≤ wCeZd q ω ∧ wCeZd q ω ≤ Z_max) →
      (∀ a j, (wCeAlpha q ω a j) ^ 2 = 1) →
      ‖firstRows (prpsStack (wCeAa q) (wCeEps0 q ω))‖ ≤ M_ε * (q + 2 : ℝ) ^ 2 →
      IsRuvEigendecomp
        (repPerp (prpsMr (wCeMpr q) (wCeMrrMat q)) *
          firstRows (prpsStack (wCeAa q) (wCeY0 q ω)) *
          (firstRows (prpsStack (wCeAa q) (wCeY0 q ω)))ᵀ *
          repPerp (prpsMr (wCeMpr q) (wCeMrrMat q))) U_r d_r →
      let C_1 : ℝ := (2 + Z_max) + (32 * M_ε + M_ε ^ 2) + 1
      let γ₀ := wCeV0 q ⬝ᵥ fun i ↦ U_r i 0
      let γ₁ := wCeV1 q ⬝ᵥ fun i ↦ U_r i 0
      1 / 2 < |γ₀| ∧ γ₀ ^ 2 ≤ 1 ∧ |γ₁| ≤ C_1 / (q + 2 : ℝ) ^ 2 := by
  let C_Z : ℝ := 2 + Z_max
  let C_S : ℝ := 32 * M_ε + M_ε ^ 2
  let C_1 : ℝ := C_Z + C_S + 1
  let C_0 : ℝ := C_Z * C_1 + C_S
  have hCZ_nn : 0 ≤ C_Z := by dsimp [C_Z]; linarith only [hZmax]
  have hCS_nn : 0 ≤ C_S := by dsimp [C_S]; positivity
  have hC1_ge1 : 1 ≤ C_1 := by dsimp [C_1]; linarith only [hCZ_nn, hCS_nn]
  have hC0_nn : 0 ≤ C_0 := by dsimp [C_0]; positivity
  let n0 := Nat.ceil (2 * C_0)
  have hq0_bd : 2 * C_0 ≤ (n0 + 2 : ℝ) ^ 4 := by
    have h1 : 2 * C_0 ≤ (n0 : ℝ) := Nat.le_ceil _
    have h2 : (1 : ℝ) ≤ (n0 : ℝ) + 2 := by
      have h0 : (0 : ℝ) ≤ (n0 : ℝ) := Nat.cast_nonneg _
      linarith only [h0]
    exact (by linarith only [h1] : 2 * C_0 ≤ (n0 : ℝ) + 2).trans (le_self_pow₀ h2 (by omega))
  refine ⟨n0, fun q hqq₀ ω U_r d_r hZc hZd hα_sq hε hU_r ↦ ?_⟩
  obtain ⟨hBessel, hσ_bd, hd0_lb, hquad_ub, _⟩ :=
    wCe_Sr_quad_bounds M_ε Z_max hMε hZmax q ω U_r d_r hZc hZd hα_sq hε hU_r
  dsimp only at hBessel hσ_bd hd0_lb hquad_ub ⊢
  let Q : ℝ := q + 2; have hQ_pos : 0 < Q := wCeQ_pos q; have hQ_ge1 : 1 ≤ Q := wCeQ_ge1 q
  let γ₀ := wCeV0 q ⬝ᵥ fun i ↦ U_r i 0
  let γ₁ := wCeV1 q ⬝ᵥ fun i ↦ U_r i 0
  let σ := 4 * Q ^ 2 * (wCeZc q ω + wCeZd q ω)
  have hquad_cmp : 128 * Q ^ 16 - C_S * Q ^ 10 ≤
      128 * Q ^ 16 * γ₀ ^ 2 + 32 * Q ^ 16 * γ₁ ^ 2 + 4 * σ * Q ^ 12 * γ₀ * γ₁ + C_S * Q ^ 10 :=
    hd0_lb.trans hquad_ub
  have hγ0_abs1 : |γ₀| ≤ 1 := by
    have hsq : |γ₀| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs, one_pow]; linarith only [hBessel, sq_nonneg γ₁]
    nlinarith only [hsq, abs_nonneg γ₀]
  have hcross_bd : 4 * σ * Q ^ 12 * γ₀ * γ₁ ≤ 16 * C_Z * Q ^ 14 * |γ₁| := by
    calc 4 * σ * Q ^ 12 * γ₀ * γ₁
        ≤ |4 * σ * Q ^ 12 * γ₀ * γ₁| := le_abs_self _
      _ = 4 * |σ| * Q ^ 12 * |γ₀| * |γ₁| := by
          simp only [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4),
            abs_of_nonneg (pow_nonneg hQ_pos.le 12)]
      _ ≤ 4 * (4 * C_Z * Q ^ 2) * Q ^ 12 * 1 * |γ₁| := by gcongr
      _ = 16 * C_Z * Q ^ 14 * |γ₁| := by ring
  have hQ10_2CS : 2 * C_S * Q ^ 10 ≤ 2 * C_S * Q ^ 12 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ_ge1 (by omega : 10 ≤ 12)) (by positivity)
  have hγ1_bd : |γ₁| ≤ C_1 / Q ^ 2 := by
    have h96 : 96 * Q ^ 16 * |γ₁| ^ 2 ≤ 16 * C_Z * Q ^ 14 * |γ₁| + 2 * C_S * Q ^ 10 := by
      rw [sq_abs]; nlinarith only [hBessel, hquad_cmp, hcross_bd, pow_nonneg hQ_pos.le 16]
    let x := Q ^ 2 * |γ₁|
    have hmul : Q ^ 12 * (96 * x ^ 2) ≤ Q ^ 12 * (16 * C_Z * x + 2 * C_S) := by
      calc Q ^ 12 * (96 * x ^ 2) = 96 * Q ^ 16 * |γ₁| ^ 2 := by dsimp [x]; ring
        _ ≤ 16 * C_Z * Q ^ 14 * |γ₁| + 2 * C_S * Q ^ 12 := by linarith only [h96, hQ10_2CS]
        _ = Q ^ 12 * (16 * C_Z * x + 2 * C_S) := by dsimp [x]; ring
    have hx_le : 96 * x ^ 2 ≤ 16 * C_Z * x + 2 * C_S :=
      le_of_mul_le_mul_left hmul (pow_pos hQ_pos 12)
    have hx_bd : x ≤ C_1 := by
      by_contra hlt; push Not at hlt
      have hx_pos : 0 < x := by linarith only [hC1_ge1, hlt]
      have h16 : 16 * C_Z * x + 2 * C_S < 96 * C_1 * x := by
        have hC1_eq : C_1 = C_Z + C_S + 1 := rfl
        nlinarith only [hlt, hC1_ge1, hCZ_nn, hCS_nn, hC1_eq]
      nlinarith only [hlt, hx_le, h16, hx_pos]
    exact (le_div_iff₀' (pow_pos hQ_pos 2)).mpr hx_bd
  have h1_g0 : 1 - γ₀ ^ 2 ≤ C_0 / Q ^ 4 := by
    have h96 : 96 * Q ^ 16 * (1 - γ₀ ^ 2) ≤ 16 * C_Z * Q ^ 14 * |γ₁| + 2 * C_S * Q ^ 10 := by
      nlinarith only [hBessel, hquad_cmp, hcross_bd, pow_nonneg hQ_pos.le 16]
    have hZ1 : 16 * C_Z * Q ^ 14 * |γ₁| ≤ 16 * C_Z * C_1 * Q ^ 12 := by
      calc 16 * C_Z * Q ^ 14 * |γ₁| ≤ 16 * C_Z * Q ^ 14 * (C_1 / Q ^ 2) := by gcongr
        _ = 16 * C_Z * C_1 * Q ^ 12 := by field_simp [hQ_pos.ne']
    have hmul : Q ^ 12 * ((1 - γ₀ ^ 2) * Q ^ 4) ≤ Q ^ 12 * C_0 := by
      have hC0_eq : C_0 = C_Z * C_1 + C_S := rfl
      have hQ12_nn : 0 ≤ Q ^ 12 := pow_nonneg hQ_pos.le 12
      have hnn1 : 0 ≤ C_Z * C_1 * Q ^ 12 := by positivity
      have hnn2 : 0 ≤ C_S * Q ^ 12 := by positivity
      have hpow : Q ^ 12 * ((1 - γ₀ ^ 2) * Q ^ 4) = Q ^ 16 * (1 - γ₀ ^ 2) := by ring
      rw [hpow]; linarith only [h96, hQ10_2CS, hZ1, hC0_eq, hnn1, hnn2]
    exact (le_div_iff₀ (pow_pos hQ_pos 4)).mpr (le_of_mul_le_mul_left hmul (pow_pos hQ_pos 12))
  have hQ_ge_q0 : (n0 + 2 : ℝ) ≤ Q := by
    dsimp only [Q]; exact_mod_cast Nat.add_le_add_right hqq₀ 2
  have hC0_le : C_0 / Q ^ 4 ≤ 1 / 2 := by
    have hq4 : 2 * C_0 ≤ Q ^ 4 := hq0_bd.trans (pow_le_pow_left₀ (by positivity) hQ_ge_q0 4)
    rw [div_le_div_iff₀ (pow_pos hQ_pos 4) (by norm_num)]; linarith only [hq4]
  have hγ0_abs : 1 / 2 < |γ₀| := by
    have hsq : (1 / 2 : ℝ) ^ 2 < |γ₀| ^ 2 := by rw [sq_abs]; linarith only [h1_g0, hC0_le]
    nlinarith only [hsq, abs_nonneg γ₀]
  exact ⟨hγ0_abs, by linarith only [hBessel, sq_nonneg γ₁], hγ1_bd⟩

private lemma wCe_k1_eigvec_asymptotic (M_ε Z_max : ℝ) (hMε : 0 < M_ε) (hZmax : 0 ≤ Z_max) :
    ∃ C_1 C_r : ℝ, 0 ≤ C_1 ∧ 0 ≤ C_r ∧
    ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ (ω : RademacherArraySpace)
      (U_r : Matrix (Fin (wCeMpa q + wCeMrr q)) (Fin (wCeMpa q + wCeMrr q)) ℝ)
      (d_r : Fin (wCeMpa q + wCeMrr q) → ℝ),
      (-2 ≤ wCeZc q ω ∧ wCeZc q ω ≤ 0) →
      (2 * Real.sqrt 3 ≤ wCeZd q ω ∧ wCeZd q ω ≤ Z_max) →
      (∀ a j, (wCeAlpha q ω a j) ^ 2 = 1) →
      ‖firstRows (prpsStack (wCeAa q) (wCeEps0 q ω))‖ ≤ M_ε * (q + 2 : ℝ) ^ 2 →
      IsRuvEigendecomp
        (repPerp (prpsMr (wCeMpr q) (wCeMrrMat q)) *
          firstRows (prpsStack (wCeAa q) (wCeY0 q ω)) *
          (firstRows (prpsStack (wCeAa q) (wCeY0 q ω)))ᵀ *
          repPerp (prpsMr (wCeMpr q) (wCeMrrMat q))) U_r d_r →
      let γ₀ := wCeV0 q ⬝ᵥ fun i ↦ U_r i 0
      let γ₁ := wCeV1 q ⬝ᵥ fun i ↦ U_r i 0
      let r := γ₁ / (2 * γ₀)
      let r₀ := (wCeZc q ω + wCeZd q ω) / (24 * (q + 2 : ℝ) ^ 2)
      1 / 2 < |γ₀| ∧ γ₀ ^ 2 ≤ 1 ∧ |γ₁| ≤ C_1 / (q + 2 : ℝ) ^ 2 ∧
        |r - r₀| ≤ C_r / (q + 2 : ℝ) ^ 6 := by
  let C_Z : ℝ := 2 + Z_max
  let C_S : ℝ := 32 * M_ε + M_ε ^ 2
  let C_1 : ℝ := C_Z + C_S + 1
  let C_r : ℝ := (16 * C_Z * C_1 + C_S) * C_1 + C_S
  have hCZ_nn : 0 ≤ C_Z := by dsimp [C_Z]; linarith only [hZmax]
  have hCS_nn : 0 ≤ C_S := by dsimp [C_S]; positivity
  have hC1_nn : 0 ≤ C_1 := by dsimp [C_1]; linarith only [hCZ_nn, hCS_nn]
  have hCr_nn : 0 ≤ C_r := by dsimp [C_r]; positivity
  obtain ⟨q₀, hq₀⟩ := wCe_k1_gamma_bounds M_ε Z_max hMε hZmax
  refine ⟨C_1, C_r, hC1_nn, hCr_nn, q₀, fun q hqq₀ ω U_r d_r hZc hZd hα_sq hε hU_r ↦ ?_⟩
  obtain ⟨hBessel, hσ_bd, hd0_lb, hquad_ub, heig1_sub⟩ :=
    wCe_Sr_quad_bounds M_ε Z_max hMε hZmax q ω U_r d_r hZc hZd hα_sq hε hU_r
  obtain ⟨hγ0_abs, hγ0_sq, hγ1_bd⟩ :=
    hq₀ q hqq₀ ω U_r d_r hZc hZd hα_sq hε hU_r
  dsimp only at hBessel hσ_bd hd0_lb hquad_ub heig1_sub hγ0_abs hγ0_sq hγ1_bd ⊢
  let Q : ℝ := q + 2; have hQ_pos : 0 < Q := wCeQ_pos q; have hQ_ge1 : 1 ≤ Q := wCeQ_ge1 q
  let γ₀ := wCeV0 q ⬝ᵥ fun i ↦ U_r i 0
  let γ₁ := wCeV1 q ⬝ᵥ fun i ↦ U_r i 0
  let σ := 4 * Q ^ 2 * (wCeZc q ω + wCeZd q ω)
  have hγ0_abs1 : |γ₀| ≤ 1 := by
    have hsq : |γ₀| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs, one_pow]; exact hγ0_sq
    nlinarith only [hsq, abs_nonneg γ₀]
  have hcross_bd : 4 * σ * Q ^ 12 * γ₀ * γ₁ ≤ 16 * C_Z * Q ^ 14 * |γ₁| := by
    calc 4 * σ * Q ^ 12 * γ₀ * γ₁
        ≤ |4 * σ * Q ^ 12 * γ₀ * γ₁| := le_abs_self _
      _ = 4 * |σ| * Q ^ 12 * |γ₀| * |γ₁| := by
          simp only [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4),
            abs_of_nonneg (pow_nonneg hQ_pos.le 12)]
      _ ≤ 4 * (4 * C_Z * Q ^ 2) * Q ^ 12 * 1 * |γ₁| := by gcongr
      _ = 16 * C_Z * Q ^ 14 * |γ₁| := by ring
  have hQ10_CS : C_S * Q ^ 10 ≤ C_S * Q ^ 12 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ_ge1 (by omega : 10 ≤ 12)) (by positivity)
  have hd0_ub : d_r 0 ≤ 128 * Q ^ 16 + (16 * C_Z * C_1 + C_S) * Q ^ 12 := by
    have hZ1 : 16 * C_Z * Q ^ 14 * |γ₁| ≤ 16 * C_Z * C_1 * Q ^ 12 := by
      calc 16 * C_Z * Q ^ 14 * |γ₁| ≤ 16 * C_Z * Q ^ 14 * (C_1 / Q ^ 2) := by gcongr
        _ = 16 * C_Z * C_1 * Q ^ 12 := by field_simp [hQ_pos.ne']
    have hmain_le : 128 * Q ^ 16 * γ₀ ^ 2 + 32 * Q ^ 16 * γ₁ ^ 2 ≤ 128 * Q ^ 16 := by
      nlinarith only [hBessel, pow_nonneg hQ_pos.le 16]
    have hQ12_nn : 0 ≤ Q ^ 12 := pow_nonneg hQ_pos.le 12
    nlinarith only [hquad_ub, hZ1, hQ10_CS, hmain_le, hcross_bd, hQ12_nn]
  have hδ_bd : |d_r 0 - 128 * Q ^ 16| ≤ (16 * C_Z * C_1 + C_S) * Q ^ 12 := by
    have hCZC1 : 0 ≤ 16 * C_Z * C_1 * Q ^ 12 := by positivity
    exact abs_le.mpr ⟨by linarith only [hd0_lb, hQ10_CS, hCZC1], by linarith only [hd0_ub]⟩
  have h96_eq : 96 * Q ^ 16 * γ₁ - 2 * σ * Q ^ 12 * γ₀ =
      -(d_r 0 - 128 * Q ^ 16) * γ₁ + ((d_r 0 - 32 * Q ^ 16) * γ₁ - 2 * σ * Q ^ 12 * γ₀) := by
    ring
  have hdiff_bd : |96 * Q ^ 16 * γ₁ - 2 * σ * Q ^ 12 * γ₀| ≤ C_r * Q ^ 10 := by
    rw [h96_eq]
    have hm : |-(d_r 0 - 128 * Q ^ 16) * γ₁| ≤
        ((16 * C_Z * C_1 + C_S) * Q ^ 12) * (C_1 / Q ^ 2) := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul hδ_bd hγ1_bd (abs_nonneg _) (by positivity)
    have hpow : ((16 * C_Z * C_1 + C_S) * Q ^ 12) * (C_1 / Q ^ 2) =
        (16 * C_Z * C_1 + C_S) * C_1 * Q ^ 10 := by
      field_simp [hQ_pos.ne']
    have h1 : |-(d_r 0 - 128 * Q ^ 16) * γ₁| ≤ (16 * C_Z * C_1 + C_S) * C_1 * Q ^ 10 :=
      hm.trans_eq hpow
    have hCr_eq : C_r * Q ^ 10 = (16 * C_Z * C_1 + C_S) * C_1 * Q ^ 10 + C_S * Q ^ 10 := by
      dsimp [C_r]; ring
    exact (abs_add_le _ _).trans (by linarith only [h1, heig1_sub, hCr_eq])
  have hγ0_ne : γ₀ ≠ 0 := by
    intro h; dsimp only [γ₀] at h; rw [h, abs_zero] at hγ0_abs; norm_num at hγ0_abs
  have hr_eq : γ₁ / (2 * γ₀) - (wCeZc q ω + wCeZd q ω) / (24 * Q ^ 2) =
      (96 * Q ^ 16 * γ₁ - 2 * σ * Q ^ 12 * γ₀) / (192 * Q ^ 16 * γ₀) := by
    dsimp [σ]; field_simp [hQ_pos.ne', hγ0_ne]; ring
  have hden : 96 * Q ^ 16 ≤ |192 * Q ^ 16 * γ₀| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 192 * Q ^ 16)]
    nlinarith only [hγ0_abs, pow_nonneg hQ_pos.le 16]
  have hr_bd : |γ₁ / (2 * γ₀) - (wCeZc q ω + wCeZd q ω) / (24 * Q ^ 2)| ≤ C_r / Q ^ 6 := by
    rw [hr_eq, abs_div]
    calc |96 * Q ^ 16 * γ₁ - 2 * σ * Q ^ 12 * γ₀| / |192 * Q ^ 16 * γ₀|
        ≤ (C_r * Q ^ 10) / (96 * Q ^ 16) :=
          div_le_div₀ (by positivity) hdiff_bd (by positivity) hden
      _ ≤ (C_r * Q ^ 10) / Q ^ 16 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hQ_pos 16)
            (by linarith only [pow_pos hQ_pos 16])
      _ = C_r / Q ^ 6 := by field_simp [hQ_pos.ne']
  exact ⟨hγ0_abs, hγ0_sq, hγ1_bd, hr_bd⟩

private def row1x2 (r : ℝ) : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, r]]

private lemma row1x2_mul_2x2 (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    row1x2 r * M * (row1x2 r)ᵀ =
      Matrix.of fun _ _ ↦ M 0 0 + r * (M 0 1 + M 1 0) + r ^ 2 * M 1 1 := by
  ext i j; fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply]
  simp [row1x2]; ring

private lemma row1x2_symm_diag_symm (r a b h₀ h₁ : ℝ) :
    row1x2 r * symm2x2 a b * Matrix.diagonal ![h₀, h₁] * symm2x2 a b * (row1x2 r)ᵀ =
      Matrix.of fun _ _ ↦ h₀ * (a + r * b) ^ 2 + h₁ * (b + r * a) ^ 2 := by
  ext i j; fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply]
  simp [row1x2, symm2x2]; ring

private lemma wCe_lead_k1_lower (q : ℕ) (ω : RademacherArraySpace)
    (U_r : Matrix (Fin (wCeMpa q + wCeMrr q)) (Fin (wCeMpa q + wCeMrr q)) ℝ)
    (hZc : -2 ≤ wCeZc q ω ∧ wCeZc q ω ≤ 0)
    (hα_sq : ∀ a j, (wCeAlpha q ω a j) ^ 2 = 1)
    (hγ0_ne : (wCeV0 q ⬝ᵥ fun i ↦ U_r i 0) ≠ 0)
    (hv_bd : |(wCeZc q ω + wCeZd q ω) / (8 * (q + 2 : ℝ) ^ 2)| ≤ 1 / 2) :
    let Q : ℝ := q + 2
    let γ₀ := wCeV0 q ⬝ᵥ fun i ↦ U_r i 0
    let γ₁ := wCeV1 q ⬝ᵥ fun i ↦ U_r i 0
    let r := γ₁ / (2 * γ₀)
    let u := wCeZc q ω / (4 * Q ^ 2)
    let v := (wCeZc q ω + wCeZd q ω) / (8 * Q ^ 2)
    let D := 1 + 2 * r * u + r ^ 2
    let h₀2 : ℝ := 4 * Q ^ 12 + 4 * Q ^ 33
    let B_r := (safeFirstCols U_r 1)ᵀ * firstRows (wCeW q)
    let A_c := negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω) *
      (negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω))ᵀ
    let lead₁ := wCeW q * A_c * B_rᵀ * (B_r * A_c * B_rᵀ)⁻¹ * B_r * wCeAlpha q ω
    h₀2 * ((32 * Q ^ 4 / D ^ 2) * ((1 + r * u) ^ 2 * (1 + 2 * r * v + r ^ 2))) ≤
        frobNormSq lead₁ ∧
      frobNormSq (wCeW q * wCeAlpha q ω) = h₀2 * (32 * Q ^ 4) + 32 * Q ^ 16 := by
  let Q : ℝ := q + 2; have hQ_pos : 0 < Q := wCeQ_pos q; have hQ_ge1 : 1 ≤ Q := wCeQ_ge1 q
  let γ₀ := wCeV0 q ⬝ᵥ fun i ↦ U_r i 0
  let γ₁ := wCeV1 q ⬝ᵥ fun i ↦ U_r i 0
  let r := γ₁ / (2 * γ₀)
  have hm1 : 1 ≤ wCeMpa q + wCeMrr q := by
    rw [wCeMpa_def, wCeSpr_def, wCeMrr_def, wCeSrr_def]; omega
  let W := wCeW q; let W_r := firstRows W
  let B_r := (safeFirstCols U_r 1)ᵀ * W_r
  let α_c := negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω)
  let A_c := α_c * α_cᵀ
  let b₀ : Matrix (Fin 1) (Fin 2) ℝ := row1x2 r
  let c : ℝ := 2 * Q ^ 6 * γ₀
  have hc_ne : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (pow_pos hQ_pos 6).ne') hγ0_ne
  have hb00 : b₀ 0 0 = 1 := rfl
  have hb01 : b₀ 0 1 = r := rfl
  have hB_eq : B_r = c • b₀ := by
    ext z a; fin_cases z; fin_cases a
    · dsimp only [B_r, W_r, W]; rw [safeFirstCols_eq_of_le hm1]
      calc ((firstCols U_r hm1)ᵀ * firstRows (wCeW q)) 0 0
          = ∑ j, (firstCols U_r hm1) j 0 * firstRows (wCeW q) j 0 := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply]
        _ = ∑ j, U_r j 0 * (2 * Q ^ 6 * wCeV0 q j) := Finset.sum_congr rfl fun j _ ↦ by
            rw [firstCols_apply _ hm1, firstRows_wCeW_col0]; rfl
        _ = 2 * Q ^ 6 * ∑ j, wCeV0 q j * U_r j 0 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (c • b₀) 0 0 := by
            rw [Matrix.smul_apply, smul_eq_mul, hb00]; dsimp only [c, γ₀, dotProduct]; ring
    · dsimp only [B_r, W_r, W]; rw [safeFirstCols_eq_of_le hm1]
      have hγ0' : γ₀ ≠ 0 := hγ0_ne
      calc ((firstCols U_r hm1)ᵀ * firstRows (wCeW q)) 0 1
          = ∑ j, (firstCols U_r hm1) j 0 * firstRows (wCeW q) j 1 := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply]
        _ = ∑ j, U_r j 0 * (Q ^ 6 * wCeV1 q j) := Finset.sum_congr rfl fun j _ ↦ by
            rw [firstCols_apply _ hm1, firstRows_wCeW_col1]; rfl
        _ = Q ^ 6 * γ₁ := by
            dsimp only [γ₁, dotProduct]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (2 * Q ^ 6 * γ₀) * (γ₁ / (2 * γ₀)) := by field_simp [hγ0']
        _ = (c • b₀) 0 1 := by rw [Matrix.smul_apply, smul_eq_mul, hb01]
  let u : ℝ := wCeZc q ω / (4 * Q ^ 2)
  let v : ℝ := (wCeZc q ω + wCeZd q ω) / (8 * Q ^ 2)
  let D : ℝ := 1 + 2 * r * u + r ^ 2
  have hu_bd : |u| ≤ 1 / 2 := by
    have hZ : |wCeZc q ω| ≤ 2 := abs_le.mpr ⟨hZc.1, by linarith only [hZc.2]⟩
    have hQ4 : (4 : ℝ) ≤ 4 * Q ^ 2 := by nlinarith only [hQ_ge1]
    dsimp only [u]; rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * Q ^ 2)]
    exact (div_le_div₀ (by positivity) hZ (by norm_num) hQ4).trans_eq (by norm_num)
  have hD_pos : 0 < D := by
    have hu2 : u ^ 2 ≤ 1 / 4 := (sq_abs u ▸ pow_le_pow_left₀ (abs_nonneg _) hu_bd 2).trans_eq
      (by norm_num)
    have hsq : (r + u) ^ 2 + (1 - u ^ 2) = D := by dsimp [D]; ring
    linarith only [hsq, hu2, sq_nonneg (r + u)]
  obtain ⟨hAc_mat, hαα_mat⟩ := rademacher_cross_gram_entries q ω hα_sq
  have hAc_val : b₀ * A_c * b₀ᵀ = Matrix.of fun _ _ ↦ 16 * Q ^ 4 * D := by
    dsimp only [A_c, α_c, b₀]; rw [hAc_mat, row1x2_mul_2x2]
    ext i j; simp [symm2x2, D, u, Q]; field_simp [hQ_pos.ne']; ring
  have hαα_val : b₀ * (wCeAlpha q ω * (wCeAlpha q ω)ᵀ) * b₀ᵀ =
      Matrix.of fun _ _ ↦ 32 * Q ^ 4 * (1 + 2 * r * v + r ^ 2) := by
    dsimp only [b₀]; rw [hαα_mat, row1x2_mul_2x2]
    ext i j; simp [symm2x2, v, Q]; field_simp [hQ_pos.ne']; ring
  let h₀2 : ℝ := 4 * Q ^ 12 + 4 * Q ^ 33
  let h₁2 : ℝ := Q ^ 12
  have hW_gram : Wᵀ * W = Matrix.diagonal ![h₀2, h₁2] := by
    dsimp only [W]; rw [wCeW_gram, wCeLam_def, wCeH_def]
    congr 1; ext i; fin_cases i
    · rw [wCeSnr_def]; dsimp only [h₀2, Q]; push_cast; ring
    · rfl
  have hnum_val : b₀ * A_c * (Wᵀ * W) * A_c * b₀ᵀ =
      Matrix.of fun _ _ ↦ (16 * Q ^ 4) ^ 2 * (h₀2 * (1 + r * u) ^ 2 + h₁2 * (u + r) ^ 2) := by
    dsimp only [A_c, α_c, b₀]; rw [hAc_mat, hW_gram, row1x2_symm_diag_symm]
    ext i j; simp [u, Q]; field_simp [hQ_pos.ne']; ring
  have hG_eq : B_r * A_c * B_rᵀ = (c ^ 2) • (b₀ * A_c * b₀ᵀ) := by
    rw [hB_eq, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, ← sq, Matrix.mul_assoc]
  have hG_inv : (B_r * A_c * B_rᵀ)⁻¹ = Matrix.of fun _ _ ↦ (c ^ 2 * (16 * Q ^ 4 * D))⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i; fin_cases j
    rw [hG_eq, hAc_val]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, ↓reduceIte, Fin.sum_univ_one]
    field_simp [hc_ne, hQ_pos.ne', hD_pos.ne']
  have hlead_eq : frobNormSq (W * A_c * B_rᵀ * (B_r * A_c * B_rᵀ)⁻¹ * B_r * wCeAlpha q ω) =
      ((16 * Q ^ 4) ^ 2 * (h₀2 * (1 + r * u) ^ 2 + h₁2 * (u + r) ^ 2) *
        (32 * Q ^ 4 * (1 + 2 * r * v + r ^ 2))) / (16 * Q ^ 4 * D) ^ 2 := by
    rw [frobNormSq_leadingTerm_eq_trace W (wCeAlpha q ω) α_c B_r]
    have hmid : (B_r * (α_c * α_cᵀ) * B_rᵀ)⁻¹ * B_r * (α_c * α_cᵀ) * Wᵀ * W * (α_c * α_cᵀ) *
          B_rᵀ * (B_r * (α_c * α_cᵀ) * B_rᵀ)⁻¹ * B_r * (wCeAlpha q ω * (wCeAlpha q ω)ᵀ) * B_rᵀ =
        (B_r * A_c * B_rᵀ)⁻¹ * (B_r * A_c * (Wᵀ * W) * A_c * B_rᵀ) *
          (B_r * A_c * B_rᵀ)⁻¹ * (B_r * (wCeAlpha q ω * (wCeAlpha q ω)ᵀ) * B_rᵀ) := by
      simp only [A_c, Matrix.mul_assoc]
    have hnum_B : B_r * A_c * (Wᵀ * W) * A_c * B_rᵀ =
        (c ^ 2) • (b₀ * A_c * (Wᵀ * W) * A_c * b₀ᵀ) := by
      rw [hB_eq, Matrix.transpose_smul]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
    have hα_B : B_r * (wCeAlpha q ω * (wCeAlpha q ω)ᵀ) * B_rᵀ =
        (c ^ 2) • (b₀ * (wCeAlpha q ω * (wCeAlpha q ω)ᵀ) * b₀ᵀ) := by
      rw [hB_eq, Matrix.transpose_smul]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
    rw [hmid, hG_inv, hnum_B, hnum_val, hα_B, hαα_val]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Fin.sum_univ_one]
    field_simp [hc_ne, hQ_pos.ne', hD_pos.ne']
  have hlead_ge : h₀2 * ((32 * Q ^ 4 / D ^ 2) * ((1 + r * u) ^ 2 * (1 + 2 * r * v + r ^ 2))) ≤
      frobNormSq (W * A_c * B_rᵀ * (B_r * A_c * B_rᵀ)⁻¹ * B_r * wCeAlpha q ω) := by
    rw [hlead_eq]
    have h0 : 0 ≤ h₁2 * (u + r) ^ 2 := mul_nonneg (by dsimp [h₁2]; positivity) (sq_nonneg _)
    have h1 : (16 * Q ^ 4) ^ 2 * (h₀2 * (1 + r * u) ^ 2) ≤
        (16 * Q ^ 4) ^ 2 * (h₀2 * (1 + r * u) ^ 2 + h₁2 * (u + r) ^ 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h0) (sq_nonneg _)
    have h2 : ((16 * Q ^ 4) ^ 2 * (h₀2 * (1 + r * u) ^ 2) *
          (32 * Q ^ 4 * (1 + 2 * r * v + r ^ 2))) / (16 * Q ^ 4 * D) ^ 2 =
        h₀2 * ((32 * Q ^ 4 / D ^ 2) * ((1 + r * u) ^ 2 * (1 + 2 * r * v + r ^ 2))) := by
      field_simp [hQ_pos.ne', hD_pos.ne']
    have hrv_nn : 0 ≤ 32 * Q ^ 4 * (1 + 2 * r * v + r ^ 2) := by
      have hv2 : v ^ 2 ≤ 1 / 4 := (sq_abs v ▸ pow_le_pow_left₀ (abs_nonneg _) hv_bd 2).trans_eq
        (by norm_num)
      have hv : 0 ≤ 1 + 2 * r * v + r ^ 2 := by nlinarith only [hv2, sq_nonneg (r + v)]
      exact mul_nonneg (by positivity) hv
    rw [← h2]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hrv_nn) (sq_nonneg _)
  have hWα_eq : frobNormSq (W * wCeAlpha q ω) = h₀2 * (32 * Q ^ 4) + 32 * Q ^ 16 := by
    rw [frobNormSq_def, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Wᵀ, hW_gram, Matrix.trace_mul_comm (wCeAlpha q ω)ᵀ,
      Matrix.mul_assoc (Matrix.diagonal ![h₀2, h₁2]), hαα_mat]
    simp [symm2x2, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    dsimp only [h₀2, h₁2, Q]; ring
  exact ⟨hlead_ge, hWα_eq⟩

private lemma wCe_ratio_lower_bound {Q r r₀ Zc Zd C_Z C_r : ℝ}
    (hQ_ge1 : 1 ≤ Q) (hCZ_ge2 : 2 ≤ C_Z) (hCr_nn : 0 ≤ C_r)
    (hZc : -2 ≤ Zc ∧ Zc ≤ 0) (hZd_lb : 2 * Real.sqrt 3 ≤ Zd)
    (hZ_sum : |Zc + Zd| ≤ C_Z) (hZ_diff : |Zd - Zc| ≤ C_Z)
    (hr0_eq : r₀ = (Zc + Zd) / (24 * Q ^ 2))
    (hr_bd : |r - r₀| ≤ C_r / Q ^ 6)
    (hQ4_D : 4 * ((C_Z + C_r) + 3 * (C_Z + C_r) ^ 2) ≤ Q ^ 4)
    (hQ2_err :
      let K_r := C_Z + C_r
      let K_D := K_r + 3 * K_r ^ 2
      9 * (32 * C_r * (2 * C_Z + 2 * K_r) + 64 * K_D * (2 * K_r * C_Z + K_r ^ 2) +
        64 * K_r ^ 2 * C_Z ^ 2 + 128 * K_r ^ 3 * C_Z) ≤ Q ^ 2) :
    let u := Zc / (4 * Q ^ 2)
    let v := (Zc + Zd) / (8 * Q ^ 2)
    let D := 1 + 2 * r * u + r ^ 2
    5 / 3 ≤ (32 * Q ^ 4 / D ^ 2) * ((1 + r * u) ^ 2 * (1 + 2 * r * v + r ^ 2)) - 32 * Q ^ 4 := by
  have hQ_pos : 0 < Q := by linarith only [hQ_ge1]
  have hCZ_nn : 0 ≤ C_Z := by linarith only [hCZ_ge2]
  let K_r : ℝ := C_Z + C_r
  let K_D : ℝ := K_r + 3 * K_r ^ 2
  let K_err : ℝ := 32 * C_r * (2 * C_Z + 2 * K_r) + 64 * K_D * (2 * K_r * C_Z + K_r ^ 2) +
    64 * K_r ^ 2 * C_Z ^ 2 + 128 * K_r ^ 3 * C_Z
  have hKr_ge2 : 2 ≤ K_r := by dsimp [K_r]; linarith only [hCZ_ge2, hCr_nn]
  have hKr_nn : 0 ≤ K_r := by linarith only [hKr_ge2]
  have hKD_nn : 0 ≤ K_D := by dsimp [K_D]; positivity
  have hKerr_nn : 0 ≤ K_err := by dsimp [K_err]; positivity
  let u : ℝ := Zc / (4 * Q ^ 2)
  let v : ℝ := (Zc + Zd) / (8 * Q ^ 2)
  let D : ℝ := 1 + 2 * r * u + r ^ 2
  have hr0_bd : |r₀| ≤ C_Z / Q ^ 2 := by
    rw [hr0_eq, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 24 * Q ^ 2)]
    exact div_le_div₀ (by positivity) hZ_sum (by positivity) (by nlinarith only [pow_pos hQ_pos 2])
  have hr_bd2 : |r| ≤ K_r / Q ^ 2 := by
    have hr6 : |r - r₀| ≤ C_r / Q ^ 2 :=
      hr_bd.trans (div_le_div_of_nonneg_left hCr_nn (pow_pos hQ_pos 2)
        (pow_le_pow_right₀ hQ_ge1 (by omega : 2 ≤ 6)))
    dsimp [K_r]
    calc |r| = |(r - r₀) + r₀| := by ring_nf
      _ ≤ |r - r₀| + |r₀| := abs_add_le _ _
      _ ≤ C_r / Q ^ 2 + C_Z / Q ^ 2 := add_le_add hr6 hr0_bd
      _ = (C_Z + C_r) / Q ^ 2 := by ring
  have hvu_bd : |v - u| ≤ C_Z / Q ^ 2 := by
    have hvu_eq : v - u = (Zd - Zc) / (8 * Q ^ 2) := by dsimp [v, u]; ring
    rw [hvu_eq, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * Q ^ 2)]
    exact div_le_div₀ (by positivity) hZ_diff (by positivity) (by nlinarith only [pow_pos hQ_pos 2])
  have hu_bd2 : |u| ≤ C_Z / Q ^ 2 := by
    have hZ2 : |Zc| ≤ C_Z := (abs_le.mpr ⟨hZc.1, by linarith only [hZc.2]⟩).trans hCZ_ge2
    dsimp only [u]; rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * Q ^ 2)]
    exact div_le_div₀ (by positivity) hZ2 (by positivity) (by nlinarith only [pow_pos hQ_pos 2])
  have hu_bd : |u| ≤ 1 / 2 := by
    have hZ : |Zc| ≤ 2 := abs_le.mpr ⟨hZc.1, by linarith only [hZc.2]⟩
    have hQ4 : (4 : ℝ) ≤ 4 * Q ^ 2 := by nlinarith only [hQ_ge1]
    dsimp only [u]; rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * Q ^ 2)]
    exact (div_le_div₀ (by positivity) hZ (by norm_num) hQ4).trans_eq (by norm_num)
  have hD_sub : |D - 1| ≤ K_D / Q ^ 4 := by
    have hEq : D - 1 = 2 * r * u + r ^ 2 := by dsimp [D]; ring
    rw [hEq]
    have h1 : |2 * r * u| ≤ 2 * (K_r / Q ^ 2) * (C_Z / Q ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; gcongr
    have h2 : |r ^ 2| ≤ (K_r / Q ^ 2) ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hr_bd2 2
    have hCZ : C_Z ≤ K_r := by dsimp [K_r]; linarith only [hCr_nn]
    refine (abs_add_le _ _).trans ?_
    calc |2 * r * u| + |r ^ 2|
        ≤ 2 * (K_r / Q ^ 2) * (C_Z / Q ^ 2) + (K_r / Q ^ 2) ^ 2 := add_le_add h1 h2
      _ ≤ 2 * (K_r / Q ^ 2) * (K_r / Q ^ 2) + (K_r / Q ^ 2) ^ 2 := by gcongr
      _ = (3 * K_r ^ 2) / Q ^ 4 := by ring
      _ ≤ K_D / Q ^ 4 := div_le_div_of_nonneg_right
          (by dsimp [K_D]; linarith only [hKr_nn]) (pow_nonneg hQ_pos.le 4)
  have hD_bounds : 3 / 4 ≤ D ∧ D ≤ 2 := by
    have h1 : K_D / Q ^ 4 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (pow_pos hQ_pos 4) (by norm_num)]; linarith only [hQ4_D]
    have h2 := abs_le.mp (hD_sub.trans h1)
    exact ⟨by linarith only [h2.1], by linarith only [h2.2]⟩
  have hD_pos : 0 < D := by linarith only [hD_bounds.1]
  have hmain_quad : 16 / 9 ≤ 32 * Q ^ 4 * (2 * r₀ * (v - u) - r₀ ^ 2) := by
    have hid : 32 * Q ^ 4 * (2 * r₀ * (v - u) - r₀ ^ 2) =
        (5 * Zd ^ 2 - 2 * Zc * Zd - 7 * Zc ^ 2) / 18 := by
      rw [hr0_eq]; dsimp [v, u]; field_simp [hQ_pos.ne']; ring
    rw [hid]
    have hZd2 : 12 ≤ Zd ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hZd_lb 2
      rw [mul_pow, Real.sq_sqrt (by norm_num)] at h
      linarith only [h]
    have hZc2 : Zc ^ 2 ≤ 4 := by nlinarith only [hZc.1, hZc.2]
    have hprod : 0 ≤ -(2 * Zc * Zd) :=
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by norm_num) hZc.2) (by linarith only [hZd_lb, Real.sqrt_nonneg 3]))
    linarith only [hZd2, hZc2, hprod]
  have hexpand : (32 * Q ^ 4 / D ^ 2) * ((1 + r * u) ^ 2 * (1 + 2 * r * v + r ^ 2)) -
      32 * Q ^ 4 =
      32 * Q ^ 4 * (2 * r₀ * (v - u) - r₀ ^ 2) +
      32 * Q ^ 4 * (r - r₀) * (2 * (v - u) - (r + r₀)) +
      32 * Q ^ 4 * ((1 - D) / D) * (2 * r * (v - u) - r ^ 2) +
      (32 * Q ^ 4 / D) * r ^ 2 * u ^ 2 -
      (64 * Q ^ 4 / D ^ 2) * r ^ 3 * (1 - u ^ 2) * (v - u) := by
    field_simp [hD_pos.ne']; dsimp only [D]; ring
  have he1 : |32 * Q ^ 4 * (r - r₀) * (2 * (v - u) - (r + r₀))| ≤
      32 * C_r * (2 * C_Z + 2 * K_r) / Q ^ 4 := by
    have h2 : |2 * (v - u) - (r + r₀)| ≤ (2 * C_Z + 2 * K_r) / Q ^ 2 := by
      have hCZ : C_Z ≤ K_r := by dsimp [K_r]; linarith only [hCr_nn]
      calc |2 * (v - u) - (r + r₀)| ≤ |2 * (v - u)| + |r + r₀| := abs_sub _ _
        _ ≤ 2 * |v - u| + (|r| + |r₀|) := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            exact add_le_add le_rfl (abs_add_le _ _)
        _ ≤ 2 * (C_Z / Q ^ 2) + (K_r / Q ^ 2 + C_Z / Q ^ 2) := by gcongr
        _ = (3 * C_Z + K_r) / Q ^ 2 := by ring
        _ ≤ (2 * C_Z + 2 * K_r) / Q ^ 2 :=
            div_le_div_of_nonneg_right (by linarith only [hCZ]) (sq_nonneg Q)
    calc |32 * Q ^ 4 * (r - r₀) * (2 * (v - u) - (r + r₀))|
        = 32 * Q ^ 4 * |r - r₀| * |2 * (v - u) - (r + r₀)| := by
          simp only [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 32 * Q ^ 4)]
      _ ≤ 32 * Q ^ 4 * (C_r / Q ^ 6) * ((2 * C_Z + 2 * K_r) / Q ^ 2) := by gcongr
      _ = 32 * C_r * (2 * C_Z + 2 * K_r) / Q ^ 4 := by field_simp [hQ_pos.ne']
  have he2 : |32 * Q ^ 4 * ((1 - D) / D) * (2 * r * (v - u) - r ^ 2)| ≤
      64 * K_D * (2 * K_r * C_Z + K_r ^ 2) / Q ^ 4 := by
    have hDinv : |(1 - D) / D| ≤ 2 * K_D / Q ^ 4 := by
      rw [abs_div, abs_sub_comm, abs_of_pos hD_pos]
      have hdiv : |D - 1| / D ≤ (K_D / Q ^ 4) / (3 / 4) :=
        div_le_div₀ (by positivity) hD_sub (by norm_num) hD_bounds.1
      have hnn : 0 ≤ K_D / Q ^ 4 := div_nonneg hKD_nn (pow_nonneg hQ_pos.le 4)
      have h43 : (K_D / Q ^ 4) / (3 / 4) ≤ 2 * (K_D / Q ^ 4) := by linarith only [hnn]
      exact (hdiv.trans h43).trans_eq (by ring)
    have hru : |2 * r * (v - u) - r ^ 2| ≤ (2 * K_r * C_Z + K_r ^ 2) / Q ^ 4 := by
      calc |2 * r * (v - u) - r ^ 2| ≤ 2 * |r| * |v - u| + |r| ^ 2 := by
            refine (abs_sub _ _).trans (add_le_add ?_ (by rw [abs_pow]))
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ 2 * (K_r / Q ^ 2) * (C_Z / Q ^ 2) + (K_r / Q ^ 2) ^ 2 := by gcongr
        _ = (2 * K_r * C_Z + K_r ^ 2) / Q ^ 4 := by ring
    calc |32 * Q ^ 4 * ((1 - D) / D) * (2 * r * (v - u) - r ^ 2)|
        = 32 * Q ^ 4 * |(1 - D) / D| * |2 * r * (v - u) - r ^ 2| := by
          simp only [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 32 * Q ^ 4)]
      _ ≤ 32 * Q ^ 4 * (2 * K_D / Q ^ 4) * ((2 * K_r * C_Z + K_r ^ 2) / Q ^ 4) := by gcongr
      _ = 64 * K_D * (2 * K_r * C_Z + K_r ^ 2) / Q ^ 4 := by field_simp [hQ_pos.ne']; ring
  have he3 : |(32 * Q ^ 4 / D) * r ^ 2 * u ^ 2| ≤ 64 * K_r ^ 2 * C_Z ^ 2 / Q ^ 4 := by
    have hD32 : 32 * Q ^ 4 / D ≤ 64 * Q ^ 4 := by
      calc 32 * Q ^ 4 / D ≤ 32 * Q ^ 4 / (3 / 4) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hD_bounds.1
        _ ≤ 64 * Q ^ 4 := by linarith only [pow_pos hQ_pos 4]
    have h32D : 0 ≤ 32 * Q ^ 4 / D := by positivity
    calc |(32 * Q ^ 4 / D) * r ^ 2 * u ^ 2|
        = (32 * Q ^ 4 / D) * |r| ^ 2 * |u| ^ 2 := by
          simp only [abs_mul, abs_pow, abs_of_nonneg h32D]
      _ ≤ (64 * Q ^ 4) * (K_r / Q ^ 2) ^ 2 * (C_Z / Q ^ 2) ^ 2 := by gcongr
      _ = 64 * K_r ^ 2 * C_Z ^ 2 / Q ^ 4 := by field_simp [hQ_pos.ne']
  have he4 : |(64 * Q ^ 4 / D ^ 2) * r ^ 3 * (1 - u ^ 2) * (v - u)| ≤
      128 * K_r ^ 3 * C_Z / Q ^ 4 := by
    have hD64 : 64 * Q ^ 4 / D ^ 2 ≤ 128 * Q ^ 4 := by
      have hDsq : (9 / 16 : ℝ) ≤ D ^ 2 := by nlinarith only [hD_bounds.1]
      calc 64 * Q ^ 4 / D ^ 2 ≤ 64 * Q ^ 4 / (9 / 16) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hDsq
        _ ≤ 128 * Q ^ 4 := by linarith only [pow_pos hQ_pos 4]
    have hu1 : |1 - u ^ 2| ≤ 1 := by
      have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
      have hu2_le : u ^ 2 ≤ 1 :=
        (sq_abs u ▸ pow_le_pow_left₀ (abs_nonneg _) hu_bd 2).trans (by norm_num)
      rw [abs_of_nonneg (by linarith only [hu2_le])]; linarith only [hu2]
    have h64D : 0 ≤ 64 * Q ^ 4 / D ^ 2 := by positivity
    calc |(64 * Q ^ 4 / D ^ 2) * r ^ 3 * (1 - u ^ 2) * (v - u)|
        = (64 * Q ^ 4 / D ^ 2) * |r| ^ 3 * |1 - u ^ 2| * |v - u| := by
          simp only [abs_mul, abs_pow, abs_of_nonneg h64D]
      _ ≤ (128 * Q ^ 4) * (K_r / Q ^ 2) ^ 3 * 1 * (C_Z / Q ^ 2) := by gcongr
      _ = 128 * K_r ^ 3 * C_Z / Q ^ 4 := by field_simp [hQ_pos.ne']
  have hQ2_4 : K_err / Q ^ 4 ≤ K_err / Q ^ 2 :=
    div_le_div_of_nonneg_left hKerr_nn (pow_pos hQ_pos 2)
      (pow_le_pow_right₀ hQ_ge1 (by omega : 2 ≤ 4))
  have hb1 := (abs_le.mp he1).1
  have hb2 := (abs_le.mp he2).1
  have hb3 := (abs_le.mp he3).1
  have hb4 := (abs_le.mp he4).2
  have hKerr_split : K_err / Q ^ 4 =
      32 * C_r * (2 * C_Z + 2 * K_r) / Q ^ 4 +
      64 * K_D * (2 * K_r * C_Z + K_r ^ 2) / Q ^ 4 +
      64 * K_r ^ 2 * C_Z ^ 2 / Q ^ 4 +
      128 * K_r ^ 3 * C_Z / Q ^ 4 := by dsimp [K_err]; ring
  have hKerr_le : K_err / Q ^ 2 ≤ 1 / 9 := by
    dsimp only at hQ2_err
    rw [div_le_div_iff₀ (pow_pos hQ_pos 2) (by norm_num)]
    linarith only [hQ2_err]
  dsimp only; rw [hexpand]
  linarith only [hmain_quad, hb1, hb2, hb3, hb4, hQ2_4, hKerr_split, hKerr_le]

/-- Deterministic `k = 1` vs `W α` squared-Frobenius gap on the bounded good event
`(-2 ≤ Z_c ≤ 0) ∧ (2√3 ≤ Z_d ≤ 3 * 96^8)`: `frobNormSq lead₁ - frobNormSq (W α) ≥ 3 (q + 2)^33`
for every large `q`. -/
theorem wCe_lead_k1_sub_W_alpha_ge (M_ε : ℝ) (hMε : 0 < M_ε) :
    ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ (ω : RademacherArraySpace)
      (U_r : Matrix (Fin (wCeMpa q + wCeMrr q)) (Fin (wCeMpa q + wCeMrr q)) ℝ)
      (d_r : Fin (wCeMpa q + wCeMrr q) → ℝ),
      (-2 ≤ wCeZc q ω ∧ wCeZc q ω ≤ 0) →
      (2 * Real.sqrt 3 ≤ wCeZd q ω ∧ wCeZd q ω ≤ 3 * (96 : ℝ) ^ 8) →
      (∀ a j, (wCeAlpha q ω a j) ^ 2 = 1) →
      ‖firstRows (prpsStack (wCeAa q) (wCeEps0 q ω))‖ ≤ M_ε * (q + 2 : ℝ) ^ 2 →
      IsRuvEigendecomp
        (repPerp (prpsMr (wCeMpr q) (wCeMrrMat q)) *
          firstRows (prpsStack (wCeAa q) (wCeY0 q ω)) *
          (firstRows (prpsStack (wCeAa q) (wCeY0 q ω)))ᵀ *
          repPerp (prpsMr (wCeMpr q) (wCeMrrMat q))) U_r d_r →
      let W := wCeW q
      let W_r := firstRows W
      let B_r := (safeFirstCols U_r 1)ᵀ * W_r
      let α_c := negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω)
      let A_c := α_c * α_cᵀ
      let G_r := B_r * A_c * B_rᵀ
      let lead₁ := W * A_c * B_rᵀ * G_r⁻¹ * B_r * wCeAlpha q ω
      3 * (q + 2 : ℝ) ^ 33 ≤ frobNormSq lead₁ - frobNormSq (W * wCeAlpha q ω) := by
  let Z_max : ℝ := 3 * (96 : ℝ) ^ 8
  have hZmax : 0 ≤ Z_max := by dsimp [Z_max]; positivity
  let C_Z : ℝ := 2 + Z_max
  have hCZ_ge2 : 2 ≤ C_Z := by dsimp [C_Z]; linarith only [hZmax]
  obtain ⟨_, C_r, _, hCr_nn, q₁, hq₁⟩ := wCe_k1_eigvec_asymptotic M_ε Z_max hMε hZmax
  let K_r : ℝ := C_Z + C_r
  let K_D : ℝ := K_r + 3 * K_r ^ 2
  let K_err : ℝ := 32 * C_r * (2 * C_Z + 2 * K_r) + 64 * K_D * (2 * K_r * C_Z + K_r ^ 2) +
    64 * K_r ^ 2 * C_Z ^ 2 + 128 * K_r ^ 3 * C_Z
  let B : ℝ := max (4 * K_D) (max (9 * K_err) (max C_Z 32))
  let nB := Nat.ceil B
  let q₀ := max q₁ nB
  have hq0_ge : ∀ x : ℝ, x ≤ B → ∀ p : ℕ, p ≠ 0 → x ≤ (q₀ + 2 : ℝ) ^ p := fun x hxB p hp ↦ by
    have hnB : B ≤ (nB : ℝ) := Nat.le_ceil B
    have hq_ge : (nB : ℝ) ≤ (q₀ + 2 : ℝ) := by
      have h1 : (nB : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast le_max_right q₁ nB
      linarith only [h1]
    have hq_ge1 : (1 : ℝ) ≤ (q₀ + 2 : ℝ) := by
      have h0 : (0 : ℝ) ≤ (q₀ : ℝ) := Nat.cast_nonneg _
      linarith only [h0]
    exact hxB.trans (hnB.trans (hq_ge.trans (le_self_pow₀ hq_ge1 hp)))
  have hq0_KD : 4 * K_D ≤ (q₀ + 2 : ℝ) ^ 4 :=
    hq0_ge (4 * K_D) (le_max_left _ _) 4 (by omega)
  have hq0_Kerr : 9 * K_err ≤ (q₀ + 2 : ℝ) ^ 2 :=
    hq0_ge (9 * K_err) ((le_max_left _ _).trans (le_max_right _ _)) 2 (by omega)
  have hq0_CZ : C_Z ≤ (q₀ + 2 : ℝ) ^ 2 :=
    hq0_ge C_Z ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) 2 (by omega)
  have hq0_32 : (32 : ℝ) ≤ (q₀ + 2 : ℝ) ^ 17 :=
    hq0_ge 32 ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) 17
      (by omega)
  refine ⟨q₀, fun q hqq₀ ω U_r d_r hZc hZd hα_sq hε hU_r ↦ ?_⟩
  dsimp only
  let Q : ℝ := q + 2
  have hQ_pos : 0 < Q := by dsimp [Q]; positivity
  have hQ_ge1 : (1 : ℝ) ≤ Q := by dsimp [Q]; linarith only [Nat.cast_nonneg (α := ℝ) q]
  have hQ_ge_q0 : (q₀ + 2 : ℝ) ≤ Q := by dsimp only [Q]; exact_mod_cast Nat.add_le_add_right hqq₀ 2
  obtain ⟨hγ0_abs, _, _, hr_bd⟩ := hq₁ q ((le_max_left q₁ nB).trans hqq₀) ω U_r d_r
    hZc hZd hα_sq hε hU_r
  have hγ0_ne : (wCeV0 q ⬝ᵥ fun i ↦ U_r i 0) ≠ 0 :=
    fun h ↦ by rw [h, abs_zero] at hγ0_abs; norm_num at hγ0_abs
  have hZd_nn : 0 ≤ wCeZd q ω := le_trans (by positivity) hZd.1
  have hZ_sum : |wCeZc q ω + wCeZd q ω| ≤ C_Z :=
    (abs_add_le _ _).trans (add_le_add (abs_le.mpr ⟨hZc.1, by linarith only [hZc.2]⟩)
      (by rw [abs_of_nonneg hZd_nn]; exact hZd.2))
  have hZ_diff : |wCeZd q ω - wCeZc q ω| ≤ C_Z :=
    ((abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg hZd_nn]; exact hZd.2)
      (abs_le.mpr ⟨hZc.1, by linarith only [hZc.2]⟩))).trans_eq (add_comm Z_max 2)
  have hv_bd : |(wCeZc q ω + wCeZd q ω) / (8 * Q ^ 2)| ≤ 1 / 2 := by
    have hCZ_Q2 : C_Z ≤ Q ^ 2 := hq0_CZ.trans (pow_le_pow_left₀ (by positivity) hQ_ge_q0 2)
    have hQ8 : 2 * C_Z ≤ 8 * Q ^ 2 := by linarith only [hCZ_Q2, hCZ_ge2]
    rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * Q ^ 2)]
    exact (div_le_div₀ (by positivity) hZ_sum (by positivity) hQ8).trans_eq (by ring)
  obtain ⟨hlead_ge, hWα_eq⟩ := wCe_lead_k1_lower q ω U_r hZc hα_sq hγ0_ne hv_bd
  have h53 := wCe_ratio_lower_bound hQ_ge1 hCZ_ge2 hCr_nn hZc hZd.1 hZ_sum hZ_diff rfl hr_bd
    (hq0_KD.trans (pow_le_pow_left₀ (by positivity) hQ_ge_q0 4))
    (hq0_Kerr.trans (pow_le_pow_left₀ (by positivity) hQ_ge_q0 2))
  dsimp only at hlead_ge hWα_eq h53
  let h₀2 : ℝ := 4 * Q ^ 12 + 4 * Q ^ 33
  have h32_le : 32 * Q ^ 16 ≤ Q ^ 33 := by
    have hq17 := hq0_32.trans (pow_le_pow_left₀ (by positivity) hQ_ge_q0 17)
    calc 32 * Q ^ 16 ≤ Q ^ 17 * Q ^ 16 := mul_le_mul_of_nonneg_right hq17 (by positivity)
      _ = Q ^ 33 := by ring
  have hgap_mul : (5 / 3 : ℝ) * h₀2 ≤
      h₀2 * ((32 * Q ^ 4 / (1 + 2 * ((wCeV1 q ⬝ᵥ fun i ↦ U_r i 0) /
          (2 * (wCeV0 q ⬝ᵥ fun i ↦ U_r i 0))) * (wCeZc q ω / (4 * Q ^ 2)) +
          ((wCeV1 q ⬝ᵥ fun i ↦ U_r i 0) / (2 * (wCeV0 q ⬝ᵥ fun i ↦ U_r i 0))) ^ 2) ^ 2) *
        ((1 + ((wCeV1 q ⬝ᵥ fun i ↦ U_r i 0) / (2 * (wCeV0 q ⬝ᵥ fun i ↦ U_r i 0))) *
            (wCeZc q ω / (4 * Q ^ 2))) ^ 2 *
          (1 + 2 * ((wCeV1 q ⬝ᵥ fun i ↦ U_r i 0) / (2 * (wCeV0 q ⬝ᵥ fun i ↦ U_r i 0))) *
            ((wCeZc q ω + wCeZd q ω) / (8 * Q ^ 2)) +
            ((wCeV1 q ⬝ᵥ fun i ↦ U_r i 0) / (2 * (wCeV0 q ⬝ᵥ fun i ↦ U_r i 0))) ^ 2))) -
      h₀2 * (32 * Q ^ 4) := by
    have hmul := mul_le_mul_of_nonneg_left h53 (by dsimp [h₀2]; positivity : (0 : ℝ) ≤ h₀2)
    linarith only [hmul]
  have hh02 : 4 * Q ^ 33 ≤ h₀2 := by dsimp [h₀2]; linarith only [pow_nonneg hQ_pos.le 12]
  have hQ33_eq : (q + 2 : ℝ) ^ 33 = Q ^ 33 := rfl
  have hQ33_nn : 0 ≤ Q ^ 33 := pow_nonneg hQ_pos.le 33
  dsimp only [h₀2] at hgap_mul hh02
  linarith only [hlead_ge, hWα_eq, h32_le, hgap_mul, hh02, hQ33_eq, hQ33_nn]

end DeterministicGap

/-! ### 2. Positive-Probability Breakdown and Refutation of Theorem 5 Without `hW_cond1` -/

section ProbabilisticRefutations

/-- Without full-`W` `hW_cond1`, `frobNormSq (est 2) < frobNormSq (est 1)` holds with probability
at least `(1/8) * (1/96)^16` eventually as `q → ∞`. -/
theorem wCe_prob_frob_est2_lt_est1_eventually
    (U_r : ∀ q, RademacherArraySpace →
      Matrix (Fin (wCeMpa q + wCeMrr q)) (Fin (wCeMpa q + wCeMrr q)) ℝ)
    (d_r : ∀ q, RademacherArraySpace → Fin (wCeMpa q + wCeMrr q) → ℝ)
    (hU_r : ∀ q ω, IsRuvEigendecomp
      (repPerp (prpsMr (wCeMpr q) (wCeMrrMat q)) *
        firstRows (prpsStack (wCeAa q) (wCeY0 q ω)) *
        (firstRows (prpsStack (wCeAa q) (wCeY0 q ω)))ᵀ *
        repPerp (prpsMr (wCeMpr q) (wCeMrrMat q)))
      (U_r q ω) (d_r q ω)) :
    let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (wCeSnr q)) (Fin (wCeSnr q)) ℝ)
    let Y := fun q ω ↦ prpsStack (wCeAa q) (wCeY0 q ω)
    ∀ᶠ q in atTop, (1 / 8 : ℝ) * (1 / 96 : ℝ) ^ 16 ≤
      rademacherArrayMeasure.real {ω |
        frobNormSq (ruvEstimate (wCeNc_le_N q) (U q ω) 2 (Y q ω)) <
        frobNormSq (ruvEstimate (wCeNc_le_N q) (U q ω) 1 (Y q ω))} := by
  dsimp only
  let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (wCeSnr q)) (Fin (wCeSnr q)) ℝ)
  let Y := fun q ω ↦ prpsStack (wCeAa q) (wCeY0 q ω)
  let W := wCeW
  let W_r := fun q ↦ firstRows (W q)
  let α_c := fun q ω ↦ negControlSubmatrix (wCeNc_le_N q) (wCeAlpha q ω)
  let A_c := fun q ω ↦ α_c q ω * (α_c q ω)ᵀ
  let B_r := fun (k : ℕ) q ω ↦ (safeFirstCols (U_r q ω) k)ᵀ * W_r q
  let G_r := fun (k : ℕ) q ω ↦ B_r k q ω * A_c q ω * (B_r k q ω)ᵀ
  let lead := fun (k : ℕ) q ω ↦ W q * A_c q ω * (B_r k q ω)ᵀ * (G_r k q ω)⁻¹ * B_r k q ω *
    wCeAlpha q ω
  let p₀ : ℝ := (1 / 96 : ℝ) ^ 16
  have hp₀ : 0 < p₀ := by dsimp [p₀]; positivity
  obtain ⟨M_ε, hMε_pos, hε_tail⟩ := (isBigOInProb_def _ _ _ _).mp wCe_eps_isBigO.2
    ((1 / 16 : ℝ) * p₀) (by positivity)
  obtain ⟨q₀, hq₀⟩ := wCe_lead_k1_sub_W_alpha_ge M_ε hMε_pos
  have hlead2_wp : WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ lead 2 q ω = W q * wCeAlpha q ω) := by
    refine (wCe_prps_bounds (k := 2) (by omega) le_rfl U_r d_r hU_r).1.mono
      (Eventually.of_forall fun q ω ⟨_, _, hBSB, hG⟩ ↦ ?_)
    have hdet : IsUnit ((B_r 2 q ω) * A_c q ω * (B_r 2 q ω)ᵀ).det :=
      isUnit_iff_ne_zero.mpr hG.det_pos.ne'
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, IsUnit.mul_iff, IsUnit.mul_iff]
      at hdet
    exact leadingTerm_eq_W_mul_alpha (W q) (wCeAlpha q ω) hdet.1.1 hdet.1.2
  have hlead2_tail := ((withProbTendstoOne_def _ _ _).mp hlead2_wp).eventually
    (gt_mem_nhds (show (0 : ℝ) < (1 / 64 : ℝ) * p₀ by positivity))
  have hrem1_o := wCe_frobNormSq_est_sub_lead_isLittleO (k := 1) le_rfl (by omega) U_r d_r hU_r
  have hrem1_tail := ((isLittleOInProb_def _ _ _ _).mp hrem1_o 1 zero_lt_one).eventually
    (gt_mem_nhds (show (0 : ℝ) < (1 / 64 : ℝ) * p₀ by positivity))
  have hrem2_o := wCe_frobNormSq_est_sub_lead_isLittleO (k := 2) (by omega) le_rfl U_r d_r hU_r
  have hrem2_tail := ((isLittleOInProb_def _ _ _ _).mp hrem2_o 1 zero_lt_one).eventually
    (gt_mem_nhds (show (0 : ℝ) < (1 / 64 : ℝ) * p₀ by positivity))
  filter_upwards [eventually_ge_atTop q₀, hε_tail, hlead2_tail, hrem1_tail, hrem2_tail]
    with q hqq₀ hε_bd hlead2_bd hrem1_bd hrem2_bd
  have hα_ae : ∀ᵐ ω ∂rademacherArrayMeasure, ∀ a j, (wCeAlpha q ω a j) ^ 2 = 1 :=
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦ by
      simpa only [wCeAlpha_def] using ae_sq_rademacherMatrixSlice_eq_one 0 2 (wCeN q) a j
  have hα_null : rademacherArrayMeasure.real
      {ω | ¬ ∀ (a : Fin 2) (j : Fin (wCeN q)), (wCeAlpha q ω a j) ^ 2 = 1} = 0 := by
    simp only [Measure.real, ae_iff.mp hα_ae, ENNReal.toReal_zero]
  let goodZ := {ω | (-2 ≤ wCeZc q ω ∧ wCeZc q ω ≤ 0) ∧
    (2 * Real.sqrt 3 ≤ wCeZd q ω ∧ wCeZd q ω ≤ 3 * (96 : ℝ) ^ 8)}
  let bad1 := {ω | M_ε * (q + 2 : ℝ) ^ 2 < ‖firstRows (prpsStack (wCeAa q) (wCeEps0 q ω))‖}
  let bad2 := {ω | ¬ ∀ (a : Fin 2) (j : Fin (wCeN q)), (wCeAlpha q ω a j) ^ 2 = 1}
  let bad3 := {ω | lead 2 q ω ≠ W q * wCeAlpha q ω}
  let bad4 := {ω | (q + 2 : ℝ) ^ 33 < |frobNormSq (ruvEstimate (wCeNc_le_N q) (U q ω) 1
    (Y q ω)) - frobNormSq (lead 1 q ω)|}
  let bad5 := {ω | (q + 2 : ℝ) ^ 33 < |frobNormSq (ruvEstimate (wCeNc_le_N q) (U q ω) 2
    (Y q ω)) - frobNormSq (lead 2 q ω)|}
  let target := {ω | frobNormSq (ruvEstimate (wCeNc_le_N q) (U q ω) 2 (Y q ω)) <
    frobNormSq (ruvEstimate (wCeNc_le_N q) (U q ω) 1 (Y q ω))}
  have hsub : goodZ ⊆ target ∪ bad1 ∪ bad2 ∪ bad3 ∪ bad4 ∪ bad5 := by
    intro ω hG
    by_cases h1 : ω ∈ bad1
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1))))
    · by_cases h2 : ω ∈ bad2
      · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
      · by_cases h3 : ω ∈ bad3
        · exact Or.inl (Or.inl (Or.inr h3))
        · by_cases h4 : ω ∈ bad4
          · exact Or.inl (Or.inr h4)
          · by_cases h5 : ω ∈ bad5
            · exact Or.inr h5
            · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ?_))))
              simp only [bad1, bad2, bad3, bad4, bad5, target, mem_ofPred_eq, not_lt, not_not,
                ne_eq] at h1 h2 h3 h4 h5 ⊢
              have hgap := hq₀ q hqq₀ ω (U_r q ω) (d_r q ω) hG.1 hG.2 h2 h1 (hU_r q ω)
              dsimp only [lead, G_r, B_r, A_c, α_c, W_r, W] at h3 h4 h5 hgap ⊢
              rw [h3] at h5
              have hQ33 : (0 : ℝ) < (q + 2 : ℝ) ^ 33 := by positivity
              linarith only [hgap, (abs_le.mp h4).1, (abs_le.mp h5).2, hQ33]
  have hQ2_nn : (0 : ℝ) ≤ (q + 2 : ℝ) ^ 2 := by positivity
  have hQ33_nn : (0 : ℝ) ≤ (q + 2 : ℝ) ^ 33 := by positivity
  have h1_le : rademacherArrayMeasure.real bad1 ≤ (1 / 16 : ℝ) * p₀ := by
    refine le_trans (measureReal_mono fun ω hω ↦ ?_) hε_bd
    dsimp only [bad1] at hω
    change M_ε * |(q + 2 : ℝ) ^ 2| < |‖firstRows (prpsStack (wCeAa q) (wCeEps0 q ω))‖|
    rwa [abs_of_nonneg hQ2_nn, abs_of_nonneg (norm_nonneg _)]
  have h2_eq : rademacherArrayMeasure.real bad2 = 0 := hα_null
  have h4_le : rademacherArrayMeasure.real bad4 ≤ (1 / 64 : ℝ) * p₀ := by
    refine le_of_lt (lt_of_le_of_lt (measureReal_mono fun ω hω ↦ ?_) hrem1_bd)
    dsimp only [bad4, U, Y, lead, G_r, B_r, A_c, α_c, W_r, W] at hω
    change 1 * |(q + 2 : ℝ) ^ 33| < |(|frobNormSq _ - frobNormSq _|)|
    rwa [one_mul, abs_of_nonneg hQ33_nn, abs_abs]
  have h5_le : rademacherArrayMeasure.real bad5 ≤ (1 / 64 : ℝ) * p₀ := by
    refine le_of_lt (lt_of_le_of_lt (measureReal_mono fun ω hω ↦ ?_) hrem2_bd)
    dsimp only [bad5, U, Y, lead, G_r, B_r, A_c, α_c, W_r, W] at hω
    change 1 * |(q + 2 : ℝ) ^ 33| < |(|frobNormSq _ - frobNormSq _|)|
    rwa [one_mul, abs_of_nonneg hQ33_nn, abs_abs]
  have h3_le : rademacherArrayMeasure.real bad3 ≤ (1 / 64 : ℝ) * p₀ :=
    le_trans (measureReal_mono fun _ hω ↦ hω) hlead2_bd.le
  have hgood' : (1 / 4 : ℝ) * p₀ ≤ rademacherArrayMeasure.real goodZ := wCe_good_event_tail_ge q
  have hunion : rademacherArrayMeasure.real goodZ ≤ rademacherArrayMeasure.real target +
      rademacherArrayMeasure.real bad1 + rademacherArrayMeasure.real bad2 +
      rademacherArrayMeasure.real bad3 + rademacherArrayMeasure.real bad4 +
      rademacherArrayMeasure.real bad5 :=
    (measureReal_mono hsub).trans (by
      have u1 := measureReal_union_le (μ := rademacherArrayMeasure)
        (target ∪ bad1 ∪ bad2 ∪ bad3 ∪ bad4) bad5
      have u2 := measureReal_union_le (μ := rademacherArrayMeasure)
        (target ∪ bad1 ∪ bad2 ∪ bad3) bad4
      have u3 := measureReal_union_le (μ := rademacherArrayMeasure)
        (target ∪ bad1 ∪ bad2) bad3
      have u4 := measureReal_union_le (μ := rademacherArrayMeasure) (target ∪ bad1) bad2
      have u5 := measureReal_union_le (μ := rademacherArrayMeasure) target bad1
      linarith only [u1, u2, u3, u4, u5])
  change (1 / 8 : ℝ) * p₀ ≤ rademacherArrayMeasure.real target
  linarith only [hgood', hunion, h1_le, h2_eq, h3_le, h4_le, h5_le]

/-- Refutation of PRPS Theorem 2 (`theorem5_prps_theorem2`, `theorem5_prps_theorem2_inf`) and
PRPS Corollary 1 (`theorem5_prps_corollary1`, `theorem5_prps_corollary1_ruvDimHat` at `K = 2`)
on the `wCe*` Rademacher model for every ordered eigendecomposition `(U_r, d_r)` when full-`W`
`hW_cond1` is omitted. -/
theorem not_prps_thm2_and_cor1_wCe
    (U_r : ∀ q, RademacherArraySpace →
      Matrix (Fin (wCeMpa q + wCeMrr q)) (Fin (wCeMpa q + wCeMrr q)) ℝ)
    (d_r : ∀ q, RademacherArraySpace → Fin (wCeMpa q + wCeMrr q) → ℝ)
    (hU_r : ∀ q ω, IsRuvEigendecomp
      (repPerp (prpsMr (wCeMpr q) (wCeMrrMat q)) *
        firstRows (prpsStack (wCeAa q) (wCeY0 q ω)) *
        (firstRows (prpsStack (wCeAa q) (wCeY0 q ω)))ᵀ *
        repPerp (prpsMr (wCeMpr q) (wCeMrrMat q)))
      (U_r q ω) (d_r q ω)) :
    let _ : Nonempty (Fin 2) := ⟨0⟩
    let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (wCeSnr q)) (Fin (wCeSnr q)) ℝ)
    let W := wCeW
    let Y := fun q ω ↦ prpsStack (wCeAa q) (wCeY0 q ω)
    (¬ WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun q ω ↦
      ∀ k, 1 ≤ k → k < 2 →
        (1 / 2 : ℝ) *
            (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).isHermitian.minEigenvalue *
          lambdaMinWithin Nat.two_pos
            (isMappingMatrix_prpsMr (isMap_pairMap (wCeSpr q)) (isMap_pairMap (wCeSrr q)))
            (firstRows (W q)) * (wCeN q : ℝ) ≤
          frobNormSq (ruvEstimate (wCeNc_le_N q) (U q ω) 2 (Y q ω)) -
            frobNormSq (ruvEstimate (wCeNc_le_N q) (U q ω) k (Y q ω))) ∧
    (¬ ∃ δ₁ > 0, WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun q ω ↦
      δ₁ * (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).isHermitian.minEigenvalue *
        lambdaMinWithin Nat.two_pos
          (isMappingMatrix_prpsMr (isMap_pairMap (wCeSpr q)) (isMap_pairMap (wCeSrr q)))
          (firstRows (W q)) * (wCeN q : ℝ) ≤
        (Finset.Ico 1 2).inf' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, (by omega : 1 < 2)⟩⟩ fun k ↦
          frobNormSq (ruvEstimate (wCeNc_le_N q) (U q ω) 2 (Y q ω)) -
            frobNormSq (ruvEstimate (wCeNc_le_N q) (U q ω) k (Y q ω))) ∧
    (¬ WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun q ω ↦
      2 ≤ ruvDimHat (wCeNc_le_N q) (U q ω) (Y q ω) 2) ∧
    (¬ ∀ k_hat : ℕ → RademacherArraySpace → ℕ,
      WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop (fun q ω ↦
        IsRuvDimMaximizer (wCeNc_le_N q) (U q ω) (Y q ω) 2 (k_hat q ω)) →
      WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun q ω ↦ 2 ≤ k_hat q ω) := by
  dsimp only
  let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (wCeSnr q)) (Fin (wCeSnr q)) ℝ)
  let Y := fun q ω ↦ prpsStack (wCeAa q) (wCeY0 q ω)
  have hprob := wCe_prob_frob_est2_lt_est1_eventually U_r d_r hU_r
  let c₀ : ℝ := (1 / 8 : ℝ) * (1 / 96 : ℝ) ^ 16
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have not_tend0 : ∀ (E : ℕ → RademacherArraySpace → Prop),
      (∀ q ω, frobNormSq (ruvEstimate (wCeNc_le_N q) (U q ω) 2 (Y q ω)) <
        frobNormSq (ruvEstimate (wCeNc_le_N q) (U q ω) 1 (Y q ω)) → ¬ E q ω) →
      ¬ WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop E := by
    intro E hneg hwp
    have hev := (((withProbTendstoOne_def _ _ _).mp hwp).eventually (gt_mem_nhds hc₀)).and hprob
    obtain ⟨q, hq_lt, hq_ge⟩ := hev.exists
    have hsub : {ω | frobNormSq (ruvEstimate (wCeNc_le_N q) (U q ω) 2 (Y q ω)) <
        frobNormSq (ruvEstimate (wCeNc_le_N q) (U q ω) 1 (Y q ω))} ⊆ {ω | ¬ E q ω} := hneg q
    have hmono := measureReal_mono (μ := rademacherArrayMeasure) hsub
    dsimp only [c₀, U, Y] at hq_lt hq_ge hmono
    linarith only [hq_lt, hq_ge, hmono]
  have h1 : ¬ WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun q ω ↦
      ∀ k, 1 ≤ k → k < 2 →
        (1 / 2 : ℝ) *
            (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).isHermitian.minEigenvalue *
          lambdaMinWithin Nat.two_pos
            (isMappingMatrix_prpsMr (isMap_pairMap (wCeSpr q)) (isMap_pairMap (wCeSrr q)))
            (firstRows (wCeW q)) * (wCeN q : ℝ) ≤
          frobNormSq (ruvEstimate (wCeNc_le_N q) (U q ω) 2 (Y q ω)) -
            frobNormSq (ruvEstimate (wCeNc_le_N q) (U q ω) k (Y q ω)) := by
    refine not_tend0 _ fun q ω hlt hforall ↦ ?_
    have hle := hforall 1 le_rfl (by omega)
    have hnn1 : 0 ≤ (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).isHermitian.minEigenvalue :=
      (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).posSemidef.isHermitian
        |>.posSemidef_iff_minEigenvalue_nonneg.mp
          (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).posSemidef
    have hnn2 : 0 ≤ lambdaMinWithin Nat.two_pos
        (isMappingMatrix_prpsMr (isMap_pairMap (wCeSpr q)) (isMap_pairMap (wCeSrr q)))
        (firstRows (wCeW q)) := lambdaMinWithin_nonneg Nat.two_pos _ _
    have hprod_nn : 0 ≤ (1 / 2 : ℝ) *
        (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).isHermitian.minEigenvalue *
        lambdaMinWithin Nat.two_pos
          (isMappingMatrix_prpsMr (isMap_pairMap (wCeSpr q)) (isMap_pairMap (wCeSrr q)))
          (firstRows (wCeW q)) * (wCeN q : ℝ) := by positivity
    linarith only [hlt, hle, hprod_nn]
  have h2 : ¬ ∃ δ₁ > 0, WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun q ω ↦
      δ₁ * (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).isHermitian.minEigenvalue *
        lambdaMinWithin Nat.two_pos
          (isMappingMatrix_prpsMr (isMap_pairMap (wCeSpr q)) (isMap_pairMap (wCeSrr q)))
          (firstRows (wCeW q)) * (wCeN q : ℝ) ≤
        (Finset.Ico 1 2).inf' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, (by omega : 1 < 2)⟩⟩ fun k ↦
          frobNormSq (ruvEstimate (wCeNc_le_N q) (U q ω) 2 (Y q ω)) -
            frobNormSq (ruvEstimate (wCeNc_le_N q) (U q ω) k (Y q ω)) := by
    rintro ⟨δ₁, hδ₁, hwp⟩
    refine not_tend0 _ (fun q ω hlt hle ↦ ?_) hwp
    have hinf := Finset.inf'_le (f := fun k ↦
        frobNormSq (ruvEstimate (wCeNc_le_N q) (U q ω) 2 (Y q ω)) -
          frobNormSq (ruvEstimate (wCeNc_le_N q) (U q ω) k (Y q ω)))
      (Finset.mem_Ico.mpr ⟨le_rfl, (by omega : 1 < 2)⟩)
    have hnn1 : 0 ≤ (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).isHermitian.minEigenvalue :=
      (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).posSemidef.isHermitian
        |>.posSemidef_iff_minEigenvalue_nonneg.mp
          (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).posSemidef
    have hnn2 : 0 ≤ lambdaMinWithin Nat.two_pos
        (isMappingMatrix_prpsMr (isMap_pairMap (wCeSpr q)) (isMap_pairMap (wCeSrr q)))
        (firstRows (wCeW q)) := lambdaMinWithin_nonneg Nat.two_pos _ _
    have hprod_nn : 0 ≤ δ₁ *
        (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).isHermitian.minEigenvalue *
        lambdaMinWithin Nat.two_pos
          (isMappingMatrix_prpsMr (isMap_pairMap (wCeSpr q)) (isMap_pairMap (wCeSrr q)))
          (firstRows (wCeW q)) * (wCeN q : ℝ) := by positivity
    linarith only [hlt, hle, hinf, hprod_nn]
  have h3 : ¬ WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun q ω ↦
      2 ≤ ruvDimHat (wCeNc_le_N q) (U q ω) (Y q ω) 2 := by
    refine not_tend0 _ (fun q ω hlt hge ↦ ?_)
    have hmax := ruvDimHat_isRuvDimMaximizer (wCeNc_le_N q) (U q ω) (Y q ω) (K := 2) (by omega)
    obtain ⟨_, hk_le, hmax_le⟩ := (isRuvDimMaximizer_iff _ _ _ _ _).mp hmax
    have heq2 : ruvDimHat (wCeNc_le_N q) (U q ω) (Y q ω) 2 = 2 := le_antisymm hk_le hge
    have h1le := hmax_le 1 le_rfl (by omega)
    rw [heq2] at h1le; linarith only [hlt, h1le]
  refine ⟨h1, h2, h3, fun hcor ↦ h3 (hcor _ (WithProbTendstoOne.eventually_forall
    (Eventually.of_forall fun q ω ↦ ruvDimHat_isRuvDimMaximizer (wCeNc_le_N q) (U q ω) (Y q ω)
      (by omega))))⟩

/-- Concrete instantiation of `not_prps_thm2_and_cor1_wCe` using `exists_isRuvEigendecomp`. -/
theorem exists_eigendecomp_not_wCe :
    ∃ (U_r : ∀ q, RademacherArraySpace →
        Matrix (Fin (wCeMpa q + wCeMrr q)) (Fin (wCeMpa q + wCeMrr q)) ℝ)
      (d_r : ∀ q, RademacherArraySpace → Fin (wCeMpa q + wCeMrr q) → ℝ),
      (∀ q ω, IsRuvEigendecomp
        (repPerp (prpsMr (wCeMpr q) (wCeMrrMat q)) *
          firstRows (prpsStack (wCeAa q) (wCeY0 q ω)) *
          (firstRows (prpsStack (wCeAa q) (wCeY0 q ω)))ᵀ *
          repPerp (prpsMr (wCeMpr q) (wCeMrrMat q)))
        (U_r q ω) (d_r q ω)) ∧
      (¬ WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun q ω ↦
        2 ≤ ruvDimHat (wCeNc_le_N q)
          (blockDiag (U_r q ω) (1 : Matrix (Fin (wCeSnr q)) (Fin (wCeSnr q)) ℝ))
          (prpsStack (wCeAa q) (wCeY0 q ω)) 2) := by
  let S_r : ∀ q, RademacherArraySpace →
      Matrix (Fin (wCeMpa q + wCeMrr q)) (Fin (wCeMpa q + wCeMrr q)) ℝ := fun q ω ↦
    repPerp (prpsMr (wCeMpr q) (wCeMrrMat q)) *
      firstRows (prpsStack (wCeAa q) (wCeY0 q ω)) *
      (firstRows (prpsStack (wCeAa q) (wCeY0 q ω)))ᵀ *
      repPerp (prpsMr (wCeMpr q) (wCeMrrMat q))
  have hHerm : ∀ q ω, (S_r q ω).IsHermitian := fun q ω ↦ by
    have hpsd : (S_r q ω).PosSemidef := by
      simpa only [S_r, Matrix.transpose_mul, repPerp_transpose, Matrix.mul_assoc] using
        posSemidef_mul_transpose (repPerp (prpsMr (wCeMpr q) (wCeMrrMat q)) *
          firstRows (prpsStack (wCeAa q) (wCeY0 q ω)))
    exact hpsd.isHermitian
  let U_r := fun q ω ↦ (exists_isRuvEigendecomp (hHerm q ω)).choose
  let d_r := fun q ω (i : Fin (wCeMpa q + wCeMrr q)) ↦
    (hHerm q ω).eigenvalues₀ ⟨i.1, by simp⟩
  have hU_r : ∀ q ω, IsRuvEigendecomp (S_r q ω) (U_r q ω) (d_r q ω) :=
    fun q ω ↦ (exists_isRuvEigendecomp (hHerm q ω)).choose_spec
  exact ⟨U_r, d_r, hU_r, (not_prps_thm2_and_cor1_wCe U_r d_r hU_r).2.2.1⟩

end ProbabilisticRefutations

end Papers.arxiv_2310_01918
