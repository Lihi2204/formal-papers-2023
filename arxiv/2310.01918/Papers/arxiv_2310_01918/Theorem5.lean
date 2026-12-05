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

public import Papers.arxiv_2310_01918.PrpsModel
public import Papers.arxiv_2310_01918.Theorem2
public import Papers.arxiv_2310_01918.Theorem3

import all Papers.arxiv_2310_01918.Model
import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Theorem 5: Asymptotic RUV-III Consistency for PRPS

Formalizes Section 4 (`Theorem 5`, `aism.tex` `arXiv:2310.01918v2` lines 574–583) and Section 6
(`Proof of Theorem 5`, `aism.tex` lines 965–1034) for Pseudo-Replicates of Pseudo-Samples (PRPS),
extending Theorems 1–4 and Corollaries 1–2 to the combined PRPS data matrix `Y = [A_a Y_0; Y_0]`
with `U = diag(U_r, I_{s_nr})` under `1_mᵀ W = 0`, `m₀ / (λ_{m,r} n) → 0`, and
`(ξ_rc ξ_rcᵀ).PosDef` w.p. → `1`. Here PRPS Theorems 1, 3, Corollary 2, and Theorem 4 require
only the replicated-block condition `λ_{M,r} = O(λ_{m,r})` (`hWr_cond1`) of `aism.tex` line 580,
whereas PRPS Theorem 2 and Corollary 1 additionally require `λ_M(W) = O(λ_{m,r})` (`hW_cond1`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2310_01918

/-! ### 1. Private Model API and PRPS Bridge Helpers -/

section PrivateHelpers

private lemma negControlSubmatrix_eq {m n n_c : ℕ} (hnc : n_c ≤ n)
    (Y : Matrix (Fin m) (Fin n) ℝ) :
    negControlSubmatrix hnc Y = Matrix.of fun i j ↦ Y i ⟨j.1, lt_of_lt_of_le j.2 hnc⟩ := rfl

private lemma nonControlSubmatrix_eq {m n n_c : ℕ} (hnc : n_c ≤ n)
    (Y : Matrix (Fin m) (Fin n) ℝ) :
    nonControlSubmatrix hnc Y = Matrix.of fun i j ↦ Y i ⟨n_c + j.1, by omega⟩ := rfl

private lemma splitFinEquiv_inl {k₀ k : ℕ} (hk₀ : k₀ ≤ k) (j : Fin k₀) :
    splitFinEquiv hk₀ (Sum.inl j) = ⟨j.1, lt_of_lt_of_le j.2 hk₀⟩ := by
  ext; simp [splitFinEquiv_def]

private lemma splitFinEquiv_inr {k₀ k : ℕ} (hk₀ : k₀ ≤ k) (j : Fin (k - k₀)) :
    splitFinEquiv hk₀ (Sum.inr j) = ⟨k₀ + j.1, by omega⟩ := by
  ext; simp [splitFinEquiv_def]

private lemma lambdaMinWithin_eq {m s k : ℕ} (hk : 0 < k) {M : Matrix (Fin m) (Fin s) ℝ}
    (hM : IsMappingMatrix M) (W : Matrix (Fin m) (Fin k) ℝ) : lambdaMinWithin hk hM W =
      let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      (posSemidef_transpose_mul_mul (repPerp_posSemidef hM) W).isHermitian.minEigenvalue := rfl

private lemma lambdaMinWithin_prpsM_eq' {m_pa m_rr s_pr s_rr s_nr k₀ : ℕ} (hk₀ : 0 < k₀)
    {M_pr : Matrix (Fin m_pa) (Fin s_pr) ℝ} {M_rr : Matrix (Fin m_rr) (Fin s_rr) ℝ}
    (hM_pr : IsMappingMatrix M_pr) (hM_rr : IsMappingMatrix M_rr)
    (W : Matrix (Fin ((m_pa + m_rr) + s_nr)) (Fin k₀) ℝ) :
    lambdaMinWithin hk₀ (isMappingMatrix_prpsM hM_pr hM_rr (s_nr := s_nr)) W =
      lambdaMinWithin hk₀ (isMappingMatrix_prpsMr hM_pr hM_rr) (firstRows W) := by
  let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
  have hM_blk : IsMappingMatrix (blockDiag (prpsMr M_pr M_rr)
      (1 : Matrix (Fin s_nr) (Fin s_nr) ℝ)) :=
    (isMappingMatrix_prpsMr hM_pr hM_rr).blockDiag (IsMappingMatrix.one s_nr)
  have hcongr : lambdaMinWithin hk₀ (isMappingMatrix_prpsM hM_pr hM_rr (s_nr := s_nr)) W =
      lambdaMinWithin hk₀ hM_blk W := by
    rw [lambdaMinWithin_eq, lambdaMinWithin_eq]
    exact Matrix.IsHermitian.minEigenvalue_congr (by rw [prpsM_def]) _ _
  exact hcongr.trans (lambdaMinWithin_prpsM_eq hk₀ (isMappingMatrix_prpsMr hM_pr hM_rr) hM_blk W)

private lemma l2_opNorm_safeFirstCols_le_one_of_decomp {m k : ℕ} {S U : Matrix (Fin m) (Fin m) ℝ}
    {d : Fin m → ℝ} (hU : IsRuvEigendecomp S U d) : ‖safeFirstCols U k‖ ≤ 1 := by
  by_cases hk : k ≤ m
  · rw [safeFirstCols_eq_of_le hk, ← Matrix.spectralNorm_eq_l2OpNorm]
    exact (hU.isOrthonormalCols_firstCols hk).spectralNorm_le_one
  · rw [safeFirstCols_def, dite_eq_right_iff.mpr (fun h ↦ absurd h hk), norm_zero]
    exact zero_le_one

private lemma isRuvEigendecomp_diag_nonneg {m : ℕ} {S U : Matrix (Fin m) (Fin m) ℝ}
    {d : Fin m → ℝ} (hS : S.PosSemidef) (hU : IsRuvEigendecomp S U d) : ∀ i : Fin m, 0 ≤ d i :=
  fun i ↦ (hU.diag_eq_eigenvalues₀ hS.isHermitian i).symm ▸ hS.eigenvalues₀_nonneg ⟨i.1, by simp⟩

private lemma prps_negControl_nonControl_ruvEstimate {m_r s_r s_nr n n_c k : ℕ}
    (hnc : n_c ≤ n) (hk_r : k ≤ m_r) {M_r : Matrix (Fin m_r) (Fin s_r) ℝ}
    {Y : Matrix (Fin (m_r + s_nr)) (Fin n) ℝ}
    {U_r : Matrix (Fin m_r) (Fin m_r) ℝ} {d_r : Fin m_r → ℝ}
    (hU_r : IsRuvEigendecomp
      (repPerp M_r * firstRows Y * (firstRows Y)ᵀ * repPerp M_r) U_r d_r) :
    let U := blockDiag U_r (1 : Matrix (Fin s_nr) (Fin s_nr) ℝ)
    let Y_c := negControlSubmatrix hnc Y; let Y_r := firstRows Y
    let Y_rc := negControlSubmatrix hnc Y_r; let Y_rd := nonControlSubmatrix hnc Y_r
    let U_rk := firstCols U_r hk_r
    negControlSubmatrix hnc (ruvEstimate hnc U k Y) =
      centeringPerp (m_r + s_nr) * Y_c * projMat (Y_rcᵀ * U_rk) ∧
    nonControlSubmatrix hnc (ruvEstimate hnc U k Y) =
      centeringPerp (m_r + s_nr) * Y_c * crossProjMat Y_rc Y_rd U_rk := by
  dsimp only
  have hk : k ≤ m_r + s_nr := hk_r.trans (Nat.le_add_right _ _)
  have hS_psd : (repPerp M_r * firstRows Y * (firstRows Y)ᵀ * repPerp M_r).PosSemidef := by
    simpa only [Matrix.transpose_mul, repPerp_transpose, Matrix.mul_assoc] using
      posSemidef_mul_transpose (repPerp M_r * firstRows Y)
  have hred := (prps_eigendecomp_and_estimator_reduction hnc hk_r hU_r
    (isRuvEigendecomp_diag_nonneg hS_psd hU_r) Y).2.2.2.2
  rw [← ruvEstimate_eq_of_le hk] at hred
  have hL := congrArg (fun Z ↦ Z.submatrix id Sum.inl) hred
  have hR := congrArg (fun Z ↦ Z.submatrix id Sum.inr) hred
  rw [Matrix.mul_fromCols] at hL hR
  refine ⟨?_, ?_⟩
  · rw [show centeringPerp (m_r + s_nr) * negControlSubmatrix hnc Y *
        projMat ((negControlSubmatrix hnc (firstRows Y))ᵀ * firstCols U_r hk_r) =
        (Matrix.fromCols
          (centeringPerp (m_r + s_nr) * negControlSubmatrix hnc Y *
            projMat ((negControlSubmatrix hnc (firstRows Y))ᵀ * firstCols U_r hk_r))
          (centeringPerp (m_r + s_nr) * negControlSubmatrix hnc Y *
            crossProjMat (negControlSubmatrix hnc (firstRows Y))
              (nonControlSubmatrix hnc (firstRows Y)) (firstCols U_r hk_r))).submatrix
          id Sum.inl by ext; simp, ← hL]
    ext i j; simp [splitFinEquiv_inl, negControlSubmatrix_eq]
  · rw [show centeringPerp (m_r + s_nr) * negControlSubmatrix hnc Y *
        crossProjMat (negControlSubmatrix hnc (firstRows Y))
          (nonControlSubmatrix hnc (firstRows Y)) (firstCols U_r hk_r) =
        (Matrix.fromCols
          (centeringPerp (m_r + s_nr) * negControlSubmatrix hnc Y *
            projMat ((negControlSubmatrix hnc (firstRows Y))ᵀ * firstCols U_r hk_r))
          (centeringPerp (m_r + s_nr) * negControlSubmatrix hnc Y *
            crossProjMat (negControlSubmatrix hnc (firstRows Y))
              (nonControlSubmatrix hnc (firstRows Y)) (firstCols U_r hk_r))).submatrix
          id Sum.inr by ext; simp, ← hR]
    ext i j; simp [splitFinEquiv_inr, nonControlSubmatrix_eq]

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

section ProbOps

variable {ι : Type*} {Ω : ι → Type*} [∀ q, MeasurableSpace (Ω q)] {μ : ∀ q, Measure (Ω q)}
  [∀ q, IsFiniteMeasure (μ q)] {l : Filter ι}

private lemma isBigO_nn {X Y : ∀ q, Ω q → ℝ} {r : ι → ℝ} (hX : IsBigOInProb μ l X r)
    (hYn : ∀ᶠ q in l, ∀ ω, 0 ≤ Y q ω) (hYX : ∀ᶠ q in l, ∀ ω, Y q ω ≤ X q ω) :
    IsBigOInProb μ l Y r :=
  hX.mono_le (C := 1) ((hYn.and hYX).mono fun _ ⟨h1, h2⟩ ω ↦ by
    rw [one_mul, abs_of_nonneg (h1 ω), abs_of_nonneg ((h1 ω).trans (h2 ω))]; exact h2 ω)

private lemma isLittleO_nn {X Y : ∀ q, Ω q → ℝ} {r : ι → ℝ} (hX : IsLittleOInProb μ l X r)
    (hYn : ∀ᶠ q in l, ∀ ω, 0 ≤ Y q ω) (hYX : ∀ᶠ q in l, ∀ ω, Y q ω ≤ X q ω) :
    IsLittleOInProb μ l Y r :=
  hX.mono_le (C := 1) ((hYn.and hYX).mono fun _ ⟨h1, h2⟩ ω ↦ by
    rw [one_mul, abs_of_nonneg (h1 ω), abs_of_nonneg ((h1 ω).trans (h2 ω))]; exact h2 ω)

private lemma isLittleO_sqrt_of_sq {X : ∀ q, Ω q → ℝ} {r : ι → ℝ}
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

private lemma isBigO_sqrt_one_of_isBigO_one {X : ∀ q, Ω q → ℝ}
    (hX : IsBigOInProb μ l X (fun _ ↦ 1)) :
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
    simpa [Real.sq_sqrt hXpos.le] using pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 2 ≠ 0)
  have hMlt : M * |1| < |X q ω| := by
    have hMle : M ≤ (max M 1) ^ 2 := (le_max_left M 1).trans (le_self_pow₀ h1 (by norm_num))
    rw [abs_one, mul_one, abs_of_pos (lt_trans (by positivity) hsq)]
    exact hMle.trans_lt hsq
  exact hMlt

end ProbOps

end PrivateHelpers

/-! ### 2. PRPS Block-Diagonal Eigendecomposition (`eq:prps_ed`–`eq:prps_ed1`) -/

section PRPSEigendecomp

/-- Block-diagonal eigendecomposition for PRPS (`aism.tex` `(eq:prps_ed)–(eq:prps_ed1)`): if
`(U_r, d_r)` is an ordered eigendecomposition of `P_{M_r⊥} Y_r Y_rᵀ P_{M_r⊥}`, then
`U = diag(U_r, I_{s_nr})` and `extendZero d_r` form a valid `IsRuvEigendecomp` of the full
combined matrix `P_{M⊥} Y Yᵀ P_{M⊥}`. -/
theorem theorem5_prps_eigendecomp {m_pa m_rr s_pr s_rr s_nr n : ℕ}
    {M_pr : Matrix (Fin m_pa) (Fin s_pr) ℝ} {M_rr : Matrix (Fin m_rr) (Fin s_rr) ℝ}
    (hM_pr : IsMappingMatrix M_pr) (hM_rr : IsMappingMatrix M_rr)
    (Y : Matrix (Fin ((m_pa + m_rr) + s_nr)) (Fin n) ℝ)
    {U_r : Matrix (Fin (m_pa + m_rr)) (Fin (m_pa + m_rr)) ℝ} {d_r : Fin (m_pa + m_rr) → ℝ}
    (hU_r : IsRuvEigendecomp
      (repPerp (prpsMr M_pr M_rr) * firstRows Y * (firstRows Y)ᵀ * repPerp (prpsMr M_pr M_rr))
      U_r d_r) :
    IsRuvEigendecomp
      (repPerp (prpsM M_pr M_rr s_nr) * Y * Yᵀ * repPerp (prpsM M_pr M_rr s_nr))
      (blockDiag U_r (1 : Matrix (Fin s_nr) (Fin s_nr) ℝ)) (extendZero d_r) := by
  have hM_r := isMappingMatrix_prpsMr hM_pr hM_rr
  have hS_psd : (repPerp (prpsMr M_pr M_rr) * firstRows Y * (firstRows Y)ᵀ *
      repPerp (prpsMr M_pr M_rr)).PosSemidef := by
    simpa only [Matrix.transpose_mul, repPerp_transpose, Matrix.mul_assoc] using
      posSemidef_mul_transpose (repPerp (prpsMr M_pr M_rr) * firstRows Y)
  have hred := (prps_eigendecomp_and_estimator_reduction (n_c := 0) (Nat.zero_le n) (k := 0)
    (Nat.zero_le _) hU_r (isRuvEigendecomp_diag_nonneg hS_psd hU_r) Y).1
  rw [prpsM_def, (prps_repPerp_and_gram_eq_blockDiag hM_r Y).2]
  exact hred

end PRPSEigendecomp

/-! ### 3. PRPS Extensions of Theorem 1, Theorem 2, and Corollary 1 -/

section PRPSTheorems1And2AndCor1

variable {ι : Type*} {Ω : ι → Type*} [∀ q, MeasurableSpace (Ω q)] {μ : ∀ q, Measure (Ω q)}
  [∀ q, IsProbabilityMeasure (μ q)] {l : Filter ι} {k₀ b₁ b₂ : ℕ}
  {m_pa m_rr s_pr s_rr s_nr p n n_c : ι → ℕ}
  {M_pr : ∀ q, Matrix (Fin (m_pa q)) (Fin (s_pr q)) ℝ}
  {M_rr : ∀ q, Matrix (Fin (m_rr q)) (Fin (s_rr q)) ℝ}
  {A_a : ∀ q, Matrix (Fin (m_pa q)) (Fin (m_rr q + s_nr q)) ℝ}
  {mu : ∀ q, Matrix (Fin 1) (Fin (n q)) ℝ}
  {X_pr : ∀ q, Matrix (Fin (s_pr q)) (Fin (p q)) ℝ}
  {X_0 : ∀ q, Matrix (Fin (s_rr q + s_nr q)) (Fin (p q)) ℝ}
  {beta : ∀ q, Matrix (Fin (p q)) (Fin (n q)) ℝ}
  {W_0 : ∀ q, Matrix (Fin (m_rr q + s_nr q)) (Fin k₀) ℝ}
  {α : ∀ q, Ω q → Matrix (Fin k₀) (Fin (n q)) ℝ}
  {ε_0 Y_0 : ∀ q, Ω q → Matrix (Fin (m_rr q + s_nr q)) (Fin (n q)) ℝ}
  {U_r : ∀ q, Ω q → Matrix (Fin (m_pa q + m_rr q)) (Fin (m_pa q + m_rr q)) ℝ}
  {d_r : ∀ q, Ω q → Fin (m_pa q + m_rr q) → ℝ}
  {Sigma : Matrix (Fin k₀) (Fin k₀) ℝ} {M₄ : ℝ}
  {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀] {X₀ : Ω₀ → ℝ}
  (hk₀ : 0 < k₀) (hnc_le : ∀ q, n_c q ≤ n q)
  (hnc_pos : ∃ c_nc > 0, ∀ᶠ q in l, c_nc * (n q : ℝ) ≤ (n_c q : ℝ))
  (hM_pr : ∀ q, IsMappingMatrix (M_pr q)) (hM_rr : ∀ q, IsMappingMatrix (M_rr q))
  (hA_a : ∀ᶠ q in l, IsAveragingMatrix b₁ b₂ (A_a q))
  (hAa : ∀ᶠ q in l, A_a q * (prpsM0 (M_rr q) (s_nr q) * X_0 q) = M_pr q * X_pr q)
  (hn : Tendsto n l atTop)
  (hms_r : Tendsto (fun q ↦ (m_pa q + m_rr q) - (s_pr q + s_rr q)) l atTop)
  (hm0_rate : Tendsto (fun q ↦ ((m_rr q + s_nr q : ℕ) : ℝ) /
    (lambdaMinWithin hk₀ (isMappingMatrix_prpsMr (hM_pr q) (hM_rr q))
      (firstRows (prpsStack (A_a q) (W_0 q))) * (n q : ℝ))) l (𝓝 0))
  (hW_orth : ∀ᶠ q in l, (onesCol ((m_pa q + m_rr q) + s_nr q))ᵀ * prpsStack (A_a q) (W_0 q) = 0)
  (hWr_cond1 : ∃ C_W > 0, ∀ᶠ q in l,
    lambdaMaxTotal hk₀ (firstRows (prpsStack (A_a q) (W_0 q))) ≤
      C_W * lambdaMinWithin hk₀ (isMappingMatrix_prpsMr (hM_pr q) (hM_rr q))
        (firstRows (prpsStack (A_a q) (W_0 q))))
  (hW_cond2 : Tendsto (fun q ↦ lambdaMinWithin hk₀ (isMappingMatrix_prpsMr (hM_pr q) (hM_rr q))
    (firstRows (prpsStack (A_a q) (W_0 q)))) l atTop)
  (hSigma : Sigma.PosDef)
  (hα : ∀ᶠ q in l, IsZeroMeanCovFourthMomentCols (α q) (μ q) Sigma M₄)
  (hX₀_meas : AEStronglyMeasurable X₀ μ₀) (hX₀_mean : ∫ x, X₀ x ∂μ₀ = 0)
  (hX₀_int4 : Integrable (fun x ↦ (X₀ x) ^ 4) μ₀)
  (hε₀ : ∀ᶠ q in l, IsIIDZeroMeanFourthMomentEntries (μ q) (ε_0 q))
  (hε₀_id : ∀ᶠ q in l, ∀ i j, IdentDistrib (fun ω ↦ ε_0 q ω i j) X₀ (μ q) μ₀)
  (hY₀ : ∀ᶠ q in l, ∀ ω, Y_0 q ω = onesCol (m_rr q + s_nr q) * mu q +
    prpsM0 (M_rr q) (s_nr q) * X_0 q * beta q + W_0 q * α q ω + ε_0 q ω)
  (hβ_nc : ∀ᶠ q in l, negControlSubmatrix (hnc_le q) (beta q) = 0)
  (hU_r : ∀ᶠ q in l, ∀ ω, IsRuvEigendecomp
    (repPerp (prpsMr (M_pr q) (M_rr q)) * firstRows (prpsStack (A_a q) (Y_0 q ω)) *
      (firstRows (prpsStack (A_a q) (Y_0 q ω)))ᵀ * repPerp (prpsMr (M_pr q) (M_rr q)))
    (U_r q ω) (d_r q ω))

section PrivatePRPSStage1

section
include hA_a hAa hY₀

omit [∀ q, MeasurableSpace (Ω q)] in
private lemma prps_Y_eq_LMM1 :
    ∀ᶠ q in l, ∀ ω, prpsStack (A_a q) (Y_0 q ω) =
      onesCol ((m_pa q + m_rr q) + s_nr q) * mu q +
      blockDiag (prpsMr (M_pr q) (M_rr q)) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ) *
        prpsX (X_pr q) (X_0 q) * beta q +
      prpsStack (A_a q) (W_0 q) * α q ω + prpsStack (A_a q) (ε_0 q ω) := by
  filter_upwards [hY₀, hA_a, hAa] with q hYq hAq hAaq ω
  rw [prpsStack_Y0_eq_LMM1 (hYq ω) hAq hAaq, prpsM_def]

omit [∀ q, MeasurableSpace (Ω q)] in
private lemma prps_Y_r_eq :
    ∀ᶠ q in l, ∀ ω, firstRows (prpsStack (A_a q) (Y_0 q ω)) =
      onesCol (m_pa q + m_rr q) * mu q +
      prpsMr (M_pr q) (M_rr q) * firstRows (prpsX (X_pr q) (X_0 q)) * beta q +
      firstRows (prpsStack (A_a q) (W_0 q)) * α q ω +
      firstRows (prpsStack (A_a q) (ε_0 q ω)) := by
  filter_upwards [hY₀, hA_a, hAa] with q hYq hAq hAaq ω
  exact firstRows_prpsStack_Y0_eq (hYq ω) hAq hAaq

end

section
include hk₀ hM_pr hM_rr hA_a hn hm0_rate hW_cond2 hX₀_meas hX₀_mean hX₀_int4 hε₀ hε₀_id

private lemma prps_eps_op :
    IsLittleOInProb μ l (fun q ω ↦ ‖prpsStack (A_a q) (ε_0 q ω)‖)
      (fun q ↦ Real.sqrt (lambdaMinWithin hk₀ (isMappingMatrix_prpsMr (hM_pr q) (hM_rr q))
        (firstRows (prpsStack (A_a q) (W_0 q))) * (n q : ℝ))) :=
  prps_eps_isLittleOInProb hA_a hX₀_meas hX₀_mean hX₀_int4 hε₀ hε₀_id hW_cond2 hn hm0_rate

end

end PrivatePRPSStage1

section PRPSThm1

include hk₀ hnc_le hnc_pos hM_pr hM_rr hA_a hAa hn hms_r hm0_rate hW_orth hWr_cond1 hW_cond2
  hSigma hα hX₀_meas hX₀_mean hX₀_int4 hε₀ hε₀_id hY₀ hβ_nc hU_r

/-- **Theorem 5 (PRPS extension of Theorem 1)**: when `k = k₀` is known, under the replicated-block
regularity condition `λ_{M,r} = O(λ_{m,r})` (`hWr_cond1`), `1_mᵀ W = 0`, and `m₀ / (λ_{m,r} n) → 0`,
the PRPS estimator `ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)` with `U = diag(U_r, I_{s_nr})`
satisfies `ApproxUnwantedVariation μ l ... (fun q ω ↦ W q * α q ω)`. -/
theorem theorem5_prps_theorem1 :
    let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ)
    let W := fun q ↦ prpsStack (A_a q) (W_0 q)
    let Y := fun q ω ↦ prpsStack (A_a q) (Y_0 q ω)
    ApproxUnwantedVariation μ l
      (fun q ω ↦ ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) (fun q ω ↦ W q * α q ω) := by
  let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
  have hY := prps_Y_eq_LMM1 hA_a hAa hY₀
  have hε_op := prps_eps_op hk₀ hM_pr hM_rr hA_a hn hm0_rate hW_cond2 hX₀_meas hX₀_mean hX₀_int4
    hε₀ hε₀_id
  have hWα := opNorm_W_mul_alpha_bounds_general hk₀
    (W := fun q ↦ prpsStack (A_a q) (W_0 q)) hn hSigma hα
  have hc : 0 < Real.sqrt (hSigma.isHermitian.minEigenvalue / 2) :=
    Real.sqrt_pos.mpr (half_pos hSigma.minEigenvalue_pos)
  exact approxUnwantedVariation_of_isLittleOInProb hc
    (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    (prps_k0_ruvEstimate_sub_isLittleOInProb hk₀ hnc_le hnc_pos
      (fun q ↦ isMappingMatrix_prpsMr (hM_pr q) (hM_rr q)) hn hms_r hW_orth hWr_cond1 hW_cond2
      hSigma hα hε_op hY hβ_nc hU_r)
    hWα.2

end PRPSThm1

section PRPSFullWTheorems2AndCor1

variable (hW_cond1 : ∃ C_W > 0, ∀ᶠ q in l,
    lambdaMaxTotal hk₀ (prpsStack (A_a q) (W_0 q)) ≤
      C_W * lambdaMinWithin hk₀ (isMappingMatrix_prpsMr (hM_pr q) (hM_rr q))
        (firstRows (prpsStack (A_a q) (W_0 q))))

include hk₀ hnc_le hnc_pos hM_pr hM_rr hA_a hAa hn hms_r hm0_rate hW_orth hW_cond1 hW_cond2
  hSigma hα hX₀_meas hX₀_mean hX₀_int4 hε₀ hε₀_id hY₀ hβ_nc hU_r

private lemma prps_frobNormSq_ruvEstimate_sub_g_pop_isLittleOInProb {k : ℕ}
    (hk_pos : 1 ≤ k) (hk_k₀ : k ≤ k₀) :
    let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ)
    let W := fun q ↦ prpsStack (A_a q) (W_0 q)
    let Y := fun q ω ↦ prpsStack (A_a q) (Y_0 q ω)
    let B_r := fun q ω ↦ (safeFirstCols (U_r q ω) k)ᵀ * firstRows (W q)
    IsLittleOInProb μ l (fun q ω ↦ |frobNormSq (ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) -
        g_pop (n q) (W q) Sigma (B_r q ω)|)
      (fun q ↦ lambdaMinWithin hk₀ (isMappingMatrix_prpsMr (hM_pr q) (hM_rr q))
        (firstRows (W q)) * (n q : ℝ)) := by
  let hM_r := fun q ↦ isMappingMatrix_prpsMr (hM_pr q) (hM_rr q)
  let W := fun q ↦ prpsStack (A_a q) (W_0 q)
  let r_lam : ι → ℝ := fun q ↦ lambdaMinWithin hk₀ (hM_r q) (firstRows (W q))
  let B_r := fun q ω ↦ (safeFirstCols (U_r q ω) k)ᵀ * firstRows (W q)
  have hY := prps_Y_eq_LMM1 hA_a hAa hY₀
  have hε_op := prps_eps_op hk₀ hM_pr hM_rr hA_a hn hm0_rate hW_cond2 hX₀_meas hX₀_mean hX₀_int4
    hε₀ hε₀_id
  obtain ⟨_, _, hG_inv, hres_inv, _, herr_frob⟩ := prps_k_le_k0_bounds hk_pos hk_k₀ hnc_le hnc_pos
    hM_r hn hms_r hW_orth hW_cond1 hW_cond2 hSigma hα hε_op hY hβ_nc hU_r
  obtain ⟨C_W, hCW_pos, hW_ev⟩ := hW_cond1
  have hr_pos : ∀ᶠ q in l, 0 < r_lam q := hW_cond2.eventually (eventually_gt_atTop 0)
  have hW_ev' : ∀ᶠ q in l, ‖W q‖ ≤ Real.sqrt C_W * Real.sqrt (r_lam q) :=
    hW_ev.mono fun q hq ↦ by
      rw [lambdaMaxTotal_eq_sq_l2_opNorm] at hq
      exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans
        ((Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_mul hCW_pos.le _))
  have hW_norm : ∃ C_W > 0, ∀ᶠ q in l, ‖W q‖ ≤ Real.sqrt (C_W * r_lam q) :=
    ⟨C_W, hCW_pos, hW_ev'.mono fun _ hq ↦ hq.trans_eq (Real.sqrt_mul hCW_pos.le _).symm⟩
  have hB_bigO : IsBigOInProb μ l (fun q ω ↦ ‖B_r q ω‖) (fun q ↦ Real.sqrt (r_lam q)) :=
    isBigOInProb_of_le_const (C := Real.sqrt C_W) (by
      filter_upwards [hW_ev', hU_r] with q hWq hUq ω
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
      have hUk : ‖(safeFirstCols (U_r q ω) k)ᵀ‖ ≤ 1 := by
        rw [l2_opNorm_transpose]
        exact l2_opNorm_safeFirstCols_le_one_of_decomp (hUq ω)
      exact ((l2_opNorm_mul_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hUk)).trans
        ((l2_opNorm_firstRows_le (W q)).trans hWq))
  let lead : ∀ q, Ω q → ℝ := fun q ω ↦ frobNormSq (W q * (negControlSubmatrix (hnc_le q)
    (α q ω) * (negControlSubmatrix (hnc_le q) (α q ω))ᵀ) * (B_r q ω)ᵀ * (B_r q ω *
    (negControlSubmatrix (hnc_le q) (α q ω) * (negControlSubmatrix (hnc_le q) (α q ω))ᵀ) *
    (B_r q ω)ᵀ)⁻¹ * B_r q ω * α q ω)
  have hpop_abs : IsLittleOInProb μ l (fun q ω ↦ |lead q ω - g_pop (n q) (W q) Sigma (B_r q ω)|)
      (fun q ↦ r_lam q * (n q : ℝ)) :=
    (frobNormSq_leadingTerm_sub_g_pop_isLittleOInProb hnc_le hnc_pos hn hr_pos W hW_norm hα B_r
      hB_bigO hG_inv hres_inv).mono_le (C := 1)
      (Eventually.of_forall fun _ _ ↦ (abs_abs _).le.trans_eq (one_mul _).symm)
  refine (herr_frob.add hpop_abs).mono_le (C := 1) (Eventually.of_forall fun q ω ↦ ?_)
  rw [one_mul, abs_abs]
  exact (abs_sub_le _ (lead q ω) _).trans (le_abs_self _)

/-- **Theorem 5 (PRPS extension of Theorem 2)**: assuming full-matrix `λ_M(W) ≤ C_W λ_{m,r}`
(`hW_cond1`), simultaneously for all under-fitted dimensions `1 ≤ k < k₀`,
`frobNormSq (est k₀) - frobNormSq (est k)` is at least `(1/2) * λ_min(Σ) * λ_{m,r} * n` w.p. → 1. -/
theorem theorem5_prps_theorem2 :
    let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
    let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ)
    let W := fun q ↦ prpsStack (A_a q) (W_0 q)
    let Y := fun q ω ↦ prpsStack (A_a q) (Y_0 q ω)
    WithProbTendstoOne μ l fun q ω ↦
      ∀ k, 1 ≤ k → k < k₀ →
        (1 / 2) * hSigma.isHermitian.minEigenvalue *
          lambdaMinWithin hk₀ (isMappingMatrix_prpsMr (hM_pr q) (hM_rr q))
            (firstRows (W q)) * (n q : ℝ) ≤
          frobNormSq (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) -
            frobNormSq (ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) := by
  let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩; dsimp only
  let hM_r := fun q ↦ isMappingMatrix_prpsMr (hM_pr q) (hM_rr q)
  let hM_full := fun q ↦ isMappingMatrix_prpsM (hM_pr q) (hM_rr q) (s_nr := s_nr q)
  let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ)
  let W := fun q ↦ prpsStack (A_a q) (W_0 q)
  let Y := fun q ω ↦ prpsStack (A_a q) (Y_0 q ω)
  let r_lam := fun q ↦ lambdaMinWithin hk₀ (hM_r q) (firstRows (W q))
  have hY := prps_Y_eq_LMM1 hA_a hAa hY₀
  have hε_op := prps_eps_op hk₀ hM_pr hM_rr hA_a hn hm0_rate hW_cond2 hX₀_meas hX₀_mean hX₀_int4
    hε₀ hε₀_id
  have hk0_o : IsLittleOInProb μ l (fun q ω ↦ |frobNormSq (ruvEstimate (hnc_le q) (U q ω) k₀
      (Y q ω)) - (n q : ℝ) * (W q * Sigma * (W q)ᵀ).trace|)
      (fun q ↦ r_lam q * (n q : ℝ)) := by
    have hk0_pop := prps_frobNormSq_ruvEstimate_sub_g_pop_isLittleOInProb hk₀ hnc_le hnc_pos
      hM_pr hM_rr hA_a hAa hn hms_r hm0_rate hW_orth hW_cond2 hSigma hα hX₀_meas hX₀_mean
      hX₀_int4 hε₀ hε₀_id hY₀ hβ_nc hU_r hW_cond1 hk₀ le_rfl
    obtain ⟨hwp0, _, _, _, _, _⟩ := prps_k_le_k0_bounds hk₀ le_rfl hnc_le hnc_pos hM_r hn hms_r
      hW_orth hW_cond1 hW_cond2 hSigma hα hε_op hY hβ_nc hU_r
    refine hk0_pop.congr_withProb
      (hwp0.mono (Eventually.of_forall fun q ω ⟨_, _, hBSB, _, _⟩ ↦ ?_))
    have hdet := hBSB.det_pos; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
    rw [g_pop_k0_eq (n q) (W q) (isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hdet)
      (isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hdet)]
  have hper : ∀ k ∈ Finset.Ico 1 k₀, WithProbTendstoOne μ l fun q ω ↦
      (1 / 2) * hSigma.isHermitian.minEigenvalue * r_lam q * (n q : ℝ) ≤
        frobNormSq (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) -
          frobNormSq (ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) := by
    intro k hk_mem
    obtain ⟨hk_pos, hk_lt⟩ := Finset.mem_Ico.mp hk_mem
    have hk_o := prps_frobNormSq_ruvEstimate_sub_g_pop_isLittleOInProb hk₀ hnc_le hnc_pos
      hM_pr hM_rr hA_a hAa hn hms_r hm0_rate hW_orth hW_cond2 hSigma hα hX₀_meas hX₀_mean
      hX₀_int4 hε₀ hε₀_id hY₀ hβ_nc hU_r hW_cond1 hk_pos hk_lt.le
    obtain ⟨hwp, _, _, _, _, _⟩ := prps_k_le_k0_bounds hk_pos hk_lt.le hnc_le hnc_pos hM_r hn
      hms_r hW_orth hW_cond1 hW_cond2 hSigma hα hε_op hY hβ_nc hU_r
    have hrem_o : IsLittleOInProb μ l (fun q ω ↦
        (frobNormSq (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) -
          (n q : ℝ) * (W q * Sigma * (W q)ᵀ).trace) -
        (frobNormSq (ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) -
          g_pop (n q) (W q) Sigma ((safeFirstCols (U_r q ω) k)ᵀ * firstRows (W q))))
        (fun q ↦ r_lam q * (n q : ℝ)) :=
      (hk0_o.add hk_o).mono_le (C := 1) (Eventually.of_forall fun q ω ↦
        (abs_sub _ _).trans ((le_abs_self _).trans_eq (one_mul _).symm))
    refine (hwp.and (hrem_o.withProbTendstoOne_le (half_pos hSigma.minEigenvalue_pos))).mono ?_
    filter_upwards [hW_cond2.eventually (eventually_gt_atTop 0),
      hn.eventually (eventually_gt_atTop 0)] with q hlam hnq ω ⟨⟨_, _, hBSB, _, _⟩, hrem⟩
    have hgap := (g_pop_sub_ge hk₀ (n q) (hM_full q) (W q) hSigma
      ((Matrix.isUnit_iff_isUnit_det _).mp hBSB.isUnit)).2.2.2.2
    rw [lambdaMinWithin_prpsM_eq' hk₀ (hM_pr q) (hM_rr q)] at hgap
    have hpop_lb : hSigma.isHermitian.minEigenvalue * r_lam q * (n q : ℝ) ≤
        (n q : ℝ) * (W q * Sigma * (W q)ᵀ).trace -
          g_pop (n q) (W q) Sigma ((safeFirstCols (U_r q ω) k)ᵀ * firstRows (W q)) :=
      (calc hSigma.isHermitian.minEigenvalue * r_lam q * (n q : ℝ)
          = hSigma.isHermitian.minEigenvalue * 1 * r_lam q * (n q : ℝ) := by ring
        _ ≤ hSigma.isHermitian.minEigenvalue * ((k₀ : ℝ) - (k : ℝ)) * r_lam q * (n q : ℝ) := by
            have : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast hk_lt
            gcongr; exacts [hSigma.minEigenvalue_pos.le, by linarith]).trans hgap
    rw [abs_of_nonneg (mul_nonneg hlam.le (Nat.cast_nonneg _))] at hrem
    linarith [(abs_le.mp hrem).1]
  exact (WithProbTendstoOne.finset_all (Finset.Ico 1 k₀) hper).mono
    (Eventually.of_forall fun q ω h k hk1 hk_lt ↦ h k (Finset.mem_Ico.mpr ⟨hk1, hk_lt⟩))

/-- Explicit `min_{1 ≤ k < k₀}` (`Finset.inf'`) form of PRPS Theorem 2 when `2 ≤ k₀`. -/
theorem theorem5_prps_theorem2_inf (hk₀_ge2 : 2 ≤ k₀) :
    let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
    let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ)
    let W := fun q ↦ prpsStack (A_a q) (W_0 q)
    let Y := fun q ω ↦ prpsStack (A_a q) (Y_0 q ω)
    ∃ δ₁ > 0, WithProbTendstoOne μ l fun q ω ↦
      δ₁ * hSigma.isHermitian.minEigenvalue *
        lambdaMinWithin hk₀ (isMappingMatrix_prpsMr (hM_pr q) (hM_rr q))
          (firstRows (W q)) * (n q : ℝ) ≤
        (Finset.Ico 1 k₀).inf' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hk₀_ge2⟩⟩ fun k ↦
          frobNormSq (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) -
            frobNormSq (ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) := by
  let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
  exact ⟨1 / 2, by norm_num, (theorem5_prps_theorem2 hk₀ hnc_le hnc_pos hM_pr hM_rr hA_a hAa hn
    hms_r hm0_rate hW_orth hW_cond2 hSigma hα hX₀_meas hX₀_mean hX₀_int4 hε₀ hε₀_id hY₀ hβ_nc
    hU_r hW_cond1).mono (Eventually.of_forall fun _ _ h ↦ (Finset.le_inf'_iff _ _).mpr
      fun k hm ↦ h k (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2)⟩

/-- **Theorem 5 (PRPS extension of Corollary 1)**: assuming `λ_M(W) ≤ C_W λ_{m,r}` (`hW_cond1`),
any maximizer `k_hat` of `frobNormSq (ruvEstimate ...)` over `1 ≤ k ≤ K` (with `k₀ ≤ K`
eventually) satisfies `k₀ ≤ k_hat` with probability tending to `1`. -/
theorem theorem5_prps_corollary1 {K : ι → ℕ} (hK : ∀ᶠ q in l, k₀ ≤ K q) {k_hat : ∀ q, Ω q → ℕ}
    (hk_hat : WithProbTendstoOne μ l fun q ω ↦
      IsRuvDimMaximizer (hnc_le q)
        (blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ))
        (prpsStack (A_a q) (Y_0 q ω)) (K q) (k_hat q ω)) :
    WithProbTendstoOne μ l fun q ω ↦ k₀ ≤ k_hat q ω := by
  let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
  have hthm2 := theorem5_prps_theorem2 hk₀ hnc_le hnc_pos hM_pr hM_rr hA_a hAa hn hms_r hm0_rate
    hW_orth hW_cond2 hSigma hα hX₀_meas hX₀_mean hX₀_int4 hε₀ hε₀_id hY₀ hβ_nc hU_r hW_cond1
  dsimp only at hthm2
  refine corollary1_of_underestimation_gap hk₀ hnc_le hK hk_hat (hthm2.mono ?_)
  filter_upwards [hW_cond2.eventually (eventually_gt_atTop 0),
    hn.eventually (eventually_gt_atTop 0)] with q hlam hnq ω h k hk1 hk_lt
  exact (mul_pos (mul_pos (mul_pos (by norm_num) hSigma.minEigenvalue_pos) hlam)
    (Nat.cast_pos.mpr hnq)).trans_le (h k hk1 hk_lt)

/-- PRPS Corollary 1 specialized to the canonical maximizer `ruvDimHat`. -/
theorem theorem5_prps_corollary1_ruvDimHat {K : ι → ℕ} (hK : ∀ᶠ q in l, k₀ ≤ K q) :
    let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ)
    let Y := fun q ω ↦ prpsStack (A_a q) (Y_0 q ω)
    WithProbTendstoOne μ l fun q ω ↦ k₀ ≤ ruvDimHat (hnc_le q) (U q ω) (Y q ω) (K q) :=
  theorem5_prps_corollary1 hk₀ hnc_le hnc_pos hM_pr hM_rr hA_a hAa hn hms_r hm0_rate hW_orth
    hW_cond2 hSigma hα hX₀_meas hX₀_mean hX₀_int4 hε₀ hε₀_id hY₀ hβ_nc hU_r hW_cond1 hK
    (WithProbTendstoOne.eventually_forall (hK.mono fun q hq _ ↦
      ruvDimHat_isRuvDimMaximizer (hnc_le q) _ _ (hk₀.trans_le hq)))

end PRPSFullWTheorems2AndCor1

/-! ### 4. PRPS Extensions of Theorem 3, Corollary 2, and Theorem 4 -/

section PRPSTheorems3And4AndCor2

variable (hξrc_pd : WithProbTendstoOne μ l fun q ω ↦
    let W_r := firstRows (prpsStack (A_a q) (W_0 q))
    let ε_rc := negControlSubmatrix (hnc_le q) (firstRows (prpsStack (A_a q) (ε_0 q ω)))
    let ξ_rc := W_r * negControlSubmatrix (hnc_le q) (α q ω) + ε_rc
    (ξ_rc * ξ_rcᵀ).PosDef)
  (hadd_cond : IsBigOInProb μ l (fun q ω ↦
    let W_r := firstRows (prpsStack (A_a q) (W_0 q))
    let ε_r := firstRows (prpsStack (A_a q) (ε_0 q ω))
    let ξ_rc := W_r * negControlSubmatrix (hnc_le q) (α q ω) + negControlSubmatrix (hnc_le q) ε_r
    let ξ_rd := W_r * nonControlSubmatrix (hnc_le q) (α q ω) + nonControlSubmatrix (hnc_le q) ε_r
    ‖(CFC.sqrt (ξ_rc * ξ_rcᵀ))⁻¹ * (ξ_rd * ξ_rdᵀ) * (CFC.sqrt (ξ_rc * ξ_rcᵀ))⁻¹‖)
    (fun _ ↦ 1))

section PRPSTheorem4Branch

include hk₀ hnc_le hnc_pos hM_pr hM_rr hA_a hAa hn hms_r hm0_rate hW_orth hWr_cond1 hW_cond2
  hSigma hα hX₀_meas hX₀_mean hX₀_int4 hε₀ hε₀_id hY₀ hβ_nc hU_r

private lemma prps_theorem4_under_k_branch {k : ℕ} (hk_pos : 1 ≤ k) (hk_lt : k < k₀)
    {δ : ℝ} (hδ : 0 < δ) :
    let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ)
    let W := fun q ↦ prpsStack (A_a q) (W_0 q)
    let Y := fun q ω ↦ prpsStack (A_a q) (Y_0 q ω)
    WithProbTendstoOne μ l fun q ω ↦
      frobNormSq (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) ≤
        frobNormSq (ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) →
      ‖ruvEstimate (hnc_le q) (U q ω) k (Y q ω) - W q * α q ω‖ ≤ δ * ‖W q * α q ω‖ := by
  let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩; dsimp only
  let hM_r := fun q ↦ isMappingMatrix_prpsMr (hM_pr q) (hM_rr q)
  let W := fun q ↦ prpsStack (A_a q) (W_0 q)
  let W_r := fun q ↦ firstRows (W q)
  let Y := fun q ω ↦ prpsStack (A_a q) (Y_0 q ω)
  let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ)
  let r_lam : ι → ℝ := fun q ↦ lambdaMinWithin hk₀ (hM_r q) (W_r q)
  let w_lam : ι → ℝ := fun q ↦ ‖W q‖ ^ 2
  let α_c := fun q ω ↦ negControlSubmatrix (hnc_le q) (α q ω)
  let A_c := fun q ω ↦ α_c q ω * (α_c q ω)ᵀ
  let B_r := fun (j : ℕ) q ω ↦ (safeFirstCols (U_r q ω) j)ᵀ * W_r q
  let G_r := fun (j : ℕ) q ω ↦ B_r j q ω * A_c q ω * (B_r j q ω)ᵀ
  let lead := fun (j : ℕ) q ω ↦ W q * A_c q ω * (B_r j q ω)ᵀ * (G_r j q ω)⁻¹ * B_r j q ω * α q ω
  have hY := prps_Y_eq_LMM1 hA_a hAa hY₀
  have hε_op := prps_eps_op hk₀ hM_pr hM_rr hA_a hn hm0_rate hW_cond2 hX₀_meas hX₀_mean hX₀_int4
    hε₀ hε₀_id
  have hr_pos : ∀ᶠ q in l, 0 < r_lam q := hW_cond2.eventually (eventually_gt_atTop 0)
  have hw_nn : ∀ᶠ q in l, 0 ≤ w_lam q := Eventually.of_forall fun _ ↦ sq_nonneg _
  have hW_self : ∃ C > 0, ∀ᶠ q in l, ‖W q‖ ≤ Real.sqrt (C * w_lam q) :=
    ⟨1, one_pos, Eventually.of_forall fun q ↦ by rw [one_mul, Real.sqrt_sq (norm_nonneg _)]⟩
  have ⟨C_W, hCW_pos, hWr_ev⟩ := hWr_cond1
  have hB_bigO : ∀ j : ℕ,
      IsBigOInProb μ l (fun q ω ↦ ‖B_r j q ω‖) (fun q ↦ Real.sqrt (r_lam q)) := fun j ↦
    isBigOInProb_of_le_const (C := Real.sqrt C_W) (by
      filter_upwards [hWr_ev, hU_r] with q hWq hUq ω
      rw [lambdaMaxTotal_eq_sq_l2_opNorm] at hWq
      have hWr_le : ‖W_r q‖ ≤ Real.sqrt C_W * Real.sqrt (r_lam q) :=
        (Real.sqrt_sq (norm_nonneg _)).symm.le.trans
          ((Real.sqrt_le_sqrt hWq).trans_eq (Real.sqrt_mul hCW_pos.le _))
      have hUk : ‖(safeFirstCols (U_r q ω) j)ᵀ‖ ≤ 1 := by
        rw [l2_opNorm_transpose]; exact l2_opNorm_safeFirstCols_le_one_of_decomp (hUq ω)
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
      exact ((l2_opNorm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hUk)).trans
        hWr_le)
  obtain ⟨_, _, hG_k, hGd_k, herr_op_k, herr_frob_k⟩ := prps_k_le_k0_bounds_of_wr hk_pos hk_lt.le
    hnc_le hnc_pos hM_r hn hms_r hW_orth hWr_cond1 hW_cond2 hSigma hα hε_op hY hβ_nc hU_r
  obtain ⟨hwp_0, _, hG_0, hGd_0, _, herr_frob_0⟩ := prps_k_le_k0_bounds_of_wr hk₀ le_rfl hnc_le
    hnc_pos hM_r hn hms_r hW_orth hWr_cond1 hW_cond2 hSigma hα hε_op hY hβ_nc hU_r
  have hest_pop_k : IsLittleOInProb μ l (fun q ω ↦
      frobNormSq (ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) -
        g_pop (n q) (W q) Sigma (B_r k q ω)) (fun q ↦ w_lam q * (n q : ℝ)) := by
    have hpop_k := frobNormSq_leadingTerm_sub_g_pop_with_w_isLittleOInProb hnc_le hnc_pos hn hr_pos
      hw_nn W hW_self hα (B_r k) (hB_bigO k) hG_k hGd_k
    have herr_k' : IsLittleOInProb μ l (fun q ω ↦
        frobNormSq (ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) - frobNormSq (lead k q ω))
        (fun q ↦ w_lam q * (n q : ℝ)) :=
      herr_frob_k.mono_le (C := 1) (Eventually.of_forall fun _ _ ↦ by rw [one_mul, abs_abs])
    exact (herr_k'.add hpop_k).congr_withProb (WithProbTendstoOne.eventually_forall
      (Eventually.of_forall fun _ _ ↦ by dsimp only [lead]; ring))
  have hk0_tr : IsLittleOInProb μ l (fun q ω ↦
      frobNormSq (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) -
        (n q : ℝ) * (W q * Sigma * (W q)ᵀ).trace) (fun q ↦ w_lam q * (n q : ℝ)) := by
    have hpop_0 := frobNormSq_leadingTerm_sub_g_pop_with_w_isLittleOInProb hnc_le hnc_pos hn hr_pos
      hw_nn W hW_self hα (B_r k₀) (hB_bigO k₀) hG_0 hGd_0
    have herr_0' : IsLittleOInProb μ l (fun q ω ↦
        frobNormSq (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) - frobNormSq (lead k₀ q ω))
        (fun q ↦ w_lam q * (n q : ℝ)) :=
      herr_frob_0.mono_le (C := 1) (Eventually.of_forall fun _ _ ↦ by rw [one_mul, abs_abs])
    have hest_pop_0 : IsLittleOInProb μ l (fun q ω ↦
        frobNormSq (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)) -
          g_pop (n q) (W q) Sigma (B_r k₀ q ω)) (fun q ↦ w_lam q * (n q : ℝ)) :=
      (herr_0'.add hpop_0).congr_withProb (WithProbTendstoOne.eventually_forall
        (Eventually.of_forall fun _ _ ↦ by dsimp only [lead]; ring))
    refine hest_pop_0.congr_withProb (hwp_0.mono (Eventually.of_forall fun q ω
        ⟨_, _, hBSB, _, _⟩ ↦ ?_))
    have hdet := hBSB.det_pos; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
    rw [g_pop_k0_eq (n q) (W q) (isUnit_iff_ne_zero.mpr fun h0 ↦ by
        dsimp only [B_r, W_r, W] at h0; simp [h0] at hdet)
      (isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hdet)]
  have hlead_Wα := frobNormSq_leadingTerm_sub_W_mul_alpha_isLittleOInProb hnc_le hnc_pos hn hr_pos
    hw_nn W hW_self hα (B_r k) (hB_bigO k) hG_k hGd_k
  have hcomb : IsLittleOInProb μ l (fun q ω ↦ frobNormSq (lead k q ω - W q * α q ω) +
      (frobNormSq (ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) -
        frobNormSq (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω))))
      (fun q ↦ w_lam q * (n q : ℝ)) :=
    ((hlead_Wα.sub hk0_tr).add hest_pop_k).congr_withProb (WithProbTendstoOne.eventually_forall
      (Eventually.of_forall fun _ _ ↦ by dsimp only [lead]; ring))
  let smin := hSigma.isHermitian.minEigenvalue
  have hsmin_pos : 0 < smin := hSigma.minEigenvalue_pos
  let c_norm : ℝ := (δ / 2) ^ 2 * (smin / 2)
  have hc_pos : 0 < c_norm := mul_pos (sq_pos_of_pos (half_pos hδ)) (half_pos hsmin_pos)
  have hWα := opNorm_W_mul_alpha_bounds_general hk₀ (W := W) hn hSigma hα
  have herr_op_s := herr_op_k.withProbTendstoOne_le
    (mul_pos (half_pos hδ) (Real.sqrt_pos.mpr (half_pos hsmin_pos)))
  refine ((hcomb.withProbTendstoOne_le hc_pos).and (herr_op_s.and hWα.2)).mono ?_
  filter_upwards with q ω ⟨hcb, herr_op_bd, hWα_bd⟩ hbc
  have hwn_nn : 0 ≤ w_lam q * (n q : ℝ) := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  rw [abs_of_nonneg hwn_nn] at hcb
  have hlead_frob_le : frobNormSq (lead k q ω - W q * α q ω) ≤ c_norm * (w_lam q * (n q : ℝ)) :=
    calc frobNormSq (lead k q ω - W q * α q ω)
        ≤ frobNormSq (lead k q ω - W q * α q ω) +
            (frobNormSq (ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) -
              frobNormSq (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω))) :=
          le_add_of_nonneg_right (sub_nonneg.mpr hbc)
      _ ≤ |frobNormSq (lead k q ω - W q * α q ω) +
            (frobNormSq (ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) -
              frobNormSq (ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω)))| := le_abs_self _
      _ ≤ c_norm * (w_lam q * (n q : ℝ)) := hcb
  have hlead_sq_eq : c_norm * (w_lam q * (n q : ℝ)) =
      ((δ / 2) * Real.sqrt (smin / 2) * (‖W q‖ * Real.sqrt (n q : ℝ))) ^ 2 := by
    dsimp only [c_norm, w_lam]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (half_pos hsmin_pos).le,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  have hlead_op_le : ‖lead k q ω - W q * α q ω‖ ≤
      (δ / 2) * Real.sqrt (smin / 2) * (‖W q‖ * Real.sqrt (n q : ℝ)) :=
    (l2_opNorm_le_sqrt_frobNormSq _).trans ((Real.sqrt_le_sqrt (hlead_frob_le.trans_eq
      hlead_sq_eq)).trans_eq (Real.sqrt_sq (by positivity)))
  have herr_op_le : ‖ruvEstimate (hnc_le q) (U q ω) k (Y q ω) - lead k q ω‖ ≤
      (δ / 2) * Real.sqrt (smin / 2) * (‖W q‖ * Real.sqrt (n q : ℝ)) := by
    dsimp only [W, U, Y, lead, G_r, B_r, A_c, α_c, W_r] at herr_op_bd ⊢
    simpa only [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)), mul_assoc] using herr_op_bd
  have htri : ‖ruvEstimate (hnc_le q) (U q ω) k (Y q ω) - W q * α q ω‖ ≤
      ‖ruvEstimate (hnc_le q) (U q ω) k (Y q ω) - lead k q ω‖ +
        ‖lead k q ω - W q * α q ω‖ := by
    simpa only [sub_add_sub_cancel] using
      norm_add_le (ruvEstimate (hnc_le q) (U q ω) k (Y q ω) - lead k q ω)
        (lead k q ω - W q * α q ω)
  have hbd_scale : ‖ruvEstimate (hnc_le q) (U q ω) k (Y q ω) - W q * α q ω‖ ≤
      δ * (Real.sqrt (smin / 2) * (‖W q‖ * Real.sqrt (n q : ℝ))) := by linarith
  exact hbd_scale.trans (mul_le_mul_of_nonneg_left hWα_bd hδ.le)

end PRPSTheorem4Branch

include hk₀ hnc_le hnc_pos hM_pr hM_rr hA_a hAa hn hms_r hm0_rate hW_orth hWr_cond1 hW_cond2
  hSigma hα hX₀_meas hX₀_mean hX₀_int4 hε₀ hε₀_id hY₀ hβ_nc hU_r hξrc_pd hadd_cond

/-- **Theorem 5 (PRPS uniform Theorem 3)**: under PRPS conditions `(i)–(v)` plus `1_mᵀ W = 0`,
`λ_{M,r} = O(λ_{m,r})` (`hWr_cond1`), `m₀ / (λ_{m,r} n) → 0`, and `(ξ_rc ξ_rcᵀ).PosDef` w.p. → 1,
`ruvEstimate (hnc_le q) (U q ω) k (Y q ω)` approximates `W q * α q ω` simultaneously over all
`k₀ ≤ k ≤ m_r q - s_r q`. -/
theorem theorem5_prps_theorem3_uniform :
    let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ)
    let W := fun q ↦ prpsStack (A_a q) (W_0 q)
    let Y := fun q ω ↦ prpsStack (A_a q) (Y_0 q ω)
    ∀ δ : ℝ, 0 < δ → WithProbTendstoOne μ l fun q ω ↦
      ∀ k, k₀ ≤ k → k ≤ (m_pa q + m_rr q) - (s_pr q + s_rr q) →
        ‖ruvEstimate (hnc_le q) (U q ω) k (Y q ω) - W q * α q ω‖ ≤ δ * ‖W q * α q ω‖ := by
  dsimp only; let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
  let M_r := fun q ↦ prpsMr (M_pr q) (M_rr q)
  let hM_r := fun q ↦ isMappingMatrix_prpsMr (hM_pr q) (hM_rr q)
  let W := fun q ↦ prpsStack (A_a q) (W_0 q)
  let W_r := fun q ↦ firstRows (W q)
  let ε := fun q ω ↦ prpsStack (A_a q) (ε_0 q ω)
  let ε_r := fun q ω ↦ firstRows (ε q ω)
  let Y := fun q ω ↦ prpsStack (A_a q) (Y_0 q ω)
  let Y_r := fun q ω ↦ firstRows (Y q ω)
  let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ)
  let sr : ι → ℝ := fun q ↦ ‖W q‖ * Real.sqrt (n q : ℝ)
  have hsr_nn : ∀ᶠ q in l, 0 ≤ sr q :=
    Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  let Y_c := fun q ω ↦ negControlSubmatrix (hnc_le q) (Y q ω)
  let Y_rc := fun q ω ↦ negControlSubmatrix (hnc_le q) (Y_r q ω)
  let Y_rd := fun q ω ↦ nonControlSubmatrix (hnc_le q) (Y_r q ω)
  let α_c := fun q ω ↦ negControlSubmatrix (hnc_le q) (α q ω)
  let α_d := fun q ω ↦ nonControlSubmatrix (hnc_le q) (α q ω)
  let ε_c := fun q ω ↦ negControlSubmatrix (hnc_le q) (ε q ω)
  let ε_rc := fun q ω ↦ negControlSubmatrix (hnc_le q) (ε_r q ω)
  let ε_rd := fun q ω ↦ nonControlSubmatrix (hnc_le q) (ε_r q ω)
  let ξ_rc := fun q ω ↦ W_r q * α_c q ω + ε_rc q ω
  let ξ_rd := fun q ω ↦ W_r q * α_d q ω + ε_rd q ω
  let Z := fun q ω ↦ centeringPerp ((m_pa q + m_rr q) + s_nr q) * Y_c q ω
  let E_z := fun q ω ↦ centeringPerp ((m_pa q + m_rr q) + s_nr q) * ε_c q ω
  let P₀ := fun q ω ↦ projMat ((Y_rc q ω)ᵀ * safeFirstCols (U_r q ω) k₀)
  let Q₀ := fun q ω ↦ crossProjMat (Y_rc q ω) (Y_rd q ω) (safeFirstCols (U_r q ω) k₀)
  let R₀ := fun q ω ↦ ‖ruvEstimate (hnc_le q) (U q ω) k₀ (Y q ω) - W q * α q ω‖
  let RP₀ := fun q ω ↦ ‖Z q ω * P₀ q ω - W q * α_c q ω‖
  let RQ₀ := fun q ω ↦ ‖Z q ω * Q₀ q ω - W q * α_d q ω‖
  let D := fun q ω ↦ Z q ω * (Z q ω)ᵀ - (Z q ω * P₀ q ω) * (Z q ω * P₀ q ω)ᵀ
  let RP := fun q ω ↦ Real.sqrt ‖D q ω‖
  let Cadd := fun q ω ↦
    ‖(CFC.sqrt (ξ_rc q ω * (ξ_rc q ω)ᵀ))⁻¹ * (ξ_rd q ω * (ξ_rd q ω)ᵀ) *
      (CFC.sqrt (ξ_rc q ω * (ξ_rc q ω)ᵀ))⁻¹‖
  let RQ := fun q ω ↦ Real.sqrt (Cadd q ω) * RP q ω
  have hY := prps_Y_eq_LMM1 hA_a hAa hY₀
  have hYr := prps_Y_r_eq hA_a hAa hY₀
  have hε_op := prps_eps_op hk₀ hM_pr hM_rr hA_a hn hm0_rate hW_cond2 hX₀_meas hX₀_mean hX₀_int4
    hε₀ hε₀_id
  have hε_sr : IsLittleOInProb μ l (fun q ω ↦ ‖ε q ω‖) sr :=
    hε_op.mono (C := 1) (Eventually.of_forall fun q ↦ by
      have hlam_nn := lambdaMinWithin_nonneg hk₀ (hM_r q) (W_r q)
      have hlam_le := (lambdaMinWithin_firstRows_le_lambdaMaxTotal hk₀ (hM_r q) (W q)).trans_eq
        (lambdaMaxTotal_eq_sq_l2_opNorm hk₀ (W q))
      rw [one_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)), Real.sqrt_mul hlam_nn]
      exact mul_le_mul_of_nonneg_right
        ((Real.sqrt_le_sqrt hlam_le).trans_eq (Real.sqrt_sq (norm_nonneg _)))
        (Real.sqrt_nonneg _))
  have hWα := opNorm_W_mul_alpha_bounds_general hk₀ (W := W) hn hSigma hα
  have hWαc_bigO : IsBigOInProb μ l (fun q ω ↦ ‖W q * α_c q ω‖) sr :=
    isBigO_nn hWα.1 (Eventually.of_forall fun _ _ ↦ norm_nonneg _)
      (Eventually.of_forall fun q ω ↦ by
        rw [← negControlSubmatrix_mul_eq (hnc_le q)]
        exact l2_opNorm_negControlSubmatrix_le (hnc_le q) _)
  have hEz_o : IsLittleOInProb μ l (fun q ω ↦ ‖E_z q ω‖) sr :=
    isLittleO_nn hε_sr (Eventually.of_forall fun _ _ ↦ norm_nonneg _) (by
      filter_upwards [hms_r.eventually (eventually_ge_atTop k₀)] with q hqm ω
      have hm_pos : 0 < (m_pa q + m_rr q) + s_nr q := lt_of_lt_of_le hk₀ (by omega)
      exact (l2_opNorm_mul_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (l2_opNorm_centeringPerp_le_one hm_pos)).trans
          (l2_opNorm_negControlSubmatrix_le (hnc_le q) _)))
  have hR₀_o : IsLittleOInProb μ l R₀ sr :=
    prps_k0_ruvEstimate_sub_isLittleOInProb hk₀ hnc_le hnc_pos hM_r hn hms_r hW_orth hWr_cond1
      hW_cond2 hSigma hα hε_op hY hβ_nc hU_r
  have hRP₀_o : IsLittleOInProb μ l RP₀ sr :=
    prps_k0_centeringPerp_Yc_P0_sub_isLittleOInProb hk₀ hnc_le hnc_pos hM_r hn hms_r hW_orth
      hWr_cond1 hW_cond2 hSigma hα hε_op hY hβ_nc hU_r
  have hRQ₀_o : IsLittleOInProb μ l RQ₀ sr :=
    prps_k0_centeringPerp_Yc_Q0_sub_isLittleOInProb hk₀ hnc_le hnc_pos hM_r hn hms_r hW_orth
      hWr_cond1 hW_cond2 hSigma hα hε_op hY hβ_nc hU_r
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
    isLittleO_sqrt_of_sq (Eventually.of_forall fun _ _ ↦ norm_nonneg _) hsr_nn hD_o
  have hRQ_o : IsLittleOInProb μ l RQ sr := by
    simpa only [one_mul] using (isBigO_sqrt_one_of_isBigO_one hadd_cond).mul_isLittleOInProb hRP_o
  let Rall := fun q ω ↦ R₀ q ω + RP₀ q ω + RP q ω + RQ₀ q ω + RQ q ω
  have hRall_o : IsLittleOInProb μ l Rall sr :=
    (((hR₀_o.add hRP₀_o).add hRP_o).add hRQ₀_o).add hRQ_o
  have hbound_wp : WithProbTendstoOne μ l fun q ω ↦
      ∀ k, k₀ ≤ k → k ≤ (m_pa q + m_rr q) - (s_pr q + s_rr q) →
        ‖ruvEstimate (hnc_le q) (U q ω) k (Y q ω) - W q * α q ω‖ ≤ Rall q ω := by
    refine hξrc_pd.mono ?_
    filter_upwards [hms_r.eventually (eventually_ge_atTop k₀), hYr, hβ_nc, hU_r]
      with q hk₀_ms hYrq hβq hUq ω hxic k hk₀k hk_ms
    have hRP0_nn : 0 ≤ RP₀ q ω := norm_nonneg _
    have hRP_nn : 0 ≤ RP q ω := Real.sqrt_nonneg _
    have hRQ0_nn : 0 ≤ RQ₀ q ω := norm_nonneg _
    have hRQ_nn : 0 ≤ RQ q ω := mul_nonneg (Real.sqrt_nonneg _) hRP_nn
    have hR0_nn : 0 ≤ R₀ q ω := norm_nonneg _
    rcases eq_or_lt_of_le hk₀k with rfl | _
    · change R₀ q ω ≤ Rall q ω; dsimp only [Rall]; linarith
    · have hk_r : k ≤ m_pa q + m_rr q := le_trans hk_ms (Nat.sub_le _ _)
      have hk₀_r : k₀ ≤ m_pa q + m_rr q := le_trans hk₀k hk_r
      have hξ_sub : negControlSubmatrix (hnc_le q) (W_r q * α q ω + ε_r q ω) = ξ_rc q ω := by
        ext i j; simp [ξ_rc, α_c, ε_rc, negControlSubmatrix_eq, Matrix.mul_apply]
      have hd_all : ∀ j : Fin (m_pa q + m_rr q),
          j.1 < (m_pa q + m_rr q) - (s_pr q + s_rr q) → 0 < d_r q ω j :=
        pos_eigenvalues_of_repPerp_and_posDef_gram (hnc_le q) (hM_r q)
          ((hYrq ω).trans (add_assoc _ _ _)) (hξ_sub ▸ hxic) (hUq ω)
      have hd_k : ∀ j : Fin k, 0 < d_r q ω ⟨j.1, lt_of_lt_of_le j.2 hk_r⟩ := fun j ↦
        hd_all ⟨j.1, lt_of_lt_of_le j.2 hk_r⟩ (lt_of_lt_of_le j.2 hk_ms)
      let U_rk := firstCols (U_r q ω) hk_r
      let U_r0 := firstCols (U_r q ω) (hk₀k.trans hk_r)
      let Λ := schurCols (Y_rc q ω) U_r0 (extraCols (U_r q ω) (k₀ := k₀) hk_r)
      have hUrk_ones : U_rkᵀ * onesCol (m_pa q + m_rr q) = 0 :=
        firstCols_transpose_mul_onesCol (hM_r q) (Y_r q ω) (hUq ω) hk_r hd_k
      have hUrk_M : U_rkᵀ * M_r q = 0 :=
        firstCols_transpose_mul_mapping (hM_r q) (Y_r q ω) (hUq ω) hk_r hd_k
      have hYrc_eq : Y_rc q ω = onesCol (m_pa q + m_rr q) *
          negControlSubmatrix (hnc_le q) (mu q) + ξ_rc q ω :=
        negControlSubmatrix_Y_eq' (hnc_le q) (hYrq ω) hβq
      have hYrd_eq : Y_rd q ω = onesCol (m_pa q + m_rr q) *
          nonControlSubmatrix (hnc_le q) (mu q) + M_r q * firstRows (prpsX (X_pr q) (X_0 q)) *
            nonControlSubmatrix (hnc_le q) (beta q) + ξ_rd q ω :=
        nonControlSubmatrix_Y_eq' (hnc_le q) (hYrq ω)
      have hGk_pd : (U_rkᵀ * Y_rc q ω * (Y_rc q ω)ᵀ * U_rk).PosDef :=
        posDef_gram_of_isOrthonormalCols hYrc_eq hxic
          ((hUq ω).isOrthonormalCols_firstCols hk_r) hUrk_ones
      obtain ⟨hQ₀₀, hSΛ⟩ := (posDef_gram_firstCols_iff hk₀k hk_r (Y_rc q ω) (U_r q ω)).mp hGk_pd
      have hP0_eq : projMat ((Y_rc q ω)ᵀ * U_r0) = P₀ q ω := by
        dsimp only [P₀, U_r0]; rw [safeFirstCols_eq_of_le hk₀_r]
      have hQ0_eq : crossProjMat (Y_rc q ω) (Y_rd q ω) U_r0 = Q₀ q ω := by
        dsimp only [Q₀, U_r0]; rw [safeFirstCols_eq_of_le hk₀_r]
      obtain ⟨hP_decomp, hQ_decomp⟩ :=
        schur_proj_and_Q_decomp hk₀k (Y_d := Y_rd q ω) hk_r (Y_rc q ω) (U_r q ω) hQ₀₀ hSΛ
      rw [hP0_eq] at hP_decomp; rw [hQ0_eq] at hQ_decomp
      have hP_prop := projMat_symm_idempotent_norm_le_one (Z := (Y_rc q ω)ᵀ * U_rk) (by
        simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
          hGk_pd)
      have hP0_prop := projMat_symm_idempotent_norm_le_one (Z := (Y_rc q ω)ᵀ * U_r0) (by
        simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
          hQ₀₀)
      have hPL_prop := projMat_symm_idempotent_norm_le_one (Z := (Y_rc q ω)ᵀ * Λ) (by
        simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using hSΛ)
      obtain ⟨_, _, h0L, hL0⟩ := schur_orthogonality_and_complement (Y_rc q ω) U_r0
        (extraCols (U_r q ω) (k₀ := k₀) hk_r) hQ₀₀
      rw [hP0_eq] at h0L hL0
      have hPL_sq : ‖Z q ω * projMat ((Y_rc q ω)ᵀ * Λ)‖ ^ 2 ≤ ‖D q ω‖ :=
        l2_opNorm_sq_mul_projMat_Lambda_le (Z q ω) hP_prop.1 hP_prop.2.1
          (by simpa only [P₀, U_r0, safeFirstCols_eq_of_le hk₀_r] using hP0_prop.1) hPL_prop.1
          hP_decomp h0L hL0
      have hPL_le : ‖Z q ω * projMat ((Y_rc q ω)ᵀ * Λ)‖ ≤ RP q ω :=
        (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt hPL_sq)
      have hQL_sq : ‖Z q ω * crossProjMat (Y_rc q ω) (Y_rd q ω) Λ‖ ^ 2 ≤
          Cadd q ω * ‖Z q ω * projMat ((Y_rc q ω)ᵀ * Λ)‖ ^ 2 :=
        l2_opNorm_sq_mul_crossProjMat_le hk₀k hk_r (Z q ω) hUrk_ones hUrk_M hYrc_eq hYrd_eq hxic
      have hQL_le : ‖Z q ω * crossProjMat (Y_rc q ω) (Y_rd q ω) Λ‖ ≤ RQ q ω := by
        calc ‖Z q ω * crossProjMat (Y_rc q ω) (Y_rd q ω) Λ‖
            = Real.sqrt (‖Z q ω * crossProjMat (Y_rc q ω) (Y_rd q ω) Λ‖ ^ 2) :=
              (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (Cadd q ω * ‖Z q ω * projMat ((Y_rc q ω)ᵀ * Λ)‖ ^ 2) :=
              Real.sqrt_le_sqrt hQL_sq
          _ = Real.sqrt (Cadd q ω) * ‖Z q ω * projMat ((Y_rc q ω)ᵀ * Λ)‖ := by
              rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
          _ ≤ RQ q ω := mul_le_mul_of_nonneg_left hPL_le (Real.sqrt_nonneg _)
      have hred := prps_negControl_nonControl_ruvEstimate (hnc_le q) hk_r (hUq ω)
      have hnc_err : ‖negControlSubmatrix (hnc_le q)
          (ruvEstimate (hnc_le q) (U q ω) k (Y q ω) - W q * α q ω)‖ ≤ RP₀ q ω + RP q ω := by
        rw [negControlSubmatrix_sub_eq, hred.1, negControlSubmatrix_mul_eq]
        change ‖Z q ω * projMat ((Y_rc q ω)ᵀ * U_rk) - W q * α_c q ω‖ ≤ _
        rw [hP_decomp, Matrix.mul_add,
          show Z q ω * P₀ q ω + Z q ω * projMat ((Y_rc q ω)ᵀ * Λ) - W q * α_c q ω =
            (Z q ω * P₀ q ω - W q * α_c q ω) + Z q ω * projMat ((Y_rc q ω)ᵀ * Λ) by abel]
        exact (norm_add_le _ _).trans (add_le_add le_rfl hPL_le)
      have hnd_err : ‖nonControlSubmatrix (hnc_le q)
          (ruvEstimate (hnc_le q) (U q ω) k (Y q ω) - W q * α q ω)‖ ≤ RQ₀ q ω + RQ q ω := by
        rw [nonControlSubmatrix_sub_eq, hred.2, nonControlSubmatrix_mul_eq]
        change ‖Z q ω * crossProjMat (Y_rc q ω) (Y_rd q ω) U_rk - W q * α_d q ω‖ ≤ _
        rw [hQ_decomp, Matrix.mul_add,
          show Z q ω * Q₀ q ω + Z q ω * crossProjMat (Y_rc q ω) (Y_rd q ω) Λ - W q * α_d q ω =
            (Z q ω * Q₀ q ω - W q * α_d q ω) + Z q ω * crossProjMat (Y_rc q ω) (Y_rd q ω) Λ by
            abel]
        exact (norm_add_le _ _).trans (add_le_add le_rfl hQL_le)
      have htot := (l2_opNorm_le_negControl_add_nonControl (hnc_le q) _).trans
        (add_le_add hnc_err hnd_err)
      dsimp only [Rall]; linarith
  intro δ hδ
  have hc : 0 < Real.sqrt (hSigma.isHermitian.minEigenvalue / 2) :=
    Real.sqrt_pos.mpr (half_pos hSigma.minEigenvalue_pos)
  refine (hbound_wp.and ((hRall_o.withProbTendstoOne_le (mul_pos hδ hc)).and hWα.2)).mono ?_
  filter_upwards [hsr_nn] with q hqr ω ⟨hbd, hR, hT⟩ k hk₀k hk_ms
  have hR_le : Rall q ω ≤ δ * Real.sqrt (hSigma.isHermitian.minEigenvalue / 2) * sr q := by
    have hRall_nn : 0 ≤ Rall q ω := by
      dsimp only [Rall]
      exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (Real.sqrt_nonneg _)) (norm_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    simpa only [abs_of_nonneg hRall_nn, abs_of_nonneg hqr] using hR
  dsimp only [sr] at hR_le
  exact (hbd k hk₀k hk_ms).trans (hR_le.trans (by nlinarith))

/-- **Theorem 5 (PRPS deterministic sequence `k₀ ≤ k_N ≤ m_r - s_r`)**: for any sequence `k_N`
eventually in `[k₀, m_r - s_r]`, PRPS `ruvEstimate` achieves `ApproxUnwantedVariation`. -/
theorem theorem5_prps_theorem3_seq (k_N : ι → ℕ)
    (hk_N : ∀ᶠ q in l, k₀ ≤ k_N q ∧ k_N q ≤ (m_pa q + m_rr q) - (s_pr q + s_rr q)) :
    let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ)
    let W := fun q ↦ prpsStack (A_a q) (W_0 q)
    let Y := fun q ω ↦ prpsStack (A_a q) (Y_0 q ω)
    ApproxUnwantedVariation μ l
      (fun q ω ↦ ruvEstimate (hnc_le q) (U q ω) (k_N q) (Y q ω)) (fun q ω ↦ W q * α q ω) :=
  fun δ hδ ↦ (theorem5_prps_theorem3_uniform hk₀ hnc_le hnc_pos hM_pr hM_rr hA_a hAa hn hms_r
    hm0_rate hW_orth hWr_cond1 hW_cond2 hSigma hα hX₀_meas hX₀_mean hX₀_int4 hε₀ hε₀_id hY₀ hβ_nc
    hU_r hξrc_pd hadd_cond δ hδ).mono (hk_N.mono fun _ hq _ hbd ↦ hbd _ hq.1 hq.2)

/-- **Theorem 5 (PRPS divergent sequence `k_N → ∞`, `k_N ≤ m_r - s_r`)**: matches the exact
sequence statement of `aism.tex` Section 4 (`Theorem 5`, line 583). -/
theorem theorem5_prps_theorem3_tendsto_seq (k_N : ι → ℕ) (hk_top : Tendsto k_N l atTop)
    (hk_le : ∀ᶠ q in l, k_N q ≤ (m_pa q + m_rr q) - (s_pr q + s_rr q)) :
    let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ)
    let W := fun q ↦ prpsStack (A_a q) (W_0 q)
    let Y := fun q ω ↦ prpsStack (A_a q) (Y_0 q ω)
    ApproxUnwantedVariation μ l
      (fun q ω ↦ ruvEstimate (hnc_le q) (U q ω) (k_N q) (Y q ω)) (fun q ω ↦ W q * α q ω) :=
  theorem5_prps_theorem3_seq hk₀ hnc_le hnc_pos hM_pr hM_rr hA_a hAa hn hms_r hm0_rate hW_orth
    hWr_cond1 hW_cond2 hSigma hα hX₀_meas hX₀_mean hX₀_int4 hε₀ hε₀_id hY₀ hβ_nc hU_r hξrc_pd
    hadd_cond k_N ((hk_top.eventually (eventually_ge_atTop k₀)).and hk_le)

/-- **Theorem 5 (PRPS fixed `k ≥ k₀`)**: for every fixed `k ≥ k₀`, PRPS `ruvEstimate` achieves
`ApproxUnwantedVariation`. -/
theorem theorem5_prps_theorem3_fixed_k {k : ℕ} (hk : k₀ ≤ k) :
    let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ)
    let W := fun q ↦ prpsStack (A_a q) (W_0 q)
    let Y := fun q ω ↦ prpsStack (A_a q) (Y_0 q ω)
    ApproxUnwantedVariation μ l
      (fun q ω ↦ ruvEstimate (hnc_le q) (U q ω) k (Y q ω)) (fun q ω ↦ W q * α q ω) :=
  theorem5_prps_theorem3_seq hk₀ hnc_le hnc_pos hM_pr hM_rr hA_a hAa hn hms_r hm0_rate hW_orth
    hWr_cond1 hW_cond2 hSigma hα hX₀_meas hX₀_mean hX₀_int4 hε₀ hε₀_id hY₀ hβ_nc hU_r hξrc_pd
    hadd_cond (fun _ ↦ k) ((hms_r.eventually (eventually_ge_atTop k)).mono fun _ hq ↦ ⟨hk, hq⟩)

/-- **Theorem 5 (PRPS extension of Corollary 2, `k = m_r - s_r`)**: at the maximal replicate
dimension `k = m_r - s_r`, PRPS `ruvEstimate` achieves `ApproxUnwantedVariation`. -/
theorem theorem5_prps_corollary2_k_max :
    let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ)
    let W := fun q ↦ prpsStack (A_a q) (W_0 q)
    let Y := fun q ω ↦ prpsStack (A_a q) (Y_0 q ω)
    ApproxUnwantedVariation μ l
      (fun q ω ↦ ruvEstimate (hnc_le q) (U q ω) ((m_pa q + m_rr q) - (s_pr q + s_rr q)) (Y q ω))
      (fun q ω ↦ W q * α q ω) :=
  theorem5_prps_theorem3_seq hk₀ hnc_le hnc_pos hM_pr hM_rr hA_a hAa hn hms_r hm0_rate hW_orth
    hWr_cond1 hW_cond2 hSigma hα hX₀_meas hX₀_mean hX₀_int4 hε₀ hε₀_id hY₀ hβ_nc hU_r hξrc_pd
    hadd_cond (fun q ↦ (m_pa q + m_rr q) - (s_pr q + s_rr q))
    ((hms_r.eventually (eventually_ge_atTop k₀)).mono fun _ hq ↦ ⟨hq, le_rfl⟩)

/-- **Theorem 5 (PRPS extension of Theorem 4)**: under the replicated-block condition `hWr_cond1`
(`λ_{M,r} = O(λ_{m,r})`) alone (without requiring `λ_M(W) = O(λ_{m,r})`), for any data-dependent
maximizer `k_hat` of `frobNormSq (ruvEstimate ...)` over `1 ≤ k ≤ K` (with `k₀ ≤ K ≤ m_r - s_r`
eventually), PRPS `ruvEstimate` at `k_hat` achieves `ApproxUnwantedVariation`. -/
theorem theorem5_prps_theorem4 {K : ι → ℕ}
    (hK : ∀ᶠ q in l, k₀ ≤ K q ∧ K q ≤ (m_pa q + m_rr q) - (s_pr q + s_rr q))
    {k_hat : ∀ q, Ω q → ℕ}
    (hk_hat : WithProbTendstoOne μ l fun q ω ↦
      IsRuvDimMaximizer (hnc_le q)
        (blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ))
        (prpsStack (A_a q) (Y_0 q ω)) (K q) (k_hat q ω)) :
    let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ)
    let W := fun q ↦ prpsStack (A_a q) (W_0 q)
    let Y := fun q ω ↦ prpsStack (A_a q) (Y_0 q ω)
    ApproxUnwantedVariation μ l
      (fun q ω ↦ ruvEstimate (hnc_le q) (U q ω) (k_hat q ω) (Y q ω)) (fun q ω ↦ W q * α q ω) := by
  dsimp only
  intro δ hδ
  have hunif := theorem5_prps_theorem3_uniform hk₀ hnc_le hnc_pos hM_pr hM_rr hA_a hAa hn hms_r
    hm0_rate hW_orth hWr_cond1 hW_cond2 hSigma hα hX₀_meas hX₀_mean hX₀_int4 hε₀ hε₀_id hY₀ hβ_nc
    hU_r hξrc_pd hadd_cond δ hδ
  have hunder : WithProbTendstoOne μ l fun q ω ↦
      ∀ k ∈ Finset.Ico 1 k₀,
        frobNormSq (ruvEstimate (hnc_le q) (blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q))
          (Fin (s_nr q)) ℝ)) k₀ (prpsStack (A_a q) (Y_0 q ω))) ≤
          frobNormSq (ruvEstimate (hnc_le q) (blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q))
            (Fin (s_nr q)) ℝ)) k (prpsStack (A_a q) (Y_0 q ω))) →
        ‖ruvEstimate (hnc_le q) (blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q))
            (Fin (s_nr q)) ℝ)) k (prpsStack (A_a q) (Y_0 q ω)) -
            prpsStack (A_a q) (W_0 q) * α q ω‖ ≤
          δ * ‖prpsStack (A_a q) (W_0 q) * α q ω‖ :=
    WithProbTendstoOne.finset_all (Finset.Ico 1 k₀) fun k hk ↦
      prps_theorem4_under_k_branch hk₀ hnc_le hnc_pos hM_pr hM_rr hA_a hAa hn hms_r hm0_rate
        hW_orth hWr_cond1 hW_cond2 hSigma hα hX₀_meas hX₀_mean hX₀_int4 hε₀ hε₀_id hY₀ hβ_nc
        hU_r (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2 hδ
  refine (hunif.and (hunder.and hk_hat)).mono ?_
  filter_upwards [hK] with q hKq ω ⟨hbd_ge, hbd_lt, hmax⟩
  obtain ⟨hk1, hkK, hmax_le⟩ := (isRuvDimMaximizer_iff _ _ _ _ _).mp hmax
  by_cases hge : k₀ ≤ k_hat q ω
  · exact hbd_ge (k_hat q ω) hge (hkK.trans hKq.2)
  · push Not at hge
    exact hbd_lt (k_hat q ω) (Finset.mem_Ico.mpr ⟨hk1, hge⟩) (hmax_le k₀ hk₀ hKq.1)

/-- PRPS Theorem 4 specialized to the canonical maximizer `ruvDimHat`. -/
theorem theorem5_prps_theorem4_ruvDimHat {K : ι → ℕ}
    (hK : ∀ᶠ q in l, k₀ ≤ K q ∧ K q ≤ (m_pa q + m_rr q) - (s_pr q + s_rr q)) :
    let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ)
    let W := fun q ↦ prpsStack (A_a q) (W_0 q)
    let Y := fun q ω ↦ prpsStack (A_a q) (Y_0 q ω)
    ApproxUnwantedVariation μ l
      (fun q ω ↦ ruvEstimate (hnc_le q) (U q ω) (ruvDimHat (hnc_le q) (U q ω) (Y q ω) (K q))
        (Y q ω))
      (fun q ω ↦ W q * α q ω) :=
  theorem5_prps_theorem4 hk₀ hnc_le hnc_pos hM_pr hM_rr hA_a hAa hn hms_r hm0_rate hW_orth
    hWr_cond1 hW_cond2 hSigma hα hX₀_meas hX₀_mean hX₀_int4 hε₀ hε₀_id hY₀ hβ_nc hU_r hξrc_pd
    hadd_cond hK (WithProbTendstoOne.eventually_forall (hK.mono fun q hq _ ↦
      ruvDimHat_isRuvDimMaximizer (hnc_le q) _ _ (hk₀.trans_le hq.1)))

/-- PRPS Theorem 4 for fixed upper bound `K ≥ k₀` (using `m_r - s_r → ∞`). -/
theorem theorem5_prps_theorem4_fixed_K {K : ℕ} (hK : k₀ ≤ K) {k_hat : ∀ q, Ω q → ℕ}
    (hk_hat : WithProbTendstoOne μ l fun q ω ↦
      IsRuvDimMaximizer (hnc_le q)
        (blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ))
        (prpsStack (A_a q) (Y_0 q ω)) K (k_hat q ω)) :
    let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ)
    let W := fun q ↦ prpsStack (A_a q) (W_0 q)
    let Y := fun q ω ↦ prpsStack (A_a q) (Y_0 q ω)
    ApproxUnwantedVariation μ l
      (fun q ω ↦ ruvEstimate (hnc_le q) (U q ω) (k_hat q ω) (Y q ω)) (fun q ω ↦ W q * α q ω) :=
  theorem5_prps_theorem4 hk₀ hnc_le hnc_pos hM_pr hM_rr hA_a hAa hn hms_r hm0_rate hW_orth
    hWr_cond1 hW_cond2 hSigma hα hX₀_meas hX₀_mean hX₀_int4 hε₀ hε₀_id hY₀ hβ_nc hU_r hξrc_pd
    hadd_cond ((hms_r.eventually (eventually_ge_atTop K)).mono fun _ hq ↦ ⟨hK, hq⟩) hk_hat

/-- PRPS Theorem 4 for maximal upper bound `K q = m_r q - s_r q`. -/
theorem theorem5_prps_theorem4_k_max {k_hat : ∀ q, Ω q → ℕ}
    (hk_hat : WithProbTendstoOne μ l fun q ω ↦
      IsRuvDimMaximizer (hnc_le q)
        (blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ))
        (prpsStack (A_a q) (Y_0 q ω)) ((m_pa q + m_rr q) - (s_pr q + s_rr q)) (k_hat q ω)) :
    let U := fun q ω ↦ blockDiag (U_r q ω) (1 : Matrix (Fin (s_nr q)) (Fin (s_nr q)) ℝ)
    let W := fun q ↦ prpsStack (A_a q) (W_0 q)
    let Y := fun q ω ↦ prpsStack (A_a q) (Y_0 q ω)
    ApproxUnwantedVariation μ l
      (fun q ω ↦ ruvEstimate (hnc_le q) (U q ω) (k_hat q ω) (Y q ω)) (fun q ω ↦ W q * α q ω) :=
  theorem5_prps_theorem4 hk₀ hnc_le hnc_pos hM_pr hM_rr hA_a hAa hn hms_r hm0_rate hW_orth
    hWr_cond1 hW_cond2 hSigma hα hX₀_meas hX₀_mean hX₀_int4 hε₀ hε₀_id hY₀ hβ_nc hU_r hξrc_pd
    hadd_cond ((hms_r.eventually (eventually_ge_atTop k₀)).mono fun _ hq ↦ ⟨hq, le_rfl⟩) hk_hat

end PRPSTheorems3And4AndCor2

end PRPSTheorems1And2AndCor1

end Papers.arxiv_2310_01918
