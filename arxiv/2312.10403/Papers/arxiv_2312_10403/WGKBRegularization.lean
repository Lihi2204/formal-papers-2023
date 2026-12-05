module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Generalizing the SVD of a matrix
   under non-standard inner product and its applications to linear ill-posed problems",
   arXiv:2312.10403, https://arxiv.org/abs/2312.10403. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10403.TikhonovSPR
public import Papers.arxiv_2312_10403.WeightedLSQR

/-!
# WGKB-Based Subspace Projection Regularization, Discrepancy Principle, and Cholesky Equivalence

This module formalizes the remaining Section 5 results and Section 6–related
discretization checks of Haibo Li, *Generalizing the SVD of a matrix under non-standard inner
product and its applications to linear ill-posed problems* (`arXiv:2312.10403v1`), under standard
Lean axioms.

## Main declarations

* `isSPRSol_wgkb_wlsqrIterate`, `existsUnique_isSPRSol_wgkb`, `sprBasisSol_wgkb_eq_wlsqrIterate`:
  WGKB–SPR equivalence (lines 658–662) showing that `wlsqrIterate A M b k` is the unique
  `IsSPRSol A M b (colSubmodule (wgkbQMat A M b k))` and Krylov-subspace SPR solution.
* `IsDiscrepancyStop`, `exists_wlsqrDiscrepancyStop`, `wlsqrDiscrepancyStop`,
  `isDiscrepancyStop_wlsqrDiscrepancyStop`, `wlsqrDiscrepancyStop_minimal`, `wlsqrEarlyStop`,
  `wlsqrEarlyStop_spec`: Morozov discrepancy principle (`\label{discrepancy}`, line 670) and
  Algorithm 3 (`\label{alg3}`, early-stopped WLSQR), together with the L-curve log-log pair
  `wlsqrLCurvePoint`.
* `wlsqrIterate_eq_inv_mulVec_cholesky_lsqr`, `isSPRSol_cholesky_krylov_mulVec_wlsqrIterate`:
  Theorem 5.2 (`\label{thm5.1}`, lines 703–725), proving `x_k = L⁻¹ x̄_k` where `M = Lᵀ L` and
  `x̄_k` is the `k`-th standard LSQR / Krylov SPR solution of `min ‖(A L⁻¹) x̄ - b‖₂`.
* `exists_joint_simpson_fredholm_regularization_witness`,
  `exists_nondiagonal_spd_wsvd_wlsqr_witness`: joint intended-domain non-vacuity checks combining
  Section 3, Section 4, Section 5, and Section 6 constructions.
* `exists_simpson_step_n_counterexample`: counterexample witnessing the Section 6 (line 798)
  printing `h = (t₂ - t₁) / n` instead of `(t₂ - t₁) / (2 * l)`.
-/

namespace Papers.arxiv_2312_10403

open Matrix
open scoped ComplexOrder

public section

private lemma isUnit_det_of_isUnit_reg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) :
    IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM

private lemma one_posDef_reg (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isSymm_one, fun x hx ↦ ?_⟩
  simp only [Matrix.one_mulVec, star_trivial]
  exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

/-! ### 1. WGKB–SPR Equivalence (Section 5, lines 658–662) -/

/-- Under `M.PosDef`, `b ≠ 0`, and `WGKBNonBreakdown A M b k`, the columns of `wgkbQMat A M b k`
are `M`-orthonormal. -/
theorem isMOrthonormalCols_wgkbQMat {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) {b : Fin m → ℝ} (hb : b ≠ 0) {k : ℕ}
    (hnb : WGKBNonBreakdown A M b k) :
    IsMOrthonormalCols M (wgkbQMat A M b k) := by
  rw [isMOrthonormalCols_iff]
  exact wgkbQMat_transpose_mul_mul_self hM A hb hnb

private lemma wgkb_pinv_eq_sub_pinv_mul_transpose {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (A : Matrix (Fin m) (Fin n) ℝ) {b : Fin m → ℝ} (hb : b ≠ 0) {k : ℕ}
    (hnb : WGKBNonBreakdown A M b k) :
    (A * wgkbQMat A M b k).pinv *ᵥ b =
      (wgkbBidiag A M b k).pinv *ᵥ (wgkbBeta A M b 0 • Pi.single 0 1) := by
  let P := wgkbPMat A M b (k + 1)
  let B := wgkbBidiag A M b k
  let Q := wgkbQMat A M b k
  let rhs : Fin (k + 1) → ℝ := wgkbBeta A M b 0 • Pi.single 0 1
  have hP_gram : Pᵀ * P = 1 := wgkbPMat_transpose_mul_self hM A hb hnb
  have hb_eq : b = P *ᵥ rhs := by
    ext r
    simp only [P, rhs, Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      wgkbPMat_apply]
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · simp only [Fin.val_zero, ↓reduceIte, mul_one]
      simpa [mul_comm] using (congrFun (wgkbBeta_zero_smul_wgkbP_zero A M b) r).symm
    · intro j _ hj; simp [hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hAQ : A * Q = P * B := mul_wgkbQMat_eq_wgkbPMat_mul_bidiag A M b k
  have hls_pinv := Matrix.isLeastSquaresSol_pinv (A * Q) (WithLp.toLp 2 b)
  have hls_B := Matrix.isLeastSquaresSol_pinv B (WithLp.toLp 2 rhs)
  have hP_iso : ∀ z : Fin (k + 1) → ℝ, euclidNorm (P *ᵥ z) = euclidNorm z := by
    intro z
    rw [euclidNorm_apply, euclidNorm_apply]
    congr 1
    have hcomm : dotProduct (P *ᵥ z) (P *ᵥ z) = dotProduct z (Pᵀ *ᵥ (P *ᵥ z)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hcomm, Matrix.mulVec_mulVec, hP_gram, Matrix.one_mulVec]
  have hAQ_norm : ∀ y : Fin k → ℝ,
      euclidNorm ((A * Q) *ᵥ y - b) = euclidNorm (B *ᵥ y - rhs) := by
    intro y
    rw [hAQ, hb_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub]
    exact hP_iso (B *ᵥ y - rhs)
  have hy₀_ls : B.IsLeastSquaresSol (WithLp.toLp 2 rhs)
      (WithLp.toLp 2 ((A * Q).pinv *ᵥ b)) := by
    rw [Matrix.isLeastSquaresSol_iff]
    intro y
    have hAQ_step := (Matrix.isLeastSquaresSol_iff.mp hls_pinv) y
    have hn1 : ‖B.toEuclideanLin (WithLp.toLp 2 ((A * Q).pinv *ᵥ b)) - WithLp.toLp 2 rhs‖ =
        euclidNorm (B *ᵥ ((A * Q).pinv *ᵥ b) - rhs) := by
      rw [euclidNorm_eq_norm_toLp]; rfl
    have hn2 : ‖B.toEuclideanLin y - WithLp.toLp 2 rhs‖ = euclidNorm (B *ᵥ y.ofLp - rhs) := by
      rw [euclidNorm_eq_norm_toLp]; rfl
    have hn3 : ‖(A * Q).toEuclideanLin (WithLp.toLp 2 ((A * Q).pinv *ᵥ b)) - WithLp.toLp 2 b‖ =
        euclidNorm ((A * Q) *ᵥ ((A * Q).pinv *ᵥ b) - b) := by
      rw [euclidNorm_eq_norm_toLp]; rfl
    have hn4 : ‖(A * Q).toEuclideanLin y - WithLp.toLp 2 b‖ =
        euclidNorm ((A * Q) *ᵥ y.ofLp - b) := by
      rw [euclidNorm_eq_norm_toLp]; rfl
    rw [hn1, hn2, ← hAQ_norm, ← hAQ_norm, ← hn3, ← hn4]
    exact hAQ_step
  have hlin_eq := (Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hy₀_ls).trans
    (Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hls_B).symm
  have hmul_eq : B *ᵥ ((A * Q).pinv *ᵥ b) = B *ᵥ (B.pinv *ᵥ rhs) := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      congrArg (WithLp.ofLp (p := 2)) hlin_eq
  exact injective_mulVec_wgkbBidiag A M b hnb hmul_eq

/-- **Section 5 (WGKB–SPR basis formula, lines 658–662)**: under `M.PosDef`, `b ≠ 0`, and
`WGKBNonBreakdown A M b k`, `sprBasisSol A (wgkbQMat A M b k) b = wlsqrIterate A M b k`. -/
theorem sprBasisSol_wgkb_eq_wlsqrIterate {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (A : Matrix (Fin m) (Fin n) ℝ) {b : Fin m → ℝ} (hb : b ≠ 0) {k : ℕ}
    (hnb : WGKBNonBreakdown A M b k) :
    sprBasisSol A (wgkbQMat A M b k) b = wlsqrIterate A M b k := by
  rw [sprBasisSol_def, wgkb_pinv_eq_sub_pinv_mul_transpose hM A hb hnb,
    ← wlsqrIterate_eq_wgkbQMat_mulVec_pinv A M b hnb]

/-- The column space of `wgkbQMat A M b k` coincides with the span of `{q_0, ..., q_{k-1}}`. -/
theorem colSubmodule_wgkbQMat_eq_span {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) :
    colSubmodule (wgkbQMat A M b k) =
      Submodule.span ℝ (Set.range (fun i : Fin k ↦ wgkbQ A M b i.1)) := by
  rw [colSubmodule_def]; rfl

/-- **Section 5 (WGKB–SPR equivalence, lines 658–662)**: under `M.PosDef`, `b ≠ 0`, and
`WGKBNonBreakdown A M b k`, `wlsqrIterate A M b k` is the SPR solution on
`colSubmodule (wgkbQMat A M b k)`. -/
theorem isSPRSol_wgkb_wlsqrIterate {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) {b : Fin m → ℝ} (hb : b ≠ 0) {k : ℕ}
    (hnb : WGKBNonBreakdown A M b k) :
    IsSPRSol A M b (colSubmodule (wgkbQMat A M b k)) (wlsqrIterate A M b k) := by
  rw [← sprBasisSol_wgkb_eq_wlsqrIterate hM A hb hnb]
  exact isSPRSol_sprBasisSol A (isMOrthonormalCols_wgkbQMat hM A hb hnb) b

/-- **Section 5 (Krylov SPR form of WLSQR)**: under `M.PosDef`, `b ≠ 0`, and
`WGKBNonBreakdown A M b k`, `wlsqrIterate A M b k` is the unique SPR solution in
`𝒦_k(M⁻¹ Aᵀ A, M⁻¹ Aᵀ b)`. -/
theorem isSPRSol_wgkb_krylov_wlsqrIterate {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) {b : Fin m → ℝ} (hb : b ≠ 0) {k : ℕ}
    (hnb : WGKBNonBreakdown A M b k) :
    IsSPRSol A M b
      (Module.End.krylovSubspace (Matrix.mulVecLin (M⁻¹ * Aᵀ * A)) ((M⁻¹ * Aᵀ) *ᵥ b) k)
      (wlsqrIterate A M b k) := by
  rw [← span_wgkbQ_eq_krylovSubspace hM A hb hnb, ← colSubmodule_wgkbQMat_eq_span]
  exact isSPRSol_wgkb_wlsqrIterate hM A hb hnb

/-- **Section 5 (uniqueness of WGKB–SPR solution, lines 642–662)**: under `M.PosDef`, `b ≠ 0`,
and `WGKBNonBreakdown A M b k`, `wlsqrIterate A M b k` is the unique solution to the SPR problem
on `colSubmodule (wgkbQMat A M b k)`. -/
theorem existsUnique_isSPRSol_wgkb {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) {b : Fin m → ℝ} (hb : b ≠ 0) {k : ℕ}
    (hnb : WGKBNonBreakdown A M b k) :
    ∃! x : Fin n → ℝ, IsSPRSol A M b (colSubmodule (wgkbQMat A M b k)) x :=
  existsUnique_isSPRSol_of_isMOrthonormalCols A (isMOrthonormalCols_wgkbQMat hM A hb hnb) b

/-! ### 2. Morozov Discrepancy Principle & Algorithm 3 -/

/-- Morozov's discrepancy principle (DP) stopping predicate (`\label{discrepancy}`, Eq. (5.4),
line 670): step `k` (`1 ≤ k`) satisfies `φ̄_k ≤ τ ‖e‖₂ < φ̄_{k-1}` (where `φ̄_k = ‖A x_k - b‖₂` in
our 0-based indexing matching `x_0 = 0`, `‖A x_0 - b‖₂ = ‖b‖₂ = φ̄_0`). -/
def IsDiscrepancyStop {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin m → ℝ) (tau normE : ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧ wlsqrPhiBar A M b k ≤ tau * normE ∧ tau * normE < wlsqrPhiBar A M b (k - 1)

/-- Definitional expansion of `IsDiscrepancyStop`. -/
theorem isDiscrepancyStop_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (tau normE : ℝ) (k : ℕ) :
    IsDiscrepancyStop A M b tau normE k ↔
      1 ≤ k ∧ wlsqrPhiBar A M b k ≤ tau * normE ∧ tau * normE < wlsqrPhiBar A M b (k - 1) :=
  Iff.rfl

@[simp] theorem isDiscrepancyStop_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (tau normE : ℝ) (k : ℕ) :
    IsDiscrepancyStop A M b tau normE k ↔
      1 ≤ k ∧ wlsqrPhiBar A M b k ≤ tau * normE ∧ tau * normE < wlsqrPhiBar A M b (k - 1) :=
  Iff.rfl

/-- Under `M.PosDef`, `b ≠ 0`, and `WGKBNonBreakdown A M b k`, `IsDiscrepancyStop` is equivalent
to the residual inequality `‖A x_k - b‖₂ ≤ τ ‖e‖₂ < ‖A x_{k-1} - b‖₂` (`1 ≤ k`). -/
theorem isDiscrepancyStop_iff_residual {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) {b : Fin m → ℝ} (hb : b ≠ 0) (tau normE : ℝ) {k : ℕ}
    (hnb : WGKBNonBreakdown A M b k) :
    IsDiscrepancyStop A M b tau normE k ↔
      1 ≤ k ∧ euclidNorm (A *ᵥ wlsqrIterate A M b k - b) ≤ tau * normE ∧
        tau * normE < euclidNorm (A *ᵥ wlsqrIterate A M b (k - 1) - b) := by
  rw [isDiscrepancyStop_iff, euclidNorm_mulVec_wlsqrIterate_sub_eq_phiBar hM A hb hnb,
    euclidNorm_mulVec_wlsqrIterate_sub_eq_phiBar hM A hb (hnb.mono (Nat.sub_le k 1))]

/-- Existence and uniqueness of the first step `k` (`1 ≤ k ≤ K`) satisfying the discrepancy
principle whenever the initial discrepancy exceeds `τ ‖e‖₂` and step `K` falls below `τ ‖e‖₂`. -/
theorem exists_wlsqrDiscrepancyStop {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) {tau normE : ℝ} {K : ℕ}
    (h0 : tau * normE < wlsqrPhiBar A M b 0) (hK : wlsqrPhiBar A M b K ≤ tau * normE) :
    ∃! k : ℕ, k ≤ K ∧ IsDiscrepancyStop A M b tau normE k := by
  classical
  have hex : ∃ j : ℕ, wlsqrPhiBar A M b j ≤ tau * normE := ⟨K, hK⟩
  let k := Nat.find hex
  have hk_le : wlsqrPhiBar A M b k ≤ tau * normE := Nat.find_spec hex
  have hk_le_K : k ≤ K := Nat.find_min' hex hK
  have hk_ne0 : k ≠ 0 := by
    intro hk0
    rw [hk0] at hk_le
    linarith
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne0
  have hprev : tau * normE < wlsqrPhiBar A M b (k - 1) := by
    by_contra hnot
    rw [not_lt] at hnot
    exact Nat.find_min hex (Nat.sub_lt hk1 zero_lt_one) hnot
  refine ⟨k, ⟨hk_le_K, (isDiscrepancyStop_iff A M b tau normE k).mpr ⟨hk1, hk_le, hprev⟩⟩, ?_⟩
  rintro j ⟨_, hj1, hj_le, hj_prev⟩
  by_contra hne
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · exact absurd hj_le (not_le.mpr (lt_of_not_ge (Nat.find_min hex hjk)))
  · exact hne rfl
  · have hk_le_pred : k ≤ j - 1 := Nat.le_sub_one_of_lt hkj
    have hmono : ∀ a b_1 : ℕ, a ≤ b_1 → wlsqrPhiBar A M b b_1 ≤ wlsqrPhiBar A M b a := by
      intro a b_1 hab
      induction hab with
      | refl => exact le_rfl
      | @step r har ih =>
        refine le_trans ?_ ih
        rw [wlsqrPhiBar_def, wlsqrRec_succ]; dsimp only
        change (wgkbBeta A M b (r + 1) / wlsqrRho A M b r) * wlsqrPhiBar A M b r ≤
          wlsqrPhiBar A M b r
        by_cases hρ : wlsqrRho A M b r = 0
        · rw [hρ, div_zero, zero_mul]
          exact wlsqrPhiBar_nonneg A M b r
        · have hρ_pos : 0 < wlsqrRho A M b r :=
            lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hρ)
          have hβ_le : wgkbBeta A M b (r + 1) ≤ wlsqrRho A M b r := by
            refine (sq_le_sq₀ (wgkbBeta_nonneg A M b (r + 1)) (le_of_lt hρ_pos)).mp ?_
            rw [wlsqrRho_apply, Real.sq_sqrt (by positivity)]
            exact le_add_of_nonneg_left (sq_nonneg _)
          exact mul_le_of_le_one_left (wlsqrPhiBar_nonneg A M b r) ((div_le_one hρ_pos).mpr hβ_le)
    have hbad := le_trans (hmono k (j - 1) hk_le_pred) hk_le
    linarith

/-- Noncomputable first discrepancy stopping index `k₁` (`\label{discrepancy}`, line 670). -/
noncomputable def wlsqrDiscrepancyStop {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (tau normE : ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, IsDiscrepancyStop A M b tau normE k then Nat.find h else 0

/-- Under `τ ‖e‖₂ < φ̄_0` and `φ̄_K ≤ τ ‖e‖₂`, `wlsqrDiscrepancyStop` satisfies `IsDiscrepancyStop`
and is bounded above by `K`. -/
theorem isDiscrepancyStop_wlsqrDiscrepancyStop {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) {tau normE : ℝ} {K : ℕ}
    (h0 : tau * normE < wlsqrPhiBar A M b 0) (hK : wlsqrPhiBar A M b K ≤ tau * normE) :
    IsDiscrepancyStop A M b tau normE (wlsqrDiscrepancyStop A M b tau normE) ∧
      wlsqrDiscrepancyStop A M b tau normE ≤ K := by
  classical
  obtain ⟨k, ⟨hk_le, hk_stop⟩, _⟩ := exists_wlsqrDiscrepancyStop A M b h0 hK
  have hex : ∃ j : ℕ, IsDiscrepancyStop A M b tau normE j := ⟨k, hk_stop⟩
  have hdef : wlsqrDiscrepancyStop A M b tau normE = Nat.find hex := by
    dsimp only [wlsqrDiscrepancyStop]
    exact dite_eq_left_of_eq_true (eq_true hex)
  rw [hdef]
  exact ⟨Nat.find_spec hex, Nat.find_min' hex hk_stop |>.trans hk_le⟩

/-- Minimality of `wlsqrDiscrepancyStop` among all discrepancy-principle stopping steps. -/
theorem wlsqrDiscrepancyStop_minimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) {tau normE : ℝ} {k : ℕ}
    (hk : IsDiscrepancyStop A M b tau normE k) :
    wlsqrDiscrepancyStop A M b tau normE ≤ k := by
  classical
  have hex : ∃ j : ℕ, IsDiscrepancyStop A M b tau normE j := ⟨k, hk⟩
  have hdef : wlsqrDiscrepancyStop A M b tau normE = Nat.find hex := by
    dsimp only [wlsqrDiscrepancyStop]
    exact dite_eq_left_of_eq_true (eq_true hex)
  rw [hdef]
  exact Nat.find_min' hex hk

/-- If no step satisfies `IsDiscrepancyStop`, `wlsqrDiscrepancyStop` defaults to `0`. -/
theorem wlsqrDiscrepancyStop_eq_zero_of_not_exists {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) {tau normE : ℝ}
    (hnot : ¬ ∃ k : ℕ, IsDiscrepancyStop A M b tau normE k) :
    wlsqrDiscrepancyStop A M b tau normE = 0 := by
  classical
  dsimp only [wlsqrDiscrepancyStop]
  exact dite_eq_right_of_eq_false (eq_false hnot)

/-- The L-curve log-log coordinate `(log ‖A x_k - b‖₂, log ‖x_k‖_M) = (log φ̄_k, log ‖x_k‖_M)`
for a nonzero residual and iterate (Section 5, Eq. (5.5), line 675). -/
@[expose] noncomputable def wlsqrLCurvePoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) : ℝ × ℝ :=
  (Real.log (wlsqrPhiBar A M b k), Real.log (weightedNorm M (wlsqrIterate A M b k)))

/-- Definitional expansion of `wlsqrLCurvePoint`. -/
theorem wlsqrLCurvePoint_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) :
    wlsqrLCurvePoint A M b k =
      (Real.log (wlsqrPhiBar A M b k), Real.log (weightedNorm M (wlsqrIterate A M b k))) := rfl

/-- When `M.PosDef`, `b ≠ 0`, and `WGKBNonBreakdown A M b k`, the first L-curve coordinate
equals `Real.log (euclidNorm (A *ᵥ wlsqrIterate A M b k - b))`. -/
theorem wlsqrLCurvePoint_fst_eq {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) {b : Fin m → ℝ} (hb : b ≠ 0) {k : ℕ}
    (hnb : WGKBNonBreakdown A M b k) :
    (wlsqrLCurvePoint A M b k).1 =
      Real.log (euclidNorm (A *ᵥ wlsqrIterate A M b k - b)) := by
  rw [wlsqrLCurvePoint_def, euclidNorm_mulVec_wlsqrIterate_sub_eq_phiBar hM A hb hnb]

/-- **Algorithm 3 (`\label{alg3}`, WLSQR with early stopping)**: the iterate
`x_{k₁} = wlsqrIterate A M b k₁` at the discrepancy stopping index `k₁ = wlsqrDiscrepancyStop`. -/
@[expose] noncomputable def wlsqrEarlyStop {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (tau normE : ℝ) : Fin n → ℝ :=
  wlsqrIterate A M b (wlsqrDiscrepancyStop A M b tau normE)

/-- Definitional expansion of `wlsqrEarlyStop`. -/
theorem wlsqrEarlyStop_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (tau normE : ℝ) :
    wlsqrEarlyStop A M b tau normE =
      wlsqrIterate A M b (wlsqrDiscrepancyStop A M b tau normE) := rfl

/-- Specification of Algorithm 3 under the discrepancy principle:
`x_{k₁} = wlsqrEarlyStop` is an SPR solution on `colSubmodule (wgkbQMat A M b k₁)` whose
residual satisfies `‖A x_{k₁} - b‖₂ ≤ τ ‖e‖₂ < ‖A x_{k₁ - 1} - b‖₂`. -/
theorem wlsqrEarlyStop_spec {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) {b : Fin m → ℝ} (hb : b ≠ 0) {tau normE : ℝ} {K : ℕ}
    (hnb : WGKBNonBreakdown A M b K) (h0 : tau * normE < wlsqrPhiBar A M b 0)
    (hK : wlsqrPhiBar A M b K ≤ tau * normE) :
    let k₁ := wlsqrDiscrepancyStop A M b tau normE
    1 ≤ k₁ ∧ k₁ ≤ K ∧
      IsSPRSol A M b (colSubmodule (wgkbQMat A M b k₁)) (wlsqrEarlyStop A M b tau normE) ∧
      euclidNorm (A *ᵥ wlsqrEarlyStop A M b tau normE - b) ≤ tau * normE ∧
      tau * normE < euclidNorm (A *ᵥ wlsqrIterate A M b (k₁ - 1) - b) := by
  obtain ⟨hstop, hk_le⟩ := isDiscrepancyStop_wlsqrDiscrepancyStop A M b h0 hK
  have hk_nb := hnb.mono hk_le
  have hres := (isDiscrepancyStop_iff_residual hM A hb tau normE hk_nb).mp hstop
  exact ⟨hres.1, hk_le, isSPRSol_wgkb_wlsqrIterate hM A hb hk_nb, hres.2.1, hres.2.2⟩

/-! ### 3. Theorem 5.2: Cholesky-Preconditioned LSQR Equivalence -/

/-- **Theorem 5.2 (`\label{thm5.1}`, iterate equivalence, lines 703–705)**: if `M = Lᵀ * L` with
`IsUnit L`, then the `k`-th WLSQR iterate of `(A, M, b)` satisfies `x_k = L⁻¹ *ᵥ x̄_k`, where
`x̄_k = wlsqrIterate (A * L⁻¹) 1 b k` is the `k`-th standard LSQR iterate of
`min ‖(A * L⁻¹) x̄ - b‖₂`. -/
theorem wlsqrIterate_eq_inv_mulVec_cholesky_lsqr {m n : ℕ} {M L : Matrix (Fin n) (Fin n) ℝ}
    (hML : M = Lᵀ * L) (hL : IsUnit L) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (k : ℕ) :
    wlsqrIterate A M b k = L⁻¹ *ᵥ wlsqrIterate (A * L⁻¹) 1 b k := by
  obtain ⟨hα, hβ, _, _, hq⟩ := wgkb_cholesky_invariance hML hL A b
  have hstep : ∀ i : ℕ,
      wlsqrIterate A M b i = L⁻¹ *ᵥ wlsqrIterate (A * L⁻¹) 1 b i ∧
      wlsqrDirection A M b i = L⁻¹ *ᵥ wlsqrDirection (A * L⁻¹) 1 b i ∧
      wlsqrPhiBar A M b i = wlsqrPhiBar (A * L⁻¹) 1 b i ∧
      wlsqrRhoBar A M b i = wlsqrRhoBar (A * L⁻¹) 1 b i := by
    intro i
    induction i with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [wlsqrIterate_zero, wlsqrIterate_zero, Matrix.mulVec_zero]
      · exact hq 0
      · change wgkbBeta A M b 0 = wgkbBeta (A * L⁻¹) 1 b 0; rw [hβ]
      · change wgkbAlpha A M b 0 = wgkbAlpha (A * L⁻¹) 1 b 0; rw [hα]
    | succ i ih =>
      rcases ih with ⟨hx, hw, hφb, hρb⟩
      have hβ1 : wgkbBeta A M b (i + 1) = wgkbBeta (A * L⁻¹) 1 b (i + 1) := by rw [hβ]
      have hα1 : wgkbAlpha A M b (i + 1) = wgkbAlpha (A * L⁻¹) 1 b (i + 1) := by rw [hα]
      have hx' : wlsqrIterate A M b (i + 1) =
          wlsqrIterate A M b i +
            ((wlsqrRhoBar A M b i / wlsqrRho A M b i * wlsqrPhiBar A M b i) /
              wlsqrRho A M b i) • wlsqrDirection A M b i := rfl
      have hx1' : wlsqrIterate (A * L⁻¹) 1 b (i + 1) =
          wlsqrIterate (A * L⁻¹) 1 b i +
            ((wlsqrRhoBar (A * L⁻¹) 1 b i / wlsqrRho (A * L⁻¹) 1 b i *
              wlsqrPhiBar (A * L⁻¹) 1 b i) / wlsqrRho (A * L⁻¹) 1 b i) •
              wlsqrDirection (A * L⁻¹) 1 b i := rfl
      have hρ_eq : wlsqrRho A M b i = wlsqrRho (A * L⁻¹) 1 b i := by
        rw [wlsqrRho_apply, wlsqrRho_apply, hρb, hβ1]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hx', hx1', Matrix.mulVec_add, Matrix.mulVec_smul, hx, hw, hρb, hφb, hρ_eq]
      · have hw' : wlsqrDirection A M b (i + 1) =
            wgkbQ A M b (i + 1) -
              ((wgkbBeta A M b (i + 1) / wlsqrRho A M b i * wgkbAlpha A M b (i + 1)) /
                wlsqrRho A M b i) • wlsqrDirection A M b i := rfl
        have hw1' : wlsqrDirection (A * L⁻¹) 1 b (i + 1) =
            wgkbQ (A * L⁻¹) 1 b (i + 1) -
              ((wgkbBeta (A * L⁻¹) 1 b (i + 1) / wlsqrRho (A * L⁻¹) 1 b i *
                wgkbAlpha (A * L⁻¹) 1 b (i + 1)) / wlsqrRho (A * L⁻¹) 1 b i) •
                wlsqrDirection (A * L⁻¹) 1 b i := rfl
        rw [hw', hw1', Matrix.mulVec_sub, Matrix.mulVec_smul, hq (i + 1), hw, hβ1, hα1, hρ_eq]
      · change (wgkbBeta A M b (i + 1) / wlsqrRho A M b i) * wlsqrPhiBar A M b i =
            (wgkbBeta (A * L⁻¹) 1 b (i + 1) / wlsqrRho (A * L⁻¹) 1 b i) *
              wlsqrPhiBar (A * L⁻¹) 1 b i
        rw [hβ1, hρ_eq, hφb]
      · change -(wlsqrRhoBar A M b i / wlsqrRho A M b i) * wgkbAlpha A M b (i + 1) =
            -(wlsqrRhoBar (A * L⁻¹) 1 b i / wlsqrRho (A * L⁻¹) 1 b i) *
              wgkbAlpha (A * L⁻¹) 1 b (i + 1)
        rw [hρb, hρ_eq, hα1]
  exact (hstep k).1

/-- **Theorem 5.2 (`\label{thm5.1}`, Krylov SPR / LSQR characterization, lines 706–725)**:
under `M = Lᵀ * L` (`IsUnit L`), `b ≠ 0`, and `WGKBNonBreakdown A M b k`, `x̄_k = L *ᵥ x_k` is the
unique `k`-th standard LSQR Krylov SPR solution in `𝒦_k((A L⁻¹)ᵀ (A L⁻¹), (A L⁻¹)ᵀ b)`, and
`L⁻¹` maps that Krylov subspace onto `𝒦_k(M⁻¹ Aᵀ A, M⁻¹ Aᵀ b)`. -/
theorem isSPRSol_cholesky_krylov_mulVec_wlsqrIterate {m n : ℕ} {M L : Matrix (Fin n) (Fin n) ℝ}
    (hML : M = Lᵀ * L) (hL : IsUnit L) (A : Matrix (Fin m) (Fin n) ℝ) {b : Fin m → ℝ}
    (hb : b ≠ 0) {k : ℕ} (hnb : WGKBNonBreakdown A M b k) :
    let Abar := A * L⁻¹
    let Kbar : Module.End ℝ (Fin n → ℝ) := Matrix.mulVecLin (Abarᵀ * Abar)
    let K : Module.End ℝ (Fin n → ℝ) := Matrix.mulVecLin (M⁻¹ * Aᵀ * A)
    WGKBNonBreakdown Abar 1 b k ∧
      IsSPRSol Abar 1 b (Kbar.krylovSubspace (Abarᵀ *ᵥ b) k) (L *ᵥ wlsqrIterate A M b k) ∧
      Submodule.map (Matrix.mulVecLin L⁻¹) (Kbar.krylovSubspace (Abarᵀ *ᵥ b) k) =
        K.krylovSubspace ((M⁻¹ * Aᵀ) *ᵥ b) k := by
  intro Abar Kbar K
  obtain ⟨hα, hβ, _, _, _⟩ := wgkb_cholesky_invariance hML hL A b
  have hnb_bar : WGKBNonBreakdown Abar 1 b k := by
    rw [wgkbNonBreakdown_iff]
    intro j
    have hj := (wgkbNonBreakdown_iff A M b k).mp hnb j
    rwa [← hα, ← hβ]
  have hL_det : IsUnit L.det := isUnit_det_of_isUnit_reg hL
  have hL_mul_inv : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hL_det
  have hx_bar : L *ᵥ wlsqrIterate A M b k = wlsqrIterate Abar 1 b k := by
    rw [wlsqrIterate_eq_inv_mulVec_cholesky_lsqr hML hL, Matrix.mulVec_mulVec, hL_mul_inv,
      Matrix.one_mulVec]
  have hspr_bar :
      IsSPRSol Abar 1 b (Kbar.krylovSubspace (Abarᵀ *ᵥ b) k) (L *ᵥ wlsqrIterate A M b k) := by
    rw [hx_bar]
    have hspr := isSPRSol_wgkb_krylov_wlsqrIterate (one_posDef_reg n) Abar hb hnb_bar
    simpa [Kbar] using hspr
  have hMinv : M⁻¹ = L⁻¹ * (L⁻¹)ᵀ := by
    rw [hML, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  have hpow : ∀ j : ℕ, L⁻¹ *ᵥ ((Kbar ^ j) (Abarᵀ *ᵥ b)) = (K ^ j) ((M⁻¹ * Aᵀ) *ᵥ b) := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero, one_apply_eq_self]
      rw [hMinv, Matrix.transpose_mul, Matrix.mul_assoc L⁻¹ (L⁻¹)ᵀ Aᵀ, Matrix.mulVec_mulVec]
    | succ j ih =>
      rw [pow_succ', pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply,
        Module.End.mul_eq_comp, LinearMap.comp_apply, ← ih]
      change L⁻¹ *ᵥ ((Abarᵀ * Abar) *ᵥ ((Kbar ^ j) (Abarᵀ *ᵥ b))) =
        (M⁻¹ * Aᵀ * A) *ᵥ (L⁻¹ *ᵥ ((Kbar ^ j) (Abarᵀ *ᵥ b)))
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      calc L⁻¹ * (Abarᵀ * Abar)
          = L⁻¹ * ((L⁻¹)ᵀ * Aᵀ * (A * L⁻¹)) := by dsimp [Abar]; rw [Matrix.transpose_mul]
        _ = (L⁻¹ * (L⁻¹)ᵀ) * Aᵀ * A * L⁻¹ := by simp only [Matrix.mul_assoc]
        _ = M⁻¹ * Aᵀ * A * L⁻¹ := by rw [← hMinv]
  have hmap : Submodule.map (Matrix.mulVecLin L⁻¹) (Kbar.krylovSubspace (Abarᵀ *ᵥ b) k) =
      K.krylovSubspace ((M⁻¹ * Aᵀ) *ᵥ b) k := by
    rw [Module.End.krylovSubspace_def, Module.End.krylovSubspace_def, Submodule.map_span]
    congr 1
    ext v
    simp only [Set.mem_image, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨w, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j, hj, (hpow j).symm⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(Kbar ^ j) (Abarᵀ *ᵥ b), ⟨j, hj, rfl⟩, hpow j⟩
  exact ⟨hnb_bar, hspr_bar, hmap⟩

/-! ### 4. Section 6 Simpson Erratum Counterexample & Joint Intended-Domain Witnesses -/

/-- Counterexample witnessing Section 6 (line 798): using `h = (t₂ - t₁) / n` (where
`n = 2 l + 1`) instead of `h = (t₂ - t₁) / (2 l)` yields composite Simpson weights that fail to
integrate the constant function `1` on `[0, 1]` for `l = 1` (`n = 3`), summing to `2 / 3 ≠ 1`. -/
theorem exists_simpson_step_n_counterexample :
    let l : ℕ := 1
    let n : ℕ := 2 * l + 1
    let t₁ : ℝ := 0
    let t₂ : ℝ := 1
    let wrongStep : ℝ := (t₂ - t₁) / (n : ℝ)
    (∑ j : Fin n, (wrongStep / 3) * simpsonCoeff l j) ≠ t₂ - t₁ ∧
    (∑ j : Fin n, simpsonWeights l t₁ t₂ j) = t₂ - t₁ := by
  dsimp only
  refine ⟨?_, simpsonWeights_sum Nat.one_pos 0 1⟩
  rw [← Finset.mul_sum, simpsonCoeff_sum le_rfl]
  norm_num

/-- Joint intended-domain witness combining Section 3 (WSVD), Section 4 (WGKB & WLSQR),
Section 5 (weighted Tikhonov, TWSVD, WGKB–SPR equivalence, discrepancy principle), and Section 6
(composite Simpson weight matrix `simpsonWeightMatrix` and Fredholm kernel `expProdKernel`) on a
non-trivial `3 × 3` discretization (`l = 1`). -/
theorem exists_joint_simpson_fredholm_regularization_witness :
    let l : ℕ := 1
    let n : ℕ := 2 * l + 1
    let M := simpsonWeightMatrix l 0 1
    let grid := uniformGrid n 0 1
    let A := fredholmQuadMatrix expProdKernel grid grid (simpsonWeights l 0 1)
    let b : Fin n → ℝ := ![1, 2, 3]
    M.PosDef ∧ b ≠ 0 ∧
      (∃ D : WeightedSVD n n, D.IsWeightedSVD M A ∧
        IsLeast (Set.range (weightedTikhonovObjective A M b 1))
          (weightedTikhonovObjective A M b 1 (weightedTikhonovSol D b 1)) ∧
        (∀ hk : 1 ≤ A.rank,
          IsSPRSol A M b (colSubmodule (D.rightLeadingCols (le_trans hk (le_min
            (by simpa using A.rank_le_card_height)
            (by simpa using A.rank_le_card_width))))) (twsvdSol D b 1))) ∧
      WGKBNonBreakdown A M b 1 ∧
      IsSPRSol A M b (colSubmodule (wgkbQMat A M b 1)) (wlsqrIterate A M b 1) ∧
      euclidNorm (A *ᵥ wlsqrIterate A M b 1 - b) = wlsqrPhiBar A M b 1 ∧
      IsDiscrepancyStop A M b 1 (wlsqrPhiBar A M b 1) 1 := by
  dsimp only
  let l : ℕ := 1
  let n : ℕ := 2 * l + 1
  let M := simpsonWeightMatrix l 0 1
  let grid := uniformGrid n 0 1
  let A := fredholmQuadMatrix expProdKernel grid grid (simpsonWeights l 0 1)
  let b : Fin n → ℝ := ![1, 2, 3]
  have hM : M.PosDef := simpsonWeightMatrix_posDef Nat.one_pos zero_lt_one
  have hb : b ≠ 0 := fun h ↦ by simpa [b] using congrFun h 0
  have hMinv : M⁻¹ = Matrix.diagonal fun j ↦ (simpsonWeights l 0 1 j)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [show M = simpsonWeightMatrix l 0 1 from rfl, simpsonWeightMatrix_def,
      Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · exact mul_inv_cancel₀ (ne_of_gt (simpsonWeights_pos Nat.one_pos zero_lt_one i))
    · rfl
  have hw0 : simpsonWeights l 0 1 0 = 1 / 6 := by
    rw [simpsonWeights_apply, simpsonCoeff_apply]
    dsimp only [l]; simp; norm_num
  have hw1 : simpsonWeights l 0 1 1 = 2 / 3 := by
    rw [simpsonWeights_apply, simpsonCoeff_apply]
    dsimp only [l]
    have hnot : ¬ ((1 : ℕ) = 0 ∨ 1 = 2 * 1) := by omega
    have hodd1 : Odd (1 : ℕ) := by decide
    simp only [Fin.val_one, hnot, ↓reduceIte, hodd1]
    norm_num
  have hw2 : simpsonWeights l 0 1 2 = 1 / 6 := by
    rw [simpsonWeights_apply, simpsonCoeff_apply]
    dsimp only [l]; simp; norm_num
  have hgrid0 : grid 0 = 0 := by
    change uniformGrid 3 0 1 0 = 0
    rw [uniformGrid_apply]; norm_num
  have hgrid1 : grid 1 = 1 / 2 := by
    change uniformGrid 3 0 1 1 = 1 / 2
    rw [uniformGrid_apply]; norm_num
  have hgrid2 : grid 2 = 1 := by
    change uniformGrid 3 0 1 2 = 1
    rw [uniformGrid_apply]; norm_num
  have hA00 : A 0 0 = 1 / 6 := by
    change fredholmQuadMatrix expProdKernel grid grid (simpsonWeights l 0 1) 0 0 = 1 / 6
    rw [fredholmQuadMatrix_apply, expProdKernel_apply, hgrid0, hw0]; norm_num
  have hA01 : A 0 1 = 2 / 3 := by
    change fredholmQuadMatrix expProdKernel grid grid (simpsonWeights l 0 1) 0 1 = 2 / 3
    rw [fredholmQuadMatrix_apply, expProdKernel_apply, hgrid0, hw1]; norm_num
  have hA02 : A 0 2 = 1 / 6 := by
    change fredholmQuadMatrix expProdKernel grid grid (simpsonWeights l 0 1) 0 2 = 1 / 6
    rw [fredholmQuadMatrix_apply, expProdKernel_apply, hgrid0, hw2]; norm_num
  have hA10 : A 1 0 = 1 / 6 := by
    change fredholmQuadMatrix expProdKernel grid grid (simpsonWeights l 0 1) 1 0 = 1 / 6
    rw [fredholmQuadMatrix_apply, expProdKernel_apply, hgrid0, hw0]; norm_num
  have hA20 : A 2 0 = 1 / 6 := by
    change fredholmQuadMatrix expProdKernel grid grid (simpsonWeights l 0 1) 2 0 = 1 / 6
    rw [fredholmQuadMatrix_apply, expProdKernel_apply, hgrid0, hw0]; norm_num
  have hA21 : A 2 1 = 2 / 3 * Real.exp (1 / 2) := by
    change fredholmQuadMatrix expProdKernel grid grid (simpsonWeights l 0 1) 2 1 =
      2 / 3 * Real.exp (1 / 2)
    rw [fredholmQuadMatrix_apply, expProdKernel_apply, hgrid2, hgrid1, hw1]; ring_nf
  have hA22 : A 2 2 = 1 / 6 * Real.exp 1 := by
    change fredholmQuadMatrix expProdKernel grid grid (simpsonWeights l 0 1) 2 2 =
      1 / 6 * Real.exp 1
    rw [fredholmQuadMatrix_apply, expProdKernel_apply, hgrid2, hw2]; ring_nf
  have hβ0_pos : 0 < wgkbBeta A M b 0 := (wgkbBeta_zero_pos_iff A M b).mpr hb
  have hβ0_ne : wgkbBeta A M b 0 ≠ 0 := ne_of_gt hβ0_pos
  have hp0 : wgkbP A M b 0 = (wgkbBeta A M b 0)⁻¹ • b := by
    have hb_eq := wgkbBeta_zero_smul_wgkbP_zero A M b
    conv_rhs => arg 2; rw [← hb_eq]
    rw [smul_smul, inv_mul_cancel₀ hβ0_ne, one_smul]
  have hα0_pos : 0 < wgkbAlpha A M b 0 := by
    have hs0_ne : (M⁻¹ * Aᵀ) *ᵥ wgkbP A M b 0 ≠ 0 := by
      intro h0
      have h00 := congrFun h0 0
      rw [hp0, Matrix.mulVec_smul] at h00
      have hvec0 : ((M⁻¹ * Aᵀ) *ᵥ b) 0 = 6 := by
        change (∑ j : Fin 3, (M⁻¹ * Aᵀ) 0 j * b j) = 6
        rw [Fin.sum_univ_three]
        simp only [hMinv, Matrix.diagonal_mul, Matrix.transpose_apply]
        rw [hw0, hA00, hA10, hA20]
        have hb0' : b 0 = 1 := rfl
        have hb1' : b 1 = 2 := rfl
        have hb2' : b 2 = 3 := rfl
        rw [hb0', hb1', hb2']
        norm_num
      simp only [Pi.smul_apply, smul_eq_mul, hvec0, Pi.zero_apply, mul_eq_zero] at h00
      rcases h00 with hinv | h6
      · exact (inv_ne_zero hβ0_ne) hinv
      · norm_num at h6
    have hs0_w_ne : weightedNorm M ((M⁻¹ * Aᵀ) *ᵥ wgkbP A M b 0) ≠ 0 := by
      intro hw0'; exact hs0_ne ((weightedNorm_eq_zero_iff hM _).mp hw0')
    have hα0_eq : wgkbAlpha A M b 0 = weightedNorm M ((M⁻¹ * Aᵀ) *ᵥ wgkbP A M b 0) := by
      rw [wgkbAlpha_apply, wgkbRec_zero]; rfl
    rw [hα0_eq]
    exact lt_of_le_of_ne (weightedNorm_nonneg _ _) (Ne.symm hs0_w_ne)
  have hα0_ne : wgkbAlpha A M b 0 ≠ 0 := ne_of_gt hα0_pos
  have hq0 : wgkbQ A M b 0 =
      ((wgkbAlpha A M b 0)⁻¹ * (wgkbBeta A M b 0)⁻¹) • ((M⁻¹ * Aᵀ) *ᵥ b) := by
    have hstep : wgkbQ A M b 0 = (wgkbAlpha A M b 0)⁻¹ • ((M⁻¹ * Aᵀ) *ᵥ wgkbP A M b 0) := by
      rw [← wgkbAlpha_zero_smul_wgkbQ_zero hM A b, smul_smul, inv_mul_cancel₀ hα0_ne, one_smul]
    rw [hstep, hp0, Matrix.mulVec_smul, smul_smul]
  have hq0_pos : ∀ j : Fin n, 0 < wgkbQ A M b 0 j := by
    intro j
    rw [hq0, Pi.smul_apply, smul_eq_mul]
    refine mul_pos (mul_pos (inv_pos.mpr hα0_pos) (inv_pos.mpr hβ0_pos)) ?_
    change 0 < ∑ x : Fin 3, (M⁻¹ * Aᵀ) j x * b x
    rw [Fin.sum_univ_three]
    simp only [hMinv, Matrix.diagonal_mul, Matrix.transpose_apply]
    have hwj : 0 < (simpsonWeights l 0 1 j)⁻¹ :=
      inv_pos.mpr (simpsonWeights_pos Nat.one_pos zero_lt_one j)
    have hA_pos : ∀ (i : Fin 3) (k : Fin n), 0 < A i k := fun i k ↦ by
      change 0 < fredholmQuadMatrix expProdKernel grid grid (simpsonWeights l 0 1) i k
      rw [fredholmQuadMatrix_apply]
      exact mul_pos (expProdKernel_pos _ _) (simpsonWeights_pos Nat.one_pos zero_lt_one k)
    have hAj0 := hA_pos 0 j
    have hAj1 := hA_pos 1 j
    have hAj2 := hA_pos 2 j
    have hb0p : (0 : ℝ) < b 0 := by norm_num [b]
    have hb1p : (0 : ℝ) < b 1 := by norm_num [b]
    have hb2p : (0 : ℝ) < b 2 := by norm_num [b]
    positivity
  have hβ1_pos : 0 < wgkbBeta A M b 1 := by
    have hr0_ne : A *ᵥ wgkbQ A M b 0 - wgkbAlpha A M b 0 • wgkbP A M b 0 ≠ 0 := by
      intro hr0
      have hr0_0 := congrFun hr0 0
      have hr0_2 := congrFun hr0 2
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr0_0 hr0_2
      rw [hp0, Pi.smul_apply, smul_eq_mul] at hr0_0 hr0_2
      have hsub1 : (A *ᵥ wgkbQ A M b 0) 0 =
          1 / 6 * wgkbQ A M b 0 0 + 2 / 3 * wgkbQ A M b 0 1 + 1 / 6 * wgkbQ A M b 0 2 := by
        change (∑ j : Fin 3, A 0 j * wgkbQ A M b 0 j) = _
        rw [Fin.sum_univ_three, hA00, hA01, hA02]
      have hsub2 : (A *ᵥ wgkbQ A M b 0) 2 =
          1 / 6 * wgkbQ A M b 0 0 + 2 / 3 * Real.exp (1 / 2) * wgkbQ A M b 0 1 +
            1 / 6 * Real.exp 1 * wgkbQ A M b 0 2 := by
        change (∑ j : Fin 3, A 2 j * wgkbQ A M b 0 j) = _
        rw [Fin.sum_univ_three, hA20, hA21, hA22]
      rw [hsub1] at hr0_0
      rw [hsub2] at hr0_2
      have hlt_exp12 : (1 : ℝ) < Real.exp (1 / 2) := by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
      have hlt_exp1 : (1 : ℝ) < Real.exp 1 := by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
      have hexp1_le : Real.exp 1 < 3 := by
        have hbnd := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 4) (by norm_num)
        rw [abs_le] at hbnd
        have hsum : (∑ m ∈ Finset.range 4, (1 : ℝ) ^ m / (m.factorial : ℝ)) = 8 / 3 := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
        have hrem : |(1 : ℝ)| ^ 4 * ((4 + 1 : ℕ) / ((Nat.factorial 4 : ℝ) * 4)) = 5 / 96 := by
          norm_num [Nat.factorial]
        linarith [hbnd.2]
      have hexp12_lt : Real.exp (1 / 2) < 3 := by
        have h1 : Real.exp (1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
        linarith
      have hq0_0 := hq0_pos 0
      have hq0_1 := hq0_pos 1
      have hq0_2 := hq0_pos 2
      have hb0' : b 0 = 1 := rfl
      have hb2' : b 2 = 3 := rfl
      rw [hb0'] at hr0_0
      rw [hb2'] at hr0_2
      nlinarith
    have hr0_norm_ne : euclidNorm (A *ᵥ wgkbQ A M b 0 - wgkbAlpha A M b 0 • wgkbP A M b 0) ≠ 0 := by
      intro h0; exact hr0_ne ((euclidNorm_eq_zero_iff _).mp h0)
    have hβ1_eq : wgkbBeta A M b 1 =
        euclidNorm (A *ᵥ wgkbQ A M b 0 - wgkbAlpha A M b 0 • wgkbP A M b 0) := by
      rw [wgkbBeta_apply, wgkbRec_succ]; rfl
    rw [hβ1_eq]
    exact lt_of_le_of_ne (euclidNorm_nonneg _) (Ne.symm hr0_norm_ne)
  have hnb : WGKBNonBreakdown A M b 1 := by
    rw [wgkbNonBreakdown_iff]
    intro j; fin_cases j; exact ⟨hα0_pos, hβ1_pos⟩
  have hspr1 := isSPRSol_wgkb_wlsqrIterate hM A hb hnb
  have hphi1 := euclidNorm_mulVec_wlsqrIterate_sub_eq_phiBar hM A hb hnb
  have hρ0_pos : 0 < wlsqrRho A M b 0 :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hβ1_pos))
  have hs0_lt : wgkbBeta A M b 1 / wlsqrRho A M b 0 < 1 := by
    rw [div_lt_one hρ0_pos]
    refine (sq_lt_sq₀ (le_of_lt hβ1_pos) (le_of_lt hρ0_pos)).mp ?_
    rw [wlsqrRho_apply, Real.sq_sqrt (by positivity)]
    have hρbar0_sq : 0 < wlsqrRhoBar A M b 0 ^ 2 := sq_pos_of_pos hα0_pos
    linarith
  have hphi1_lt_phi0 : wlsqrPhiBar A M b 1 < wlsqrPhiBar A M b 0 := by
    have hφ0_pos : 0 < wlsqrPhiBar A M b 0 := hβ0_pos
    have hstep : wlsqrPhiBar A M b 1 =
        (wgkbBeta A M b 1 / wlsqrRho A M b 0) * wlsqrPhiBar A M b 0 := rfl
    rw [hstep]
    exact mul_lt_of_lt_one_left hφ0_pos hs0_lt
  have hdp : IsDiscrepancyStop A M b 1 (wlsqrPhiBar A M b 1) 1 := by
    rw [isDiscrepancyStop_iff]
    refine ⟨le_rfl, ?_, ?_⟩
    · rw [one_mul]
    · simpa only [Nat.sub_self, one_mul] using hphi1_lt_phi0
  let D := canonicalWeightedSVD hM A
  have hD := isWeightedSVD_canonicalWeightedSVD hM A
  refine ⟨hM, hb, ⟨D, hD, isLeast_weightedTikhonovObjective hM hD b one_pos, ?_⟩,
    hnb, hspr1, hphi1, hdp⟩
  intro hk
  exact isSPRSol_wsvd_subspace_twsvdSol hM hD b hk

/-- Joint intended-domain witness for a genuinely non-diagonal SPD matrix `M = Lᵀ * L` (`2 × 2`),
verifying Theorem 3.1 (WSVD), Algorithm 1/2 (WGKB/WLSQR), WGKB–SPR equivalence, and Theorem 5.2
(`wlsqrIterate_eq_inv_mulVec_cholesky_lsqr` and `isSPRSol_cholesky_krylov_mulVec_wlsqrIterate`). -/
theorem exists_nondiagonal_spd_wsvd_wlsqr_witness :
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let M : Matrix (Fin 2) (Fin 2) ℝ := Lᵀ * L
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
    let b : Fin 2 → ℝ := ![1, 0]
    M.PosDef ∧ IsUnit L ∧ b ≠ 0 ∧ (∃ i j, i ≠ j ∧ M i j ≠ 0) ∧
      (∃ D : WeightedSVD 2 2, D.IsWeightedSVD M A) ∧
      WGKBNonBreakdown A M b 1 ∧
      IsSPRSol A M b (colSubmodule (wgkbQMat A M b 1)) (wlsqrIterate A M b 1) ∧
      wlsqrIterate A M b 1 = L⁻¹ *ᵥ wlsqrIterate (A * L⁻¹) 1 b 1 ∧
      IsSPRSol (A * L⁻¹) 1 b
        (Module.End.krylovSubspace (Matrix.mulVecLin ((A * L⁻¹)ᵀ * (A * L⁻¹)))
          ((A * L⁻¹)ᵀ *ᵥ b) 1) (L *ᵥ wlsqrIterate A M b 1) := by
  dsimp only
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Lᵀ * L
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
  let b : Fin 2 → ℝ := ![1, 0]
  have hL_det : L.det = 1 := by simp [L, Matrix.det_fin_two]
  have hL : IsUnit L := (Matrix.isUnit_iff_isUnit_det L).mpr (by rw [hL_det]; exact isUnit_one)
  have hM : M.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, L, Matrix.mul_apply, Fin.sum_univ_two]
    · have hLx : L *ᵥ x ≠ 0 := by
        intro h0
        apply hx
        have hmul := congrArg (fun v ↦ L⁻¹ *ᵥ v) h0
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L (by rw [hL_det]; exact isUnit_one),
          Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
        exact hmul
      have hdot : dotProduct (star x) (M *ᵥ x) = dotProduct (L *ᵥ x) (L *ᵥ x) := by
        simp only [M, star_trivial, ← Matrix.mulVec_mulVec]
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_two]
        ring
      rw [hdot]
      exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
        (Ne.symm (mt dotProduct_self_eq_zero.mp hLx))
  have hb : b ≠ 0 := fun h ↦ by simpa [b] using congrFun h 0
  have hnondiag : ∃ i j, i ≠ j ∧ M i j ≠ 0 := by
    refine ⟨0, 1, by decide, ?_⟩
    simp [M, L, Matrix.mul_apply, Fin.sum_univ_two]
  have hM_val : M = Matrix.of ![![1, 1], ![1, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, L, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hM_inv : M⁻¹ = Matrix.of ![![2, -1], ![-1, 1]] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hM_val]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hβ0_pos : 0 < wgkbBeta A M b 0 := (wgkbBeta_zero_pos_iff A M b).mpr hb
  have hβ0_ne : wgkbBeta A M b 0 ≠ 0 := ne_of_gt hβ0_pos
  have hp0 : wgkbP A M b 0 = b := by
    have hβ0 : wgkbBeta A M b 0 = 1 := by
      rw [wgkbBeta_apply, wgkbRec_zero]; dsimp only
      simp [euclidNorm_apply, dotProduct, b, Fin.sum_univ_two]
    have hb_eq := wgkbBeta_zero_smul_wgkbP_zero A M b
    rwa [hβ0, one_smul] at hb_eq
  have hs0 : (M⁻¹ * Aᵀ) *ᵥ wgkbP A M b 0 = ![2, -1] := by
    rw [hp0, hM_inv]; ext i; fin_cases i <;>
      simp [A, b, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  have hα0_sq : wgkbAlpha A M b 0 ^ 2 = 2 := by
    rw [wgkbAlpha_apply, wgkbRec_zero]; dsimp only
    rw [weightedNorm_sq hM.posSemidef]
    have h1 : dotProduct ((M⁻¹ * Aᵀ) *ᵥ wgkbP A M b 0)
        (M *ᵥ ((M⁻¹ * Aᵀ) *ᵥ wgkbP A M b 0)) = 2 := by
      rw [hs0, hM_val]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      norm_num
    simpa [weightedInner_apply, wgkbP_def, wgkbRec_zero] using h1
  have hα0_pos : 0 < wgkbAlpha A M b 0 := by nlinarith [wgkbAlpha_nonneg A M b 0]
  have hα0_ne : wgkbAlpha A M b 0 ≠ 0 := ne_of_gt hα0_pos
  have hq0 : wgkbQ A M b 0 = (wgkbAlpha A M b 0)⁻¹ • ![2, -1] := by
    rw [← hs0, ← wgkbAlpha_zero_smul_wgkbQ_zero hM A b, smul_smul, inv_mul_cancel₀ hα0_ne,
      one_smul]
  have hr0 : A *ᵥ wgkbQ A M b 0 - wgkbAlpha A M b 0 • wgkbP A M b 0 =
      (wgkbAlpha A M b 0)⁻¹ • ![0, -2] := by
    rw [hq0, hp0, Matrix.mulVec_smul]
    have hα_inv : wgkbAlpha A M b 0 = (wgkbAlpha A M b 0)⁻¹ * 2 := by
      rw [← hα0_sq, sq, ← mul_assoc, inv_mul_cancel₀ hα0_ne, one_mul]
    conv_lhs => enter [2, 1]; rw [hα_inv]
    rw [← smul_smul (a₁ := (wgkbAlpha A M b 0)⁻¹) (a₂ := (2 : ℝ)), ← smul_sub]
    congr 1; ext i; fin_cases i <;> simp [A, b]
  have hβ1_sq : wgkbBeta A M b 1 ^ 2 = 2 := by
    rw [wgkbBeta_apply, wgkbRec_succ]; dsimp only
    rw [euclidNorm_sq]
    change dotProduct (A *ᵥ wgkbQ A M b 0 - wgkbAlpha A M b 0 • wgkbP A M b 0)
      (A *ᵥ wgkbQ A M b 0 - wgkbAlpha A M b 0 • wgkbP A M b 0) = 2
    rw [hr0, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
      inv_pow, hα0_sq]
    simp [dotProduct, Fin.sum_univ_two]
  have hβ1_pos : 0 < wgkbBeta A M b 1 := by nlinarith [wgkbBeta_nonneg A M b 1]
  have hnb : WGKBNonBreakdown A M b 1 := by
    rw [wgkbNonBreakdown_iff]
    intro j; fin_cases j; exact ⟨hα0_pos, hβ1_pos⟩
  have hspr := isSPRSol_wgkb_wlsqrIterate hM A hb hnb
  have hchol := wlsqrIterate_eq_inv_mulVec_cholesky_lsqr (rfl : M = Lᵀ * L) hL A b 1
  have hspr_bar := (isSPRSol_cholesky_krylov_mulVec_wlsqrIterate (rfl : M = Lᵀ * L) hL A hb hnb).2.1
  exact ⟨hM, hL, hb, hnondiag, exists_weightedSVD hM A, hnb, hspr, hchol, hspr_bar⟩

end

end Papers.arxiv_2312_10403
