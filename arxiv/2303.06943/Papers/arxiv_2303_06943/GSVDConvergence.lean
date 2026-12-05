module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "The Joint Bidiagonalization of a
   Matrix Pair with Inaccurate Inner Iterations", arXiv:2303.06943,
   https://arxiv.org/abs/2303.06943, DOI: https://doi.org/10.1137/22m1541083. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06943.InnerInaccuracy
public import Papers.arxiv_2303_06943.BidiagonalQA
public import Papers.arxiv_2303_06943.BidiagonalQL
public import PaperLib.Analysis.Matrix.SingularVectorPerturbation

/-!
# Convergence and Accuracy of Approximate GSVD Components

Formalization of the concluding cross-section `thm4.1`–`thm4.4` bridge of Section 4 together with
Section 5 of Haibo Li, *The Joint Bidiagonalization of a Matrix Pair with Inaccurate Inner
Iterations* (`arXiv:2303.06943`), lines 959–1067.

## Main declarations

* `Papers.arxiv_2303_06943.ReorthJBD.spectralNorm_B_and_Ghat_le_of_hnm`,
  `ReorthJBD.norm_col_Ghat_le_of_hnm`
* `Papers.arxiv_2303_06943.CSDecomp.leftVecA`, `CSDecomp.leftVecL`, `CSDecomp.vector_gsvd_eq`,
  `CSDecomp.col_X_gram_R`
* `Papers.arxiv_2303_06943.BidiagSVD`, `BidiagSVD.exists`, `BidiagSVD.θ_eq_singularValue`,
  `BidiagSVD.sApprox`, `ReorthJBD.xApprox`, `ReorthJBD.ls_x_eq`, `ReorthJBD.xApprox_ne_zero`,
  `ReorthJBD.Bbar_gram_sub_H_eq`
* `Papers.arxiv_2303_06943.RitzConvergenceAt`, `ritzConvergenceAt_of_eq_n`,
  `CSDecomp.singularValueGap_QA_characterization`, `ReorthJBD.thm5_1_sv_accur`,
  `ReorthJBD.thm5_1_rsv_accur_aligned`, `ReorthJBD.thm5_1_rsv_accur`, `ReorthJBD.thm5_1`
* `Papers.arxiv_2303_06943.ReorthJBD.sov_accur_perturbed`, `ReorthJBD.sov_accur_lsqr_stop`

## Source correspondence

Corresponds to `manuscript.tex`, lines 959–1067:
Section 4 conclusion and Section 5.

## Formalization Notes

* Theorem 5.1 (`\label{thm5.1}`, `manuscript.tex:1020–1054`):
  (a) `\gamma_{k_0} = c_{k_0 - 1} - c_{k_0}` omits `c_{k_0} - c_{k_0 + 1}` when `k_0 < n`,
  repaired using `qr.Q_A.singularValueGap i_n` and refuted in
  `Papers.arxiv_2303_06943.erratum_thm5_1_gap_k0_lt_n`;
  (b) line 1040 omits `√2` in `|\sin \theta(w_i, \bar{w}_i)|`, repaired with factor `2` on
  `‖w_i - \bar{w}_i‖`;
  (c) the Euclidean vector norm difference `‖x_i - x_i^{(k_0)}‖` requires acute-angle sign
  alignment `±x_i`, refuted in `Papers.arxiv_2303_06943.erratum_thm5_1_sin_sqrt_two_and_sign`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2303_06943

/-! ### 1. Cross-Section `thm4.1` + `thm4.4` Bridge -/

namespace ReorthJBD

variable {m p n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
  {qr : CompactQR A L} {τ : ℝ}

/-- Combining `ReorthJBD.thm4_1` with `spectralNorm_B_le_of_lanczos` and
`spectralNorm_Ghat_le_of_lanczos_cond_mul_lt_one` when `n ≤ m` and `κ(C) τ < 1`. -/
theorem spectralNorm_B_and_Ghat_le_of_hnm (rjbd : ReorthJBD A L qr τ k) (hnm : n ≤ m)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ < 1) :
    let κ := (Matrix.stackRows A L).pinvL2CondNumber
    let ε_g := κ * τ / (1 - κ * τ)
    Matrix.spectralNorm rjbd.B - 1 ≤ 2 * Real.sqrt n * (k : ℝ) * ε_g ∧
      Matrix.spectralNorm rjbd.Ghat ≤
        Real.sqrt n * ε_g * (1 + 2 * Real.sqrt n * (k : ℝ) * ε_g) *
          Matrix.spectralNorm rjbd.Bhat⁻¹ := by
  intro κ ε_g
  obtain ⟨Ubar, E, hUbar, hlanc, _, _, hE_cond⟩ := rjbd.thm4_1 hnm
  have hE : Matrix.spectralNorm E ≤ 2 * Real.sqrt n * (k : ℝ) * ε_g := (hE_cond hκτ).1
  have hB := (rjbd.spectralNorm_B_le_of_lanczos Ubar E hUbar hlanc).trans (add_le_add_right hE 1)
  have hG := rjbd.spectralNorm_Ghat_le_of_lanczos_cond_mul_lt_one hκτ Ubar E hUbar hlanc
  have hε : 0 ≤ ε_g := div_nonneg
    (mul_nonneg (Matrix.pinvL2CondNumber_nonneg _) rjbd.τ_nonneg) (sub_pos.mpr hκτ).le
  refine ⟨by linarith, hG.trans (mul_le_mul_of_nonneg_right ?_ (Matrix.spectralNorm_nonneg _))⟩
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (Real.sqrt_nonneg n) hε)

/-- Columnwise Lanczos-based Euclidean norm bound on `\hat{g}_i` when `n ≤ m` and `κ(C) τ < 1`. -/
theorem norm_col_Ghat_le_of_hnm (rjbd : ReorthJBD A L qr τ k) (hnm : n ≤ m)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ < 1) (i : Fin k) :
    let κ := (Matrix.stackRows A L).pinvL2CondNumber
    let ε_g := κ * τ / (1 - κ * τ)
    ‖WithLp.toLp 2 (rjbd.Ghat.col i)‖ ≤
      Real.sqrt n * ε_g * (1 + 2 * Real.sqrt n * (k : ℝ) * ε_g) *
        Matrix.spectralNorm rjbd.Bhat⁻¹ :=
  (rjbd.norm_col_Ghat_le i).trans (rjbd.spectralNorm_B_and_Ghat_le_of_hnm hnm hκτ).2

end ReorthJBD

/-! ### 2. Vector GSVD System -/

namespace CSDecomp

variable {m p n : ℕ} {Q_A : Matrix (Fin m) (Fin n) ℝ} {Q_L : Matrix (Fin p) (Fin n) ℝ}

/-- Active `j`-th left generalized singular vector `p_{A,j} ∈ ℝ^m` associated with `CSDecomp`. -/
def leftVecA (cs : CSDecomp Q_A Q_L) (j : Fin n) : Fin m → ℝ :=
  if hj : j.1 < cs.q + cs.l then cs.P_A.col ⟨j.1, lt_of_lt_of_le hj cs.ql_le_m⟩ else 0

/-- Active `j`-th left generalized singular vector `p_{L,j} ∈ ℝ^p` associated with `CSDecomp`. -/
def leftVecL (cs : CSDecomp Q_A Q_L) (j : Fin n) : Fin p → ℝ :=
  if _hj : cs.q ≤ j.1 then cs.P_L.col ⟨j.1 + p - n, by have := cs.n_sub_q_le_p; omega⟩ else 0

/-- Definitional expansion of `CSDecomp.leftVecA`. -/
theorem leftVecA_def (cs : CSDecomp Q_A Q_L) (j : Fin n) :
    cs.leftVecA j =
      if hj : j.1 < cs.q + cs.l then cs.P_A.col ⟨j.1, lt_of_lt_of_le hj cs.ql_le_m⟩ else 0 := by
  rfl

/-- Definitional expansion of `CSDecomp.leftVecL`. -/
theorem leftVecL_def (cs : CSDecomp Q_A Q_L) (j : Fin n) :
    cs.leftVecL j =
      if _hj : cs.q ≤ j.1 then
        cs.P_L.col ⟨j.1 + p - n, by have := cs.n_sub_q_le_p; omega⟩
      else 0 := by rfl

private theorem orth_transpose_mulVec_col {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (k : Fin d) :
    Uᵀ *ᵥ U.col k = Pi.single k 1 := by
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
  ext r
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.col_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using
      congrFun (congrFun hUtU r) k

private theorem C_A_apply_eq_fullC (cs : CSDecomp Q_A Q_L) (i : Fin m) (j : Fin n) :
    cs.C_A i j = if i.1 = j.1 ∧ j.1 < cs.q + cs.l then cs.fullC j else 0 := by
  rw [cs.C_A_def, Matrix.gsvdSigmaB_apply, cs.fullC_def]
  by_cases hij : i.1 = j.1
  · by_cases hq : j.1 < cs.q
    · have hjl : j.1 < cs.q + cs.l := by omega
      simp [hij, hq, hjl]
    · have hge : cs.q ≤ j.1 := not_lt.mp hq
      by_cases hjl : j.1 < cs.q + cs.l <;> simp [hij, hq, hge, hjl]
  · simp [hij]

private theorem S_L_apply_eq_fullS (cs : CSDecomp Q_A Q_L) (i : Fin p) (j : Fin n) :
    cs.S_L i j = if cs.q ≤ j.1 ∧ i.1 + n = j.1 + p then cs.fullS j else 0 := by
  rw [cs.S_L_def, Matrix.gsvdSigmaC_apply, cs.fullS_def]
  by_cases hj : cs.q ≤ j.1
  · have hnq : ¬ j.1 < cs.q := not_lt.mpr hj
    by_cases hsum : i.1 + n = j.1 + p
    · by_cases hjl : j.1 < cs.q + cs.l
      · simp [hj, hnq, hjl, hsum]
      · have hge : cs.q + cs.l ≤ j.1 := not_lt.mp hjl
        simp [hj, hnq, hjl, hge, j.2, hsum]
    · simp [hj, hsum]
  · have hge : ¬ cs.q + cs.l ≤ j.1 := by omega
    simp [hj, hge]

private theorem P_A_C_A_rels (cs : CSDecomp Q_A Q_L) (j : Fin n) :
    (cs.P_A * cs.C_A) *ᵥ Pi.single j 1 = cs.fullC j • cs.leftVecA j ∧
      cs.C_Aᵀ *ᵥ (cs.P_Aᵀ *ᵥ cs.leftVecA j) = cs.fullC j • Pi.single j 1 := by
  rw [← Matrix.mulVec_mulVec, cs.leftVecA_def]
  by_cases hj : j.1 < cs.q + cs.l
  · let i₀ : Fin m := ⟨j.1, lt_of_lt_of_le hj cs.ql_le_m⟩
    have hCA : cs.C_A *ᵥ Pi.single j 1 = cs.fullC j • Pi.single i₀ 1 := by
      ext i; rw [Matrix.mulVec_single_one, Matrix.col_apply, cs.C_A_apply_eq_fullC]
      have hiff : i.1 = j.1 ↔ i = i₀ := ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
      simp [hj, hiff, Pi.single_apply]
    refine ⟨by simp [hj, i₀, hCA, Matrix.mulVec_smul], ?_⟩
    simp only [hj, ↓reduceDIte, orth_transpose_mulVec_col cs.P_A_mem]
    ext k; rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply,
      cs.C_A_apply_eq_fullC]
    by_cases hkj : k = j
    · subst hkj; simp [hj]
    · have hne : j.1 ≠ k.1 := fun h ↦ hkj (Fin.ext h.symm)
      simp [hkj, hne]
  · have hc0 : cs.fullC j = 0 := by
      rw [cs.fullC_def]; have hq : ¬ j.1 < cs.q := by omega
      simp [hq, hj]
    refine ⟨?_, by simp [hj, hc0]⟩
    have h0 : cs.C_A *ᵥ Pi.single j 1 = 0 := by
      ext i; rw [Matrix.mulVec_single_one, Matrix.col_apply, cs.C_A_apply_eq_fullC]; simp [hj]
    simp [hj, hc0, h0]

private theorem P_L_S_L_rels (cs : CSDecomp Q_A Q_L) (j : Fin n) :
    (cs.P_L * cs.S_L) *ᵥ Pi.single j 1 = cs.fullS j • cs.leftVecL j ∧
      cs.S_Lᵀ *ᵥ (cs.P_Lᵀ *ᵥ cs.leftVecL j) = cs.fullS j • Pi.single j 1 := by
  have hnp := cs.n_sub_q_le_p
  rw [← Matrix.mulVec_mulVec, cs.leftVecL_def]
  by_cases hj : cs.q ≤ j.1
  · let i₀ : Fin p := ⟨j.1 + p - n, by omega⟩
    have hSL : cs.S_L *ᵥ Pi.single j 1 = cs.fullS j • Pi.single i₀ 1 := by
      ext i; rw [Matrix.mulVec_single_one, Matrix.col_apply, cs.S_L_apply_eq_fullS]
      have hiff : i.1 + n = j.1 + p ↔ i = i₀ :=
        ⟨fun h ↦ Fin.ext (by dsimp [i₀]; omega), fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [i₀] at hv; omega⟩
      simp [hj, hiff, Pi.single_apply]
    refine ⟨by simp [hj, i₀, hSL, Matrix.mulVec_smul], ?_⟩
    simp only [hj, ↓reduceDIte, orth_transpose_mulVec_col cs.P_L_mem]
    ext k; rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply,
      cs.S_L_apply_eq_fullS]
    by_cases hkj : k = j
    · subst hkj; have heq : i₀.1 + n = k.1 + p := by dsimp [i₀]; omega
      simp [hj, show k.1 + p - n + n = k.1 + p from heq]
    · have hne : i₀.1 + n ≠ k.1 + p := fun h ↦ hkj (Fin.ext (by dsimp [i₀] at h; omega))
      simp [hkj, show ¬ j.1 + p - n + n = k.1 + p from hne]
  · have hs0 : cs.fullS j = 0 := by rw [cs.fullS_def]; simp [not_le.mp hj]
    refine ⟨?_, by simp [hj, hs0]⟩
    have h0 : cs.S_L *ᵥ Pi.single j 1 = 0 := by
      ext i; rw [Matrix.mulVec_single_one, Matrix.col_apply, cs.S_L_apply_eq_fullS]; simp [hj]
    simp [hj, hs0, h0]

/-- Vector form of the GSVD of `{A, L}`: with `X := qr.R⁻¹ * cs.W` and
`x_j := X.col j`, `A x_j = c_j p_{A,j}`, `L x_j = s_j p_{L,j}`, `s_j Aᵀ p_{A,j} = c_j Lᵀ p_{L,j}`,
and `x_jᵀ (Aᵀ A + Lᵀ L) x_j = 1`. -/
theorem vector_gsvd_eq {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
    (qr : CompactQR A L) (cs : CSDecomp qr.Q_A qr.Q_L) (j : Fin n) :
    let X : Matrix (Fin n) (Fin n) ℝ := qr.R⁻¹ * cs.W
    let x_j : Fin n → ℝ := X.col j
    A *ᵥ x_j = cs.fullC j • cs.leftVecA j ∧
      L *ᵥ x_j = cs.fullS j • cs.leftVecL j ∧
      cs.fullS j • (Aᵀ *ᵥ cs.leftVecA j) = cs.fullC j • (Lᵀ *ᵥ cs.leftVecL j) ∧
      dotProduct x_j ((Aᵀ * A + Lᵀ * L) *ᵥ x_j) = 1 := by
  intro X x_j
  have hRR : qr.R * qr.R⁻¹ = 1 :=
    Matrix.mul_nonsing_inv qr.R ((Matrix.isUnit_iff_isUnit_det qr.R).mp qr.isUnit_R)
  have hRx : qr.R *ᵥ x_j = cs.W.col j := by
    have hcol : x_j = qr.R⁻¹ *ᵥ cs.W.col j := by
      dsimp only [x_j, X]
      rw [← Matrix.mulVec_single_one (qr.R⁻¹ * cs.W), ← Matrix.mulVec_mulVec,
        Matrix.mulVec_single_one]
    rw [hcol, Matrix.mulVec_mulVec, hRR, Matrix.one_mulVec]
  have hWj : cs.Wᵀ *ᵥ cs.W.col j = Pi.single j 1 := orth_transpose_mulVec_col cs.W_mem j
  refine ⟨?_, ?_, ?_, cs.col_X_normal qr j⟩
  · have hA1 : A *ᵥ x_j = qr.Q_A *ᵥ cs.W.col j :=
      (congrArg (· *ᵥ x_j) qr.eq_A).trans
        ((Matrix.mulVec_mulVec x_j qr.Q_A qr.R).symm.trans (by rw [hRx]))
    have hQA_fac : qr.Q_A = (cs.P_A * cs.C_A) * cs.Wᵀ := cs.eq_QA.trans (by rw [← cs.C_A_def])
    have hA2 : qr.Q_A *ᵥ cs.W.col j = (cs.P_A * cs.C_A) *ᵥ (cs.Wᵀ *ᵥ cs.W.col j) :=
      (congrArg (· *ᵥ cs.W.col j) hQA_fac).trans (Matrix.mulVec_mulVec _ _ _).symm
    exact hA1.trans (hA2.trans (by rw [hWj, (cs.P_A_C_A_rels j).1]))
  · have hL1 : L *ᵥ x_j = qr.Q_L *ᵥ cs.W.col j :=
      (congrArg (· *ᵥ x_j) qr.eq_L).trans
        ((Matrix.mulVec_mulVec x_j qr.Q_L qr.R).symm.trans (by rw [hRx]))
    have hQL_fac : qr.Q_L = (cs.P_L * cs.S_L) * cs.Wᵀ := cs.eq_QL.trans (by rw [← cs.S_L_def])
    have hL2 : qr.Q_L *ᵥ cs.W.col j = (cs.P_L * cs.S_L) *ᵥ (cs.Wᵀ *ᵥ cs.W.col j) :=
      (congrArg (· *ᵥ cs.W.col j) hQL_fac).trans (Matrix.mulVec_mulVec _ _ _).symm
    exact hL1.trans (hL2.trans (by rw [hWj, (cs.P_L_S_L_rels j).1]))
  · have hQA_fac : qr.Q_A = cs.P_A * cs.C_A * cs.Wᵀ := cs.eq_QA.trans (by rw [← cs.C_A_def])
    have hA_fac : A = cs.P_A * cs.C_A * cs.Wᵀ * qr.R :=
      qr.eq_A.trans (congrArg (· * qr.R) hQA_fac)
    have hAt : Aᵀ *ᵥ cs.leftVecA j = cs.fullC j • (qr.Rᵀ *ᵥ cs.W.col j) := by
      calc Aᵀ *ᵥ cs.leftVecA j
          = (cs.P_A * cs.C_A * cs.Wᵀ * qr.R)ᵀ *ᵥ cs.leftVecA j :=
            congrArg (·ᵀ *ᵥ cs.leftVecA j) hA_fac
        _ = qr.Rᵀ *ᵥ (cs.W *ᵥ (cs.C_Aᵀ *ᵥ (cs.P_Aᵀ *ᵥ cs.leftVecA j))) := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
              Matrix.mul_assoc]
        _ = cs.fullC j • (qr.Rᵀ *ᵥ cs.W.col j) := by
            rw [(cs.P_A_C_A_rels j).2, Matrix.mulVec_smul, Matrix.mulVec_single_one,
              Matrix.mulVec_smul]
    have hQL_fac : qr.Q_L = cs.P_L * cs.S_L * cs.Wᵀ := cs.eq_QL.trans (by rw [← cs.S_L_def])
    have hL_fac : L = cs.P_L * cs.S_L * cs.Wᵀ * qr.R :=
      qr.eq_L.trans (congrArg (· * qr.R) hQL_fac)
    have hLt : Lᵀ *ᵥ cs.leftVecL j = cs.fullS j • (qr.Rᵀ *ᵥ cs.W.col j) := by
      calc Lᵀ *ᵥ cs.leftVecL j
          = (cs.P_L * cs.S_L * cs.Wᵀ * qr.R)ᵀ *ᵥ cs.leftVecL j :=
            congrArg (·ᵀ *ᵥ cs.leftVecL j) hL_fac
        _ = qr.Rᵀ *ᵥ (cs.W *ᵥ (cs.S_Lᵀ *ᵥ (cs.P_Lᵀ *ᵥ cs.leftVecL j))) := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
              Matrix.mul_assoc]
        _ = cs.fullS j • (qr.Rᵀ *ᵥ cs.W.col j) := by
            rw [(cs.P_L_S_L_rels j).2, Matrix.mulVec_smul, Matrix.mulVec_single_one,
              Matrix.mulVec_smul]
    rw [hAt, hLt, smul_smul, smul_smul, mul_comm]

/-- Normalization in `R`-Gram form `x_jᵀ Rᵀ R x_j = 1`. -/
theorem col_X_gram_R {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
    (qr : CompactQR A L) (cs : CSDecomp qr.Q_A qr.Q_L) (j : Fin n) :
    let X := qr.R⁻¹ * cs.W
    dotProduct (X.col j) ((qr.Rᵀ * qr.R) *ᵥ X.col j) = 1 := by
  have hsum : Aᵀ * A + Lᵀ * L = qr.Rᵀ * qr.R := by
    rw [← Matrix.transpose_stackRows_mul_stackRows, qr.eq_mul, Matrix.transpose_mul,
      Matrix.mul_assoc qr.Rᵀ _ (Matrix.stackRows qr.Q_A qr.Q_L * qr.R),
      ← Matrix.mul_assoc (Matrix.stackRows qr.Q_A qr.Q_L)ᵀ,
      Matrix.isOrthonormalCols_iff.mp qr.orthonormalCols, Matrix.one_mul]
  simpa only [hsum] using cs.col_X_normal qr j

end CSDecomp

/-! ### 3. SVD of `B_k`, Consistent System `\label{ls_x}`, and Gram Relation -/

/-- Orthogonal singular value decomposition `B = P * diagonal θ * Yᵀ`. -/
@[ext]
structure BidiagSVD {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) where
  /-- Left orthogonal matrix `P_k ∈ O(k)`. -/
  P : Matrix (Fin k) (Fin k) ℝ
  /-- Right orthogonal matrix `Y_k ∈ O(k)`. -/
  Y : Matrix (Fin k) (Fin k) ℝ
  /-- Ordered nonnegative singular values `c_1^{(k)} ≥ ... ≥ c_k^{(k)} ≥ 0`. -/
  θ : Fin k → ℝ
  /-- Orthogonality of `P_k`. -/
  P_mem : P ∈ Matrix.orthogonalGroup (Fin k) ℝ
  /-- Orthogonality of `Y_k`. -/
  Y_mem : Y ∈ Matrix.orthogonalGroup (Fin k) ℝ
  /-- Nonnegativity of `θ`. -/
  θ_nonneg : ∀ i : Fin k, 0 ≤ θ i
  /-- Antitone ordering of `θ`. -/
  θ_anti : Antitone θ
  /-- Factorization `B = P * diagonal θ * Yᵀ`. -/
  eq_svd : B = P * Matrix.diagonal θ * Yᵀ

namespace BidiagSVD

private theorem fullSVD_sigmaMatrix_eq_diagonal {k : ℕ} (D : Matrix.FullSVD k k) :
    D.sigmaMatrix = Matrix.diagonal (fun i : Fin k ↦ D.s (Fin.cast (min_self k).symm i)) := by
  ext a b
  rw [Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab; simp; rfl
  · have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
    simp [hab, hne]

/-- Every `k × k` real matrix `B` admits a `BidiagSVD`. -/
theorem «exists» {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) : Nonempty (BidiagSVD B) := by
  obtain ⟨D, hU, hV, hs_nn, hs_anti, hBeval⟩ := Matrix.exists_fullSVD B
  refine ⟨⟨D.U, D.V, fun i ↦ D.s (Fin.cast (min_self k).symm i), hU, hV, fun _ ↦ hs_nn _,
    fun a b hab ↦ hs_anti (show Fin.cast (min_self k).symm a ≤ Fin.cast (min_self k).symm b from
      hab), ?_⟩⟩
  rw [hBeval, Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_eq_diagonal]

/-- Every diagonal entry `svd.θ i` equals `B.singularValue i`. -/
theorem θ_eq_singularValue {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} (svd : BidiagSVD B)
    (i : Fin k) : svd.θ i = B.singularValue i := by
  let D : Matrix.FullSVD k k := ⟨svd.P, svd.θ ∘ Fin.cast (min_self k), svd.Y⟩
  have hfull : D.IsFullSVD B :=
    ⟨svd.P_mem, svd.Y_mem, fun _ ↦ svd.θ_nonneg _,
      fun a b hab ↦ svd.θ_anti (show Fin.cast (min_self k) a ≤ Fin.cast (min_self k) b from hab),
      by
        rw [Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_eq_diagonal]
        simpa [D, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] using svd.eq_svd⟩
  rw [Matrix.singularValue_def]
  simpa only [D, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.val_cast] using
    hfull.singularValues_eq (Fin.cast (min_self k).symm i)

/-- Approximate generalized sine component `s_i^{(k)} = \sqrt{1 - (c_i^{(k)})^2}`. -/
noncomputable def sApprox {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} (svd : BidiagSVD B)
    (i : Fin k) : ℝ :=
  Real.sqrt (1 - svd.θ i ^ 2)

/-- Definitional expansion of `BidiagSVD.sApprox`. -/
theorem sApprox_def {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} (svd : BidiagSVD B) (i : Fin k) :
    svd.sApprox i = Real.sqrt (1 - svd.θ i ^ 2) := by rfl

/-- Pythagorean identity `(c_i^{(k)})^2 + (s_i^{(k)})^2 = 1` when `c_i^{(k)} ≤ 1`. -/
theorem θ_sq_add_sApprox_sq {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} (svd : BidiagSVD B)
    (i : Fin k) (hθ : svd.θ i ≤ 1) :
    svd.θ i ^ 2 + svd.sApprox i ^ 2 = 1 := by
  rw [svd.sApprox_def, Real.sq_sqrt (by nlinarith [svd.θ_nonneg i])]; ring

end BidiagSVD

namespace ReorthJBD

variable {m p n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
  {qr : CompactQR A L} {τ : ℝ}

/-- Approximate right generalized singular vector `x_i^{(k)} = R⁻¹ V_k y_i^{(k)}`. -/
noncomputable def xApprox (rjbd : ReorthJBD A L qr τ k) (svd : BidiagSVD rjbd.B) (i : Fin k) :
    Fin n → ℝ :=
  qr.R⁻¹ *ᵥ (colsMatrix (fun j : Fin k ↦ rjbd.v j.castSucc) *ᵥ svd.Y.col i)

/-- Definitional expansion of `ReorthJBD.xApprox`. -/
theorem xApprox_def (rjbd : ReorthJBD A L qr τ k) (svd : BidiagSVD rjbd.B) (i : Fin k) :
    rjbd.xApprox svd i =
      qr.R⁻¹ *ᵥ (colsMatrix (fun j : Fin k ↦ rjbd.v j.castSucc) *ᵥ svd.Y.col i) := by rfl

/-- Consistent least-squares characterization `\label{ls_x}`: `C x_i^{(k)} = \widetilde{V}_k y_i`
with zero residual `\tilde{s}_i = 0`, and `x_i^{(k)} = C⁺ (\widetilde{V}_k y_i)`. -/
theorem ls_x_eq (rjbd : ReorthJBD A L qr τ k) (svd : BidiagSVD rjbd.B) (i : Fin k) :
    Matrix.stackRows A L *ᵥ rjbd.xApprox svd i =
        colsMatrix (fun j : Fin k ↦ rjbd.vtilde j.castSucc) *ᵥ svd.Y.col i ∧
      rjbd.xApprox svd i =
        (Matrix.stackRows A L).pinv *ᵥ
          (colsMatrix (fun j : Fin k ↦ rjbd.vtilde j.castSucc) *ᵥ svd.Y.col i) := by
  have hRR : qr.R * qr.R⁻¹ = 1 :=
    Matrix.mul_nonsing_inv qr.R ((Matrix.isUnit_iff_isUnit_det qr.R).mp qr.isUnit_R)
  have hQV : qr.Q * colsMatrix (fun j : Fin k ↦ rjbd.v j.castSucc) =
      colsMatrix (fun j : Fin k ↦ rjbd.vtilde j.castSucc) := by
    rw [mul_colsMatrix]; congr 1; funext j; exact (rjbd.vtilde_eq_Q_mulVec j.castSucc).symm
  have hcons : Matrix.stackRows A L *ᵥ rjbd.xApprox svd i =
      colsMatrix (fun j : Fin k ↦ rjbd.vtilde j.castSucc) *ᵥ svd.Y.col i := by
    let v_y := colsMatrix (fun j : Fin k ↦ rjbd.v j.castSucc) *ᵥ svd.Y.col i
    calc Matrix.stackRows A L *ᵥ rjbd.xApprox svd i
        = (qr.Q * qr.R) *ᵥ (qr.R⁻¹ *ᵥ v_y) := by rw [qr.eq_mul, ← qr.Q_def, rjbd.xApprox_def]
      _ = ((qr.Q * qr.R) * qr.R⁻¹) *ᵥ v_y := Matrix.mulVec_mulVec _ _ _
      _ = (qr.Q * (qr.R * qr.R⁻¹)) *ᵥ v_y := by rw [Matrix.mul_assoc]
      _ = qr.Q *ᵥ v_y := by rw [hRR, Matrix.mul_one]
      _ = (qr.Q * colsMatrix fun j : Fin k ↦ rjbd.v j.castSucc) *ᵥ svd.Y.col i :=
          Matrix.mulVec_mulVec _ _ _
      _ = colsMatrix (fun j : Fin k ↦ rjbd.vtilde j.castSucc) *ᵥ svd.Y.col i := by rw [hQV]
  refine ⟨hcons, ?_⟩
  rw [← hcons, Matrix.mulVec_mulVec,
    Matrix.pinv_mul_self_eq_one_of_mulVec_injective qr.mulVec_injective_C,
    Matrix.one_mulVec]

/-- Nonvanishing `x_i^{(k)} ≠ 0` of every approximate right generalized singular vector. -/
theorem xApprox_ne_zero (rjbd : ReorthJBD A L qr τ k) (svd : BidiagSVD rjbd.B) (i : Fin k) :
    rjbd.xApprox svd i ≠ 0 := by
  intro hx0
  have hCx := (rjbd.ls_x_eq svd i).1
  have hnorm : ‖WithLp.toLp 2 (Matrix.stackRows A L *ᵥ rjbd.xApprox svd i)‖ = 1 := by
    rw [hCx, norm_mulVec_of_isOrthonormalCols rjbd.vtilde_prefix_ortho]
    have hYtY : svd.Yᵀ * svd.Y = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp svd.Y_mem
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_toLp_sq_eq_dotProduct, one_pow]
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply, Matrix.one_apply_eq,
      dotProduct] using congrFun (congrFun hYtY i) i
  rw [hx0, Matrix.mulVec_zero, show WithLp.toLp 2 (0 : Fin (m + p) → ℝ) = 0 from rfl,
    norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Perturbed Gram spectral decomposition `\bar{B}_kᵀ \bar{B}_k - H_k = Y_k (I_k - \Theta_k^2) Y_kᵀ`
combining `\label{svd_Bk}` with `\label{3.18}`. -/
theorem Bbar_gram_sub_H_eq (rjbd : ReorthJBD A L qr τ k) (svd : BidiagSVD rjbd.B) :
    rjbd.Bbarᵀ * rjbd.Bbar - rjbd.H =
      svd.Y * Matrix.diagonal (fun i : Fin k ↦ 1 - svd.θ i ^ 2) * svd.Yᵀ := by
  have hPtP : svd.Pᵀ * svd.P = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp svd.P_mem
  have hYYt : svd.Y * svd.Yᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp svd.Y_mem
  have hBtB : rjbd.Bᵀ * rjbd.B = svd.Y * Matrix.diagonal (fun i ↦ svd.θ i ^ 2) * svd.Yᵀ := by
    conv_lhs => rw [svd.eq_svd]
    calc (svd.P * Matrix.diagonal svd.θ * svd.Yᵀ)ᵀ * (svd.P * Matrix.diagonal svd.θ * svd.Yᵀ)
        = svd.Y * Matrix.diagonal svd.θ * (svd.Pᵀ * svd.P) * Matrix.diagonal svd.θ * svd.Yᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
            Matrix.mul_assoc]
      _ = svd.Y * (Matrix.diagonal svd.θ * Matrix.diagonal svd.θ) * svd.Yᵀ := by
          rw [hPtP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = svd.Y * Matrix.diagonal (fun i ↦ svd.θ i ^ 2) * svd.Yᵀ := by
          rw [Matrix.diagonal_mul_diagonal]; congr 3; funext i; exact (sq (svd.θ i)).symm
  have hsub : rjbd.Bbarᵀ * rjbd.Bbar - rjbd.H = 1 - rjbd.Bᵀ * rjbd.B := by
    ext a b
    have hab := congrFun (congrFun rjbd.eq_3_18 a) b
    simp only [Matrix.add_apply, Matrix.sub_apply] at hab ⊢; linarith
  have hdiag : Matrix.diagonal (fun _ : Fin k ↦ (1 : ℝ)) -
      Matrix.diagonal (fun i : Fin k ↦ svd.θ i ^ 2) =
      Matrix.diagonal (fun i : Fin k ↦ 1 - svd.θ i ^ 2) := by
    ext a b; by_cases hab : a = b <;> simp [hab]
  rw [hsub, hBtB]
  symm
  rw [← hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.diagonal_one, Matrix.mul_one, hYYt]

end ReorthJBD

/-! ### 4. Assumption 1 and Repaired Theorem 5.1 -/

/-- Ritz convergence hypothesis at stopping step `k₀` and index `i : Fin k₀`:
`wbar` is a unit right singular vector of `\bar{Q}_A = Q_A + E` for `\bar{c}_i`, approximated by
`(svd.θ i, V_{k₀} y_i^{(k₀)})` within tolerances `(δ_c, δ_w)`. -/
def RitzConvergenceAt {m p n k₀ : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} {qr : CompactQR A L} {τ : ℝ}
    (rjbd : ReorthJBD A L qr τ k₀) (svd : BidiagSVD rjbd.B)
    (E : Matrix (Fin m) (Fin n) ℝ) (i : Fin k₀)
    (wbar : EuclideanSpace ℝ (Fin n)) (δ_c δ_w : ℝ) : Prop :=
  let i_n : Fin n := Fin.castLE rjbd.k_le_n i
  ‖wbar‖ = 1 ∧
    ((qr.Q_A + E)ᵀ * (qr.Q_A + E)).toEuclideanLin wbar =
      ((qr.Q_A + E).singularValue i_n ^ 2) • wbar ∧
    |(qr.Q_A + E).singularValue i_n - svd.θ i| ≤ δ_c ∧
    ‖wbar - WithLp.toLp 2
      (colsMatrix (fun j : Fin k₀ ↦ rjbd.v j.castSucc) *ᵥ svd.Y.col i)‖ ≤ δ_w

/-- Definitional expansion of `RitzConvergenceAt`. -/
theorem ritzConvergenceAt_def {m p n k₀ : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} {qr : CompactQR A L} {τ : ℝ}
    (rjbd : ReorthJBD A L qr τ k₀) (svd : BidiagSVD rjbd.B)
    (E : Matrix (Fin m) (Fin n) ℝ) (i : Fin k₀)
    (wbar : EuclideanSpace ℝ (Fin n)) (δ_c δ_w : ℝ) :
    RitzConvergenceAt rjbd svd E i wbar δ_c δ_w ↔
      let i_n : Fin n := Fin.castLE rjbd.k_le_n i
      ‖wbar‖ = 1 ∧
        ((qr.Q_A + E)ᵀ * (qr.Q_A + E)).toEuclideanLin wbar =
          ((qr.Q_A + E).singularValue i_n ^ 2) • wbar ∧
        |(qr.Q_A + E).singularValue i_n - svd.θ i| ≤ δ_c ∧
        ‖wbar - WithLp.toLp 2
          (colsMatrix (fun j : Fin k₀ ↦ rjbd.v j.castSucc) *ᵥ svd.Y.col i)‖ ≤ δ_w := by rfl

private theorem norm_col_of_isOrthonormalCols {d r : ℕ} {M : Matrix (Fin d) (Fin r) ℝ}
    (hM : M.IsOrthonormalCols) (i : Fin r) :
    ‖(WithLp.toLp 2 (M.col i) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
  have hdiag : (Mᵀ * M) i i = 1 := by
    simpa only [Matrix.one_apply_eq] using
      congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hM) i) i
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [norm_toLp_sq_eq_dotProduct, one_pow]
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply, dotProduct] using hdiag

/-- At `k₀ = n`, `RitzConvergenceAt` holds with exact zero tolerances `δ_c = 0` and `δ_w = 0` for
`wbar = V_n *ᵥ svd.Y.col i` whenever `(Q_A + E) V_n = Ubar B_n` with column-orthonormal `Ubar`. -/
theorem ritzConvergenceAt_of_eq_n {m p n k₀ : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} {qr : CompactQR A L} {τ : ℝ}
    (rjbd : ReorthJBD A L qr τ k₀) (svd : BidiagSVD rjbd.B)
    {Ubar : Matrix (Fin m) (Fin k₀) ℝ} {E : Matrix (Fin m) (Fin n) ℝ}
    (hUbar : Ubar.IsOrthonormalCols)
    (hlanc : (qr.Q_A + E) * colsMatrix (fun j : Fin k₀ ↦ rjbd.v j.castSucc) = Ubar * rjbd.B)
    (hkn : k₀ = n) (i : Fin k₀) :
    RitzConvergenceAt rjbd svd E i
      (WithLp.toLp 2 (colsMatrix (fun j : Fin k₀ ↦ rjbd.v j.castSucc) *ᵥ svd.Y.col i)) 0 0 := by
  subst hkn
  let V_n : Matrix (Fin k₀) (Fin k₀) ℝ := colsMatrix fun j : Fin k₀ ↦ rjbd.v j.castSucc
  have hVn_mem : V_n ∈ Matrix.orthogonalGroup (Fin k₀) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin k₀) ℝ).mpr
      (Matrix.isOrthonormalCols_iff.mp rjbd.V_prefix_isOrthonormalCols)
  have hmin : min m k₀ = k₀ := min_eq_right hUbar.le_of_fin
  have hUP_orth : (Ubar * svd.P).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    calc (Ubar * svd.P)ᵀ * (Ubar * svd.P)
        = svd.Pᵀ * (Ubarᵀ * Ubar) * svd.P := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.isOrthonormalCols_iff.mp hUbar, Matrix.mul_one,
          (Matrix.mem_orthogonalGroup_iff' (Fin k₀) ℝ).mp svd.P_mem]
  have hVY_orth : (V_n * svd.Y).IsOrthonormalCols :=
    Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' (Fin k₀) ℝ).mp
      (Submonoid.mul_mem _ hVn_mem svd.Y_mem))
  let D₀ : Matrix.CompactSVD m k₀ k₀ := ⟨Ubar * svd.P, svd.θ, V_n * svd.Y⟩
  have hQAE_eq : qr.Q_A + E = D₀.eval := by
    have h1 : qr.Q_A + E = Ubar * rjbd.B * V_nᵀ := by
      rw [← hlanc, Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff (Fin k₀) ℝ).mp hVn_mem,
        Matrix.mul_one]
    rw [h1, svd.eq_svd, Matrix.CompactSVD.eval_def]
    simp only [D₀, Matrix.transpose_mul, Matrix.mul_assoc]
  have hD₀ : D₀.IsCompactSVD (qr.Q_A + E) := ⟨hUP_orth, hVY_orth, svd.θ_nonneg, hQAE_eq⟩
  have hD_thin : (D₀.castRank hmin.symm).IsOrderedThinSVD (qr.Q_A + E) :=
    ⟨hD₀.castRank hmin.symm, fun a b hab ↦
      svd.θ_anti (show Fin.cast hmin a ≤ Fin.cast hmin b from hab)⟩
  have hsv_eq : (qr.Q_A + E).singularValue (Fin.castLE rjbd.k_le_n i) = svd.θ i := by
    rw [Matrix.singularValue_def]
    simpa only [Matrix.CompactSVD.castRank_s, D₀, Function.comp_apply, Fin.cast_cast,
      Fin.cast_eq_self, Fin.val_cast, Fin.val_castLE] using
      (hD_thin.singularValues_eq (Fin.cast hmin.symm i)).symm
  have hcol : (V_n * svd.Y).col i = V_n *ᵥ svd.Y.col i := by
    rw [← Matrix.mulVec_single_one (V_n * svd.Y), ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
  rw [ritzConvergenceAt_def]
  refine ⟨by rw [← hcol]; exact norm_col_of_isOrthonormalCols hVY_orth i, ?_,
    by rw [hsv_eq, sub_self, abs_zero], by rw [sub_self, norm_zero]⟩
  have hgram := hD₀.transpose_mul_self_mulVec_col_V i
  change ((qr.Q_A + E)ᵀ * (qr.Q_A + E)) *ᵥ (V_n * svd.Y).col i =
    (svd.θ i ^ 2) • (V_n * svd.Y).col i at hgram
  rw [hcol, ← hsv_eq] at hgram
  ext r
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul] using congrFun hgram r

namespace CSDecomp

/-- Adjacent-difference characterization of `Q_A.singularValueGap` in terms of `cs.fullC`,
matching `\gamma_i` at `i = 0`, interior indices, and `i = n - 1`. -/
theorem singularValueGap_QA_characterization {m p n : ℕ} [Nontrivial (Fin n)]
    {Q_A : Matrix (Fin m) (Fin n) ℝ} {Q_L : Matrix (Fin p) (Fin n) ℝ}
    (cs : CSDecomp Q_A Q_L) :
    (∀ i : Fin n, i.1 = 0 →
      Q_A.singularValueGap i =
        cs.fullC ⟨0, Nat.pos_of_ne_zero (Fin.pos i).ne'⟩ -
          cs.fullC ⟨1, by simpa using Fintype.one_lt_card (α := Fin n)⟩) ∧
    (∀ (i : Fin n), 0 < i.1 → (h1 : i.1 < n - 1) →
      Q_A.singularValueGap i =
        min (cs.fullC ⟨i.1 - 1, by have := i.2; omega⟩ - cs.fullC i)
          (cs.fullC i - cs.fullC ⟨i.1 + 1, by omega⟩)) ∧
    (∀ i : Fin n, i.1 = n - 1 →
      Q_A.singularValueGap i =
        cs.fullC ⟨n - 2, by have := Fintype.one_lt_card (α := Fin n); simp at this; omega⟩ -
          cs.fullC ⟨n - 1, by have := Fintype.one_lt_card (α := Fin n); simp at this; omega⟩) := by
  have hn1 : 1 < n := by simpa only [Fintype.card_fin] using Fintype.one_lt_card (α := Fin n)
  refine ⟨fun i hi ↦ ?_, fun i h0 h1 ↦ ?_, fun i hi ↦ ?_⟩
  · rw [Q_A.singularValueGap_eq_sub_of_val_eq_zero hi,
      cs.fullC_eq_singularValue ⟨0, by omega⟩, cs.fullC_eq_singularValue ⟨1, hn1⟩]
  · rw [Q_A.singularValueGap_eq_min_of_interior h0 h1,
      cs.fullC_eq_singularValue ⟨i.1 - 1, by have := i.2; omega⟩, cs.fullC_eq_singularValue i,
      cs.fullC_eq_singularValue ⟨i.1 + 1, by omega⟩]
  · rw [Q_A.singularValueGap_eq_sub_of_val_eq_last hi,
      cs.fullC_eq_singularValue ⟨n - 2, by omega⟩, cs.fullC_eq_singularValue ⟨n - 1, by omega⟩]

end CSDecomp

namespace ReorthJBD

variable {m p n k₀ : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
  {qr : CompactQR A L} {τ : ℝ}

/-- Singular value accuracy bound (`\label{sv_accur}` in Theorem 5.1): under
`RitzConvergenceAt`, `|c_i - c_i^{(k₀)}| ≤ ‖E‖ + δ_c`. -/
theorem thm5_1_sv_accur (rjbd : ReorthJBD A L qr τ k₀) (cs : CSDecomp qr.Q_A qr.Q_L)
    (svd : BidiagSVD rjbd.B) {E : Matrix (Fin m) (Fin n) ℝ} {i : Fin k₀}
    {wbar : EuclideanSpace ℝ (Fin n)} {δ_c δ_w : ℝ}
    (hritz : RitzConvergenceAt rjbd svd E i wbar δ_c δ_w) :
    |cs.fullC (Fin.castLE rjbd.k_le_n i) - svd.θ i| ≤ Matrix.spectralNorm E + δ_c := by
  let i_n : Fin n := Fin.castLE rjbd.k_le_n i
  rw [ritzConvergenceAt_def] at hritz
  have hweyl : |qr.Q_A.singularValue i_n - (qr.Q_A + E).singularValue i_n| ≤
      Matrix.spectralNorm E := by
    have h := Matrix.abs_singularValue_sub_le qr.Q_A (qr.Q_A + E) i_n
    rwa [Matrix.spectralNorm_sub_rev, add_sub_cancel_left] at h
  rw [cs.fullC_eq_singularValue i_n]
  exact (abs_sub_le (qr.Q_A.singularValue i_n) ((qr.Q_A + E).singularValue i_n) (svd.θ i)).trans
    (add_le_add hweyl hritz.2.2.1)

private theorem neZero_of_nontrivial_fin {d : ℕ} [Nontrivial (Fin d)] : NeZero d :=
  ⟨fun h ↦ by subst h; exact not_nontrivial (Fin 0) inferInstance⟩

private theorem rsv_accur_of_sign [Nontrivial (Fin n)] (rjbd : ReorthJBD A L qr τ k₀)
    (cs : CSDecomp qr.Q_A qr.Q_L) (svd : BidiagSVD rjbd.B) {E : Matrix (Fin m) (Fin n) ℝ}
    {i : Fin k₀} {wbar : EuclideanSpace ℝ (Fin n)} {δ_c δ_w σ : ℝ}
    (hritz : RitzConvergenceAt rjbd svd E i wbar δ_c δ_w)
    (hgap : Matrix.spectralNorm E < qr.Q_A.singularValueGap (Fin.castLE rjbd.k_le_n i))
    (hσ : |σ| = 1)
    (halign : 0 ≤ ⟪σ • (WithLp.toLp 2 (cs.W.col (Fin.castLE rjbd.k_le_n i)) :
      EuclideanSpace ℝ (Fin n)), wbar⟫_ℝ) :
    let i_n := Fin.castLE rjbd.k_le_n i
    let X := qr.R⁻¹ * cs.W
    ‖WithLp.toLp 2 (σ • X.col i_n - rjbd.xApprox svd i)‖ / Matrix.spectralNorm qr.R⁻¹ ≤
      2 * Matrix.spectralNorm E / (qr.Q_A.singularValueGap i_n - Matrix.spectralNorm E) + δ_w := by
  intro i_n X
  let _ : NeZero n := neZero_of_nontrivial_fin
  rw [ritzConvergenceAt_def] at hritz
  let w_i : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (cs.W.col i_n)
  let y_n : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (colsMatrix (fun j : Fin k₀ ↦ rjbd.v j.castSucc) *ᵥ svd.Y.col i)
  have hw_norm : ‖σ • w_i‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hσ, one_mul]
    exact norm_col_of_isOrthonormalCols
      (Matrix.isOrthonormalCols_iff.mpr
        ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp cs.W_mem)) i_n
  have hw_eig : (qr.Q_Aᵀ * qr.Q_A).toEuclideanLin (σ • w_i) =
      (qr.Q_A.singularValue i_n ^ 2) • (σ • w_i) := by
    rw [map_smul, cs.transpose_mul_self_col_W i_n, smul_comm]
  have hE_sub : (qr.Q_A + E) - qr.Q_A = E := add_sub_cancel_left qr.Q_A E
  have hw_sub : ‖σ • w_i - wbar‖ ≤
      2 * Matrix.spectralNorm E / (qr.Q_A.singularValueGap i_n - Matrix.spectralNorm E) := by
    have h := Matrix.norm_sub_rightSingularVector_le qr.Q_A (qr.Q_A + E) i_n
      (fun _ hj ↦ qr.Q_A.singularValueGap_le i_n hj) (by rwa [hE_sub])
      hw_norm hw_eig hritz.1 hritz.2.1 halign
    rwa [hE_sub] at h
  have hdiff_vec : WithLp.toLp 2 (σ • X.col i_n - rjbd.xApprox svd i) =
      qr.R⁻¹.toEuclideanLin (σ • w_i - y_n) := by
    have hXcol : σ • X.col i_n = qr.R⁻¹ *ᵥ (σ • cs.W.col i_n) := by
      dsimp only [X]
      rw [Matrix.mulVec_smul, ← Matrix.mulVec_single_one (qr.R⁻¹ * cs.W),
        ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
    rw [hXcol, rjbd.xApprox_def, ← Matrix.mulVec_sub]; rfl
  have hR_pos : 0 < Matrix.spectralNorm qr.R⁻¹ := qr.spectralNorm_R_inv_pos
  refine (div_le_iff₀ hR_pos).mpr ?_
  rw [hdiff_vec, mul_comm _ (Matrix.spectralNorm qr.R⁻¹)]
  refine (Matrix.norm_toEuclideanLin_le_spectralNorm qr.R⁻¹ (σ • w_i - y_n)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hR_pos.le
  exact (norm_sub_le_norm_sub_add_norm_sub (σ • w_i) wbar y_n).trans
    (add_le_add hw_sub hritz.2.2.2)

/-- Repaired acute-angle right generalized singular vector accuracy bound. -/
theorem thm5_1_rsv_accur_aligned [Nontrivial (Fin n)] (rjbd : ReorthJBD A L qr τ k₀)
    (cs : CSDecomp qr.Q_A qr.Q_L) (svd : BidiagSVD rjbd.B) {E : Matrix (Fin m) (Fin n) ℝ}
    {i : Fin k₀} {wbar : EuclideanSpace ℝ (Fin n)} {δ_c δ_w : ℝ}
    (hritz : RitzConvergenceAt rjbd svd E i wbar δ_c δ_w)
    (hgap : Matrix.spectralNorm E < qr.Q_A.singularValueGap (Fin.castLE rjbd.k_le_n i))
    (halign : 0 ≤ ⟪(WithLp.toLp 2 (cs.W.col (Fin.castLE rjbd.k_le_n i)) :
      EuclideanSpace ℝ (Fin n)), wbar⟫_ℝ) :
  let i_n := Fin.castLE rjbd.k_le_n i
  let X := qr.R⁻¹ * cs.W
  ‖WithLp.toLp 2 (X.col i_n - rjbd.xApprox svd i)‖ / Matrix.spectralNorm qr.R⁻¹ ≤
    2 * Matrix.spectralNorm E / (qr.Q_A.singularValueGap i_n - Matrix.spectralNorm E) + δ_w := by
  simpa only [one_smul] using
    rjbd.rsv_accur_of_sign cs svd hritz hgap (σ := 1) abs_one
      (by simpa only [one_smul] using halign)

/-- Repaired sign-free right generalized singular vector accuracy bound. -/
theorem thm5_1_rsv_accur [Nontrivial (Fin n)] (rjbd : ReorthJBD A L qr τ k₀)
    (cs : CSDecomp qr.Q_A qr.Q_L) (svd : BidiagSVD rjbd.B) {E : Matrix (Fin m) (Fin n) ℝ}
    {i : Fin k₀} {wbar : EuclideanSpace ℝ (Fin n)} {δ_c δ_w : ℝ}
    (hritz : RitzConvergenceAt rjbd svd E i wbar δ_c δ_w)
    (hgap : Matrix.spectralNorm E < qr.Q_A.singularValueGap (Fin.castLE rjbd.k_le_n i)) :
    let i_n := Fin.castLE rjbd.k_le_n i
    let X := qr.R⁻¹ * cs.W
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ‖WithLp.toLp 2 (σ • X.col i_n - rjbd.xApprox svd i)‖ / Matrix.spectralNorm qr.R⁻¹ ≤
        2 * Matrix.spectralNorm E /
          (qr.Q_A.singularValueGap i_n - Matrix.spectralNorm E) + δ_w := by
  rcases le_total 0 ⟪(WithLp.toLp 2 (cs.W.col (Fin.castLE rjbd.k_le_n i)) :
      EuclideanSpace ℝ (Fin n)), wbar⟫_ℝ with hpos | hneg
  · exact ⟨1, Or.inl rfl,
      rjbd.rsv_accur_of_sign cs svd hritz hgap abs_one (by simpa only [one_smul] using hpos)⟩
  · refine ⟨-1, Or.inr rfl, rjbd.rsv_accur_of_sign cs svd hritz hgap (by norm_num) ?_⟩
    rw [inner_smul_left]; simp; linarith

/-- **Repaired Theorem 5.1**: when `n ≤ m` and `κ(C) τ < 1`, Paige's backward
perturbation `(Ubar, E)` from `ReorthJBD.thm4_1` satisfies `‖E‖ ≤ B` with
`B = 2 √n k₀ (κ(C) τ / (1 - κ(C) τ))`, yielding explicit `O(√n k₀ κ(C) τ)` accuracy bounds for
both singular values and right generalized singular vectors. -/
theorem thm5_1 [Nontrivial (Fin n)] (rjbd : ReorthJBD A L qr τ k₀) (hnm : n ≤ m)
    (hκτ : (Matrix.stackRows A L).pinvL2CondNumber * τ < 1)
    (cs : CSDecomp qr.Q_A qr.Q_L) (svd : BidiagSVD rjbd.B) :
    let κ := (Matrix.stackRows A L).pinvL2CondNumber
    let B := 2 * Real.sqrt n * (k₀ : ℝ) * (κ * τ / (1 - κ * τ))
    let X := qr.R⁻¹ * cs.W
    ∃ (Ubar : Matrix (Fin m) (Fin k₀) ℝ) (E : Matrix (Fin m) (Fin n) ℝ),
      Ubar.IsOrthonormalCols ∧
      (qr.Q_A + E) * colsMatrix (fun j : Fin k₀ ↦ rjbd.v j.castSucc) = Ubar * rjbd.B ∧
      Matrix.spectralNorm E ≤ B ∧
      ∀ (i : Fin k₀) (wbar : EuclideanSpace ℝ (Fin n)) (δ_c δ_w : ℝ),
        RitzConvergenceAt rjbd svd E i wbar δ_c δ_w →
          let i_n := Fin.castLE rjbd.k_le_n i
          |cs.fullC i_n - svd.θ i| ≤ B + δ_c ∧
            (B < qr.Q_A.singularValueGap i_n →
              ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
                ‖WithLp.toLp 2 (σ • X.col i_n - rjbd.xApprox svd i)‖ /
                    Matrix.spectralNorm qr.R⁻¹ ≤
                  2 * B / (qr.Q_A.singularValueGap i_n - B) + δ_w) := by
  intro κ B X
  obtain ⟨Ubar, E, hUbar, hlanc, _, _, hE_cond⟩ := rjbd.thm4_1 hnm
  have hEB : Matrix.spectralNorm E ≤ B := (hE_cond hκτ).1
  refine ⟨Ubar, E, hUbar, hlanc, hEB, fun i wbar δ_c δ_w hritz ↦ ?_⟩
  let i_n := Fin.castLE rjbd.k_le_n i
  refine ⟨(rjbd.thm5_1_sv_accur cs svd hritz).trans (add_le_add_left hEB δ_c), fun hB_gap ↦ ?_⟩
  have hE_gap : Matrix.spectralNorm E < qr.Q_A.singularValueGap i_n := hEB.trans_lt hB_gap
  obtain ⟨σ, hσ, hbound⟩ := rjbd.thm5_1_rsv_accur cs svd hritz hE_gap
  have hmono : 2 * Matrix.spectralNorm E / (qr.Q_A.singularValueGap i_n - Matrix.spectralNorm E) ≤
      2 * B / (qr.Q_A.singularValueGap i_n - B) := by
    rw [div_le_div_iff₀ (sub_pos.mpr hE_gap) (sub_pos.mpr hB_gap)]
    nlinarith [Matrix.spectralNorm_nonneg E]
  exact ⟨σ, hσ, hbound.trans (add_le_add_left hmono δ_w)⟩

end ReorthJBD

/-! ### 5. Iterative Solution Accuracy of `\label{ls_x}` -/

namespace ReorthJBD

variable {m p n k₀ : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
  {qr : CompactQR A L} {τ : ℝ}

/-- Perturbed consistent least-squares forward error bound. -/
theorem sov_accur_perturbed (rjbd : ReorthJBD A L qr τ k₀) (svd : BidiagSVD rjbd.B) (i : Fin k₀)
    {Ebar : Matrix (Fin (m + p)) (Fin n) ℝ} {τbar : ℝ} (hτbar : 0 ≤ τbar)
    (hEbar : Matrix.spectralNorm Ebar ≤ τbar * Matrix.spectralNorm (Matrix.stackRows A L))
    (hκτbar : (Matrix.stackRows A L).pinvL2CondNumber * τbar < 1) :
    let C := Matrix.stackRows A L
    let xbar := (C + Ebar).pinv *ᵥ
      (colsMatrix (fun j : Fin k₀ ↦ rjbd.vtilde j.castSucc) *ᵥ svd.Y.col i)
    ‖WithLp.toLp 2 (rjbd.xApprox svd i - xbar)‖ / ‖WithLp.toLp 2 (rjbd.xApprox svd i)‖ ≤
      C.pinvL2CondNumber * τbar / (1 - C.pinvL2CondNumber * τbar) := by
  intro C xbar
  let b_vec := colsMatrix (fun j : Fin k₀ ↦ rjbd.vtilde j.castSucc) *ᵥ svd.Y.col i
  have hcons : C.toEuclideanLin (WithLp.toLp 2 (rjbd.xApprox svd i)) = WithLp.toLp 2 b_vec :=
    congrArg (WithLp.toLp 2) (rjbd.ls_x_eq svd i).1
  have hx_pos : 0 < ‖WithLp.toLp 2 (rjbd.xApprox svd i)‖ :=
    norm_pos_iff.mpr fun h0 ↦ rjbd.xApprox_ne_zero svd i (congrArg WithLp.ofLp h0)
  have hmain := Matrix.norm_pinv_add_apply_sub_le_of_consistent qr.mulVec_injective_C hτbar hEbar
    hκτbar hcons
  have hsub : WithLp.toLp 2 (rjbd.xApprox svd i) -
      (C + Ebar).pinv.toEuclideanLin (WithLp.toLp 2 b_vec) =
      WithLp.toLp 2 (rjbd.xApprox svd i - xbar) := rfl
  change ‖WithLp.toLp 2 (rjbd.xApprox svd i) -
      (C + Ebar).pinv.toEuclideanLin (WithLp.toLp 2 b_vec)‖ ≤
    (C.pinvL2CondNumber * τbar / (1 - C.pinvL2CondNumber * τbar)) *
      ‖WithLp.toLp 2 (rjbd.xApprox svd i)‖ at hmain
  rw [hsub] at hmain
  exact (div_le_iff₀ hx_pos).mpr hmain

/-- Exact stopping-criterion accuracy for `\label{ls_x}`. -/
theorem sov_accur_lsqr_stop (rjbd : ReorthJBD A L qr τ k₀) (svd : BidiagSVD rjbd.B) (i : Fin k₀)
    {xbar : Fin n → ℝ} {τbar : ℝ} (hτbar : 0 ≤ τbar)
    (hκτbar : (Matrix.stackRows A L).pinvL2CondNumber * τbar < 1)
    (hstop :
      let C := Matrix.stackRows A L
      let sbar := colsMatrix (fun j : Fin k₀ ↦ rjbd.vtilde j.castSucc) *ᵥ svd.Y.col i - C *ᵥ xbar
      ‖Cᵀ.toEuclideanLin (WithLp.toLp 2 sbar)‖ ≤
        τbar * Matrix.spectralNorm C * ‖WithLp.toLp 2 sbar‖) :
    let C := Matrix.stackRows A L
    xbar = rjbd.xApprox svd i ∧
      ‖WithLp.toLp 2 (rjbd.xApprox svd i - xbar)‖ / ‖WithLp.toLp 2 (rjbd.xApprox svd i)‖ ≤
        C.pinvL2CondNumber * τbar / (1 - C.pinvL2CondNumber * τbar) := by
  intro C
  let b_vec := colsMatrix (fun j : Fin k₀ ↦ rjbd.vtilde j.castSucc) *ᵥ svd.Y.col i
  let b : EuclideanSpace ℝ (Fin (m + p)) := WithLp.toLp 2 b_vec
  let xb : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 xbar
  have hls := rjbd.ls_x_eq svd i
  have hproj_b : (C * C.pinv).toEuclideanLin b = b := by
    change WithLp.toLp 2 ((C * C.pinv) *ᵥ b_vec) = WithLp.toLp 2 b_vec
    rw [← Matrix.mulVec_mulVec, ← hls.2, hls.1]
  have hrng := (Matrix.norm_rangeProj_sub_le_of_lsqr_stop C b xb hτbar hκτbar hstop).1
  rw [hproj_b, sub_self, norm_zero, mul_zero] at hrng
  have h0 : b - C.toEuclideanLin xb = 0 := norm_eq_zero.mp (le_antisymm hrng (norm_nonneg _))
  have hx_eq : xbar = rjbd.xApprox svd i :=
    qr.mulVec_injective_C (hls.1.trans (sub_eq_zero.mp (congrArg WithLp.ofLp h0))).symm
  refine ⟨hx_eq, ?_⟩
  rw [hx_eq, sub_self, show WithLp.toLp 2 (0 : Fin n → ℝ) = 0 from rfl, norm_zero, zero_div]
  exact div_nonneg (mul_nonneg (Matrix.pinvL2CondNumber_nonneg C) hτbar) (sub_pos.mpr hκτbar).le

end ReorthJBD

end Papers.arxiv_2303_06943
