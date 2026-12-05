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
public import PaperLib.Analysis.Matrix.SingularVectorPerturbation

/-!
# Genuine-Carrier Counterexamples to Compiled Source Claims

Refutations on canonical carriers (`Matrix`, `CompactQR`, `CSDecomp`, `InaccurateJBD`, `ReorthJBD`)
of the four mathematical discrepancies in `arXiv:2303.06943` under all standing/local assumptions.

## Main declarations

* `Papers.arxiv_2303_06943.erratum_thm_cs_rank_lt`
* `Papers.arxiv_2303_06943.erratum_thm3_2_loss2`
* `Papers.arxiv_2303_06943.erratum_lem4_2_lem4_3_shared_col`
* `Papers.arxiv_2303_06943.erratum_thm5_1_gap_k0_lt_n`
* `Papers.arxiv_2303_06943.erratum_thm5_1_sin_sqrt_two_and_sign`

## Source correspondence

Corresponds to `manuscript.tex`, Theorem 2.1,
Theorem 3.2, Lemmas 4.3–4.4, and Theorem 5.1.

## Formalization Notes

Documents the genuine-carrier counterexamples accompanying the repaired statements in
`GSVDDecomp.lean`, `InnerInaccuracy.lean`, `BidiagonalQA.lean`, and `GSVDConvergence.lean`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2303_06943

private lemma singularValue_diagonal_antitone {n : ℕ} (d : Fin n → ℝ) (hd : ∀ k, 0 ≤ d k)
    (hanti : Antitone d) (k : Fin n) : (Matrix.diagonal d).singularValue k = d k := by
  simpa only [Matrix.singularValue_def, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Equiv.refl_apply, Real.norm_eq_abs, abs_of_nonneg (hd _)] using
    Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin n) ℝ) d (Equiv.refl _)
      (by simpa only [Equiv.refl_apply, Real.norm_eq_abs, abs_of_nonneg (hd _)] using hanti) k

private lemma spectralNorm_one_fin {d : ℕ} [NeZero d] :
    Matrix.spectralNorm (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  rw [← Matrix.singularValue_zero_eq_spectralNorm, ← Matrix.diagonal_one]
  exact singularValue_diagonal_antitone (fun _ ↦ 1) (fun _ ↦ zero_le_one) antitone_const
    ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩

private lemma pinvL2CondNumber_of_R_eq_one {m p n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
    (qr : CompactQR A L) (hR : qr.R = 1) : (Matrix.stackRows A L).pinvL2CondNumber = 1 := by
  rw [qr.pinvL2CondNumber_C, hR, Matrix.pinvL2CondNumber_eq_spectralNorm_mul,
    Matrix.IsUnit.pinv_eq_inv isUnit_one, inv_one, spectralNorm_one_fin, mul_one]

private lemma diag_pair_isOrthonormalCols {n : ℕ} (c s : Fin n → ℝ)
    (hcs : ∀ j : Fin n, c j ^ 2 + s j ^ 2 = 1) :
    (Matrix.stackRows (Matrix.diagonal c) (Matrix.diagonal s)).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_stackRows_mul_stackRows,
    Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; simpa [Matrix.diagonal_apply, ← sq] using hcs i
  · simp [hij]

private lemma norm_toLp_eq_of_dot_self {d : ℕ} {v : Fin d → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hdot : dotProduct v v = r ^ 2) : ‖WithLp.toLp 2 v‖ = r :=
  (sq_eq_sq₀ (norm_nonneg _) hr).mp (by rw [norm_toLp_sq_eq_dotProduct, hdot])

private lemma singularValue_smul_nonneg {m n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (M : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : (c • M).singularValue k = c * M.singularValue k := by
  have hlin : (c • M).toEuclideanLin = c • M.toEuclideanLin := by
    ext x i; simp [Matrix.toEuclideanLin]
  rw [Matrix.singularValue_def, Matrix.singularValue_def, hlin, LinearMap.singularValues_smul]
  change ‖c‖ * M.toEuclideanLin.singularValues k = c * M.toEuclideanLin.singularValues k
  rw [Real.norm_eq_abs, abs_of_nonneg hc]

private lemma norm_col_orthogonal {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) (i : Fin n) :
    ‖(WithLp.toLp 2 (W.col i) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  have hWtW : Wᵀ * W = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hW
  have hdiag : dotProduct (W.col i) (W.col i) = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply, Matrix.one_apply_eq,
      dotProduct] using congrFun (congrFun hWtW i) i
  exact norm_toLp_eq_of_dot_self zero_le_one (by rw [hdiag, one_pow])

/-- **Counterexample to `\label{thm_cs}` when `r < n`**: for `m = p = n = 2` and `rank(C) = 1 < 2`,
any zero-padded `C_A, S_L` have `(C_Aᵀ C_A + S_Lᵀ S_L) 1 1 = 0`, so `C_Aᵀ C_A + S_Lᵀ S_L ≠ 1` and
no `P_A, P_L, W ∈ O(2)` factor `(Q_A, Q_L)`. -/
theorem erratum_thm_cs_rank_lt :
    ∃ (A L Q_A Q_L R : Matrix (Fin 2) (Fin 2) ℝ),
      (Matrix.stackRows Q_A Q_L).IsOrthonormalCols ∧ R.IsUpperTriangular ∧
      Matrix.stackRows A L = Matrix.stackRows Q_A Q_L * R ∧ (Matrix.stackRows A L).rank = 1 ∧
      (∀ (C_A S_L : Matrix (Fin 2) (Fin 2) ℝ),
        (∀ i : Fin 2, C_A i 1 = 0) → (∀ i : Fin 2, S_L i 1 = 0) →
        (C_Aᵀ * C_A + S_Lᵀ * S_L) 1 1 = 0 ∧ C_Aᵀ * C_A + S_Lᵀ * S_L ≠ 1 ∧
        ¬ ∃ (P_A P_L W : Matrix (Fin 2) (Fin 2) ℝ),
            P_A ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ P_L ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
            W ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ Q_A = P_A * C_A * Wᵀ ∧ Q_L = P_L * S_L * Wᵀ) ∧
      (∀ (Sig_A Sig_L : Matrix (Fin 2) (Fin 1) ℝ),
        let C_A := Matrix.padColsZero (by decide : 1 ≤ 2) Sig_A
        let S_L := Matrix.padColsZero (by decide : 1 ≤ 2) Sig_L
        (C_Aᵀ * C_A + S_Lᵀ * S_L) 1 1 = 0 ∧ C_Aᵀ * C_A + S_Lᵀ * S_L ≠ 1) := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 0]
  let Q_A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 1]
  let Q_L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(0 : ℝ), 0]
  have hQ_orth : (Matrix.stackRows Q_A Q_L).IsOrthonormalCols :=
    diag_pair_isOrthonormalCols _ _ fun j ↦ by fin_cases j <;> norm_num
  have hR_ut : R.IsUpperTriangular := fun _ _ hij ↦ Matrix.diagonal_apply_ne _ hij.ne'
  have hQA_one : Q_A = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q_A]
  have hQL_zero : Q_L = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q_L]
  have hmul : Matrix.stackRows R (0 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.stackRows Q_A Q_L * R := by rw [Matrix.stackRows_mul, hQA_one, hQL_zero]; simp
  have hR_sv : ∀ k : Fin 2, R.singularValue k = ![(1 : ℝ), 0] k :=
    singularValue_diagonal_antitone ![(1 : ℝ), 0] (fun k ↦ by fin_cases k <;> norm_num)
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)
  have hrank : (Matrix.stackRows R (0 : Matrix (Fin 2) (Fin 2) ℝ)).rank = 1 := by
    have hpos := (Matrix.singularValue_pos_iff (Matrix.stackRows R (0 : Matrix _ _ ℝ)) 0).mp (by
      rw [hmul, hQ_orth.singularValue_mul_left, show R.singularValue 0 = 1 by simpa using hR_sv 0]
      exact zero_lt_one)
    have hle := (Matrix.singularValue_eq_zero_iff (Matrix.stackRows R (0 : Matrix _ _ ℝ)) 1).mp
      (by rw [hmul, hQ_orth.singularValue_mul_left]; simpa using hR_sv 1)
    omega
  have hzero_col : ∀ (C_A S_L : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i : Fin 2, C_A i 1 = 0) → (∀ i : Fin 2, S_L i 1 = 0) →
      (C_Aᵀ * C_A + S_Lᵀ * S_L) 1 1 = 0 ∧ C_Aᵀ * C_A + S_Lᵀ * S_L ≠ 1 ∧
      ¬ ∃ (P_A P_L W : Matrix (Fin 2) (Fin 2) ℝ),
          P_A ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ P_L ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
          W ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ Q_A = P_A * C_A * Wᵀ ∧ Q_L = P_L * S_L * Wᵀ := by
    intro C_A S_L hCA hSL
    have hent : (C_Aᵀ * C_A + S_Lᵀ * S_L) 1 1 = 0 := by simp [Matrix.mul_apply, hCA, hSL]
    have hne : C_Aᵀ * C_A + S_Lᵀ * S_L ≠ 1 := fun h1 ↦ by
      have h11 := congrFun (congrFun h1 1) 1; rw [hent] at h11; simp at h11
    refine ⟨hent, hne, fun ⟨P_A, P_L, W, hPA, hPL, hW, hQA_eq, hQL_eq⟩ ↦ hne ?_⟩
    have hPA' : P_Aᵀ * P_A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hPA
    have hPL' : P_Lᵀ * P_L = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hPL
    have hW' : Wᵀ * W = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hW
    have h1 : Q_Aᵀ * Q_A = W * (C_Aᵀ * C_A) * Wᵀ := by
      rw [hQA_eq]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P_Aᵀ P_A, hPA', Matrix.one_mul]
    have h2 : Q_Lᵀ * Q_L = W * (S_Lᵀ * S_L) * Wᵀ := by
      rw [hQL_eq]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P_Lᵀ P_L, hPL', Matrix.one_mul]
    have hconj : W * (C_Aᵀ * C_A + S_Lᵀ * S_L) * Wᵀ = 1 := by
      rw [Matrix.mul_add, Matrix.add_mul, ← h1, ← h2, ← Matrix.transpose_stackRows_mul_stackRows,
        Matrix.isOrthonormalCols_iff.mp hQ_orth]
    calc C_Aᵀ * C_A + S_Lᵀ * S_L
        = (Wᵀ * W) * (C_Aᵀ * C_A + S_Lᵀ * S_L) * (Wᵀ * W) := by
          rw [hW', Matrix.one_mul, Matrix.mul_one]
      _ = Wᵀ * (W * (C_Aᵀ * C_A + S_Lᵀ * S_L) * Wᵀ) * W := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hconj, Matrix.mul_one, hW']
  refine ⟨R, 0, Q_A, Q_L, R, hQ_orth, hR_ut, hmul, hrank, hzero_col, fun Sig_A Sig_L ↦ ?_⟩
  have h := hzero_col (Matrix.padColsZero (by decide : 1 ≤ 2) Sig_A)
    (Matrix.padColsZero (by decide : 1 ≤ 2) Sig_L)
    (fun _ ↦ by simp [Matrix.padColsZero_apply]) (fun _ ↦ by simp [Matrix.padColsZero_apply])
  exact ⟨h.1, h.2.1⟩

/-- **Counterexample to printed `\label{loss2}`**: a genuine 2-step
`InaccurateJBD` with `κ(C) τ = 1 / 2 < 1`, `α_0 ≠ α_1`, and `μ_{0,1} ≠ 0` falsifies the printed
`α_1 * μ_{0,1}` right-hand term. -/
theorem erratum_thm3_2_loss2 :
    ∃ (A L : Matrix (Fin 2) (Fin 2) ℝ) (qr : CompactQR A L) (τ : ℝ)
      (jbd : InaccurateJBD A L qr τ 2),
      0 < τ ∧ (Matrix.stackRows A L).pinvL2CondNumber * τ < 1 ∧
      (∀ i : Fin 3, ‖WithLp.toLp 2 (jbd.vtilde i)‖ = 1) ∧
      (∀ i : Fin 2, 0 < jbd.α i ∧ 0 < jbd.β i) ∧ (0 : Fin 2) ≤ (1 : Fin 2) ∧
      jbd.α 0 ≠ jbd.α 1 ∧ jbd.μ 0 1 ≠ 0 ∧
      jbd.β 1 * jbd.ν (Fin.castSucc 0) (Fin.succ 1) ≠
        jbd.α 1 * jbd.μ 0 1 + 0 - jbd.α 1 * jbd.ν (Fin.castSucc 0) (Fin.castSucc 1) -
          dotProduct (jbd.vtilde (Fin.castSucc 0)) (jbd.gtilde 1) := by
  let c2 : Fin 2 → ℝ := ![(4 : ℝ) / 5, 3 / 5]; let s2 : Fin 2 → ℝ := ![(3 : ℝ) / 5, 4 / 5]
  let Q_A := Matrix.diagonal c2; let Q_L := Matrix.diagonal s2
  let qr : CompactQR Q_A Q_L :=
    { Q_A := Q_A, Q_L := Q_L, R := 1, upperTriangular := fun _ _ hij ↦ Matrix.one_apply_ne hij.ne'
      orthonormalCols := diag_pair_isOrthonormalCols c2 s2 fun j ↦ by
        fin_cases j <;> simp [c2, s2] <;> norm_num
      diag_pos := fun _ ↦ by norm_num, eq_mul := (Matrix.mul_one _).symm }
  let C := Matrix.stackRows Q_A Q_L
  have hC_norm : Matrix.spectralNorm C = 1 := qr.spectralNorm_C.trans spectralNorm_one_fin
  have hC_cond : C.pinvL2CondNumber = 1 := pinvL2CondNumber_of_R_eq_one qr rfl
  let vt0 : Fin (2 + 2) → ℝ := C *ᵥ ![(1 : ℝ), 0]
  let vt1 : Fin (2 + 2) → ℝ := C *ᵥ ![(3 : ℝ) / 5, 4 / 5]
  have hvt0_norm : ‖WithLp.toLp 2 vt0‖ = 1 := by
    dsimp only [vt0, C]; rw [norm_mulVec_of_isOrthonormalCols qr.orthonormalCols]
    exact norm_toLp_eq_of_dot_self zero_le_one (by simp [dotProduct, Fin.sum_univ_two])
  have hvt1_norm : ‖WithLp.toLp 2 vt1‖ = 1 := by
    dsimp only [vt1, C]; rw [norm_mulVec_of_isOrthonormalCols qr.orthonormalCols]
    exact norm_toLp_eq_of_dot_self zero_le_one (by simp [dotProduct, Fin.sum_univ_two]; norm_num)
  let u_vec : Fin 2 → (Fin 2 → ℝ) := ![![(1 : ℝ), 0], ![(3 : ℝ) / 5, 4 / 5]]
  let α_vec : Fin 2 → ℝ := ![(4 : ℝ) / 5, 3 / 5]; let β_vec : Fin 2 → ℝ := ![(3 : ℝ) / 25, 3 / 25]
  let zbar_vec : Fin 2 → (Fin 2 → ℝ) := ![![(109 : ℝ) / 125, 12 / 125], ![(12 : ℝ) / 25, 12 / 25]]
  let jbd : InaccurateJBD Q_A Q_L qr (1 / 2) 2 :=
    { τ_nonneg := by norm_num, u := u_vec, vtilde := ![vt0, vt1, vt0]
      α := α_vec, β := β_vec, zbar := zbar_vec
      u_norm := fun i ↦ norm_toLp_eq_of_dot_self zero_le_one
        (by fin_cases i <;> norm_num [u_vec, dotProduct, Fin.sum_univ_two])
      vtilde_zero_norm := hvt0_norm, vtilde_zero_in_range := ⟨![1, 0], by rw [qr.Q_def]; rfl⟩
      step_u := fun i ↦ by
        fin_cases i <;> ext r <;> fin_cases r <;> simp [α_vec, β_vec, u_vec, vt0, vt1, C, Q_A, Q_L,
          c2, s2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
      step_vtilde := fun i ↦ by
        fin_cases i <;> ext r <;> fin_cases r <;> simp [α_vec, β_vec, zbar_vec, vt0, vt1, C, Q_A,
          Q_L, c2, s2, Fin.append, Fin.addCases, Matrix.stackRows_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] <;> norm_num
      β_ne_zero := fun i ↦ by fin_cases i <;> simp [β_vec]
      stop_criterion := fun i ↦ by
        dsimp only; rw [hC_norm, mul_one]
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
        rw [mul_pow, show Cᵀ.toEuclideanLin _ = WithLp.toLp 2 (Cᵀ *ᵥ _) from rfl,
          norm_toLp_sq_eq_dotProduct, norm_toLp_sq_eq_dotProduct]
        fin_cases i <;> simp [u_vec, zbar_vec, C, Q_A, Q_L, c2, s2, Fin.append, Fin.addCases,
          Matrix.stackRows_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four]
          <;> norm_num }
  have hα_ne : jbd.α 0 ≠ jbd.α 1 := by change α_vec 0 ≠ α_vec 1; norm_num [α_vec]
  have hμ_ne : jbd.μ 0 1 ≠ 0 := by
    rw [jbd.μ_def]; change dotProduct (u_vec 0) (u_vec 1) ≠ 0; simp [u_vec, dotProduct]
  refine ⟨Q_A, Q_L, qr, 1 / 2, jbd, by norm_num, by rw [hC_cond]; norm_num,
    fun i ↦ by fin_cases i <;> first | exact hvt0_norm | exact hvt1_norm,
    fun i ↦ by fin_cases i <;> simp [jbd, α_vec, β_vec], by decide, hα_ne, hμ_ne, fun hprinted ↦ ?_⟩
  have htrue := jbd.loss2 0 1; simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte] at htrue
  rcases mul_eq_zero.mp (show (jbd.α 1 - jbd.α 0) * jbd.μ 0 1 = 0 by linarith) with hα0 | hμ0
  · exact hα_ne (sub_eq_zero.mp hα0).symm
  · exact hμ_ne hμ0

private lemma dotProduct_paigeP0_col {n m : ℕ} [NeZero n] {u : Fin n → (Fin m → ℝ)}
    (hu0 : dotProduct (u 0) (u 0) = 1) (r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) (x : Fin n → ℝ) :
    dotProduct (Fin.append (0 : Fin n → ℝ) (u 0))
      (ReorthJBD.paigeReflectProd u r hrn *ᵥ Fin.append x (0 : Fin m → ℝ)) = x 0 := by
  let e₀ : Fin (n + m) → ℝ := Fin.append (Pi.single 0 (1 : ℝ)) (0 : Fin m → ℝ)
  have hP0_w : Matrix.paigeReflect 0 (u 0) *ᵥ Fin.append (0 : Fin n → ℝ) (u 0) = e₀ := by
    rw [(Matrix.paigeReflect_mulVec_top_single_eq 0 (u 0)).symm, Matrix.mulVec_mulVec,
      Matrix.paigeReflect_mul_self 0 hu0, Matrix.one_mulVec]
  have hprod_e0 : ∀ (s : ℕ) (hs1 : 1 ≤ s) (hsn : s ≤ n),
      (ReorthJBD.paigeReflectProd u s hsn)ᵀ *ᵥ Fin.append (0 : Fin n → ℝ) (u 0) = e₀ := by
    intro s hs1 hsn; induction s with
    | zero => omega
    | succ s' ih =>
      rcases eq_or_lt_of_le hs1 with hs0 | hs_gt
      · obtain rfl : s' = 0 := by omega
        rw [ReorthJBD.paigeReflectProd_succ, ReorthJBD.paigeReflectProd_zero, Matrix.one_mul,
          Matrix.paigeReflect_transpose]; exact hP0_w
      · rw [ReorthJBD.paigeReflectProd_succ, Matrix.transpose_mul, Matrix.paigeReflect_transpose,
          ← Matrix.mulVec_mulVec, ih (by omega) (Nat.le_of_succ_le hsn)]
        exact Matrix.paigeReflect_mulVec_top_single_ne
          (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega) (u ⟨s', hsn⟩)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hprod_e0 r hr hrn]
  simp [e₀, dotProduct_append]

/-- **Counterexample to shared `f_{k+1}` in `\label{lem4.2}` and `\label{lem4.3}`**: on `m = p =
n = 3` and `k = 1 < 3`, no single `f_shared` can satisfy
`\label{3.14}` across `l ∈ {1, 2}` or `\label{Bn}` with `F_1 = (0, f_shared, f_shared)` for any
orthonormal extension `vcheck` of `(v_0, v_1)`. -/
theorem erratum_lem4_2_lem4_3_shared_col :
    ∃ (A L : Matrix (Fin 3) (Fin 3) ℝ) (qr : CompactQR A L) (τ : ℝ)
      (rjbd : ReorthJBD A L qr τ 1),
      0 < τ ∧ (Matrix.stackRows A L).pinvL2CondNumber * τ < 1 ∧
      ‖WithLp.toLp 2 (rjbd.v (Fin.last 1))‖ = 1 ∧
      0 < rjbd.α 0 ∧ 0 < rjbd.β 0 ∧ 0 < rjbd.αhat 0 ∧ 0 < rjbd.βhat 0 ∧
      (¬ ∃ (ucheck vcheck : Fin 3 → (Fin 3 → ℝ)) (αcheck βcheck : Fin 3 → ℝ)
          (f_shared : Fin (3 + 3) → ℝ),
          (colsMatrix vcheck).IsOrthonormalCols ∧ ucheck 0 = rjbd.u 0 ∧
          vcheck 0 = rjbd.v 0 ∧ vcheck 1 = rjbd.v (Fin.last 1) ∧ βcheck 0 = rjbd.β 0 ∧
          (∀ (l : ℕ), 1 ≤ l → (hln : l < 3) →
            ReorthJBD.paigeReflectProd ucheck (l + 1) hln *ᵥ
              Fin.append (βcheck ⟨l - 1, by omega⟩ • Pi.single ⟨l - 1, by omega⟩ (1 : ℝ) +
                αcheck ⟨l, hln⟩ • Pi.single ⟨l, hln⟩ (1 : ℝ)) (0 : Fin 3 → ℝ) =
              Fin.append (0 : Fin 3 → ℝ) (qr.Q_A *ᵥ vcheck ⟨l, hln⟩) + f_shared)) ∧
      (¬ ∃ (ucheck vcheck : Fin 3 → (Fin 3 → ℝ)) (αcheck βcheck : Fin 3 → ℝ)
          (f_shared : Fin (3 + 3) → ℝ),
          (colsMatrix vcheck).IsOrthonormalCols ∧ ucheck 0 = rjbd.u 0 ∧
          vcheck 0 = rjbd.v 0 ∧ vcheck 1 = rjbd.v (Fin.last 1) ∧
          αcheck 0 = rjbd.α 0 ∧ βcheck 0 = rjbd.β 0 ∧
          Matrix.stackRows (0 : Matrix (Fin 3) (Fin 3) ℝ) (qr.Q_A * colsMatrix vcheck) +
              colsMatrix ![0, f_shared, f_shared] =
            ReorthJBD.paigeReflectProd ucheck 3 le_rfl *
              Matrix.stackRows (upperBidiagOf αcheck βcheck) (0 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  let c3 : Fin 3 → ℝ := ![(4 : ℝ) / 5, 3 / 5, 4 / 5]
  let s3 : Fin 3 → ℝ := ![(3 : ℝ) / 5, 4 / 5, 3 / 5]
  let Q_A := Matrix.diagonal c3; let Q_L := Matrix.diagonal s3
  let qr : CompactQR Q_A Q_L :=
    { Q_A := Q_A, Q_L := Q_L, R := 1, upperTriangular := fun _ _ hij ↦ Matrix.one_apply_ne hij.ne'
      orthonormalCols := diag_pair_isOrthonormalCols c3 s3 fun j ↦ by
        fin_cases j <;> simp [c3, s3] <;> norm_num
      diag_pos := fun _ ↦ by norm_num, eq_mul := (Matrix.mul_one _).symm }
  let C := Matrix.stackRows Q_A Q_L
  have hC_norm : Matrix.spectralNorm C = 1 := qr.spectralNorm_C.trans spectralNorm_one_fin
  have hC_cond : C.pinvL2CondNumber = 1 := pinvL2CondNumber_of_R_eq_one qr rfl
  let vt0 : Fin (3 + 3) → ℝ := C *ᵥ ![(1 : ℝ), 0, 0]
  let vt1 : Fin (3 + 3) → ℝ := C *ᵥ ![(0 : ℝ), 1, 0]
  have hvt0_norm : ‖WithLp.toLp 2 vt0‖ = 1 := by
    dsimp only [vt0, C]; rw [norm_mulVec_of_isOrthonormalCols qr.orthonormalCols]
    exact norm_toLp_eq_of_dot_self zero_le_one (by simp [dotProduct, Fin.sum_univ_three])
  have hvt1_norm : ‖WithLp.toLp 2 vt1‖ = 1 := by
    dsimp only [vt1, C]; rw [norm_mulVec_of_isOrthonormalCols qr.orthonormalCols]
    exact norm_toLp_eq_of_dot_self zero_le_one (by simp [dotProduct, Fin.sum_univ_three])
  let rjbd : ReorthJBD Q_A Q_L qr (1 / 2) 1 :=
    { τ_nonneg := by norm_num, vtilde_zero_norm := hvt0_norm
      u := fun _ ↦ ![(1 : ℝ), 0, 0], uhat := fun _ ↦ ![(1 : ℝ), 0, 0], vtilde := ![vt0, vt1]
      α := fun _ ↦ 4 / 5, β := fun _ ↦ 1 / 5, αhat := fun _ ↦ 3 / 5, βhat := fun _ ↦ 4 / 15
      zbar := fun _ ↦ ![(4 : ℝ) / 5, 1 / 5, 0], D := 0, D_upperTriangular := fun _ _ _ ↦ rfl
      u_norm := fun _ ↦ norm_toLp_eq_of_dot_self zero_le_one
        (by simp [dotProduct, Fin.sum_univ_three])
      uhat_norm := fun _ ↦ norm_toLp_eq_of_dot_self zero_le_one
        (by simp [dotProduct, Fin.sum_univ_three])
      vtilde_prefix_ortho := by
        rw [colsMatrix_isOrthonormalCols_iff]; intro i j; fin_cases i; fin_cases j
        change dotProduct vt0 vt0 = if (0 : Fin 1) = 0 then 1 else 0
        rw [← norm_toLp_sq_eq_dotProduct, hvt0_norm]; norm_num
      vtilde_last_orth := fun j ↦ by
        fin_cases j; change dotProduct vt0 vt1 = 0; dsimp only [vt0, vt1, C]
        rw [dotProduct_mulVec_of_isOrthonormalCols qr.orthonormalCols]
        simp [dotProduct, Fin.sum_univ_three]
      vtilde_last_norm := Or.inr ⟨hvt1_norm, fun _ ↦ by norm_num⟩
      α_nonneg := fun _ ↦ by norm_num, β_nonneg := fun _ ↦ by norm_num
      αhat_pos := fun _ ↦ by norm_num, βhat_nonneg := fun _ ↦ by norm_num
      β_interior_ne_zero := fun _ hi ↦ by omega
      vtilde_zero_in_range := ⟨![1, 0, 0], by rw [qr.Q_def]; rfl⟩
      step_u := fun i ↦ by
        fin_cases i; ext r; fin_cases r <;>
          simp [vt0, C, Q_A, Q_L, c3, s3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      step_vtilde := fun i ↦ by
        fin_cases i; ext r; fin_cases r <;> simp [vt0, vt1, C, Q_A, Q_L, c3, s3, Fin.append,
          Fin.addCases, Matrix.stackRows_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
          norm_num
      step_uhat := fun i ↦ by
        fin_cases i; ext r; fin_cases r <;>
          simp [vt0, C, Q_A, Q_L, c3, s3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      couple_ab := fun _ ↦ by norm_num
      stop_criterion := fun _ ↦ by
        dsimp only; rw [hC_norm, mul_one]
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
        rw [mul_pow, show Cᵀ.toEuclideanLin _ = WithLp.toLp 2 (Cᵀ *ᵥ _) from rfl,
          norm_toLp_sq_eq_dotProduct, norm_toLp_sq_eq_dotProduct]
        simp [C, Q_A, Q_L, c3, s3, Fin.append, Fin.addCases, Matrix.stackRows_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_six]; norm_num }
  have hv_proj : ∀ b : Fin 3 → ℝ, qr.Qᵀ *ᵥ (qr.Q *ᵥ b) = b := fun b ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.isOrthonormalCols_iff.mp qr.Q_isOrthonormalCols,
      Matrix.one_mulVec]
  have hv0_eq : rjbd.v 0 = ![(1 : ℝ), 0, 0] := by rw [rjbd.v_def]; exact hv_proj ![1, 0, 0]
  have hv1_norm : ‖WithLp.toLp 2 (rjbd.v (Fin.last 1))‖ = 1 := by
    rw [rjbd.v_def]; change ‖WithLp.toLp 2 (qr.Qᵀ *ᵥ (qr.Q *ᵥ ![0, 1, 0]))‖ = 1
    rw [hv_proj ![0, 1, 0]]
    exact norm_toLp_eq_of_dot_self zero_le_one (by simp [dotProduct, Fin.sum_univ_three])
  have hrefute_core : ∀ (ucheck vcheck : Fin 3 → (Fin 3 → ℝ)) (f_shared : Fin (3 + 3) → ℝ),
      (colsMatrix vcheck).IsOrthonormalCols → ucheck 0 = rjbd.u 0 → vcheck 0 = rjbd.v 0 →
      dotProduct (Fin.append (0 : Fin 3 → ℝ) (ucheck 0))
        (Fin.append (0 : Fin 3 → ℝ) (qr.Q_A *ᵥ vcheck 1) + f_shared) = rjbd.β 0 →
      dotProduct (Fin.append (0 : Fin 3 → ℝ) (ucheck 0))
        (Fin.append (0 : Fin 3 → ℝ) (qr.Q_A *ᵥ vcheck 2) + f_shared) = 0 → False := by
    intro ucheck vcheck f_shared hv_orth hu0 hv0 hcol1 hcol2
    rw [hu0, dotProduct_add, dotProduct_append, dotProduct_zero, zero_add]
      at hcol1 hcol2
    have hdot_z : ∀ j : Fin 3, (0 : Fin 3) ≠ j → dotProduct (rjbd.u 0) (qr.Q_A *ᵥ vcheck j) = 0 :=
      fun j hj ↦ by
        have h := (colsMatrix_isOrthonormalCols_iff vcheck).mp hv_orth 0 j; rw [hv0, hv0_eq] at h
        have hv0j : vcheck j 0 = 0 := by simpa [hj, dotProduct, Fin.sum_univ_three] using h
        change dotProduct ![(1 : ℝ), 0, 0] (Q_A *ᵥ vcheck j) = 0
        simp [Q_A, c3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv0j]
    rw [hdot_z 1 (by decide), zero_add] at hcol1; rw [hdot_z 2 (by decide), zero_add] at hcol2
    have hβ_eq : rjbd.β 0 = 0 := hcol1.symm.trans hcol2
    change (1 / 5 : ℝ) = 0 at hβ_eq; norm_num at hβ_eq
  refine ⟨Q_A, Q_L, qr, 1 / 2, rjbd, by norm_num, by rw [hC_cond]; norm_num, hv1_norm,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rintro ⟨ucheck, vcheck, αcheck, βcheck, f_shared, hv_orth, hu0, hv0, _, hβ0, h314⟩
    have hu0_dot : dotProduct (ucheck 0) (ucheck 0) = 1 := hu0 ▸ rjbd.u_dot_self 0
    have hl1 := congrArg (dotProduct (Fin.append (0 : Fin 3 → ℝ) (ucheck 0)))
      (h314 1 le_rfl (by decide))
    have hl2 := congrArg (dotProduct (Fin.append (0 : Fin 3 → ℝ) (ucheck 0)))
      (h314 2 (by decide) (by decide))
    rw [dotProduct_paigeP0_col hu0_dot 2 (by decide) (by decide)] at hl1
    rw [dotProduct_paigeP0_col hu0_dot 3 (by decide) le_rfl] at hl2
    exact hrefute_core ucheck vcheck f_shared hv_orth hu0 hv0
      (by simpa [Pi.single_apply, hβ0] using hl1.symm) (by simpa [Pi.single_apply] using hl2.symm)
  · rintro ⟨ucheck, vcheck, αcheck, βcheck, f_shared, hv_orth, hu0, hv0, _, _, hβ0, hBn⟩
    have hu0_dot : dotProduct (ucheck 0) (ucheck 0) = 1 := hu0 ▸ rjbd.u_dot_self 0
    have hcol_eq : ∀ c : Fin 3,
        Fin.append (0 : Fin 3 → ℝ) (qr.Q_A *ᵥ vcheck c) +
            (![0, f_shared, f_shared] : Fin 3 → (Fin (3 + 3) → ℝ)) c =
          ReorthJBD.paigeReflectProd ucheck 3 le_rfl *ᵥ
            Fin.append ((upperBidiagOf αcheck βcheck).col c) (0 : Fin 3 → ℝ) := by
      intro c; ext r; have hcr := congrFun (congrFun hBn r) c
      have hlhs : (Matrix.stackRows (0 : Matrix (Fin 3) (Fin 3) ℝ) (qr.Q_A * colsMatrix vcheck) +
          colsMatrix ![0, f_shared, f_shared]) r c =
          (Fin.append (0 : Fin 3 → ℝ) (qr.Q_A *ᵥ vcheck c) +
            (![0, f_shared, f_shared] : Fin 3 → (Fin (3 + 3) → ℝ)) c) r := by
        by_cases hr : r.1 < 3
        · simp [Matrix.stackRows_apply, hr, append_apply_lt]
        · simp [Matrix.stackRows_apply, hr, append_apply_ge _ _ (not_lt.mp hr)]
      have hrhs_vec : (fun s : Fin (3 + 3) ↦
          Matrix.stackRows (upperBidiagOf αcheck βcheck) (0 : Matrix (Fin 3) (Fin 3) ℝ) s c) =
          Fin.append ((upperBidiagOf αcheck βcheck).col c) (0 : Fin 3 → ℝ) := by
        ext s; by_cases hs : s.1 < 3
        · simp [Matrix.stackRows_apply, hs, append_apply_lt]
        · simp [Matrix.stackRows_apply, hs, append_apply_ge _ _ (not_lt.mp hs)]
      rw [← hlhs, hcr, ← hrhs_vec]; rfl
    have hc1 := congrArg (dotProduct (Fin.append (0 : Fin 3 → ℝ) (ucheck 0))) (hcol_eq 1)
    have hc2 := congrArg (dotProduct (Fin.append (0 : Fin 3 → ℝ) (ucheck 0))) (hcol_eq 2)
    rw [dotProduct_paigeP0_col hu0_dot 3 (by decide) le_rfl] at hc1 hc2
    rw [Matrix.col_apply, upperBidiagOf_def,
      Matrix.upperBidiag_apply_of_eq_add_one _ _ (show (1 : ℕ) = 0 + 1 from rfl), hβ0] at hc1
    rw [Matrix.col_apply, upperBidiagOf_def,
      Matrix.upperBidiag_apply_of_ne _ _ ⟨by decide, by decide⟩] at hc2
    exact hrefute_core ucheck vcheck f_shared hv_orth hu0 hv0 hc1 hc2

/-- **Counterexample to printed boundary gap `γ_{k_0} = c_{k_0-1} - c_{k_0}` in `\label{thm5.1}`
when `k_0 < n`**: at `k_0 = 2 < 3 = n` (`i = 1`), `0 < ‖E‖ = 7 / 65 < 24 / 65 = c_0 - c_1 =
γ_{k_0}`, yet every unit right singular vector `wbar_1` of `qr.Q_A + E` for `σ_1` has
`sin θ(w_1, wbar_1) = 1 > √2 ‖E‖ / (γ_{k_0} - ‖E‖)`. -/
theorem erratum_thm5_1_gap_k0_lt_n :
    ∃ (A L : Matrix (Fin 3) (Fin 3) ℝ) (qr : CompactQR A L) (cs : CSDecomp qr.Q_A qr.Q_L)
      (E : Matrix (Fin 3) (Fin 3) ℝ),
      let γ_printed := cs.fullC 0 - cs.fullC 1
      let w_1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (cs.W.col 1)
      StrictAnti cs.fullC ∧ qr.Q_A.singularValueGap 1 = cs.fullC 1 - cs.fullC 2 ∧
      0 < Matrix.spectralNorm E ∧ Matrix.spectralNorm E < γ_printed ∧
      qr.Q_A.singularValueGap 1 < Matrix.spectralNorm E ∧
      (∃ wbar_1 : EuclideanSpace ℝ (Fin 3), ‖wbar_1‖ = 1 ∧
        ((qr.Q_A + E)ᵀ * (qr.Q_A + E)).toEuclideanLin wbar_1 =
          ((qr.Q_A + E).singularValue 1 ^ 2) • wbar_1) ∧
      ∀ wbar_1 : EuclideanSpace ℝ (Fin 3), ‖wbar_1‖ = 1 →
        ((qr.Q_A + E)ᵀ * (qr.Q_A + E)).toEuclideanLin wbar_1 =
          ((qr.Q_A + E).singularValue 1 ^ 2) • wbar_1 →
        Real.sin (InnerProductGeometry.angle w_1 wbar_1) = 1 ∧
        Matrix.spectralNorm E / (γ_printed - Matrix.spectralNorm E) <
          Real.sin (InnerProductGeometry.angle w_1 wbar_1) ∧
        Real.sqrt 2 * Matrix.spectralNorm E / (γ_printed - Matrix.spectralNorm E) <
          Real.sin (InnerProductGeometry.angle w_1 wbar_1) ∧
        ‖w_1 - wbar_1‖ = Real.sqrt 2 ∧
        ‖WithLp.toLp 2 ((qr.R⁻¹ * cs.W).col 1 - qr.R⁻¹ *ᵥ wbar_1.ofLp)‖ /
          Matrix.spectralNorm qr.R⁻¹ = Real.sqrt 2 := by
  let c_vec : Fin 3 → ℝ := ![(63 : ℝ) / 65, 39 / 65, 33 / 65]
  let s_vec : Fin 3 → ℝ := ![(16 : ℝ) / 65, 52 / 65, 56 / 65]
  let Q_A := Matrix.diagonal c_vec; let Q_L := Matrix.diagonal s_vec
  let qr : CompactQR Q_A Q_L :=
    { Q_A := Q_A, Q_L := Q_L, R := 1, upperTriangular := fun _ _ hij ↦ Matrix.one_apply_ne hij.ne'
      orthonormalCols := diag_pair_isOrthonormalCols c_vec s_vec fun j ↦ by
        fin_cases j <;> simp [c_vec, s_vec] <;> norm_num
      diag_pos := fun _ ↦ by norm_num, eq_mul := (Matrix.mul_one _).symm }
  let cs : CSDecomp Q_A Q_L :=
    { q := 0, l := 3, P_A := 1, P_L := 1, W := 1, c := c_vec, s := s_vec
      P_A_mem := Submonoid.one_mem _, P_L_mem := Submonoid.one_mem _, W_mem := Submonoid.one_mem _
      ql_le_n := by decide, ql_le_m := by decide, n_sub_q_le_p := by decide
      cs_bounds := fun i ↦ by fin_cases i <;> simp [c_vec, s_vec] <;> norm_num
      c_anti := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [c_vec] <;> norm_num
      s_mono := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [s_vec] <;> norm_num
      eq_QA := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q_A, c_vec]
      eq_QL := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q_L, s_vec] }
  have hfullC : ∀ k : Fin 3, cs.fullC k = c_vec k := fun k ↦ by
    rw [cs.fullC_def]; fin_cases k <;> simp [cs]
  have hstrict : StrictAnti cs.fullC := fun a b hab ↦ by
    rw [hfullC a, hfullC b]; fin_cases a <;> fin_cases b <;> simp_all [c_vec] <;> norm_num
  have hgap_eq : Q_A.singularValueGap 1 = cs.fullC 1 - cs.fullC 2 := by
    rw [Matrix.singularValueGap_eq_min_of_interior Q_A (i := 1) (by decide) (by decide)]
    have h0 := (cs.fullC_eq_singularValue 0).symm.trans (hfullC 0)
    have h1 := (cs.fullC_eq_singularValue 1).symm.trans (hfullC 1)
    have h2 := (cs.fullC_eq_singularValue 2).symm.trans (hfullC 2)
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2 ⊢
    rw [h0, h1, h2, hfullC 1, hfullC 2]; norm_num [c_vec]
  let E : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(0 : ℝ), -7 / 65, 7 / 65]
  have hE_norm : Matrix.spectralNorm E = 7 / 65 := by
    refine le_antisymm ((Matrix.spectralNorm_le_iff (by norm_num)).mpr fun x ↦
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_) ?_
    · rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
        WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, E, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; nlinarith [sq_nonneg (x.ofLp 0)]
    · let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
      have hle := Matrix.norm_toEuclideanLin_le_spectralNorm E e₂
      have hEe₂ : ‖E.toEuclideanLin e₂‖ = 7 / 65 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
        (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Matrix.toEuclideanLin, e₂, E])
      rwa [show ‖e₂‖ = 1 by simp [e₂], mul_one, hEe₂] at hle
  have hQbar_sv1 : (Q_A + E).singularValue 1 = 40 / 65 := by
    let P₁₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
    have hP₁₂_orth : P₁₂.IsOrthonormalCols := by
      rw [Matrix.isOrthonormalCols_iff]
      ext a b; fin_cases a <;> fin_cases b <;> simp [P₁₂, Matrix.mul_apply, Fin.sum_univ_three]
    let d_ord : Fin 3 → ℝ := ![(63 : ℝ) / 65, 40 / 65, 32 / 65]
    have hperm : Q_A + E = P₁₂ * Matrix.diagonal d_ord * P₁₂ᵀ := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Q_A, E, c_vec, P₁₂, d_ord, Matrix.mul_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> norm_num
    rw [hperm, hP₁₂_orth.singularValue_mul_transpose_right, hP₁₂_orth.singularValue_mul_left]
    exact singularValue_diagonal_antitone d_ord
      (fun k ↦ by fin_cases k <;> simp [d_ord] <;> norm_num)
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [d_ord] <;> norm_num) 1
  have hex_wbar : ∃ wbar_1 : EuclideanSpace ℝ (Fin 3), ‖wbar_1‖ = 1 ∧
      ((Q_A + E)ᵀ * (Q_A + E)).toEuclideanLin wbar_1 = ((Q_A + E).singularValue 1 ^ 2) • wbar_1 :=
    ⟨EuclideanSpace.single 2 1, by simp, by
      rw [hQbar_sv1]; ext k; fin_cases k <;> simp [Q_A, E, c_vec, Matrix.toEuclideanLin]; norm_num⟩
  refine ⟨Q_A, Q_L, qr, cs, E, hstrict, hgap_eq, by rw [hE_norm]; norm_num,
    by rw [hE_norm, hfullC 0, hfullC 1]; norm_num [c_vec],
    by rw [hgap_eq, hfullC 1, hfullC 2, hE_norm]; norm_num [c_vec], hex_wbar, ?_⟩
  intro wbar_1 hwbar_norm hwbar_eig
  let w_1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (cs.W.col 1)
  have hw1_norm : ‖w_1‖ = 1 := norm_col_orthogonal cs.W_mem 1
  have hwbar_1_eq : wbar_1.ofLp 1 = 0 := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) hwbar_eig
    dsimp only at h1; rw [hQbar_sv1] at h1
    simp [qr, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Q_A, E,
      c_vec] at h1; norm_num at h1; linarith
  have hinner_zero : ⟪w_1, wbar_1⟫_ℝ = 0 := by
    rw [show wbar_1 = WithLp.toLp 2 wbar_1.ofLp from rfl, inner_toLp_eq_dotProduct]
    simp [cs, dotProduct, Fin.sum_univ_three, hwbar_1_eq]
  have hsin_eq : Real.sin (InnerProductGeometry.angle w_1 wbar_1) = 1 :=
    (sq_eq_sq₀ (InnerProductGeometry.sin_angle_nonneg w_1 wbar_1) zero_le_one).mp (by
      rw [Real.sin_sq, InnerProductGeometry.cos_angle, hinner_zero, hw1_norm, hwbar_norm]; norm_num)
  have hnorm_diff : ‖w_1 - wbar_1‖ = Real.sqrt 2 :=
    (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp (by
      rw [norm_sub_sq_real, hw1_norm, hwbar_norm, hinner_zero, Real.sq_sqrt (by norm_num)]
      norm_num)
  have hx_diff : ‖WithLp.toLp 2 ((qr.R⁻¹ * cs.W).col 1 - qr.R⁻¹ *ᵥ wbar_1.ofLp)‖ /
      Matrix.spectralNorm qr.R⁻¹ = Real.sqrt 2 := by
    have hRinv : qr.R⁻¹ = (1 : Matrix (Fin 3) (Fin 3) ℝ) := inv_one
    rw [hRinv, Matrix.one_mul, Matrix.one_mulVec, spectralNorm_one_fin, div_one]; exact hnorm_diff
  have hrat1 : Matrix.spectralNorm E / ((cs.fullC 0 - cs.fullC 1) - Matrix.spectralNorm E) < 1 := by
    rw [hE_norm, hfullC 0, hfullC 1]; norm_num [c_vec]
  have hrat2 : Real.sqrt 2 * Matrix.spectralNorm E /
      ((cs.fullC 0 - cs.fullC 1) - Matrix.spectralNorm E) < 1 := by
    rw [hE_norm, hfullC 0, hfullC 1]
    have hsub : c_vec 0 - c_vec 1 - 7 / 65 = 17 / 65 := by norm_num [c_vec]
    rw [hsub]; refine (sq_lt_sq₀ (by positivity) zero_le_one).mp ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact ⟨hsin_eq, by rwa [hsin_eq], by rwa [hsin_eq], hnorm_diff, hx_diff⟩

/-- **Counterexample to factor `1` and unsigned vector difference in
`\label{thm5.1}` at `k_0 = n`**: at `k_0 = n = 3` (`i = 1`), `‖E‖ / (γ - ‖E‖) <
sin θ(cs.W.col 1, wbar_1)` for every unit `σ_1`-singular vector `wbar_1` of `qr.Q_A + E`, and a
negated `cs_neg : CSDecomp` has `‖x_1_neg - x_1‖ / ‖qr.R⁻¹‖ = 2` at `E = 0`. -/
theorem erratum_thm5_1_sin_sqrt_two_and_sign :
    ∃ (A L : Matrix (Fin 3) (Fin 3) ℝ) (qr : CompactQR A L) (cs : CSDecomp qr.Q_A qr.Q_L)
      (E : Matrix (Fin 3) (Fin 3) ℝ),
      let γ := qr.Q_A.singularValueGap 1
      let w_1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (cs.W.col 1)
      StrictAnti cs.fullC ∧ γ = min (cs.fullC 0 - cs.fullC 1) (cs.fullC 1 - cs.fullC 2) ∧
      0 < Matrix.spectralNorm E ∧ Matrix.spectralNorm E < γ ∧
      (∃ wbar_1 : EuclideanSpace ℝ (Fin 3), ‖wbar_1‖ = 1 ∧
        ((qr.Q_A + E)ᵀ * (qr.Q_A + E)).toEuclideanLin wbar_1 =
          ((qr.Q_A + E).singularValue 1 ^ 2) • wbar_1) ∧
      (∀ wbar_1 : EuclideanSpace ℝ (Fin 3), ‖wbar_1‖ = 1 →
        ((qr.Q_A + E)ᵀ * (qr.Q_A + E)).toEuclideanLin wbar_1 =
          ((qr.Q_A + E).singularValue 1 ^ 2) • wbar_1 →
        Matrix.spectralNorm E / (γ - Matrix.spectralNorm E) <
          Real.sin (InnerProductGeometry.angle w_1 wbar_1)) ∧
      ∃ cs_neg : CSDecomp qr.Q_A qr.Q_L,
        cs_neg.fullC = cs.fullC ∧ cs_neg.fullS = cs.fullS ∧
        ‖WithLp.toLp 2 ((qr.R⁻¹ * cs_neg.W).col 1 - (qr.R⁻¹ * cs.W).col 1)‖ /
          Matrix.spectralNorm qr.R⁻¹ = 2 := by
  obtain ⟨A₀, Ahat₀, w₁, hE₀, _, hgap₀, hw₁_norm, hw₁_eig, hex_bar₀, hgt₀⟩ :=
    Matrix.exists_sin_angle_rightSingularVector_gt_div_fin_three
  let D₀ := Matrix.canonicalFullSVD A₀
  have hD₀ : D₀.IsFullSVD A₀ := Matrix.isFullSVD_canonicalFullSVD A₀
  let M : ℝ := max 1 (Matrix.spectralNorm A₀)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMinv_pos : 0 < M⁻¹ := inv_pos.mpr hM_pos
  let c_fn : Fin 3 → ℝ := fun k ↦ M⁻¹ * A₀.singularValue k
  let s_fn : Fin 3 → ℝ := fun k ↦ Real.sqrt (1 - c_fn k ^ 2)
  have hcs_sq : ∀ k : Fin 3, c_fn k ^ 2 + s_fn k ^ 2 = 1 := fun k ↦ by
    have hsv_le : A₀.singularValue k ≤ M := (A₀.singularValue_antitone (Nat.zero_le k.1)).trans
      (A₀.singularValue_zero_eq_spectralNorm.trans_le (le_max_right _ _))
    have hc0 : 0 ≤ c_fn k := mul_nonneg hMinv_pos.le (A₀.singularValue_nonneg k)
    have hc1 : c_fn k ≤ 1 := (mul_le_mul_of_nonneg_left hsv_le hMinv_pos.le).trans_eq
      (inv_mul_cancel₀ hM_pos.ne')
    dsimp only [s_fn]; rw [Real.sq_sqrt (sub_nonneg.mpr (by nlinarith))]; ring
  let Q_A : Matrix (Fin 3) (Fin 3) ℝ := M⁻¹ • A₀
  let Q_L : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal s_fn * D₀.Vᵀ
  have hQ_orth : (Matrix.stackRows Q_A Q_L).IsOrthonormalCols := by
    have hU : D₀.Uᵀ * D₀.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hD₀.1
    have hV : D₀.V * D₀.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hD₀.2.1
    have hS : D₀.sigmaMatrix = Matrix.diagonal fun k : Fin 3 ↦ A₀.singularValue k := by
      ext i j; rw [Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceDIte, ↓reduceIte]
        rw [Matrix.singularValue_def, ← hD₀.singularValues_eq ⟨i.1, by simp [i.2]⟩]
      · simp [hij, show i.1 ≠ j.1 from fun h ↦ hij (Fin.ext h)]
    have hA₀_gram : A₀ᵀ * A₀ =
        D₀.V * Matrix.diagonal (fun k : Fin 3 ↦ A₀.singularValue k ^ 2) * D₀.Vᵀ := by
      conv_lhs => rw [hD₀.2.2.2.2, Matrix.FullSVD.eval_def, hS]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D₀.Uᵀ D₀.U, hU, Matrix.one_mul, ← Matrix.mul_assoc _ _ D₀.Vᵀ,
        Matrix.diagonal_mul_diagonal]; simp only [← sq]
    have hcd : (Matrix.diagonal fun k ↦ c_fn k ^ 2) =
        (M⁻¹ * M⁻¹) • Matrix.diagonal fun k : Fin 3 ↦ A₀.singularValue k ^ 2 := by
      ext i j; by_cases hij : i = j
      · subst hij; dsimp only [c_fn]; simp; ring
      · simp [hij]
    have hQA_gram : Q_Aᵀ * Q_A = D₀.V * Matrix.diagonal (fun k ↦ c_fn k ^ 2) * D₀.Vᵀ := by
      simp only [Q_A, hcd, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hA₀_gram]
    have hQL_gram : Q_Lᵀ * Q_L = D₀.V * Matrix.diagonal (fun k ↦ s_fn k ^ 2) * D₀.Vᵀ := by
      dsimp only [Q_L]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Matrix.diagonal s_fn), Matrix.diagonal_mul_diagonal]; simp only [← sq]
    have hdiag1 : (Matrix.diagonal fun k ↦ c_fn k ^ 2) +
        (Matrix.diagonal fun k ↦ s_fn k ^ 2) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [hcs_sq i]
      · simp [hij]
    rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_stackRows_mul_stackRows, hQA_gram, hQL_gram,
      ← Matrix.add_mul, ← Matrix.mul_add, hdiag1, Matrix.mul_one, hV]
  let qr : CompactQR Q_A Q_L :=
    { Q_A := Q_A, Q_L := Q_L, R := 1, orthonormalCols := hQ_orth
      upperTriangular := fun _ _ hij ↦ Matrix.one_apply_ne hij.ne'
      diag_pos := fun _ ↦ by norm_num, eq_mul := (Matrix.mul_one _).symm }
  obtain ⟨cs⟩ := CSDecomp.exists_of_isOrthonormalCols Q_A Q_L hQ_orth
  let E : Matrix (Fin 3) (Fin 3) ℝ := M⁻¹ • (Ahat₀ - A₀)
  have hQbar : Q_A + E = M⁻¹ • Ahat₀ := by dsimp only [Q_A, E]; rw [← smul_add, add_sub_cancel]
  have hQA_sv : ∀ k : ℕ, Q_A.singularValue k = M⁻¹ * A₀.singularValue k :=
    singularValue_smul_nonneg hMinv_pos.le A₀
  have hQbar_sv : ∀ k : ℕ, (Q_A + E).singularValue k = M⁻¹ * Ahat₀.singularValue k := by
    rw [hQbar]; exact singularValue_smul_nonneg hMinv_pos.le Ahat₀
  have hE_norm : Matrix.spectralNorm E = M⁻¹ * (1 / 100) := by
    dsimp only [E]; rw [Matrix.spectralNorm_smul, abs_of_pos hMinv_pos, hE₀]
  have hgap_ge : M⁻¹ ≤ Q_A.singularValueGap 1 := by
    rw [Matrix.le_singularValueGap_iff]; intro j hj
    rw [hQA_sv, hQA_sv, ← mul_sub, abs_mul, abs_of_pos hMinv_pos, Fin.val_one]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hgap₀ j hj) hMinv_pos.le
  have hstrict : StrictAnti cs.fullC := by
    have h01 : A₀.singularValue 1 + 1 ≤ A₀.singularValue 0 := by
      have h := hgap₀ 0 (by decide); simp only [Fin.val_zero] at h
      rw [abs_of_nonpos (sub_nonpos.mpr (A₀.singularValue_antitone (by decide : (0 : ℕ) ≤ 1)))] at h
      linarith
    have h12 : A₀.singularValue 2 + 1 ≤ A₀.singularValue 1 := by
      have h := hgap₀ 2 (by decide); simp only [Fin.val_two] at h
      rw [abs_of_nonneg (sub_nonneg.mpr (A₀.singularValue_antitone (by decide : (1 : ℕ) ≤ 2)))] at h
      linarith
    have hc10 : cs.fullC 1 < cs.fullC 0 := by
      rw [(cs.fullC_eq_singularValue 1).trans (hQA_sv 1),
        (cs.fullC_eq_singularValue 0).trans (hQA_sv 0)]; nlinarith
    have hc21 : cs.fullC 2 < cs.fullC 1 := by
      rw [(cs.fullC_eq_singularValue 2).trans (hQA_sv 2),
        (cs.fullC_eq_singularValue 1).trans (hQA_sv 1)]; nlinarith
    have hc20 : cs.fullC 2 < cs.fullC 0 := hc21.trans hc10
    intro a b hab; fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | assumption
  have hgap_min : Q_A.singularValueGap 1 =
      min (cs.fullC 0 - cs.fullC 1) (cs.fullC 1 - cs.fullC 2) := by
    rw [Matrix.singularValueGap_eq_min_of_interior Q_A (i := 1) (by decide) (by decide)]
    have hc0 := cs.fullC_eq_singularValue 0; have hc1 := cs.fullC_eq_singularValue 1
    have hc2 := cs.fullC_eq_singularValue 2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hc0 hc1 hc2 ⊢; rw [hc0, hc1, hc2]
  have hgram_scale : ∀ (X : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)),
      ((M⁻¹ • X)ᵀ * (M⁻¹ • X)).toEuclideanLin v = (M⁻¹ ^ 2) • (Xᵀ * X).toEuclideanLin v :=
    fun X v ↦ by
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
      ext r; simp [Matrix.toEuclideanLin]
  obtain ⟨wbar₀, hwbar₀_norm, hwbar₀_eig⟩ := hex_bar₀
  have hex_bar : ∃ wbar_1 : EuclideanSpace ℝ (Fin 3), ‖wbar_1‖ = 1 ∧
      ((Q_A + E)ᵀ * (Q_A + E)).toEuclideanLin wbar_1 = ((Q_A + E).singularValue 1 ^ 2) • wbar_1 :=
    ⟨wbar₀, hwbar₀_norm, by
      rw [hQbar_sv 1, hQbar, hgram_scale Ahat₀ wbar₀, hwbar₀_eig, smul_smul, mul_pow]⟩
  have hw_cs_norm : ‖(WithLp.toLp 2 (cs.W.col 1) : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    norm_col_orthogonal cs.W_mem 1
  have hw₁_QA_eig : (Q_Aᵀ * Q_A).toEuclideanLin w₁ = (Q_A.singularValue 1 ^ 2) • w₁ := by
    rw [hQA_sv 1, show Q_A = M⁻¹ • A₀ from rfl, hgram_scale A₀ w₁, hw₁_eig, smul_smul, mul_pow]
  obtain ⟨sgn, hsgn, hdist0⟩ := Matrix.exists_sign_norm_sub_rightSingularVector_le Q_A Q_A 1
    (fun j hj ↦ Q_A.singularValueGap_le 1 hj)
    (by rw [sub_self, Matrix.spectralNorm_zero]; exact lt_of_lt_of_le hMinv_pos hgap_ge)
    hw_cs_norm (cs.transpose_mul_self_col_W 1) hw₁_norm hw₁_QA_eig
  rw [sub_self, Matrix.spectralNorm_zero, mul_zero, zero_div] at hdist0
  have hw_cs_eq : (WithLp.toLp 2 (cs.W.col 1) : EuclideanSpace ℝ (Fin 3)) = sgn • w₁ :=
    sub_eq_zero.mp (norm_le_zero_iff.mp hdist0)
  let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 : ℝ), -1, 1]
  have hS_mem : S ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext a b; fin_cases a <;> fin_cases b <;> simp [S, Matrix.mul_apply, Fin.sum_univ_three]
  have hS_conj_diag : ∀ D : Matrix (Fin 3) (Fin 3) ℝ, (∀ a b : Fin 3, a ≠ b → D a b = 0) →
      S * D * Sᵀ = D := fun D hD ↦ by
    ext a b; simp only [S, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hab : a = b
    · subst hab; fin_cases a <;> simp
    · simp [hD a b hab]
  let cs_neg : CSDecomp Q_A Q_L :=
    { q := cs.q, l := cs.l, P_A := cs.P_A * S, P_L := cs.P_L * S, W := cs.W * S
      c := cs.c, s := cs.s, P_A_mem := Submonoid.mul_mem _ cs.P_A_mem hS_mem
      P_L_mem := Submonoid.mul_mem _ cs.P_L_mem hS_mem
      W_mem := Submonoid.mul_mem _ cs.W_mem hS_mem
      ql_le_n := cs.ql_le_n, ql_le_m := cs.ql_le_m, n_sub_q_le_p := cs.n_sub_q_le_p
      cs_bounds := cs.cs_bounds, c_anti := cs.c_anti, s_mono := cs.s_mono
      eq_QA := by
        calc Q_A = cs.P_A * Matrix.gsvdSigmaB 3 3 cs.q cs.l cs.c * cs.Wᵀ := cs.eq_QA
          _ = cs.P_A * (S * Matrix.gsvdSigmaB 3 3 cs.q cs.l cs.c * Sᵀ) * cs.Wᵀ := by
            rw [hS_conj_diag _ fun a b hab ↦ by
              simp [Matrix.gsvdSigmaB_apply, show a.1 ≠ b.1 from fun h ↦ hab (Fin.ext h)]]
          _ = cs.P_A * S * Matrix.gsvdSigmaB 3 3 cs.q cs.l cs.c * (cs.W * S)ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      eq_QL := by
        calc Q_L = cs.P_L * Matrix.gsvdSigmaC 3 3 cs.q cs.l cs.s * cs.Wᵀ := cs.eq_QL
          _ = cs.P_L * (S * Matrix.gsvdSigmaC 3 3 cs.q cs.l cs.s * Sᵀ) * cs.Wᵀ := by
            rw [hS_conj_diag _ fun a b hab ↦ by
              simp [Matrix.gsvdSigmaC_apply, show a.1 ≠ b.1 from fun h ↦ hab (Fin.ext h)]]
          _ = cs.P_L * S * Matrix.gsvdSigmaC 3 3 cs.q cs.l cs.s * (cs.W * S)ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc] }
  have hsign_diff : ‖WithLp.toLp 2 ((qr.R⁻¹ * cs_neg.W).col 1 - (qr.R⁻¹ * cs.W).col 1)‖ /
      Matrix.spectralNorm qr.R⁻¹ = 2 := by
    have hRinv : qr.R⁻¹ = (1 : Matrix (Fin 3) (Fin 3) ℝ) := inv_one
    rw [hRinv, Matrix.one_mul, Matrix.one_mul, spectralNorm_one_fin, div_one]
    have hcol_neg : cs_neg.W.col 1 = -cs.W.col 1 := by ext r; simp [cs_neg, S, Matrix.mul_diagonal]
    rw [hcol_neg, show WithLp.toLp 2 (-cs.W.col 1 - cs.W.col 1) =
      (-2 : ℝ) • (WithLp.toLp 2 (cs.W.col 1) : EuclideanSpace ℝ (Fin 3)) by ext r; simp; ring,
      norm_smul, hw_cs_norm, Real.norm_eq_abs]; norm_num
  refine ⟨Q_A, Q_L, qr, cs, E, hstrict, hgap_min, by rw [hE_norm]; positivity,
    lt_of_lt_of_le (by rw [hE_norm]; linarith) hgap_ge, hex_bar, ?_, cs_neg, rfl, rfl, hsign_diff⟩
  intro wbar_1 hwbar_norm hwbar_eig
  change ((Q_A + E)ᵀ * (Q_A + E)).toEuclideanLin wbar_1 =
    ((Q_A + E).singularValue 1 ^ 2) • wbar_1 at hwbar_eig
  rw [hQbar_sv 1, hQbar, hgram_scale Ahat₀ wbar_1, mul_pow, ← smul_smul] at hwbar_eig
  have hsq_ne : M⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 hMinv_pos.ne'
  have hwbar_Ahat : (Ahat₀ᵀ * Ahat₀).toEuclideanLin wbar_1 =
      (Ahat₀.singularValue 1 ^ 2) • wbar_1 := by
    rw [← one_smul ℝ ((Ahat₀ᵀ * Ahat₀).toEuclideanLin wbar_1), ← inv_mul_cancel₀ hsq_ne,
      ← smul_smul, hwbar_eig, smul_smul, inv_mul_cancel₀ hsq_ne, one_smul]
  have hsin_eq : Real.sin (InnerProductGeometry.angle
      (WithLp.toLp 2 (cs.W.col 1) : EuclideanSpace ℝ (Fin 3)) wbar_1) =
      Real.sin (InnerProductGeometry.angle w₁ wbar_1) := by
    rw [hw_cs_eq]; rcases hsgn with rfl | rfl; · simp
    rw [neg_one_smul, InnerProductGeometry.angle_neg_left, Real.sin_pi_sub]
  have hle_div : Matrix.spectralNorm E / (Q_A.singularValueGap 1 - Matrix.spectralNorm E) ≤
      Matrix.spectralNorm (Ahat₀ - A₀) / (1 - Matrix.spectralNorm (Ahat₀ - A₀)) := by
    rw [hE_norm, hE₀]
    calc M⁻¹ * (1 / 100) / (Q_A.singularValueGap 1 - M⁻¹ * (1 / 100))
        ≤ M⁻¹ * (1 / 100) / (M⁻¹ * (1 - 1 / 100)) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hMinv_pos (by norm_num)) (by linarith)
      _ = (1 / 100 : ℝ) / (1 - 1 / 100) := mul_div_mul_left _ _ hMinv_pos.ne'
  exact hle_div.trans_lt (hsin_eq ▸ hgt₀ wbar_1 hwbar_norm hwbar_Ahat)

end Papers.arxiv_2303_06943
