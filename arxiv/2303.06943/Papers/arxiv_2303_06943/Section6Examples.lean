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

public import Papers.arxiv_2303_06943.GSVDConvergence

/-!
# Section 6 Test Matrix Families and Joint `Fin 3` Non-Vacuity Witness

Formalization of the analytic test matrix families `{A_1, L_1}` and `{A_2, L_2}` from Section 6
of Haibo Li, *The Joint Bidiagonalization of a Matrix Pair with Inaccurate Inner Iterations*
(`arXiv:2303.06943`), together with a non-degenerate `Fin 3` joint non-vacuity witness showing that
all hypotheses of `thm4_1`, `eq_3_18`, `eq_Qb2`, `thm5_1_sv_accur`, `thm5_1_rsv_accur`, and
`thm5_1` hold simultaneously with `1 < κ(C)`, `0 < τ`, `κ(C) τ < 1`, and `rjbd.g 0 ≠ 0`.

## Main declarations

* `Papers.arxiv_2303_06943.sec6Cos`, `sec6Sin`, `sec6A1`, `sec6L1`, `sec6Linspace`,
  `sec6CompactQR1`, `pinvL2CondNumber_sec6A1_sec6L1`, `pinvL2CondNumber_sec6A1_sec6L1_linspace`
* `Papers.arxiv_2303_06943.sec6A2`, `sec6L2`, `sec6CompactQR2`, `sec6CSDecomp2`,
  `sec6_gsvd2_rightVectors`, `pinvL2CondNumber_sec6A2_sec6L2_linspace`
* `Papers.arxiv_2303_06943.exists_joint_gsvd_rjbd_witness`

## Source correspondence

Corresponds to `manuscript.tex`, Section 6 (`\label{sec6}`, lines
1070–1200: constructed pairs `{A_1, L_1}` and `{A_2, L_2}` and their exact QR/GSVD parameters).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2303_06943

/-! ### 1. Test Matrix Pair `{A_1, L_1}` (`manuscript.tex:1073–1083`) -/

/-- Section 6 GSVD cosine profile `c_i = (n - i) / (2 n)` (0-based on `Fin n`). -/
noncomputable def sec6Cos (n : ℕ) (i : Fin n) : ℝ :=
  ((n : ℝ) - (i.1 : ℝ)) / (2 * (n : ℝ))

/-- Section 6 GSVD sine profile `s_i = \sqrt{1 - c_i^2}`. -/
noncomputable def sec6Sin (n : ℕ) (i : Fin n) : ℝ :=
  Real.sqrt (1 - sec6Cos n i ^ 2)

/-- Section 6 first test matrix `A_1 = \mathrm{diag}(c) \mathrm{diag}(d)`. -/
noncomputable def sec6A1 (n : ℕ) (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (sec6Cos n) * Matrix.diagonal d

/-- Section 6 first test matrix `L_1 = \mathrm{diag}(s) \mathrm{diag}(d)`. -/
noncomputable def sec6L1 (n : ℕ) (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (sec6Sin n) * Matrix.diagonal d

/-- Uniform grid `linspace(a, b, n)` on `Fin n`: `a + (b - a) * i / (n - 1)`. -/
noncomputable def sec6Linspace (a b : ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  a + (b - a) * (i.1 : ℝ) / ((n - 1 : ℕ) : ℝ)

/-- Section 6 second test matrix `A_2 = \mathrm{diag}(c) Wᵀ \mathrm{diag}(d)`. -/
def sec6A2 {n : ℕ} (c : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal c * Wᵀ * Matrix.diagonal d

/-- Section 6 second test matrix `L_2 = \mathrm{diag}(\sqrt{1 - c^2}) Wᵀ \mathrm{diag}(d)`. -/
noncomputable def sec6L2 {n : ℕ} (c : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (1 - c i ^ 2)) * Wᵀ * Matrix.diagonal d

/-- Definitional expansion of `sec6Cos`. -/
theorem sec6Cos_def (n : ℕ) (i : Fin n) :
    sec6Cos n i = ((n : ℝ) - (i.1 : ℝ)) / (2 * (n : ℝ)) := by rfl

/-- Definitional expansion of `sec6Sin`. -/
theorem sec6Sin_def (n : ℕ) (i : Fin n) :
    sec6Sin n i = Real.sqrt (1 - sec6Cos n i ^ 2) := by rfl

/-- Definitional expansion of `sec6A1`. -/
theorem sec6A1_def (n : ℕ) (d : Fin n → ℝ) :
    sec6A1 n d = Matrix.diagonal (sec6Cos n) * Matrix.diagonal d := by rfl

/-- Definitional expansion of `sec6L1`. -/
theorem sec6L1_def (n : ℕ) (d : Fin n → ℝ) :
    sec6L1 n d = Matrix.diagonal (sec6Sin n) * Matrix.diagonal d := by rfl

/-- Definitional expansion of `sec6Linspace`. -/
theorem sec6Linspace_def (a b : ℝ) (n : ℕ) (i : Fin n) :
    sec6Linspace a b n i = a + (b - a) * (i.1 : ℝ) / ((n - 1 : ℕ) : ℝ) := by rfl

/-- Definitional expansion of `sec6A2`. -/
theorem sec6A2_def {n : ℕ} (c : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    sec6A2 c W d = Matrix.diagonal c * Wᵀ * Matrix.diagonal d := by rfl

/-- Definitional expansion of `sec6L2`. -/
theorem sec6L2_def {n : ℕ} (c : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    sec6L2 c W d = Matrix.diagonal (fun i ↦ Real.sqrt (1 - c i ^ 2)) * Wᵀ * Matrix.diagonal d := by
  rfl

private theorem sec6Cos_bounds {n : ℕ} (i : Fin n) :
    0 < sec6Cos n i ∧ sec6Cos n i < 1 ∧ sec6Cos n i ^ 2 + sec6Sin n i ^ 2 = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.2)
  have hi_lt : (i.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr i.2
  have hi_nn : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
  have hc_pos : 0 < sec6Cos n i := by rw [sec6Cos_def]; exact div_pos (by linarith) (by linarith)
  have hc_le : sec6Cos n i ≤ 1 / 2 := by
    rw [sec6Cos_def, div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
  refine ⟨hc_pos, by linarith, ?_⟩
  rw [sec6Sin_def, Real.sq_sqrt (by nlinarith)]; ring

/-- Explicit `CompactQR` factorization of `{A_1, L_1}` with `Q_A = diag(c)`, `Q_L = diag(s)`,
and `R = diag(d)`. -/
noncomputable def sec6CompactQR1 {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i : Fin n, 0 < d i) :
    CompactQR (sec6A1 n d) (sec6L1 n d) where
  Q_A := Matrix.diagonal (sec6Cos n)
  Q_L := Matrix.diagonal (sec6Sin n)
  R := Matrix.diagonal d
  orthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_stackRows_mul_stackRows,
      Matrix.diagonal_transpose, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      simpa only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← sq] using
        (sec6Cos_bounds a).2.2
    · simp [hab]
  upperTriangular := Matrix.blockTriangular_diagonal d
  diag_pos := fun j ↦ by simpa using hd j
  eq_mul := by rw [Matrix.stackRows_mul, ← sec6A1_def, ← sec6L1_def]

private theorem norm_single_one {n : ℕ} (i : Fin n) :
    ‖(WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin n → ℝ))‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [norm_toLp_sq_eq_dotProduct, one_pow]
  simp [dotProduct, Pi.single_apply]

private theorem spectralNorm_diagonal_eq_of_attained {n : ℕ} {d : Fin n → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hd_nn : ∀ i, 0 ≤ d i) (hd_le : ∀ i, d i ≤ M)
    (hatt : ∃ i_max : Fin n, d i_max = M) :
    Matrix.spectralNorm (Matrix.diagonal d) = M := by
  refine le_antisymm ((Matrix.spectralNorm_le_iff hM).mpr fun x ↦ ?_) ?_
  · refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg x))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hc : ((Matrix.diagonal d).toEuclideanLin x) i = d i * x i := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    rw [hc, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hd_nn i), mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hd_nn i) (hd_le i) 2) (sq_nonneg _)
  · obtain ⟨i_max, hi_max⟩ := hatt
    let e_i : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i_max 1)
    have hact : (Matrix.diagonal d).toEuclideanLin e_i = M • e_i := by
      ext j
      simp only [e_i, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        Matrix.mulVec_diagonal, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hj : j = i_max
      · subst hj; simp [hi_max]
      · simp [hj]
    have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (Matrix.diagonal d) e_i
    rwa [hact, norm_smul, Real.norm_eq_abs, abs_of_nonneg hM, norm_single_one i_max,
      mul_one, mul_one] at hle

private theorem pinvL2CondNumber_diagonal_of_attained {n : ℕ} {d : Fin n → ℝ} {d_min d_max : ℝ}
    (hd_min : 0 < d_min) (hbounds : ∀ i, d_min ≤ d i ∧ d i ≤ d_max)
    (hmin_att : ∃ i_min : Fin n, d i_min = d_min)
    (hmax_att : ∃ i_max : Fin n, d i_max = d_max) :
    (Matrix.diagonal d).pinvL2CondNumber = d_max / d_min := by
  have hd_pos : ∀ i, 0 < d i := fun i ↦ lt_of_lt_of_le hd_min (hbounds i).1
  obtain ⟨i_max, hi_max⟩ := hmax_att
  obtain ⟨i_min, hi_min⟩ := hmin_att
  have hunit : IsUnit (Matrix.diagonal d) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    exact fun i _ ↦ (hd_pos i).ne'
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext a b; by_cases hab : a = b
    · subst hab; simp [(hd_pos a).ne']
    · simp [hab]
  rw [Matrix.pinvL2CondNumber_eq_spectralNorm_mul, Matrix.IsUnit.pinv_eq_inv hunit, hinv,
    spectralNorm_diagonal_eq_of_attained ((hd_pos i_max).le.trans (hbounds i_max).2)
      (fun i ↦ (hd_pos i).le) (fun i ↦ (hbounds i).2) ⟨i_max, hi_max⟩,
    spectralNorm_diagonal_eq_of_attained (inv_nonneg.mpr hd_min.le)
      (fun i ↦ inv_nonneg.mpr (hd_pos i).le) (fun i ↦ inv_anti₀ hd_min (hbounds i).1)
      ⟨i_min, by rw [hi_min]⟩,
    div_eq_mul_inv]

/-- Condition number formula `κ(stackRows A_1 L_1) = d_max / d_min` for `{A_1, L_1}`. -/
theorem pinvL2CondNumber_sec6A1_sec6L1 {n : ℕ} {d : Fin n → ℝ} {d_min d_max : ℝ}
    (hd_min : 0 < d_min) (hbounds : ∀ i, d_min ≤ d i ∧ d i ≤ d_max)
    (hmin_att : ∃ i_min : Fin n, d i_min = d_min)
    (hmax_att : ∃ i_max : Fin n, d i_max = d_max) :
    (Matrix.stackRows (sec6A1 n d) (sec6L1 n d)).pinvL2CondNumber = d_max / d_min := by
  rw [(sec6CompactQR1 fun i ↦ lt_of_lt_of_le hd_min (hbounds i).1).pinvL2CondNumber_C]
  exact pinvL2CondNumber_diagonal_of_attained hd_min hbounds hmin_att hmax_att

private theorem sec6Linspace_bounds {a b : ℝ} {n : ℕ} (ha : 0 < a) (hab : a ≤ b) (hn : 2 ≤ n) :
    (∀ i : Fin n, a ≤ sec6Linspace a b n i ∧ sec6Linspace a b n i ≤ b) ∧
      (∃ i_min : Fin n, sec6Linspace a b n i_min = a) ∧
      (∃ i_max : Fin n, sec6Linspace a b n i_max = b) ∧ 0 < a := by
  have hden : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun i ↦ ?_, ⟨⟨0, by omega⟩, by simp [sec6Linspace_def]⟩,
    ⟨⟨n - 1, by omega⟩, ?_⟩, ha⟩
  · rw [sec6Linspace_def]
    have hi_le : (i.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    refine ⟨le_add_of_nonneg_right (div_nonneg (mul_nonneg hba (Nat.cast_nonneg _)) hden.le), ?_⟩
    have hdiv : (b - a) * (i.1 : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ b - a :=
      (div_le_iff₀ hden).mpr (mul_le_mul_of_nonneg_left hi_le hba)
    linarith
  · rw [sec6Linspace_def]; dsimp only; rw [mul_div_cancel_right₀ (b - a) hden.ne']; ring

/-- For `d = linspace(1, 10^5, n)` and `2 ≤ n`, `κ(stackRows A_1 L_1) = 10^5`. -/
theorem pinvL2CondNumber_sec6A1_sec6L1_linspace {n : ℕ} (hn : 2 ≤ n) :
    (Matrix.stackRows (sec6A1 n (sec6Linspace 1 (10 ^ 5) n))
      (sec6L1 n (sec6Linspace 1 (10 ^ 5) n))).pinvL2CondNumber = 10 ^ 5 := by
  obtain ⟨hbnd, hmin, hmax, hpos⟩ :=
    sec6Linspace_bounds (a := 1) (b := 10 ^ 5) zero_lt_one (by norm_num) hn
  rw [pinvL2CondNumber_sec6A1_sec6L1 hpos hbnd hmin hmax, div_one]

/-! ### 2. Test Matrix Pair `{A_2, L_2}` (`manuscript.tex:1154–1156`) -/

/-- Explicit `CompactQR` factorization of `{A_2, L_2}` for interior cosines `c`, `W ∈ O(n)`,
and positive `d`. -/
noncomputable def sec6CompactQR2 {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i ∧ c i < 1)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    CompactQR (sec6A2 c W d) (sec6L2 c W d) where
  Q_A := Matrix.diagonal c * Wᵀ
  Q_L := Matrix.diagonal (fun i ↦ Real.sqrt (1 - c i ^ 2)) * Wᵀ
  R := Matrix.diagonal d
  orthonormalCols := by
    have hWWt : W * Wᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hW
    rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_stackRows_mul_stackRows]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
    have h1 : W * Matrix.diagonal c * (Matrix.diagonal c * Wᵀ) +
        W * Matrix.diagonal (fun i ↦ Real.sqrt (1 - c i ^ 2)) *
          (Matrix.diagonal (fun i ↦ Real.sqrt (1 - c i ^ 2)) * Wᵀ) =
        W * (Matrix.diagonal c * Matrix.diagonal c +
          Matrix.diagonal (fun i ↦ Real.sqrt (1 - c i ^ 2)) *
            Matrix.diagonal (fun i ↦ Real.sqrt (1 - c i ^ 2))) * Wᵀ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    have hdiag : Matrix.diagonal c * Matrix.diagonal c +
        Matrix.diagonal (fun i ↦ Real.sqrt (1 - c i ^ 2)) *
          Matrix.diagonal (fun i ↦ Real.sqrt (1 - c i ^ 2)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext a b; by_cases hab : a = b
      · subst hab
        simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← sq]
        rw [Real.sq_sqrt (by nlinarith [(hc a).1, (hc a).2])]; ring
      · simp [hab]
    rw [h1, hdiag, Matrix.mul_one, hWWt]
  upperTriangular := Matrix.blockTriangular_diagonal d
  diag_pos := fun j ↦ by simpa using hd j
  eq_mul := by rw [Matrix.stackRows_mul, ← sec6A2_def, ← sec6L2_def]

/-- Explicit `CSDecomp` (`q = 0, l = n, P_A = 1, P_L = 1`) for `{A_2, L_2}`. -/
noncomputable def sec6CSDecomp2 {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i ∧ c i < 1)
    (hc_anti : Antitone c) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    CSDecomp (Matrix.diagonal c * Wᵀ)
      (Matrix.diagonal (fun i ↦ Real.sqrt (1 - c i ^ 2)) * Wᵀ) where
  q := 0
  l := n
  P_A := 1
  P_L := 1
  W := W
  c := c
  s := fun i ↦ Real.sqrt (1 - c i ^ 2)
  P_A_mem := Submonoid.one_mem _
  P_L_mem := Submonoid.one_mem _
  W_mem := hW
  ql_le_n := by omega
  ql_le_m := by omega
  n_sub_q_le_p := by omega
  cs_bounds := fun i ↦ by
    have hci1 := (hc i).1; have hci2 := (hc i).2
    have h1_sub : 0 < 1 - c i ^ 2 := by nlinarith
    refine ⟨hci1, hci2, Real.sqrt_pos.mpr h1_sub,
      (Real.sqrt_lt_sqrt h1_sub.le (by nlinarith)).trans_eq Real.sqrt_one, ?_⟩
    rw [Real.sq_sqrt h1_sub.le]; ring
  c_anti := hc_anti
  s_mono := fun a b hab ↦ Real.sqrt_le_sqrt (by nlinarith [hc_anti hab, (hc b).1])
  eq_QA := by
    rw [Matrix.one_mul]; congr 1; ext a b
    rw [Matrix.diagonal_apply, Matrix.gsvdSigmaB_apply]
    by_cases hab : a = b
    · subst hab; simp [a.2]
    · have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
      simp [hab, hne]
  eq_QL := by
    rw [Matrix.one_mul]; congr 1; ext a b
    rw [Matrix.diagonal_apply, Matrix.gsvdSigmaC_apply]
    by_cases hab : a = b
    · subst hab; simp [a.2]
    · have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
      simp [hab, hne]

/-- Right generalized singular vectors of `{A_2, L_2}` are the columns of `(diag d)⁻¹ * W`,
with generalized singular values `(c_i, \sqrt{1 - c_i^2})`. -/
theorem sec6_gsvd2_rightVectors {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i ∧ c i < 1)
    (hc_anti : Antitone c) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) (i : Fin n) :
    let qr := sec6CompactQR2 hc hW hd
    let cs := sec6CSDecomp2 hc hc_anti hW
    let x_i := ((Matrix.diagonal d)⁻¹ * W).col i
    qr.R⁻¹ * cs.W = (Matrix.diagonal d)⁻¹ * W ∧
      cs.fullC i = c i ∧
      cs.fullS i = Real.sqrt (1 - c i ^ 2) ∧
      sec6A2 c W d *ᵥ x_i = c i • Pi.single i 1 ∧
      sec6L2 c W d *ᵥ x_i = Real.sqrt (1 - c i ^ 2) • Pi.single i 1 ∧
      dotProduct x_i
        (((sec6A2 c W d)ᵀ * sec6A2 c W d + (sec6L2 c W d)ᵀ * sec6L2 c W d) *ᵥ x_i) = 1 := by
  intro qr cs x_i
  have hvec := cs.vector_gsvd_eq qr i
  have hfc : cs.fullC i = c i := by
    rw [cs.fullC_def]; dsimp [cs, sec6CSDecomp2]; simp [i.2]
  have hfs : cs.fullS i = Real.sqrt (1 - c i ^ 2) := by
    rw [cs.fullS_def]; dsimp [cs, sec6CSDecomp2]; simp [i.2]
  have hlA : cs.leftVecA i = Pi.single i 1 := by
    rw [cs.leftVecA_def]; dsimp [cs, sec6CSDecomp2]
    simp only [zero_add, i.2, ↓reduceDIte]
    ext r; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  have hlL : cs.leftVecL i = Pi.single i 1 := by
    rw [cs.leftVecL_def]; dsimp [cs, sec6CSDecomp2]
    change (if _hj : (0 : ℕ) ≤ i.1 then (1 : Matrix (Fin n) (Fin n) ℝ).col ⟨i.1 + n - n, _⟩
      else 0) = _
    split_ifs with hq
    · have hidx : (⟨i.1 + n - n, by omega⟩ : Fin n) = i := Fin.ext (by simp)
      rw [hidx]; ext r; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    · exact absurd (Nat.zero_le i.1) hq
  refine ⟨rfl, hfc, hfs, ?_, ?_, hvec.2.2.2⟩
  · have h1 := hvec.1; change sec6A2 c W d *ᵥ x_i = cs.fullC i • cs.leftVecA i at h1
    exact h1.trans (by rw [hfc, hlA])
  · have h2 := hvec.2.1; change sec6L2 c W d *ᵥ x_i = cs.fullS i • cs.leftVecL i at h2
    exact h2.trans (by rw [hfs, hlL])

/-- Condition number `κ(stackRows A_2 L_2) = 10` on `linspace(1, 10, n)` for `2 ≤ n`. -/
theorem pinvL2CondNumber_sec6A2_sec6L2_linspace {n : ℕ} (hn : 2 ≤ n) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i ∧ c i < 1) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (Matrix.stackRows (sec6A2 c W (sec6Linspace 1 10 n))
      (sec6L2 c W (sec6Linspace 1 10 n))).pinvL2CondNumber = 10 := by
  obtain ⟨hbnd, hmin, hmax, hpos⟩ :=
    sec6Linspace_bounds (a := 1) (b := 10) zero_lt_one (by norm_num) hn
  rw [(sec6CompactQR2 hc hW fun i ↦ lt_of_lt_of_le hpos (hbnd i).1).pinvL2CondNumber_C]
  exact (pinvL2CondNumber_diagonal_of_attained hpos hbnd hmin hmax).trans (by norm_num)

/-! ### 3. Joint `Fin 3` Non-Vacuity Witness -/

private theorem norm_inv_smul_unit {d : ℕ} {w : Fin d → ℝ} (hw : w ≠ 0) :
    ‖WithLp.toLp 2 ((‖WithLp.toLp 2 w‖)⁻¹ • w)‖ = 1 := by
  have hpos : 0 < ‖WithLp.toLp 2 w‖ := norm_pos_iff.mpr fun h0 ↦ hw (congrArg WithLp.ofLp h0)
  change ‖(‖WithLp.toLp 2 w‖)⁻¹ • WithLp.toLp 2 w‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

private theorem norm_smul_inv_cancel {d : ℕ} (w : Fin d → ℝ) :
    ‖WithLp.toLp 2 w‖ • ((‖WithLp.toLp 2 w‖)⁻¹ • w) = w := by
  by_cases hw : w = 0
  · subst hw; simp
  · have hpos : 0 < ‖WithLp.toLp 2 w‖ := norm_pos_iff.mpr fun h0 ↦ hw (congrArg WithLp.ofLp h0)
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

private theorem sub_smul_ne_zero_of_norm_eq_one {c β : ℝ} {e u : Fin 3 → ℝ}
    (hc : 0 < c) (hβ : 0 ≤ β) (hβc : β < c)
    (he : ‖WithLp.toLp 2 e‖ = 1) (hu : ‖WithLp.toLp 2 u‖ = 1) :
    c • e - β • u ≠ 0 := fun h ↦ by
  have hsub : WithLp.toLp 2 (c • e) - WithLp.toLp 2 (β • u) = 0 := by
    change WithLp.toLp 2 (c • e - β • u) = 0
    rw [h]; rfl
  have hn := congrArg norm (sub_eq_zero.mp hsub)
  change ‖c • WithLp.toLp 2 e‖ = ‖β • WithLp.toLp 2 u‖ at hn
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hc, abs_of_nonneg hβ, he, hu, mul_one, mul_one] at hn
  linarith

/-- Joint non-vacuity witness on `m = p = n = 3`: exhibits a regular pair `(A, L)` with
`1 < κ(C)`, `qr : CompactQR A L`, `cs : CSDecomp qr.Q_A qr.Q_L`, `0 < τ` with `κ(C) τ < 1`,
a genuine 3-step `rjbd : ReorthJBD A L qr τ 3` with nonzero inner error `rjbd.g 0 ≠ 0`, and
`svd : BidiagSVD rjbd.B` simultaneously satisfying all hypotheses of `thm4_1`, `eq_3_18`,
`eq_Qb2`, `thm5_1_sv_accur`, `thm5_1_rsv_accur`, and `thm5_1` at index `i = 1`. -/
theorem exists_joint_gsvd_rjbd_witness :
    ∃ (A L : Matrix (Fin 3) (Fin 3) ℝ) (qr : CompactQR A L) (cs : CSDecomp qr.Q_A qr.Q_L)
      (τ : ℝ) (rjbd : ReorthJBD A L qr τ 3) (svd : BidiagSVD rjbd.B)
      (Ubar E : Matrix (Fin 3) (Fin 3) ℝ) (wbar : EuclideanSpace ℝ (Fin 3)),
      let κ := (Matrix.stackRows A L).pinvL2CondNumber
      1 < κ ∧ 0 < τ ∧ κ * τ < 1 ∧ rjbd.g 0 ≠ 0 ∧ cs.fullC 0 = 4 / 5 ∧
        0 < qr.Q_A.singularValueGap 1 ∧
        2 * Real.sqrt 3 * 3 * (κ * τ / (1 - κ * τ)) < qr.Q_A.singularValueGap 1 ∧
        Ubar.IsOrthonormalCols ∧
        (qr.Q_A + E) * colsMatrix (fun j : Fin 3 ↦ rjbd.v j.castSucc) = Ubar * rjbd.B ∧
        Matrix.spectralNorm E < qr.Q_A.singularValueGap 1 ∧
        RitzConvergenceAt rjbd svd E 1 wbar 0 0 := by
  let c3 : Fin 3 → ℝ := ![4 / 5, 3 / 5, 5 / 13]
  let s3 : Fin 3 → ℝ := ![3 / 5, 4 / 5, 12 / 13]
  let d3 : Fin 3 → ℝ := ![1, 2, 3]
  have hc3 : ∀ i : Fin 3, 0 < c3 i ∧ c3 i < 1 := fun i ↦ by fin_cases i <;> norm_num [c3]
  have hc3_anti : Antitone c3 := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [c3] at hab ⊢ <;> norm_num
  have hd3 : ∀ i : Fin 3, 0 < d3 i := fun i ↦ by fin_cases i <;> norm_num [d3]
  have hs3_eq : (fun i : Fin 3 ↦ Real.sqrt (1 - c3 i ^ 2)) = s3 := by
    funext i; fin_cases i
    · dsimp [c3, s3]
      rw [show (1 : ℝ) - (4 / 5) ^ 2 = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    · dsimp [c3, s3]
      rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    · dsimp [c3, s3]
      rw [show (1 : ℝ) - (5 / 13) ^ 2 = (12 / 13) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let A := sec6A2 c3 1 d3
  let L := sec6L2 c3 1 d3
  let qr := sec6CompactQR2 hc3 (Submonoid.one_mem _) hd3
  let cs := sec6CSDecomp2 hc3 hc3_anti (Submonoid.one_mem _)
  have hQA_eq : qr.Q_A = Matrix.diagonal c3 := by simp [qr, sec6CompactQR2]
  have hQL_eq : qr.Q_L = Matrix.diagonal s3 := by simp [qr, sec6CompactQR2, hs3_eq]
  have hκ_eq : (Matrix.stackRows A L).pinvL2CondNumber = 3 := by
    rw [qr.pinvL2CondNumber_C, show qr.R = Matrix.diagonal d3 from rfl,
      pinvL2CondNumber_diagonal_of_attained (d_min := 1) (d_max := 3) zero_lt_one
        (fun i ↦ by fin_cases i <;> norm_num [d3]) ⟨0, by norm_num [d3]⟩ ⟨2, by norm_num [d3]⟩]
    norm_num
  have hgap1 : qr.Q_A.singularValueGap 1 = 1 / 5 := by
    have hchar := (cs.singularValueGap_QA_characterization).2.1 1 (by decide) (by decide)
    have hfc : ∀ j : Fin 3, cs.fullC j = c3 j := fun j ↦
      (sec6_gsvd2_rightVectors hc3 hc3_anti (Submonoid.one_mem _) hd3 j).2.1
    have hQA_lhs : (Matrix.diagonal c3 * (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).singularValueGap 1 =
        qr.Q_A.singularValueGap 1 := by
      rw [Matrix.transpose_one, Matrix.mul_one, ← hQA_eq]
    rw [hfc, hfc, hfc] at hchar
    rw [← hQA_lhs, hchar]; norm_num [c3]
  let β_val : ℝ := 1 / 100000
  let v_vec : Fin 4 → (Fin 3 → ℝ) := ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, 0]
  let vtilde_vec : Fin 4 → (Fin 6 → ℝ) := fun j ↦ qr.Q *ᵥ v_vec j
  let β_vec : Fin 3 → ℝ := ![β_val, β_val, 0]
  let ur0 : Fin 3 → ℝ := @topBlock 3 3 (vtilde_vec 0)
  let u0 : Fin 3 → ℝ := (‖WithLp.toLp 2 ur0‖)⁻¹ • ur0
  let ur1 : Fin 3 → ℝ := @topBlock 3 3 (vtilde_vec 1) - β_val • u0
  let u1 : Fin 3 → ℝ := (‖WithLp.toLp 2 ur1‖)⁻¹ • ur1
  let ur2 : Fin 3 → ℝ := @topBlock 3 3 (vtilde_vec 2) - β_val • u1
  let u2 : Fin 3 → ℝ := (‖WithLp.toLp 2 ur2‖)⁻¹ • ur2
  let ur_vec : Fin 3 → (Fin 3 → ℝ) := ![ur0, ur1, ur2]
  let u_vec : Fin 3 → (Fin 3 → ℝ) := ![u0, u1, u2]
  let prev_u : Fin 3 → (Fin 3 → ℝ) := ![0, β_val • u0, β_val • u1]
  let α_vec : Fin 3 → ℝ := fun i ↦ ‖WithLp.toLp 2 (ur_vec i)‖
  let uhr0 : Fin 3 → ℝ := @botBlock 3 3 (vtilde_vec 0)
  let uh0 : Fin 3 → ℝ := (‖WithLp.toLp 2 uhr0‖)⁻¹ • uhr0
  let uhr1 : Fin 3 → ℝ := (-1 : ℝ) • @botBlock 3 3 (vtilde_vec 1) -
    (α_vec 0 * β_val / ‖WithLp.toLp 2 uhr0‖) • uh0
  let uh1 : Fin 3 → ℝ := (‖WithLp.toLp 2 uhr1‖)⁻¹ • uhr1
  let uhr2 : Fin 3 → ℝ := @botBlock 3 3 (vtilde_vec 2) -
    (α_vec 1 * β_val / ‖WithLp.toLp 2 uhr1‖) • uh1
  let uh2 : Fin 3 → ℝ := (‖WithLp.toLp 2 uhr2‖)⁻¹ • uhr2
  let uhr_vec : Fin 3 → (Fin 3 → ℝ) := ![uhr0, uhr1, uhr2]
  let uhat_vec : Fin 3 → (Fin 3 → ℝ) := ![uh0, uh1, uh2]
  let αhat_vec : Fin 3 → ℝ := fun i ↦ ‖WithLp.toLp 2 (uhr_vec i)‖
  let βhat_vec : Fin 3 → ℝ := fun i ↦ α_vec i * β_vec i / αhat_vec i
  let w_step : Fin 3 → (Fin 3 → ℝ) := fun i ↦
    α_vec i • v_vec i.castSucc + β_vec i • v_vec i.succ
  let zbar_vec : Fin 3 → (Fin 3 → ℝ) := fun i ↦ qr.R⁻¹ *ᵥ w_step i
  have hv_cast : ∀ i : Fin 3, v_vec i.castSucc = Pi.single i 1 := fun i ↦ by fin_cases i <;> rfl
  have hv_succ_le : ∀ i : Fin 3, ‖WithLp.toLp 2 (v_vec i.succ)‖ ≤ 1 := fun i ↦ by
    fin_cases i
    · exact (norm_single_one 1).le
    · exact (norm_single_one 2).le
    · simp [v_vec]
  have htop_i : ∀ i : Fin 3,
      @topBlock 3 3 (vtilde_vec i.castSucc) = c3 i • Pi.single i 1 := fun i ↦ by
    dsimp only [vtilde_vec]
    rw [qr.Q_def, topBlock_stackRows_mulVec, hQA_eq, hv_cast i, Matrix.mulVec_single_one]
    ext r; simp only [Matrix.col_apply, Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    by_cases hri : r = i
    · subst hri; simp
    · simp [hri]
  have hbot_i : ∀ i : Fin 3,
      @botBlock 3 3 (vtilde_vec i.castSucc) = s3 i • Pi.single i 1 := fun i ↦ by
    dsimp only [vtilde_vec]
    rw [qr.Q_def, botBlock_stackRows_mulVec, hQL_eq, hv_cast i, Matrix.mulVec_single_one]
    ext r; simp only [Matrix.col_apply, Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    by_cases hri : r = i
    · subst hri; simp
    · simp [hri]
  have htop0 : @topBlock 3 3 (vtilde_vec 0) = c3 0 • Pi.single 0 1 := htop_i 0
  have htop1 : @topBlock 3 3 (vtilde_vec 1) = c3 1 • Pi.single 1 1 := htop_i 1
  have htop2 : @topBlock 3 3 (vtilde_vec 2) = c3 2 • Pi.single 2 1 := htop_i 2
  have hur_eq : ∀ i : Fin 3, ur_vec i = c3 i • Pi.single i 1 - prev_u i := fun i ↦ by
    fin_cases i
    · simpa [ur_vec, ur0, prev_u] using htop0
    · simp [ur_vec, ur1, prev_u, htop1]
    · simp [ur_vec, ur2, prev_u, htop2]
  have hur0_eq : ur0 = (4 / 5 : ℝ) • Pi.single 0 1 := by simpa [c3] using htop0
  have hur0_ne : ur0 ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; rw [hur0_eq] at h0; norm_num at h0
  have hu0_norm : ‖WithLp.toLp 2 u0‖ = 1 := norm_inv_smul_unit hur0_ne
  have hur1_ne : ur1 ≠ 0 := by
    rw [show ur1 = c3 1 • Pi.single 1 1 - β_val • u0 from hur_eq 1]
    exact sub_smul_ne_zero_of_norm_eq_one (by norm_num [c3]) (by norm_num [β_val])
      (by norm_num [c3, β_val]) (norm_single_one 1) hu0_norm
  have hu1_norm : ‖WithLp.toLp 2 u1‖ = 1 := norm_inv_smul_unit hur1_ne
  have hur2_ne : ur2 ≠ 0 := by
    rw [show ur2 = c3 2 • Pi.single 2 1 - β_val • u1 from hur_eq 2]
    exact sub_smul_ne_zero_of_norm_eq_one (by norm_num [c3]) (by norm_num [β_val])
      (by norm_num [c3, β_val]) (norm_single_one 2) hu1_norm
  have hu_norm : ∀ i : Fin 3, ‖WithLp.toLp 2 (u_vec i)‖ = 1 := fun i ↦ by
    fin_cases i
    · exact hu0_norm
    · exact hu1_norm
    · exact norm_inv_smul_unit hur2_ne
  have hu0_eq : u0 = Pi.single 0 1 := by
    have hα0 : ‖WithLp.toLp 2 ur0‖ = 4 / 5 := by
      rw [hur0_eq]
      change ‖(4 / 5 : ℝ) • WithLp.toLp 2 (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ)‖ = 4 / 5
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_single_one 0, mul_one]
    dsimp only [u0]; rw [hα0, hur0_eq, smul_smul]; norm_num
  have huhr_ne : ∀ i : Fin 3, uhr_vec i ≠ 0 := fun i ↦ by
    have hb0 : @botBlock 3 3 (vtilde_vec 0) = s3 0 • Pi.single 0 1 := hbot_i 0
    have hb1 : @botBlock 3 3 (vtilde_vec 1) = s3 1 • Pi.single 1 1 := hbot_i 1
    have hb2 : @botBlock 3 3 (vtilde_vec 2) = s3 2 • Pi.single 2 1 := hbot_i 2
    have h0_c : uhr0 0 = 3 / 5 ∧ uh0 1 = 0 ∧ uh0 2 = 0 := by
      dsimp only [uhr0, uh0]; rw [hb0]; simp [s3]
    have h1_c : uhr1 1 = -4 / 5 ∧ uh1 2 = 0 := by
      dsimp only [uhr1, uh1]; rw [hb1]; simp [s3, h0_c.2.1, h0_c.2.2]; norm_num
    have h2_c : uhr2 2 = 12 / 13 := by
      dsimp only [uhr2]; rw [hb2]; simp [s3, h1_c.2]
    fin_cases i
    · intro h; have hv := congrFun h 0; dsimp [uhr_vec] at hv; linarith [h0_c.1]
    · intro h; have hv := congrFun h 1; dsimp [uhr_vec] at hv; linarith [h1_c.1]
    · intro h; have hv := congrFun h 2; dsimp [uhr_vec] at hv; linarith [h2_c]
  have huhat_norm : ∀ i : Fin 3, ‖WithLp.toLp 2 (uhat_vec i)‖ = 1 := fun i ↦ by
    fin_cases i
    · exact norm_inv_smul_unit (huhr_ne 0)
    · exact norm_inv_smul_unit (huhr_ne 1)
    · exact norm_inv_smul_unit (huhr_ne 2)
  have hSN_c3 : Matrix.spectralNorm (Matrix.diagonal c3) = 4 / 5 :=
    spectralNorm_diagonal_eq_of_attained (by norm_num)
      (fun i ↦ (hc3 i).1.le) (fun i ↦ by fin_cases i <;> norm_num [c3]) ⟨0, by norm_num [c3]⟩
  have hstop_all : ∀ i : Fin 3,
      let utilde := Fin.append (u_vec i) (0 : Fin 3 → ℝ)
      let rbar := utilde - Matrix.stackRows A L *ᵥ zbar_vec i
      ‖(Matrix.stackRows A L)ᵀ.toEuclideanLin (WithLp.toLp 2 rbar)‖ ≤
        (1 / 1000 : ℝ) * Matrix.spectralNorm (Matrix.stackRows A L) *
          ‖WithLp.toLp 2 rbar‖ := fun i ↦ by
    set C := Matrix.stackRows A L
    set utilde := Fin.append (u_vec i) (0 : Fin 3 → ℝ)
    set rbar := utilde - C *ᵥ zbar_vec i
    have hRR : qr.R * qr.R⁻¹ = 1 :=
      Matrix.mul_nonsing_inv qr.R ((Matrix.isUnit_iff_isUnit_det qr.R).mp qr.isUnit_R)
    have hCz : C *ᵥ zbar_vec i = qr.Q *ᵥ w_step i := by
      dsimp only [C, zbar_vec]
      rw [qr.eq_mul, ← qr.Q_def, Matrix.mulVec_mulVec, Matrix.mul_assoc qr.Q qr.R qr.R⁻¹,
        hRR, Matrix.mul_one]
    let ei : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Pi.single i 1)
    let ui : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (u_vec i)
    let uri : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (ur_vec i)
    let pi : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (prev_u i)
    have hpi : ‖pi‖ ≤ β_val := by
      fin_cases i
      · simp [pi, prev_u, β_val]
      · change ‖β_val • WithLp.toLp 2 u0‖ ≤ β_val
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num [β_val]), hu0_norm, mul_one]
      · change ‖β_val • WithLp.toLp 2 u1‖ ≤ β_val
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num [β_val]), hu1_norm, mul_one]
    have huri : uri = c3 i • ei - pi := congrArg (WithLp.toLp 2) (hur_eq i)
    have hc3_ei : ‖c3 i • ei‖ = c3 i := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc3 i).1, norm_single_one i, mul_one]
    have hα_diff : |α_vec i - c3 i| ≤ β_val := by
      have h1 : |‖uri‖ - ‖c3 i • ei‖| ≤ ‖uri - c3 i • ei‖ := abs_norm_sub_norm_le uri (c3 i • ei)
      have h2 : uri - c3 i • ei = -pi := by rw [huri, sub_sub_cancel_left]
      rw [hc3_ei, h2, norm_neg] at h1
      exact h1.trans hpi
    have hc3_b : 5 / 13 ≤ c3 i ∧ c3 i ≤ 4 / 5 := by fin_cases i <;> norm_num [c3]
    have hβ_b : 0 ≤ β_vec i ∧ β_vec i ≤ β_val := by fin_cases i <;> norm_num [β_vec, β_val]
    have hα_b : 1 / 3 ≤ α_vec i ∧ α_vec i ≤ 4 / 5 + β_val := by
      have habs := abs_le.mp hα_diff
      dsimp [β_val] at habs ⊢; constructor <;> linarith [hc3_b.1, hc3_b.2]
    have hw_le : ‖WithLp.toLp 2 (w_step i)‖ ≤ 9 / 10 := by
      dsimp only [w_step]
      rw [hv_cast i]
      change ‖α_vec i • WithLp.toLp 2 (Pi.single i (1 : ℝ)) +
        β_vec i • WithLp.toLp 2 (v_vec i.succ)‖ ≤ 9 / 10
      have h1 := norm_add_le (α_vec i • WithLp.toLp 2 (Pi.single i (1 : ℝ)))
        (β_vec i • WithLp.toLp 2 (v_vec i.succ))
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hα_b.1]), abs_of_nonneg hβ_b.1,
        norm_single_one i, mul_one] at h1
      have h2 : β_vec i * ‖WithLp.toLp 2 (v_vec i.succ)‖ ≤ β_vec i :=
        mul_le_of_le_one_right hβ_b.1 (hv_succ_le i)
      dsimp [β_val] at hα_b hβ_b
      linarith
    have hrbar_lo : 1 / 10 ≤ ‖WithLp.toLp 2 rbar‖ := by
      have hub : ‖WithLp.toLp 2 utilde‖ = 1 := by rw [norm_append_zero_bot, hu_norm i]
      have hQw : ‖WithLp.toLp 2 (C *ᵥ zbar_vec i)‖ = ‖WithLp.toLp 2 (w_step i)‖ := by
        rw [hCz, norm_mulVec_of_isOrthonormalCols qr.Q_isOrthonormalCols]
      have htri : ‖WithLp.toLp 2 utilde‖ ≤
          ‖WithLp.toLp 2 rbar‖ + ‖WithLp.toLp 2 (C *ᵥ zbar_vec i)‖ := by
        have hsum : WithLp.toLp 2 utilde =
            WithLp.toLp 2 rbar + WithLp.toLp 2 (C *ᵥ zbar_vec i) := by
          ext k; simp [rbar]
        rw [hsum]
        exact norm_add_le (WithLp.toLp 2 rbar) (WithLp.toLp 2 (C *ᵥ zbar_vec i))
      linarith
    have hui_diff : ‖ui - ei‖ ≤ 6 * β_val := by
      have hα_ui : α_vec i • ui = uri := by
        fin_cases i
        · exact congrArg (WithLp.toLp 2) (norm_smul_inv_cancel ur0)
        · exact congrArg (WithLp.toLp 2) (norm_smul_inv_cancel ur1)
        · exact congrArg (WithLp.toLp 2) (norm_smul_inv_cancel ur2)
      have hrel : α_vec i • (ui - ei) = (c3 i - α_vec i) • ei - pi := by
        rw [smul_sub, hα_ui, huri, sub_smul, sub_right_comm]
      have hn : α_vec i * ‖ui - ei‖ ≤ 2 * β_val := by
        have h1 : ‖α_vec i • (ui - ei)‖ = α_vec i * ‖ui - ei‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hα_b.1])]
        rw [← h1, hrel]
        have h2 := norm_sub_le ((c3 i - α_vec i) • ei) pi
        rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, show ‖ei‖ = 1 from norm_single_one i,
          mul_one] at h2
        linarith
      nlinarith [norm_nonneg (ui - ei), hα_b.1]
    let δ : Fin 3 → ℝ := Matrix.diagonal c3 *ᵥ u_vec i - w_step i
    have hδ_le : ‖WithLp.toLp 2 δ‖ ≤ 8 * β_val := by
      have hδ_split : WithLp.toLp 2 δ =
          (Matrix.diagonal c3).toEuclideanLin (ui - ei) +
            ((c3 i - α_vec i) • ei - β_vec i • WithLp.toLp 2 (v_vec i.succ)) := by
        ext r
        simp only [δ, w_step, hv_cast i, ui, ei, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.mulVec_diagonal,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hri : r = i
        · subst hri; simp; ring
        · simp [hri]; ring
      have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm (Matrix.diagonal c3) (ui - ei)
      rw [hSN_c3] at h1
      have h2 := norm_sub_le ((c3 i - α_vec i) • ei) (β_vec i • WithLp.toLp 2 (v_vec i.succ))
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm,
        abs_of_nonneg hβ_b.1, show ‖ei‖ = 1 from norm_single_one i, mul_one] at h2
      have h3 : β_vec i * ‖WithLp.toLp 2 (v_vec i.succ)‖ ≤ β_val :=
        (mul_le_of_le_one_right hβ_b.1 (hv_succ_le i)).trans hβ_b.2
      rw [hδ_split]
      have h4 := norm_add_le ((Matrix.diagonal c3).toEuclideanLin (ui - ei))
        ((c3 i - α_vec i) • ei - β_vec i • WithLp.toLp 2 (v_vec i.succ))
      linarith
    have hCt_rbar : Cᵀ *ᵥ rbar = qr.Rᵀ *ᵥ δ := by
      have hQr : qr.Qᵀ *ᵥ rbar = δ := by
        dsimp only [rbar]
        rw [hCz, Matrix.mulVec_sub, qr.Q_def, transpose_stackRows_mulVec_zero_bot, ← qr.Q_def,
          Matrix.mulVec_mulVec, Matrix.isOrthonormalCols_iff.mp qr.Q_isOrthonormalCols,
          Matrix.one_mulVec, hQA_eq, Matrix.diagonal_transpose]
      have hCt : Cᵀ = qr.Rᵀ * qr.Qᵀ := by
        dsimp only [C]; rw [qr.eq_mul, ← qr.Q_def, Matrix.transpose_mul]
      rw [hCt, ← Matrix.mulVec_mulVec, hQr]
    calc ‖Cᵀ.toEuclideanLin (WithLp.toLp 2 rbar)‖
        = ‖qr.Rᵀ.toEuclideanLin (WithLp.toLp 2 δ)‖ := by
          change ‖WithLp.toLp 2 (Cᵀ *ᵥ rbar)‖ = ‖WithLp.toLp 2 (qr.Rᵀ *ᵥ δ)‖; rw [hCt_rbar]
      _ ≤ Matrix.spectralNorm C * (8 * β_val) := by
          have h := Matrix.norm_toEuclideanLin_le_spectralNorm qr.Rᵀ (WithLp.toLp 2 δ)
          rw [Matrix.spectralNorm_transpose, ← qr.spectralNorm_C] at h
          exact h.trans (mul_le_mul_of_nonneg_left hδ_le (Matrix.spectralNorm_nonneg C))
      _ ≤ (1 / 1000 : ℝ) * Matrix.spectralNorm C * ‖WithLp.toLp 2 rbar‖ := by
          have hfac : 8 * β_val ≤ (1 / 1000 : ℝ) * ‖WithLp.toLp 2 rbar‖ := by
            dsimp [β_val]; linarith
          nlinarith [Matrix.spectralNorm_nonneg C]
  let rjbd : ReorthJBD A L qr (1 / 1000) 3 :=
    { τ_nonneg := by norm_num
      u := u_vec
      uhat := uhat_vec
      vtilde := vtilde_vec
      α := α_vec
      β := β_vec
      αhat := αhat_vec
      βhat := βhat_vec
      zbar := zbar_vec
      D := 0
      D_upperTriangular := Matrix.blockTriangular_zero
      u_norm := hu_norm
      uhat_norm := huhat_norm
      vtilde_zero_norm := by
        dsimp only [vtilde_vec]
        rw [norm_mulVec_of_isOrthonormalCols qr.Q_isOrthonormalCols]; exact norm_single_one 0
      vtilde_prefix_ortho := by
        rw [colsMatrix_isOrthonormalCols_iff]; intro i j; dsimp only [vtilde_vec]
        rw [dotProduct_mulVec_of_isOrthonormalCols qr.Q_isOrthonormalCols]
        fin_cases i <;> fin_cases j <;> simp [v_vec, dotProduct, Fin.sum_univ_three]
      vtilde_last_orth := fun _ ↦ by
        change dotProduct _ (qr.Q *ᵥ 0) = 0; rw [Matrix.mulVec_zero, dotProduct_zero]
      vtilde_last_norm := Or.inl fun _ ↦ ⟨rfl, Matrix.mulVec_zero qr.Q⟩
      α_nonneg := fun _ ↦ norm_nonneg _
      β_nonneg := fun i ↦ by fin_cases i <;> norm_num [β_vec, β_val]
      αhat_pos := fun i ↦ norm_pos_iff.mpr fun h0 ↦ huhr_ne i (congrArg WithLp.ofLp h0)
      βhat_nonneg := fun i ↦ div_nonneg
        (mul_nonneg (norm_nonneg _) (by fin_cases i <;> norm_num [β_vec, β_val])) (norm_nonneg _)
      β_interior_ne_zero := fun i hi ↦ by fin_cases i <;> simp [β_vec, β_val] at hi ⊢
      vtilde_zero_in_range := ⟨v_vec 0, rfl⟩
      step_u := fun i ↦ by
        fin_cases i
        · simpa [α_vec, u_vec, ur_vec, ur0, u0] using norm_smul_inv_cancel ur0
        · simpa [α_vec, u_vec, ur_vec, ur1, u1, β_vec] using norm_smul_inv_cancel ur1
        · simpa [α_vec, u_vec, ur_vec, ur2, u2, β_vec] using norm_smul_inv_cancel ur2
      step_vtilde := fun i ↦ by
        have hRR : qr.R * qr.R⁻¹ = 1 :=
          Matrix.mul_nonsing_inv qr.R ((Matrix.isUnit_iff_isUnit_det qr.R).mp qr.isUnit_R)
        have hCz : Matrix.stackRows A L *ᵥ zbar_vec i =
            α_vec i • vtilde_vec i.castSucc + β_vec i • vtilde_vec i.succ := by
          dsimp only [zbar_vec, w_step, vtilde_vec]
          rw [qr.eq_mul, ← qr.Q_def, Matrix.mulVec_mulVec, Matrix.mul_assoc qr.Q qr.R qr.R⁻¹,
            hRR, Matrix.mul_one, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        rw [hCz]
        simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero,
          add_sub_cancel_left]
      step_uhat := fun i ↦ by
        fin_cases i
        · simpa [αhat_vec, uhat_vec, uhr_vec, uhr0, uh0] using norm_smul_inv_cancel uhr0
        · simpa [αhat_vec, uhat_vec, uhr_vec, uhr1, uh1, βhat_vec, β_vec, β_val] using
            norm_smul_inv_cancel uhr1
        · simpa [αhat_vec, uhat_vec, uhr_vec, uhr2, uh2, βhat_vec, β_vec, β_val] using
            norm_smul_inv_cancel uhr2
      couple_ab := fun i ↦ mul_div_cancel₀ _
        (norm_pos_iff.mpr fun h0 ↦ huhr_ne i (congrArg WithLp.ofLp h0)).ne'
      stop_criterion := hstop_all }
  obtain ⟨svd⟩ := BidiagSVD.exists rjbd.B
  have hκτ : (Matrix.stackRows A L).pinvL2CondNumber * (1 / 1000) < 1 := by rw [hκ_eq]; norm_num
  obtain ⟨Ubar, E, hUbar, hlanc, _, _, hE_cond⟩ := rjbd.thm4_1 (le_refl 3)
  have hB_lt_gap : 2 * Real.sqrt 3 * 3 *
      ((Matrix.stackRows A L).pinvL2CondNumber * (1 / 1000) /
        (1 - (Matrix.stackRows A L).pinvL2CondNumber * (1 / 1000))) <
      qr.Q_A.singularValueGap 1 := by
    rw [hκ_eq, hgap1]
    have hsqrt3 : Real.sqrt 3 < 2 := by
      have : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith
  let wbar : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (colsMatrix (fun j : Fin 3 ↦ rjbd.v j.castSucc) *ᵥ svd.Y.col 1)
  have hg0_ne : rjbd.g 0 ≠ 0 := fun hg0 ↦ by
    have h15 := congrFun (rjbd.eq_3_15 0) 1
    have hv : ∀ j : Fin 4, rjbd.v j = v_vec j := fun j ↦ by
      rw [rjbd.v_def]; dsimp only [rjbd, vtilde_vec]
      rw [Matrix.mulVec_mulVec, Matrix.isOrthonormalCols_iff.mp qr.Q_isOrthonormalCols,
        Matrix.one_mulVec]
    rw [hg0, hv, hv] at h15
    have hD0 : (∑ j : Fin 3, rjbd.D j 0 • rjbd.v j.castSucc) 1 = 0 := by simp [rjbd]
    have hlhs : (qr.Q_Aᵀ *ᵥ rjbd.u 0) 1 = 0 := by
      change (qr.Q_Aᵀ *ᵥ u0) 1 = 0
      rw [hQA_eq, Matrix.diagonal_transpose, hu0_eq]; simp [Matrix.mulVec_diagonal, c3]
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, hD0, hlhs] at h15
    simp [rjbd, v_vec, β_vec, β_val] at h15
  exact ⟨A, L, qr, cs, 1 / 1000, rjbd, svd, Ubar, E, wbar,
    by rw [hκ_eq]; norm_num, by norm_num, hκτ, hg0_ne,
    (sec6_gsvd2_rightVectors hc3 hc3_anti (Submonoid.one_mem _) hd3 0).2.1.trans
      (by norm_num [c3]),
    by rw [hgap1]; norm_num, hB_lt_gap, hUbar, hlanc, (hE_cond hκτ).1.trans_lt hB_lt_gap,
    ritzConvergenceAt_of_eq_n rjbd svd hUbar hlanc rfl 1⟩

end Papers.arxiv_2303_06943
