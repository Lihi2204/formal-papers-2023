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

public import Papers.arxiv_2303_06943.BlockBidiagonal
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.GeneralizedSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquaresPerturbation

import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

/-!
# Compact QR Factorization, CS Decomposition, and GSVD of a Regular Matrix Pair

Formalization of the QR and CS/GSVD structural setup from Haibo Li, *The Joint Bidiagonalization
of a Matrix Pair with Inaccurate Inner Iterations* (`arXiv:2303.06943`), Section 1–2:

1. `CompactQR`: compact QR factorization `C = stackRows A L = (stackRows Q_A Q_L) * R` for a
regular matrix pair `{A, L}` (`rank C = n`), including nonsingularity of
   `R`, injectivity of `C.mulVec`, and exact Moore–Penrose pseudoinverse `C⁺ = R⁻¹ Qᵀ`.
2. `CSDecomp`: repaired CS decomposition (Theorem 2.1) of `Q = stackRows Q_A Q_L`
   with full column rank `r = n`, identification of `fullC i` with `Q_A.singularValue i`, right
   singular eigenvector relations for `Q_Aᵀ Q_A`, GSVD factorization `\label{2.2}`, and
   normalization `\label{normal}`.

## Main declarations

* `Papers.arxiv_2303_06943.CompactQR`, `CompactQR.exists_of_rank_eq`, `CompactQR.pinv_C`,
  `CompactQR.rangeProj_C`
* `Papers.arxiv_2303_06943.CSDecomp`, `CSDecomp.exists_of_isOrthonormalCols`,
  `CSDecomp.fullC_eq_singularValue`, `CSDecomp.transpose_mul_self_col_W`, `CSDecomp.gsvd_eq`,
  `CSDecomp.col_X_normal`

## Source correspondence

Corresponds to `manuscript.tex`, Sections 1–2 and 5.

## Formalization Notes

* `CSDecomp.exists_of_isOrthonormalCols` (Theorem 2.1) requires full column rank
  `r = n` (equivalently `(stackRows Q_A Q_L).IsOrthonormalCols`); the printed claim
  `C_Aᵀ C_A + S_Lᵀ S_L = I_n` fails when `r < n`, refuted in
  `Papers.arxiv_2303_06943.erratum_thm_cs_rank_lt`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2303_06943

/-! ### 1. Compact QR Factorization of a Regular Matrix Pair -/

section CompactQRSection

/-- Compact QR factorization `C = stackRows A L = (stackRows Q_A Q_L) * R` of a regular matrix
pair `{A, L}` (`A ∈ ℝ^{m×n}`, `L ∈ ℝ^{p×n}`), where `Q = stackRows Q_A Q_L` has orthonormal
columns and `R` is upper triangular with strictly positive diagonal. -/
@[ext]
structure CompactQR {m p n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) where
  /-- Top `m × n` block `Q_A` of the orthogonal factor `Q`. -/
  Q_A : Matrix (Fin m) (Fin n) ℝ
  /-- Bottom `p × n` block `Q_L` of the orthogonal factor `Q`. -/
  Q_L : Matrix (Fin p) (Fin n) ℝ
  /-- Nonsingular upper triangular factor `R ∈ ℝ^{n×n}`. -/
  R : Matrix (Fin n) (Fin n) ℝ
  /-- Column orthonormality of `Q = stackRows Q_A Q_L`. -/
  orthonormalCols : (Matrix.stackRows Q_A Q_L).IsOrthonormalCols
  /-- Upper triangularity of `R`. -/
  upperTriangular : R.IsUpperTriangular
  /-- Strict positivity of diagonal entries of `R` (regularity `rank C = n`). -/
  diag_pos : ∀ j : Fin n, 0 < R j j
  /-- Factorization identity `stackRows A L = stackRows Q_A Q_L * R`. -/
  eq_mul : Matrix.stackRows A L = Matrix.stackRows Q_A Q_L * R

namespace CompactQR

variable {m p n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}

/-- Stacked orthonormal-column factor `Q = stackRows Q_A Q_L`. -/
def Q (qr : CompactQR A L) : Matrix (Fin (m + p)) (Fin n) ℝ :=
  Matrix.stackRows qr.Q_A qr.Q_L

theorem Q_def (qr : CompactQR A L) : qr.Q = Matrix.stackRows qr.Q_A qr.Q_L := rfl

theorem Q_isOrthonormalCols (qr : CompactQR A L) : qr.Q.IsOrthonormalCols :=
  qr.orthonormalCols

theorem gram_Q (qr : CompactQR A L) : qr.Q_Aᵀ * qr.Q_A + qr.Q_Lᵀ * qr.Q_L = 1 := by
  rw [← Matrix.transpose_stackRows_mul_stackRows]
  exact Matrix.isOrthonormalCols_iff.mp qr.orthonormalCols

theorem eq_A (qr : CompactQR A L) : A = qr.Q_A * qr.R := by
  have h := qr.eq_mul
  rw [Matrix.stackRows_mul] at h
  exact (Matrix.stackRows_eq_iff.mp h).1

theorem eq_L (qr : CompactQR A L) : L = qr.Q_L * qr.R := by
  have h := qr.eq_mul
  rw [Matrix.stackRows_mul] at h
  exact (Matrix.stackRows_eq_iff.mp h).2

theorem isUnit_R (qr : CompactQR A L) : IsUnit qr.R := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular qr.upperTriangular,
    isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro j _
  exact (qr.diag_pos j).ne'

theorem spectralNorm_R_inv_pos [NeZero n] (qr : CompactQR A L) :
    0 < Matrix.spectralNorm qr.R⁻¹ := by
  by_contra hle
  push Not at hle
  have h0 : Matrix.spectralNorm qr.R⁻¹ = 0 := le_antisymm hle (Matrix.spectralNorm_nonneg _)
  have hR0 : qr.R⁻¹ = 0 := (Matrix.spectralNorm_eq_zero_iff _).mp h0
  have hdet := (Matrix.isUnit_iff_isUnit_det qr.R).mp qr.isUnit_R
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
    calc (1 : Matrix (Fin n) (Fin n) ℝ) = qr.R⁻¹ * qr.R :=
          (Matrix.nonsing_inv_mul qr.R hdet).symm
      _ = 0 := by rw [hR0, Matrix.zero_mul]
  have hdiag := congrFun (congrFun h1 ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩)
    ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  simp at hdiag

theorem n_le_add (qr : CompactQR A L) : n ≤ m + p :=
  qr.orthonormalCols.le_of_fin

theorem mulVec_injective_C (qr : CompactQR A L) :
    Function.Injective (Matrix.stackRows A L).mulVec := by
  have hQ_inj : Function.Injective qr.Q.mulVec := qr.orthonormalCols.mulVec_injective
  have hR_inj : Function.Injective qr.R.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr qr.isUnit_R
  have hcomp : (Matrix.stackRows A L).mulVec = qr.Q.mulVec ∘ qr.R.mulVec := by
    ext x i
    change (Matrix.stackRows A L *ᵥ x) i = (qr.Q *ᵥ (qr.R *ᵥ x)) i
    rw [qr.eq_mul, Q_def, Matrix.mulVec_mulVec]
  rw [hcomp]
  exact hQ_inj.comp hR_inj

theorem pinv_C (qr : CompactQR A L) : (Matrix.stackRows A L).pinv = qr.R⁻¹ * qr.Qᵀ := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  have hC : Matrix.stackRows A L = qr.Q * qr.R := qr.eq_mul
  have hQ : qr.Qᵀ * qr.Q = 1 := Matrix.isOrthonormalCols_iff.mp qr.Q_isOrthonormalCols
  have hdet : IsUnit qr.R.det := (Matrix.isUnit_iff_isUnit_det qr.R).mp qr.isUnit_R
  have hRR : qr.R * qr.R⁻¹ = 1 := Matrix.mul_nonsing_inv qr.R hdet
  have hR'R : qr.R⁻¹ * qr.R = 1 := Matrix.nonsing_inv_mul qr.R hdet
  have h1 : Matrix.stackRows A L * (qr.R⁻¹ * qr.Qᵀ) = qr.Q * qr.Qᵀ := by
    calc Matrix.stackRows A L * (qr.R⁻¹ * qr.Qᵀ)
        = (qr.Q * qr.R) * (qr.R⁻¹ * qr.Qᵀ) := by rw [hC]
      _ = qr.Q * (qr.R * qr.R⁻¹) * qr.Qᵀ := by simp only [Matrix.mul_assoc]
      _ = qr.Q * qr.Qᵀ := by rw [hRR, Matrix.mul_one]
  have h2 : (qr.R⁻¹ * qr.Qᵀ) * Matrix.stackRows A L = 1 := by
    calc (qr.R⁻¹ * qr.Qᵀ) * Matrix.stackRows A L
        = (qr.R⁻¹ * qr.Qᵀ) * (qr.Q * qr.R) := by rw [hC]
      _ = qr.R⁻¹ * (qr.Qᵀ * qr.Q) * qr.R := by simp only [Matrix.mul_assoc]
      _ = qr.R⁻¹ * qr.R := by rw [hQ, Matrix.mul_one]
      _ = 1 := hR'R
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, hC]
    calc (qr.Q * qr.Qᵀ) * (qr.Q * qr.R) = qr.Q * (qr.Qᵀ * qr.Q) * qr.R := by
          simp only [Matrix.mul_assoc]
      _ = qr.Q * qr.R := by rw [hQ, Matrix.mul_one]
  · rw [h2, Matrix.one_mul]
  · rw [h1, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [h2]
    exact Matrix.isHermitian_one

theorem rangeProj_C (qr : CompactQR A L) :
    Matrix.stackRows A L * (Matrix.stackRows A L).pinv = qr.Q * qr.Qᵀ := by
  rw [qr.pinv_C]
  conv_lhs => rw [qr.eq_mul, ← qr.Q_def]
  have hdet : IsUnit qr.R.det := (Matrix.isUnit_iff_isUnit_det qr.R).mp qr.isUnit_R
  calc (qr.Q * qr.R) * (qr.R⁻¹ * qr.Qᵀ)
      = qr.Q * (qr.R * qr.R⁻¹) * qr.Qᵀ := by simp only [Matrix.mul_assoc]
    _ = qr.Q * qr.Qᵀ := by rw [Matrix.mul_nonsing_inv qr.R hdet, Matrix.mul_one]

/-- Spectral norm of `C = stackRows A L` equals `spectralNorm qr.R`. -/
theorem spectralNorm_C (qr : CompactQR A L) :
    Matrix.spectralNorm (Matrix.stackRows A L) = Matrix.spectralNorm qr.R := by
  rw [qr.eq_mul, qr.orthonormalCols.spectralNorm_mul_left]

/-- Spectral norm of `C⁺` equals `spectralNorm qr.R⁻¹`. -/
theorem spectralNorm_pinv_C (qr : CompactQR A L) :
    Matrix.spectralNorm (Matrix.stackRows A L).pinv = Matrix.spectralNorm qr.R⁻¹ := by
  rw [qr.pinv_C, qr.Q_isOrthonormalCols.spectralNorm_mul_transpose_right]

/-- Pseudoinverse Euclidean condition number `κ_2^+(C)` equals `qr.R.pinvL2CondNumber`
(`= κ(R)`). -/
theorem pinvL2CondNumber_C (qr : CompactQR A L) :
    (Matrix.stackRows A L).pinvL2CondNumber = qr.R.pinvL2CondNumber := by
  rw [Matrix.pinvL2CondNumber_eq_spectralNorm_mul, qr.spectralNorm_C, qr.spectralNorm_pinv_C,
    Matrix.pinvL2CondNumber_eq_spectralNorm_mul, Matrix.IsUnit.pinv_eq_inv qr.isUnit_R]

/-- `spectralNorm qr.Q_A ≤ 1` since `Q_A` is the top block of the column-orthonormal `Q`. -/
theorem spectralNorm_QA_le_one (qr : CompactQR A L) :
    Matrix.spectralNorm qr.Q_A ≤ 1 := by
  refine (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_
  have h1 : ‖qr.Q_A.toEuclideanLin x‖ = ‖WithLp.toLp 2 (topBlock (qr.Q *ᵥ x.ofLp))‖ := by
    rw [qr.Q_def, topBlock_stackRows_mulVec]
    rfl
  rw [h1, one_mul]
  exact (norm_topBlock_le _).trans
    (le_of_eq (norm_mulVec_of_isOrthonormalCols qr.Q_isOrthonormalCols _))

/-- `spectralNorm qr.Q_L ≤ 1` since `Q_L` is the bottom block of the column-orthonormal `Q`. -/
theorem spectralNorm_QL_le_one (qr : CompactQR A L) :
    Matrix.spectralNorm qr.Q_L ≤ 1 := by
  refine (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_
  have h1 : ‖qr.Q_L.toEuclideanLin x‖ = ‖WithLp.toLp 2 (botBlock (qr.Q *ᵥ x.ofLp))‖ := by
    rw [qr.Q_def, botBlock_stackRows_mulVec]
    rfl
  rw [h1, one_mul]
  exact (norm_botBlock_le _).trans
    (le_of_eq (norm_mulVec_of_isOrthonormalCols qr.Q_isOrthonormalCols _))

/-- Existence of a compact QR factorization for any regular matrix pair `(A, L)` with
`(Matrix.stackRows A L).rank = n`. -/
theorem exists_of_rank_eq {m p n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) (hrank : (Matrix.stackRows A L).rank = n) :
    Nonempty (CompactQR A L) := by
  have hnm : n ≤ m + p := by
    simpa only [Fintype.card_fin, hrank] using (Matrix.stackRows A L).rank_le_card_height
  obtain ⟨Q₁, R₁, hQ₁, hR₁, _, hC, hR₁_pos⟩ := Matrix.exists_thin_qr_factorization hnm
    (Matrix.stackRows A L)
  have hsplit : Matrix.stackRows (projTopMatrix m p * Q₁) (projBotMatrix m p * Q₁) = Q₁ := by
    ext i j
    have htop_col : (projTopMatrix m p * Q₁).col j = topBlock (Q₁.col j) := by
      rw [← projTopMatrix_mulVec]
      ext r
      rfl
    have hbot_col : (projBotMatrix m p * Q₁).col j = botBlock (Q₁.col j) := by
      rw [← projBotMatrix_mulVec]
      ext r
      rfl
    rw [Matrix.stackRows_apply]
    by_cases hi : i.1 < m
    · simp only [hi, ↓reduceDIte]
      change (projTopMatrix m p * Q₁).col j ⟨i.1, hi⟩ = Q₁.col j i
      rw [htop_col, topBlock_apply]
      exact congrArg (Q₁.col j) (Fin.ext rfl)
    · simp only [hi, ↓reduceDIte]
      change (projBotMatrix m p * Q₁).col j ⟨i.1 - m, by omega⟩ = Q₁.col j i
      rw [hbot_col, botBlock_apply]
      exact congrArg (Q₁.col j) (Fin.ext (by simp; omega))
  have hQ₁_orth : Q₁.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnitaryCols_iff.mp hQ₁)
  have hQ_orth : (Matrix.stackRows (projTopMatrix m p * Q₁)
      (projBotMatrix m p * Q₁)).IsOrthonormalCols := by
    rwa [hsplit]
  refine ⟨⟨projTopMatrix m p * Q₁, projBotMatrix m p * Q₁, R₁, hQ_orth, hR₁, hR₁_pos hrank, ?_⟩⟩
  rwa [hsplit]

end CompactQR

end CompactQRSection

/-! ### 2. CS Decomposition and GSVD -/

section CSAndGSVD

/-- CS decomposition of a stacked column-orthonormal matrix `Q = stackRows Q_A Q_L` (repaired
Theorem 2.1, for full column rank `r = n`). -/
@[ext]
structure CSDecomp {m p n : ℕ} (Q_A : Matrix (Fin m) (Fin n) ℝ)
    (Q_L : Matrix (Fin p) (Fin n) ℝ) where
  /-- Number of leading generalized singular values equal to `(1, 0)`. -/
  q : ℕ
  /-- Number of strictly interior pairs `(c_i, s_i) ∈ (0, 1)^2`. -/
  l : ℕ
  /-- Left orthogonal matrix `P_A ∈ O(m)`. -/
  P_A : Matrix (Fin m) (Fin m) ℝ
  /-- Left orthogonal matrix `P_L ∈ O(p)`. -/
  P_L : Matrix (Fin p) (Fin p) ℝ
  /-- Shared orthogonal matrix `W ∈ O(n)`. -/
  W : Matrix (Fin n) (Fin n) ℝ
  /-- Interior generalized singular value cosines `c_i`. -/
  c : Fin l → ℝ
  /-- Interior generalized singular value sines `s_i`. -/
  s : Fin l → ℝ
  /-- Orthogonality of `P_A`. -/
  P_A_mem : P_A ∈ Matrix.orthogonalGroup (Fin m) ℝ
  /-- Orthogonality of `P_L`. -/
  P_L_mem : P_L ∈ Matrix.orthogonalGroup (Fin p) ℝ
  /-- Orthogonality of `W`. -/
  W_mem : W ∈ Matrix.orthogonalGroup (Fin n) ℝ
  /-- Block dimension compatibility `q + l ≤ n`. -/
  ql_le_n : q + l ≤ n
  /-- Block dimension compatibility `q + l ≤ m`. -/
  ql_le_m : q + l ≤ m
  /-- Block dimension compatibility `n - q ≤ p`. -/
  n_sub_q_le_p : n - q ≤ p
  /-- Strict bounds and Pythagorean identity `c_i^2 + s_i^2 = 1` on interior entries. -/
  cs_bounds : ∀ i : Fin l, 0 < c i ∧ c i < 1 ∧ 0 < s i ∧ s i < 1 ∧ c i ^ 2 + s i ^ 2 = 1
  /-- Decreasing order `c_1 ≥ ... ≥ c_l`. -/
  c_anti : Antitone c
  /-- Increasing order `s_1 ≤ ... ≤ s_l`. -/
  s_mono : Monotone s
  /-- CS factorization `Q_A = P_A * C_A * Wᵀ`. -/
  eq_QA : Q_A = P_A * Matrix.gsvdSigmaB m n q l c * Wᵀ
  /-- CS factorization `Q_L = P_L * S_L * Wᵀ`. -/
  eq_QL : Q_L = P_L * Matrix.gsvdSigmaC p n q l s * Wᵀ

namespace CSDecomp

variable {m p n : ℕ} {Q_A : Matrix (Fin m) (Fin n) ℝ} {Q_L : Matrix (Fin p) (Fin n) ℝ}

/-- Block diagonal factor `C_A = gsvdSigmaB m n q l c`. -/
def C_A (cs : CSDecomp Q_A Q_L) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.gsvdSigmaB m n cs.q cs.l cs.c

/-- Block diagonal factor `S_L = gsvdSigmaC p n q l s`. -/
def S_L (cs : CSDecomp Q_A Q_L) : Matrix (Fin p) (Fin n) ℝ :=
  Matrix.gsvdSigmaC p n cs.q cs.l cs.s

theorem C_A_def (cs : CSDecomp Q_A Q_L) : cs.C_A = Matrix.gsvdSigmaB m n cs.q cs.l cs.c := rfl

theorem S_L_def (cs : CSDecomp Q_A Q_L) : cs.S_L = Matrix.gsvdSigmaC p n cs.q cs.l cs.s := rfl

/-- Gram identity `C_Aᵀ * C_A + S_Lᵀ * S_L = I_n`. -/
theorem C_A_transpose_mul_self_add_S_L (cs : CSDecomp Q_A Q_L) :
    cs.C_Aᵀ * cs.C_A + cs.S_Lᵀ * cs.S_L = 1 :=
  Matrix.gsvdSigmaB_transpose_mul_self_add_sigmaC cs.ql_le_m cs.n_sub_q_le_p
    (fun i ↦ (cs.cs_bounds i).2.2.2.2)

/-- Full antitone sequence `c_1 ≥ ... ≥ c_n` across all `n` GSVD pairs. -/
def fullC (cs : CSDecomp Q_A Q_L) (i : Fin n) : ℝ :=
  if _ : i.1 < cs.q then 1
  else if _ : i.1 < cs.q + cs.l then cs.c ⟨i.1 - cs.q, by omega⟩
  else 0

/-- Full monotone sequence `s_1 ≤ ... ≤ s_n` across all `n` GSVD pairs. -/
def fullS (cs : CSDecomp Q_A Q_L) (i : Fin n) : ℝ :=
  if _ : i.1 < cs.q then 0
  else if _ : i.1 < cs.q + cs.l then cs.s ⟨i.1 - cs.q, by omega⟩
  else 1

theorem fullC_def (cs : CSDecomp Q_A Q_L) (i : Fin n) :
    cs.fullC i =
      if _ : i.1 < cs.q then 1
      else if _ : i.1 < cs.q + cs.l then cs.c ⟨i.1 - cs.q, by omega⟩
      else 0 := rfl

theorem fullS_def (cs : CSDecomp Q_A Q_L) (i : Fin n) :
    cs.fullS i =
      if _ : i.1 < cs.q then 0
      else if _ : i.1 < cs.q + cs.l then cs.s ⟨i.1 - cs.q, by omega⟩
      else 1 := rfl

theorem fullC_nonneg (cs : CSDecomp Q_A Q_L) (i : Fin n) : 0 ≤ cs.fullC i := by
  dsimp [fullC]
  split_ifs
  · exact zero_le_one
  · exact (cs.cs_bounds _).1.le
  · exact le_rfl

theorem fullC_antitone (cs : CSDecomp Q_A Q_L) : Antitone cs.fullC := by
  intro a b hab
  have hab' : a.1 ≤ b.1 := Fin.le_def.mp hab
  dsimp [fullC]
  split_ifs <;> first
    | exact le_rfl
    | omega
    | exact zero_le_one
    | exact (cs.cs_bounds _).2.1.le
    | exact (cs.cs_bounds _).1.le
    | exact cs.c_anti (Fin.mk_le_mk.mpr (by omega))

theorem fullC_sq_add_fullS_sq (cs : CSDecomp Q_A Q_L) (i : Fin n) :
    cs.fullC i ^ 2 + cs.fullS i ^ 2 = 1 := by
  dsimp [fullC, fullS]
  split_ifs
  · norm_num
  · exact (cs.cs_bounds _).2.2.2.2
  · norm_num

/-- Every `cs.fullC i` equals the `i`-th singular value `Q_A.singularValue i`. -/
theorem fullC_eq_singularValue (cs : CSDecomp Q_A Q_L) (i : Fin n) :
    cs.fullC i = Q_A.singularValue i := by
  have hPA : cs.P_A.IsOrthonormalCols :=
    Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp cs.P_A_mem)
  have hW : cs.W.IsOrthonormalCols :=
    Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp cs.W_mem)
  have hQA : Q_A = cs.P_A * cs.C_A * cs.Wᵀ := cs.eq_QA
  have hsv : Q_A.singularValue i = cs.C_A.singularValue i := by
    conv_lhs => rw [hQA]
    rw [hW.singularValue_mul_transpose_right, hPA.singularValue_mul_left]
  rw [hsv]
  have hql_min : cs.q + cs.l ≤ min m n := le_min cs.ql_le_m cs.ql_le_n
  let r := min m n
  let D : Matrix.CompactSVD m n r :=
    { U := Matrix.of fun a (b : Fin r) ↦ if a.1 = b.1 then 1 else 0
      s := fun b : Fin r ↦ cs.fullC ⟨b.1, lt_of_lt_of_le b.2 (min_le_right m n)⟩
      V := Matrix.of fun a (b : Fin r) ↦ if a.1 = b.1 then 1 else 0 }
  have hDU : D.U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, D, Matrix.transpose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single ⟨a.1, lt_of_lt_of_le a.2 (min_le_left m n)⟩]
      · simp
      · intro k _ hk; have hne : k.1 ≠ a.1 := fun h ↦ hk (Fin.ext h); simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hab, ↓reduceIte, D, Matrix.transpose_apply, Matrix.of_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hka : k.1 = a.1
      · have hkb : k.1 ≠ b.1 := fun h ↦ hab (Fin.ext (hka.symm.trans h))
        simp [hkb]
      · simp [hka]
  have hDV : D.V.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, D, Matrix.transpose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single ⟨a.1, lt_of_lt_of_le a.2 (min_le_right m n)⟩]
      · simp
      · intro k _ hk; have hne : k.1 ≠ a.1 := fun h ↦ hk (Fin.ext h); simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hab, ↓reduceIte, D, Matrix.transpose_apply, Matrix.of_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hka : k.1 = a.1
      · have hkb : k.1 ≠ b.1 := fun h ↦ hab (Fin.ext (hka.symm.trans h))
        simp [hkb]
      · simp [hka]
  have hDeval : cs.C_A = D.eval := by
    symm
    ext a b
    rw [Matrix.CompactSVD.eval_apply, cs.C_A_def, Matrix.gsvdSigmaB_apply]
    change (∑ k : Fin r, (if a.1 = k.1 then (1 : ℝ) else 0) * D.s k *
      (if b.1 = k.1 then 1 else 0)) = _
    by_cases hab : a.1 = b.1
    · by_cases ha_r : a.1 < r
      · rw [Finset.sum_eq_single ⟨a.1, ha_r⟩]
        · dsimp [D, fullC]
          by_cases hq : b.1 < cs.q
          · simp [hab, hq]
          · by_cases hl : b.1 < cs.q + cs.l
            · have hal : cs.q ≤ a.1 ∧ a.1 = b.1 ∧ a.1 < cs.q + cs.l :=
                ⟨by omega, hab, by omega⟩
              simp [hq, hl, hal]
            · have haq : ¬ a.1 < cs.q := by omega
              have hal : ¬ a.1 < cs.q + cs.l := by omega
              simp [haq, hal]
        · intro k _ hk
          have hne : a.1 ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hzero_sum : ∑ k : Fin r, (if a.1 = k.1 then (1 : ℝ) else 0) *
            D.s k * (if b.1 = k.1 then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hne : a.1 ≠ k.1 := fun h ↦ ha_r (h ▸ k.2)
          simp [hne]
        rw [hzero_sum]
        have h1 : ¬ (a.1 = b.1 ∧ a.1 < cs.q) := fun hh ↦ ha_r (lt_of_lt_of_le hh.2 (by omega))
        have h2 : ¬ (cs.q ≤ a.1 ∧ a.1 = b.1 ∧ a.1 < cs.q + cs.l) := fun hh ↦
          ha_r (lt_of_lt_of_le hh.2.2 hql_min)
        simp [h1, h2]
    · have hzero_sum : ∑ k : Fin r, (if a.1 = k.1 then (1 : ℝ) else 0) *
          D.s k * (if b.1 = k.1 then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hak : a.1 = k.1
        · have hbk : b.1 ≠ k.1 := fun h ↦ hab (hak.trans h.symm)
          simp [hbk]
        · simp [hak]
      rw [hzero_sum]
      simp [hab]
  have hD_ord : D.IsOrderedThinSVD cs.C_A :=
    ⟨⟨hDU, hDV, fun k ↦ cs.fullC_nonneg _, hDeval⟩,
      fun a b hab ↦ cs.fullC_antitone (Fin.mk_le_mk.mpr (Fin.le_def.mp hab))⟩
  by_cases hi : i.1 < r
  · have hsing := hD_ord.singularValues_eq ⟨i.1, hi⟩
    rw [Matrix.singularValue_def, ← hsing]
  · have hrank_le : cs.C_A.rank ≤ i.1 := by
      have h1 : cs.C_A.rank ≤ min m n := le_min
        (by simpa using cs.C_A.rank_le_card_height)
        (by simpa using cs.C_A.rank_le_card_width)
      omega
    rw [Matrix.singularValue_eq_zero_of_rank_le hrank_le]
    dsimp [fullC]
    have hq_ge : cs.q + cs.l ≤ i.1 := le_trans hql_min (not_lt.mp hi)
    have hnq : ¬ i.1 < cs.q := by omega
    have hnql : ¬ i.1 < cs.q + cs.l := by omega
    simp [hnq, hnql]

/-- Right singular eigenvector relation `(Q_Aᵀ * Q_A).toEuclideanLin (W.col i) = c_i^2 • W.col i`
for every `i : Fin n`. -/
theorem transpose_mul_self_col_W (cs : CSDecomp Q_A Q_L) (i : Fin n) :
    (Q_Aᵀ * Q_A).toEuclideanLin (WithLp.toLp 2 (cs.W.col i)) =
      (Q_A.singularValue i ^ 2) • (WithLp.toLp 2 (cs.W.col i) : EuclideanSpace ℝ (Fin n)) := by
  rw [← cs.fullC_eq_singularValue i]
  have hPA : cs.P_Aᵀ * cs.P_A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp cs.P_A_mem
  have hW : cs.Wᵀ * cs.W = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp cs.W_mem
  have hCA_gram : cs.C_Aᵀ * cs.C_A = Matrix.diagonal fun j : Fin n ↦ cs.fullC j ^ 2 := by
    rw [cs.C_A_def, Matrix.gsvdSigmaB_transpose_mul_self cs.ql_le_m]
    ext a b
    rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, fullC]
      split_ifs <;> norm_num
    · simp [hab]
  have hQA : Q_A = cs.P_A * cs.C_A * cs.Wᵀ := cs.eq_QA
  have hgram : Q_Aᵀ * Q_A = cs.W * Matrix.diagonal (fun j : Fin n ↦ cs.fullC j ^ 2) * cs.Wᵀ := by
    conv_lhs => rw [hQA]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc cs.W * (cs.C_Aᵀ * cs.P_Aᵀ) * (cs.P_A * cs.C_A * cs.Wᵀ)
        = cs.W * cs.C_Aᵀ * (cs.P_Aᵀ * cs.P_A) * cs.C_A * cs.Wᵀ := by
          simp only [Matrix.mul_assoc]
      _ = cs.W * (cs.C_Aᵀ * cs.C_A) * cs.Wᵀ := by
          rw [hPA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = cs.W * Matrix.diagonal (fun j : Fin n ↦ cs.fullC j ^ 2) * cs.Wᵀ := by rw [hCA_gram]
  have hWcol : cs.Wᵀ *ᵥ cs.W.col i = Pi.single i (1 : ℝ) := by
    ext k
    have hki := congrFun (congrFun hW k) i
    simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.col_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using hki
  have hmul : (Q_Aᵀ * Q_A) *ᵥ cs.W.col i = (cs.fullC i ^ 2) • cs.W.col i := by
    rw [hgram, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hWcol]
    have hdiag : Matrix.diagonal (fun j : Fin n ↦ cs.fullC j ^ 2) *ᵥ Pi.single i (1 : ℝ) =
        (cs.fullC i ^ 2) • Pi.single i 1 := by
      ext k
      rw [Matrix.mulVec_diagonal]
      by_cases hki : k = i
      · subst hki; simp
      · simp [Pi.single_eq_of_ne hki]
    rw [hdiag, Matrix.mulVec_smul, Matrix.mulVec_single]
    ext k
    simp [Matrix.col_apply]
  ext k
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul] using congrFun hmul k

/-- Repaired Theorem 2.1: CS decomposition for any column-orthonormal stacked
matrix `Q = stackRows Q_A Q_L` (full rank `r = n`). -/
theorem exists_of_isOrthonormalCols (Q_A : Matrix (Fin m) (Fin n) ℝ)
    (Q_L : Matrix (Fin p) (Fin n) ℝ) (hQ : (Matrix.stackRows Q_A Q_L).IsOrthonormalCols) :
    Nonempty (CSDecomp Q_A Q_L) := by
  let k := (Matrix.stackRows Q_A Q_Lᵀᵀ).rank
  have hk_eq : k = n := by
    dsimp [k]
    rw [Matrix.transpose_transpose]
    exact hQ.rank_eq
  obtain ⟨hk_le_n, q, l, c, s, P_A, P_L, W₀, Q₀, R, _, hPA, hPL, _, hQ₀,
    hql_k, hql_m, hk_q_p, _, _, hcs_bounds, hc_anti, hs_mono, hB, hC⟩ :=
    Matrix.exists_paigeSaundersGSVD Q_A Q_Lᵀ
  change k ≤ n at hk_le_n
  change q + l ≤ k at hql_k
  change k - q ≤ p at hk_q_p
  let e : Fin n ≃ Fin k := finCongr hk_eq.symm
  let M₀ : Matrix (Fin k) (Fin k) ℝ := W₀ᵀ * R
  let M : Matrix (Fin n) (Fin n) ℝ := M₀.submatrix e e
  have hpad : Matrix.padRightZero hk_le_n M₀ = M.submatrix e.symm id := by
    ext i j
    have hj_lt : j.1 < k := by omega
    have hlhs : Matrix.padRightZero hk_le_n M₀ i j = M₀ i ⟨j.1, hj_lt⟩ := by
      simp only [Matrix.padRightZero_apply, hj_lt, ↓reduceDIte]
    have hrhs : M.submatrix e.symm id i j = M₀ i ⟨j.1, hj_lt⟩ := by
      simp only [M, Matrix.submatrix_apply, id_eq]
      rw [Equiv.apply_symm_apply]
      exact congrArg (M₀ i) (Fin.ext rfl)
    exact hlhs.trans hrhs.symm
  have hB' : P_Aᵀ * Q_A * Q₀ = Matrix.gsvdSigmaB m n q l c * M := by
    rw [hB, hpad]
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    refine Fintype.sum_equiv e.symm _ _ fun a ↦ ?_
    have ha : (e.symm a : ℕ) = a.1 := rfl
    have hL : Matrix.gsvdSigmaB m k q l c i a = Matrix.gsvdSigmaB m n q l c i (e.symm a) := by
      rw [Matrix.gsvdSigmaB_apply, Matrix.gsvdSigmaB_apply]
      split_ifs <;> first | rfl | omega
    rw [hL]
  have hC' : P_Lᵀ * Q_L * Q₀ = Matrix.gsvdSigmaC p n q l s * M := by
    have hC'' : P_Lᵀ * Q_L * Q₀ =
        Matrix.gsvdSigmaC p k q l s * Matrix.padRightZero hk_le_n M₀ := by
      conv_lhs => rw [← Matrix.transpose_transpose Q_L]
      exact hC
    rw [hC'', hpad]
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    refine Fintype.sum_equiv e.symm _ _ fun a ↦ ?_
    have ha : (e.symm a : ℕ) = a.1 := rfl
    have hk_n : k = n := hk_eq
    have hL : Matrix.gsvdSigmaC p k q l s i a = Matrix.gsvdSigmaC p n q l s i (e.symm a) := by
      rw [Matrix.gsvdSigmaC_apply, Matrix.gsvdSigmaC_apply]
      split_ifs <;> first
        | rfl
        | omega
    rw [hL]
  have hQgram : Q_Aᵀ * Q_A + Q_Lᵀ * Q_L = 1 := by
    rw [← Matrix.transpose_stackRows_mul_stackRows]
    exact Matrix.isOrthonormalCols_iff.mp hQ
  have hPA_t : P_A * P_Aᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hPA
  have hPL_t : P_L * P_Lᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hPL
  have hQ₀_t : Q₀ * Q₀ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ₀
  have hQ₀_t' : Q₀ᵀ * Q₀ = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ₀
  have hCA_SL : (Matrix.gsvdSigmaB m n q l c)ᵀ * Matrix.gsvdSigmaB m n q l c +
      (Matrix.gsvdSigmaC p n q l s)ᵀ * Matrix.gsvdSigmaC p n q l s = 1 :=
    Matrix.gsvdSigmaB_transpose_mul_self_add_sigmaC hql_m (hk_eq ▸ hk_q_p)
      (fun i ↦ (hcs_bounds i).2.2.2.2)
  have hM_gram : Mᵀ * M = 1 := by
    have hB_sq : (P_Aᵀ * Q_A * Q₀)ᵀ * (P_Aᵀ * Q_A * Q₀) =
        Mᵀ * ((Matrix.gsvdSigmaB m n q l c)ᵀ * Matrix.gsvdSigmaB m n q l c) * M := by
      rw [hB', Matrix.transpose_mul, Matrix.mul_assoc]
      simp only [Matrix.mul_assoc]
    have hC_sq : (P_Lᵀ * Q_L * Q₀)ᵀ * (P_Lᵀ * Q_L * Q₀) =
        Mᵀ * ((Matrix.gsvdSigmaC p n q l s)ᵀ * Matrix.gsvdSigmaC p n q l s) * M := by
      rw [hC', Matrix.transpose_mul, Matrix.mul_assoc]
      simp only [Matrix.mul_assoc]
    have hlhs : (P_Aᵀ * Q_A * Q₀)ᵀ * (P_Aᵀ * Q_A * Q₀) +
        (P_Lᵀ * Q_L * Q₀)ᵀ * (P_Lᵀ * Q_L * Q₀) = 1 := by
      have h1 : (P_Aᵀ * Q_A * Q₀)ᵀ * (P_Aᵀ * Q_A * Q₀) = Q₀ᵀ * (Q_Aᵀ * Q_A) * Q₀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc P_A P_Aᵀ, hPA_t, Matrix.one_mul]
      have h2 : (P_Lᵀ * Q_L * Q₀)ᵀ * (P_Lᵀ * Q_L * Q₀) = Q₀ᵀ * (Q_Lᵀ * Q_L) * Q₀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc P_L P_Lᵀ, hPL_t, Matrix.one_mul]
      rw [h1, h2]
      calc Q₀ᵀ * (Q_Aᵀ * Q_A) * Q₀ + Q₀ᵀ * (Q_Lᵀ * Q_L) * Q₀
          = Q₀ᵀ * (Q_Aᵀ * Q_A + Q_Lᵀ * Q_L) * Q₀ := by
            rw [Matrix.mul_add, Matrix.add_mul]
        _ = Q₀ᵀ * 1 * Q₀ := by rw [hQgram]
        _ = 1 := by rw [Matrix.mul_one, hQ₀_t']
    have hrhs : Mᵀ * ((Matrix.gsvdSigmaB m n q l c)ᵀ * Matrix.gsvdSigmaB m n q l c) * M +
        Mᵀ * ((Matrix.gsvdSigmaC p n q l s)ᵀ * Matrix.gsvdSigmaC p n q l s) * M = Mᵀ * M := by
      calc Mᵀ * ((Matrix.gsvdSigmaB m n q l c)ᵀ * Matrix.gsvdSigmaB m n q l c) * M +
              Mᵀ * ((Matrix.gsvdSigmaC p n q l s)ᵀ * Matrix.gsvdSigmaC p n q l s) * M
          = Mᵀ * ((Matrix.gsvdSigmaB m n q l c)ᵀ * Matrix.gsvdSigmaB m n q l c +
              (Matrix.gsvdSigmaC p n q l s)ᵀ * Matrix.gsvdSigmaC p n q l s) * M := by
            rw [Matrix.mul_add, Matrix.add_mul]
        _ = Mᵀ * 1 * M := by rw [hCA_SL]
        _ = Mᵀ * M := by rw [Matrix.mul_one]
    rw [← hlhs, hB_sq, hC_sq, hrhs]
  have hM_mem : M ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr hM_gram
  let W : Matrix (Fin n) (Fin n) ℝ := Q₀ * Mᵀ
  have hW_mem : W ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    Submonoid.mul_mem _ hQ₀ ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr
      ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hM_mem))
  have hWT : Wᵀ = M * Q₀ᵀ := by
    simp only [W, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine ⟨⟨q, l, P_A, P_L, W, c, s, hPA, hPL, hW_mem, hk_eq ▸ hql_k, hql_m, hk_eq ▸ hk_q_p,
    hcs_bounds, hc_anti, hs_mono, ?_, ?_⟩⟩
  · rw [hWT]
    calc Q_A = (P_A * P_Aᵀ) * Q_A * (Q₀ * Q₀ᵀ) := by
          rw [hPA_t, hQ₀_t, Matrix.one_mul, Matrix.mul_one]
      _ = P_A * (P_Aᵀ * Q_A * Q₀) * Q₀ᵀ := by simp only [Matrix.mul_assoc]
      _ = P_A * (Matrix.gsvdSigmaB m n q l c * M) * Q₀ᵀ := by rw [hB']
      _ = P_A * Matrix.gsvdSigmaB m n q l c * (M * Q₀ᵀ) := by simp only [Matrix.mul_assoc]
  · rw [hWT]
    calc Q_L = (P_L * P_Lᵀ) * Q_L * (Q₀ * Q₀ᵀ) := by
          rw [hPL_t, hQ₀_t, Matrix.one_mul, Matrix.mul_one]
      _ = P_L * (P_Lᵀ * Q_L * Q₀) * Q₀ᵀ := by simp only [Matrix.mul_assoc]
      _ = P_L * (Matrix.gsvdSigmaC p n q l s * M) * Q₀ᵀ := by rw [hC']
      _ = P_L * Matrix.gsvdSigmaC p n q l s * (M * Q₀ᵀ) := by simp only [Matrix.mul_assoc]

/-- Repaired GSVD factorization `\label{2.2}`: for a regular pair `{A, L}` with `qr : CompactQR A L`
and `cs : CSDecomp qr.Q_A qr.Q_L`, setting `X := qr.R⁻¹ * cs.W` gives `IsUnit X`,
`A = P_A * C_A * X⁻¹`, `L = P_L * S_L * X⁻¹`, and `Xᵀ * (Aᵀ * A + Lᵀ * L) * X = 1`. -/
theorem gsvd_eq {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
    (qr : CompactQR A L) (cs : CSDecomp qr.Q_A qr.Q_L) :
    let X : Matrix (Fin n) (Fin n) ℝ := qr.R⁻¹ * cs.W
    IsUnit X ∧
      A = cs.P_A * cs.C_A * X⁻¹ ∧
      L = cs.P_L * cs.S_L * X⁻¹ ∧
      Xᵀ * (Aᵀ * A + Lᵀ * L) * X = 1 := by
  intro X
  have hR_det : IsUnit qr.R.det := (Matrix.isUnit_iff_isUnit_det qr.R).mp qr.isUnit_R
  have hR_inv : IsUnit qr.R⁻¹ := ⟨⟨qr.R⁻¹, qr.R, Matrix.nonsing_inv_mul qr.R hR_det,
    Matrix.mul_nonsing_inv qr.R hR_det⟩, rfl⟩
  have hW_t : cs.Wᵀ * cs.W = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp cs.W_mem
  have hW_t' : cs.W * cs.Wᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp cs.W_mem
  have hW_unit : IsUnit cs.W := ⟨⟨cs.W, cs.Wᵀ, hW_t', hW_t⟩, rfl⟩
  have hX_unit : IsUnit X := hR_inv.mul hW_unit
  have hX_inv : X⁻¹ = cs.Wᵀ * qr.R := by
    refine Matrix.inv_eq_right_inv ?_
    calc X * (cs.Wᵀ * qr.R) = qr.R⁻¹ * (cs.W * cs.Wᵀ) * qr.R := by
          dsimp [X]; simp only [Matrix.mul_assoc]
      _ = qr.R⁻¹ * qr.R := by rw [hW_t', Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul qr.R hR_det
  refine ⟨hX_unit, ?_, ?_, ?_⟩
  · conv_lhs => rw [qr.eq_A, cs.eq_QA, ← cs.C_A_def]
    rw [hX_inv]
    simp only [Matrix.mul_assoc]
  · conv_lhs => rw [qr.eq_L, cs.eq_QL, ← cs.S_L_def]
    rw [hX_inv]
    simp only [Matrix.mul_assoc]
  · have hsum : Aᵀ * A + Lᵀ * L = qr.Rᵀ * qr.R := by
      rw [← Matrix.transpose_stackRows_mul_stackRows, qr.eq_mul, Matrix.transpose_mul,
        Matrix.mul_assoc qr.Rᵀ _ (Matrix.stackRows qr.Q_A qr.Q_L * qr.R),
        ← Matrix.mul_assoc (Matrix.stackRows qr.Q_A qr.Q_L)ᵀ,
        Matrix.isOrthonormalCols_iff.mp qr.orthonormalCols, Matrix.one_mul]
    rw [hsum]
    dsimp [X]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    have hRRt : (qr.R⁻¹)ᵀ * qr.Rᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv qr.R hR_det, Matrix.transpose_one]
    calc cs.Wᵀ * ((qr.R⁻¹)ᵀ * (qr.Rᵀ * (qr.R * (qr.R⁻¹ * cs.W))))
        = cs.Wᵀ * (((qr.R⁻¹)ᵀ * qr.Rᵀ) * (qr.R * qr.R⁻¹) * cs.W) := by
          simp only [Matrix.mul_assoc]
      _ = cs.Wᵀ * cs.W := by
          rw [hRRt, Matrix.mul_nonsing_inv qr.R hR_det, Matrix.one_mul, Matrix.one_mul]
      _ = 1 := hW_t

/-- Vector normalization `\label{normal}`: every column `x_i = (qr.R⁻¹ * cs.W).col i` satisfies
`x_i ⬝ᵥ ((Aᵀ * A + Lᵀ * L) *ᵥ x_i) = 1`. -/
theorem col_X_normal {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin p) (Fin n) ℝ}
    (qr : CompactQR A L) (cs : CSDecomp qr.Q_A qr.Q_L) (i : Fin n) :
    let X := qr.R⁻¹ * cs.W
    dotProduct (X.col i) ((Aᵀ * A + Lᵀ * L) *ᵥ X.col i) = 1 := by
  intro X
  have hgram : Xᵀ * ((Aᵀ * A + Lᵀ * L) * X) = 1 := by
    simpa only [Matrix.mul_assoc] using (gsvd_eq qr cs).2.2.2
  have hent := congrFun (congrFun hgram i) i
  rw [Matrix.one_apply_eq] at hent
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply, Matrix.mulVec,
    dotProduct] using hent

end CSDecomp

end CSAndGSVD

end Papers.arxiv_2303_06943
