module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharat Kumar, Deepmala, A. K. Das, "New
   Relaxation Modulus Based Iterative Method for Large and Sparse Implicit Complementarity
   Problem", arXiv:2306.03563, https://arxiv.org/abs/2306.03563. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03563.PMatrixConvergence

/-!
# `H_+`-Matrix Convergence Analysis (Theorems 4.2, 4.3, and 4.4)

This module formalizes the `H_+`-matrix convergence criteria in Section 4 of `arXiv:2306.03563`:

1. **Theorem 4.2 (`\label{thm2}`, `main.tex:382–443`)**: convergence and uniqueness for general
   `H`-splittings of `H_+`-matrices (`tendsto_nrmIterSeq_of_isHPlusMatrix_of_isHSplitting`).
2. **Theorem 4.3 (`\label{thm3}`, `main.tex:445–526`)**: parameter-range convergence and
   uniqueness for the `NRMAOR` scheme (`tendsto_nrmaorIterSeq_of_isHPlusMatrix`).
3. **Theorem 4.4 (`main.tex:527–630`)**: convergence and uniqueness via strictly row diagonally
   dominant scaling (`tendsto_nrmIterSeq_of_isHPlusMatrix_of_sdd_scaling`).

## Main declarations

- `tendsto_nrmIterSeq_of_isHPlusMatrix_of_isHSplitting`
- `tendsto_nrmaorIterSeq_of_isHPlusMatrix`
- `tendsto_nrmIterSeq_of_isHPlusMatrix_of_sdd_scaling`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.03563`), Section 4:
- Theorem 4.2, `\label{thm2}` (`main.tex:382–443`):
  `tendsto_nrmIterSeq_of_isHPlusMatrix_of_isHSplitting`.
- Theorem 4.3, `\label{thm3}` (`main.tex:445–526`): `tendsto_nrmaorIterSeq_of_isHPlusMatrix`.
- Theorem 4.4 (`main.tex:527–630`): `tendsto_nrmIterSeq_of_isHPlusMatrix_of_sdd_scaling`.
-/

@[expose] public section

namespace Papers.arxiv_2306_03563

open Filter Matrix
open scoped Topology NNReal ENNReal Matrix.Norms.Operator Pointwise

/-! ### `H_+`-matrix convergence criteria (Theorems 4.2, 4.3, and 4.4) -/

section HPlusConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private lemma diagonal_isEntrywiseNonneg {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (diagonal d).IsEntrywiseNonneg := by
  rw [isEntrywiseNonneg_iff]; intro i j
  by_cases hij : i = j
  · subst hij; simp [hd i]
  · simp [hij]

omit [DecidableEq ι] in
private lemma mul_isEntrywiseNonneg {X Y : Matrix ι ι ℝ} (hX : X.IsEntrywiseNonneg)
    (hY : Y.IsEntrywiseNonneg) : (X * Y).IsEntrywiseNonneg := by
  rw [isEntrywiseNonneg_iff]; intro i j
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hX i k) (hY k j)

omit [Fintype ι] [DecidableEq ι] in
private lemma add_isEntrywiseNonneg {X Y : Matrix ι ι ℝ} (hX : X.IsEntrywiseNonneg)
    (hY : Y.IsEntrywiseNonneg) : (X + Y).IsEntrywiseNonneg :=
  fun i j ↦ add_nonneg (hX i j) (hY i j)

omit [Fintype ι] [DecidableEq ι] in
private lemma nsmul_isEntrywiseNonneg (k : ℕ) {X : Matrix ι ι ℝ} (hX : X.IsEntrywiseNonneg) :
    (k • X).IsEntrywiseNonneg :=
  fun i j ↦ nsmul_nonneg (hX i j) k

private lemma gainMatrix_isEntrywiseNonneg (A : Matrix ι ι ℝ) {ω₂ : ι → ℝ}
    (hω₂ : ∀ i, 0 ≤ ω₂ i) {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.IsEntrywiseNonneg) :
    (A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂).IsEntrywiseNonneg :=
  mul_isEntrywiseNonneg
    (mul_isEntrywiseNonneg
      (mul_isEntrywiseNonneg A.entrywiseAbs_isEntrywiseNonneg hΨ)
      A⁻¹.entrywiseAbs_isEntrywiseNonneg)
    (diagonal_isEntrywiseNonneg hω₂)

private lemma isNonsingularMMatrix_mul_diagonal {M : Matrix ι ι ℝ} (hM : M.IsNonsingularMMatrix)
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) : (M * diagonal d).IsNonsingularMMatrix := by
  rw [isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
  refine ⟨?_, hM.isPMatrix.mul_diagonal hd⟩
  rw [isZMatrix_iff]; intro i j hij
  simp only [mul_diagonal]
  exact mul_nonpos_of_nonpos_of_nonneg (hM.isZMatrix.offDiag_nonpos hij) (hd j).le

private lemma isNonsingularMMatrix_diagonal_mul {M : Matrix ι ι ℝ} (hM : M.IsNonsingularMMatrix)
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) : (diagonal d * M).IsNonsingularMMatrix := by
  rw [isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
  refine ⟨?_, hM.isPMatrix.diagonal_mul hd⟩
  rw [isZMatrix_iff]; intro i j hij
  simp only [diagonal_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (hd i).le (hM.isZMatrix.offDiag_nonpos hij)

private lemma isNonsingularMMatrix_smul {M : Matrix ι ι ℝ} (hM : M.IsNonsingularMMatrix)
    {c : ℝ} (hc : 0 < c) : (c • M).IsNonsingularMMatrix := by
  have hdiag : c • M = diagonal (fun _ ↦ c) * M := by ext i j; simp
  rw [hdiag]
  exact isNonsingularMMatrix_diagonal_mul hM fun _ ↦ hc

omit [DecidableEq ι] in
private lemma perronRoot_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (A : Matrix ι ι ℝ) :
    perronRoot (c • A) = c * perronRoot A := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  have hmap : (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := by
    ext i j; simp
  rw [perronRoot_eq_gelfandRadius, perronRoot_eq_gelfandRadius, hmap, gelfandRadius_smul,
    Complex.norm_real, Real.norm_of_nonneg hc]

private lemma perronRoot_conj {A U : Matrix ι ι ℝ} (hU : IsUnit U) :
    perronRoot (U⁻¹ * A * U) = perronRoot A := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  have hdet : IsUnit U.det := (U.isUnit_iff_isUnit_det).mp hU
  let UC : Matrix ι ι ℂ := U.map Complex.ofReal
  let UCinv : Matrix ι ι ℂ := U⁻¹.map Complex.ofReal
  have hUC_mul : UC * UCinv = 1 := by
    ext i j
    have h0 := congrFun (congrFun (Matrix.mul_nonsing_inv U hdet) i) j
    by_cases hij : i = j
    · subst hij
      simp only [UC, UCinv, Matrix.mul_apply, Matrix.map_apply, ← Complex.ofReal_mul,
        ← Complex.ofReal_sum, Matrix.one_apply_eq] at h0 ⊢
      exact_mod_cast h0
    · simp only [UC, UCinv, Matrix.mul_apply, Matrix.map_apply, ← Complex.ofReal_mul,
        ← Complex.ofReal_sum, Matrix.one_apply_ne hij] at h0 ⊢
      exact_mod_cast h0
  have hUCinv_mul : UCinv * UC = 1 := by
    ext i j
    have h0 := congrFun (congrFun (Matrix.nonsing_inv_mul U hdet) i) j
    by_cases hij : i = j
    · subst hij
      simp only [UC, UCinv, Matrix.mul_apply, Matrix.map_apply, ← Complex.ofReal_mul,
        ← Complex.ofReal_sum, Matrix.one_apply_eq] at h0 ⊢
      exact_mod_cast h0
    · simp only [UC, UCinv, Matrix.mul_apply, Matrix.map_apply, ← Complex.ofReal_mul,
        ← Complex.ofReal_sum, Matrix.one_apply_ne hij] at h0 ⊢
      exact_mod_cast h0
  have hmap : (U⁻¹ * A * U).map Complex.ofReal = UCinv * A.map Complex.ofReal * UC := by
    ext i j
    simp [UC, UCinv, Matrix.mul_apply, Finset.sum_mul]
  let AC : Matrix ι ι ℂ := A.map Complex.ofReal
  have hpow : ∀ n : ℕ, (UCinv * AC * UC) ^ n = UCinv * AC ^ n * UC := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, Matrix.mul_one, hUCinv_mul]
    | succ n ih =>
      calc
        (UCinv * AC * UC) ^ (n + 1)
            = (UCinv * AC * UC) ^ n * (UCinv * AC * UC) := pow_succ _ n
        _ = (UCinv * AC ^ n * UC) * (UCinv * AC * UC) := by rw [ih]
        _ = UCinv * (AC ^ n * (UC * UCinv) * AC) * UC := by simp only [Matrix.mul_assoc]
        _ = UCinv * (AC ^ n * AC) * UC := by rw [hUC_mul, Matrix.mul_one]
        _ = UCinv * AC ^ (n + 1) * UC := by rw [← pow_succ]
  have hpow_inv : ∀ n : ℕ, AC ^ n = UC * (UCinv * AC * UC) ^ n * UCinv := by
    intro n
    rw [hpow n]
    calc
      AC ^ n = (UC * UCinv) * AC ^ n * (UC * UCinv) := by
        rw [hUC_mul, Matrix.one_mul, Matrix.mul_one]
      _ = UC * (UCinv * AC ^ n * UC) * UCinv := by simp only [Matrix.mul_assoc]
  rw [perronRoot_eq_gelfandRadius, perronRoot_eq_gelfandRadius, hmap]
  change gelfandRadius (UCinv * AC * UC) = gelfandRadius AC
  refine le_antisymm
    (gelfandRadius_le_of_norm_pow_le (‖UCinv‖ * ‖UC‖) fun n ↦ ?_)
    (gelfandRadius_le_of_norm_pow_le (‖UC‖ * ‖UCinv‖) fun n ↦ ?_)
  · rw [hpow n]
    calc
      ‖UCinv * AC ^ n * UC‖ ≤ ‖UCinv * AC ^ n‖ * ‖UC‖ := norm_mul_le _ _
      _ ≤ (‖UCinv‖ * ‖AC ^ n‖) * ‖UC‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = (‖UCinv‖ * ‖UC‖) * ‖AC ^ n‖ := by ring
  · rw [hpow_inv n]
    calc
      ‖UC * (UCinv * AC * UC) ^ n * UCinv‖
          ≤ ‖UC * (UCinv * AC * UC) ^ n‖ * ‖UCinv‖ := norm_mul_le _ _
      _ ≤ (‖UC‖ * ‖(UCinv * AC * UC) ^ n‖) * ‖UCinv‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = (‖UC‖ * ‖UCinv‖) * ‖(UCinv * AC * UC) ^ n‖ := by ring

private lemma inv_mulVec_pos_of_isNonsingularMMatrix {M : Matrix ι ι ℝ}
    (hM : M.IsNonsingularMMatrix) {w : ι → ℝ} (hw : ∀ i, 0 < w i) (i : ι) :
    0 < (M⁻¹ *ᵥ w) i := by
  obtain ⟨_, hu, hinv⟩ := isNonsingularMMatrix_iff_isZMatrix_and_inv_nonneg.mp hM
  have hdet : IsUnit M.det := (M.isUnit_iff_isUnit_det).mp hu
  have hinv_det : M⁻¹.det ≠ 0 := by
    intro h0
    have hmul : (M * M⁻¹).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
    rw [Matrix.mul_nonsing_inv M hdet, Matrix.det_one] at hmul
    exact one_ne_zero hmul
  have hrow : ∃ j, M⁻¹ i j ≠ 0 := by
    by_contra hall; push Not at hall
    exact hinv_det (Matrix.det_eq_zero_of_row_eq_zero i hall)
  obtain ⟨j, hj⟩ := hrow
  simp only [mulVec, dotProduct]
  refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (hinv i k) (hw k).le)
    ⟨j, Finset.mem_univ j, mul_pos (lt_of_le_of_ne (hinv i j) hj.symm) (hw j)⟩

private lemma isUnit_and_perronRoot_lt_one_of_comparison_sub {A M N : Matrix ι ι ℝ}
    {φ ω₁ ω₂ : ι → ℝ} (hω₂ : ∀ i, 0 < ω₂ i)
    (hdiag_pos : ∀ i, 0 < (M * diagonal ω₁ + diagonal φ * diagonal ω₁) i i)
    {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.IsEntrywiseNonneg)
    (hHF : ((M * diagonal ω₁ + diagonal φ * diagonal ω₁).comparisonMatrix + diagonal ω₂ -
      ((N * diagonal ω₁ + diagonal φ * diagonal ω₁).entrywiseAbs +
        (diagonal ω₂ - A * diagonal ω₁).entrywiseAbs +
        2 • (A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂))).IsNonsingularMMatrix) :
    IsUnit (diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁) ∧
      perronRoot (nrmErrorMatrix A M N φ ω₁ ω₂ Ψ) < 1 := by
  set W : Matrix ι ι ℝ := diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁
  set Hbar : Matrix ι ι ℝ :=
    (M * diagonal ω₁ + diagonal φ * diagonal ω₁).comparisonMatrix + diagonal ω₂
  set Fbar : Matrix ι ι ℝ :=
    (N * diagonal ω₁ + diagonal φ * diagonal ω₁).entrywiseAbs +
      (diagonal ω₂ - A * diagonal ω₁).entrywiseAbs +
      2 • (A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂)
  have hFbar_nn : Fbar.IsEntrywiseNonneg :=
    add_isEntrywiseNonneg
      (add_isEntrywiseNonneg
        (N * diagonal ω₁ + diagonal φ * diagonal ω₁).entrywiseAbs_isEntrywiseNonneg
        (diagonal ω₂ - A * diagonal ω₁).entrywiseAbs_isEntrywiseNonneg)
      (nsmul_isEntrywiseNonneg 2 (gainMatrix_isEntrywiseNonneg A (fun i ↦ (hω₂ i).le) hΨ))
  have hHbar_Z : Hbar.IsZMatrix :=
    (M * diagonal ω₁ + diagonal φ * diagonal ω₁).comparisonMatrix_isZMatrix.add
      (isZMatrix_diagonal ω₂)
  have hHbar_M : Hbar.IsNonsingularMMatrix :=
    isNonsingularMMatrix_of_isZMatrix_of_entrywise_le hHF hHbar_Z fun i j ↦ by
      simp only [Matrix.sub_apply]; linarith [hFbar_nn i j]
  have hW_comp : W.comparisonMatrix = Hbar := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hpos1 : 0 < (M * diagonal ω₁) i i + (diagonal φ * diagonal ω₁) i i := by
        simpa [Matrix.add_apply] using hdiag_pos i
      have hpos2 : 0 < ω₂ i + (M * diagonal ω₁) i i + (diagonal φ * diagonal ω₁) i i := by
        linarith [hω₂ i]
      simp only [W, Hbar, comparisonMatrix_apply_self, Matrix.add_apply, diagonal_apply_eq,
        Real.norm_eq_abs, abs_of_pos hpos1, abs_of_pos hpos2]
      ring
    · simp only [W, Hbar, comparisonMatrix_apply_ne _ hij, Matrix.add_apply,
        diagonal_apply_ne _ hij, add_zero, zero_add]
  have hW_H : W.IsHMatrix := by rw [isHMatrix_iff, hW_comp]; exact hHbar_M
  refine ⟨hW_H.isUnit, ?_⟩
  obtain ⟨_, huH, hinvH⟩ := isNonsingularMMatrix_iff_isZMatrix_and_inv_nonneg.mp hHbar_M
  have hdetH : IsUnit Hbar.det := (Hbar.isUnit_iff_isUnit_det).mp huH
  have hWinv_le : ∀ i j, W⁻¹.entrywiseAbs i j ≤ Hbar⁻¹ i j := fun i j ↦ by
    have h := hW_H.entrywiseAbs_inv_le i j
    rwa [hW_comp] at h
  have hL_le : ∀ i j, nrmErrorMatrix A M N φ ω₁ ω₂ Ψ i j ≤ (1 - Hbar⁻¹ * (Hbar - Fbar)) i j := by
    intro i j
    have heq : 1 - Hbar⁻¹ * (Hbar - Fbar) = Hbar⁻¹ * Fbar := by
      rw [Matrix.mul_sub, Matrix.nonsing_inv_mul Hbar hdetH, sub_sub_cancel]
    rw [heq, nrmErrorMatrix_def]
    simp only [Matrix.mul_apply]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hWinv_le i k) (hFbar_nn k j)
  obtain ⟨v, hv, hHFv⟩ :=
    (isHMatrix_iff_exists_pos_comparisonMatrix_mulVec_pos (Hbar - Fbar)).mp hHF.isHMatrix
  have hcomp_HF : (Hbar - Fbar).comparisonMatrix = Hbar - Fbar :=
    comparisonMatrix_eq_self_of_isZMatrix hHF.isZMatrix fun i ↦ (hHF.isPMatrix.diag_pos i).le
  rw [hcomp_HF] at hHFv
  have hL_nn := nrmErrorMatrix_isEntrywiseNonneg A M N φ ω₁ (fun i ↦ (hω₂ i).le) hΨ
  refine perronRoot_lt_of_exists_pos_mulVec_lt hL_nn zero_lt_one hv fun i ↦ ?_
  rw [one_mul]
  have h1 : (nrmErrorMatrix A M N φ ω₁ ω₂ Ψ *ᵥ v) i ≤
      ((1 - Hbar⁻¹ * (Hbar - Fbar)) *ᵥ v) i :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hL_le i j) (hv j).le
  have h2 : ((1 - Hbar⁻¹ * (Hbar - Fbar)) *ᵥ v) i =
      v i - (Hbar⁻¹ *ᵥ ((Hbar - Fbar) *ᵥ v)) i := by
    rw [sub_mulVec, one_mulVec, Matrix.mulVec_mulVec, Pi.sub_apply]
  have h3 : 0 < (Hbar⁻¹ *ᵥ ((Hbar - Fbar) *ᵥ v)) i :=
    inv_mulVec_pos_of_isNonsingularMMatrix hHbar_M hHFv i
  linarith

/-- **Theorem 4.2 (`\label{thm2}`, `main.tex:382–443`)**: if `A` is an `H_+`-matrix,
`A = (M + diagonal φ) - (N + diagonal φ)` is an `H`-splitting, `Ω₂ ≥ D_{\Omega_1}`, `ω₁ > 0`,
`γ > 0`, `|ζ(x) - ζ(y)| ≤ Ψ |x - y|` with `Ψ ≥ 0`, and
`\langle M_{\Omega_1} \rangle - |N_{\Omega_1}| - 2 |A| \Psi |A^{-1}| \Omega_2` is a nonsingular
`M`-matrix, then `nrmIterSeq A M N φ ω₁ ω₂ γ q ζ x₀` converges to the unique solution `zStar`
of `ICP(q, A, ζ)` for any initial vector `x₀`. -/
theorem tendsto_nrmIterSeq_of_isHPlusMatrix_of_isHSplitting {A M N : Matrix ι ι ℝ}
    (hA : IsHPlusMatrix A) {φ ω₁ ω₂ : ι → ℝ} (hφ : ∀ i, 0 ≤ φ i)
    (hHsplit : IsHSplitting A (M + diagonal φ) (N + diagonal φ))
    (hω₁ : ∀ i, 0 < ω₁ i) (hω₂_ge : ∀ i, (A * diagonal ω₁) i i ≤ ω₂ i) {γ : ℝ} (hγ : 0 < γ)
    {q : ι → ℝ} {ζ : (ι → ℝ) → (ι → ℝ)} {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.IsEntrywiseNonneg)
    (hlip : ∀ x y i, |(ζ x - ζ y) i| ≤ (Ψ *ᵥ vecAbs (x - y)) i)
    (hM_mat : ((M * diagonal ω₁).comparisonMatrix - (N * diagonal ω₁).entrywiseAbs -
      2 • (A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂)).IsNonsingularMMatrix)
    {zStar : ι → ℝ} (hzStar : IsICPSolution A q ζ zStar) :
    (∀ z' : ι → ℝ, IsICPSolution A q ζ z' → z' = zStar) ∧
      ∀ x₀ : ι → ℝ, Tendsto (nrmIterSeq A M N φ ω₁ ω₂ γ q ζ x₀) atTop (nhds zStar) := by
  have hsplit : A = M - N := by
    have h0 := hHsplit.eq_sub
    ext i j
    have hij := congrFun (congrFun h0 i) j
    simp only [Matrix.sub_apply, Matrix.add_apply] at hij ⊢
    linarith
  have hω₂ : ∀ i, 0 < ω₂ i := fun i ↦ by
    have hpos : 0 < (A * diagonal ω₁) i i := by
      simp only [mul_diagonal]; exact mul_pos (hA.diag_pos i) (hω₁ i)
    exact hpos.trans_le (hω₂_ge i)
  set H₁ : Matrix ι ι ℝ :=
    (M * diagonal ω₁ + diagonal φ * diagonal ω₁).comparisonMatrix -
      (N * diagonal ω₁ + diagonal φ * diagonal ω₁).entrywiseAbs
  have hH₁_eq : H₁ =
      ((M + diagonal φ).comparisonMatrix - (N + diagonal φ).entrywiseAbs) * diagonal ω₁ := by
    dsimp only [H₁]
    rw [← add_mul, ← add_mul, comparisonMatrix_mul_diagonal]
    have hnorm : (fun i ↦ ‖ω₁ i‖) = ω₁ := by
      ext i; simp [Real.norm_of_nonneg (hω₁ i).le]
    rw [hnorm, sub_mul]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp [entrywiseAbs_apply, mul_diagonal, abs_of_pos (hω₁ i)]
    · simp [entrywiseAbs_apply, mul_diagonal, hij, abs_of_pos (hω₁ j)]
  have hH₁_M : H₁.IsNonsingularMMatrix := by
    rw [hH₁_eq]; exact isNonsingularMMatrix_mul_diagonal hHsplit.isNonsingularMMatrix hω₁
  have hdiag_pos : ∀ i, 0 < (M * diagonal ω₁ + diagonal φ * diagonal ω₁) i i := fun i ↦ by
    have h1 : 0 < H₁ i i := hH₁_M.isPMatrix.diag_pos i
    simp only [H₁, Matrix.sub_apply, comparisonMatrix_apply_self, entrywiseAbs_apply,
      Real.norm_eq_abs, Matrix.add_apply, mul_diagonal, diagonal_apply_eq] at h1
    have ha : 0 < (M i i + φ i) * ω₁ i - (N i i + φ i) * ω₁ i := by
      have ha_eq : M i i - N i i = A i i := by
        have hij := congrFun (congrFun hsplit i) i
        simp only [Matrix.sub_apply] at hij
        linarith
      nlinarith [hA.diag_pos i, hω₁ i]
    rcases le_or_gt ((M * diagonal ω₁ + diagonal φ * diagonal ω₁) i i) 0 with hle | hgt
    · have hle' : M i i * ω₁ i + φ i * ω₁ i ≤ 0 := by
        simpa [Matrix.add_apply, mul_diagonal] using hle
      rw [abs_of_nonpos hle'] at h1
      have h1' : 0 < -(M i i * ω₁ i + φ i * ω₁ i) - |N i i * ω₁ i + φ i * ω₁ i| := h1
      linarith [neg_le_abs (N i i * ω₁ i + φ i * ω₁ i), h1', ha]
    · exact hgt
  set G : Matrix ι ι ℝ := A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂
  set K : Matrix ι ι ℝ :=
    (M * diagonal ω₁).comparisonMatrix - (N * diagonal ω₁).entrywiseAbs - 2 • G
  set Hbar : Matrix ι ι ℝ :=
    (M * diagonal ω₁ + diagonal φ * diagonal ω₁).comparisonMatrix + diagonal ω₂
  set Fbar : Matrix ι ι ℝ :=
    (N * diagonal ω₁ + diagonal φ * diagonal ω₁).entrywiseAbs +
      (diagonal ω₂ - A * diagonal ω₁).entrywiseAbs + 2 • G
  have hHF_eq : Hbar - Fbar = H₁ + ((A * diagonal ω₁).comparisonMatrix - 2 • G) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hω₂i : A i i * ω₁ i ≤ ω₂ i := by simpa [mul_diagonal] using hω₂_ge i
      have hAii : 0 < A i i * ω₁ i := mul_pos (hA.diag_pos i) (hω₁ i)
      simp only [Hbar, Fbar, H₁, Matrix.sub_apply, Matrix.add_apply, comparisonMatrix_apply_self,
        entrywiseAbs_apply, Real.norm_eq_abs, diagonal_apply_eq, mul_diagonal,
        abs_of_pos hAii, abs_of_nonneg (sub_nonneg.mpr hω₂i)]
      ring
    · simp only [Hbar, Fbar, H₁, Matrix.sub_apply, Matrix.add_apply,
        comparisonMatrix_apply_ne _ hij, entrywiseAbs_apply, Real.norm_eq_abs,
        diagonal_apply_ne _ hij, mul_diagonal, zero_sub, abs_neg]
      ring
  have hHF_Z : (Hbar - Fbar).IsZMatrix := by
    rw [hHF_eq]
    refine hH₁_M.isZMatrix.add ?_
    rw [isZMatrix_iff]; intro i j hij
    simp only [Matrix.sub_apply, comparisonMatrix_apply_ne _ hij, two_smul, Matrix.add_apply]
    have hGij : 0 ≤ G i j := gainMatrix_isEntrywiseNonneg A (fun k ↦ (hω₂ k).le) hΨ i j
    have habs : 0 ≤ ‖(A * diagonal ω₁) i j‖ := norm_nonneg _
    linarith
  have hHF_M : (Hbar - Fbar).IsNonsingularMMatrix := by
    rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
    · exact isNonsingularMMatrix_of_isZMatrix_of_entrywise_le hM_mat hHF_Z
        fun i ↦ isEmptyElim i
    · obtain ⟨v, hv, hKv⟩ :=
        (isHMatrix_iff_exists_pos_comparisonMatrix_mulVec_pos K).mp hM_mat.isHMatrix
      have hK_comp : K.comparisonMatrix = K :=
        comparisonMatrix_eq_self_of_isZMatrix hM_mat.isZMatrix fun i ↦
          (hM_mat.isPMatrix.diag_pos i).le
      rw [hK_comp] at hKv
      have hMN_le_A : ∀ i j,
          ((M * diagonal ω₁).comparisonMatrix - (N * diagonal ω₁).entrywiseAbs) i j ≤
            (A * diagonal ω₁).comparisonMatrix i j := fun i j ↦ by
        by_cases hij : i = j
        · subst hij
          have hAii : A i i = M i i - N i i := by
            have h0 := congrFun (congrFun hsplit i) i
            simpa [Matrix.sub_apply] using h0
          have hpos : 0 < A i i * ω₁ i := mul_pos (hA.diag_pos i) (hω₁ i)
          have hKi : 0 < K i i := hM_mat.isPMatrix.diag_pos i
          have hGi : 0 ≤ G i i := gainMatrix_isEntrywiseNonneg A (fun k ↦ (hω₂ k).le) hΨ i i
          simp only [K, two_smul, Matrix.sub_apply, Matrix.add_apply,
            comparisonMatrix_apply_self, entrywiseAbs_apply, Real.norm_eq_abs,
            mul_diagonal, abs_of_pos hpos, abs_mul, abs_of_pos (hω₁ i)] at hKi ⊢
          have hMii_pos : 0 < M i i := by
            by_contra hle
            have hle' : M i i ≤ 0 := not_lt.mp hle
            have hNii_neg : N i i < 0 := by linarith [hA.diag_pos i]
            rw [abs_of_nonpos hle', abs_of_neg hNii_neg] at hKi
            nlinarith [hA.diag_pos i, hω₁ i]
          have habs_sub : |M i i| - |N i i| ≤ M i i - N i i := by
            rw [abs_of_pos hMii_pos]
            linarith [le_abs_self (N i i)]
          calc
            |M i i| * ω₁ i - |N i i| * ω₁ i = (|M i i| - |N i i|) * ω₁ i := by ring
            _ ≤ (M i i - N i i) * ω₁ i := mul_le_mul_of_nonneg_right habs_sub (hω₁ i).le
            _ = A i i * ω₁ i := by rw [hAii]
        · have hAij : A i j = M i j - N i j := by
            have h0 := congrFun (congrFun hsplit i) j
            simpa [Matrix.sub_apply] using h0
          simp only [Matrix.sub_apply, comparisonMatrix_apply_ne _ hij, entrywiseAbs_apply,
            Real.norm_eq_abs, mul_diagonal, abs_mul, abs_of_pos (hω₁ j)]
          have habs_tri : |M i j - N i j| ≤ |M i j| + |N i j| := abs_sub _ _
          calc
            -(|M i j| * ω₁ j) - |N i j| * ω₁ j = -((|M i j| + |N i j|) * ω₁ j) := by ring
            _ ≤ -(|M i j - N i j| * ω₁ j) :=
                neg_le_neg (mul_le_mul_of_nonneg_right habs_tri (hω₁ j).le)
            _ = -(|A i j| * ω₁ j) := by rw [hAij]
      have h2K_le : ∀ i j, (2 • K) i j ≤ (Hbar - Fbar) i j := fun i j ↦ by
        rw [hHF_eq]
        simp only [two_smul, Matrix.add_apply]
        have h2 : K i j ≤ ((A * diagonal ω₁).comparisonMatrix - (G + G)) i j := by
          have h1 := hMN_le_A i j
          simp only [K, two_smul, Matrix.sub_apply, Matrix.add_apply] at h1 ⊢
          linarith
        refine add_le_add ?_ h2
        by_cases hij : i = j
        · subst hij
          have hKi : 0 < K i i := hM_mat.isPMatrix.diag_pos i
          have hGi : 0 ≤ G i i := gainMatrix_isEntrywiseNonneg A (fun k ↦ (hω₂ k).le) hΨ i i
          have hφi : 0 ≤ φ i * ω₁ i := mul_nonneg (hφ i) (hω₁ i).le
          have ha_eq : M i i * ω₁ i - N i i * ω₁ i = A i i * ω₁ i := by
            have hij := congrFun (congrFun hsplit i) i
            simp only [Matrix.sub_apply] at hij
            calc
              M i i * ω₁ i - N i i * ω₁ i = (M i i - N i i) * ω₁ i := by ring
              _ = A i i * ω₁ i := by rw [hij]
          have hAii : 0 < A i i * ω₁ i := mul_pos (hA.diag_pos i) (hω₁ i)
          simp only [K, H₁, two_smul, Matrix.sub_apply, Matrix.add_apply,
            comparisonMatrix_apply_self, entrywiseAbs_apply, Real.norm_eq_abs,
            mul_diagonal, diagonal_apply_eq] at hKi ⊢
          have hM_pos : 0 < M i i * ω₁ i := by
            by_contra hle
            have hle' : M i i * ω₁ i ≤ 0 := not_lt.mp hle
            have hN_neg : N i i * ω₁ i < 0 := by linarith
            rw [abs_of_nonpos hle', abs_of_neg hN_neg] at hKi
            linarith
          have habsN : |N i i * ω₁ i + φ i * ω₁ i| ≤ |N i i * ω₁ i| + φ i * ω₁ i := by
            calc
              |N i i * ω₁ i + φ i * ω₁ i| ≤ |N i i * ω₁ i| + |φ i * ω₁ i| := abs_add_le _ _
              _ = |N i i * ω₁ i| + φ i * ω₁ i := by rw [abs_of_nonneg hφi]
          rw [abs_of_pos hM_pos, abs_of_pos (by linarith : 0 < M i i * ω₁ i + φ i * ω₁ i)]
          linarith
        · have hGi : 0 ≤ G i j := gainMatrix_isEntrywiseNonneg A (fun k ↦ (hω₂ k).le) hΨ i j
          simp only [K, H₁, two_smul, Matrix.sub_apply, Matrix.add_apply,
            comparisonMatrix_apply_ne _ hij, entrywiseAbs_apply, Real.norm_eq_abs,
            mul_diagonal, diagonal_apply_ne _ hij, zero_mul, add_zero]
          linarith
      have hHF_diag_nn : ∀ i, 0 ≤ (Hbar - Fbar) i i := fun i ↦ by
        have hKi : 0 < K i i := hM_mat.isPMatrix.diag_pos i
        have hle := h2K_le i i
        simp only [two_smul, Matrix.add_apply] at hle
        linarith
      have hHF_H : (Hbar - Fbar).IsHMatrix := by
        rw [isHMatrix_iff_exists_pos_comparisonMatrix_mulVec_pos,
          comparisonMatrix_eq_self_of_isZMatrix hHF_Z hHF_diag_nn]
        refine ⟨v, hv, fun i ↦ ?_⟩
        have hpos : 0 < ((2 • K) *ᵥ v) i := by
          rw [two_smul, add_mulVec, Pi.add_apply]
          exact add_pos (hKv i) (hKv i)
        refine hpos.trans_le (Finset.sum_le_sum fun j _ ↦ ?_)
        exact mul_le_mul_of_nonneg_right (h2K_le i j) (hv j).le
      rw [isHMatrix_iff, comparisonMatrix_eq_self_of_isZMatrix hHF_Z hHF_diag_nn] at hHF_H
      exact hHF_H
  obtain ⟨hu, hρ⟩ := isUnit_and_perronRoot_lt_one_of_comparison_sub hω₂ hdiag_pos hΨ hHF_M
  exact tendsto_nrmIterSeq_of_isPMatrix hA.isPMatrix hsplit hu hω₁ hω₂ hγ hΨ hlip hρ hzStar

section LinearOrderHPlus

variable [LinearOrder ι]

/-- **Theorem 4.3 (`\label{thm3}`, `main.tex:445–526`)**: for an `H_+`-matrix `A = D - L - U` with
`B = L + U`, `Ω₂ ≥ D_{\Omega_1}`, `ω₁ > 0`, `0 ≤ φ`, `γ > 0`, `|ζ(x) - ζ(y)| ≤ Ψ |x - y|` with
`Ψ ≥ 0`, `0 ≤ β`, and
`0 ≤ max α β * ρ(D_{\Omega_1}^{-1} (|B_{\Omega_1}| + |A| \Psi |A^{-1}| \Omega_2)) < min 1 α`,
the `NRMAOR` sequence `nrmaorIterSeq A φ ω₁ ω₂ α β γ q ζ x₀` converges to the unique solution
`zStar` of `ICP(q, A, ζ)` for any initial vector `x₀`. -/
theorem tendsto_nrmaorIterSeq_of_isHPlusMatrix {A : Matrix ι ι ℝ} (hA : IsHPlusMatrix A)
    {φ ω₁ ω₂ : ι → ℝ} (hφ : ∀ i, 0 ≤ φ i) (hω₁ : ∀ i, 0 < ω₁ i)
    (hω₂_ge : ∀ i, (A * diagonal ω₁) i i ≤ ω₂ i) {α β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    {q : ι → ℝ} {ζ : (ι → ℝ) → (ι → ℝ)} {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.IsEntrywiseNonneg)
    (hlip : ∀ x y i, |(ζ x - ζ y) i| ≤ (Ψ *ᵥ vecAbs (x - y)) i)
    (hρ_nonneg : 0 ≤ max α β * perronRoot ((A.diagPart * diagonal ω₁)⁻¹ *
      ((A.strictLowerNegPart * diagonal ω₁ + A.strictUpperNegPart * diagonal ω₁).entrywiseAbs +
        A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂)))
    (hρ_lt : max α β * perronRoot ((A.diagPart * diagonal ω₁)⁻¹ *
      ((A.strictLowerNegPart * diagonal ω₁ + A.strictUpperNegPart * diagonal ω₁).entrywiseAbs +
        A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂)) < min 1 α)
    {zStar : ι → ℝ} (hzStar : IsICPSolution A q ζ zStar) :
    (∀ z' : ι → ℝ, IsICPSolution A q ζ z' → z' = zStar) ∧
      ∀ x₀ : ι → ℝ, Tendsto (nrmaorIterSeq A φ ω₁ ω₂ α β γ q ζ x₀) atTop (nhds zStar) := by
  have hmin_pos : 0 < min 1 α := hρ_nonneg.trans_lt hρ_lt
  have hα : 0 < α := (lt_min_iff.mp hmin_pos).2
  have hmax_pos : 0 < max α β := hα.trans_le (le_max_left α β)
  have hω₂ : ∀ i, 0 < ω₂ i := fun i ↦ by
    have hpos : 0 < (A * diagonal ω₁) i i := by
      simp only [mul_diagonal]; exact mul_pos (hA.diag_pos i) (hω₁ i)
    exact hpos.trans_le (hω₂_ge i)
  set M : Matrix ι ι ℝ := aorM A α β
  set N : Matrix ι ι ℝ := aorN A α β
  have hsplit : A = M - N := (aorM_sub_aorN A hα.ne' β).symm
  have hdiag_pos : ∀ i, 0 < (M * diagonal ω₁ + diagonal φ * diagonal ω₁) i i := fun i ↦ by
    have hMii : (M * diagonal ω₁) i i = α⁻¹ * (A i i * ω₁ i) := by
      simp only [M, aorM_def, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, mul_diagonal,
        diagPart_apply_eq, strictLowerNegPart_apply, lt_irrefl, ↓reduceIte]
      ring
    simp only [Matrix.add_apply, hMii, mul_diagonal, diagonal_apply_eq]
    exact add_pos_of_pos_of_nonneg (mul_pos (inv_pos.mpr hα) (mul_pos (hA.diag_pos i) (hω₁ i)))
      (mul_nonneg (hφ i) (hω₁ i).le)
  set Dω₁ : Matrix ι ι ℝ := A.diagPart * diagonal ω₁
  set Bω₁ : Matrix ι ι ℝ :=
    (A.strictLowerNegPart * diagonal ω₁ + A.strictUpperNegPart * diagonal ω₁).entrywiseAbs
  set G : Matrix ι ι ℝ := A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂
  set J : Matrix ι ι ℝ := Dω₁⁻¹ * (Bω₁ + G)
  have hDω₁_eq : Dω₁ = diagonal fun i ↦ A i i * ω₁ i := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Dω₁, mul_diagonal]
    · simp [Dω₁, mul_diagonal, hij]
  have hDω₁_inv : Dω₁⁻¹ = diagonal fun i ↦ (A i i * ω₁ i)⁻¹ := by
    rw [hDω₁_eq]
    refine Matrix.inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ (mul_pos (hA.diag_pos i) (hω₁ i)).ne'
    · simp [hij]
  have hDω₁_mul_J : Dω₁ * J = Bω₁ + G := by
    have hdet : IsUnit Dω₁.det := by
      rw [hDω₁_eq, det_diagonal]
      exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        (mul_pos (hA.diag_pos i) (hω₁ i)).ne').isUnit
    rw [show J = Dω₁⁻¹ * (Bω₁ + G) from rfl, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv Dω₁ hdet, Matrix.one_mul]
  have hJ_nn : J.IsEntrywiseNonneg := by
    have hDinv_nn : Dω₁⁻¹.IsEntrywiseNonneg := by
      rw [hDω₁_inv]
      exact diagonal_isEntrywiseNonneg fun i ↦ inv_nonneg.mpr (mul_pos (hA.diag_pos i) (hω₁ i)).le
    exact mul_isEntrywiseNonneg hDinv_nn
      (add_isEntrywiseNonneg
        (A.strictLowerNegPart * diagonal ω₁ +
          A.strictUpperNegPart * diagonal ω₁).entrywiseAbs_isEntrywiseNonneg
        (gainMatrix_isEntrywiseNonneg A (fun i ↦ (hω₂ i).le) hΨ))
  have hρJ_lt : perronRoot (max α β • J) < min 1 α := by
    rw [perronRoot_smul_of_nonneg hmax_pos.le J]
    exact hρ_lt
  set P_mat : Matrix ι ι ℝ := min 1 α • (1 : Matrix ι ι ℝ) - max α β • J
  have hP_M : P_mat.IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff.mpr ⟨min 1 α, max α β • J, hmin_pos.le,
      fun i j ↦ mul_nonneg hmax_pos.le (hJ_nn i j), hρJ_lt, rfl⟩
  have h2DP_M : (diagonal (fun i ↦ 2 * (A i i * ω₁ i)) * P_mat).IsNonsingularMMatrix :=
    isNonsingularMMatrix_diagonal_mul hP_M
      fun i ↦ mul_pos zero_lt_two (mul_pos (hA.diag_pos i) (hω₁ i))
  set Hbar : Matrix ι ι ℝ :=
    (M * diagonal ω₁ + diagonal φ * diagonal ω₁).comparisonMatrix + diagonal ω₂
  set Fbar : Matrix ι ι ℝ :=
    (N * diagonal ω₁ + diagonal φ * diagonal ω₁).entrywiseAbs +
      (diagonal ω₂ - A * diagonal ω₁).entrywiseAbs + 2 • G
  have hαHF_ge : ∀ i j,
      (diagonal (fun k ↦ 2 * (A k k * ω₁ k)) * P_mat) i j ≤ (α • (Hbar - Fbar)) i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      have hω₂i : A i i * ω₁ i ≤ ω₂ i := by simpa [mul_diagonal] using hω₂_ge i
      have hAii : 0 < A i i * ω₁ i := mul_pos (hA.diag_pos i) (hω₁ i)
      have hGi : 0 ≤ G i i := gainMatrix_isEntrywiseNonneg A (fun k ↦ (hω₂ k).le) hΨ i i
      have hBi : Bω₁ i i = 0 := by simp [Bω₁, entrywiseAbs_apply, mul_diagonal]
      have hDJ : (Dω₁ * J) i i = G i i := by rw [hDω₁_mul_J]; simp [hBi]
      have hJii : A i i * ω₁ i * J i i = G i i := by
        have h0 := hDJ
        simp only [hDω₁_eq, diagonal_mul] at h0
        exact h0
      have hH_diag : Hbar i i = α⁻¹ * (A i i * ω₁ i) + φ i * ω₁ i + ω₂ i := by
        have hp : 0 < (M * diagonal ω₁) i i + (diagonal φ * diagonal ω₁) i i := by
          simpa [Matrix.add_apply] using hdiag_pos i
        simp only [Hbar, comparisonMatrix_apply_self, Matrix.add_apply, diagonal_apply_eq,
          Real.norm_eq_abs, abs_of_pos hp]
        simp only [M, aorM_def, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, mul_diagonal,
          diagPart_apply_eq, strictLowerNegPart_apply, lt_irrefl, ↓reduceIte, diagonal_apply_eq]
        ring
      have hF_diag : Fbar i i =
          |α⁻¹ * (1 - α) * (A i i * ω₁ i) + φ i * ω₁ i| + (ω₂ i - A i i * ω₁ i) + 2 * G i i := by
        have hNii : (N * diagonal ω₁ + diagonal φ * diagonal ω₁) i i =
            α⁻¹ * (1 - α) * (A i i * ω₁ i) + φ i * ω₁ i := by
          simp only [N, aorN_def, Matrix.add_apply, smul_mul_assoc, Matrix.smul_apply,
            smul_eq_mul, add_mul, mul_diagonal, diagPart_apply_eq, strictLowerNegPart_apply,
            strictUpperNegPart_apply, lt_irrefl, ↓reduceIte, zero_mul, diagonal_apply_eq]
          ring
        simp only [Fbar, two_smul, Matrix.add_apply, entrywiseAbs_apply, Real.norm_eq_abs, hNii,
          Matrix.sub_apply, diagonal_apply_eq, mul_diagonal, abs_of_nonneg (sub_nonneg.mpr hω₂i)]
        ring
      have hα_H : α * Hbar i i = A i i * ω₁ i + α * (φ i * ω₁ i) + α * ω₂ i := by
        rw [hH_diag]; field_simp [hα.ne']
      have hα_F : α * Fbar i i =
          |(1 - α) * (A i i * ω₁ i) + α * (φ i * ω₁ i)| +
            α * (ω₂ i - A i i * ω₁ i) + 2 * α * G i i := by
        rw [hF_diag]
        have habs_α : α * |α⁻¹ * (1 - α) * (A i i * ω₁ i) + φ i * ω₁ i| =
            |(1 - α) * (A i i * ω₁ i) + α * (φ i * ω₁ i)| := by
          calc
            α * |α⁻¹ * (1 - α) * (A i i * ω₁ i) + φ i * ω₁ i|
                = |α| * |α⁻¹ * (1 - α) * (A i i * ω₁ i) + φ i * ω₁ i| := by rw [abs_of_pos hα]
            _ = |α * (α⁻¹ * (1 - α) * (A i i * ω₁ i) + φ i * ω₁ i)| := (abs_mul _ _).symm
            _ = |(1 - α) * (A i i * ω₁ i) + α * (φ i * ω₁ i)| := by
                congr 1; field_simp [hα.ne']
        calc
          α * (|α⁻¹ * (1 - α) * (A i i * ω₁ i) + φ i * ω₁ i| + (ω₂ i - A i i * ω₁ i) + 2 * G i i)
              = α * |α⁻¹ * (1 - α) * (A i i * ω₁ i) + φ i * ω₁ i| + α * (ω₂ i - A i i * ω₁ i) +
                2 * α * G i i := by ring
          _ = _ := by rw [habs_α]
      have htri_α : |(1 - α) * (A i i * ω₁ i) + α * (φ i * ω₁ i)| ≤
          |1 - α| * (A i i * ω₁ i) + α * (φ i * ω₁ i) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos hAii,
          abs_of_nonneg (mul_nonneg hα.le (mul_nonneg (hφ i) (hω₁ i).le))]
      have hmin_id : 1 + α - |1 - α| = 2 * min 1 α := by
        rcases le_total α 1 with hle | hge
        · rw [abs_of_nonneg (sub_nonneg.mpr hle), min_eq_right hle]; ring
        · rw [abs_of_nonpos (sub_nonpos.mpr hge), min_eq_left hge]; ring
      simp only [diagonal_mul, P_mat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, mul_sub]
      rw [hα_H, hα_F]
      have hα_le_max : α ≤ max α β := le_max_left α β
      have hG_bound : α * G i i ≤ max α β * (A i i * ω₁ i * J i i) := by
        rw [hJii]; exact mul_le_mul_of_nonneg_right hα_le_max hGi
      calc
        2 * (A i i * ω₁ i) * min 1 α - 2 * (A i i * ω₁ i) * (max α β * J i i)
            = (2 * min 1 α) * (A i i * ω₁ i) - 2 * (max α β * (A i i * ω₁ i * J i i)) := by ring
        _ ≤ (1 + α - |1 - α|) * (A i i * ω₁ i) - 2 * α * G i i := by
          rw [hmin_id]; linarith
        _ ≤ A i i * ω₁ i + α * (φ i * ω₁ i) + α * ω₂ i -
              (|(1 - α) * (A i i * ω₁ i) + α * (φ i * ω₁ i)| + α * (ω₂ i - A i i * ω₁ i) +
                2 * α * G i i) := by linarith
    · have hL_abs_nn : 0 ≤ |A.strictLowerNegPart i j| := abs_nonneg _
      have hU_abs_nn : 0 ≤ |A.strictUpperNegPart i j| := abs_nonneg _
      have hA_off : -A i j = A.strictLowerNegPart i j + A.strictUpperNegPart i j := by
        have h0 :=
          congrFun (congrFun (eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart A) i) j
        simp only [Matrix.sub_apply, diagPart_def, diagonal, of_apply, hij, ↓reduceIte] at h0
        linarith
      have hLU_disj : A.strictLowerNegPart i j * A.strictUpperNegPart i j = 0 := by
        simp only [strictLowerNegPart_apply, strictUpperNegPart_apply]
        split_ifs with h1 h2
        · exact absurd (h1.trans h2) (lt_irrefl _)
        · simp
        · simp
        · simp
      have hA_abs_off : |A i j| = |A.strictLowerNegPart i j| + |A.strictUpperNegPart i j| := by
        rw [← abs_neg (A i j), hA_off]
        rcases mul_eq_zero.mp hLU_disj with hL0 | hU0
        · rw [hL0]; simp
        · rw [hU0]; simp
      have hBω₁_ij : Bω₁ i j =
          (|A.strictLowerNegPart i j| + |A.strictUpperNegPart i j|) * ω₁ j := by
        simp only [Bω₁, entrywiseAbs_apply, Real.norm_eq_abs, Matrix.add_apply, mul_diagonal]
        rw [← add_mul, abs_mul, abs_of_pos (hω₁ j)]
        congr 1
        rcases mul_eq_zero.mp hLU_disj with hL0 | hU0
        · rw [hL0]; simp
        · rw [hU0]; simp
      have hDJ : (Dω₁ * J) i j = Bω₁ i j + G i j := by rw [hDω₁_mul_J]; rfl
      have hJij : A i i * ω₁ i * J i j =
          (|A.strictLowerNegPart i j| + |A.strictUpperNegPart i j|) * ω₁ j + G i j := by
        have h0 := hDJ
        simp only [hDω₁_eq, diagonal_mul] at h0
        linarith [hBω₁_ij]
      have hH_off : α * Hbar i j = -β * (|A.strictLowerNegPart i j| * ω₁ j) := by
        have hMij : (M * diagonal ω₁ + diagonal φ * diagonal ω₁) i j =
            -(α⁻¹ * (β * (A.strictLowerNegPart i j * ω₁ j))) := by
          simp [M, aorM_def, diagPart_def, mul_diagonal, hij]
          split_ifs <;> ring
        have habs_M : |-(α⁻¹ * (β * (A.strictLowerNegPart i j * ω₁ j)))| =
            α⁻¹ * β * (|A.strictLowerNegPart i j| * ω₁ j) := by
          rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hα), abs_of_nonneg hβ,
            abs_of_pos (hω₁ j)]
          ring
        simp only [Hbar, comparisonMatrix_apply_ne _ hij, Real.norm_eq_abs, Matrix.add_apply,
          diagonal_apply_ne _ hij, add_zero, hMij, habs_M]
        field_simp [hα.ne']
      have hF_off : α * Fbar i j =
          |(α - β) * (A.strictLowerNegPart i j * ω₁ j) + α * (A.strictUpperNegPart i j * ω₁ j)| +
            α * ((|A.strictLowerNegPart i j| + |A.strictUpperNegPart i j|) * ω₁ j) +
            2 * α * G i j := by
        have hNij : (N * diagonal ω₁ + diagonal φ * diagonal ω₁) i j =
            α⁻¹ * ((α - β) * (A.strictLowerNegPart i j * ω₁ j) +
              α * (A.strictUpperNegPart i j * ω₁ j)) := by
          simp [N, aorN_def, diagPart_def, mul_diagonal, hij]
          split_ifs <;> ring
        have habs_N : α * |α⁻¹ * ((α - β) * (A.strictLowerNegPart i j * ω₁ j) +
            α * (A.strictUpperNegPart i j * ω₁ j))| =
            |(α - β) * (A.strictLowerNegPart i j * ω₁ j) +
              α * (A.strictUpperNegPart i j * ω₁ j)| := by
          calc
            α * |α⁻¹ * ((α - β) * (A.strictLowerNegPart i j * ω₁ j) +
                α * (A.strictUpperNegPart i j * ω₁ j))|
                = |α| * |α⁻¹ * ((α - β) * (A.strictLowerNegPart i j * ω₁ j) +
                  α * (A.strictUpperNegPart i j * ω₁ j))| := by rw [abs_of_pos hα]
            _ = |α * (α⁻¹ * ((α - β) * (A.strictLowerNegPart i j * ω₁ j) +
                  α * (A.strictUpperNegPart i j * ω₁ j)))| := (abs_mul _ _).symm
            _ = |(α - β) * (A.strictLowerNegPart i j * ω₁ j) +
                  α * (A.strictUpperNegPart i j * ω₁ j)| := by congr 1; field_simp [hα.ne']
        have habs_A : |(diagonal ω₂ - A * diagonal ω₁) i j| =
            (|A.strictLowerNegPart i j| + |A.strictUpperNegPart i j|) * ω₁ j := by
          simp only [Matrix.sub_apply, diagonal_apply_ne _ hij, mul_diagonal, zero_sub, abs_neg,
            abs_mul, abs_of_pos (hω₁ j), hA_abs_off]
        simp only [Fbar, two_smul, Matrix.add_apply, entrywiseAbs_apply, Real.norm_eq_abs,
          hNij, habs_A]
        calc
          α * (|α⁻¹ * ((α - β) * (A.strictLowerNegPart i j * ω₁ j) +
              α * (A.strictUpperNegPart i j * ω₁ j))| +
            (|A.strictLowerNegPart i j| + |A.strictUpperNegPart i j|) * ω₁ j + (G i j + G i j))
              = α * |α⁻¹ * ((α - β) * (A.strictLowerNegPart i j * ω₁ j) +
                  α * (A.strictUpperNegPart i j * ω₁ j))| +
                α * ((|A.strictLowerNegPart i j| + |A.strictUpperNegPart i j|) * ω₁ j) +
                2 * α * G i j := by ring
          _ = _ := by rw [habs_N]
      have htri_N : |(α - β) * (A.strictLowerNegPart i j * ω₁ j) +
          α * (A.strictUpperNegPart i j * ω₁ j)| ≤
          |α - β| * (|A.strictLowerNegPart i j| * ω₁ j) +
            α * (|A.strictUpperNegPart i j| * ω₁ j) := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hα, abs_of_pos (hω₁ j)]
      have hmax_id : β + |α - β| + α = 2 * max α β := by
        rcases le_total α β with hle | hge
        · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_right hle]; ring
        · rw [abs_of_nonneg (sub_nonneg.mpr hge), max_eq_left hge]; ring
      have hGij : 0 ≤ G i j := gainMatrix_isEntrywiseNonneg A (fun k ↦ (hω₂ k).le) hΨ i j
      simp only [diagonal_mul, P_mat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
        smul_eq_mul, mul_zero, zero_sub, mul_neg, mul_sub]
      rw [hH_off, hF_off]
      have hα_le_max : α ≤ max α β := le_max_left α β
      have hrhs_bound : 2 * (A i i * ω₁ i * (max α β * J i j)) ≥
          2 * max α β * (|A.strictLowerNegPart i j| * ω₁ j) +
            2 * α * (|A.strictUpperNegPart i j| * ω₁ j) + 2 * α * G i j := by
        have h1 : A i i * ω₁ i * (max α β * J i j) =
            max α β *
              ((|A.strictLowerNegPart i j| + |A.strictUpperNegPart i j|) * ω₁ j + G i j) := by
          rw [← hJij]; ring
        rw [h1]
        nlinarith [mul_nonneg hU_abs_nn (hω₁ j).le, hGij, hα_le_max]
      calc
        -(2 * (A i i * ω₁ i) * (max α β * J i j))
            = -(2 * (A i i * ω₁ i * (max α β * J i j))) := by ring
        _ ≤ -(2 * max α β * (|A.strictLowerNegPart i j| * ω₁ j) +
              2 * α * (|A.strictUpperNegPart i j| * ω₁ j) + 2 * α * G i j) := by linarith
        _ = -((β + |α - β| + α) * (|A.strictLowerNegPart i j| * ω₁ j) +
              2 * α * (|A.strictUpperNegPart i j| * ω₁ j) + 2 * α * G i j) := by rw [hmax_id]
        _ ≤ -β * (|A.strictLowerNegPart i j| * ω₁ j) -
              (|(α - β) * (A.strictLowerNegPart i j * ω₁ j) +
                α * (A.strictUpperNegPart i j * ω₁ j)| +
                α * ((|A.strictLowerNegPart i j| + |A.strictUpperNegPart i j|) * ω₁ j) +
                2 * α * G i j) := by linarith [htri_N]
  have hHF_Z : (Hbar - Fbar).IsZMatrix := by
    rw [isZMatrix_iff]; intro i j hij
    have hH_nonpos : Hbar i j ≤ 0 := by
      simp only [Hbar, comparisonMatrix_apply_ne _ hij, Matrix.add_apply, diagonal_apply_ne _ hij,
        add_zero, neg_nonpos]
      exact norm_nonneg _
    have hF_nonneg : 0 ≤ Fbar i j := by
      simp only [Fbar, two_smul, Matrix.add_apply, entrywiseAbs_apply]
      have hGij : 0 ≤ G i j := gainMatrix_isEntrywiseNonneg A (fun k ↦ (hω₂ k).le) hΨ i j
      positivity
    simp only [Matrix.sub_apply]
    linarith
  have hαHF_M : (α • (Hbar - Fbar)).IsNonsingularMMatrix := by
    refine isNonsingularMMatrix_of_isZMatrix_of_entrywise_le h2DP_M ?_ hαHF_ge
    rw [isZMatrix_iff]; intro i j hij
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hα.le (hHF_Z.offDiag_nonpos hij)
  have hHF_M : (Hbar - Fbar).IsNonsingularMMatrix := by
    have heq : Hbar - Fbar = α⁻¹ • (α • (Hbar - Fbar)) := by
      rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
    rw [heq]
    exact isNonsingularMMatrix_smul hαHF_M (inv_pos.mpr hα)
  obtain ⟨hu, hρ⟩ := isUnit_and_perronRoot_lt_one_of_comparison_sub hω₂ hdiag_pos hΨ hHF_M
  exact tendsto_nrmIterSeq_of_isPMatrix hA.isPMatrix hsplit hu hω₁ hω₂ hγ hΨ hlip hρ hzStar

end LinearOrderHPlus

section SDDConvergence

open scoped Matrix.Norms.Operator

/-- **Theorem 4.4 (`main.tex:527–630`)**: if `A` is an `H_+`-matrix,
`A = (M + diagonal φ) - (N + diagonal φ)` is an `H`-splitting, `ω₁, ω₂ > 0`, `γ > 0`,
`|ζ(x) - ζ(y)| ≤ Ψ |x - y|` with `Ψ ≥ 0`, `v > 0` makes
`(\langle M_{\Omega_1} + \phi_{\Omega_1} \rangle - |N_{\Omega_1} + \phi_{\Omega_1}|) * diagonal v`
strictly row diagonally dominant, and either
1. `(∀ i, (A * diagonal ω₁) i i ≤ ω₂ i)` and
   `(\langle M_{\Omega_1} + \phi_{\Omega_1} \rangle - |N_{\Omega_1} + \phi_{\Omega_1}| -
     |A| \Psi |A^{-1}| \Omega_2) *ᵥ v > 0`, or
2. `(∀ i, ω₂ i ≤ (A * diagonal ω₁) i i)` and
   `(\Omega_2 - D_{\Omega_1} + \langle M_{\Omega_1} + \phi_{\Omega_1} \rangle -
     |N_{\Omega_1} + \phi_{\Omega_1}| - |A| \Psi |A^{-1}| \Omega_2) *ᵥ v > 0`,
then `nrmIterSeq A M N φ ω₁ ω₂ γ q ζ x₀` converges to the unique solution `zStar` of
`ICP(q, A, ζ)` for any initial vector `x₀`. -/
theorem tendsto_nrmIterSeq_of_isHPlusMatrix_of_sdd_scaling {A M N : Matrix ι ι ℝ}
    (hA : IsHPlusMatrix A) {φ ω₁ ω₂ : ι → ℝ}
    (hHsplit : IsHSplitting A (M + diagonal φ) (N + diagonal φ))
    (hω₁ : ∀ i, 0 < ω₁ i) (hω₂ : ∀ i, 0 < ω₂ i) {γ : ℝ} (hγ : 0 < γ) {q : ι → ℝ}
    {ζ : (ι → ℝ) → (ι → ℝ)} {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.IsEntrywiseNonneg)
    (hlip : ∀ x y i, |(ζ x - ζ y) i| ≤ (Ψ *ᵥ vecAbs (x - y)) i)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hsdd : (((M * diagonal ω₁ + diagonal φ * diagonal ω₁).comparisonMatrix -
      (N * diagonal ω₁ + diagonal φ * diagonal ω₁).entrywiseAbs) *
        diagonal v).IsStrictlyRowDiagDominant)
    (hcond :
      ((∀ i, (A * diagonal ω₁) i i ≤ ω₂ i) ∧
        ∀ i, 0 < (((M * diagonal ω₁ + diagonal φ * diagonal ω₁).comparisonMatrix -
          (N * diagonal ω₁ + diagonal φ * diagonal ω₁).entrywiseAbs -
          A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂) *ᵥ v) i) ∨
      ((∀ i, ω₂ i ≤ (A * diagonal ω₁) i i) ∧
        ∀ i, 0 < ((diagonal ω₂ - A.diagPart * diagonal ω₁ +
          (M * diagonal ω₁ + diagonal φ * diagonal ω₁).comparisonMatrix -
          (N * diagonal ω₁ + diagonal φ * diagonal ω₁).entrywiseAbs -
          A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂) *ᵥ v) i))
    {zStar : ι → ℝ} (hzStar : IsICPSolution A q ζ zStar) :
    (∀ z' : ι → ℝ, IsICPSolution A q ζ z' → z' = zStar) ∧
      ∀ x₀ : ι → ℝ, Tendsto (nrmIterSeq A M N φ ω₁ ω₂ γ q ζ x₀) atTop (nhds zStar) := by
  have hsplit : A = M - N := by
    have h0 := hHsplit.eq_sub
    ext i j
    have hij := congrFun (congrFun h0 i) j
    simp only [Matrix.sub_apply, Matrix.add_apply] at hij ⊢
    linarith
  set Abar : Matrix ι ι ℝ :=
    (M * diagonal ω₁ + diagonal φ * diagonal ω₁).comparisonMatrix -
      (N * diagonal ω₁ + diagonal φ * diagonal ω₁).entrywiseAbs
  have hAbar_eq : Abar =
      ((M + diagonal φ).comparisonMatrix - (N + diagonal φ).entrywiseAbs) * diagonal ω₁ := by
    dsimp only [Abar]
    rw [← add_mul, ← add_mul, comparisonMatrix_mul_diagonal]
    have hnorm : (fun i ↦ ‖ω₁ i‖) = ω₁ := by
      ext i; simp [Real.norm_of_nonneg (hω₁ i).le]
    rw [hnorm, sub_mul]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp [entrywiseAbs_apply, mul_diagonal, abs_of_pos (hω₁ i)]
    · simp [entrywiseAbs_apply, mul_diagonal, hij, abs_of_pos (hω₁ j)]
  have hAbar_M : Abar.IsNonsingularMMatrix := by
    rw [hAbar_eq]; exact isNonsingularMMatrix_mul_diagonal hHsplit.isNonsingularMMatrix hω₁
  have hdiag_pos : ∀ i, 0 < (M * diagonal ω₁ + diagonal φ * diagonal ω₁) i i := fun i ↦ by
    have h1 : 0 < Abar i i := hAbar_M.isPMatrix.diag_pos i
    simp only [Abar, Matrix.sub_apply, comparisonMatrix_apply_self, entrywiseAbs_apply,
      Real.norm_eq_abs, Matrix.add_apply, mul_diagonal, diagonal_apply_eq] at h1
    have ha_eq : M i i - N i i = A i i := by
      have hij := congrFun (congrFun hsplit i) i
      simp only [Matrix.sub_apply] at hij
      linarith
    have hpos : 0 < A i i * ω₁ i := mul_pos (hA.diag_pos i) (hω₁ i)
    have hlin : M i i * ω₁ i + φ i * ω₁ i - (N i i * ω₁ i + φ i * ω₁ i) = A i i * ω₁ i := by
      rw [← ha_eq]; ring
    rcases le_or_gt ((M * diagonal ω₁ + diagonal φ * diagonal ω₁) i i) 0 with hle | hgt
    · have hle' : M i i * ω₁ i + φ i * ω₁ i ≤ 0 := by
        simpa [Matrix.add_apply, mul_diagonal] using hle
      rw [abs_of_nonpos hle'] at h1
      have h1' : 0 < -(M i i * ω₁ i + φ i * ω₁ i) - |N i i * ω₁ i + φ i * ω₁ i| := h1
      linarith [neg_le_abs (N i i * ω₁ i + φ i * ω₁ i), h1', hlin, hpos]
    · exact hgt
  set W : Matrix ι ι ℝ := diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁
  set Hbar : Matrix ι ι ℝ :=
    (M * diagonal ω₁ + diagonal φ * diagonal ω₁).comparisonMatrix + diagonal ω₂
  set Fbar : Matrix ι ι ℝ :=
    (N * diagonal ω₁ + diagonal φ * diagonal ω₁).entrywiseAbs +
      (diagonal ω₂ - A * diagonal ω₁).entrywiseAbs +
      2 • (A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂)
  have hFbar_nn : Fbar.IsEntrywiseNonneg :=
    add_isEntrywiseNonneg
      (add_isEntrywiseNonneg
        (N * diagonal ω₁ + diagonal φ * diagonal ω₁).entrywiseAbs_isEntrywiseNonneg
        (diagonal ω₂ - A * diagonal ω₁).entrywiseAbs_isEntrywiseNonneg)
      (nsmul_isEntrywiseNonneg 2
        (gainMatrix_isEntrywiseNonneg A (fun i ↦ (hω₂ i).le) hΨ))
  have hHbar_Z : Hbar.IsZMatrix :=
    (M * diagonal ω₁ + diagonal φ * diagonal ω₁).comparisonMatrix_isZMatrix.add
      (isZMatrix_diagonal ω₂)
  have hHbar_M : Hbar.IsNonsingularMMatrix :=
    isNonsingularMMatrix_of_isZMatrix_of_entrywise_le hAbar_M hHbar_Z fun i j ↦ by
      simp only [Hbar, Abar, Matrix.add_apply, Matrix.sub_apply]
      have hnn := (N * diagonal ω₁ + diagonal φ * diagonal ω₁).entrywiseAbs_isEntrywiseNonneg i j
      by_cases hij : i = j
      · subst hij; simp only [diagonal_apply_eq]; linarith [hω₂ i]
      · simp only [diagonal_apply_ne _ hij]; linarith
  have hW_comp : W.comparisonMatrix = Hbar := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hpos1 : 0 < (M * diagonal ω₁) i i + (diagonal φ * diagonal ω₁) i i := by
        simpa [Matrix.add_apply] using hdiag_pos i
      have hpos2 : 0 < ω₂ i + (M * diagonal ω₁) i i + (diagonal φ * diagonal ω₁) i i := by
        linarith [hω₂ i]
      simp only [W, Hbar, comparisonMatrix_apply_self, Matrix.add_apply, diagonal_apply_eq,
        Real.norm_eq_abs, abs_of_pos hpos1, abs_of_pos hpos2]
      ring
    · simp only [W, Hbar, comparisonMatrix_apply_ne _ hij, Matrix.add_apply,
        diagonal_apply_ne _ hij, add_zero, zero_add]
  have hW_H : W.IsHMatrix := by rw [isHMatrix_iff, hW_comp]; exact hHbar_M
  have hAbar_le_A : ∀ i j, Abar i j ≤ (A * diagonal ω₁).comparisonMatrix i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      have hAii : A i i = M i i - N i i := by
        have h0 := congrFun (congrFun hsplit i) i
        simpa [Matrix.sub_apply] using h0
      have hpos : 0 < A i i * ω₁ i := mul_pos (hA.diag_pos i) (hω₁ i)
      simp only [Abar, Matrix.sub_apply, comparisonMatrix_apply_self, entrywiseAbs_apply,
        Real.norm_eq_abs, Matrix.add_apply, mul_diagonal, diagonal_apply_eq, abs_of_pos hpos]
      have hlin : (M i i * ω₁ i + φ i * ω₁ i) - (N i i * ω₁ i + φ i * ω₁ i) = A i i * ω₁ i := by
        rw [hAii]; ring
      have habs_sub : |M i i * ω₁ i + φ i * ω₁ i| - |N i i * ω₁ i + φ i * ω₁ i| ≤
          |(M i i * ω₁ i + φ i * ω₁ i) - (N i i * ω₁ i + φ i * ω₁ i)| :=
        abs_sub_abs_le_abs_sub _ _
      rw [hlin, abs_of_pos hpos] at habs_sub
      exact habs_sub
    · have hAij : A i j = M i j - N i j := by
        have h0 := congrFun (congrFun hsplit i) j
        simpa [Matrix.sub_apply] using h0
      simp only [Abar, Matrix.sub_apply, comparisonMatrix_apply_ne _ hij, entrywiseAbs_apply,
        Real.norm_eq_abs, Matrix.add_apply, mul_diagonal, diagonal_apply_ne _ hij, zero_mul,
        add_zero, abs_mul, abs_of_pos (hω₁ j)]
      have habs_tri : |M i j - N i j| ≤ |M i j| + |N i j| := abs_sub _ _
      calc
        -(|M i j| * ω₁ j) - |N i j| * ω₁ j = -((|M i j| + |N i j|) * ω₁ j) := by ring
        _ ≤ -(|M i j - N i j| * ω₁ j) :=
            neg_le_neg (mul_le_mul_of_nonneg_right habs_tri (hω₁ j).le)
        _ = -(|A i j| * ω₁ j) := by rw [hAij]
  set G : Matrix ι ι ℝ := A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂
  have hWFv_pos : ∀ i, 0 < ((Hbar - Fbar) *ᵥ v) i := by
    rcases hcond with ⟨hω₂_ge, hc1⟩ | ⟨hω₂_le, hc2⟩
    · intro i
      have hge : ∀ r c, (2 • (Abar - G)) r c ≤ (Hbar - Fbar) r c := fun r c ↦ by
        by_cases hrc : r = c
        · subst hrc
          have hω₂r : A r r * ω₁ r ≤ ω₂ r := by simpa [mul_diagonal] using hω₂_ge r
          have hArr : 0 < A r r * ω₁ r := mul_pos (hA.diag_pos r) (hω₁ r)
          have hA_diag := hAbar_le_A r r
          simp only [G, Hbar, Fbar, Abar, two_smul, Matrix.sub_apply, Matrix.add_apply,
            comparisonMatrix_apply_self, entrywiseAbs_apply, Real.norm_eq_abs,
            diagonal_apply_eq, mul_diagonal, abs_of_pos hArr,
            abs_of_nonneg (sub_nonneg.mpr hω₂r)] at hA_diag ⊢
          linarith
        · have hA_off := hAbar_le_A r c
          simp only [G, Hbar, Fbar, Abar, two_smul, Matrix.sub_apply, Matrix.add_apply,
            comparisonMatrix_apply_ne _ hrc, entrywiseAbs_apply, Real.norm_eq_abs,
            diagonal_apply_ne _ hrc, mul_diagonal, zero_sub, abs_neg] at hA_off ⊢
          linarith
      have hpos : 0 < ((2 • (Abar - G)) *ᵥ v) i := by
        rw [two_smul, add_mulVec, Pi.add_apply]
        exact add_pos (hc1 i) (hc1 i)
      refine hpos.trans_le (Finset.sum_le_sum fun j _ ↦ ?_)
      exact mul_le_mul_of_nonneg_right (hge i j) (hv j).le
    · intro i
      have hge : ∀ r c, (2 • (diagonal ω₂ - A.diagPart * diagonal ω₁ + Abar - G)) r c ≤
          (Hbar - Fbar) r c := fun r c ↦ by
        by_cases hrc : r = c
        · subst hrc
          have hω₂r : ω₂ r ≤ A r r * ω₁ r := by simpa [mul_diagonal] using hω₂_le r
          have hArr : 0 < A r r * ω₁ r := mul_pos (hA.diag_pos r) (hω₁ r)
          have hA_diag := hAbar_le_A r r
          simp only [G, Hbar, Fbar, Abar, two_smul, Matrix.sub_apply, Matrix.add_apply,
            comparisonMatrix_apply_self, entrywiseAbs_apply, Real.norm_eq_abs,
            diagonal_apply_eq, mul_diagonal, diagPart_apply_eq, abs_of_pos hArr,
            abs_of_nonpos (sub_nonpos.mpr hω₂r)] at hA_diag ⊢
          linarith
        · have hA_off := hAbar_le_A r c
          simp only [G, Hbar, Fbar, Abar, two_smul, Matrix.sub_apply, Matrix.add_apply,
            comparisonMatrix_apply_ne _ hrc, entrywiseAbs_apply, Real.norm_eq_abs,
            diagonal_apply_ne _ hrc, mul_diagonal, diagPart_apply_ne _ hrc, zero_mul,
            zero_sub, abs_neg] at hA_off ⊢
          linarith
      have hpos : 0 < ((2 • (diagonal ω₂ - A.diagPart * diagonal ω₁ + Abar - G)) *ᵥ v) i := by
        have hc2' : 0 < ((diagonal ω₂ - A.diagPart * diagonal ω₁ + Abar - G) *ᵥ v) i := by
          simpa [Abar, G, add_sub_assoc] using hc2 i
        rw [two_smul, add_mulVec, Pi.add_apply]
        exact add_pos hc2' hc2'
      refine hpos.trans_le (Finset.sum_le_sum fun j _ ↦ ?_)
      exact mul_le_mul_of_nonneg_right (hge i j) (hv j).le
  set L : Matrix ι ι ℝ := nrmErrorMatrix A M N φ ω₁ ω₂ Ψ
  have hL_nn := nrmErrorMatrix_isEntrywiseNonneg A M N φ ω₁ (fun i ↦ (hω₂ i).le) hΨ
  have hρ_lt : perronRoot L < 1 := by
    rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
    · rw [perronRoot_eq_zero_of_isEmpty]; exact zero_lt_one
    · let V : Matrix ι ι ℝ := diagonal v
      let Vinv : Matrix ι ι ℝ := diagonal fun i ↦ (v i)⁻¹
      have hVinvV : Vinv * V = 1 := by
        rw [diagonal_mul_diagonal]
        ext i j; by_cases hij : i = j
        · subst hij; simp [(hv i).ne']
        · simp [hij]
      have hVVinv : V * Vinv = 1 := by
        rw [diagonal_mul_diagonal]
        ext i j; by_cases hij : i = j
        · subst hij; simp [(hv i).ne']
        · simp [hij]
      have hV_unit : IsUnit V := isUnit_iff_exists_inv.mpr ⟨Vinv, hVVinv⟩
      have hV_inv_eq : V⁻¹ = Vinv := Matrix.inv_eq_right_inv hVVinv
      have hHbarV_sdd : (Hbar * V).IsStrictlyRowDiagDominant := by
        rw [isStrictlyRowDiagDominant_iff_comparisonMatrix_mulVec_pos]
        intro i
        have hcomp_HV : (Hbar * V).comparisonMatrix = Hbar * V :=
          comparisonMatrix_eq_self_of_isZMatrix (by
            rw [isZMatrix_iff]; intro r c hrc
            simp only [V, mul_diagonal]
            exact mul_nonpos_of_nonpos_of_nonneg (hHbar_Z.offDiag_nonpos hrc) (hv c).le)
            (fun r ↦ by
              simp only [V, mul_diagonal]
              exact mul_nonneg (hHbar_M.isPMatrix.diag_pos r).le (hv r).le)
        rw [hcomp_HV]
        have hsdd_i : 0 < ((Abar * V).comparisonMatrix *ᵥ fun _ ↦ (1 : ℝ)) i :=
          isStrictlyRowDiagDominant_iff_comparisonMatrix_mulVec_pos.mp hsdd i
        have hcomp_AV : (Abar * V).comparisonMatrix = Abar * V :=
          comparisonMatrix_eq_self_of_isZMatrix (by
            rw [isZMatrix_iff]; intro r c hrc
            simp only [V, mul_diagonal]
            exact mul_nonpos_of_nonpos_of_nonneg (hAbar_M.isZMatrix.offDiag_nonpos hrc) (hv c).le)
            (fun r ↦ by
              simp only [V, mul_diagonal]
              exact mul_nonneg (hAbar_M.isPMatrix.diag_pos r).le (hv r).le)
        rw [hcomp_AV] at hsdd_i
        have hle_i : ((Abar * V) *ᵥ fun _ ↦ (1 : ℝ)) i ≤ ((Hbar * V) *ᵥ fun _ ↦ (1 : ℝ)) i := by
          simp only [mulVec, dotProduct, mul_one, V, mul_diagonal]
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hv j).le
          simp only [Hbar, Abar, Matrix.add_apply, Matrix.sub_apply]
          have hnn :=
            (N * diagonal ω₁ + diagonal φ * diagonal ω₁).entrywiseAbs_isEntrywiseNonneg i j
          by_cases hij : i = j
          · subst hij; simp only [diagonal_apply_eq]; linarith [hω₂ i]
          · simp only [diagonal_apply_ne _ hij]; linarith
        exact hsdd_i.trans_le hle_i
      have hWinv_le : ∀ i j, W⁻¹.entrywiseAbs i j ≤ Hbar⁻¹ i j := fun i j ↦ by
        have h := hW_H.entrywiseAbs_inv_le i j
        rwa [hW_comp] at h
      have hLhat_le : ∀ i j, (Vinv * L * V) i j ≤ ((Hbar * V)⁻¹ * (Fbar * V)) i j := by
        intro i j
        have hHV_inv : (Hbar * V)⁻¹ = V⁻¹ * Hbar⁻¹ := Matrix.mul_inv_rev Hbar V
        rw [hHV_inv, hV_inv_eq, Matrix.mul_assoc Vinv Hbar⁻¹ (Fbar * V),
          ← Matrix.mul_assoc Hbar⁻¹ Fbar V]
        simp only [Vinv, V, diagonal_mul, mul_diagonal]
        rw [mul_assoc ((v i)⁻¹)]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (hv j).le)
          (inv_nonneg.mpr (hv i).le)
        dsimp only [L]
        rw [nrmErrorMatrix_def]
        simp only [Matrix.mul_apply]
        exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hWinv_le i k) (hFbar_nn k j)
      have hLhat_nn : (Vinv * L * V).IsEntrywiseNonneg := by
        refine mul_isEntrywiseNonneg (mul_isEntrywiseNonneg ?_ hL_nn)
          (diagonal_isEntrywiseNonneg fun i ↦ (hv i).le)
        exact diagonal_isEntrywiseNonneg fun i ↦ inv_nonneg.mpr (hv i).le
      have hVLV_conj : V⁻¹ * L * V = Vinv * L * V := by rw [hV_inv_eq]
      have hρ_eq : perronRoot L = perronRoot (Vinv * L * V) := by
        rw [← hVLV_conj]
        have heq := perronRoot_conj (A := L) (U := V) hV_unit
        exact heq.symm
      rw [hρ_eq]
      have hnorm_bound :=
        linfty_opNorm_inv_mul_le_of_isStrictlyRowDiagDominant hHbarV_sdd (Fbar * V)
      have hsup_lt : Finset.univ.sup' Finset.univ_nonempty
          (fun i : ι ↦
            ((Fbar * V).entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ)) i /
              ((Hbar * V).comparisonMatrix *ᵥ fun _ ↦ (1 : ℝ)) i) < 1 := by
        rw [Finset.sup'_lt_iff]
        intro i _
        have hden_pos : 0 < ((Hbar * V).comparisonMatrix *ᵥ fun _ ↦ (1 : ℝ)) i :=
          isStrictlyRowDiagDominant_iff_comparisonMatrix_mulVec_pos.mp hHbarV_sdd i
        rw [div_lt_one hden_pos]
        have hcomp_HV : (Hbar * V).comparisonMatrix = Hbar * V :=
          comparisonMatrix_eq_self_of_isZMatrix (by
            rw [isZMatrix_iff]; intro r c hrc
            simp only [V, mul_diagonal]
            exact mul_nonpos_of_nonpos_of_nonneg (hHbar_Z.offDiag_nonpos hrc) (hv c).le)
            (fun r ↦ by
              simp only [V, mul_diagonal]
              exact mul_nonneg (hHbar_M.isPMatrix.diag_pos r).le (hv r).le)
        rw [hcomp_HV]
        have hnum_eq : ((Fbar * V).entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ)) i = (Fbar *ᵥ v) i := by
          simp only [mulVec, dotProduct, mul_one, entrywiseAbs_apply, Real.norm_eq_abs, V,
            mul_diagonal]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hFbar_nn i j), abs_of_pos (hv j)]
        have hden_eq : ((Hbar * V) *ᵥ fun _ ↦ (1 : ℝ)) i = (Hbar *ᵥ v) i := by
          simp only [mulVec, dotProduct, mul_one, V, mul_diagonal]
        rw [hnum_eq, hden_eq]
        have hsub_i := hWFv_pos i
        rw [sub_mulVec, Pi.sub_apply] at hsub_i
        linarith
      have hρ_le_norm : perronRoot (Vinv * L * V) ≤ ‖(Hbar * V)⁻¹ * (Fbar * V)‖ := by
        have h1 : perronRoot (Vinv * L * V) ≤ perronRoot ((Hbar * V)⁻¹ * (Fbar * V)) :=
          perronRoot_le_of_entrywise_le hLhat_nn hLhat_le
        have h2 : perronRoot ((Hbar * V)⁻¹ * (Fbar * V)) ≤ ‖(Hbar * V)⁻¹ * (Fbar * V)‖ := by
          rw [perronRoot_def]
          have hspec :=
            spectralRadius_le_nnNorm (𝕜 := ℂ)
              (((Hbar * V)⁻¹ * (Fbar * V)).map Complex.ofReal)
          have hnorm_map :
              ‖(((Hbar * V)⁻¹ * (Fbar * V)).map Complex.ofReal)‖ ≤
                ‖(Hbar * V)⁻¹ * (Fbar * V)‖ := by
            rw [linfty_opNorm_def, linfty_opNorm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty,
              ← Finset.sup'_eq_sup Finset.univ_nonempty]
            have hrow_nn : ∀ r : ι,
                (∑ c : ι, ‖(((Hbar * V)⁻¹ * (Fbar * V)).map Complex.ofReal) r c‖₊) ≤
                  Finset.univ.sup' Finset.univ_nonempty
                    (fun k : ι ↦ ∑ c : ι, ‖((Hbar * V)⁻¹ * (Fbar * V)) k c‖₊) := by
              intro r
              have hsum : (∑ c : ι, ‖(((Hbar * V)⁻¹ * (Fbar * V)).map Complex.ofReal) r c‖₊) =
                  ∑ c : ι, ‖((Hbar * V)⁻¹ * (Fbar * V)) r c‖₊ := by
                refine Finset.sum_congr rfl fun c _ ↦ ?_
                ext; simp
              rw [hsum]
              exact Finset.le_sup'
                (f := fun k : ι ↦ ∑ c : ι, ‖((Hbar * V)⁻¹ * (Fbar * V)) k c‖₊) (Finset.mem_univ r)
            exact NNReal.coe_le_coe.mpr
              ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun r _ ↦ hrow_nn r)
          have hspec_ne_top :
              spectralRadius ℂ (((Hbar * V)⁻¹ * (Fbar * V)).map Complex.ofReal) ≠ ⊤ :=
            ne_top_of_le_ne_top ENNReal.coe_ne_top hspec
          rw [← ENNReal.toReal_ofReal (norm_nonneg ((Hbar * V)⁻¹ * (Fbar * V)))]
          exact (ENNReal.toReal_le_toReal hspec_ne_top ENNReal.ofReal_ne_top).mpr
            (hspec.trans (by
              rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
              exact ENNReal.ofReal_le_ofReal hnorm_map))
        exact h1.trans h2
      exact (hρ_le_norm.trans hnorm_bound).trans_lt hsup_lt
  exact tendsto_nrmIterSeq_of_isPMatrix
    hA.isPMatrix hsplit hW_H.isUnit hω₁ hω₂ hγ hΨ hlip hρ_lt hzStar

end SDDConvergence

end HPlusConvergence

end Papers.arxiv_2306_03563
