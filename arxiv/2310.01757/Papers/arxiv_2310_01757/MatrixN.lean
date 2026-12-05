module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Montoison, Dominique Orban, Michael
   A. Saunders, "M in A res : An Iterative Solver for Symmetric Linear Systems",
   arXiv:2310.01757, https://arxiv.org/abs/2310.01757, DOI: https://doi.org/10.1137/23m1605454.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01757.Subproblems
public import Papers.arxiv_2310_01757.QrT

/-!
# The Matrix $N_k$, Its QR Factorization, and the $\|A r_k\|$ Estimate

Formalizes Section 4.3 (`Definition of N_k`), Section 4.4 (`QR factorization of N_k`), the
terminal inconsistency vanishing $\zeta_\ell = 0$ of `\label{theorem:zetal}`, and the reflection
annihilation step of `\label{lemma:residual}` in `arXiv:2310.01757`:

- Constructive matrices `minaresN` ($N_k$, $k + 2 \le \ell$), `minaresNPredGrade` ($N_{\ell-1}$),
  and `minaresNGrade` ($N_\ell$), product identities `\eqref{eq:Nk_definition}`, and banded
  submatrix identities `\eqref{eq:Nk}` identifying $N_k$, $N_{\ell-1}$, and $N_\ell$ with leading
  columns of $R^T$.
- Two-reflection-per-column QR sweep on $N_k$: recurrences `\eqref{qr2_formula}` (`qrNMuBar`,
  `qrNGammaHat`, `qrNLambdaHat`, `qrNMuBarBar`, `qrNCos1`, `qrNSin1`, `qrNMuStep`, `qrNCos2`,
  `qrNSin2`, `qrNPhiBar`, `qrNPhi`, `qrNRho`, `qrNMu`), upper three-band factor `qrNU` ($U_k$),
  and orthogonal factors `qrNStepReflect`, `qrNQPrefix`, `qrNQ` ($\widetilde{Q}_k$), and
  `qrNQGrade` ($\widetilde{Q}_\ell = \widetilde{Q}_{\ell-1}$), proving `\eqref{eq:qr_Nk}` and
  invertibility/consistency characterizations.
- Right-hand-side recurrences `\eqref{eq:zk}` (`qrNZetaBarBar`, `qrNZetaBar`, `qrNZetaRing`,
  `qrNZetaStep`, `qrNZeta`, `qrNZ`), Pythagorean decomposition `\eqref{eq:Ar4}`, triangular
  reduction $U_k R_k y_k = z_k$, closed-form $\|A r_k\|$ estimates `\eqref{eq:Ar_estimate}`,
  inconsistency vanishing $\zeta_\ell = 0$, column annihilation for `\label{lemma:residual}`, and
  genuine SPD counterexamples for the index typos in `minares.tex:700, 950`.

## Source correspondence & errata

- `\eqref{eq:Nk_definition}`, `\eqref{eq:Nk}` (`minares.tex:648–703`): `minaresN`,
  `minaresNPredGrade`, `minaresNGrade`, `minaresN_eq_submatrix_transpose_qrTR`,
  `minaresNPredGrade_eq_submatrix_transpose_qrTR`, `minaresNGrade_eq_transpose_qrTR`.
- `\eqref{eq:qr_Nk}`, `\eqref{qr2_formula}` (`minares.tex:709–802`): `qrNMuBar`..`qrNMu`, `qrNU`,
  `qrNStepReflect`, `qrNQPrefix`, `qrNQ`, `qrNQGrade`, `minaresN_eq_qrNQ_mul_embedTopRowsTwo`,
  `minaresNPredGrade_eq_qrNQPrefix_mul_embedTopRows`, `minaresNGrade_eq_qrNQGrade_mul_qrNU`.
- `\eqref{eq:Ar4}`, `\eqref{eq:zk}`, `\eqref{eq:Ar_estimate}`,
  `\label{lemma:residual}` (`minares.tex:806–917, 1275–1277`): `qrNZetaBarBar`..`qrNZ`,
  `qrNU_mul_qrTR_minaresSub1Y`, `qrNU_mul_qrTR_minaresSub2Y`, `qrNU_mul_qrTR_minaresSub3Y`,
  `norm_A_residual_sub1_eq`, `norm_A_residual_sub2_eq`,
  `qrNZeta_pred_grade_eq_zero_of_not_mem_range`,
  `transpose_qrNQ_mul_lanczosRectTridiag_mul_qrTQ_col_last_eq_zero`.
- Source discrepancies (`minares.tex:655, 700, 950`): repaired `minaresNPredGrade`,
  `exists_minaresNPredGrade_bottom_row_ne_zero`, `exists_norm_A_b_ne_zetaBarBar_sq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_01757

open Matrix
open scoped Matrix InnerProductSpace

section Helpers
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma fin_ne_of_val_ne {n : ℕ} {a b : Fin n} (h : (a : ℕ) ≠ (b : ℕ)) : a ≠ b :=
  fun hab ↦ h (congrArg Fin.val hab)
private lemma toEuclideanLin_mul_apply {α β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (M : Matrix α β ℝ) (N : Matrix β γ ℝ) (v : EuclideanSpace ℝ γ) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]
private lemma isUnit_of_mulVec_injective {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : Function.Injective M.mulVec) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet0
  obtain ⟨z, hz_ne, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  exact hz_ne (hM (by rw [hz, mulVec_zero]))
private lemma isUnit_left_of_mul {n : Type*} [Fintype n] [DecidableEq n]
    {M N : Matrix n n ℝ} (h : IsUnit (M * N)) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, det_mul, IsUnit.mul_iff] at h
  exact (Matrix.isUnit_iff_isUnit_det M).mpr h.1
private lemma mul_embedTopRows_one_apply {α : Type*} (k : ℕ) (M : Matrix α (Fin (k + 1)) ℝ)
    (i : α) (j : Fin k) :
    (M * embedTopRows k (1 : Matrix (Fin k) (Fin k) ℝ)) i j = M i j.castSucc := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j.castSucc]
  · rw [embedTopRows_castSucc, Matrix.one_apply_eq, mul_one]
  · intro s _ hs; by_cases hlt : (s : ℕ) < k
    · have hs' : (⟨s, hlt⟩ : Fin k) ≠ j := fun h ↦ hs (Fin.ext (by simpa using congrArg Fin.val h))
      simp [embedTopRows_apply, hlt, Matrix.one_apply_ne hs']
    · simp [embedTopRows_apply, hlt]
  · intro h; exact absurd (Finset.mem_univ _) h
private lemma lanczosRectTridiag_eq_tridiag_castSucc (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (k : ℕ) (i : Fin (k + 1)) (j : Fin k) :
    lanczosRectTridiag A b k i j = lanczosTridiag A b (k + 1) i j.castSucc := by
  simp only [lanczosRectTridiag_def, lanczosTridiag_def, of_apply, Fin.val_castSucc]
  split_ifs with h1 h2 h3 <;> first | rw [h1] | rw [h2] | rw [h3] | rfl
private lemma qrTQPrefix_succ_dim_castSucc (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    {m r : ℕ} (hr : r < m) (i j : Fin m) :
    qrTQPrefix A b (m + 1) r i.castSucc j.castSucc = qrTQPrefix A b m r i j := by
  induction r generalizing j with
  | zero => simp only [qrTQPrefix_zero, Matrix.one_apply, Fin.castSucc_inj]
  | succ r ih =>
    have hr0 : r < m := Nat.lt_of_succ_lt hr
    have hr1 : r + 1 < m + 1 := Nat.lt_succ_of_lt hr
    rw [qrTQPrefix_succ, qrTQPrefix_succ, qrTReflect_of_lt A b hr1, qrTReflect_of_lt A b hr]
    let p : Fin m := ⟨r, hr0⟩; let q : Fin m := ⟨r + 1, hr⟩
    have hpq : p ≠ q := fin_ne_of_val_ne (by dsimp [p, q]; omega)
    have hpq' : p.castSucc ≠ q.castSucc := fun h ↦ hpq (Fin.castSucc_inj.mp h)
    change (qrTQPrefix A b (m + 1) r * symReflect p.castSucc q.castSucc _ _) _ _ = _
    by_cases hjp : j = p
    · subst hjp; rw [mul_symReflect_apply_p hpq', mul_symReflect_apply_p hpq, ih hr0 p, ih hr0 q]
    · by_cases hjq : j = q
      · subst hjq; rw [mul_symReflect_apply_q hpq', mul_symReflect_apply_q hpq, ih hr0 p, ih hr0 q]
      · rw [mul_symReflect_apply_of_ne (fun h ↦ hjp (Fin.castSucc_inj.mp h))
            (fun h ↦ hjq (Fin.castSucc_inj.mp h)),
          mul_symReflect_apply_of_ne hjp hjq, ih hr0 j]
private lemma symOrthoRadius_zero_right_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    symOrthoRadius a 0 = a := by simp [symOrthoRadius_def, Real.sqrt_sq ha]
private lemma symOrthoCos_zero_right_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    symOrthoCos a 0 = 1 := by
  rw [symOrthoCos_def]; split_ifs with h
  · rfl
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm fun h0 ↦ h ⟨h0, rfl⟩)
    simp [Real.sqrt_sq ha, div_self hapos.ne']
private lemma symOrthoSin_zero_right (a : ℝ) : symOrthoSin a 0 = 0 := by simp [symOrthoSin_def]

end Helpers

/-! ### 1. Definition and Banded Structure of $N_k$ (`\eqref{eq:Nk_definition}`, `\eqref{eq:Nk}`) -/

section MatrixN
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The $(k + 2) \times k$ matrix $N_k := T_{k+2,k+1} Q_k \begin{bmatrix} I_k \\ 0 \end{bmatrix}$
for $k \le \ell - 2$ (`\eqref{eq:Nk1}`). -/
def minaresN (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : Matrix (Fin (k + 2)) (Fin k) ℝ :=
  lanczosRectTridiag A b (k + 1) * qrTQ A b k * embedTopRows k (1 : Matrix (Fin k) (Fin k) ℝ)
/-- The $(m + 1) \times m$ penultimate matrix $N_{\ell-1} :=
T_\ell Q_{\ell-1} \begin{bmatrix} I_{\ell-1} \\ 0 \end{bmatrix}$ (repaired `\eqref{eq:Nk2}`). -/
def minaresNPredGrade (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin m) ℝ :=
  lanczosTridiag A b (m + 1) * qrTQ A b m * embedTopRows m (1 : Matrix (Fin m) (Fin m) ℝ)
/-- The $\ell \times \ell$ terminal matrix $N_\ell := T_\ell Q_\ell$ (`\eqref{eq:Nk3}`). -/
def minaresNGrade (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    Matrix (Fin (lanczosGrade A b)) (Fin (lanczosGrade A b)) ℝ :=
  lanczosTridiag A b (lanczosGrade A b) * qrTSqQ A b

theorem minaresN_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    minaresN A b k = lanczosRectTridiag A b (k + 1) * qrTQ A b k *
      embedTopRows k (1 : Matrix (Fin k) (Fin k) ℝ) := by rfl
theorem minaresNPredGrade_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) :
    minaresNPredGrade A b m = lanczosTridiag A b (m + 1) * qrTQ A b m *
      embedTopRows m (1 : Matrix (Fin m) (Fin m) ℝ) := by rfl
theorem minaresNGrade_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    minaresNGrade A b = lanczosTridiag A b (lanczosGrade A b) * qrTSqQ A b := by rfl

/-- Product identity $N_k R_k = T_{k+2,k+1} T_{k+1,k}$ (`\eqref{eq:Nk1}`). -/
@[simp, grind =] theorem minaresN_mul_qrTR (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    minaresN A b k * qrTR A b k = lanczosRectTridiag A b (k + 1) * lanczosRectTridiag A b k := by
  rw [minaresN_def, Matrix.mul_assoc _ (embedTopRows k 1), embedTopRows_one_mul, Matrix.mul_assoc,
    ← lanczosRectTridiag_eq_qrTQ_mul_embedTopRows]
/-- Product identity $N_{\ell-1} R_{\ell-1} = T_\ell T_{\ell,\ell-1}$ (`\eqref{eq:Nk2}`). -/
@[simp, grind =] theorem minaresNPredGrade_mul_qrTR (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (m : ℕ) :
    minaresNPredGrade A b m * qrTR A b m = lanczosTridiag A b (m + 1) * lanczosRectTridiag A b m :=
  by rw [minaresNPredGrade_def, Matrix.mul_assoc _ (embedTopRows m 1), embedTopRows_one_mul,
       Matrix.mul_assoc, ← lanczosRectTridiag_eq_qrTQ_mul_embedTopRows]
/-- Product identity $N_\ell R_\ell = T_\ell^2$ (`\eqref{eq:Nk3}`). -/
theorem minaresNGrade_mul_qrTR {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    minaresNGrade A b * qrTR A b (lanczosGrade A b) =
      lanczosTridiag A b (lanczosGrade A b) ^ 2 := by
  rw [minaresNGrade_def, Matrix.mul_assoc, ← lanczosTridiag_grade_eq_qrTSqQ_mul_qrTR hA hb, sq]

private lemma lanczosRectTridiag_mul_qrTQ_apply (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (k : ℕ) (i : Fin (k + 2)) (s : Fin (k + 1)) :
    (lanczosRectTridiag A b (k + 1) * qrTQ A b k) i s =
      ((qrTQPrefix A b (k + 2) k)ᵀ * lanczosTridiag A b (k + 2)) s.castSucc i := by
  have hsym : ((qrTQPrefix A b (k + 2) k)ᵀ * lanczosTridiag A b (k + 2)) s.castSucc i =
      (lanczosTridiag A b (k + 2) * qrTQPrefix A b (k + 2) k) i s.castSucc := by
    change ((qrTQPrefix A b (k + 2) k)ᵀ * lanczosTridiag A b (k + 2))ᵀ i s.castSucc = _
    rw [transpose_mul, transpose_transpose, (isSymm_lanczosTridiag A b (k + 2)).eq]
  rw [hsym, Matrix.mul_apply, Matrix.mul_apply]; conv_rhs => rw [Fin.sum_univ_castSucc]
  have hlast : qrTQPrefix A b (k + 2) k (Fin.last (k + 1)) s.castSucc = 0 := by
    rw [qrTQPrefix_apply_of_lt_row A b (show k < (Fin.last (k + 1) : ℕ) by simp) s.castSucc]
    exact ite_eq_right_of_eq_false _ _
      (eq_false (fin_ne_of_val_ne (by have := s.isLt; simp; omega)))
  rw [hlast, mul_zero, add_zero]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [lanczosRectTridiag_eq_tridiag_castSucc, qrTQ_def,
    qrTQPrefix_succ_dim_castSucc A b (Nat.lt_succ_self k) t s]

/-- Explicit submatrix identity $N_k = (R_{k+2}^T)_{:, 1:k}$ (`\eqref{eq:Nk}`). -/
theorem minaresN_eq_submatrix_transpose_qrTR (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (k : ℕ) (i : Fin (k + 2)) (j : Fin k) :
    minaresN A b k i j = (qrTR A b (k + 2))ᵀ i ⟨j, by omega⟩ := by
  rw [minaresN_def, mul_embedTopRows_one_apply, lanczosRectTridiag_mul_qrTQ_apply,
    transpose_qrTQPrefix_mul_lanczosTridiag A b (by omega : k < k + 2)]
  have hjlt : (j.castSucc.castSucc : ℕ) < k := j.isLt
  simp only [hjlt, ↓reduceIte, transpose_apply]; exact qrTR_apply_eq_of_val_eq A b rfl rfl
/-- Top-$k$ rows of $N_k$ equal $R_k^T$ (`\eqref{eq:Nk}`). -/
theorem minaresN_apply_of_lt (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ)
    {i : Fin (k + 2)} (hi : (i : ℕ) < k) (j : Fin k) :
    minaresN A b k i j = (qrTR A b k)ᵀ ⟨i, hi⟩ j := by
  rw [minaresN_eq_submatrix_transpose_qrTR, transpose_apply, transpose_apply]
  exact qrTR_apply_eq_of_val_eq A b rfl rfl
/-- Row $k$ of $N_k$ equals $\varepsilon_{k-1} e_{k-1}^T + \gamma_k e_k^T$ (`\eqref{eq:Nk}`). -/
theorem minaresN_apply_row_k (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) (j : Fin k) :
    minaresN A b k ⟨k, by omega⟩ j =
      if (j : ℕ) + 2 = k then qrTEps A b j
      else if (j : ℕ) + 1 = k then qrTGamma A b j else 0 := by
  rw [minaresN_eq_submatrix_transpose_qrTR, transpose_apply, qrTR_apply]; have := j.isLt
  change (if (j : ℕ) = k then _ else if (j : ℕ) + 1 = k then _ else _) = _
  split_ifs <;> first | omega | rfl
/-- Bottom row $k + 1$ of $N_k$ equals $\varepsilon_k e_k^T$ (`\eqref{eq:Nk}`). -/
theorem minaresN_apply_row_succ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) (j : Fin k) :
    minaresN A b k ⟨k + 1, by omega⟩ j = if (j : ℕ) + 1 = k then qrTEps A b j else 0 := by
  rw [minaresN_eq_submatrix_transpose_qrTR, transpose_apply, qrTR_apply]; have := j.isLt
  change (if (j : ℕ) = k + 1 then _ else if (j : ℕ) + 1 = k + 1 then _
    else if (j : ℕ) + 2 = k + 1 then qrTEps A b j else 0) = _
  split_ifs <;> first | omega | rfl
/-- Explicit submatrix identity $N_{\ell-1} = (R_\ell^T)_{:, 1:\ell-1}$ (`\eqref{eq:Nk}`). -/
theorem minaresNPredGrade_eq_submatrix_transpose_qrTR (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (m : ℕ) (i : Fin (m + 1)) (j : Fin m) :
    minaresNPredGrade A b m i j = (qrTR A b (m + 1))ᵀ i ⟨j, by omega⟩ := by
  rw [minaresNPredGrade_def, mul_embedTopRows_one_apply, qrTQ_def]
  have hsym : (lanczosTridiag A b (m + 1) * qrTQPrefix A b (m + 1) m) i j.castSucc =
      ((qrTQPrefix A b (m + 1) m)ᵀ * lanczosTridiag A b (m + 1)) j.castSucc i := by
    change _ = ((qrTQPrefix A b (m + 1) m)ᵀ * lanczosTridiag A b (m + 1))ᵀ i j.castSucc
    rw [transpose_mul, transpose_transpose, (isSymm_lanczosTridiag A b (m + 1)).eq]
  rw [hsym, transpose_qrTQPrefix_mul_lanczosTridiag A b (Nat.lt_succ_self m) j.castSucc i]
  have hjlt : (j.castSucc : ℕ) < m := j.isLt
  simp only [hjlt, ↓reduceIte, transpose_apply]; exact qrTR_apply_eq_of_val_eq A b rfl rfl
/-- Top-$m$ rows of $N_{\ell-1}$ equal $R_{\ell-1}^T$ (`\eqref{eq:Nk}`). -/
theorem minaresNPredGrade_apply_of_lt (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ)
    {i : Fin (m + 1)} (hi : (i : ℕ) < m) (j : Fin m) :
    minaresNPredGrade A b m i j = (qrTR A b m)ᵀ ⟨i, hi⟩ j := by
  rw [minaresNPredGrade_eq_submatrix_transpose_qrTR, transpose_apply, transpose_apply]
  exact qrTR_apply_eq_of_val_eq A b rfl rfl
/-- Bottom row of $N_{\ell-1}$ equals $\varepsilon_{\ell-2} e_{\ell-2}^T +
\gamma_{\ell-1} e_{\ell-1}^T$ (repaired `\eqref{eq:Nk}`, `minares.tex:700`). -/
theorem minaresNPredGrade_apply_last (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ)
    (j : Fin m) :
    minaresNPredGrade A b m (Fin.last m) j =
      if (j : ℕ) + 2 = m then qrTEps A b j else if (j : ℕ) + 1 = m then qrTGamma A b j else 0 := by
  rw [minaresNPredGrade_eq_submatrix_transpose_qrTR, transpose_apply, qrTR_apply]; have := j.isLt
  change (if (j : ℕ) = m then _ else if (j : ℕ) + 1 = m then qrTGamma A b j
    else if (j : ℕ) + 2 = m then qrTEps A b j else 0) = _
  split_ifs <;> first | omega | rfl
/-- Terminal identity $N_\ell = R_\ell^T$ at grade $\ell$ (`\eqref{eq:Nk}`). -/
theorem minaresNGrade_eq_transpose_qrTR {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    minaresNGrade A b = (qrTR A b (lanczosGrade A b))ᵀ :=
  lanczosTridiag_grade_mul_qrTSqQ hA hb

end MatrixN

/-! ### 2. QR Factorization of $N_k$ (`\eqref{eq:qr_Nk}`, `\eqref{qr2_formula}`) -/

section QrN
variable {I : Type*} [Fintype I] [DecidableEq I]

private def qrNAux (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) : ℕ → ℝ × ℝ × ℝ
  | 0 => (qrTLambda A b 0, qrTGamma A b 0, qrTLambda A b 1)
  | j + 1 =>
    let st := qrNAux A b j
    let mbb := symOrthoRadius st.1 st.2.1
    let ct1 := symOrthoCos st.1 st.2.1
    let st1 := symOrthoSin st.1 st.2.1
    let ct2 := symOrthoCos mbb (qrTEps A b j)
    let st2 := symOrthoSin mbb (qrTEps A b j)
    (-ct1 * st.2.2,
     st2 * (st1 * st.2.2) - ct2 * qrTGamma A b (j + 1),
     -ct2 * qrTLambda A b (j + 2))

/-- Provisional diagonal scalar $\bar{\mu}_{j+1}$ (`minares.tex:721, 793`, 0-based `j`). -/
def qrNMuBar (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (j : ℕ) : ℝ := (qrNAux A b j).1
/-- Provisional first-subdiagonal scalar $\hat{\gamma}_{j+1}$ (`minares.tex:721, 795`). -/
def qrNGammaHat (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (j : ℕ) : ℝ := (qrNAux A b j).2.1
/-- Provisional diagonal scalar $\hat{\lambda}_{j+1}$ (`minares.tex:721, 797`). -/
def qrNLambdaHat (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) : ℕ → ℝ
  | 0 => qrTLambda A b 0 | j + 1 => (qrNAux A b j).2.2
/-- Intermediate diagonal radius $\bar{\bar{\mu}}_{j+1}$ (`minares.tex:772`). -/
def qrNMuBarBar (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (j : ℕ) : ℝ :=
  symOrthoRadius (qrNMuBar A b j) (qrNGammaHat A b j)
/-- First step-`j` reflection cosine $\tilde{c}_{2j+1}$ (`minares.tex:774`). -/
def qrNCos1 (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (j : ℕ) : ℝ :=
  symOrthoCos (qrNMuBar A b j) (qrNGammaHat A b j)
/-- First step-`j` reflection sine $\tilde{s}_{2j+1}$ (`minares.tex:776`). -/
def qrNSin1 (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (j : ℕ) : ℝ :=
  symOrthoSin (qrNMuBar A b j) (qrNGammaHat A b j)
/-- Unconditional two-reflection radius $\sqrt{\bar{\bar{\mu}}_{j+1}^2 + \varepsilon_{j+1}^2}$. -/
def qrNMuStep (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (j : ℕ) : ℝ :=
  symOrthoRadius (qrNMuBarBar A b j) (qrTEps A b j)
/-- Second step-`j` reflection cosine $\tilde{c}_{2j+2}$ (`minares.tex:781`). -/
def qrNCos2 (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (j : ℕ) : ℝ :=
  symOrthoCos (qrNMuBarBar A b j) (qrTEps A b j)
/-- Second step-`j` reflection sine $\tilde{s}_{2j+2}$ (`minares.tex:783`). -/
def qrNSin2 (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (j : ℕ) : ℝ :=
  symOrthoSin (qrNMuBarBar A b j) (qrTEps A b j)
/-- Intermediate superdiagonal scalar $\bar{\phi}_{j+1}$ (`minares.tex:792`). -/
def qrNPhiBar (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (j : ℕ) : ℝ :=
  qrNSin1 A b j * qrNLambdaHat A b (j + 1)
/-- First superdiagonal entry $\phi_{j+1}$ of $U_k$ (`minares.tex:794, 799`). -/
def qrNPhi (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (j : ℕ) : ℝ :=
  qrNCos2 A b j * qrNPhiBar A b j + qrNSin2 A b j * qrTGamma A b (j + 1)
/-- Second superdiagonal entry $\rho_{j+1}$ of $U_k$ (`minares.tex:796`). -/
def qrNRho (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (j : ℕ) : ℝ :=
  qrNSin2 A b j * qrTLambda A b (j + 2)
/-- Diagonal entry $\mu_{j+1}$ of $U_k$ (`minares.tex:779, 798, 800`, 0-based `j`). -/
def qrNMu (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (j : ℕ) : ℝ :=
  if j + 1 = lanczosGrade A b then qrNMuBar A b j else qrNMuStep A b j

section
variable (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)

@[simp, grind =] theorem qrNMuBar_zero : qrNMuBar A b 0 = qrTLambda A b 0 := by rfl
@[simp, grind =] theorem qrNGammaHat_zero : qrNGammaHat A b 0 = qrTGamma A b 0 := by rfl
@[simp, grind =] theorem qrNLambdaHat_zero : qrNLambdaHat A b 0 = qrTLambda A b 0 := by rfl
@[simp, grind =] theorem qrNLambdaHat_one : qrNLambdaHat A b 1 = qrTLambda A b 1 := by rfl
theorem qrNMuBarBar_def (j : ℕ) :
    qrNMuBarBar A b j = symOrthoRadius (qrNMuBar A b j) (qrNGammaHat A b j) := by rfl
theorem qrNCos1_def (j : ℕ) :
    qrNCos1 A b j = symOrthoCos (qrNMuBar A b j) (qrNGammaHat A b j) := by rfl
theorem qrNSin1_def (j : ℕ) :
    qrNSin1 A b j = symOrthoSin (qrNMuBar A b j) (qrNGammaHat A b j) := by rfl
theorem qrNMuStep_def (j : ℕ) :
    qrNMuStep A b j = symOrthoRadius (qrNMuBarBar A b j) (qrTEps A b j) := by rfl
theorem qrNCos2_def (j : ℕ) :
    qrNCos2 A b j = symOrthoCos (qrNMuBarBar A b j) (qrTEps A b j) := by rfl
theorem qrNSin2_def (j : ℕ) :
    qrNSin2 A b j = symOrthoSin (qrNMuBarBar A b j) (qrTEps A b j) := by rfl
theorem qrNPhiBar_def (j : ℕ) : qrNPhiBar A b j = qrNSin1 A b j * qrNLambdaHat A b (j + 1) := by rfl
theorem qrNPhi_def (j : ℕ) :
    qrNPhi A b j = qrNCos2 A b j * qrNPhiBar A b j + qrNSin2 A b j * qrTGamma A b (j + 1) := by rfl
theorem qrNRho_def (j : ℕ) : qrNRho A b j = qrNSin2 A b j * qrTLambda A b (j + 2) := by rfl
theorem qrNMu_def (j : ℕ) :
    qrNMu A b j = if j + 1 = lanczosGrade A b then qrNMuBar A b j else qrNMuStep A b j := by rfl
@[simp, grind =] theorem qrNMuBar_succ (j : ℕ) :
    qrNMuBar A b (j + 1) = -qrNCos1 A b j * qrNLambdaHat A b (j + 1) := by rfl
@[simp, grind =] theorem qrNGammaHat_succ (j : ℕ) :
    qrNGammaHat A b (j + 1) =
      qrNSin2 A b j * qrNPhiBar A b j - qrNCos2 A b j * qrTGamma A b (j + 1) := by rfl
@[simp, grind =] theorem qrNLambdaHat_add_two (j : ℕ) :
    qrNLambdaHat A b (j + 2) = -qrNCos2 A b j * qrTLambda A b (j + 2) := by rfl
theorem qrNMu_of_ne_grade {j : ℕ} (hj : j + 1 ≠ lanczosGrade A b) :
    qrNMu A b j = qrNMuStep A b j := by simp [qrNMu, hj]
theorem qrNMu_of_succ_eq_grade {j : ℕ} (hj : j + 1 = lanczosGrade A b) :
    qrNMu A b j = qrNMuBar A b j := by simp [qrNMu, hj]
@[simp, grind =] theorem qrNCos1_sq_add_qrNSin1_sq (j : ℕ) :
    qrNCos1 A b j ^ 2 + qrNSin1 A b j ^ 2 = 1 := symOrthoCos_sq_add_symOrthoSin_sq _ _
@[simp, grind =] theorem qrNCos1_mul_add_qrNSin1_mul (j : ℕ) :
    qrNCos1 A b j * qrNMuBar A b j + qrNSin1 A b j * qrNGammaHat A b j = qrNMuBarBar A b j :=
  symOrthoCos_mul_add_symOrthoSin_mul _ _
@[simp, grind =] theorem qrNSin1_mul_sub_qrNCos1_mul (j : ℕ) :
    qrNSin1 A b j * qrNMuBar A b j - qrNCos1 A b j * qrNGammaHat A b j = 0 :=
  symOrthoSin_mul_sub_symOrthoCos_mul _ _
@[simp, grind =] theorem qrNCos2_sq_add_qrNSin2_sq (j : ℕ) :
    qrNCos2 A b j ^ 2 + qrNSin2 A b j ^ 2 = 1 := symOrthoCos_sq_add_symOrthoSin_sq _ _
@[simp, grind =] theorem qrNCos2_mul_add_qrNSin2_mul (j : ℕ) :
    qrNCos2 A b j * qrNMuBarBar A b j + qrNSin2 A b j * qrTEps A b j = qrNMuStep A b j :=
  symOrthoCos_mul_add_symOrthoSin_mul _ _
@[simp, grind =] theorem qrNSin2_mul_sub_qrNCos2_mul (j : ℕ) :
    qrNSin2 A b j * qrNMuBarBar A b j - qrNCos2 A b j * qrTEps A b j = 0 :=
  symOrthoSin_mul_sub_symOrthoCos_mul _ _
theorem qrNMuBarBar_nonneg (j : ℕ) : 0 ≤ qrNMuBarBar A b j := symOrthoRadius_nonneg _ _
theorem qrNMuStep_nonneg (j : ℕ) : 0 ≤ qrNMuStep A b j := symOrthoRadius_nonneg _ _

theorem qrNCos1_mul_qrNMuBarBar (j : ℕ) : qrNCos1 A b j * qrNMuBarBar A b j = qrNMuBar A b j := by
  linear_combination -qrNCos1 A b j * qrNCos1_mul_add_qrNSin1_mul A b j -
    qrNSin1 A b j * qrNSin1_mul_sub_qrNCos1_mul A b j +
    qrNMuBar A b j * qrNCos1_sq_add_qrNSin1_sq A b j

theorem qrNSin1_mul_qrNMuBarBar (j : ℕ) :
    qrNSin1 A b j * qrNMuBarBar A b j = qrNGammaHat A b j := by
  linear_combination -qrNSin1 A b j * qrNCos1_mul_add_qrNSin1_mul A b j +
    qrNCos1 A b j * qrNSin1_mul_sub_qrNCos1_mul A b j +
    qrNGammaHat A b j * qrNCos1_sq_add_qrNSin1_sq A b j

end

theorem qrNCos2_eq_one_of_add_two_eq_grade {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {j : ℕ} (hj : j + 2 = lanczosGrade A b) :
    qrNCos2 A b j = 1 := by
  rw [qrNCos2_def, qrTEps_eq_zero_of_add_two_eq_grade hA hb hj]
  exact symOrthoCos_zero_right_of_nonneg (qrNMuBarBar_nonneg A b j)

theorem qrNSin2_eq_zero_of_add_two_eq_grade {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {j : ℕ} (hj : j + 2 = lanczosGrade A b) :
    qrNSin2 A b j = 0 := by
  rw [qrNSin2_def, qrTEps_eq_zero_of_add_two_eq_grade hA hb hj, symOrthoSin_zero_right]

/-- Boundary simplification $\mu_{\ell-1} = \bar{\bar{\mu}}_{\ell-1}$ (`minares.tex:798`). -/
theorem qrNMu_eq_qrNMuBarBar_of_add_two_eq_grade {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {j : ℕ} (hj : j + 2 = lanczosGrade A b) :
    qrNMu A b j = qrNMuBarBar A b j := by
  rw [qrNMu_of_ne_grade A b (by omega), qrNMuStep_def, qrTEps_eq_zero_of_add_two_eq_grade hA hb hj]
  exact symOrthoRadius_zero_right_of_nonneg (qrNMuBarBar_nonneg A b j)

/-- Boundary simplification $\phi_{\ell-1} = \bar{\phi}_{\ell-1}$ (`minares.tex:799`). -/
theorem qrNPhi_eq_qrNPhiBar_of_add_two_eq_grade {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {j : ℕ} (hj : j + 2 = lanczosGrade A b) :
    qrNPhi A b j = qrNPhiBar A b j := by
  rw [qrNPhi_def, qrNCos2_eq_one_of_add_two_eq_grade hA hb hj,
    qrNSin2_eq_zero_of_add_two_eq_grade hA hb hj]; ring

/-- Upper three-band triangular factor $U_k$ of $N_k$ (`\eqref{eq:qr_Nk}`). -/
def qrNU (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  of fun (i j : Fin k) ↦
    if (i : ℕ) = (j : ℕ) then qrNMu A b i
    else if (i : ℕ) + 1 = (j : ℕ) then qrNPhi A b i
    else if (i : ℕ) + 2 = (j : ℕ) then qrNRho A b i else 0

section
variable (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)

theorem qrNU_def (k : ℕ) : qrNU A b k = of fun (i j : Fin k) ↦
    if (i : ℕ) = (j : ℕ) then qrNMu A b i else if (i : ℕ) + 1 = (j : ℕ) then qrNPhi A b i
    else if (i : ℕ) + 2 = (j : ℕ) then qrNRho A b i else 0 := by rfl
theorem qrNU_apply (k : ℕ) (i j : Fin k) : qrNU A b k i j =
    if (i : ℕ) = (j : ℕ) then qrNMu A b i else if (i : ℕ) + 1 = (j : ℕ) then qrNPhi A b i
    else if (i : ℕ) + 2 = (j : ℕ) then qrNRho A b i else 0 := by rfl
@[simp, grind =] theorem qrNU_apply_self (k : ℕ) (i : Fin k) : qrNU A b k i i = qrNMu A b i := by
  simp [qrNU]
@[simp, grind =] theorem qrNU_apply_superdiag (k : ℕ) {i j : Fin k} (hij : (i : ℕ) + 1 = (j : ℕ)) :
    qrNU A b k i j = qrNPhi A b i := by rw [qrNU_apply]; split_ifs <;> first | rfl | omega
@[simp, grind =] theorem qrNU_apply_superdiag2 (k : ℕ) {i j : Fin k}
    (hij : (i : ℕ) + 2 = (j : ℕ)) : qrNU A b k i j = qrNRho A b i := by
  rw [qrNU_apply]; split_ifs <;> first | rfl | omega
@[simp, grind =] theorem qrNU_apply_of_lt (k : ℕ) {i j : Fin k} (hij : (j : ℕ) < (i : ℕ)) :
    qrNU A b k i j = 0 := by rw [qrNU_apply]; split_ifs <;> first | rfl | omega
theorem qrNU_apply_of_gt_add_two (k : ℕ) {i j : Fin k} (hij : (i : ℕ) + 2 < (j : ℕ)) :
    qrNU A b k i j = 0 := by rw [qrNU_apply]; split_ifs <;> first | rfl | omega
theorem qrNU_apply_eq_of_val_eq {k m : ℕ} {i j : Fin k} {i' j' : Fin m} (hi : (i : ℕ) = (i' : ℕ))
    (hj : (j : ℕ) = (j' : ℕ)) : qrNU A b k i j = qrNU A b m i' j' := by
  simp only [qrNU_apply, hi, hj]
theorem qrNU_blockTriangular (k : ℕ) : (qrNU A b k).BlockTriangular id :=
  fun _ _ hij ↦ qrNU_apply_of_lt A b k hij
@[simp, grind =] theorem det_qrNU (k : ℕ) : (qrNU A b k).det = ∏ i : Fin k, qrNMu A b i := by
  rw [det_of_isUpperTriangular (qrNU_blockTriangular A b k)]; simp
theorem isUnit_qrNU_iff (k : ℕ) : IsUnit (qrNU A b k) ↔ ∀ i : Fin k, qrNMu A b i ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_qrNU, Finset.prod_ne_zero_iff]; simp

end

/-- Vertical block embedding $\begin{bmatrix} M \\ 0 \end{bmatrix} \in
M_{(k+2) \times k}(\mathbb{R})$ padding $M$ with two zero bottom rows (`\eqref{eq:qr_Nk}`). -/
def embedTopRowsTwo (k : ℕ) (M : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin (k + 2)) (Fin k) ℝ :=
  of fun (i : Fin (k + 2)) (j : Fin k) ↦ if h : (i : ℕ) < k then M ⟨i, h⟩ j else 0

theorem embedTopRowsTwo_def (k : ℕ) (M : Matrix (Fin k) (Fin k) ℝ) :
    embedTopRowsTwo k M =
      of fun (i : Fin (k + 2)) (j : Fin k) ↦ if h : (i : ℕ) < k then M ⟨i, h⟩ j else 0 := by rfl
theorem embedTopRowsTwo_apply (k : ℕ) (M : Matrix (Fin k) (Fin k) ℝ) (i : Fin (k + 2))
    (j : Fin k) : embedTopRowsTwo k M i j = if h : (i : ℕ) < k then M ⟨i, h⟩ j else 0 := by rfl
@[grind =] theorem embedTopRowsTwo_one_mul (k : ℕ) (M : Matrix (Fin k) (Fin k) ℝ) :
    embedTopRowsTwo k 1 * M = embedTopRowsTwo k M := by
  ext i j; rw [Matrix.mul_apply, embedTopRowsTwo_apply]; split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp [embedTopRowsTwo_apply, hi]
    · intro s _ hs; simp [embedTopRowsTwo_apply, hi, Matrix.one_apply_ne hs.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [embedTopRowsTwo_apply, hi]
@[simp, grind =] theorem embedTopRowsTwo_mul_eq (k : ℕ) (M N : Matrix (Fin k) (Fin k) ℝ) :
    embedTopRowsTwo k M * N = embedTopRowsTwo k (M * N) := by
  rw [← embedTopRowsTwo_one_mul k M, Matrix.mul_assoc, embedTopRowsTwo_one_mul]
theorem embedTopRows_mul_eq (k : ℕ) (M N : Matrix (Fin k) (Fin k) ℝ) :
    embedTopRows k M * N = embedTopRows k (M * N) := by
  rw [← embedTopRows_one_mul k M, Matrix.mul_assoc, embedTopRows_one_mul]

private def qrNReflect1 (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m r : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  if h : r + 1 < m then symReflect ⟨r, by omega⟩ ⟨r + 1, h⟩ (qrNCos1 A b r) (qrNSin1 A b r) else 1
private def qrNReflect2 (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m r : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  if h : r + 2 < m then symReflect ⟨r, by omega⟩ ⟨r + 2, h⟩ (qrNCos2 A b r) (qrNSin2 A b r) else 1

/-- Combined step-`r` reflection pair $\widetilde{Q}_{r+2, r+1} \widetilde{Q}_{r+3, r+1}$. -/
def qrNStepReflect (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m r : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (if h : r + 1 < m then
      symReflect ⟨r, by omega⟩ ⟨r + 1, h⟩ (qrNCos1 A b r) (qrNSin1 A b r) else 1) *
    (if h : r + 2 < m then
      symReflect ⟨r, by omega⟩ ⟨r + 2, h⟩ (qrNCos2 A b r) (qrNSin2 A b r) else 1)

theorem qrNStepReflect_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m r : ℕ) :
    qrNStepReflect A b m r =
      (if h : r + 1 < m then
          symReflect ⟨r, by omega⟩ ⟨r + 1, h⟩ (qrNCos1 A b r) (qrNSin1 A b r) else 1) *
        (if h : r + 2 < m then
          symReflect ⟨r, by omega⟩ ⟨r + 2, h⟩ (qrNCos2 A b r) (qrNSin2 A b r) else 1) := by rfl

private lemma qrNStepReflect_eq_mul (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m r : ℕ) :
    qrNStepReflect A b m r = qrNReflect1 A b m r * qrNReflect2 A b m r := rfl
private lemma transpose_qrNReflect1 (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m r : ℕ) :
    (qrNReflect1 A b m r)ᵀ = qrNReflect1 A b m r := by
  dsimp [qrNReflect1]; split_ifs with h
  · exact (isSymm_symReflect (Fin.ne_of_lt (by simp [Fin.lt_def])) _ _).eq
  · exact transpose_one
private lemma transpose_qrNReflect2 (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m r : ℕ) :
    (qrNReflect2 A b m r)ᵀ = qrNReflect2 A b m r := by
  dsimp [qrNReflect2]; split_ifs with h
  · exact (isSymm_symReflect (Fin.ne_of_lt (by simp [Fin.lt_def])) _ _).eq
  · exact transpose_one
private lemma qrNReflect1_mem_unitaryGroup (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m r : ℕ) :
    qrNReflect1 A b m r ∈ unitaryGroup (Fin m) ℝ := by
  dsimp [qrNReflect1]; split_ifs with h
  · exact symReflect_mem_unitaryGroup (Fin.ne_of_lt (by simp [Fin.lt_def]))
      (qrNCos1_sq_add_qrNSin1_sq A b r)
  · exact one_mem _
private lemma qrNReflect2_mem_unitaryGroup (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m r : ℕ) :
    qrNReflect2 A b m r ∈ unitaryGroup (Fin m) ℝ := by
  dsimp [qrNReflect2]; split_ifs with h
  · exact symReflect_mem_unitaryGroup (Fin.ne_of_lt (by simp [Fin.lt_def]))
      (qrNCos2_sq_add_qrNSin2_sq A b r)
  · exact one_mem _

theorem qrNStepReflect_mem_unitaryGroup (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m r : ℕ) :
    qrNStepReflect A b m r ∈ unitaryGroup (Fin m) ℝ :=
  mul_mem (qrNReflect1_mem_unitaryGroup A b m r) (qrNReflect2_mem_unitaryGroup A b m r)

/-- Prefix product of the first `r` column-elimination reflection pairs in ambient dimension `m`. -/
def qrNQPrefix (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) : ℕ → Matrix (Fin m) (Fin m) ℝ
  | 0 => 1 | r + 1 => qrNQPrefix A b m r * qrNStepReflect A b m r

section
variable (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)

@[simp, grind =] theorem qrNQPrefix_zero (m : ℕ) : qrNQPrefix A b m 0 = 1 := by rfl
@[simp, grind =] theorem qrNQPrefix_succ (m r : ℕ) :
    qrNQPrefix A b m (r + 1) = qrNQPrefix A b m r * qrNStepReflect A b m r := by rfl
private lemma qrNQPrefix_eq_of_eq (m : ℕ) {r₁ r₂ : ℕ} (h : r₁ = r₂) :
    qrNQPrefix A b m r₁ = qrNQPrefix A b m r₂ := congrArg (qrNQPrefix A b m) h
private lemma transpose_qrNQPrefix_succ (m r : ℕ) : (qrNQPrefix A b m (r + 1))ᵀ =
    qrNReflect2 A b m r * (qrNReflect1 A b m r * (qrNQPrefix A b m r)ᵀ) := by
  rw [qrNQPrefix_succ, qrNStepReflect_eq_mul, transpose_mul, transpose_mul,
    transpose_qrNReflect1, transpose_qrNReflect2, Matrix.mul_assoc]
theorem qrNQPrefix_mem_unitaryGroup (m r : ℕ) : qrNQPrefix A b m r ∈ unitaryGroup (Fin m) ℝ := by
  induction r with
  | zero => exact one_mem _
  | succ r ih => exact mul_mem ih (qrNStepReflect_mem_unitaryGroup A b m r)
@[simp, grind =] theorem transpose_qrNQPrefix_mul_self (m r : ℕ) :
    (qrNQPrefix A b m r)ᵀ * qrNQPrefix A b m r = 1 := by
  simpa only [mem_unitaryGroup_iff', star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] using qrNQPrefix_mem_unitaryGroup A b m r
@[simp, grind =] theorem qrNQPrefix_mul_transpose_self (m r : ℕ) :
    qrNQPrefix A b m r * (qrNQPrefix A b m r)ᵀ = 1 := by
  simpa only [mem_unitaryGroup_iff, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] using qrNQPrefix_mem_unitaryGroup A b m r
@[simp, grind =] theorem norm_qrNQPrefix_toEuclideanLin (m r : ℕ) (v : EuclideanSpace ℝ (Fin m)) :
    ‖(qrNQPrefix A b m r).toEuclideanLin v‖ = ‖v‖ :=
  (IsUnitaryCols.of_mem_unitaryGroup (qrNQPrefix_mem_unitaryGroup A b m r)).norm_toEuclideanLin v
@[simp, grind =] theorem norm_transpose_qrNQPrefix_toEuclideanLin (m r : ℕ)
    (v : EuclideanSpace ℝ (Fin m)) : ‖(qrNQPrefix A b m r)ᵀ.toEuclideanLin v‖ = ‖v‖ :=
  (IsUnitaryCols.of_mem_unitaryGroup (transpose_mem_unitaryGroup_iff.mpr
    (qrNQPrefix_mem_unitaryGroup A b m r))).norm_toEuclideanLin v

end

/-- Orthogonal factor $\widetilde{Q}_k$ of the QR factorization of $N_k$ for $k \le \ell - 2$. -/
def qrNQ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := qrNQPrefix A b (k + 2) k

/-- Terminal orthogonal factor $\widetilde{Q}_\ell = \widetilde{Q}_{\ell-1}$ (`minares.tex:720`). -/
def qrNQGrade (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    Matrix (Fin (lanczosGrade A b)) (Fin (lanczosGrade A b)) ℝ :=
  qrNQPrefix A b (lanczosGrade A b) (lanczosGrade A b - 1)

section
variable (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)

theorem qrNQ_def (k : ℕ) : qrNQ A b k = qrNQPrefix A b (k + 2) k := by rfl
@[simp, grind =] theorem qrNQ_zero : qrNQ A b 0 = 1 := by rfl
theorem qrNQ_mem_unitaryGroup (k : ℕ) : qrNQ A b k ∈ unitaryGroup (Fin (k + 2)) ℝ :=
  qrNQPrefix_mem_unitaryGroup A b (k + 2) k
@[simp, grind =] theorem transpose_qrNQ_mul_self (k : ℕ) : (qrNQ A b k)ᵀ * qrNQ A b k = 1 :=
  transpose_qrNQPrefix_mul_self A b (k + 2) k
@[simp, grind =] theorem qrNQ_mul_transpose_self (k : ℕ) : qrNQ A b k * (qrNQ A b k)ᵀ = 1 :=
  qrNQPrefix_mul_transpose_self A b (k + 2) k
@[simp, grind =] theorem norm_qrNQ_toEuclideanLin (k : ℕ) (v : EuclideanSpace ℝ (Fin (k + 2))) :
    ‖(qrNQ A b k).toEuclideanLin v‖ = ‖v‖ := norm_qrNQPrefix_toEuclideanLin A b (k + 2) k v
@[simp, grind =] theorem norm_transpose_qrNQ_toEuclideanLin (k : ℕ)
    (v : EuclideanSpace ℝ (Fin (k + 2))) : ‖(qrNQ A b k)ᵀ.toEuclideanLin v‖ = ‖v‖ :=
  norm_transpose_qrNQPrefix_toEuclideanLin A b (k + 2) k v
theorem qrNQGrade_def :
    qrNQGrade A b = qrNQPrefix A b (lanczosGrade A b) (lanczosGrade A b - 1) := by rfl
theorem qrNQGrade_mem_unitaryGroup : qrNQGrade A b ∈ unitaryGroup (Fin (lanczosGrade A b)) ℝ :=
  qrNQPrefix_mem_unitaryGroup A b _ _
@[simp, grind =] theorem transpose_qrNQGrade_mul_self : (qrNQGrade A b)ᵀ * qrNQGrade A b = 1 :=
  transpose_qrNQPrefix_mul_self A b _ _
@[simp, grind =] theorem qrNQGrade_mul_transpose_self : qrNQGrade A b * (qrNQGrade A b)ᵀ = 1 :=
  qrNQPrefix_mul_transpose_self A b _ _
@[simp, grind =] theorem norm_qrNQGrade_toEuclideanLin
    (v : EuclideanSpace ℝ (Fin (lanczosGrade A b))) : ‖(qrNQGrade A b).toEuclideanLin v‖ = ‖v‖ :=
  norm_qrNQPrefix_toEuclideanLin A b _ _ v
@[simp, grind =] theorem norm_transpose_qrNQGrade_toEuclideanLin
    (v : EuclideanSpace ℝ (Fin (lanczosGrade A b))) : ‖(qrNQGrade A b)ᵀ.toEuclideanLin v‖ = ‖v‖ :=
  norm_transpose_qrNQPrefix_toEuclideanLin A b _ _ v

end

/-- Master frontier invariant for `(qrNQPrefix A b m r)ᵀ * (qrTR A b m)ᵀ` when `r + 1 < m`. -/
theorem transpose_qrNQPrefix_mul_transpose_qrTR (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    {m r : ℕ} (hr : r + 1 < m) (i j : Fin m) :
    ((qrNQPrefix A b m r)ᵀ * (qrTR A b m)ᵀ) i j =
      if (i : ℕ) < r then
        if (i : ℕ) = (j : ℕ) then qrNMuStep A b i
        else if (i : ℕ) + 1 = (j : ℕ) then qrNPhi A b i
        else if (i : ℕ) + 2 = (j : ℕ) then qrNRho A b i else 0
      else if (i : ℕ) = r then
        if (j : ℕ) = r then qrNMuBar A b r else 0
      else if (i : ℕ) = r + 1 then
        if (j : ℕ) = r then qrNGammaHat A b r
        else if (j : ℕ) = r + 1 then qrNLambdaHat A b (r + 1) else 0
      else (qrTR A b m)ᵀ i j := by
  induction r generalizing i j with
  | zero =>
    simp only [qrNQPrefix_zero, transpose_one, one_mul, Nat.not_lt_zero, ↓reduceIte, zero_add]
    by_cases hi0 : (i : ℕ) = 0
    · simp only [hi0, ↓reduceIte, transpose_apply, qrTR_apply]
      by_cases hj0 : (j : ℕ) = 0
      · simp [hj0]
      · simp only [hj0, show (j : ℕ) + 1 ≠ 0 by omega, show (j : ℕ) + 2 ≠ 0 by omega, ↓reduceIte]
    · by_cases hi1 : (i : ℕ) = 1
      · simp only [hi1, ↓reduceIte, transpose_apply, qrTR_apply]
        by_cases hj0 : (j : ℕ) = 0
        · simp [hj0]
        · by_cases hj1 : (j : ℕ) = 1
          · simp [hj1]
          · simp only [hj0, hj1, ↓reduceIte]; split_ifs <;> first | omega | rfl
      · simp only [hi0, hi1, ↓reduceIte]
  | succ r ih =>
    have hr0 : r + 1 < m := Nat.lt_of_succ_lt hr
    set M := (qrNQPrefix A b m r)ᵀ * (qrTR A b m)ᵀ
    rw [transpose_qrNQPrefix_succ, Matrix.mul_assoc, Matrix.mul_assoc]
    have hR1 : qrNReflect1 A b m r =
        symReflect ⟨r, by omega⟩ ⟨r + 1, hr0⟩ (qrNCos1 A b r) (qrNSin1 A b r) := by
      dsimp [qrNReflect1]; simp only [hr0, ↓reduceDIte]
    have hR2 : qrNReflect2 A b m r =
        symReflect ⟨r, by omega⟩ ⟨r + 2, hr⟩ (qrNCos2 A b r) (qrNSin2 A b r) := by
      dsimp [qrNReflect2]; simp only [hr, ↓reduceDIte]
    rw [hR1, hR2]
    let p : Fin m := ⟨r, by omega⟩; let q : Fin m := ⟨r + 1, hr0⟩; let w : Fin m := ⟨r + 2, hr⟩
    have hpv : (p : ℕ) = r := rfl; have hqv : (q : ℕ) = r + 1 := rfl
    have hwv : (w : ℕ) = r + 2 := rfl
    have hpq : p ≠ q := fin_ne_of_val_ne (by omega)
    have hpw : p ≠ w := fin_ne_of_val_ne (by omega)
    have hqw : q ≠ w := fin_ne_of_val_ne (by omega)
    have hMp : M p j = if (j : ℕ) = r then qrNMuBar A b r else 0 := by simpa [M, p] using ih hr0 p j
    have hMq : M q j = if (j : ℕ) = r then qrNGammaHat A b r
        else if (j : ℕ) = r + 1 then qrNLambdaHat A b (r + 1) else 0 := by
      simpa [M, q] using ih hr0 q j
    have hMw : M w j = (qrTR A b m)ᵀ w j := by
      simpa only [M, show ¬ (w : ℕ) < r by omega, show (w : ℕ) ≠ r by omega,
        show (w : ℕ) ≠ r + 1 by omega, ↓reduceIte] using ih hr0 w j
    let N := symReflect p q (qrNCos1 A b r) (qrNSin1 A b r) * M
    have hNp : N p j = if (j : ℕ) = r then qrNMuBarBar A b r
        else if (j : ℕ) = r + 1 then qrNPhiBar A b r else 0 := by
      dsimp [N]; rw [symReflect_mul_apply_p hpq, hMp, hMq]
      by_cases hjr : (j : ℕ) = r
      · simp only [hjr, ↓reduceIte]; exact qrNCos1_mul_add_qrNSin1_mul A b r
      · by_cases hjr1 : (j : ℕ) = r + 1
        · rw [hjr1]; split_ifs <;> first | omega | (rw [qrNPhiBar_def]; ring)
        · simp only [hjr, hjr1, ↓reduceIte, mul_zero, add_zero]
    have hNq : N q j = if (j : ℕ) = r + 1 then qrNMuBar A b (r + 1) else 0 := by
      dsimp [N]; rw [symReflect_mul_apply_q hpq, hMp, hMq]
      by_cases hjr : (j : ℕ) = r
      · simp only [hjr, show r ≠ r + 1 by omega, ↓reduceIte]
        exact qrNSin1_mul_sub_qrNCos1_mul A b r
      · by_cases hjr1 : (j : ℕ) = r + 1
        · rw [hjr1]; split_ifs <;> first | omega | (rw [qrNMuBar_succ]; ring)
        · simp only [hjr, hjr1, ↓reduceIte]; ring
    have hNw : N w j = (qrTR A b m)ᵀ w j := by
      dsimp [N]; rw [symReflect_mul_apply_of_ne hpw.symm hqw.symm, hMw]; rfl
    change (symReflect p w (qrNCos2 A b r) (qrNSin2 A b r) * N) i j = _
    rcases lt_trichotomy (i : ℕ) r with hilt | hieq | higt
    · rw [symReflect_mul_apply_of_ne (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))]
      dsimp [N]
      rw [symReflect_mul_apply_of_ne (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega)),
        show M i j = _ from ih hr0 i j]
      simp only [hilt, show (i : ℕ) < r + 1 by omega, ↓reduceIte]
    · obtain rfl : i = p := Fin.ext (hieq.trans hpv.symm)
      rw [symReflect_mul_apply_p hpw, hNp, hNw, transpose_apply, qrTR_apply, hpv, hwv]
      simp only [Nat.lt_succ_self r, ↓reduceIte]
      by_cases hjr : (j : ℕ) = r
      · rw [hjr]; split_ifs <;> first | omega | exact qrNCos2_mul_add_qrNSin2_mul A b r
      · by_cases hjr1 : (j : ℕ) = r + 1
        · rw [hjr1]; split_ifs <;> first | omega | exact (qrNPhi_def A b r).symm
        · by_cases hjr2 : (j : ℕ) = r + 2
          · rw [hjr2]; split_ifs <;> first | omega | (rw [qrNRho_def]; ring)
          · split_ifs <;> first | omega | ring
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt higt) with hiq_val | higt1
      · obtain rfl : i = q := Fin.ext (hiq_val.symm.trans hqv.symm)
        rw [symReflect_mul_apply_of_ne hpq.symm hqw, hNq, hqv]; split_ifs <;> first | omega | rfl
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt higt1) with hiw_val | higt2
        · obtain rfl : i = w := Fin.ext (hiw_val.symm.trans hwv.symm)
          rw [symReflect_mul_apply_q hpw, hNp, hNw, transpose_apply, qrTR_apply, hwv]
          by_cases hjr : (j : ℕ) = r
          · rw [hjr]; split_ifs <;> first | omega | exact qrNSin2_mul_sub_qrNCos2_mul A b r
          · by_cases hjr1 : (j : ℕ) = r + 1
            · rw [hjr1]; split_ifs <;> first | omega | exact (qrNGammaHat_succ A b r).symm
            · by_cases hjr2 : (j : ℕ) = r + 2
              · rw [hjr2]; split_ifs <;> first | omega | (rw [qrNLambdaHat_add_two]; ring)
              · split_ifs <;> first | omega | ring
        · rw [symReflect_mul_apply_of_ne (fin_ne_of_val_ne (by omega))
            (fin_ne_of_val_ne (by omega))]
          dsimp [N]
          rw [symReflect_mul_apply_of_ne (fin_ne_of_val_ne (by omega))
            (fin_ne_of_val_ne (by omega)), show M i j = _ from ih hr0 i j]
          simp only [show ¬ (i : ℕ) < r by omega, show (i : ℕ) ≠ r by omega,
            show (i : ℕ) ≠ r + 1 by omega, show ¬ (i : ℕ) < r + 1 by omega,
            show (i : ℕ) ≠ r + 1 + 1 by omega, ↓reduceIte]; rfl

/-- Below the Lanczos grade (`k < lanczosGrade A b`), $\widetilde{Q}_k^T N_k =
\begin{bmatrix} U_k \\ 0 \end{bmatrix}$ (`\eqref{eq:qr_Nk}`). -/
theorem transpose_qrNQ_mul_minaresN (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) {k : ℕ}
    (hk : k < lanczosGrade A b) :
    (qrNQ A b k)ᵀ * minaresN A b k = embedTopRowsTwo k (qrNU A b k) := by
  ext i j
  have hcol : ((qrNQ A b k)ᵀ * minaresN A b k) i j =
      ((qrNQPrefix A b (k + 2) k)ᵀ * (qrTR A b (k + 2))ᵀ) i ⟨j, by omega⟩ := by
    simp only [qrNQ_def, Matrix.mul_apply, minaresN_eq_submatrix_transpose_qrTR]
  rw [hcol, transpose_qrNQPrefix_mul_transpose_qrTR A b (Nat.lt_succ_self (k + 1)),
    embedTopRowsTwo_apply]
  by_cases hik : (i : ℕ) < k
  · simp only [hik, ↓reduceDIte, ↓reduceIte, qrNU_apply, qrNMu_of_ne_grade A b (j := i) (by omega)]
  · have := j.isLt; simp only [hik, ↓reduceDIte]; split_ifs <;> first | omega | rfl

/-- QR factorization $N_k = \widetilde{Q}_k \begin{bmatrix} U_k \\ 0 \end{bmatrix}$ for
`k < lanczosGrade A b` (`\eqref{eq:qr_Nk}`). -/
theorem minaresN_eq_qrNQ_mul_embedTopRowsTwo (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) {k : ℕ}
    (hk : k < lanczosGrade A b) :
    minaresN A b k = qrNQ A b k * embedTopRowsTwo k (qrNU A b k) := by
  rw [← transpose_qrNQ_mul_minaresN A b hk, ← Matrix.mul_assoc, qrNQ_mul_transpose_self,
    Matrix.one_mul]

/-- Grade QR reduction $\widetilde{Q}_\ell^T R_\ell^T = U_\ell$ (`\eqref{eq:qr_Nk}`). -/
theorem transpose_qrNQGrade_mul_transpose_qrTR {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    (qrNQGrade A b)ᵀ * (qrTR A b (lanczosGrade A b))ᵀ = qrNU A b (lanczosGrade A b) := by
  set ℓ := lanczosGrade A b; have hℓ : 1 ≤ ℓ := lanczosGrade_pos hA hb; ext i j
  rcases eq_or_lt_of_le hℓ with h1 | h2
  · have hi0 : (i : ℕ) = 0 := by have := i.isLt; omega
    have hj0 : (j : ℕ) = 0 := by have := j.isLt; omega
    obtain rfl : i = j := Fin.ext (hi0.trans hj0.symm)
    rw [qrNQGrade_def, qrNQPrefix_eq_of_eq A b ℓ (by omega : ℓ - 1 = 0), qrNQPrefix_zero,
      transpose_one, one_mul, transpose_apply, qrTR_apply_self, qrNU_apply_self,
      qrNMu_of_succ_eq_grade A b (by omega), hi0, qrNMuBar_zero]
  · set r := ℓ - 2; have hr0 : r + 1 < ℓ := by omega
    set M := (qrNQPrefix A b ℓ r)ᵀ * (qrTR A b ℓ)ᵀ
    have hstep : (qrNQGrade A b)ᵀ * (qrTR A b ℓ)ᵀ = qrNReflect1 A b ℓ r * M := by
      rw [qrNQGrade_def, qrNQPrefix_eq_of_eq A b ℓ (by omega : ℓ - 1 = r + 1),
        transpose_qrNQPrefix_succ]
      have hR2 : qrNReflect2 A b ℓ r = 1 := by
        dsimp [qrNReflect2]; simp only [show ¬ r + 2 < ℓ by omega, ↓reduceDIte]
      rw [hR2, one_mul, Matrix.mul_assoc]
    have hR1 : qrNReflect1 A b ℓ r =
        symReflect ⟨r, by omega⟩ ⟨r + 1, hr0⟩ (qrNCos1 A b r) (qrNSin1 A b r) := by
      dsimp [qrNReflect1]; simp only [hr0, ↓reduceDIte]
    rw [hstep, hR1]
    let p : Fin ℓ := ⟨r, by omega⟩; let q : Fin ℓ := ⟨r + 1, hr0⟩
    have hpv : (p : ℕ) = r := rfl; have hqv : (q : ℕ) = r + 1 := rfl
    have hpq : p ≠ q := fin_ne_of_val_ne (by omega)
    have hMp : M p j = if (j : ℕ) = r then qrNMuBar A b r else 0 := by
      simpa [M, p] using transpose_qrNQPrefix_mul_transpose_qrTR A b hr0 p j
    have hMq : M q j = if (j : ℕ) = r then qrNGammaHat A b r
        else if (j : ℕ) = r + 1 then qrNLambdaHat A b (r + 1) else 0 := by
      simpa [M, q] using transpose_qrNQPrefix_mul_transpose_qrTR A b hr0 q j
    rcases lt_trichotomy (i : ℕ) r with hilt | hieq | higt
    · rw [symReflect_mul_apply_of_ne (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))]
      have hMi := transpose_qrNQPrefix_mul_transpose_qrTR A b hr0 i j
      simp only [hilt, ↓reduceIte] at hMi
      rw [show M i j = _ from hMi, qrNU_apply, qrNMu_of_ne_grade A b (j := i) (by omega)]
    · obtain rfl : i = p := Fin.ext (hieq.trans hpv.symm)
      rw [symReflect_mul_apply_p hpq, hMp, hMq, qrNU_apply, hpv,
        qrNMu_eq_qrNMuBarBar_of_add_two_eq_grade hA hb (by omega),
        qrNPhi_eq_qrNPhiBar_of_add_two_eq_grade hA hb (by omega)]
      have : (j : ℕ) < r + 2 := by have := j.isLt; omega
      by_cases hjr : (j : ℕ) = r
      · rw [hjr]; split_ifs <;> first | omega | exact qrNCos1_mul_add_qrNSin1_mul A b r
      · by_cases hjr1 : (j : ℕ) = r + 1
        · rw [hjr1]; split_ifs <;> first | omega | (rw [qrNPhiBar_def]; ring)
        · split_ifs <;> first | omega | ring
    · have hiq_val : (i : ℕ) = r + 1 := by have := i.isLt; omega
      obtain rfl : i = q := Fin.ext (hiq_val.trans hqv.symm)
      rw [symReflect_mul_apply_q hpq, hMp, hMq, qrNU_apply, hqv,
        qrNMu_of_succ_eq_grade A b (by omega)]
      have : (j : ℕ) < r + 2 := by have := j.isLt; omega
      by_cases hjr : (j : ℕ) = r
      · rw [hjr]; split_ifs <;> first | omega | exact qrNSin1_mul_sub_qrNCos1_mul A b r
      · by_cases hjr1 : (j : ℕ) = r + 1
        · rw [hjr1]; split_ifs <;> first | omega | (rw [qrNMuBar_succ]; ring)
        · split_ifs <;> first | omega | ring

/-- Penultimate QR reduction $\widetilde{Q}_{\ell-1}^T N_{\ell-1} =
\begin{bmatrix} U_{\ell-1} \\ 0 \end{bmatrix}$ (`\eqref{eq:qr_Nk}`). -/
theorem transpose_qrNQPrefix_mul_minaresNPredGrade {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {m : ℕ} (hm : m + 1 = lanczosGrade A b) :
    (qrNQPrefix A b (m + 1) m)ᵀ * minaresNPredGrade A b m = embedTopRows m (qrNU A b m) := by
  have hgrade : (qrNQPrefix A b (m + 1) m)ᵀ * (qrTR A b (m + 1))ᵀ = qrNU A b (m + 1) := by
    have h := transpose_qrNQGrade_mul_transpose_qrTR hA hb
    rw [qrNQGrade_def, ← hm, Nat.add_sub_cancel] at h; exact h
  ext i j
  have hcol : ((qrNQPrefix A b (m + 1) m)ᵀ * minaresNPredGrade A b m) i j =
      ((qrNQPrefix A b (m + 1) m)ᵀ * (qrTR A b (m + 1))ᵀ) i j.castSucc := by
    simp only [Matrix.mul_apply, minaresNPredGrade_eq_submatrix_transpose_qrTR]; rfl
  rw [hcol, hgrade, embedTopRows_apply]; by_cases him : (i : ℕ) < m
  · simp only [him, ↓reduceDIte]; exact qrNU_apply_eq_of_val_eq A b rfl rfl
  · simp only [him, ↓reduceDIte]
    exact qrNU_apply_of_lt A b (m + 1) (by have := i.isLt; have := j.isLt; simp; omega)

/-- Penultimate QR factorization $N_{\ell-1} =
\widetilde{Q}_{\ell-1} \begin{bmatrix} U_{\ell-1} \\ 0 \end{bmatrix}$ (`\eqref{eq:qr_Nk}`). -/
theorem minaresNPredGrade_eq_qrNQPrefix_mul_embedTopRows {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {m : ℕ} (hm : m + 1 = lanczosGrade A b) :
    minaresNPredGrade A b m = qrNQPrefix A b (m + 1) m * embedTopRows m (qrNU A b m) := by
  rw [← transpose_qrNQPrefix_mul_minaresNPredGrade hA hb hm, ← Matrix.mul_assoc,
    qrNQPrefix_mul_transpose_self, Matrix.one_mul]

/-- Terminal QR reduction $\widetilde{Q}_\ell^T N_\ell = U_\ell$ (`\eqref{eq:qr_Nk}`). -/
theorem transpose_qrNQGrade_mul_minaresNGrade {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    (qrNQGrade A b)ᵀ * minaresNGrade A b = qrNU A b (lanczosGrade A b) := by
  rw [minaresNGrade_eq_transpose_qrTR hA hb, transpose_qrNQGrade_mul_transpose_qrTR hA hb]

/-- Terminal QR factorization $N_\ell = \widetilde{Q}_\ell U_\ell$ (`\eqref{eq:qr_Nk}`). -/
theorem minaresNGrade_eq_qrNQGrade_mul_qrNU {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    minaresNGrade A b = qrNQGrade A b * qrNU A b (lanczosGrade A b) := by
  rw [← transpose_qrNQGrade_mul_minaresNGrade hA hb, ← Matrix.mul_assoc,
    qrNQGrade_mul_transpose_self, one_mul]

/-- Strictly below the Lanczos grade (`k < lanczosGrade A b`), $U_k$ is invertible. -/
theorem isUnit_qrNU_of_lt_grade {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k < lanczosGrade A b) :
    IsUnit (qrNU A b k) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hpred | hk2
  · have hinj_NR : Function.Injective (minaresNPredGrade A b k * qrTR A b k).mulVec := by
      rw [minaresNPredGrade_mul_qrTR]; exact lanczosTridiag_mul_rect_mulVec_injective hA hb hpred
    have hfac : minaresNPredGrade A b k * qrTR A b k =
        (qrNQPrefix A b (k + 1) k * embedTopRows k 1) * (qrNU A b k * qrTR A b k) := by
      rw [minaresNPredGrade_eq_qrNQPrefix_mul_embedTopRows hA hb hpred, Matrix.mul_assoc,
        embedTopRows_mul_eq, Matrix.mul_assoc, embedTopRows_one_mul]
    exact isUnit_left_of_mul (isUnit_of_mulVec_injective fun x y hxy ↦
      hinj_NR (by rw [hfac, ← mulVec_mulVec, hxy, mulVec_mulVec]))
  · have hinj_NR : Function.Injective (minaresN A b k * qrTR A b k).mulVec := by
      rw [minaresN_mul_qrTR]; exact lanczosRectTridiag_mul_mulVec_injective hA hb hk2
    have hfac : minaresN A b k * qrTR A b k =
        (qrNQ A b k * embedTopRowsTwo k 1) * (qrNU A b k * qrTR A b k) := by
      rw [minaresN_eq_qrNQ_mul_embedTopRowsTwo A b hk, Matrix.mul_assoc, embedTopRowsTwo_mul_eq,
        Matrix.mul_assoc, embedTopRowsTwo_one_mul]
    exact isUnit_left_of_mul (isUnit_of_mulVec_injective fun x y hxy ↦
      hinj_NR (by rw [hfac, ← mulVec_mulVec, hxy, mulVec_mulVec]))

/-- Strictly below the Lanczos grade (`j + 1 < lanczosGrade A b`), `0 < qrNMu A b j`. -/
theorem qrNMu_pos_of_succ_lt_grade {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {j : ℕ} (hj : j + 1 < lanczosGrade A b) :
    0 < qrNMu A b j := by
  have hne := (isUnit_qrNU_iff A b (j + 1)).mp (isUnit_qrNU_of_lt_grade hA hb hj)
    ⟨j, Nat.lt_succ_self j⟩
  exact lt_of_le_of_ne (by rw [qrNMu_of_ne_grade A b (by omega)]; exact qrNMuStep_nonneg A b j)
    hne.symm

/-- Consistency equivalence for $U_\ell$: `IsUnit (qrNU A b ℓ) ↔ b ∈ range A`. -/
theorem isUnit_qrNU_grade_iff_mem_range {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    IsUnit (qrNU A b (lanczosGrade A b)) ↔ b ∈ LinearMap.range A.toEuclideanLin := by
  rw [← isUnit_qrTR_grade_iff_mem_range hA hb, ← transpose_qrNQGrade_mul_transpose_qrTR hA hb]
  have hQt : IsUnit (qrNQGrade A b)ᵀ :=
    isUnit_iff_exists.mpr ⟨qrNQGrade A b, transpose_qrNQGrade_mul_self A b,
      qrNQGrade_mul_transpose_self A b⟩
  have hQ : IsUnit (qrNQGrade A b) :=
    isUnit_iff_exists.mpr ⟨(qrNQGrade A b)ᵀ, qrNQGrade_mul_transpose_self A b,
      transpose_qrNQGrade_mul_self A b⟩
  rw [← (by rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, det_transpose] :
    IsUnit (qrTR A b (lanczosGrade A b))ᵀ ↔ IsUnit (qrTR A b (lanczosGrade A b)))]
  exact ⟨fun hU ↦ by
      simpa only [← Matrix.mul_assoc, qrNQGrade_mul_transpose_self, one_mul] using hQ.mul hU,
    fun hRt ↦ hQt.mul hRt⟩

/-- Terminal diagonal consistency criterion: `qrNMu A b (ℓ - 1) ≠ 0 ↔ b ∈ range A`. -/
theorem qrNMu_pred_grade_ne_zero_iff_mem_range {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    qrNMu A b (lanczosGrade A b - 1) ≠ 0 ↔ b ∈ LinearMap.range A.toEuclideanLin := by
  rw [← isUnit_qrNU_grade_iff_mem_range hA hb, isUnit_qrNU_iff]
  have hℓ : 1 ≤ lanczosGrade A b := lanczosGrade_pos hA hb
  refine ⟨fun hlast i ↦ ?_, fun hall ↦ hall ⟨lanczosGrade A b - 1, by omega⟩⟩
  rcases Nat.lt_or_eq_of_le (show (i : ℕ) ≤ lanczosGrade A b - 1 by have := i.isLt; omega) with
    hilt | hieq
  · exact (qrNMu_pos_of_succ_lt_grade hA hb (by omega)).ne'
  · rw [hieq]; exact hlast

/-- Terminal diagonal singularity criterion: `qrNMu A b (ℓ - 1) = 0 ↔ b ∉ range A`. -/
theorem qrNMu_pred_grade_eq_zero_iff_not_mem_range {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    qrNMu A b (lanczosGrade A b - 1) = 0 ↔ b ∉ LinearMap.range A.toEuclideanLin :=
  not_iff_not.mp (by simpa using qrNMu_pred_grade_ne_zero_iff_mem_range hA hb)

private lemma transpose_qrNQPrefix_mulVec_eq_zero_of_lt (A : Matrix I I ℝ)
    (b : EuclideanSpace ℝ I) {m k r : ℕ} {v : Fin m → ℝ}
    (hv : ∀ s : Fin m, (s : ℕ) < k → v s = 0) (hr : r = 0 ∨ r + 1 < k) :
    ∀ s : Fin m, (s : ℕ) < k → ((qrNQPrefix A b m r)ᵀ *ᵥ v) s = 0 := by
  induction r with
  | zero => intro s hs; simpa using hv s hs
  | succ r ih =>
    have hrk : r + 2 < k := by rcases hr with h0 | hlt <;> omega
    have ih0 := ih (by omega); intro s hs
    rw [transpose_qrNQPrefix_succ, ← mulVec_mulVec, ← mulVec_mulVec]
    set u := (qrNQPrefix A b m r)ᵀ *ᵥ v
    have hu1 : ∀ t : Fin m, (t : ℕ) < k → (qrNReflect1 A b m r *ᵥ u) t = 0 := by
      intro t ht; dsimp [qrNReflect1]; split_ifs with h1
      · let p : Fin m := ⟨r, by omega⟩; let q : Fin m := ⟨r + 1, h1⟩
        have hpq : p ≠ q := fin_ne_of_val_ne (by dsimp [p, q]; omega)
        by_cases htp : t = p
        · rw [htp, symReflect_mulVec_apply_p hpq, ih0 p (by dsimp [p]; omega),
            ih0 q (by dsimp [q]; omega)]; ring
        · by_cases htq : t = q
          · rw [htq, symReflect_mulVec_apply_q hpq, ih0 p (by dsimp [p]; omega),
              ih0 q (by dsimp [q]; omega)]; ring
          · rw [symReflect_mulVec_apply_of_ne htp htq, ih0 t ht]
      · simpa using ih0 t ht
    dsimp [qrNReflect2]; split_ifs with h2
    · let p : Fin m := ⟨r, by omega⟩; let w : Fin m := ⟨r + 2, h2⟩
      have hpw : p ≠ w := fin_ne_of_val_ne (by dsimp [p, w]; omega)
      by_cases hsp : s = p
      · rw [hsp, symReflect_mulVec_apply_p hpw, hu1 p (by dsimp [p]; omega),
          hu1 w (by dsimp [w]; omega)]; ring
      · by_cases hsw : s = w
        · rw [hsw, symReflect_mulVec_apply_q hpw, hu1 p (by dsimp [p]; omega),
            hu1 w (by dsimp [w]; omega)]; ring
        · rw [symReflect_mulVec_apply_of_ne hsp hsw, hu1 s hs]
    · simpa using hu1 s hs

/-- Column-annihilation lemma for `\label{lemma:residual}` (`minares.tex:1275–1277`): in 0-based
coordinates, the first $k - 2$ entries (`(i : ℕ) + 2 < k`) of
$\widetilde{Q}_k^T T_{k+2,k+1} Q_k e_{k+1}$ vanish. -/
theorem transpose_qrNQ_mul_lanczosRectTridiag_mul_qrTQ_col_last_eq_zero (A : Matrix I I ℝ)
    (b : EuclideanSpace ℝ I) {k : ℕ} {i : Fin (k + 2)} (hi : (i : ℕ) + 2 < k) :
    ((qrNQ A b k)ᵀ * lanczosRectTridiag A b (k + 1) * qrTQ A b k) i
      ⟨k, Nat.lt_succ_self k⟩ = 0 := by
  let v : Fin (k + 2) → ℝ :=
    fun s ↦ (lanczosRectTridiag A b (k + 1) * qrTQ A b k) s ⟨k, Nat.lt_succ_self k⟩
  have hmul : ((qrNQ A b k)ᵀ * lanczosRectTridiag A b (k + 1) * qrTQ A b k) i
      ⟨k, Nat.lt_succ_self k⟩ = ((qrNQPrefix A b (k + 2) k)ᵀ *ᵥ v) i := by
    rw [Matrix.mul_assoc, qrNQ_def, Matrix.mul_apply, mulVec, dotProduct]
  have hv : ∀ s : Fin (k + 2), (s : ℕ) < k → v s = 0 := fun s hs ↦ by
    dsimp [v]; rw [lanczosRectTridiag_mul_qrTQ_apply,
      transpose_qrTQPrefix_mul_lanczosTridiag A b (by omega : k < k + 2)]
    simp only [Fin.val_castSucc]; split_ifs <;> first | omega | rfl
  rw [hmul, qrNQPrefix_eq_of_eq A b (k + 2) (by omega : k = (k - 2) + 1 + 1)]
  have hstep_fix : ∀ (r : ℕ) (u : Fin (k + 2) → ℝ), (i : ℕ) < r →
      (qrNReflect2 A b (k + 2) r *ᵥ (qrNReflect1 A b (k + 2) r *ᵥ u)) i = u i := fun r u hir ↦ by
    have h2 : (qrNReflect2 A b (k + 2) r *ᵥ (qrNReflect1 A b (k + 2) r *ᵥ u)) i =
        (qrNReflect1 A b (k + 2) r *ᵥ u) i := by
      dsimp [qrNReflect2]; split_ifs with hr2
      · exact symReflect_mulVec_apply_of_ne (fin_ne_of_val_ne (by dsimp; omega))
          (fin_ne_of_val_ne (by dsimp; omega)) _ _ _
      · simp
    have h1 : (qrNReflect1 A b (k + 2) r *ᵥ u) i = u i := by
      dsimp [qrNReflect1]; split_ifs with hr1
      · exact symReflect_mulVec_apply_of_ne (fin_ne_of_val_ne (by dsimp; omega))
          (fin_ne_of_val_ne (by dsimp; omega)) _ _ _
      · simp
    rw [h2, h1]
  rw [transpose_qrNQPrefix_succ, ← mulVec_mulVec, ← mulVec_mulVec,
    hstep_fix ((k - 2) + 1) _ (by omega), transpose_qrNQPrefix_succ, ← mulVec_mulVec,
    ← mulVec_mulVec, hstep_fix (k - 2) _ (by omega)]
  exact transpose_qrNQPrefix_mulVec_eq_zero_of_lt A b hv (Or.inr (by omega)) i (by omega)

end QrN

/-! ### 3. Right-Hand Side Recurrence `\eqref{eq:zk}` and $\|A r_k\|$ Estimate -/

section RhsAndResidualEstimate
variable {I : Type*} [Fintype I] [DecidableEq I]

private def qrNZAux (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) : ℕ → ℝ × ℝ
  | 0 => (lanczosBeta A b 0 * lanczosAlpha A b 0, lanczosBeta A b 0 * lanczosBeta A b 1)
  | j + 1 =>
    let st := qrNZAux A b j
    let zring := qrNCos1 A b j * st.1 + qrNSin1 A b j * st.2
    (qrNSin1 A b j * st.1 - qrNCos1 A b j * st.2, qrNSin2 A b j * zring)

/-- Provisional right-hand-side component $\bar{\bar{\zeta}}_{j+1}$ (`\eqref{eq:zk}`). -/
def qrNZetaBarBar (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (j : ℕ) : ℝ := (qrNZAux A b j).1
/-- Provisional right-hand-side component $\bar{\zeta}_{j+1}$ (`\eqref{eq:zk}`). -/
def qrNZetaBar (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) : ℕ → ℝ
  | 0 => 0 | j + 1 => (qrNZAux A b j).2
/-- Intermediate right-hand-side scalar $\mathring{\zeta}_{j+1}$ (`\eqref{eq:zk}`). -/
def qrNZetaRing (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (j : ℕ) : ℝ :=
  qrNCos1 A b j * qrNZetaBarBar A b j + qrNSin1 A b j * qrNZetaBar A b (j + 1)
/-- Unconditional two-reflection right-hand-side step $\tilde{c}_{2j+2} \mathring{\zeta}_{j+1}$. -/
def qrNZetaStep (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (j : ℕ) : ℝ :=
  qrNCos2 A b j * qrNZetaRing A b j
/-- Finalized right-hand-side component $\zeta_{j+1}$ (`\eqref{eq:zk}`, `minares.tex:849–852`). -/
def qrNZeta (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (j : ℕ) : ℝ :=
  if j + 1 = lanczosGrade A b then qrNZetaBarBar A b j else qrNZetaStep A b j
/-- Right-hand-side vector $z_k = (\zeta_1, \dots, \zeta_k)^T$ (`minares.tex:809`). -/
def qrNZ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i : Fin k ↦ qrNZeta A b i

section
variable (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)

@[simp, grind =] theorem qrNZetaBarBar_zero :
    qrNZetaBarBar A b 0 = lanczosBeta A b 0 * lanczosAlpha A b 0 := by rfl
@[simp, grind =] theorem qrNZetaBar_zero : qrNZetaBar A b 0 = 0 := by rfl
@[simp, grind =] theorem qrNZetaBar_one :
    qrNZetaBar A b 1 = lanczosBeta A b 0 * lanczosBeta A b 1 := by rfl
theorem qrNZetaRing_def (j : ℕ) : qrNZetaRing A b j =
    qrNCos1 A b j * qrNZetaBarBar A b j + qrNSin1 A b j * qrNZetaBar A b (j + 1) := by rfl
theorem qrNZetaStep_def (j : ℕ) : qrNZetaStep A b j = qrNCos2 A b j * qrNZetaRing A b j := by rfl
theorem qrNZeta_def (j : ℕ) :
    qrNZeta A b j = if j + 1 = lanczosGrade A b then qrNZetaBarBar A b j else qrNZetaStep A b j :=
  by rfl
theorem qrNZ_def (k : ℕ) : qrNZ A b k = WithLp.toLp 2 fun i : Fin k ↦ qrNZeta A b i := by rfl
@[simp, grind =] theorem qrNZ_apply (k : ℕ) (i : Fin k) : (qrNZ A b k).ofLp i = qrNZeta A b i := by
  rfl
@[simp, grind =] theorem qrNZetaBarBar_succ (j : ℕ) : qrNZetaBarBar A b (j + 1) =
    qrNSin1 A b j * qrNZetaBarBar A b j - qrNCos1 A b j * qrNZetaBar A b (j + 1) := by rfl
@[simp, grind =] theorem qrNZetaBar_add_two (j : ℕ) :
    qrNZetaBar A b (j + 2) = qrNSin2 A b j * qrNZetaRing A b j := by rfl
theorem qrNZeta_of_ne_grade {j : ℕ} (hj : j + 1 ≠ lanczosGrade A b) :
    qrNZeta A b j = qrNZetaStep A b j := by simp [qrNZeta, hj]
theorem qrNZeta_of_succ_eq_grade {j : ℕ} (hj : j + 1 = lanczosGrade A b) :
    qrNZeta A b j = qrNZetaBarBar A b j := by simp [qrNZeta, hj]

end

/-- Boundary simplification $\zeta_{\ell-1} = \mathring{\zeta}_{\ell-1}$ (`minares.tex:851`). -/
theorem qrNZeta_eq_qrNZetaRing_of_add_two_eq_grade {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {j : ℕ} (hj : j + 2 = lanczosGrade A b) :
    qrNZeta A b j = qrNZetaRing A b j := by
  rw [qrNZeta_of_ne_grade A b (by omega), qrNZetaStep_def,
    qrNCos2_eq_one_of_add_two_eq_grade hA hb hj, one_mul]

/-- Prefix invariant for `(qrNQPrefix A b m r)ᵀ *ᵥ (lanczosAbVec A b m).ofLp` when `r + 1 < m`. -/
theorem transpose_qrNQPrefix_mulVec_lanczosAbVec (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    {m r : ℕ} (hr : r + 1 < m) (i : Fin m) :
    ((qrNQPrefix A b m r)ᵀ *ᵥ (lanczosAbVec A b m).ofLp) i =
      if (i : ℕ) < r then qrNZetaStep A b i
      else if (i : ℕ) = r then qrNZetaBarBar A b r
      else if (i : ℕ) = r + 1 then qrNZetaBar A b (r + 1) else 0 := by
  induction r generalizing i with
  | zero =>
    simp only [qrNQPrefix_zero, transpose_one, one_mulVec, Nat.not_lt_zero, ↓reduceIte, zero_add,
      lanczosAbVec_apply, qrNZetaBarBar_zero, qrNZetaBar_one]
  | succ r ih =>
    have hr0 : r + 1 < m := Nat.lt_of_succ_lt hr
    set v := (qrNQPrefix A b m r)ᵀ *ᵥ (lanczosAbVec A b m).ofLp
    rw [transpose_qrNQPrefix_succ, ← mulVec_mulVec, ← mulVec_mulVec]
    have hR1 : qrNReflect1 A b m r =
        symReflect ⟨r, by omega⟩ ⟨r + 1, hr0⟩ (qrNCos1 A b r) (qrNSin1 A b r) := by
      dsimp [qrNReflect1]; simp only [hr0, ↓reduceDIte]
    have hR2 : qrNReflect2 A b m r =
        symReflect ⟨r, by omega⟩ ⟨r + 2, hr⟩ (qrNCos2 A b r) (qrNSin2 A b r) := by
      dsimp [qrNReflect2]; simp only [hr, ↓reduceDIte]
    rw [hR1, hR2]
    let p : Fin m := ⟨r, by omega⟩; let q : Fin m := ⟨r + 1, hr0⟩; let w : Fin m := ⟨r + 2, hr⟩
    have hpv : (p : ℕ) = r := rfl; have hqv : (q : ℕ) = r + 1 := rfl
    have hwv : (w : ℕ) = r + 2 := rfl
    have hpq : p ≠ q := fin_ne_of_val_ne (by omega)
    have hpw : p ≠ w := fin_ne_of_val_ne (by omega)
    have hqw : q ≠ w := fin_ne_of_val_ne (by omega)
    have hvp : v p = qrNZetaBarBar A b r := by simpa [v, p] using ih hr0 p
    have hvq : v q = qrNZetaBar A b (r + 1) := by simpa [v, q] using ih hr0 q
    have hvw : v w = 0 := by
      simpa only [v, show ¬ (w : ℕ) < r by omega, show (w : ℕ) ≠ r by omega,
        show (w : ℕ) ≠ r + 1 by omega, ↓reduceIte] using ih hr0 w
    let u := symReflect p q (qrNCos1 A b r) (qrNSin1 A b r) *ᵥ v
    have hup : u p = qrNZetaRing A b r := by
      dsimp [u]; rw [symReflect_mulVec_apply_p hpq, hvp, hvq]; rfl
    have huq : u q = qrNZetaBarBar A b (r + 1) := by
      dsimp [u]; rw [symReflect_mulVec_apply_q hpq, hvp, hvq]; rfl
    have huw : u w = 0 := by dsimp [u]; rw [symReflect_mulVec_apply_of_ne hpw.symm hqw.symm, hvw]
    change (symReflect p w (qrNCos2 A b r) (qrNSin2 A b r) *ᵥ u) i = _
    rcases lt_trichotomy (i : ℕ) r with hilt | hieq | higt
    · rw [symReflect_mulVec_apply_of_ne (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))]
      dsimp [u]
      rw [symReflect_mulVec_apply_of_ne (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega)),
        show v i = _ from ih hr0 i]
      simp only [hilt, show (i : ℕ) < r + 1 by omega, ↓reduceIte]
    · obtain rfl : i = p := Fin.ext (hieq.trans hpv.symm)
      rw [symReflect_mulVec_apply_p hpw, hup, huw, hpv]
      split_ifs <;> first | omega | (rw [qrNZetaStep_def]; ring)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt higt) with hiq_val | higt1
      · obtain rfl : i = q := Fin.ext (hiq_val.symm.trans hqv.symm)
        rw [symReflect_mulVec_apply_of_ne hpq.symm hqw, huq, hqv]; split_ifs <;> first | omega | rfl
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt higt1) with hiw_val | higt2
        · obtain rfl : i = w := Fin.ext (hiw_val.symm.trans hwv.symm)
          rw [symReflect_mulVec_apply_q hpw, hup, huw, hwv]
          split_ifs <;> first | omega | (rw [qrNZetaBar_add_two]; ring)
        · rw [symReflect_mulVec_apply_of_ne (fin_ne_of_val_ne (by omega))
            (fin_ne_of_val_ne (by omega))]
          dsimp [u]
          rw [symReflect_mulVec_apply_of_ne (fin_ne_of_val_ne (by omega))
            (fin_ne_of_val_ne (by omega)), show v i = _ from ih hr0 i]
          simp only [show ¬ (i : ℕ) < r by omega, show (i : ℕ) ≠ r by omega,
            show (i : ℕ) ≠ r + 1 by omega, show ¬ (i : ℕ) < r + 1 by omega,
            show (i : ℕ) ≠ r + 1 + 1 by omega, ↓reduceIte]

/-- Below the Lanczos grade (`k < lanczosGrade A b`), $\widetilde{Q}_k^T (\beta_1 \alpha_1 e_1 +
\beta_1 \beta_2 e_2) = (z_k, \bar{\bar{\zeta}}_{k+1}, \bar{\zeta}_{k+2})$ (`minares.tex:809`). -/
theorem transpose_qrNQ_toEuclideanLin_lanczosAbVec (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    {k : ℕ} (hk : k < lanczosGrade A b) (i : Fin (k + 2)) :
    ((qrNQ A b k)ᵀ.toEuclideanLin (lanczosAbVec A b (k + 2))).ofLp i =
      if h : (i : ℕ) < k then (qrNZ A b k).ofLp ⟨i, h⟩
      else if (i : ℕ) = k then qrNZetaBarBar A b k else qrNZetaBar A b (k + 1) := by
  simp only [qrNQ_def, toEuclideanLin, toLpLin_apply]
  rw [transpose_qrNQPrefix_mulVec_lanczosAbVec A b (Nat.lt_succ_self (k + 1)) i]
  by_cases hik : (i : ℕ) < k
  · simp only [hik, ↓reduceDIte, ↓reduceIte, qrNZ_apply,
      qrNZeta_of_ne_grade A b (j := i) (by omega)]
  · simp only [hik, ↓reduceDIte, ↓reduceIte]; split_ifs <;> first | (have := i.isLt; omega) | rfl

/-- At the Lanczos grade $\ell$, $\widetilde{Q}_\ell^T (\beta_1 T_\ell e_1) = z_\ell$. -/
theorem transpose_qrNQGrade_toEuclideanLin_lanczosAbVec {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    (qrNQGrade A b)ᵀ.toEuclideanLin (lanczosAbVec A b (lanczosGrade A b)) =
      qrNZ A b (lanczosGrade A b) := by
  set ℓ := lanczosGrade A b; have hℓ : 1 ≤ ℓ := lanczosGrade_pos hA hb
  apply WithLp.ofLp_injective 2; ext i; simp only [toEuclideanLin, toLpLin_apply, qrNZ_apply]
  rcases eq_or_lt_of_le hℓ with h1 | h2
  · have hi0 : (i : ℕ) = 0 := by have := i.isLt; omega
    rw [qrNQGrade_def, qrNQPrefix_eq_of_eq A b ℓ (by omega : ℓ - 1 = 0), qrNQPrefix_zero,
      transpose_one, one_mulVec, lanczosAbVec_apply, hi0,
      qrNZeta_of_succ_eq_grade A b (by omega), qrNZetaBarBar_zero]; simp
  · set r := ℓ - 2; have hr0 : r + 1 < ℓ := by omega
    set v := (qrNQPrefix A b ℓ r)ᵀ *ᵥ (lanczosAbVec A b ℓ).ofLp
    have hstep : (qrNQGrade A b)ᵀ *ᵥ (lanczosAbVec A b ℓ).ofLp = qrNReflect1 A b ℓ r *ᵥ v := by
      rw [qrNQGrade_def, qrNQPrefix_eq_of_eq A b ℓ (by omega : ℓ - 1 = r + 1),
        transpose_qrNQPrefix_succ]
      have hR2 : qrNReflect2 A b ℓ r = 1 := by
        dsimp [qrNReflect2]; simp only [show ¬ r + 2 < ℓ by omega, ↓reduceDIte]
      rw [hR2, one_mul, ← mulVec_mulVec]
    have hR1 : qrNReflect1 A b ℓ r =
        symReflect ⟨r, by omega⟩ ⟨r + 1, hr0⟩ (qrNCos1 A b r) (qrNSin1 A b r) := by
      dsimp [qrNReflect1]; simp only [hr0, ↓reduceDIte]
    rw [hstep, hR1]
    let p : Fin ℓ := ⟨r, by omega⟩; let q : Fin ℓ := ⟨r + 1, hr0⟩
    have hpv : (p : ℕ) = r := rfl; have hqv : (q : ℕ) = r + 1 := rfl
    have hpq : p ≠ q := fin_ne_of_val_ne (by omega)
    have hvp : v p = qrNZetaBarBar A b r := by
      simpa [v, p] using transpose_qrNQPrefix_mulVec_lanczosAbVec A b hr0 p
    have hvq : v q = qrNZetaBar A b (r + 1) := by
      simpa [v, q] using transpose_qrNQPrefix_mulVec_lanczosAbVec A b hr0 q
    rcases lt_trichotomy (i : ℕ) r with hilt | hieq | higt
    · rw [symReflect_mulVec_apply_of_ne (fin_ne_of_val_ne (by omega)) (fin_ne_of_val_ne (by omega))]
      have hvi := transpose_qrNQPrefix_mulVec_lanczosAbVec A b hr0 i
      simp only [hilt, ↓reduceIte] at hvi
      rw [show v i = _ from hvi, qrNZeta_of_ne_grade A b (j := i) (by omega)]
    · obtain rfl : i = p := Fin.ext (hieq.trans hpv.symm)
      rw [symReflect_mulVec_apply_p hpq, hvp, hvq, hpv,
        qrNZeta_eq_qrNZetaRing_of_add_two_eq_grade hA hb (by omega), qrNZetaRing_def]
    · have hiq_val : (i : ℕ) = r + 1 := by have := i.isLt; omega
      obtain rfl : i = q := Fin.ext (hiq_val.trans hqv.symm)
      rw [symReflect_mulVec_apply_q hpq, hvp, hvq, hqv,
        qrNZeta_of_succ_eq_grade A b (by omega), qrNZetaBarBar_succ]

/-- Penultimate right-hand-side coordinates when `m + 1 = lanczosGrade A b` (`minares.tex:842`). -/
theorem transpose_qrNQPrefix_pred_grade_toEuclideanLin_lanczosAbVec {A : Matrix I I ℝ}
    (hA : A.IsSymm) {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {m : ℕ}
    (hm : m + 1 = lanczosGrade A b) (i : Fin (m + 1)) :
    ((qrNQPrefix A b (m + 1) m)ᵀ.toEuclideanLin (lanczosAbVec A b (m + 1))).ofLp i =
      if h : (i : ℕ) < m then (qrNZ A b m).ofLp ⟨i, h⟩ else qrNZeta A b m := by
  have h := transpose_qrNQGrade_toEuclideanLin_lanczosAbVec hA hb
  rw [qrNQGrade_def, ← hm, Nat.add_sub_cancel] at h
  rw [h, qrNZ_apply]; split_ifs with him
  · rfl
  · rw [show (i : ℕ) = m by have := i.isLt; omega]

/-- Pythagorean $A$-residual decomposition `\eqref{eq:Ar4}` for `k + 2 ≤ lanczosGrade A b`. -/
theorem norm_A_residual_sq_eq_sub1 {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k + 2 ≤ lanczosGrade A b)
    (y : EuclideanSpace ℝ (Fin k)) :
    ‖A.toEuclideanLin (b - A.toEuclideanLin ((lanczosBasis A b k).toEuclideanLin y))‖ ^ 2 =
      ‖(qrNU A b k * qrTR A b k).toEuclideanLin y - qrNZ A b k‖ ^ 2 +
        qrNZetaBarBar A b k ^ 2 + qrNZetaBar A b (k + 1) ^ 2 := by
  have hk_lt : k < lanczosGrade A b := by omega
  rw [norm_toEuclideanLin_A_residual_eq hA hb hk y, ← minaresN_mul_qrTR,
    ← norm_transpose_qrNQ_toEuclideanLin A b k]
  let d := (qrNQ A b k)ᵀ.toEuclideanLin
    ((minaresN A b k * qrTR A b k).toEuclideanLin y - lanczosAbVec A b (k + 2))
  let u := (qrNU A b k * qrTR A b k).toEuclideanLin y - qrNZ A b k
  change ‖d‖ ^ 2 = ‖u‖ ^ 2 + qrNZetaBarBar A b k ^ 2 + qrNZetaBar A b (k + 1) ^ 2
  have hd_eq : d = (embedTopRowsTwo k (qrNU A b k * qrTR A b k)).toEuclideanLin y -
      (qrNQ A b k)ᵀ.toEuclideanLin (lanczosAbVec A b (k + 2)) := by
    dsimp [d]; rw [map_sub, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
      transpose_qrNQ_mul_minaresN A b hk_lt, embedTopRowsTwo_mul_eq]
  have hd_top : ∀ j : Fin k, d.ofLp j.castSucc.castSucc = u.ofLp j := fun j ↦ by
    rw [hd_eq, WithLp.ofLp_sub, Pi.sub_apply, transpose_qrNQ_toEuclideanLin_lanczosAbVec A b hk_lt]
    simp only [show (j.castSucc.castSucc : ℕ) < k from j.isLt, ↓reduceDIte, toEuclideanLin,
      toLpLin_apply, mulVec, dotProduct, embedTopRowsTwo_apply]; rfl
  have hd_k : d.ofLp (Fin.last k).castSucc = -qrNZetaBarBar A b k := by
    rw [hd_eq, WithLp.ofLp_sub, Pi.sub_apply, transpose_qrNQ_toEuclideanLin_lanczosAbVec A b hk_lt]
    simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, embedTopRowsTwo_apply]
  have hd_k1 : d.ofLp (Fin.last (k + 1)) = -qrNZetaBar A b (k + 1) := by
    rw [hd_eq, WithLp.ofLp_sub, Pi.sub_apply, transpose_qrNQ_toEuclideanLin_lanczosAbVec A b hk_lt]
    simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, embedTopRowsTwo_apply]
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    hd_k, hd_k1, Finset.sum_congr rfl fun i _ ↦ by rw [hd_top i]]
  simp only [Real.norm_eq_abs, abs_neg, sq_abs]
/-- For `k + 2 ≤ lanczosGrade A b`, `minaresSub1Y A b k` solves $U_k R_k y_k = z_k$. -/
theorem qrNU_mul_qrTR_minaresSub1Y {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k + 2 ≤ lanczosGrade A b) :
    (qrNU A b k * qrTR A b k).toEuclideanLin (minaresSub1Y A b k) = qrNZ A b k := by
  have hk_lt : k < lanczosGrade A b := by omega
  let M := qrNU A b k * qrTR A b k
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp
    ((isUnit_qrNU_of_lt_grade hA hb hk_lt).mul (isUnit_qrTR_of_lt_grade hA hb hk_lt))
  let ystar : EuclideanSpace ℝ (Fin k) := M⁻¹.toEuclideanLin (qrNZ A b k)
  have hystar_eq : M.toEuclideanLin ystar = qrNZ A b k := by
    dsimp [ystar]; rw [← toEuclideanLin_mul_apply, mul_nonsing_inv M hdet]
    simp [toEuclideanLin, toLpLin_one]
  have hystar_sub1 : ystar = minaresSub1Y A b k :=
    (eq_minaresSub1Y_iff_isLeastSquaresSol hA hb hk ystar).mpr fun w ↦ by
      rw [← norm_toEuclideanLin_A_residual_eq hA hb hk ystar,
        ← norm_toEuclideanLin_A_residual_eq hA hb hk w]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_A_residual_sq_eq_sub1 hA hb hk ystar, norm_A_residual_sq_eq_sub1 hA hb hk w,
        show (qrNU A b k * qrTR A b k).toEuclideanLin ystar = qrNZ A b k from hystar_eq,
        sub_self, norm_zero]
      linarith [sq_nonneg ‖(qrNU A b k * qrTR A b k).toEuclideanLin w - qrNZ A b k‖]
  rw [← hystar_sub1]; exact hystar_eq
/-- Closed-form $\|A r_k\|$ estimate `\eqref{eq:Ar_estimate}` for `k + 2 ≤ lanczosGrade A b`. -/
theorem norm_A_residual_sub1_eq {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k + 2 ≤ lanczosGrade A b) :
    ‖A.toEuclideanLin
        (b - A.toEuclideanLin ((lanczosBasis A b k).toEuclideanLin (minaresSub1Y A b k)))‖ =
      Real.sqrt (qrNZetaBarBar A b k ^ 2 + qrNZetaBar A b (k + 1) ^ 2) := by
  have hsq := norm_A_residual_sq_eq_sub1 hA hb hk (minaresSub1Y A b k)
  rw [qrNU_mul_qrTR_minaresSub1Y hA hb hk, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
    at hsq
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
/-- Exact initial $A$-residual norm $\|A b\| = \sqrt{\bar{\bar{\zeta}}_1^2 + \bar{\zeta}_2^2}$. -/
theorem norm_toEuclideanLin_b_eq_sqrt_zeta {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    ‖A.toEuclideanLin b‖ = Real.sqrt (qrNZetaBarBar A b 0 ^ 2 + qrNZetaBar A b 1 ^ 2) := by
  rcases eq_or_lt_of_le (lanczosGrade_pos hA hb) with h1 | h2
  · have hnorm := norm_lanczosBasis_toEuclideanLin hA hb le_rfl
      (lanczosAbVec A b (lanczosGrade A b))
    rw [lanczosBasis_toEuclideanLin_lanczosAbVec_grade hA hb] at hnorm
    have hsq : ‖lanczosAbVec A b 1‖ ^ 2 = qrNZetaBarBar A b 0 ^ 2 + qrNZetaBar A b 1 ^ 2 := by
      have hb1 : lanczosBeta A b 1 = 0 := by simpa [← h1] using lanczosBeta_grade hA hb
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, lanczosAbVec_apply, Fin.val_zero]
      simp only [↓reduceIte, Real.norm_eq_abs, sq_abs, qrNZetaBarBar_zero, qrNZetaBar_one, hb1]
      ring
    rw [hnorm, ← h1, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  · have hV0 : (lanczosBasis A b 0).toEuclideanLin (minaresSub1Y A b 0) = 0 := by
      apply WithLp.ofLp_injective 2; ext i; simp [toEuclideanLin, toLpLin_apply]
    simpa [hV0] using norm_A_residual_sub1_eq hA hb (k := 0) h2
/-- Pythagorean $A$-residual decomposition `\eqref{eq:Ar4}` when `m + 1 = lanczosGrade A b`. -/
theorem norm_A_residual_sq_eq_sub2 {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {m : ℕ} (hm : m + 1 = lanczosGrade A b)
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖A.toEuclideanLin (b - A.toEuclideanLin ((lanczosBasis A b m).toEuclideanLin y))‖ ^ 2 =
      ‖(qrNU A b m * qrTR A b m).toEuclideanLin y - qrNZ A b m‖ ^ 2 + qrNZeta A b m ^ 2 := by
  rw [norm_toEuclideanLin_A_residual_pred_grade_eq hA hb hm y, ← minaresNPredGrade_mul_qrTR,
    ← norm_transpose_qrNQPrefix_toEuclideanLin A b (m + 1) m]
  let d := (qrNQPrefix A b (m + 1) m)ᵀ.toEuclideanLin
    ((minaresNPredGrade A b m * qrTR A b m).toEuclideanLin y - lanczosAbVec A b (m + 1))
  let u := (qrNU A b m * qrTR A b m).toEuclideanLin y - qrNZ A b m
  change ‖d‖ ^ 2 = ‖u‖ ^ 2 + qrNZeta A b m ^ 2
  have hd_eq : d = (embedTopRows m (qrNU A b m * qrTR A b m)).toEuclideanLin y -
      (qrNQPrefix A b (m + 1) m)ᵀ.toEuclideanLin (lanczosAbVec A b (m + 1)) := by
    dsimp [d]; rw [map_sub, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
      transpose_qrNQPrefix_mul_minaresNPredGrade hA hb hm, embedTopRows_mul_eq]
  have hd_top : ∀ j : Fin m, d.ofLp j.castSucc = u.ofLp j := fun j ↦ by
    rw [hd_eq, WithLp.ofLp_sub, Pi.sub_apply,
      transpose_qrNQPrefix_pred_grade_toEuclideanLin_lanczosAbVec hA hb hm]
    simp only [show (j.castSucc : ℕ) < m from j.isLt, ↓reduceDIte, toEuclideanLin, toLpLin_apply,
      mulVec, dotProduct, embedTopRows_castSucc]; rfl
  have hd_last : d.ofLp (Fin.last m) = -qrNZeta A b m := by
    rw [hd_eq, WithLp.ofLp_sub, Pi.sub_apply,
      transpose_qrNQPrefix_pred_grade_toEuclideanLin_lanczosAbVec hA hb hm]
    simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, embedTopRows_last]
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc, hd_last,
    Finset.sum_congr rfl fun i _ ↦ by rw [hd_top i]]
  simp only [Real.norm_eq_abs, abs_neg, sq_abs]
/-- When `m + 1 = lanczosGrade A b`, `minaresSub2Y A b m` solves $U_m R_m y_m = z_m$. -/
theorem qrNU_mul_qrTR_minaresSub2Y {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {m : ℕ} (hm : m + 1 = lanczosGrade A b) :
    (qrNU A b m * qrTR A b m).toEuclideanLin (minaresSub2Y A b m) = qrNZ A b m := by
  have hm_lt : m < lanczosGrade A b := by omega
  let M := qrNU A b m * qrTR A b m
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp
    ((isUnit_qrNU_of_lt_grade hA hb hm_lt).mul (isUnit_qrTR_of_lt_grade hA hb hm_lt))
  let ystar : EuclideanSpace ℝ (Fin m) := M⁻¹.toEuclideanLin (qrNZ A b m)
  have hystar_eq : M.toEuclideanLin ystar = qrNZ A b m := by
    dsimp [ystar]; rw [← toEuclideanLin_mul_apply, mul_nonsing_inv M hdet]
    simp [toEuclideanLin, toLpLin_one]
  have hystar_sub2 : ystar = minaresSub2Y A b m :=
    (eq_minaresSub2Y_iff_isLeastSquaresSol hA hb hm ystar).mpr fun w ↦ by
      rw [← norm_toEuclideanLin_A_residual_pred_grade_eq hA hb hm ystar,
        ← norm_toEuclideanLin_A_residual_pred_grade_eq hA hb hm w]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_A_residual_sq_eq_sub2 hA hb hm ystar, norm_A_residual_sq_eq_sub2 hA hb hm w,
        show (qrNU A b m * qrTR A b m).toEuclideanLin ystar = qrNZ A b m from hystar_eq,
        sub_self, norm_zero]
      linarith [sq_nonneg ‖(qrNU A b m * qrTR A b m).toEuclideanLin w - qrNZ A b m‖]
  rw [← hystar_sub2]; exact hystar_eq
/-- Penultimate $\|A r_{\ell-1}\|$ estimate `\eqref{eq:Ar_estimate}`: $\|A r_{\ell-1}\| =
|\zeta_\ell|$. -/
theorem norm_A_residual_sub2_eq {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {m : ℕ} (hm : m + 1 = lanczosGrade A b) :
    ‖A.toEuclideanLin
        (b - A.toEuclideanLin ((lanczosBasis A b m).toEuclideanLin (minaresSub2Y A b m)))‖ =
      |qrNZeta A b m| := by
  have hsq := norm_A_residual_sq_eq_sub2 hA hb hm (minaresSub2Y A b m)
  rw [qrNU_mul_qrTR_minaresSub2Y hA hb hm, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
    at hsq
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]
/-- At grade $\ell$, `minaresSub3Y A b` unconditionally solves $U_\ell R_\ell y_\ell = z_\ell$. -/
theorem qrNU_mul_qrTR_minaresSub3Y {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    (qrNU A b (lanczosGrade A b) * qrTR A b (lanczosGrade A b)).toEuclideanLin
        (minaresSub3Y A b) = qrNZ A b (lanczosGrade A b) := by
  rw [← transpose_qrNQGrade_mul_minaresNGrade hA hb, Matrix.mul_assoc, minaresNGrade_mul_qrTR hA hb,
    toEuclideanLin_mul_apply, sq_lanczosTridiag_grade_minaresSub3Y hA hb,
    transpose_qrNQGrade_toEuclideanLin_lanczosAbVec hA hb]
/-- Inconsistency vanishing $\zeta_\ell = 0$ (`\label{theorem:zetal}`, `minares.tex:905–917`). -/
theorem qrNZeta_pred_grade_eq_zero_of_not_mem_range {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) (hinc : b ∉ LinearMap.range A.toEuclideanLin) :
    qrNZeta A b (lanczosGrade A b - 1) = 0 := by
  set ℓ := lanczosGrade A b; have hℓ : 1 ≤ ℓ := lanczosGrade_pos hA hb
  let p : Fin ℓ := ⟨ℓ - 1, by omega⟩
  have heq := congrFun (congrArg WithLp.ofLp (qrNU_mul_qrTR_minaresSub3Y hA hb)) p
  rw [qrNZ_apply] at heq
  change ((qrNU A b ℓ * qrTR A b ℓ).toEuclideanLin (minaresSub3Y A b)).ofLp p =
    qrNZeta A b (ℓ - 1) at heq
  rw [← heq, toEuclideanLin_mul_apply]; simp only [toEuclideanLin, toLpLin_apply, mulVec,
    dotProduct]
  have hslt_of_ne : ∀ {s : Fin ℓ}, s ≠ p → (s : ℕ) < (p : ℕ) := fun {s} hs ↦ by
    have := s.isLt; have : (s : ℕ) ≠ (p : ℕ) := fun hv ↦ hs (Fin.ext hv); dsimp [p] at *; omega
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single p]
    · rw [qrNU_apply_self, qrTR_apply_self]
      change qrNMu A b (ℓ - 1) * (qrTLambda A b (ℓ - 1) * (minaresSub3Y A b).ofLp p) = 0
      rw [(qrTLambda_pred_grade_eq_zero_iff_not_mem_range hA hb).mpr hinc, zero_mul, mul_zero]
    · intro s _ hs; rw [qrTR_apply_of_lt A b ℓ (hslt_of_ne hs), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro s _ hs; rw [qrNU_apply_of_lt A b ℓ (hslt_of_ne hs), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

end RhsAndResidualEstimate

/-! ### 4. Genuine SPD Counterexamples for Source Index Typos (`minares.tex:700, 950`) -/

section ErrataCounterexamples

private def witnessA : Matrix (Fin 2) (Fin 2) ℝ := of fun i j ↦ if i = j then 4 else 3
private def witnessB : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if (i : ℕ) = 0 then 1 else 0
private lemma witnessA_isSymm : witnessA.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessA]
private lemma witnessA_posDef : witnessA.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [witnessA], fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
  have hsq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    rcases hne with h0 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, witnessA, of_apply, Fin.isValue]
  norm_num; nlinarith [sq_nonneg (x 0 + x 1)]
private lemma witnessB_ne_zero : witnessB ≠ 0 := fun h ↦ by
  have h0 := congrFun (congrArg WithLp.ofLp h) 0; norm_num [witnessB] at h0
private lemma witnessB_norm : ‖witnessB‖ = 1 := by
  have hsq : ‖witnessB‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num [witnessB]
  nlinarith [norm_nonneg witnessB]
private lemma witness_stepQ_zero : lanczosStepQ witnessA (lanczosInit witnessB) =
    WithLp.toLp 2 (fun i : Fin 2 ↦ if (i : ℕ) = 0 then 4 else 3) := by
  apply WithLp.ofLp_injective 2; ext i
  rw [lanczosStepQ_def, lanczosInit_vCurr, lanczosInit_vPrev, witnessB_norm, inv_one, one_smul,
    smul_zero, sub_zero]
  fin_cases i <;> simp [witnessA, witnessB, toEuclideanLin, toLpLin_apply, mulVec, dotProduct]
private lemma witness_alpha_zero : lanczosAlpha witnessA witnessB 0 = 4 := by
  rw [lanczosAlpha_def, lanczosIter_zero, lanczosStepAlpha_def, lanczosInit_vCurr, witnessB_norm,
    inv_one, one_smul, witness_stepQ_zero, EuclideanSpace.inner_eq_star_dotProduct]
  simp [witnessB, dotProduct]
private lemma witness_stepW_zero : lanczosStepW witnessA (lanczosInit witnessB) =
    WithLp.toLp 2 (fun i : Fin 2 ↦ if (i : ℕ) = 0 then 0 else 3) := by
  apply WithLp.ofLp_injective 2; ext i
  rw [lanczosStepW_def, witness_stepQ_zero, ← lanczosIter_zero witnessA witnessB,
    ← lanczosAlpha_def, witness_alpha_zero, lanczosIter_zero, lanczosInit_vCurr, witnessB_norm,
    inv_one, one_smul]
  fin_cases i <;> simp [witnessB]
private lemma witness_beta_one : lanczosBeta witnessA witnessB 1 = 3 := by
  rw [lanczosBeta_succ, lanczosIter_zero, witness_stepW_zero]
  have hsq : ‖(WithLp.toLp 2 fun i : Fin 2 ↦ if (i : ℕ) = 0 then (0 : ℝ) else 3)‖ ^ 2 = 9 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 fun i : Fin 2 ↦ if (i : ℕ) = 0 then (0 : ℝ) else 3)]
private lemma witness_grade : lanczosGrade witnessA witnessB = 2 := by
  have hpos := lanczosGrade_pos witnessA_isSymm witnessB_ne_zero
  have hle : lanczosGrade witnessA witnessB ≤ 2 := by
    simpa using lanczosGrade_le_card witnessA_isSymm witnessB_ne_zero
  rcases eq_or_lt_of_le hpos with h1 | h2
  · have hb1 : lanczosBeta witnessA witnessB 1 = 0 := by
      simpa [← h1] using lanczosBeta_grade witnessA_isSymm witnessB_ne_zero
    linarith [witness_beta_one]
  · omega
private lemma witness_alpha_one : lanczosAlpha witnessA witnessB 1 = 4 := by
  have hv1 : lanczosV witnessA witnessB 1 =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if (i : ℕ) = 0 then 0 else 1) := by
    rw [lanczosV_succ, witness_beta_one, lanczosIter_zero, witness_stepW_zero]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
  have hq1 : lanczosStepQ witnessA (lanczosIter witnessA witnessB 1) =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if (i : ℕ) = 0 then 0 else 4) := by
    rw [lanczosStepQ_def, ← lanczosV_def, hv1, lanczosIter_succ_vPrev, lanczosV_zero,
      witnessB_norm, inv_one, one_smul, ← lanczosBeta_def, witness_beta_one]
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [witnessA, witnessB, toEuclideanLin, toLpLin_apply, mulVec, dotProduct]
  rw [lanczosAlpha_def, lanczosStepAlpha_def, ← lanczosV_def, hv1, hq1,
    EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]
private lemma witness_qrTLambda_zero : qrTLambda witnessA witnessB 0 = 5 := by
  rw [qrTLambda_eq_sqrt, qrTLambdaBar_zero, witness_alpha_zero, witness_beta_one,
    show (4 : ℝ) ^ 2 + 3 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
private lemma witness_qrTGamma_zero : qrTGamma witnessA witnessB 0 = 24 / 5 := by
  have hlam : 0 < qrTLambda witnessA witnessB 0 := by rw [witness_qrTLambda_zero]; norm_num
  rw [qrTGamma_def, qrTCos_eq_div hlam, qrTSin_eq_div hlam, qrTLambdaBar_zero, qrTGammaBar_zero,
    witness_alpha_zero, witness_beta_one, witness_alpha_one, witness_qrTLambda_zero]; norm_num

/-- Genuine $2 \times 2$ SPD counterexample for the bottom-row index typo in `\eqref{eq:Nk}`
(`minares.tex:475, 700`). -/
theorem exists_minaresNPredGrade_bottom_row_ne_zero :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)),
      A.PosDef ∧ b ≠ 0 ∧ lanczosGrade A b = 2 ∧
        minaresNPredGrade A b 1 ⟨1, by omega⟩ ⟨0, by omega⟩ ≠ 0 ∧
        qrTEps A b 0 = 0 ∧ qrTGamma A b 1 = 0 := by
  refine ⟨witnessA, witnessB, witnessA_posDef, witnessB_ne_zero, witness_grade, ?_,
    qrTEps_eq_zero_of_add_two_eq_grade witnessA_isSymm witnessB_ne_zero (by rw [witness_grade]),
    ?_⟩
  · have hbot := minaresNPredGrade_apply_last witnessA witnessB 1 ⟨0, by omega⟩
    change minaresNPredGrade witnessA witnessB 1 ⟨1, by omega⟩ ⟨0, by omega⟩ = _ at hbot
    rw [hbot]; simp [witness_qrTGamma_zero]
  · rw [qrTGamma_def, qrTGammaBar_succ_eq_zero_of_add_two_eq_grade witnessA_isSymm
      witnessB_ne_zero (by rw [witness_grade]),
      qrTSin_eq_zero_of_succ_eq_grade witnessA_isSymm witnessB_ne_zero (by rw [witness_grade])]
    ring

/-- Genuine $2 \times 2$ SPD counterexample for the initial $\|A r_0\|$ typo in Algorithm 4.1
(`minares.tex:950`). -/
theorem exists_norm_A_b_ne_zetaBarBar_sq :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)),
      A.PosDef ∧ b ≠ 0 ∧
        ‖A.toEuclideanLin b‖ = Real.sqrt (qrNZetaBarBar A b 0 ^ 2 + qrNZetaBar A b 1 ^ 2) ∧
        ‖A.toEuclideanLin b‖ ≠ Real.sqrt (qrNZetaBarBar A b 0 ^ 2 + qrNZetaBarBar A b 1 ^ 2) := by
  refine ⟨witnessA, witnessB, witnessA_posDef, witnessB_ne_zero,
    norm_toEuclideanLin_b_eq_sqrt_zeta witnessA_isSymm witnessB_ne_zero, ?_⟩
  have hzbb0 : qrNZetaBarBar witnessA witnessB 0 = 4 := by
    rw [qrNZetaBarBar_zero, lanczosBeta_zero, witnessB_norm, witness_alpha_zero]; ring
  have hzb1 : qrNZetaBar witnessA witnessB 1 = 3 := by
    rw [qrNZetaBar_one, lanczosBeta_zero, witnessB_norm, witness_beta_one]; ring
  have hnorm : ‖witnessA.toEuclideanLin witnessB‖ = 5 := by
    rw [norm_toEuclideanLin_b_eq_sqrt_zeta witnessA_isSymm witnessB_ne_zero, hzbb0, hzb1,
      show (4 : ℝ) ^ 2 + 3 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmbar0 : qrNMuBar witnessA witnessB 0 = 5 := by rw [qrNMuBar_zero, witness_qrTLambda_zero]
  have hghat0 : qrNGammaHat witnessA witnessB 0 = 24 / 5 := by
    rw [qrNGammaHat_zero, witness_qrTGamma_zero]
  have hmbb_sq : qrNMuBarBar witnessA witnessB 0 ^ 2 = 1201 / 25 := by
    rw [qrNMuBarBar_def, symOrthoRadius_def, Real.sq_sqrt (by positivity), hmbar0, hghat0]; norm_num
  have hmul_zbb1 : qrNMuBarBar witnessA witnessB 0 * qrNZetaBarBar witnessA witnessB 1 = 21 / 5 :=
    by
    have hmul : qrNMuBarBar witnessA witnessB 0 * qrNZetaBarBar witnessA witnessB 1 =
        (qrNSin1 witnessA witnessB 0 * qrNMuBarBar witnessA witnessB 0) *
          qrNZetaBarBar witnessA witnessB 0 -
        (qrNCos1 witnessA witnessB 0 * qrNMuBarBar witnessA witnessB 0) *
          qrNZetaBar witnessA witnessB 1 := by rw [qrNZetaBarBar_succ]; ring
    rw [hmul, qrNSin1_mul_qrNMuBarBar, qrNCos1_mul_qrNMuBarBar, hghat0, hmbar0, hzbb0, hzb1]
    norm_num
  intro heq; rw [hnorm] at heq
  have h := congrArg (· ^ 2) heq.symm
  rw [Real.sq_sqrt (by positivity), hzbb0] at h
  have hzbb1_sq : qrNZetaBarBar witnessA witnessB 1 ^ 2 = 9 := by linarith
  have hcontra : (1201 / 25 : ℝ) * 9 = (21 / 5) ^ 2 := by
    rw [← hmbb_sq, ← hzbb1_sq, ← mul_pow, hmul_zbb1]
  norm_num at hcontra

end ErrataCounterexamples

end Papers.arxiv_2310_01757

end
