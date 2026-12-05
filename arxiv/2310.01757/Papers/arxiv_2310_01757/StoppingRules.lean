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

public import Papers.arxiv_2310_01757.MatrixN

/-!
# Section 5: Stopping-Rule Norm Estimates (`‖r_k‖` and `‖A r_k‖`)

Formalizes Section 5 (`\label{alg:minares}`, `\eqref{eq:lq_Uk}`, `\eqref{lq_formula}`,
`\eqref{eq:norm_r}`, `\eqref{eq:chi_k}`, `\eqref{eq:pi_k}`, `\eqref{eq:tau_k}`,
`\eqref{eq:norm_rk}`, `\eqref{eq:Ar_estimate2}`) of `arXiv:2310.01757`:

- Right-reflection LQ factorization `U_k = \hat{L}_k \hat{P}_k` (`lqL`, `lqP`) via `symReflect`,
  with triangularity, determinant, and non-singularity under `IsUnit (qrNU A b k)`.
- Coordinate vectors `lqPVec` (`p_{k+1}`), `lqTVec` (`t_k` solving `\hat{L}_k t_k = z_k`), and the
  residual norm reduction `norm_residual_eq_norm_lqPVec_sub_embedTopVec` (`\eqref{eq:norm_r}`).
- Leading-coordinate cancellation (`lqPi_eq_lqTau`) and closed-form
  `‖r_k‖` (`norm_residual_one_eq`, `norm_residual_eq`, instantiated on `minaresSub1Y`,
  `minaresSub2Y`, and `minaresSub3Y`) and `‖A r_k‖` (`norm_A_residual_eq_sub1`,
  `norm_A_residual_eq_sub2`).
- Genuine SPD counterexamples (`exists_norm_residual_one_paper_formula_ne`,
  `exists_lqTauBar_two_paper_formula_ne`, and `exists_alg_minares_step_three_discrepancies` in
  `MinAresEquiv.lean`) for source typos at `minares.tex:1250`, `1241`, `1020`, `1025–1031`,
  and `1039–1040`.

## Main declarations

- `Papers.arxiv_2310_01757.lqL`, `lqP`, `qrNU_eq_lqL_mul_lqP`, `isUnit_lqL_iff_isUnit_qrNU`.
- `Papers.arxiv_2310_01757.lqPVec`, `lqTVec`, `lqPVec_eq_diag_lqP_mul_transpose_qrTQ`,
  `lqL_toEuclideanLin_lqTVec`, `norm_residual_eq_norm_lqPVec_sub_embedTopVec`.
- `Papers.arxiv_2310_01757.lqPi_eq_lqTau`, `norm_residual_one_eq`, `norm_residual_eq`,
  `norm_residual_sub1_one_eq`, `norm_residual_sub1_eq`, `norm_residual_sub2_one_eq`,
  `norm_residual_sub2_eq`, `norm_residual_sub3_eq_zero_of_mem_range`.
- `Papers.arxiv_2310_01757.exists_norm_residual_one_paper_formula_ne`,
  `Papers.arxiv_2310_01757.exists_lqTauBar_two_paper_formula_ne`.

## Source correspondence

- `minares.tex` (`arXiv:2310.01757`, lines 1001–1295):
  `\eqref{eq:lq_Uk}` / `\eqref{lq_formula}` (`1083–1200`), `\eqref{eq:norm_r}`–`\eqref{eq:tau_k}`
  (`1203–1245`), `\label{lemma:residual}` / `\eqref{eq:norm_rk}` (`1248–1284`),
  `\eqref{eq:Ar_estimate2}` (`1290–1294`).

## Formalization Notes

- `\eqref{eq:tau_k}` (`minares.tex:1241`) & Alg. 4.1 (`1020, 1040`): `\bar{\tau}_k` uses
  single-bar `\bar{\tau}_{k-1}` instead of `\bar{\bar{\tau}}_{k-1}`
  (`exists_lqTauBar_two_paper_formula_ne`).
- Alg. 4.1 (`minares.tex:1039` & `1025–1031`, `k ≥ 3` branch): line `1039` writes single-bar
  `\bar{\tau}_{k-1}` instead of `\bar{\bar{\tau}}_{k-1}`, and lines `1025–1027` use
  `\delta_k` before line `1030` defines it (counterexample in `MinAresEquiv.lean`).
- `\eqref{eq:norm_rk}` (`minares.tex:1250`): `\|r_1\|` uses `\bar{\pi}_1^2 - \bar{\tau}_1^2` instead
  of `(\bar{\pi}_1 - \bar{\tau}_1)^2` (`exists_norm_residual_one_paper_formula_ne`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_01757

open Matrix
open scoped Matrix InnerProductSpace

section Helpers
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma toEuclideanLin_mul_apply {J K L : Type*} [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L] (M : Matrix J K ℝ) (N : Matrix K L ℝ) (v : EuclideanSpace ℝ L) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]

private lemma fin_ne_of_val_ne {n : ℕ} {i j : Fin n} (h : (i : ℕ) ≠ (j : ℕ)) : i ≠ j :=
  fun hij ↦ h (congrArg Fin.val hij)

end Helpers

/-! ### 1. Right-Reflection LQ Factorization $U_k = \hat{L}_k \hat{P}_k$ (`\eqref{eq:lq_Uk}`) -/

section LqFactorization
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Recursive state `(lqPsiBarBar m, lqThetaBar m, lqPsiBar (m + 1))` for `m : ℕ` (`k = m + 2`). -/
private def lqAux (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) : ℕ → ℝ × ℝ × ℝ
  | 0 =>
    let pbb := symOrthoRadius (qrNMu A b 0) (qrNPhi A b 0)
    let cs := symOrthoCos (qrNMu A b 0) (qrNPhi A b 0)
    let ss := symOrthoSin (qrNMu A b 0) (qrNPhi A b 0)
    (pbb, ss * qrNMu A b 1, -cs * qrNMu A b 1)
  | m + 1 =>
    let st := lqAux A b m
    let cr := symOrthoCos st.1 (qrNRho A b m)
    let sr := symOrthoSin st.1 (qrNRho A b m)
    let delta := sr * st.2.1 - cr * qrNPhi A b (m + 1)
    let eta := -cr * qrNMu A b (m + 2)
    (symOrthoRadius st.2.2 delta, symOrthoSin st.2.2 delta * eta, -symOrthoCos st.2.2 delta * eta)

/-- Provisional bottom-right diagonal entry $\bar{\psi}_{j+1}$ of $\hat{L}_{j+1}$
(`minares.tex:1098, 1124, 1198`, 0-based `j`). -/
def lqPsiBar (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) : ℕ → ℝ
  | 0 => qrNMu A b 0 | m + 1 => (lqAux A b m).2.2

/-- Intermediate penultimate diagonal entry $\bar{\bar{\psi}}_{m+1}$ of $\hat{L}_{m+2}$
(`minares.tex:1116, 1182`, 0-based `m`). -/
def lqPsiBarBar (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) : ℝ := (lqAux A b m).1

/-- Provisional last-row subdiagonal entry $\bar{\theta}_{m+1}$ of $\hat{L}_{m+2}$
(`minares.tex:1122, 1197`, 0-based `m`). -/
def lqThetaBar (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) : ℝ := (lqAux A b m).2.1

/-- Finalized diagonal entry $\psi_{m+1} = \sqrt{\bar{\bar{\psi}}_{m+1}^2 + \rho_{m+1}^2}$ of
$\hat{L}_k$ (`minares.tex:1177`, 0-based `m`). -/
def lqPsi (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) : ℝ :=
  symOrthoRadius (lqPsiBarBar A b m) (qrNRho A b m)

/-- Cosine $\hat{c}_{2m+2}$ zeroing $\rho_{m+1}$ on columns `(m, m + 2)` (`minares.tex:1179`). -/
def lqCosRho (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) : ℝ :=
  symOrthoCos (lqPsiBarBar A b m) (qrNRho A b m)

/-- Sine $\hat{s}_{2m+2}$ zeroing $\rho_{m+1}$ on columns `(m, m + 2)` (`minares.tex:1181`). -/
def lqSinRho (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) : ℝ :=
  symOrthoSin (lqPsiBarBar A b m) (qrNRho A b m)

/-- Finalized first-subdiagonal entry $\theta_{m+1}$ of $\hat{L}_k$ (`\eqref{lq_formula}`,
`minares.tex:1193`). -/
def lqTheta (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) : ℝ :=
  lqCosRho A b m * lqThetaBar A b m + lqSinRho A b m * qrNPhi A b (m + 1)

/-- Intermediate superdiagonal entry $\delta_{j+1}$ created by $\hat{P}_{j-1, j+1}$ (`j = m + 2`,
`\eqref{lq_formula}`, `minares.tex:1194`). -/
def lqDelta (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) : ℕ → ℝ
  | 0 => 0 | 1 => qrNPhi A b 0
  | m + 2 => lqSinRho A b m * lqThetaBar A b m - lqCosRho A b m * qrNPhi A b (m + 1)

/-- Finalized second-subdiagonal entry $\omega_{m+1}$ of $\hat{L}_k$ (`\eqref{lq_formula}`,
`minares.tex:1195`). -/
def lqOmega (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) : ℝ :=
  lqSinRho A b m * qrNMu A b (m + 2)

/-- Intermediate bottom-right entry $\eta_{j+1}$ created by $\hat{P}_{j-1, j+1}$ (`j = m + 2`,
`\eqref{lq_formula}`, `minares.tex:1196`). -/
def lqEta (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) : ℕ → ℝ
  | 0 => qrNMu A b 0 | 1 => qrNMu A b 1
  | m + 2 => -lqCosRho A b m * qrNMu A b (m + 2)

/-- Cosine $\hat{c}_{2m+1}$ zeroing the `(m, m + 1)` superdiagonal entry (`minares.tex:1118, 1184`).
-/
def lqCosSub (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) : ℝ :=
  symOrthoCos (lqPsiBar A b m) (lqDelta A b (m + 1))

/-- Sine $\hat{s}_{2m+1}$ zeroing the `(m, m + 1)` superdiagonal entry (`minares.tex:1120, 1186`).
-/
def lqSinSub (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) : ℝ :=
  symOrthoSin (lqPsiBar A b m) (lqDelta A b (m + 1))

section
variable (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)

@[simp, grind =] theorem lqPsiBar_zero : lqPsiBar A b 0 = qrNMu A b 0 := by rfl
@[simp, grind =] theorem lqDelta_zero : lqDelta A b 0 = 0 := by rfl
@[simp, grind =] theorem lqDelta_one : lqDelta A b 1 = qrNPhi A b 0 := by rfl
@[simp, grind =] theorem lqDelta_add_two (m : ℕ) :
    lqDelta A b (m + 2) =
      lqSinRho A b m * lqThetaBar A b m - lqCosRho A b m * qrNPhi A b (m + 1) := by rfl
@[simp, grind =] theorem lqEta_zero : lqEta A b 0 = qrNMu A b 0 := by rfl
@[simp, grind =] theorem lqEta_one : lqEta A b 1 = qrNMu A b 1 := by rfl
@[simp, grind =] theorem lqEta_add_two (m : ℕ) :
    lqEta A b (m + 2) = -lqCosRho A b m * qrNMu A b (m + 2) := by rfl
theorem lqPsi_def (m : ℕ) :
    lqPsi A b m = symOrthoRadius (lqPsiBarBar A b m) (qrNRho A b m) := by rfl
theorem lqCosRho_def (m : ℕ) :
    lqCosRho A b m = symOrthoCos (lqPsiBarBar A b m) (qrNRho A b m) := by rfl
theorem lqSinRho_def (m : ℕ) :
    lqSinRho A b m = symOrthoSin (lqPsiBarBar A b m) (qrNRho A b m) := by rfl
theorem lqTheta_def (m : ℕ) :
    lqTheta A b m = lqCosRho A b m * lqThetaBar A b m + lqSinRho A b m * qrNPhi A b (m + 1) := by
  rfl
theorem lqOmega_def (m : ℕ) : lqOmega A b m = lqSinRho A b m * qrNMu A b (m + 2) := by rfl
theorem lqCosSub_def (m : ℕ) :
    lqCosSub A b m = symOrthoCos (lqPsiBar A b m) (lqDelta A b (m + 1)) := by rfl
theorem lqSinSub_def (m : ℕ) :
    lqSinSub A b m = symOrthoSin (lqPsiBar A b m) (lqDelta A b (m + 1)) := by rfl
theorem lqPsiBarBar_def (m : ℕ) :
    lqPsiBarBar A b m = symOrthoRadius (lqPsiBar A b m) (lqDelta A b (m + 1)) := by
  cases m <;> rfl
@[simp, grind =] theorem lqThetaBar_def (m : ℕ) :
    lqThetaBar A b m = lqSinSub A b m * lqEta A b (m + 1) := by cases m <;> rfl
@[simp, grind =] theorem lqPsiBar_succ (m : ℕ) :
    lqPsiBar A b (m + 1) = -lqCosSub A b m * lqEta A b (m + 1) := by cases m <;> rfl
theorem lqPsiBarBar_zero :
    lqPsiBarBar A b 0 = symOrthoRadius (qrNMu A b 0) (qrNPhi A b 0) := by rfl
theorem lqThetaBar_zero : lqThetaBar A b 0 = lqSinSub A b 0 * qrNMu A b 1 := by rfl
theorem lqPsiBar_one : lqPsiBar A b 1 = -lqCosSub A b 0 * qrNMu A b 1 := by rfl
@[simp, grind =] theorem lqCosRho_sq_add_lqSinRho_sq (m : ℕ) :
    lqCosRho A b m ^ 2 + lqSinRho A b m ^ 2 = 1 := symOrthoCos_sq_add_symOrthoSin_sq _ _
@[simp, grind =] theorem lqCosRho_mul_add_lqSinRho_mul (m : ℕ) :
    lqCosRho A b m * lqPsiBarBar A b m + lqSinRho A b m * qrNRho A b m = lqPsi A b m :=
  symOrthoCos_mul_add_symOrthoSin_mul _ _
@[simp, grind =] theorem lqSinRho_mul_sub_lqCosRho_mul (m : ℕ) :
    lqSinRho A b m * lqPsiBarBar A b m - lqCosRho A b m * qrNRho A b m = 0 :=
  symOrthoSin_mul_sub_symOrthoCos_mul _ _
@[simp, grind =] theorem lqCosSub_sq_add_lqSinSub_sq (m : ℕ) :
    lqCosSub A b m ^ 2 + lqSinSub A b m ^ 2 = 1 := symOrthoCos_sq_add_symOrthoSin_sq _ _
@[simp, grind =] theorem lqCosSub_mul_add_lqSinSub_mul (m : ℕ) :
    lqCosSub A b m * lqPsiBar A b m + lqSinSub A b m * lqDelta A b (m + 1) = lqPsiBarBar A b m := by
  rw [lqPsiBarBar_def]; exact symOrthoCos_mul_add_symOrthoSin_mul _ _
@[simp, grind =] theorem lqSinSub_mul_sub_lqCosSub_mul (m : ℕ) :
    lqSinSub A b m * lqPsiBar A b m - lqCosSub A b m * lqDelta A b (m + 1) = 0 :=
  symOrthoSin_mul_sub_symOrthoCos_mul _ _
theorem lqPsiBarBar_nonneg (m : ℕ) : 0 ≤ lqPsiBarBar A b m := by
  rw [lqPsiBarBar_def]; exact symOrthoRadius_nonneg _ _
theorem lqPsi_nonneg (m : ℕ) : 0 ≤ lqPsi A b m := symOrthoRadius_nonneg _ _
theorem lqCosRho_mul_lqPsi (m : ℕ) : lqCosRho A b m * lqPsi A b m = lqPsiBarBar A b m := by
  linear_combination -lqCosRho A b m * lqCosRho_mul_add_lqSinRho_mul A b m -
    lqSinRho A b m * lqSinRho_mul_sub_lqCosRho_mul A b m +
    lqPsiBarBar A b m * lqCosRho_sq_add_lqSinRho_sq A b m
end

/-- Lower three-band triangular factor $\hat{L}_k \in M_{k \times k}(\mathbb{R})$ of $U_k$
(`\eqref{eq:lq_Uk}`, `minares.tex:1084–1095`). -/
def lqL (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  of fun (i j : Fin k) ↦
    if (i : ℕ) = (j : ℕ) then
      if (i : ℕ) + 1 = k then lqPsiBar A b i
      else if (i : ℕ) + 2 = k then lqPsiBarBar A b i else lqPsi A b i
    else if (j : ℕ) + 1 = (i : ℕ) then
      if (i : ℕ) + 1 = k then lqThetaBar A b j else lqTheta A b j
    else if (j : ℕ) + 2 = (i : ℕ) then lqOmega A b j else 0

section
variable (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
theorem lqL_def (k : ℕ) : lqL A b k = of fun (i j : Fin k) ↦
    if (i : ℕ) = (j : ℕ) then
      if (i : ℕ) + 1 = k then lqPsiBar A b i
      else if (i : ℕ) + 2 = k then lqPsiBarBar A b i else lqPsi A b i
    else if (j : ℕ) + 1 = (i : ℕ) then
      if (i : ℕ) + 1 = k then lqThetaBar A b j else lqTheta A b j
    else if (j : ℕ) + 2 = (i : ℕ) then lqOmega A b j else 0 := by rfl
theorem lqL_apply (k : ℕ) (i j : Fin k) : lqL A b k i j =
    if (i : ℕ) = (j : ℕ) then
      if (i : ℕ) + 1 = k then lqPsiBar A b i
      else if (i : ℕ) + 2 = k then lqPsiBarBar A b i else lqPsi A b i
    else if (j : ℕ) + 1 = (i : ℕ) then
      if (i : ℕ) + 1 = k then lqThetaBar A b j else lqTheta A b j
    else if (j : ℕ) + 2 = (i : ℕ) then lqOmega A b j else 0 := by rfl
theorem lqL_apply_self (k : ℕ) (i : Fin k) : lqL A b k i i =
    if (i : ℕ) + 1 = k then lqPsiBar A b i
    else if (i : ℕ) + 2 = k then lqPsiBarBar A b i else lqPsi A b i := by simp [lqL]
@[simp, grind =] theorem lqL_apply_of_gt (k : ℕ) {i j : Fin k} (hij : (i : ℕ) < (j : ℕ)) :
    lqL A b k i j = 0 := by rw [lqL_apply]; split_ifs <;> first | rfl | omega
theorem lqL_apply_of_gt_add_two (k : ℕ) {i j : Fin k} (hij : (j : ℕ) + 2 < (i : ℕ)) :
    lqL A b k i j = 0 := by rw [lqL_apply]; split_ifs <;> first | rfl | omega
/-- Leading $(k - 2) \times (k - 2)$ block of $\hat{L}_k$ has finalized entries independent of $k$.
-/
theorem lqL_apply_of_add_two_lt {k m : ℕ} {i : Fin k} {j : Fin k} {i' : Fin m} {j' : Fin m}
    (hk : (i : ℕ) + 2 < k) (hm : (i' : ℕ) + 2 < m)
    (hi : (i : ℕ) = (i' : ℕ)) (hj : (j : ℕ) = (j' : ℕ)) :
    lqL A b k i j = lqL A b m i' j' := by
  rw [lqL_apply, lqL_apply]
  simp only [hi, hj, show (i' : ℕ) + 1 ≠ k by omega, show (i' : ℕ) + 2 ≠ k by omega,
    show (i' : ℕ) + 1 ≠ m by omega, show (i' : ℕ) + 2 ≠ m by omega, ↓reduceIte]
theorem transpose_lqL_blockTriangular (k : ℕ) : (lqL A b k)ᵀ.BlockTriangular id :=
  fun _ _ hij ↦ lqL_apply_of_gt A b k hij
theorem det_lqL (k : ℕ) : (lqL A b k).det = ∏ i : Fin k, lqL A b k i i := by
  rw [← det_transpose, det_of_isUpperTriangular (transpose_lqL_blockTriangular A b k)]; simp
end

/-- Block-diagonal extension $\mathrm{diag}(M, 1) \in M_{(k+1) \times (k+1)}(\mathbb{R})$. -/
def extendDiagOne (k : ℕ) (M : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  of fun (i j : Fin (k + 1)) ↦
    if hi : (i : ℕ) < k then if hj : (j : ℕ) < k then M ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if (j : ℕ) = k then 1 else 0

theorem extendDiagOne_def (k : ℕ) (M : Matrix (Fin k) (Fin k) ℝ) :
    extendDiagOne k M = of fun (i j : Fin (k + 1)) ↦
      if hi : (i : ℕ) < k then if hj : (j : ℕ) < k then M ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else if (j : ℕ) = k then 1 else 0 := by rfl
theorem extendDiagOne_apply (k : ℕ) (M : Matrix (Fin k) (Fin k) ℝ) (i j : Fin (k + 1)) :
    extendDiagOne k M i j =
      if hi : (i : ℕ) < k then if hj : (j : ℕ) < k then M ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else if (j : ℕ) = k then 1 else 0 := by rfl
@[simp, grind =] theorem extendDiagOne_castSucc_castSucc (k : ℕ) (M : Matrix (Fin k) (Fin k) ℝ)
    (i j : Fin k) : extendDiagOne k M i.castSucc j.castSucc = M i j := by
  simp [extendDiagOne_apply, i.isLt, j.isLt]
@[simp, grind =] theorem extendDiagOne_castSucc_last (k : ℕ) (M : Matrix (Fin k) (Fin k) ℝ)
    (i : Fin k) : extendDiagOne k M i.castSucc (Fin.last k) = 0 := by
  simp [extendDiagOne_apply, i.isLt]
@[simp, grind =] theorem extendDiagOne_last_castSucc (k : ℕ) (M : Matrix (Fin k) (Fin k) ℝ)
    (j : Fin k) : extendDiagOne k M (Fin.last k) j.castSucc = 0 := by
  simp [extendDiagOne_apply, j.isLt.ne]
@[simp, grind =] theorem extendDiagOne_last_last (k : ℕ) (M : Matrix (Fin k) (Fin k) ℝ) :
    extendDiagOne k M (Fin.last k) (Fin.last k) = 1 := by simp [extendDiagOne_apply]
@[simp, grind =] theorem transpose_extendDiagOne (k : ℕ) (M : Matrix (Fin k) (Fin k) ℝ) :
    (extendDiagOne k M)ᵀ = extendDiagOne k Mᵀ := by
  ext i j; rw [transpose_apply, extendDiagOne_apply, extendDiagOne_apply]
  have := i.isLt; have := j.isLt; split_ifs <;> first | rfl | omega
@[simp, grind =] theorem extendDiagOne_mul (k : ℕ) (M N : Matrix (Fin k) (Fin k) ℝ) :
    extendDiagOne k M * extendDiagOne k N = extendDiagOne k (M * N) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i₀, rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j₀, rfl⟩ | rfl <;> simp [Matrix.mul_apply]
@[simp, grind =] theorem extendDiagOne_one (k : ℕ) :
    extendDiagOne k (1 : Matrix (Fin k) (Fin k) ℝ) = 1 := by
  ext i j; rcases Fin.eq_castSucc_or_eq_last i with ⟨i₀, rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j₀, rfl⟩ | rfl
  · simp [Matrix.one_apply]
  · simp [Fin.ext_iff, i₀.isLt.ne]
  · simp [Fin.ext_iff, j₀.isLt.ne']
  · simp
theorem extendDiagOne_mem_unitaryGroup {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M ∈ unitaryGroup (Fin k) ℝ) : extendDiagOne k M ∈ unitaryGroup (Fin (k + 1)) ℝ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hM ⊢
  rw [transpose_extendDiagOne, extendDiagOne_mul, hM, extendDiagOne_one]

/-- Transpose $\hat{P}_k^T \in M_{k \times k}(\mathbb{R})$ of the orthogonal LQ factor $\hat{P}_k$
(`minares.tex:1096`). -/
def lqPTranspose (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) : (k : ℕ) → Matrix (Fin k) (Fin k) ℝ
  | 0 => 1 | 1 => 1
  | 2 => symReflect (0 : Fin 2) (1 : Fin 2) (lqCosSub A b 0) (lqSinSub A b 0)
  | m + 3 =>
    extendDiagOne (m + 2) (lqPTranspose A b (m + 2)) *
      symReflect (⟨m, by omega⟩ : Fin (m + 3)) ⟨m + 2, by omega⟩ (lqCosRho A b m) (lqSinRho A b m) *
      symReflect (⟨m + 1, by omega⟩ : Fin (m + 3)) ⟨m + 2, by omega⟩
        (lqCosSub A b (m + 1)) (lqSinSub A b (m + 1))

/-- Orthogonal factor $\hat{P}_k \in M_{k \times k}(\mathbb{R})$ of $U_k = \hat{L}_k \hat{P}_k$
(`\eqref{eq:lq_Uk}`, `minares.tex:1084, 1096`). -/
def lqP (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  (lqPTranspose A b k)ᵀ

section
variable (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
theorem lqP_def (k : ℕ) : lqP A b k = (lqPTranspose A b k)ᵀ := by rfl
theorem transpose_lqP (k : ℕ) : (lqP A b k)ᵀ = lqPTranspose A b k :=
  transpose_transpose _
@[simp, grind =] theorem lqPTranspose_zero : lqPTranspose A b 0 = 1 := by rfl
@[simp, grind =] theorem lqPTranspose_one : lqPTranspose A b 1 = 1 := by rfl
theorem lqPTranspose_two : lqPTranspose A b 2 =
    symReflect (0 : Fin 2) (1 : Fin 2) (lqCosSub A b 0) (lqSinSub A b 0) := by rfl
theorem lqPTranspose_add_three (m : ℕ) : lqPTranspose A b (m + 3) =
    extendDiagOne (m + 2) (lqPTranspose A b (m + 2)) *
      symReflect (⟨m, by omega⟩ : Fin (m + 3)) ⟨m + 2, by omega⟩
        (lqCosRho A b m) (lqSinRho A b m) *
      symReflect (⟨m + 1, by omega⟩ : Fin (m + 3)) ⟨m + 2, by omega⟩
        (lqCosSub A b (m + 1)) (lqSinSub A b (m + 1)) := by rfl
theorem lqPTranspose_mem_unitaryGroup (k : ℕ) : lqPTranspose A b k ∈ unitaryGroup (Fin k) ℝ := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | _ | m
    · exact one_mem _
    · exact one_mem _
    · exact symReflect_mem_unitaryGroup (by decide) (lqCosSub_sq_add_lqSinSub_sq A b 0)
    · rw [show m + 1 + 1 + 1 = m + 3 from rfl, lqPTranspose_add_three]
      exact mul_mem (mul_mem (extendDiagOne_mem_unitaryGroup (ih (m + 2) (by omega)))
          (symReflect_mem_unitaryGroup (fin_ne_of_val_ne (by simp))
            (lqCosRho_sq_add_lqSinRho_sq A b m)))
        (symReflect_mem_unitaryGroup (fin_ne_of_val_ne (by simp))
          (lqCosSub_sq_add_lqSinSub_sq A b (m + 1)))
theorem lqP_mem_unitaryGroup (k : ℕ) : lqP A b k ∈ unitaryGroup (Fin k) ℝ :=
  transpose_mem_unitaryGroup_iff.mpr (lqPTranspose_mem_unitaryGroup A b k)
@[simp, grind =] theorem transpose_lqP_mul_self (k : ℕ) : (lqP A b k)ᵀ * lqP A b k = 1 := by
  simpa only [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    using lqP_mem_unitaryGroup A b k
@[simp, grind =] theorem lqP_mul_transpose_self (k : ℕ) : lqP A b k * (lqP A b k)ᵀ = 1 := by
  simpa only [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    using lqP_mem_unitaryGroup A b k
@[simp, grind =] theorem norm_lqP_toEuclideanLin (k : ℕ) (v : EuclideanSpace ℝ (Fin k)) :
    ‖(lqP A b k).toEuclideanLin v‖ = ‖v‖ :=
  (IsUnitaryCols.of_mem_unitaryGroup (lqP_mem_unitaryGroup A b k)).norm_toEuclideanLin v
private lemma qrNU_mul_lqPTranspose_one : qrNU A b 1 * lqPTranspose A b 1 = lqL A b 1 := by
  ext i j; obtain rfl : i = 0 := Fin.ext (by omega); obtain rfl : j = 0 := Fin.ext (by omega)
  rw [lqPTranspose_one, mul_one, qrNU_apply_self, lqL_apply_self]; simp
private lemma qrNU_mul_lqPTranspose_two : qrNU A b 2 * lqPTranspose A b 2 = lqL A b 2 := by
  rw [lqPTranspose_two]; have hpq : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  ext i j; fin_cases i <;> fin_cases j
  · change (qrNU A b 2 * symReflect (0 : Fin 2) 1 (lqCosSub A b 0) (lqSinSub A b 0)) 0 0 = _
    rw [mul_symReflect_apply_p hpq, qrNU_apply_self, qrNU_apply, lqL_apply_self]
    simp only [Fin.val_zero, Fin.val_one, zero_add, show (0 : ℕ) ≠ 1 by omega,
      show (1 : ℕ) ≠ 2 by omega, ↓reduceIte, ← lqPsiBar_zero, ← lqDelta_one]
    rw [mul_comm (lqPsiBar A b 0), mul_comm (lqDelta A b 1)]
    exact lqCosSub_mul_add_lqSinSub_mul A b 0
  · change (qrNU A b 2 * symReflect (0 : Fin 2) 1 (lqCosSub A b 0) (lqSinSub A b 0)) 0 1 = _
    rw [mul_symReflect_apply_q hpq, qrNU_apply_self, qrNU_apply, lqL_apply_of_gt A b 2 (by simp)]
    simp only [Fin.val_zero, Fin.val_one, zero_add, show (0 : ℕ) ≠ 1 by omega, ↓reduceIte,
      ← lqPsiBar_zero, ← lqDelta_one]; linear_combination lqSinSub_mul_sub_lqCosSub_mul A b 0
  · change (qrNU A b 2 * symReflect (0 : Fin 2) 1 (lqCosSub A b 0) (lqSinSub A b 0)) 1 0 = _
    rw [mul_symReflect_apply_p hpq, qrNU_apply_of_lt A b 2 (by simp), qrNU_apply_self, lqL_apply]
    simp [mul_comm]
  · change (qrNU A b 2 * symReflect (0 : Fin 2) 1 (lqCosSub A b 0) (lqSinSub A b 0)) 1 1 = _
    rw [mul_symReflect_apply_q hpq, qrNU_apply_of_lt A b 2 (by simp), qrNU_apply_self,
      lqL_apply_self]; simp; ring

private lemma qrNU_mul_lqPTranspose_step (m : ℕ)
    (ih_prev : qrNU A b (m + 2) * lqPTranspose A b (m + 2) = lqL A b (m + 2)) :
    qrNU A b (m + 3) * lqPTranspose A b (m + 3) = lqL A b (m + 3) := by
  set M₀ := qrNU A b (m + 3) * extendDiagOne (m + 2) (lqPTranspose A b (m + 2))
  have hM₀ : ∀ (i j : Fin (m + 3)), M₀ i j =
      if hi : (i : ℕ) < m + 2 then
        if hj : (j : ℕ) < m + 2 then lqL A b (m + 2) ⟨i, hi⟩ ⟨j, hj⟩
        else qrNU A b (m + 3) i (Fin.last (m + 2))
      else if (j : ℕ) = m + 2 then qrNMu A b (m + 2) else 0 := fun i j ↦ by
    dsimp [M₀]; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i₀, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j₀, rfl⟩ | rfl
    · simp only [Fin.val_castSucc, i₀.isLt, j₀.isLt, ↓reduceDIte, extendDiagOne_castSucc_castSucc,
        extendDiagOne_last_castSucc, mul_zero, add_zero, Fin.eta]
      rw [← ih_prev, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun s _ ↦ congrArg (· * lqPTranspose A b (m + 2) s j₀)
        (qrNU_apply_eq_of_val_eq A b (by simp) (by simp))
    · simp [i₀.isLt]
    · simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, Fin.val_castSucc, j₀.isLt.ne,
        ↓reduceIte, extendDiagOne_last_castSucc, mul_zero, add_zero]
      exact Finset.sum_eq_zero fun s _ ↦ by
        rw [qrNU_apply_of_lt A b (m + 3) (by simp [s.isLt]), zero_mul]
    · simp
  rw [lqPTranspose_add_three, ← Matrix.mul_assoc (qrNU A b (m + 3)),
    ← Matrix.mul_assoc (qrNU A b (m + 3))]
  let p : Fin (m + 3) := ⟨m, by omega⟩; let q : Fin (m + 3) := ⟨m + 1, by omega⟩
  let w : Fin (m + 3) := ⟨m + 2, by omega⟩
  have hpv : (p : ℕ) = m := rfl; have hqv : (q : ℕ) = m + 1 := rfl
  have hwv : (w : ℕ) = m + 2 := rfl
  have hpq : p ≠ q := fin_ne_of_val_ne (by dsimp [p, q]; omega)
  have hpw : p ≠ w := fin_ne_of_val_ne (by dsimp [p, w]; omega)
  have hqw : q ≠ w := fin_ne_of_val_ne (by dsimp [q, w]; omega)
  set M₁ := M₀ * symReflect p w (lqCosRho A b m) (lqSinRho A b m)
  ext i j
  change (M₁ * symReflect q w (lqCosSub A b (m + 1)) (lqSinSub A b (m + 1))) i j =
    lqL A b (m + 3) i j
  have hM₀_iw : ∀ {r : Fin (m + 3)}, (r : ℕ) < m → M₀ r w = 0 := fun {r} hr ↦ by
    rw [hM₀ r w]; simp only [show (r : ℕ) < m + 2 by omega, hwv, lt_self_iff_false, ↓reduceDIte]
    exact qrNU_apply_of_gt_add_two A b (m + 3) (by dsimp [w]; omega)
  have hM₀_ip : ∀ {r : Fin (m + 3)}, (r : ℕ) < m → M₀ r p = 0 := fun {r} hr ↦ by
    rw [hM₀ r p]; simp only [show (r : ℕ) < m + 2 by omega, hpv, show m < m + 2 by omega,
      ↓reduceDIte]; exact lqL_apply_of_gt A b (m + 2) (by simp [hr])
  have hM₀_iq : ∀ {r : Fin (m + 3)}, (r : ℕ) < m + 1 → M₀ r q = 0 := fun {r} hr ↦ by
    rw [hM₀ r q]; simp only [show (r : ℕ) < m + 2 by omega, hqv, show m + 1 < m + 2 by omega,
      ↓reduceDIte]; exact lqL_apply_of_gt A b (m + 2) (by simp [hr])
  have hM₀_pp : M₀ p p = lqPsiBarBar A b m := by rw [hM₀ p p]; simp [hpv, lqL_apply]
  have hM₀_pw : M₀ p w = qrNRho A b m := by rw [hM₀ p w]; simp [hpv, hwv, Fin.last]
  have hM₀_qp : M₀ q p = lqThetaBar A b m := by rw [hM₀ q p]; simp [hqv, hpv, lqL_apply]
  have hM₀_qq : M₀ q q = lqPsiBar A b (m + 1) := by rw [hM₀ q q]; simp [hqv, lqL_apply]
  have hM₀_qw : M₀ q w = qrNPhi A b (m + 1) := by rw [hM₀ q w]; simp [hqv, hwv, Fin.last]
  have hM₀_wp : M₀ w p = 0 := by rw [hM₀ w p]; simp [hwv, hpv]
  have hM₀_wq : M₀ w q = 0 := by rw [hM₀ w q]; simp [hwv, hqv]
  have hM₀_ww : M₀ w w = qrNMu A b (m + 2) := by rw [hM₀ w w]; simp [hwv]
  have hz : lqPsiBarBar A b m * lqSinRho A b m - qrNRho A b m * lqCosRho A b m = 0 := by
    linear_combination lqSinRho_mul_sub_lqCosRho_mul A b m
  have hd : lqThetaBar A b m * lqSinRho A b m - qrNPhi A b (m + 1) * lqCosRho A b m =
      lqDelta A b (m + 2) := by rw [lqDelta_add_two]; ring
  by_cases hjlt : (j : ℕ) < m
  · rw [mul_symReflect_apply_of_ne (fin_ne_of_val_ne (by dsimp [q]; omega))
      (fin_ne_of_val_ne (by dsimp [w]; omega))]
    dsimp [M₁]
    rw [mul_symReflect_apply_of_ne (fin_ne_of_val_ne (by dsimp [p]; omega))
      (fin_ne_of_val_ne (by dsimp [w]; omega)), hM₀ i j]
    by_cases hiw : (i : ℕ) < m + 2
    · simp only [hiw, show (j : ℕ) < m + 2 by omega, ↓reduceDIte, lqL_apply]
      split_ifs <;> first | rfl | omega
    · simp only [hiw, ↓reduceDIte, show (j : ℕ) ≠ m + 2 by omega, ↓reduceIte]
      exact (lqL_apply_of_gt_add_two A b (m + 3) (by have := i.isLt; omega)).symm
  · rcases eq_or_lt_of_le (not_lt.mp hjlt) with hjp_val | hjgt
    · obtain rfl : j = p := Fin.ext hjp_val.symm
      rw [mul_symReflect_apply_of_ne hpq hpw]; dsimp [M₁]; rw [mul_symReflect_apply_p hpw]
      rcases lt_trichotomy (i : ℕ) m with hilt | hieq | higt
      · rw [hM₀_ip hilt, hM₀_iw hilt,
          lqL_apply_of_gt A b (m + 3) (show (i : ℕ) < (p : ℕ) by rw [hpv]; exact hilt)]; ring
      · obtain rfl : i = p := Fin.ext (hieq.trans hpv.symm)
        rw [hM₀_pp, hM₀_pw, lqL_apply_self, hpv]
        simp only [show m + 1 ≠ m + 3 by omega, show m + 2 ≠ m + 3 by omega, ↓reduceIte]
        rw [mul_comm (lqPsiBarBar A b m), mul_comm (qrNRho A b m)]
        exact lqCosRho_mul_add_lqSinRho_mul A b m
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt higt) with hiq_val | higt1
        · obtain rfl : i = q := Fin.ext (hiq_val.symm.trans hqv.symm)
          rw [hM₀_qp, hM₀_qw, lqL_apply, hqv, hpv]
          split_ifs <;> first | omega | (rw [lqTheta_def]; ring)
        · obtain rfl : i = w := Fin.ext (show (i : ℕ) = m + 2 by have := i.isLt; omega)
          rw [hM₀_wp, hM₀_ww, lqL_apply, hwv, hpv]
          split_ifs <;> first | omega | (rw [lqOmega_def]; ring)
    · have hM₁q : M₁ i q = M₀ i q := mul_symReflect_apply_of_ne hpq.symm hqw _ _ M₀ i
      have hM₁w : M₁ i w = M₀ i p * lqSinRho A b m - M₀ i w * lqCosRho A b m :=
        mul_symReflect_apply_q hpw _ _ M₀ i
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjgt) with hjq_val | hjgt1
      · obtain rfl : j = q := Fin.ext (hjq_val.symm.trans hqv.symm)
        rw [mul_symReflect_apply_p hqw, hM₁q, hM₁w]
        rcases lt_trichotomy (i : ℕ) (m + 1) with hilt | hieq | higt
        · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hilt) with hilt0 | hieq0
          · rw [hM₀_iq hilt, hM₀_ip hilt0, hM₀_iw hilt0,
              lqL_apply_of_gt A b (m + 3) (show (i : ℕ) < (q : ℕ) by rw [hqv]; exact hilt)]; ring
          · obtain rfl : i = p := Fin.ext (hieq0.trans hpv.symm)
            rw [hM₀_iq hilt, hM₀_pp, hM₀_pw, lqL_apply_of_gt A b (m + 3) (by simp [hpv, hqv]),
              hz]; ring
        · obtain rfl : i = q := Fin.ext (hieq.trans hqv.symm)
          rw [hM₀_qq, hM₀_qp, hM₀_qw, lqL_apply_self, hqv]
          simp only [show m + 1 + 1 ≠ m + 3 by omega, ↓reduceIte]
          rw [hd, mul_comm (lqPsiBar A b (m + 1)), mul_comm (lqDelta A b (m + 2))]
          exact lqCosSub_mul_add_lqSinSub_mul A b (m + 1)
        · obtain rfl : i = w := Fin.ext (show (i : ℕ) = m + 2 by have := i.isLt; omega)
          rw [hM₀_wq, hM₀_wp, hM₀_ww, lqL_apply, hwv, hqv]
          split_ifs <;> first | omega | (rw [lqThetaBar_def, lqEta_add_two]; ring)
      · obtain rfl : j = w := Fin.ext (show (j : ℕ) = m + 2 by have := j.isLt; omega)
        rw [mul_symReflect_apply_q hqw, hM₁q, hM₁w]
        rcases lt_trichotomy (i : ℕ) (m + 1) with hilt | hieq | higt
        · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hilt) with hilt0 | hieq0
          · rw [hM₀_iq hilt, hM₀_ip hilt0, hM₀_iw hilt0,
              lqL_apply_of_gt A b (m + 3) (by simp [hwv]; omega)]; ring
          · obtain rfl : i = p := Fin.ext (hieq0.trans hpv.symm)
            rw [hM₀_iq hilt, hM₀_pp, hM₀_pw, lqL_apply_of_gt A b (m + 3) (by simp [hpv, hwv]),
              hz]; ring
        · obtain rfl : i = q := Fin.ext (hieq.trans hqv.symm)
          rw [hM₀_qq, hM₀_qp, hM₀_qw, lqL_apply_of_gt A b (m + 3) (by simp [hqv, hwv]), hd]
          linear_combination lqSinSub_mul_sub_lqCosSub_mul A b (m + 1)
        · obtain rfl : i = w := Fin.ext (show (i : ℕ) = m + 2 by have := i.isLt; omega)
          rw [hM₀_wq, hM₀_wp, hM₀_ww, lqL_apply_self, hwv]
          simp only [↓reduceIte, lqPsiBar_succ, lqEta_add_two]; ring

/-- Right-reflection identity $U_k \hat{P}_k^T = \hat{L}_k$ (`\eqref{eq:lq_Uk}`,
`minares.tex:1098–1200`). -/
theorem qrNU_mul_transpose_lqP (k : ℕ) : qrNU A b k * (lqP A b k)ᵀ = lqL A b k := by
  rw [transpose_lqP]
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | _ | m
    · ext i; exact Fin.elim0 i
    · exact qrNU_mul_lqPTranspose_one A b
    · exact qrNU_mul_lqPTranspose_two A b
    · exact qrNU_mul_lqPTranspose_step A b m (ih (m + 2) (by omega))

/-- LQ factorization $U_k = \hat{L}_k \hat{P}_k$ (`\eqref{eq:lq_Uk}`, `minares.tex:1084`). -/
theorem qrNU_eq_lqL_mul_lqP (k : ℕ) : qrNU A b k = lqL A b k * lqP A b k := by
  rw [← qrNU_mul_transpose_lqP A b k, Matrix.mul_assoc, transpose_lqP_mul_self, mul_one]

/-- Equivalence of non-singularity of $\hat{L}_k$ and $U_k$. -/
theorem isUnit_lqL_iff_isUnit_qrNU (k : ℕ) : IsUnit (lqL A b k) ↔ IsUnit (qrNU A b k) := by
  have hP : IsUnit (lqP A b k) :=
    isUnit_iff_exists.mpr ⟨(lqP A b k)ᵀ, lqP_mul_transpose_self A b k, transpose_lqP_mul_self A b k⟩
  have hPt : IsUnit (lqP A b k)ᵀ :=
    isUnit_iff_exists.mpr ⟨lqP A b k, transpose_lqP_mul_self A b k, lqP_mul_transpose_self A b k⟩
  exact ⟨fun hL ↦ qrNU_eq_lqL_mul_lqP A b k ▸ hL.mul hP,
    fun hU ↦ qrNU_mul_transpose_lqP A b k ▸ hU.mul hPt⟩

theorem lqL_diag_ne_zero_of_isUnit_qrNU {k : ℕ} (hU : IsUnit (qrNU A b k)) (i : Fin k) :
    lqL A b k i i ≠ 0 := by
  have hdet := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    ((isUnit_lqL_iff_isUnit_qrNU A b k).mpr hU))
  rw [det_lqL, Finset.prod_ne_zero_iff] at hdet; exact hdet i (Finset.mem_univ i)
theorem lqPsiBar_ne_zero_of_isUnit_qrNU {m : ℕ} (hU : IsUnit (qrNU A b (m + 1))) :
    lqPsiBar A b m ≠ 0 := by
  simpa [lqL_apply_self] using lqL_diag_ne_zero_of_isUnit_qrNU A b hU ⟨m, Nat.lt_succ_self m⟩
theorem lqPsiBarBar_pos_of_isUnit_qrNU {m : ℕ} (hU : IsUnit (qrNU A b (m + 2))) :
    0 < lqPsiBarBar A b m := by
  have h := lqL_diag_ne_zero_of_isUnit_qrNU A b hU ⟨m, by omega⟩; rw [lqL_apply_self] at h
  exact lt_of_le_of_ne (lqPsiBarBar_nonneg A b m)
    (Ne.symm (by simpa [show m + 1 ≠ m + 2 by omega] using h))
theorem lqPsi_pos_of_isUnit_qrNU {m : ℕ} (hU : IsUnit (qrNU A b (m + 3))) :
    0 < lqPsi A b m := by
  have h := lqL_diag_ne_zero_of_isUnit_qrNU A b hU ⟨m, by omega⟩; rw [lqL_apply_self] at h
  exact lt_of_le_of_ne (lqPsi_nonneg A b m)
    (Ne.symm (by simpa [show m + 1 ≠ m + 3 by omega, show m + 2 ≠ m + 3 by omega] using h))
end
theorem isUnit_qrNU_prefix_of_isUnit {A : Matrix I I ℝ} {b : EuclideanSpace ℝ I} {j k : ℕ}
    (hjk : j ≤ k) (hU : IsUnit (qrNU A b k)) : IsUnit (qrNU A b j) := by
  rw [isUnit_qrNU_iff] at hU ⊢; exact fun i ↦ hU ⟨i, lt_of_lt_of_le i.isLt hjk⟩
theorem lqPsiBar_ne_zero_of_le {A : Matrix I I ℝ} {b : EuclideanSpace ℝ I} {m k : ℕ}
    (hmk : m + 1 ≤ k) (hU : IsUnit (qrNU A b k)) : lqPsiBar A b m ≠ 0 :=
  lqPsiBar_ne_zero_of_isUnit_qrNU A b (isUnit_qrNU_prefix_of_isUnit hmk hU)
theorem lqPsiBarBar_pos_of_le {A : Matrix I I ℝ} {b : EuclideanSpace ℝ I} {m k : ℕ}
    (hmk : m + 2 ≤ k) (hU : IsUnit (qrNU A b k)) : 0 < lqPsiBarBar A b m :=
  lqPsiBarBar_pos_of_isUnit_qrNU A b (isUnit_qrNU_prefix_of_isUnit hmk hU)
theorem lqPsi_pos_of_le {A : Matrix I I ℝ} {b : EuclideanSpace ℝ I} {m k : ℕ}
    (hmk : m + 3 ≤ k) (hU : IsUnit (qrNU A b k)) : 0 < lqPsi A b m :=
  lqPsi_pos_of_isUnit_qrNU A b (isUnit_qrNU_prefix_of_isUnit hmk hU)
end LqFactorization

/-! ### 2. Coordinate Vectors $p_{k+1}$ and $t_k$, and Residual Norm `\eqref{eq:norm_r}` -/

section VectorsPT
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Recursive state `(lqPiBarBar m, lqPiBar (m + 1))` for `m : ℕ` (`\eqref{eq:pi_k}`,
`minares.tex:1227–1234`). -/
private def lqPiAux (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) : ℕ → ℝ × ℝ
  | 0 =>
    let cs := lqCosSub A b 0; let ss := lqSinSub A b 0
    (cs * qrTChi A b 0 + ss * qrTChi A b 1, ss * qrTChi A b 0 - cs * qrTChi A b 1)
  | m + 1 =>
    let st := lqPiAux A b m
    let ups := lqSinRho A b m * st.1 - lqCosRho A b m * qrTChi A b (m + 2)
    let cs := lqCosSub A b (m + 1); let ss := lqSinSub A b (m + 1)
    (cs * st.2 + ss * ups, ss * st.2 - cs * ups)

/-- Provisional component $\bar{\pi}_{j+1}$ of $p_{j+2}$ (`\eqref{eq:pi_k}`, 0-based `j`). -/
def lqPiBar (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) : ℕ → ℝ
  | 0 => qrTChi A b 0 | m + 1 => (lqPiAux A b m).2

/-- Intermediate component $\bar{\bar{\pi}}_{m+1}$ of $p_{m+3}$ (`\eqref{eq:pi_k}`, 0-based `m`). -/
def lqPiBarBar (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) : ℝ := (lqPiAux A b m).1

/-- Intermediate scalar $\upsilon_{j+1}$ (`j ≥ 1`, `\eqref{eq:pi_k}`, `minares.tex:1229, 1231`). -/
def lqUpsilon (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) : ℕ → ℝ
  | 0 => qrTChi A b 0 | 1 => qrTChi A b 1
  | m + 2 => lqSinRho A b m * lqPiBarBar A b m - lqCosRho A b m * qrTChi A b (m + 2)

/-- Finalized component $\pi_{m+1}$ of $p_{k+1}$ (`k ≥ m + 3`, `\eqref{eq:pi_k}`,
`minares.tex:1230`). -/
def lqPi (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (m : ℕ) : ℝ :=
  lqCosRho A b m * lqPiBarBar A b m + lqSinRho A b m * qrTChi A b (m + 2)

/-- Coordinate vector $p_{k+1} = (\pi_1, \dots, \pi_{k-2}, \bar{\bar{\pi}}_{k-1}, \bar{\pi}_k,
\bar{\chi}_{k+1})^T \in \mathbb{R}^{k+1}$ (`minares.tex:1212`). -/
def lqPVec (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 fun i : Fin (k + 1) ↦
    if (i : ℕ) = k then qrTChiBar A b k
    else if (i : ℕ) + 1 = k then lqPiBar A b i
    else if (i : ℕ) + 2 = k then lqPiBarBar A b i else lqPi A b i

section
variable (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
@[simp, grind =] theorem lqPiBar_zero : lqPiBar A b 0 = qrTChi A b 0 := by rfl
@[simp, grind =] theorem lqUpsilon_zero : lqUpsilon A b 0 = qrTChi A b 0 := by rfl
@[simp, grind =] theorem lqUpsilon_one : lqUpsilon A b 1 = qrTChi A b 1 := by rfl
@[simp, grind =] theorem lqUpsilon_add_two (m : ℕ) :
    lqUpsilon A b (m + 2) =
      lqSinRho A b m * lqPiBarBar A b m - lqCosRho A b m * qrTChi A b (m + 2) := by rfl
theorem lqPi_def (m : ℕ) :
    lqPi A b m = lqCosRho A b m * lqPiBarBar A b m + lqSinRho A b m * qrTChi A b (m + 2) := by rfl
@[simp, grind =] theorem lqPiBarBar_def (m : ℕ) :
    lqPiBarBar A b m = lqCosSub A b m * lqPiBar A b m + lqSinSub A b m * lqUpsilon A b (m + 1) := by
  cases m <;> rfl
@[simp, grind =] theorem lqPiBar_succ (m : ℕ) :
    lqPiBar A b (m + 1) =
      lqSinSub A b m * lqPiBar A b m - lqCosSub A b m * lqUpsilon A b (m + 1) := by
  cases m <;> rfl
theorem lqPVec_def (k : ℕ) : lqPVec A b k = WithLp.toLp 2 fun i : Fin (k + 1) ↦
    if (i : ℕ) = k then qrTChiBar A b k
    else if (i : ℕ) + 1 = k then lqPiBar A b i
    else if (i : ℕ) + 2 = k then lqPiBarBar A b i else lqPi A b i := by rfl
theorem lqPVec_apply (k : ℕ) (i : Fin (k + 1)) : (lqPVec A b k).ofLp i =
    if (i : ℕ) = k then qrTChiBar A b k
    else if (i : ℕ) + 1 = k then lqPiBar A b i
    else if (i : ℕ) + 2 = k then lqPiBarBar A b i else lqPi A b i := by rfl
private lemma lqP_mulVec_chi_one (i : Fin (0 + 1)) :
    (lqP A b (0 + 1) *ᵥ fun s : Fin (0 + 1) ↦ qrTChi A b s) i =
      if (i : ℕ) + 1 = 0 + 1 then lqPiBar A b i
      else if (i : ℕ) + 2 = 0 + 1 then lqPiBarBar A b i else lqPi A b i := by
  obtain rfl : i = 0 := Fin.ext (by omega); simp [lqP_def]
private lemma lqP_mulVec_chi_two (i : Fin (0 + 1 + 1)) :
    (lqP A b (0 + 1 + 1) *ᵥ fun s : Fin (0 + 1 + 1) ↦ qrTChi A b s) i =
      if (i : ℕ) + 1 = 0 + 1 + 1 then lqPiBar A b i
      else if (i : ℕ) + 2 = 0 + 1 + 1 then lqPiBarBar A b i else lqPi A b i := by
  have hpq : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  change (lqP A b 2 *ᵥ fun s : Fin 2 ↦ qrTChi A b s) i =
    if (i : ℕ) + 1 = 2 then lqPiBar A b i
    else if (i : ℕ) + 2 = 2 then lqPiBarBar A b i else lqPi A b i
  rw [lqP_def, lqPTranspose_two, (isSymm_symReflect hpq _ _).eq]
  fin_cases i
  · change (symReflect (0 : Fin 2) 1 (lqCosSub A b 0) (lqSinSub A b 0) *ᵥ
        fun s : Fin 2 ↦ qrTChi A b s) 0 = _
    rw [symReflect_mulVec_apply_p hpq]; simp
  · change (symReflect (0 : Fin 2) 1 (lqCosSub A b 0) (lqSinSub A b 0) *ᵥ
        fun s : Fin 2 ↦ qrTChi A b s) 1 = _
    rw [symReflect_mulVec_apply_q hpq]; simp
private lemma lqP_mulVec_chi_step (m : ℕ)
    (ih : ∀ s : Fin (m + 2),
      (lqP A b (m + 2) *ᵥ fun t : Fin (m + 2) ↦ qrTChi A b t) s =
        if (s : ℕ) + 1 = m + 2 then lqPiBar A b s
        else if (s : ℕ) + 2 = m + 2 then lqPiBarBar A b s else lqPi A b s)
    (i : Fin (m + 3)) :
    (lqP A b (m + 3) *ᵥ fun s : Fin (m + 3) ↦ qrTChi A b s) i =
      if (i : ℕ) + 1 = m + 3 then lqPiBar A b i
      else if (i : ℕ) + 2 = m + 3 then lqPiBarBar A b i else lqPi A b i := by
  let p : Fin (m + 3) := ⟨m, by omega⟩; let q : Fin (m + 3) := ⟨m + 1, by omega⟩
  let w : Fin (m + 3) := ⟨m + 2, by omega⟩
  have hpq : p ≠ q := fin_ne_of_val_ne (by dsimp [p, q]; omega)
  have hpw : p ≠ w := fin_ne_of_val_ne (by dsimp [p, w]; omega)
  have hqw : q ≠ w := fin_ne_of_val_ne (by dsimp [q, w]; omega)
  have hPt : lqP A b (m + 3) =
      symReflect q w (lqCosSub A b (m + 1)) (lqSinSub A b (m + 1)) *
        (symReflect p w (lqCosRho A b m) (lqSinRho A b m) *
          extendDiagOne (m + 2) (lqP A b (m + 2))) := by
    rw [lqP_def, lqPTranspose_add_three, transpose_mul, transpose_mul,
      (isSymm_symReflect hqw _ _).eq, (isSymm_symReflect hpw _ _).eq, transpose_extendDiagOne,
      ← lqP_def]
  rw [hPt, ← mulVec_mulVec, ← mulVec_mulVec]
  set v₀ := extendDiagOne (m + 2) (lqP A b (m + 2)) *ᵥ fun s : Fin (m + 3) ↦ qrTChi A b s
  have hv₀ : ∀ s : Fin (m + 3), v₀ s =
      if (s : ℕ) < m + 2 then
        if (s : ℕ) + 1 = m + 2 then lqPiBar A b s
        else if (s : ℕ) + 2 = m + 2 then lqPiBarBar A b s else lqPi A b s
      else qrTChi A b (m + 2) := fun s ↦ by
    dsimp [v₀]; rw [mulVec, dotProduct, Fin.sum_univ_castSucc]
    rcases Fin.eq_castSucc_or_eq_last s with ⟨s₀, rfl⟩ | rfl
    · simp only [Fin.val_castSucc, s₀.isLt, ↓reduceIte, extendDiagOne_castSucc_castSucc,
        extendDiagOne_castSucc_last, zero_mul, add_zero]
      simpa [mulVec, dotProduct] using ih s₀
    · simp
  set v₁ := symReflect p w (lqCosRho A b m) (lqSinRho A b m) *ᵥ v₀
  have hv₁_p : v₁ p = lqPi A b m := by
    dsimp [v₁]; rw [symReflect_mulVec_apply_p hpw, hv₀ p, hv₀ w]; simp [p, w, lqPi_def]
  have hv₁_q : v₁ q = lqPiBar A b (m + 1) := by
    dsimp [v₁]; rw [symReflect_mulVec_apply_of_ne hpq.symm hqw, hv₀ q]; simp [q]
  have hv₁_w : v₁ w = lqUpsilon A b (m + 2) := by
    dsimp [v₁]; rw [symReflect_mulVec_apply_q hpw, hv₀ p, hv₀ w]; simp [p, w]
  change (symReflect q w (lqCosSub A b (m + 1)) (lqSinSub A b (m + 1)) *ᵥ v₁) i = _
  rcases lt_trichotomy (i : ℕ) m with hilt | hieq | higt
  · rw [symReflect_mulVec_apply_of_ne (fin_ne_of_val_ne (by dsimp [q]; omega))
      (fin_ne_of_val_ne (by dsimp [w]; omega))]
    dsimp [v₁]
    rw [symReflect_mulVec_apply_of_ne (fin_ne_of_val_ne (by dsimp [p]; omega))
      (fin_ne_of_val_ne (by dsimp [w]; omega)), hv₀ i]
    simp only [show (i : ℕ) < m + 2 by omega, ↓reduceIte]; split_ifs <;> first | rfl | omega
  · obtain rfl : i = p := Fin.ext hieq
    rw [symReflect_mulVec_apply_of_ne hpq hpw, hv₁_p]; simp only [p]
    split_ifs <;> first | rfl | omega
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt higt) with hiq_val | higt1
    · obtain rfl : i = q := Fin.ext hiq_val.symm
      rw [symReflect_mulVec_apply_p hqw, hv₁_q, hv₁_w]; simp only [q]
      split_ifs <;> first | omega | exact (lqPiBarBar_def A b (m + 1)).symm
    · obtain rfl : i = w := Fin.ext (show (i : ℕ) = m + 2 by have := i.isLt; omega)
      rw [symReflect_mulVec_apply_q hqw, hv₁_q, hv₁_w]; simp only [w]
      split_ifs <;> first | omega | exact (lqPiBar_succ A b (m + 1)).symm
private lemma lqP_mulVec_chi (k : ℕ) (i : Fin k) :
    (lqP A b k *ᵥ fun s : Fin k ↦ qrTChi A b s) i =
      if (i : ℕ) + 1 = k then lqPiBar A b i
      else if (i : ℕ) + 2 = k then lqPiBarBar A b i else lqPi A b i := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | _ | m
    · exact Fin.elim0 i
    · exact lqP_mulVec_chi_one A b i
    · exact lqP_mulVec_chi_two A b i
    · exact lqP_mulVec_chi_step A b m (ih (m + 2) (by omega)) i
/-- Exact matrix-vector identification
$p_{k+1} = \mathrm{diag}(\hat{P}_k, 1) Q_k^T (\beta_1 e_1)$ (`minares.tex:1213`). -/
theorem lqPVec_eq_diag_lqP_mul_transpose_qrTQ (k : ℕ) :
    lqPVec A b k =
      (extendDiagOne k (lqP A b k) * (qrTQ A b k)ᵀ).toEuclideanLin
        (EuclideanSpace.single ⟨0, Nat.zero_lt_succ k⟩ (lanczosBeta A b 0)) := by
  apply WithLp.ofLp_injective 2; ext i; rw [toEuclideanLin_mul_apply]
  simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct]; rw [Fin.sum_univ_castSucc]
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i₀, rfl⟩ | rfl
  · simp only [extendDiagOne_castSucc_castSucc, extendDiagOne_castSucc_last, zero_mul, add_zero]
    have hsum : (∑ s : Fin k, lqP A b k i₀ s *
        (∑ j : Fin (k + 1), (qrTQ A b k)ᵀ s.castSucc j *
          (EuclideanSpace.single ⟨0, Nat.zero_lt_succ k⟩
            (lanczosBeta A b 0)).ofLp j)) = ∑ s : Fin k, lqP A b k i₀ s * qrTChi A b s := by
      refine Finset.sum_congr rfl fun s _ ↦ congrArg (lqP A b k i₀ s * ·) ?_
      have h0 := transpose_qrTQ_toEuclideanLin_single_zero A b k s.castSucc
      simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fin.val_castSucc,
        s.isLt, ↓reduceIte] at h0; exact h0
    rw [hsum]; have h := lqP_mulVec_chi A b k i₀; simp only [mulVec, dotProduct] at h
    rw [h, lqPVec_apply, Fin.val_castSucc]; simp only [i₀.isLt.ne, ↓reduceIte]
  · simp only [extendDiagOne_last_castSucc, zero_mul, Finset.sum_const_zero, zero_add,
      extendDiagOne_last_last, one_mul, lqPVec_apply, Fin.val_last, ↓reduceIte]
    simpa [Fin.last, toEuclideanLin] using
      (transpose_qrTQ_toEuclideanLin_single_zero A b k (Fin.last k)).symm
end

/-- Forward-substitution recurrence `(xi, tauBar, tauBarBar, tau)` solving $\hat{L}_k t_k = z_k$
(repaired `\eqref{eq:tau_k}`, `minares.tex:1037–1040, 1239–1244`, 0-based `j`). -/
private def lqTauAux (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) : ℕ → ℝ × ℝ × ℝ × ℝ
  | 0 => let xi0 := qrNZeta A b 0; let tbb0 := xi0 / lqPsiBarBar A b 0
    (xi0, xi0 / lqPsiBar A b 0, tbb0, tbb0 * lqPsiBarBar A b 0 / lqPsi A b 0)
  | 1 => let st0 := lqTauAux A b 0; let xi1 := qrNZeta A b 1
    let tbb1 := (xi1 - lqTheta A b 0 * st0.2.2.2) / lqPsiBarBar A b 1
    (xi1, (xi1 - lqThetaBar A b 0 * st0.2.2.1) / lqPsiBar A b 1, tbb1,
      tbb1 * lqPsiBarBar A b 1 / lqPsi A b 1)
  | m + 2 => let stm := lqTauAux A b m; let stm1 := lqTauAux A b (m + 1)
    let xi := qrNZeta A b (m + 2) - lqOmega A b m * stm.2.2.2
    let tbb := (xi - lqTheta A b (m + 1) * stm1.2.2.2) / lqPsiBarBar A b (m + 2)
    (xi, (xi - lqThetaBar A b (m + 1) * stm1.2.2.1) / lqPsiBar A b (m + 2), tbb,
      tbb * lqPsiBarBar A b (m + 2) / lqPsi A b (m + 2))
/-- Intermediate right-hand-side scalar $\xi_{j+1}$ in `\eqref{eq:tau_k}` (`minares.tex:1240`). -/
def lqXi (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (j : ℕ) : ℝ := (lqTauAux A b j).1
/-- Provisional last component $\bar{\tau}_{j+1}$ of $t_{j+1}$ (repaired `\eqref{eq:tau_k}` and
Alg. 4.1, `minares.tex:1020, 1040, 1241`). -/
def lqTauBar (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (j : ℕ) : ℝ := (lqTauAux A b j).2.1
/-- Intermediate penultimate component $\bar{\bar{\tau}}_{j+1}$ of $t_{j+2}$ (`\eqref{eq:tau_k}` and
repaired Alg. 4.1, `minares.tex:1019, 1039, 1242`). -/
def lqTauBarBar (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (j : ℕ) : ℝ :=
  (lqTauAux A b j).2.2.1
/-- Finalized component $\tau_{j+1}$ of $t_k$ (`k ≥ j + 3`, `\eqref{eq:tau_k}`,
`minares.tex:1037, 1243`). -/
def lqTau (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (j : ℕ) : ℝ := (lqTauAux A b j).2.2.2
/-- Forward-substitution solution vector $t_k = (\tau_1, \dots, \tau_{k-2}, \bar{\bar{\tau}}_{k-1},
\bar{\tau}_k)^T \in \mathbb{R}^k$ (`minares.tex:1214`). -/
def lqTVec (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i : Fin k ↦
    if (i : ℕ) + 1 = k then lqTauBar A b i
    else if (i : ℕ) + 2 = k then lqTauBarBar A b i else lqTau A b i
/-- Vertical padding $[v; 0] \in \mathbb{R}^{k+1}$ of $v \in \mathbb{R}^k$ (`\eqref{eq:norm_r}`). -/
def embedTopVec (k : ℕ) (v : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 fun i : Fin (k + 1) ↦ if h : (i : ℕ) < k then v.ofLp ⟨i, h⟩ else 0
section
variable (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
@[simp, grind =] theorem lqXi_zero : lqXi A b 0 = qrNZeta A b 0 := by rfl
@[simp, grind =] theorem lqXi_one : lqXi A b 1 = qrNZeta A b 1 := by rfl
@[simp, grind =] theorem lqXi_add_two (m : ℕ) :
    lqXi A b (m + 2) = qrNZeta A b (m + 2) - lqOmega A b m * lqTau A b m := by rfl
@[simp, grind =] theorem lqTauBar_zero : lqTauBar A b 0 = lqXi A b 0 / lqPsiBar A b 0 := by rfl
@[simp, grind =] theorem lqTauBar_succ (m : ℕ) :
    lqTauBar A b (m + 1) =
      (lqXi A b (m + 1) - lqThetaBar A b m * lqTauBarBar A b m) / lqPsiBar A b (m + 1) := by
  cases m <;> rfl
@[simp, grind =] theorem lqTauBarBar_zero :
    lqTauBarBar A b 0 = lqXi A b 0 / lqPsiBarBar A b 0 := by rfl
@[simp, grind =] theorem lqTauBarBar_succ (m : ℕ) :
    lqTauBarBar A b (m + 1) =
      (lqXi A b (m + 1) - lqTheta A b m * lqTau A b m) / lqPsiBarBar A b (m + 1) := by
  cases m <;> rfl
@[simp, grind =] theorem lqTau_def (j : ℕ) :
    lqTau A b j = lqTauBarBar A b j * lqPsiBarBar A b j / lqPsi A b j := by
  rcases j with _ | _ | m <;> rfl
theorem lqTVec_def (k : ℕ) : lqTVec A b k = WithLp.toLp 2 fun i : Fin k ↦
    if (i : ℕ) + 1 = k then lqTauBar A b i
    else if (i : ℕ) + 2 = k then lqTauBarBar A b i else lqTau A b i := by rfl
theorem lqTVec_apply (k : ℕ) (i : Fin k) : (lqTVec A b k).ofLp i =
    if (i : ℕ) + 1 = k then lqTauBar A b i
    else if (i : ℕ) + 2 = k then lqTauBarBar A b i else lqTau A b i := by rfl
theorem embedTopVec_def (k : ℕ) (v : EuclideanSpace ℝ (Fin k)) : embedTopVec k v =
    WithLp.toLp 2 fun i : Fin (k + 1) ↦ if h : (i : ℕ) < k then v.ofLp ⟨i, h⟩ else 0 := by rfl
theorem embedTopVec_apply (k : ℕ) (v : EuclideanSpace ℝ (Fin k)) (i : Fin (k + 1)) :
    (embedTopVec k v).ofLp i = if h : (i : ℕ) < k then v.ofLp ⟨i, h⟩ else 0 := by rfl
@[simp, grind =] theorem embedTopVec_castSucc (k : ℕ) (v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    (embedTopVec k v).ofLp i.castSucc = v.ofLp i := by simp [embedTopVec_apply, i.isLt]
@[simp, grind =] theorem embedTopVec_last (k : ℕ) (v : EuclideanSpace ℝ (Fin k)) :
    (embedTopVec k v).ofLp (Fin.last k) = 0 := by simp [embedTopVec_apply]
theorem extendDiagOne_toEuclideanLin_embedTopRows (k : ℕ) (M N : Matrix (Fin k) (Fin k) ℝ)
    (v : EuclideanSpace ℝ (Fin k)) :
    (extendDiagOne k M * embedTopRows k N).toEuclideanLin v =
      embedTopVec k ((M * N).toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2; ext i
  simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Matrix.mul_apply, embedTopVec_apply]
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i₀, rfl⟩ | rfl
  · simp only [Fin.val_castSucc, i₀.isLt, ↓reduceDIte, Fin.eta]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Fin.sum_univ_castSucc]; simp
  · simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [Fin.sum_univ_castSucc]; simp

/-- Forward-substitution identity $\hat{L}_k t_k = z_k$ (`minares.tex:1214`). -/
theorem lqL_toEuclideanLin_lqTVec {k : ℕ} (hU : IsUnit (qrNU A b k)) :
    (lqL A b k).toEuclideanLin (lqTVec A b k) = qrNZ A b k := by
  apply WithLp.ofLp_injective 2; ext i
  simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, qrNZ_apply]
  have hpsi_t : ∀ m, m + 3 ≤ k → lqPsi A b m * lqTau A b m =
      lqTauBarBar A b m * lqPsiBarBar A b m := fun m hmk ↦ by
    rw [lqTau_def, mul_div_cancel₀ _ (lqPsi_pos_of_le hmk hU).ne']
  have hzero : ∀ {j : Fin k}, (j : ℕ) + 2 < (i : ℕ) ∨ (i : ℕ) < (j : ℕ) →
      lqL A b k i j * (lqTVec A b k).ofLp j = 0 := fun h ↦ by
    rcases h with hlt | hgt
    · exact mul_eq_zero_of_left (lqL_apply_of_gt_add_two A b k hlt) _
    · exact mul_eq_zero_of_left (lqL_apply_of_gt A b k hgt) _
  rcases hi0 : (i : ℕ) with _ | _ | m
  · rw [Finset.sum_eq_single i _ (fun h ↦ absurd (Finset.mem_univ _) h)]
    · rw [lqL_apply_self, lqTVec_apply, hi0]; by_cases hk1 : 1 = k
      · simp only [zero_add, hk1, ↓reduceIte, lqTauBar_zero, lqXi_zero]
        exact mul_div_cancel₀ _ (lqPsiBar_ne_zero_of_le (by omega) hU)
      · by_cases hk2 : 2 = k
        · simp only [zero_add, hk1, hk2, ↓reduceIte, lqTauBarBar_zero, lqXi_zero]
          exact mul_div_cancel₀ _ (lqPsiBarBar_pos_of_le (by omega) hU).ne'
        · simp only [zero_add, hk1, hk2, ↓reduceIte]
          rw [hpsi_t 0 (by have := i.isLt; omega), lqTauBarBar_zero, lqXi_zero,
            div_mul_cancel₀ _ (lqPsiBarBar_pos_of_le (by have := i.isLt; omega) hU).ne']
    · exact fun s _ hs ↦ hzero (Or.inr (by have := Fin.val_ne_of_ne hs; omega))
  · replace hi0 : (i : ℕ) = 1 := hi0; let s0 : Fin k := ⟨0, by have := i.isLt; omega⟩
    have hsum : (∑ s : Fin k, lqL A b k i s * (lqTVec A b k).ofLp s) =
        lqL A b k i s0 * (lqTVec A b k).ofLp s0 + lqL A b k i i * (lqTVec A b k).ofLp i := by
      rw [← Finset.sum_subset (Finset.subset_univ ({s0, i} : Finset (Fin k))),
        Finset.sum_pair (fin_ne_of_val_ne (by simp [s0, hi0]))]
      intro s _ hs; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      exact hzero (Or.inr (by
        have := Fin.val_ne_of_ne hs.1; have := Fin.val_ne_of_ne hs.2; simp [s0] at *; omega))
    rw [hsum, lqL_apply, lqL_apply_self, lqTVec_apply, lqTVec_apply]
    have hik : 2 ≤ k := by have := i.isLt; omega
    by_cases hk2 : 2 = k
    · simp only [s0, hi0, show (1 : ℕ) ≠ 0 by omega, zero_add, show 1 + 1 = k by omega,
        show 1 ≠ k by omega, ↓reduceIte, lqTauBar_succ, lqXi_one]
      rw [mul_div_cancel₀ _ (lqPsiBar_ne_zero_of_le (m := 1) (by omega) hU)]; ring
    · by_cases hk3 : 3 = k
      · simp only [s0, hi0, show (1 : ℕ) ≠ 0 by omega, zero_add, show 1 + 1 ≠ k by omega,
          show 1 + 2 = k by omega, show 1 ≠ k by omega, ↓reduceIte, lqTauBarBar_succ, lqXi_one]
        rw [mul_div_cancel₀ _ (lqPsiBarBar_pos_of_le (m := 1) (by omega) hU).ne']; ring
      · simp only [s0, hi0, show (1 : ℕ) ≠ 0 by omega, zero_add, show 1 + 1 ≠ k by omega,
          show 1 + 2 ≠ k by omega, show 1 ≠ k by omega, ↓reduceIte]
        rw [hpsi_t 1 (by omega), lqTauBarBar_succ, lqXi_one,
          div_mul_cancel₀ _ (lqPsiBarBar_pos_of_le (m := 1) (by omega) hU).ne']; ring
  · replace hi0 : (i : ℕ) = m + 2 := hi0
    let sm : Fin k := ⟨m, by have := i.isLt; omega⟩
    let sm1 : Fin k := ⟨m + 1, by have := i.isLt; omega⟩
    have hsum : (∑ s : Fin k, lqL A b k i s * (lqTVec A b k).ofLp s) =
        lqL A b k i sm * (lqTVec A b k).ofLp sm + (lqL A b k i sm1 * (lqTVec A b k).ofLp sm1 +
          lqL A b k i i * (lqTVec A b k).ofLp i) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({sm, sm1, i} : Finset (Fin k))),
        Finset.sum_insert (by simp [Fin.ext_iff, sm, sm1, hi0]),
        Finset.sum_pair (fin_ne_of_val_ne (by simp [sm1, hi0]))]
      intro s _ hs; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      have h0 := Fin.val_ne_of_ne hs.1; have h1 := Fin.val_ne_of_ne hs.2.1
      have h2 := Fin.val_ne_of_ne hs.2.2; simp [sm, sm1] at h0 h1; exact hzero (by omega)
    rw [hsum, lqL_apply, lqL_apply, lqL_apply_self, lqTVec_apply, lqTVec_apply, lqTVec_apply]
    have hik : m + 3 ≤ k := by have := i.isLt; omega
    by_cases hk1 : m + 3 = k
    · simp only [sm, sm1, hi0, show m + 2 ≠ m by omega, show m + 1 ≠ m + 2 by omega,
        show m + 2 ≠ m + 1 by omega, show m + 1 ≠ k by omega, show m + 2 ≠ k by omega,
        show m + 2 + 1 = k by omega, ↓reduceIte, lqTauBar_succ, lqXi_add_two]
      rw [mul_div_cancel₀ _ (lqPsiBar_ne_zero_of_le (m := m + 2) (by omega) hU)]; ring
    · by_cases hk2 : m + 4 = k
      · simp only [sm, sm1, hi0, show m + 2 ≠ m by omega, show m + 1 ≠ m + 2 by omega,
          show m + 2 ≠ m + 1 by omega, show m + 1 ≠ k by omega, show m + 2 ≠ k by omega,
          show m + 1 + 2 ≠ k by omega, show m + 2 + 2 = k by omega, ↓reduceIte, lqTauBarBar_succ,
          lqXi_add_two]
        rw [mul_div_cancel₀ _ (lqPsiBarBar_pos_of_le (m := m + 2) (by omega) hU).ne']; ring
      · simp only [sm, sm1, hi0, show m + 2 ≠ m by omega, show m + 1 ≠ m + 2 by omega,
          show m + 2 ≠ m + 1 by omega, show m + 1 ≠ k by omega, show m + 2 ≠ k by omega,
          show m + 1 + 2 ≠ k by omega, show m + 2 + 2 ≠ k by omega, ↓reduceIte]
        rw [hpsi_t (m + 2) (by omega), lqTauBarBar_succ, lqXi_add_two,
          div_mul_cancel₀ _ (lqPsiBarBar_pos_of_le (m := m + 2) (by omega) hU).ne']; ring

/-- When `IsUnit (qrNU A b k)`, $\hat{P}_k R_k y = t_k$ for any solution $y$ of
$(U_k R_k) y = z_k$ (`minares.tex:1205–1206, 1214`). -/
theorem lqP_mul_qrTR_toEuclideanLin_eq_lqTVec {k : ℕ} (hU : IsUnit (qrNU A b k))
    {y : EuclideanSpace ℝ (Fin k)} (hy : (qrNU A b k * qrTR A b k).toEuclideanLin y = qrNZ A b k) :
    (lqP A b k * qrTR A b k).toEuclideanLin y = lqTVec A b k := by
  have hdet : IsUnit (lqL A b k).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_lqL_iff_isUnit_qrNU A b k).mpr hU)
  have hinv : ∀ u, (lqL A b k)⁻¹.toEuclideanLin ((lqL A b k).toEuclideanLin u) = u := fun u ↦ by
    rw [← toEuclideanLin_mul_apply, nonsing_inv_mul _ hdet]; simp [toEuclideanLin]
  have heq : (lqL A b k).toEuclideanLin ((lqP A b k * qrTR A b k).toEuclideanLin y) =
      (lqL A b k).toEuclideanLin (lqTVec A b k) := by
    rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, ← qrNU_eq_lqL_mul_lqP, hy,
      lqL_toEuclideanLin_lqTVec A b hU]
  have hinj := congrArg (lqL A b k)⁻¹.toEuclideanLin heq; rwa [hinv, hinv] at hinj
end

/-- Tridiagonal residual norm identity for `1 ≤ k ≤ lanczosGrade A b`. -/
theorem norm_residual_eq_norm_single_sub_rect {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ lanczosGrade A b)
    (y : EuclideanSpace ℝ (Fin k)) :
    ‖b - A.toEuclideanLin ((lanczosBasis A b k).toEuclideanLin y)‖ =
      ‖EuclideanSpace.single ⟨0, Nat.zero_lt_succ k⟩ (lanczosBeta A b 0) -
        (lanczosRectTridiag A b k).toEuclideanLin y‖ := by
  rcases lt_or_eq_of_le hk with hk_lt | hk_eq
  · have hAV := congrArg (fun M : Matrix I (Fin k) ℝ ↦ M.toEuclideanLin y)
      (mul_lanczosBasis_eq_rect A b k)
    simp only [toEuclideanLin_mul_apply] at hAV
    rw [show b - A.toEuclideanLin ((lanczosBasis A b k).toEuclideanLin y) =
        (lanczosBasis A b (k + 1)).toEuclideanLin
          (EuclideanSpace.single ⟨0, Nat.zero_lt_succ k⟩ (lanczosBeta A b 0) -
            (lanczosRectTridiag A b k).toEuclideanLin y) by
      rw [map_sub, lanczosBasis_toEuclideanLin_single_zero A hb (Nat.zero_lt_succ k), hAV],
      norm_lanczosBasis_toEuclideanLin hA hb hk_lt]
  · subst hk_eq
    have hAV := congrArg (fun M : Matrix I (Fin (lanczosGrade A b)) ℝ ↦ M.toEuclideanLin y)
      (mul_lanczosBasis_grade hA hb)
    simp only [toEuclideanLin_mul_apply] at hAV
    let u := EuclideanSpace.single ⟨0, hk1⟩ (lanczosBeta A b 0) -
      (lanczosTridiag A b (lanczosGrade A b)).toEuclideanLin y
    let v := EuclideanSpace.single ⟨0, Nat.zero_lt_succ (lanczosGrade A b)⟩ (lanczosBeta A b 0) -
      (lanczosRectTridiag A b (lanczosGrade A b)).toEuclideanLin y
    have hsub : b - A.toEuclideanLin ((lanczosBasis A b (lanczosGrade A b)).toEuclideanLin y) =
        (lanczosBasis A b (lanczosGrade A b)).toEuclideanLin u := by
      rw [show u = _ from rfl, map_sub, hAV]; congr 1
      rw [lanczosBeta_zero]; exact (lanczosBasis_toEuclideanLin_single_zero A hb hk1).symm
    rw [hsub, norm_lanczosBasis_toEuclideanLin hA hb le_rfl]; change ‖u‖ = ‖v‖
    have htop : ∀ j : Fin (lanczosGrade A b), v.ofLp j.castSucc = u.ofLp j := fun j ↦ by
      simp only [u, v, WithLp.ofLp_sub, Pi.sub_apply, EuclideanSpace.single, PiLp.ofLp_single,
        Pi.single_apply, toEuclideanLin, toLpLin_apply, mulVec, dotProduct]
      have h0 : (j.castSucc = ⟨0, Nat.zero_lt_succ (lanczosGrade A b)⟩) ↔ (j = ⟨0, hk1⟩) := by
        simp [Fin.ext_iff]
      have hT : ∀ s, lanczosRectTridiag A b (lanczosGrade A b) j.castSucc s =
          lanczosTridiag A b (lanczosGrade A b) j s := fun s ↦ by
        rw [← topSquare_lanczosRectTridiag, topSquare_apply]
      simp_rw [h0, hT]
    have hlast : v.ofLp (Fin.last (lanczosGrade A b)) = 0 := by
      simp only [v, WithLp.ofLp_sub, Pi.sub_apply, EuclideanSpace.single, PiLp.ofLp_single,
        Pi.single_apply, show Fin.last (lanczosGrade A b) ≠
          ⟨0, Nat.zero_lt_succ (lanczosGrade A b)⟩ from fin_ne_of_val_ne (by simp; omega),
        ↓reduceIte, toEuclideanLin, toLpLin_apply, mulVec, dotProduct, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun s _ ↦ by
        rw [lanczosRectTridiag_apply_last, lanczosBeta_grade hA hb, ite_self, zero_mul]
    have hsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc, hlast, norm_zero,
        zero_pow two_ne_zero, add_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [htop j]
    nlinarith [norm_nonneg u, norm_nonneg v]

/-- Orthogonal residual norm reduction `‖r_k‖ = ‖p_{k+1} - [t_k; 0]‖` (`\eqref{eq:norm_r}`,
`minares.tex:1203–1206`) for any coordinate vector `y` solving `(qrNU A b k * qrTR A b k) y = z_k`
when `IsUnit (qrNU A b k)`. -/
theorem norm_residual_eq_norm_lqPVec_sub_embedTopVec {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ lanczosGrade A b)
    (hU : IsUnit (qrNU A b k)) {y : EuclideanSpace ℝ (Fin k)}
    (hy : (qrNU A b k * qrTR A b k).toEuclideanLin y = qrNZ A b k) :
    ‖b - A.toEuclideanLin ((lanczosBasis A b k).toEuclideanLin y)‖ =
      ‖lqPVec A b k - embedTopVec k (lqTVec A b k)‖ := by
  rw [norm_residual_eq_norm_single_sub_rect hA hb hk1 hk y]
  let Q := extendDiagOne k (lqP A b k) * (qrTQ A b k)ᵀ
  have hQ_mem : Q ∈ unitaryGroup (Fin (k + 1)) ℝ :=
    mul_mem (extendDiagOne_mem_unitaryGroup (lqP_mem_unitaryGroup A b k))
      (transpose_mem_unitaryGroup_iff.mpr (qrTQ_mem_unitaryGroup A b k))
  rw [← (IsUnitaryCols.of_mem_unitaryGroup hQ_mem).norm_toEuclideanLin, map_sub,
    ← lqPVec_eq_diag_lqP_mul_transpose_qrTQ A b k]
  congr 2; dsimp [Q]
  rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc, transpose_qrTQ_mul_lanczosRectTridiag,
    extendDiagOne_toEuclideanLin_embedTopRows, lqP_mul_qrTR_toEuclideanLin_eq_lqTVec A b hU hy]

end VectorsPT

/-! ### 3. Cancellation Lemma and Closed-Form `‖r_k‖` -/

section ResidualCancellation
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma lanczosRectTridiag_mulVec_single_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (k : ℕ) :
    lanczosRectTridiag A b (k + 1) *ᵥ
        (Pi.single ⟨0, Nat.zero_lt_succ k⟩ (lanczosBeta A b 0)) =
      (lanczosAbVec A b (k + 2)).ofLp := by
  ext i
  simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, lanczosAbVec_apply]
  rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
  · rw [show i = (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).castSucc from Fin.ext hi0,
      lanczosRectTridiag_apply_castSucc]; simp [mul_comm]
  · rcases eq_or_ne (i : ℕ) 1 with hi1 | hi1
    · rw [show i = (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).succ from Fin.ext hi1,
        lanczosRectTridiag_apply_succ]; simp [mul_comm]
    · simp only [hi0, hi1, ↓reduceIte]
      rw [lanczosRectTridiag_apply_of_off_tridiag A b (k + 1) (Or.inl (by simp; omega)), zero_mul]

private lemma lqL_leading_mul_lqPi_eq_zeta {A : Matrix I I ℝ}
    {b : EuclideanSpace ℝ I} {k : ℕ} (hk : k ≤ lanczosGrade A b)
    {i : Fin k} (hi : (i : ℕ) + 2 < k) :
    (∑ j : Fin k, lqL A b k i j * (lqPVec A b k).ofLp j.castSucc) = qrNZeta A b i := by
  have hi_lt_grade : (i : ℕ) + 1 ≠ lanczosGrade A b := by omega
  let e0 : Fin (k + 1) → ℝ := Pi.single ⟨0, Nat.zero_lt_succ k⟩ (lanczosBeta A b 0)
  let qchi : Fin (k + 1) → ℝ := (qrTQ A b k)ᵀ *ᵥ e0
  let qchi_top : Fin k → ℝ := fun s ↦ qchi s.castSucc
  have hp_top : ∀ j : Fin k, (lqPVec A b k).ofLp j.castSucc = (lqP A b k *ᵥ qchi_top) j :=
    fun j ↦ by
      have h := congrFun (congrArg WithLp.ofLp (lqPVec_eq_diag_lqP_mul_transpose_qrTQ A b k))
        j.castSucc
      rw [toEuclideanLin_mul_apply] at h
      simp only [toEuclideanLin, toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single] at h
      rw [h, mulVec, dotProduct, Fin.sum_univ_castSucc]
      simp only [extendDiagOne_castSucc_castSucc, extendDiagOne_castSucc_last, zero_mul, add_zero,
        mulVec, dotProduct]
      exact Finset.sum_congr rfl fun s _ ↦ rfl
  simp_rw [hp_top]
  rw [show (∑ j : Fin k, lqL A b k i j * (lqP A b k *ᵥ qchi_top) j) =
      ((lqL A b k * lqP A b k) *ᵥ qchi_top) i by rw [← mulVec_mulVec]; rfl, ← qrNU_eq_lqL_mul_lqP]
  have hU_row : (qrNU A b k *ᵥ qchi_top) i =
      (((qrNQ A b k)ᵀ * minaresN A b k) *ᵥ qchi_top) ⟨i, by omega⟩ := by
    simp only [qrNQ_def, mulVec, dotProduct]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcol : ((qrNQPrefix A b (k + 2) k)ᵀ * minaresN A b k) ⟨i, by omega⟩ j =
        ((qrNQPrefix A b (k + 2) k)ᵀ * (qrTR A b (k + 2))ᵀ) ⟨i, by omega⟩ ⟨j, by omega⟩ := by
      simp only [Matrix.mul_apply, minaresN_eq_submatrix_transpose_qrTR]
    rw [hcol, transpose_qrNQPrefix_mul_transpose_qrTR A b (Nat.lt_succ_self (k + 1))]
    simp only [i.isLt, ↓reduceIte, qrNU_apply, qrNMu_of_ne_grade A b hi_lt_grade]
  rw [hU_row]
  have hemb : embedTopRows k (1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ qchi_top =
      qchi - qchi (Fin.last k) • Pi.single (Fin.last k) 1 := by
    ext s; rcases Fin.eq_castSucc_or_eq_last s with ⟨s₀, rfl⟩ | rfl
    · simp [mulVec, dotProduct, embedTopRows_castSucc, Matrix.one_apply, qchi_top]
    · simp [mulVec, dotProduct, embedTopRows_last]
  have hN_mul : minaresN A b k *ᵥ qchi_top = (lanczosAbVec A b (k + 2)).ofLp -
      qchi (Fin.last k) • ((lanczosRectTridiag A b (k + 1) * qrTQ A b k) *ᵥ
        Pi.single (Fin.last k) 1) := by
    rw [minaresN_def, ← mulVec_mulVec, hemb, mulVec_sub, mulVec_smul]; congr 1; dsimp [qchi]
    rw [mulVec_mulVec, Matrix.mul_assoc, qrTQ_mul_transpose_self, Matrix.mul_one,
      lanczosRectTridiag_mulVec_single_zero]
  rw [← mulVec_mulVec, hN_mul, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hcol0 : ((qrNQ A b k)ᵀ *ᵥ
      ((lanczosRectTridiag A b (k + 1) * qrTQ A b k) *ᵥ Pi.single (Fin.last k) 1)) ⟨i, by omega⟩ =
      ((qrNQ A b k)ᵀ * lanczosRectTridiag A b (k + 1) * qrTQ A b k) ⟨i, by omega⟩
        ⟨k, Nat.lt_succ_self k⟩ := by
    rw [mulVec_mulVec, ← Matrix.mul_assoc, mulVec, dotProduct]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]; rfl
  rw [hcol0, transpose_qrNQ_mul_lanczosRectTridiag_mul_qrTQ_col_last_eq_zero A b (by simp [hi]),
    mul_zero, sub_zero, qrNQ_def,
    transpose_qrNQPrefix_mulVec_lanczosAbVec A b (Nat.lt_succ_self (k + 1)) ⟨i, by omega⟩]
  simp only [i.isLt, ↓reduceIte, qrNZeta_of_ne_grade A b hi_lt_grade]

/-- **Lemma 5.1 (`\label{lemma:residual}`, `minares.tex:1256–1284`)**:
Whenever `k ≤ lanczosGrade A b`, the finalized leading components satisfy
$\pi_{i+1} = \tau_{i+1}$ for all `0 ≤ i < k - 2` (`i + 2 < k`). -/
theorem lqPi_eq_lqTau {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I} (hb : b ≠ 0)
    {k : ℕ} (hk : k ≤ lanczosGrade A b) {i : ℕ} (hi : i + 2 < k) :
    lqPi A b i = lqTau A b i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hUm : IsUnit (qrNU A b (i + 2)) := isUnit_qrNU_of_lt_grade hA hb (by omega)
    have hpsi_bar_pos : 0 < lqPsiBarBar A b i := lqPsiBarBar_pos_of_isUnit_qrNU A b hUm
    have hpsi_pos : 0 < lqPsi A b i := by rw [lqPsi_def, symOrthoRadius_def]; positivity
    let idx : Fin k := ⟨i, by omega⟩; let idx' : Fin (i + 2) := ⟨i, by omega⟩
    have hpi := lqL_leading_mul_lqPi_eq_zeta hk (i := idx) (by simp [idx, hi])
    have htau := congrFun (congrArg WithLp.ofLp (lqL_toEuclideanLin_lqTVec A b hUm)) idx'
    simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, qrNZ_apply] at htau
    have hsplit : ∀ (n : ℕ) (hn : i < n) (F : Fin n → ℝ),
        (∀ j : Fin n, i < (j : ℕ) → F j = 0) →
        (∑ j : Fin n, F j) = (∑ j : Fin i, F ⟨j, by omega⟩) + F ⟨i, hn⟩ := by
      intro n hn F hF0
      let emb : Fin (i + 1) → Fin n := fun s ↦ ⟨s, by omega⟩
      have hemb : Function.Injective emb :=
        fun x y h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)) (fun j _ hj ↦
          hF0 j (Nat.lt_of_not_ge fun hle ↦ hj
            (Finset.mem_image.mpr ⟨⟨j, Nat.lt_succ_of_le hle⟩, Finset.mem_univ _, Fin.ext rfl⟩))),
        Finset.sum_image (fun x _ y _ h ↦ hemb h), Fin.sum_univ_castSucc]; rfl
    rw [hsplit k (by omega) _ fun j hj ↦
      mul_eq_zero_of_left (lqL_apply_of_gt A b k (by simp [idx, hj])) _] at hpi
    rw [hsplit (i + 2) (by omega) _ fun j hj ↦
      mul_eq_zero_of_left (lqL_apply_of_gt A b (i + 2) (by simp [idx', hj])) _] at htau
    have hprefix : ∑ j : Fin i, lqL A b k idx ⟨j, by omega⟩ *
          (lqPVec A b k).ofLp (⟨j, by omega⟩ : Fin k).castSucc =
        ∑ j : Fin i, lqL A b (i + 2) idx' ⟨j, by omega⟩ *
          (lqTVec A b (i + 2)).ofLp ⟨j, by omega⟩ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := j.isLt
      have hL : lqL A b k idx ⟨j, by omega⟩ = lqL A b (i + 2) idx' ⟨j, by omega⟩ := by
        rw [lqL_apply, lqL_apply]; simp only [idx, idx']; split_ifs <;> first | rfl | omega
      have hpt : (lqPVec A b k).ofLp (⟨j, by omega⟩ : Fin k).castSucc =
          (lqTVec A b (i + 2)).ofLp ⟨j, by omega⟩ := by
        rw [lqPVec_apply, lqTVec_apply, Fin.val_castSucc]
        simp only [show (j : ℕ) ≠ k by omega, show (j : ℕ) + 1 ≠ k by omega,
          show (j : ℕ) + 2 ≠ k by omega, show (j : ℕ) + 1 ≠ i + 2 by omega,
          show (j : ℕ) + 2 ≠ i + 2 by omega, ↓reduceIte]
        exact ih j hj (by omega)
      rw [hL, hpt]
    have hdp : lqL A b k idx ⟨i, by omega⟩ * (lqPVec A b k).ofLp (⟨i, by omega⟩ : Fin k).castSucc =
        lqPsi A b i * lqPi A b i := by
      rw [lqL_apply_self, lqPVec_apply, Fin.val_castSucc]
      simp [idx, show i ≠ k by omega, show i + 1 ≠ k by omega, show i + 2 ≠ k by omega]
    have hdt : lqL A b (i + 2) idx' ⟨i, by omega⟩ * (lqTVec A b (i + 2)).ofLp ⟨i, by omega⟩ =
        lqPsiBarBar A b i * lqTauBarBar A b i := by
      rw [lqL_apply_self, lqTVec_apply]; simp [idx']
    have hmul : lqPsi A b i * lqPi A b i = lqPsiBarBar A b i * lqTauBarBar A b i := by
      linarith [hpi, htau, hprefix, hdp, hdt]
    have htm : lqPsi A b i * lqTau A b i = lqPsiBarBar A b i * lqTauBarBar A b i := by
      rw [lqTau_def, mul_div_cancel₀ _ hpsi_pos.ne', mul_comm]
    exact mul_left_cancel₀ hpsi_pos.ne' (hmul.trans htm.symm)

/-- Closed-form first-step residual norm `‖r_1‖ = √((π̄_1 - τ̄_1)^2 + χ̄_2^2)` (repaired
`\eqref{eq:norm_rk}`, `minares.tex:1042, 1250`) for any coordinate solution `y` of
`(U_1 R_1) y = z_1` when `IsUnit (qrNU A b 1)`. -/
theorem norm_residual_one_eq {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) (hU : IsUnit (qrNU A b 1)) {y : EuclideanSpace ℝ (Fin 1)}
    (hy : (qrNU A b 1 * qrTR A b 1).toEuclideanLin y = qrNZ A b 1) :
    ‖b - A.toEuclideanLin ((lanczosBasis A b 1).toEuclideanLin y)‖ =
      Real.sqrt ((lqPiBar A b 0 - lqTauBar A b 0) ^ 2 + qrTChiBar A b 1 ^ 2) := by
  rw [norm_residual_eq_norm_lqPVec_sub_embedTopVec hA hb le_rfl (lanczosGrade_pos hA hb) hU hy]
  let d := lqPVec A b 1 - embedTopVec 1 (lqTVec A b 1)
  have hsq : ‖d‖ ^ 2 = (lqPiBar A b 0 - lqTauBar A b 0) ^ 2 + qrTChiBar A b 1 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have hd0 : d.ofLp 0 = lqPiBar A b 0 - lqTauBar A b 0 := by
      simp [d, lqPVec_apply, embedTopVec_apply, lqTVec_apply]
    have hd1 : d.ofLp 1 = qrTChiBar A b 1 := by simp [d, lqPVec_apply, embedTopVec_apply]
    rw [hd0, hd1]; simp only [Real.norm_eq_abs, sq_abs]
  rw [← hsq, Real.sqrt_sq (norm_nonneg d)]

/-- Closed-form residual norm
`‖r_k‖ = √((π̿_{k-1} - τ̿_{k-1})^2 + (π̄_k - τ̄_k)^2 + χ̄_{k+1}^2)` for `2 ≤ k ≤ lanczosGrade A b`
(`\eqref{eq:norm_rk}`, `minares.tex:1042, 1251`) and any `y` solving `(U_k R_k) y = z_k` when
`IsUnit (qrNU A b k)`. -/
theorem norm_residual_eq {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ lanczosGrade A b) (hU : IsUnit (qrNU A b k))
    {y : EuclideanSpace ℝ (Fin k)}
    (hy : (qrNU A b k * qrTR A b k).toEuclideanLin y = qrNZ A b k) :
    ‖b - A.toEuclideanLin ((lanczosBasis A b k).toEuclideanLin y)‖ =
      Real.sqrt ((lqPiBarBar A b (k - 2) - lqTauBarBar A b (k - 2)) ^ 2 +
        (lqPiBar A b (k - 1) - lqTauBar A b (k - 1)) ^ 2 + qrTChiBar A b k ^ 2) := by
  rw [norm_residual_eq_norm_lqPVec_sub_embedTopVec hA hb (by omega) hk hU hy]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  let d := lqPVec A b (m + 2) - embedTopVec (m + 2) (lqTVec A b (m + 2))
  have hsq : ‖d‖ ^ 2 = (lqPiBarBar A b m - lqTauBarBar A b m) ^ 2 +
      (lqPiBar A b (m + 1) - lqTauBar A b (m + 1)) ^ 2 + qrTChiBar A b (m + 2) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hlead : ∀ j : Fin m, d.ofLp j.castSucc.castSucc.castSucc = 0 := fun j ↦ by
      have hj := j.isLt
      simp only [d, WithLp.ofLp_sub, Pi.sub_apply, embedTopVec_castSucc, lqPVec_apply,
        lqTVec_apply, Fin.val_castSucc, show (j : ℕ) ≠ m + 2 by omega,
        show (j : ℕ) + 1 ≠ m + 2 by omega, show (j : ℕ) + 2 ≠ m + 2 by omega, ↓reduceIte]
      rw [lqPi_eq_lqTau hA hb hk (by omega), sub_self]
    have hm0 : d.ofLp (Fin.last m).castSucc.castSucc = lqPiBarBar A b m - lqTauBarBar A b m := by
      simp [d, embedTopVec_apply, lqPVec_apply, lqTVec_apply]
    have hm1 : d.ofLp (Fin.last (m + 1)).castSucc = lqPiBar A b (m + 1) - lqTauBar A b (m + 1) := by
      simp [d, embedTopVec_apply, lqPVec_apply, lqTVec_apply]
    have hm2 : d.ofLp (Fin.last (m + 2)) = qrTChiBar A b (m + 2) := by
      simp [d, embedTopVec_apply, lqPVec_apply]
    rw [Finset.sum_eq_zero fun j _ ↦ by rw [hlead j, norm_zero, zero_pow two_ne_zero], zero_add,
      hm0, hm1, hm2]; simp only [Real.norm_eq_abs, sq_abs]
  have hres := (Real.sqrt_sq (norm_nonneg d)).symm.trans (congrArg Real.sqrt hsq)
  simpa [Nat.add_sub_cancel] using hres

/-- Subproblem-1 instantiation of `norm_residual_one_eq` (`1 + 2 ≤ lanczosGrade A b`). -/
theorem norm_residual_sub1_one_eq {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) (hk : 3 ≤ lanczosGrade A b) :
    ‖b - A.toEuclideanLin ((lanczosBasis A b 1).toEuclideanLin (minaresSub1Y A b 1))‖ =
      Real.sqrt ((lqPiBar A b 0 - lqTauBar A b 0) ^ 2 + qrTChiBar A b 1 ^ 2) :=
  norm_residual_one_eq hA hb (isUnit_qrNU_of_lt_grade hA hb (by omega))
    (qrNU_mul_qrTR_minaresSub1Y hA hb hk)

/-- Subproblem-1 instantiation of `norm_residual_eq` (`2 ≤ k` and `k + 2 ≤ lanczosGrade A b`). -/
theorem norm_residual_sub1_eq {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) {k : ℕ} (hk2 : 2 ≤ k) (hk : k + 2 ≤ lanczosGrade A b) :
    ‖b - A.toEuclideanLin ((lanczosBasis A b k).toEuclideanLin (minaresSub1Y A b k))‖ =
      Real.sqrt ((lqPiBarBar A b (k - 2) - lqTauBarBar A b (k - 2)) ^ 2 +
        (lqPiBar A b (k - 1) - lqTauBar A b (k - 1)) ^ 2 + qrTChiBar A b k ^ 2) :=
  norm_residual_eq hA hb hk2 (by omega) (isUnit_qrNU_of_lt_grade hA hb (by omega))
    (qrNU_mul_qrTR_minaresSub1Y hA hb hk)

/-- Subproblem-2 instantiation of `norm_residual_one_eq` (`lanczosGrade A b = 2`). -/
theorem norm_residual_sub2_one_eq {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) (hm : 1 + 1 = lanczosGrade A b) :
    ‖b - A.toEuclideanLin ((lanczosBasis A b 1).toEuclideanLin (minaresSub2Y A b 1))‖ =
      Real.sqrt ((lqPiBar A b 0 - lqTauBar A b 0) ^ 2 + qrTChiBar A b 1 ^ 2) :=
  norm_residual_one_eq hA hb (isUnit_qrNU_of_lt_grade hA hb (by omega))
    (qrNU_mul_qrTR_minaresSub2Y hA hb hm)

/-- Subproblem-2 instantiation of `norm_residual_eq` (`2 ≤ m` and `m + 1 = lanczosGrade A b`). -/
theorem norm_residual_sub2_eq {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) {m : ℕ} (hm2 : 2 ≤ m) (hm : m + 1 = lanczosGrade A b) :
    ‖b - A.toEuclideanLin ((lanczosBasis A b m).toEuclideanLin (minaresSub2Y A b m))‖ =
      Real.sqrt ((lqPiBarBar A b (m - 2) - lqTauBarBar A b (m - 2)) ^ 2 +
        (lqPiBar A b (m - 1) - lqTauBar A b (m - 1)) ^ 2 + qrTChiBar A b m ^ 2) :=
  norm_residual_eq hA hb hm2 (by omega) (isUnit_qrNU_of_lt_grade hA hb (by omega))
    (qrNU_mul_qrTR_minaresSub2Y hA hb hm)

/-- At the Lanczos grade `ℓ` when `b ∈ range(A)`, both `‖r_ℓ‖` and the stopping-rule formula vanish.
-/
theorem norm_residual_sub3_eq_zero_of_mem_range {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) (hb_range : b ∈ LinearMap.range A.toEuclideanLin) :
    ‖b - A.toEuclideanLin
        ((lanczosBasis A b (lanczosGrade A b)).toEuclideanLin (minaresSub3Y A b))‖ = 0 := by
  rw [toEuclideanLin_lanczosBasis_minaresSub3Y_of_mem_range hA hb hb_range, sub_self, norm_zero]

/-- General coordinate-solver `‖A r_k‖` formula (`\eqref{eq:Ar_estimate2}`, `minares.tex:1291`) for
`k + 2 ≤ lanczosGrade A b`. -/
theorem norm_A_residual_eq_sub1 {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k + 2 ≤ lanczosGrade A b)
    {y : EuclideanSpace ℝ (Fin k)}
    (hy : (qrNU A b k * qrTR A b k).toEuclideanLin y = qrNZ A b k) :
    ‖A.toEuclideanLin (b - A.toEuclideanLin ((lanczosBasis A b k).toEuclideanLin y))‖ =
      Real.sqrt (qrNZetaBarBar A b k ^ 2 + qrNZetaBar A b (k + 1) ^ 2) := by
  have hsq := norm_A_residual_sq_eq_sub1 hA hb hk y
  rw [hy, sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- General coordinate-solver `‖A r_{\ell-1}‖` formula (`\eqref{eq:Ar_estimate2}`,
`minares.tex:1293`) when `m + 1 = lanczosGrade A b`. -/
theorem norm_A_residual_eq_sub2 {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {m : ℕ} (hm : m + 1 = lanczosGrade A b)
    {y : EuclideanSpace ℝ (Fin m)}
    (hy : (qrNU A b m * qrTR A b m).toEuclideanLin y = qrNZ A b m) :
    ‖A.toEuclideanLin (b - A.toEuclideanLin ((lanczosBasis A b m).toEuclideanLin y))‖ =
      |qrNZeta A b m| := by
  have hsq := norm_A_residual_sq_eq_sub2 hA hb hm y
  rw [hy, sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]

end ResidualCancellation

/-! ### 4. Genuine SPD Counterexamples for Source Typos (`minares.tex:1250, 1241, 1020, 1040`) -/

section ErrataCounterexamples

private def sw : Matrix (Fin 2) (Fin 2) ℝ := of fun i j ↦ if i = j then 4 else 3
private def sb : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if (i : ℕ) = 0 then 1 else 0

private lemma sw_isSymm : sw.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [sw]

private lemma sw_posDef : sw.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨sw_isSymm, fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
  have hsq : 0 < x 0 ^ 2 + x 1 ^ 2 := hne.elim
    (fun h0 ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _))
    (fun h1 ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1))
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, sw, of_apply, Fin.isValue]
  norm_num; nlinarith [sq_nonneg (x 0 + x 1)]

private lemma sb_ne_zero : sb ≠ 0 := fun h ↦ by
  have h0 := congrFun (congrArg WithLp.ofLp h) 0; norm_num [sb] at h0

private lemma sb_norm : ‖sb‖ = 1 := by
  have hsq : ‖sb‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num [sb]
  nlinarith [norm_nonneg sb]

private lemma sw_lanczos_vals :
    lanczosAlpha sw sb 0 = 4 ∧ lanczosBeta sw sb 1 = 3 ∧
    lanczosGrade sw sb = 2 ∧ lanczosAlpha sw sb 1 = 4 := by
  have hq0 : lanczosStepQ sw (lanczosInit sb) =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if (i : ℕ) = 0 then 4 else 3) := by
    apply WithLp.ofLp_injective 2; ext i
    rw [lanczosStepQ_def, lanczosInit_vCurr, lanczosInit_vPrev, sb_norm, inv_one, one_smul,
      smul_zero, sub_zero]
    fin_cases i <;> simp [sw, sb, toEuclideanLin, toLpLin_apply, mulVec, dotProduct]
  have ha0 : lanczosAlpha sw sb 0 = 4 := by
    rw [lanczosAlpha_def, lanczosIter_zero, lanczosStepAlpha_def, lanczosInit_vCurr, sb_norm,
      inv_one, one_smul, hq0, EuclideanSpace.inner_eq_star_dotProduct]; simp [sb, dotProduct]
  have hw0 : lanczosStepW sw (lanczosInit sb) =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if (i : ℕ) = 0 then 0 else 3) := by
    apply WithLp.ofLp_injective 2; ext i
    rw [lanczosStepW_def, hq0, ← lanczosIter_zero sw sb, ← lanczosAlpha_def, ha0,
      lanczosIter_zero, lanczosInit_vCurr, sb_norm, inv_one, one_smul]
    fin_cases i <;> simp [sb]
  have hb1 : lanczosBeta sw sb 1 = 3 := by
    rw [lanczosBeta_succ, lanczosIter_zero, hw0]
    have hsq : ‖(WithLp.toLp 2 fun i : Fin 2 ↦ if (i : ℕ) = 0 then (0 : ℝ) else 3)‖ ^ 2 = 9 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 fun i : Fin 2 ↦ if (i : ℕ) = 0 then (0 : ℝ) else 3)]
  have hgrade : lanczosGrade sw sb = 2 := by
    have hpos := lanczosGrade_pos sw_isSymm sb_ne_zero
    have hle : lanczosGrade sw sb ≤ 2 := by simpa using lanczosGrade_le_card sw_isSymm sb_ne_zero
    rcases eq_or_lt_of_le hpos with h1 | _
    · have h0 : lanczosBeta sw sb 1 = 0 := by
        simpa [← h1] using lanczosBeta_grade sw_isSymm sb_ne_zero
      linarith
    · omega
  have ha1 : lanczosAlpha sw sb 1 = 4 := by
    have hv1 : lanczosV sw sb 1 = WithLp.toLp 2 (fun i : Fin 2 ↦ if (i : ℕ) = 0 then 0 else 1) := by
      rw [lanczosV_succ, hb1, lanczosIter_zero, hw0]; apply WithLp.ofLp_injective 2; ext i
      fin_cases i <;> simp
    have hq1 : lanczosStepQ sw (lanczosIter sw sb 1) =
        WithLp.toLp 2 (fun i : Fin 2 ↦ if (i : ℕ) = 0 then 0 else 4) := by
      rw [lanczosStepQ_def, ← lanczosV_def, hv1, lanczosIter_succ_vPrev, lanczosV_zero, sb_norm,
        inv_one, one_smul, ← lanczosBeta_def, hb1]; apply WithLp.ofLp_injective 2; ext i
      fin_cases i <;> simp [sw, sb, toEuclideanLin, toLpLin_apply, mulVec, dotProduct]
    rw [lanczosAlpha_def, lanczosStepAlpha_def, ← lanczosV_def, hv1, hq1,
      EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]
  exact ⟨ha0, hb1, hgrade, ha1⟩

private lemma sw_qr_vals :
    qrTLambda sw sb 0 = 5 ∧ qrTCos sw sb 0 = 4 / 5 ∧ qrTSin sw sb 0 = 3 / 5 ∧
    qrTGamma sw sb 0 = 24 / 5 ∧ qrNMu sw sb 0 ^ 2 = 1201 / 25 ∧
    qrNMu sw sb 0 * qrNZeta sw sb 0 = 172 / 5 := by
  obtain ⟨ha0, hb1, hgrade, ha1⟩ := sw_lanczos_vals
  have hlam : qrTLambda sw sb 0 = 5 := by
    rw [qrTLambda_eq_sqrt, qrTLambdaBar_zero, ha0, hb1,
      show (4 : ℝ) ^ 2 + 3 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hc : qrTCos sw sb 0 = 4 / 5 := by
    rw [qrTCos_eq_div (by rw [hlam]; norm_num), qrTLambdaBar_zero, ha0, hlam]
  have hs : qrTSin sw sb 0 = 3 / 5 := by rw [qrTSin_eq_div (by rw [hlam]; norm_num), hb1, hlam]
  have hg : qrTGamma sw sb 0 = 24 / 5 := by
    rw [qrTGamma_def, hc, hs, qrTGammaBar_zero, hb1, ha1]; norm_num
  have hmu2 : qrNMu sw sb 0 ^ 2 = 1201 / 25 := by
    rw [qrNMu_eq_qrNMuBarBar_of_add_two_eq_grade sw_isSymm sb_ne_zero (by rw [hgrade]),
      qrNMuBarBar_def, symOrthoRadius_def, Real.sq_sqrt (by positivity), qrNMuBar_zero,
      qrNGammaHat_zero, hlam, hg]; norm_num
  have hmz : qrNMu sw sb 0 * qrNZeta sw sb 0 = 172 / 5 := by
    rw [qrNMu_eq_qrNMuBarBar_of_add_two_eq_grade sw_isSymm sb_ne_zero (by rw [hgrade]),
      qrNZeta_eq_qrNZetaRing_of_add_two_eq_grade sw_isSymm sb_ne_zero (by rw [hgrade]),
      qrNZetaRing_def, mul_add, ← mul_assoc, ← mul_assoc, mul_comm (qrNMuBarBar sw sb 0),
      mul_comm (qrNMuBarBar sw sb 0), qrNCos1_mul_qrNMuBarBar, qrNSin1_mul_qrNMuBarBar,
      qrNMuBar_zero, qrNGammaHat_zero, qrNZetaBarBar_zero, qrNZetaBar_one, lanczosBeta_zero,
      sb_norm, ha0, hb1, hlam, hg]; norm_num
  exact ⟨hlam, hc, hs, hg, hmu2, hmz⟩

/-- Genuine $2 \times 2$ SPD counterexample for the $\|r_1\|$ formula typo in `\eqref{eq:norm_rk}`
(`minares.tex:1250`): $\sqrt{(\bar{\pi}_1 - \bar{\tau}_1)^2 + \bar{\chi}_2^2}$ equals $\|r_1\|$,
whereas $\sqrt{(\bar{\pi}_1^2 - \bar{\tau}_1^2) + \bar{\chi}_2^2}$ does not. -/
theorem exists_norm_residual_one_paper_formula_ne :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)),
      A.PosDef ∧ b ≠ 0 ∧ 1 < lanczosGrade A b ∧
        ‖b - A.toEuclideanLin ((lanczosBasis A b 1).toEuclideanLin (minaresSub2Y A b 1))‖ =
          Real.sqrt ((lqPiBar A b 0 - lqTauBar A b 0) ^ 2 + qrTChiBar A b 1 ^ 2) ∧
        ‖b - A.toEuclideanLin ((lanczosBasis A b 1).toEuclideanLin (minaresSub2Y A b 1))‖ ≠
          Real.sqrt ((lqPiBar A b 0 ^ 2 - lqTauBar A b 0 ^ 2) + qrTChiBar A b 1 ^ 2) := by
  obtain ⟨_, _, hgrade, _⟩ := sw_lanczos_vals; obtain ⟨_, hc, hs, _, hmu2, hmz⟩ := sw_qr_vals
  refine ⟨sw, sb, sw_posDef, sb_ne_zero, by rw [hgrade]; omega,
    norm_residual_sub2_one_eq sw_isSymm sb_ne_zero (by rw [hgrade]), ?_⟩
  rw [norm_residual_sub2_one_eq sw_isSymm sb_ne_zero (by rw [hgrade])]
  have hpi0 : lqPiBar sw sb 0 = 4 / 5 := by
    rw [lqPiBar_zero, qrTChi_def, qrTChiBar_zero, lanczosBeta_zero, sb_norm, hc]; ring
  have hchi1 : qrTChiBar sw sb 1 = 3 / 5 := by
    rw [qrTChiBar_succ, qrTChiBar_zero, lanczosBeta_zero, sb_norm, hs]; ring
  have hmu0_pos : 0 < qrNMu sw sb 0 :=
    qrNMu_pos_of_succ_lt_grade sw_isSymm sb_ne_zero (by rw [hgrade]; omega)
  have htau0 : lqTauBar sw sb 0 = (172 / 5) / (1201 / 25) := by
    rw [lqTauBar_zero, lqXi_zero, lqPsiBar_zero, ← hmz, ← hmu2, sq]; field_simp [hmu0_pos.ne']
  intro heq; have hsq := congrArg (· ^ 2) heq
  rw [Real.sq_sqrt (by positivity), hpi0, htau0, hchi1, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Genuine $2 \times 2$ SPD counterexample for single-bar $\bar{\tau}_{k-1}$ in `\eqref{eq:tau_k}`
(`minares.tex:1241`) and Alg. 4.1 (`1020`; see `MinAresEquiv.lean` for `1039–1040`). -/
theorem exists_lqTauBar_two_paper_formula_ne :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)),
      A.PosDef ∧ b ≠ 0 ∧ lanczosGrade A b = 2 ∧
        let tauBar2Paper :=
          (lqXi A b 1 - lqThetaBar A b 0 * lqTauBar A b 0) / lqPsiBar A b 1
        let tPaper : EuclideanSpace ℝ (Fin 2) :=
          WithLp.toLp 2 fun i : Fin 2 ↦ if (i : ℕ) = 0 then lqTauBarBar A b 0 else tauBar2Paper
        (lqL A b 2).toEuclideanLin (lqTVec A b 2) = qrNZ A b 2 ∧
        (lqL A b 2).toEuclideanLin tPaper ≠ qrNZ A b 2 ∧
        ‖b - A.toEuclideanLin
            ((lanczosBasis A b (lanczosGrade A b)).toEuclideanLin (minaresSub3Y A b))‖ =
          Real.sqrt ((lqPiBarBar A b 0 - lqTauBarBar A b 0) ^ 2 +
            (lqPiBar A b 1 - lqTauBar A b 1) ^ 2 + qrTChiBar A b 2 ^ 2) ∧
        ‖b - A.toEuclideanLin
            ((lanczosBasis A b (lanczosGrade A b)).toEuclideanLin (minaresSub3Y A b))‖ ≠
          Real.sqrt ((lqPiBarBar A b 0 - lqTauBarBar A b 0) ^ 2 +
            (lqPiBar A b 1 - tauBar2Paper) ^ 2 + qrTChiBar A b 2 ^ 2) := by
  obtain ⟨_, hb1, hgrade, ha1⟩ := sw_lanczos_vals; obtain ⟨_, hc, hs, hg, _, hmz⟩ := sw_qr_vals
  have hdetA : IsUnit sw.det := by rw [isUnit_iff_ne_zero, det_fin_two]; simp [sw]; norm_num
  have hrange : sb ∈ LinearMap.range sw.toEuclideanLin := ⟨sw⁻¹.toEuclideanLin sb, by
    rw [← toEuclideanLin_mul_apply, mul_nonsing_inv _ hdetA]; simp [toEuclideanLin, toLpLin_one]⟩
  have hU_grade : IsUnit (qrNU sw sb (lanczosGrade sw sb)) :=
    (isUnit_qrNU_grade_iff_mem_range sw_isSymm sb_ne_zero).mpr hrange
  have hU2 : IsUnit (qrNU sw sb 2) := by have h := hU_grade; rw [hgrade] at h; exact h
  have hr_zero := norm_residual_sub3_eq_zero_of_mem_range sw_isSymm sb_ne_zero hrange
  have hr_rep : ‖sb - sw.toEuclideanLin
      ((lanczosBasis sw sb (lanczosGrade sw sb)).toEuclideanLin (minaresSub3Y sw sb))‖ =
      Real.sqrt ((lqPiBarBar sw sb 0 - lqTauBarBar sw sb 0) ^ 2 +
        (lqPiBar sw sb 1 - lqTauBar sw sb 1) ^ 2 + qrTChiBar sw sb 2 ^ 2) := by
    have h := norm_residual_eq sw_isSymm sb_ne_zero (k := lanczosGrade sw sb)
      (by rw [hgrade]) le_rfl hU_grade (qrNU_mul_qrTR_minaresSub3Y sw_isSymm sb_ne_zero)
    simpa [hgrade] using h
  have hlam1 : qrTLambda sw sb 1 = 7 / 5 := by
    rw [qrTLambda_eq_abs_of_succ_eq_grade sw_isSymm sb_ne_zero (by rw [hgrade]),
      qrTLambdaBar_succ, qrTGammaBar_zero, hs, hc, hb1, ha1]; norm_num
  have hmu0_pos : 0 < qrNMu sw sb 0 :=
    qrNMu_pos_of_succ_lt_grade sw_isSymm sb_ne_zero (by rw [hgrade]; omega)
  have hphi0_ne : qrNPhi sw sb 0 ≠ 0 := by
    rw [qrNPhi_eq_qrNPhiBar_of_add_two_eq_grade sw_isSymm sb_ne_zero (by rw [hgrade]),
      qrNPhiBar_def, qrNLambdaHat_one, hlam1]
    intro h0; have hs1 : qrNSin1 sw sb 0 = 0 := by nlinarith
    have hg0 := qrNSin1_mul_qrNMuBarBar sw sb 0
    rw [hs1, zero_mul, qrNGammaHat_zero, hg] at hg0; norm_num at hg0
  have hpbb0_pos := lqPsiBarBar_pos_of_isUnit_qrNU sw sb hU2
  have hpbb0_gt : lqPsiBar sw sb 0 < lqPsiBarBar sw sb 0 := by
    have hsq_lt : lqPsiBar sw sb 0 ^ 2 < lqPsiBarBar sw sb 0 ^ 2 := by
      rw [lqPsiBarBar_zero, lqPsiBar_zero, symOrthoRadius_def, Real.sq_sqrt (by positivity)]
      linarith [sq_pos_of_ne_zero hphi0_ne]
    nlinarith [lqPsiBar_zero sw sb, hmu0_pos, hpbb0_pos]
  have htau_ne : lqTauBar sw sb 0 ≠ lqTauBarBar sw sb 0 := by
    rw [lqTauBar_zero, lqTauBarBar_zero]
    have hpb0_pos : 0 < lqPsiBar sw sb 0 := by rw [lqPsiBar_zero]; exact hmu0_pos
    have hxi0_pos : 0 < lqXi sw sb 0 := by rw [lqXi_zero]; nlinarith [hmz, hmu0_pos]
    intro heq; rw [div_eq_div_iff hpb0_pos.ne' hpbb0_pos.ne'] at heq
    have := mul_left_cancel₀ hxi0_pos.ne' heq; linarith
  have hmu1_ne : qrNMu sw sb 1 ≠ 0 := by
    simpa [hgrade] using (qrNMu_pred_grade_ne_zero_iff_mem_range sw_isSymm sb_ne_zero).mpr hrange
  have htb0_ne : lqThetaBar sw sb 0 ≠ 0 := by
    rw [lqThetaBar_zero, lqSinSub_def, lqDelta_one, lqPsiBar_zero,
      symOrthoSin_eq_div (Or.inr hphi0_ne), ← symOrthoRadius_def, ← lqPsiBarBar_zero]
    exact mul_ne_zero (div_ne_zero hphi0_ne hpbb0_pos.ne') hmu1_ne
  have hpb1_ne := lqPsiBar_ne_zero_of_isUnit_qrNU sw sb hU2
  have htau2_ne : (lqXi sw sb 1 - lqThetaBar sw sb 0 * lqTauBar sw sb 0) / lqPsiBar sw sb 1 ≠
      lqTauBar sw sb 1 := by
    rw [lqTauBar_succ]; intro heq; have hnum := (div_left_inj₀ hpb1_ne).mp heq
    exact htau_ne (mul_left_cancel₀ htb0_ne (by linarith))
  refine ⟨sw, sb, sw_posDef, sb_ne_zero, hgrade, lqL_toEuclideanLin_lqTVec sw sb hU2, ?_, hr_rep,
    ?_⟩
  · intro hL_eq; rw [← lqL_toEuclideanLin_lqTVec sw sb hU2] at hL_eq
    have hdetL := (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_lqL_iff_isUnit_qrNU sw sb 2).mpr hU2)
    have ht_eq := congrArg (lqL sw sb 2)⁻¹.toEuclideanLin hL_eq
    rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, nonsing_inv_mul _ hdetL] at ht_eq
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply] at ht_eq
    have h1 := congrFun (congrArg WithLp.ofLp ht_eq) 1
    simp only [lqTVec_apply, Fin.val_one, ↓reduceIte] at h1; exact htau2_ne h1
  · intro hnorm_eq; rw [hr_zero] at hr_rep hnorm_eq
    have hsq_rep := congrArg (· ^ 2) hr_rep.symm; have hsq_pap := congrArg (· ^ 2) hnorm_eq.symm
    rw [zero_pow two_ne_zero, Real.sq_sqrt (by positivity)] at hsq_rep hsq_pap
    have hpi1_eq : lqPiBar sw sb 1 = lqTauBar sw sb 1 := by
      nlinarith [sq_nonneg (lqPiBarBar sw sb 0 - lqTauBarBar sw sb 0),
        sq_nonneg (lqPiBar sw sb 1 - lqTauBar sw sb 1), sq_nonneg (qrTChiBar sw sb 2)]
    rw [hpi1_eq] at hsq_pap
    have hdiff_pos : 0 < (lqTauBar sw sb 1 -
        (lqXi sw sb 1 - lqThetaBar sw sb 0 * lqTauBar sw sb 0) / lqPsiBar sw sb 1) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm htau2_ne))
    nlinarith [sq_nonneg (lqPiBarBar sw sb 0 - lqTauBarBar sw sb 0), sq_nonneg (qrTChiBar sw sb 2)]

end ErrataCounterexamples

end Papers.arxiv_2310_01757

end

