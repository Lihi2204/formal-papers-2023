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
# Three-Term Update of $W_k, D_k, x_k$ and Final-Iterate Theorems for MinAres

Formalizes Section 4.5 (`Computation of x_k`, `\eqref{eq:xk}`–`\eqref{eq:update_solution}`) and
the solution-update /
$A$-residual norm steps of `\label{alg:minares}` in `arXiv:2310.01757`:

- Three-term direction recurrences `minaresW` ($w_k$) and `minaresD` ($d_k$), column-matrix
  assemblers `minaresWMat` ($W_k$) and `minaresDMat` ($D_k$), rank-one solution update `minaresX`
  ($x_k = x_{k-1} + \zeta_k d_k$), and residual sequence `minaresR` ($r_k = b - A x_k$).
- Banded back-substitution identities $W_k R_k = V_k$ and $D_k U_k = W_k$, iterate chain
  `\eqref{eq:xk}` ($x_k = V_k y_k = W_k R_k y_k = D_k U_k R_k y_k = D_k z_k$), and exact agreement
  of `minaresX A b k` with the Lanczos subproblem solutions for $k \le \ell - 2$, $k = \ell - 1$,
  and (when $b \in \mathrm{range}(A)$) $k = \ell$.
- Krylov subspace membership, unique $A$-residual norm optimality over $\mathcal{K}_k(A, b)$,
  monotonicity $\|A r_{k_2}\| \le \|A r_{k_1}\|$, and closed-form $\|A r_k\|$ estimates
  `\eqref{eq:Ar_estimate}` directly on `minaresR`.
- Final-iterate theorems: consistent minimum-length optimality
  `\label{theorem:minlength_consistent}` ($x_\ell = A^+ b$, $r_\ell = 0$) and inconsistent
  penultimate termination `\label{theorem:zetal}` ($\zeta_\ell = 0$, $A r_{\ell-1} = 0$, and
  $A^2 x_{\ell-1} = A b$).

## Main declarations

- `Papers.arxiv_2310_01757.minaresW`, `Papers.arxiv_2310_01757.minaresWMat`,
  `Papers.arxiv_2310_01757.minaresD`, `Papers.arxiv_2310_01757.minaresDMat`,
  `Papers.arxiv_2310_01757.minaresX`, `Papers.arxiv_2310_01757.minaresR`.
- `Papers.arxiv_2310_01757.minaresWMat_mul_qrTR`,
  `Papers.arxiv_2310_01757.minaresDMat_mul_qrNU`,
  `Papers.arxiv_2310_01757.minaresX_eq_minaresDMat_qrNZ`,
  `Papers.arxiv_2310_01757.lanczosBasis_eq_minaresX_of_qrNU_mul_qrTR`,
  `Papers.arxiv_2310_01757.minaresX_eq_sub1`, `Papers.arxiv_2310_01757.minaresX_eq_sub2`,
  `Papers.arxiv_2310_01757.minaresX_grade_eq_sub3_of_mem_range`.
- `Papers.arxiv_2310_01757.minaresX_mem_krylovSubspace`,
  `Papers.arxiv_2310_01757.minaresX_isMinOn_norm_A_residual`,
  `Papers.arxiv_2310_01757.norm_A_minaresR_anti_of_lt_grade`,
  `Papers.arxiv_2310_01757.norm_A_minaresR_eq_sqrt`,
  `Papers.arxiv_2310_01757.norm_A_minaresR_pred_grade_eq_abs`.
- `Papers.arxiv_2310_01757.minaresX_grade_eq_pinv_of_mem_range`,
  `Papers.arxiv_2310_01757.minaresX_grade_isMinNormSol`,
  `Papers.arxiv_2310_01757.qrNZeta_grade_eq_zero_and_A_minaresR_pred_grade_eq_zero`.

## Source correspondence

- `minares.tex` (`arXiv:2310.01757`, Section 4.5, under standard
  Lean axioms):
  - `\eqref{eq:xk}`–`\eqref{eq:update_solution}` & `\label{alg:minares}` (`minares.tex:868–890,
    990–993`): `minaresW`, `minaresWMat`, `minaresD`, `minaresDMat`, `minaresX`, `minaresR`,
    `minaresX_succ_sub`, `minaresWMat_mul_qrTR`, `transpose_qrTR_mul_transpose_minaresWMat`,
    `minaresDMat_mul_qrNU`, `transpose_qrNU_mul_transpose_minaresDMat`,
    `minaresX_eq_minaresDMat_qrNZ`, `lanczosBasis_eq_minaresX_of_qrNU_mul_qrTR`,
    `minaresX_eq_sub1`, `minaresX_eq_sub2`, `minaresX_grade_eq_sub3_of_mem_range`.
  - `\eqref{eq:Ar_estimate}` & Krylov optimality (`minares.tex:405, 855–861, 950, 993`):
    `minaresX_isMinOn_norm_A_residual`, `norm_A_minaresR_anti_of_lt_grade`,
    `norm_A_minaresR_zero`, `norm_A_minaresR_eq_sqrt`, `norm_A_minaresR_pred_grade_eq_abs`.
  - `\label{theorem:minlength_consistent}` (`minares.tex:888–901`):
    `minaresX_grade_eq_pinv_of_mem_range`, `toEuclideanLin_minaresX_grade_of_mem_range`,
    `sq_toEuclideanLin_minaresX_grade_of_mem_range`, `minaresR_grade_eq_zero_of_mem_range`,
    `minaresX_grade_isMinNormSol`.
  - `\label{theorem:zetal}` (`minares.tex:889–890, 903–918`):
    `qrNZeta_eq_zero_and_A_minaresR_eq_zero_of_not_mem_range`,
    `sq_toEuclideanLin_minaresX_pred_grade_of_not_mem_range`,
    `qrNZeta_grade_eq_zero_and_A_minaresR_pred_grade_eq_zero`,
    `sq_toEuclideanLin_minaresX_grade_sub_one_of_not_mem_range`.

## Formalization Notes

None for Section 4.5 (the initial $\|A r_0\|$ typo in `\label{alg:minares}` line 8,
`minares.tex:950`, is documented and refuted in `MatrixN.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_01757

open Matrix
open scoped Matrix InnerProductSpace

section Helpers

private lemma toEuclideanLin_mul_apply {α β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (M : Matrix α β ℝ) (N : Matrix β γ ℝ)
    (v : EuclideanSpace ℝ γ) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]

private lemma toEuclideanLin_pow_two_apply {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    (A ^ 2).toEuclideanLin v = A.toEuclideanLin (A.toEuclideanLin v) := by
  rw [sq, toEuclideanLin_mul_apply]

private lemma threeBand_backsub_mul {I : Type*} {k : ℕ}
    (v w : ℕ → EuclideanSpace ℝ I) (d g e : ℕ → ℝ) (M : Matrix (Fin k) (Fin k) ℝ)
    (hM : ∀ r c : Fin k, M r c =
      if (r : ℕ) = (c : ℕ) then d r
      else if (r : ℕ) + 1 = (c : ℕ) then g r
      else if (r : ℕ) + 2 = (c : ℕ) then e r else 0)
    (hd : ∀ j < k, d j ≠ 0)
    (hw0 : w 0 = (1 / d 0) • v 0)
    (hw1 : w 1 = (1 / d 1) • (v 1 - g 0 • w 0))
    (hw2 : ∀ j, w (j + 2) = (1 / d (j + 2)) • (v (j + 2) - g (j + 1) • w (j + 1) - e j • w j)) :
    (of fun i (j : Fin k) ↦ (w j).ofLp i) * M = of fun i (j : Fin k) ↦ (v j).ofLp i := by
  ext i ⟨m, hm⟩
  rw [Matrix.mul_apply, of_apply]
  rcases m with _ | _ | j
  · rw [Finset.sum_eq_single ⟨0, hm⟩]
    · have hd0 : d 0 ≠ 0 := hd 0 hm
      rw [of_apply, hM, hw0]
      simp only [↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      field_simp [hd0]
    · intro r _ hr
      have hr0 : (r : ℕ) ≠ 0 := fun h ↦ hr (Fin.ext h)
      rw [hM]; simp only [hr0, Nat.succ_ne_zero, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · let r0 : Fin k := ⟨0, by omega⟩
    let r1 : Fin k := ⟨1, hm⟩
    have h01 : r0 ≠ r1 := Fin.ne_of_lt (by simp [r0, r1, Fin.lt_def])
    have hd1 : d 1 ≠ 0 := hd 1 hm
    change (∑ r : Fin k, (of fun i (j : Fin k) ↦ (w j).ofLp i) i r * M r r1) = (v 1).ofLp i
    rw [← Finset.sum_subset (Finset.subset_univ ({r0, r1} : Finset (Fin k))) fun r _ hr ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      have ne0 : (r : ℕ) ≠ 0 := fun h ↦ hr.1 (Fin.ext h)
      have ne1 : (r : ℕ) ≠ 1 := fun h ↦ hr.2 (Fin.ext h)
      rw [hM]; dsimp only [r1]; split_ifs <;> first | omega | simp]
    rw [Finset.sum_pair h01, of_apply, of_apply, hM r0 r1, hM r1 r1]
    simp only [r0, r1, show ¬ (0 : ℕ) = 1 by decide, Nat.zero_add, ↓reduceIte]
    rw [hw1]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hd1]; ring
  · let r0 : Fin k := ⟨j, by omega⟩
    let r1 : Fin k := ⟨j + 1, by omega⟩
    let r2 : Fin k := ⟨j + 2, hm⟩
    have h01 : r0 ≠ r1 := Fin.ne_of_lt (by simp [r0, r1, Fin.lt_def])
    have h02 : r0 ≠ r2 := Fin.ne_of_lt (by simp [r0, r2, Fin.lt_def])
    have h12 : r1 ≠ r2 := Fin.ne_of_lt (by simp [r1, r2, Fin.lt_def])
    have hd2 : d (j + 2) ≠ 0 := hd (j + 2) hm
    change (∑ r : Fin k, (of fun i (j : Fin k) ↦ (w j).ofLp i) i r * M r r2) = (v (j + 2)).ofLp i
    rw [← Finset.sum_subset (Finset.subset_univ ({r0, r1, r2} : Finset (Fin k))) fun r _ hr ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      have ne0 : (r : ℕ) ≠ j := fun h ↦ hr.1 (Fin.ext h)
      have ne1 : (r : ℕ) ≠ j + 1 := fun h ↦ hr.2.1 (Fin.ext h)
      have ne2 : (r : ℕ) ≠ j + 2 := fun h ↦ hr.2.2 (Fin.ext h)
      rw [hM]; dsimp only [r2]; split_ifs <;> first | omega | simp]
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12,
      of_apply, of_apply, of_apply, hM r0 r2, hM r1 r2, hM r2 r2]
    simp only [r0, r1, r2, show ¬ j = j + 2 by omega, show ¬ j + 1 = j + 2 by omega, ↓reduceIte]
    rw [hw2 j]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hd2]; ring

end Helpers

/-! ### 1. Three-Term Direction Recurrences $w_j, d_j$ and Iterate Sequence $x_k, r_k$ -/

section Definitions

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Auxiliary three-term direction sequence $w_1, w_2, \dots$ solving $R_k^T W_k^T = V_k^T$
(0-based index `j` corresponding to $w_{j+1}$). -/
def minaresW (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) : ℕ → EuclideanSpace ℝ I
  | 0 => (1 / qrTLambda A b 0) • lanczosV A b 0
  | 1 => (1 / qrTLambda A b 1) • (lanczosV A b 1 - qrTGamma A b 0 • minaresW A b 0)
  | j + 2 =>
    (1 / qrTLambda A b (j + 2)) •
      (lanczosV A b (j + 2) - qrTGamma A b (j + 1) • minaresW A b (j + 1) -
        qrTEps A b j • minaresW A b j)

/-- Column matrix $W_k = [w_1 \ \dots \ w_k] \in M_{I \times \mathrm{Fin}\,k}(\mathbb{R})$
assembled from `minaresW`. -/
def minaresWMat (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : Matrix I (Fin k) ℝ :=
  of fun i j ↦ (minaresW A b j).ofLp i

/-- Search-direction sequence $d_1, d_2, \dots$ solving $U_k^T D_k^T = W_k^T$
(0-based index `j` corresponding to $d_{j+1}$). -/
def minaresD (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) : ℕ → EuclideanSpace ℝ I
  | 0 => (1 / qrNMu A b 0) • minaresW A b 0
  | 1 => (1 / qrNMu A b 1) • (minaresW A b 1 - qrNPhi A b 0 • minaresD A b 0)
  | j + 2 =>
    (1 / qrNMu A b (j + 2)) •
      (minaresW A b (j + 2) - qrNPhi A b (j + 1) • minaresD A b (j + 1) -
        qrNRho A b j • minaresD A b j)

/-- Column matrix $D_k = [d_1 \ \dots \ d_k] \in M_{I \times \mathrm{Fin}\,k}(\mathbb{R})$
assembled from `minaresD`. -/
def minaresDMat (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : Matrix I (Fin k) ℝ :=
  of fun i j ↦ (minaresD A b j).ofLp i

/-- MinAres approximate solution sequence $x_0 = 0$, $x_{k+1} = x_k + \zeta_{k+1} d_{k+1}$. -/
def minaresX (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) : ℕ → EuclideanSpace ℝ I
  | 0 => 0
  | k + 1 => minaresX A b k + qrNZeta A b k • minaresD A b k

/-- Residual vector $r_k = b - A x_k$ along the MinAres iteration. -/
def minaresR (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : EuclideanSpace ℝ I :=
  b - A.toEuclideanLin (minaresX A b k)

section SimpAPI
variable (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)

@[simp, grind =] theorem minaresW_zero :
    minaresW A b 0 = (1 / qrTLambda A b 0) • lanczosV A b 0 := by
  conv_lhs => rw [minaresW]

@[simp, grind =] theorem minaresW_one :
    minaresW A b 1 =
      (1 / qrTLambda A b 1) • (lanczosV A b 1 - qrTGamma A b 0 • minaresW A b 0) := by
  conv_lhs => rw [minaresW]

@[simp, grind =] theorem minaresW_add_two (j : ℕ) :
    minaresW A b (j + 2) =
      (1 / qrTLambda A b (j + 2)) •
        (lanczosV A b (j + 2) - qrTGamma A b (j + 1) • minaresW A b (j + 1) -
          qrTEps A b j • minaresW A b j) := by
  conv_lhs => rw [minaresW]

theorem minaresWMat_def (k : ℕ) :
    minaresWMat A b k = of fun i (j : Fin k) ↦ (minaresW A b j).ofLp i := by rfl

@[simp, grind =] theorem minaresWMat_apply (k : ℕ) (i : I) (j : Fin k) :
    minaresWMat A b k i j = (minaresW A b j).ofLp i := by rfl

@[simp, grind =] theorem minaresD_zero :
    minaresD A b 0 = (1 / qrNMu A b 0) • minaresW A b 0 := by
  conv_lhs => rw [minaresD]

@[simp, grind =] theorem minaresD_one :
    minaresD A b 1 =
      (1 / qrNMu A b 1) • (minaresW A b 1 - qrNPhi A b 0 • minaresD A b 0) := by
  conv_lhs => rw [minaresD]

@[simp, grind =] theorem minaresD_add_two (j : ℕ) :
    minaresD A b (j + 2) =
      (1 / qrNMu A b (j + 2)) •
        (minaresW A b (j + 2) - qrNPhi A b (j + 1) • minaresD A b (j + 1) -
          qrNRho A b j • minaresD A b j) := by
  conv_lhs => rw [minaresD]

theorem minaresDMat_def (k : ℕ) :
    minaresDMat A b k = of fun i (j : Fin k) ↦ (minaresD A b j).ofLp i := by rfl

@[simp, grind =] theorem minaresDMat_apply (k : ℕ) (i : I) (j : Fin k) :
    minaresDMat A b k i j = (minaresD A b j).ofLp i := by rfl

@[simp, grind =] theorem minaresX_zero : minaresX A b 0 = 0 := by rfl

@[simp, grind =] theorem minaresX_succ (k : ℕ) :
    minaresX A b (k + 1) = minaresX A b k + qrNZeta A b k • minaresD A b k := by rfl

theorem minaresX_succ_sub (k : ℕ) :
    minaresX A b (k + 1) - minaresX A b k = qrNZeta A b k • minaresD A b k := by
  rw [minaresX_succ, add_sub_cancel_left]

theorem minaresR_def (k : ℕ) :
    minaresR A b k = b - A.toEuclideanLin (minaresX A b k) := by rfl

@[simp, grind =] theorem minaresR_zero : minaresR A b 0 = b := by
  rw [minaresR_def, minaresX_zero, map_zero, sub_zero]

theorem minaresR_succ (k : ℕ) :
    minaresR A b (k + 1) = minaresR A b k - qrNZeta A b k • A.toEuclideanLin (minaresD A b k) := by
  rw [minaresR_def, minaresR_def, minaresX_succ, map_add, map_smul, sub_add_eq_sub_sub]

end SimpAPI

end Definitions

/-! ### 2. Lower-Triangular Back-Substitution Matrix Identities and Iterate Factorization -/

section BackSubstitution

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Whenever `∀ j < k, qrTLambda A b j ≠ 0`, the columns of $W_k$ satisfy $W_k R_k = V_k$. -/
theorem minaresWMat_mul_qrTR {A : Matrix I I ℝ} {b : EuclideanSpace ℝ I} {k : ℕ}
    (hlam : ∀ j < k, qrTLambda A b j ≠ 0) :
    minaresWMat A b k * qrTR A b k = lanczosBasis A b k := by
  rw [minaresWMat_def, lanczosBasis_def]
  exact threeBand_backsub_mul (lanczosV A b) (minaresW A b) (qrTLambda A b) (qrTGamma A b)
    (qrTEps A b) (qrTR A b k) (qrTR_apply A b k) hlam (minaresW_zero A b) (minaresW_one A b)
    (minaresW_add_two A b)

/-- Transpose form $R_k^T W_k^T = V_k^T$ when the leading $k$ diagonal entries of $R_k$ are
nonzero. -/
theorem transpose_qrTR_mul_transpose_minaresWMat {A : Matrix I I ℝ} {b : EuclideanSpace ℝ I}
    {k : ℕ} (hlam : ∀ j < k, qrTLambda A b j ≠ 0) :
    (qrTR A b k)ᵀ * (minaresWMat A b k)ᵀ = (lanczosBasis A b k)ᵀ := by
  rw [← transpose_mul, minaresWMat_mul_qrTR hlam]

/-- Whenever `∀ j < k, qrNMu A b j ≠ 0`, the columns of $D_k$ satisfy $D_k U_k = W_k$. -/
theorem minaresDMat_mul_qrNU {A : Matrix I I ℝ} {b : EuclideanSpace ℝ I} {k : ℕ}
    (hmu : ∀ j < k, qrNMu A b j ≠ 0) :
    minaresDMat A b k * qrNU A b k = minaresWMat A b k := by
  rw [minaresDMat_def, minaresWMat_def]
  exact threeBand_backsub_mul (minaresW A b) (minaresD A b) (qrNMu A b) (qrNPhi A b)
    (qrNRho A b) (qrNU A b k) (qrNU_apply A b k) hmu (minaresD_zero A b) (minaresD_one A b)
    (minaresD_add_two A b)

/-- Transpose form $U_k^T D_k^T = W_k^T$ when the leading $k$ diagonal entries of $U_k$ are
nonzero. -/
theorem transpose_qrNU_mul_transpose_minaresDMat {A : Matrix I I ℝ} {b : EuclideanSpace ℝ I}
    {k : ℕ} (hmu : ∀ j < k, qrNMu A b j ≠ 0) :
    (qrNU A b k)ᵀ * (minaresDMat A b k)ᵀ = (minaresWMat A b k)ᵀ := by
  rw [← transpose_mul, minaresDMat_mul_qrNU hmu]

/-- Below the Lanczos grade (`k < lanczosGrade A b`), $W_k R_k = V_k$ holds unconditionally. -/
theorem minaresWMat_mul_qrTR_of_lt_grade {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k < lanczosGrade A b) :
    minaresWMat A b k * qrTR A b k = lanczosBasis A b k :=
  minaresWMat_mul_qrTR fun _ hj ↦ (qrTLambda_pos_of_succ_lt_grade hA hb (by omega)).ne'

/-- Below the Lanczos grade (`k < lanczosGrade A b`), $D_k U_k = W_k$ holds unconditionally. -/
theorem minaresDMat_mul_qrNU_of_lt_grade {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k < lanczosGrade A b) :
    minaresDMat A b k * qrNU A b k = minaresWMat A b k :=
  minaresDMat_mul_qrNU fun _ hj ↦ (qrNMu_pos_of_succ_lt_grade hA hb (by omega)).ne'

/-- Matrix-vector form $x_k = D_k z_k$ of the rank-one solution update. -/
theorem minaresX_eq_minaresDMat_qrNZ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    minaresX A b k = (minaresDMat A b k).toEuclideanLin (qrNZ A b k) := by
  induction k with
  | zero =>
    rw [minaresX_zero]; apply WithLp.ofLp_injective 2; ext i
    simp [toEuclideanLin, toLpLin_apply]
  | succ k ih =>
    rw [minaresX_succ, ih]; apply WithLp.ofLp_injective 2; ext i
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      toEuclideanLin, toLpLin_apply, mulVec, dotProduct, minaresDMat_apply, qrNZ_apply]
    rw [Fin.sum_univ_castSucc]
    simp [Fin.val_castSucc, Fin.val_last, mul_comm]

/-- Explicit linear-combination expansion $x_k = \sum_{j < k} \zeta_{j+1} d_{j+1}$. -/
theorem minaresX_eq_sum (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    minaresX A b k = ∑ j : Fin k, qrNZeta A b j • minaresD A b j := by
  rw [minaresX_eq_minaresDMat_qrNZ]; apply WithLp.ofLp_injective 2; ext i
  simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, mul_comm]

/-- Whenever $U_k R_k y = z_k$ and the leading $k$ diagonal entries of $R_k$ and $U_k$ are nonzero,
$V_k y = W_k (R_k y) = D_k (U_k R_k y) = D_k z_k = x_k$. -/
theorem lanczosBasis_eq_minaresX_of_qrNU_mul_qrTR {A : Matrix I I ℝ} {b : EuclideanSpace ℝ I}
    {k : ℕ} {y : EuclideanSpace ℝ (Fin k)}
    (hlam : ∀ j < k, qrTLambda A b j ≠ 0) (hmu : ∀ j < k, qrNMu A b j ≠ 0)
    (hy : (qrNU A b k * qrTR A b k).toEuclideanLin y = qrNZ A b k) :
    (lanczosBasis A b k).toEuclideanLin y =
        (minaresWMat A b k).toEuclideanLin ((qrTR A b k).toEuclideanLin y) ∧
      (minaresWMat A b k).toEuclideanLin ((qrTR A b k).toEuclideanLin y) =
        (minaresDMat A b k).toEuclideanLin ((qrNU A b k * qrTR A b k).toEuclideanLin y) ∧
      (lanczosBasis A b k).toEuclideanLin y = minaresX A b k := by
  have h1 : (lanczosBasis A b k).toEuclideanLin y =
      (minaresWMat A b k).toEuclideanLin ((qrTR A b k).toEuclideanLin y) := by
    rw [← minaresWMat_mul_qrTR hlam, toEuclideanLin_mul_apply]
  have h2 : (minaresWMat A b k).toEuclideanLin ((qrTR A b k).toEuclideanLin y) =
      (minaresDMat A b k).toEuclideanLin ((qrNU A b k * qrTR A b k).toEuclideanLin y) := by
    rw [← minaresDMat_mul_qrNU hmu, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, hy, ← minaresX_eq_minaresDMat_qrNZ]

/-- For `k + 2 ≤ lanczosGrade A b`, the MinAres iterate equals `V_k (minaresSub1Y A b k)`. -/
theorem minaresX_eq_sub1 {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k + 2 ≤ lanczosGrade A b) :
    minaresX A b k = (lanczosBasis A b k).toEuclideanLin (minaresSub1Y A b k) :=
  (lanczosBasis_eq_minaresX_of_qrNU_mul_qrTR
    (fun _ hj ↦ (qrTLambda_pos_of_succ_lt_grade hA hb (by omega)).ne')
    (fun _ hj ↦ (qrNMu_pos_of_succ_lt_grade hA hb (by omega)).ne')
    (qrNU_mul_qrTR_minaresSub1Y hA hb hk)).2.2.symm

/-- When `m + 1 = lanczosGrade A b`, the penultimate MinAres iterate equals
`V_m (minaresSub2Y A b m)`. -/
theorem minaresX_eq_sub2 {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {m : ℕ} (hm : m + 1 = lanczosGrade A b) :
    minaresX A b m = (lanczosBasis A b m).toEuclideanLin (minaresSub2Y A b m) :=
  (lanczosBasis_eq_minaresX_of_qrNU_mul_qrTR
    (fun _ hj ↦ (qrTLambda_pos_of_succ_lt_grade hA hb (by omega)).ne')
    (fun _ hj ↦ (qrNMu_pos_of_succ_lt_grade hA hb (by omega)).ne')
    (qrNU_mul_qrTR_minaresSub2Y hA hb hm)).2.2.symm

/-- When `b ∈ range(A)`, the terminal MinAres iterate at `ℓ = lanczosGrade A b` equals
`V_ℓ (minaresSub3Y A b)`. -/
theorem minaresX_grade_eq_sub3_of_mem_range {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) (hcons : b ∈ LinearMap.range A.toEuclideanLin) :
    minaresX A b (lanczosGrade A b) =
      (lanczosBasis A b (lanczosGrade A b)).toEuclideanLin (minaresSub3Y A b) := by
  have hR := (isUnit_qrTR_iff A b (lanczosGrade A b)).mp
    ((isUnit_qrTR_grade_iff_mem_range hA hb).mpr hcons)
  have hU := (isUnit_qrNU_iff A b (lanczosGrade A b)).mp
    ((isUnit_qrNU_grade_iff_mem_range hA hb).mpr hcons)
  exact (lanczosBasis_eq_minaresX_of_qrNU_mul_qrTR
    (fun j hj ↦ hR ⟨j, hj⟩) (fun j hj ↦ hU ⟨j, hj⟩)
    (qrNU_mul_qrTR_minaresSub3Y hA hb)).2.2.symm

end BackSubstitution

/-! ### 3. Krylov Subspace Optimality and Monotonicity of $\|A r_k\|$ -/

section KrylovOptimality

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Below the Lanczos grade (`k < lanczosGrade A b`), `minaresX A b k` belongs to
$\mathcal{K}_k(A, b)$. -/
theorem minaresX_mem_krylovSubspace {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k < lanczosGrade A b) :
    minaresX A b k ∈ Module.End.krylovSubspace A.toEuclideanLin b k := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hm | hk2
  · rw [minaresX_eq_sub2 hA hb hm]
    exact lanczosBasis_minaresSub2Y_mem_krylovSubspace hA hb hm
  · rw [minaresX_eq_sub1 hA hb hk2]
    exact lanczosBasis_minaresSub1Y_mem_krylovSubspace hA hb hk2

/-- Below the Lanczos grade (`k < lanczosGrade A b`), `minaresX A b k` belongs to
$\mathcal{K}_k(A, b)$ and minimizes $\|A (b - A y)\|$ over $y \in \mathcal{K}_k(A, b)$. -/
theorem minaresX_isMinOn_norm_A_residual {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k < lanczosGrade A b) :
    minaresX A b k ∈ Module.End.krylovSubspace A.toEuclideanLin b k ∧
      ∀ y ∈ Module.End.krylovSubspace A.toEuclideanLin b k,
        ‖A.toEuclideanLin (b - A.toEuclideanLin (minaresX A b k))‖ ≤
          ‖A.toEuclideanLin (b - A.toEuclideanLin y)‖ := by
  refine ⟨minaresX_mem_krylovSubspace hA hb hk, fun y hy ↦ ?_⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hm | hk2
  · rw [minaresX_eq_sub2 hA hb hm]
    exact norm_A_residual_lanczosBasis_minaresSub2Y_le hA hb hm hy
  · rw [minaresX_eq_sub1 hA hb hk2]
    exact norm_A_residual_lanczosBasis_minaresSub1Y_le hA hb hk2 hy

/-- Uniqueness characterization of `minaresX A b k` as the Krylov $A$-residual minimizer for
`k < lanczosGrade A b`. -/
theorem eq_minaresX_iff_krylov_min {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k < lanczosGrade A b)
    (x : EuclideanSpace ℝ I) :
    x = minaresX A b k ↔
      x ∈ Module.End.krylovSubspace A.toEuclideanLin b k ∧
        ∀ y ∈ Module.End.krylovSubspace A.toEuclideanLin b k,
          ‖A.toEuclideanLin (b - A.toEuclideanLin x)‖ ≤
            ‖A.toEuclideanLin (b - A.toEuclideanLin y)‖ := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hm | hk2
  · rw [minaresX_eq_sub2 hA hb hm]
    exact eq_lanczosBasis_minaresSub2Y_iff_krylov_min hA hb hm x
  · rw [minaresX_eq_sub1 hA hb hk2]
    exact eq_lanczosBasis_minaresSub1Y_iff_krylov_min hA hb hk2 x

/-- When `b ∈ range(A)`, `minaresX A b k` belongs to $\mathcal{K}_k(A, b)$ for all
`k ≤ lanczosGrade A b`. -/
theorem minaresX_mem_krylovSubspace_of_mem_range {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) (hcons : b ∈ LinearMap.range A.toEuclideanLin)
    {k : ℕ} (hk : k ≤ lanczosGrade A b) :
    minaresX A b k ∈ Module.End.krylovSubspace A.toEuclideanLin b k := by
  rcases lt_or_eq_of_le hk with hk_lt | rfl
  · exact minaresX_mem_krylovSubspace hA hb hk_lt
  · rw [minaresX_grade_eq_sub3_of_mem_range hA hb hcons,
      ← range_lanczosBasis_toEuclideanLin hA hb le_rfl]
    exact ⟨minaresSub3Y A b, rfl⟩

/-- When `b ∈ range(A)`, `minaresX A b k` is the unique minimizer of $\|A(b - A y)\|$ over
$\mathcal{K}_k(A, b)$ for every `k ≤ lanczosGrade A b`. -/
theorem eq_minaresX_iff_krylov_min_of_mem_range {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) (hcons : b ∈ LinearMap.range A.toEuclideanLin)
    {k : ℕ} (hk : k ≤ lanczosGrade A b) (x : EuclideanSpace ℝ I) :
    x = minaresX A b k ↔
      x ∈ Module.End.krylovSubspace A.toEuclideanLin b k ∧
        ∀ y ∈ Module.End.krylovSubspace A.toEuclideanLin b k,
          ‖A.toEuclideanLin (b - A.toEuclideanLin x)‖ ≤
            ‖A.toEuclideanLin (b - A.toEuclideanLin y)‖ := by
  rcases lt_or_eq_of_le hk with hk_lt | rfl
  · exact eq_minaresX_iff_krylov_min hA hb hk_lt x
  · set ℓ := lanczosGrade A b
    have hxℓ_mem := minaresX_mem_krylovSubspace_of_mem_range hA hb hcons (le_rfl : ℓ ≤ ℓ)
    have hxℓ_zero : A.toEuclideanLin (b - A.toEuclideanLin (minaresX A b ℓ)) = 0 := by
      rw [minaresX_grade_eq_sub3_of_mem_range hA hb hcons]
      exact toEuclideanLin_A_residual_minaresSub3Y_eq_zero hA hb
    refine ⟨fun hx ↦ hx ▸ ⟨hxℓ_mem, fun y _ ↦ by rw [hxℓ_zero, norm_zero]; exact norm_nonneg _⟩,
      fun ⟨hx_mem, hmin⟩ ↦ ?_⟩
    have hx_zero : ‖A.toEuclideanLin (b - A.toEuclideanLin x)‖ = 0 :=
      le_antisymm (by simpa [hxℓ_zero] using hmin _ hxℓ_mem) (norm_nonneg _)
    rw [← range_lanczosBasis_toEuclideanLin hA hb le_rfl] at hx_mem
    rcases hx_mem with ⟨w, rfl⟩
    rw [norm_toEuclideanLin_A_residual_grade_eq hA hb w, norm_eq_zero, sub_eq_zero] at hx_zero
    have hT2_unit : IsUnit (lanczosTridiag A b ℓ ^ 2) :=
      ((isUnit_lanczosTridiag_grade_iff_mem_range hA hb).mpr hcons).pow 2
    have hdet : IsUnit (lanczosTridiag A b ℓ ^ 2).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hT2_unit
    have hw_eq : w = minaresSub3Y A b := by
      have heq : (lanczosTridiag A b ℓ ^ 2).toEuclideanLin w =
          (lanczosTridiag A b ℓ ^ 2).toEuclideanLin (minaresSub3Y A b) :=
        hx_zero.trans (sq_lanczosTridiag_grade_minaresSub3Y hA hb).symm
      have hinv := congrArg (lanczosTridiag A b ℓ ^ 2)⁻¹.toEuclideanLin heq
      simpa only [← toEuclideanLin_mul_apply, nonsing_inv_mul _ hdet, toEuclideanLin,
        toLpLin_one, LinearMap.id_apply] using hinv
    rw [hw_eq, minaresX_grade_eq_sub3_of_mem_range hA hb hcons]

/-- When `b ∈ range(A)`, `minaresX A b k` belongs to $\mathcal{K}_k(A, b)$ and minimizes
$\|A (b - A y)\|$ over $\mathcal{K}_k(A, b)$ for all `k ≤ lanczosGrade A b`. -/
theorem minaresX_isMinOn_norm_A_residual_of_mem_range {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) (hcons : b ∈ LinearMap.range A.toEuclideanLin)
    {k : ℕ} (hk : k ≤ lanczosGrade A b) :
    minaresX A b k ∈ Module.End.krylovSubspace A.toEuclideanLin b k ∧
      ∀ y ∈ Module.End.krylovSubspace A.toEuclideanLin b k,
        ‖A.toEuclideanLin (b - A.toEuclideanLin (minaresX A b k))‖ ≤
          ‖A.toEuclideanLin (b - A.toEuclideanLin y)‖ :=
  (eq_minaresX_iff_krylov_min_of_mem_range hA hb hcons hk (minaresX A b k)).mp rfl

/-- Monotonicity of $\|A r_k\|$ across iterations below the Lanczos grade:
`‖A r_{k₂}‖ ≤ ‖A r_{k₁}‖` for `k₁ ≤ k₂ < lanczosGrade A b`. -/
theorem norm_A_minaresR_anti_of_lt_grade {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂)
    (hk₂ : k₂ < lanczosGrade A b) :
    ‖A.toEuclideanLin (minaresR A b k₂)‖ ≤ ‖A.toEuclideanLin (minaresR A b k₁)‖ := by
  rw [minaresR_def, minaresR_def]
  exact (minaresX_isMinOn_norm_A_residual hA hb hk₂).2 (minaresX A b k₁)
    (Module.End.krylovSubspace_mono A.toEuclideanLin b hk₁₂
      (minaresX_mem_krylovSubspace hA hb (hk₁₂.trans_lt hk₂)))

/-- Monotonicity of $\|A r_k\|$ up to and including `lanczosGrade A b` when `b ∈ range(A)`. -/
theorem norm_A_minaresR_anti_of_mem_range {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) (hcons : b ∈ LinearMap.range A.toEuclideanLin)
    {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ lanczosGrade A b) :
    ‖A.toEuclideanLin (minaresR A b k₂)‖ ≤ ‖A.toEuclideanLin (minaresR A b k₁)‖ := by
  rw [minaresR_def, minaresR_def]
  exact (minaresX_isMinOn_norm_A_residual_of_mem_range hA hb hcons hk₂).2 (minaresX A b k₁)
    (Module.End.krylovSubspace_mono A.toEuclideanLin b hk₁₂
      (minaresX_mem_krylovSubspace_of_mem_range hA hb hcons (hk₁₂.trans hk₂)))

/-- Initial $A$-residual norm identity `‖A r_0‖ = √(ζ̿_1^2 + ζ̄_2^2)`. -/
theorem norm_A_minaresR_zero {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    ‖A.toEuclideanLin (minaresR A b 0)‖ =
      Real.sqrt (qrNZetaBarBar A b 0 ^ 2 + qrNZetaBar A b 1 ^ 2) := by
  rw [minaresR_zero]; exact norm_toEuclideanLin_b_eq_sqrt_zeta hA hb

/-- Closed-form $\|A r_k\|$ identity directly on `minaresR` for `k + 2 ≤ lanczosGrade A b`. -/
theorem norm_A_minaresR_eq_sqrt {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k + 2 ≤ lanczosGrade A b) :
    ‖A.toEuclideanLin (minaresR A b k)‖ =
      Real.sqrt (qrNZetaBarBar A b k ^ 2 + qrNZetaBar A b (k + 1) ^ 2) := by
  rw [minaresR_def, minaresX_eq_sub1 hA hb hk]
  exact norm_A_residual_sub1_eq hA hb hk

/-- Penultimate $\|A r_{\ell-1}\|$ identity directly on `minaresR` when
`m + 1 = lanczosGrade A b`. -/
theorem norm_A_minaresR_pred_grade_eq_abs {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {m : ℕ} (hm : m + 1 = lanczosGrade A b) :
    ‖A.toEuclideanLin (minaresR A b m)‖ = |qrNZeta A b m| := by
  rw [minaresR_def, minaresX_eq_sub2 hA hb hm]
  exact norm_A_residual_sub2_eq hA hb hm

end KrylovOptimality

/-! ### 4. Final-Iterate Consistency and Inconsistency Theorems -/

section FinalIterates

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- When `b ∈ range(A)`, the terminal MinAres iterate `x_ℓ` equals `A⁺ b`. -/
theorem minaresX_grade_eq_pinv_of_mem_range {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) (hcons : b ∈ LinearMap.range A.toEuclideanLin) :
    minaresX A b (lanczosGrade A b) = A.pinv.toEuclideanLin b := by
  rw [minaresX_grade_eq_sub3_of_mem_range hA hb hcons, lanczosBasis_minaresSub3Y_eq_pinv hA hb]

/-- When `b ∈ range(A)`, `A x_ℓ = b`. -/
theorem toEuclideanLin_minaresX_grade_of_mem_range {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) (hcons : b ∈ LinearMap.range A.toEuclideanLin) :
    A.toEuclideanLin (minaresX A b (lanczosGrade A b)) = b := by
  rw [minaresX_grade_eq_sub3_of_mem_range hA hb hcons]
  exact toEuclideanLin_lanczosBasis_minaresSub3Y_of_mem_range hA hb hcons

/-- When `b ∈ range(A)`, `x_ℓ` also solves the normal equations `(A ^ 2) x_ℓ = A b`. -/
theorem sq_toEuclideanLin_minaresX_grade_of_mem_range {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) (hcons : b ∈ LinearMap.range A.toEuclideanLin) :
    (A ^ 2).toEuclideanLin (minaresX A b (lanczosGrade A b)) = A.toEuclideanLin b := by
  rw [toEuclideanLin_pow_two_apply, toEuclideanLin_minaresX_grade_of_mem_range hA hb hcons]

/-- When `b ∈ range(A)`, the terminal residual `r_ℓ = b - A x_ℓ` vanishes. -/
theorem minaresR_grade_eq_zero_of_mem_range {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) (hcons : b ∈ LinearMap.range A.toEuclideanLin) :
    minaresR A b (lanczosGrade A b) = 0 := by
  rw [minaresR_def, toEuclideanLin_minaresX_grade_of_mem_range hA hb hcons, sub_self]

/-- Consistent minimum-length optimality for the final MinAres iterate: if `b ∈ range(A)`, then
`x_ℓ` satisfies `A x_ℓ = b` (`r_ℓ = 0`) and is the unique minimum-norm solution of `A x = b`. -/
theorem minaresX_grade_isMinNormSol {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) (hcons : b ∈ LinearMap.range A.toEuclideanLin) :
    A.toEuclideanLin (minaresX A b (lanczosGrade A b)) = b ∧
      minaresR A b (lanczosGrade A b) = 0 ∧
      (∀ x : EuclideanSpace ℝ I, A.toEuclideanLin x = b →
        ‖minaresX A b (lanczosGrade A b)‖ ≤ ‖x‖) ∧
      (∀ x : EuclideanSpace ℝ I, A.toEuclideanLin x = b →
        (‖x‖ = ‖minaresX A b (lanczosGrade A b)‖ ↔ x = minaresX A b (lanczosGrade A b))) := by
  refine ⟨toEuclideanLin_minaresX_grade_of_mem_range hA hb hcons,
    minaresR_grade_eq_zero_of_mem_range hA hb hcons, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [minaresX_grade_eq_pinv_of_mem_range hA hb hcons]
    exact norm_pinv_toEuclideanLin_le (isLeastSquaresSol_of_toEuclideanLin_eq hx)
  · rw [minaresX_grade_eq_pinv_of_mem_range hA hb hcons]
    exact norm_eq_norm_pinv_iff_eq (isLeastSquaresSol_of_toEuclideanLin_eq hx)

/-- Cast-free penultimate termination theorem for inconsistent systems: when `b ∉ range(A)` and
`m + 1 = lanczosGrade A b`, both `qrNZeta A b m = 0` and `A.toEuclideanLin (minaresR A b m) = 0`. -/
theorem qrNZeta_eq_zero_and_A_minaresR_eq_zero_of_not_mem_range {A : Matrix I I ℝ}
    (hA : A.IsSymm) {b : EuclideanSpace ℝ I} (hb : b ≠ 0)
    (hincons : b ∉ LinearMap.range A.toEuclideanLin) {m : ℕ}
    (hm : m + 1 = lanczosGrade A b) :
    qrNZeta A b m = 0 ∧ A.toEuclideanLin (minaresR A b m) = 0 := by
  have hm_eq : m = lanczosGrade A b - 1 := by omega
  have hzeta : qrNZeta A b m = 0 := by
    rw [hm_eq]; exact qrNZeta_pred_grade_eq_zero_of_not_mem_range hA hb hincons
  refine ⟨hzeta, ?_⟩
  have hnorm := norm_A_minaresR_pred_grade_eq_abs hA hb hm
  rw [hzeta, abs_zero] at hnorm
  exact norm_eq_zero.mp hnorm

/-- Inconsistent penultimate normal-equation solvability: when `b ∉ range(A)` and
`m + 1 = lanczosGrade A b`, `minaresX A b m` solves `(A ^ 2) x = A b`. -/
theorem sq_toEuclideanLin_minaresX_pred_grade_of_not_mem_range {A : Matrix I I ℝ}
    (hA : A.IsSymm) {b : EuclideanSpace ℝ I} (hb : b ≠ 0)
    (hincons : b ∉ LinearMap.range A.toEuclideanLin) {m : ℕ}
    (hm : m + 1 = lanczosGrade A b) :
    (A ^ 2).toEuclideanLin (minaresX A b m) = A.toEuclideanLin b := by
  have hAr := (qrNZeta_eq_zero_and_A_minaresR_eq_zero_of_not_mem_range hA hb hincons hm).2
  rw [minaresR_def, map_sub, ← toEuclideanLin_pow_two_apply, sub_eq_zero] at hAr
  exact hAr.symm

/-- Terminal inconsistency theorem indexed at `lanczosGrade A b - 1`: if `b ∉ range(A)`, then
`qrNZeta A b (lanczosGrade A b - 1) = 0` and
`A.toEuclideanLin (minaresR A b (lanczosGrade A b - 1)) = 0`. -/
theorem qrNZeta_grade_eq_zero_and_A_minaresR_pred_grade_eq_zero {A : Matrix I I ℝ}
    (hA : A.IsSymm) {b : EuclideanSpace ℝ I} (hb : b ≠ 0)
    (hincons : b ∉ LinearMap.range A.toEuclideanLin) :
    qrNZeta A b (lanczosGrade A b - 1) = 0 ∧
      A.toEuclideanLin (minaresR A b (lanczosGrade A b - 1)) = 0 :=
  qrNZeta_eq_zero_and_A_minaresR_eq_zero_of_not_mem_range hA hb hincons
    (Nat.sub_add_cancel (lanczosGrade_pos hA hb))

/-- When `b ∉ range(A)`, `minaresX A b (lanczosGrade A b - 1)` solves `(A ^ 2) x = A b` and is a
least-squares minimizer for `(A, b)`. -/
theorem sq_toEuclideanLin_minaresX_grade_sub_one_of_not_mem_range {A : Matrix I I ℝ}
    (hA : A.IsSymm) {b : EuclideanSpace ℝ I} (hb : b ≠ 0)
    (hincons : b ∉ LinearMap.range A.toEuclideanLin) :
    (A ^ 2).toEuclideanLin (minaresX A b (lanczosGrade A b - 1)) = A.toEuclideanLin b ∧
      A.IsLeastSquaresSol b (minaresX A b (lanczosGrade A b - 1)) := by
  have hsq := sq_toEuclideanLin_minaresX_pred_grade_of_not_mem_range hA hb hincons
    (Nat.sub_add_cancel (lanczosGrade_pos hA hb))
  exact ⟨hsq, (sq_toEuclideanLin_eq_iff_isLeastSquaresSol hA b _).mp hsq⟩

end FinalIterates

end Papers.arxiv_2310_01757

end
