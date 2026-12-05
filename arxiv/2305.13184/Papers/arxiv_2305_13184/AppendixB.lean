module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Mezzadri and Henry Taylor, "A matrix model of a non-Hermitian beta-ensemble",
arXiv:2305.13184 (v2, published in Random Matrices: Th. Appl. 14(1), 2450027, 2025;
DOI: 10.1142/S2010326324500278), https://arxiv.org/abs/2305.13184. Original paper copyright (c)
2023-2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2305_13184.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Adjugate Identities and Resultant Proof of the Vandermonde--Eigenvector Relation

Complete formalization of Appendix C (`sec_proof`) of Francesco Mezzadri and Henry Taylor,
*A matrix model of a non-Hermitian $\beta$-ensemble* (`arXiv:2305.13184v2`,
`betaEnsembles_revised.tex`).

We introduce contiguous principal submatrices $\widetilde{T}_{i,j}$ and their characteristic
polynomials $\chi_{i,j}(\mu) = \det(\mu I - \widetilde{T}_{i,j})$ for complex tridiagonal matrices,
prove the rank-one spectral adjugate formula $\mathrm{adj}(\lambda_j I - \widetilde{T}) =
\chi'(\lambda_j) \mathbf{R}_j \mathbf{L}_j^t$, compute all matrix entries of
$\mathrm{adj}(\mu I - \widetilde{T})$ by block-triangular cofactor expansion, derive the general and
boundary spectral eigenvector relations, establish the three-term recurrence and resultant root
products for trailing characteristic polynomials $\chi_k = \chi_{k,1}$, and conclude the
alternative resultant-based proof of $\Delta(\boldsymbol{\lambda})^2 \prod_j r_j = \prod_j b_j^j$.

## Main declarations

- **Contiguous principal submatrices and characteristic polynomials** (lines 967--983):
  - `Papers.«arxiv-2305.13184».intervalSubmat`, `Papers.«arxiv-2305.13184».intervalSubmat_def`,
    `Papers.«arxiv-2305.13184».intervalSubmat_zero`,
    `Papers.«arxiv-2305.13184».intervalCharpoly`, `Papers.«arxiv-2305.13184».intervalCharpoly_def`,
    `Papers.«arxiv-2305.13184».intervalCharpoly_of_le`,
    `Papers.«arxiv-2305.13184».intervalCharpoly_zero_left`,
    `Papers.«arxiv-2305.13184».intervalCharpoly_full`,
    `Papers.«arxiv-2305.13184».intervalCharpoly_monic`,
    `Papers.«arxiv-2305.13184».intervalCharpoly_natDegree`,
    `Papers.«arxiv-2305.13184».intervalCharpoly_transpose`,
    `Papers.«arxiv-2305.13184».eval_intervalCharpoly`,
    `Papers.«arxiv-2305.13184».intervalCharpoly_step_left`.
- **Spectral adjugate identity** (`\label{lem:adjoint}`, lines 993--1031):
  - `Papers.«arxiv-2305.13184».derivative_charpoly_eval_diagonal`,
    `Papers.«arxiv-2305.13184».adjugate_sub_genTridiagMat`.
- **Cofactor expansion of $\mathrm{adj}(\mu I - \widetilde{T})$ and spectral relations**
  (`\label{theorem:spec}`, `\label{devrel}`, `\label{rel_eq}`, lines 1033--1063):
  - `Papers.«arxiv-2305.13184».adjugate_sub_genTridiagMat_apply_of_le`,
    `Papers.«arxiv-2305.13184».adjugate_sub_genTridiagMat_apply_of_ge`,
    `Papers.«arxiv-2305.13184».adjugate_sub_genTridiagMat_apply_diag`,
    `Papers.«arxiv-2305.13184».adjugate_sub_genTridiagMat_apply`,
    `Papers.«arxiv-2305.13184».spec_adjugate_rel`,
    `Papers.«arxiv-2305.13184».spec_adjugate_rel_of_le`,
    `Papers.«arxiv-2305.13184».spec_adjugate_rel_of_ge`,
    `Papers.«arxiv-2305.13184».spec_adjugate_rel_diag`,
    `Papers.«arxiv-2305.13184».spec_adjugate_rel_top_right`,
    `Papers.«arxiv-2305.13184».spec_adjugate_rel_bottom_left`,
    `Papers.«arxiv-2305.13184».spec_adjugate_rel_top_left`,
    `Papers.«arxiv-2305.13184».spec_adjugate_rel_bottom_right`.
- **Trailing characteristic polynomials, resultant root products, and Vandermonde identity**
  (`\label{rec_rel}`, `\label{cp_sma}`, `\label{eq:twoterm}`, `\label{prod_bj}`, `\label{prod_der}`,
  `\label{prod_rj}`, lines 1065--1155):
  - `Papers.«arxiv-2305.13184».trailingSubmat`, `Papers.«arxiv-2305.13184».trailingSubmat_def`,
    `Papers.«arxiv-2305.13184».trailingCharpoly`, `Papers.«arxiv-2305.13184».trailingCharpoly_def`,
    `Papers.«arxiv-2305.13184».trailingCharpoly_eq_intervalCharpoly`,
    `Papers.«arxiv-2305.13184».trailingCharpoly_zero`,
    `Papers.«arxiv-2305.13184».trailingCharpoly_one`,
    `Papers.«arxiv-2305.13184».trailingCharpoly_full`,
    `Papers.«arxiv-2305.13184».trailingCharpoly_monic`,
    `Papers.«arxiv-2305.13184».trailingCharpoly_natDegree`,
    `Papers.«arxiv-2305.13184».trailingCharpoly_rec`,
    `Papers.«arxiv-2305.13184».vecMul_trailingSubmat_eq_smul_iff`,
    `Papers.«arxiv-2305.13184».prod_roots_sub_trailingCharpoly`,
    `Papers.«arxiv-2305.13184».prod_roots_eval_trailingCharpoly_comm`,
    `Papers.«arxiv-2305.13184».prod_roots_eval_trailingCharpoly_step`,
    `Papers.«arxiv-2305.13184».resultant_trailingCharpoly`,
    `Papers.«arxiv-2305.13184».prod_eval_trailingCharpoly`,
    `Papers.«arxiv-2305.13184».prod_derivative_charpoly_tridiagMat`,
    `Papers.«arxiv-2305.13184».first_row_eq_trailingCharpoly_div_deriv`,
    `Papers.«arxiv-2305.13184».prod_first_row_eq_prod_trailingCharpoly_div_deriv`,
    `Papers.«arxiv-2305.13184».vandermonde_sq_eq_prod_b_div_prod_r_alt`,
    `Papers.«arxiv-2305.13184».vandermonde_sq_eq_div_alt`.

## Source correspondence

- `betaEnsembles_revised.tex` (Appendix C):
  - Contiguous principal submatrices $\widetilde{T}_{i,j}$ and $\chi_{i,j}$ ->
    `Papers.«arxiv-2305.13184».intervalSubmat`, `Papers.«arxiv-2305.13184».intervalCharpoly`.
  - Spectral adjugate Lemma C.1 ->
    `Papers.«arxiv-2305.13184».derivative_charpoly_eval_diagonal`,
    `Papers.«arxiv-2305.13184».adjugate_sub_genTridiagMat`.
  - Cofactor expansion Proposition C.2 (Eq. (C.2)) ->
    `Papers.«arxiv-2305.13184».adjugate_sub_genTridiagMat_apply`,
    `Papers.«arxiv-2305.13184».spec_adjugate_rel`.
  - Eq. (C.3) ->
    `Papers.«arxiv-2305.13184».spec_adjugate_rel_top_right`,
    `Papers.«arxiv-2305.13184».spec_adjugate_rel_bottom_left`,
    `Papers.«arxiv-2305.13184».spec_adjugate_rel_top_left`,
    `Papers.«arxiv-2305.13184».spec_adjugate_rel_bottom_right`.
  - Eqs. (C.4) and (C.5) ->
    `Papers.«arxiv-2305.13184».trailingCharpoly`, `Papers.«arxiv-2305.13184».trailingCharpoly_rec`,
    `Papers.«arxiv-2305.13184».vecMul_trailingSubmat_eq_smul_iff`.
  - Eqs. (C.6) and (C.7) ->
    `Papers.«arxiv-2305.13184».prod_roots_sub_trailingCharpoly`,
    `Papers.«arxiv-2305.13184».prod_roots_eval_trailingCharpoly_comm`,
    `Papers.«arxiv-2305.13184».prod_roots_eval_trailingCharpoly_step`,
    `Papers.«arxiv-2305.13184».resultant_trailingCharpoly`,
    `Papers.«arxiv-2305.13184».prod_eval_trailingCharpoly`.
  - Eq. (C.8) ->
    `Papers.«arxiv-2305.13184».prod_derivative_charpoly_tridiagMat`.
  - Eq. (C.9) and alternative proof of Lemma 3.3 ->
    `Papers.«arxiv-2305.13184».first_row_eq_trailingCharpoly_div_deriv`,
    `Papers.«arxiv-2305.13184».prod_first_row_eq_prod_trailingCharpoly_div_deriv`,
    `Papers.«arxiv-2305.13184».vandermonde_sq_eq_prod_b_div_prod_r_alt`,
    `Papers.«arxiv-2305.13184».vandermonde_sq_eq_div_alt`.
-/

@[expose] public section

namespace Papers.arxiv_2305_13184

open Matrix

open scoped Matrix Polynomial

/-! ### Contiguous principal submatrices and characteristic polynomials -/

/-- The `(q - p) × (q - p)` contiguous principal submatrix obtained by keeping 0-indexed rows and
columns in `[p, q)` from an `(m + 1) × (m + 1)` complex matrix `M`. When `q ≤ p`, `q - p = 0` and
the empty matrix has determinant `1`. -/
def intervalSubmat {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (p q : ℕ) (hq : q ≤ m + 1) : Matrix (Fin (q - p)) (Fin (q - p)) ℂ :=
  Matrix.of fun i j ↦ M ⟨p + i.1, by omega⟩ ⟨p + j.1, by omega⟩

/-- Definitional entry formula for `intervalSubmat`. -/
theorem intervalSubmat_def {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (p q : ℕ) (hq : q ≤ m + 1) :
    intervalSubmat M p q hq =
      Matrix.of fun i j ↦ M ⟨p + i.1, by omega⟩ ⟨p + j.1, by omega⟩ := rfl

@[simp]
theorem intervalSubmat_apply {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (p q : ℕ) (hq : q ≤ m + 1) (i j : Fin (q - p)) :
    intervalSubmat M p q hq i j = M ⟨p + i.1, by omega⟩ ⟨p + j.1, by omega⟩ := rfl

@[simp]
theorem intervalSubmat_transpose {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (p q : ℕ) (hq : q ≤ m + 1) :
    (intervalSubmat M p q hq)ᵀ = intervalSubmat Mᵀ p q hq := by
  ext i j
  rfl

/-- Keeping rows and columns in `[0, r)` recovers `leadingPrincipalSubmat`. -/
@[simp]
theorem intervalSubmat_zero {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (r : ℕ) (hr : r ≤ m + 1) :
    intervalSubmat M 0 r hr = leadingPrincipalSubmat M r hr := by
  ext i j
  rw [intervalSubmat_apply, leadingPrincipalSubmat_apply]
  congr 1 <;> exact Fin.ext (Nat.zero_add _)

/-- Characteristic polynomial $\det(X I - \widetilde{T}_{[p, q)})$ of the contiguous principal
submatrix on rows and columns `[p, q)` of `genTridiagMat a b c`. -/
noncomputable def intervalCharpoly {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    (p q : ℕ) (hq : q ≤ m + 1) : Polynomial ℂ :=
  (intervalSubmat (genTridiagMat a b c) p q hq).charpoly

/-- Definitional expression for `intervalCharpoly`. -/
theorem intervalCharpoly_def {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    (p q : ℕ) (hq : q ≤ m + 1) :
    intervalCharpoly a b c p q hq = (intervalSubmat (genTridiagMat a b c) p q hq).charpoly := rfl

/-- When `q ≤ p`, the contiguous interval `[p, q)` is empty and `intervalCharpoly` equals `1`. -/
theorem intervalCharpoly_of_le {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    {p q : ℕ} (hq : q ≤ m + 1) (hpq : q ≤ p) :
    intervalCharpoly a b c p q hq = 1 := by
  rw [intervalCharpoly_def]
  have hempty : IsEmpty (Fin (q - p)) := ⟨fun i ↦ by have := i.2; omega⟩
  exact Matrix.charpoly_isEmpty

@[simp]
theorem intervalCharpoly_self {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    (p : ℕ) (hp : p ≤ m + 1) :
    intervalCharpoly a b c p p hp = 1 :=
  intervalCharpoly_of_le a b c hp le_rfl

/-- On `[0, r)`, `intervalCharpoly` agrees with `leadingCharpoly`. -/
@[simp]
theorem intervalCharpoly_zero_left {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    (r : ℕ) (hr : r ≤ m + 1) :
    intervalCharpoly a b c 0 r hr = leadingCharpoly a b c r hr := by
  rw [intervalCharpoly_def, intervalSubmat_zero, leadingCharpoly_def]

/-- On the full range `[0, m + 1)`, `intervalCharpoly` is `(genTridiagMat a b c).charpoly`. -/
theorem intervalCharpoly_full {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ) :
    intervalCharpoly a b c 0 (m + 1) le_rfl = (genTridiagMat a b c).charpoly := by
  rw [intervalCharpoly_zero_left, leadingCharpoly_full]

/-- Every `intervalCharpoly` is monic. -/
theorem intervalCharpoly_monic {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    (p q : ℕ) (hq : q ≤ m + 1) :
    (intervalCharpoly a b c p q hq).Monic :=
  Matrix.charpoly_monic _

@[simp]
theorem intervalCharpoly_natDegree {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    (p q : ℕ) (hq : q ≤ m + 1) :
    (intervalCharpoly a b c p q hq).natDegree = q - p := by
  rw [intervalCharpoly_def, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- Swapping the subdiagonal and superdiagonal vectors preserves `intervalCharpoly`. -/
theorem intervalCharpoly_transpose {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    (p q : ℕ) (hq : q ≤ m + 1) :
    intervalCharpoly a c b p q hq = intervalCharpoly a b c p q hq := by
  rw [intervalCharpoly_def, intervalCharpoly_def, ← genTridiagMat_transpose,
    ← intervalSubmat_transpose, Matrix.charpoly_transpose]

/-- Evaluating `intervalCharpoly` at `μ` computes $\det(\mu I - \widetilde{T}_{[p, q)})$. -/
theorem eval_intervalCharpoly {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    (p q : ℕ) (hq : q ≤ m + 1) (μ : ℂ) :
    (intervalCharpoly a b c p q hq).eval μ =
      (μ • (1 : Matrix (Fin (q - p)) (Fin (q - p)) ℂ) -
        intervalSubmat (genTridiagMat a b c) p q hq).det := by
  rw [intervalCharpoly_def, Matrix.eval_charpoly]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Three-term Laplace recurrence expanding `intervalCharpoly a b c p q hq` along its top row when
`p + 2 ≤ q`. -/
theorem intervalCharpoly_step_left {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    {p q : ℕ} (hpq : p + 2 ≤ q) (hq : q ≤ m + 1) :
    intervalCharpoly a b c p q hq =
      (Polynomial.X - Polynomial.C (a ⟨m - p, by omega⟩)) *
        intervalCharpoly a b c (p + 1) q hq -
      Polynomial.C (b ⟨m - 1 - p, by omega⟩ * c ⟨m - 1 - p, by omega⟩) *
        intervalCharpoly a b c (p + 2) q hq := by
  set d := q - (p + 2)
  let e₀ : Fin (d + 2) ≃ Fin (q - p) := finCongr (by omega)
  let e₁ : Fin (d + 1) ≃ Fin (q - (p + 1)) := finCongr (by omega)
  let e₂ : Fin d ≃ Fin (q - (p + 2)) := finCongr (by omega)
  let C₀ := (intervalSubmat (genTridiagMat a b c) p q hq).charmatrix.submatrix e₀ e₀
  have hdet₀ : intervalCharpoly a b c p q hq = C₀.det := by
    rw [intervalCharpoly_def, Matrix.charpoly, ← Matrix.det_submatrix_equiv_self e₀]
  rw [hdet₀, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail :
      (∑ k : Fin d, (-1 : ℂ[X]) ^ (k.succ.succ : ℕ) * C₀ 0 k.succ.succ *
        (C₀.submatrix Fin.succ k.succ.succ.succAbove).det) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have h0k : C₀ 0 k.succ.succ = 0 := by
      have hne : e₀ 0 ≠ e₀ k.succ.succ := e₀.injective.ne (Fin.succ_ne_zero _).symm
      change (intervalSubmat (genTridiagMat a b c) p q hq).charmatrix (e₀ 0) (e₀ k.succ.succ) = 0
      rw [Matrix.charmatrix_apply_ne _ _ _ hne, intervalSubmat_apply]
      have he00 : (e₀ 0).1 = 0 := by simp [e₀]
      have he0k : (e₀ k.succ.succ).1 = k.1 + 1 + 1 := by simp [e₀]
      have h1 : (⟨p + (e₀ 0).1, by omega⟩ : Fin (m + 1)) ≠
          ⟨p + (e₀ k.succ.succ).1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have h2 : (⟨p + (e₀ 0).1, by omega⟩ : Fin (m + 1)).1 + 1 ≠
          (⟨p + (e₀ k.succ.succ).1, by omega⟩ : Fin (m + 1)).1 := by dsimp; omega
      have h3 : (⟨p + (e₀ k.succ.succ).1, by omega⟩ : Fin (m + 1)).1 + 1 ≠
          (⟨p + (e₀ 0).1, by omega⟩ : Fin (m + 1)).1 := by dsimp; omega
      rw [genTridiagMat_apply_eq_zero a b c h1 h2 h3, map_zero, neg_zero]
    rw [h0k, mul_zero, zero_mul]
  rw [htail, add_zero]
  have hc00 : C₀ 0 0 = Polynomial.X - Polynomial.C (a ⟨m - p, by omega⟩) := by
    change (intervalSubmat (genTridiagMat a b c) p q hq).charmatrix (e₀ 0) (e₀ 0) = _
    rw [Matrix.charmatrix_apply_eq, intervalSubmat_apply, genTridiagMat_diag]
    have he00 : (e₀ 0).1 = 0 := by simp [e₀]
    congr 2
    exact congrArg a (Fin.ext (by simp [Fin.val_rev, he00]))
  have hsub0 : (C₀.submatrix Fin.succ (Fin.succAbove 0)).det =
      intervalCharpoly a b c (p + 1) q hq := by
    rw [intervalCharpoly_def, Matrix.charpoly,
      ← Matrix.det_submatrix_equiv_self e₁
        (intervalSubmat (genTridiagMat a b c) (p + 1) q hq).charmatrix]
    congr 1
    refine Matrix.ext fun i j ↦ ?_
    change (intervalSubmat (genTridiagMat a b c) p q hq).charmatrix
        (e₀ i.succ) (e₀ (Fin.succAbove 0 j)) =
      (intervalSubmat (genTridiagMat a b c) (p + 1) q hq).charmatrix (e₁ i) (e₁ j)
    rw [Fin.succAbove_zero]
    have hei : (e₀ i.succ).1 = i.1 + 1 := by simp [e₀]
    have hej : (e₀ j.succ).1 = j.1 + 1 := by simp [e₀]
    have he₁i : (e₁ i).1 = i.1 := by simp [e₁]
    have he₁j : (e₁ j).1 = j.1 := by simp [e₁]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
        intervalSubmat_apply, intervalSubmat_apply]
      congr 2
      exact congrArg (fun r ↦ genTridiagMat a b c r r) (Fin.ext (by dsimp; omega))
    · have hne₀ : e₀ i.succ ≠ e₀ j.succ :=
        e₀.injective.ne (Fin.succ_injective _ |>.ne hij)
      have hne₁ : e₁ i ≠ e₁ j := e₁.injective.ne hij
      rw [Matrix.charmatrix_apply_ne _ _ _ hne₀, Matrix.charmatrix_apply_ne _ _ _ hne₁,
        intervalSubmat_apply, intervalSubmat_apply]
      congr 2
      exact congrArg₂ (genTridiagMat a b c) (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  have hc01 : C₀ 0 (Fin.succ 0) = -Polynomial.C (c ⟨m - 1 - p, by omega⟩) := by
    have hne : e₀ 0 ≠ e₀ (Fin.succ 0) := e₀.injective.ne (Fin.succ_ne_zero _).symm
    change (intervalSubmat (genTridiagMat a b c) p q hq).charmatrix (e₀ 0) (e₀ (Fin.succ 0)) = _
    rw [Matrix.charmatrix_apply_ne _ _ _ hne, intervalSubmat_apply]
    have he00 : (e₀ 0).1 = 0 := by simp [e₀]
    have he01 : (e₀ (Fin.succ 0)).1 = 1 := by simp [e₀]
    rw [← genTridiagMat_superdiag a b c (show (⟨p, by omega⟩ : Fin (m + 1)).1 + 1 =
      (⟨p + 1, by omega⟩ : Fin (m + 1)).1 from rfl)]
    congr 2
  have hsub1 : (C₀.submatrix Fin.succ (Fin.succ 0).succAbove).det =
      -Polynomial.C (b ⟨m - 1 - p, by omega⟩) * intervalCharpoly a b c (p + 2) q hq := by
    let N₁ := C₀.submatrix Fin.succ (Fin.succ 0).succAbove
    change N₁.det = _
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hsa0 : (Fin.succ (0 : Fin (d + 1))).succAbove 0 = 0 := by simp [Fin.succAbove]
    have hcol_tail :
        (∑ k : Fin d, (-1 : ℂ[X]) ^ (k.succ : ℕ) * N₁ k.succ 0 *
          (N₁.submatrix k.succ.succAbove Fin.succ).det) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk0 : N₁ k.succ 0 = 0 := by
        have hne : e₀ k.succ.succ ≠ e₀ 0 := e₀.injective.ne (Fin.succ_ne_zero _)
        change (intervalSubmat (genTridiagMat a b c) p q hq).charmatrix
          (e₀ k.succ.succ) (e₀ ((Fin.succ 0).succAbove 0)) = 0
        rw [hsa0, Matrix.charmatrix_apply_ne _ _ _ hne, intervalSubmat_apply]
        have he00 : (e₀ 0).1 = 0 := by simp [e₀]
        have he0k : (e₀ k.succ.succ).1 = k.1 + 1 + 1 := by simp [e₀]
        have h1 : (⟨p + (e₀ k.succ.succ).1, by omega⟩ : Fin (m + 1)) ≠
            ⟨p + (e₀ 0).1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have h2 : (⟨p + (e₀ k.succ.succ).1, by omega⟩ : Fin (m + 1)).1 + 1 ≠
            (⟨p + (e₀ 0).1, by omega⟩ : Fin (m + 1)).1 := by dsimp; omega
        have h3 : (⟨p + (e₀ 0).1, by omega⟩ : Fin (m + 1)).1 + 1 ≠
            (⟨p + (e₀ k.succ.succ).1, by omega⟩ : Fin (m + 1)).1 := by dsimp; omega
        rw [genTridiagMat_apply_eq_zero a b c h1 h2 h3, map_zero, neg_zero]
      rw [hk0, mul_zero, zero_mul]
    rw [hcol_tail, add_zero]
    have hn00 : N₁ 0 0 = -Polynomial.C (b ⟨m - 1 - p, by omega⟩) := by
      have hne : e₀ (Fin.succ 0) ≠ e₀ 0 := e₀.injective.ne (Fin.succ_ne_zero _)
      change (intervalSubmat (genTridiagMat a b c) p q hq).charmatrix
        (e₀ (Fin.succ 0)) (e₀ ((Fin.succ 0).succAbove 0)) = _
      rw [hsa0, Matrix.charmatrix_apply_ne _ _ _ hne, intervalSubmat_apply]
      have he00 : (e₀ 0).1 = 0 := by simp [e₀]
      have he01 : (e₀ (Fin.succ 0)).1 = 1 := by simp [e₀]
      rw [← genTridiagMat_subdiag a b c (show (⟨p, by omega⟩ : Fin (m + 1)).1 + 1 =
        (⟨p + 1, by omega⟩ : Fin (m + 1)).1 from rfl)]
      congr 2
    have hn_det : (N₁.submatrix (Fin.succAbove 0) Fin.succ).det =
        intervalCharpoly a b c (p + 2) q hq := by
      rw [intervalCharpoly_def, Matrix.charpoly,
        ← Matrix.det_submatrix_equiv_self e₂
          (intervalSubmat (genTridiagMat a b c) (p + 2) q hq).charmatrix]
      congr 1
      refine Matrix.ext fun i j ↦ ?_
      have hsa : ∀ u : Fin d, (Fin.succ (0 : Fin (d + 1))).succAbove u.succ = u.succ.succ := by
        intro u
        simp [Fin.succAbove]
      change (intervalSubmat (genTridiagMat a b c) p q hq).charmatrix
          (e₀ ((Fin.succAbove 0 i).succ)) (e₀ ((Fin.succ 0).succAbove j.succ)) =
        (intervalSubmat (genTridiagMat a b c) (p + 2) q hq).charmatrix (e₂ i) (e₂ j)
      rw [Fin.succAbove_zero, hsa]
      have hei : (e₀ i.succ.succ).1 = i.1 + 1 + 1 := by simp [e₀]
      have hej : (e₀ j.succ.succ).1 = j.1 + 1 + 1 := by simp [e₀]
      have he₂i : (e₂ i).1 = i.1 := by simp [e₂]
      have he₂j : (e₂ j).1 = j.1 := by simp [e₂]
      by_cases hij : i = j
      · subst hij
        rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
          intervalSubmat_apply, intervalSubmat_apply]
        congr 2
        exact congrArg (fun r ↦ genTridiagMat a b c r r) (Fin.ext (by dsimp; omega))
      · have hne₀ : e₀ i.succ.succ ≠ e₀ j.succ.succ :=
          e₀.injective.ne (Fin.succ_injective _ |>.ne (Fin.succ_injective _ |>.ne hij))
        have hne₂ : e₂ i ≠ e₂ j := e₂.injective.ne hij
        rw [Matrix.charmatrix_apply_ne _ _ _ hne₀, Matrix.charmatrix_apply_ne _ _ _ hne₂,
          intervalSubmat_apply, intervalSubmat_apply]
        congr 2
        exact congrArg₂ (genTridiagMat a b c)
          (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    rw [Fin.val_zero, pow_zero, one_mul, hn00, hn_det]
  rw [Fin.val_zero, pow_zero, one_mul, hc00, hsub0, Fin.val_succ, Fin.val_zero, zero_add, pow_one,
    hc01, hsub1, map_mul]
  ring

/-! ### Spectral adjugate identity (`\label{lem:adjoint}`) -/

private lemma charpoly_eq_prod_of_conj_diagonal {n : ℕ}
    {M R : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℂ}
    (hM : M = R * Matrix.diagonal lam * R⁻¹) (hR : IsUnit R.det) :
    M.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i)) := by
  have hmul : M * R = R * Matrix.diagonal lam := by
    rw [hM, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR, Matrix.mul_one]
  rw [Matrix.charpoly_eq_of_mul_eq_mul hR.ne_zero hmul, Matrix.charpoly_diagonal]

private lemma derivative_prod_X_sub_C_eval {n : ℕ} (lam : Fin n → ℂ) (j : Fin n) :
    (Polynomial.derivative (∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i)))).eval (lam j) =
      ∏ i ∈ Finset.univ.erase j, (lam j - lam i) := by
  rw [Polynomial.derivative_prod_finset,
    show Polynomial.eval (lam j) = ⇑(Polynomial.evalRingHom (lam j)) from rfl, map_sum]
  rw [Finset.sum_eq_single j]
  · change Polynomial.eval (lam j) _ = _
    simp [Polynomial.eval_prod]
  · intro k _ hkj
    change Polynomial.eval (lam j) _ = 0
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩) (by simp),
      zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ j))

/-- For a diagonalizable complex tridiagonal matrix
`genTridiagMat a b c = R * Matrix.diagonal lam * R⁻¹`, evaluating the derivative of its
characteristic polynomial at `lam j` yields `∏ i ≠ j, (lam j - lam i)`. -/
theorem derivative_charpoly_eval_diagonal {m : ℕ} {a : Fin (m + 1) → ℂ} {b c : Fin m → ℂ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hT : genTridiagMat a b c = R * Matrix.diagonal lam * R⁻¹) (hR : IsUnit R.det)
    (j : Fin (m + 1)) :
    (Polynomial.derivative (genTridiagMat a b c).charpoly).eval (lam j) =
      ∏ i ∈ Finset.univ.erase j, (lam j - lam i) := by
  rw [charpoly_eq_prod_of_conj_diagonal hT hR, derivative_prod_X_sub_C_eval]

private lemma adjugate_conj_nonsing_inv {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (D : Matrix (Fin n) (Fin n) ℂ) (hR : IsUnit R.det) :
    (R * D * R⁻¹).adjugate = R * D.adjugate * R⁻¹ := by
  have hadjR : R.adjugate = R.det • R⁻¹ := by
    calc
      R.adjugate = (R⁻¹ * R) * R.adjugate := by rw [Matrix.nonsing_inv_mul _ hR, Matrix.one_mul]
      _ = R⁻¹ * (R * R.adjugate) := by rw [Matrix.mul_assoc]
      _ = R⁻¹ * (R.det • 1) := by rw [Matrix.mul_adjugate]
      _ = R.det • R⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hadjRinv : (R⁻¹).adjugate = (R⁻¹).det • R := by
    calc
      (R⁻¹).adjugate = (R * R⁻¹) * (R⁻¹).adjugate := by
        rw [Matrix.mul_nonsing_inv _ hR, Matrix.one_mul]
      _ = R * (R⁻¹ * (R⁻¹).adjugate) := by rw [Matrix.mul_assoc]
      _ = R * ((R⁻¹).det • 1) := by rw [Matrix.mul_adjugate]
      _ = (R⁻¹).det • R := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hdet : R.det * (R⁻¹).det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ hR, Matrix.det_one]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hadjR, hadjRinv]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hdet, one_smul, Matrix.mul_assoc]

/-- Rank-one spectral adjugate formula for a diagonalizable complex tridiagonal matrix
`T̃ = genTridiagMat a b c = R * Matrix.diagonal lam * R⁻¹`:
`adj(lam j • 1 - T̃) = χ'(lam j) • (R_j L_j^t)`. -/
theorem adjugate_sub_genTridiagMat {m : ℕ} {a : Fin (m + 1) → ℂ} {b c : Fin m → ℂ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hT : genTridiagMat a b c = R * Matrix.diagonal lam * R⁻¹) (hR : IsUnit R.det)
    (j : Fin (m + 1)) :
    (lam j • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) - genTridiagMat a b c).adjugate =
      (Polynomial.derivative (genTridiagMat a b c).charpoly).eval (lam j) •
        Matrix.of (fun r s ↦ R r j * R⁻¹ j s) := by
  have hsub : lam j • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) - genTridiagMat a b c =
      R * Matrix.diagonal (fun k ↦ lam j - lam k) * R⁻¹ := by
    have hdiag : Matrix.diagonal (fun k : Fin (m + 1) ↦ lam j - lam k) =
        lam j • 1 - Matrix.diagonal lam := by
      ext u v
      by_cases huv : u = v <;> simp [huv]
    rw [hT, hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_nonsing_inv _ hR]
  rw [hsub, adjugate_conj_nonsing_inv _ hR, Matrix.adjugate_diagonal,
    derivative_charpoly_eval_diagonal hT hR j]
  ext r s
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_diagonal]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    ring
  · intro k _ hkj
    rw [Matrix.mul_diagonal]
    have hprod_zero : (∏ i ∈ Finset.univ.erase k, (lam j - lam i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩) (by simp)
    rw [hprod_zero, mul_zero, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ j))

/-! ### Cofactor expansion of `adj(μ I - T̃)` and spectral relations (`\label{theorem:spec}`) -/

private lemma sub_genTridiagMat_apply_eq_zero_of_lt {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    (μ : ℂ) {i j : Fin (m + 1)} (hij : i.1 + 1 < j.1) :
    (μ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) - genTridiagMat a b c) i j = 0 := by
  have h1 : i ≠ j := fun h ↦ by subst h; omega
  have h2 : i.1 + 1 ≠ j.1 := by omega
  have h3 : j.1 + 1 ≠ i.1 := by omega
  simp [h1, genTridiagMat_apply_eq_zero a b c h1 h2 h3]

private lemma sub_genTridiagMat_superdiag {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    (μ : ℂ) {i j : Fin (m + 1)} (hij : i.1 + 1 = j.1) :
    (μ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) - genTridiagMat a b c) i j =
      -c ⟨m - 1 - i.1, by omega⟩ := by
  have hne : i ≠ j := fun h ↦ by subst h; omega
  simp [hne, genTridiagMat_superdiag a b c hij]

private lemma val_succAbove {m : ℕ} (p : Fin (m + 1)) (k : Fin m) :
    (p.succAbove k).1 = if k.1 < p.1 then k.1 else k.1 + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> rfl

/-- Upper-triangular (`r ≤ s`) cofactor formula for the `(r, s)` entry of
`adj(μ • 1 - genTridiagMat a b c)`. -/
theorem adjugate_sub_genTridiagMat_apply_of_le {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    (μ : ℂ) {r s : Fin (m + 1)} (hrs : r ≤ s) :
    (μ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) - genTridiagMat a b c).adjugate r s =
      (intervalCharpoly a b c (s.1 + 1) (m + 1) le_rfl).eval μ *
        (∏ t : Fin (s.1 - r.1), c ⟨m - 1 - (r.1 + t.1), by omega⟩) *
        (intervalCharpoly a b c 0 r.1 (by omega)).eval μ := by
  have hrs_val : r.1 ≤ s.1 := hrs
  set A := μ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) - genTridiagMat a b c
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  set B : Matrix (Fin m) (Fin m) ℂ := A.submatrix s.succAbove r.succAbove
  let e₁ : Fin r.1 ⊕ Fin (m - r.1) ≃ Fin m := finSumFinEquiv.trans (finCongr (by omega))
  have he₁_inl : ∀ i : Fin r.1, (e₁ (Sum.inl i)).1 = i.1 := fun i ↦ by
    simp [e₁]
  have he₁_inr : ∀ j : Fin (m - r.1), (e₁ (Sum.inr j)).1 = r.1 + j.1 := fun j ↦ by
    simp [e₁]
  let M₁ : Matrix (Fin r.1) (Fin r.1) ℂ :=
    μ • 1 - intervalSubmat (genTridiagMat a b c) 0 r.1 (by omega)
  let B₂ : Matrix (Fin (m - r.1)) (Fin (m - r.1)) ℂ :=
    Matrix.of fun u v ↦ B (e₁ (Sum.inr u)) (e₁ (Sum.inr v))
  have hB_block : B.submatrix e₁ e₁ =
      Matrix.fromBlocks M₁ 0
        (Matrix.of fun u v ↦ B (e₁ (Sum.inr u)) (e₁ (Sum.inl v))) B₂ := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, B]
        have hrow : s.succAbove (e₁ (Sum.inl i)) =
            ⟨0 + i.1, by have := i.2; have := r.2; omega⟩ := by
          apply Fin.ext; rw [val_succAbove, he₁_inl]; dsimp; split_ifs <;> omega
        have hcol : r.succAbove (e₁ (Sum.inl j)) =
            ⟨0 + j.1, by have := j.2; have := r.2; omega⟩ := by
          apply Fin.ext; rw [val_succAbove, he₁_inl]; dsimp; split_ifs <;> omega
        rw [hrow, hcol]
        simp only [A, M₁, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          leadingPrincipalSubmat_apply, smul_eq_mul, intervalSubmat_zero]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          congr 1
          exact congrArg₂ (genTridiagMat a b c) (Fin.ext (by simp)) (Fin.ext (by simp))
        · have hne : (⟨0 + i.1, by have := i.2; have := r.2; omega⟩ : Fin (m + 1)) ≠
              ⟨0 + j.1, by have := j.2; have := r.2; omega⟩ := by
            intro h; exact hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          simp only [hij, hne, ↓reduceIte]
          congr 1
          exact congrArg₂ (genTridiagMat a b c) (Fin.ext (by simp)) (Fin.ext (by simp))
      | inr j =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, B]
        apply sub_genTridiagMat_apply_eq_zero_of_lt
        rw [val_succAbove, val_succAbove, he₁_inl, he₁_inr]
        split_ifs <;> omega
    | inr i =>
      cases y with
      | inl j => rfl
      | inr j => rfl
  have hB_det : B.det = (intervalCharpoly a b c 0 r.1 (by omega)).eval μ * B₂.det := by
    rw [← Matrix.det_submatrix_equiv_self e₁ B, hB_block, Matrix.det_fromBlocks_zero₁₂,
      eval_intervalCharpoly]
  let e₂ : Fin (s.1 - r.1) ⊕ Fin ((m + 1) - (s.1 + 1)) ≃ Fin (m - r.1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  have he₂_inl : ∀ i : Fin (s.1 - r.1), (e₂ (Sum.inl i)).1 = i.1 := fun i ↦ by
    simp [e₂]
  have he₂_inr : ∀ j : Fin ((m + 1) - (s.1 + 1)), (e₂ (Sum.inr j)).1 = s.1 - r.1 + j.1 := fun j ↦ by
    simp [e₂]
  let M₂ : Matrix (Fin (s.1 - r.1)) (Fin (s.1 - r.1)) ℂ :=
    Matrix.of fun i j ↦ B₂ (e₂ (Sum.inl i)) (e₂ (Sum.inl j))
  let M₃ : Matrix (Fin ((m + 1) - (s.1 + 1))) (Fin ((m + 1) - (s.1 + 1))) ℂ :=
    μ • 1 - intervalSubmat (genTridiagMat a b c) (s.1 + 1) (m + 1) le_rfl
  have hB₂_block : B₂.submatrix e₂ e₂ =
      Matrix.fromBlocks M₂ 0
        (Matrix.of fun u v ↦ B₂ (e₂ (Sum.inr u)) (e₂ (Sum.inl v))) M₃ := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j => rfl
      | inr j =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, B₂, B,
          Matrix.of_apply]
        apply sub_genTridiagMat_apply_eq_zero_of_lt
        rw [val_succAbove, val_succAbove, he₁_inr, he₁_inr, he₂_inl, he₂_inr]
        split_ifs <;> omega
    | inr i =>
      cases y with
      | inl j => rfl
      | inr j =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, B₂, B, Matrix.of_apply]
        have hrow : s.succAbove (e₁ (Sum.inr (e₂ (Sum.inr i)))) =
            ⟨(s.1 + 1) + i.1, by have := i.2; omega⟩ := by
          apply Fin.ext; rw [val_succAbove, he₁_inr, he₂_inr]; dsimp; split_ifs <;> omega
        have hcol : r.succAbove (e₁ (Sum.inr (e₂ (Sum.inr j)))) =
            ⟨(s.1 + 1) + j.1, by have := j.2; omega⟩ := by
          apply Fin.ext; rw [val_succAbove, he₁_inr, he₂_inr]; dsimp; split_ifs <;> omega
        rw [hrow, hcol]
        simp only [A, M₃, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          intervalSubmat_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]
        · have hne : (⟨(s.1 + 1) + i.1, by have := i.2; omega⟩ : Fin (m + 1)) ≠
              ⟨(s.1 + 1) + j.1, by have := j.2; omega⟩ := by
            intro h; exact hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          simp only [hij, hne, ↓reduceIte]
  have hM₂_low : M₂.IsLowerTriangular := by
    intro i j hij
    have hij' : i.1 < j.1 := hij
    simp only [M₂, B₂, B, Matrix.of_apply, Matrix.submatrix_apply]
    apply sub_genTridiagMat_apply_eq_zero_of_lt
    rw [val_succAbove, val_succAbove, he₁_inr, he₁_inr, he₂_inl, he₂_inl]
    split_ifs <;> omega
  have hM₂_det : M₂.det =
      (-1 : ℂ) ^ (s.1 - r.1) * ∏ t : Fin (s.1 - r.1), c ⟨m - 1 - (r.1 + t.1), by omega⟩ := by
    rw [Matrix.det_of_isLowerTriangular M₂ hM₂_low]
    have hdiag : ∀ i : Fin (s.1 - r.1),
        M₂ i i = (-1 : ℂ) * c ⟨m - 1 - (r.1 + i.1), by omega⟩ := by
      intro i
      simp only [M₂, B₂, B, Matrix.of_apply, Matrix.submatrix_apply]
      have hrow : s.succAbove (e₁ (Sum.inr (e₂ (Sum.inl i)))) =
          ⟨r.1 + i.1, by have := i.2; have := s.2; omega⟩ := by
        apply Fin.ext; rw [val_succAbove, he₁_inr, he₂_inl]; dsimp; split_ifs <;> omega
      have hcol : r.succAbove (e₁ (Sum.inr (e₂ (Sum.inl i)))) =
          ⟨r.1 + i.1 + 1, by have := i.2; have := s.2; omega⟩ := by
        apply Fin.ext; rw [val_succAbove, he₁_inr, he₂_inl]; dsimp; split_ifs <;> omega
      rw [hrow, hcol]
      have hsup : (⟨r.1 + i.1, by have := i.2; have := s.2; omega⟩ : Fin (m + 1)).1 + 1 =
          (⟨r.1 + i.1 + 1, by have := i.2; have := s.2; omega⟩ : Fin (m + 1)).1 := rfl
      dsimp only [A]
      rw [sub_genTridiagMat_superdiag a b c μ hsup]
      ring
    simp_rw [hdiag, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hB₂_det : B₂.det =
      ((-1 : ℂ) ^ (s.1 - r.1) * ∏ t : Fin (s.1 - r.1), c ⟨m - 1 - (r.1 + t.1), by omega⟩) *
        (intervalCharpoly a b c (s.1 + 1) (m + 1) le_rfl).eval μ := by
    rw [← Matrix.det_submatrix_equiv_self e₂ B₂, hB₂_block, Matrix.det_fromBlocks_zero₁₂,
      hM₂_det, eval_intervalCharpoly]
  have hsign : (-1 : ℂ) ^ (s.1 + r.1) * (-1 : ℂ) ^ (s.1 - r.1) = 1 := by
    rw [← pow_add, show s.1 + r.1 + (s.1 - r.1) = 2 * s.1 by omega, pow_mul]
    norm_num
  change (-1 : ℂ) ^ (s.1 + r.1) * B.det = _
  rw [hB_det, hB₂_det]
  calc
    (-1 : ℂ) ^ (s.1 + r.1) *
        ((intervalCharpoly a b c 0 r.1 (by omega)).eval μ *
          (((-1 : ℂ) ^ (s.1 - r.1) *
              ∏ t : Fin (s.1 - r.1), c ⟨m - 1 - (r.1 + t.1), by omega⟩) *
            (intervalCharpoly a b c (s.1 + 1) (m + 1) le_rfl).eval μ))
      = ((-1 : ℂ) ^ (s.1 + r.1) * (-1 : ℂ) ^ (s.1 - r.1)) *
          ((intervalCharpoly a b c (s.1 + 1) (m + 1) le_rfl).eval μ *
            (∏ t : Fin (s.1 - r.1), c ⟨m - 1 - (r.1 + t.1), by omega⟩) *
            (intervalCharpoly a b c 0 r.1 (by omega)).eval μ) := by ring
    _ = (intervalCharpoly a b c (s.1 + 1) (m + 1) le_rfl).eval μ *
          (∏ t : Fin (s.1 - r.1), c ⟨m - 1 - (r.1 + t.1), by omega⟩) *
          (intervalCharpoly a b c 0 r.1 (by omega)).eval μ := by rw [hsign, one_mul]

/-- Lower-triangular (`s ≤ r`) cofactor formula for the `(r, s)` entry of
`adj(μ • 1 - genTridiagMat a b c)`, obtained from the `r ≤ s` case via transposition. -/
theorem adjugate_sub_genTridiagMat_apply_of_ge {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    (μ : ℂ) {r s : Fin (m + 1)} (hsr : s ≤ r) :
    (μ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) - genTridiagMat a b c).adjugate r s =
      (intervalCharpoly a b c (r.1 + 1) (m + 1) le_rfl).eval μ *
        (∏ t : Fin (r.1 - s.1), b ⟨m - 1 - (s.1 + t.1), by omega⟩) *
        (intervalCharpoly a b c 0 s.1 (by omega)).eval μ := by
  have htr :
      (μ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) - genTridiagMat a b c).adjugate r s =
        (μ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) - genTridiagMat a c b).adjugate s r := by
    rw [← Matrix.transpose_apply ((μ • 1 - genTridiagMat a b c).adjugate) s r,
      Matrix.adjugate_transpose, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      genTridiagMat_transpose]
  rw [htr, adjugate_sub_genTridiagMat_apply_of_le a c b μ hsr,
    intervalCharpoly_transpose a b c, intervalCharpoly_transpose a b c]

/-- Diagonal (`r = s`) cofactor formula for the `(r, r)` entry of
`adj(μ • 1 - genTridiagMat a b c)`. -/
theorem adjugate_sub_genTridiagMat_apply_diag {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    (μ : ℂ) (r : Fin (m + 1)) :
    (μ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) - genTridiagMat a b c).adjugate r r =
      (intervalCharpoly a b c (r.1 + 1) (m + 1) le_rfl).eval μ *
        (intervalCharpoly a b c 0 r.1 (by omega)).eval μ := by
  rw [adjugate_sub_genTridiagMat_apply_of_le a b c μ le_rfl]
  have hempty : IsEmpty (Fin (r.1 - r.1)) := ⟨fun t ↦ by have := t.2; omega⟩
  simp

/-- Complete entrywise formula for `adj(μ • 1 - genTridiagMat a b c)` across all `(r, s)`. -/
theorem adjugate_sub_genTridiagMat_apply {m : ℕ} (a : Fin (m + 1) → ℂ) (b c : Fin m → ℂ)
    (μ : ℂ) (r s : Fin (m + 1)) :
    (μ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) - genTridiagMat a b c).adjugate r s =
      if r ≤ s then
        (intervalCharpoly a b c (s.1 + 1) (m + 1) le_rfl).eval μ *
          (∏ t : Fin (s.1 - r.1), c ⟨m - 1 - (r.1 + t.1), by omega⟩) *
          (intervalCharpoly a b c 0 r.1 (by omega)).eval μ
      else
        (intervalCharpoly a b c (r.1 + 1) (m + 1) le_rfl).eval μ *
          (∏ t : Fin (r.1 - s.1), b ⟨m - 1 - (s.1 + t.1), by omega⟩) *
          (intervalCharpoly a b c 0 s.1 (by omega)).eval μ := by
  split_ifs with hrs
  · exact adjugate_sub_genTridiagMat_apply_of_le a b c μ hrs
  · exact adjugate_sub_genTridiagMat_apply_of_ge a b c μ (le_of_not_ge hrs)

/-- Spectral eigenvector-product identity for any diagonalizable complex tridiagonal matrix
`genTridiagMat a b c = R * Matrix.diagonal lam * R⁻¹`, expressing
`χ'(lam j) * R r j * R⁻¹ j s` in terms of contiguous principal characteristic polynomials and
off-diagonal entry products. -/
theorem spec_adjugate_rel {m : ℕ} {a : Fin (m + 1) → ℂ} {b c : Fin m → ℂ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hT : genTridiagMat a b c = R * Matrix.diagonal lam * R⁻¹) (hR : IsUnit R.det)
    (j r s : Fin (m + 1)) :
    (Polynomial.derivative (genTridiagMat a b c).charpoly).eval (lam j) *
        (R r j * R⁻¹ j s) =
      if r ≤ s then
        (intervalCharpoly a b c (s.1 + 1) (m + 1) le_rfl).eval (lam j) *
          (∏ t : Fin (s.1 - r.1), c ⟨m - 1 - (r.1 + t.1), by omega⟩) *
          (intervalCharpoly a b c 0 r.1 (by omega)).eval (lam j)
      else
        (intervalCharpoly a b c (r.1 + 1) (m + 1) le_rfl).eval (lam j) *
          (∏ t : Fin (r.1 - s.1), b ⟨m - 1 - (s.1 + t.1), by omega⟩) *
          (intervalCharpoly a b c 0 s.1 (by omega)).eval (lam j) := by
  have hadj := congrFun (congrFun (adjugate_sub_genTridiagMat hT hR j) r) s
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at hadj
  rw [← hadj, adjugate_sub_genTridiagMat_apply]

/-- Upper-triangular (`r ≤ s`) branch of `spec_adjugate_rel`. -/
theorem spec_adjugate_rel_of_le {m : ℕ} {a : Fin (m + 1) → ℂ} {b c : Fin m → ℂ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hT : genTridiagMat a b c = R * Matrix.diagonal lam * R⁻¹) (hR : IsUnit R.det)
    (j : Fin (m + 1)) {r s : Fin (m + 1)} (hrs : r ≤ s) :
    (Polynomial.derivative (genTridiagMat a b c).charpoly).eval (lam j) *
        (R r j * R⁻¹ j s) =
      (intervalCharpoly a b c (s.1 + 1) (m + 1) le_rfl).eval (lam j) *
        (∏ t : Fin (s.1 - r.1), c ⟨m - 1 - (r.1 + t.1), by omega⟩) *
        (intervalCharpoly a b c 0 r.1 (by omega)).eval (lam j) := by
  rw [spec_adjugate_rel hT hR j r s]
  simp only [hrs, ↓reduceIte]

/-- Lower-triangular (`s ≤ r`) branch of `spec_adjugate_rel`. -/
theorem spec_adjugate_rel_of_ge {m : ℕ} {a : Fin (m + 1) → ℂ} {b c : Fin m → ℂ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hT : genTridiagMat a b c = R * Matrix.diagonal lam * R⁻¹) (hR : IsUnit R.det)
    (j : Fin (m + 1)) {r s : Fin (m + 1)} (hsr : s ≤ r) :
    (Polynomial.derivative (genTridiagMat a b c).charpoly).eval (lam j) *
        (R r j * R⁻¹ j s) =
      (intervalCharpoly a b c (r.1 + 1) (m + 1) le_rfl).eval (lam j) *
        (∏ t : Fin (r.1 - s.1), b ⟨m - 1 - (s.1 + t.1), by omega⟩) *
        (intervalCharpoly a b c 0 s.1 (by omega)).eval (lam j) := by
  have hadj := congrFun (congrFun (adjugate_sub_genTridiagMat hT hR j) r) s
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at hadj
  rw [← hadj, adjugate_sub_genTridiagMat_apply_of_ge a b c (lam j) hsr]

/-- Diagonal (`r = s`) specialization of `spec_adjugate_rel`. -/
theorem spec_adjugate_rel_diag {m : ℕ} {a : Fin (m + 1) → ℂ} {b c : Fin m → ℂ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hT : genTridiagMat a b c = R * Matrix.diagonal lam * R⁻¹) (hR : IsUnit R.det)
    (j r : Fin (m + 1)) :
    (Polynomial.derivative (genTridiagMat a b c).charpoly).eval (lam j) *
        (R r j * R⁻¹ j r) =
      (intervalCharpoly a b c (r.1 + 1) (m + 1) le_rfl).eval (lam j) *
        (intervalCharpoly a b c 0 r.1 (by omega)).eval (lam j) := by
  rw [spec_adjugate_rel_of_le hT hR j le_rfl]
  have hempty : IsEmpty (Fin (r.1 - r.1)) := ⟨fun t ↦ by have := t.2; omega⟩
  simp

private lemma prod_fin_sub_zero_rev_eq_prod {m : ℕ} (f : Fin m → ℂ) :
    (∏ t : Fin (m - 0), f ⟨m - 1 - (0 + t.1), by omega⟩) = ∏ k : Fin m, f k := by
  have hrev : (fun t : Fin m ↦ f ⟨m - 1 - (0 + t.1), by omega⟩) = fun t : Fin m ↦ f t.rev := by
    funext t
    congr 1
    ext
    simp only [Fin.val_rev]
    omega
  change (∏ t : Fin m, f ⟨m - 1 - (0 + t.1), by omega⟩) = _
  rw [hrev]
  exact Equiv.prod_comp Fin.revPerm f

/-- Top-right boundary specialization (`r = 0, s = Fin.last m`) of `spec_adjugate_rel`:
`χ'(lam j) * R 0 j * R⁻¹ j (Fin.last m) = ∏ k : Fin m, c k`. -/
theorem spec_adjugate_rel_top_right {m : ℕ} {a : Fin (m + 1) → ℂ} {b c : Fin m → ℂ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hT : genTridiagMat a b c = R * Matrix.diagonal lam * R⁻¹) (hR : IsUnit R.det)
    (j : Fin (m + 1)) :
    (Polynomial.derivative (genTridiagMat a b c).charpoly).eval (lam j) *
        (R 0 j * R⁻¹ j (Fin.last m)) =
      ∏ k : Fin m, c k := by
  rw [spec_adjugate_rel_of_le hT hR j (Fin.zero_le (Fin.last m))]
  simp only [Fin.val_last, Fin.val_zero, intervalCharpoly_self, Polynomial.eval_one, one_mul,
    mul_one]
  exact prod_fin_sub_zero_rev_eq_prod c

/-- Bottom-left boundary specialization (`r = Fin.last m, s = 0`) of `spec_adjugate_rel`:
`χ'(lam j) * R (Fin.last m) j * R⁻¹ j 0 = ∏ k : Fin m, b k`. -/
theorem spec_adjugate_rel_bottom_left {m : ℕ} {a : Fin (m + 1) → ℂ} {b c : Fin m → ℂ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hT : genTridiagMat a b c = R * Matrix.diagonal lam * R⁻¹) (hR : IsUnit R.det)
    (j : Fin (m + 1)) :
    (Polynomial.derivative (genTridiagMat a b c).charpoly).eval (lam j) *
        (R (Fin.last m) j * R⁻¹ j 0) =
      ∏ k : Fin m, b k := by
  rw [spec_adjugate_rel_of_ge hT hR j (Fin.zero_le (Fin.last m))]
  simp only [Fin.val_last, Fin.val_zero, intervalCharpoly_self, Polynomial.eval_one, one_mul,
    mul_one]
  exact prod_fin_sub_zero_rev_eq_prod b

/-- Top-left boundary specialization (`r = 0, s = 0`) of `spec_adjugate_rel`:
`χ'(lam j) * R 0 j * R⁻¹ j 0 = χ_{n-1, 1}(lam j)`. -/
theorem spec_adjugate_rel_top_left {m : ℕ} {a : Fin (m + 1) → ℂ} {b c : Fin m → ℂ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hT : genTridiagMat a b c = R * Matrix.diagonal lam * R⁻¹) (hR : IsUnit R.det)
    (j : Fin (m + 1)) :
    (Polynomial.derivative (genTridiagMat a b c).charpoly).eval (lam j) *
        (R 0 j * R⁻¹ j 0) =
      (intervalCharpoly a b c 1 (m + 1) le_rfl).eval (lam j) := by
  rw [spec_adjugate_rel_diag hT hR j 0]
  simp

/-- Bottom-right boundary specialization (`r = Fin.last m, s = Fin.last m`) of
`spec_adjugate_rel`: `χ'(lam j) * R (Fin.last m) j * R⁻¹ j (Fin.last m) = χ_{n, 2}(lam j)`. -/
theorem spec_adjugate_rel_bottom_right {m : ℕ} {a : Fin (m + 1) → ℂ} {b c : Fin m → ℂ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hT : genTridiagMat a b c = R * Matrix.diagonal lam * R⁻¹) (hR : IsUnit R.det)
    (j : Fin (m + 1)) :
    (Polynomial.derivative (genTridiagMat a b c).charpoly).eval (lam j) *
        (R (Fin.last m) j * R⁻¹ j (Fin.last m)) =
      (intervalCharpoly a b c 0 m (Nat.le_succ m)).eval (lam j) := by
  rw [spec_adjugate_rel_diag hT hR j (Fin.last m)]
  simp

/-! ### Trailing characteristic polynomials, resultants, and `\label{lem:jac1}` -/

/-- The `k × k` trailing principal submatrix $T_{k, 1}$ obtained by keeping the last `k` rows and
columns of an `(m + 1) × (m + 1)` complex matrix `M`. -/
def trailingSubmat {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (k : ℕ) (hk : k ≤ m + 1) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j ↦ M ⟨m + 1 - k + i.1, by omega⟩ ⟨m + 1 - k + j.1, by omega⟩

/-- Definitional entry formula for `trailingSubmat`. -/
theorem trailingSubmat_def {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (k : ℕ) (hk : k ≤ m + 1) :
    trailingSubmat M k hk =
      Matrix.of fun i j ↦ M ⟨m + 1 - k + i.1, by omega⟩ ⟨m + 1 - k + j.1, by omega⟩ := rfl

@[simp]
theorem trailingSubmat_apply {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (k : ℕ) (hk : k ≤ m + 1) (i j : Fin k) :
    trailingSubmat M k hk i j = M ⟨m + 1 - k + i.1, by omega⟩ ⟨m + 1 - k + j.1, by omega⟩ := rfl

/-- Characteristic polynomial $\chi_k(\xi) = \chi_{k, 1}(\xi) = \det(\xi I - T_{k, 1})$ of the
principal submatrix obtained by keeping the last `k` rows and columns of `tridiagMat a b`. -/
noncomputable def trailingCharpoly {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ)
    (k : ℕ) (hk : k ≤ m + 1) : Polynomial ℂ :=
  (trailingSubmat (tridiagMat a b) k hk).charpoly

/-- Definitional expression for `trailingCharpoly`. -/
theorem trailingCharpoly_def {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ)
    (k : ℕ) (hk : k ≤ m + 1) :
    trailingCharpoly a b k hk = (trailingSubmat (tridiagMat a b) k hk).charpoly := rfl

/-- Equivalence between `trailingCharpoly a b k hk` and
`intervalCharpoly a b (fun _ ↦ 1) (m + 1 - k) (m + 1) le_rfl`. -/
theorem trailingCharpoly_eq_intervalCharpoly {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ)
    (k : ℕ) (hk : k ≤ m + 1) :
    trailingCharpoly a b k hk =
      intervalCharpoly a b (fun _ ↦ 1) (m + 1 - k) (m + 1) le_rfl := by
  rw [trailingCharpoly_def, intervalCharpoly_def, tridiagMat_def]
  let e : Fin k ≃ Fin ((m + 1) - (m + 1 - k)) := finCongr (by omega)
  have hsub : trailingSubmat (genTridiagMat a b (fun _ ↦ 1)) k hk =
      Matrix.reindex e.symm e.symm (intervalSubmat (genTridiagMat a b (fun _ ↦ 1))
        (m + 1 - k) (m + 1) le_rfl) := by
    ext i j
    simp [e]
  rw [hsub, Matrix.charpoly_reindex]

@[simp]
theorem trailingCharpoly_zero {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ)
    (hk : 0 ≤ m + 1) :
    trailingCharpoly a b 0 hk = 1 := by
  rw [trailingCharpoly_eq_intervalCharpoly]
  simp

/-- The `1 × 1` trailing characteristic polynomial $\chi_1(\xi) = \xi - a_1$. -/
theorem trailingCharpoly_one {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ)
    (hk : 1 ≤ m + 1) :
    trailingCharpoly a b 1 hk = Polynomial.X - Polynomial.C (a 0) := by
  rw [trailingCharpoly_def, Matrix.charpoly, Matrix.det_unique]
  simp only [Fin.default_eq_zero, Matrix.charmatrix_apply_eq, trailingSubmat_apply, Fin.val_zero,
    Nat.add_zero, tridiagMat_diag]
  congr 2
  exact congrArg a (Fin.ext (by simp [Fin.val_rev]))

/-- On all `m + 1` rows and columns, `trailingCharpoly` is `(tridiagMat a b).charpoly`. -/
@[simp]
theorem trailingCharpoly_full {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ)
    (hk : m + 1 ≤ m + 1) :
    trailingCharpoly a b (m + 1) hk = (tridiagMat a b).charpoly := by
  rw [trailingCharpoly_eq_intervalCharpoly, Nat.sub_self, intervalCharpoly_full, tridiagMat_def]

/-- Every `trailingCharpoly` is monic. -/
theorem trailingCharpoly_monic {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ)
    (k : ℕ) (hk : k ≤ m + 1) :
    (trailingCharpoly a b k hk).Monic :=
  Matrix.charpoly_monic _

@[simp]
theorem trailingCharpoly_natDegree {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ)
    (k : ℕ) (hk : k ≤ m + 1) :
    (trailingCharpoly a b k hk).natDegree = k := by
  rw [trailingCharpoly_def, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- Three-term recurrence relation for `trailingCharpoly`:
$\chi_k(\xi) = (\xi - a_k)\chi_{k-1}(\xi) - b_{k-1}\chi_{k-2}(\xi)$ for $2 \le k \le m + 1$. -/
theorem trailingCharpoly_rec {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ m + 1) :
    trailingCharpoly a b k hk =
      (Polynomial.X - Polynomial.C (a ⟨k - 1, by omega⟩)) *
        trailingCharpoly a b (k - 1) (by omega) -
      Polynomial.C (b ⟨k - 2, by omega⟩) *
        trailingCharpoly a b (k - 2) (by omega) := by
  rw [trailingCharpoly_eq_intervalCharpoly, trailingCharpoly_eq_intervalCharpoly,
    trailingCharpoly_eq_intervalCharpoly]
  have hstep := intervalCharpoly_step_left a b (fun _ ↦ 1)
    (p := m + 1 - k) (q := m + 1) (by omega) le_rfl
  have hp1 : m + 1 - k + 1 = m + 1 - (k - 1) := by omega
  have hp2 : m + 1 - k + 2 = m + 1 - (k - 2) := by omega
  have ha_idx : (⟨m - (m + 1 - k), by omega⟩ : Fin (m + 1)) = ⟨k - 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hb_idx : (⟨m - 1 - (m + 1 - k), by omega⟩ : Fin m) = ⟨k - 2, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hstep, mul_one, ha_idx, hb_idx]
  congr 2
  · congr 1
  · congr 1

private lemma trailingSubmat_tridiagMat_eq_zero {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ)
    {k : ℕ} (hk : k ≤ m + 1) {i j : Fin k}
    (h1 : i.1 ≠ j.1) (h2 : i.1 + 1 ≠ j.1) (h3 : j.1 + 1 ≠ i.1) :
    trailingSubmat (tridiagMat a b) k hk i j = 0 := by
  rw [trailingSubmat_apply]
  refine tridiagMat_apply_eq_zero a b ?_ (by dsimp; omega) (by dsimp; omega)
  intro h; have := congrArg Fin.val h; dsimp at this; omega

private lemma vecMul_trailingSubmat_coord {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ)
    {k : ℕ} (hk : k ≤ m + 1) (ξ : ℂ) (j : Fin k) :
    ((fun t : Fin k ↦ (trailingCharpoly a b (k - 1 - t.1) (by omega)).eval ξ) ᵥ*
        trailingSubmat (tridiagMat a b) k hk) j =
      if j.1 = 0 then
        ξ * (trailingCharpoly a b (k - 1 - j.1) (by omega)).eval ξ -
          (trailingCharpoly a b k hk).eval ξ
      else
        ξ * (trailingCharpoly a b (k - 1 - j.1) (by omega)).eval ξ := by
  let v : Fin k → ℂ := fun t ↦ (trailingCharpoly a b (k - 1 - t.1) (by omega)).eval ξ
  let T_sub := trailingSubmat (tridiagMat a b) k hk
  change (v ᵥ* T_sub) j = if j.1 = 0 then ξ * v j - (trailingCharpoly a b k hk).eval ξ else ξ * v j
  rw [Matrix.vecMul_apply_eq_sum]
  by_cases hj0 : j.1 = 0
  · simp only [hj0, ↓reduceIte]
    by_cases hk_eq1 : k = 1
    · have hcard : ∀ i : Fin k, i = j := fun i ↦ Fin.ext (by omega)
      rw [Finset.sum_eq_single j (fun i _ hne ↦ False.elim (hne (hcard i)))
        (fun h ↦ False.elim (h (Finset.mem_univ j)))]
      have hvj : v j = 1 := by
        simp only [v]; have h0 : k - 1 - j.1 = 0 := by omega
        simp [h0]
      have hTj : T_sub j j = a 0 := by
        simp only [T_sub, trailingSubmat_apply, hj0, Nat.add_zero, tridiagMat_diag]
        exact congrArg a (Fin.ext (by simp [Fin.val_rev]; omega))
      have hchi1 : (trailingCharpoly a b k hk).eval ξ = ξ - a 0 := by
        subst hk_eq1; simp [trailingCharpoly_one]
      rw [hvj, hTj, hchi1]; ring
    · have hk2 : 2 ≤ k := by omega
      let j1 : Fin k := ⟨1, by omega⟩
      have hne01 : j ≠ j1 := fun h ↦ by have := congrArg Fin.val h; dsimp [j1] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ j1⟩)]
      have hrest : (∑ i ∈ (Finset.univ.erase j).erase j1, v i * T_sub i j) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
        have h1 : i.1 ≠ 0 := fun h ↦ hi.2 (Fin.ext (h.trans hj0.symm))
        have h2 : i.1 ≠ 1 := fun h ↦ hi.1 (Fin.ext h)
        dsimp only [T_sub]
        rw [trailingSubmat_tridiagMat_eq_zero a b hk (i := i) (j := j)
          (by omega) (by omega) (by omega), mul_zero]
      rw [hrest, add_zero]
      have hT00 : T_sub j j = a ⟨k - 1, by omega⟩ := by
        simp only [T_sub, trailingSubmat_apply, hj0, Nat.add_zero, tridiagMat_diag]
        exact congrArg a (Fin.ext (by simp [Fin.val_rev]; omega))
      have hT10 : T_sub j1 j = b ⟨k - 2, by omega⟩ := by
        simp only [T_sub, trailingSubmat_apply, hj0, Nat.add_zero, j1]
        rw [tridiagMat_subdiag a b (show (⟨m + 1 - k, by omega⟩ : Fin (m + 1)).1 + 1 =
          (⟨m + 1 - k + 1, by omega⟩ : Fin (m + 1)).1 from rfl)]
        exact congrArg b (Fin.ext (by dsimp; omega))
      have hv0 : v j = (trailingCharpoly a b (k - 1) (by omega)).eval ξ := by
        simp only [v, hj0, Nat.sub_zero]
      have hv1 : v j1 = (trailingCharpoly a b (k - 2) (by omega)).eval ξ := by
        simp only [v, j1]; congr 2
      have hrec := congrArg (Polynomial.eval ξ) (trailingCharpoly_rec a b hk2 hk)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C] at hrec
      rw [hv0, hv1, hT00, hT10, hrec]; ring
  · simp only [hj0, ↓reduceIte]
    let j_prev : Fin k := ⟨j.1 - 1, by omega⟩
    have hne_prev : j_prev ≠ j := fun h ↦ by
      have := congrArg Fin.val h; dsimp [j_prev] at this; omega
    by_cases hj_last : j.1 + 1 = k
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j_prev),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_prev.symm, Finset.mem_univ j⟩)]
      have hrest : (∑ i ∈ (Finset.univ.erase j_prev).erase j, v i * T_sub i j) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
        have h1 : i.1 ≠ j.1 := fun h ↦ hi.1 (Fin.ext h)
        have h2 : i.1 ≠ j.1 - 1 := fun h ↦ hi.2 (Fin.ext h)
        dsimp only [T_sub]
        rw [trailingSubmat_tridiagMat_eq_zero a b hk h1 (by omega) (by omega), mul_zero]
      rw [hrest, add_zero]
      have hT_sup : T_sub j_prev j = 1 := by
        simp only [T_sub, trailingSubmat_apply, j_prev]
        exact tridiagMat_superdiag a b (by dsimp; omega)
      have hT_diag : T_sub j j = a 0 := by
        simp only [T_sub, trailingSubmat_apply, tridiagMat_diag]
        exact congrArg a (Fin.ext (by simp [Fin.val_rev]; omega))
      have hv_prev : v j_prev = ξ - a 0 := by
        simp only [v, j_prev]; have h1 : k - 1 - (j.1 - 1) = 1 := by omega
        simp [h1, trailingCharpoly_one]
      have hv_j : v j = 1 := by
        simp only [v]; have h0 : k - 1 - j.1 = 0 := by omega
        simp [h0]
      rw [hv_prev, hv_j, hT_sup, hT_diag]; ring
    · let j_next : Fin k := ⟨j.1 + 1, by omega⟩
      have hne_next_prev : j_next ≠ j_prev := fun h ↦ by
        have := congrArg Fin.val h; dsimp [j_next, j_prev] at this; omega
      have hne_next_j : j_next ≠ j := fun h ↦ by
        have := congrArg Fin.val h; dsimp [j_next] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j_prev),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_prev.symm, Finset.mem_univ j⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_next_j,
          Finset.mem_erase.mpr ⟨hne_next_prev, Finset.mem_univ j_next⟩⟩)]
      have hrest :
          (∑ i ∈ ((Finset.univ.erase j_prev).erase j).erase j_next, v i * T_sub i j) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
        have h1 : i.1 ≠ j.1 := fun h ↦ hi.2.1 (Fin.ext h)
        have h2 : i.1 ≠ j.1 - 1 := fun h ↦ hi.2.2 (Fin.ext h)
        have h3 : i.1 ≠ j.1 + 1 := fun h ↦ hi.1 (Fin.ext h)
        dsimp only [T_sub]
        rw [trailingSubmat_tridiagMat_eq_zero a b hk h1 (by omega) (by omega), mul_zero]
      rw [hrest, add_zero]
      set r_deg := k - j.1
      have hr2 : 2 ≤ r_deg := by omega
      have hr_le : r_deg ≤ m + 1 := by omega
      have hT_sup : T_sub j_prev j = 1 := by
        simp only [T_sub, trailingSubmat_apply, j_prev]
        exact tridiagMat_superdiag a b (by dsimp; omega)
      have hT_diag : T_sub j j = a ⟨r_deg - 1, by omega⟩ := by
        simp only [T_sub, trailingSubmat_apply, tridiagMat_diag]
        exact congrArg a (Fin.ext (by simp [Fin.val_rev]; omega))
      have hT_sub : T_sub j_next j = b ⟨r_deg - 2, by omega⟩ := by
        simp only [T_sub, trailingSubmat_apply, j_next]
        rw [tridiagMat_subdiag a b (show (⟨m + 1 - k + j.1, by omega⟩ : Fin (m + 1)).1 + 1 =
          (⟨m + 1 - k + (j.1 + 1), by omega⟩ : Fin (m + 1)).1 from rfl)]
        exact congrArg b (Fin.ext (by dsimp; omega))
      have hv_prev : v j_prev = (trailingCharpoly a b r_deg hr_le).eval ξ := by
        simp only [v, j_prev]; congr 2; omega
      have hv_j : v j = (trailingCharpoly a b (r_deg - 1) (by omega)).eval ξ := by
        simp only [v]; congr 2; omega
      have hv_next : v j_next = (trailingCharpoly a b (r_deg - 2) (by omega)).eval ξ := by
        simp only [v, j_next]; congr 2; omega
      have hrec := congrArg (Polynomial.eval ξ) (trailingCharpoly_rec a b hr2 hr_le)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C] at hrec
      rw [hv_prev, hv_j, hv_next, hT_sup, hT_diag, hT_sub, hrec]; ring

/-- Left-eigenvector characterization of the zeros of `trailingCharpoly`: for `1 ≤ k ≤ m + 1`,
`ξ` is a root of `trailingCharpoly a b k hk` if and only if the row vector
`(χ_{k-1}(ξ), χ_{k-2}(ξ), ..., χ_0(ξ))` is a left eigenvector of `trailingSubmat (tridiagMat a b)
k hk` with eigenvalue `ξ`. -/
theorem vecMul_trailingSubmat_eq_smul_iff {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m + 1) (ξ : ℂ) :
    ((fun t : Fin k ↦ (trailingCharpoly a b (k - 1 - t.1) (by omega)).eval ξ) ᵥ*
        trailingSubmat (tridiagMat a b) k hk =
      ξ • fun t : Fin k ↦ (trailingCharpoly a b (k - 1 - t.1) (by omega)).eval ξ) ↔
      (trailingCharpoly a b k hk).eval ξ = 0 := by
  constructor
  · intro heq
    have h0 := congrFun heq ⟨0, hk1⟩
    rw [vecMul_trailingSubmat_coord a b hk ξ ⟨0, hk1⟩, Pi.smul_apply, smul_eq_mul] at h0
    simp only [↓reduceIte] at h0
    linear_combination -h0
  · intro hroot
    ext j
    rw [vecMul_trailingSubmat_coord a b hk ξ j, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rw [hroot, sub_zero]
    · rfl

/-- Resultant identity connecting the pairwise root differences of consecutive trailing
characteristic polynomials $\chi_k$ and $\chi_{k-1}$ to the product of $\chi_{k-1}$ over the
roots of $\chi_k$. -/
theorem prod_roots_sub_trailingCharpoly {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m + 1) :
    (((trailingCharpoly a b k hk).roots ×ˢ
        (trailingCharpoly a b (k - 1) (by omega)).roots).map (fun ij ↦ ij.1 - ij.2)).prod =
      ((trailingCharpoly a b k hk).roots.map
        (trailingCharpoly a b (k - 1) (by omega)).eval).prod := by
  let χk := trailingCharpoly a b k hk
  let χk1 := trailingCharpoly a b (k - 1) (by omega)
  have hmk : χk.Monic := trailingCharpoly_monic a b k hk
  have hmk1 : χk1.Monic := trailingCharpoly_monic a b (k - 1) (by omega)
  have hsk : χk.Splits := IsAlgClosed.splits _
  have hsk1 : χk1.Splits := IsAlgClosed.splits _
  rw [← Polynomial.resultant_eq_prod_roots_sub χk χk1 hmk hmk1 hsk hsk1,
    Polynomial.resultant_eq_prod_eval χk χk1 χk1.natDegree le_rfl hsk,
    hmk.leadingCoeff, one_pow, one_mul]

/-- Symmetry of mutual root evaluations for consecutive trailing characteristic polynomials:
$\prod_{\alpha \in \mathrm{roots}(\chi_k)} \chi_{k-1}(\alpha) =
\prod_{\beta \in \mathrm{roots}(\chi_{k-1})} \chi_k(\beta)$ (since $k(k-1)$ is even). -/
theorem prod_roots_eval_trailingCharpoly_comm {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m + 1) :
    ((trailingCharpoly a b k hk).roots.map
        (trailingCharpoly a b (k - 1) (by omega)).eval).prod =
      ((trailingCharpoly a b (k - 1) (by omega)).roots.map
        (trailingCharpoly a b k hk).eval).prod := by
  let χk := trailingCharpoly a b k hk
  let χk1 := trailingCharpoly a b (k - 1) (by omega)
  have hmk : χk.Monic := trailingCharpoly_monic a b k hk
  have hmk1 : χk1.Monic := trailingCharpoly_monic a b (k - 1) (by omega)
  have hsk : χk.Splits := IsAlgClosed.splits _
  have hsk1 : χk1.Splits := IsAlgClosed.splits _
  have heven : Even (χk.natDegree * χk1.natDegree) := by
    rw [trailingCharpoly_natDegree, trailingCharpoly_natDegree]
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hk_eq, mul_comm]
    exact Nat.even_mul_succ_self (k - 1)
  have h1 := Polynomial.resultant_eq_prod_eval χk χk1 χk1.natDegree le_rfl hsk
  have h2 := Polynomial.resultant_eq_prod_eval χk1 χk χk.natDegree le_rfl hsk1
  rw [hmk.leadingCoeff, one_pow, one_mul] at h1
  rw [hmk1.leadingCoeff, one_pow, one_mul] at h2
  rw [← h1, Polynomial.resultant_comm, heven.neg_one_pow, one_mul, h2]

/-- Recurrence step on mutual root products: for $2 \le k \le m + 1$,
$\prod_{\beta \in \mathrm{roots}(\chi_{k-1})} \chi_k(\beta) =
(-b_{k-1})^{k-1} \prod_{\gamma \in \mathrm{roots}(\chi_{k-2})} \chi_{k-1}(\gamma)$. -/
theorem prod_roots_eval_trailingCharpoly_step {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ m + 1) :
    ((trailingCharpoly a b (k - 1) (by omega)).roots.map
        (trailingCharpoly a b k hk).eval).prod =
      (-b ⟨k - 2, by omega⟩) ^ (k - 1) *
        ((trailingCharpoly a b (k - 2) (by omega)).roots.map
          (trailingCharpoly a b (k - 1) (by omega)).eval).prod := by
  let χk := trailingCharpoly a b k hk
  let χk1 := trailingCharpoly a b (k - 1) (by omega)
  let χk2 := trailingCharpoly a b (k - 2) (by omega)
  have hmk1 : χk1.Monic := trailingCharpoly_monic a b (k - 1) (by omega)
  have hsk1 : χk1.Splits := IsAlgClosed.splits _
  have hmap : χk1.roots.map χk.eval =
      χk1.roots.map (fun ξ ↦ (-b ⟨k - 2, by omega⟩) * χk2.eval ξ) := by
    refine Multiset.map_congr rfl fun ξ hξ ↦ ?_
    have hroot : χk1.eval ξ = 0 :=
      (Polynomial.mem_roots hmk1.ne_zero).mp hξ
    have hrec := congrArg (Polynomial.eval ξ) (trailingCharpoly_rec a b hk2 hk)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C] at hrec
    change χk.eval ξ = _
    rw [hrec, hroot, mul_zero, zero_sub, neg_mul]
  have hcard : χk1.roots.card = k - 1 := by
    rw [← hsk1.natDegree_eq_card_roots, trailingCharpoly_natDegree]
  rw [show ((trailingCharpoly a b (k - 1) (by omega)).roots.map
      (trailingCharpoly a b k hk).eval).prod = (χk1.roots.map χk.eval).prod from rfl,
    hmap, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard]
  congr 1
  have hcomm := prod_roots_eval_trailingCharpoly_comm a b (k := k - 1) (by omega) (by omega)
  have hk_idx : k - 1 - 1 = k - 2 := by omega
  simpa only [χk1, χk2, hk_idx] using hcomm

/-- Closed-form resultant of consecutive trailing characteristic polynomials:
$\mathrm{Res}(\chi_{t+1}, \chi_t) = (-1)^{t(t+1)/2} \prod_{j=0}^{t-1} b_j^{j+1}$ for $t \le m$. -/
theorem resultant_trailingCharpoly {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ)
    (t : ℕ) (ht : t ≤ m) :
    (trailingCharpoly a b (t + 1) (by omega)).resultant
        (trailingCharpoly a b t (by omega)) (t + 1) t =
      (-1 : ℂ) ^ (t * (t + 1) / 2) * ∏ j : Fin t, b ⟨j.1, by omega⟩ ^ (j.1 + 1) := by
  induction t with
  | zero =>
    simp [trailingCharpoly_zero]
  | succ s ih =>
    let χ₂ := trailingCharpoly a b (s + 2) (by omega)
    let χ₁ := trailingCharpoly a b (s + 1) (by omega)
    let χ₀ := trailingCharpoly a b s (by omega)
    have hrec : χ₂ =
        Polynomial.C (-b ⟨s, by omega⟩) * χ₀ +
          χ₁ * (Polynomial.X - Polynomial.C (a ⟨s + 1, by omega⟩)) := by
      have hr := trailingCharpoly_rec a b (k := s + 2) (by omega) (by omega)
      change χ₂ = (Polynomial.X - Polynomial.C (a ⟨s + 1, by omega⟩)) * χ₁ -
        Polynomial.C (b ⟨s, by omega⟩) * χ₀ at hr
      rw [hr, map_neg]
      ring
    have hdeg_p :
        (Polynomial.X - Polynomial.C (a ⟨s + 1, by omega⟩)).natDegree + (s + 1) ≤ s + 2 := by
      rw [Polynomial.natDegree_X_sub_C]
      omega
    have hdeg_χ₁ : χ₁.natDegree ≤ s + 1 := (trailingCharpoly_natDegree a b (s + 1) _).le
    have hdeg_cχ₀ : (Polynomial.C (-b ⟨s, by omega⟩) * χ₀).natDegree ≤ s :=
      (Polynomial.natDegree_C_mul_le (-b ⟨s, by omega⟩) χ₀).trans
        (trailingCharpoly_natDegree a b s _).le
    have heven : Even ((s + 2) * (s + 1)) := by
      rw [mul_comm]
      exact Nat.even_mul_succ_self (s + 1)
    have hcoeff₁ : χ₁.coeff (s + 1) = 1 := by
      have hm := (trailingCharpoly_monic a b (s + 1) (by omega)).leadingCoeff
      rwa [Polynomial.leadingCoeff, trailingCharpoly_natDegree] at hm
    change χ₂.resultant χ₁ (s + 2) (s + 1) = _
    rw [hrec, Polynomial.resultant_add_mul_left _ _ _ _ _ hdeg_p hdeg_χ₁,
      Polynomial.resultant_comm, heven.neg_one_pow, one_mul,
      Polynomial.resultant_add_right_deg _ _ _ _ 2 hdeg_cχ₀, hcoeff₁, one_pow, one_mul,
      Polynomial.resultant_C_mul_right, ih (by omega)]
    have htri : (s + 1) + s * (s + 1) / 2 = (s + 1) * (s + 2) / 2 := by
      obtain ⟨q, hq⟩ := Nat.even_mul_succ_self s
      have hexp : (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) := by ring
      rw [hexp, hq]
      omega
    have hprod :
        (∏ j : Fin (s + 1), b ⟨j.1, by omega⟩ ^ (j.1 + 1)) =
          (∏ j : Fin s, b ⟨j.1, by omega⟩ ^ (j.1 + 1)) * b ⟨s, by omega⟩ ^ (s + 1) := by
      simpa using Fin.prod_univ_castSucc (fun j : Fin (s + 1) ↦ b ⟨j.1, by omega⟩ ^ (j.1 + 1))
    have hneg : (-b ⟨s, by omega⟩) ^ (s + 1) = (-1 : ℂ) ^ (s + 1) * b ⟨s, by omega⟩ ^ (s + 1) := by
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [hneg, hprod, ← htri, pow_add]
    ring

/-- Product of `trailingCharpoly a b m` evaluated over the eigenvalues of `tridiagMat a b`:
$\prod_{i=0}^m \chi_{n-1}(\lambda_i) = (-1)^{m(m+1)/2} \prod_{j=0}^{m-1} b_j^{j+1}$. -/
theorem prod_eval_trailingCharpoly {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ)
    {lam : Fin (m + 1) → ℂ}
    (hchar : (tridiagMat a b).charpoly =
      ∏ i : Fin (m + 1), (Polynomial.X - Polynomial.C (lam i))) :
    ∏ i : Fin (m + 1), (trailingCharpoly a b m (Nat.le_succ m)).eval (lam i) =
      (-1 : ℂ) ^ (m * (m + 1) / 2) * ∏ j : Fin m, b j ^ (j.1 + 1) := by
  let χm := trailingCharpoly a b m (Nat.le_succ m)
  have hlc : ∏ i ∈ (Finset.univ : Finset (Fin (m + 1))),
      (Polynomial.X - Polynomial.C (lam i)).leadingCoeff ≠ 0 := by
    simp [(Polynomial.monic_X_sub_C _).leadingCoeff]
  have hdeg_prod :
      (∏ i : Fin (m + 1), (Polynomial.X - Polynomial.C (lam i))).natDegree = m + 1 := by
    rw [← hchar, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdeg_m : χm.natDegree ≤ m := (trailingCharpoly_natDegree a b m (Nat.le_succ m)).le
  have hres := Polynomial.resultant_prod_left Finset.univ
    (fun i : Fin (m + 1) ↦ Polynomial.X - Polynomial.C (lam i)) χm m hlc hdeg_m
  simp only [Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ _ _ hdeg_m] at hres
  rw [hdeg_prod, ← hchar, ← trailingCharpoly_full a b le_rfl] at hres
  change ∏ i : Fin (m + 1), χm.eval (lam i) = _
  rw [← hres, resultant_trailingCharpoly a b m le_rfl]

/-- Product of `χ_n'(lam i)` over all roots of `(tridiagMat a b).charpoly`:
$\prod_{i=0}^m \chi_n'(\lambda_i) = (-1)^{m(m+1)/2} \Delta(\boldsymbol{\lambda})^2$. -/
theorem prod_derivative_charpoly_tridiagMat {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ)
    {lam : Fin (m + 1) → ℂ}
    (hchar : (tridiagMat a b).charpoly =
      ∏ i : Fin (m + 1), (Polynomial.X - Polynomial.C (lam i))) :
    ∏ i : Fin (m + 1), (Polynomial.derivative (tridiagMat a b).charpoly).eval (lam i) =
      (-1 : ℂ) ^ (m * (m + 1) / 2) * (Matrix.vandermonde lam).det ^ 2 := by
  simp_rw [hchar, derivative_prod_X_sub_C_eval]
  have hsplit : ∀ i : Fin (m + 1),
      (∏ j ∈ Finset.univ.erase i, (lam i - lam j)) =
        (∏ j ∈ Finset.Iio i, (lam i - lam j)) *
          (∏ j ∈ Finset.Ioi i, (lam i - lam j)) := by
    intro i
    have hunion : Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Iio,
        Finset.mem_Ioi, ne_iff_lt_or_gt, or_comm]
    have hdisj : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact lt_asymm (Finset.mem_Iio.mp hj1) (Finset.mem_Ioi.mp hj2)
    rw [hunion, Finset.prod_union hdisj]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  have h1 : (∏ i : Fin (m + 1), ∏ j ∈ Finset.Iio i, (lam i - lam j)) =
      (Matrix.vandermonde lam).det := by
    rw [Matrix.det_vandermonde]
    symm
    rw [Finset.prod_sigma', Finset.prod_sigma']
    refine Finset.prod_nbij (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and, hp]
    · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
      cases h
      rfl
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio,
        true_and] at hq
      exact ⟨⟨q.2, q.1⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_Ioi.mpr hq⟩), rfl⟩
  have h2 : (∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, (lam i - lam j)) =
      (-1 : ℂ) ^ (m * (m + 1) / 2) * (Matrix.vandermonde lam).det := by
    have hinner : ∀ i : Fin (m + 1),
        (∏ j ∈ Finset.Ioi i, (lam i - lam j)) =
          (-1 : ℂ) ^ (m - i.1) * ∏ j ∈ Finset.Ioi i, (lam j - lam i) := by
      intro i
      have hneg : ∀ j ∈ Finset.Ioi i, lam i - lam j = (-1 : ℂ) * (lam j - lam i) :=
        fun _ _ ↦ by ring
      rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const, Fin.card_Ioi,
        Nat.add_sub_cancel]
    simp_rw [hinner, Finset.prod_mul_distrib, ← Matrix.det_vandermonde, Finset.prod_pow_eq_pow_sum]
    congr 2
    have hsum_rev : (∑ i : Fin (m + 1), (m - i.1)) = ∑ i : Fin (m + 1), i.1 := by
      conv_lhs =>
        arg 2
        ext i
        rw [show m - i.1 = i.rev.1 by simp [Fin.val_rev]]
      exact Equiv.sum_comp Fin.revPerm Fin.val
    rw [hsum_rev, Fin.sum_univ_eq_sum_range (fun k ↦ k) (m + 1), Finset.sum_range_id,
      Nat.add_sub_cancel, mul_comm]
  rw [h1, h2]
  ring

private lemma derivative_charpoly_tridiagMat_ne_zero {m : ℕ} {a : Fin (m + 1) → ℂ} {b : Fin m → ℂ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hT : tridiagMat a b = R * Matrix.diagonal lam * R⁻¹) (hR : IsUnit R.det)
    (hlam : Function.Injective lam) (j : Fin (m + 1)) :
    (Polynomial.derivative (tridiagMat a b).charpoly).eval (lam j) ≠ 0 := by
  rw [tridiagMat_def] at hT ⊢
  rw [derivative_charpoly_eval_diagonal hT hR j, Finset.prod_ne_zero_iff]
  intro i hi
  exact sub_ne_zero.mpr fun heq ↦ (Finset.mem_erase.mp hi).1 (hlam heq.symm)

/-- Under the spectral normalization `∀ k, R⁻¹ k 0 = 1` and distinct eigenvalues `lam`, each first
row entry `R 0 j` equals `χ_{n-1}(lam j) / χ_n'(lam j)`. -/
theorem first_row_eq_trailingCharpoly_div_deriv {m : ℕ} {a : Fin (m + 1) → ℂ} {b : Fin m → ℂ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hT : tridiagMat a b = R * Matrix.diagonal lam * R⁻¹) (hR : IsUnit R.det)
    (hL : ∀ k : Fin (m + 1), R⁻¹ k 0 = 1) (hlam : Function.Injective lam) (j : Fin (m + 1)) :
    R 0 j =
      (trailingCharpoly a b m (Nat.le_succ m)).eval (lam j) /
        (Polynomial.derivative (tridiagMat a b).charpoly).eval (lam j) := by
  have hne := derivative_charpoly_tridiagMat_ne_zero hT hR hlam j
  have htop := spec_adjugate_rel_top_left (by rwa [← tridiagMat_def]) hR j
  rw [← tridiagMat_def, hL j, mul_one] at htop
  have htrail : trailingCharpoly a b m (Nat.le_succ m) =
      intervalCharpoly a b (fun _ ↦ 1) 1 (m + 1) le_rfl := by
    rw [trailingCharpoly_eq_intervalCharpoly, Nat.add_sub_cancel_left]
  rw [htrail, ← htop, mul_div_cancel_left₀ _ hne]

/-- Product identity $\prod_j r_j = \prod_j (\chi_{n-1}(\lambda_j) / \chi_n'(\lambda_j))$ under
the spectral normalization `∀ k, R⁻¹ k 0 = 1` and distinct eigenvalues `lam`. -/
theorem prod_first_row_eq_prod_trailingCharpoly_div_deriv {m : ℕ} {a : Fin (m + 1) → ℂ}
    {b : Fin m → ℂ} {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hT : tridiagMat a b = R * Matrix.diagonal lam * R⁻¹) (hR : IsUnit R.det)
    (hL : ∀ k : Fin (m + 1), R⁻¹ k 0 = 1) (hlam : Function.Injective lam) :
    ∏ j : Fin (m + 1), R 0 j =
      ∏ j : Fin (m + 1),
        ((trailingCharpoly a b m (Nat.le_succ m)).eval (lam j) /
          (Polynomial.derivative (tridiagMat a b).charpoly).eval (lam j)) := by
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact first_row_eq_trailingCharpoly_div_deriv hT hR hL hlam j

/-- Alternative resultant-based proof of the Vandermonde--eigenvector product relation: for
`tridiagMat a b = R * Matrix.diagonal lam * R⁻¹` with invertible `R`, `∀ k, R⁻¹ k 0 = 1`, and
distinct eigenvalues `lam`,
`(Matrix.vandermonde lam).det ^ 2 * ∏ j : Fin (m + 1), R 0 j = ∏ j : Fin m, b j ^ (j.1 + 1)`. -/
theorem vandermonde_sq_eq_prod_b_div_prod_r_alt {m : ℕ} {a : Fin (m + 1) → ℂ} {b : Fin m → ℂ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hT : tridiagMat a b = R * Matrix.diagonal lam * R⁻¹) (hR : IsUnit R.det)
    (hL : ∀ k : Fin (m + 1), R⁻¹ k 0 = 1) (hlam : Function.Injective lam) :
    (Matrix.vandermonde lam).det ^ 2 * ∏ j : Fin (m + 1), R 0 j =
      ∏ j : Fin m, b j ^ (j.1 + 1) := by
  have hchar : (tridiagMat a b).charpoly =
      ∏ i : Fin (m + 1), (Polynomial.X - Polynomial.C (lam i)) :=
    charpoly_eq_prod_of_conj_diagonal hT hR
  have hprj := prod_first_row_eq_prod_trailingCharpoly_div_deriv hT hR hL hlam
  rw [Finset.prod_div_distrib, prod_eval_trailingCharpoly a b hchar,
    prod_derivative_charpoly_tridiagMat a b hchar] at hprj
  have hvand_ne : (Matrix.vandermonde lam).det ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Matrix.det_vandermonde_ne_zero_iff.mpr hlam)
  have hsign_ne : (-1 : ℂ) ^ (m * (m + 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hdenom_ne : (-1 : ℂ) ^ (m * (m + 1) / 2) * (Matrix.vandermonde lam).det ^ 2 ≠ 0 :=
    mul_ne_zero hsign_ne hvand_ne
  rw [hprj, mul_div_mul_left _ _ hsign_ne, mul_div_cancel₀ _ hvand_ne]

/-- Division form of the Vandermonde--eigenvector identity: when all subdiagonal entries `b j` are
nonzero, `∏ j, R 0 j ≠ 0` and
`(Matrix.vandermonde lam).det ^ 2 = (∏ j : Fin m, b j ^ (j.1 + 1)) / ∏ j : Fin (m + 1), R 0 j`. -/
theorem vandermonde_sq_eq_div_alt {m : ℕ} {a : Fin (m + 1) → ℂ} {b : Fin m → ℂ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hT : tridiagMat a b = R * Matrix.diagonal lam * R⁻¹) (hR : IsUnit R.det)
    (hL : ∀ k : Fin (m + 1), R⁻¹ k 0 = 1) (hlam : Function.Injective lam)
    (hb : ∀ j : Fin m, b j ≠ 0) :
    (∏ j : Fin (m + 1), R 0 j) ≠ 0 ∧
      (Matrix.vandermonde lam).det ^ 2 =
        (∏ j : Fin m, b j ^ (j.1 + 1)) / ∏ j : Fin (m + 1), R 0 j := by
  have hmul := vandermonde_sq_eq_prod_b_div_prod_r_alt hT hR hL hlam
  have hb_prod : (∏ j : Fin m, b j ^ (j.1 + 1)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact pow_ne_zero _ (hb j)
  have hr_ne : (∏ j : Fin (m + 1), R 0 j) ≠ 0 := by
    intro hr0
    rw [hr0, mul_zero] at hmul
    exact hb_prod hmul.symm
  exact ⟨hr_ne, eq_div_of_mul_eq hr_ne hmul⟩

end Papers.arxiv_2305_13184
