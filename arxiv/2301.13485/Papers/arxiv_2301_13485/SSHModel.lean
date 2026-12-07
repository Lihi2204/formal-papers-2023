module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayan Banerjee, Rimika Jaiswal, Madhusudan
   Manjunath, Awadhesh Narayan, "A Tropical Geometric Approach To Exceptional Points",
   arXiv:2301.13485 (v3), https://arxiv.org/abs/2301.13485v3, DOI:
   https://doi.org/10.1073/pnas.2302572120. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2301_13485.TropicalCharacterization

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Tropical Analysis of the Non-Hermitian Su-Schrieffer-Heeger Model

This module formalizes the non-Hermitian Su-Schrieffer-Heeger (SSH) chain analysis of
`arXiv:2301.13485v3` under standard Lean axioms, together with counterexamples to Eq. (10)'s
odd-`N` unguarded linear-term omission (`N = 3`) and reciprocal-intercell specialization at
`t₁ = γ` (`N = 5`), plus the unidirectional non-reciprocal chain theorem: open and
corner-perturbed SSH Hamiltonians, `ε`-linear characteristic polynomial expansion, parity,
`t₂ = 0` dimer factorization, general even/odd Puiseux valuations `m = 0, 1` and tropicalizations,
`t₁ = γ` specialization and counterexamples, and unidirectional EP-`N`, Newton/amoeba collapse,
and 1D right-edge NHSE kernel.

## Source correspondence

* `main.tex` (`arXiv:2301.13485v3`):
  * Lines 169–173 (Fig. 3) and 200–224 (Eqs. (7)–(8)): `sshOpenMatrix`, `sshHamiltonian`,
    `nonReciprocalSSHOpenMatrix`, `nonReciprocalSSHHamiltonian`.
  * Lines 226–242 (Eqs. (9)–(10), Fig. 3b, 3d): `charpoly_sshHamiltonian`,
    `charpoly_sshOpenMatrix_parity`, `charpoly_sshOpenMatrix_even_odd`,
    `charpoly_sshOpenMatrix_t2_zero`, `addVal_puiseuxCharpoly_ssh_coeff_zero_even`,
    `addVal_puiseuxCharpoly_ssh_coeff_zero_odd`, `puiseuxTropicalEval_sshHamiltonian_even`,
    `puiseuxTropicalEval_sshHamiltonian_odd`, `puiseuxTropicalEval_sshHamiltonian_five_generic`.
  * Lines 171 and 243–245 (Fig. 3c, 3e, EP-`N`, Newton/amoeba collapse, NHSE):
    `charpoly_nonReciprocalSSHOpenMatrix_at_ep`, `charpoly_nonReciprocalSSHOpenMatrix_at_neg_ep`,
    `charpoly_nonReciprocalSSHHamiltonian_at_ep`, `puiseuxTropicalEval_nonReciprocalSSH_at_ep`,
    `exceptionalPointOrder_nonReciprocalSSH_at_ep`,
    `newtonPolytope_and_tentacles_nonReciprocalSSH_at_ep`,
    `nhse_edge_collapse_nonReciprocalSSH_at_ep`.

## Formalization Notes

* `main.tex` (`arXiv:2301.13485v3`), line 171 (Fig. 3c, 3e) and
  lines 228–245 (Eqs. (9)–(10)): (1) Eq. (10) writes the odd-`N` (`N = 2k + 1`) tropicalization as
  `min{1, ω, ..., Nω}` without requiring non-vanishing open-chain linear coefficient
  `coeff 1 ≠ 0`; at `N = 3, t₁ = 1, t₂ = 1, γ = √2`, `coeff 1 = 0` yields `min 1 (3ω)` and EP-3
  (`sshHamiltonian_three_missing_linear_term_counterexample`). (2) For Eq. (8) with reciprocal
  inter-cell hopping `t₂ ≠ 0` (`γ₂ = 0`), setting `t₁ = γ` leaves `(N - 1) / 2` decoupled `2 × 2`
  blocks of eigenvalues `± t₂` (`sshHamiltonian 5 1 1 1` has `charpoly = X^5 - 2 X^3 + X - 4 ε`,
  nonzero `λ³` and `λ¹` terms, no tropical root at `1 / 5`, and EP order `1`; see
  `sshHamiltonian_five_at_ep_counterexample`), while `t₂ = 0` for `N ≥ 3` also eliminates the
  `-t₂^((N-1)/2) (t₁ + γ)^(N/2) ε` term (`charpoly_sshHamiltonian_at_intra_ep_t2_zero`).
  Unidirectional intra- and inter-cell hopping (`t₁ = γ₁ ≠ 0`, `t₂ = γ₂ ≠ 0`) yields the
  `X^N - c ε` collapse and EP-`N` statements.
-/

public section

namespace Papers.arxiv_2301_13485

open scoped Polynomial Matrix
open Polynomial (C X)

/-! ### 1. Open-boundary and corner-perturbed non-Hermitian SSH Hamiltonians -/

/-- Open-boundary `N`-site non-Hermitian SSH matrix with intra-cell hoppings `(t₁ - γ, t₁ + γ)`
and reciprocal inter-cell hopping `t₂`. -/
def sshOpenMatrix (N : ℕ) (t₁ t₂ γ : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j : Fin N ↦ if i.val + 1 = j.val then (if Even i.val then t₁ - γ else t₂)
    else if j.val + 1 = i.val then (if Even j.val then t₁ + γ else t₂) else 0
theorem sshOpenMatrix_def (N : ℕ) (t₁ t₂ γ : ℂ) : sshOpenMatrix N t₁ t₂ γ =
    Matrix.of fun i j : Fin N ↦ if i.val + 1 = j.val then (if Even i.val then t₁ - γ else t₂)
      else if j.val + 1 = i.val then (if Even j.val then t₁ + γ else t₂) else 0 := by rfl
@[simp] theorem sshOpenMatrix_apply (N : ℕ) (t₁ t₂ γ : ℂ) (i j : Fin N) :
    sshOpenMatrix N t₁ t₂ γ i j = if i.val + 1 = j.val then (if Even i.val then t₁ - γ else t₂)
      else if j.val + 1 = i.val then (if Even j.val then t₁ + γ else t₂) else 0 := by rfl

/-- Corner-perturbed `N`-site non-Hermitian SSH Hamiltonian over `ℂ[X]`, adding `ε = X` at
`(0, N - 1)` when `2 ≤ N`. -/
noncomputable def sshHamiltonian (N : ℕ) (t₁ t₂ γ : ℂ) : Matrix (Fin N) (Fin N) ℂ[X] :=
  (sshOpenMatrix N t₁ t₂ γ).map C +
    if h : 2 ≤ N then Matrix.single ⟨0, by omega⟩ ⟨N - 1, by omega⟩ X else 0
theorem sshHamiltonian_def (N : ℕ) (t₁ t₂ γ : ℂ) :
    sshHamiltonian N t₁ t₂ γ = (sshOpenMatrix N t₁ t₂ γ).map C +
      if h : 2 ≤ N then Matrix.single ⟨0, by omega⟩ ⟨N - 1, by omega⟩ X else 0 := by rfl

/-- Explicit entry formula for `sshHamiltonian N t₁ t₂ γ` when `2 ≤ N`. -/
theorem sshHamiltonian_apply_of_two_le {N : ℕ} (hN : 2 ≤ N) (t₁ t₂ γ : ℂ) (i j : Fin N) :
    sshHamiltonian N t₁ t₂ γ i j = C (sshOpenMatrix N t₁ t₂ γ i j) +
      if i = (⟨0, by omega⟩ : Fin N) ∧ j = (⟨N - 1, by omega⟩ : Fin N) then X else 0 := by
  have hite : (if h : 2 ≤ N then
      Matrix.single (⟨0, by omega⟩ : Fin N) (⟨N - 1, by omega⟩ : Fin N) (X : ℂ[X]) else 0) =
      Matrix.single ⟨0, by omega⟩ ⟨N - 1, by omega⟩ X := by split_ifs; rfl
  rw [sshHamiltonian_def, hite, Matrix.add_apply, Matrix.map_apply, Matrix.single_apply]
  simp [eq_comm]

/-- General open-boundary `N`-site non-reciprocal SSH matrix with intra-cell hoppings
`(t₁ - γ₁, t₁ + γ₁)` and inter-cell hoppings `(t₂ - γ₂, t₂ + γ₂)`. -/
def nonReciprocalSSHOpenMatrix (N : ℕ) (t₁ t₂ γ₁ γ₂ : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j : Fin N ↦ if i.val + 1 = j.val then (if Even i.val then t₁ - γ₁ else t₂ - γ₂)
    else if j.val + 1 = i.val then (if Even j.val then t₁ + γ₁ else t₂ + γ₂) else 0
theorem nonReciprocalSSHOpenMatrix_def (N : ℕ) (t₁ t₂ γ₁ γ₂ : ℂ) :
    nonReciprocalSSHOpenMatrix N t₁ t₂ γ₁ γ₂ = Matrix.of fun i j : Fin N ↦
      if i.val + 1 = j.val then (if Even i.val then t₁ - γ₁ else t₂ - γ₂)
      else if j.val + 1 = i.val then (if Even j.val then t₁ + γ₁ else t₂ + γ₂) else 0 := by rfl
@[simp] theorem nonReciprocalSSHOpenMatrix_apply (N : ℕ) (t₁ t₂ γ₁ γ₂ : ℂ) (i j : Fin N) :
    nonReciprocalSSHOpenMatrix N t₁ t₂ γ₁ γ₂ i j =
      if i.val + 1 = j.val then (if Even i.val then t₁ - γ₁ else t₂ - γ₂)
      else if j.val + 1 = i.val then (if Even j.val then t₁ + γ₁ else t₂ + γ₂) else 0 := by rfl
@[simp] theorem nonReciprocalSSHOpenMatrix_zero_right (N : ℕ) (t₁ t₂ γ : ℂ) :
    nonReciprocalSSHOpenMatrix N t₁ t₂ γ 0 = sshOpenMatrix N t₁ t₂ γ := by
  ext i j; simp [nonReciprocalSSHOpenMatrix_apply, sshOpenMatrix_apply]

/-- General corner-perturbed `N`-site non-reciprocal SSH Hamiltonian over `ℂ[X]`, adding `ε = X`
at `(0, N - 1)` when `2 ≤ N`. -/
noncomputable def nonReciprocalSSHHamiltonian (N : ℕ) (t₁ t₂ γ₁ γ₂ : ℂ) :
    Matrix (Fin N) (Fin N) ℂ[X] := (nonReciprocalSSHOpenMatrix N t₁ t₂ γ₁ γ₂).map C +
  if h : 2 ≤ N then Matrix.single ⟨0, by omega⟩ ⟨N - 1, by omega⟩ X else 0
theorem nonReciprocalSSHHamiltonian_def (N : ℕ) (t₁ t₂ γ₁ γ₂ : ℂ) :
    nonReciprocalSSHHamiltonian N t₁ t₂ γ₁ γ₂ = (nonReciprocalSSHOpenMatrix N t₁ t₂ γ₁ γ₂).map C +
      if h : 2 ≤ N then Matrix.single ⟨0, by omega⟩ ⟨N - 1, by omega⟩ X else 0 := by rfl
@[simp] theorem nonReciprocalSSHHamiltonian_zero_right (N : ℕ) (t₁ t₂ γ : ℂ) :
    nonReciprocalSSHHamiltonian N t₁ t₂ γ 0 = sshHamiltonian N t₁ t₂ γ := by
  rw [nonReciprocalSSHHamiltonian_def, nonReciprocalSSHOpenMatrix_zero_right, sshHamiltonian_def]

/-! ### 2. Characteristic polynomial decomposition, parity, and generic tropicalization -/

private theorem prod_even_ite (K : ℕ) (a b : ℂ) :
    (∏ r : Fin K, (if Even r.val then a else b)) = b ^ (K / 2) * a ^ ((K + 1) / 2) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]
    rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨q, by omega⟩ h, show (2 * q) / 2 = q by omega,
        show (2 * q + 1) / 2 = q by omega, show (2 * q + 1 + 1) / 2 = q + 1 by omega, pow_succ]
      ring
    · have hne : ¬ Even (2 * q + 1) := by rintro ⟨m, hm⟩; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, show (2 * q + 1) / 2 = q by omega,
        show (2 * q + 1 + 1) / 2 = q + 1 by omega, show (2 * q + 1 + 1 + 1) / 2 = q + 1 by omega,
        pow_succ]; ring

/-- Exact `ε`-linear characteristic polynomial expansion for the general non-reciprocal SSH chain
of length `N ≥ 2`. -/
theorem charpoly_nonReciprocalSSHHamiltonian {N : ℕ} (hN : 2 ≤ N) (t₁ t₂ γ₁ γ₂ : ℂ) :
    (nonReciprocalSSHHamiltonian N t₁ t₂ γ₁ γ₂).charpoly =
      (nonReciprocalSSHOpenMatrix N t₁ t₂ γ₁ γ₂).charpoly.map C -
        C (C ((t₂ + γ₂) ^ ((N - 1) / 2) * (t₁ + γ₁) ^ (N / 2)) * X) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 2 := ⟨N - 2, by omega⟩
  let B := nonReciprocalSSHOpenMatrix (m + 2) t₁ t₂ γ₁ γ₂; let H₀ := B.map C
  have hH : nonReciprocalSSHHamiltonian (m + 2) t₁ t₂ γ₁ γ₂ =
      H₀ + Matrix.single 0 (Fin.last (m + 1)) X := by
    rw [nonReciprocalSSHHamiltonian_def]; split_ifs; rfl
  rw [hH, ← Matrix.charpoly_map B C]
  let C₁ := Matrix.charmatrix (H₀ + Matrix.single 0 (Fin.last (m + 1)) X)
  let C₀ := Matrix.charmatrix H₀; let M := C₀.submatrix Fin.succ Fin.castSucc
  change C₁.det = C₀.det - C (C ((t₂ + γ₂) ^ ((m + 1) / 2) * (t₁ + γ₁) ^ ((m + 2) / 2)) * X)
  have hsub (j : Fin (m + 2)) :
      C₁.submatrix Fin.succ j.succAbove = C₀.submatrix Fin.succ j.succAbove :=
    Matrix.ext fun r _ ↦ by
      simp [C₁, C₀, Matrix.submatrix_apply, Matrix.charmatrix_apply, (Fin.succ_ne_zero r).symm]
  rw [Matrix.det_succ_row_zero C₁, Matrix.det_succ_row_zero C₀]
  have hdiff : (∑ j : Fin (m + 2), (-1 : (ℂ[X])[X]) ^ (j : ℕ) * C₁ 0 j *
        (C₁.submatrix Fin.succ j.succAbove).det) - (∑ j : Fin (m + 2),
        (-1 : (ℂ[X])[X]) ^ (j : ℕ) * C₀ 0 j * (C₀.submatrix Fin.succ j.succAbove).det) =
      (-1 : (ℂ[X])[X]) ^ (m + 1) * (-C (X : ℂ[X])) * M.det := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (Fin.last (m + 1))]
    · have hl : C₁ 0 (Fin.last (m + 1)) = C₀ 0 (Fin.last (m + 1)) - C (X : ℂ[X]) := by
        simp [C₁, C₀]; ring
      rw [hsub, hl, Fin.val_last, Fin.succAbove_last]; ring
    · intro j _ hj; rw [hsub, show C₁ 0 j = C₀ 0 j by simp [C₁, C₀, Matrix.charmatrix_apply,
        hj.symm], sub_self]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hrc_ne (r c : Fin (m + 1)) (h : c.val ≤ r.val) : r.succ ≠ c.castSucc := fun he ↦ by
    have := congrArg Fin.val he; simp [Fin.val_castSucc] at this; omega
  have htri : M.BlockTriangular id := fun r c hcr ↦ by
    have hlt : c.val < r.val := hcr; have hB0 : B r.succ c.castSucc = 0 := by
      dsimp only [B]; rw [nonReciprocalSSHOpenMatrix_apply]; simp only [Fin.val_succ,
        Fin.val_castSucc]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    dsimp only [M, C₀, H₀]; rw [Matrix.submatrix_apply, Matrix.charmatrix_apply,
      Matrix.diagonal_apply_ne _ (hrc_ne r c hlt.le), Matrix.map_apply, hB0]; simp
  have hdiag (r : Fin (m + 1)) : M r r =
      (-1 : (ℂ[X])[X]) * C (C (if Even r.val then t₁ + γ₁ else t₂ + γ₂)) := by
    have hB : B r.succ r.castSucc = if Even r.val then t₁ + γ₁ else t₂ + γ₂ := by
      dsimp only [B]; rw [nonReciprocalSSHOpenMatrix_apply]; simp only [Fin.val_succ,
        Fin.val_castSucc]; rw [ite_eq_right_iff.mpr (by omega)]; simp
    dsimp only [M, C₀, H₀]; rw [Matrix.submatrix_apply, Matrix.charmatrix_apply,
      Matrix.diagonal_apply_ne _ (hrc_ne r r le_rfl), Matrix.map_apply, hB]; ring
  have hMdet : M.det = (-1 : (ℂ[X])[X]) ^ (m + 1) *
      C (C ((t₂ + γ₂) ^ ((m + 1) / 2) * (t₁ + γ₁) ^ ((m + 2) / 2))) := by
    rw [Matrix.det_of_isUpperTriangular htri]; simp_rw [hdiag]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← map_prod, ← map_prod,
      prod_even_ite]
  have hsign : ((-1 : (ℂ[X])[X]) ^ (m + 1)) * ((-1 : (ℂ[X])[X]) ^ (m + 1)) = 1 := by
    rw [← mul_pow]; norm_num
  rw [hMdet] at hdiff; rw [Polynomial.C_mul]; linear_combination hdiff -
    (C (C ((t₂ + γ₂) ^ ((m + 1) / 2) * (t₁ + γ₁) ^ ((m + 2) / 2))) * C (X : ℂ[X])) * hsign

/-- Exact `ε`-linear characteristic polynomial expansion for `sshHamiltonian` (`2 ≤ N`). -/
theorem charpoly_sshHamiltonian {N : ℕ} (hN : 2 ≤ N) (t₁ t₂ γ : ℂ) :
    (sshHamiltonian N t₁ t₂ γ).charpoly = (sshOpenMatrix N t₁ t₂ γ).charpoly.map C -
      C (C (t₂ ^ ((N - 1) / 2) * (t₁ + γ) ^ (N / 2)) * X) := by
  simpa using charpoly_nonReciprocalSSHHamiltonian hN t₁ t₂ γ 0

theorem charpoly_nonReciprocalSSHOpenMatrix_zero (t₁ t₂ γ₁ γ₂ : ℂ) :
    (nonReciprocalSSHOpenMatrix 0 t₁ t₂ γ₁ γ₂).charpoly = 1 := by simp
@[simp] theorem charpoly_nonReciprocalSSHOpenMatrix_one (t₁ t₂ γ₁ γ₂ : ℂ) :
    (nonReciprocalSSHOpenMatrix 1 t₁ t₂ γ₁ γ₂).charpoly = X := by
  change (Matrix.charmatrix (nonReciprocalSSHOpenMatrix 1 t₁ t₂ γ₁ γ₂)).det = X
  rw [Matrix.det_unique]; simp
theorem charpoly_sshOpenMatrix_zero (t₁ t₂ γ : ℂ) :
    (sshOpenMatrix 0 t₁ t₂ γ).charpoly = 1 := by simp
@[simp] theorem charpoly_sshOpenMatrix_one (t₁ t₂ γ : ℂ) :
    (sshOpenMatrix 1 t₁ t₂ γ).charpoly = X := by
  rw [← nonReciprocalSSHOpenMatrix_zero_right, charpoly_nonReciprocalSSHOpenMatrix_one]

/-- Tridiagonal Laplace recurrence for `(nonReciprocalSSHOpenMatrix (n + 2) t₁ t₂ γ₁ γ₂).charpoly`
swapping intra-cell and inter-cell hoppings at step `n + 1`. -/
theorem charpoly_nonReciprocalSSHOpenMatrix_succ_succ (n : ℕ) (t₁ t₂ γ₁ γ₂ : ℂ) :
    (nonReciprocalSSHOpenMatrix (n + 2) t₁ t₂ γ₁ γ₂).charpoly =
      X * (nonReciprocalSSHOpenMatrix (n + 1) t₂ t₁ γ₂ γ₁).charpoly -
        C ((t₁ - γ₁) * (t₁ + γ₁)) * (nonReciprocalSSHOpenMatrix n t₁ t₂ γ₁ γ₂).charpoly := by
  let C₂ := Matrix.charmatrix (nonReciprocalSSHOpenMatrix (n + 2) t₁ t₂ γ₁ γ₂)
  change C₂.det = _; rw [Matrix.det_succ_row_zero C₂, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∑ l : Fin n, (-1 : ℂ[X]) ^ ((l.succ.succ : Fin (n + 2)) : ℕ) * C₂ 0 l.succ.succ *
      (C₂.submatrix Fin.succ l.succ.succ.succAbove).det = 0 := Finset.sum_eq_zero fun l _ ↦ by
    simp [C₂, Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero _).symm]
  have hev (k : ℕ) (a b : ℂ) : (if Even (k + 1) then a else b) = if Even k then b else a := by
    simp only [Nat.even_add_one]; by_cases hk : Even k <;> simp [hk]
  have hsub0 : C₂.submatrix Fin.succ (0 : Fin (n + 2)).succAbove =
      Matrix.charmatrix (nonReciprocalSSHOpenMatrix (n + 1) t₂ t₁ γ₂ γ₁) :=
    Matrix.ext fun r c ↦ by
      by_cases hrc : r = c
      · subst hrc; simp [C₂, Matrix.submatrix_apply]
      · simp only [C₂, Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.charmatrix_apply,
          Matrix.diagonal_apply_ne _ hrc, Matrix.diagonal_apply_ne _ (Fin.succ_inj.mp.mt hrc),
          nonReciprocalSSHOpenMatrix_apply, Fin.val_succ, add_right_cancel_iff, hev]
  let S := C₂.submatrix Fin.succ (Fin.succ (0 : Fin (n + 1))).succAbove
  have hSdet : S.det = -C (t₁ + γ₁) * (nonReciprocalSSHOpenMatrix n t₁ t₂ γ₁ γ₂).charpoly := by
    rw [Matrix.det_succ_column_zero S, Fin.sum_univ_succ]
    have hsa0 : (Fin.succ (0 : Fin (n + 1))).succAbove 0 = 0 :=
      Fin.succAbove_of_castSucc_lt _ _ (by simp)
    have hS00 : S 0 0 = -C (t₁ + γ₁) := by
      simp only [S, Matrix.submatrix_apply, hsa0, C₂, Matrix.charmatrix_apply,
        Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero (0 : Fin (n + 1))), zero_sub]; simp
    have hSrest : ∑ l : Fin n, (-1 : ℂ[X]) ^ (l.succ : ℕ) * S l.succ 0 *
        (S.submatrix l.succ.succAbove Fin.succ).det = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by simp [S, C₂, Matrix.submatrix_apply]
    have hSsub : S.submatrix Fin.succ Fin.succ =
        Matrix.charmatrix (nonReciprocalSSHOpenMatrix n t₁ t₂ γ₁ γ₂) := Matrix.ext fun r c ↦ by
      have hsac (i : Fin n) : (Fin.succ (0 : Fin (n + 1))).succAbove i.succ = i.succ.succ :=
        Fin.succAbove_of_lt_succ _ _ (by rw [Fin.lt_def]; simp)
      have hev2 (k : ℕ) : Even (k + 1 + 1) ↔ Even k := by simp [Nat.even_add_one]
      by_cases hrc : r = c
      · subst hrc; simp only [S, C₂, Matrix.submatrix_apply, hsac, Matrix.charmatrix_apply]; simp
      · have hrc' : r.succ.succ ≠ c.succ.succ := fun h ↦ hrc (Fin.succ_inj.mp (Fin.succ_inj.mp h))
        simp only [S, C₂, Matrix.submatrix_apply, hsac, Matrix.charmatrix_apply,
          Matrix.diagonal_apply_ne _ hrc, Matrix.diagonal_apply_ne _ hrc',
          nonReciprocalSSHOpenMatrix_apply, Fin.val_succ, add_right_cancel_iff, hev2]
    rw [Fin.val_zero, pow_zero, one_mul, hS00, Fin.succAbove_zero, hSsub, hSrest, add_zero]; rfl
  rw [Fin.val_zero, Fin.val_succ, Fin.val_zero, pow_zero, pow_one,
    show C₂ 0 0 = X by simp [C₂], show C₂ 0 (Fin.succ 0) = -C (t₁ - γ₁) by simp [C₂],
    show (C₂.submatrix Fin.succ (0 : Fin (n + 2)).succAbove).det =
      (nonReciprocalSSHOpenMatrix (n + 1) t₂ t₁ γ₂ γ₁).charpoly by rw [hsub0]; rfl,
    show (C₂.submatrix Fin.succ (Fin.succ (0 : Fin (n + 1))).succAbove).det = S.det from rfl,
    hSdet, hrest, add_zero, map_mul]; ring

private theorem charpoly_nonReciprocalSSHOpenMatrix_of_inter_zero (n : ℕ) (t₁ t₂ γ₁ γ₂ : ℂ)
    (h₂ : (t₂ - γ₂) * (t₂ + γ₂) = 0) : (nonReciprocalSSHOpenMatrix n t₁ t₂ γ₁ γ₂).charpoly =
      X ^ (n % 2) * (X ^ 2 - C ((t₁ - γ₁) * (t₁ + γ₁))) ^ (n / 2) := by
  have hstep (m : ℕ) : (nonReciprocalSSHOpenMatrix (m + 1) t₂ t₁ γ₂ γ₁).charpoly =
      X * (nonReciprocalSSHOpenMatrix m t₁ t₂ γ₁ γ₂).charpoly := by
    cases m with
    | zero => simp
    | succ k => rw [charpoly_nonReciprocalSSHOpenMatrix_succ_succ, h₂]; simp
  induction n using Nat.strong_induction_on with | ind n ih => match n with
    | 0 | 1 => simp
    | k + 2 =>
      rw [charpoly_nonReciprocalSSHOpenMatrix_succ_succ, hstep k, ih k (by omega),
        show (k + 2) % 2 = k % 2 by omega, show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ]; ring

/-- Parity of `(sshOpenMatrix N t₁ t₂ γ).charpoly`: every coefficient at degree `M` of opposite
parity to `N` vanishes, so only `M = N, N - 2, ...` can appear. -/
theorem charpoly_sshOpenMatrix_parity (N : ℕ) (t₁ t₂ γ : ℂ) (M : ℕ)
    (hpar : ¬ (Even N ↔ Even M)) : (sshOpenMatrix N t₁ t₂ γ).charpoly.coeff M = 0 := by
  have hgen (n : ℕ) : ∀ (a₁ a₂ b₁ b₂ : ℂ) (m : ℕ), ¬ (Even n ↔ Even m) →
      (nonReciprocalSSHOpenMatrix n a₁ a₂ b₁ b₂).charpoly.coeff m = 0 := by
    induction n using Nat.strong_induction_on with | ind n ih =>
      intro a₁ a₂ b₁ b₂ m hm; match n with
      | 0 => rw [charpoly_nonReciprocalSSHOpenMatrix_zero, Polynomial.coeff_one,
          ite_eq_right_iff.mpr fun h ↦ absurd h (fun h0 ↦ hm (by subst h0; simp))]
      | 1 => rw [charpoly_nonReciprocalSSHOpenMatrix_one, Polynomial.coeff_X,
          ite_eq_right_iff.mpr fun h ↦ absurd h (fun h1 ↦ hm (by subst h1; tauto))]
      | k + 2 =>
        rw [charpoly_nonReciprocalSSHOpenMatrix_succ_succ]
        have hk2 : Even (k + 2) ↔ Even k := by simp [Nat.even_add_one]
        cases m with
        | zero =>
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul,
            ih k (by omega) a₁ a₂ b₁ b₂ 0 (by rw [← hk2]; exact hm)]; ring
        | succ m' =>
          have hpar1 : ¬ (Even (k + 1) ↔ Even m') := fun hiff ↦ hm <| by
            rw [hk2, Nat.even_add_one]; rw [Nat.even_add_one] at hiff
            by_cases hk : Even k <;> by_cases hm' : Even m' <;> simp_all
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
            ih (k + 1) (by omega) a₂ a₁ b₂ b₁ m' hpar1,
            ih k (by omega) a₁ a₂ b₁ b₂ (m' + 1) (by rw [← hk2]; exact hm)]; ring
  rw [← nonReciprocalSSHOpenMatrix_zero_right]; exact hgen N t₁ t₂ γ 0 M hpar

/-- Constant term of `(sshOpenMatrix N t₁ t₂ γ).charpoly` for even (`(γ ^ 2 - t₁ ^ 2) ^ k`) and
odd (`0`) site counts. -/
theorem charpoly_sshOpenMatrix_even_odd (k : ℕ) (t₁ t₂ γ : ℂ) :
    (sshOpenMatrix (2 * k) t₁ t₂ γ).charpoly.coeff 0 = (γ ^ 2 - t₁ ^ 2) ^ k ∧
      (sshOpenMatrix (2 * k + 1) t₁ t₂ γ).charpoly.coeff 0 = 0 := by
  refine ⟨?_, charpoly_sshOpenMatrix_parity (2 * k + 1) t₁ t₂ γ 0
    fun h ↦ (h.mpr ⟨0, rfl⟩).elim fun q hq ↦ by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, ← nonReciprocalSSHOpenMatrix_zero_right,
      charpoly_nonReciprocalSSHOpenMatrix_succ_succ, nonReciprocalSSHOpenMatrix_zero_right]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul, ih,
      zero_sub, pow_succ]; ring

/-- At `t₂ = 0`, `(sshOpenMatrix N t₁ 0 γ).charpoly` factors into `N / 2` intra-cell dimer blocks
`X ^ 2 + C (γ ^ 2 - t₁ ^ 2)` together with `X ^ (N % 2)`. -/
theorem charpoly_sshOpenMatrix_t2_zero (N : ℕ) (t₁ γ : ℂ) :
    (sshOpenMatrix N t₁ 0 γ).charpoly = X ^ (N % 2) * (X ^ 2 + C (γ ^ 2 - t₁ ^ 2)) ^ (N / 2) := by
  have hc : C ((t₁ - γ) * (t₁ + γ)) = -C (γ ^ 2 - t₁ ^ 2) := by
    rw [← Polynomial.C_neg]; congr 1; ring
  rw [← nonReciprocalSSHOpenMatrix_zero_right,
    charpoly_nonReciprocalSSHOpenMatrix_of_inter_zero N t₁ 0 γ 0 (by ring), hc, sub_neg_eq_add]

/-- For even `N = 2 * k` (`k ≥ 1`) with `γ ^ 2 ≠ t₁ ^ 2`, the constant term of
`puiseuxCharpoly (sshHamiltonian (2 * k) t₁ t₂ γ)` has Puiseux valuation `0`. -/
theorem addVal_puiseuxCharpoly_ssh_coeff_zero_even {k : ℕ} (hk : 1 ≤ k) (t₁ t₂ γ : ℂ)
    (hγ : γ ^ 2 ≠ t₁ ^ 2) : TauCeti.puiseuxField.addVal ℂ
      ((puiseuxCharpoly (sshHamiltonian (2 * k) t₁ t₂ γ)).coeff 0) = 0 := by
  rw [coeff_puiseuxCharpoly]; refine addVal_polyToPuiseux_eq_zero_of_coeff_zero_ne_zero ?_
  rw [charpoly_sshHamiltonian (by omega : 2 ≤ 2 * k)]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_C_zero,
    (charpoly_sshOpenMatrix_even_odd k t₁ t₂ γ).1, Polynomial.coeff_mul_X_zero, sub_zero]
  exact pow_ne_zero k (sub_ne_zero.mpr hγ)

/-- For odd `N = 2 * k + 1` (`k ≥ 1`) with `t₂ ≠ 0` and `t₁ + γ ≠ 0`, the constant term of
`puiseuxCharpoly (sshHamiltonian (2 * k + 1) t₁ t₂ γ)` has Puiseux valuation `1`. -/
theorem addVal_puiseuxCharpoly_ssh_coeff_zero_odd {k : ℕ} (hk : 1 ≤ k) (t₁ t₂ γ : ℂ)
    (ht₂ : t₂ ≠ 0) (htγ : t₁ + γ ≠ 0) : TauCeti.puiseuxField.addVal ℂ
      ((puiseuxCharpoly (sshHamiltonian (2 * k + 1) t₁ t₂ γ)).coeff 0) = 1 := by
  have hc0 : (sshHamiltonian (2 * k + 1) t₁ t₂ γ).charpoly.coeff 0 =
      -(C (t₂ ^ k * (t₁ + γ) ^ k) * X) := by
    rw [charpoly_sshHamiltonian (by omega : 2 ≤ 2 * k + 1), show (2 * k + 1 - 1) / 2 = k by omega,
      show (2 * k + 1) / 2 = k by omega, Polynomial.coeff_sub, Polynomial.coeff_map,
      (charpoly_sshOpenMatrix_even_odd k t₁ t₂ γ).2, map_zero, zero_sub, Polynomial.coeff_C_zero]
  rw [coeff_puiseuxCharpoly, hc0]; refine addVal_polyToPuiseux_eq_one_of_coeff (by simp) ?_
  simp only [Polynomial.coeff_neg, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
    neg_ne_zero]; exact mul_ne_zero (pow_ne_zero k ht₂) (pow_ne_zero k htγ)

private theorem puiseuxTropicalEval_ssh_support_bound {N : ℕ} (hN : 2 ≤ N) (t₁ t₂ γ : ℂ) :
    let p := puiseuxCharpoly (sshHamiltonian N t₁ t₂ γ)
    let vr := (TauCeti.puiseuxField.addVal ℂ).castReal
    (∀ ω : ℝ, Polynomial.tropicalTerm vr p ω N = (((N : ℝ) * ω : ℝ) : WithTop ℝ)) ∧
    (∀ i : ℕ, 1 ≤ i → i < N → ∀ ω : ℝ,
      (((i : ℝ) * ω : ℝ) : WithTop ℝ) ≤ Polynomial.tropicalTerm vr p ω i) ∧
    (∀ i : ℕ, N < i → p.coeff i = 0) := by
  intro p vr
  have hdeg : (sshHamiltonian N t₁ t₂ γ).charpoly.natDegree = N := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hlc : (sshHamiltonian N t₁ t₂ γ).charpoly.coeff N = 1 := by
    have hmonic : (sshHamiltonian N t₁ t₂ γ).charpoly.Monic := Matrix.charpoly_monic _
    rw [← hmonic.leadingCoeff, Polynomial.leadingCoeff, hdeg]
  refine ⟨fun ω ↦ ?_, fun i hi1 hiN ω ↦ ?_, fun i hiN ↦ ?_⟩
  · rw [Polynomial.tropicalTerm_apply, coeff_puiseuxCharpoly, hlc, map_one, vr.map_one, zero_add,
      nsmul_eq_mul]
  · rw [Polynomial.tropicalTerm_apply, coeff_puiseuxCharpoly, nsmul_eq_mul]
    have hcoeff_eq : (sshHamiltonian N t₁ t₂ γ).charpoly.coeff i =
        Polynomial.C ((sshOpenMatrix N t₁ t₂ γ).charpoly.coeff i) := by
      rw [charpoly_sshHamiltonian hN, Polynomial.coeff_sub, Polynomial.coeff_map,
        Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega), sub_zero]
    rw [hcoeff_eq]
    by_cases hci : (sshOpenMatrix N t₁ t₂ γ).charpoly.coeff i = 0
    · simp [hci]
    · rw [AddValuation.castReal_apply, addVal_polyToPuiseux_C_of_ne_zero hci]
      simp
  · rw [coeff_puiseuxCharpoly, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega :
      (sshHamiltonian N t₁ t₂ γ).charpoly.natDegree < i), map_zero]

private theorem min_zero_le_intermediate {N i : ℕ} (hi0 : 0 ≤ i) (hiN : i ≤ N) (ω : ℝ) :
    min (0 : ℝ) ((N : ℝ) * ω) ≤ (i : ℝ) * ω := by
  rcases le_total ω 0 with hω | hω
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right (by exact_mod_cast hiN) hω)
  · exact (min_le_left _ _).trans (mul_nonneg (by exact_mod_cast hi0) hω)

private theorem min_one_le_intermediate_odd {k i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ 2 * k + 1)
    (ω : ℝ) :
    min (1 : ℝ) (min ω ((2 * k + 1 : ℝ) * ω)) ≤ (i : ℝ) * ω := by
  rcases le_total ω 0 with hω | hω
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans
      (mul_le_mul_of_nonpos_right (by exact_mod_cast hiN) hω))
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans
      (le_mul_of_one_le_left hω (by exact_mod_cast hi1)))

/-- For every even `N = 2 * k` (`k ≥ 1`) with `γ ^ 2 ≠ t₁ ^ 2` (and arbitrary `t₂ : ℂ`),
`trop(p)(ω) = min 0 (N * ω)`, there is no nonzero tropical root, and `ν = 0` is a degenerate
point of `puiseuxCharpoly (sshHamiltonian (2 * k) t₁ t₂ γ)`. -/
theorem puiseuxTropicalEval_sshHamiltonian_even {k : ℕ} (hk : 1 ≤ k) (t₁ t₂ γ : ℂ)
    (hγ : γ ^ 2 ≠ t₁ ^ 2) :
    let p := puiseuxCharpoly (sshHamiltonian (2 * k) t₁ t₂ γ)
    (∀ ω : ℝ, puiseuxTropicalEval p ω = min 0 ((2 * k : ℝ) * ω)) ∧
    (∀ ω₀ : ℝ, IsPuiseuxTropicalRoot p ω₀ ↔ ω₀ = 0) ∧
    IsDegeneratePoint p := by
  intro p
  have h2k : 2 ≤ 2 * k := by omega
  let v := TauCeti.puiseuxField.addVal ℂ
  let vr := v.castReal
  have hp_ne : p ≠ 0 := puiseuxCharpoly_ne_zero _
  obtain ⟨htN_raw, hti, hhi⟩ := puiseuxTropicalEval_ssh_support_bound h2k t₁ t₂ γ
  have htN (ω : ℝ) : Polynomial.tropicalTerm vr p ω (2 * k) =
      (((2 * k : ℝ) * ω : ℝ) : WithTop ℝ) := by
    have h := htN_raw ω; push_cast at h; exact h
  have hv0 : v (p.coeff 0) = 0 := addVal_puiseuxCharpoly_ssh_coeff_zero_even hk t₁ t₂ γ hγ
  have ht0 (ω : ℝ) : Polynomial.tropicalTerm vr p ω 0 = ((0 : ℝ) : WithTop ℝ) := by
    rw [Polynomial.tropicalTerm_apply, AddValuation.castReal_apply, hv0]; simp
  have htop (ω : ℝ) :
      Polynomial.tropicalTopEval vr p ω = ((min 0 ((2 * k : ℝ) * ω) : ℝ) : WithTop ℝ) := by
    refine le_antisymm ?_ ?_
    · rw [WithTop.coe_min]
      exact le_min ((Polynomial.tropicalTopEval_le vr p ω 0).trans_eq (ht0 ω))
        ((Polynomial.tropicalTopEval_le vr p ω (2 * k)).trans_eq (htN ω))
    · rw [Polynomial.le_tropicalTopEval_iff]
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; rw [ht0, WithTop.coe_le_coe]; exact min_le_left _ _
      · by_cases hiN : i = 2 * k
        · subst hiN; rw [htN ω, WithTop.coe_le_coe]; exact min_le_right _ _
        · have hlt : i < 2 * k := by
            by_contra hge
            exact Polynomial.mem_support_iff.mp hi (hhi i (by omega))
          have hmin_le : min (0 : ℝ) (((2 * k : ℕ) : ℝ) * ω) ≤ (i : ℝ) * ω :=
            min_zero_le_intermediate (by omega) hlt.le ω
          push_cast at hmin_le
          refine le_trans ?_ (hti i (by omega) hlt ω)
          rw [WithTop.coe_le_coe]
          exact hmin_le
  have heval (ω : ℝ) : puiseuxTropicalEval p ω = min 0 ((2 * k : ℝ) * ω) := by
    rw [puiseuxTropicalEval_apply]
    exact WithTop.coe_injective
      ((Polynomial.tropicalTopEval_eq_coe_tropicalEval vr hp_ne ω).symm.trans (htop ω))
  have hk_pos : (0 : ℝ) < (2 * k : ℝ) := by positivity
  have hroot : ∀ ω₀ : ℝ, IsPuiseuxTropicalRoot p ω₀ ↔ ω₀ = 0 := by
    intro ω₀
    rw [isPuiseuxTropicalRoot_iff, Polynomial.isTropicalRoot_iff]
    constructor
    · rintro ⟨j, hj, l, hl, hjl, hje, hle⟩
      by_contra hω0
      rcases lt_or_gt_of_ne hω0 with hlt | hgt
      · have hjN : j = 2 * k := by
          by_contra hjN
          have hj_lt : j < 2 * k := by
            by_contra hge
            exact Polynomial.mem_support_iff.mp hj (hhi j (by omega))
          have hstrict : (2 * k : ℝ) * ω₀ < (j : ℝ) * ω₀ :=
            mul_lt_mul_of_neg_right (by exact_mod_cast hj_lt) hlt
          have hm : ((min 0 ((2 * k : ℝ) * ω₀) : ℝ) : WithTop ℝ) =
              (((2 * k : ℝ) * ω₀ : ℝ) : WithTop ℝ) := by
            rw [min_eq_right (mul_nonpos_of_nonneg_of_nonpos hk_pos.le hlt.le)]
          have hle_j : (((j : ℝ) * ω₀ : ℝ) : WithTop ℝ) ≤ Polynomial.tropicalTerm vr p ω₀ j := by
            by_cases hj0 : j = 0
            · subst hj0; rw [ht0]; simp only [Nat.cast_zero, zero_mul, le_refl]
            · exact hti j (by omega) hj_lt ω₀
          rw [hje, htop, hm] at hle_j
          rw [WithTop.coe_le_coe] at hle_j
          linarith
        have hlN : l = 2 * k := by
          by_contra hlN
          have hl_lt : l < 2 * k := by
            by_contra hge
            exact Polynomial.mem_support_iff.mp hl (hhi l (by omega))
          have hstrict : (2 * k : ℝ) * ω₀ < (l : ℝ) * ω₀ :=
            mul_lt_mul_of_neg_right (by exact_mod_cast hl_lt) hlt
          have hm : ((min 0 ((2 * k : ℝ) * ω₀) : ℝ) : WithTop ℝ) =
              (((2 * k : ℝ) * ω₀ : ℝ) : WithTop ℝ) := by
            rw [min_eq_right (mul_nonpos_of_nonneg_of_nonpos hk_pos.le hlt.le)]
          have hle_l : (((l : ℝ) * ω₀ : ℝ) : WithTop ℝ) ≤ Polynomial.tropicalTerm vr p ω₀ l := by
            by_cases hl0 : l = 0
            · subst hl0; rw [ht0]; simp only [Nat.cast_zero, zero_mul, le_refl]
            · exact hti l (by omega) hl_lt ω₀
          rw [hle, htop, hm] at hle_l
          rw [WithTop.coe_le_coe] at hle_l
          linarith
        exact hjl (hjN.trans hlN.symm)
      · have hj0 : j = 0 := by
          by_contra hj0
          have hj_le : j ≤ 2 * k := by
            by_contra hgtN
            exact Polynomial.mem_support_iff.mp hj (hhi j (by omega))
          have hj_pos : (0 : ℝ) < (j : ℝ) * ω₀ :=
            mul_pos (by exact_mod_cast (by omega : 0 < j)) hgt
          have hm : ((min 0 ((2 * k : ℝ) * ω₀) : ℝ) : WithTop ℝ) = ((0 : ℝ) : WithTop ℝ) := by
            rw [min_eq_left (mul_nonneg hk_pos.le hgt.le)]
          have hle_j : (((j : ℝ) * ω₀ : ℝ) : WithTop ℝ) ≤ Polynomial.tropicalTerm vr p ω₀ j := by
            by_cases hjN : j = 2 * k
            · subst hjN; rw [htN ω₀]; push_cast; exact le_rfl
            · exact hti j (by omega) (by omega) ω₀
          rw [hje, htop, hm] at hle_j
          rw [WithTop.coe_le_coe] at hle_j
          linarith
        have hl0 : l = 0 := by
          by_contra hl0
          have hl_le : l ≤ 2 * k := by
            by_contra hgtN
            exact Polynomial.mem_support_iff.mp hl (hhi l (by omega))
          have hl_pos : (0 : ℝ) < (l : ℝ) * ω₀ :=
            mul_pos (by exact_mod_cast (by omega : 0 < l)) hgt
          have hm : ((min 0 ((2 * k : ℝ) * ω₀) : ℝ) : WithTop ℝ) = ((0 : ℝ) : WithTop ℝ) := by
            rw [min_eq_left (mul_nonneg hk_pos.le hgt.le)]
          have hle_l : (((l : ℝ) * ω₀ : ℝ) : WithTop ℝ) ≤ Polynomial.tropicalTerm vr p ω₀ l := by
            by_cases hlN : l = 2 * k
            · subst hlN; rw [htN ω₀]; push_cast; exact le_rfl
            · exact hti l (by omega) (by omega) ω₀
          rw [hle, htop, hm] at hle_l
          rw [WithTop.coe_le_coe] at hle_l
          linarith
        exact hjl (hj0.trans hl0.symm)
    · rintro rfl
      have h0sup : 0 ∈ p.support := Polynomial.mem_support_iff.mpr fun h0 ↦ by
        have hv0' : v (p.coeff 0) = ⊤ := by rw [h0, v.map_zero]
        rw [hv0] at hv0'
        exact absurd hv0' (by simp)
      have hNsup : 2 * k ∈ p.support := Polynomial.mem_support_iff.mpr fun hN0 ↦ by
        have htN0 := htN 0
        rw [Polynomial.tropicalTerm_apply, hN0, vr.map_zero, WithTop.top_add] at htN0
        exact absurd htN0.symm WithTop.coe_ne_top
      exact ⟨0, h0sup, 2 * k, hNsup, by omega,
        by rw [ht0, htop, mul_zero, min_self], by rw [htN 0, htop, mul_zero, min_self]⟩
  have hno_nz : ¬ ∃ ω₀ : ℝ, ω₀ ≠ 0 ∧ IsPuiseuxTropicalRoot p ω₀ := by
    rintro ⟨ω₀, hω0, htr⟩
    exact hω0 ((hroot ω₀).mp htr)
  have hroot0 : ∃ s : TauCeti.puiseuxField ℂ, s ≠ 0 ∧ p.IsRoot s := by
    have hsplit : p.natDegree ≠ 0 := by
      rw [natDegree_puiseuxCharpoly (sshHamiltonian (2 * k) t₁ t₂ γ)]
      omega
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_root p (fun hd ↦
      hsplit (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hd.le))
    refine ⟨s, fun hs0 ↦ ?_, hs⟩
    rw [hs0, Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero] at hs
    have : v (p.coeff 0) = ⊤ := by rw [hs, v.map_zero]
    rw [hv0] at this
    exact absurd this (by simp)
  exact ⟨heval, hroot, isDegeneratePoint_of_no_nonzero_tropicalRoot hp_ne hroot0 hno_nz⟩

/-- For every odd `N = 2 * k + 1` (`k ≥ 1`) with `t₂ ≠ 0`, `t₁ + γ ≠ 0`, and non-vanishing
linear coefficient `(sshOpenMatrix (2 * k + 1) t₁ t₂ γ).charpoly.coeff 1 ≠ 0`,
`trop(p)(ω) = min 1 (min ω ((2 * k + 1) * ω))` and `ω₀ = 1` is the unique nonzero tropical
root (giving `exceptionalPointOrder = 1`). -/
theorem puiseuxTropicalEval_sshHamiltonian_odd {k : ℕ} (hk : 1 ≤ k) {t₁ t₂ γ : ℂ}
    (ht₂ : t₂ ≠ 0) (htγ : t₁ + γ ≠ 0)
    (hc₁ : (sshOpenMatrix (2 * k + 1) t₁ t₂ γ).charpoly.coeff 1 ≠ 0) :
    let p := puiseuxCharpoly (sshHamiltonian (2 * k + 1) t₁ t₂ γ)
    (∀ ω : ℝ, puiseuxTropicalEval p ω = min 1 (min ω ((2 * k + 1 : ℝ) * ω))) ∧
    (∀ ω₀ : ℝ, ω₀ ≠ 0 → (IsPuiseuxTropicalRoot p ω₀ ↔ ω₀ = 1)) ∧
    exceptionalPointOrder p = 1 := by
  intro p
  have hN : 2 ≤ 2 * k + 1 := by omega
  let v := TauCeti.puiseuxField.addVal ℂ
  let vr := v.castReal
  have hp_ne : p ≠ 0 := puiseuxCharpoly_ne_zero _
  obtain ⟨htN_raw, hti, hhi⟩ := puiseuxTropicalEval_ssh_support_bound hN t₁ t₂ γ
  have hv0 : v (p.coeff 0) = 1 := addVal_puiseuxCharpoly_ssh_coeff_zero_odd hk t₁ t₂ γ ht₂ htγ
  have hv1 : v (p.coeff 1) = 0 := by
    rw [coeff_puiseuxCharpoly, charpoly_sshHamiltonian hN, Polynomial.coeff_sub,
      Polynomial.coeff_map, Polynomial.coeff_C, ite_eq_right_iff.mpr (by omega), sub_zero]
    exact addVal_polyToPuiseux_C_of_ne_zero hc₁
  have ht0 (ω : ℝ) : Polynomial.tropicalTerm vr p ω 0 = ((1 : ℝ) : WithTop ℝ) := by
    rw [Polynomial.tropicalTerm_apply, AddValuation.castReal_apply, hv0]; simp
  have ht1 (ω : ℝ) : Polynomial.tropicalTerm vr p ω 1 = (ω : WithTop ℝ) := by
    rw [Polynomial.tropicalTerm_apply, AddValuation.castReal_apply, hv1]; simp
  have htN' (ω : ℝ) :
      Polynomial.tropicalTerm vr p ω (2 * k + 1) = (((2 * k + 1 : ℝ) * ω : ℝ) : WithTop ℝ) := by
    have h := htN_raw ω; push_cast at h; exact h
  have htop (ω : ℝ) :
      Polynomial.tropicalTopEval vr p ω =
        ((min 1 (min ω ((2 * k + 1 : ℝ) * ω)) : ℝ) : WithTop ℝ) := by
    refine le_antisymm ?_ ?_
    · simp only [WithTop.coe_min]
      exact le_min ((Polynomial.tropicalTopEval_le vr p ω 0).trans_eq (ht0 ω))
        (le_min ((Polynomial.tropicalTopEval_le vr p ω 1).trans_eq (ht1 ω))
          ((Polynomial.tropicalTopEval_le vr p ω (2 * k + 1)).trans_eq (htN' ω)))
    · rw [Polynomial.le_tropicalTopEval_iff]
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; rw [ht0, WithTop.coe_le_coe]; exact min_le_left _ _
      · by_cases hi1 : i = 1
        · subst hi1; rw [ht1, WithTop.coe_le_coe]
          exact (min_le_right _ _).trans (min_le_left _ _)
        · by_cases hiN : i = 2 * k + 1
          · subst hiN; rw [htN', WithTop.coe_le_coe]
            exact (min_le_right _ _).trans (min_le_right _ _)
          · have hlt : i < 2 * k + 1 := by
              by_contra hge
              exact Polynomial.mem_support_iff.mp hi (hhi i (by omega))
            refine le_trans ?_ (hti i (by omega) hlt ω)
            rw [WithTop.coe_le_coe]
            exact min_one_le_intermediate_odd (by omega) hlt.le ω
  have heval (ω : ℝ) :
      puiseuxTropicalEval p ω = min 1 (min ω ((2 * k + 1 : ℝ) * ω)) := by
    rw [puiseuxTropicalEval_apply]
    exact WithTop.coe_injective
      ((Polynomial.tropicalTopEval_eq_coe_tropicalEval vr hp_ne ω).symm.trans (htop ω))
  have hk_ge : (3 : ℝ) ≤ (2 * k + 1 : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2 * k + 1)
  have hroot : ∀ ω₀ : ℝ, ω₀ ≠ 0 → (IsPuiseuxTropicalRoot p ω₀ ↔ ω₀ = 1) := by
    intro ω₀ hω0
    rw [isPuiseuxTropicalRoot_iff, Polynomial.isTropicalRoot_iff]
    constructor
    · rintro ⟨j, hj, l, hl, hjl, hje, hle⟩
      rcases lt_or_gt_of_ne hω0 with hneg | hpos
      · have hm : ((min 1 (min ω₀ ((2 * k + 1 : ℝ) * ω₀)) : ℝ) : WithTop ℝ) =
            (((2 * k + 1 : ℝ) * ω₀ : ℝ) : WithTop ℝ) := by
          have h1 : (2 * k + 1 : ℝ) * ω₀ ≤ ω₀ := by nlinarith
          have h2 : (2 * k + 1 : ℝ) * ω₀ ≤ 1 := by nlinarith
          rw [min_eq_right h1, min_eq_right h2]
        have heqN (i : ℕ) (his : i ∈ p.support)
            (hie : Polynomial.tropicalTerm vr p ω₀ i = Polynomial.tropicalTopEval vr p ω₀) :
            i = 2 * k + 1 := by
          by_contra hiN
          have hilt : i < 2 * k + 1 := by
            by_contra hge
            exact Polynomial.mem_support_iff.mp his (hhi i (by omega))
          have hle_i : (((i : ℝ) * ω₀ : ℝ) : WithTop ℝ) ≤ Polynomial.tropicalTerm vr p ω₀ i := by
            by_cases hi0 : i = 0
            · subst hi0; rw [ht0, WithTop.coe_le_coe]; simp
            · exact hti i (by omega) hilt ω₀
          rw [hie, htop, hm, WithTop.coe_le_coe] at hle_i
          have hlt_i : (2 * k + 1 : ℝ) * ω₀ < (i : ℝ) * ω₀ :=
            mul_lt_mul_of_neg_right (by exact_mod_cast hilt) hneg
          linarith
        exact absurd ((heqN j hj hje).trans (heqN l hl hle).symm) hjl
      · rcases lt_trichotomy ω₀ 1 with hlt1 | rfl | hgt1
        · have hm : ((min 1 (min ω₀ ((2 * k + 1 : ℝ) * ω₀)) : ℝ) : WithTop ℝ) =
              (ω₀ : WithTop ℝ) := by
            have h1 : ω₀ ≤ (2 * k + 1 : ℝ) * ω₀ := by nlinarith
            rw [min_eq_left h1, min_eq_right hlt1.le]
          have heq1 (i : ℕ) (his : i ∈ p.support)
              (hie : Polynomial.tropicalTerm vr p ω₀ i = Polynomial.tropicalTopEval vr p ω₀) :
              i = 1 := by
            by_contra hi1
            have hi_le : i ≤ 2 * k + 1 := by
              by_contra hgtN
              exact Polynomial.mem_support_iff.mp his (hhi i (by omega))
            by_cases hi0 : i = 0
            · subst hi0; rw [ht0, htop, hm, WithTop.coe_eq_coe] at hie; linarith
            · have hi2 : 2 ≤ i := by omega
              have hle_i : (((i : ℝ) * ω₀ : ℝ) : WithTop ℝ) ≤
                  Polynomial.tropicalTerm vr p ω₀ i := by
                by_cases hiN : i = 2 * k + 1
                · subst hiN; rw [htN' ω₀]; push_cast; exact le_rfl
                · exact hti i (by omega) (by omega) ω₀
              rw [hie, htop, hm, WithTop.coe_le_coe] at hle_i
              have : (1 : ℝ) * ω₀ < (i : ℝ) * ω₀ :=
                mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : 1 < i)) hpos
              linarith
          exact absurd ((heq1 j hj hje).trans (heq1 l hl hle).symm) hjl
        · rfl
        · have hm : ((min 1 (min ω₀ ((2 * k + 1 : ℝ) * ω₀)) : ℝ) : WithTop ℝ) =
              ((1 : ℝ) : WithTop ℝ) := by
            have h1 : ω₀ ≤ (2 * k + 1 : ℝ) * ω₀ := by nlinarith
            rw [min_eq_left h1, min_eq_left hgt1.le]
          have heq0 (i : ℕ) (his : i ∈ p.support)
              (hie : Polynomial.tropicalTerm vr p ω₀ i = Polynomial.tropicalTopEval vr p ω₀) :
              i = 0 := by
            by_contra hi0
            have hi_le : i ≤ 2 * k + 1 := by
              by_contra hgtN
              exact Polynomial.mem_support_iff.mp his (hhi i (by omega))
            have hle_i : (((i : ℝ) * ω₀ : ℝ) : WithTop ℝ) ≤
                Polynomial.tropicalTerm vr p ω₀ i := by
              by_cases hiN : i = 2 * k + 1
              · subst hiN; rw [htN' ω₀]; push_cast; exact le_rfl
              · exact hti i (by omega) (by omega) ω₀
            rw [hie, htop, hm, WithTop.coe_le_coe] at hle_i
            have : (1 : ℝ) < (i : ℝ) * ω₀ := by
              have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 1 ≤ i)
              nlinarith
            linarith
          exact absurd ((heq0 j hj hje).trans (heq0 l hl hle).symm) hjl
    · rintro rfl
      have h0sup : 0 ∈ p.support := Polynomial.mem_support_iff.mpr fun h0 ↦ by
        have hv0' : v (p.coeff 0) = ⊤ := by rw [h0, v.map_zero]
        rw [hv0] at hv0'
        exact absurd hv0' (by simp)
      have h1sup : 1 ∈ p.support := Polynomial.mem_support_iff.mpr fun h1 ↦ by
        have hv1' : v (p.coeff 1) = ⊤ := by rw [h1, v.map_zero]
        rw [hv1] at hv1'
        exact absurd hv1' (by simp)
      have hmin1 : min (1 : ℝ) (min 1 ((2 * k + 1 : ℝ) * 1)) = 1 := by
        rw [mul_one, show min (1 : ℝ) (2 * k + 1 : ℝ) = 1 from min_eq_left (by linarith), min_self]
      exact ⟨0, h0sup, 1, h1sup, by decide,
        by rw [ht0, htop, hmin1], by rw [ht1, htop, hmin1]⟩
  obtain ⟨_, hord⟩ := exceptionalPointOrder_of_unique_nonzero_tropicalRoot hp_ne (q := 1)
    one_ne_zero fun ω₀ hω0 ↦ by rw [Rat.cast_one]; exact hroot ω₀ hω0
  exact ⟨heval, hroot, by simpa using hord⟩

/-- Three-site counterexample illustrating why `coeff 1 ≠ 0` is required in the odd-`N`
tropicalization formula: for `t₁ = 1, t₂ = 1, γ = Real.sqrt 2` (`t₁ + γ ≠ 0`), `(sshOpenMatrix
3 1 1 (Real.sqrt 2)).charpoly.coeff 1 = 0`, so `trop(p)(ω) = min 1 (3 * ω)` rather than
`min 1 (min ω (3 * ω))`, giving `ω₀ = 1 / 3` and `exceptionalPointOrder = 3`. -/
theorem sshHamiltonian_three_missing_linear_term_counterexample :
    let γ : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
    let p := puiseuxCharpoly (sshHamiltonian 3 1 1 γ)
    (sshOpenMatrix 3 1 1 γ).charpoly = X ^ 3 ∧
    (sshHamiltonian 3 1 1 γ).charpoly = X ^ 3 - C (C (1 + γ) * X) ∧
    (∀ ω : ℝ, puiseuxTropicalEval p ω = min 1 (3 * ω)) ∧
    (∀ ω₀ : ℝ, IsPuiseuxTropicalRoot p ω₀ ↔ ω₀ = 1 / 3) ∧
    exceptionalPointOrder p = 3 := by
  intro γ p
  have hγ2 : γ ^ 2 = 2 := by
    dsimp only [γ]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h1γ : (1 : ℂ) + γ ≠ 0 := by
    intro h0
    have hre0 := congrArg Complex.re h0
    have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    simp [γ] at hre0; linarith
  have hopen : (sshOpenMatrix 3 1 1 γ).charpoly = X ^ 3 := by
    rw [← nonReciprocalSSHOpenMatrix_zero_right, charpoly_nonReciprocalSSHOpenMatrix_succ_succ,
      charpoly_nonReciprocalSSHOpenMatrix_succ_succ, charpoly_nonReciprocalSSHOpenMatrix_one,
      charpoly_nonReciprocalSSHOpenMatrix_zero]
    have hcalc : C ((1 - γ) * (1 + γ)) = -C (1 : ℂ) := by
      rw [← Polynomial.C_neg]; congr 1; linear_combination -hγ2
    have hcalc2 : C (((1 : ℂ) - 0) * (1 + 0)) = C (1 : ℂ) := by norm_num
    rw [hcalc, hcalc2]; ring
  have hcp : (sshHamiltonian 3 1 1 γ).charpoly = X ^ 3 - C (C (1 + γ) * X) := by
    rw [charpoly_sshHamiltonian (by decide : 2 ≤ 3), hopen]
    simp only [Polynomial.map_pow, Polynomial.map_X, Nat.add_one_sub_one, Nat.reduceDiv,
      pow_one, one_mul]
  let v := TauCeti.puiseuxField.addVal ℂ; let vr := v.castReal
  let c₀ := polyToPuiseux (-(C (1 + γ) * X))
  have hvc₀ : v c₀ = 1 :=
    addVal_polyToPuiseux_eq_one_of_coeff (by simp) (by simpa using neg_ne_zero.mpr h1γ)
  have hpcoeff (k : ℕ) : p.coeff k = if k = 0 then c₀ else if k = 3 then 1 else 0 := by
    dsimp only [p]; rw [coeff_puiseuxCharpoly, hcp, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C]
    rcases k with _ | _ | _ | _ | k <;> simp [c₀]
  have hsupp : p.support = {0, 3} := by
    ext k; rw [Polynomial.mem_support_iff, hpcoeff, Finset.mem_insert, Finset.mem_singleton]
    have hc₀ : c₀ ≠ 0 := by
      intro hc
      have : v c₀ = ⊤ := by rw [hc, v.map_zero]
      rw [hvc₀] at this
      exact absurd this (by simp)
    rcases k with _ | _ | _ | _ | k <;> simp [hc₀]
  have ht0 (ω : ℝ) : Polynomial.tropicalTerm vr p ω 0 = ((1 : ℝ) : WithTop ℝ) := by
    rw [Polynomial.tropicalTerm_apply, hpcoeff 0]; simp [vr, hvc₀]
  have ht3 (ω : ℝ) : Polynomial.tropicalTerm vr p ω 3 = (((3 * ω : ℝ)) : WithTop ℝ) := by
    rw [Polynomial.tropicalTerm_apply, hpcoeff 3]; simp [vr, nsmul_eq_mul]
  have htop (ω : ℝ) : Polynomial.tropicalTopEval vr p ω = ((min 1 (3 * ω) : ℝ) : WithTop ℝ) := by
    refine le_antisymm ?_ ?_
    · rw [WithTop.coe_min]
      exact le_min ((Polynomial.tropicalTopEval_le vr p ω 0).trans_eq (ht0 ω))
        ((Polynomial.tropicalTopEval_le vr p ω 3).trans_eq (ht3 ω))
    · rw [Polynomial.le_tropicalTopEval_iff, hsupp]; intro i hi
      rcases (by simpa using hi : i = 0 ∨ i = 3) with rfl | rfl
      · rw [ht0, WithTop.coe_le_coe]; exact min_le_left _ _
      · rw [ht3, WithTop.coe_le_coe]; exact min_le_right _ _
  have heval (ω : ℝ) : puiseuxTropicalEval p ω = min 1 (3 * ω) :=
    puiseuxTropicalEval_apply p ω ▸ WithTop.coe_injective
      ((Polynomial.tropicalTopEval_eq_coe_tropicalEval vr (puiseuxCharpoly_ne_zero _) ω).symm.trans
        (htop ω))
  have hroot : ∀ ω₀ : ℝ, IsPuiseuxTropicalRoot p ω₀ ↔ ω₀ = 1 / 3 := fun ω₀ ↦ by
    rw [isPuiseuxTropicalRoot_iff, Polynomial.isTropicalRoot_iff]
    constructor
    · rintro ⟨j, hj, l, hl, hjl, hje, hle⟩
      rw [hsupp] at hj hl
      have heq := hje.trans hle.symm
      rcases (by simpa using hj : j = 0 ∨ j = 3) with rfl | rfl <;>
        rcases (by simpa using hl : l = 0 ∨ l = 3) with rfl | rfl
      · exact absurd rfl hjl
      · rw [ht0, ht3, WithTop.coe_eq_coe] at heq; linarith
      · rw [ht3, ht0, WithTop.coe_eq_coe] at heq; linarith
      · exact absurd rfl hjl
    · rintro rfl
      have hm : min (1 : ℝ) (3 * (1 / 3)) = 1 := by norm_num
      exact ⟨0, by rw [hsupp]; simp, 3, by rw [hsupp]; simp, by decide,
        by rw [ht0, htop, hm], by rw [ht3, htop, hm]; ring_nf⟩
  obtain ⟨_, hord⟩ := exceptionalPointOrder_of_unique_nonzero_tropicalRoot
    (puiseuxCharpoly_ne_zero _) (q := 1 / 3) (by norm_num) fun ω₀ _ ↦ by
      rw [hroot]; norm_num
  have hden : ((1 / 3 : ℚ)).den = 3 := by simp
  rw [hden] at hord
  exact ⟨hopen, hcp, heval, hroot, hord⟩

private theorem deg5_odd_charpoly_tropical_spec {H : Matrix (Fin 5) (Fin 5) ℂ[X]}
    {b₃ b₁ b₀ : ℂ} (hb₃ : b₃ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₀ : b₀ ≠ 0)
    (hcp : H.charpoly = X ^ 5 - C (C b₃) * X ^ 3 + C (C b₁) * X - C (C b₀ * X)) :
    (∀ ω : ℝ, puiseuxTropicalEval (puiseuxCharpoly H) ω =
      min 1 (min ω (min (3 * ω) (5 * ω)))) ∧
    (∀ ω₀ : ℝ, ω₀ ≠ 0 → (IsPuiseuxTropicalRoot (puiseuxCharpoly H) ω₀ ↔ ω₀ = 1)) := by
  let p := puiseuxCharpoly H; let v := TauCeti.puiseuxField.addVal ℂ; let vr := v.castReal
  let c₀ := polyToPuiseux (-(C b₀ * X)); let c₁ := polyToPuiseux (C b₁)
  let c₃ := polyToPuiseux (-C b₃)
  have hvc₀ : v c₀ = 1 := addVal_polyToPuiseux_eq_one_of_coeff (by simp) (by simp [hb₀])
  have hvc₁ : v c₁ = 0 := addVal_polyToPuiseux_C_of_ne_zero hb₁
  have hvc₃ : v c₃ = 0 := by
    dsimp only [c₃]; rw [← Polynomial.C_neg]
    exact addVal_polyToPuiseux_C_of_ne_zero (neg_ne_zero.mpr hb₃)
  have hpcoeff (k : ℕ) : p.coeff k = if k = 0 then c₀ else if k = 1 then c₁
      else if k = 3 then c₃ else if k = 5 then 1 else 0 := by
    dsimp only [p]; rw [coeff_puiseuxCharpoly, hcp]; rcases k with _ | _ | _ | _ | _ | _ | k <;>
      simp [c₀, c₁, c₃, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]
  have hsupp : p.support = {0, 1, 3, 5} := by
    ext k; rw [Polynomial.mem_support_iff, hpcoeff]
    rcases k with _ | _ | _ | _ | _ | _ | k <;> simp [c₀, c₁, c₃, hb₀, hb₁, hb₃]
  have ht (ω : ℝ) : Polynomial.tropicalTerm vr p ω 0 = ((1 : ℝ) : WithTop ℝ) ∧
      Polynomial.tropicalTerm vr p ω 1 = (ω : WithTop ℝ) ∧
      Polynomial.tropicalTerm vr p ω 3 = (((3 * ω : ℝ)) : WithTop ℝ) ∧
      Polynomial.tropicalTerm vr p ω 5 = (((5 * ω : ℝ)) : WithTop ℝ) := by
    simp [Polynomial.tropicalTerm_apply, hpcoeff, vr, hvc₀, hvc₁, hvc₃, nsmul_eq_mul]
  have htop (ω : ℝ) : Polynomial.tropicalTopEval vr p ω =
      ((min 1 (min ω (min (3 * ω) (5 * ω))) : ℝ) : WithTop ℝ) := by
    refine le_antisymm ?_ ?_
    · simp only [WithTop.coe_min]
      exact le_min ((Polynomial.tropicalTopEval_le vr p ω 0).trans_eq (ht ω).1)
        (le_min ((Polynomial.tropicalTopEval_le vr p ω 1).trans_eq (ht ω).2.1)
          (le_min ((Polynomial.tropicalTopEval_le vr p ω 3).trans_eq (ht ω).2.2.1)
            ((Polynomial.tropicalTopEval_le vr p ω 5).trans_eq (ht ω).2.2.2)))
    · rw [Polynomial.le_tropicalTopEval_iff, hsupp]; intro i hi
      rcases (by simpa using hi : i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5) with rfl | rfl | rfl | rfl
      · rw [(ht ω).1, WithTop.coe_le_coe]; exact min_le_left _ _
      · rw [(ht ω).2.1, WithTop.coe_le_coe]; exact (min_le_right _ _).trans (min_le_left _ _)
      · rw [(ht ω).2.2.1, WithTop.coe_le_coe]
        exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      · rw [(ht ω).2.2.2, WithTop.coe_le_coe]
        exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨fun ω ↦ puiseuxTropicalEval_apply p ω ▸ WithTop.coe_injective
    ((Polynomial.tropicalTopEval_eq_coe_tropicalEval vr (puiseuxCharpoly_ne_zero H) ω).symm.trans
      (htop ω)), fun ω₀ hω0 ↦ ⟨fun htr ↦ ?_, ?_⟩⟩
  · rcases (isPuiseuxTropicalRoot_iff.trans (Polynomial.isTropicalRoot_iff _ _ _)).mp htr with
      ⟨j, hj, k, hk, hjk, hje, hke⟩
    rw [hsupp] at hj hk; rw [htop] at hje hke
    set m : ℝ := min 1 (min ω₀ (min (3 * ω₀) (5 * ω₀))); have hm0 : m ≤ 1 := min_le_left _ _
    have hm1 : m ≤ ω₀ := (min_le_right _ _).trans (min_le_left _ _)
    have hm3 : m ≤ 3 * ω₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hm5 : m ≤ 5 * ω₀ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hterm (i : ℕ) (hi : i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5)
        (he : Polynomial.tropicalTerm vr p ω₀ i = (m : WithTop ℝ)) :
        (if i = 0 then (1 : ℝ) else (i : ℝ) * ω₀) = m := by
      rcases hi with rfl | rfl | rfl | rfl; exacts [WithTop.coe_inj.mp ((ht ω₀).1 ▸ he),
        by simpa using WithTop.coe_inj.mp ((ht ω₀).2.1 ▸ he),
        by simpa using WithTop.coe_inj.mp ((ht ω₀).2.2.1 ▸ he),
        by simpa using WithTop.coe_inj.mp ((ht ω₀).2.2.2 ▸ he)]
    have hj' := hterm j (by simpa using hj) hje; have hk' := hterm k (by simpa using hk) hke
    rcases lt_or_gt_of_ne hω0 with _ | _ <;>
      rcases (by simpa using hj : j = 0 ∨ j = 1 ∨ j = 3 ∨ j = 5) with rfl | rfl | rfl | rfl <;>
      rcases (by simpa using hk : k = 0 ∨ k = 1 ∨ k = 3 ∨ k = 5) with rfl | rfl | rfl | rfl <;>
      (norm_num at hj' hk'; first | exact absurd rfl hjk | (apply le_antisymm <;> linarith))
  · rintro rfl; rw [isPuiseuxTropicalRoot_iff, Polynomial.isTropicalRoot_iff]
    have hm1_eq : min (1 : ℝ) (min 1 (min (3 * 1) (5 * 1))) = 1 := by norm_num
    exact ⟨0, by rw [hsupp]; simp, 1, by rw [hsupp]; simp, by decide,
      by rw [(ht 1).1, htop, hm1_eq], by rw [(ht 1).2.1, htop, hm1_eq]⟩

/-- Characteristic polynomial and tropicalization for the generic `5`-site non-Hermitian SSH chain
with `t₁ = 2, t₂ = 1, γ = 1` (`t₁ ≠ γ`). -/
theorem puiseuxTropicalEval_sshHamiltonian_five_generic :
    (sshHamiltonian 5 2 1 1).charpoly = X ^ 5 - C 8 * X ^ 3 + C 13 * X - C (9 * X) ∧
    (∀ ω : ℝ, puiseuxTropicalEval (puiseuxCharpoly (sshHamiltonian 5 2 1 1)) ω =
      min 1 (min ω (min (3 * ω) (5 * ω)))) := by
  have hopen : (sshOpenMatrix 5 2 1 1).charpoly = X ^ 5 - C 8 * X ^ 3 + C 13 * X := by
    rw [← nonReciprocalSSHOpenMatrix_zero_right]
    simp only [charpoly_nonReciprocalSSHOpenMatrix_succ_succ,
      charpoly_nonReciprocalSSHOpenMatrix_one, charpoly_nonReciprocalSSHOpenMatrix_zero]
    norm_num [Polynomial.C_ofNat]; rw [Nat.zero_add, charpoly_sshOpenMatrix_one]; ring
  have hcpC : (sshHamiltonian 5 2 1 1).charpoly =
      X ^ 5 - C (C 8) * X ^ 3 + C (C 13) * X - C (C 9 * X) := by
    rw [charpoly_sshHamiltonian (by decide : 2 ≤ 5), hopen]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.C_mul]; norm_num [Polynomial.C_ofNat]
  exact ⟨by simpa only [Polynomial.C_ofNat] using hcpC,
    (deg5_odd_charpoly_tropical_spec (by norm_num) (by norm_num) (by norm_num) hcpC).1⟩

/-! ### 3. Specialization at `t₁ = γ` and reciprocal-intercell counterexample -/

/-- Closed-form characteristic polynomial of `sshOpenMatrix N γ t₂ γ` at `t₁ = γ`: `(N - 1) / 2`
decoupled `2 × 2` blocks contribute `(X ^ 2 - C (t₂ ^ 2)) ^ ((N - 1) / 2)`. -/
theorem charpoly_sshOpenMatrix_at_intra_ep (N : ℕ) (t₂ γ : ℂ) :
    (sshOpenMatrix N γ t₂ γ).charpoly =
      X ^ (N - 2 * ((N - 1) / 2)) * (X ^ 2 - C (t₂ ^ 2)) ^ ((N - 1) / 2) := by
  cases N with
  | zero => simp
  | succ m =>
    have hstep : (nonReciprocalSSHOpenMatrix (m + 1) γ t₂ γ 0).charpoly =
        X * (nonReciprocalSSHOpenMatrix m t₂ γ 0 γ).charpoly := by
      cases m with
      | zero => simp
      | succ k => rw [charpoly_nonReciprocalSSHOpenMatrix_succ_succ]; simp
    rw [← nonReciprocalSSHOpenMatrix_zero_right, hstep,
      charpoly_nonReciprocalSSHOpenMatrix_of_inter_zero m t₂ γ 0 γ (by ring), sub_zero, add_zero,
      ← sq, show (m + 1 - 1) / 2 = m / 2 by omega,
      show m + 1 - 2 * (m / 2) = 1 + m % 2 by omega, pow_add, pow_one]; ring

/-- At `t₁ = γ` and `t₂ = 0` for `N ≥ 3`, `(sshHamiltonian N γ 0 γ).charpoly = X ^ N` since the
`ε¹` coefficient vanishes as well. -/
theorem charpoly_sshHamiltonian_at_intra_ep_t2_zero {N : ℕ} (hN : 3 ≤ N) (γ : ℂ) :
    (sshHamiltonian N γ 0 γ).charpoly = X ^ N := by
  rw [charpoly_sshHamiltonian (by omega : 2 ≤ N), charpoly_sshOpenMatrix_at_intra_ep]
  simp only [zero_pow (by omega : (N - 1) / 2 ≠ 0), zero_pow (by decide : 2 ≠ 0), map_zero,
    sub_zero, zero_mul, Polynomial.map_pow, Polynomial.map_X, ← pow_mul, ← pow_add,
    show (N - 2 * ((N - 1) / 2)) + 2 * ((N - 1) / 2) = N by omega]

/-- At `N = 5, t₁ = 1, t₂ = 1, γ = 1`, `sshHamiltonian 5 1 1 1` has nonzero `λ^3` and `λ^1`
coefficients `-2` and `1`, `1 / 5` is not a tropical root, `nonzeroTropicalRootFinset = {1}`, and
`exceptionalPointOrder = 1`. -/
theorem sshHamiltonian_five_at_ep_counterexample :
    let H₅ := sshHamiltonian 5 1 1 1
    H₅.charpoly = X ^ 5 - C 2 * X ^ 3 + X - C (4 * X) ∧
    H₅.charpoly.coeff 3 = -2 ∧ H₅.charpoly.coeff 1 = 1 ∧
    (∀ ω : ℝ, puiseuxTropicalEval (puiseuxCharpoly H₅) ω =
      min 1 (min ω (min (3 * ω) (5 * ω)))) ∧
    ¬ IsPuiseuxTropicalRoot (puiseuxCharpoly H₅) (1 / 5) ∧
    nonzeroTropicalRootFinset (puiseuxCharpoly H₅) = {1} ∧
    exceptionalPointOrder (puiseuxCharpoly H₅) = 1 := by
  intro H₅; have hcpC : H₅.charpoly = X ^ 5 - C (C 2) * X ^ 3 + C (C 1) * X - C (C 4 * X) := by
    rw [charpoly_sshHamiltonian (by decide : 2 ≤ 5), charpoly_sshOpenMatrix_at_intra_ep]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.C_mul, one_pow]; norm_num [Polynomial.C_ofNat]; ring
  have hcp : H₅.charpoly = X ^ 5 - C 2 * X ^ 3 + X - C (4 * X) := by
    simpa only [Polynomial.C_ofNat, map_one, one_mul] using hcpC
  obtain ⟨heval, hroot⟩ :=
    deg5_odd_charpoly_tropical_spec (by norm_num) (by norm_num) (by norm_num) hcpC
  have hnot : ¬ IsPuiseuxTropicalRoot (puiseuxCharpoly H₅) (1 / 5) := fun h5 ↦ by
    have h15 := (hroot (1 / 5) (by norm_num)).mp h5; norm_num at h15
  obtain ⟨hfin, hord⟩ := exceptionalPointOrder_of_unique_nonzero_tropicalRoot
    (puiseuxCharpoly_ne_zero H₅) (q := 1) one_ne_zero fun ω₀ hω0 ↦ by
      rw [Rat.cast_one]; exact hroot ω₀ hω0
  exact ⟨hcp, by rw [hcp]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X],
    by rw [hcp]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X],
    heval, hnot, hfin, by simpa using hord⟩

/-! ### 4. Unidirectional non-reciprocal SSH chain theorem -/

/-- At `t₁ = γ₁` and `t₂ = γ₂`, `(nonReciprocalSSHOpenMatrix N γ₁ γ₂ γ₁ γ₂).charpoly = X ^ N`. -/
theorem charpoly_nonReciprocalSSHOpenMatrix_at_ep (N : ℕ) (γ₁ γ₂ : ℂ) :
    (nonReciprocalSSHOpenMatrix N γ₁ γ₂ γ₁ γ₂).charpoly = X ^ N := by
  rw [charpoly_nonReciprocalSSHOpenMatrix_of_inter_zero N γ₁ γ₂ γ₁ γ₂ (by ring)]
  simp only [sub_self, zero_mul, map_zero, sub_zero, ← pow_mul, ← pow_add,
    show N % 2 + 2 * (N / 2) = N by omega]

/-- At `t₁ = -γ₁` and `t₂ = -γ₂`,
`(nonReciprocalSSHOpenMatrix N (-γ₁) (-γ₂) γ₁ γ₂).charpoly = X ^ N`. -/
theorem charpoly_nonReciprocalSSHOpenMatrix_at_neg_ep (N : ℕ) (γ₁ γ₂ : ℂ) :
    (nonReciprocalSSHOpenMatrix N (-γ₁) (-γ₂) γ₁ γ₂).charpoly = X ^ N := by
  rw [charpoly_nonReciprocalSSHOpenMatrix_of_inter_zero N (-γ₁) (-γ₂) γ₁ γ₂ (by ring)]
  simp only [neg_add_cancel, mul_zero, map_zero, sub_zero, ← pow_mul, ← pow_add,
    show N % 2 + 2 * (N / 2) = N by omega]

/-- At `t₁ = γ₁` and `t₂ = γ₂` (`N ≥ 2`), `(nonReciprocalSSHHamiltonian N γ₁ γ₂ γ₁ γ₂).charpoly`
collapses to `X ^ N - C (C c * X)` and every `λ^M` coefficient (`1 ≤ M < N`) vanishes. -/
theorem charpoly_nonReciprocalSSHHamiltonian_at_ep {N : ℕ} (hN : 2 ≤ N) (γ₁ γ₂ : ℂ) :
    (nonReciprocalSSHHamiltonian N γ₁ γ₂ γ₁ γ₂).charpoly =
      X ^ N - C (C ((2 * γ₂) ^ ((N - 1) / 2) * (2 * γ₁) ^ (N / 2)) * X) ∧
    (∀ M : ℕ, 1 ≤ M → M < N →
      ((nonReciprocalSSHHamiltonian N γ₁ γ₂ γ₁ γ₂).charpoly).coeff M = 0) := by
  have hcp : (nonReciprocalSSHHamiltonian N γ₁ γ₂ γ₁ γ₂).charpoly =
      X ^ N - C (C ((2 * γ₂) ^ ((N - 1) / 2) * (2 * γ₁) ^ (N / 2)) * X) := by
    rw [charpoly_nonReciprocalSSHHamiltonian hN, charpoly_nonReciprocalSSHOpenMatrix_at_ep,
      Polynomial.map_pow, Polynomial.map_X, ← two_mul γ₂, ← two_mul γ₁]
  refine ⟨hcp, fun M _ _ ↦ ?_⟩; rw [hcp, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C]; simp [show M ≠ N by omega, show M ≠ 0 by omega]

private theorem rat_inv_natCast_den {N : ℕ} (hN : 0 < N) : ((1 / (N : ℚ)) : ℚ).den = N := by
  set q : ℚ := 1 / (N : ℚ); have hmul : (q.num : ℚ) * (N : ℚ) = (q.den : ℚ) :=
    ((div_eq_div_iff (Nat.cast_ne_zero.mpr q.den_pos.ne')
      (Nat.cast_ne_zero.mpr hN.ne')).mp q.num_div_den).trans (one_mul _)
  have hnat : q.num.natAbs * N = q.den := by
    have hint : (q.num.natAbs : ℤ) * (N : ℤ) = (q.den : ℤ) := by
      rw [Int.natAbs_of_nonneg (Rat.num_pos.mpr (by positivity : 0 < q)).le]; exact_mod_cast hmul
    exact_mod_cast hint
  rw [q.reduced.eq_one_of_dvd ⟨N, hnat.symm⟩, one_mul] at hnat; exact hnat.symm

private theorem nonReciprocalSSH_at_ep_puiseux_spec {N : ℕ} (hN : 2 ≤ N) {γ₁ γ₂ : ℂ}
    (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    let p := puiseuxCharpoly (nonReciprocalSSHHamiltonian N γ₁ γ₂ γ₁ γ₂)
    (∀ ω : ℝ, puiseuxTropicalEval p ω = min 1 ((N : ℝ) * ω)) ∧
    (∀ ω₀ : ℝ, IsPuiseuxTropicalRoot p ω₀ ↔ ω₀ = 1 / (N : ℝ)) := by
  intro p; let v := TauCeti.puiseuxField.addVal ℂ; let vr := v.castReal
  let c : ℂ := (2 * γ₂) ^ ((N - 1) / 2) * (2 * γ₁) ^ (N / 2)
  have hc_ne : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hγ₂))
    (pow_ne_zero _ (mul_ne_zero two_ne_zero hγ₁))
  let a₀ : TauCeti.puiseuxField ℂ := polyToPuiseux (-(C c * X))
  have hva₀ : v a₀ = 1 := addVal_polyToPuiseux_eq_one_of_coeff (by simp) (by simp [hc_ne])
  have hpcoeff (k : ℕ) : p.coeff k = if k = 0 then a₀ else if k = N then 1 else 0 := by
    dsimp only [p]; rw [coeff_puiseuxCharpoly,
      (charpoly_nonReciprocalSSHHamiltonian_at_ep hN _ _).1, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow, Polynomial.coeff_C]; have hN0 : N ≠ 0 := by omega
    by_cases hk0 : k = 0
    · subst hk0; simp [hN0.symm, a₀, c]
    · by_cases hkN : k = N <;> [rw [hkN]; skip] <;> simp [hk0, hkN, hN0]
  have hsupp : p.support = {0, N} := by
    ext k; rw [Polynomial.mem_support_iff, hpcoeff, Finset.mem_insert, Finset.mem_singleton]
    have : a₀ ≠ 0 := by simp [a₀, hc_ne]
    split_ifs <;> simp_all
  have ht0 (ω : ℝ) : Polynomial.tropicalTerm vr p ω 0 = ((1 : ℝ) : WithTop ℝ) := by
    rw [Polynomial.tropicalTerm_apply, hpcoeff 0]; simp [vr, hva₀]
  have htN (ω : ℝ) : Polynomial.tropicalTerm vr p ω N = (((N : ℝ) * ω : ℝ) : WithTop ℝ) := by
    rw [Polynomial.tropicalTerm_apply, hpcoeff N, ite_eq_right_iff.mpr (by omega)]
    simp [vr, nsmul_eq_mul]
  have htop (ω : ℝ) :
      Polynomial.tropicalTopEval vr p ω = ((min 1 ((N : ℝ) * ω) : ℝ) : WithTop ℝ) := by
    refine le_antisymm ?_ ?_
    · rw [WithTop.coe_min]
      exact le_min ((Polynomial.tropicalTopEval_le vr p ω 0).trans_eq (ht0 ω))
        ((Polynomial.tropicalTopEval_le vr p ω N).trans_eq (htN ω))
    · rw [Polynomial.le_tropicalTopEval_iff, hsupp]; intro i hi
      rcases (by simpa using hi : i = 0 ∨ i = N) with hi | hi <;> rw [hi]
      · rw [ht0, WithTop.coe_le_coe]; exact min_le_left _ _
      · rw [htN, WithTop.coe_le_coe]; exact min_le_right _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  refine ⟨fun ω ↦ puiseuxTropicalEval_apply p ω ▸ WithTop.coe_injective
    ((Polynomial.tropicalTopEval_eq_coe_tropicalEval vr (puiseuxCharpoly_ne_zero _) ω).symm.trans
      (htop ω)), fun ω₀ ↦ ?_⟩; rw [isPuiseuxTropicalRoot_iff, Polynomial.isTropicalRoot_iff]
  refine ⟨fun ⟨i₁, hi₁, i₂, hi₂, hne, he₁, he₂⟩ ↦ ?_, ?_⟩
  · rw [hsupp] at hi₁ hi₂; have heq := he₁.trans he₂.symm
    rcases (by simpa using hi₁ : i₁ = 0 ∨ i₁ = N) with h1 | h1 <;>
      rcases (by simpa using hi₂ : i₂ = 0 ∨ i₂ = N) with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2, ht0, htN, WithTop.coe_eq_coe] at heq
      exact (eq_div_iff hN_pos.ne').mpr (by rw [mul_comm]; exact heq.symm)
    · rw [h1, h2, htN, ht0, WithTop.coe_eq_coe] at heq
      exact (eq_div_iff hN_pos.ne').mpr (by rw [mul_comm]; exact heq)
    · exact absurd (h1.trans h2.symm) hne
  · rintro rfl
    have htop1 : Polynomial.tropicalTopEval vr p (1 / (N : ℝ)) = ((1 : ℝ) : WithTop ℝ) := by
      rw [htop, mul_one_div_cancel hN_pos.ne', min_self]
    exact ⟨0, by rw [hsupp]; simp, N, by rw [hsupp]; simp, by omega,
      by rw [ht0, htop1], by rw [htN, htop1, mul_one_div_cancel hN_pos.ne']⟩

/-- Exact tropicalization `trop(p)(ω) = min 1 (N ω)` at `t₁ = γ₁ ≠ 0`, `t₂ = γ₂ ≠ 0` (`N ≥ 2`). -/
theorem puiseuxTropicalEval_nonReciprocalSSH_at_ep {N : ℕ} (hN : 2 ≤ N) {γ₁ γ₂ : ℂ}
    (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) (ω : ℝ) :
    puiseuxTropicalEval (puiseuxCharpoly (nonReciprocalSSHHamiltonian N γ₁ γ₂ γ₁ γ₂)) ω =
      min 1 ((N : ℝ) * ω) := (nonReciprocalSSH_at_ep_puiseux_spec hN hγ₁ hγ₂).1 ω

/-- At `t₁ = γ₁ ≠ 0` and `t₂ = γ₂ ≠ 0` (`N ≥ 2`), `ω₀ = 1 / N` is the unique real tropical root,
`nonzeroTropicalRootFinset = {1 / N}`, and `exceptionalPointOrder = N`. -/
theorem exceptionalPointOrder_nonReciprocalSSH_at_ep {N : ℕ} (hN : 2 ≤ N) {γ₁ γ₂ : ℂ}
    (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    let p := puiseuxCharpoly (nonReciprocalSSHHamiltonian N γ₁ γ₂ γ₁ γ₂)
    (∀ ω₀ : ℝ, IsPuiseuxTropicalRoot p ω₀ ↔ ω₀ = 1 / (N : ℝ)) ∧
    nonzeroTropicalRootFinset p = {1 / (N : ℚ)} ∧ exceptionalPointOrder p = N := by
  intro p; have hroot := (nonReciprocalSSH_at_ep_puiseux_spec hN hγ₁ hγ₂).2
  have hq0 : (1 / (N : ℚ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  obtain ⟨hfin, hord⟩ := exceptionalPointOrder_of_unique_nonzero_tropicalRoot
    (puiseuxCharpoly_ne_zero _) hq0 fun ω₀ _ ↦ by rw [hroot]; push_cast; rfl
  rw [rat_inv_natCast_den (by omega : 0 < N)] at hord; exact ⟨hroot, hfin, hord⟩

/-- At `t₁ = γ₁ ≠ 0` and `t₂ = γ₂ ≠ 0` (`N ≥ 2`), the Newton polygon collapses to the single
segment `convexHull ℝ {![1, 0], ![0, N]}`, and the amoeba tentacle directions collapse to the two
opposite rays `c • ![N, 1]` and `c • ![-N, -1]` (`c > 0`). -/
theorem newtonPolytope_and_tentacles_nonReciprocalSSH_at_ep {N : ℕ} (hN : 2 ≤ N) {γ₁ γ₂ : ℂ}
    (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    let F := mvCharpoly (nonReciprocalSSHHamiltonian N γ₁ γ₂ γ₁ γ₂)
    F.newtonPolytope = convexHull ℝ {![(1 : ℝ), 0], ![(0 : ℝ), (N : ℝ)]} ∧
    (∀ w : Fin 2 → ℝ, w ∈ Complex.recessionDir F.polyZeroLocus ↔
      (∃ c : ℝ, 0 < c ∧ w = c • ![(N : ℝ), 1]) ∨
      (∃ c : ℝ, 0 < c ∧ w = c • ![-(N : ℝ), -1])) := by
  intro F; let c₀ : ℂ := (2 * γ₂) ^ ((N - 1) / 2) * (2 * γ₁) ^ (N / 2)
  have hc₀_ne : c₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hγ₂))
    (pow_ne_zero _ (mul_ne_zero two_ne_zero hγ₁))
  let P : ℂ[X] := C c₀ * X; let u₁ := Finsupp.single (0 : Fin 2) 1
  let u₂ := Finsupp.single (1 : Fin 2) N
  have hcp_P : (nonReciprocalSSHHamiltonian N γ₁ γ₂ γ₁ γ₂).charpoly = X ^ N - C P :=
    (charpoly_nonReciprocalSSHHamiltonian_at_ep hN γ₁ γ₂).1
  have hu₁₂ : u₁ ≠ u₂ := fun h ↦ by simpa [u₁, u₂] using Finsupp.ext_iff.mp h 0
  have hsupp : F.support = {u₁, u₂} := by
    ext u; rw [MvPolynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    have hcu : F.coeff u = if u = u₁ then -c₀ else if u = u₂ then 1 else 0 := by
      dsimp only [F]; rw [mvCharpoly_def, coeff_bivarToMvPoly, hcp_P, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_sub]
      have hP (k : ℕ) : P.coeff k = if k = 1 then c₀ else 0 := by
        simp [P, Polynomial.coeff_C_mul, Polynomial.coeff_X, eq_comm]
      have hu1_iff : u = u₁ ↔ u 1 = 0 ∧ u 0 = 1 := by
        rw [Finsupp.ext_iff, Fin.forall_fin_two]; simp [u₁, and_comm]
      have hu2_iff : u = u₂ ↔ u 1 = N ∧ u 0 = 0 := by
        rw [Finsupp.ext_iff, Fin.forall_fin_two]; simp [u₂, and_comm]
      have hN0 : N ≠ 0 := by omega
      by_cases h1 : u 1 = 0
      · by_cases h0 : u 0 = 1 <;> simp [hu1_iff, hu2_iff, h1, h0, hN0.symm, hP]
      · by_cases h1N : u 1 = N
        · by_cases h0 : u 0 = 0 <;>
            simp [hu1_iff, hu2_iff, h1N, h0, hN0, Polynomial.coeff_one, eq_comm]
        · simp [hu1_iff, hu2_iff, h1, h1N]
    rw [hcu]; split_ifs <;> simp_all
  have hexp1 : MvPolynomial.exponentCast u₁ = ![(1 : ℝ), 0] := by
    ext i; fin_cases i <;> simp [u₁, MvPolynomial.exponentCast_apply]
  have hexp2 : MvPolynomial.exponentCast u₂ = ![(0 : ℝ), (N : ℝ)] := by
    ext i; fin_cases i <;> simp [u₂, MvPolynomial.exponentCast_apply]
  have hpoly : F.newtonPolytope = convexHull ℝ {![(1 : ℝ), 0], ![(0 : ℝ), (N : ℝ)]} := by
    rw [MvPolynomial.newtonPolytope_def]; congr 1; ext x
    simp only [MvPolynomial.mem_exponentSupport_iff, hsupp, Finset.mem_insert,
      Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨u, rfl | rfl, rfl⟩; exacts [Or.inl hexp1, Or.inr hexp2],
      by rintro (rfl | rfl); exacts [⟨u₁, Or.inl rfl, hexp1⟩, ⟨u₂, Or.inr rfl, hexp2⟩]⟩
  refine ⟨hpoly, fun w ↦ ?_⟩; rw [amoeba_tentacleDirections_mvCharpoly, Set.mem_ofPred_eq,
    MvPolynomial.isEdgeOuterNormal_iff_exists_two_support]
  have hd1 (v : Fin 2 → ℝ) : dotProduct v (MvPolynomial.exponentCast u₁) = v 0 := by
    rw [hexp1]; simp [dotProduct, Fin.sum_univ_two]
  have hd2 (v : Fin 2 → ℝ) : dotProduct v (MvPolynomial.exponentCast u₂) = (N : ℝ) * v 1 := by
    rw [hexp2]; simp [dotProduct, Fin.sum_univ_two, mul_comm]
  have hmax (v : Fin 2 → ℝ) : F.maxLinearPairing v = max (v 0) ((N : ℝ) * v 1) := by
    refine le_antisymm ?_ (max_le
      (hd1 v ▸ MvPolynomial.dotProduct_le_maxLinearPairing_of_mem_support (hsupp ▸ by simp) v)
      (hd2 v ▸ MvPolynomial.dotProduct_le_maxLinearPairing_of_mem_support (hsupp ▸ by simp) v))
    obtain ⟨u, hu, hdu⟩ :=
      MvPolynomial.exists_mem_support_dotProduct_eq_maxLinearPairing (mvCharpoly_ne_zero _) v
    rw [← hdu]; rw [hsupp] at hu; rcases (by simpa using hu : u = u₁ ∨ u = u₂) with rfl | rfl
    exacts [(hd1 v).trans_le (le_max_left _ _), (hd2 v).trans_le (le_max_right _ _)]
  refine ⟨fun ⟨hw_ne, a, ha, b, hb, hab, hda, hdb⟩ ↦ ?_, ?_⟩
  · rw [hsupp] at ha hb; have heq := hda.trans hdb.symm; have h0N : w 0 = (N : ℝ) * w 1 := by
      rcases (by simpa using ha : a = u₁ ∨ a = u₂) with rfl | rfl <;>
        rcases (by simpa using hb : b = u₁ ∨ b = u₂) with rfl | rfl <;>
        first | exact absurd rfl hab | simpa [hd1, hd2] using heq |
          simpa [hd1, hd2] using heq.symm
    have hw1_ne : w 1 ≠ 0 := fun h10 ↦ hw_ne (by ext i; fin_cases i <;> simp [h0N, h10])
    rcases lt_or_gt_of_ne hw1_ne with hlt | hgt
    · exact Or.inr ⟨-w 1, neg_pos.mpr hlt, by ext i; fin_cases i <;> simp [h0N]; ring⟩
    · exact Or.inl ⟨w 1, hgt, by ext i; fin_cases i <;> simp [h0N]; ring⟩
  · have hmk (v : Fin 2 → ℝ) (hv : v ≠ 0) (h0N : v 0 = (N : ℝ) * v 1) :
        v ≠ 0 ∧ ∃ a ∈ F.support, ∃ b ∈ F.support, a ≠ b ∧
          dotProduct v (MvPolynomial.exponentCast a) = F.maxLinearPairing v ∧
          dotProduct v (MvPolynomial.exponentCast b) = F.maxLinearPairing v :=
      ⟨hv, u₁, by rw [hsupp]; simp, u₂, by rw [hsupp]; simp, hu₁₂,
        by rw [hd1, hmax, h0N, max_self], by rw [hd2, hmax, h0N, max_self]⟩
    rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) <;>
      exact hmk _ (fun h ↦ hc.ne' (by simpa using congrFun h 1)) (by simp [mul_comm])

/-- At `ε = 0`, `t₁ = γ₁ ≠ 0`, and `t₂ = γ₂ ≠ 0` (`N ≥ 2`), eigenvalue `0` of
`nonReciprocalSSHOpenMatrix N γ₁ γ₂ γ₁ γ₂` has algebraic multiplicity `N`, while its geometric
multiplicity is `1` with kernel spanned by `Pi.single ⟨N - 1, _⟩ 1`. -/
theorem nhse_edge_collapse_nonReciprocalSSH_at_ep {N : ℕ} (hN : 2 ≤ N) {γ₁ γ₂ : ℂ}
    (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    let B := nonReciprocalSSHOpenMatrix N γ₁ γ₂ γ₁ γ₂
    let e : Fin N → ℂ := Pi.single (⟨N - 1, by omega⟩ : Fin N) 1
    B.charpoly.rootMultiplicity 0 = N ∧
    {v : Fin N → ℂ | B.mulVec v = 0} = (Submodule.span ℂ {e} : Set (Fin N → ℂ)) ∧
    LinearMap.ker (Matrix.mulVecLin B) = Submodule.span ℂ {e} ∧
    Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin B)) = 1 := by
  intro B e; let i_last : Fin N := ⟨N - 1, by omega⟩
  have halg : B.charpoly.rootMultiplicity 0 = N := by
    dsimp only [B]; rw [charpoly_nonReciprocalSSHOpenMatrix_at_ep,
      Polynomial.rootMultiplicity_eq_natTrailingDegree', Polynomial.natTrailingDegree_X_pow]
  have hker_iff (v : Fin N → ℂ) : B.mulVec v = 0 ↔ v = v i_last • e := by
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · ext k; by_cases hkl : k = i_last
      · subst hkl; simp [e, i_last]
      · have hk_lt : k.val + 1 < N := by
          have := k.isLt; have : k.val ≠ N - 1 := fun h ↦ hkl (Fin.ext h); omega
        have hrow := congrFun hv ⟨k.val + 1, hk_lt⟩
        rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single k] at hrow
        · have hBk : B ⟨k.val + 1, hk_lt⟩ k = if Even k.val then 2 * γ₁ else 2 * γ₂ := by
            dsimp only [B]; rw [nonReciprocalSSHOpenMatrix_apply]; dsimp only []
            rw [ite_eq_right_iff.mpr (by omega), two_mul, two_mul]; simp
          have hBk_ne : B ⟨k.val + 1, hk_lt⟩ k ≠ 0 := by
            rw [hBk]; split_ifs <;> exact mul_ne_zero two_ne_zero (by assumption)
          simp [(mul_eq_zero.mp hrow).resolve_left hBk_ne, e, i_last, Pi.single_eq_of_ne hkl]
        · intro j _ hjk; have hj_ne : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
          rw [show B ⟨k.val + 1, hk_lt⟩ j = 0 by
            dsimp only [B]; rw [nonReciprocalSSHOpenMatrix_apply]; dsimp only []
            by_cases h1 : k.val + 1 + 1 = j.val <;> simp [h1, hj_ne], zero_mul]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [hv]; ext k; rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ ↦ ?_; by_cases hj : j = i_last
      · subst hj; have := k.isLt; have hk_ne : N - 1 + 1 ≠ k.val := by omega
        rw [show B k i_last = 0 by
          dsimp only [B, i_last]; rw [nonReciprocalSSHOpenMatrix_apply]; dsimp only []
          by_cases h1 : k.val + 1 = N - 1 <;> simp [h1, hk_ne], zero_mul]
      · simp [e, i_last, Pi.single_eq_of_ne hj]
  have hker_lin : LinearMap.ker (Matrix.mulVecLin B) = Submodule.span ℂ {e} := by
    ext v; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hker_iff, Submodule.mem_span_singleton]
    exact ⟨fun hv ↦ ⟨v i_last, hv.symm⟩, fun ⟨c, hc⟩ ↦ by rw [← hc]; simp [e, i_last]⟩
  have hset : {v : Fin N → ℂ | B.mulVec v = 0} = (Submodule.span ℂ {e} : Set (Fin N → ℂ)) := by
    ext v; rw [Set.mem_ofPred_eq, ← Matrix.mulVecLin_apply, ← LinearMap.mem_ker, hker_lin,
      SetLike.mem_coe]
  have he_ne : e ≠ 0 := fun h0 ↦ by have := congrFun h0 i_last; simp [e, i_last] at this
  exact ⟨halg, hset, hker_lin, by rw [hker_lin, finrank_span_singleton he_ne]⟩

end Papers.arxiv_2301_13485
