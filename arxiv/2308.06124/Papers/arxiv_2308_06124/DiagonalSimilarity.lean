module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Bryn Davies,
   Erik Orvehed Hiltunen, Ping Liu, "Stability of the non-Hermitian skin effect",
   arXiv:2308.06124 (v1), https://arxiv.org/abs/2308.06124. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06124.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Diagonal Similarity and Characteristic Polynomial Invariance

This module establishes the diagonal similarity between the non-Hermitian corner-perturbed
tridiagonal matrices `T_N^{(a, b)}`, `\widehat{T}_N^{(a, b)}` and their real symmetric
tridiagonal counterparts `symTridiagCorner`, `perturbedSymTridiagCorner` from Section 3 of Ammari,
Barandun, Davies, Hiltunen, and Liu (`arXiv:2308.06124v1`).

## Main declarations

- `Papers.arxiv_2308_06124.charpoly_diagConj`: characteristic polynomial invariance under
  invertible diagonal conjugation.
- `Papers.arxiv_2308_06124.charpoly_cornerPerturbedToeplitz_eq` and
  `Papers.arxiv_2308_06124.charpoly_perturbedCornerToeplitz_eq`: characteristic polynomial
  invariance under diagonal similarity to `symTridiagCorner` and `perturbedSymTridiagCorner`.
- `Papers.arxiv_2308_06124.isRoot_charpoly_cornerPerturbedToeplitz_iff`,
  `Papers.arxiv_2308_06124.isRoot_charpoly_perturbedCornerToeplitz_iff`,
  `Papers.arxiv_2308_06124.isRoot_complex_charpoly_cornerPerturbedToeplitz_iff`, and
  `Papers.arxiv_2308_06124.isRoot_complex_charpoly_perturbedCornerToeplitz_iff`:
  characterization of real and complex eigenvalues of `T_N^{(a, b)}` and `\widehat{T}_N^{(a, b)}`
  as sorted real Hermitian eigenvalues.

## Source correspondence

- `\label{thm:eigenvaluestability0}` (realness and characteristic polynomial invariance):
  `charpoly_cornerPerturbedToeplitz_eq`, `charpoly_perturbedCornerToeplitz_eq`,
  `isRoot_charpoly_cornerPerturbedToeplitz_iff`,
  `isRoot_charpoly_perturbedCornerToeplitz_iff`,
  `isRoot_complex_charpoly_cornerPerturbedToeplitz_iff`,
  `isRoot_complex_charpoly_perturbedCornerToeplitz_iff`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2308_06124

private lemma diagConj_apply {N : ℕ} (d : Fin N → ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) :
    (Matrix.diagonal d * M * Matrix.diagonal (fun k ↦ (d k)⁻¹)) i j =
      d i * M i j * (d j)⁻¹ := by
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

/-- Similarity by an invertible diagonal matrix preserves the characteristic polynomial. -/
theorem charpoly_diagConj {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) {d : Fin N → ℝ}
    (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d * M * Matrix.diagonal (fun i ↦ (d i)⁻¹)).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm]
  have hassoc :
      (Matrix.diagonal fun i ↦ (d i)⁻¹) * (Matrix.diagonal d * M) =
        ((Matrix.diagonal fun i ↦ (d i)⁻¹) * Matrix.diagonal d) * M :=
    (Matrix.mul_assoc _ _ _).symm
  rw [hassoc, Matrix.diagonal_mul_diagonal]
  have h1 : Matrix.diagonal (fun i ↦ (d i)⁻¹ * d i) = (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (hd i)]
    · simp [hij]
  rw [h1, Matrix.one_mul]

/-- Diagonal similarity between `symTridiagCorner N η α β a b` and
`cornerPerturbedToeplitz N η α β a b` when `0 < η * β`. -/
theorem charpoly_cornerPerturbedToeplitz_eq (N : ℕ) {η α β a b : ℝ} (hηβ : 0 < η * β) :
    (cornerPerturbedToeplitz N η α β a b).charpoly =
      (symTridiagCorner N η α β a b).charpoly := by
  have hβ : β ≠ 0 := right_ne_zero_of_mul (ne_of_gt hηβ)
  have hdiv_nonneg : 0 ≤ η / β := by
    rcases mul_nonneg_iff.mp (le_of_lt hηβ) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_nonneg h1 h2
    · rw [← neg_div_neg_eq]
      exact div_nonneg (neg_nonneg.mpr h1) (neg_nonneg.mpr h2)
  set r : ℝ := if 0 < β then Real.sqrt (η / β) else -Real.sqrt (η / β)
  have hr_ne : r ≠ 0 := by
    dsimp [r]
    have hpos_div : 0 < η / β := by
      rcases lt_trichotomy 0 β with hβp | rfl | hβn
      · exact div_pos (by nlinarith) hβp
      · exact absurd rfl hβ
      · rw [← neg_div_neg_eq]
        exact div_pos (by nlinarith) (neg_pos.mpr hβn)
    split_ifs
    · exact ne_of_gt (Real.sqrt_pos.mpr hpos_div)
    · exact neg_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos_div))
  have hr_sq : r ^ 2 = η / β := by
    dsimp [r]
    split_ifs <;> simp [Real.sq_sqrt hdiv_nonneg]
  have hβr : β * r = Real.sqrt (η * β) := by
    dsimp [r]
    split_ifs with hβp
    · have hηp : 0 < η := by nlinarith
      rw [Real.sqrt_div (le_of_lt hηp), Real.sqrt_mul (le_of_lt hηp)]
      have hsq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt (le_of_lt hβp)
      have hsβ : Real.sqrt β ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hβp)
      calc β * (Real.sqrt η / Real.sqrt β)
          = (Real.sqrt β * Real.sqrt β) * (Real.sqrt η / Real.sqrt β) := by rw [hsq]
        _ = Real.sqrt η * Real.sqrt β := by field_simp
    · have hβn : β < 0 := lt_of_le_of_ne (le_of_not_gt hβp) hβ
      have hηn : η < 0 := by nlinarith
      have hdiv_eq : η / β = (-η) / (-β) := (neg_div_neg_eq η β).symm
      have hprod_eq : η * β = (-η) * (-β) := (neg_mul_neg η β).symm
      rw [hdiv_eq, hprod_eq, Real.sqrt_div (by linarith), Real.sqrt_mul (by linarith)]
      have hβ_eq : β = -(Real.sqrt (-β) * Real.sqrt (-β)) := by
        rw [Real.mul_self_sqrt (by linarith : 0 ≤ -β)]; ring
      have hsβ : Real.sqrt (-β) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
      calc β * -(Real.sqrt (-η) / Real.sqrt (-β))
          = -(Real.sqrt (-β) * Real.sqrt (-β)) * -(Real.sqrt (-η) / Real.sqrt (-β)) := by
            nth_rw 1 [hβ_eq]
        _ = Real.sqrt (-η) * Real.sqrt (-β) := by field_simp
  have hηr : η * r⁻¹ = Real.sqrt (η * β) := by
    have hη_eq : η = β * r ^ 2 := by rw [hr_sq]; exact (mul_div_cancel₀ η hβ).symm
    calc η * r⁻¹ = β * r ^ 2 * r⁻¹ := by rw [hη_eq]
      _ = β * r := by field_simp
      _ = Real.sqrt (η * β) := hβr
  let d : Fin N → ℝ := fun i ↦ r ^ i.1
  have hd : ∀ i, d i ≠ 0 := fun i ↦ pow_ne_zero i.1 hr_ne
  rw [← charpoly_diagConj (symTridiagCorner N η α β a b) hd]
  congr 1
  ext i j
  rw [diagConj_apply, symTridiagCorner_apply, cornerPerturbedToeplitz_apply]
  dsimp only [d]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hdi : r ^ i.1 ≠ 0 := hd i
    field_simp
  · simp only [hij, ↓reduceIte]
    by_cases h1 : i.1 = j.1 + 1
    · have hpow : r ^ i.1 = r ^ (j.1 + 1) := by rw [h1]
      rw [hpow, pow_succ, ← hηr]
      have hrj : r ^ j.1 ≠ 0 := pow_ne_zero j.1 hr_ne
      split_ifs
      all_goals first | (field_simp; done) | exfalso; omega
    · by_cases h2 : i.1 + 1 = j.1
      · have hpow : r ^ j.1 = r ^ (i.1 + 1) := by rw [← h2]
        rw [hpow, pow_succ, ← hβr]
        have hri : r ^ i.1 ≠ 0 := pow_ne_zero i.1 hr_ne
        split_ifs
        all_goals first | (field_simp; done) | exfalso; omega
      · simp only [h1, h2, or_self, ↓reduceIte, mul_zero, zero_mul]

private noncomputable def perturbedDiagScale (N : ℕ) (η β : ℝ)
    (εη εβ : Fin N → ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 =>
      if hm : m + 1 < N then
        perturbedDiagScale N η β εη εβ m *
          (Real.sqrt ((β + εβ ⟨m, by omega⟩) * (η + εη ⟨m + 1, hm⟩)) /
            (β + εβ ⟨m, by omega⟩))
      else 1

private lemma perturbedDiagScale_ne_zero {N : ℕ} {η β : ℝ} {εη εβ : Fin N → ℝ}
    (hpos : ∀ j : Fin (N - 1),
      0 < (β + εβ ⟨j.1, by omega⟩) * (η + εη ⟨j.1 + 1, by omega⟩)) (m : ℕ) :
    perturbedDiagScale N η β εη εβ m ≠ 0 := by
  induction m with
  | zero => simp [perturbedDiagScale]
  | succ m ih =>
      simp only [perturbedDiagScale]
      split_ifs with hm
      · have hp := hpos ⟨m, by omega⟩
        have hβne : β + εβ ⟨m, by omega⟩ ≠ 0 := left_ne_zero_of_mul (ne_of_gt hp)
        have hsqne : Real.sqrt ((β + εβ ⟨m, by omega⟩) * (η + εη ⟨m + 1, hm⟩)) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr hp)
        exact mul_ne_zero ih (div_ne_zero hsqne hβne)
      · exact one_ne_zero

/-- Diagonal similarity between `perturbedSymTridiagCorner N η α β a b εη εα εβ` and
`perturbedCornerToeplitz N η α β a b εη εα εβ` when each off-diagonal product
`(β + ε_{β, j}) * (η + ε_{η, j + 1})` is strictly positive. -/
theorem charpoly_perturbedCornerToeplitz_eq (N : ℕ) (η α β a b : ℝ)
    (εη εα εβ : Fin N → ℝ)
    (hpos : ∀ j : Fin (N - 1),
      0 < (β + εβ ⟨j.1, by omega⟩) * (η + εη ⟨j.1 + 1, by omega⟩)) :
    (perturbedCornerToeplitz N η α β a b εη εα εβ).charpoly =
      (perturbedSymTridiagCorner N η α β a b εη εα εβ).charpoly := by
  let d : Fin N → ℝ := fun i ↦ perturbedDiagScale N η β εη εβ i.1
  have hd : ∀ i, d i ≠ 0 := fun i ↦ perturbedDiagScale_ne_zero hpos i.1
  rw [← charpoly_diagConj (perturbedSymTridiagCorner N η α β a b εη εα εβ) hd]
  congr 1
  ext i j
  rw [diagConj_apply, perturbedSymTridiagCorner_apply, perturbedCornerToeplitz_apply]
  dsimp only [d]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hdi : perturbedDiagScale N η β εη εβ i.1 ≠ 0 := hd i
    field_simp
  · simp only [hij, ↓reduceIte]
    by_cases h1 : i.1 = j.1 + 1
    · have hjN : j.1 + 1 < N := by omega
      have hfin_eq : (⟨j.1 + 1, hjN⟩ : Fin N) = i := Fin.ext h1.symm
      have hscale : perturbedDiagScale N η β εη εβ i.1 =
          perturbedDiagScale N η β εη εβ j.1 *
            (Real.sqrt ((β + εβ j) * (η + εη i)) / (β + εβ j)) := by
        rw [show perturbedDiagScale N η β εη εβ i.1 =
          perturbedDiagScale N η β εη εβ (j.1 + 1) by rw [h1]]
        simp only [perturbedDiagScale, hjN, ↓reduceDIte, hfin_eq]
      have hp := hpos ⟨j.1, by omega⟩
      have hp' : 0 < (β + εβ j) * (η + εη i) := by
        have h1' : (⟨j.1, j.2⟩ : Fin N) = j := rfl
        rw [← h1', ← hfin_eq]; exact hp
      have hβne : β + εβ j ≠ 0 := left_ne_zero_of_mul (ne_of_gt hp')
      have hsq_sq : (Real.sqrt ((β + εβ j) * (η + εη i))) ^ 2 =
          (β + εβ j) * (η + εη i) := Real.sq_sqrt (le_of_lt hp')
      have hd_j : perturbedDiagScale N η β εη εβ j.1 ≠ 0 :=
        perturbedDiagScale_ne_zero hpos j.1
      rw [hscale]
      simp only [h1, ↓reduceIte]
      field_simp
      rw [mul_comm (η + εη i) (β + εβ j), hsq_sq]
    · by_cases h2 : i.1 + 1 = j.1
      · have hiN : i.1 + 1 < N := by omega
        have hfin_eq : (⟨i.1 + 1, hiN⟩ : Fin N) = j := Fin.ext h2
        have hscale : perturbedDiagScale N η β εη εβ j.1 =
            perturbedDiagScale N η β εη εβ i.1 *
              (Real.sqrt ((β + εβ i) * (η + εη j)) / (β + εβ i)) := by
          rw [show perturbedDiagScale N η β εη εβ j.1 =
            perturbedDiagScale N η β εη εβ (i.1 + 1) by rw [← h2]]
          simp only [perturbedDiagScale, hiN, ↓reduceDIte, hfin_eq]
        have hp := hpos ⟨i.1, by omega⟩
        have hp' : 0 < (β + εβ i) * (η + εη j) := by
          have h1' : (⟨i.1, i.2⟩ : Fin N) = i := rfl
          rw [← h1', ← hfin_eq]; exact hp
        have hβne : β + εβ i ≠ 0 := left_ne_zero_of_mul (ne_of_gt hp')
        have hsqne : Real.sqrt ((β + εβ i) * (η + εη j)) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr hp')
        have hd_i : perturbedDiagScale N η β εη εβ i.1 ≠ 0 :=
          perturbedDiagScale_ne_zero hpos i.1
        rw [hscale]
        simp only [h1, h2, ↓reduceIte]
        field_simp
      · simp only [h1, h2, ↓reduceIte, mul_zero, zero_mul]

private lemma isHermitian_charpoly_eq_prod_eigenvalues₀ {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) :
    M.charpoly = ∏ k : Fin N,
      (Polynomial.X -
        Polynomial.C (hM.eigenvalues₀ (Fin.cast (@Fintype.card_fin N).symm k))) := by
  rw [hM.charpoly_eq]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  refine (Fintype.prod_equiv ((Fin.castOrderIso (@Fintype.card_fin N).symm).toEquiv.trans e)
    (fun k : Fin N ↦
      Polynomial.X - Polynomial.C (hM.eigenvalues₀ (Fin.cast (@Fintype.card_fin N).symm k)))
    (fun i : Fin N ↦ Polynomial.X - Polynomial.C (hM.eigenvalues i))
    fun k ↦ ?_).symm
  change Polynomial.X - Polynomial.C (hM.eigenvalues₀ (Fin.cast (@Fintype.card_fin N).symm k)) =
    Polynomial.X -
      Polynomial.C (hM.eigenvalues₀ (e.symm (e (Fin.cast (@Fintype.card_fin N).symm k))))
  rw [Equiv.symm_apply_apply]

private lemma isHermitian_charpoly_isRoot_iff {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) (μ : ℝ) :
    M.charpoly.IsRoot μ ↔
      ∃ k : Fin N, hM.eigenvalues₀ (Fin.cast (@Fintype.card_fin N).symm k) = μ := by
  rw [isHermitian_charpoly_eq_prod_eigenvalues₀ hM, Polynomial.isRoot_prod]
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero, Finset.mem_univ, true_and]
  exact exists_congr fun k ↦ eq_comm

private lemma isHermitian_complex_charpoly_isRoot_iff {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) (μ : ℂ) :
    (M.map Complex.ofRealHom).charpoly.IsRoot μ ↔
      ∃ k : Fin N, (hM.eigenvalues₀ (Fin.cast (@Fintype.card_fin N).symm k) : ℂ) = μ := by
  rw [Matrix.charpoly_map, isHermitian_charpoly_eq_prod_eigenvalues₀ hM, Polynomial.map_prod,
    Polynomial.isRoot_prod]
  simp only [Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero, Finset.mem_univ,
    true_and]
  exact exists_congr fun k ↦ by
    change μ = (hM.eigenvalues₀ (Fin.cast (@Fintype.card_fin N).symm k) : ℂ) ↔
      (hM.eigenvalues₀ (Fin.cast (@Fintype.card_fin N).symm k) : ℂ) = μ
    exact eq_comm

/-- Every root of `(cornerPerturbedToeplitz N η α β a b).charpoly` is real and coincides with
one of the sorted Hermitian eigenvalues
`(isHermitian_symTridiagCorner N η α β a b).eigenvalues₀`. -/
theorem isRoot_charpoly_cornerPerturbedToeplitz_iff (N : ℕ) {η α β a b : ℝ} (hηβ : 0 < η * β)
    (μ : ℝ) :
    (cornerPerturbedToeplitz N η α β a b).charpoly.IsRoot μ ↔
      ∃ k : Fin N,
        (isHermitian_symTridiagCorner N η α β a b).eigenvalues₀
          (Fin.cast (@Fintype.card_fin N).symm k) = μ := by
  rw [charpoly_cornerPerturbedToeplitz_eq N hηβ]
  exact isHermitian_charpoly_isRoot_iff (isHermitian_symTridiagCorner N η α β a b) μ

/-- Every complex root of `(cornerPerturbedToeplitz N η α β a b).map Complex.ofRealHom` is real
and coincides with one of the sorted Hermitian eigenvalues
`(isHermitian_symTridiagCorner N η α β a b).eigenvalues₀`. -/
theorem isRoot_complex_charpoly_cornerPerturbedToeplitz_iff (N : ℕ) {η α β a b : ℝ}
    (hηβ : 0 < η * β) (μ : ℂ) :
    ((cornerPerturbedToeplitz N η α β a b).map Complex.ofRealHom).charpoly.IsRoot μ ↔
      ∃ k : Fin N,
        ((isHermitian_symTridiagCorner N η α β a b).eigenvalues₀
          (Fin.cast (@Fintype.card_fin N).symm k) : ℂ) = μ := by
  rw [Matrix.charpoly_map, charpoly_cornerPerturbedToeplitz_eq N hηβ, ← Matrix.charpoly_map]
  exact isHermitian_complex_charpoly_isRoot_iff (isHermitian_symTridiagCorner N η α β a b) μ

/-- Every root of `(perturbedCornerToeplitz N η α β a b εη εα εβ).charpoly` is real and coincides
with one of the sorted Hermitian eigenvalues
`(isHermitian_perturbedSymTridiagCorner N η α β a b εη εα εβ).eigenvalues₀`. -/
theorem isRoot_charpoly_perturbedCornerToeplitz_iff (N : ℕ) (η α β a b : ℝ)
    (εη εα εβ : Fin N → ℝ)
    (hpos : ∀ j : Fin (N - 1),
      0 < (β + εβ ⟨j.1, by omega⟩) * (η + εη ⟨j.1 + 1, by omega⟩))
    (μ : ℝ) :
    (perturbedCornerToeplitz N η α β a b εη εα εβ).charpoly.IsRoot μ ↔
      ∃ k : Fin N,
        (isHermitian_perturbedSymTridiagCorner N η α β a b εη εα εβ).eigenvalues₀
          (Fin.cast (@Fintype.card_fin N).symm k) = μ := by
  rw [charpoly_perturbedCornerToeplitz_eq N η α β a b εη εα εβ hpos]
  exact isHermitian_charpoly_isRoot_iff
    (isHermitian_perturbedSymTridiagCorner N η α β a b εη εα εβ) μ

/-- Every complex root of `(perturbedCornerToeplitz N η α β a b εη εα εβ).map Complex.ofRealHom`
is real and coincides with one of the sorted Hermitian eigenvalues
`(isHermitian_perturbedSymTridiagCorner N η α β a b εη εα εβ).eigenvalues₀`. -/
theorem isRoot_complex_charpoly_perturbedCornerToeplitz_iff (N : ℕ) (η α β a b : ℝ)
    (εη εα εβ : Fin N → ℝ)
    (hpos : ∀ j : Fin (N - 1),
      0 < (β + εβ ⟨j.1, by omega⟩) * (η + εη ⟨j.1 + 1, by omega⟩))
    (μ : ℂ) :
    ((perturbedCornerToeplitz N η α β a b εη εα εβ).map Complex.ofRealHom).charpoly.IsRoot μ ↔
      ∃ k : Fin N,
        ((isHermitian_perturbedSymTridiagCorner N η α β a b εη εα εβ).eigenvalues₀
          (Fin.cast (@Fintype.card_fin N).symm k) : ℂ) = μ := by
  rw [Matrix.charpoly_map, charpoly_perturbedCornerToeplitz_eq N η α β a b εη εα εβ hpos,
    ← Matrix.charpoly_map]
  exact isHermitian_complex_charpoly_isRoot_iff
    (isHermitian_perturbedSymTridiagCorner N η α β a b εη εα εβ) μ

end Papers.arxiv_2308_06124
