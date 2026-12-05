module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Bryn Davies,
   Erik Orvehed Hiltunen, Thea Kosche, Ping Liu, "Exponentially localised interface eigenmodes
   in finite chains of resonators", arXiv:2312.09667 (v1), https://arxiv.org/abs/2312.09667.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09667.ChebyshevMonotonicity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Block-Cut Characteristic Polynomial and Submatrix Spectral Absence

This module formalizes Section 5.1 equations `(5.1)`–`(5.2)` and the Section 5.2 submatrix
spectral absence in `Γ` for arXiv:2312.09667v1 under standard Lean axioms:

- Absence of eigenvalues of the `(2m) × (2m)` corner-perturbed sub-block
  `evenTwoToeplitz m (beta2 s₂) 0 α β₁ β₂` (and its mirror `evenTwoToeplitz m 0 (beta2 s₂) ...`)
  inside the asymptotic spectral gap `Γ = (2 / s₂, 2 / s₁)`.
- Exact `(4m + 1) × (4m + 1)` Laplace/block-cut identity `(5.1)` and `(5.2)` expressing
  `(defectCapacitanceMatrix m s₁ s₂).charpoly` in `ℝ[X]` as a product of
  `(evenTwoToeplitz m (beta2 s₂) 0 α β₁ β₂).charpoly` and the explicit gap polynomial factor.
-/

public section

namespace Papers.arxiv_2312_09667

open Matrix Polynomial

/-- Reversal symmetry relating `evenTwoToeplitz m 0 b` and `evenTwoToeplitz m b 0` by
antidiagonal conjugation. -/
theorem evenTwoToeplitz_zero_right_eq_conj (m : ℕ) (b α β₁ β₂ : ℝ) :
    evenTwoToeplitz m 0 b α β₁ β₂ =
      antiDiagMatrix (2 * m) * evenTwoToeplitz m b 0 α β₁ β₂ * antiDiagMatrix (2 * m) := by
  rw [antiDiagMatrix_mul_mul]
  ext i j; have hi := i.2; have hj := j.2
  simp only [Matrix.submatrix_apply, evenTwoToeplitz_apply, Fin.ext_iff, Fin.val_rev]
  by_cases hij : i.1 = j.1
  · simp only [hij, ↓reduceIte]
    have h0 : (2 * m - (j.1 + 1) = 0) ↔ j.1 + 1 = 2 * m := by omega
    have h1 : (2 * m - (j.1 + 1) + 1 = 2 * m) ↔ j.1 = 0 := by omega
    simp [h0, h1]
  · have hrev_ne : 2 * m - (i.1 + 1) ≠ 2 * m - (j.1 + 1) := by omega
    simp only [hij, hrev_ne, ↓reduceIte]
    by_cases hc12 : i.1 + 1 = j.1
    · have hL12 : 2 * m - (j.1 + 1) + 1 = 2 * m - (i.1 + 1) := by omega
      have hL21 : ¬ (2 * m - (i.1 + 1) + 1 = 2 * m - (j.1 + 1)) := by omega
      have hev : Even (2 * m - (j.1 + 1)) ↔ Even i.1 := by rw [Nat.even_iff, Nat.even_iff]; omega
      simp only [eq_true hc12, eq_false hL21, eq_true hL12, ↓reduceIte, hev]
    · by_cases hc21 : j.1 + 1 = i.1
      · have hL21 : 2 * m - (i.1 + 1) + 1 = 2 * m - (j.1 + 1) := by omega
        have hev : Even (2 * m - (i.1 + 1)) ↔ Even j.1 := by
          rw [Nat.even_iff, Nat.even_iff]; omega
        simp only [eq_false hc12, eq_true hc21, eq_true hL21, ↓reduceIte, hev]
      · have hL12 : ¬ (2 * m - (j.1 + 1) + 1 = 2 * m - (i.1 + 1)) := by omega
        have hL21 : ¬ (2 * m - (i.1 + 1) + 1 = 2 * m - (j.1 + 1)) := by omega
        simp only [eq_false hc12, eq_false hc21, eq_false hL21, eq_false hL12, ↓reduceIte]

/-- `evenTwoToeplitz m 0 b` and `evenTwoToeplitz m b 0` have the same characteristic
polynomial. -/
theorem evenTwoToeplitz_zero_right_charpoly (m : ℕ) (b α β₁ β₂ : ℝ) :
    (evenTwoToeplitz m 0 b α β₁ β₂).charpoly =
      (evenTwoToeplitz m b 0 α β₁ β₂).charpoly := by
  rw [evenTwoToeplitz_zero_right_eq_conj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    antiDiagMatrix_mul_self, Matrix.one_mul]

/-- For `1 ≤ m` and `0 < s₁ < s₂`, the `(2m) × (2m)` corner-perturbed matrix
`evenTwoToeplitz m (beta2 s₂) 0 α β₁ β₂` has no eigenvalues in the asymptotic spectral gap
`Γ = (2 / s₂, 2 / s₁)`. -/
theorem evenTwoToeplitz_a_zero_not_root_on_gap {m : ℕ} (hm : 1 ≤ m) {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) {lam : ℝ} (hlam : lam ∈ asymptoticSpectralGap s₁ s₂) :
    (evenTwoToeplitz m (beta2 s₂) 0 (alphaParam s₁ s₂) (beta1 s₁) (beta2 s₂)).charpoly.eval lam ≠
      0 := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  set α := alphaParam s₁ s₂
  set β₁ := beta1 s₁
  set β₂ := beta2 s₂
  have hβ₁ : β₁ ≠ 0 := by simp [β₁, beta1_apply, hs₁.ne']
  have hβ₂ : β₂ ≠ 0 := by simp [β₂, beta2_apply, hs₂.ne']
  have hβ₁_neg : β₁ < 0 := by simp [β₁, beta1_apply, hs₁]
  have hβ₂_neg : β₂ < 0 := by simp [β₂, beta2_apply, hs₂]
  have hβ₁₂ : β₁ < β₂ := by
    simp only [β₁, β₂, beta1_apply, beta2_apply, neg_lt_neg_iff]
    exact inv_strictAnti₀ hs₁ hs₁₂
  rw [asymptoticSpectralGap_eq hs₁ hs₁₂, Set.mem_Ioo] at hlam
  have hlam_Icc : lam ∈ Set.Icc 0 (2 / s₁ + 2 / s₂) :=
    ⟨(by positivity : (0 : ℝ) ≤ 2 / s₂).trans hlam.1.le,
      hlam.2.le.trans (by linarith [show 0 < 2 / s₂ by positivity])⟩
  have hgap := (yMap_defect_gap_iff hs₁ hs₁₂ hlam_Icc).2
  rw [asymptoticSpectralGap_eq hs₁ hs₁₂] at hgap
  set y := yMap β₁ β₂ (lam - α)
  have hy : y < -1 := hgap.mpr hlam
  have hUm_ne : (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval y ≠ 0 :=
    chebyshevU_ne_zero_of_one_le_abs m (by rw [abs_of_neg (by linarith)]; linarith)
  rw [eval_charpoly_evenTwoToeplitz hm β₂ 0 α hβ₁ hβ₂ lam]
  simp only [add_zero, mul_zero, zero_mul, add_zero]
  set z := lam - α
  have hz_lo : β₁ - β₂ < z := by
    simp only [z, α, β₁, β₂, alphaParam_apply, beta1_apply, beta2_apply]
    linarith [show 2 * s₂⁻¹ < lam by simpa [div_eq_mul_inv] using hlam.1]
  have hz_hi : z < β₂ - β₁ := by
    simp only [z, α, β₁, β₂, alphaParam_apply, beta1_apply, beta2_apply]
    linarith [show lam < 2 * s₁⁻¹ by simpa [div_eq_mul_inv] using hlam.2]
  have hUm_pow : (β₁ * β₂) ^ (m : ℤ) = (β₁ * β₂) ^ ((m : ℤ) - 1) * (β₁ * β₂) := by
    rw [← zpow_add_one₀ (mul_ne_zero hβ₁ hβ₂)]; congr 1; omega
  have hfactor : (β₁ * β₂) ^ (m : ℤ) * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval y +
      (β₂ * (α - lam) + β₂ ^ 2) *
        ((β₁ * β₂) ^ ((m : ℤ) - 1) * (Polynomial.Chebyshev.U ℝ ((m : ℤ) - 1)).eval y) =
      (β₁ * β₂) ^ ((m : ℤ) - 1) * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval y *
        (β₁ * β₂ + (-β₂ * z + β₂ ^ 2) *
          ((Polynomial.Chebyshev.U ℝ ((m : ℤ) - 1)).eval y /
            (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval y)) := by
    rw [hUm_pow]
    have : α - lam = -z := by dsimp [z]; ring
    rw [this]; field_simp [hUm_ne]
  rw [hfactor]
  refine mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (mul_ne_zero hβ₁ hβ₂)) hUm_ne) ?_
  set R := (Polynomial.Chebyshev.U ℝ ((m : ℤ) - 1)).eval y /
    (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval y
  have hR := chebyshevU_ratio_mem_Ioo_of_lt_neg_one hm hy
  have hR_gt_neg_one : -1 < R := by
    have : (-1 : ℝ) < -(m : ℝ) / ((m : ℝ) + 1) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]; linarith
    linarith [hR.1]
  intro hzero
  have hden_ne : -β₂ * z + β₂ ^ 2 ≠ 0 := by
    intro h0
    have heq : β₁ * β₂ = 0 := by linear_combination hzero - R * h0
    exact mul_ne_zero hβ₁ hβ₂ heq
  have hL_eq_R : -β₁ * β₂ / (-β₂ * z + β₂ ^ 2) = R := by
    rw [div_eq_iff hden_ne]; linear_combination -hzero
  have hL_simp : -β₁ * β₂ / (-β₂ * z + β₂ ^ 2) = -β₁ / (β₂ - z) := by
    have hbz : β₂ - z ≠ 0 := fun h ↦ hden_ne (by linear_combination β₂ * h)
    rw [div_eq_div_iff hden_ne hbz]; ring
  rw [hL_simp] at hL_eq_R
  rcases lt_or_ge z β₂ with hlt | hge
  · have hL_pos : 0 < -β₁ / (β₂ - z) := div_pos (by linarith) (by linarith)
    linarith [hR.2]
  · have hgt : β₂ < z := lt_of_le_of_ne hge fun h ↦ hden_ne (by rw [← h]; ring)
    have hL_lt : -β₁ / (β₂ - z) < -1 := by
      rw [div_lt_iff_of_neg (by linarith)]; nlinarith
    linarith

private theorem tridiagStepMatrix_charpoly_succ_succ {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (γ : ℝ)
    (hrow : ∀ j : Fin (n + 2), j.1 < n → M (Fin.last (n + 1)) j = 0)
    (hcol : ∀ i : Fin (n + 2), i.1 < n → M i (Fin.last (n + 1)) = 0)
    (hsub : M (Fin.last (n + 1)) ⟨n, by omega⟩ = γ)
    (hsup : M ⟨n, by omega⟩ (Fin.last (n + 1)) = γ) :
    M.charpoly =
      (X - C (M (Fin.last (n + 1)) (Fin.last (n + 1)))) *
        (M.submatrix Fin.castSucc Fin.castSucc).charpoly -
      C (γ ^ 2) *
        (M.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc)).charpoly := by
  classical
  have hcharm_sub : ∀ {m : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (f : Fin m ↪ Fin (n + 2)),
      A.charmatrix.submatrix f f = (A.submatrix f f).charmatrix := fun A f ↦ by
    ext i j : 2
    by_cases hij : i = j
    · subst hij; simp [Matrix.charmatrix_apply_eq]
    · simp [Matrix.charmatrix_apply_ne _ _ _ hij,
        Matrix.charmatrix_apply_ne _ _ _ (fun h ↦ hij (f.injective h))]
  change M.charmatrix.det = _
  rw [Matrix.det_succ_row M.charmatrix (Fin.last (n + 1))]
  let j₀ : Fin (n + 2) := ⟨n, by omega⟩
  let j₁ : Fin (n + 2) := Fin.last (n + 1)
  have hj₀₁ : j₀ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; simp [j₀, j₁] at this
  have hlast_succAbove : (Fin.last (n + 1)).succAbove = Fin.castSucc := Fin.succAbove_last
  rw [(Finset.sum_subset (Finset.subset_univ {j₀, j₁}) fun j _ hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hjlt : j.1 < n := by
        have := j.2
        have hne0 : j.1 ≠ n := fun h ↦ hj.1 (Fin.ext h)
        have hne1 : j.1 ≠ n + 1 := fun h ↦ hj.2 (Fin.ext h)
        omega
      have hjne : Fin.last (n + 1) ≠ j := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      rw [Matrix.charmatrix_apply_ne M (Fin.last (n + 1)) j hjne, hrow j hjlt,
        map_zero, neg_zero, mul_zero, zero_mul]).symm.trans (Finset.sum_pair hj₀₁)]
  have hpow1 : (-1 : ℝ[X]) ^ ((Fin.last (n + 1) : ℕ) + (j₁ : ℕ)) = 1 := by
    simp only [j₁, Fin.val_last]; exact Even.neg_one_pow ⟨n + 1, rfl⟩
  have hpow0 : (-1 : ℝ[X]) ^ ((Fin.last (n + 1) : ℕ) + (j₀ : ℕ)) = -1 := by
    simp only [j₀, Fin.val_last]; exact Odd.neg_one_pow ⟨n, by omega⟩
  have hsub1_det :
      (M.charmatrix.submatrix (Fin.last (n + 1)).succAbove j₁.succAbove).det =
        (M.submatrix Fin.castSucc Fin.castSucc).charpoly := by
    simp only [j₁, hlast_succAbove]
    change (M.charmatrix.submatrix Fin.castSuccEmb Fin.castSuccEmb).det =
      (M.submatrix Fin.castSuccEmb Fin.castSuccEmb).charmatrix.det
    rw [hcharm_sub]
  have hminor0 :
      (M.charmatrix.submatrix (Fin.last (n + 1)).succAbove j₀.succAbove).det =
        -C γ *
          (M.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc)).charpoly := by
    let B := M.charmatrix.submatrix (Fin.last (n + 1)).succAbove j₀.succAbove
    change B.det = _
    rw [Matrix.det_succ_column B (Fin.last n)]
    have hj0_last : j₀.succAbove (Fin.last n) = Fin.last (n + 1) :=
      Fin.ext (by simp [j₀, Fin.succAbove, Fin.lt_def])
    rw [Finset.sum_eq_single (Fin.last n)
      (fun i _ hi ↦ by
        have hilt : i.1 < n := by
          have := i.2; have hne : i.1 ≠ n := fun h ↦ hi (Fin.ext h); omega
        have hne_i : (Fin.last (n + 1)).succAbove i ≠ Fin.last (n + 1) := by
          rw [hlast_succAbove]; intro h; have := congrArg Fin.val h; simp at this; omega
        have hBi : B i (Fin.last n) = 0 := by
          simp only [B, Matrix.submatrix_apply, hj0_last]
          rw [Matrix.charmatrix_apply_ne M _ _ hne_i, hlast_succAbove, hcol i.castSucc hilt,
            map_zero, neg_zero]
        rw [hBi, mul_zero, zero_mul])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    have hpowB : (-1 : ℝ[X]) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) = 1 := by
      simp only [Fin.val_last]; exact Even.neg_one_pow ⟨n, rfl⟩
    have hBlast : B (Fin.last n) (Fin.last n) = -C γ := by
      simp only [B, Matrix.submatrix_apply, hj0_last, hlast_succAbove]
      have hne : (Fin.last n).castSucc ≠ Fin.last (n + 1) :=
        fun h ↦ by have := congrArg Fin.val h; simp at this
      rw [Matrix.charmatrix_apply_ne M _ _ hne]
      have harg : (Fin.last n).castSucc = ⟨n, by omega⟩ := Fin.ext (by simp)
      rw [harg, hsup]
    have hj0_cast : ∀ r : Fin n, j₀.succAbove r.castSucc = r.castSucc.castSucc := fun r ↦
      Fin.ext (by have hr := r.2; simp [j₀, Fin.succAbove, Fin.lt_def, hr])
    have hBsub : B.submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
        (M.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc)).charmatrix := by
      ext r s : 2
      simp only [B, Matrix.submatrix_apply, Fin.succAbove_last, hlast_succAbove, hj0_cast]
      by_cases hrs : r = s
      · subst hrs; simp [Matrix.charmatrix_apply_eq]
      · have hne : r.castSucc.castSucc ≠ s.castSucc.castSucc :=
          fun h ↦ hrs (Fin.castSucc_injective _ (Fin.castSucc_injective _ h))
        simp [Matrix.charmatrix_apply_ne _ _ _ hrs, Matrix.charmatrix_apply_ne _ _ _ hne]
    rw [hpowB, one_mul, hBlast, hBsub]; rfl
  have hMj0 : M.charmatrix (Fin.last (n + 1)) j₀ = -C γ := by
    rw [Matrix.charmatrix_apply_ne M _ _ hj₀₁.symm, hsub]
  have hMj1 : M.charmatrix (Fin.last (n + 1)) j₁ =
      X - C (M (Fin.last (n + 1)) (Fin.last (n + 1))) := Matrix.charmatrix_apply_eq _ _
  rw [hpow0, hMj0, hminor0, hpow1, hMj1, hsub1_det]; simp only [map_pow]; ring

private def tridiagStepMatrix (d off : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then d i.1
    else if i.1 + 1 = j.1 then off i.1
    else if j.1 + 1 = i.1 then off j.1
    else 0

private def cutGluedMatrix {p : ℕ} (T₁ : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (γ : ℝ)
    (d off : ℕ → ℝ) (q : ℕ) : Matrix (Fin ((p + 1) + q)) (Fin ((p + 1) + q)) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 ≤ p then
      if hj : j.1 ≤ p then T₁ ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
      else if i.1 = p ∧ j.1 = p + 1 then γ else 0
    else if hj : j.1 ≤ p then
      if i.1 = p + 1 ∧ j.1 = p then γ else 0
    else tridiagStepMatrix d off q ⟨i.1 - (p + 1), by omega⟩ ⟨j.1 - (p + 1), by omega⟩

private noncomputable def cutStepRecPoly (c₀ c₁ : ℝ[X]) (d off : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => c₀
  | 1 => c₁
  | k + 2 =>
      (X - C (d (k + 1))) * cutStepRecPoly c₀ c₁ d off (k + 1) -
        C ((off k) ^ 2) * cutStepRecPoly c₀ c₁ d off k

private theorem tridiagStepMatrix_charpoly (d off : ℕ → ℝ) (q : ℕ) :
    (tridiagStepMatrix d off q).charpoly = cutStepRecPoly 1 (X - C (d 0)) d off q := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    rcases q with _ | _ | k
    · rw [Matrix.charpoly, Matrix.det_isEmpty]; rfl
    · have hm : tridiagStepMatrix d off 1 = Matrix.diagonal (fun _ : Fin 1 ↦ d 0) := by
        ext i j; fin_cases i; fin_cases j; simp [tridiagStepMatrix]
      rw [hm, Matrix.charpoly_diagonal]; simp [cutStepRecPoly]
    · have hrec := tridiagStepMatrix_charpoly_succ_succ (tridiagStepMatrix d off (k + 2)) (off k)
        (fun j hj ↦ by
          simp only [tridiagStepMatrix, Matrix.of_apply, Fin.ext_iff, Fin.val_last]
          split_ifs <;> first | omega | rfl)
        (fun i hi ↦ by
          simp only [tridiagStepMatrix, Matrix.of_apply, Fin.ext_iff, Fin.val_last]
          split_ifs <;> first | omega | rfl)
        (by
          simp only [tridiagStepMatrix, Matrix.of_apply, Fin.ext_iff, Fin.val_last]
          split_ifs <;> first | omega | rfl)
        (by
          simp only [tridiagStepMatrix, Matrix.of_apply, Fin.ext_iff, Fin.val_last]
          split_ifs <;> first | omega | rfl)
      have hs1 : (tridiagStepMatrix d off (k + 2)).submatrix Fin.castSucc Fin.castSucc =
          tridiagStepMatrix d off (k + 1) := by
        ext i j; have := i.2; have := j.2
        simp [tridiagStepMatrix, Fin.ext_iff]
      have hs2 : (tridiagStepMatrix d off (k + 2)).submatrix
          (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc) =
          tridiagStepMatrix d off k := by
        ext i j; have := i.2; have := j.2
        simp [tridiagStepMatrix, Fin.ext_iff]
      have hd :
          tridiagStepMatrix d off (k + 2) (Fin.last (k + 1)) (Fin.last (k + 1)) = d (k + 1) := by
        simp [tridiagStepMatrix]
      rw [hd, hs1, hs2, ih (k + 1) (by omega), ih k (by omega)] at hrec
      simpa [cutStepRecPoly] using hrec

private theorem tridiagStepMatrix_shift_charpoly (d off : ℕ → ℝ) (q : ℕ) (hq : 1 ≤ q) :
    (tridiagStepMatrix (fun k ↦ d (k + 1)) (fun k ↦ off (k + 1)) (q - 1)).charpoly =
      cutStepRecPoly 0 1 d off q := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    rcases q with _ | _ | k
    · omega
    · simp [cutStepRecPoly]
    · rcases k with _ | r
      · have hm : tridiagStepMatrix (fun k ↦ d (k + 1)) (fun k ↦ off (k + 1)) 1 =
            Matrix.diagonal (fun _ : Fin 1 ↦ d 1) := by
          ext i j; fin_cases i; fin_cases j; simp [tridiagStepMatrix]
        rw [show (0 + 1 + 1 : ℕ) - 1 = 1 from rfl, hm, Matrix.charpoly_diagonal]
        simp [cutStepRecPoly]
      · have hrec := tridiagStepMatrix_charpoly_succ_succ
          (tridiagStepMatrix (fun k ↦ d (k + 1)) (fun k ↦ off (k + 1)) (r + 2)) (off (r + 1))
          (fun j hj ↦ by
            simp only [tridiagStepMatrix, Matrix.of_apply, Fin.ext_iff, Fin.val_last]
            split_ifs <;> first | omega | rfl)
          (fun i hi ↦ by
            simp only [tridiagStepMatrix, Matrix.of_apply, Fin.ext_iff, Fin.val_last]
            split_ifs <;> first | omega | rfl)
          (by
            simp only [tridiagStepMatrix, Matrix.of_apply, Fin.ext_iff, Fin.val_last]
            split_ifs <;> first | omega | rfl)
          (by
            simp only [tridiagStepMatrix, Matrix.of_apply, Fin.ext_iff, Fin.val_last]
            split_ifs <;> first | omega | rfl)
        have hs1 : (tridiagStepMatrix (fun k ↦ d (k + 1)) (fun k ↦ off (k + 1)) (r + 2)).submatrix
            Fin.castSucc Fin.castSucc =
            tridiagStepMatrix (fun k ↦ d (k + 1)) (fun k ↦ off (k + 1)) (r + 1) := by
          ext i j; simp [tridiagStepMatrix, Fin.ext_iff]
        have hs2 : (tridiagStepMatrix (fun k ↦ d (k + 1)) (fun k ↦ off (k + 1)) (r + 2)).submatrix
            (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc) =
            tridiagStepMatrix (fun k ↦ d (k + 1)) (fun k ↦ off (k + 1)) r := by
          ext i j; simp [tridiagStepMatrix, Fin.ext_iff]
        have hd : tridiagStepMatrix (fun k ↦ d (k + 1)) (fun k ↦ off (k + 1)) (r + 2)
            (Fin.last (r + 1)) (Fin.last (r + 1)) = d (r + 2) := by
          simp [tridiagStepMatrix]
        rw [hd, hs1, hs2] at hrec
        rw [show (r + 1 + 1 + 1 : ℕ) - 1 = r + 2 from rfl, hrec,
          show (r + 1 : ℕ) = (r + 2) - 1 from rfl, ih (r + 2) (by omega) (by omega),
          show r = (r + 1) - 1 from rfl, ih (r + 1) (by omega) (by omega)]
        rfl

private theorem cutGluedMatrix_charpoly {p : ℕ} (T₁ : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (γ : ℝ) (d off : ℕ → ℝ) (q : ℕ) :
    (cutGluedMatrix T₁ γ d off q).charpoly =
      T₁.charpoly * cutStepRecPoly 1 (X - C (d 0)) d off q -
        C (γ ^ 2) * (T₁.submatrix Fin.castSucc Fin.castSucc).charpoly *
          cutStepRecPoly 0 1 d off q := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    rcases q with _ | _ | k
    · have he : cutGluedMatrix T₁ γ d off 0 = T₁ := by
        ext i j; have := i.2; have := j.2
        simp [cutGluedMatrix, show i.1 ≤ p by omega, show j.1 ≤ p by omega]
      rw [he]; simp [cutStepRecPoly]
    · have hrec := tridiagStepMatrix_charpoly_succ_succ (cutGluedMatrix T₁ γ d off 1) γ
        (fun j hj ↦ by simp [cutGluedMatrix, show ¬ (p + 1 ≤ p) by omega, show j.1 ≤ p by omega,
          show j.1 ≠ p by omega])
        (fun i hi ↦ by simp [cutGluedMatrix, show i.1 ≤ p by omega, show ¬ (p + 1 ≤ p) by omega,
          show i.1 ≠ p by omega])
        (by simp [cutGluedMatrix, show ¬ (p + 1 ≤ p) by omega])
        (by simp [cutGluedMatrix, show ¬ (p + 1 ≤ p) by omega])
      have hs1 : (cutGluedMatrix T₁ γ d off 1).submatrix Fin.castSucc Fin.castSucc = T₁ := by
        ext i j; have := i.2; have := j.2
        simp [cutGluedMatrix, show i.1 ≤ p by omega, show j.1 ≤ p by omega]
      have hs2 : (cutGluedMatrix T₁ γ d off 1).submatrix (Fin.castSucc ∘ Fin.castSucc)
          (Fin.castSucc ∘ Fin.castSucc) = T₁.submatrix Fin.castSucc Fin.castSucc := by
        ext i j; have := i.2; have := j.2
        simp only [Matrix.submatrix_apply, Function.comp_apply, Fin.val_castSucc,
          cutGluedMatrix, Matrix.of_apply, show i.1 ≤ p by omega, show j.1 ≤ p by omega,
          ↓reduceDIte]
        rfl
      have hd : cutGluedMatrix T₁ γ d off 1 (Fin.last (p + 1)) (Fin.last (p + 1)) = d 0 := by
        simp [cutGluedMatrix, show ¬ (p + 1 ≤ p) by omega, tridiagStepMatrix]
      rw [hd, hs1, hs2] at hrec
      rw [hrec]; simp only [cutStepRecPoly]; ring
    · have hrec := tridiagStepMatrix_charpoly_succ_succ (n := p + 1 + k)
        (cutGluedMatrix T₁ γ d off (k + 2)) (off k)
        (fun j hj ↦ by
          dsimp only [cutGluedMatrix, Matrix.of_apply, Fin.val_last]
          split_ifs with h1 h2 h3
          · exfalso; omega
          · exfalso; omega
          · rfl
          · exfalso; omega
          · rfl
          · simp only [tridiagStepMatrix, Matrix.of_apply, Fin.ext_iff]
            split_ifs <;> first | omega | rfl)
        (fun i hi ↦ by
          dsimp only [cutGluedMatrix, Matrix.of_apply, Fin.val_last]
          split_ifs with h1 h2 h3
          · exfalso; omega
          · exfalso; omega
          · rfl
          · exfalso; omega
          · rfl
          · simp only [tridiagStepMatrix, Matrix.of_apply, Fin.ext_iff]
            split_ifs <;> first | omega | rfl)
        (by
          dsimp only [cutGluedMatrix, Matrix.of_apply, Fin.val_last]
          split_ifs <;> try omega
          simp only [tridiagStepMatrix, Matrix.of_apply, Fin.ext_iff]
          split_ifs <;> first | omega | exact congrArg off (by omega))
        (by
          dsimp only [cutGluedMatrix, Matrix.of_apply, Fin.val_last]
          split_ifs <;> try omega
          simp only [tridiagStepMatrix, Matrix.of_apply, Fin.ext_iff]
          split_ifs <;> first | omega | exact congrArg off (by omega))
      have hs1 : (cutGluedMatrix T₁ γ d off (k + 2)).submatrix Fin.castSucc Fin.castSucc =
          cutGluedMatrix T₁ γ d off (k + 1) := by
        ext i j; have := i.2; have := j.2
        dsimp only [Matrix.submatrix_apply, Fin.val_castSucc, cutGluedMatrix, Matrix.of_apply]
        split_ifs <;> simp [tridiagStepMatrix, Fin.ext_iff]
      have hs2 : (cutGluedMatrix T₁ γ d off (k + 2)).submatrix
          (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc) =
          cutGluedMatrix T₁ γ d off k := by
        ext i j; have := i.2; have := j.2
        dsimp only [Matrix.submatrix_apply, Function.comp_apply, Fin.val_castSucc,
          cutGluedMatrix, Matrix.of_apply]
        split_ifs <;> simp [tridiagStepMatrix, Fin.ext_iff]
      have hd : cutGluedMatrix T₁ γ d off (k + 2) (Fin.last (p + 1 + k + 1))
          (Fin.last (p + 1 + k + 1)) = d (k + 1) := by
        simp [cutGluedMatrix, show ¬ (p + 1 + k + 1 ≤ p) by omega, tridiagStepMatrix,
          show p + 1 + k + 1 - (p + 1) = k + 1 by omega]
      rw [hd, hs1, hs2, ih (k + 1) (by omega), ih k (by omega)] at hrec
      rw [hrec]; simp only [cutStepRecPoly]; ring

/-- Exact `(5.1)` block-cut determinant / characteristic polynomial expansion of
`defectCapacitanceMatrix m s₁ s₂` in `ℝ[X]` when `1 ≤ m`. -/
theorem defect_cut_block_charpoly {m : ℕ} (hm : 1 ≤ m) (s₁ s₂ : ℝ) :
    let α := alphaParam s₁ s₂
    let β₁ := beta1 s₁
    let β₂ := beta2 s₂
    (defectCapacitanceMatrix m s₁ s₂).charpoly =
      (oddTwoToeplitz m β₂ (etaParam s₂ - α) α β₁ β₂).charpoly *
          (evenTwoToeplitz m 0 β₂ α β₁ β₂).charpoly -
        C (β₂ ^ 2) *
          (evenTwoToeplitz m β₂ 0 α β₁ β₂).charpoly *
          (oddTwoToeplitz (m - 1) 0 β₂ α β₂ β₁).charpoly := by
  dsimp only
  set α := alphaParam s₁ s₂
  set β₁ := beta1 s₁
  set β₂ := beta2 s₂
  let d : ℕ → ℝ := fun k ↦ if k + 1 = 2 * m then α + β₂ else α
  let off : ℕ → ℝ := fun k ↦ if Even k then β₁ else β₂
  let T₁ := oddTwoToeplitz m β₂ (etaParam s₂ - α) α β₁ β₂
  have hglue : defectCapacitanceMatrix m s₁ s₂ =
      Matrix.reindex (finCongr (by omega : (2 * m + 1) + 2 * m = 4 * m + 1))
        (finCongr (by omega : (2 * m + 1) + 2 * m = 4 * m + 1))
        (cutGluedMatrix T₁ β₂ d off (2 * m)) := by
    ext i j; have hi := i.2; have hj := j.2
    dsimp only [α, β₁, β₂]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
      Fin.val_cast, cutGluedMatrix, Matrix.of_apply, tridiagStepMatrix, T₁, oddTwoToeplitz_apply]
    by_cases hi_le : i.1 ≤ 2 * m <;> by_cases hj_le : j.1 ≤ 2 * m
    · simp only [hi_le, hj_le, ↓reduceDIte, Fin.ext_iff]
      rw [defectCapacitanceMatrix_def, capacitanceMatrix_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, show i.1 < 4 * m + 1 - 1 by omega, ↓reduceDIte]
        by_cases h0 : i.1 = 0
        · have hm_pos : 0 < m := hm
          have h0_ne : (0 : ℕ) ≠ 2 * m := by omega
          simp [h0, h0_ne, hm_pos, defectDimerSpacings_apply]
          dsimp only [α, β₂]
          simp only [alphaParam_apply, beta2_apply]
          ring
        · have hpar : Even (i.1 - 1) ↔ ¬ Even i.1 := by rw [Nat.even_iff, Nat.even_iff]; omega
          by_cases hmid : i.1 = 2 * m
          · have hpos_i : 0 < i.1 := by omega
            have hne0_i : i.1 ≠ 0 := by omega
            have hlt_i : i.1 - 1 < 2 * m := by omega
            have hnlt_i : ¬ (i.1 < 2 * m) := by omega
            have hodd_i : ¬ Even (i.1 - 1) := by rw [Nat.even_iff]; omega
            have hev_i : Even i.1 := ⟨m, by omega⟩
            simp only [hpos_i, ↓reduceDIte, defectDimerSpacings_apply, hlt_i, hodd_i,
              ↓reduceIte, hnlt_i, hev_i, hne0_i, eq_true hmid, etaParam_apply]
            ring
          · have hi_lt : i.1 < 2 * m := by omega
            have hi1_lt : i.1 - 1 < 2 * m := by omega
            simp only [h0, hmid, show 0 < i.1 by omega, ↓reduceDIte, ↓reduceIte, add_zero,
              defectDimerSpacings_apply, hi_lt, hi1_lt, hpar]
            dsimp only [α]
            rw [alphaParam_apply]
            by_cases he : Even i.1 <;> simp [he, add_comm]
      · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        simp only [hij, hij', ↓reduceIte]
        by_cases h12 : i.1 + 1 = j.1
        · have hi_lt : i.1 < 2 * m := by omega
          simp only [h12, ↓reduceIte, ↓reduceDIte, defectDimerSpacings_apply, hi_lt]
          dsimp only [β₁, β₂]
          by_cases he : Even i.1 <;> simp [he, beta1_apply, beta2_apply]
        · by_cases h21 : j.1 + 1 = i.1
          · have hj_lt : j.1 < 2 * m := by omega
            simp only [h12, h21, ↓reduceIte, ↓reduceDIte, defectDimerSpacings_apply, hj_lt]
            dsimp only [β₁, β₂]
            by_cases he : Even j.1 <;> simp [he, beta1_apply, beta2_apply]
          · simp [h12, h21]
    · simp only [hi_le, hj_le, ↓reduceDIte]
      rw [defectCapacitanceMatrix_def, capacitanceMatrix_apply]
      have hij : i ≠ j := fun h ↦ by subst h; exact hj_le hi_le
      have h21 : ¬ (j.1 + 1 = i.1) := by omega
      by_cases hmid : i.1 = 2 * m ∧ j.1 = 2 * m + 1
      · have h12 : i.1 + 1 = j.1 := by omega
        have hnlt : ¬ (i.1 < 2 * m) := by omega
        have hev : Even i.1 := ⟨m, by omega⟩
        simp only [hij, ↓reduceIte, h12, ↓reduceDIte, eq_true hmid, defectDimerSpacings_apply, hnlt,
          hev]
        rw [beta2_apply]
      · simp [hij, show ¬ (i.1 + 1 = j.1) by omega, h21, hmid]
    · simp only [hi_le, hj_le, ↓reduceDIte]
      rw [defectCapacitanceMatrix_def, capacitanceMatrix_apply]
      have hij : i ≠ j := fun h ↦ by subst h; exact hi_le hj_le
      have h12 : ¬ (i.1 + 1 = j.1) := by omega
      by_cases hmid : i.1 = 2 * m + 1 ∧ j.1 = 2 * m
      · have h21 : j.1 + 1 = i.1 := by omega
        have hnlt : ¬ (j.1 < 2 * m) := by omega
        have hev : Even j.1 := ⟨m, by omega⟩
        simp only [hij, ↓reduceIte, h12, h21, ↓reduceDIte, eq_true hmid, defectDimerSpacings_apply,
          hnlt, hev]
        rw [beta2_apply]
      · simp [hij, h12, show ¬ (j.1 + 1 = i.1) by omega, hmid]
    · simp only [hi_le, hj_le, ↓reduceDIte, Fin.ext_iff]
      rw [defectCapacitanceMatrix_def, capacitanceMatrix_apply]
      have hsub_eq : (i.1 - (2 * m + 1) = j.1 - (2 * m + 1)) ↔ i = j := by
        rw [Fin.ext_iff]; omega
      have h12_eq : (i.1 - (2 * m + 1) + 1 = j.1 - (2 * m + 1)) ↔ i.1 + 1 = j.1 := by omega
      have h21_eq : (j.1 - (2 * m + 1) + 1 = i.1 - (2 * m + 1)) ↔ j.1 + 1 = i.1 := by omega
      have hpar_i : Even (i.1 - (2 * m + 1)) ↔ ¬ Even i.1 := by
        rw [Nat.even_iff, Nat.even_iff]; omega
      have hpar_j : Even (j.1 - (2 * m + 1)) ↔ ¬ Even j.1 := by
        rw [Nat.even_iff, Nat.even_iff]; omega
      by_cases hij : i = j
      · subst hij
        have hpos : 0 < i.1 := by omega
        have hnlt1 : ¬ (i.1 - 1 < 2 * m) := by omega
        have hnlt2 : ¬ (i.1 < 2 * m) := by omega
        have hpar : Even (i.1 - 1) ↔ ¬ Even i.1 := by rw [Nat.even_iff, Nat.even_iff]; omega
        simp only [↓reduceIte, hpos, ↓reduceDIte, d]
        by_cases hlast : i.1 = 4 * m
        · have hnlt_top : ¬ (i.1 < 4 * m + 1 - 1) := by omega
          have hend : i.1 - (2 * m + 1) + 1 = 2 * m := by omega
          have hev_prev : ¬ Even (i.1 - 1) := by rw [Nat.even_iff]; omega
          simp only [hnlt_top, ↓reduceDIte, add_zero, hend, ↓reduceIte,
            defectDimerSpacings_apply, hnlt1, hev_prev]
          dsimp only [α, β₂]; simp [alphaParam_apply, beta2_apply]
        · have hlt_top : i.1 < 4 * m + 1 - 1 := by omega
          have hne_end : i.1 - (2 * m + 1) + 1 ≠ 2 * m := by omega
          simp only [hlt_top, ↓reduceDIte, hne_end, ↓reduceIte, defectDimerSpacings_apply, hnlt1,
            hnlt2, hpar]
          dsimp only [α]; rw [alphaParam_apply]
          by_cases he : Even i.1 <;> simp [he, add_comm]
      · have hij' : i.1 - (2 * m + 1) ≠ j.1 - (2 * m + 1) := fun h ↦ hij (hsub_eq.mp h)
        simp only [hij, hij', ↓reduceIte]
        by_cases h12 : i.1 + 1 = j.1
        · have h12' : i.1 - (2 * m + 1) + 1 = j.1 - (2 * m + 1) := h12_eq.mpr h12
          have hnlt : ¬ (i.1 < 2 * m) := by omega
          simp only [h12, h12', ↓reduceIte, ↓reduceDIte, off, hpar_i, defectDimerSpacings_apply,
            hnlt]
          dsimp only [β₁, β₂]
          by_cases he : Even i.1 <;> simp [he, beta1_apply, beta2_apply]
        · by_cases h21 : j.1 + 1 = i.1
          · have h21' : j.1 - (2 * m + 1) + 1 = i.1 - (2 * m + 1) := h21_eq.mpr h21
            have hnlt : ¬ (j.1 < 2 * m) := by omega
            simp only [h12, h21, h21', h12_eq.not.mpr h12, ↓reduceIte, ↓reduceDIte, off, hpar_j,
              defectDimerSpacings_apply, hnlt]
            dsimp only [β₁, β₂]
            by_cases he : Even j.1 <;> simp [he, beta1_apply, beta2_apply]
          · simp [h12, h21, h12_eq.not.mpr h12, h21_eq.not.mpr h21]
  have hchar_eq : (defectCapacitanceMatrix m s₁ s₂).charpoly =
      (cutGluedMatrix T₁ β₂ d off (2 * m)).charpoly := by
    rw [hglue, Matrix.charpoly_reindex]
  have hT₁_sub : T₁.submatrix Fin.castSucc Fin.castSucc = evenTwoToeplitz m β₂ 0 α β₁ β₂ := by
    ext i j; have := i.2; have := j.2
    simp only [Matrix.submatrix_apply, Fin.val_castSucc, T₁, oddTwoToeplitz_apply,
      evenTwoToeplitz_apply, Fin.ext_iff]
    split_ifs <;> first | omega | ring
  have hB2 : tridiagStepMatrix d off (2 * m) = evenTwoToeplitz m 0 β₂ α β₁ β₂ := by
    ext i j; have := i.2; have := j.2
    simp only [tridiagStepMatrix, evenTwoToeplitz_apply, Matrix.of_apply, d, off, Fin.ext_iff]
    split_ifs <;> first | omega | ring
  have hB2' : tridiagStepMatrix (fun k ↦ d (k + 1)) (fun k ↦ off (k + 1)) (2 * m - 1) =
      Matrix.reindex (finCongr (by omega : 2 * (m - 1) + 1 = 2 * m - 1))
        (finCongr (by omega : 2 * (m - 1) + 1 = 2 * m - 1))
        (oddTwoToeplitz (m - 1) 0 β₂ α β₂ β₁) := by
    ext i j; have := i.2; have := j.2
    have hpar : ∀ r : ℕ, Even (r + 1) ↔ ¬ Even r := fun r ↦ by
      rw [Nat.even_iff, Nat.even_iff]; omega
    have hend : (i.1 + 1 + 1 = 2 * m) ↔ i.1 = 2 * (m - 1) := by omega
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
      Fin.val_cast, tridiagStepMatrix, oddTwoToeplitz_apply, Matrix.of_apply, d, off, Fin.ext_iff,
      hpar, hend]
    split_ifs <;> first | omega | ring
  have hch_all := cutGluedMatrix_charpoly T₁ β₂ d off (2 * m)
  rw [← tridiagStepMatrix_charpoly d off (2 * m),
    ← tridiagStepMatrix_shift_charpoly d off (2 * m) (by omega),
    hT₁_sub, hB2, hB2', Matrix.charpoly_reindex] at hch_all
  exact hchar_eq.trans hch_all

/-- Exact `(5.2)` characteristic polynomial factorization in `ℝ[X]` for `defectCapacitanceMatrix`
when `1 ≤ m`. -/
theorem charpoly_defectCapacitanceMatrix {m : ℕ} (hm : 1 ≤ m) {s₁ s₂ : ℝ} :
    let α := alphaParam s₁ s₂
    let β₁ := beta1 s₁
    let β₂ := beta2 s₂
    let A := X - C (α + β₁)
    let B := C (β₂ * (β₁ - β₂)) * (X - C α) - C (β₂ * β₁ ^ 2 + (β₁ - β₂) * β₂ ^ 2)
    let E := X - C (α + β₂)
    let F := C (-β₂ * β₁ ^ 2)
    (defectCapacitanceMatrix m s₁ s₂).charpoly =
      (evenTwoToeplitz m β₂ 0 α β₁ β₂).charpoly *
        ((A * scaledChebyshevPoly m α β₁ β₂ +
            B * scaledChebyshevPoly ((m : ℤ) - 1) α β₁ β₂) -
          C (β₂ ^ 2) *
            (E * scaledChebyshevPoly ((m : ℤ) - 1) α β₁ β₂ +
              F * scaledChebyshevPoly ((m : ℤ) - 2) α β₁ β₂)) := by
  dsimp only
  set α := alphaParam s₁ s₂
  set β₁ := beta1 s₁
  set β₂ := beta2 s₂
  have hscaled_sym : ∀ k : ℤ,
      scaledChebyshevPoly k α β₂ β₁ = scaledChebyshevPoly k α β₁ β₂ := fun k ↦ by
    by_cases hk : 0 ≤ k
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk; clear hk
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        rcases n with _ | _ | r
        · simp
        · simp [scaledChebyshevPoly_one, add_comm]
        · have hr1 := ih (r + 1) (by omega)
          have hr0 := ih r (by omega)
          have ha1 := scaledChebyshevPoly_add_two (k := (r : ℤ)) (by omega) α β₂ β₁
          have ha2 := scaledChebyshevPoly_add_two (k := (r : ℤ)) (by omega) α β₁ β₂
          have hc1 : (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) := by push_cast; ring
          have hc2 : (r : ℤ) + 2 = ((r + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [hc1, hc2] at ha1 ha2
          rw [ha1, ha2, hr1, hr0, show β₂ ^ 2 + β₁ ^ 2 = β₁ ^ 2 + β₂ ^ 2 by ring,
            show β₂ ^ 2 * β₁ ^ 2 = β₁ ^ 2 * β₂ ^ 2 by ring]
    · simp [not_le.mp hk]
  rw [defect_cut_block_charpoly hm s₁ s₂, evenTwoToeplitz_zero_right_charpoly,
    charpoly_oddTwoToeplitz m β₂ (etaParam s₂ - α) α β₁ β₂,
    charpoly_oddTwoToeplitz (m - 1) 0 β₂ α β₂ β₁, hscaled_sym, hscaled_sym]
  have hη : etaParam s₂ - α = β₁ - β₂ := by
    simp [etaParam_apply, α, β₁, β₂, alphaParam_apply, beta1_apply, beta2_apply]; ring
  have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have hm2 : (m : ℤ) - 1 - 1 = (m : ℤ) - 2 := by ring
  rw [hη, hm1, hm2]
  dsimp only [α, β₁, β₂]
  simp only [map_zero, zero_mul, add_zero, zero_add, map_add, map_sub, map_mul, map_neg, map_pow]
  ring

end Papers.arxiv_2312_09667
