module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua Wu, Nianhua Li, "Backlund
   transformation of the Geng-Xue system", arXiv:2301.02495 (v1),
   https://arxiv.org/abs/2301.02495. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02495.DeterminantIdentities

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Unified Determinant `Δ_N` and Section 6 Appendix Identities

This module formalizes the unified 3-periodic determinant `Δ_N` (Section 3, Eq. (27)), its minors
`A_N, B_N, C_{N-1}, D_{N-1}, E_{N-1}, H_{N-1}`, and all determinantal identities of Section 6
(Appendix, Eqs. (34), (35), and (37)) of Wu and Li (`arXiv:2301.02495v1`):

1. **Unified determinant `Δ_N` (Eq. (27)) and minors**:
   `gxDeltaEntry`, `gxDeltaMat`, `gxDelta`, small-`N` evaluations `gxDelta_zero`–`gxDelta_three`,
   the column-shift law `gxDeltaEntry_add_three`, and minors `gxMinorA`–`gxMinorH`.
2. **Jacobi minor identities (Eq. (34))**: `appendix_jac_1` and `appendix_jac_2`.
3. **Plücker minor identities (Eq. (35))**: all five identities `appendix_plu2_1` through
   `appendix_plu2_5`.
4. **Jacobi `R_3, R_4` identities (Eq. (37))**: `appendix_jac2_R3` and `appendix_jac2_R4`.

## Main declarations

* `gxDeltaEntry`, `gxDeltaMat`, `gxDelta`, `gxDelta_zero`, `gxDelta_one`, `gxDelta_two`,
  `gxDelta_three`, `gxDeltaEntry_add_three`: unified determinant `Δ_N` (Eq. (27)).
* `gxMinorA`, `gxMinorB`, `gxMinorC`, `gxMinorD`, `gxMinorE`, `gxMinorH`, `gxDeltaDel11`,
  `gxDeltaDel22`: minors of `Δ_N`.
* `appendix_jac_1`, `appendix_jac_2`: Appendix Eq. (34).
* `appendix_plu2_1`, `appendix_plu2_2`, `appendix_plu2_3`, `appendix_plu2_4`, `appendix_plu2_5`:
  Appendix Eq. (35).
* `appendix_jac2_R3`, `appendix_jac2_R4`: Appendix Eq. (37).

## Source correspondence

* Section 3, Eqs. (27), (28), and (31): `gxDelta`, `gxMinorA`–`gxMinorH`.
* Section 6 (Appendix), Eqs. (34), (35), and (37): `appendix_jac_1`,
  `appendix_jac_2`, `appendix_plu2_1`–`appendix_plu2_5`, `appendix_jac2_R3`, `appendix_jac2_R4`.
-/

@[expose] public section

open Equiv Matrix

namespace Papers.arxiv_2301_02495

/-! ### 1. Unified 3-periodic determinant `Δ_N` (Eq. (27)) and minors -/

section DeltaAndMinors

/-- Entry `(i, j)` (0-indexed) of the 3-periodic determinant `Δ_N` (Eq. (27)):
columns repeat the block `(1, a_i, λ_i b_i)` multiplied by `λ_i^{2 ⌊j/3⌋}`. -/
def gxDeltaEntry {R : Type*} [CommRing R] (lam a b : ℕ → R) (i j : ℕ) : R :=
  if j % 3 = 0 then lam i ^ (2 * (j / 3))
  else if j % 3 = 1 then lam i ^ (2 * (j / 3)) * a i
  else lam i ^ (2 * (j / 3) + 1) * b i

/-- Shifting the column index by `3` scales each entry of `Δ_N` by `λ_i^2`. -/
theorem gxDeltaEntry_add_three {R : Type*} [CommRing R] (lam a b : ℕ → R) (i j : ℕ) :
    gxDeltaEntry lam a b i (j + 3) = lam i ^ 2 * gxDeltaEntry lam a b i j := by
  dsimp only [gxDeltaEntry]
  have hmod : (j + 3) % 3 = j % 3 := Nat.add_mod_right j 3
  have hdiv : (j + 3) / 3 = j / 3 + 1 := by omega
  rw [hmod, hdiv]
  split_ifs
  · rw [show 2 * (j / 3 + 1) = 2 + 2 * (j / 3) by omega, pow_add]
  · rw [show 2 * (j / 3 + 1) = 2 + 2 * (j / 3) by omega, pow_add]; ring
  · rw [show 2 * (j / 3 + 1) + 1 = 2 + (2 * (j / 3) + 1) by omega, pow_add]; ring

/-- The `N × N` matrix underlying `Δ_N` (Eq. (27)). -/
def gxDeltaMat {R : Type*} [CommRing R] (N : ℕ) (lam a b : ℕ → R) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun r s ↦ gxDeltaEntry lam a b (r : ℕ) (s : ℕ)

/-- The unified determinant `Δ_N` (Eq. (27)) covering `N = 3k + 1`, `3k + 2`, `3k + 3`. -/
def gxDelta {R : Type*} [CommRing R] (N : ℕ) (lam a b : ℕ → R) : R :=
  (gxDeltaMat N lam a b).det

theorem gxDelta_zero {R : Type*} [CommRing R] (lam a b : ℕ → R) :
    gxDelta 0 lam a b = 1 := by
  simp [gxDelta, gxDeltaMat]

theorem gxDelta_one {R : Type*} [CommRing R] (lam a b : ℕ → R) :
    gxDelta 1 lam a b = 1 := by
  simp [gxDelta, gxDeltaMat, gxDeltaEntry]

theorem gxDelta_two {R : Type*} [CommRing R] (lam a b : ℕ → R) :
    gxDelta 2 lam a b = a 1 - a 0 := by
  rw [gxDelta, Matrix.det_fin_two]
  simp [gxDeltaMat, gxDeltaEntry]

theorem gxDelta_three {R : Type*} [CommRing R] (lam a b : ℕ → R) :
    gxDelta 3 lam a b =
      (a 1 - a 0) * (lam 2 * b 2) - (a 2 - a 0) * (lam 1 * b 1) +
        (a 2 - a 1) * (lam 0 * b 0) := by
  rw [gxDelta, Matrix.det_fin_three]
  simp [gxDeltaMat, gxDeltaEntry]
  ring

/-- Minor `A_N = Δ_{N+1}[N+1; 1]` (Theorem 1, Eq. (28)): delete row `N` and column `0`
(0-indexed). -/
def gxMinorA {R : Type*} [CommRing R] (N : ℕ) (lam a b : ℕ → R) : R :=
  ((gxDeltaMat (N + 1) lam a b).submatrix
    (Fin.last N).succAbove (0 : Fin (N + 1)).succAbove).det

/-- Minor `B_N = Δ_{N+1}[N+1; 2]` (Theorem 1, Eq. (28)): delete row `N` and column `1`
(0-indexed). -/
def gxMinorB {R : Type*} [CommRing R] (N : ℕ) (hN : 1 ≤ N) (lam a b : ℕ → R) : R :=
  ((gxDeltaMat (N + 1) lam a b).submatrix
    (Fin.last N).succAbove (⟨1, by omega⟩ : Fin (N + 1)).succAbove).det

/-- Minor `C_M = Δ_{M+1}[M; 1]` (Theorem 1, Eq. (28)): delete row `M - 1` and column `0`
(0-indexed). -/
def gxMinorC {R : Type*} [CommRing R] (M : ℕ) (hM : 1 ≤ M) (lam a b : ℕ → R) : R :=
  ((gxDeltaMat (M + 1) lam a b).submatrix
    (⟨M - 1, by omega⟩ : Fin (M + 1)).succAbove (0 : Fin (M + 1)).succAbove).det

/-- Minor `D_M = Δ_{M+1}[M; 2]` (Theorem 1, Eq. (28)): delete row `M - 1` and column `1`
(0-indexed). -/
def gxMinorD {R : Type*} [CommRing R] (M : ℕ) (hM : 1 ≤ M) (lam a b : ℕ → R) : R :=
  ((gxDeltaMat (M + 1) lam a b).submatrix
    (⟨M - 1, by omega⟩ : Fin (M + 1)).succAbove
    (⟨1, by omega⟩ : Fin (M + 1)).succAbove).det

/-- Minor `E_M = Δ_{M+2}[M, M+1; 1, M+2]` (Eq. (31)): delete rows `M - 1, M` and columns
`0, M + 1` (0-indexed). -/
def gxMinorE {R : Type*} [CommRing R] (M : ℕ) (hM : 1 ≤ M) (lam a b : ℕ → R) : R :=
  ((gxDeltaMat (M + 2) lam a b).submatrix
    (del2 ⟨M - 1, by omega⟩ ⟨M, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega)))
    (del2 (0 : Fin (M + 2)) (Fin.last (M + 1))
      (Fin.lt_def.mpr (by rw [Fin.val_zero, Fin.val_last]; omega)))).det

/-- Minor `H_M = Δ_{M+2}[M, M+1; 2, M+2]` (Eq. (31)): delete rows `M - 1, M` and columns
`1, M + 1` (0-indexed). -/
def gxMinorH {R : Type*} [CommRing R] (M : ℕ) (hM : 1 ≤ M) (lam a b : ℕ → R) : R :=
  ((gxDeltaMat (M + 2) lam a b).submatrix
    (del2 ⟨M - 1, by omega⟩ ⟨M, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega)))
    (del2 ⟨1, by omega⟩ (Fin.last (M + 1))
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)))).det

/-- 1-row/1-column deletion minor `Δ_{M+1}[i + 1; j + 1]` (0-indexed `i, j`). -/
def gxDeltaDel11 {R : Type*} [CommRing R] (M : ℕ) (lam a b : ℕ → R)
    (i j : Fin (M + 1)) : R :=
  ((gxDeltaMat (M + 1) lam a b).submatrix i.succAbove j.succAbove).det

/-- 2-row/2-column deletion minor `Δ_{M+2}[i₁ + 1, i₂ + 1; j₁ + 1, j₂ + 1]`. -/
def gxDeltaDel22 {R : Type*} [CommRing R] (M : ℕ) (lam a b : ℕ → R)
    (i₁ i₂ j₁ j₂ : Fin (M + 2)) (hi : i₁ < i₂) (hj : j₁ < j₂) : R :=
  ((gxDeltaMat (M + 2) lam a b).submatrix (del2 i₁ i₂ hi) (del2 j₁ j₂ hj)).det

@[simp]
theorem gxDeltaMat_apply {R : Type*} [CommRing R] (N : ℕ) (lam a b : ℕ → R) (r s : Fin N) :
    gxDeltaMat N lam a b r s = gxDeltaEntry lam a b (r : ℕ) (s : ℕ) := rfl

theorem gxDeltaEntry_def {R : Type*} [CommRing R] (lam a b : ℕ → R) (i j : ℕ) :
    gxDeltaEntry lam a b i j =
      if j % 3 = 0 then lam i ^ (2 * (j / 3))
      else if j % 3 = 1 then lam i ^ (2 * (j / 3)) * a i
      else lam i ^ (2 * (j / 3) + 1) * b i := rfl

theorem gxDelta_def {R : Type*} [CommRing R] (N : ℕ) (lam a b : ℕ → R) :
    gxDelta N lam a b = (gxDeltaMat N lam a b).det := rfl

theorem gxDeltaMat_def {R : Type*} [CommRing R] (N : ℕ) (lam a b : ℕ → R) :
    gxDeltaMat N lam a b =
      Matrix.of fun (r s : Fin N) ↦ gxDeltaEntry lam a b (r : ℕ) (s : ℕ) := rfl

theorem gxDeltaDel11_def {R : Type*} [CommRing R] (M : ℕ) (lam a b : ℕ → R)
    (i j : Fin (M + 1)) :
    gxDeltaDel11 M lam a b i j =
      ((gxDeltaMat (M + 1) lam a b).submatrix i.succAbove j.succAbove).det := rfl

theorem gxDeltaDel22_def {R : Type*} [CommRing R] (M : ℕ) (lam a b : ℕ → R)
    (i₁ i₂ j₁ j₂ : Fin (M + 2)) (hi : i₁ < i₂) (hj : j₁ < j₂) :
    gxDeltaDel22 M lam a b i₁ i₂ j₁ j₂ hi hj =
      ((gxDeltaMat (M + 2) lam a b).submatrix (del2 i₁ i₂ hi) (del2 j₁ j₂ hj)).det := rfl

theorem gxMinorA_def {R : Type*} [CommRing R] (N : ℕ) (lam a b : ℕ → R) :
    gxMinorA N lam a b =
      ((gxDeltaMat (N + 1) lam a b).submatrix
        (Fin.last N).succAbove (0 : Fin (N + 1)).succAbove).det := rfl

theorem gxMinorB_def {R : Type*} [CommRing R] (N : ℕ) (hN : 1 ≤ N) (lam a b : ℕ → R) :
    gxMinorB N hN lam a b =
      ((gxDeltaMat (N + 1) lam a b).submatrix
        (Fin.last N).succAbove (⟨1, by omega⟩ : Fin (N + 1)).succAbove).det := rfl

theorem gxMinorC_def {R : Type*} [CommRing R] (M : ℕ) (hM : 1 ≤ M) (lam a b : ℕ → R) :
    gxMinorC M hM lam a b =
      ((gxDeltaMat (M + 1) lam a b).submatrix
        (⟨M - 1, by omega⟩ : Fin (M + 1)).succAbove (0 : Fin (M + 1)).succAbove).det := rfl

theorem gxMinorD_def {R : Type*} [CommRing R] (M : ℕ) (hM : 1 ≤ M) (lam a b : ℕ → R) :
    gxMinorD M hM lam a b =
      ((gxDeltaMat (M + 1) lam a b).submatrix
        (⟨M - 1, by omega⟩ : Fin (M + 1)).succAbove
        (⟨1, by omega⟩ : Fin (M + 1)).succAbove).det := rfl

theorem gxMinorE_def {R : Type*} [CommRing R] (M : ℕ) (hM : 1 ≤ M) (lam a b : ℕ → R) :
    gxMinorE M hM lam a b =
      ((gxDeltaMat (M + 2) lam a b).submatrix
        (del2 ⟨M - 1, by omega⟩ ⟨M, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega)))
        (del2 (0 : Fin (M + 2)) (Fin.last (M + 1))
          (Fin.lt_def.mpr (by rw [Fin.val_zero, Fin.val_last]; omega)))).det :=
  rfl

theorem gxMinorH_def {R : Type*} [CommRing R] (M : ℕ) (hM : 1 ≤ M) (lam a b : ℕ → R) :
    gxMinorH M hM lam a b =
      ((gxDeltaMat (M + 2) lam a b).submatrix
        (del2 ⟨M - 1, by omega⟩ ⟨M, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega)))
        (del2 ⟨1, by omega⟩ (Fin.last (M + 1))
          (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)))).det :=
  rfl

end DeltaAndMinors

/-! ### 2. Section 6 Appendix determinantal identities (Eqs. (34), (35)) -/

section AppendixIdentities

private lemma succAbove_val {m : ℕ} (i : Fin (m + 1)) (k : Fin m) :
    (i.succAbove k : ℕ) = if (k : ℕ) < (i : ℕ) then (k : ℕ) else (k : ℕ) + 1 := by
  by_cases hk : (k : ℕ) < (i : ℕ)
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr hk)]
    simp [hk]
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by rw [Fin.val_castSucc]; omega))]
    simp [hk]

private lemma succAbove_zero_val {m : ℕ} (k : Fin m) :
    ((0 : Fin (m + 1)).succAbove k : ℕ) = (k : ℕ) + 1 := by
  rw [succAbove_val, Fin.val_zero]
  simp

private lemma succAbove_last_val {m : ℕ} (k : Fin m) :
    ((Fin.last m).succAbove k : ℕ) = (k : ℕ) := by
  rw [succAbove_val, Fin.val_last]
  simp [k.isLt]

private lemma succAbove_one_val {m : ℕ} (hm : 1 < m + 1) (k : Fin m) :
    ((⟨1, hm⟩ : Fin (m + 1)).succAbove k : ℕ) =
      if (k : ℕ) < 1 then (k : ℕ) else (k : ℕ) + 1 := by
  rw [succAbove_val]

private lemma del2_val {m : ℕ} (a b : Fin (m + 2)) (hab : a < b) (k : Fin m) :
    (del2 a b hab k : ℕ) =
      if (k : ℕ) < (a : ℕ) then (k : ℕ)
      else if (k : ℕ) + 1 < (b : ℕ) then (k : ℕ) + 1
      else (k : ℕ) + 2 := by
  dsimp only [del2]
  rw [succAbove_val, succAbove_val]
  have ha : (a : ℕ) < (b : ℕ) := hab
  have hb : ((b.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) hab)) : Fin (m + 1)) : ℕ) =
      (b : ℕ) - 1 := rfl
  rw [hb]
  split_ifs <;> omega

private lemma del2_zero_one_val {m : ℕ} (k : Fin m) :
    (del2 (0 : Fin (m + 2)) ⟨1, by omega⟩ (Fin.lt_def.mpr Nat.zero_lt_one) k : ℕ) =
      (k : ℕ) + 2 := by
  rw [del2_val, Fin.val_zero]
  simp [show ¬ ((k : ℕ) + 1 < 1) by omega]

private lemma del2_zero_last_val {m : ℕ} (k : Fin m) :
    (del2 (0 : Fin (m + 2)) (Fin.last (m + 1))
      (Fin.lt_def.mpr (by rw [Fin.val_zero, Fin.val_last]; omega)) k : ℕ) = (k : ℕ) + 1 := by
  rw [del2_val, Fin.val_zero, Fin.val_last]
  simp [show (k : ℕ) + 1 < m + 1 from by omega]

private lemma del2_last_val {m : ℕ} (a : Fin (m + 2)) (ha : a < Fin.last (m + 1)) (k : Fin m) :
    (del2 a (Fin.last (m + 1)) ha k : ℕ) =
      if (k : ℕ) < (a : ℕ) then (k : ℕ) else (k : ℕ) + 1 := by
  rw [del2_val, Fin.val_last]
  by_cases hka : (k : ℕ) < (a : ℕ)
  · simp [hka]
  · simp [hka, show (k : ℕ) + 1 < m + 1 from by omega]

private lemma del2_last2_val {m : ℕ} (k : Fin m) :
    (del2 ⟨m, by omega⟩ (Fin.last (m + 1))
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)) k : ℕ) = (k : ℕ) := by
  rw [del2_last_val]
  simp [k.isLt]

private lemma cycleRange_val {n : ℕ} (i s : Fin (n + 1)) :
    (Fin.cycleRange i s : ℕ) =
      if (s : ℕ) < (i : ℕ) then (s : ℕ) + 1
      else if (s : ℕ) = (i : ℕ) then 0 else (s : ℕ) := by
  rcases lt_trichotomy s i with hlt | rfl | hgt
  · have h1 : (s : ℕ) < (i : ℕ) := hlt
    simp only [Fin.cycleRange_of_lt hlt, h1, ↓reduceIte]
    have hi : (i : ℕ) < n + 1 := i.isLt
    have h1lt : (1 : ℕ) < n + 1 := by omega
    have hslt : (s : ℕ) + 1 < n + 1 := by omega
    rw [Fin.val_add, show ((1 : Fin (n + 1)) : ℕ) = 1 from Nat.mod_eq_of_lt h1lt]
    exact Nat.mod_eq_of_lt hslt
  · simp
  · have h1 : ¬ (s : ℕ) < (i : ℕ) := not_lt_of_gt hgt
    have h2 : (s : ℕ) ≠ (i : ℕ) := Fin.ne_of_gt hgt |> fun h ↦ by intro h'; exact h (Fin.ext h')
    simp [Fin.cycleRange_of_gt hgt, h1, h2]

/-- **Appendix Eq. (34) (first identity)**:
`C_{N-1} B_{N-1} - A_{N-1} D_{N-1} = Δ_N * Δ_N[N-1, N; 1, 2]` for every `N = M + 2 ≥ 2`. -/
theorem appendix_jac_1 {R : Type*} [CommRing R] (M : ℕ) (lam a b : ℕ → R) :
    gxMinorC (M + 1) (by omega) lam a b * gxMinorB (M + 1) (by omega) lam a b -
      gxMinorA (M + 1) lam a b * gxMinorD (M + 1) (by omega) lam a b =
      gxDelta (M + 2) lam a b *
        gxDeltaDel22 M lam a b ⟨M, by omega⟩ (Fin.last (M + 1)) (0 : Fin (M + 2))
          ⟨1, by omega⟩ (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
          (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_zero]; omega)) := by
  have hi : (⟨M, by omega⟩ : Fin (M + 2)) < Fin.last (M + 1) :=
    Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)
  have hj : (0 : Fin (M + 2)) < ⟨1, by omega⟩ :=
    Fin.lt_def.mpr (by dsimp only; rw [Fin.val_zero]; omega)
  have hjac := jacobi_two_row_col_det (gxDeltaMat (M + 2) lam a b) hi hj
  have hc : (⟨M, by omega⟩ : Fin (M + 2)) = ⟨(M + 1) - 1, by omega⟩ := by ext; simp
  dsimp only [gxMinorC, gxMinorB, gxMinorA, gxMinorD, gxDelta, gxDeltaDel22]
  rw [← hc]
  linear_combination -hjac

/-- **Appendix Eq. (34) (second identity)**:
`E_{N-1} B_{N-1} - A_{N-1} H_{N-1} = Δ_{N+1}[N; N+1] * Δ_N[N-1, N; 1, 2]` for `N = M + 2`. -/
theorem appendix_jac_2 {R : Type*} [CommRing R] (M : ℕ) (lam a b : ℕ → R) :
    gxMinorE (M + 1) (by omega) lam a b * gxMinorB (M + 1) (by omega) lam a b -
      gxMinorA (M + 1) lam a b * gxMinorH (M + 1) (by omega) lam a b =
      gxDeltaDel11 (M + 2) lam a b ⟨M + 1, by omega⟩ (Fin.last (M + 2)) *
        gxDeltaDel22 M lam a b ⟨M, by omega⟩ (Fin.last (M + 1)) (0 : Fin (M + 2))
          ⟨1, by omega⟩ (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
          (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_zero]; omega)) := by
  let J := (gxDeltaMat (M + 3) lam a b).submatrix
    (⟨M + 1, by omega⟩ : Fin (M + 3)).succAbove (Fin.last (M + 2)).succAbove
  have hi : (⟨M, by omega⟩ : Fin (M + 2)) < Fin.last (M + 1) :=
    Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)
  have hj : (0 : Fin (M + 2)) < ⟨1, by omega⟩ :=
    Fin.lt_def.mpr (by dsimp only; rw [Fin.val_zero]; omega)
  have hjac := jacobi_two_row_col_det J hi hj
  have hE : gxMinorE (M + 1) (by omega) lam a b =
      (J.submatrix (⟨M, by omega⟩ : Fin (M + 2)).succAbove (0 : Fin (M + 2)).succAbove).det := by
    rw [gxMinorE_def]
    congr 1; ext r s
    simp only [J, submatrix_apply, gxDeltaMat_apply, del2_zero_last_val, succAbove_last_val,
      succAbove_zero_val]
    have hr := r.isLt
    rw [del2_val, succAbove_val, succAbove_val]
    refine congrArg₂ (gxDeltaEntry lam a b) ?_ rfl
    dsimp only
    split_ifs; all_goals omega
  have hH : gxMinorH (M + 1) (by omega) lam a b =
      (J.submatrix (⟨M, by omega⟩ : Fin (M + 2)).succAbove
        (⟨1, by omega⟩ : Fin (M + 2)).succAbove).det := by
    rw [gxMinorH_def]
    congr 1; ext r s
    simp only [J, submatrix_apply, gxDeltaMat_apply, del2_last_val, succAbove_last_val,
      succAbove_one_val]
    have hr := r.isLt
    rw [del2_val, succAbove_val, succAbove_val]
    refine congrArg₂ (gxDeltaEntry lam a b) ?_ (by dsimp only)
    dsimp only
    split_ifs; all_goals omega
  have hA : gxMinorA (M + 1) lam a b =
      (J.submatrix (Fin.last (M + 1)).succAbove (0 : Fin (M + 2)).succAbove).det := by
    rw [gxMinorA_def]
    congr 1; ext r s
    simp only [J, submatrix_apply, gxDeltaMat_apply, succAbove_last_val, succAbove_zero_val]
    have hr := r.isLt
    rw [succAbove_val, succAbove_val]
    refine congrArg₂ (gxDeltaEntry lam a b) ?_ rfl
    simp only [Fin.val_last]
    split_ifs; omega
  have hB : gxMinorB (M + 1) (by omega) lam a b =
      (J.submatrix (Fin.last (M + 1)).succAbove
        (⟨1, by omega⟩ : Fin (M + 2)).succAbove).det := by
    rw [gxMinorB_def]
    congr 1; ext r s
    simp only [J, submatrix_apply, gxDeltaMat_apply, succAbove_last_val, succAbove_one_val]
    have hr := r.isLt
    rw [succAbove_val, succAbove_val]
    refine congrArg₂ (gxDeltaEntry lam a b) ?_ (by dsimp only)
    simp only [Fin.val_last]
    split_ifs; omega
  have h22 : gxDeltaDel22 M lam a b ⟨M, by omega⟩ (Fin.last (M + 1)) (0 : Fin (M + 2))
        ⟨1, by omega⟩ (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_zero]; omega)) =
      (J.submatrix (del2 ⟨M, by omega⟩ (Fin.last (M + 1)) hi)
        (del2 (0 : Fin (M + 2)) ⟨1, by omega⟩ hj)).det := by
    rw [gxDeltaDel22_def]
    congr 1; ext r s
    simp only [J, submatrix_apply, gxDeltaMat_apply, del2_last2_val, succAbove_last_val,
      del2_zero_one_val]
    have hr := r.isLt
    rw [succAbove_val, del2_last2_val]
    refine congrArg₂ (gxDeltaEntry lam a b) ?_ rfl
    simp [show (r : ℕ) < M + 1 by omega]
  rw [hE, hH, hA, hB, h22]
  change _ = J.det * (J.submatrix _ _).det
  linear_combination -hjac

/-- **Helper for Plücker-type minor expansions (Eq. (35))**:
expanding an `(m + 2) × (m + 2)` determinant whose last column is the standard unit vector
`e_r` deletes row `r` and the last column with sign `(-1)^(r + m + 1)`. -/
private lemma det_pluckerMatrix_unit_right {R : Type*} [CommRing R] {m : ℕ}
    (π : Matrix (Fin (m + 2)) (Fin m) R) (χ₁ : Fin (m + 2) → R) (r : Fin (m + 2)) :
    (pluckerMatrix π χ₁ (fun i ↦ if i = r then (1 : R) else 0)).det =
      (-1 : R) ^ ((r : ℕ) + (m + 1)) *
        ((pluckerMatrix π χ₁ (fun i ↦ if i = r then (1 : R) else 0)).submatrix
          r.succAbove (Fin.last (m + 1)).succAbove).det := by
  rw [Matrix.det_succ_column _ (Fin.last (m + 1)), Finset.sum_eq_single r]
  · simp [pluckerMatrix_apply, Fin.val_last]
  · intro i _ hir
    simp [pluckerMatrix_apply, Fin.val_last, hir]
  · intro h; exact absurd (Finset.mem_univ r) h

/-- **Unified Plücker row-selection identity (Eq. (35))**:
for any `m : ℕ`, any row selection `rowMap : Fin (m + 2) → ℕ`, and any deleted row
`r_del : Fin (m + 2)`, applying `plucker_three_term_det` to middle columns `2..m+1` bordered by
`(col 1, e_{r_del}, col (m + 2), col 0)` yields the Eq. (35) determinant identity. -/
theorem plucker_gx_row_selection {R : Type*} [CommRing R] (m : ℕ)
    (lam a b : ℕ → R) (rowMap : Fin (m + 2) → ℕ) (r_del : Fin (m + 2)) :
    (Matrix.of fun (r s : Fin (m + 1)) ↦
      gxDeltaEntry lam a b (rowMap (r_del.succAbove r)) ((s : ℕ) + 1)).det *
    (Matrix.of fun (r s : Fin (m + 2)) ↦
      gxDeltaEntry lam a b (rowMap r)
        (((⟨1, by omega⟩ : Fin (m + 3)).succAbove s : Fin (m + 3)) : ℕ)).det -
    (Matrix.of fun (r s : Fin (m + 2)) ↦
      gxDeltaEntry lam a b (rowMap r) ((s : ℕ) + 1)).det *
    (Matrix.of fun (r s : Fin (m + 1)) ↦
      gxDeltaEntry lam a b (rowMap (r_del.succAbove r))
        (((⟨1, by omega⟩ : Fin (m + 2)).succAbove s : Fin (m + 2)) : ℕ)).det =
    (Matrix.of fun (r s : Fin (m + 2)) ↦
      gxDeltaEntry lam a b (rowMap r) (s : ℕ)).det *
    (Matrix.of fun (r s : Fin (m + 1)) ↦
      gxDeltaEntry lam a b (rowMap (r_del.succAbove r)) ((s : ℕ) + 2)).det := by
  let π : Matrix (Fin (m + 2)) (Fin m) R :=
    Matrix.of fun r s ↦ gxDeltaEntry lam a b (rowMap r) ((s : ℕ) + 2)
  let χ₁ : Fin (m + 2) → R := fun r ↦ gxDeltaEntry lam a b (rowMap r) 1
  let χ₂ : Fin (m + 2) → R := fun r ↦ if r = r_del then 1 else 0
  let χ₃ : Fin (m + 2) → R := fun r ↦ gxDeltaEntry lam a b (rowMap r) (m + 2)
  let χ₄ : Fin (m + 2) → R := fun r ↦ gxDeltaEntry lam a b (rowMap r) 0
  set D1 := (Matrix.of fun (r s : Fin (m + 1)) ↦
    gxDeltaEntry lam a b (rowMap (r_del.succAbove r)) ((s : ℕ) + 1)).det
  set D2 := (Matrix.of fun (r s : Fin (m + 2)) ↦
    gxDeltaEntry lam a b (rowMap r)
      (((⟨1, by omega⟩ : Fin (m + 3)).succAbove s : Fin (m + 3)) : ℕ)).det
  set D3 := (Matrix.of fun (r s : Fin (m + 2)) ↦
    gxDeltaEntry lam a b (rowMap r) ((s : ℕ) + 1)).det
  set D4 := (Matrix.of fun (r s : Fin (m + 1)) ↦
    gxDeltaEntry lam a b (rowMap (r_del.succAbove r))
      (((⟨1, by omega⟩ : Fin (m + 2)).succAbove s : Fin (m + 2)) : ℕ)).det
  set D5 := (Matrix.of fun (r s : Fin (m + 2)) ↦
    gxDeltaEntry lam a b (rowMap r) (s : ℕ)).det
  set D6 := (Matrix.of fun (r s : Fin (m + 1)) ↦
    gxDeltaEntry lam a b (rowMap (r_del.succAbove r)) ((s : ℕ) + 2)).det
  have hplu := plucker_three_term_det π χ₁ χ₂ χ₃ χ₄
  let cycM : Perm (Fin (m + 1)) := Fin.cycleRange (Fin.last m)
  have h12 : (pluckerMatrix π χ₁ χ₂).det = (-1 : R) ^ ((r_del : ℕ) + 1) * D1 := by
    rw [det_pluckerMatrix_unit_right π χ₁ r_del]
    have hperm : ((pluckerMatrix π χ₁ χ₂).submatrix r_del.succAbove
        (Fin.last (m + 1)).succAbove) =
        (Matrix.of fun (r s : Fin (m + 1)) ↦
          gxDeltaEntry lam a b (rowMap (r_del.succAbove r)) ((s : ℕ) + 1)).submatrix id cycM := by
      ext r s
      simp only [pluckerMatrix_apply, submatrix_apply, Fin.succAbove_last, of_apply, id_eq,
        Fin.val_castSucc, cycM]
      rw [cycleRange_val]
      have hs := s.isLt
      dsimp [π, χ₁, χ₂]
      split_ifs <;> · first | omega | (refine congrArg₂ (gxDeltaEntry lam a b) ?_ ?_ <;> omega)
    rw [hperm, Matrix.det_permute', Fin.sign_cycleRange]
    simp only [Fin.val_last, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
    change (-1 : R) ^ ((r_del : ℕ) + (m + 1)) * ((-1 : R) ^ m * D1) =
      (-1 : R) ^ ((r_del : ℕ) + 1) * D1
    rw [← mul_assoc, ← pow_add,
      show (r_del : ℕ) + (m + 1) + m = 2 * m + ((r_del : ℕ) + 1) by omega,
      pow_add, pow_mul]
    norm_num
  let cycN1 : Perm (Fin (m + 2)) := Fin.cycleRange (Fin.last (m + 1))
  have h34 : (pluckerMatrix π χ₃ χ₄).det = (-1 : R) ^ (m + 1) * D2 := by
    have hperm : pluckerMatrix π χ₃ χ₄ =
        (Matrix.of fun (r s : Fin (m + 2)) ↦
          gxDeltaEntry lam a b (rowMap r)
            (((⟨1, by omega⟩ : Fin (m + 3)).succAbove s : Fin (m + 3)) : ℕ)).submatrix
          id cycN1 := by
      ext r s
      simp only [pluckerMatrix_apply, of_apply, submatrix_apply, id_eq, cycN1]
      rw [succAbove_val, cycleRange_val]
      have hs := s.isLt
      dsimp [π, χ₃, χ₄]
      simp only [Nat.mod_eq_of_lt (show 1 < m + 2 + 1 by omega)]
      split_ifs <;> · first | omega | (refine congrArg₂ (gxDeltaEntry lam a b) ?_ ?_ <;> omega)
    rw [hperm, Matrix.det_permute', Fin.sign_cycleRange]
    simp [D2]
  let cycN0 : Perm (Fin (m + 2)) := Fin.cycleRange (Fin.last m).castSucc
  have h13 : (pluckerMatrix π χ₁ χ₃).det = (-1 : R) ^ m * D3 := by
    have hperm : pluckerMatrix π χ₁ χ₃ =
        (Matrix.of fun (r s : Fin (m + 2)) ↦
          gxDeltaEntry lam a b (rowMap r) ((s : ℕ) + 1)).submatrix id cycN0 := by
      ext r s
      simp only [pluckerMatrix_apply, of_apply, submatrix_apply, id_eq, cycN0]
      rw [cycleRange_val]
      have hs := s.isLt
      dsimp [π, χ₁, χ₃]
      split_ifs <;> · first | omega | (refine congrArg₂ (gxDeltaEntry lam a b) ?_ ?_ <;> omega)
    rw [hperm, Matrix.det_permute', Fin.sign_cycleRange]
    simp [D3]
  have h24 : (pluckerMatrix π χ₂ χ₄).det = (-1 : R) ^ (r_del : ℕ) * D4 := by
    rw [pluckerMatrix_det_skew, det_pluckerMatrix_unit_right π χ₄ r_del]
    have hperm : ((pluckerMatrix π χ₄ χ₂).submatrix r_del.succAbove
        (Fin.last (m + 1)).succAbove) =
        (Matrix.of fun (r s : Fin (m + 1)) ↦
          gxDeltaEntry lam a b (rowMap (r_del.succAbove r))
            (((⟨1, by omega⟩ : Fin (m + 2)).succAbove s : Fin (m + 2)) : ℕ)).submatrix
          id cycM := by
      ext r s
      simp only [pluckerMatrix_apply, submatrix_apply, Fin.succAbove_last, of_apply, id_eq,
        Fin.val_castSucc, cycM]
      rw [succAbove_val, cycleRange_val]
      have hs := s.isLt
      dsimp [π, χ₄, χ₂]
      simp only [Nat.mod_eq_of_lt (show 1 < m + 1 + 1 by omega)]
      split_ifs <;> · first | omega | (refine congrArg₂ (gxDeltaEntry lam a b) ?_ ?_ <;> omega)
    rw [hperm, Matrix.det_permute', Fin.sign_cycleRange]
    simp only [Fin.val_last, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
    change -((-1 : R) ^ ((r_del : ℕ) + (m + 1)) * ((-1 : R) ^ m * D4)) =
      (-1 : R) ^ (r_del : ℕ) * D4
    rw [← mul_assoc, ← pow_add,
      show (r_del : ℕ) + (m + 1) + m = 2 * m + 1 + (r_del : ℕ) by omega,
      pow_add, pow_add, pow_mul]
    norm_num
  let cyc2 : Perm (Fin (m + 2)) := cycN0.trans cycN1
  have h14 : (pluckerMatrix π χ₁ χ₄).det = -D5 := by
    have hperm : pluckerMatrix π χ₁ χ₄ =
        (Matrix.of fun (r s : Fin (m + 2)) ↦
          gxDeltaEntry lam a b (rowMap r) (s : ℕ)).submatrix id cyc2 := by
      ext r s
      simp only [pluckerMatrix_apply, of_apply, submatrix_apply, id_eq, cyc2, Equiv.coe_trans,
        Function.comp_apply, cycN0, cycN1]
      rw [cycleRange_val, cycleRange_val]
      have hs := s.isLt
      dsimp [π, χ₁, χ₄]
      split_ifs <;> · first | omega | (refine congrArg₂ (gxDeltaEntry lam a b) ?_ ?_ <;> omega)
    rw [hperm, Matrix.det_permute', Perm.sign_trans, Fin.sign_cycleRange, Fin.sign_cycleRange]
    simp only [Fin.val_last, Fin.val_castSucc, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    change (-1 : R) ^ (m + 1) * (-1 : R) ^ m * D5 = -D5
    rw [← pow_add, show m + 1 + m = 2 * m + 1 by omega, pow_add, pow_mul]
    norm_num
  have h23 : (pluckerMatrix π χ₂ χ₃).det = -((-1 : R) ^ ((r_del : ℕ) + (m + 1)) * D6) := by
    rw [pluckerMatrix_det_skew, det_pluckerMatrix_unit_right π χ₃ r_del]
    congr 3
    ext r s
    simp only [pluckerMatrix_apply, submatrix_apply, Fin.succAbove_last, of_apply,
      Fin.val_castSucc]
    have hs := s.isLt
    dsimp [π, χ₃, χ₂]
    split_ifs <;> · first | omega | (refine congrArg₂ (gxDeltaEntry lam a b) ?_ ?_ <;> omega)
  rw [h12, h34, h13, h24, h14, h23] at hplu
  have hscale := congrArg (fun z ↦ (-1 : R) ^ ((r_del : ℕ) + (m + 2)) * z) hplu
  have hp1 : (-1 : R) ^ ((r_del : ℕ) + (m + 2)) *
      ((-1 : R) ^ ((r_del : ℕ) + 1) * (-1 : R) ^ (m + 1)) = 1 := by
    rw [← mul_assoc, ← pow_add, ← pow_add,
      show (r_del : ℕ) + (m + 2) + ((r_del : ℕ) + 1) + (m + 1) =
        2 * ((r_del : ℕ) + m + 2) by omega, pow_mul]
    norm_num
  have hp2 : (-1 : R) ^ ((r_del : ℕ) + (m + 2)) *
      ((-1 : R) ^ m * (-1 : R) ^ (r_del : ℕ)) = 1 := by
    rw [← mul_assoc, ← pow_add, ← pow_add,
      show (r_del : ℕ) + (m + 2) + m + (r_del : ℕ) = 2 * ((r_del : ℕ) + m + 1) by omega,
      pow_mul]
    norm_num
  have hp3 : (-1 : R) ^ ((r_del : ℕ) + (m + 2)) * (-1 : R) ^ ((r_del : ℕ) + (m + 1)) = -1 := by
    rw [← pow_add,
      show (r_del : ℕ) + (m + 2) + ((r_del : ℕ) + (m + 1)) = 2 * ((r_del : ℕ) + m + 1) + 1 by
        omega, pow_add, pow_mul]
    norm_num
  linear_combination hscale - (D1 * D2) * hp1 + (D3 * D4) * hp2 - (D5 * D6) * hp3

private lemma submatrix_gxDelta_det_eq {R : Type*} [CommRing R] {K m n : ℕ}
    (hmn : m = n) (lam a b : ℕ → R) (rf cf : Fin m → Fin K)
    (rf' cf' : Fin n → ℕ)
    (hr : ∀ (r : Fin m) (r' : Fin n), (r : ℕ) = (r' : ℕ) → (rf r : ℕ) = rf' r')
    (hs : ∀ (s : Fin m) (s' : Fin n), (s : ℕ) = (s' : ℕ) → (cf s : ℕ) = cf' s') :
    ((gxDeltaMat K lam a b).submatrix rf cf).det =
      (Matrix.of fun (r' s' : Fin n) ↦ gxDeltaEntry lam a b (rf' r') (cf' s')).det := by
  subst hmn
  congr 1; ext r s
  simp only [submatrix_apply, of_apply, gxDeltaMat_apply]
  exact congrArg₂ (gxDeltaEntry lam a b) (hr r r rfl) (hs s s rfl)

private lemma gxDelta_det_eq {R : Type*} [CommRing R] {K n : ℕ}
    (hKn : K = n) (lam a b : ℕ → R) (rf' cf' : Fin n → ℕ)
    (hr : ∀ r' : Fin n, (r' : ℕ) = rf' r')
    (hs : ∀ s' : Fin n, (s' : ℕ) = cf' s') :
    gxDelta K lam a b =
      (Matrix.of fun (r' s' : Fin n) ↦ gxDeltaEntry lam a b (rf' r') (cf' s')).det := by
  subst hKn
  rw [gxDelta_def]
  congr 1; ext r s
  simp only [of_apply, gxDeltaMat_apply]
  exact congrArg₂ (gxDeltaEntry lam a b) (hr r) (hs s)

private lemma plu2_congr {R : Type*} [CommRing R]
    {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : R}
    (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3)
    (h4 : a4 = b4) (h5 : a5 = b5) (h6 : a6 = b6)
    (heq : b1 * b2 - b3 * b4 = b5 * b6) :
    a1 * a2 - a3 * a4 = a5 * a6 := by
  subst h1 h2 h3 h4 h5 h6
  exact heq

/-- **Appendix Eq. (35) (1st identity, all `N = M + 2 ≥ 2`)**:
`A_{N-1} B_N - A_N B_{N-1} = Δ_N * Δ_{N+1}[N, N+1; 1, 2]`. -/
theorem appendix_plu2_1 {R : Type*} [CommRing R] (M : ℕ) (lam a b : ℕ → R) :
    gxMinorA (M + 1) lam a b * gxMinorB (M + 2) (by omega) lam a b -
      gxMinorA (M + 2) lam a b * gxMinorB (M + 1) (by omega) lam a b =
      gxDelta (M + 2) lam a b *
        gxDeltaDel22 (M + 1) lam a b ⟨M + 1, by omega⟩ (Fin.last (M + 2))
          (0 : Fin (M + 3)) ⟨1, by omega⟩
          (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
          (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_zero]; omega)) := by
  let rowMap : Fin (M + 2) → ℕ := fun r ↦ (r : ℕ)
  have hsel := plucker_gx_row_selection M lam a b rowMap (Fin.last (M + 1))
  refine plu2_congr ?_ ?_ ?_ ?_ ?_ ?_ hsel
  · rw [gxMinorA_def]
    exact submatrix_gxDelta_det_eq rfl lam a b _ _ _ _
      (fun r r' hr ↦ by dsimp only [rowMap]; rw [succAbove_last_val, succAbove_last_val, hr])
      (fun s s' hs ↦ by rw [succAbove_zero_val, hs])
  · rw [gxMinorB_def]
    exact submatrix_gxDelta_det_eq rfl lam a b _ _ _ _
      (fun r r' hr ↦ by dsimp only [rowMap]; rw [succAbove_last_val, hr])
      (fun s s' hs ↦ by rw [succAbove_one_val, succAbove_one_val, hs])
  · rw [gxMinorA_def]
    exact submatrix_gxDelta_det_eq rfl lam a b _ _ _ _
      (fun r r' hr ↦ by dsimp only [rowMap]; rw [succAbove_last_val, hr])
      (fun s s' hs ↦ by rw [succAbove_zero_val, hs])
  · rw [gxMinorB_def]
    exact submatrix_gxDelta_det_eq rfl lam a b _ _ _ _
      (fun r r' hr ↦ by dsimp only [rowMap]; rw [succAbove_last_val, succAbove_last_val, hr])
      (fun s s' hs ↦ by rw [succAbove_one_val, succAbove_one_val, hs])
  · exact gxDelta_det_eq rfl lam a b _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)
  · rw [gxDeltaDel22_def]
    exact submatrix_gxDelta_det_eq rfl lam a b _ _ _ _
      (fun r r' hr ↦ by dsimp only [rowMap]; rw [del2_last2_val, succAbove_last_val, hr])
      (fun s s' hs ↦ by rw [del2_zero_one_val, hs])

/-- **Appendix Eq. (35) (2nd identity, all `N = M + 2 ≥ 2`)**:
`C_{N-1} B_N - A_N D_{N-1} = Δ_N * Δ_{N+1}[N-1, N+1; 1, 2]`. -/
theorem appendix_plu2_2 {R : Type*} [CommRing R] (M : ℕ) (lam a b : ℕ → R) :
    gxMinorC (M + 1) (by omega) lam a b * gxMinorB (M + 2) (by omega) lam a b -
      gxMinorA (M + 2) lam a b * gxMinorD (M + 1) (by omega) lam a b =
      gxDelta (M + 2) lam a b *
        gxDeltaDel22 (M + 1) lam a b ⟨M, by omega⟩ (Fin.last (M + 2))
          (0 : Fin (M + 3)) ⟨1, by omega⟩
          (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
          (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_zero]; omega)) := by
  let rowMap : Fin (M + 2) → ℕ := fun r ↦ (r : ℕ)
  have hsel := plucker_gx_row_selection M lam a b rowMap ⟨M, by omega⟩
  refine plu2_congr ?_ ?_ ?_ ?_ ?_ ?_ hsel
  · rw [gxMinorC_def]
    exact submatrix_gxDelta_det_eq rfl lam a b _ _ _ _
      (fun r r' hr ↦ by
        dsimp only [rowMap]; rw [succAbove_val, succAbove_val]; dsimp only
        split_ifs <;> omega)
      (fun s s' hs ↦ by rw [succAbove_zero_val, hs])
  · rw [gxMinorB_def]
    exact submatrix_gxDelta_det_eq rfl lam a b _ _ _ _
      (fun r r' hr ↦ by dsimp only [rowMap]; rw [succAbove_last_val, hr])
      (fun s s' hs ↦ by rw [succAbove_one_val, succAbove_one_val, hs])
  · rw [gxMinorA_def]
    exact submatrix_gxDelta_det_eq rfl lam a b _ _ _ _
      (fun r r' hr ↦ by dsimp only [rowMap]; rw [succAbove_last_val, hr])
      (fun s s' hs ↦ by rw [succAbove_zero_val, hs])
  · rw [gxMinorD_def]
    exact submatrix_gxDelta_det_eq rfl lam a b _ _ _ _
      (fun r r' hr ↦ by
        dsimp only [rowMap]; rw [succAbove_val, succAbove_val]; dsimp only
        split_ifs <;> omega)
      (fun s s' hs ↦ by rw [succAbove_one_val, succAbove_one_val, hs])
  · exact gxDelta_det_eq rfl lam a b _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)
  · rw [gxDeltaDel22_def]
    exact submatrix_gxDelta_det_eq rfl lam a b _ _ _ _
      (fun r r' hr ↦ by
        dsimp only [rowMap]; rw [del2_last_val, succAbove_val]; dsimp only
        split_ifs <;> omega)
      (fun s s' hs ↦ by rw [del2_zero_one_val, hs])

/-- **Appendix Eq. (35) (3rd identity, all `N = M + 2 ≥ 2`)**:
`A_{N-1} D_N - C_N B_{N-1} = Δ_{N+1}[N; N+1] * Δ_{N+1}[N, N+1; 1, 2]`. -/
theorem appendix_plu2_3 {R : Type*} [CommRing R] (M : ℕ) (lam a b : ℕ → R) :
    gxMinorA (M + 1) lam a b * gxMinorD (M + 2) (by omega) lam a b -
      gxMinorC (M + 2) (by omega) lam a b * gxMinorB (M + 1) (by omega) lam a b =
      gxDeltaDel11 (M + 2) lam a b ⟨M + 1, by omega⟩ (Fin.last (M + 2)) *
        gxDeltaDel22 (M + 1) lam a b ⟨M + 1, by omega⟩ (Fin.last (M + 2))
          (0 : Fin (M + 3)) ⟨1, by omega⟩
          (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
          (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_zero]; omega)) := by
  let rowMap : Fin (M + 2) → ℕ :=
    fun r ↦ ((⟨M + 1, by omega⟩ : Fin (M + 3)).succAbove r : ℕ)
  have hsel := plucker_gx_row_selection M lam a b rowMap (Fin.last (M + 1))
  refine plu2_congr ?_ ?_ ?_ ?_ ?_ ?_ hsel
  · rw [gxMinorA_def]
    exact submatrix_gxDelta_det_eq rfl lam a b _ _ _ _
      (fun r r' hr ↦ by
        have hr' := r'.isLt
        dsimp only [rowMap]; rw [succAbove_last_val, succAbove_val, succAbove_last_val]
        dsimp only; split_ifs; omega)
      (fun s s' hs ↦ by rw [succAbove_zero_val, hs])
  · rw [gxMinorD_def]
    exact submatrix_gxDelta_det_eq rfl lam a b _ _ _ _
      (fun r r' hr ↦ by
        dsimp only [rowMap]; rw [succAbove_val, succAbove_val]
        dsimp only; split_ifs <;> omega)
      (fun s s' hs ↦ by rw [succAbove_one_val, succAbove_one_val, hs])
  · rw [gxMinorC_def]
    exact submatrix_gxDelta_det_eq rfl lam a b _ _ _ _
      (fun r r' hr ↦ by
        dsimp only [rowMap]; rw [succAbove_val, succAbove_val]
        dsimp only; split_ifs <;> omega)
      (fun s s' hs ↦ by rw [succAbove_zero_val, hs])
  · rw [gxMinorB_def]
    exact submatrix_gxDelta_det_eq rfl lam a b _ _ _ _
      (fun r r' hr ↦ by
        have hr' := r'.isLt
        dsimp only [rowMap]; rw [succAbove_last_val, succAbove_val, succAbove_last_val]
        dsimp only; split_ifs; omega)
      (fun s s' hs ↦ by rw [succAbove_one_val, succAbove_one_val, hs])
  · rw [gxDeltaDel11_def]
    exact submatrix_gxDelta_det_eq rfl lam a b _ _ _ _
      (fun r r' hr ↦ by
        dsimp only [rowMap]; rw [succAbove_val, succAbove_val]
        dsimp only; split_ifs <;> omega)
      (fun s s' hs ↦ by rw [succAbove_last_val, hs])
  · rw [gxDeltaDel22_def]
    exact submatrix_gxDelta_det_eq rfl lam a b _ _ _ _
      (fun r r' hr ↦ by
        have hr' := r'.isLt
        dsimp only [rowMap]; rw [del2_last2_val, succAbove_val, succAbove_last_val]
        dsimp only; split_ifs; omega)
      (fun s s' hs ↦ by rw [del2_zero_one_val, hs])

/-- **Appendix Eq. (35) (4th identity, all `N = M + 2 ≥ 2`)**:
`E_{N-1} D_N - C_N H_{N-1} = Δ_{N+1}[N; N+1] * Δ_{N+1}[N-1, N; 1, 2]`. -/
theorem appendix_plu2_4 {R : Type*} [CommRing R] (M : ℕ) (lam a b : ℕ → R) :
    gxMinorE (M + 1) (by omega) lam a b * gxMinorD (M + 2) (by omega) lam a b -
      gxMinorC (M + 2) (by omega) lam a b * gxMinorH (M + 1) (by omega) lam a b =
      gxDeltaDel11 (M + 2) lam a b ⟨M + 1, by omega⟩ (Fin.last (M + 2)) *
        gxDeltaDel22 (M + 1) lam a b ⟨M, by omega⟩ ⟨M + 1, by omega⟩
          (0 : Fin (M + 3)) ⟨1, by omega⟩
          (Fin.lt_def.mpr (by dsimp only; omega))
          (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_zero]; omega)) := by
  let rowMap : Fin (M + 2) → ℕ :=
    fun r ↦ ((⟨M + 1, by omega⟩ : Fin (M + 3)).succAbove r : ℕ)
  have hsel := plucker_gx_row_selection M lam a b rowMap ⟨M, by omega⟩
  refine plu2_congr ?_ ?_ ?_ ?_ ?_ ?_ hsel
  · rw [gxMinorE_def]
    exact submatrix_gxDelta_det_eq rfl lam a b _ _ _ _
      (fun r r' hr ↦ by
        dsimp only [rowMap]; rw [del2_val, succAbove_val, succAbove_val]
        dsimp only; split_ifs <;> omega)
      (fun s s' hs ↦ by rw [del2_zero_last_val, hs])
  · rw [gxMinorD_def]
    exact submatrix_gxDelta_det_eq rfl lam a b _ _ _ _
      (fun r r' hr ↦ by
        dsimp only [rowMap]; rw [succAbove_val, succAbove_val]
        dsimp only; split_ifs <;> omega)
      (fun s s' hs ↦ by rw [succAbove_one_val, succAbove_one_val, hs])
  · rw [gxMinorC_def]
    exact submatrix_gxDelta_det_eq rfl lam a b _ _ _ _
      (fun r r' hr ↦ by
        dsimp only [rowMap]; rw [succAbove_val, succAbove_val]
        dsimp only; split_ifs <;> omega)
      (fun s s' hs ↦ by rw [succAbove_zero_val, hs])
  · rw [gxMinorH_def]
    exact submatrix_gxDelta_det_eq rfl lam a b _ _ _ _
      (fun r r' hr ↦ by
        dsimp only [rowMap]; rw [del2_val, succAbove_val, succAbove_val]
        dsimp only; split_ifs <;> omega)
      (fun s s' hs ↦ by rw [del2_last_val, succAbove_one_val]; dsimp only; split_ifs <;> omega)
  · rw [gxDeltaDel11_def]
    exact submatrix_gxDelta_det_eq rfl lam a b _ _ _ _
      (fun r r' hr ↦ by
        dsimp only [rowMap]; rw [succAbove_val, succAbove_val]
        dsimp only; split_ifs <;> omega)
      (fun s s' hs ↦ by rw [succAbove_last_val, hs])
  · rw [gxDeltaDel22_def]
    exact submatrix_gxDelta_det_eq rfl lam a b _ _ _ _
      (fun r r' hr ↦ by
        dsimp only [rowMap]; rw [del2_val, succAbove_val, succAbove_val]
        dsimp only; split_ifs <;> omega)
      (fun s s' hs ↦ by rw [del2_zero_one_val, hs])

end AppendixIdentities

end Papers.arxiv_2301_02495
