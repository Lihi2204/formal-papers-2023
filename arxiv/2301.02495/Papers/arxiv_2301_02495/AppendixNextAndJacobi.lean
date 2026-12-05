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

public import Papers.arxiv_2301_02495.AppendixDeterminants

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Section 6 Appendix: Bordered Plücker and Jacobi `R_3, R_4` Identities

This module completes Section 6 (Appendix) of Wu and Li (`arXiv:2301.02495v1`) for arbitrary
order `N`:

1. **Fifth Plücker identity (`\eqref{plu2}`) and `(N + 1)`-level shifts**:
   `appendix_plu2_5` (all `N = k + 3 ≥ 3`), `appendix_plu2_1_next`, `appendix_plu2_2_next`
   (all `N = M + 2 ≥ 2`).
2. **Jacobi `R_3, R_4` identities (`\eqref{jac2}`)**: `appendix_jac2_R3`, `appendix_jac2_R4`,
   `appendix_jac2_33_eq` (all `N = k + 3 ≥ 3`), and the Jacobi minor identities
   `appendix_jac_A_next`, `appendix_jac_B_next` (all `N = M + 2 ≥ 2`).

## Main declarations

* `appendix_plu2_5`, `appendix_plu2_1_next`, `appendix_plu2_2_next`: Appendix Eq. `\eqref{plu2}`.
* `appendix_jac2_R3`, `appendix_jac2_R4`, `appendix_jac2_33_eq`, `appendix_jac_A_next`,
  `appendix_jac_B_next`: Appendix Eq. `\eqref{jac2}` and `\eqref{wn4}` Jacobi steps.

## Source correspondence

* Section 6 (Appendix), Eqs. `\eqref{plu2}`, `\eqref{jac2}`, `\eqref{wn4}`:
  `appendix_plu2_5`, `appendix_plu2_1_next`, `appendix_plu2_2_next`, `appendix_jac2_R3`,
  `appendix_jac2_R4`, `appendix_jac2_33_eq`, `appendix_jac_A_next`, `appendix_jac_B_next`.

## Formalization Notes

None.
-/

@[expose] public section

open Equiv Matrix

namespace Papers.arxiv_2301_02495

section AppendixNextAndJacobi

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
  rw [del2_apply, succAbove_val, succAbove_val]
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

private lemma submatrix_gxDelta_det_eq {R : Type*} [CommRing R] {K m : ℕ}
    (lam a b : ℕ → R) (rf cf : Fin m → Fin K) (rf' cf' : Fin m → ℕ)
    (hr : ∀ r : Fin m, (rf r : ℕ) = rf' r)
    (hs : ∀ s : Fin m, (cf s : ℕ) = cf' s) :
    ((gxDeltaMat K lam a b).submatrix rf cf).det =
      (Matrix.of fun (r s : Fin m) ↦ gxDeltaEntry lam a b (rf' r) (cf' s)).det := by
  congr 1; ext r s
  simp only [submatrix_apply, of_apply, gxDeltaMat_apply]
  exact congrArg₂ (gxDeltaEntry lam a b) (hr r) (hs s)

private lemma submatrix2_gxDelta_det_eq {R : Type*} [CommRing R] {K₁ K₂ K₃ m : ℕ}
    (lam a b : ℕ → R) (rf₁ cf₁ : Fin K₂ → Fin K₁)
    (rf₂ cf₂ : Fin m → Fin K₂) (rf₃ cf₃ : Fin m → Fin K₃)
    (hr : ∀ r : Fin m, (rf₁ (rf₂ r) : ℕ) = (rf₃ r : ℕ))
    (hs : ∀ s : Fin m, (cf₁ (cf₂ s) : ℕ) = (cf₃ s : ℕ)) :
    (((gxDeltaMat K₁ lam a b).submatrix rf₁ cf₁).submatrix rf₂ cf₂).det =
      ((gxDeltaMat K₃ lam a b).submatrix rf₃ cf₃).det := by
  congr 1; ext r s
  simp only [submatrix_apply, gxDeltaMat_apply]
  exact congrArg₂ (gxDeltaEntry lam a b) (hr r) (hs s)

private lemma submatrix2_gxDeltaDel22_eq {R : Type*} [CommRing R] {K₁ K₂ m : ℕ}
    (lam a b : ℕ → R) (rf₁ cf₁ : Fin K₂ → Fin K₁)
    (rf₂ cf₂ : Fin m → Fin K₂) (i₁ i₂ j₁ j₂ : Fin (m + 2)) (hi : i₁ < i₂) (hj : j₁ < j₂)
    (hr : ∀ r : Fin m, (rf₁ (rf₂ r) : ℕ) = (del2 i₁ i₂ hi r : ℕ))
    (hs : ∀ s : Fin m, (cf₁ (cf₂ s) : ℕ) = (del2 j₁ j₂ hj s : ℕ)) :
    (((gxDeltaMat K₁ lam a b).submatrix rf₁ cf₁).submatrix rf₂ cf₂).det =
      gxDeltaDel22 m lam a b i₁ i₂ j₁ j₂ hi hj := by
  rw [gxDeltaDel22_def]
  exact submatrix2_gxDelta_det_eq lam a b rf₁ cf₁ rf₂ cf₂ (del2 i₁ i₂ hi) (del2 j₁ j₂ hj) hr hs

private lemma gxDelta_shift3_prefix_det {R : Type*} [CommRing R] (k : ℕ) (lam a b : ℕ → R)
    (iHi : Fin (k + 5)) (hiHi : k + 2 ≤ (iHi : ℕ)) (hlt : iHi < Fin.last (k + 4)) :
    (((gxDeltaMat (k + 5) lam a b).submatrix
        (del2 iHi (Fin.last (k + 4)) hlt)
        (del2 (0 : Fin (k + 5)) ⟨1, by omega⟩ (Fin.lt_def.mpr Nat.zero_lt_one))).submatrix
      (⟨k + 2, by omega⟩ : Fin (k + 3)).succAbove (0 : Fin (k + 3)).succAbove).det =
      (∏ i : Fin (k + 1), lam (i : ℕ) ^ 2) * lam (k + 1) ^ 2 * gxDelta (k + 2) lam a b := by
  let w : Fin (k + 2) → R := fun r ↦ lam (r : ℕ) ^ 2
  have hmat : ((gxDeltaMat (k + 5) lam a b).submatrix
        (del2 iHi (Fin.last (k + 4)) hlt)
        (del2 (0 : Fin (k + 5)) ⟨1, by omega⟩ (Fin.lt_def.mpr Nat.zero_lt_one))).submatrix
      (⟨k + 2, by omega⟩ : Fin (k + 3)).succAbove (0 : Fin (k + 3)).succAbove =
      Matrix.of fun r s ↦ w r * gxDeltaMat (k + 2) lam a b r s := by
    ext r s
    simp only [submatrix_apply, gxDeltaMat_apply, of_apply, w]
    have hr := r.isLt
    have hr_eq : (del2 iHi (Fin.last (k + 4)) hlt
        ((⟨k + 2, by omega⟩ : Fin (k + 3)).succAbove r) : ℕ) = (r : ℕ) := by
      simp only [del2_last_val, succAbove_val]
      split_ifs <;> omega
    have hs_eq : (del2 (0 : Fin (k + 5)) ⟨1, by omega⟩ (Fin.lt_def.mpr Nat.zero_lt_one)
        ((0 : Fin (k + 3)).succAbove s) : ℕ) = (s : ℕ) + 3 := by
      rw [del2_zero_one_val, succAbove_zero_val]
    rw [hr_eq, hs_eq, gxDeltaEntry_add_three]
  rw [hmat, Matrix.det_mul_column]
  have hprod : (∏ r : Fin (k + 2), w r) =
      (∏ i : Fin (k + 1), lam (i : ℕ) ^ 2) * lam (k + 1) ^ 2 := by
    rw [Fin.prod_univ_castSucc]
    rfl
  rw [hprod, gxDelta_def]

/-- **Appendix Eq. `\eqref{plu2}` (5th identity, all `N = k + 3 ≥ 3`)**:
`A_{N-2} H_{N-1} - B_{N-2} E_{N-1} = Δ_{N+1}[N-1, N; N, N+1] * Δ_N[N-1, N; 1, 2]`. -/
theorem appendix_plu2_5 {R : Type*} [CommRing R] (k : ℕ) (lam a b : ℕ → R) :
    gxMinorA (k + 1) lam a b * gxMinorH (k + 2) (by omega) lam a b -
      gxMinorB (k + 1) (by omega) lam a b * gxMinorE (k + 2) (by omega) lam a b =
      gxDeltaDel22 (k + 2) lam a b ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩
        ⟨k + 2, by omega⟩ (Fin.last (k + 3))
        (Fin.lt_def.mpr (by dsimp only; omega))
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)) *
      gxDeltaDel22 (k + 1) lam a b ⟨k + 1, by omega⟩ (Fin.last (k + 2))
        (0 : Fin (k + 3)) ⟨1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
        (Fin.lt_def.mpr Nat.zero_lt_one) := by
  let rowMap : Fin (k + 2) → ℕ := fun r ↦
    ((del2 ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩
      (Fin.lt_def.mpr (by dsimp only; omega)) r : Fin (k + 4)) : ℕ)
  have hsel := plucker_gx_row_selection k lam a b rowMap (Fin.last (k + 1))
  have hA : gxMinorA (k + 1) lam a b =
      (Matrix.of fun (r s : Fin (k + 1)) ↦
        gxDeltaEntry lam a b (rowMap ((Fin.last (k + 1)).succAbove r)) ((s : ℕ) + 1)).det := by
    rw [gxMinorA_def]
    exact submatrix_gxDelta_det_eq lam a b _ _ _ _
      (fun r ↦ by
        have hr := r.isLt
        simp only [rowMap, Fin.succAbove_last, del2_val, Fin.val_castSucc]
        simp [hr])
      (fun s ↦ succAbove_zero_val s)
  have hH : gxMinorH (k + 2) (by omega) lam a b =
      (Matrix.of fun (r s : Fin (k + 2)) ↦
        gxDeltaEntry lam a b (rowMap r)
          (((⟨1, by omega⟩ : Fin (k + 3)).succAbove s : Fin (k + 3)) : ℕ)).det := by
    rw [gxMinorH_def]
    exact submatrix_gxDelta_det_eq lam a b _ _ _ _
      (fun _ ↦ rfl)
      (fun s ↦ by rw [del2_last_val, succAbove_one_val])
  have hB : gxMinorB (k + 1) (by omega) lam a b =
      (Matrix.of fun (r s : Fin (k + 1)) ↦
        gxDeltaEntry lam a b (rowMap ((Fin.last (k + 1)).succAbove r))
          (((⟨1, by omega⟩ : Fin (k + 2)).succAbove s : Fin (k + 2)) : ℕ)).det := by
    rw [gxMinorB_def]
    exact submatrix_gxDelta_det_eq lam a b _ _ _ _
      (fun r ↦ by
        have hr := r.isLt
        simp only [rowMap, Fin.succAbove_last, del2_val, Fin.val_castSucc]
        simp [hr])
      (fun _ ↦ rfl)
  have hE : gxMinorE (k + 2) (by omega) lam a b =
      (Matrix.of fun (r s : Fin (k + 2)) ↦
        gxDeltaEntry lam a b (rowMap r) ((s : ℕ) + 1)).det := by
    rw [gxMinorE_def]
    exact submatrix_gxDelta_det_eq lam a b _ _ _ _
      (fun _ ↦ rfl)
      (fun s ↦ del2_zero_last_val s)
  have hD5 : gxDeltaDel22 (k + 2) lam a b ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩
        ⟨k + 2, by omega⟩ (Fin.last (k + 3))
        (Fin.lt_def.mpr (by dsimp only; omega))
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)) =
      (Matrix.of fun (r s : Fin (k + 2)) ↦ gxDeltaEntry lam a b (rowMap r) (s : ℕ)).det := by
    rw [gxDeltaDel22_def]
    exact submatrix_gxDelta_det_eq lam a b _ _ _ _
      (fun _ ↦ rfl)
      (fun s ↦ by rw [del2_last_val]; dsimp only; simp [s.isLt])
  have hD6 : gxDeltaDel22 (k + 1) lam a b ⟨k + 1, by omega⟩ (Fin.last (k + 2))
        (0 : Fin (k + 3)) ⟨1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
        (Fin.lt_def.mpr Nat.zero_lt_one) =
      (Matrix.of fun (r s : Fin (k + 1)) ↦
        gxDeltaEntry lam a b (rowMap ((Fin.last (k + 1)).succAbove r)) ((s : ℕ) + 2)).det := by
    rw [gxDeltaDel22_def]
    exact submatrix_gxDelta_det_eq lam a b _ _ _ _
      (fun r ↦ by
        simp only [rowMap, Fin.succAbove_last, del2_val, Fin.val_castSucc, Fin.val_last])
      (fun s ↦ del2_zero_one_val s)
  rw [hA, hH, hB, hE, hD5, hD6]
  linear_combination hsel

/-- **Appendix Eq. `\eqref{jac2}` (cleared-denominator Jacobi identity for `R_3`,
all `N = k + 3 ≥ 3`)**:
multiplying `R_3` by `∏_{i < N - 2} λ_i^2` yields
`Δ_{N+2}[N, N+2; 1, 2] * Δ_{N+2}[N-1, N, N+1, N+2; 1, 2, 3, N+2]`. -/
theorem appendix_jac2_R3 {R : Type*} [CommRing R] (k : ℕ) (lam a b : ℕ → R) :
    let N := k + 3
    let pLam : R := ∏ i : Fin (k + 1), lam (i : ℕ) ^ 2
    pLam * (lam N ^ 2 *
      gxDeltaDel22 (k + 2) lam a b ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩
        ⟨k + 2, by omega⟩ (Fin.last (k + 3))
        (Fin.lt_def.mpr (by dsimp only; omega))
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)) *
      gxDeltaDel22 (k + 2) lam a b ⟨k + 2, by omega⟩ (Fin.last (k + 3))
        (0 : Fin (k + 4)) ⟨1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
        (Fin.lt_def.mpr Nat.zero_lt_one) -
      lam (k + 1) ^ 2 * gxDelta (k + 2) lam a b *
      gxDeltaDel22 (k + 2) lam a b ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩
        (0 : Fin (k + 4)) ⟨1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; omega)) (Fin.lt_def.mpr Nat.zero_lt_one)) =
      gxDeltaDel22 (k + 3) lam a b ⟨k + 2, by omega⟩ (Fin.last (k + 4))
        (0 : Fin (k + 5)) ⟨1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
        (Fin.lt_def.mpr Nat.zero_lt_one) *
      ((gxDeltaMat (k + 5) lam a b).submatrix
        (del2 ⟨k + 2, by omega⟩ (Fin.last (k + 4))
          (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)))
        (del2 (0 : Fin (k + 5)) ⟨1, by omega⟩ (Fin.lt_def.mpr Nat.zero_lt_one)) |>.submatrix
          (del2 ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega)))
          (del2 (0 : Fin (k + 3)) (Fin.last (k + 2))
            (Fin.lt_def.mpr (by rw [Fin.val_zero, Fin.val_last]; omega)))).det := by
  intro N pLam
  let J := (gxDeltaMat (k + 5) lam a b).submatrix
    (del2 ⟨k + 2, by omega⟩ (Fin.last (k + 4))
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)))
    (del2 (0 : Fin (k + 5)) ⟨1, by omega⟩ (Fin.lt_def.mpr Nat.zero_lt_one))
  have hjac := jacobi_two_row_col_det J
    (Fin.lt_def.mpr (by dsimp only; omega) : (⟨k + 1, by omega⟩ : Fin (k + 3)) < ⟨k + 2, by omega⟩)
    (Fin.lt_def.mpr (by rw [Fin.val_zero, Fin.val_last]; omega) :
      (0 : Fin (k + 3)) < Fin.last (k + 2))
  have hJ00 : (J.submatrix (⟨k + 1, by omega⟩ : Fin (k + 3)).succAbove
      (0 : Fin (k + 3)).succAbove).det =
      pLam * lam N ^ 2 *
        gxDeltaDel22 (k + 2) lam a b ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩
          ⟨k + 2, by omega⟩ (Fin.last (k + 3))
          (Fin.lt_def.mpr (by dsimp only; omega))
          (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)) := by
    let M0 := (gxDeltaMat (k + 4) lam a b).submatrix
      (del2 ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega)))
      (del2 ⟨k + 2, by omega⟩ (Fin.last (k + 3))
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)))
    let w : Fin (k + 2) → R := fun r ↦
      if (r : ℕ) < k + 1 then lam (r : ℕ) ^ 2 else lam N ^ 2
    have hmat : J.submatrix (⟨k + 1, by omega⟩ : Fin (k + 3)).succAbove
        (0 : Fin (k + 3)).succAbove = Matrix.of fun r s ↦ w r * M0 r s := by
      ext r s
      simp only [J, M0, submatrix_apply, gxDeltaMat_apply, of_apply, w]
      have hr := r.isLt
      have hr_eq : (del2 ⟨k + 2, by omega⟩ (Fin.last (k + 4))
          (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
          ((⟨k + 1, by omega⟩ : Fin (k + 3)).succAbove r) : ℕ) =
          (del2 ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩
            (Fin.lt_def.mpr (by dsimp only; omega)) r : ℕ) := by
        simp only [del2_val, succAbove_val, Fin.val_last]
        split_ifs <;> omega
      have hs_eq : (del2 (0 : Fin (k + 5)) ⟨1, by omega⟩ (Fin.lt_def.mpr Nat.zero_lt_one)
          ((0 : Fin (k + 3)).succAbove s) : ℕ) =
          (del2 ⟨k + 2, by omega⟩ (Fin.last (k + 3))
            (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)) s : ℕ) + 3 := by
        rw [del2_zero_one_val, succAbove_zero_val, del2_last_val]
        simp [s.isLt]
      rw [hr_eq, hs_eq, gxDeltaEntry_add_three]
      have hw : (if (r : ℕ) < k + 1 then lam (r : ℕ) ^ 2 else lam N ^ 2) =
          lam (del2 ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩
            (Fin.lt_def.mpr (by dsimp only; omega)) r : ℕ) ^ 2 := by
        simp only [del2_val, N]
        split_ifs
        · rfl
        · omega
        · exact congrArg (fun x ↦ lam x ^ 2) (by omega)
      rw [hw]
    rw [hmat, Matrix.det_mul_column]
    have hprod : (∏ r : Fin (k + 2), w r) = pLam * lam N ^ 2 := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only [w]
        rw [Fin.val_castSucc]
        split_ifs <;> [rfl; omega]
      · simp [w]
    rw [hprod, gxDeltaDel22_def]
  have hJ10 : (J.submatrix (⟨k + 2, by omega⟩ : Fin (k + 3)).succAbove
      (0 : Fin (k + 3)).succAbove).det =
      pLam * lam (k + 1) ^ 2 * gxDelta (k + 2) lam a b :=
    gxDelta_shift3_prefix_det k lam a b ⟨k + 2, by omega⟩ (by dsimp only; omega) _
  have hJ11 : (J.submatrix (⟨k + 2, by omega⟩ : Fin (k + 3)).succAbove
      (Fin.last (k + 2)).succAbove).det =
      gxDeltaDel22 (k + 2) lam a b ⟨k + 2, by omega⟩ (Fin.last (k + 3))
        (0 : Fin (k + 4)) ⟨1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
        (Fin.lt_def.mpr Nat.zero_lt_one) :=
    submatrix2_gxDeltaDel22_eq lam a b _ _ _ _ _ _ _ _ _ _
      (fun r ↦ by
        have hr := r.isLt
        simp only [del2_last_val, succAbove_val]
        split_ifs; omega)
      (fun s ↦ by rw [del2_zero_one_val, del2_zero_one_val, succAbove_last_val])
  have hJ01 : (J.submatrix (⟨k + 1, by omega⟩ : Fin (k + 3)).succAbove
      (Fin.last (k + 2)).succAbove).det =
      gxDeltaDel22 (k + 2) lam a b ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩
        (0 : Fin (k + 4)) ⟨1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; omega)) (Fin.lt_def.mpr Nat.zero_lt_one) :=
    submatrix2_gxDeltaDel22_eq lam a b _ _ _ _ _ _ _ _ _ _
      (fun r ↦ by
        have hr := r.isLt
        simp only [del2_val, succAbove_val, Fin.val_last]
        split_ifs <;> omega)
      (fun s ↦ by rw [del2_zero_one_val, del2_zero_one_val, succAbove_last_val])
  have hJ_det : J.det =
      gxDeltaDel22 (k + 3) lam a b ⟨k + 2, by omega⟩ (Fin.last (k + 4))
        (0 : Fin (k + 5)) ⟨1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
        (Fin.lt_def.mpr Nat.zero_lt_one) :=
    (gxDeltaDel22_def (k + 3) lam a b ⟨k + 2, by omega⟩ (Fin.last (k + 4))
      (0 : Fin (k + 5)) ⟨1, by omega⟩ _ _).symm
  rw [hJ00, hJ11, hJ01, hJ10, hJ_det] at hjac
  change _ * (J.submatrix _ _).det = _ at hjac
  linear_combination -hjac

/-- **Appendix Eq. `\eqref{jac2}` (cleared-denominator Jacobi identity for `R_4`,
all `N = k + 3 ≥ 3`)**:
multiplying `R_4` by `∏_{i < N - 2} λ_i^2` yields
`Δ_{N+2}[N+1, N+2; 1, 2] * Δ_{N+2}[N-1, N, N+1, N+2; 1, 2, 3, N+2]`. -/
theorem appendix_jac2_R4 {R : Type*} [CommRing R] (k : ℕ) (lam a b : ℕ → R) :
    let pLam : R := ∏ i : Fin (k + 1), lam (i : ℕ) ^ 2
    pLam * (lam (k + 2) ^ 2 *
      gxDeltaDel11 (k + 2) lam a b ⟨k + 1, by omega⟩ (Fin.last (k + 2)) *
      gxDeltaDel22 (k + 2) lam a b ⟨k + 2, by omega⟩ (Fin.last (k + 3))
        (0 : Fin (k + 4)) ⟨1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
        (Fin.lt_def.mpr Nat.zero_lt_one) -
      lam (k + 1) ^ 2 * gxDelta (k + 2) lam a b *
      gxDeltaDel22 (k + 2) lam a b ⟨k + 1, by omega⟩ (Fin.last (k + 3))
        (0 : Fin (k + 4)) ⟨1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
        (Fin.lt_def.mpr Nat.zero_lt_one)) =
      gxDeltaDel22 (k + 3) lam a b ⟨k + 3, by omega⟩ (Fin.last (k + 4))
        (0 : Fin (k + 5)) ⟨1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
        (Fin.lt_def.mpr Nat.zero_lt_one) *
      ((gxDeltaMat (k + 5) lam a b).submatrix
        (del2 ⟨k + 3, by omega⟩ (Fin.last (k + 4))
          (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)))
        (del2 (0 : Fin (k + 5)) ⟨1, by omega⟩ (Fin.lt_def.mpr Nat.zero_lt_one)) |>.submatrix
          (del2 ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega)))
          (del2 (0 : Fin (k + 3)) (Fin.last (k + 2))
            (Fin.lt_def.mpr (by rw [Fin.val_zero, Fin.val_last]; omega)))).det := by
  intro pLam
  let J := (gxDeltaMat (k + 5) lam a b).submatrix
    (del2 ⟨k + 3, by omega⟩ (Fin.last (k + 4))
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)))
    (del2 (0 : Fin (k + 5)) ⟨1, by omega⟩ (Fin.lt_def.mpr Nat.zero_lt_one))
  have hjac := jacobi_two_row_col_det J
    (Fin.lt_def.mpr (by dsimp only; omega) : (⟨k + 1, by omega⟩ : Fin (k + 3)) < ⟨k + 2, by omega⟩)
    (Fin.lt_def.mpr (by rw [Fin.val_zero, Fin.val_last]; omega) :
      (0 : Fin (k + 3)) < Fin.last (k + 2))
  have hJ00 : (J.submatrix (⟨k + 1, by omega⟩ : Fin (k + 3)).succAbove
      (0 : Fin (k + 3)).succAbove).det =
      pLam * lam (k + 2) ^ 2 *
        gxDeltaDel11 (k + 2) lam a b ⟨k + 1, by omega⟩ (Fin.last (k + 2)) := by
    let M0 := (gxDeltaMat (k + 3) lam a b).submatrix
      (⟨k + 1, by omega⟩ : Fin (k + 3)).succAbove (Fin.last (k + 2)).succAbove
    let w : Fin (k + 2) → R := fun r ↦
      if (r : ℕ) < k + 1 then lam (r : ℕ) ^ 2 else lam (k + 2) ^ 2
    have hmat : J.submatrix (⟨k + 1, by omega⟩ : Fin (k + 3)).succAbove
        (0 : Fin (k + 3)).succAbove = Matrix.of fun r s ↦ w r * M0 r s := by
      ext r s
      simp only [J, M0, submatrix_apply, gxDeltaMat_apply, of_apply, w]
      have hr := r.isLt
      have hr_eq : (del2 ⟨k + 3, by omega⟩ (Fin.last (k + 4))
          (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
          ((⟨k + 1, by omega⟩ : Fin (k + 3)).succAbove r) : ℕ) =
          ((⟨k + 1, by omega⟩ : Fin (k + 3)).succAbove r : ℕ) := by
        simp only [del2_last_val, succAbove_val]
        split_ifs <;> omega
      have hs_eq : (del2 (0 : Fin (k + 5)) ⟨1, by omega⟩ (Fin.lt_def.mpr Nat.zero_lt_one)
          ((0 : Fin (k + 3)).succAbove s) : ℕ) =
          ((Fin.last (k + 2)).succAbove s : ℕ) + 3 := by
        rw [del2_zero_one_val, succAbove_zero_val, succAbove_last_val]
      rw [hr_eq, hs_eq, gxDeltaEntry_add_three]
      have hw : (if (r : ℕ) < k + 1 then lam (r : ℕ) ^ 2 else lam (k + 2) ^ 2) =
          lam ((⟨k + 1, by omega⟩ : Fin (k + 3)).succAbove r : ℕ) ^ 2 := by
        simp only [succAbove_val]
        split_ifs
        · rfl
        · exact congrArg (fun x ↦ lam x ^ 2) (by omega)
      rw [hw]
    rw [hmat, Matrix.det_mul_column]
    have hprod : (∏ r : Fin (k + 2), w r) = pLam * lam (k + 2) ^ 2 := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only [w]
        rw [Fin.val_castSucc]
        split_ifs <;> [rfl; omega]
      · simp [w]
    rw [hprod, gxDeltaDel11_def]
  have hJ10 : (J.submatrix (⟨k + 2, by omega⟩ : Fin (k + 3)).succAbove
      (0 : Fin (k + 3)).succAbove).det =
      pLam * lam (k + 1) ^ 2 * gxDelta (k + 2) lam a b :=
    gxDelta_shift3_prefix_det k lam a b ⟨k + 3, by omega⟩ (by dsimp only; omega) _
  have hJ11 : (J.submatrix (⟨k + 2, by omega⟩ : Fin (k + 3)).succAbove
      (Fin.last (k + 2)).succAbove).det =
      gxDeltaDel22 (k + 2) lam a b ⟨k + 2, by omega⟩ (Fin.last (k + 3))
        (0 : Fin (k + 4)) ⟨1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
        (Fin.lt_def.mpr Nat.zero_lt_one) :=
    submatrix2_gxDeltaDel22_eq lam a b _ _ _ _ _ _ _ _ _ _
      (fun r ↦ by
        have hr := r.isLt
        simp only [del2_last_val, succAbove_val]
        split_ifs <;> omega)
      (fun s ↦ by rw [del2_zero_one_val, del2_zero_one_val, succAbove_last_val])
  have hJ01 : (J.submatrix (⟨k + 1, by omega⟩ : Fin (k + 3)).succAbove
      (Fin.last (k + 2)).succAbove).det =
      gxDeltaDel22 (k + 2) lam a b ⟨k + 1, by omega⟩ (Fin.last (k + 3))
        (0 : Fin (k + 4)) ⟨1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
        (Fin.lt_def.mpr Nat.zero_lt_one) :=
    submatrix2_gxDeltaDel22_eq lam a b _ _ _ _ _ _ _ _ _ _
      (fun r ↦ by
        have hr := r.isLt
        simp only [del2_last_val, succAbove_val]
        split_ifs <;> omega)
      (fun s ↦ by rw [del2_zero_one_val, del2_zero_one_val, succAbove_last_val])
  have hJ_det : J.det =
      gxDeltaDel22 (k + 3) lam a b ⟨k + 3, by omega⟩ (Fin.last (k + 4))
        (0 : Fin (k + 5)) ⟨1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
        (Fin.lt_def.mpr Nat.zero_lt_one) :=
    (gxDeltaDel22_def (k + 3) lam a b ⟨k + 3, by omega⟩ (Fin.last (k + 4))
      (0 : Fin (k + 5)) ⟨1, by omega⟩ _ _).symm
  rw [hJ00, hJ11, hJ01, hJ10, hJ_det] at hjac
  change _ * (J.submatrix _ _).det = _ at hjac
  linear_combination -hjac

/-- **Appendix Eq. `\eqref{plu2}` (1st identity at `N + 1`, all `N = M + 2 ≥ 2`)**:
`A_N B_{N+1} - A_{N+1} B_N = Δ_{N+1} * Δ_{N+2}[N+1, N+2; 1, 2]`. -/
theorem appendix_plu2_1_next {R : Type*} [CommRing R] (M : ℕ) (lam a b : ℕ → R) :
    let N := M + 2
    gxMinorA N lam a b * gxMinorB (N + 1) (by omega) lam a b -
      gxMinorA (N + 1) lam a b * gxMinorB N (by omega) lam a b =
      gxDelta (N + 1) lam a b *
        gxDeltaDel22 N lam a b ⟨N, by omega⟩ (Fin.last (N + 1))
          (0 : Fin (N + 2)) ⟨1, by omega⟩
          (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
          (Fin.lt_def.mpr Nat.zero_lt_one) :=
  appendix_plu2_1 (M + 1) lam a b

/-- **Appendix Eq. `\eqref{plu2}` (2nd identity at `N + 1`, all `N = M + 2 ≥ 2`)**:
`C_N B_{N+1} - A_{N+1} D_N = Δ_{N+1} * Δ_{N+2}[N, N+2; 1, 2]`. -/
theorem appendix_plu2_2_next {R : Type*} [CommRing R] (M : ℕ) (lam a b : ℕ → R) :
    let N := M + 2
    gxMinorC N (by omega) lam a b * gxMinorB (N + 1) (by omega) lam a b -
      gxMinorA (N + 1) lam a b * gxMinorD N (by omega) lam a b =
      gxDelta (N + 1) lam a b *
        gxDeltaDel22 N lam a b ⟨N - 1, by omega⟩ (Fin.last (N + 1))
          (0 : Fin (N + 2)) ⟨1, by omega⟩
          (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
          (Fin.lt_def.mpr Nat.zero_lt_one) :=
  appendix_plu2_2 (M + 1) lam a b

/-- **Equality of the `(N - 2) × (N - 2)` cofactor minors in `\eqref{jac2}` (all `N = k + 3 ≥ 3`)**:
deleting rows `{N-1, N+1}` then `{N-2, N-1}` gives the same submatrix as deleting `{N, N+1}`
then `{N-2, N-1}`. -/
theorem appendix_jac2_33_eq {R : Type*} [CommRing R] (k : ℕ) (lam a b : ℕ → R) :
    ((gxDeltaMat (k + 5) lam a b).submatrix
      (del2 ⟨k + 2, by omega⟩ (Fin.last (k + 4))
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)))
      (del2 (0 : Fin (k + 5)) ⟨1, by omega⟩ (Fin.lt_def.mpr Nat.zero_lt_one)) |>.submatrix
        (del2 ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega)))
        (del2 (0 : Fin (k + 3)) (Fin.last (k + 2))
          (Fin.lt_def.mpr (by rw [Fin.val_zero, Fin.val_last]; omega)))).det =
    ((gxDeltaMat (k + 5) lam a b).submatrix
      (del2 ⟨k + 3, by omega⟩ (Fin.last (k + 4))
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)))
      (del2 (0 : Fin (k + 5)) ⟨1, by omega⟩ (Fin.lt_def.mpr Nat.zero_lt_one)) |>.submatrix
        (del2 ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega)))
        (del2 (0 : Fin (k + 3)) (Fin.last (k + 2))
          (Fin.lt_def.mpr (by rw [Fin.val_zero, Fin.val_last]; omega)))).det := by
  congr 1; ext r s
  have hr := r.isLt
  simp only [submatrix_apply, gxDeltaMat_apply]
  refine congrArg₂ (gxDeltaEntry lam a b) ?_ rfl
  simp only [del2_val, Fin.val_last]
  split_ifs <;> omega

private lemma appendix_jac_AB_aux {R : Type*} [CommRing R] (M : ℕ) (lam a b : ℕ → R)
    (c : ℕ) (hc : c ≤ 1) :
    let J := (gxDeltaMat (M + 4) lam a b).submatrix
      (Fin.last (M + 3)).succAbove (⟨c, by omega⟩ : Fin (M + 4)).succAbove
    gxDeltaDel22 (M + 2) lam a b ⟨M + 1, by omega⟩ (Fin.last (M + 3))
      (0 : Fin (M + 4)) ⟨1, by omega⟩
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
      (Fin.lt_def.mpr Nat.zero_lt_one) *
      ((gxDeltaMat (M + 3) lam a b).submatrix
        (Fin.last (M + 2)).succAbove (⟨c, by omega⟩ : Fin (M + 3)).succAbove).det -
    gxDeltaDel22 (M + 2) lam a b ⟨M + 2, by omega⟩ (Fin.last (M + 3))
      (0 : Fin (M + 4)) ⟨1, by omega⟩
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
      (Fin.lt_def.mpr Nat.zero_lt_one) *
      ((gxDeltaMat (M + 3) lam a b).submatrix
        (⟨M + 1, by omega⟩ : Fin (M + 3)).succAbove
        (⟨c, by omega⟩ : Fin (M + 3)).succAbove).det =
    J.det *
      gxDeltaDel22 (M + 1) lam a b ⟨M + 1, by omega⟩ (Fin.last (M + 2))
        (0 : Fin (M + 3)) ⟨1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
        (Fin.lt_def.mpr Nat.zero_lt_one) := by
  intro J
  have hi : (⟨M + 1, by omega⟩ : Fin (M + 3)) < Fin.last (M + 2) :=
    Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)
  have hj : (0 : Fin (M + 3)) < Fin.last (M + 2) :=
    Fin.lt_def.mpr (by rw [Fin.val_zero, Fin.val_last]; omega)
  have hjac := jacobi_two_row_col_det J hi hj
  have h00 : (J.submatrix (⟨M + 1, by omega⟩ : Fin (M + 3)).succAbove
      (0 : Fin (M + 3)).succAbove).det =
      gxDeltaDel22 (M + 2) lam a b ⟨M + 1, by omega⟩ (Fin.last (M + 3))
        (0 : Fin (M + 4)) ⟨1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
        (Fin.lt_def.mpr Nat.zero_lt_one) :=
    submatrix2_gxDeltaDel22_eq lam a b _ _ _ _ _ _ _ _ _ _
      (fun r ↦ by rw [succAbove_last_val, succAbove_val, del2_last_val])
      (fun s ↦ by
        rw [succAbove_val, succAbove_zero_val, del2_zero_one_val]
        dsimp only
        split_ifs <;> omega)
  have h10 : (J.submatrix (Fin.last (M + 2)).succAbove (0 : Fin (M + 3)).succAbove).det =
      gxDeltaDel22 (M + 2) lam a b ⟨M + 2, by omega⟩ (Fin.last (M + 3))
        (0 : Fin (M + 4)) ⟨1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
        (Fin.lt_def.mpr Nat.zero_lt_one) :=
    submatrix2_gxDeltaDel22_eq lam a b _ _ _ _ _ _ _ _ _ _
      (fun r ↦ by
        have hr := r.isLt
        simp only [succAbove_last_val, del2_last_val]
        simp [hr])
      (fun s ↦ by
        rw [succAbove_val, succAbove_zero_val, del2_zero_one_val]
        dsimp only
        split_ifs <;> omega)
  have h01 : (J.submatrix (⟨M + 1, by omega⟩ : Fin (M + 3)).succAbove
      (Fin.last (M + 2)).succAbove).det =
      ((gxDeltaMat (M + 3) lam a b).submatrix
        (⟨M + 1, by omega⟩ : Fin (M + 3)).succAbove
        (⟨c, by omega⟩ : Fin (M + 3)).succAbove).det :=
    submatrix2_gxDelta_det_eq lam a b _ _ _ _ _ _
      (fun r ↦ by rw [succAbove_last_val])
      (fun s ↦ by
        simp only [succAbove_val, Fin.val_last]
        split_ifs <;> omega)
  have h11 : (J.submatrix (Fin.last (M + 2)).succAbove (Fin.last (M + 2)).succAbove).det =
      ((gxDeltaMat (M + 3) lam a b).submatrix
        (Fin.last (M + 2)).succAbove
        (⟨c, by omega⟩ : Fin (M + 3)).succAbove).det :=
    submatrix2_gxDelta_det_eq lam a b _ _ _ _ _ _
      (fun r ↦ by rw [succAbove_last_val, succAbove_last_val])
      (fun s ↦ by
        simp only [succAbove_val, Fin.val_last]
        split_ifs <;> omega)
  have h22 : (J.submatrix (del2 ⟨M + 1, by omega⟩ (Fin.last (M + 2)) hi)
      (del2 (0 : Fin (M + 3)) (Fin.last (M + 2)) hj)).det =
      gxDeltaDel22 (M + 1) lam a b ⟨M + 1, by omega⟩ (Fin.last (M + 2))
        (0 : Fin (M + 3)) ⟨1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
        (Fin.lt_def.mpr Nat.zero_lt_one) :=
    submatrix2_gxDeltaDel22_eq lam a b _ _ _ _ _ _ _ _ _ _
      (fun r ↦ by rw [succAbove_last_val])
      (fun s ↦ by
        simp only [succAbove_val, del2_zero_last_val, del2_zero_one_val]
        split_ifs <;> omega)
  rw [h00, h11, h01, h10, h22] at hjac
  linear_combination -hjac

/-- **Jacobi identity on `A_{N+1}` (`\eqref{wn4}`, all `N = M + 2 ≥ 2`)**:
`Δ_{N+2}[N, N+2; 1, 2] * A_N - Δ_{N+2}[N+1, N+2; 1, 2] * C_N = A_{N+1} * Δ_{N+1}[N, N+1; 1, 2]`. -/
theorem appendix_jac_A_next {R : Type*} [CommRing R] (M : ℕ) (lam a b : ℕ → R) :
    let N := M + 2
    gxDeltaDel22 N lam a b ⟨M + 1, by omega⟩ (Fin.last (N + 1))
      (0 : Fin (N + 2)) ⟨1, by omega⟩
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
      (Fin.lt_def.mpr Nat.zero_lt_one) * gxMinorA N lam a b -
    gxDeltaDel22 N lam a b ⟨N, by omega⟩ (Fin.last (N + 1))
      (0 : Fin (N + 2)) ⟨1, by omega⟩
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
      (Fin.lt_def.mpr Nat.zero_lt_one) * gxMinorC N (by omega) lam a b =
    gxMinorA (N + 1) lam a b *
      gxDeltaDel22 (M + 1) lam a b ⟨M + 1, by omega⟩ (Fin.last N)
        (0 : Fin (N + 1)) ⟨1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
        (Fin.lt_def.mpr Nat.zero_lt_one) := by
  intro N
  dsimp only [N]
  have haux := appendix_jac_AB_aux M lam a b 0 (Nat.zero_le 1)
  rw [gxMinorA_def (M + 2), gxMinorC_def (M + 2) (by omega), gxMinorA_def (M + 3)]
  exact haux

/-- **Jacobi identity on `B_{N+1}` (`\eqref{wn4}`, all `N = M + 2 ≥ 2`)**:
`Δ_{N+2}[N, N+2; 1, 2] * B_N - Δ_{N+2}[N+1, N+2; 1, 2] * D_N = B_{N+1} * Δ_{N+1}[N, N+1; 1, 2]`. -/
theorem appendix_jac_B_next {R : Type*} [CommRing R] (M : ℕ) (lam a b : ℕ → R) :
    let N := M + 2
    gxDeltaDel22 N lam a b ⟨M + 1, by omega⟩ (Fin.last (N + 1))
      (0 : Fin (N + 2)) ⟨1, by omega⟩
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
      (Fin.lt_def.mpr Nat.zero_lt_one) * gxMinorB N (by omega) lam a b -
    gxDeltaDel22 N lam a b ⟨N, by omega⟩ (Fin.last (N + 1))
      (0 : Fin (N + 2)) ⟨1, by omega⟩
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
      (Fin.lt_def.mpr Nat.zero_lt_one) * gxMinorD N (by omega) lam a b =
    gxMinorB (N + 1) (by omega) lam a b *
      gxDeltaDel22 (M + 1) lam a b ⟨M + 1, by omega⟩ (Fin.last N)
        (0 : Fin (N + 1)) ⟨1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
        (Fin.lt_def.mpr Nat.zero_lt_one) := by
  intro N
  dsimp only [N]
  have haux := appendix_jac_AB_aux M lam a b 1 (le_refl 1)
  rw [gxMinorB_def (M + 2) (by omega), gxMinorD_def (M + 2) (by omega),
    gxMinorB_def (M + 3) (by omega)]
  exact haux

end AppendixNextAndJacobi

end Papers.arxiv_2301_02495
