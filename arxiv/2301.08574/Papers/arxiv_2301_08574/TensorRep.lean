module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Razumov, "On Poincar\'e-Birkhoff-Witt
   basis of quantum general linear superalgebra", arXiv:2301.08574 (v1),
   https://arxiv.org/abs/2301.08574. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08574.GradedTensorSquare

import Mathlib.Tactic

/-!
# Graded Tensor-Square Representation and Nonvanishing of Even Root-Vector Squares

This module completes the verification that the tensor-square matrices `rhoSqE`, `rhoSqF`,
`rhoSqK` satisfy all defining relations `UqRel` of `U_q(gl_{M|N})` at any generic parameter
`q = exp ħ`, constructs the algebra homomorphisms `rhoSqRep` and `rhoSqRepEnd`, and proves
unconditionally under standard Lean axioms that `E_{ij}^2 ≠ 0` for every even positive root
(`parityIdx M i + parityIdx M j = 0`, `i < j`), formalizing the mathematical content of line 477
of `arXiv.tex`.

## Main declarations

- `rhoSq_rel`, `rhoSqRep`, `rhoSqRepEnd`: graded tensor-square representation `ρ^{⊗2}` of
  `U_q(gl_{M|N})` on `ℂ_{M|N} ⊗ ℂ_{M|N}`.
- `eGen_even_sq_ne_zero`: `E_i^2 ≠ 0` for every even simple generator (`i + 1 ≠ M` in 0-based
  indexing).
- `rootE_even_sq_ne_zero`: `E_{ij}^2 ≠ 0` for every even positive root vector (`i < j` and
  `parityIdx M i + parityIdx M j = 0`).

## Source correspondence

- `arXiv.tex`, Section 3 and Section 4 (line 477).

## Formalization Notes

- In `arXiv.tex` line 477 (`arXiv:2301.08574v1`), the concluding summary sentence misprints
  `\oo` for `\oz` ("if `[i] + [j] = \oo` then `E_{ij}^2 ≠ 0`"); `rootE_even_sq_ne_zero` proves the
  repaired statement for `[i] + [j] = \oz` (`parityIdx M i + parityIdx M j = 0`).
-/

@[expose] public section

namespace Papers.arxiv_2301_08574

private lemma rhoSq_quartic_e_aux {ħ : ℂ}
    {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) :
    qSupercommAt ħ M N
      (simpleLatticeRoot ⟨M - 2, by omega⟩ + simpleLatticeRoot ⟨M - 1, by omega⟩ +
        simpleLatticeRoot ⟨M, by omega⟩)
      (simpleLatticeRoot ⟨M - 1, by omega⟩)
      (qSupercommAt ħ M N
        (simpleLatticeRoot ⟨M - 2, by omega⟩ + simpleLatticeRoot ⟨M - 1, by omega⟩)
        (simpleLatticeRoot ⟨M, by omega⟩)
        (qSupercommAt ħ M N (simpleLatticeRoot ⟨M - 2, by omega⟩)
          (simpleLatticeRoot ⟨M - 1, by omega⟩)
          (rhoSqE ħ (M := M) (N := N) ⟨M - 2, by omega⟩)
          (rhoSqE ħ (M := M) (N := N) ⟨M - 1, by omega⟩))
        (rhoSqE ħ (M := M) (N := N) ⟨M, by omega⟩))
      (rhoSqE ħ (M := M) (N := N) ⟨M - 1, by omega⟩) = 0 := by
  let i0 : Fin (M + N - 1) := ⟨M - 2, by omega⟩
  let i1 : Fin (M + N - 1) := ⟨M - 1, by omega⟩
  let i2 : Fin (M + N - 1) := ⟨M, by omega⟩
  change qSupercommAt ħ M N
    (simpleLatticeRoot i0 + simpleLatticeRoot i1 + simpleLatticeRoot i2) (simpleLatticeRoot i1)
    (qSupercommAt ħ M N (simpleLatticeRoot i0 + simpleLatticeRoot i1) (simpleLatticeRoot i2)
      (qSupercommAt ħ M N (simpleLatticeRoot i0) (simpleLatticeRoot i1)
        (rhoSqE ħ i0) (rhoSqE ħ i1))
      (rhoSqE ħ i2))
    (rhoSqE ħ i1) = 0
  have hp0 : rootParity M N (simpleLatticeRoot i0) = 0 := by
    rw [rootParity_simple]; simp [i0]; omega
  have hp1 : rootParity M N (simpleLatticeRoot i1) = 1 := by
    rw [rootParity_simple]; simp [i1]; omega
  have hp2 : rootParity M N (simpleLatticeRoot i2) = 0 := by
    rw [rootParity_simple]; simp [i2]
  have hc1 : qSupercommCoeff ħ M N (simpleLatticeRoot i0) (simpleLatticeRoot i1) = qPow ħ 1 := by
    rw [qSupercommCoeff_pos_pos ħ (zero_rootLt_simple i0) (zero_rootLt_simple i1), hp0,
      Superalgebra.koszulSign_zero_left, rootBilin_simple]
    have hne : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    have hs : i0.val + 1 = i1.val := by dsimp [i0, i1]; omega
    have hd : dIdx M (⟨i1.val, by omega⟩ : Fin (M + N)) = 1 := dIdx_of_lt (by dsimp [i1]; omega)
    simp [hne, hs, hd]
  have hc2 : qSupercommCoeff ħ M N (simpleLatticeRoot i0 + simpleLatticeRoot i1)
      (simpleLatticeRoot i2) = qPow ħ (-1) := by
    rw [qSupercommCoeff_pos_pos ħ (rootLt_zero_add (zero_rootLt_simple i0) (zero_rootLt_simple i1))
      (zero_rootLt_simple i2), map_add, hp0, hp2]
    simp only [zero_add, Superalgebra.koszulSign_zero_right, Units.val_one, Int.cast_one, one_mul,
      rootBilin_add_left]
    have hb02 : rootBilin M N (simpleLatticeRoot i0) (simpleLatticeRoot i2) = 0 := by
      rw [rootBilin_simple]
      have hne : i0 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
      have hs1 : i0.val + 1 ≠ i2.val := by dsimp [i0, i2]; omega
      have hs2 : i2.val + 1 ≠ i0.val := by dsimp [i0, i2]; omega
      simp [hne, hs1, hs2]
    have hb12 : rootBilin M N (simpleLatticeRoot i1) (simpleLatticeRoot i2) = 1 := by
      rw [rootBilin_simple]
      have hne : i1 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
      have hs : i1.val + 1 = i2.val := by dsimp [i1, i2]; omega
      have hd : dIdx M (⟨i2.val, by omega⟩ : Fin (M + N)) = -1 :=
        dIdx_of_le (by dsimp [i2]; omega)
      simp [hne, hs, hd]
    rw [hb02, hb12, zero_add, Int.cast_one]
  have hc3 : qSupercommCoeff ħ M N
      (simpleLatticeRoot i0 + simpleLatticeRoot i1 + simpleLatticeRoot i2)
      (simpleLatticeRoot i1) = -1 := by
    rw [qSupercommCoeff_pos_pos ħ
      (rootLt_zero_add (rootLt_zero_add (zero_rootLt_simple i0) (zero_rootLt_simple i1))
        (zero_rootLt_simple i2)) (zero_rootLt_simple i1),
      map_add, map_add, hp0, hp1, hp2]
    simp only [zero_add, add_zero, Superalgebra.koszulSign_one_one, Units.val_neg,
      Units.val_one, Int.cast_neg, Int.cast_one, rootBilin_add_left]
    have hb01 : rootBilin M N (simpleLatticeRoot i0) (simpleLatticeRoot i1) = -1 := by
      rw [rootBilin_simple]
      have hne : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
      have hs : i0.val + 1 = i1.val := by dsimp [i0, i1]; omega
      have hd : dIdx M (⟨i1.val, by omega⟩ : Fin (M + N)) = 1 := dIdx_of_lt (by dsimp [i1]; omega)
      simp [hne, hs, hd]
    have hb11 : rootBilin M N (simpleLatticeRoot i1) (simpleLatticeRoot i1) = 0 := by
      rw [rootBilin_simple_self, dIdx_of_lt (by dsimp [i1]; omega),
        dIdx_of_le (by dsimp [i1]; omega), add_neg_cancel]
    have hb21 : rootBilin M N (simpleLatticeRoot i2) (simpleLatticeRoot i1) = 1 := by
      rw [rootBilin_comm, rootBilin_simple]
      have hne : i1 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
      have hs : i1.val + 1 = i2.val := by dsimp [i1, i2]; omega
      have hd : dIdx M (⟨i2.val, by omega⟩ : Fin (M + N)) = -1 :=
        dIdx_of_le (by dsimp [i2]; omega)
      simp [hne, hs, hd]
    rw [hb01, hb11, hb21, add_zero, neg_add_cancel, Int.cast_zero, neg_zero, qPow_zero, mul_one]
  set q := qPow ħ 1
  have hq0 : q ≠ 0 := qPow_ne_zero ħ 1
  have hqinv : qPow ħ (-1) = q⁻¹ := qPow_neg ħ 1
  rw [qSupercommAt_def, qSupercommAt_def, qSupercommAt_def, hc1, hc2, hc3, hqinv, neg_smul,
    one_smul, sub_neg_eq_add]
  have hhx_y : fundK ħ M N (cartanCoroot M N i0) * fundE M N i1 =
      q⁻¹ • (fundE M N i1 * fundK ħ M N (cartanCoroot M N i0)) := by
    rw [fundK_cartanCoroot_mul_fundE, rootBilin_simple]
    have hne : i1 ≠ i0 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    have hns : i1.val + 1 ≠ i0.val := by dsimp [i0, i1]; omega
    have hs : i0.val + 1 = i1.val := by dsimp [i0, i1]; omega
    have hd : dIdx M (⟨i1.val, by omega⟩ : Fin (M + N)) = 1 := dIdx_of_lt (by dsimp [i1]; omega)
    simp [hne, hns, hs, hd, q, qPow_neg]
  have hhx_z : fundK ħ M N (cartanCoroot M N i0) * fundE M N i2 =
      fundE M N i2 * fundK ħ M N (cartanCoroot M N i0) := by
    rw [fundK_cartanCoroot_mul_fundE, rootBilin_simple]
    have hne : i2 ≠ i0 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
    have hns1 : i2.val + 1 ≠ i0.val := by dsimp [i0, i2]; omega
    have hns2 : i0.val + 1 ≠ i2.val := by dsimp [i0, i2]; omega
    simp [hne, hns1, hns2]
  have hhy_x : fundK ħ M N (cartanCoroot M N i1) * fundE M N i0 =
      q⁻¹ • (fundE M N i0 * fundK ħ M N (cartanCoroot M N i1)) := by
    rw [fundK_cartanCoroot_mul_fundE, rootBilin_simple]
    have hne : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    have hs : i0.val + 1 = i1.val := by dsimp [i0, i1]; omega
    have hd : dIdx M (⟨i1.val, by omega⟩ : Fin (M + N)) = 1 := dIdx_of_lt (by dsimp [i1]; omega)
    simp [hne, hs, hd, q, qPow_neg]
  have hhy_y : fundK ħ M N (cartanCoroot M N i1) * fundE M N i1 =
      fundE M N i1 * fundK ħ M N (cartanCoroot M N i1) := by
    rw [fundK_cartanCoroot_mul_fundE, rootBilin_simple_self, dIdx_of_lt (by dsimp [i1]; omega),
      dIdx_of_le (by dsimp [i1]; omega), add_neg_cancel]
    simp
  have hhy_z : fundK ħ M N (cartanCoroot M N i1) * fundE M N i2 =
      q • (fundE M N i2 * fundK ħ M N (cartanCoroot M N i1)) := by
    rw [fundK_cartanCoroot_mul_fundE, rootBilin_simple]
    have hne : i2 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
    have hns1 : i2.val + 1 ≠ i1.val := by dsimp [i1, i2]; omega
    have hs : i1.val + 1 = i2.val := by dsimp [i1, i2]; omega
    have hd : dIdx M (⟨i2.val, by omega⟩ : Fin (M + N)) = -1 :=
      dIdx_of_le (by dsimp [i2]; omega)
    simp [hne, hns1, hs, hd, q]
  have hhz_x : fundK ħ M N (cartanCoroot M N i2) * fundE M N i0 =
      fundE M N i0 * fundK ħ M N (cartanCoroot M N i2) := by
    rw [fundK_cartanCoroot_mul_fundE, rootBilin_simple]
    have hne : i0 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
    have hns1 : i0.val + 1 ≠ i2.val := by dsimp [i0, i2]; omega
    have hns2 : i2.val + 1 ≠ i0.val := by dsimp [i0, i2]; omega
    simp [hne, hns1, hns2]
  have hhz_y : fundK ħ M N (cartanCoroot M N i2) * fundE M N i1 =
      q • (fundE M N i1 * fundK ħ M N (cartanCoroot M N i2)) := by
    rw [fundK_cartanCoroot_mul_fundE, rootBilin_simple]
    have hne : i1 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
    have hs : i1.val + 1 = i2.val := by dsimp [i1, i2]; omega
    have hd : dIdx M (⟨i2.val, by omega⟩ : Fin (M + N)) = -1 :=
      dIdx_of_le (by dsimp [i2]; omega)
    simp [hne, hs, hd, q]
  have hx_gr : fundE M N i0 ∈ glMNGrading M N 0 := hp0 ▸ fundE_mem_glMNGrading M N i0
  have hy_gr : fundE M N i1 ∈ glMNGrading M N 1 := hp1 ▸ fundE_mem_glMNGrading M N i1
  have hz_gr : fundE M N i2 ∈ glMNGrading M N 0 := hp2 ▸ fundE_mem_glMNGrading M N i2
  have hyx : fundE M N i1 * fundE M N i0 = 0 := by
    rw [fundE_mul]; simp [show i1.val + 1 ≠ i0.val by dsimp [i0, i1]; omega]
  have hzy : fundE M N i2 * fundE M N i1 = 0 := by
    rw [fundE_mul]; simp [show i2.val + 1 ≠ i1.val by dsimp [i1, i2]; omega]
  have hxz : fundE M N i0 * fundE M N i2 = 0 := by
    rw [fundE_mul]; simp [show i0.val + 1 ≠ i2.val by dsimp [i0, i2]; omega]
  have hzx : fundE M N i2 * fundE M N i0 = 0 := by
    rw [fundE_mul]; simp [show i2.val + 1 ≠ i0.val by dsimp [i0, i2]; omega]
  rw [rhoSqE_def, rhoSqE_def, rhoSqE_def, hp0, hp1, hp2]
  exact quartic_serre_tensor_e hq0 hx_gr hy_gr hz_gr (fundE_mul_self M N i1) hyx hzy hxz hzx
    (fundE_cubic_zero i1 i2) hhx_y hhx_z hhy_x hhy_y hhy_z hhz_x hhz_y

private lemma rhoSq_quartic_f_aux {ħ : ℂ}
    {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) :
    qSupercommAt ħ M N (-simpleLatticeRoot ⟨M - 1, by omega⟩)
      (-simpleLatticeRoot ⟨M, by omega⟩ - simpleLatticeRoot ⟨M - 1, by omega⟩ -
        simpleLatticeRoot ⟨M - 2, by omega⟩)
      (rhoSqF ħ (M := M) (N := N) ⟨M - 1, by omega⟩)
      (qSupercommAt ħ M N (-simpleLatticeRoot ⟨M, by omega⟩)
        (-simpleLatticeRoot ⟨M - 1, by omega⟩ - simpleLatticeRoot ⟨M - 2, by omega⟩)
        (rhoSqF ħ (M := M) (N := N) ⟨M, by omega⟩)
        (qSupercommAt ħ M N (-simpleLatticeRoot ⟨M - 1, by omega⟩)
          (-simpleLatticeRoot ⟨M - 2, by omega⟩)
          (rhoSqF ħ (M := M) (N := N) ⟨M - 1, by omega⟩)
          (rhoSqF ħ (M := M) (N := N) ⟨M - 2, by omega⟩))) = 0 := by
  let i0 : Fin (M + N - 1) := ⟨M - 2, by omega⟩
  let i1 : Fin (M + N - 1) := ⟨M - 1, by omega⟩
  let i2 : Fin (M + N - 1) := ⟨M, by omega⟩
  change qSupercommAt ħ M N (-simpleLatticeRoot i1)
    (-simpleLatticeRoot i2 - simpleLatticeRoot i1 - simpleLatticeRoot i0)
    (rhoSqF ħ i1)
    (qSupercommAt ħ M N (-simpleLatticeRoot i2)
      (-simpleLatticeRoot i1 - simpleLatticeRoot i0)
      (rhoSqF ħ i2)
      (qSupercommAt ħ M N (-simpleLatticeRoot i1) (-simpleLatticeRoot i0)
        (rhoSqF ħ i1) (rhoSqF ħ i0))) = 0
  have hp0 : rootParity M N (simpleLatticeRoot i0) = 0 := by
    rw [rootParity_simple]; simp [i0]; omega
  have hp1 : rootParity M N (simpleLatticeRoot i1) = 1 := by
    rw [rootParity_simple]; simp [i1]; omega
  have hp2 : rootParity M N (simpleLatticeRoot i2) = 0 := by
    rw [rootParity_simple]; simp [i2]
  have hc1 : qSupercommCoeff ħ M N (-simpleLatticeRoot i1) (-simpleLatticeRoot i0) =
      qPow ħ (-1) := by
    rw [qSupercommCoeff_neg_neg ħ (neg_simple_rootLt_zero i1) (neg_simple_rootLt_zero i0),
      rootParity_neg, rootParity_neg, hp0, hp1, Superalgebra.koszulSign_zero_right, Units.val_one,
      Int.cast_one, one_mul, rootBilin_neg_neg, rootBilin_comm, rootBilin_simple]
    have hne : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    have hs : i0.val + 1 = i1.val := by dsimp [i0, i1]; omega
    have hd : dIdx M (⟨i1.val, by omega⟩ : Fin (M + N)) = 1 := dIdx_of_lt (by dsimp [i1]; omega)
    simp [hne, hs, hd]
  have hc2 : qSupercommCoeff ħ M N (-simpleLatticeRoot i2)
      (-simpleLatticeRoot i1 - simpleLatticeRoot i0) = qPow ħ 1 := by
    have hn10 : -simpleLatticeRoot i1 - simpleLatticeRoot i0 =
        -(simpleLatticeRoot i1 + simpleLatticeRoot i0) := by rw [sub_eq_add_neg, neg_add]
    have hlt : rootLt M N (-simpleLatticeRoot i1 - simpleLatticeRoot i0) 0 := by
      rw [sub_eq_add_neg]
      exact rootLt_add_zero (neg_simple_rootLt_zero i1) (neg_simple_rootLt_zero i0)
    rw [qSupercommCoeff_neg_neg ħ (neg_simple_rootLt_zero i2) hlt, hn10, rootParity_neg,
      rootParity_neg, hp2, Superalgebra.koszulSign_zero_left, Units.val_one, Int.cast_one, one_mul,
      rootBilin_neg_neg, rootBilin_add_right]
    have hb21 : rootBilin M N (simpleLatticeRoot i2) (simpleLatticeRoot i1) = 1 := by
      rw [rootBilin_comm, rootBilin_simple]
      have hne : i1 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
      have hs : i1.val + 1 = i2.val := by dsimp [i1, i2]; omega
      have hd : dIdx M (⟨i2.val, by omega⟩ : Fin (M + N)) = -1 :=
        dIdx_of_le (by dsimp [i2]; omega)
      simp [hne, hs, hd]
    have hb20 : rootBilin M N (simpleLatticeRoot i2) (simpleLatticeRoot i0) = 0 := by
      rw [rootBilin_simple]
      have hne : i2 ≠ i0 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
      have hns1 : i2.val + 1 ≠ i0.val := by dsimp [i0, i2]; omega
      have hns2 : i0.val + 1 ≠ i2.val := by dsimp [i0, i2]; omega
      simp [hne, hns1, hns2]
    rw [hb21, hb20, add_zero, Int.cast_one]
  have hc3 : qSupercommCoeff ħ M N (-simpleLatticeRoot i1)
      (-simpleLatticeRoot i2 - simpleLatticeRoot i1 - simpleLatticeRoot i0) = -1 := by
    have hn210 : -simpleLatticeRoot i2 - simpleLatticeRoot i1 - simpleLatticeRoot i0 =
        -(simpleLatticeRoot i2 + simpleLatticeRoot i1 + simpleLatticeRoot i0) := by
      simp only [sub_eq_add_neg, neg_add, add_assoc]
    have hlt : rootLt M N
        (-simpleLatticeRoot i2 - simpleLatticeRoot i1 - simpleLatticeRoot i0) 0 := by
      simp only [sub_eq_add_neg]
      exact rootLt_add_zero
        (rootLt_add_zero (neg_simple_rootLt_zero i2) (neg_simple_rootLt_zero i1))
        (neg_simple_rootLt_zero i0)
    rw [qSupercommCoeff_neg_neg ħ (neg_simple_rootLt_zero i1) hlt, hn210, rootParity_neg,
      rootParity_neg, map_add, map_add, hp0, hp1, hp2, zero_add, add_zero,
      Superalgebra.koszulSign_one_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      rootBilin_neg_neg, rootBilin_add_right, rootBilin_add_right]
    have hb12 : rootBilin M N (simpleLatticeRoot i1) (simpleLatticeRoot i2) = 1 := by
      rw [rootBilin_simple]
      have hne : i1 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
      have hs : i1.val + 1 = i2.val := by dsimp [i1, i2]; omega
      have hd : dIdx M (⟨i2.val, by omega⟩ : Fin (M + N)) = -1 :=
        dIdx_of_le (by dsimp [i2]; omega)
      simp [hne, hs, hd]
    have hb11 : rootBilin M N (simpleLatticeRoot i1) (simpleLatticeRoot i1) = 0 := by
      rw [rootBilin_simple_self, dIdx_of_lt (by dsimp [i1]; omega),
        dIdx_of_le (by dsimp [i1]; omega), add_neg_cancel]
    have hb10 : rootBilin M N (simpleLatticeRoot i1) (simpleLatticeRoot i0) = -1 := by
      rw [rootBilin_comm, rootBilin_simple]
      have hne : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
      have hs : i0.val + 1 = i1.val := by dsimp [i0, i1]; omega
      have hd : dIdx M (⟨i1.val, by omega⟩ : Fin (M + N)) = 1 := dIdx_of_lt (by dsimp [i1]; omega)
      simp [hne, hs, hd]
    rw [hb12, hb11, hb10, add_zero, add_neg_cancel, Int.cast_zero, qPow_zero, mul_one]
  set q := qPow ħ 1
  have hq0 : q ≠ 0 := qPow_ne_zero ħ 1
  have hqinv : qPow ħ (-1) = q⁻¹ := qPow_neg ħ 1
  rw [qSupercommAt_def, qSupercommAt_def, qSupercommAt_def, hc1, hc2, hc3, hqinv, neg_smul,
    one_smul, sub_neg_eq_add]
  have hhx_y : fundK ħ M N (-cartanCoroot M N i0) * fundF M N i1 =
      q⁻¹ • (fundF M N i1 * fundK ħ M N (-cartanCoroot M N i0)) := by
    rw [fundK_neg_cartanCoroot_mul_fundF, rootBilin_simple]
    have hne : i1 ≠ i0 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    have hns : i1.val + 1 ≠ i0.val := by dsimp [i0, i1]; omega
    have hs : i0.val + 1 = i1.val := by dsimp [i0, i1]; omega
    have hd : dIdx M (⟨i1.val, by omega⟩ : Fin (M + N)) = 1 := dIdx_of_lt (by dsimp [i1]; omega)
    simp [hne, hns, hs, hd, q, qPow_neg]
  have hhx_z : fundK ħ M N (-cartanCoroot M N i0) * fundF M N i2 =
      fundF M N i2 * fundK ħ M N (-cartanCoroot M N i0) := by
    rw [fundK_neg_cartanCoroot_mul_fundF, rootBilin_simple]
    have hne : i2 ≠ i0 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
    have hns1 : i2.val + 1 ≠ i0.val := by dsimp [i0, i2]; omega
    have hns2 : i0.val + 1 ≠ i2.val := by dsimp [i0, i2]; omega
    simp [hne, hns1, hns2]
  have hhy_x : fundK ħ M N (-cartanCoroot M N i1) * fundF M N i0 =
      q⁻¹ • (fundF M N i0 * fundK ħ M N (-cartanCoroot M N i1)) := by
    rw [fundK_neg_cartanCoroot_mul_fundF, rootBilin_simple]
    have hne : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    have hs : i0.val + 1 = i1.val := by dsimp [i0, i1]; omega
    have hd : dIdx M (⟨i1.val, by omega⟩ : Fin (M + N)) = 1 := dIdx_of_lt (by dsimp [i1]; omega)
    simp [hne, hs, hd, q, qPow_neg]
  have hhy_y : fundK ħ M N (-cartanCoroot M N i1) * fundF M N i1 =
      fundF M N i1 * fundK ħ M N (-cartanCoroot M N i1) := by
    rw [fundK_neg_cartanCoroot_mul_fundF, rootBilin_simple_self, dIdx_of_lt (by dsimp [i1]; omega),
      dIdx_of_le (by dsimp [i1]; omega), add_neg_cancel]
    simp
  have hhy_z : fundK ħ M N (-cartanCoroot M N i1) * fundF M N i2 =
      q • (fundF M N i2 * fundK ħ M N (-cartanCoroot M N i1)) := by
    rw [fundK_neg_cartanCoroot_mul_fundF, rootBilin_simple]
    have hne : i2 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
    have hns1 : i2.val + 1 ≠ i1.val := by dsimp [i1, i2]; omega
    have hs : i1.val + 1 = i2.val := by dsimp [i1, i2]; omega
    have hd : dIdx M (⟨i2.val, by omega⟩ : Fin (M + N)) = -1 :=
      dIdx_of_le (by dsimp [i2]; omega)
    simp [hne, hns1, hs, hd, q]
  have hhz_x : fundK ħ M N (-cartanCoroot M N i2) * fundF M N i0 =
      fundF M N i0 * fundK ħ M N (-cartanCoroot M N i2) := by
    rw [fundK_neg_cartanCoroot_mul_fundF, rootBilin_simple]
    have hne : i0 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
    have hns1 : i0.val + 1 ≠ i2.val := by dsimp [i0, i2]; omega
    have hns2 : i2.val + 1 ≠ i0.val := by dsimp [i0, i2]; omega
    simp [hne, hns1, hns2]
  have hhz_y : fundK ħ M N (-cartanCoroot M N i2) * fundF M N i1 =
      q • (fundF M N i1 * fundK ħ M N (-cartanCoroot M N i2)) := by
    rw [fundK_neg_cartanCoroot_mul_fundF, rootBilin_simple]
    have hne : i1 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
    have hs : i1.val + 1 = i2.val := by dsimp [i1, i2]; omega
    have hd : dIdx M (⟨i2.val, by omega⟩ : Fin (M + N)) = -1 :=
      dIdx_of_le (by dsimp [i2]; omega)
    simp [hne, hs, hd, q]
  have hx_gr : fundF M N i0 ∈ glMNGrading M N 0 := hp0 ▸ fundF_mem_glMNGrading M N i0
  have hy_gr : fundF M N i1 ∈ glMNGrading M N 1 := hp1 ▸ fundF_mem_glMNGrading M N i1
  have hz_gr : fundF M N i2 ∈ glMNGrading M N 0 := hp2 ▸ fundF_mem_glMNGrading M N i2
  have hxy : fundF M N i0 * fundF M N i1 = 0 := by
    rw [fundF_mul]; simp [show i1.val + 1 ≠ i0.val by dsimp [i0, i1]; omega]
  have hyz : fundF M N i1 * fundF M N i2 = 0 := by
    rw [fundF_mul]; simp [show i2.val + 1 ≠ i1.val by dsimp [i1, i2]; omega]
  have hxz : fundF M N i0 * fundF M N i2 = 0 := by
    rw [fundF_mul]; simp [show i2.val + 1 ≠ i0.val by dsimp [i0, i2]; omega]
  have hzx : fundF M N i2 * fundF M N i0 = 0 := by
    rw [fundF_mul]; simp [show i0.val + 1 ≠ i2.val by dsimp [i0, i2]; omega]
  rw [rhoSqF_def, rhoSqF_def, rhoSqF_def, hp0, hp1, hp2]
  exact quartic_serre_tensor_f hq0 hx_gr hy_gr hz_gr (fundK_mem_glMNGrading ħ M N _)
    (fundK_mem_glMNGrading ħ M N _) (fundK_mem_glMNGrading ħ M N _)
    (fundF_mul_self M N i1) hxy hyz hxz hzx (fundF_cubic_zero i1 i2)
    hhx_y hhx_z hhy_x hhy_y hhy_z hhz_x hhz_y (fundK_mul_comm ħ _ _)

private lemma rhoSq_orth_e_aux {ħ : ℂ} {M N : ℕ} (i j : Fin (M + N - 1))
    (h : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot j) = 0) :
    qSupercommAt ħ M N (simpleLatticeRoot i) (simpleLatticeRoot j)
      (rhoSqE ħ i) (rhoSqE ħ j) = 0 := by
  have hi := i.isLt
  rcases (rootBilin_simple_eq_zero_iff M N i j).mp h with ⟨rfl, hiM⟩ | ⟨_, h1, h2⟩
  · rw [qSupercommAt_def, qSupercommCoeff_pos_pos ħ (zero_rootLt_simple i) (zero_rootLt_simple i),
      rootBilin_simple_self, dIdx_of_lt (by omega : i.val < M),
      dIdx_of_le (by omega : M ≤ i.val + 1), add_neg_cancel, Int.cast_zero, neg_zero, qPow_zero,
      mul_one, koszulSign_self_simple]
    simp only [hiM, ↓reduceIte, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul,
      one_smul, sub_neg_eq_add]
    have hp1 : rootParity M N (simpleLatticeRoot i) = 1 := by simp [hiM]
    have hEE1 : gradedKron M 0 (fundE M N i) (fundK ħ M N (cartanCoroot M N i)) *
        gradedKron M 0 (fundE M N i) (fundK ħ M N (cartanCoroot M N i)) = 0 := by
      rw [gradedKron_mul (hp1 ▸ fundE_mem_glMNGrading M N i), fundE_mul_self,
        gradedKron_zero_left, smul_zero]
    have hEE2 : gradedKron M 1 1 (fundE M N i) * gradedKron M 1 1 (fundE M N i) = 0 := by
      rw [gradedKron_mul (one_mem_glMNGrading M N), fundE_mul_self, gradedKron_zero_right,
        smul_zero]
    have hcross1 : gradedKron M 0 (fundE M N i) (fundK ħ M N (cartanCoroot M N i)) *
        gradedKron M 1 1 (fundE M N i) =
        gradedKron M 1 (fundE M N i) (fundE M N i * fundK ħ M N (cartanCoroot M N i)) := by
      rw [gradedKron_mul (one_mem_glMNGrading M N), mul_one, zero_add,
        Superalgebra.koszulSign_zero_left, Units.val_one, Int.cast_one, one_smul,
        fundK_cartanCoroot_mul_fundE, rootBilin_simple_self, dIdx_of_lt (by omega : i.val < M),
        dIdx_of_le (by omega : M ≤ i.val + 1), add_neg_cancel]
      simp
    have hcross2 : gradedKron M 1 1 (fundE M N i) *
        gradedKron M 0 (fundE M N i) (fundK ħ M N (cartanCoroot M N i)) =
        -(gradedKron M 1 (fundE M N i) (fundE M N i * fundK ħ M N (cartanCoroot M N i))) := by
      rw [gradedKron_mul (hp1 ▸ fundE_mem_glMNGrading M N i)]; simp
    have hsq : rhoSqE ħ i * rhoSqE ħ i = 0 := by
      rw [rhoSqE_def, hp1, add_mul, mul_add, mul_add, hEE1, hEE2, hcross1, hcross2]
      abel
    rw [hsq, add_zero]
  · rw [qSupercommAt_def, qSupercommCoeff_pos_pos ħ (zero_rootLt_simple i) (zero_rootLt_simple j),
      h, Int.cast_zero, neg_zero, qPow_zero, mul_one]
    have hne : i ≠ j := fun h' ↦ by subst h'; omega
    have hp0 : Superalgebra.koszulSign (rootParity M N (simpleLatticeRoot i))
        (rootParity M N (simpleLatticeRoot j)) = 1 := by
      rcases eq_or_ne (i.val + 1) M with hiM | hiM <;>
        rcases eq_or_ne (j.val + 1) M with hjM | hjM
      · exact absurd (Fin.ext (by omega)) hne
      · simp [hiM, hjM]
      · simp [hiM, hjM]
      · simp [hiM, hjM]
    rw [hp0, Units.val_one, Int.cast_one, one_smul, sub_eq_zero]
    have hij : fundE M N i * fundE M N j = 0 := by rw [fundE_mul]; simp [h1]
    have hji : fundE M N j * fundE M N i = 0 := by rw [fundE_mul]; simp [h2]
    have hk1 : fundK ħ M N (cartanCoroot M N i) * fundE M N j =
        fundE M N j * fundK ħ M N (cartanCoroot M N i) := by
      rw [fundK_cartanCoroot_mul_fundE, rootBilin_comm, h]; simp
    have hk2 : fundK ħ M N (cartanCoroot M N j) * fundE M N i =
        fundE M N i * fundK ħ M N (cartanCoroot M N j) := by
      rw [fundK_cartanCoroot_mul_fundE, h]; simp
    set pi := rootParity M N (simpleLatticeRoot i)
    set pj := rootParity M N (simpleLatticeRoot j)
    have hcross1 : gradedKron M 0 (fundE M N i) (fundK ħ M N (cartanCoroot M N i)) *
        gradedKron M pj 1 (fundE M N j) =
        gradedKron M pj (fundE M N i) (fundE M N j * fundK ħ M N (cartanCoroot M N i)) := by
      rw [gradedKron_mul (one_mem_glMNGrading M N), mul_one, zero_add,
        Superalgebra.koszulSign_zero_left, Units.val_one, Int.cast_one, one_smul, hk1]
    have hcross1' : gradedKron M pj 1 (fundE M N j) *
        gradedKron M 0 (fundE M N i) (fundK ħ M N (cartanCoroot M N i)) =
        gradedKron M pj (fundE M N i) (fundE M N j * fundK ħ M N (cartanCoroot M N i)) := by
      rw [gradedKron_mul (fundE_mem_glMNGrading M N i), one_mul, add_zero]
      have hks : Superalgebra.koszulSign pj pi = 1 := by
        rw [Superalgebra.koszulSign_comm]; exact hp0
      change ((Superalgebra.koszulSign pj pi : ℤ) : ℂ) • _ = _
      rw [hks]; simp
    have hcross2 : gradedKron M pi 1 (fundE M N i) *
        gradedKron M 0 (fundE M N j) (fundK ħ M N (cartanCoroot M N j)) =
        gradedKron M pi (fundE M N j) (fundE M N i * fundK ħ M N (cartanCoroot M N j)) := by
      rw [gradedKron_mul (fundE_mem_glMNGrading M N j), one_mul, add_zero]
      change ((Superalgebra.koszulSign (rootParity M N (simpleLatticeRoot i))
        (rootParity M N (simpleLatticeRoot j)) : ℤ) : ℂ) • _ = _
      rw [hp0]; simp
    have hcross2' : gradedKron M 0 (fundE M N j) (fundK ħ M N (cartanCoroot M N j)) *
        gradedKron M pi 1 (fundE M N i) =
        gradedKron M pi (fundE M N j) (fundE M N i * fundK ħ M N (cartanCoroot M N j)) := by
      rw [gradedKron_mul (one_mem_glMNGrading M N), mul_one, zero_add,
        Superalgebra.koszulSign_zero_left, Units.val_one, Int.cast_one, one_smul, hk2]
    rw [rhoSqE_def, rhoSqE_def]
    change (gradedKron M 0 (fundE M N i) (fundK ħ M N (cartanCoroot M N i)) +
        gradedKron M pi 1 (fundE M N i)) *
      (gradedKron M 0 (fundE M N j) (fundK ħ M N (cartanCoroot M N j)) +
        gradedKron M pj 1 (fundE M N j)) =
      (gradedKron M 0 (fundE M N j) (fundK ħ M N (cartanCoroot M N j)) +
        gradedKron M pj 1 (fundE M N j)) *
      (gradedKron M 0 (fundE M N i) (fundK ħ M N (cartanCoroot M N i)) +
        gradedKron M pi 1 (fundE M N i))
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add,
      hcross1, hcross1', hcross2, hcross2',
      gradedKron_mul (fundE_mem_glMNGrading M N j), hij, gradedKron_zero_left, smul_zero,
      gradedKron_mul (one_mem_glMNGrading M N), hij, gradedKron_zero_right, smul_zero,
      gradedKron_mul (fundE_mem_glMNGrading M N i), hji, gradedKron_zero_left, smul_zero,
      gradedKron_mul (one_mem_glMNGrading M N), hji, gradedKron_zero_right, smul_zero]
    abel

private lemma rhoSq_orth_f_aux {ħ : ℂ} {M N : ℕ} (i j : Fin (M + N - 1))
    (h : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot j) = 0) :
    qSupercommAt ħ M N (-simpleLatticeRoot j) (-simpleLatticeRoot i)
      (rhoSqF ħ j) (rhoSqF ħ i) = 0 := by
  have hi := i.isLt
  rcases (rootBilin_simple_eq_zero_iff M N i j).mp h with ⟨rfl, hiM⟩ | ⟨_, h1, h2⟩
  · rw [qSupercommAt_def,
      qSupercommCoeff_neg_neg ħ (neg_simple_rootLt_zero i) (neg_simple_rootLt_zero i),
      rootParity_neg, rootBilin_neg_neg, rootBilin_simple_self,
      dIdx_of_lt (by omega : i.val < M), dIdx_of_le (by omega : M ≤ i.val + 1),
      add_neg_cancel, Int.cast_zero, qPow_zero, mul_one, koszulSign_self_simple]
    simp only [hiM, ↓reduceIte, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul,
      one_smul, sub_neg_eq_add]
    have hp1 : rootParity M N (simpleLatticeRoot i) = 1 := by simp [hiM]
    have hFF1 : gradedKron M 0 (fundF M N i) 1 * gradedKron M 0 (fundF M N i) 1 = 0 := by
      rw [gradedKron_mul (hp1 ▸ fundF_mem_glMNGrading M N i), fundF_mul_self,
        gradedKron_zero_left, smul_zero]
    have hFF2 : gradedKron M 1 (fundK ħ M N (-cartanCoroot M N i)) (fundF M N i) *
        gradedKron M 1 (fundK ħ M N (-cartanCoroot M N i)) (fundF M N i) = 0 := by
      rw [gradedKron_mul (fundK_mem_glMNGrading ħ M N _), fundF_mul_self,
        gradedKron_zero_right, smul_zero]
    have hcross1 : gradedKron M 0 (fundF M N i) 1 *
        gradedKron M 1 (fundK ħ M N (-cartanCoroot M N i)) (fundF M N i) =
        gradedKron M 1 (fundF M N i * fundK ħ M N (-cartanCoroot M N i)) (fundF M N i) := by
      rw [gradedKron_mul (fundK_mem_glMNGrading ħ M N _)]; simp
    have hcross2 : gradedKron M 1 (fundK ħ M N (-cartanCoroot M N i)) (fundF M N i) *
        gradedKron M 0 (fundF M N i) 1 =
        -(gradedKron M 1 (fundF M N i * fundK ħ M N (-cartanCoroot M N i)) (fundF M N i)) := by
      have hf_gr : fundF M N i ∈ glMNGrading M N 1 := hp1 ▸ fundF_mem_glMNGrading M N i
      rw [gradedKron_mul hf_gr, mul_one, add_zero, Superalgebra.koszulSign_one_one, Units.val_neg,
        Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
        fundK_neg_cartanCoroot_mul_fundF, rootBilin_simple_self,
        dIdx_of_lt (by omega : i.val < M), dIdx_of_le (by omega : M ≤ i.val + 1),
        add_neg_cancel]
      simp
    have hsq : rhoSqF ħ i * rhoSqF ħ i = 0 := by
      rw [rhoSqF_def, hp1, add_mul, mul_add, mul_add, hFF1, hFF2, hcross1, hcross2]
      abel
    rw [hsq, add_zero]
  · rw [qSupercommAt_def,
      qSupercommCoeff_neg_neg ħ (neg_simple_rootLt_zero j) (neg_simple_rootLt_zero i),
      rootParity_neg, rootParity_neg, rootBilin_neg_neg, rootBilin_comm, h, Int.cast_zero,
      qPow_zero, mul_one]
    have hne : i ≠ j := fun h' ↦ by subst h'; omega
    have hp0 : Superalgebra.koszulSign (rootParity M N (simpleLatticeRoot j))
        (rootParity M N (simpleLatticeRoot i)) = 1 := by
      rcases eq_or_ne (i.val + 1) M with hiM | hiM <;>
        rcases eq_or_ne (j.val + 1) M with hjM | hjM
      · exact absurd (Fin.ext (by omega)) hne
      · simp [hiM, hjM]
      · simp [hiM, hjM]
      · simp [hiM, hjM]
    rw [hp0, Units.val_one, Int.cast_one, one_smul, sub_eq_zero]
    have hij : fundF M N i * fundF M N j = 0 := by rw [fundF_mul]; simp [h2]
    have hji : fundF M N j * fundF M N i = 0 := by rw [fundF_mul]; simp [h1]
    have hk1 : fundK ħ M N (-cartanCoroot M N i) * fundF M N j =
        fundF M N j * fundK ħ M N (-cartanCoroot M N i) := by
      rw [fundK_neg_cartanCoroot_mul_fundF, rootBilin_comm, h]; simp
    have hk2 : fundK ħ M N (-cartanCoroot M N j) * fundF M N i =
        fundF M N i * fundK ħ M N (-cartanCoroot M N j) := by
      rw [fundK_neg_cartanCoroot_mul_fundF, h]; simp
    set pi := rootParity M N (simpleLatticeRoot i)
    set pj := rootParity M N (simpleLatticeRoot j)
    have hcross1 : gradedKron M 0 (fundF M N j) 1 *
        gradedKron M pi (fundK ħ M N (-cartanCoroot M N i)) (fundF M N i) =
        gradedKron M pi (fundF M N j * fundK ħ M N (-cartanCoroot M N i)) (fundF M N i) := by
      rw [gradedKron_mul (fundK_mem_glMNGrading ħ M N _)]; simp
    have hcross1' : gradedKron M pi (fundK ħ M N (-cartanCoroot M N i)) (fundF M N i) *
        gradedKron M 0 (fundF M N j) 1 =
        gradedKron M pi (fundF M N j * fundK ħ M N (-cartanCoroot M N i)) (fundF M N i) := by
      rw [gradedKron_mul (fundF_mem_glMNGrading M N j), mul_one, add_zero]
      have hks : Superalgebra.koszulSign pi pj = 1 := by
        rw [Superalgebra.koszulSign_comm]; exact hp0
      change ((Superalgebra.koszulSign pi pj : ℤ) : ℂ) • _ = _
      rw [hks, hk1]; simp
    have hcross2 : gradedKron M pj (fundK ħ M N (-cartanCoroot M N j)) (fundF M N j) *
        gradedKron M 0 (fundF M N i) 1 =
        gradedKron M pj (fundF M N i * fundK ħ M N (-cartanCoroot M N j)) (fundF M N j) := by
      rw [gradedKron_mul (fundF_mem_glMNGrading M N i), mul_one, add_zero]
      change ((Superalgebra.koszulSign (rootParity M N (simpleLatticeRoot j))
        (rootParity M N (simpleLatticeRoot i)) : ℤ) : ℂ) • _ = _
      rw [hp0, hk2]; simp
    have hcross2' : gradedKron M 0 (fundF M N i) 1 *
        gradedKron M pj (fundK ħ M N (-cartanCoroot M N j)) (fundF M N j) =
        gradedKron M pj (fundF M N i * fundK ħ M N (-cartanCoroot M N j)) (fundF M N j) := by
      rw [gradedKron_mul (fundK_mem_glMNGrading ħ M N _)]; simp
    rw [rhoSqF_def, rhoSqF_def]
    change (gradedKron M 0 (fundF M N j) 1 +
        gradedKron M pj (fundK ħ M N (-cartanCoroot M N j)) (fundF M N j)) *
      (gradedKron M 0 (fundF M N i) 1 +
        gradedKron M pi (fundK ħ M N (-cartanCoroot M N i)) (fundF M N i)) =
      (gradedKron M 0 (fundF M N i) 1 +
        gradedKron M pi (fundK ħ M N (-cartanCoroot M N i)) (fundF M N i)) *
      (gradedKron M 0 (fundF M N j) 1 +
        gradedKron M pj (fundK ħ M N (-cartanCoroot M N j)) (fundF M N j))
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add,
      hcross1, hcross1', hcross2, hcross2',
      gradedKron_mul (fundF_mem_glMNGrading M N i), hji, gradedKron_zero_left, smul_zero,
      gradedKron_mul (fundK_mem_glMNGrading ħ M N _), hji, gradedKron_zero_right, smul_zero,
      gradedKron_mul (fundF_mem_glMNGrading M N j), hij, gradedKron_zero_left, smul_zero,
      gradedKron_mul (fundK_mem_glMNGrading ħ M N _), hij, gradedKron_zero_right, smul_zero]
    abel

/-- The tensor-square representation generators satisfy all defining relations `UqRel` of
`U_q(gl_{M|N})` at any generic parameter `q = exp ħ`. -/
theorem rhoSq_rel {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    (M N : ℕ) (a b : FreeAlgebra ℂ (UqGen M N)) (hab : UqRel ħ M N a b) :
    FreeAlgebra.lift ℂ (fun g : UqGen M N ↦ match g with
      | .e i => rhoSqE ħ i | .f i => rhoSqF ħ i | .k X => rhoSqK ħ X) a =
    FreeAlgebra.lift ℂ (fun g : UqGen M N ↦ match g with
      | .e i => rhoSqE ħ i | .f i => rhoSqF ħ i | .k X => rhoSqK ħ X) b := by
  set φ := FreeAlgebra.lift ℂ (fun g : UqGen M N ↦ match g with
    | .e i => rhoSqE ħ i | .f i => rhoSqF ħ i | .k X => rhoSqK ħ X)
  have hk_zero : rhoSqK ħ (M := M) (N := N) 0 = 1 := by
    rw [rhoSqK_def, fundK_zero, gradedKron_one_one]
  have hk_add : ∀ X₁ X₂ : Cartan M N, rhoSqK ħ X₁ * rhoSqK ħ X₂ = rhoSqK ħ (X₁ + X₂) := by
    intro X₁ X₂
    rw [rhoSqK_def, rhoSqK_def, rhoSqK_def, gradedKron_mul (fundK_mem_glMNGrading ħ M N X₂),
      fundK_add]
    simp
  cases hab with
  | cartan_zero => simp [φ, hk_zero]
  | cartan_add X₁ X₂ => simp [φ, hk_add]
  | cartan_e X i =>
    simp only [φ, map_mul, FreeAlgebra.lift_ι_apply, AlgHom.map_smul_of_tower]
    rw [rhoSqK_def, rhoSqE_def, rhoSqK_def]
    have h1 : gradedKron M 0 (fundK ħ M N X) (fundK ħ M N X) *
        gradedKron M 0 (fundE M N i) (fundK ħ M N (cartanCoroot M N i)) *
        gradedKron M 0 (fundK ħ M N (-X)) (fundK ħ M N (-X)) =
        qPow ħ (simpleRoot M N i X) •
          gradedKron M 0 (fundE M N i) (fundK ħ M N (cartanCoroot M N i)) := by
      rw [gradedKron_mul (fundE_mem_glMNGrading M N i), Superalgebra.koszulSign_zero_left,
        Units.val_one, Int.cast_one, one_smul, add_zero,
        gradedKron_mul (fundK_mem_glMNGrading ħ M N (-X)), Superalgebra.koszulSign_zero_left,
        Units.val_one, Int.cast_one, one_smul, add_zero, fundK_mul_fundE, smul_mul_assoc,
        mul_assoc (fundE M N i), fundK_add, add_neg_cancel, fundK_zero, mul_one,
        fundK_add, fundK_add, show X + cartanCoroot M N i + -X = cartanCoroot M N i by abel,
        gradedKron_smul_left]
    have h2 : gradedKron M 0 (fundK ħ M N X) (fundK ħ M N X) *
        gradedKron M (rootParity M N (simpleLatticeRoot i)) 1 (fundE M N i) *
        gradedKron M 0 (fundK ħ M N (-X)) (fundK ħ M N (-X)) =
        qPow ħ (simpleRoot M N i X) •
          gradedKron M (rootParity M N (simpleLatticeRoot i)) 1 (fundE M N i) := by
      rw [gradedKron_mul (one_mem_glMNGrading M N), Superalgebra.koszulSign_zero_left,
        Units.val_one, Int.cast_one, one_smul, zero_add,
        gradedKron_mul (fundK_mem_glMNGrading ħ M N (-X)), Superalgebra.koszulSign_zero_right,
        Units.val_one, Int.cast_one, one_smul, add_zero, mul_one, fundK_add, add_neg_cancel,
        fundK_zero, fundK_mul_fundE, smul_mul_assoc, mul_assoc (fundE M N i), fundK_add,
        add_neg_cancel, fundK_zero, mul_one, gradedKron_smul_right]
    rw [mul_add, add_mul, h1, h2, smul_add]
  | cartan_f X i =>
    simp only [φ, map_mul, FreeAlgebra.lift_ι_apply, AlgHom.map_smul_of_tower]
    rw [rhoSqK_def, rhoSqF_def, rhoSqK_def]
    have h1 : gradedKron M 0 (fundK ħ M N X) (fundK ħ M N X) *
        gradedKron M 0 (fundF M N i) 1 *
        gradedKron M 0 (fundK ħ M N (-X)) (fundK ħ M N (-X)) =
        qPow ħ (-simpleRoot M N i X) • gradedKron M 0 (fundF M N i) 1 := by
      rw [gradedKron_mul (fundF_mem_glMNGrading M N i), Superalgebra.koszulSign_zero_left,
        Units.val_one, Int.cast_one, one_smul, add_zero,
        gradedKron_mul (fundK_mem_glMNGrading ħ M N (-X)), Superalgebra.koszulSign_zero_left,
        Units.val_one, Int.cast_one, one_smul, add_zero, mul_one, fundK_add,
        add_neg_cancel, fundK_zero, fundK_mul_fundF, smul_mul_assoc, mul_assoc (fundF M N i),
        fundK_add, add_neg_cancel, fundK_zero, mul_one, gradedKron_smul_left]
    have h2 : gradedKron M 0 (fundK ħ M N X) (fundK ħ M N X) *
        gradedKron M (rootParity M N (simpleLatticeRoot i))
          (fundK ħ M N (-cartanCoroot M N i)) (fundF M N i) *
        gradedKron M 0 (fundK ħ M N (-X)) (fundK ħ M N (-X)) =
        qPow ħ (-simpleRoot M N i X) •
          gradedKron M (rootParity M N (simpleLatticeRoot i))
            (fundK ħ M N (-cartanCoroot M N i)) (fundF M N i) := by
      rw [gradedKron_mul (fundK_mem_glMNGrading ħ M N (-cartanCoroot M N i)),
        Superalgebra.koszulSign_zero_left, Units.val_one, Int.cast_one, one_smul, zero_add,
        gradedKron_mul (fundK_mem_glMNGrading ħ M N (-X)), Superalgebra.koszulSign_zero_right,
        Units.val_one, Int.cast_one, one_smul, add_zero, fundK_add, fundK_add,
        show X + -cartanCoroot M N i + -X = -cartanCoroot M N i by abel,
        fundK_mul_fundF, smul_mul_assoc, mul_assoc (fundF M N i), fundK_add, add_neg_cancel,
        fundK_zero, mul_one, gradedKron_smul_right]
    rw [mul_add, add_mul, h1, h2, smul_add]
  | ef_comm i j =>
    simp only [φ, map_qSupercommAt, FreeAlgebra.lift_ι_apply]
    convert rhoSq_ef_comm hq i j using 1
    split_ifs <;> simp
  | serre_orth_e i j h =>
    dsimp only [φ]
    rw [map_zero, map_qSupercommAt, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    exact rhoSq_orth_e_aux i j h
  | serre_orth_f i j h =>
    dsimp only [φ]
    rw [map_zero, map_qSupercommAt, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    exact rhoSq_orth_f_aux i j h
  | serre_cubic_e_left i hi h =>
    dsimp only [φ]
    rw [map_zero, map_qSupercommAt, map_qSupercommAt, FreeAlgebra.lift_ι_apply,
      FreeAlgebra.lift_ι_apply]
    dsimp only
    rw [serre_cubic_e_left_iff hq hi h]
    have hc := rhoSq_cubic_e_aux hq i ⟨i.val - 1, by omega⟩ h (Or.inr (by dsimp; omega))
    simp only [mul_assoc] at hc ⊢
    rw [← hc]
    abel
  | serre_cubic_f_left i hi h =>
    dsimp only [φ]
    rw [map_zero, map_qSupercommAt, map_qSupercommAt, FreeAlgebra.lift_ι_apply,
      FreeAlgebra.lift_ι_apply]
    dsimp only
    rw [serre_cubic_f_left_iff hq hi h]
    have hc := rhoSq_cubic_f_aux hq i ⟨i.val - 1, by omega⟩ h (Or.inr (by dsimp; omega))
    simp only [mul_assoc] at hc ⊢
    rw [← hc]
  | serre_cubic_e_right i hi h =>
    dsimp only [φ]
    rw [map_zero, map_qSupercommAt, map_qSupercommAt, FreeAlgebra.lift_ι_apply,
      FreeAlgebra.lift_ι_apply]
    dsimp only
    rw [serre_cubic_e_right_iff hq hi h]
    have hc := rhoSq_cubic_e_aux hq i ⟨i.val + 1, hi⟩ h (Or.inl rfl)
    simp only [mul_assoc] at hc ⊢
    rw [← hc]
  | serre_cubic_f_right i hi h =>
    dsimp only [φ]
    rw [map_zero, map_qSupercommAt, map_qSupercommAt, FreeAlgebra.lift_ι_apply,
      FreeAlgebra.lift_ι_apply]
    dsimp only
    rw [serre_cubic_f_right_iff hq hi h]
    have hc := rhoSq_cubic_f_aux hq i ⟨i.val + 1, hi⟩ h (Or.inl rfl)
    simp only [mul_assoc] at hc ⊢
    rw [← hc]
    abel
  | serre_quartic_e hM hN =>
    simp only [φ, map_zero, map_qSupercommAt, FreeAlgebra.lift_ι_apply]
    exact rhoSq_quartic_e_aux hM hN
  | serre_quartic_f hM hN =>
    simp only [φ, map_zero, map_qSupercommAt, FreeAlgebra.lift_ι_apply]
    exact rhoSq_quartic_f_aux hM hN

/-- Tensor-square representation `ρ^{⊗2} : U_q(gl_{M|N}) →ₐ[ℂ] M_{(M+N)^2}(ℂ)` at a generic
parameter `q = exp ħ`. -/
noncomputable def rhoSqRep {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    (M N : ℕ) :
    UqGlMN ħ M N →ₐ[ℂ] Matrix (Fin (M + N) × Fin (M + N)) (Fin (M + N) × Fin (M + N)) ℂ :=
  lift ħ (rhoSqE ħ) (rhoSqF ħ) (rhoSqK ħ) (rhoSq_rel hq M N)

/-- Tensor-square representation realized as endomorphisms of `ℂ_{M|N} ⊗ ℂ_{M|N}` (via the standard
basis `Fin (M + N) × Fin (M + N) → ℂ`). -/
noncomputable def rhoSqRepEnd {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    (M N : ℕ) : UqGlMN ħ M N →ₐ[ℂ] Module.End ℂ (Fin (M + N) × Fin (M + N) → ℂ) :=
  (Matrix.toLinAlgEquiv' :
    Matrix (Fin (M + N) × Fin (M + N)) (Fin (M + N) × Fin (M + N)) ℂ ≃ₐ[ℂ] _).toAlgHom.comp
      (rhoSqRep hq M N)

@[simp] theorem rhoSqRep_eGen {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} (i : Fin (M + N - 1)) :
    rhoSqRep hq M N (eGen ħ i) = rhoSqE ħ i :=
  lift_eGen ħ (rhoSqE ħ) (rhoSqF ħ) (rhoSqK ħ) (rhoSq_rel hq M N) i

@[simp] theorem rhoSqRep_fGen {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} (i : Fin (M + N - 1)) :
    rhoSqRep hq M N (fGen ħ i) = rhoSqF ħ i :=
  lift_fGen ħ (rhoSqE ħ) (rhoSqF ħ) (rhoSqK ħ) (rhoSq_rel hq M N) i

@[simp] theorem rhoSqRep_kGen {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} (X : Cartan M N) :
    rhoSqRep hq M N (kGen ħ X) = rhoSqK ħ X :=
  lift_kGen ħ (rhoSqE ħ) (rhoSqF ħ) (rhoSqK ħ) (rhoSq_rel hq M N) X

/-! ### Nonvanishing of `E_{ij}^2` for all even positive roots (`arXiv.tex` line 477) -/

private lemma qPow_intCast_inj {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {m n : ℤ} (h : qPow ħ (m : ℂ) = qPow ħ (n : ℂ)) : m = n := by
  by_contra hne
  have hpow : ∀ k : ℕ, k ≠ 0 → qPow ħ (k : ℂ) ≠ 1 := by
    intro k hk h1
    rw [qPow_def, mul_comm ħ (k : ℂ), Complex.exp_nat_mul] at h1
    exact hq.pow_ne_one (Nat.pos_of_ne_zero hk) h1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let k : ℕ := (n - m).toNat
    have hk0 : k ≠ 0 := by omega
    have hkm : (k : ℂ) = (n : ℂ) - (m : ℂ) := by
      have hsub : (k : ℤ) = n - m := Int.toNat_of_nonneg (by omega)
      exact_mod_cast hsub
    apply hpow k hk0
    rw [hkm, qPow_sub, h, mul_inv_cancel₀ (qPow_ne_zero ħ _)]
  · let k : ℕ := (m - n).toNat
    have hk0 : k ≠ 0 := by omega
    have hkm : (k : ℂ) = (m : ℂ) - (n : ℂ) := by
      have hsub : (k : ℤ) = m - n := Int.toNat_of_nonneg (by omega)
      exact_mod_cast hsub
    apply hpow k hk0
    rw [hkm, qPow_sub, h, mul_inv_cancel₀ (qPow_ne_zero ħ _)]

private lemma rhoSqK_eq_diagonal (ħ : ℂ) {M N : ℕ} (X : Cartan M N) :
    rhoSqK ħ X = Matrix.diagonal fun p : Fin (M + N) × Fin (M + N) ↦
      qPow ħ ((X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) p.1 p.1 +
        (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) p.2 p.2) := by
  ext ⟨a, c⟩ ⟨b, d⟩
  rw [rhoSqK_def, gradedKron_apply, fundK_def, Superalgebra.koszulSign_zero_left, Units.val_one,
    Int.cast_one, one_mul, Matrix.diagonal_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hab : a = b <;> by_cases hcd : c = d
  · subst hab hcd; simp [qPow_add]
  · simp [hab, hcd]
  · simp [hab, hcd]
  · simp [hab, hcd]

private lemma rhoSqE_apply (ħ : ℂ) {M N : ℕ} (k : Fin (M + N - 1))
    (a c b d : Fin (M + N)) :
    rhoSqE ħ k (a, c) (b, d) =
      (if a.val = k.val ∧ b.val = k.val + 1 ∧ c = d then
        qPow ħ ((cartanCoroot M N k : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) d d) else 0) +
      (if a = b ∧ c.val = k.val ∧ d.val = k.val + 1 then
        ((Superalgebra.koszulSign (rootParity M N (simpleLatticeRoot k))
          (parityIdx M b) : ℤ) : ℂ) else 0) := by
  have hk := k.isLt
  rw [rhoSqE_def, Matrix.add_apply, gradedKron_apply, gradedKron_apply, fundE_def, matUnit_apply,
    fundK_def, Matrix.diagonal_apply, Matrix.one_apply, Superalgebra.koszulSign_zero_left,
    Units.val_one, Int.cast_one, one_mul]
  congr 1
  · by_cases hc : c = d
    · subst hc
      by_cases hab : a.val = k.val ∧ b.val = k.val + 1
      · have ha : (⟨k.val, by omega⟩ : Fin (M + N)) = a := Fin.ext hab.1.symm
        have hb : (⟨k.val + 1, by omega⟩ : Fin (M + N)) = b := Fin.ext hab.2.symm
        simp [ha, hb, hab]
      · have hne : ¬ ((⟨k.val, by omega⟩ : Fin (M + N)) = a ∧
            (⟨k.val + 1, by omega⟩ : Fin (M + N)) = b) := by
          rintro ⟨h1, h2⟩
          exact hab ⟨(congrArg Fin.val h1).symm, (congrArg Fin.val h2).symm⟩
        simp [hab, hne]
    · simp [hc]
  · by_cases hab : a = b
    · subst hab
      by_cases hcd : c.val = k.val ∧ d.val = k.val + 1
      · have hc : (⟨k.val, by omega⟩ : Fin (M + N)) = c := Fin.ext hcd.1.symm
        have hd : (⟨k.val + 1, by omega⟩ : Fin (M + N)) = d := Fin.ext hcd.2.symm
        simp [hc, hd, hcd]
      · have hne : ¬ ((⟨k.val, by omega⟩ : Fin (M + N)) = c ∧
            (⟨k.val + 1, by omega⟩ : Fin (M + N)) = d) := by
          rintro ⟨h1, h2⟩
          exact hcd ⟨(congrArg Fin.val h1).symm, (congrArg Fin.val h2).symm⟩
        simp [hcd, hne]
    · simp [hab]

private lemma cartanCoroot_diag_apply {M N : ℕ} (k : Fin (M + N - 1)) (d : Fin (M + N)) :
    (cartanCoroot M N k : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) d d =
      (if d.val = k.val then (dIdx M (⟨k.val, by have := k.isLt; omega⟩ : Fin (M + N)) : ℂ)
        else 0) -
      (if d.val = k.val + 1 then
        (dIdx M (⟨k.val + 1, by have := k.isLt; omega⟩ : Fin (M + N)) : ℂ) else 0) := by
  rw [cartanCoroot_def]
  simp only [AddSubgroupClass.coe_sub, SetLike.val_smul, Matrix.sub_apply, Matrix.smul_apply,
    coe_cartanUnit, matUnit_apply, smul_eq_mul, and_self, Fin.ext_iff, mul_ite, mul_one, mul_zero,
    eq_comm]

private lemma rhoSqRep_rootE_eq_zero_of_weight {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j : Fin (M + N)} (hij : i < j) {a c b d r : Fin (M + N)}
    (hw : ((if r = a then (1 : ℤ) else 0) + (if r = c then 1 else 0)) -
        ((if r = b then 1 else 0) + (if r = d then 1 else 0)) ≠
      (if r = i then 1 else 0) - (if r = j then 1 else 0)) :
    rhoSqRep hq M N (rootE ħ i j) (a, c) (b, d) = 0 := by
  by_contra hne
  have hp := congrArg (fun u ↦ rhoSqRep hq M N u (a, c) (b, d)) (prop4_1_e ħ 1 r hij)
  simp only [one_smul, one_mul, map_mul, AlgHom.map_smul_of_tower, rhoSqRep_kGen,
    rhoSqK_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    smul_eq_mul] at hp
  have hdiag : ∀ s : Fin (M + N),
      (cartanUnit M N r : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) s s =
        if r = s then 1 else 0 := fun s ↦ by
    simp [coe_cartanUnit, matUnit_apply]
  have hneg : ∀ s : Fin (M + N),
      ((-cartanUnit M N r : Cartan M N) : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) s s =
        -(if r = s then (1 : ℂ) else 0) := fun s ↦ by
    change -((cartanUnit M N r : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) s s) = _
    rw [hdiag]
  rw [hdiag, hdiag, hneg, hneg, mul_comm _ (rhoSqRep hq M N (rootE ħ i j) (a, c) (b, d)),
    mul_assoc, ← qPow_add, ← neg_add] at hp
  have heq_pow : qPow ħ (((if r = a then (1 : ℂ) else 0) + (if r = c then 1 else 0)) +
      -((if r = b then (1 : ℂ) else 0) + (if r = d then 1 else 0))) =
      qPow ħ ((if r = i then (1 : ℂ) else 0) - (if r = j then 1 else 0)) := by
    exact mul_left_cancel₀ hne (by simpa only [mul_comm] using hp)
  have hcast1 : (((if r = a then (1 : ℂ) else 0) + (if r = c then 1 else 0)) +
      -((if r = b then (1 : ℂ) else 0) + (if r = d then 1 else 0))) =
      ((((if r = a then (1 : ℤ) else 0) + (if r = c then 1 else 0)) -
        ((if r = b then 1 else 0) + (if r = d then 1 else 0)) : ℤ) : ℂ) := by
    split_ifs <;> norm_num
  have hcast2 : ((if r = i then (1 : ℂ) else 0) - (if r = j then 1 else 0)) =
      (((if r = i then (1 : ℤ) else 0) - (if r = j then 1 else 0) : ℤ) : ℂ) := by
    split_ifs <;> norm_num
  rw [hcast1, hcast2] at heq_pow
  exact hw (qPow_intCast_inj hq heq_pow)

private lemma rhoSqRep_rootE_upper {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j : Fin (M + N)} (hij : i < j) {a c b d : Fin (M + N)}
    (h : b.val < a.val ∨ d.val < c.val) :
    rhoSqRep hq M N (rootE ħ i j) (a, c) (b, d) = 0 := by
  have heGen : ∀ (k : Fin (M + N - 1)) {a' c' b' d' : Fin (M + N)},
      b'.val < a'.val ∨ d'.val < c'.val → rhoSqE ħ k (a', c') (b', d') = 0 := by
    intro k a' c' b' d' hk_lt
    rw [rhoSqE_apply]
    have h1 : ¬ (a'.val = k.val ∧ b'.val = k.val + 1 ∧ c' = d') := by
      rintro ⟨ha, hb, hcd⟩; subst hcd; simp at hk_lt; omega
    have h2 : ¬ (a' = b' ∧ c'.val = k.val ∧ d'.val = k.val + 1) := by
      rintro ⟨hab, hc, hd⟩; subst hab; simp at hk_lt; omega
    simp [h1, h2]
  have hmul : ∀ (U V : Matrix (Fin (M + N) × Fin (M + N)) (Fin (M + N) × Fin (M + N)) ℂ),
      (∀ a' c' b' d', b'.val < a'.val ∨ d'.val < c'.val → U (a', c') (b', d') = 0) →
      (∀ a' c' b' d', b'.val < a'.val ∨ d'.val < c'.val → V (a', c') (b', d') = 0) →
      ∀ a' c' b' d', b'.val < a'.val ∨ d'.val < c'.val → (U * V) (a', c') (b', d') = 0 := by
    intro U V hU hV a' c' b' d' hlt
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun ⟨u, v⟩ _ ↦ ?_
    rcases hlt with hba | hdc
    · by_cases hua : u.val < a'.val
      · rw [hU a' c' u v (Or.inl hua), zero_mul]
      · rw [hV u v b' d' (Or.inl (by omega)), mul_zero]
    · by_cases hvc : v.val < c'.val
      · rw [hU a' c' u v (Or.inr hvc), zero_mul]
      · rw [hV u v b' d' (Or.inr (by omega)), mul_zero]
  revert a c b d
  refine fin_pair_right_rec (motive := fun x y ↦ ∀ {a c b d : Fin (M + N)},
      b.val < a.val ∨ d.val < c.val → rhoSqRep hq M N (rootE ħ x y) (a, c) (b, d) = 0)
    (fun k a c b d hlt ↦ ?_) (fun x y hxy hy ih a c b d hlt ↦ ?_) hij
  · rw [rootE_succ, rhoSqRep_eGen]
    exact heGen k hlt
  · rw [rootE_step_explicit ħ hxy hy, map_sub, AlgHom.map_smul_of_tower, map_mul, map_mul,
      rhoSqRep_eGen, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      hmul _ _ (fun _ _ _ _ h' ↦ ih h') (fun _ _ _ _ h' ↦ heGen _ h') a c b d hlt,
      hmul _ _ (fun _ _ _ _ h' ↦ heGen _ h') (fun _ _ _ _ h' ↦ ih h') a c b d hlt]
    ring

private lemma rhoSqE_row_eq_zero {ħ : ℂ} {M N : ℕ} (k : Fin (M + N - 1))
    {a c : Fin (M + N)} (ha : a.val ≠ k.val) (hc : c.val ≠ k.val) (u v : Fin (M + N)) :
    rhoSqE ħ k (a, c) (u, v) = 0 := by
  rw [rhoSqE_apply]
  simp [ha, hc]

private lemma mul_rhoSqE_of_row_zero {ħ : ℂ} {M N : ℕ}
    (U : Matrix (Fin (M + N) × Fin (M + N)) (Fin (M + N) × Fin (M + N)) ℂ)
    (k : Fin (M + N - 1)) {a c b d : Fin (M + N)} (ha : a.val ≠ k.val) (hc : c.val ≠ k.val) :
    (rhoSqE ħ k * U) (a, c) (b, d) = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun ⟨u, v⟩ _ ↦ by rw [rhoSqE_row_eq_zero k ha hc, zero_mul]

private lemma rhoSqRep_rootE_spectator {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j : Fin (M + N)} (hij : i < j) :
    ∀ {s : Fin (M + N)}, j < s →
      rhoSqRep hq M N (rootE ħ i j) (i, s) (j, s) = 1 ∧
        rhoSqRep hq M N (rootE ħ i j) (s, i) (s, j) =
          ((Superalgebra.koszulSign (parityIdx M i + parityIdx M j) (parityIdx M s) : ℤ) : ℂ) := by
  refine fin_pair_right_rec (motive := fun x y ↦ ∀ {s : Fin (M + N)}, y < s →
      rhoSqRep hq M N (rootE ħ x y) (x, s) (y, s) = 1 ∧
        rhoSqRep hq M N (rootE ħ x y) (s, x) (s, y) =
          ((Superalgebra.koszulSign (parityIdx M x + parityIdx M y) (parityIdx M s) : ℤ) : ℂ))
    (fun k s hs ↦ ?_) (fun x y hxy hy ih s hs ↦ ?_) hij
  · have hk := k.isLt
    let k0 : Fin (M + N) := ⟨k.val, by omega⟩
    let k1 : Fin (M + N) := ⟨k.val + 1, by omega⟩
    have hs_lt : k.val + 1 < s.val := hs
    change rhoSqRep hq M N (rootE ħ k0 k1) (k0, s) (k1, s) = 1 ∧
      rhoSqRep hq M N (rootE ħ k0 k1) (s, k0) (s, k1) =
        ((Superalgebra.koszulSign (parityIdx M k0 + parityIdx M k1) (parityIdx M s) : ℤ) : ℂ)
    rw [rootE_succ, rhoSqRep_eGen, rhoSqE_apply, rhoSqE_apply]
    have hcor : (cartanCoroot M N k : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) s s = 0 := by
      rw [cartanCoroot_diag_apply]
      simp [show s.val ≠ k.val by omega, show s.val ≠ k.val + 1 by omega]
    have hpar : rootParity M N (simpleLatticeRoot k) = parityIdx M k0 + parityIdx M k1 := by
      rw [← latticePosRoot_succ k]
      exact rootParity_latticePosRoot_all M N (Fin.lt_def.mpr (Nat.lt_succ_self k.val))
    have hne1 : k0 ≠ k1 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [k0, k1] at hv; omega
    constructor
    · dsimp only [k0, k1]
      simp [show s.val ≠ k.val by omega, hcor]
    · rw [hpar]
      dsimp only [k0, k1]
      simp [show s.val ≠ k.val by omega, show s.val ≠ k.val + 1 by omega]
  · let k : Fin (M + N - 1) := ⟨y.val, by omega⟩
    let y1 : Fin (M + N) := ⟨y.val + 1, hy⟩
    have hxy_val : x.val < y.val := hxy
    have hs_val : y.val + 1 < s.val := hs
    have hys : y < s := Fin.lt_def.mpr (by omega)
    rcases ih hys with ⟨ih1, ih2⟩
    rw [rootE_step_explicit ħ hxy hy, map_sub, AlgHom.map_smul_of_tower, map_mul, map_mul,
      rhoSqRep_eGen]
    have hz1 := mul_rhoSqE_of_row_zero (ħ := ħ) (rhoSqRep hq M N (rootE ħ x y)) k (b := y1) (d := s)
      (a := x) (c := s) (by dsimp [k]; omega) (by dsimp [k]; omega)
    have hz2 := mul_rhoSqE_of_row_zero (ħ := ħ) (rhoSqRep hq M N (rootE ħ x y)) k (b := s) (d := y1)
      (a := s) (c := x) (by dsimp [k]; omega) (by dsimp [k]; omega)
    have hpar_k : rootParity M N (simpleLatticeRoot k) = parityIdx M y + parityIdx M y1 := by
      rw [← latticePosRoot_succ k]
      exact rootParity_latticePosRoot_all M N (Fin.lt_def.mpr (Nat.lt_succ_self y.val))
    constructor
    · rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hz1, mul_zero, sub_zero,
        Matrix.mul_apply, Finset.sum_eq_single (y, s)]
      · rw [ih1, one_mul, rhoSqE_apply, cartanCoroot_diag_apply]
        dsimp only [k, y1]
        simp [show s.val ≠ y.val by omega, show s.val ≠ y.val + 1 by omega]
      · rintro ⟨u, v⟩ _ huv
        rw [rhoSqE_apply]
        have h1 : ¬ (u.val = y.val ∧ v = s) := fun ⟨hu, hv⟩ ↦ huv (Prod.ext (Fin.ext hu) hv)
        have h2 : ¬ (u = ⟨y.val + 1, hy⟩ ∧ v.val = y.val ∧ s.val = y.val + 1) := by
          rintro ⟨_, _, hs'⟩; omega
        dsimp only [k]
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hz2, mul_zero, sub_zero,
        Matrix.mul_apply, Finset.sum_eq_single (s, y)]
      · rw [ih2, rhoSqE_apply, hpar_k]
        have hsum_par : (parityIdx M x + parityIdx M y) + (parityIdx M y + parityIdx M y1) =
            parityIdx M x + parityIdx M y1 := by
          rw [add_assoc (parityIdx M x), ← add_assoc (parityIdx M y), parityIdx_add_self, zero_add]
        have hks : (((Superalgebra.koszulSign (parityIdx M x + parityIdx M y)
              (parityIdx M s) : ℤ) : ℂ) *
            ((Superalgebra.koszulSign (parityIdx M y + parityIdx M y1)
              (parityIdx M s) : ℤ) : ℂ)) =
            ((Superalgebra.koszulSign (parityIdx M x + parityIdx M y1)
              (parityIdx M s) : ℤ) : ℂ) := by
          rw [← Int.cast_mul, ← Units.val_mul, ← Superalgebra.koszulSign_add_left, hsum_par]
        dsimp only [k, y1] at hks ⊢
        simpa only [show s.val ≠ y.val by omega, false_and, ↓reduceIte, zero_add,
          Nat.add_left_cancel_iff, and_self] using hks
      · rintro ⟨u, v⟩ _ huv
        rw [rhoSqE_apply]
        have h1 : ¬ (u.val = y.val ∧ s.val = y.val + 1 ∧ v = ⟨y.val + 1, hy⟩) := by
          rintro ⟨_, hs', _⟩; omega
        have h2 : ¬ (u = s ∧ v.val = y.val) := by
          rintro ⟨rfl, hv⟩
          exact huv (Prod.ext rfl (Fin.ext hv))
        dsimp only [k]
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h

private lemma rhoSqRep_rootE_row_ii {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j : Fin (M + N)} (hij : i < j) :
    rhoSqRep hq M N (rootE ħ i j) (i, i) (i, j) =
      ((Superalgebra.koszulSign (parityIdx M i + parityIdx M j) (parityIdx M i) : ℤ) : ℂ) ∧
    rhoSqRep hq M N (rootE ħ i j) (i, i) (j, i) = qParam ħ M i := by
  refine fin_pair_right_rec (motive := fun x y ↦
      rhoSqRep hq M N (rootE ħ x y) (x, x) (x, y) =
        ((Superalgebra.koszulSign (parityIdx M x + parityIdx M y) (parityIdx M x) : ℤ) : ℂ) ∧
      rhoSqRep hq M N (rootE ħ x y) (x, x) (y, x) = qParam ħ M x)
    (fun k ↦ ?_) (fun x y hxy hy ih ↦ ?_) hij
  · have hk := k.isLt
    let x : Fin (M + N) := ⟨k.val, by omega⟩
    let y : Fin (M + N) := ⟨k.val + 1, by omega⟩
    have hpar : rootParity M N (simpleLatticeRoot k) = parityIdx M x + parityIdx M y := by
      rw [← latticePosRoot_succ k]
      exact rootParity_latticePosRoot_all M N (Fin.lt_def.mpr (Nat.lt_succ_self k.val))
    rw [rootE_succ, rhoSqRep_eGen]
    change rhoSqE ħ k (x, x) (x, y) = _ ∧ rhoSqE ħ k (x, x) (y, x) = _
    constructor
    · rw [rhoSqE_apply, hpar]
      dsimp only [x, y]
      simp
    · rw [rhoSqE_apply, cartanCoroot_diag_apply, qParam_def]
      dsimp only [x, y]
      simp
  · rcases ih with ⟨ih1, ih2⟩
    let k : Fin (M + N - 1) := ⟨y.val, by omega⟩
    let y1 : Fin (M + N) := ⟨y.val + 1, hy⟩
    have hxy_val : x.val < y.val := hxy
    have hpar_k : rootParity M N (simpleLatticeRoot k) = parityIdx M y + parityIdx M y1 := by
      rw [← latticePosRoot_succ k]
      exact rootParity_latticePosRoot_all M N (Fin.lt_def.mpr (Nat.lt_succ_self y.val))
    rw [rootE_step_explicit ħ hxy hy, map_sub, AlgHom.map_smul_of_tower, map_mul, map_mul,
      rhoSqRep_eGen]
    have hz1 := mul_rhoSqE_of_row_zero (ħ := ħ) (rhoSqRep hq M N (rootE ħ x y)) k (b := x) (d := y1)
      (a := x) (c := x) (by dsimp [k]; omega) (by dsimp [k]; omega)
    have hz2 := mul_rhoSqE_of_row_zero (ħ := ħ) (rhoSqRep hq M N (rootE ħ x y)) k (b := y1) (d := x)
      (a := x) (c := x) (by dsimp [k]; omega) (by dsimp [k]; omega)
    constructor
    · rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hz1, mul_zero, sub_zero,
        Matrix.mul_apply, Finset.sum_eq_single (x, y)]
      · rw [ih1, rhoSqE_apply, hpar_k]
        have hsum_par : (parityIdx M x + parityIdx M y) + (parityIdx M y + parityIdx M y1) =
            parityIdx M x + parityIdx M y1 := by
          rw [add_assoc (parityIdx M x), ← add_assoc (parityIdx M y), parityIdx_add_self, zero_add]
        have hks : (((Superalgebra.koszulSign (parityIdx M x + parityIdx M y)
              (parityIdx M x) : ℤ) : ℂ) *
            ((Superalgebra.koszulSign (parityIdx M y + parityIdx M y1)
              (parityIdx M x) : ℤ) : ℂ)) =
            ((Superalgebra.koszulSign (parityIdx M x + parityIdx M y1)
              (parityIdx M x) : ℤ) : ℂ) := by
          rw [← Int.cast_mul, ← Units.val_mul, ← Superalgebra.koszulSign_add_left, hsum_par]
        dsimp only [k, y1] at hks ⊢
        simpa only [show x.val ≠ y.val by omega, false_and, ↓reduceIte, zero_add,
          Nat.add_left_cancel_iff, and_self] using hks
      · rintro ⟨u, v⟩ _ huv
        rw [rhoSqE_apply]
        have h1 : ¬ (u.val = y.val ∧ x.val = y.val + 1 ∧ v = ⟨y.val + 1, hy⟩) := by
          rintro ⟨_, hx', _⟩; omega
        have h2 : ¬ (u = x ∧ v.val = y.val) := by
          rintro ⟨rfl, hv⟩
          exact huv (Prod.ext rfl (Fin.ext hv))
        dsimp only [k]
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hz2, mul_zero, sub_zero,
        Matrix.mul_apply, Finset.sum_eq_single (y, x)]
      · rw [ih2, rhoSqE_apply, cartanCoroot_diag_apply]
        dsimp only [k, y1]
        simp [show x.val ≠ y.val by omega, show x.val ≠ y.val + 1 by omega]
      · rintro ⟨u, v⟩ _ huv
        rw [rhoSqE_apply]
        have h1 : ¬ (u.val = y.val ∧ v = x) := by
          rintro ⟨hu, rfl⟩
          exact huv (Prod.ext (Fin.ext hu) rfl)
        have h2 : ¬ (u = ⟨y.val + 1, hy⟩ ∧ v.val = y.val ∧ x.val = y.val + 1) := by
          rintro ⟨_, _, hx'⟩; omega
        dsimp only [k]
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h

private lemma rhoSqRep_rootE_col_jj {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j : Fin (M + N)} (hij : i < j) :
    rhoSqRep hq M N (rootE ħ i j) (i, j) (j, j) = (qParam ħ M j)⁻¹ ∧
    rhoSqRep hq M N (rootE ħ i j) (j, i) (j, j) =
      ((Superalgebra.koszulSign (parityIdx M i + parityIdx M j) (parityIdx M j) : ℤ) : ℂ) := by
  refine fin_pair_right_rec (motive := fun x y ↦
      rhoSqRep hq M N (rootE ħ x y) (x, y) (y, y) = (qParam ħ M y)⁻¹ ∧
      rhoSqRep hq M N (rootE ħ x y) (y, x) (y, y) =
        ((Superalgebra.koszulSign (parityIdx M x + parityIdx M y) (parityIdx M y) : ℤ) : ℂ))
    (fun k ↦ ?_) (fun x y hxy hy _ ↦ ?_) hij
  · have hk := k.isLt
    let x : Fin (M + N) := ⟨k.val, by omega⟩
    let y : Fin (M + N) := ⟨k.val + 1, by omega⟩
    have hpar : rootParity M N (simpleLatticeRoot k) = parityIdx M x + parityIdx M y := by
      rw [← latticePosRoot_succ k]
      exact rootParity_latticePosRoot_all M N (Fin.lt_def.mpr (Nat.lt_succ_self k.val))
    rw [rootE_succ, rhoSqRep_eGen]
    change rhoSqE ħ k (x, y) (y, y) = _ ∧ rhoSqE ħ k (y, x) (y, y) = _
    constructor
    · rw [rhoSqE_apply, cartanCoroot_diag_apply]
      dsimp only [x, y]
      simp
    · rw [rhoSqE_apply, hpar]
      dsimp only [x, y]
      simp
  · let k : Fin (M + N - 1) := ⟨y.val, by omega⟩
    let y1 : Fin (M + N) := ⟨y.val + 1, hy⟩
    have hxy_val : x.val < y.val := hxy
    have hyy1 : y < y1 := Fin.lt_def.mpr (Nat.lt_succ_self y.val)
    rcases rhoSqRep_rootE_spectator hq hxy hyy1 with ⟨hsp1, hsp2⟩
    have hpar_k : rootParity M N (simpleLatticeRoot k) = parityIdx M y + parityIdx M y1 := by
      rw [← latticePosRoot_succ k]
      exact rootParity_latticePosRoot_all M N (Fin.lt_def.mpr (Nat.lt_succ_self y.val))
    have hcol_zero : ∀ u v : Fin (M + N), rhoSqRep hq M N (rootE ħ x y) (u, v) (y1, y1) = 0 := by
      intro u v
      by_cases huv : u = y1 ∧ v = y1
      · rcases huv with ⟨rfl, rfl⟩
        refine rhoSqRep_rootE_eq_zero_of_weight hq hxy (r := y) ?_
        have hy_ne1 : y ≠ y1 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [y1] at hv; omega
        have hy_ne2 : y ≠ x := fun h ↦ by subst h; omega
        simp [hy_ne1, hy_ne2]
      · refine rhoSqRep_rootE_eq_zero_of_weight hq hxy (r := y1) ?_
        have hy1_x : y1 ≠ x := fun h ↦ by have hv := congrArg Fin.val h; dsimp [y1] at hv; omega
        have hy1_y : y1 ≠ y := fun h ↦ by have hv := congrArg Fin.val h; dsimp [y1] at hv; omega
        simp only [hy1_x, hy1_y, ↓reduceIte, Int.reduceAdd, ne_eq]
        split_ifs with hu hv
        · exact absurd ⟨hu.symm, hv.symm⟩ huv
        · norm_num
        · norm_num
        · norm_num
    have hmul_zero : ∀ a c : Fin (M + N),
        (rhoSqE ħ k * rhoSqRep hq M N (rootE ħ x y)) (a, c) (y1, y1) = 0 := fun a c ↦ by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun ⟨u, v⟩ _ ↦ by rw [hcol_zero, mul_zero]
    have hcol_k : ∀ u v : Fin (M + N), (u, v) ≠ (y, y1) → (u, v) ≠ (y1, y) →
        rhoSqE ħ k (u, v) (y1, y1) = 0 := by
      intro u v h1 h2
      rw [rhoSqE_apply]
      have hc1 : ¬ (u.val = k.val ∧ y1.val = k.val + 1 ∧ v = y1) := by
        rintro ⟨hu, _, rfl⟩
        exact h1 (Prod.ext (Fin.ext hu) rfl)
      have hc2 : ¬ (u = y1 ∧ v.val = k.val ∧ y1.val = k.val + 1) := by
        rintro ⟨rfl, hv, _⟩
        exact h2 (Prod.ext rfl (Fin.ext hv))
      simp [hc1, hc2]
    have hne_pair : ((y, y1) : Fin (M + N) × Fin (M + N)) ≠ (y1, y) := by
      intro h
      have hv := congrArg (fun p : Fin (M + N) × Fin (M + N) ↦ p.1.val) h
      dsimp [y1] at hv; omega
    rw [rootE_step_explicit ħ hxy hy, map_sub, AlgHom.map_smul_of_tower, map_mul, map_mul,
      rhoSqRep_eGen]
    constructor
    · rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hmul_zero, mul_zero, sub_zero,
        Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (y, y1)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_pair.symm, Finset.mem_univ (y1, y)⟩)]
      have hrest : Finset.sum ((Finset.univ.erase (y, y1)).erase (y1, y))
          (fun p ↦ rhoSqRep hq M N (rootE ħ x y) (x, y1) p * rhoSqE ħ k p (y1, y1)) = 0 := by
        refine Finset.sum_eq_zero fun ⟨u, v⟩ hp ↦ ?_
        have hp1 : (u, v) ≠ (y1, y) := (Finset.mem_erase.mp hp).1
        have hp2 : (u, v) ≠ (y, y1) := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
        rw [hcol_k u v hp2 hp1, mul_zero]
      have hup : rhoSqRep hq M N (rootE ħ x y) (x, y1) (y1, y) = 0 :=
        rhoSqRep_rootE_upper hq hxy (Or.inr (by dsimp [y1]; omega))
      rw [hrest, add_zero, hup, zero_mul, add_zero, hsp1, one_mul, rhoSqE_apply,
        cartanCoroot_diag_apply]
      dsimp only [k, y1]
      simp
    · rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hmul_zero, mul_zero, sub_zero,
        Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (y, y1)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_pair.symm, Finset.mem_univ (y1, y)⟩)]
      have hrest : Finset.sum ((Finset.univ.erase (y, y1)).erase (y1, y))
          (fun p ↦ rhoSqRep hq M N (rootE ħ x y) (y1, x) p * rhoSqE ħ k p (y1, y1)) = 0 := by
        refine Finset.sum_eq_zero fun ⟨u, v⟩ hp ↦ ?_
        have hp1 : (u, v) ≠ (y1, y) := (Finset.mem_erase.mp hp).1
        have hp2 : (u, v) ≠ (y, y1) := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
        rw [hcol_k u v hp2 hp1, mul_zero]
      have hup : rhoSqRep hq M N (rootE ħ x y) (y1, x) (y, y1) = 0 :=
        rhoSqRep_rootE_upper hq hxy (Or.inl (by dsimp [y1]; omega))
      have hsum_par : (parityIdx M x + parityIdx M y) + (parityIdx M y + parityIdx M y1) =
          parityIdx M x + parityIdx M y1 := by
        rw [add_assoc (parityIdx M x), ← add_assoc (parityIdx M y), parityIdx_add_self, zero_add]
      have hks : (((Superalgebra.koszulSign (parityIdx M x + parityIdx M y)
            (parityIdx M y1) : ℤ) : ℂ) *
          ((Superalgebra.koszulSign (parityIdx M y + parityIdx M y1)
            (parityIdx M y1) : ℤ) : ℂ)) =
          ((Superalgebra.koszulSign (parityIdx M x + parityIdx M y1)
            (parityIdx M y1) : ℤ) : ℂ) := by
        rw [← Int.cast_mul, ← Units.val_mul, ← Superalgebra.koszulSign_add_left, hsum_par]
      rw [hrest, add_zero, hup, zero_mul, zero_add, hsp2, rhoSqE_apply, hpar_k]
      dsimp only [k, y1] at hks ⊢
      simpa only [Nat.add_eq_left, one_ne_zero, Nat.add_left_cancel_iff, true_and, false_and,
        ↓reduceIte, and_self, zero_add] using hks

/-- For every positive root `α_{ij}` (`i < j`) of even parity (`[i] + [j] = 0`), the square of the
Cartan–Weyl raising root vector `E_{ij}` in `U_q(gl_{M|N})` has entry `[2]_q` at `((i, i), (j, j))`
in the graded tensor-square representation `rhoSqRep`. -/
theorem rhoSqRep_rootE_sq_diag {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j : Fin (M + N)} (hij : i < j)
    (heven : parityIdx M i + parityIdx M j = 0) :
    rhoSqRep hq M N (rootE ħ i j * rootE ħ i j) (i, i) (j, j) = qNum ħ 2 := by
  have hij_ne : i ≠ j := ne_of_lt hij
  have hne_pair : ((i, j) : Fin (M + N) × Fin (M + N)) ≠ (j, i) := fun h ↦
    hij_ne (congrArg Prod.fst h)
  rw [map_mul, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (i, j)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_pair.symm, Finset.mem_univ (j, i)⟩)]
  have hrest : Finset.sum ((Finset.univ.erase (i, j)).erase (j, i))
      (fun p ↦ rhoSqRep hq M N (rootE ħ i j) (i, i) p *
        rhoSqRep hq M N (rootE ħ i j) p (j, j)) = 0 := by
    refine Finset.sum_eq_zero fun ⟨e, f⟩ hp ↦ ?_
    have hp_ji : (e, f) ≠ (j, i) := (Finset.mem_erase.mp hp).1
    have hp_ij : (e, f) ≠ (i, j) := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
    have hzero : rhoSqRep hq M N (rootE ħ i j) (i, i) (e, f) = 0 := by
      by_cases he : e = i ∨ e = j
      · by_cases hf : f = i ∨ f = j
        · refine rhoSqRep_rootE_eq_zero_of_weight hq hij (r := i) ?_
          rcases he with rfl | rfl <;> rcases hf with rfl | rfl
          · simp [hij_ne]
          · exact absurd rfl hp_ij
          · exact absurd rfl hp_ji
          · simp [hij_ne]
        · refine rhoSqRep_rootE_eq_zero_of_weight hq hij (r := f) ?_
          have hfi : f ≠ i := fun h ↦ hf (Or.inl h)
          have hfj : f ≠ j := fun h ↦ hf (Or.inr h)
          simp [hfi, hfj]
          split_ifs <;> norm_num
      · refine rhoSqRep_rootE_eq_zero_of_weight hq hij (r := e) ?_
        have hei : e ≠ i := fun h ↦ he (Or.inl h)
        have hej : e ≠ j := fun h ↦ he (Or.inr h)
        simp [hei, hej]
        split_ifs <;> norm_num
    rw [hzero, zero_mul]
  rcases rhoSqRep_rootE_row_ii hq hij with ⟨hr1, hr2⟩
  rcases rhoSqRep_rootE_col_jj hq hij with ⟨hc1, hc2⟩
  have hd_eq : dIdx M j = dIdx M i := by
    by_cases hi : i.val < M <;> by_cases hj : j.val < M
    · rw [dIdx_of_lt hj, dIdx_of_lt hi]
    · rw [parityIdx_of_lt hi, parityIdx_of_le (Nat.not_lt.mp hj), zero_add] at heven
      exact absurd heven one_ne_zero
    · have hij_val : i.val < j.val := hij
      omega
    · rw [dIdx_of_le (Nat.not_lt.mp hj), dIdx_of_le (Nat.not_lt.mp hi)]
  have hqj : qParam ħ M j = qParam ħ M i := by rw [qParam_def, qParam_def, hd_eq]
  rw [hrest, add_zero, hr1, hr2, hc1, hc2, heven, hqj]
  simp only [Superalgebra.koszulSign_zero_left, Units.val_one, Int.cast_one, one_mul, mul_one,
    add_comm]
  exact qParam_add_inv hq M i

/-- Repaired nonvanishing of squares of even positive root vectors (`arXiv.tex` line 477):
for all `i < j` with `[i] + [j] = 0`, `E_{ij}^2 ≠ 0` at any generic parameter `q = exp ħ`. -/
theorem rootE_even_sq_ne_zero {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i j : Fin (M + N)} (hij : i < j)
    (heven : parityIdx M i + parityIdx M j = 0) :
    rootE ħ i j * rootE ħ i j ≠ 0 := by
  intro hsq
  have hev := rhoSqRep_rootE_sq_diag hq hij heven
  rw [hsq, map_zero, Matrix.zero_apply] at hev
  exact qNum_two_ne_zero hq hev.symm

/-- Every even simple raising generator satisfies `E_i^2 ≠ 0` at a generic parameter
`q = exp ħ`. -/
theorem eGen_even_sq_ne_zero {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i : Fin (M + N - 1)} (hiM : i.val + 1 ≠ M) :
    eGen ħ i * eGen ħ i ≠ 0 := by
  have hi := i.isLt
  let i0 : Fin (M + N) := ⟨i.val, by omega⟩
  let i1 : Fin (M + N) := ⟨i.val + 1, by omega⟩
  have hlt : i0 < i1 := Fin.lt_def.mpr (Nat.lt_succ_self i.val)
  have heven : parityIdx M i0 + parityIdx M i1 = 0 := by
    rw [← rootParity_latticePosRoot_all M N hlt, latticePosRoot_succ, rootParity_simple]
    simp [hiM]
  rw [← rootE_succ ħ i]
  exact rootE_even_sq_ne_zero hq hlt heven

end Papers.arxiv_2301_08574
