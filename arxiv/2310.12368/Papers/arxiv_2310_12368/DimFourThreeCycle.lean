module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yangjiang Wei, Yi Ming Zou, "Isomorphism
   classes of idempotent evolution algebras", arXiv:2310.12368,
   https://arxiv.org/abs/2310.12368, DOI: https://doi.org/10.1016/j.laa.2023.06.006. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2310_12368.Defs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Papers.arxiv_2310_12368.BlockSystem
import Papers.arxiv_2310_12368.DimTwo

/-!
# Four-Dimensional Idempotent Evolution Algebras: Partition `{1, 3}`

Fixed-matrix counts `b({1, 3}, t)`, diagonal-entry split into `A_{0,0} ≠ 0` and `A_{0,0} = 0`,
Burnside contribution `B({1, 3})`, normalized summary terms `b_2` and `b_2'`, and concrete
counterexample evaluations on `GaloisField 2 2` and `ZMod 7` from Subsection 6.3 and Equation (6.59)
of Yangjiang Wei and Yi Ming Zou, *Isomorphism classes of idempotent evolution algebras*
(`arXiv:2310.12368v1`, Linear Algebra Appl., 2023), formalized under standard Lean axioms.

## Main declarations

- `fixedMatrixCount_part13_eq_zero_of_not`: `b({1, 3}, t) = 0` whenever
  `¬ (t 0 = 1 ∧ t 1 * t 2 * t 3 = 1)`.
- `fixedMatrixCountPart13NonzeroDiag`, `fixedMatrixCountPart13ZeroDiag`,
  `fixedMatrixCountPart13NonzeroDiag_eq`, `fixedMatrixCountPart13ZeroDiag_eq`,
  `fixedMatrixCount_part13_eq_add`: exact decomposition and counts for `A_{0,0} ≠ 0` and
  `A_{0,0} = 0`.
- `fixedMatrixCount_part13_of_eq_one` and `fixedMatrixCount_part13_ne_zero_iff`: exact
  `b({1, 3}, t)` and full support characterization.
- `partitionContribution_part13` and `partitionContribution_part13_div`: exact `B({1, 3})` and
  normalized `B({1, 3}) / (q - 1)^4`.
- `fixedMatrixCount_part13_one_galoisField_2_2` and `fixedMatrixCount_part13_one_zmod7`: concrete
  discrepancy witnesses over `𝔽_4` and `𝔽_7`.

## Source correspondence

- `main.tex` (`arXiv:2310.12368v1`):
  - Section 6, Subsection 6.3 (`\label{e631}`–`\label{e637}`):
    `fixedMatrixCount_part13_eq_zero_of_not`, `fixedMatrixCountPart13NonzeroDiag`,
    `fixedMatrixCountPart13ZeroDiag`, `fixedMatrixCountPart13NonzeroDiag_eq`,
    `fixedMatrixCountPart13ZeroDiag_eq`, `fixedMatrixCount_part13_eq_add`,
    `fixedMatrixCount_part13_of_eq_one`, `fixedMatrixCount_part13_ne_zero_iff`,
    `partitionContribution_part13`.
  - Section 6, Equation: `partitionContribution_part13_div`,
    `fixedMatrixCount_part13_one_galoisField_2_2`, `fixedMatrixCount_part13_one_zmod7`.

## Formalization Notes

In the `A_{0,0} = 0`, `3 ∣ (q - 1)` subcase of Equation (6.35), the trace shift
`b'` ranges over all `q` elements of `F` rather than `q - 1` nonzero elements, giving `q (q - 1)^4`
instead of `(q - 1)^5`; this propagates to Equations (6.36), (6.37), and (6.59) (`b_2'`), as
verified on `𝔽_4` (`1620 ≠ 1539`) and `𝔽_7` (`72576 ≠ 71280`); see
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2310_12368

open scoped BigOperators Matrix

universe u

public section

/-! ### 1. General linear-algebra and finite-field helpers -/

private lemma det_eq_zero_of_row_linComb {F : Type*} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (w : Fin n → F) (hw : ∃ i, w i ≠ 0)
    (hcomb : ∀ j : Fin n, ∑ i : Fin n, w i * M i j = 0) : M.det = 0 := by
  rw [← Matrix.det_transpose]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, ?_, ?_⟩
  · rcases hw with ⟨i, hi⟩; exact fun h0 ↦ hi (congrFun h0 i)
  · ext j; simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hcomb j

private lemma det_eq_zero_of_row_zero {F : Type*} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (i : Fin n) (hrow : ∀ j : Fin n, M i j = 0) : M.det = 0 := by
  classical
  refine det_eq_zero_of_row_linComb M (Pi.single i 1) ⟨i, by simp⟩ fun j ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [hrow j]
  · intro k _ hk; simp [hk]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma det_fin4_expand {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
        M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) + M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
        M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
        M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
        M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  dsimp [Fin.succAbove]; ring


@[simp]
private lemma nonsingInvUnit_apply {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (h : IsUnit A.det) (i j : Fin n) :
    (A.nonsingInvUnit h : GL (Fin n) R) i j = A i j := rfl


private lemma char_eq_three_of_three_eq_zero {F : Type u} [Field F] (h3 : (3 : F) = 0) :
    ringChar F = 3 := by
  have hdvd : ringChar F ∣ 3 := ringChar.dvd (by exact_mod_cast h3)
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
  · rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3'
    · exact (hp.ne_one h1).elim
    · exact h3'
  · rw [h0] at hdvd; simp at hdvd

private lemma three_ne_zero_of_char_ne_three {F : Type u} [Field F] (hchar : ringChar F ≠ 3) :
    (3 : F) ≠ 0 := fun h3 ↦ hchar (char_eq_three_of_three_eq_zero h3)

private lemma three_eq_zero_of_char_eq_three {F : Type u} [Field F] (hchar : ringChar F = 3) :
    (3 : F) = 0 := by
  have h := CharP.cast_eq_zero F (ringChar F); rw [hchar] at h; exact_mod_cast h

private lemma natCard_unit_eq_sub_one (F : Type u) [Field F] [Fintype F] :
    Nat.card Fˣ = Fintype.card F - 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_units]

private lemma galoisField_two_two_char : ringChar (GaloisField 2 2) = 2 :=
  ringChar.eq (GaloisField 2 2) 2

private lemma galoisField_two_two_natCard : Nat.card (GaloisField 2 2) = 4 := by
  rw [GaloisField.card 2 2 two_ne_zero]; norm_num


/-! ### 3. `3 × 3` row-circulant determinant and counting lemmas -/

private lemma rowCirculant_fin3_det {R : Type*} [CommRing R] (a : Fin 3 → R) :
    (Matrix.rowCirculant a).det =
      (a 0 + a 1 + a 2) *
        (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 - a 0 * a 1 - a 1 * a 2 - a 2 * a 0) := by
  rw [Matrix.det_rowCirculant, Matrix.det_fin_three]
  simp only [Matrix.circulant_apply, sub_self, Fin.reduceSub]; ring

private lemma rowCirculant_fin3_det_ne_zero_iff {K : Type*} [Field K] (a : Fin 3 → K) :
    (Matrix.rowCirculant a).det ≠ 0 ↔
      a 0 + a 1 + a 2 ≠ 0 ∧
        a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 - a 0 * a 1 - a 1 * a 2 - a 2 * a 0 ≠ 0 := by
  rw [rowCirculant_fin3_det, mul_ne_zero_iff]

private lemma quad_form_fin3_eq {R : Type*} [CommRing R] (a₀ a₁ a₂ : R) :
    a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 - a₀ * a₁ - a₁ * a₂ - a₂ * a₀ =
      (a₀ - a₂) ^ 2 - (a₀ - a₂) * (a₁ - a₂) + (a₁ - a₂) ^ 2 := by ring

private lemma natCard_quad_form_ne_zero (F : Type u) [Field F] [Fintype F]
    (hchar : ringChar F ≠ 3) :
    Nat.card {uv : F × F // uv.1 ^ 2 - uv.1 * uv.2 + uv.2 ^ 2 ≠ 0} =
      let q := Fintype.card F
      if 3 ∣ q - 1 then (q - 1) ^ 2 else q ^ 2 - 1 := by
  classical
  dsimp only; set q := Fintype.card F
  by_cases hdvd : 3 ∣ q - 1
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hdvd).elim]
    obtain ⟨ωu, hωu1, hωu3⟩ := (exists_primCubeRoot_units_iff F).mpr hdvd
    set ω : F := (ωu : F)
    have hω1 : ω ≠ 1 := fun h ↦ hωu1 (Units.ext h)
    have hω3 : ω ^ 3 = 1 := by simpa [ω] using congrArg Units.val hωu3
    have hcyc : 1 + ω + ω ^ 2 = 0 := by
      have hfac : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by
        calc (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
          _ = 0 := by rw [hω3, sub_self]
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω1)
    have hdiff_ne : ω - ω ^ 2 ≠ 0 := fun h ↦
      hω1 (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h :
        ω * (ω - 1) = 0)).resolve_left (Units.ne_zero ωu)))
    have hfac : ∀ u v : F, u ^ 2 - u * v + v ^ 2 = (u + ω * v) * (u + ω ^ 2 * v) := fun u v ↦ by
      symm
      calc (u + ω * v) * (u + ω ^ 2 * v) =
            u ^ 2 + (ω + ω ^ 2) * u * v + ω ^ 3 * v ^ 2 := by ring
        _ = u ^ 2 + (-1) * u * v + 1 * v ^ 2 := by
            rw [show ω + ω ^ 2 = -1 by linear_combination hcyc, hω3]
        _ = u ^ 2 - u * v + v ^ 2 := by ring
    have hinv1 : ∀ x y : F,
        (ω - ω ^ 2)⁻¹ * (ω * y - ω ^ 2 * x) + ω * ((ω - ω ^ 2)⁻¹ * (x - y)) = x := fun x y ↦ by
      calc (ω - ω ^ 2)⁻¹ * (ω * y - ω ^ 2 * x) + ω * ((ω - ω ^ 2)⁻¹ * (x - y)) =
            (ω - ω ^ 2)⁻¹ * ((ω - ω ^ 2) * x) := by ring
        _ = x := inv_mul_cancel_left₀ hdiff_ne x
    have hinv2 : ∀ x y : F,
        (ω - ω ^ 2)⁻¹ * (ω * y - ω ^ 2 * x) + ω ^ 2 * ((ω - ω ^ 2)⁻¹ * (x - y)) = y := fun x y ↦ by
      calc (ω - ω ^ 2)⁻¹ * (ω * y - ω ^ 2 * x) + ω ^ 2 * ((ω - ω ^ 2)⁻¹ * (x - y)) =
            (ω - ω ^ 2)⁻¹ * ((ω - ω ^ 2) * y) := by ring
        _ = y := inv_mul_cancel_left₀ hdiff_ne y
    let e : {uv : F × F // uv.1 ^ 2 - uv.1 * uv.2 + uv.2 ^ 2 ≠ 0} ≃ Fˣ × Fˣ :=
      { toFun := fun ⟨(u, v), huv⟩ ↦
          (Units.mk0 (u + ω * v) (left_ne_zero_of_mul (by rwa [← hfac])),
            Units.mk0 (u + ω ^ 2 * v) (right_ne_zero_of_mul (by rwa [← hfac])))
        invFun := fun ⟨r₁, r₂⟩ ↦
          ⟨((ω - ω ^ 2)⁻¹ * (ω * (r₂ : F) - ω ^ 2 * (r₁ : F)),
              (ω - ω ^ 2)⁻¹ * ((r₁ : F) - (r₂ : F))), by
            rw [hfac, hinv1, hinv2]; exact mul_ne_zero (Units.ne_zero r₁) (Units.ne_zero r₂)⟩
        left_inv := fun ⟨(u, v), _⟩ ↦ by
          refine Subtype.ext (Prod.ext ?_ ?_)
          · simp only [Units.val_mk0]
            calc (ω - ω ^ 2)⁻¹ * (ω * (u + ω ^ 2 * v) - ω ^ 2 * (u + ω * v)) =
                  (ω - ω ^ 2)⁻¹ * ((ω - ω ^ 2) * u) := by ring
              _ = u := inv_mul_cancel_left₀ hdiff_ne u
          · simp only [Units.val_mk0]
            calc (ω - ω ^ 2)⁻¹ * (u + ω * v - (u + ω ^ 2 * v)) =
                  (ω - ω ^ 2)⁻¹ * ((ω - ω ^ 2) * v) := by ring
              _ = v := inv_mul_cancel_left₀ hdiff_ne v
        right_inv := fun ⟨r₁, r₂⟩ ↦
          Prod.ext (Units.ext (by simp only [Units.val_mk0]; exact hinv1 _ _))
            (Units.ext (by simp only [Units.val_mk0]; exact hinv2 _ _)) }
    rw [Nat.card_congr e, Nat.card_prod, natCard_unit_eq_sub_one, sq]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hdvd h).elim]
    have hzero_iff : ∀ uv : F × F, uv.1 ^ 2 - uv.1 * uv.2 + uv.2 ^ 2 = 0 ↔ uv = (0, 0) := by
      rintro ⟨u, v⟩
      refine ⟨fun hq0 ↦ ?_, fun h0 ↦ by rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩; simp⟩
      by_cases hv : v = 0
      · subst hv
        have hu0 : u ^ 2 = 0 := by simpa using hq0
        exact Prod.ext (eq_zero_of_pow_eq_zero hu0) rfl
      · exfalso
        have hu_ne : u ≠ 0 := fun hu0 ↦ by
          subst hu0; exact hv (eq_zero_of_pow_eq_zero (by simpa using hq0 : v ^ 2 = 0))
        let w : Fˣ := Units.mk0 (-u * v⁻¹) (mul_ne_zero (neg_ne_zero.mpr hu_ne) (inv_ne_zero hv))
        have hw_quad : (w : F) ^ 2 + (w : F) + 1 = 0 := by
          dsimp [w, Units.mk0]
          calc (-u * v⁻¹) ^ 2 + (-u * v⁻¹) + 1 =
                (u ^ 2 - u * v + v ^ 2) * (v⁻¹) ^ 2 := by field_simp; ring
            _ = 0 := by rw [hq0, zero_mul]
        have hw_cube : w ^ 3 = 1 := Units.ext <| by
          have hc : (w : F) ^ 3 - 1 = 0 := by
            calc (w : F) ^ 3 - 1 = ((w : F) - 1) * ((w : F) ^ 2 + (w : F) + 1) := by ring
              _ = 0 := by rw [hw_quad, mul_zero]
          simpa using sub_eq_zero.mp hc
        have hw_ne1 : w ≠ 1 := fun hw1 ↦ by
          have h1 : (w : F) = 1 := by simpa using congrArg Units.val hw1
          rw [h1] at hw_quad
          exact three_ne_zero_of_char_ne_three hchar (by linear_combination hw_quad)
        exact hdvd ((exists_primCubeRoot_units_iff F).mp ⟨w, hw_ne1, hw_cube⟩)
    let e : {uv : F × F // uv.1 ^ 2 - uv.1 * uv.2 + uv.2 ^ 2 ≠ 0} ≃
        {uv : F × F // uv ≠ (0, 0)} :=
      Equiv.subtypeEquivRight fun uv ↦ not_congr (hzero_iff uv)
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod, sq]

private lemma natCard_rowCirculant_fin3_det_ne_zero (F : Type u) [Field F] [Fintype F] :
    Nat.card {a : Fin 3 → F // (Matrix.rowCirculant a).det ≠ 0} =
      let q := Fintype.card F
      if ringChar F = 3 then q ^ 2 * (q - 1)
      else if 3 ∣ q - 1 then (q - 1) ^ 3 else (q - 1) ^ 2 * (q + 1) := by
  classical
  dsimp only; set q := Fintype.card F
  by_cases hchar : ringChar F = 3
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hchar).elim]
    have h3 : (3 : F) = 0 := three_eq_zero_of_char_eq_three hchar
    have hdet_iff : ∀ a : Fin 3 → F, (Matrix.rowCirculant a).det ≠ 0 ↔ a 0 + a 1 + a 2 ≠ 0 := by
      intro a; rw [rowCirculant_fin3_det_ne_zero_iff]
      have hquad : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 - a 0 * a 1 - a 1 * a 2 - a 2 * a 0 =
          (a 0 + a 1 + a 2) ^ 2 := by
        linear_combination -h3 * (a 0 * a 1 + a 1 * a 2 + a 2 * a 0)
      rw [hquad]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, pow_ne_zero 2 h⟩⟩
    let e3 : {a : Fin 3 → F // (Matrix.rowCirculant a).det ≠ 0} ≃ F × F × Fˣ :=
      { toFun := fun ⟨a, ha⟩ ↦ (a 0, a 1, Units.mk0 (a 0 + a 1 + a 2) ((hdet_iff a).mp ha))
        invFun := fun ⟨a₀, a₁, s⟩ ↦ ⟨![a₀, a₁, (s : F) - a₀ - a₁], (hdet_iff _).mpr <| by
          dsimp
          have hs : a₀ + a₁ + ((s : F) - a₀ - a₁) = (s : F) := by ring
          rw [hs]; exact Units.ne_zero s⟩
        left_inv := fun ⟨_, _⟩ ↦ by ext i; fin_cases i <;> dsimp [Units.mk0]; ring
        right_inv := fun ⟨_, _, _⟩ ↦ by
          refine Prod.ext rfl (Prod.ext rfl (Units.ext ?_))
          dsimp [Units.mk0]; ring }
    rw [Nat.card_congr e3, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card,
      natCard_unit_eq_sub_one]
    dsimp only [q]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (hchar h).elim]
    have h3 : (3 : F) ≠ 0 := three_ne_zero_of_char_ne_three hchar
    let eNot3 : {a : Fin 3 → F // (Matrix.rowCirculant a).det ≠ 0} ≃
        Fˣ × {uv : F × F // uv.1 ^ 2 - uv.1 * uv.2 + uv.2 ^ 2 ≠ 0} :=
      { toFun := fun ⟨a, ha⟩ ↦
          have h := (rowCirculant_fin3_det_ne_zero_iff a).mp ha
          (Units.mk0 (a 0 + a 1 + a 2) h.1,
            ⟨(a 0 - a 2, a 1 - a 2), by rw [← quad_form_fin3_eq]; exact h.2⟩)
        invFun := fun ⟨s, ⟨(u, v), huv⟩⟩ ↦
          ⟨![3⁻¹ * ((s : F) + 2 * u - v), 3⁻¹ * ((s : F) - u + 2 * v), 3⁻¹ * ((s : F) - u - v)],
            (rowCirculant_fin3_det_ne_zero_iff _).mpr (by
              dsimp
              have hs : 3⁻¹ * ((s : F) + 2 * u - v) + 3⁻¹ * ((s : F) - u + 2 * v) +
                  3⁻¹ * ((s : F) - u - v) = (s : F) := by field_simp; ring
              have hu_eq : 3⁻¹ * ((s : F) + 2 * u - v) - 3⁻¹ * ((s : F) - u - v) = u := by
                field_simp; ring
              have hv_eq : 3⁻¹ * ((s : F) - u + 2 * v) - 3⁻¹ * ((s : F) - u - v) = v := by
                field_simp; ring
              rw [hs, quad_form_fin3_eq, hu_eq, hv_eq]; exact ⟨Units.ne_zero s, huv⟩)⟩
        left_inv := fun ⟨_, _⟩ ↦ by
          ext i; fin_cases i <;> (dsimp [Units.mk0]; field_simp; ring)
        right_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ ↦ by
          refine Prod.ext (Units.ext ?_) (Subtype.ext (Prod.ext ?_ ?_)) <;>
            (dsimp [Units.mk0]; field_simp; ring) }
    rw [Nat.card_congr eNot3, Nat.card_prod, natCard_unit_eq_sub_one,
      natCard_quad_form_ne_zero F hchar]
    dsimp only [q]
    by_cases hdvd : 3 ∣ Fintype.card F - 1
    · simp only [hdvd, ↓reduceIte]; ring
    · simp only [hdvd, ↓reduceIte]
      have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
      have hdiff : Fintype.card F ^ 2 - 1 = (Fintype.card F - 1) * (Fintype.card F + 1) := by
        zify [Nat.one_le_pow 2 (Fintype.card F) (by omega), show 1 ≤ Fintype.card F by omega]; ring
      rw [hdiff]; ring

private lemma natCard_rowCirculant_fin3_sum_fixed_det_ne_zero (F : Type u) [Field F] [Fintype F]
    (hchar : ringChar F ≠ 3) (s : F) (hs : s ≠ 0) :
    Nat.card {a : Fin 3 → F // a 0 + a 1 + a 2 = s ∧ (Matrix.rowCirculant a).det ≠ 0} =
      let q := Fintype.card F
      if 3 ∣ q - 1 then (q - 1) ^ 2 else (q - 1) * (q + 1) := by
  classical
  dsimp only; set q := Fintype.card F
  have h3 : (3 : F) ≠ 0 := three_ne_zero_of_char_ne_three hchar
  let e : {a : Fin 3 → F // a 0 + a 1 + a 2 = s ∧ (Matrix.rowCirculant a).det ≠ 0} ≃
      {uv : F × F // uv.1 ^ 2 - uv.1 * uv.2 + uv.2 ^ 2 ≠ 0} :=
    { toFun := fun ⟨a, _, ha⟩ ↦
        ⟨(a 0 - a 2, a 1 - a 2), by
          rw [← quad_form_fin3_eq]; exact ((rowCirculant_fin3_det_ne_zero_iff a).mp ha).2⟩
      invFun := fun ⟨(u, v), huv⟩ ↦
        ⟨![3⁻¹ * (s + 2 * u - v), 3⁻¹ * (s - u + 2 * v), 3⁻¹ * (s - u - v)], by
          have hsum : 3⁻¹ * (s + 2 * u - v) + 3⁻¹ * (s - u + 2 * v) +
              3⁻¹ * (s - u - v) = s := by field_simp; ring
          have hu_eq : 3⁻¹ * (s + 2 * u - v) - 3⁻¹ * (s - u - v) = u := by field_simp; ring
          have hv_eq : 3⁻¹ * (s - u + 2 * v) - 3⁻¹ * (s - u - v) = v := by field_simp; ring
          refine ⟨by dsimp; exact hsum, (rowCirculant_fin3_det_ne_zero_iff _).mpr ?_⟩
          dsimp; rw [hsum, quad_form_fin3_eq, hu_eq, hv_eq]; exact ⟨hs, huv⟩⟩
      left_inv := fun ⟨_, hsum, _⟩ ↦ by
        ext i; fin_cases i <;> (dsimp; rw [← hsum]; field_simp; ring)
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by
        ext <;> (dsimp; field_simp; ring) }
  rw [Nat.card_congr e, natCard_quad_form_ne_zero F hchar]
  dsimp only [q]
  by_cases hdvd : 3 ∣ Fintype.card F - 1
  · simp only [hdvd, ↓reduceIte]
  · simp only [hdvd, ↓reduceIte]
    have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    zify [Nat.one_le_pow 2 (Fintype.card F) (by omega), show 1 ≤ Fintype.card F by omega]; ring

/-! ### 4. Subsection 6.3: Partition `μ = {1, 3}` -/

private lemma part13_eqs {F : Type u} [Field F] (t : Fin 4 → Fˣ) (X : Matrix (Fin 4) (Fin 4) F)
    (hlin : ∀ i j : Fin 4,
      (t i : F) * X i j -
        (t j : F) ^ 2 * X (permOfPartition part13 i) (permOfPartition part13 j) = 0) :
    ((t 0 : F) * (1 - (t 0 : F)) * X 0 0 = 0) ∧
    ((t 0 : F) * X 0 1 - (t 1 : F) ^ 2 * X 0 2 = 0 ∧
      (t 0 : F) * X 0 2 - (t 2 : F) ^ 2 * X 0 3 = 0 ∧
      (t 0 : F) * X 0 3 - (t 3 : F) ^ 2 * X 0 1 = 0 ∧
      ((t 0 : F) ^ 3 - (t 1 : F) ^ 2 * (t 2 : F) ^ 2 * (t 3 : F) ^ 2) * X 0 3 = 0) ∧
    ((t 1 : F) * X 1 0 - (t 0 : F) ^ 2 * X 2 0 = 0 ∧
      (t 2 : F) * X 2 0 - (t 0 : F) ^ 2 * X 3 0 = 0 ∧
      (t 3 : F) * X 3 0 - (t 0 : F) ^ 2 * X 1 0 = 0 ∧
      ((t 1 : F) * (t 2 : F) * (t 3 : F) - (t 0 : F) ^ 6) * X 3 0 = 0) ∧
    (∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      (t 1 : F) * (t 2 : F) * (t 3 : F) * (1 - (t 1 : F) * (t 2 : F) * (t 3 : F)) * X 3 j = 0) := by
  have hp := permOfPartition_part13_apply
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hlin 0 0; simp only [hp] at h; linear_combination h
  · have h1 := hlin 0 1; have h2 := hlin 0 2; have h3 := hlin 0 3
    simp only [hp] at h1 h2 h3
    exact ⟨h1, h2, h3, by linear_combination (t 0 : F) * (t 3 : F) ^ 2 * h1 +
      (t 1 : F) ^ 2 * (t 3 : F) ^ 2 * h2 + (t 0 : F) ^ 2 * h3⟩
  · have h1 := hlin 1 0; have h2 := hlin 2 0; have h3 := hlin 3 0
    simp only [hp] at h1 h2 h3
    exact ⟨h1, h2, h3, by linear_combination (t 0 : F) ^ 2 * (t 2 : F) * h1 +
      (t 0 : F) ^ 4 * h2 + (t 1 : F) * (t 2 : F) * h3⟩
  · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · have h12 := hlin 1 2; have h23 := hlin 2 3; have h31 := hlin 3 1
      simp only [hp] at h12 h23 h31
      linear_combination (t 1 : F) ^ 2 * (t 2 : F) * h12 +
        (t 1 : F) ^ 2 * (t 2 : F) ^ 2 * h23 + (t 1 : F) * (t 2 : F) * h31
    · have h13 := hlin 1 3; have h21 := hlin 2 1; have h32 := hlin 3 2
      simp only [hp] at h13 h21 h32
      linear_combination (t 2 : F) ^ 2 * (t 2 : F) * h13 +
        (t 2 : F) ^ 2 * (t 3 : F) ^ 2 * h21 + (t 1 : F) * (t 2 : F) * h32
    · have h11 := hlin 1 1; have h22 := hlin 2 2; have h33 := hlin 3 3
      simp only [hp] at h11 h22 h33
      linear_combination (t 2 : F) * (t 3 : F) ^ 2 * h11 +
        (t 1 : F) ^ 2 * (t 3 : F) ^ 2 * h22 + (t 1 : F) * (t 2 : F) * h33

private lemma part13_det_eq_zero_of_not {F : Type u} [Field F] {t : Fin 4 → Fˣ}
    (hnot : ¬ (t 0 = 1 ∧ t 1 * t 2 * t 3 = 1)) {X : Matrix (Fin 4) (Fin 4) F}
    (hlin : ∀ i j : Fin 4,
      (t i : F) * X i j -
        (t j : F) ^ 2 * X (permOfPartition part13 i) (permOfPartition part13 j) = 0) :
    X.det = 0 := by
  by_contra hdet
  obtain ⟨h00, h0j, hi0, hsub3⟩ := part13_eqs t X hlin
  have hp := permOfPartition_part13_apply
  have ht0_ne : (t 0 : F) ≠ 0 := Units.ne_zero _
  have ht1_ne : (t 1 : F) ≠ 0 := Units.ne_zero _
  have ht2_ne : (t 2 : F) ≠ 0 := Units.ne_zero _
  have ht3_ne : (t 3 : F) ≠ 0 := Units.ne_zero _
  have hprod_one : t 1 * t 2 * t 3 = 1 := by
    by_contra hne
    have hfac_ne :
        (t 1 : F) * (t 2 : F) * (t 3 : F) * (1 - (t 1 : F) * (t 2 : F) * (t 3 : F)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero ht1_ne ht2_ne) ht3_ne)
        (sub_ne_zero.mpr fun h ↦ hne (Units.ext (by simpa [mul_assoc] using h.symm)))
    have x31 : X 3 1 = 0 := (mul_eq_zero.mp (hsub3 1 (by decide))).resolve_left hfac_ne
    have x32 : X 3 2 = 0 := (mul_eq_zero.mp (hsub3 2 (by decide))).resolve_left hfac_ne
    have x33 : X 3 3 = 0 := (mul_eq_zero.mp (hsub3 3 (by decide))).resolve_left hfac_ne
    have x21 : X 2 1 = 0 :=
      (mul_eq_zero.mp (by simpa [hp, x32] using hlin 2 1)).resolve_left ht2_ne
    have x22 : X 2 2 = 0 :=
      (mul_eq_zero.mp (by simpa [hp, x33] using hlin 2 2)).resolve_left ht2_ne
    have x23 : X 2 3 = 0 :=
      (mul_eq_zero.mp (by simpa [hp, x31] using hlin 2 3)).resolve_left ht2_ne
    by_cases x30 : X 3 0 = 0
    · exact hdet (det_eq_zero_of_row_zero X 3 fun j ↦ by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with
          rfl | rfl | rfl | rfl <;> assumption)
    · exact hdet (det_eq_zero_of_row_linComb X ![0, 0, -X 3 0, X 2 0]
        ⟨2, neg_ne_zero.mpr x30⟩ fun j ↦ by
          rw [Fin.sum_univ_four]
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with
            rfl | rfl | rfl | rfl <;>
            (dsimp; simp [x21, x31, x22, x32, x23, x33])
          ring)
  have hprod_val : (t 1 : F) * (t 2 : F) * (t 3 : F) = 1 := by
    simpa [mul_assoc] using congrArg Units.val hprod_one
  have ht0_ne1 : t 0 ≠ 1 := fun h0 ↦ hnot ⟨h0, hprod_one⟩
  set ξ : F := (t 0 : F)
  have hξ1 : ξ ≠ 1 := fun h ↦ ht0_ne1 (Units.ext h)
  have x00 : X 0 0 = 0 :=
    (mul_eq_zero.mp h00).resolve_left (mul_ne_zero ht0_ne (sub_ne_zero.mpr hξ1.symm))
  have x03_ne : X 0 3 ≠ 0 := fun x03 ↦ by
    have x02 : X 0 2 = 0 := (mul_eq_zero.mp (by simpa [x03] using h0j.2.1)).resolve_left ht0_ne
    have x01 : X 0 1 = 0 := (mul_eq_zero.mp (by simpa [x02] using h0j.1)).resolve_left ht0_ne
    exact hdet (det_eq_zero_of_row_zero X 0 fun j ↦ by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with
        rfl | rfl | rfl | rfl <;> assumption)
  have hξ3 : ξ ^ 3 = 1 := by
    have h := (mul_eq_zero.mp h0j.2.2.2).resolve_right x03_ne
    have hsq : (t 1 : F) ^ 2 * (t 2 : F) ^ 2 * (t 3 : F) ^ 2 = 1 := by
      calc (t 1 : F) ^ 2 * (t 2 : F) ^ 2 * (t 3 : F) ^ 2 =
            ((t 1 : F) * (t 2 : F) * (t 3 : F)) ^ 2 := by ring
        _ = 1 := by rw [hprod_val, one_pow]
    linear_combination h + hsq
  have hcyc : 1 + ξ + ξ ^ 2 = 0 :=
    (mul_eq_zero.mp (by linear_combination hξ3 : (ξ - 1) * (1 + ξ + ξ ^ 2) = 0)).resolve_left
      (sub_ne_zero.mpr hξ1)
  have ht3_inv : (t 3 : F) = ((t 1 : F) * (t 2 : F))⁻¹ := eq_inv_of_mul_eq_one_right hprod_val
  have h01_rel : X 0 1 = ξ * (t 1 : F) ^ 2 * (t 2 : F) ^ 2 * X 0 3 := by
    calc X 0 1 = ξ ^ 2 * (ξ * X 0 1) := by linear_combination -X 0 1 * hξ3
      _ = ξ * (t 1 : F) ^ 2 * (ξ * X 0 2) := by rw [sub_eq_zero.mp h0j.1]; ring
      _ = ξ * (t 1 : F) ^ 2 * (t 2 : F) ^ 2 * X 0 3 := by rw [sub_eq_zero.mp h0j.2.1]; ring
  have h02_rel : X 0 2 = ξ ^ 2 * (t 2 : F) ^ 2 * X 0 3 := by
    calc X 0 2 = ξ ^ 2 * (ξ * X 0 2) := by linear_combination -X 0 2 * hξ3
      _ = ξ ^ 2 * (t 2 : F) ^ 2 * X 0 3 := by rw [sub_eq_zero.mp h0j.2.1]; ring
  have h10_rel : (t 1 : F) * (t 2 : F) * X 1 0 = ξ * X 3 0 := by
    calc (t 1 : F) * (t 2 : F) * X 1 0 = ξ ^ 2 * ((t 2 : F) * X 2 0) := by
          rw [show (t 1 : F) * (t 2 : F) * X 1 0 = (t 2 : F) * ((t 1 : F) * X 1 0) by ring,
            sub_eq_zero.mp hi0.1]; ring
      _ = ξ ^ 3 * (ξ * X 3 0) := by rw [sub_eq_zero.mp hi0.2.1]; ring
      _ = ξ * X 3 0 := by rw [hξ3, one_mul]
  have h20_rel : ξ * (t 2 : F) * X 2 0 = X 3 0 := by
    calc ξ * (t 2 : F) * X 2 0 = ξ * ((t 2 : F) * X 2 0) := by ring
      _ = ξ ^ 3 * X 3 0 := by rw [sub_eq_zero.mp hi0.2.1]; ring
      _ = X 3 0 := by rw [hξ3, one_mul]
  have h11 := sub_eq_zero.mp (by simpa only [hp] using hlin 1 1)
  have h22 := sub_eq_zero.mp (by simpa only [hp] using hlin 2 2)
  have h12 := sub_eq_zero.mp (by simpa only [hp] using hlin 1 2)
  have h31 := sub_eq_zero.mp (by simpa only [hp] using hlin 3 1)
  have h21 := sub_eq_zero.mp (by simpa only [hp] using hlin 2 1)
  have h32 := sub_eq_zero.mp (by simpa only [hp] using hlin 3 2)
  have hx11 : X 1 1 = (t 1 : F) * (t 2 : F) * X 3 3 := by
    calc X 1 1 = (t 1 : F)⁻¹ * ((t 1 : F) * X 1 1) := by field_simp
      _ = (t 1 : F) * ((t 2 : F)⁻¹ * ((t 2 : F) * X 2 2)) := by rw [h11]; field_simp
      _ = (t 1 : F) * (t 2 : F) * X 3 3 := by rw [h22]; field_simp
  have hx22 : X 2 2 = (t 2 : F) * X 3 3 := by
    calc X 2 2 = (t 2 : F)⁻¹ * ((t 2 : F) * X 2 2) := by field_simp
      _ = (t 2 : F) * X 3 3 := by rw [h22]; field_simp
  have hx12 : X 1 2 = (t 1 : F)⁻¹ * (t 2 : F) ^ 2 * X 2 3 := by
    calc X 1 2 = (t 1 : F)⁻¹ * ((t 1 : F) * X 1 2) := by field_simp
      _ = (t 1 : F)⁻¹ * (t 2 : F) ^ 2 * X 2 3 := by rw [h12]; ring
  have hx31 : X 3 1 = (t 1 : F) ^ 2 * (t 2 : F) ^ 3 * X 2 3 := by
    calc X 3 1 = (t 3 : F)⁻¹ * ((t 3 : F) * X 3 1) := by field_simp
      _ = (t 1 : F) ^ 2 * (t 2 : F) * ((t 1 : F) * X 1 2) := by rw [h31, ht3_inv]; field_simp
      _ = (t 1 : F) ^ 2 * (t 2 : F) ^ 3 * X 2 3 := by rw [h12]; ring
  have hx21 : X 2 1 = (t 1 : F) ^ 3 * (t 2 : F) ^ 2 * X 1 3 := by
    calc X 2 1 = (t 2 : F)⁻¹ * ((t 2 : F) * X 2 1) := by field_simp
      _ = (t 1 : F) ^ 3 * ((t 3 : F) * X 3 2) := by rw [h21, ht3_inv]; field_simp
      _ = (t 1 : F) ^ 3 * (t 2 : F) ^ 2 * X 1 3 := by rw [h32]; ring
  have hx32 : X 3 2 = (t 1 : F) * (t 2 : F) ^ 3 * X 1 3 := by
    calc X 3 2 = (t 3 : F)⁻¹ * ((t 3 : F) * X 3 2) := by field_simp
      _ = (t 1 : F) * (t 2 : F) ^ 3 * X 1 3 := by rw [h32, ht3_inv]; field_simp
  let S : F := (t 1 : F) * (t 2 : F) * X 1 3 + ξ * (t 2 : F) * X 2 3 + ξ ^ 2 * X 3 3
  exact hdet (det_eq_zero_of_row_linComb X
    ![-S * (X 0 3)⁻¹, (t 1 : F) * (t 2 : F), ξ * (t 2 : F), ξ ^ 2]
    ⟨3, pow_ne_zero 2 ht0_ne⟩ fun j ↦ by
      rw [Fin.sum_univ_four]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with
        rfl | rfl | rfl | rfl <;> dsimp [S]
      · rw [x00, mul_zero, zero_add, h10_rel, h20_rel]
        linear_combination X 3 0 * hcyc
      · rw [h01_rel, hx11, hx21, hx31]; field_simp
        linear_combination -((t 1 : F) ^ 2 * (t 2 : F) ^ 2 * X 3 3) * hξ3
      · rw [h02_rel, hx12, hx22, hx32]; field_simp
        linear_combination -((t 2 : F) ^ 2 * (t 2 : F) * X 2 3 +
          (t 2 : F) ^ 2 * ξ * X 3 3) * hξ3
      · field_simp; ring)

/-- Whenever `¬ (t_0 = 1 ∧ t_1 t_2 t_3 = 1)`, no invertible matrix is fixed by `part13` and `t`. -/
theorem fixedMatrixCount_part13_eq_zero_of_not (F : Type u) [Field F] {t : Fin 4 → Fˣ}
    (hnot : ¬ (t 0 = 1 ∧ t 1 * t 2 * t 3 = 1)) :
    fixedMatrixCount F part13 t = 0 := by
  rw [fixedMatrixCount_eq_natCard_det_ne_zero]
  have hemp : IsEmpty {X : Matrix (Fin 4) (Fin 4) F //
      (∀ i j : Fin 4,
        (t i : F) * X i j -
          (t j : F) ^ 2 * X (permOfPartition part13 i) (permOfPartition part13 j) = 0) ∧
        X.det ≠ 0} :=
    ⟨fun ⟨_, hlin, hdet⟩ ↦ hdet (part13_det_eq_zero_of_not hnot hlin)⟩
  exact Nat.card_of_isEmpty

private lemma part13_caseA_det {F : Type u} [Field F] {u v : F} (hu : u ≠ 0) (hv : v ≠ 0)
    (a b c d e f : F) :
    (Matrix.of fun i j : Fin 4 ↦
      if i = 0 then ![a, u ^ 2 * v ^ 2 * b, v ^ 2 * b, b] j
      else if i = 1 then ![(u * v)⁻¹ * c, u * v * f, u⁻¹ ^ 3 * v⁻¹ * d, u⁻¹ * v⁻¹ ^ 3 * e] j
      else if i = 2 then ![v⁻¹ * c, v⁻¹ * u ^ 2 * e, v * f, u⁻¹ ^ 2 * v⁻¹ ^ 3 * d] j
      else ![c, d, e, f] j).det =
      -(u⁻¹ ^ 5 * v⁻¹ ^ 4) *
        (Matrix.of fun i j : Fin 4 ↦
          if i = 0 then ![a, c, c, c] j
          else if i = 1 then ![u ^ 2 * v ^ 2 * b, d, u ^ 2 * e, u ^ 2 * v ^ 2 * f] j
          else if i = 2 then ![u ^ 2 * v ^ 2 * b, u ^ 2 * e, u ^ 2 * v ^ 2 * f, d] j
          else ![u ^ 2 * v ^ 2 * b, u ^ 2 * v ^ 2 * f, d, u ^ 2 * e] j).det := by
  rw [det_fin4_expand, det_fin4_expand]
  dsimp; field_simp; ring

private lemma part13_caseA1_det {F : Type u} [Field F] {a : F} (ha : a ≠ 0)
    (y z w₀ w₁ w₂ : F) :
    (Matrix.of fun i j : Fin 4 ↦
      if i = 0 then ![a, y, y, y] j
      else if i = 1 then ![z, w₀, w₁, w₂] j
      else if i = 2 then ![z, w₁, w₂, w₀] j
      else ![z, w₂, w₀, w₁] j).det =
      -a * (Matrix.rowCirculant ![w₀ - z * a⁻¹ * y, w₁ - z * a⁻¹ * y, w₂ - z * a⁻¹ * y]).det := by
  rw [det_fin4_expand, rowCirculant_fin3_det]
  dsimp; field_simp; ring

private lemma part13_caseA2_det {F : Type u} [Field F] (y z w₀ w₁ w₂ : F) :
    (Matrix.of fun i j : Fin 4 ↦
      if i = 0 then ![0, y, y, y] j
      else if i = 1 then ![z, w₀, w₁, w₂] j
      else if i = 2 then ![z, w₁, w₂, w₀] j
      else ![z, w₂, w₀, w₁] j).det =
      3 * y * z * (w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2 - w₀ * w₁ - w₁ * w₂ - w₂ * w₀) := by
  rw [det_fin4_expand]; dsimp; ring

/-- Number of fixed invertible matrices for `part13` and `t` with `A_{0,0} ≠ 0`. -/
noncomputable def fixedMatrixCountPart13NonzeroDiag (F : Type u) [Field F] (t : Fin 4 → Fˣ) : ℕ :=
  Nat.card {A : GL (Fin 4) F //
    A ∈ MulAction.fixedBy (GL (Fin 4) F)
      (MulOpposite.op (monomialElem (permOfPartition part13) t)) ∧ A.val 0 0 ≠ 0}

/-- Number of fixed invertible matrices for `part13` and `t` with `A_{0,0} = 0`. -/
noncomputable def fixedMatrixCountPart13ZeroDiag (F : Type u) [Field F] (t : Fin 4 → Fˣ) : ℕ :=
  Nat.card {A : GL (Fin 4) F //
    A ∈ MulAction.fixedBy (GL (Fin 4) F)
      (MulOpposite.op (monomialElem (permOfPartition part13) t)) ∧ A.val 0 0 = 0}

theorem fixedMatrixCountPart13NonzeroDiag_def (F : Type u) [Field F] (t : Fin 4 → Fˣ) :
    fixedMatrixCountPart13NonzeroDiag F t =
      Nat.card {A : GL (Fin 4) F //
        A ∈ MulAction.fixedBy (GL (Fin 4) F)
          (MulOpposite.op (monomialElem (permOfPartition part13) t)) ∧ A.val 0 0 ≠ 0} := by rfl

theorem fixedMatrixCountPart13ZeroDiag_def (F : Type u) [Field F] (t : Fin 4 → Fˣ) :
    fixedMatrixCountPart13ZeroDiag F t =
      Nat.card {A : GL (Fin 4) F //
        A ∈ MulAction.fixedBy (GL (Fin 4) F)
          (MulOpposite.op (monomialElem (permOfPartition part13) t)) ∧ A.val 0 0 = 0} := by rfl

private noncomputable def part13_caseA_param_equiv {F : Type u} [Field F] {t : Fin 4 → Fˣ}
    (ht0 : t 0 = 1) (ht123 : t 1 * t 2 * t 3 = 1) (Q : F → Prop) :
    {A : GL (Fin 4) F //
      A ∈ MulAction.fixedBy (GL (Fin 4) F)
        (MulOpposite.op (monomialElem (permOfPartition part13) t)) ∧ Q (A.val 0 0)} ≃
      {p : F × F × F × F × F × F //
        let (a, z, y, w₀, w₁, w₂) := p
        Q a ∧
          (Matrix.of fun i j : Fin 4 ↦
            if i = 0 then ![a, y, y, y] j
            else if i = 1 then ![z, w₀, w₁, w₂] j
            else if i = 2 then ![z, w₁, w₂, w₀] j
            else ![z, w₂, w₀, w₁] j).det ≠ 0} := by
  set u : F := (t 1 : F); set v : F := (t 2 : F)
  have hu_def : (t 1 : F) = u := rfl
  have hv_def : (t 2 : F) = v := rfl
  have hu : u ≠ 0 := Units.ne_zero _; have hv : v ≠ 0 := Units.ne_zero _
  have ht0_val : (t 0 : F) = 1 := by simp [ht0]
  have hprod_val : u * v * (t 3 : F) = 1 := by
    simpa [u, v, mul_assoc] using congrArg Units.val ht123
  have ht3_val : (t 3 : F) = (u * v)⁻¹ := eq_inv_of_mul_eq_one_right hprod_val
  have hp := permOfPartition_part13_apply
  have hrec : ∀ {X : Matrix (Fin 4) (Fin 4) F},
      (∀ i j : Fin 4,
        (t i : F) * X i j -
          (t j : F) ^ 2 * X (permOfPartition part13 i) (permOfPartition part13 j) = 0) →
      X = Matrix.of fun i j : Fin 4 ↦
        if i = 0 then ![X 0 0, u ^ 2 * v ^ 2 * X 0 3, v ^ 2 * X 0 3, X 0 3] j
        else if i = 1 then ![(u * v)⁻¹ * X 3 0, u * v * X 3 3,
          u⁻¹ ^ 3 * v⁻¹ * X 3 1, u⁻¹ * v⁻¹ ^ 3 * X 3 2] j
        else if i = 2 then ![v⁻¹ * X 3 0, v⁻¹ * u ^ 2 * X 3 2,
          v * X 3 3, u⁻¹ ^ 2 * v⁻¹ ^ 3 * X 3 1] j
        else ![X 3 0, X 3 1, X 3 2, X 3 3] j := fun {X} hlin ↦ by
    have hx02 : X 0 2 = v ^ 2 * X 0 3 :=
      sub_eq_zero.mp (by simpa only [hp, ht0_val, hv_def, one_mul] using hlin 0 2)
    have hx01 : X 0 1 = u ^ 2 * v ^ 2 * X 0 3 := by
      have h := sub_eq_zero.mp (by simpa only [hp, ht0_val, hu_def, one_mul] using hlin 0 1)
      rw [h, hx02]; ring
    have hx20 : X 2 0 = v⁻¹ * X 3 0 := by
      have h := sub_eq_zero.mp
        (by simpa only [hp, ht0_val, hv_def, one_pow, one_mul] using hlin 2 0)
      calc X 2 0 = v⁻¹ * (v * X 2 0) := by field_simp
        _ = v⁻¹ * X 3 0 := by rw [h]
    have hx10 : X 1 0 = (u * v)⁻¹ * X 3 0 := by
      have h := sub_eq_zero.mp
        (by simpa only [hp, ht0_val, hu_def, one_pow, one_mul] using hlin 1 0)
      calc X 1 0 = u⁻¹ * (u * X 1 0) := by field_simp
        _ = (u * v)⁻¹ * X 3 0 := by rw [h, hx20]; field_simp
    have hx22 : X 2 2 = v * X 3 3 := by
      have h := sub_eq_zero.mp (by simpa only [hp, hv_def] using hlin 2 2)
      calc X 2 2 = v⁻¹ * (v * X 2 2) := by field_simp
        _ = v * X 3 3 := by rw [h]; field_simp
    have hx11 : X 1 1 = u * v * X 3 3 := by
      have h := sub_eq_zero.mp (by simpa only [hp, hu_def] using hlin 1 1)
      calc X 1 1 = u⁻¹ * (u * X 1 1) := by field_simp
        _ = u * v * X 3 3 := by rw [h, hx22]; field_simp
    have hx21 : X 2 1 = v⁻¹ * u ^ 2 * X 3 2 := by
      have h := sub_eq_zero.mp (by simpa only [hp, hu_def, hv_def] using hlin 2 1)
      calc X 2 1 = v⁻¹ * (v * X 2 1) := by field_simp
        _ = v⁻¹ * u ^ 2 * X 3 2 := by rw [h]; ring
    have hx13 : X 1 3 = u⁻¹ * v⁻¹ ^ 3 * X 3 2 := by
      have h := sub_eq_zero.mp (by simpa only [hp, hu_def, ht3_val] using hlin 1 3)
      calc X 1 3 = u⁻¹ * (u * X 1 3) := by field_simp
        _ = u⁻¹ * v⁻¹ ^ 3 * X 3 2 := by rw [h, hx21]; field_simp
    have hx23 : X 2 3 = u⁻¹ ^ 2 * v⁻¹ ^ 3 * X 3 1 := by
      have h := sub_eq_zero.mp (by simpa only [hp, hv_def, ht3_val] using hlin 2 3)
      calc X 2 3 = v⁻¹ * (v * X 2 3) := by field_simp
        _ = u⁻¹ ^ 2 * v⁻¹ ^ 3 * X 3 1 := by rw [h]; field_simp
    have hx12 : X 1 2 = u⁻¹ ^ 3 * v⁻¹ * X 3 1 := by
      have h := sub_eq_zero.mp (by simpa only [hp, hu_def, hv_def] using hlin 1 2)
      calc X 1 2 = u⁻¹ * (u * X 1 2) := by field_simp
        _ = u⁻¹ ^ 3 * v⁻¹ * X 3 1 := by rw [h, hx23]; field_simp
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hx01, hx02, hx10, hx20, hx11, hx22, hx21, hx13, hx23, hx12]
  have hgl : ∀ (A : GL (Fin 4) F),
      A ∈ MulAction.fixedBy (GL (Fin 4) F)
        (MulOpposite.op (monomialElem (permOfPartition part13) t)) →
      ∀ i j : Fin 4, (t i : F) * A.val i j -
        (t j : F) ^ 2 * A.val (permOfPartition part13 i) (permOfPartition part13 j) = 0 :=
    fun A hA i j ↦ by
      rw [((mem_fixedBy_monomialElem_iff (permOfPartition part13) t A).mp hA) i j,
        mul_comm, sub_self]
  exact
    { toFun := fun ⟨A, hA, hQ⟩ ↦
        ⟨(A.val 0 0, u ^ 2 * v ^ 2 * A.val 0 3, A.val 3 0,
            A.val 3 1, u ^ 2 * A.val 3 2, u ^ 2 * v ^ 2 * A.val 3 3),
          ⟨hQ, by
            have hdet : A.val.det ≠ 0 :=
              isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A.val).mp A.isUnit)
            rw [hrec (hgl A hA), part13_caseA_det hu hv] at hdet
            exact right_ne_zero_of_mul hdet⟩⟩
      invFun := fun ⟨(a, z, y, w₀, w₁, w₂), hQ, hdet⟩ ↦
        let X : Matrix (Fin 4) (Fin 4) F := Matrix.of fun i j : Fin 4 ↦
          if i = 0 then ![a, z, u⁻¹ ^ 2 * z, u⁻¹ ^ 2 * v⁻¹ ^ 2 * z] j
          else if i = 1 then ![(u * v)⁻¹ * y, u⁻¹ * v⁻¹ * w₂,
            u⁻¹ ^ 3 * v⁻¹ * w₀, u⁻¹ ^ 3 * v⁻¹ ^ 3 * w₁] j
          else if i = 2 then ![v⁻¹ * y, v⁻¹ * w₁,
            u⁻¹ ^ 2 * v⁻¹ * w₂, u⁻¹ ^ 2 * v⁻¹ ^ 3 * w₀] j
          else ![y, w₀, u⁻¹ ^ 2 * w₁, u⁻¹ ^ 2 * v⁻¹ ^ 2 * w₂] j
        have hX_det : X.det ≠ 0 := by
          have hX_eq : X = Matrix.of fun i j : Fin 4 ↦
              if i = 0 then ![a, u ^ 2 * v ^ 2 * (u⁻¹ ^ 2 * v⁻¹ ^ 2 * z),
                v ^ 2 * (u⁻¹ ^ 2 * v⁻¹ ^ 2 * z), u⁻¹ ^ 2 * v⁻¹ ^ 2 * z] j
              else if i = 1 then ![(u * v)⁻¹ * y, u * v * (u⁻¹ ^ 2 * v⁻¹ ^ 2 * w₂),
                u⁻¹ ^ 3 * v⁻¹ * w₀, u⁻¹ * v⁻¹ ^ 3 * (u⁻¹ ^ 2 * w₁)] j
              else if i = 2 then ![v⁻¹ * y, v⁻¹ * u ^ 2 * (u⁻¹ ^ 2 * w₁),
                v * (u⁻¹ ^ 2 * v⁻¹ ^ 2 * w₂), u⁻¹ ^ 2 * v⁻¹ ^ 3 * w₀] j
              else ![y, w₀, u⁻¹ ^ 2 * w₁, u⁻¹ ^ 2 * v⁻¹ ^ 2 * w₂] j := by
            ext i j; fin_cases i <;> fin_cases j <;> dsimp [X] <;> field_simp
          rw [hX_eq, part13_caseA_det hu hv]
          have hm :
              (Matrix.of fun i j : Fin 4 ↦
                if i = 0 then ![a, y, y, y] j
                else if i = 1 then ![u ^ 2 * v ^ 2 * (u⁻¹ ^ 2 * v⁻¹ ^ 2 * z), w₀,
                  u ^ 2 * (u⁻¹ ^ 2 * w₁), u ^ 2 * v ^ 2 * (u⁻¹ ^ 2 * v⁻¹ ^ 2 * w₂)] j
                else if i = 2 then ![u ^ 2 * v ^ 2 * (u⁻¹ ^ 2 * v⁻¹ ^ 2 * z),
                  u ^ 2 * (u⁻¹ ^ 2 * w₁), u ^ 2 * v ^ 2 * (u⁻¹ ^ 2 * v⁻¹ ^ 2 * w₂), w₀] j
                else ![u ^ 2 * v ^ 2 * (u⁻¹ ^ 2 * v⁻¹ ^ 2 * z),
                  u ^ 2 * v ^ 2 * (u⁻¹ ^ 2 * v⁻¹ ^ 2 * w₂), w₀, u ^ 2 * (u⁻¹ ^ 2 * w₁)] j) =
              Matrix.of fun i j : Fin 4 ↦
                if i = 0 then ![a, y, y, y] j
                else if i = 1 then ![z, w₀, w₁, w₂] j
                else if i = 2 then ![z, w₁, w₂, w₀] j
                else ![z, w₂, w₀, w₁] j := by
            ext i j; fin_cases i <;> fin_cases j <;> dsimp <;> field_simp
          rw [hm]
          exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero
            (pow_ne_zero 5 (inv_ne_zero hu)) (pow_ne_zero 4 (inv_ne_zero hv)))) hdet
        ⟨Matrix.nonsingInvUnit X (isUnit_iff_ne_zero.mpr hX_det),
          ⟨(mem_fixedBy_monomialElem_iff (permOfPartition part13) t _).mpr fun i j ↦ by
              change (t i : F) * X i j =
                X (permOfPartition part13 i) (permOfPartition part13 j) * (t j : F) ^ 2
              rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with
                  rfl | rfl | rfl | rfl <;>
                rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with
                    rfl | rfl | rfl | rfl <;>
                (simp only [hp, ht0_val, hu_def, hv_def, ht3_val]; dsimp [X]; field_simp),
            hQ⟩⟩
      left_inv := fun ⟨A, hA, _⟩ ↦ by
        refine Subtype.ext (Units.ext ?_)
        change (Matrix.of fun i j : Fin 4 ↦ _) = A.val
        rw [hrec (hgl A hA)]
        ext i j; fin_cases i <;> fin_cases j <;> dsimp <;> field_simp
      right_inv := fun ⟨(_, _, _, _, _, _), _, _⟩ ↦ by
        refine Subtype.ext ?_
        ext <;> simp only [nonsingInvUnit_apply] <;> dsimp <;> field_simp }

/-- Exact count of fixed invertible matrices for `part13` with `A_{0,0} ≠ 0` when
`t_0 = 1` and `t_1 t_2 t_3 = 1`. -/
theorem fixedMatrixCountPart13NonzeroDiag_eq (F : Type u) [Field F] [Fintype F]
    {t : Fin 4 → Fˣ} (ht0 : t 0 = 1) (ht123 : t 1 * t 2 * t 3 = 1) :
    fixedMatrixCountPart13NonzeroDiag F t =
      let q := Fintype.card F
      if ringChar F = 3 then q ^ 4 * (q - 1) ^ 2
      else if 3 ∣ q - 1 then q ^ 2 * (q - 1) ^ 4
      else q ^ 2 * (q - 1) ^ 3 * (q + 1) := by
  classical
  dsimp only; set q := Fintype.card F
  rw [fixedMatrixCountPart13NonzeroDiag_def,
    Nat.card_congr (part13_caseA_param_equiv ht0 ht123 (· ≠ 0))]
  let e :
      {p : F × F × F × F × F × F //
        let (a, z, y, w₀, w₁, w₂) := p
        a ≠ 0 ∧
          (Matrix.of fun i j : Fin 4 ↦
            if i = 0 then ![a, y, y, y] j
            else if i = 1 then ![z, w₀, w₁, w₂] j
            else if i = 2 then ![z, w₁, w₂, w₀] j
            else ![z, w₂, w₀, w₁] j).det ≠ 0} ≃
      Fˣ × F × F × {c : Fin 3 → F // (Matrix.rowCirculant c).det ≠ 0} :=
    { toFun := fun ⟨(a, z, y, w₀, w₁, w₂), ha, hdet⟩ ↦
        (Units.mk0 a ha, z, y,
          ⟨![w₀ - z * a⁻¹ * y, w₁ - z * a⁻¹ * y, w₂ - z * a⁻¹ * y], by
            rw [part13_caseA1_det ha] at hdet; exact right_ne_zero_of_mul hdet⟩)
      invFun := fun ⟨a, z, y, ⟨c, hc⟩⟩ ↦
        ⟨((a : F), z, y, c 0 + z * (a : F)⁻¹ * y, c 1 + z * (a : F)⁻¹ * y,
            c 2 + z * (a : F)⁻¹ * y),
          ⟨Units.ne_zero a, by
            rw [part13_caseA1_det (Units.ne_zero a)]
            have hc_eq :
                (![c 0 + z * (a : F)⁻¹ * y - z * (a : F)⁻¹ * y,
                  c 1 + z * (a : F)⁻¹ * y - z * (a : F)⁻¹ * y,
                  c 2 + z * (a : F)⁻¹ * y - z * (a : F)⁻¹ * y] : Fin 3 → F) = c := by
              ext i; fin_cases i <;> simp
            rw [hc_eq]; exact mul_ne_zero (neg_ne_zero.mpr (Units.ne_zero a)) hc⟩⟩
      left_inv := fun ⟨(_, _, _, _, _, _), _, _⟩ ↦ by
        refine Subtype.ext ?_; ext <;> simp [Units.mk0]
      right_inv := fun ⟨_, _, _, ⟨_, _⟩⟩ ↦ by
        refine Prod.ext (Units.ext rfl) (Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_)))
        ext i; fin_cases i <;> simp }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_prod,
    natCard_unit_eq_sub_one, Nat.card_eq_fintype_card, natCard_rowCirculant_fin3_det_ne_zero]
  dsimp only [q]
  by_cases hchar : ringChar F = 3
  · simp only [hchar, ↓reduceIte]; ring
  · simp only [hchar, ↓reduceIte]
    by_cases hdvd : 3 ∣ Fintype.card F - 1 <;> (simp only [hdvd, ↓reduceIte]; ring)

/-- Repaired exact count of fixed invertible matrices for `part13` with `A_{0,0} = 0` when
`t_0 = 1` and `t_1 t_2 t_3 = 1`: `0` if `ringChar F = 3`, `q (q - 1)^4` if `3 ∣ (q - 1)`, and
`q (q - 1)^3 (q + 1)` otherwise. -/
theorem fixedMatrixCountPart13ZeroDiag_eq (F : Type u) [Field F] [Fintype F]
    {t : Fin 4 → Fˣ} (ht0 : t 0 = 1) (ht123 : t 1 * t 2 * t 3 = 1) :
    fixedMatrixCountPart13ZeroDiag F t =
      let q := Fintype.card F
      if ringChar F = 3 then 0
      else if 3 ∣ q - 1 then q * (q - 1) ^ 4 else q * (q - 1) ^ 3 * (q + 1) := by
  classical
  dsimp only; set q := Fintype.card F
  rw [fixedMatrixCountPart13ZeroDiag_def,
    Nat.card_congr (part13_caseA_param_equiv ht0 ht123 (· = 0))]
  by_cases hchar : ringChar F = 3
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hchar).elim]
    have h3 : (3 : F) = 0 := three_eq_zero_of_char_eq_three hchar
    have hemp : IsEmpty
        {p : F × F × F × F × F × F //
          let (a, z, y, w₀, w₁, w₂) := p
          a = 0 ∧
            (Matrix.of fun i j : Fin 4 ↦
              if i = 0 then ![a, y, y, y] j
              else if i = 1 then ![z, w₀, w₁, w₂] j
              else if i = 2 then ![z, w₁, w₂, w₀] j
              else ![z, w₂, w₀, w₁] j).det ≠ 0} :=
      ⟨fun ⟨(a, z, y, w₀, w₁, w₂), ha, hdet⟩ ↦ by
        subst ha; rw [part13_caseA2_det, h3, zero_mul, zero_mul, zero_mul] at hdet
        exact hdet rfl⟩
    exact Nat.card_of_isEmpty
  · rw [ite_eq_right_iff.mpr fun h ↦ (hchar h).elim]
    have h3 : (3 : F) ≠ 0 := three_ne_zero_of_char_ne_three hchar
    let e :
        {p : F × F × F × F × F × F //
          let (a, z, y, w₀, w₁, w₂) := p
          a = 0 ∧
            (Matrix.of fun i j : Fin 4 ↦
              if i = 0 then ![a, y, y, y] j
              else if i = 1 then ![z, w₀, w₁, w₂] j
              else if i = 2 then ![z, w₁, w₂, w₀] j
              else ![z, w₂, w₀, w₁] j).det ≠ 0} ≃
        Fˣ × Fˣ × F ×
          {c : Fin 3 → F // c 0 + c 1 + c 2 = -1 ∧ (Matrix.rowCirculant c).det ≠ 0} :=
      { toFun := fun ⟨(a, z, y, w₀, w₁, w₂), ha, hdet⟩ ↦
          have hdet' : 3 * y * z *
              (w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2 - w₀ * w₁ - w₁ * w₂ - w₂ * w₀) ≠ 0 := by
            subst ha; rwa [part13_caseA2_det] at hdet
          let b' : F := 3⁻¹ * (1 + w₀ + w₁ + w₂)
          (Units.mk0 z (right_ne_zero_of_mul (left_ne_zero_of_mul hdet')),
            Units.mk0 y (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hdet'))),
            b',
            ⟨![w₀ - b', w₁ - b', w₂ - b'],
              ⟨by dsimp [b']; field_simp; ring,
                (rowCirculant_fin3_det_ne_zero_iff _).mpr ⟨by
                  dsimp [b']
                  have hs : w₀ - 3⁻¹ * (1 + w₀ + w₁ + w₂) +
                      (w₁ - 3⁻¹ * (1 + w₀ + w₁ + w₂)) +
                      (w₂ - 3⁻¹ * (1 + w₀ + w₁ + w₂)) = -1 := by field_simp; ring
                  rw [hs]; exact neg_ne_zero.mpr one_ne_zero, by
                  dsimp
                  have hq :
                      (w₀ - b') ^ 2 + (w₁ - b') ^ 2 + (w₂ - b') ^ 2 -
                        (w₀ - b') * (w₁ - b') - (w₁ - b') * (w₂ - b') -
                        (w₂ - b') * (w₀ - b') =
                        w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2 - w₀ * w₁ - w₁ * w₂ - w₂ * w₀ := by ring
                  rw [hq]; exact right_ne_zero_of_mul hdet'⟩⟩⟩)
        invFun := fun ⟨z, y, b', ⟨c, hc_sum, hc_det⟩⟩ ↦
          ⟨(0, (z : F), (y : F), c 0 + b', c 1 + b', c 2 + b'),
            ⟨rfl, by
              rw [part13_caseA2_det]
              have hq :
                  (c 0 + b') ^ 2 + (c 1 + b') ^ 2 + (c 2 + b') ^ 2 -
                    (c 0 + b') * (c 1 + b') - (c 1 + b') * (c 2 + b') -
                    (c 2 + b') * (c 0 + b') =
                    c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 - c 0 * c 1 - c 1 * c 2 - c 2 * c 0 := by ring
              rw [hq]
              exact mul_ne_zero (mul_ne_zero (mul_ne_zero h3 (Units.ne_zero y)) (Units.ne_zero z))
                ((rowCirculant_fin3_det_ne_zero_iff c).mp hc_det).2⟩⟩
        left_inv := fun ⟨(a, _, _, _, _, _), ha, _⟩ ↦ by
          subst ha; refine Subtype.ext ?_; ext <;> simp [Units.mk0]
        right_inv := fun ⟨_, _, b', ⟨c, hc_sum, _⟩⟩ ↦ by
          have hb' : 3⁻¹ * (1 + (c 0 + b') + (c 1 + b') + (c 2 + b')) = b' := by
            have h1 : 1 + (c 0 + b') + (c 1 + b') + (c 2 + b') =
                1 + (c 0 + c 1 + c 2) + 3 * b' := by ring
            rw [h1, hc_sum]; field_simp; ring
          refine Prod.ext (Units.ext rfl) (Prod.ext (Units.ext rfl)
            (Prod.ext hb' (Subtype.ext ?_)))
          ext i; fin_cases i <;> (dsimp; simp [hb']) }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_prod,
      natCard_unit_eq_sub_one, Nat.card_eq_fintype_card,
      natCard_rowCirculant_fin3_sum_fixed_det_ne_zero F hchar (-1) (neg_ne_zero.mpr one_ne_zero)]
    dsimp only [q]
    by_cases hdvd : 3 ∣ Fintype.card F - 1 <;> (simp only [hdvd, ↓reduceIte]; ring)

/-- Splitting `fixedMatrixCount F part13 t` into `A_{0,0} ≠ 0` and `A_{0,0} = 0`. -/
theorem fixedMatrixCount_part13_eq_add (F : Type u) [Field F] [Finite F] (t : Fin 4 → Fˣ) :
    fixedMatrixCount F part13 t =
      fixedMatrixCountPart13NonzeroDiag F t + fixedMatrixCountPart13ZeroDiag F t := by
  classical
  rw [fixedMatrixCount_def, fixedMatrixCountPart13NonzeroDiag_def,
    fixedMatrixCountPart13ZeroDiag_def]
  let e :
      {A : GL (Fin 4) F //
        A ∈ MulAction.fixedBy (GL (Fin 4) F)
          (MulOpposite.op (monomialElem (permOfPartition part13) t))} ≃
      {A : GL (Fin 4) F //
        A ∈ MulAction.fixedBy (GL (Fin 4) F)
          (MulOpposite.op (monomialElem (permOfPartition part13) t)) ∧ A.val 0 0 ≠ 0} ⊕
      {A : GL (Fin 4) F //
        A ∈ MulAction.fixedBy (GL (Fin 4) F)
          (MulOpposite.op (monomialElem (permOfPartition part13) t)) ∧ A.val 0 0 = 0} :=
    { toFun := fun ⟨A, hA⟩ ↦
        if h0 : A.val 0 0 = 0 then Sum.inr ⟨A, hA, h0⟩ else Sum.inl ⟨A, hA, h0⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨A, hA, _⟩ => ⟨A, hA⟩
        | Sum.inr ⟨A, hA, _⟩ => ⟨A, hA⟩
      left_inv := fun ⟨A, _⟩ ↦ by by_cases h0 : A.val 0 0 = 0 <;> simp [h0]
      right_inv := fun s ↦ by
        rcases s with ⟨_, _, hne⟩ | ⟨_, _, h0⟩
        · simp [hne]
        · simp [h0] }
  rw [Nat.card_congr e, Nat.card_sum]

/-- Repaired exact fixed-matrix count `b({1, 3}, t)` when `t_0 = 1` and `t_1 t_2 t_3 = 1`:
`q^4 (q - 1)^2` if `ringChar F = 3`, `q (q + 1) (q - 1)^4` if `3 ∣ (q - 1)`, and
`q (q - 1)^3 (q + 1)^2` otherwise. -/
theorem fixedMatrixCount_part13_of_eq_one (F : Type u) [Field F] [Fintype F]
    {t : Fin 4 → Fˣ} (ht0 : t 0 = 1) (ht123 : t 1 * t 2 * t 3 = 1) :
    fixedMatrixCount F part13 t =
      let q := Fintype.card F
      if ringChar F = 3 then q ^ 4 * (q - 1) ^ 2
      else if 3 ∣ q - 1 then q * (q + 1) * (q - 1) ^ 4
      else q * (q - 1) ^ 3 * (q + 1) ^ 2 := by
  dsimp only
  rw [fixedMatrixCount_part13_eq_add, fixedMatrixCountPart13NonzeroDiag_eq F ht0 ht123,
    fixedMatrixCountPart13ZeroDiag_eq F ht0 ht123]
  by_cases hchar : ringChar F = 3
  · simp only [hchar, ↓reduceIte, add_zero]
  · simp only [hchar, ↓reduceIte]
    by_cases hdvd : 3 ∣ Fintype.card F - 1 <;> (simp only [hdvd, ↓reduceIte]; ring)


/-- Full support characterization for `b({1, 3}, t)` over a finite field `F`: nonzero iff
`t 0 = 1` and `t 1 * t 2 * t 3 = 1`. -/
theorem fixedMatrixCount_part13_ne_zero_iff (F : Type u) [Field F] [Finite F]
    (t : Fin 4 → Fˣ) :
    fixedMatrixCount F part13 t ≠ 0 ↔ t 0 = 1 ∧ t 1 * t 2 * t 3 = 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  refine ⟨fun hne ↦ by_contra fun hn ↦ hne (fixedMatrixCount_part13_eq_zero_of_not F hn), ?_⟩
  rintro ⟨h0, h123⟩
  rw [fixedMatrixCount_part13_of_eq_one F h0 h123]; dsimp only; split_ifs
  · exact Nat.ne_of_gt (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
  · exact Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos (by omega)))
  · exact Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
      (Nat.pow_pos (by omega)))

/-- Repaired partition contribution `B({1, 3})` over a finite field `F`. -/
theorem partitionContribution_part13 (F : Type u) [Field F] [Fintype F] :
    partitionContribution F part13 =
      let q : ℚ := Fintype.card F
      if ringChar F = 3 then q ^ 4 * (q - 1) ^ 4 / 3
      else if 3 ∣ Fintype.card F - 1 then q * (q + 1) * (q - 1) ^ 6 / 3
      else q * (q - 1) ^ 5 * (q + 1) ^ 2 / 3 := by
  classical
  dsimp only; set q : ℚ := (Fintype.card F : ℚ)
  rw [partitionContribution_eq_sum, partitionDenom_part13]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  let S : Finset (Fin 4 → Fˣ) := Finset.univ.filter fun t ↦ t 0 = 1 ∧ t 1 * t 2 * t 3 = 1
  have hcardS : S.card = (Fintype.card F - 1) ^ 2 := by
    have eS : {t : Fin 4 → Fˣ // t ∈ S} ≃ Fˣ × Fˣ :=
      { toFun := fun ⟨t, _⟩ ↦ (t 1, t 2)
        invFun := fun ⟨u, v⟩ ↦ ⟨![1, u, v, (u * v)⁻¹],
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
        left_inv := fun ⟨t, ht⟩ ↦ by
          obtain ⟨h0, h123⟩ := (Finset.mem_filter.mp ht).2
          have h3 : t 3 = (t 1 * t 2)⁻¹ := eq_inv_of_mul_eq_one_right h123
          ext i; fin_cases i <;> simp [h0, h3]
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have h := Nat.card_congr eS
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_prod,
      natCard_unit_eq_sub_one, ← sq] at h; exact h
  have hsum : (∑ t : Fin 4 → Fˣ, (fixedMatrixCount F part13 t : ℚ)) =
      ∑ t ∈ S, (fixedMatrixCount F part13 t : ℚ) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun t _ hnot ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    rw [fixedMatrixCount_part13_eq_zero_of_not F hnot, Nat.cast_zero]
  rw [hsum]
  by_cases hchar : ringChar F = 3
  · simp only [hchar, ↓reduceIte]
    have hS : (∑ t ∈ S, (fixedMatrixCount F part13 t : ℚ)) =
        (S.card : ℚ) * (q ^ 4 * (q - 1) ^ 2) := by
      have hcongr : ∀ t ∈ S, (fixedMatrixCount F part13 t : ℚ) = q ^ 4 * (q - 1) ^ 2 :=
        fun t ht ↦ by
          obtain ⟨h0, h123⟩ := (Finset.mem_filter.mp ht).2
          rw [fixedMatrixCount_part13_of_eq_one F h0 h123]
          dsimp only
          simp only [hchar, ↓reduceIte, Nat.cast_mul, Nat.cast_pow,
            Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]; rfl
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hS, hcardS, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
    dsimp only [q]; ring
  · simp only [hchar, ↓reduceIte]
    by_cases hdvd : 3 ∣ Fintype.card F - 1
    · simp only [hdvd, ↓reduceIte]
      have hS : (∑ t ∈ S, (fixedMatrixCount F part13 t : ℚ)) =
          (S.card : ℚ) * (q * (q + 1) * (q - 1) ^ 4) := by
        have hcongr : ∀ t ∈ S, (fixedMatrixCount F part13 t : ℚ) =
            q * (q + 1) * (q - 1) ^ 4 := fun t ht ↦ by
          obtain ⟨h0, h123⟩ := (Finset.mem_filter.mp ht).2
          rw [fixedMatrixCount_part13_of_eq_one F h0 h123]
          dsimp only
          simp only [hchar, hdvd, ↓reduceIte, Nat.cast_mul, Nat.cast_pow,
            Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_add, Nat.cast_one]; rfl
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      rw [hS, hcardS, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
      dsimp only [q]; ring
    · simp only [hdvd, ↓reduceIte]
      have hS : (∑ t ∈ S, (fixedMatrixCount F part13 t : ℚ)) =
          (S.card : ℚ) * (q * (q - 1) ^ 3 * (q + 1) ^ 2) := by
        have hcongr : ∀ t ∈ S, (fixedMatrixCount F part13 t : ℚ) =
            q * (q - 1) ^ 3 * (q + 1) ^ 2 := fun t ht ↦ by
          obtain ⟨h0, h123⟩ := (Finset.mem_filter.mp ht).2
          rw [fixedMatrixCount_part13_of_eq_one F h0 h123]
          dsimp only
          simp only [hchar, hdvd, ↓reduceIte, Nat.cast_mul, Nat.cast_pow,
            Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_add, Nat.cast_one]; rfl
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      rw [hS, hcardS, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
      dsimp only [q]; ring

/-- Repaired normalized contribution `B({1, 3}) / (q - 1)^4` equal to `dimFourTermB2 q` when
`ringChar F = 3` and `dimFourTermB2' q` otherwise. -/
theorem partitionContribution_part13_div (F : Type u) [Field F] [Fintype F] :
    partitionContribution F part13 / (((Fintype.card F : ℚ) - 1) ^ 4) =
      if ringChar F = 3 then dimFourTermB2 (Fintype.card F)
      else dimFourTermB2' (Fintype.card F) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1 : ((Fintype.card F : ℚ) - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ (Fintype.card F : ℚ) := by exact_mod_cast hq
    linarith
  rw [partitionContribution_part13, dimFourTermB2_def, dimFourTermB2'_def]
  by_cases hchar : ringChar F = 3
  · simp only [hchar, ↓reduceIte]; field_simp
  · simp only [hchar, ↓reduceIte]
    by_cases hdvd : 3 ∣ Fintype.card F - 1
    · rw [factorIndicator_of_dvd hdvd]; simp only [hdvd, ↓reduceIte]; field_simp; ring
    · rw [factorIndicator_of_not_dvd hdvd]; simp only [hdvd, ↓reduceIte]; field_simp; ring

/-- Concrete witness on `GaloisField 2 2`: for `part13` and `t = 1`, `b({1, 3}, 1) = 1620 ≠ 1539`
and `B({1, 3}) / 3^4 = 60 ≠ 57`. -/
theorem fixedMatrixCount_part13_one_galoisField_2_2 :
    fixedMatrixCount (GaloisField 2 2) part13 1 = 1620 ∧
      1620 ≠ (4 - 1) ^ 4 * (4 ^ 2 + 4 - 1) ∧
      partitionContribution (GaloisField 2 2) part13 /
        (((Nat.card (GaloisField 2 2) : ℚ) - 1) ^ 4) = 60 ∧
      (60 : ℚ) ≠ ((4 : ℚ) - 1) ^ 2 * ((4 : ℚ) ^ 2 + 4 - 1) / 3 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, galoisField_two_two_natCard]
  have h1 : fixedMatrixCount (GaloisField 2 2) part13 1 = 1620 := by
    rw [fixedMatrixCount_part13_of_eq_one (GaloisField 2 2) (t := 1) rfl (by simp),
      galoisField_two_two_char, hcard]
    norm_num
  have h2 : partitionContribution (GaloisField 2 2) part13 /
      (((Nat.card (GaloisField 2 2) : ℚ) - 1) ^ 4) = 60 := by
    rw [Nat.card_eq_fintype_card, partitionContribution_part13_div,
      galoisField_two_two_char, hcard, ite_eq_right_iff.mpr (by decide), dimFourTermB2'_def]
    have hdvd : 3 ∣ 4 - 1 := by decide
    rw [factorIndicator_of_dvd hdvd]; norm_num
  exact ⟨h1, by norm_num, h2, by norm_num⟩

/-- Concrete witness on `ZMod 7`: for `part13` and `t = 1`, `b({1, 3}, 1) = 72576 ≠ 71280`
and `B({1, 3}) / 6^4 = 672 ≠ 660`. -/
theorem fixedMatrixCount_part13_one_zmod7 :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    fixedMatrixCount (ZMod 7) part13 1 = 72576 ∧
      72576 ≠ (7 - 1) ^ 4 * (7 ^ 2 + 7 - 1) ∧
      partitionContribution (ZMod 7) part13 /
        (((Fintype.card (ZMod 7) : ℚ) - 1) ^ 4) = 672 ∧
      (672 : ℚ) ≠ ((7 : ℚ) - 1) ^ 2 * ((7 : ℚ) ^ 2 + 7 - 1) / 3 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hchar : ringChar (ZMod 7) = 7 := ringChar.eq (ZMod 7) 7
  have hcard : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  have h1 : fixedMatrixCount (ZMod 7) part13 1 = 72576 := by
    rw [fixedMatrixCount_part13_of_eq_one (ZMod 7) (t := 1) rfl (by simp), hchar, hcard]
    norm_num
  have h2 : partitionContribution (ZMod 7) part13 /
      (((Fintype.card (ZMod 7) : ℚ) - 1) ^ 4) = 672 := by
    rw [partitionContribution_part13_div, hchar, hcard,
      ite_eq_right_iff.mpr (by decide), dimFourTermB2'_def]
    have hdvd : 3 ∣ 7 - 1 := by decide
    rw [factorIndicator_of_dvd hdvd]; norm_num
  exact ⟨h1, by norm_num, h2, by norm_num⟩

end

end Papers.arxiv_2310_12368
