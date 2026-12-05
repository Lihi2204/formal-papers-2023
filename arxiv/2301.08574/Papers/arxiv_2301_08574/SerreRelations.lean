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

public import Papers.arxiv_2301_08574.Presentation

import Mathlib.Tactic

/-!
# Defining Relations on `U_q(gl_{M|N})` and Equivalence of Serre Presentations

This module projects the defining relations `(\ref{glra})`–`(\ref{glsre})` onto `UqGlMN ħ M N`
and proves the equivalences `(\ref{glsra})`–`(\ref{glsrcp})` ↔ `(\ref{imjgo})`–`(\ref{esep})` from
Section 3 of A. V. Razumov, *"On Poincaré-Birkhoff-Witt basis of quantum general linear
superalgebra"* (`arXiv:2301.08574v1`).

## Main declarations

- `kGen_zero`, `kGen_add`, `kGen_mul_eGen`, `eGen_mul_kGen`, `kGen_mul_fGen`, `fGen_mul_kGen`:
  Cartan multiplication and conjugation relations `(\ref{glra})`–`(\ref{glrb})`.
- `qSupercomm_eGen_fGen`, `eGen_fGen_comm_of_ne`: mixed generator relations `(\ref{glrc})`.
- `serre_orth_eGen`, `serre_orth_fGen`, `serre_cubic_eGen_left`, `serre_cubic_eGen_right`,
  `serre_cubic_fGen_left`, `serre_cubic_fGen_right`, `serre_quartic_eGen`, `serre_quartic_fGen`:
  the `q`-supercommutator Serre relations `(\ref{glsra})`–`(\ref{glsre})`.
- `serre_orth_e_iff`, `serre_orth_f_iff`, `serre_cubic_e_left_iff`, `serre_cubic_f_left_iff`,
  `serre_cubic_e_right_iff`, `serre_cubic_f_right_iff`: equivalences
  `(\ref{glsra})`–`(\ref{glsrcp})` ↔ `(\ref{imjgo})`–`(\ref{esep})` in any `ℂ`-algebra `A`,
  plus corollaries on `UqGlMN ħ M N`.

## Source correspondence

- `arXiv.tex`, Section 3 (`\label{s:3}`, lines 192–231).

## Formalization Notes

- None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2301_08574

private lemma mkAlgHom_rel_eq {ħ : ℂ} {M N : ℕ} {a b : FreeAlgebra ℂ (UqGen M N)}
    (hab : UqRel ħ M N a b) :
    RingQuot.mkAlgHom ℂ (UqRel ħ M N) a = RingQuot.mkAlgHom ℂ (UqRel ħ M N) b :=
  RingQuot.mkAlgHom_rel ℂ hab

/-! ### Defining relations `(\ref{glra})`–`(\ref{glsre})` in `UqGlMN` -/

theorem kGen_zero (ħ : ℂ) (M N : ℕ) : kGen ħ (0 : Cartan M N) = 1 := by
  simpa only [kGen_def, map_one] using mkAlgHom_rel_eq (UqRel.cartan_zero (ħ := ħ) (M := M)
    (N := N))

theorem kGen_add (ħ : ℂ) {M N : ℕ} (X₁ X₂ : Cartan M N) :
    kGen ħ X₁ * kGen ħ X₂ = kGen ħ (X₁ + X₂) := by
  simpa only [kGen_def, map_mul] using mkAlgHom_rel_eq (UqRel.cartan_add (ħ := ħ) X₁ X₂)

@[simp] theorem kGen_mul_kGen_neg (ħ : ℂ) {M N : ℕ} (X : Cartan M N) :
    kGen ħ X * kGen ħ (-X) = 1 := by
  rw [kGen_add, add_neg_cancel, kGen_zero]

@[simp] theorem kGen_neg_mul_kGen (ħ : ℂ) {M N : ℕ} (X : Cartan M N) :
    kGen ħ (-X) * kGen ħ X = 1 := by
  rw [kGen_add, neg_add_cancel, kGen_zero]

theorem kGen_eGen_kGen_neg (ħ : ℂ) {M N : ℕ} (X : Cartan M N) (i : Fin (M + N - 1)) :
    kGen ħ X * eGen ħ i * kGen ħ (-X) = qPow ħ (simpleRoot M N i X) • eGen ħ i := by
  simpa only [kGen_def, eGen_def, map_mul, AlgHom.map_smul_of_tower] using
    mkAlgHom_rel_eq (UqRel.cartan_e (ħ := ħ) X i)

theorem kGen_mul_eGen (ħ : ℂ) {M N : ℕ} (X : Cartan M N) (i : Fin (M + N - 1)) :
    kGen ħ X * eGen ħ i = qPow ħ (simpleRoot M N i X) • (eGen ħ i * kGen ħ X) := by
  calc kGen ħ X * eGen ħ i = (kGen ħ X * eGen ħ i * kGen ħ (-X)) * kGen ħ X := by
        rw [mul_assoc, mul_assoc, kGen_neg_mul_kGen, mul_one]
    _ = qPow ħ (simpleRoot M N i X) • (eGen ħ i * kGen ħ X) := by
        rw [kGen_eGen_kGen_neg, smul_mul_assoc]

theorem eGen_mul_kGen (ħ : ℂ) {M N : ℕ} (i : Fin (M + N - 1)) (X : Cartan M N) :
    eGen ħ i * kGen ħ X = qPow ħ (-simpleRoot M N i X) • (kGen ħ X * eGen ħ i) := by
  calc eGen ħ i * kGen ħ X =
        (qPow ħ (-simpleRoot M N i X) * qPow ħ (simpleRoot M N i X)) • (eGen ħ i * kGen ħ X) := by
        rw [← qPow_add, neg_add_cancel, qPow_zero, one_smul]
    _ = qPow ħ (-simpleRoot M N i X) • (kGen ħ X * eGen ħ i) := by
        rw [mul_smul, kGen_mul_eGen]

theorem kGen_fGen_kGen_neg (ħ : ℂ) {M N : ℕ} (X : Cartan M N) (i : Fin (M + N - 1)) :
    kGen ħ X * fGen ħ i * kGen ħ (-X) = qPow ħ (-simpleRoot M N i X) • fGen ħ i := by
  simpa only [kGen_def, fGen_def, map_mul, AlgHom.map_smul_of_tower] using
    mkAlgHom_rel_eq (UqRel.cartan_f (ħ := ħ) X i)

theorem kGen_mul_fGen (ħ : ℂ) {M N : ℕ} (X : Cartan M N) (i : Fin (M + N - 1)) :
    kGen ħ X * fGen ħ i = qPow ħ (-simpleRoot M N i X) • (fGen ħ i * kGen ħ X) := by
  calc kGen ħ X * fGen ħ i = (kGen ħ X * fGen ħ i * kGen ħ (-X)) * kGen ħ X := by
        rw [mul_assoc, mul_assoc, kGen_neg_mul_kGen, mul_one]
    _ = qPow ħ (-simpleRoot M N i X) • (fGen ħ i * kGen ħ X) := by
        rw [kGen_fGen_kGen_neg, smul_mul_assoc]

theorem fGen_mul_kGen (ħ : ℂ) {M N : ℕ} (i : Fin (M + N - 1)) (X : Cartan M N) :
    fGen ħ i * kGen ħ X = qPow ħ (simpleRoot M N i X) • (kGen ħ X * fGen ħ i) := by
  calc fGen ħ i * kGen ħ X =
        (qPow ħ (simpleRoot M N i X) * qPow ħ (-simpleRoot M N i X)) • (fGen ħ i * kGen ħ X) := by
        rw [← qPow_add, add_neg_cancel, qPow_zero, one_smul]
    _ = qPow ħ (simpleRoot M N i X) • (kGen ħ X * fGen ħ i) := by
        rw [mul_smul, kGen_mul_fGen]

/-- Equation `(\ref{glrc})` in `U_q(gl_{M|N})`. -/
theorem qSupercomm_eGen_fGen (ħ : ℂ) {M N : ℕ} (i j : Fin (M + N - 1)) :
    qSupercommAt ħ M N (simpleLatticeRoot i) (-simpleLatticeRoot j) (eGen ħ i) (fGen ħ j) =
      if i = j then
        (qParam ħ M (⟨i.val, by omega⟩ : Fin (M + N)) -
          (qParam ħ M (⟨i.val, by omega⟩ : Fin (M + N)))⁻¹)⁻¹ •
          (kGen ħ (cartanCoroot M N i) - kGen ħ (-cartanCoroot M N i))
      else 0 := by
  have h := mkAlgHom_rel_eq (UqRel.ef_comm (ħ := ħ) i j)
  rw [map_qSupercommAt] at h
  simp only [eGen_def, fGen_def, kGen_def]
  by_cases hij : i = j
  · subst hij
    simpa only [↓reduceIte, AlgHom.map_smul_of_tower, map_sub] using h
  · simpa only [hij, ↓reduceIte, map_zero] using h

theorem eGen_fGen_comm_of_ne (ħ : ℂ) {M N : ℕ} {i j : Fin (M + N - 1)} (hij : i ≠ j) :
    eGen ħ i * fGen ħ j = fGen ħ j * eGen ħ i := by
  have h := qSupercomm_eGen_fGen ħ i j
  rw [qSupercommAt_def,
    qSupercommCoeff_pos_neg ħ (zero_rootLt_simple i) (neg_simple_rootLt_zero j),
    rootParity_neg, Superalgebra.coe_koszulSign] at h
  simp only [hij, ↓reduceIte] at h
  have hmul0 : rootParity M N (simpleLatticeRoot i) * rootParity M N (simpleLatticeRoot j) = 0 :=
    rootParity_simple_mul_eq_zero_of_ne hij
  have hneg : ¬ (rootParity M N (simpleLatticeRoot i) = 1 ∧
      rootParity M N (simpleLatticeRoot j) = 1) := by
    intro ⟨h1, h2⟩
    rw [h1, h2] at hmul0
    revert hmul0; decide
  simp only [hneg, ↓reduceIte, one_smul] at h
  exact sub_eq_zero.mp h

theorem serre_orth_eGen (ħ : ℂ) {M N : ℕ} (i j : Fin (M + N - 1))
    (h : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot j) = 0) :
    qSupercommAt ħ M N (simpleLatticeRoot i) (simpleLatticeRoot j) (eGen ħ i) (eGen ħ j) = 0 := by
  simpa only [eGen_def, map_qSupercommAt, map_zero] using
    mkAlgHom_rel_eq (UqRel.serre_orth_e (ħ := ħ) i j h)

theorem serre_orth_fGen (ħ : ℂ) {M N : ℕ} (i j : Fin (M + N - 1))
    (h : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot j) = 0) :
    qSupercommAt ħ M N (-simpleLatticeRoot j) (-simpleLatticeRoot i) (fGen ħ j) (fGen ħ i) =
      0 := by
  simpa only [fGen_def, map_qSupercommAt, map_zero] using
    mkAlgHom_rel_eq (UqRel.serre_orth_f (ħ := ħ) i j h)

theorem serre_cubic_eGen_left (ħ : ℂ) {M N : ℕ} (i : Fin (M + N - 1)) (hi : 0 < i.val)
    (h : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot i) ≠ 0) :
    qSupercommAt ħ M N
      (simpleLatticeRoot ⟨i.val - 1, by omega⟩ + simpleLatticeRoot i) (simpleLatticeRoot i)
      (qSupercommAt ħ M N (simpleLatticeRoot ⟨i.val - 1, by omega⟩) (simpleLatticeRoot i)
        (eGen ħ ⟨i.val - 1, by omega⟩) (eGen ħ i))
      (eGen ħ i) = 0 := by
  simpa only [eGen_def, map_qSupercommAt, map_zero] using
    mkAlgHom_rel_eq (UqRel.serre_cubic_e_left (ħ := ħ) i hi h)

theorem serre_cubic_fGen_left (ħ : ℂ) {M N : ℕ} (i : Fin (M + N - 1)) (hi : 0 < i.val)
    (h : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot i) ≠ 0) :
    qSupercommAt ħ M N (-simpleLatticeRoot i)
      (-simpleLatticeRoot i - simpleLatticeRoot ⟨i.val - 1, by omega⟩)
      (fGen ħ i)
      (qSupercommAt ħ M N (-simpleLatticeRoot i) (-simpleLatticeRoot ⟨i.val - 1, by omega⟩)
        (fGen ħ i) (fGen ħ ⟨i.val - 1, by omega⟩)) = 0 := by
  simpa only [fGen_def, map_qSupercommAt, map_zero] using
    mkAlgHom_rel_eq (UqRel.serre_cubic_f_left (ħ := ħ) i hi h)

theorem serre_cubic_eGen_right (ħ : ℂ) {M N : ℕ} (i : Fin (M + N - 1))
    (hi : i.val + 1 < M + N - 1)
    (h : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot i) ≠ 0) :
    qSupercommAt ħ M N (simpleLatticeRoot i)
      (simpleLatticeRoot i + simpleLatticeRoot ⟨i.val + 1, hi⟩)
      (eGen ħ i)
      (qSupercommAt ħ M N (simpleLatticeRoot i) (simpleLatticeRoot ⟨i.val + 1, hi⟩)
        (eGen ħ i) (eGen ħ ⟨i.val + 1, hi⟩)) = 0 := by
  simpa only [eGen_def, map_qSupercommAt, map_zero] using
    mkAlgHom_rel_eq (UqRel.serre_cubic_e_right (ħ := ħ) i hi h)

theorem serre_cubic_fGen_right (ħ : ℂ) {M N : ℕ} (i : Fin (M + N - 1))
    (hi : i.val + 1 < M + N - 1)
    (h : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot i) ≠ 0) :
    qSupercommAt ħ M N
      (-simpleLatticeRoot ⟨i.val + 1, hi⟩ - simpleLatticeRoot i) (-simpleLatticeRoot i)
      (qSupercommAt ħ M N (-simpleLatticeRoot ⟨i.val + 1, hi⟩) (-simpleLatticeRoot i)
        (fGen ħ ⟨i.val + 1, hi⟩) (fGen ħ i))
      (fGen ħ i) = 0 := by
  simpa only [fGen_def, map_qSupercommAt, map_zero] using
    mkAlgHom_rel_eq (UqRel.serre_cubic_f_right (ħ := ħ) i hi h)

theorem serre_quartic_eGen (ħ : ℂ) {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) :
    qSupercommAt ħ M N
      (simpleLatticeRoot ⟨M - 2, by omega⟩ + simpleLatticeRoot ⟨M - 1, by omega⟩ +
        simpleLatticeRoot ⟨M, by omega⟩)
      (simpleLatticeRoot ⟨M - 1, by omega⟩)
      (qSupercommAt ħ M N
        (simpleLatticeRoot ⟨M - 2, by omega⟩ + simpleLatticeRoot ⟨M - 1, by omega⟩)
        (simpleLatticeRoot ⟨M, by omega⟩)
        (qSupercommAt ħ M N
          (simpleLatticeRoot ⟨M - 2, by omega⟩) (simpleLatticeRoot ⟨M - 1, by omega⟩)
          (eGen ħ (M := M) (N := N) ⟨M - 2, by omega⟩)
          (eGen ħ (M := M) (N := N) ⟨M - 1, by omega⟩))
        (eGen ħ (M := M) (N := N) ⟨M, by omega⟩))
      (eGen ħ (M := M) (N := N) ⟨M - 1, by omega⟩) = 0 := by
  simpa only [eGen_def, map_qSupercommAt, map_zero] using
    mkAlgHom_rel_eq (UqRel.serre_quartic_e (ħ := ħ) hM hN)

theorem serre_quartic_fGen (ħ : ℂ) {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) :
    qSupercommAt ħ M N (-simpleLatticeRoot ⟨M - 1, by omega⟩)
      (-simpleLatticeRoot ⟨M, by omega⟩ - simpleLatticeRoot ⟨M - 1, by omega⟩ -
        simpleLatticeRoot ⟨M - 2, by omega⟩)
      (fGen ħ (M := M) (N := N) ⟨M - 1, by omega⟩)
      (qSupercommAt ħ M N (-simpleLatticeRoot ⟨M, by omega⟩)
        (-simpleLatticeRoot ⟨M - 1, by omega⟩ - simpleLatticeRoot ⟨M - 2, by omega⟩)
        (fGen ħ (M := M) (N := N) ⟨M, by omega⟩)
        (qSupercommAt ħ M N
          (-simpleLatticeRoot ⟨M - 1, by omega⟩) (-simpleLatticeRoot ⟨M - 2, by omega⟩)
          (fGen ħ (M := M) (N := N) ⟨M - 1, by omega⟩)
          (fGen ħ (M := M) (N := N) ⟨M - 2, by omega⟩))) = 0 := by
  simpa only [fGen_def, map_qSupercommAt, map_zero] using
    mkAlgHom_rel_eq (UqRel.serre_quartic_f (ħ := ħ) hM hN)

/-! ### Serre equivalences `(\ref{glsra})`–`(\ref{glsrcp})` ↔ `(\ref{imjgo})`–`(\ref{esep})` -/

private lemma dIdx_eq_succ_of_ne {M N : ℕ} (i : Fin (M + N - 1)) (h : i.val + 1 ≠ M) :
    dIdx M (⟨i.val, by omega⟩ : Fin (M + N)) = dIdx M (⟨i.val + 1, by omega⟩ : Fin (M + N)) := by
  by_cases hi : i.val < M
  · have hi1 : i.val + 1 < M := by omega
    rw [dIdx_of_lt hi, dIdx_of_lt hi1]
  · have hi1 : M ≤ i.val + 1 := by omega
    rw [dIdx_of_le (Nat.not_lt.mp hi), dIdx_of_le hi1]

private lemma qParam_eq_succ_of_ne (ħ : ℂ) {M N : ℕ} (i : Fin (M + N - 1)) (h : i.val + 1 ≠ M) :
    qParam ħ M (⟨i.val, by omega⟩ : Fin (M + N)) =
      qParam ħ M (⟨i.val + 1, by omega⟩ : Fin (M + N)) := by
  simp only [qParam_def, dIdx_eq_succ_of_ne i h]

private lemma qSupercomm_orth_e_eq {ħ : ℂ} {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {i j : Fin (M + N - 1)} (h : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot j) = 0)
    (x y : A) :
    qSupercommAt ħ M N (simpleLatticeRoot i) (simpleLatticeRoot j) x y =
      if i = j then x * y + y * x else x * y - y * x := by
  rw [qSupercommAt_def, qSupercommCoeff_pos_pos ħ (zero_rootLt_simple i) (zero_rootLt_simple j),
    h, Int.cast_zero, neg_zero, qPow_zero, mul_one, Superalgebra.coe_koszulSign]
  by_cases hij : i = j
  · subst hij
    have hiM : i.val + 1 = M := by
      have := (rootBilin_simple_eq_zero_iff M N i i).mp h
      rcases this with ⟨_, hm⟩ | ⟨hne, _⟩
      · exact hm
      · exact absurd rfl hne
    simp only [rootParity_simple, hiM, ↓reduceIte, and_self, neg_one_smul, sub_neg_eq_add]
  · have hmul0 := rootParity_simple_mul_eq_zero_of_ne hij
    have hnot : ¬ (rootParity M N (simpleLatticeRoot i) = 1 ∧
        rootParity M N (simpleLatticeRoot j) = 1) := by
      intro ⟨h1, h2⟩; rw [h1, h2] at hmul0; revert hmul0; decide
    simp only [hij, ↓reduceIte, hnot, one_smul]

private lemma qSupercomm_orth_f_eq {ħ : ℂ} {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {i j : Fin (M + N - 1)} (h : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot j) = 0)
    (x y : A) :
    qSupercommAt ħ M N (-simpleLatticeRoot j) (-simpleLatticeRoot i) x y =
      if i = j then x * y + y * x else x * y - y * x := by
  rw [qSupercommAt_def,
    qSupercommCoeff_neg_neg ħ (neg_simple_rootLt_zero j) (neg_simple_rootLt_zero i),
    rootBilin_neg_neg, rootBilin_comm, h, Int.cast_zero, qPow_zero, mul_one,
    rootParity_neg, rootParity_neg, Superalgebra.coe_koszulSign]
  by_cases hij : i = j
  · subst hij
    have hiM : i.val + 1 = M := by
      have := (rootBilin_simple_eq_zero_iff M N i i).mp h
      rcases this with ⟨_, hm⟩ | ⟨hne, _⟩
      · exact hm
      · exact absurd rfl hne
    simp only [rootParity_simple, hiM, ↓reduceIte, and_self, neg_one_smul, sub_neg_eq_add]
  · have hmul0 := rootParity_simple_mul_eq_zero_of_ne hij
    have hnot : ¬ (rootParity M N (simpleLatticeRoot j) = 1 ∧
        rootParity M N (simpleLatticeRoot i) = 1) := by
      intro ⟨h1, h2⟩; rw [h2, h1] at hmul0; revert hmul0; decide
    simp only [hij, ↓reduceIte, hnot, one_smul]

/-- Equivalence `(\ref{glsra}) ↔ (\ref{imjgo}) ∧ E_M^2 = 0` for `E_i` in any `ℂ`-algebra `A`. -/
theorem serre_orth_e_iff {ħ : ℂ} {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (e : Fin (M + N - 1) → A) :
    (∀ i j, rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot j) = 0 →
      qSupercommAt ħ M N (simpleLatticeRoot i) (simpleLatticeRoot j) (e i) (e j) = 0) ↔
      (∀ i j : Fin (M + N - 1), 1 < Int.natAbs ((i.val : ℤ) - j.val) →
        e i * e j = e j * e i) ∧
      (∀ i : Fin (M + N - 1), i.val + 1 = M → e i * e i = 0) := by
  constructor
  · intro h
    refine ⟨fun i j hij ↦ ?_, fun i hiM ↦ ?_⟩
    · have hne : i ≠ j := fun heq ↦ by subst heq; simp at hij
      have h1 : i.val + 1 ≠ j.val := by omega
      have h2 : j.val + 1 ≠ i.val := by omega
      have hb : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot j) = 0 :=
        (rootBilin_simple_eq_zero_iff M N i j).mpr (Or.inr ⟨hne, h1, h2⟩)
      have heq := h i j hb
      rw [qSupercomm_orth_e_eq hb] at heq
      simp only [hne, ↓reduceIte] at heq
      exact sub_eq_zero.mp heq
    · have hb : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot i) = 0 :=
        (rootBilin_simple_eq_zero_iff M N i i).mpr (Or.inl ⟨rfl, hiM⟩)
      have heq := h i i hb
      rw [qSupercomm_orth_e_eq hb] at heq
      simp only [↓reduceIte, ← two_smul ℂ (e i * e i)] at heq
      exact (smul_eq_zero.mp heq).resolve_left (by norm_num)
  · intro ⟨hcomm, hsq⟩ i j hb
    rw [qSupercomm_orth_e_eq hb]
    rcases (rootBilin_simple_eq_zero_iff M N i j).mp hb with ⟨rfl, hiM⟩ | ⟨hne, h1, h2⟩
    · simp only [↓reduceIte, hsq i hiM, add_zero]
    · have habs : 1 < Int.natAbs ((i.val : ℤ) - j.val) := by omega
      simp only [hne, ↓reduceIte, hcomm i j habs, sub_self]

/-- Equivalence `(\ref{glsra}) ↔ (\ref{imjgo}) ∧ F_M^2 = 0` for `F_i` in any `ℂ`-algebra `A`. -/
theorem serre_orth_f_iff {ħ : ℂ} {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (f : Fin (M + N - 1) → A) :
    (∀ i j, rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot j) = 0 →
      qSupercommAt ħ M N (-simpleLatticeRoot j) (-simpleLatticeRoot i) (f j) (f i) = 0) ↔
      (∀ i j : Fin (M + N - 1), 1 < Int.natAbs ((i.val : ℤ) - j.val) →
        f j * f i = f i * f j) ∧
      (∀ i : Fin (M + N - 1), i.val + 1 = M → f i * f i = 0) := by
  constructor
  · intro h
    refine ⟨fun i j hij ↦ ?_, fun i hiM ↦ ?_⟩
    · have hne : i ≠ j := fun heq ↦ by subst heq; simp at hij
      have h1 : i.val + 1 ≠ j.val := by omega
      have h2 : j.val + 1 ≠ i.val := by omega
      have hb : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot j) = 0 :=
        (rootBilin_simple_eq_zero_iff M N i j).mpr (Or.inr ⟨hne, h1, h2⟩)
      have heq := h i j hb
      rw [qSupercomm_orth_f_eq hb] at heq
      simp only [hne, ↓reduceIte] at heq
      exact sub_eq_zero.mp heq
    · have hb : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot i) = 0 :=
        (rootBilin_simple_eq_zero_iff M N i i).mpr (Or.inl ⟨rfl, hiM⟩)
      have heq := h i i hb
      rw [qSupercomm_orth_f_eq hb] at heq
      simp only [↓reduceIte, ← two_smul ℂ (f i * f i)] at heq
      exact (smul_eq_zero.mp heq).resolve_left (by norm_num)
  · intro ⟨hcomm, hsq⟩ i j hb
    rw [qSupercomm_orth_f_eq hb]
    rcases (rootBilin_simple_eq_zero_iff M N i j).mp hb with ⟨rfl, hiM⟩ | ⟨hne, h1, h2⟩
    · simp only [↓reduceIte, hsq i hiM, add_zero]
    · have habs : 1 < Int.natAbs ((i.val : ℤ) - j.val) := by omega
      simp only [hne, ↓reduceIte, hcomm i j habs, sub_self]

private lemma left_nested_q_assoc {A : Type*} [Ring A] [Algebra ℂ A]
    (c : ℂ) (hc : c ≠ 0) (x y : A) :
    (x * y - c • (y * x)) * y - c⁻¹ • (y * (x * y - c • (y * x))) =
      x * (y * y) - (c + c⁻¹) • (y * x * y) + (y * y) * x := by
  simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
    inv_mul_cancel₀ hc, one_smul, add_smul, mul_assoc]
  abel

private lemma right_nested_q_assoc {A : Type*} [Ring A] [Algebra ℂ A]
    (c : ℂ) (hc : c ≠ 0) (x y : A) :
    x * (x * y - c • (y * x)) - c⁻¹ • ((x * y - c • (y * x)) * x) =
      (x * x) * y - (c + c⁻¹) • (x * y * x) + y * (x * x) := by
  simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul,
    inv_mul_cancel₀ hc, one_smul, add_smul, mul_assoc]
  abel

/-- Equivalence between `(\ref{glsrcm})` (`E`) and the first equation of `(\ref{eesm})`. -/
theorem serre_cubic_e_left_iff {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {i : Fin (M + N - 1)} (hi : 0 < i.val)
    (hb : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot i) ≠ 0)
    (eim1 ei : A) :
    qSupercommAt ħ M N
      (simpleLatticeRoot ⟨i.val - 1, by omega⟩ + simpleLatticeRoot i) (simpleLatticeRoot i)
      (qSupercommAt ħ M N (simpleLatticeRoot ⟨i.val - 1, by omega⟩) (simpleLatticeRoot i)
        eim1 ei)
      ei =
      eim1 * (ei * ei) - qNum ħ 2 • (ei * eim1 * ei) + (ei * ei) * eim1 := by
  have hiM : i.val + 1 ≠ M := (rootBilin_simple_self_ne_zero_iff M N i).mp hb
  let im1 : Fin (M + N - 1) := ⟨i.val - 1, by omega⟩
  have hne : im1 ≠ i := fun h ↦ by
    have := congrArg Fin.val h; dsimp [im1] at this; omega
  have hbilin1 : rootBilin M N (simpleLatticeRoot im1) (simpleLatticeRoot i) =
      -dIdx M (⟨i.val, by omega⟩ : Fin (M + N)) := by
    rw [rootBilin_simple]
    have hsucc : im1.val + 1 = i.val := by dsimp [im1]; omega
    simp only [hne, hsucc, ↓reduceIte]
  have hbilin2 : rootBilin M N (simpleLatticeRoot im1 + simpleLatticeRoot i)
      (simpleLatticeRoot i) = dIdx M (⟨i.val, by omega⟩ : Fin (M + N)) := by
    rw [rootBilin_add_left, hbilin1, rootBilin_simple_self, dIdx_eq_succ_of_ne i hiM]
    ring
  have hp1 : rootParity M N (simpleLatticeRoot im1) * rootParity M N (simpleLatticeRoot i) = 0 :=
    rootParity_simple_mul_eq_zero_of_ne hne
  have hp2 : rootParity M N (simpleLatticeRoot i) = 0 := by
    simp only [rootParity_simple, hiM, ↓reduceIte]
  have hk1 : Superalgebra.koszulSign (rootParity M N (simpleLatticeRoot im1))
      (rootParity M N (simpleLatticeRoot i)) = 1 := by
    rcases Superalgebra.eq_zero_or_eq_one (rootParity M N (simpleLatticeRoot im1)) with h | h <;>
      simp [h, hp2]
  have hk2 : Superalgebra.koszulSign
      (rootParity M N (simpleLatticeRoot im1 + simpleLatticeRoot i))
      (rootParity M N (simpleLatticeRoot i)) = 1 := by
    simp [hp2]
  have hc1 : qSupercommCoeff ħ M N (simpleLatticeRoot im1) (simpleLatticeRoot i) =
      qParam ħ M (⟨i.val, by omega⟩ : Fin (M + N)) := by
    rw [qSupercommCoeff_pos_pos ħ (zero_rootLt_simple im1) (zero_rootLt_simple i),
      hk1, hbilin1, Int.cast_neg, neg_neg, qParam_def]
    simp
  have hc2 : qSupercommCoeff ħ M N (simpleLatticeRoot im1 + simpleLatticeRoot i)
      (simpleLatticeRoot i) = (qParam ħ M (⟨i.val, by omega⟩ : Fin (M + N)))⁻¹ := by
    rw [qSupercommCoeff_pos_pos ħ
        (rootLt_zero_add (zero_rootLt_simple im1) (zero_rootLt_simple i))
        (zero_rootLt_simple i),
      hk2, hbilin2, qParam_inv]
    simp
  rw [qSupercommAt_def, qSupercommAt_def, hc1, hc2,
    left_nested_q_assoc _ (qParam_ne_zero ħ M (⟨i.val, by omega⟩ : Fin (M + N))),
    qParam_add_inv hq]

/-- Equivalence between `(\ref{glsrcm})` (`F`) and the second equation of `(\ref{eesm})`. -/
theorem serre_cubic_f_left_iff {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {i : Fin (M + N - 1)} (hi : 0 < i.val)
    (hb : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot i) ≠ 0)
    (fi fim1 : A) :
    qSupercommAt ħ M N (-simpleLatticeRoot i)
      (-simpleLatticeRoot i - simpleLatticeRoot ⟨i.val - 1, by omega⟩) fi
      (qSupercommAt ħ M N (-simpleLatticeRoot i) (-simpleLatticeRoot ⟨i.val - 1, by omega⟩)
        fi fim1) =
      (fi * fi) * fim1 - qNum ħ 2 • (fi * fim1 * fi) + fim1 * (fi * fi) := by
  have hiM : i.val + 1 ≠ M := (rootBilin_simple_self_ne_zero_iff M N i).mp hb
  let im1 : Fin (M + N - 1) := ⟨i.val - 1, by omega⟩
  have hne : im1 ≠ i := fun h ↦ by
    have := congrArg Fin.val h; dsimp [im1] at this; omega
  have hbilin1 : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot im1) =
      -dIdx M (⟨i.val, by omega⟩ : Fin (M + N)) := by
    rw [rootBilin_comm, rootBilin_simple]
    have hsucc : im1.val + 1 = i.val := by dsimp [im1]; omega
    simp only [hne, hsucc, ↓reduceIte]
  have hbilin2 : rootBilin M N (simpleLatticeRoot i)
      (simpleLatticeRoot i + simpleLatticeRoot im1) =
      dIdx M (⟨i.val, by omega⟩ : Fin (M + N)) := by
    rw [rootBilin_add_right, hbilin1, rootBilin_simple_self, dIdx_eq_succ_of_ne i hiM]
    ring
  have hp2 : rootParity M N (simpleLatticeRoot i) = 0 := by
    simp only [rootParity_simple, hiM, ↓reduceIte]
  have hn12 : (-simpleLatticeRoot i - simpleLatticeRoot im1) =
      -(simpleLatticeRoot i + simpleLatticeRoot im1) := by
    rw [sub_eq_add_neg, neg_add]
  have hc1 : qSupercommCoeff ħ M N (-simpleLatticeRoot i) (-simpleLatticeRoot im1) =
      (qParam ħ M (⟨i.val, by omega⟩ : Fin (M + N)))⁻¹ := by
    rw [qSupercommCoeff_neg_neg ħ (neg_simple_rootLt_zero i) (neg_simple_rootLt_zero im1),
      rootBilin_neg_neg, hbilin1, rootParity_neg, hp2, Superalgebra.koszulSign_zero_left,
      qParam_inv]
    simp
  have hc2 : qSupercommCoeff ħ M N (-simpleLatticeRoot i)
      (-simpleLatticeRoot i - simpleLatticeRoot im1) =
      qParam ħ M (⟨i.val, by omega⟩ : Fin (M + N)) := by
    have hneg : rootLt M N (-simpleLatticeRoot i - simpleLatticeRoot im1) 0 := by
      rw [sub_eq_add_neg]
      exact rootLt_add_zero (neg_simple_rootLt_zero i) (neg_simple_rootLt_zero im1)
    rw [qSupercommCoeff_neg_neg ħ (neg_simple_rootLt_zero i) hneg, hn12, rootBilin_neg_neg,
      hbilin2, rootParity_neg, hp2, Superalgebra.koszulSign_zero_left, qParam_def]
    simp
  rw [qSupercommAt_def, qSupercommAt_def, hc1, hc2]
  have hinv := right_nested_q_assoc (qParam ħ M (⟨i.val, by omega⟩ : Fin (M + N)))⁻¹
    (inv_ne_zero (qParam_ne_zero ħ M _)) fi fim1
  rw [inv_inv, add_comm ((qParam ħ M _)⁻¹), qParam_add_inv hq] at hinv
  exact hinv

/-- Equivalence between `(\ref{glsrcp})` (`E`) and the first equation of `(\ref{esep})`. -/
theorem serre_cubic_e_right_iff {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {i : Fin (M + N - 1)} (hi : i.val + 1 < M + N - 1)
    (hb : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot i) ≠ 0)
    (ei eip1 : A) :
    qSupercommAt ħ M N (simpleLatticeRoot i)
      (simpleLatticeRoot i + simpleLatticeRoot ⟨i.val + 1, hi⟩) ei
      (qSupercommAt ħ M N (simpleLatticeRoot i) (simpleLatticeRoot ⟨i.val + 1, hi⟩) ei eip1) =
      (ei * ei) * eip1 - qNum ħ 2 • (ei * eip1 * ei) + eip1 * (ei * ei) := by
  have hiM : i.val + 1 ≠ M := (rootBilin_simple_self_ne_zero_iff M N i).mp hb
  let ip1 : Fin (M + N - 1) := ⟨i.val + 1, hi⟩
  have hne : i ≠ ip1 := fun h ↦ by
    have := congrArg Fin.val h; dsimp [ip1] at this; omega
  have hbilin1 : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot ip1) =
      -dIdx M (⟨i.val, by omega⟩ : Fin (M + N)) := by
    rw [rootBilin_simple]
    have hsucc : i.val + 1 = ip1.val := rfl
    simp only [hne, hsucc, ↓reduceIte, dIdx_eq_succ_of_ne i hiM]
  have hbilin2 : rootBilin M N (simpleLatticeRoot i)
      (simpleLatticeRoot i + simpleLatticeRoot ip1) =
      dIdx M (⟨i.val, by omega⟩ : Fin (M + N)) := by
    rw [rootBilin_add_right, hbilin1, rootBilin_simple_self, dIdx_eq_succ_of_ne i hiM]
    ring
  have hp2 : rootParity M N (simpleLatticeRoot i) = 0 := by
    simp only [rootParity_simple, hiM, ↓reduceIte]
  have hc1 : qSupercommCoeff ħ M N (simpleLatticeRoot i) (simpleLatticeRoot ip1) =
      qParam ħ M (⟨i.val, by omega⟩ : Fin (M + N)) := by
    rw [qSupercommCoeff_pos_pos ħ (zero_rootLt_simple i) (zero_rootLt_simple ip1),
      hp2, Superalgebra.koszulSign_zero_left, hbilin1, Int.cast_neg, neg_neg, qParam_def]
    simp
  have hc2 : qSupercommCoeff ħ M N (simpleLatticeRoot i)
      (simpleLatticeRoot i + simpleLatticeRoot ip1) =
      (qParam ħ M (⟨i.val, by omega⟩ : Fin (M + N)))⁻¹ := by
    rw [qSupercommCoeff_pos_pos ħ (zero_rootLt_simple i)
        (rootLt_zero_add (zero_rootLt_simple i) (zero_rootLt_simple ip1)),
      hp2, Superalgebra.koszulSign_zero_left, hbilin2, qParam_inv]
    simp
  rw [qSupercommAt_def, qSupercommAt_def, hc1, hc2,
    right_nested_q_assoc _ (qParam_ne_zero ħ M (⟨i.val, by omega⟩ : Fin (M + N))),
    qParam_add_inv hq]

/-- Equivalence between `(\ref{glsrcp})` (`F`) and the second equation of `(\ref{esep})`. -/
theorem serre_cubic_f_right_iff {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {i : Fin (M + N - 1)} (hi : i.val + 1 < M + N - 1)
    (hb : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot i) ≠ 0)
    (fip1 fi : A) :
    qSupercommAt ħ M N
      (-simpleLatticeRoot ⟨i.val + 1, hi⟩ - simpleLatticeRoot i) (-simpleLatticeRoot i)
      (qSupercommAt ħ M N (-simpleLatticeRoot ⟨i.val + 1, hi⟩) (-simpleLatticeRoot i)
        fip1 fi)
      fi =
      fip1 * (fi * fi) - qNum ħ 2 • (fi * fip1 * fi) + (fi * fi) * fip1 := by
  have hiM : i.val + 1 ≠ M := (rootBilin_simple_self_ne_zero_iff M N i).mp hb
  let ip1 : Fin (M + N - 1) := ⟨i.val + 1, hi⟩
  have hne : i ≠ ip1 := fun h ↦ by
    have := congrArg Fin.val h; dsimp [ip1] at this; omega
  have hbilin1 : rootBilin M N (simpleLatticeRoot ip1) (simpleLatticeRoot i) =
      -dIdx M (⟨i.val, by omega⟩ : Fin (M + N)) := by
    rw [rootBilin_comm, rootBilin_simple]
    have hsucc : i.val + 1 = ip1.val := rfl
    simp only [hne, hsucc, ↓reduceIte, dIdx_eq_succ_of_ne i hiM]
  have hbilin2 : rootBilin M N (simpleLatticeRoot ip1 + simpleLatticeRoot i)
      (simpleLatticeRoot i) = dIdx M (⟨i.val, by omega⟩ : Fin (M + N)) := by
    rw [rootBilin_add_left, hbilin1, rootBilin_simple_self, dIdx_eq_succ_of_ne i hiM]
    ring
  have hp2 : rootParity M N (simpleLatticeRoot i) = 0 := by
    simp only [rootParity_simple, hiM, ↓reduceIte]
  have hn12 : (-simpleLatticeRoot ip1 - simpleLatticeRoot i) =
      -(simpleLatticeRoot ip1 + simpleLatticeRoot i) := by
    rw [sub_eq_add_neg, neg_add]
  have hc1 : qSupercommCoeff ħ M N (-simpleLatticeRoot ip1) (-simpleLatticeRoot i) =
      (qParam ħ M (⟨i.val, by omega⟩ : Fin (M + N)))⁻¹ := by
    rw [qSupercommCoeff_neg_neg ħ (neg_simple_rootLt_zero ip1) (neg_simple_rootLt_zero i),
      rootBilin_neg_neg, hbilin1, rootParity_neg, rootParity_neg, hp2,
      Superalgebra.koszulSign_zero_right, qParam_inv]
    simp
  have hc2 : qSupercommCoeff ħ M N (-simpleLatticeRoot ip1 - simpleLatticeRoot i)
      (-simpleLatticeRoot i) = qParam ħ M (⟨i.val, by omega⟩ : Fin (M + N)) := by
    have hneg : rootLt M N (-simpleLatticeRoot ip1 - simpleLatticeRoot i) 0 := by
      rw [sub_eq_add_neg]
      exact rootLt_add_zero (neg_simple_rootLt_zero ip1) (neg_simple_rootLt_zero i)
    rw [qSupercommCoeff_neg_neg ħ hneg (neg_simple_rootLt_zero i), hn12, rootBilin_neg_neg,
      hbilin2, rootParity_neg, rootParity_neg, hp2, Superalgebra.koszulSign_zero_right, qParam_def]
    simp
  rw [qSupercommAt_def, qSupercommAt_def, hc1, hc2]
  have hinv := left_nested_q_assoc (qParam ħ M (⟨i.val, by omega⟩ : Fin (M + N)))⁻¹
    (inv_ne_zero (qParam_ne_zero ħ M _)) fip1 fi
  rw [inv_inv, add_comm ((qParam ħ M _)⁻¹), qParam_add_inv hq] at hinv
  exact hinv

/-! ### Corollaries in `UqGlMN`: `(\ref{imjgo})`–`(\ref{esep})` -/

theorem eGen_comm_of_abs_gt_one (ħ : ℂ) {M N : ℕ} {i j : Fin (M + N - 1)}
    (hij : 1 < Int.natAbs ((i.val : ℤ) - j.val)) :
    eGen ħ i * eGen ħ j = eGen ħ j * eGen ħ i :=
  ((serre_orth_e_iff (eGen ħ (M := M) (N := N))).mp
    (serre_orth_eGen ħ)).1 i j hij

theorem fGen_comm_of_abs_gt_one (ħ : ℂ) {M N : ℕ} {i j : Fin (M + N - 1)}
    (hij : 1 < Int.natAbs ((i.val : ℤ) - j.val)) :
    fGen ħ j * fGen ħ i = fGen ħ i * fGen ħ j :=
  ((serre_orth_f_iff (fGen ħ (M := M) (N := N))).mp
    (serre_orth_fGen ħ)).1 i j hij

theorem eGen_odd_sq (ħ : ℂ) {M N : ℕ} {i : Fin (M + N - 1)} (hiM : i.val + 1 = M) :
    eGen ħ i * eGen ħ i = 0 :=
  ((serre_orth_e_iff (eGen ħ (M := M) (N := N))).mp
    (serre_orth_eGen ħ)).2 i hiM

theorem fGen_odd_sq (ħ : ℂ) {M N : ℕ} {i : Fin (M + N - 1)} (hiM : i.val + 1 = M) :
    fGen ħ i * fGen ħ i = 0 :=
  ((serre_orth_f_iff (fGen ħ (M := M) (N := N))).mp
    (serre_orth_fGen ħ)).2 i hiM

theorem serre_eesm_eGen {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i : Fin (M + N - 1)} (hi : 0 < i.val) (hiM : i.val + 1 ≠ M) :
    eGen ħ ⟨i.val - 1, by omega⟩ * (eGen ħ i * eGen ħ i) -
      qNum ħ 2 • (eGen ħ i * eGen ħ ⟨i.val - 1, by omega⟩ * eGen ħ i) +
      (eGen ħ i * eGen ħ i) * eGen ħ ⟨i.val - 1, by omega⟩ = 0 := by
  have hb := (rootBilin_simple_self_ne_zero_iff M N i).mpr hiM
  rw [← serre_cubic_e_left_iff hq hi hb]
  exact serre_cubic_eGen_left ħ i hi hb

theorem serre_eesm_fGen {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i : Fin (M + N - 1)} (hi : 0 < i.val) (hiM : i.val + 1 ≠ M) :
    (fGen ħ i * fGen ħ i) * fGen ħ ⟨i.val - 1, by omega⟩ -
      qNum ħ 2 • (fGen ħ i * fGen ħ ⟨i.val - 1, by omega⟩ * fGen ħ i) +
      fGen ħ ⟨i.val - 1, by omega⟩ * (fGen ħ i * fGen ħ i) = 0 := by
  have hb := (rootBilin_simple_self_ne_zero_iff M N i).mpr hiM
  rw [← serre_cubic_f_left_iff hq hi hb]
  exact serre_cubic_fGen_left ħ i hi hb

theorem serre_esep_eGen {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i : Fin (M + N - 1)} (hi : i.val + 1 < M + N - 1) (hiM : i.val + 1 ≠ M) :
    (eGen ħ i * eGen ħ i) * eGen ħ ⟨i.val + 1, hi⟩ -
      qNum ħ 2 • (eGen ħ i * eGen ħ ⟨i.val + 1, hi⟩ * eGen ħ i) +
      eGen ħ ⟨i.val + 1, hi⟩ * (eGen ħ i * eGen ħ i) = 0 := by
  have hb := (rootBilin_simple_self_ne_zero_iff M N i).mpr hiM
  rw [← serre_cubic_e_right_iff hq hi hb]
  exact serre_cubic_eGen_right ħ i hi hb

theorem serre_esep_fGen {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} {i : Fin (M + N - 1)} (hi : i.val + 1 < M + N - 1) (hiM : i.val + 1 ≠ M) :
    fGen ħ ⟨i.val + 1, hi⟩ * (fGen ħ i * fGen ħ i) -
      qNum ħ 2 • (fGen ħ i * fGen ħ ⟨i.val + 1, hi⟩ * fGen ħ i) +
      (fGen ħ i * fGen ħ i) * fGen ħ ⟨i.val + 1, hi⟩ = 0 := by
  have hb := (rootBilin_simple_self_ne_zero_iff M N i).mpr hiM
  rw [← serre_cubic_f_right_iff hq hi hb]
  exact serre_cubic_fGen_right ħ i hi hb

end Papers.arxiv_2301_08574
