module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Jesús Calderón Martín, Amir
   Fernández Ouaridi, Ivan Kaygorodov, "Non-degenerate evolution algebras", arXiv:2303.00862,
   https://arxiv.org/abs/2303.00862, DOI: https://doi.org/10.1016/j.jpaa.2023.107594. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_00862/README.md.
-/

public import PaperLib.Algebra.AlgebraVariety.Degeneration
public import Papers.arxiv_2303_00862.SquareOneModels

import PaperLib.Algebra.AlgebraVariety.DerivationBound
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Degenerations, Irreducibility, and Rigidity in `E^n`

Formalization of the degeneration hierarchy, nilpotent orbit-closure irreducibility, irreducibility
of `E^n`, and rigidity of `E_n` in `E^n` from Section 5 ("The variety of evolution algebras with
(one or zero)-dimensional square") of Calderón Martín, Fernández Ouaridi, and Kaygorodov,
*Non-degenerate evolution algebras* (`arXiv:2303.00862v1`), proved under standard Lean axioms.

## Main declarations

- **Degenerations within `E^n`**: `degeneratesTo_ePadStruct_step`,
  `degeneratesTo_eAlgStruct_ePadStruct`, `degeneratesTo_iPadStruct_step`,
  `degeneratesTo_iAlgStruct_iPadStruct`, `degeneratesTo_eAlgStruct_iAlgStruct`,
  `degeneratesTo_eAlgStruct_nilpGenericStruct`, `degeneratesTo_nilpGenericStruct_nilpPadStruct`,
  `degeneratesTo_eAlgStruct_of_mem_varietyEn`
- **Irreducibility and rigidity**: `varietyEn_nilpotent_eq_zariskiClosure_orbit`,
  `isIrreducible_varietyEn_nilpotent`, `varietyEn_eq_zariskiClosure_orbit`,
  `isIrreducible_varietyEn`, `isRigidIn_varietyEn_eAlgStruct`

## Source correspondence

- `main.tex` (`arXiv:2303.00862v1`, Section 5, lines 1839–1890):
  - Theorem `\label{Enirreducible}` (lines 1839–1890): `degeneratesTo_eAlgStruct_iAlgStruct`,
    `degeneratesTo_eAlgStruct_nilpGenericStruct`, `degeneratesTo_ePadStruct_step`,
    `degeneratesTo_iPadStruct_step`, `degeneratesTo_nilpGenericStruct_nilpPadStruct`,
    `varietyEn_nilpotent_eq_zariskiClosure_orbit`, `isIrreducible_varietyEn_nilpotent`,
    `varietyEn_eq_zariskiClosure_orbit`, `isIrreducible_varietyEn`,
    `isRigidIn_varietyEn_eAlgStruct`.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_2303_00862

open AlgebraVariety

/-! ### 1. Degeneration families in `E^n` -/

section Degenerations

private theorem tendsto_sq_zero :
    Filter.Tendsto (fun t : ℂ ↦ t ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  have ht : Filter.Tendsto (fun t : ℂ ↦ t ^ 2) (nhds 0) (nhds ((0 : ℂ) ^ 2)) :=
    (continuous_pow 2).tendsto 0
  rw [show (0 : ℂ) ^ 2 = 0 by norm_num] at ht
  exact ht.mono_left nhdsWithin_le_nhds

/-- Diagonal basis scaling degeneration: if `d t i ≠ 0` for `t ≠ 0`,
`d t i * d t j * c₁ (i, j, k) = cₜ t (i, j, k) * d t k`, and `cₜ t → c₂` as `t → 0`, then
`c₁` degenerates to `c₂`. -/
private theorem degeneratesTo_of_diagonal_scaling {n : ℕ} {c₁ c₂ : AlgStruct ℂ n}
    (d : ℂ → Fin n → ℂ) (hd : ∀ t : ℂ, t ≠ 0 → ∀ i, d t i ≠ 0)
    (cₜ : ℂ → AlgStruct ℂ n)
    (hscale : ∀ t : ℂ, t ≠ 0 → ∀ i j k : Fin n,
      d t i * d t j * c₁ (i, j, k) = cₜ t (i, j, k) * d t k)
    (htend : ∀ i j k : Fin n,
      Filter.Tendsto (fun t ↦ cₜ t (i, j, k)) (nhdsWithin 0 {0}ᶜ) (nhds (c₂ (i, j, k)))) :
    DegeneratesTo c₁ c₂ := by
  let a : ℂ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ Matrix.diagonal (d t)
  have hrow (t : ℂ) (i : Fin n) : a t i = d t i • Pi.single i 1 := by
    ext j
    by_cases hij : i = j
    · subst hij; simp [a]
    · simp [a, Matrix.diagonal_apply_ne _ hij, Ne.symm hij]
  refine degeneratesTo_of_basisMul_tendsto (a := a) (cₜ := cₜ)
    (fun t ht ↦ by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd t ht i)
    (fun t ht i j ↦ ?_) htend
  ext k
  have ha_apply : (∑ r : Fin n, cₜ t (i, j, r) • a t r) k =
      ∑ r : Fin n, cₜ t (i, j, r) * a t r k := by
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
  rw [ha_apply, Finset.sum_eq_single k]
  · have hrow_i : a t i = d t i • Pi.single i 1 := hrow t i
    have hrow_j : a t j = d t j • Pi.single j 1 := hrow t j
    rw [hrow_i, hrow_j]
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      AlgStruct.toBilinMap_single_single, hrow, Pi.single_eq_same, mul_one]
    rw [← mul_assoc, mul_comm (d t j) (d t i), hscale t ht i j k]
  · intro r _ hrk
    simp [hrow, Ne.symm hrk]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- Degeneration `E_k ⊕ ℂ^{n-k} → E_{k-1} ⊕ ℂ^{n-k+1}` for `2 ≤ k` (in particular `2 ≤ k ≤ n`).
-/
theorem degeneratesTo_ePadStruct_step {n k : ℕ} (hk2 : 2 ≤ k) :
    DegeneratesTo (ePadStruct n k) (ePadStruct n (k - 1)) := by
  let cₜ : ℂ → AlgStruct ℂ n := fun t p ↦
    if p.1 = p.2.1 ∧ p.1.val < k - 1 ∧ p.2.2.val = 0 then 1
    else if p.1 = p.2.1 ∧ p.1.val = k - 1 ∧ p.2.2.val = 0 then t ^ 2 else 0
  refine degeneratesTo_of_diagonal_scaling
    (fun t i ↦ if i.val = k - 1 then t else 1)
    (fun t ht i ↦ by split_ifs <;> simp [ht]) cₜ (fun t _ i j m ↦ ?_) (fun i j m ↦ ?_)
  · by_cases hij : i = j
    · subst hij
      by_cases hm : m.val = 0
      · have hk0 : 0 ≠ k - 1 := by omega
        have h0k : 0 < k := by omega
        rcases lt_trichotomy i.val (k - 1) with hi | hi | hi
        · have hik : i.val < k := by omega
          have hine : i.val ≠ k - 1 := by omega
          simp [ePadStruct_apply, cₜ, hm, hk0, hi, hik, hine]
        · simp [ePadStruct_apply, cₜ, hm, hk0, hi, h0k]; ring
        · have hik : ¬i.val < k := by omega
          have hi1 : ¬i.val < k - 1 := by omega
          have hine : i.val ≠ k - 1 := by omega
          simp [ePadStruct_apply, cₜ, hm, hk0, hi1, hik, hine]
      · simp [ePadStruct_apply, cₜ, hm]
    · simp [ePadStruct_apply, cₜ, hij]
  · simp only [cₜ, ePadStruct_apply]
    split_ifs
    · exact tendsto_const_nhds
    · exact tendsto_sq_zero
    · exact tendsto_const_nhds

/-- `E_n` degenerates to `E_k ⊕ ℂ^{n-k}` for every `1 ≤ k ≤ n`. -/
theorem degeneratesTo_eAlgStruct_ePadStruct {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    DegeneratesTo (eAlgStruct n) (ePadStruct n k) := by
  induction h : n - k generalizing k with
  | zero =>
    have hkeq : k = n := by omega
    subst hkeq; rw [eAlgStruct_def]; exact DegeneratesTo.refl _
  | succ d ih =>
    have hstep := degeneratesTo_ePadStruct_step (n := n) (k := k + 1) (by omega)
    rw [Nat.add_sub_cancel] at hstep
    exact (ih (k := k + 1) (by omega) (by omega) (by omega)).trans hstep

/-- Degeneration `I_k ⊕ ℂ^{n-k} → I_{k-1} ⊕ ℂ^{n-k+1}` for `3 ≤ k` (in particular `3 ≤ k ≤ n`).
-/
theorem degeneratesTo_iPadStruct_step {n k : ℕ} (hk3 : 3 ≤ k) :
    DegeneratesTo (iPadStruct n k) (iPadStruct n (k - 1)) := by
  let cₜ : ℂ → AlgStruct ℂ n := fun t p ↦
    if p.1 = p.2.1 ∧ p.1.val < k - 1 then
      if p.2.2.val = 0 then 1 else if p.2.2.val = 1 then Complex.I else 0
    else if p.1 = p.2.1 ∧ p.1.val = k - 1 then
      if p.2.2.val = 0 then t ^ 2 else if p.2.2.val = 1 then t ^ 2 * Complex.I else 0
    else 0
  refine degeneratesTo_of_diagonal_scaling
    (fun t i ↦ if i.val = k - 1 then t else 1)
    (fun t ht i ↦ by split_ifs <;> simp [ht]) cₜ (fun t _ i j m ↦ ?_) (fun i j m ↦ ?_)
  · by_cases hij : i = j
    · subst hij
      have h0k : 0 < k := by omega
      by_cases hm0 : m.val = 0
      · have hk0 : 0 ≠ k - 1 := by omega
        rcases lt_trichotomy i.val (k - 1) with hi | hi | hi
        · have hik : i.val < k := by omega
          have hine : i.val ≠ k - 1 := by omega
          simp [iPadStruct_apply, cₜ, hm0, hk0, hi, hik, hine]
        · simp [iPadStruct_apply, cₜ, hm0, hk0, hi, h0k]; ring
        · have hik : ¬i.val < k := by omega
          have hi1 : ¬i.val < k - 1 := by omega
          have hine : i.val ≠ k - 1 := by omega
          simp [iPadStruct_apply, cₜ, hm0, hk0, hi1, hik, hine]
      · by_cases hm1 : m.val = 1
        · have hk1 : 1 ≠ k - 1 := by omega
          rcases lt_trichotomy i.val (k - 1) with hi | hi | hi
          · have hik : i.val < k := by omega
            have hine : i.val ≠ k - 1 := by omega
            simp [iPadStruct_apply, cₜ, hm1, hk1, hi, hik, hine]
          · simp [iPadStruct_apply, cₜ, hm1, hk1, hi, h0k]; ring
          · have hik : ¬i.val < k := by omega
            have hi1 : ¬i.val < k - 1 := by omega
            have hine : i.val ≠ k - 1 := by omega
            simp [iPadStruct_apply, cₜ, hm1, hk1, hi1, hik, hine]
        · simp [iPadStruct_apply, cₜ, hm0, hm1]
    · simp [iPadStruct_apply, cₜ, hij]
  · simp only [cₜ, iPadStruct_apply]
    split_ifs
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_sq_zero
    · simpa using tendsto_sq_zero.mul_const Complex.I
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds

/-- `I_n` degenerates to `I_k ⊕ ℂ^{n-k}` for every `2 ≤ k ≤ n`. -/
theorem degeneratesTo_iAlgStruct_iPadStruct {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    DegeneratesTo (iAlgStruct n) (iPadStruct n k) := by
  induction h : n - k generalizing k with
  | zero =>
    have hkeq : k = n := by omega
    subst hkeq; rw [iAlgStruct_def]; exact DegeneratesTo.refl _
  | succ d ih =>
    have hstep := degeneratesTo_iPadStruct_step (n := n) (k := k + 1) (by omega)
    rw [Nat.add_sub_cancel] at hstep
    exact (ih (k := k + 1) (by omega) (by omega) (by omega)).trans hstep

/-- Degeneration `E_n → I_n` for `n ≥ 2` via a parametrized basis family. -/
theorem degeneratesTo_eAlgStruct_iAlgStruct {n : ℕ} (hn : 2 ≤ n) :
    DegeneratesTo (eAlgStruct n) (iAlgStruct n) := by
  let s2 : ℂ := (Real.sqrt 2 : ℂ)
  have hs2_sq : s2 ^ 2 = 2 := by
    simp only [s2]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hs2_ne : s2 ≠ 0 := fun h0 ↦ by
    have : (2 : ℂ) = 0 := by rw [← hs2_sq, h0]; ring
    norm_num at this
  let a : ℂ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 then 1 + t ^ 2 else if j.val = 1 then Complex.I else 0)
    else if i.val = 1 then
      (if j.val = 0 then Complex.I * (1 - t ^ 2) else if j.val = 1 then -1 else 0)
    else if i = j then s2 * t else 0
  let b : ℂ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ Matrix.of fun i j ↦
    if i.val = 0 then
      (if j.val = 0 then 1 / (2 * t ^ 2) else if j.val = 1 then Complex.I / (2 * t ^ 2) else 0)
    else if i.val = 1 then
      (if j.val = 0 then Complex.I * (1 - t ^ 2) / (2 * t ^ 2)
       else if j.val = 1 then -(1 + t ^ 2) / (2 * t ^ 2) else 0)
    else if i = j then (s2 * t)⁻¹ else 0
  let cₜ : ℂ → AlgStruct ℂ n := fun t p ↦
    let i := p.1; let j := p.2.1; let m := p.2.2
    if i.val = 0 ∧ j.val = 0 then
      if m.val = 0 then 1 + t ^ 2 / 2 else if m.val = 1 then (1 + t ^ 2 / 2) * Complex.I else 0
    else if i.val = 1 ∧ j.val = 1 then
      if m.val = 0 then 1 - t ^ 2 / 2 else if m.val = 1 then (1 - t ^ 2 / 2) * Complex.I else 0
    else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then
      if m.val = 0 then -Complex.I * t ^ 2 / 2 else if m.val = 1 then t ^ 2 / 2 else 0
    else if i = j then
      if m.val = 0 then 1 else if m.val = 1 then Complex.I else 0
    else 0
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hIsq : Complex.I ^ 2 = -1 := Complex.I_sq
  have hdet : ∀ t : ℂ, t ≠ 0 → (a t).det ≠ 0 := fun t ht ↦ by
    have hab : a t * b t = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hi0 : i.val = 0
      · rw [sum_fin_two_of_eq_zero hn _ (fun r hr0 hr1 ↦ by simp [a, hi0, hr0, hr1])]
        by_cases hj0 : j.val = 0
        · simp only [show i = j from Fin.ext (by omega), ↓reduceIte, a, b, Matrix.of_apply,
            hj0, one_ne_zero]
          field_simp [ht]; rw [hIsq]; ring
        · by_cases hj1 : j.val = 1
          · simp only [show i ≠ j from fun h ↦ hj0 (by rw [← h, hi0]), ↓reduceIte, a, b,
              Matrix.of_apply, hi0, hj1, one_ne_zero]
            field_simp [ht]; ring
          · simp [show i ≠ j from fun h ↦ hj0 (by rw [← h, hi0]), a, b, hi0, hj0, hj1]
      · by_cases hi1 : i.val = 1
        · rw [sum_fin_two_of_eq_zero hn _ (fun r hr0 hr1 ↦ by simp [a, hi1, hr0, hr1])]
          by_cases hj0 : j.val = 0
          · simp only [show i ≠ j from fun h ↦ hi0 (by rw [h, hj0]), ↓reduceIte, a, b,
              Matrix.of_apply, hi1, hj0, one_ne_zero]
            field_simp [ht]; ring
          · by_cases hj1 : j.val = 1
            · simp only [show i = j from Fin.ext (by omega), ↓reduceIte, a, b, Matrix.of_apply,
                hj1, one_ne_zero]
              field_simp [ht]; rw [hIsq]; ring
            · simp [show i ≠ j from fun h ↦ hj1 (by rw [← h, hi1]), a, b, hi1, hj0, hj1]
        · rw [Finset.sum_eq_single i]
          · by_cases hij : i = j
            · subst hij; simp only [↓reduceIte, a, b, Matrix.of_apply, hi0, hi1]
              exact mul_inv_cancel₀ (mul_ne_zero hs2_ne ht)
            · simp [hij, a, b, hi0, hi1]
          · intro r _ hri; simp [a, hi0, hi1, Ne.symm hri]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
    intro h0
    have h1 := congrArg Matrix.det hab
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hmul : ∀ t : ℂ, t ≠ 0 → ∀ i j : Fin n,
      (eAlgStruct n).toBilinMap (a t i) (a t j) = ∑ k : Fin n, cₜ t (i, j, k) • a t k := by
    intro t _ i j
    let e0 : Fin n := ⟨0, by omega⟩
    let e1 : Fin n := ⟨1, by omega⟩
    have ha0 (m : Fin n) : a t e0 m =
        if m.val = 0 then 1 + t ^ 2 else if m.val = 1 then Complex.I else 0 := by
      simp [a, e0]
    have ha1 (m : Fin n) : a t e1 m =
        if m.val = 0 then Complex.I * (1 - t ^ 2) else if m.val = 1 then -1 else 0 := by
      simp [a, e1]
    have hc0 : cₜ t (i, j, e0) =
        if i.val = 0 ∧ j.val = 0 then 1 + t ^ 2 / 2
        else if i.val = 1 ∧ j.val = 1 then 1 - t ^ 2 / 2
        else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then -Complex.I * t ^ 2 / 2
        else if i = j then 1 else 0 := by
      simp [cₜ, e0]
    have hc1 : cₜ t (i, j, e1) =
        if i.val = 0 ∧ j.val = 0 then (1 + t ^ 2 / 2) * Complex.I
        else if i.val = 1 ∧ j.val = 1 then (1 - t ^ 2 / 2) * Complex.I
        else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then t ^ 2 / 2
        else if i = j then Complex.I else 0 := by
      simp [cₜ, e1]
    have hdot (m : Fin n) : (eAlgStruct n).toBilinMap (a t i) (a t j) m =
        if m.val = 0 then ∑ r : Fin n, a t i r * a t j r else 0 := by
      rw [AlgStruct.toBilinMap_apply]
      by_cases hm : m.val = 0
      · simp only [hm, ↓reduceIte, eAlgStruct_apply, and_true]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_eq_single r]
        · simp
        · intro s _ hsr; simp [Ne.symm hsr]
        · intro hr; exact (hr (Finset.mem_univ r)).elim
      · simp [hm]
    have hrhs (m : Fin n) : (∑ k : Fin n, cₜ t (i, j, k) • a t k) m =
        cₜ t (i, j, e0) * a t e0 m + cₜ t (i, j, e1) * a t e1 m := by
      rw [Finset.sum_apply, sum_fin_two_of_eq_zero hn _ (fun r hr0 hr1 ↦ by
        simp [cₜ, hr0, hr1])]
      rfl
    ext m
    rw [hdot m, hrhs m, hc0, hc1, ha0, ha1]
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · rw [sum_fin_two_of_eq_zero hn _ (fun r hr0 hr1 ↦ by simp [a, hi0, hr0, hr1])]
      simp only [a, Matrix.of_apply, hi0, hj0, and_self, ↓reduceIte, one_ne_zero]
      by_cases hm0 : m.val = 0
      · simp only [hm0, ↓reduceIte]; linear_combination (1 - (1 + t ^ 2 / 2) * (1 - t ^ 2)) * hI
      · by_cases hm1 : m.val = 1
        · simp only [hm1, one_ne_zero, ↓reduceIte]; ring
        · simp [hm0, hm1]
    · by_cases hj1 : j.val = 1
      · rw [sum_fin_two_of_eq_zero hn _ (fun r hr0 hr1 ↦ by simp [a, hi0, hr0, hr1])]
        simp only [a, Matrix.of_apply, hi0, hj1, false_and, and_false, true_and, true_or,
          ↓reduceIte, one_ne_zero, zero_ne_one]
        by_cases hm0 : m.val = 0
        · simp only [hm0, ↓reduceIte]; ring
        · by_cases hm1 : m.val = 1
          · simp only [hm1, one_ne_zero, ↓reduceIte]; linear_combination (t ^ 2 / 2) * hI
          · simp [hm0, hm1]
      · have hsum0 : ∑ r : Fin n, a t i r * a t j r = 0 := Finset.sum_eq_zero fun r _ ↦ by
          by_cases hr0 : r.val = 0
          · simp [a, hi0, hj0, hj1, show j ≠ r from fun h ↦ hj0 (by rw [h, hr0])]
          · by_cases hr1 : r.val = 1
            · simp [a, hi0, hj0, hj1, show j ≠ r from fun h ↦ hj1 (by rw [h, hr1])]
            · simp [a, hi0, hr0, hr1]
        rw [hsum0]
        simp [hi0, hj0, hj1, show i ≠ j from fun h ↦ hj0 (by rw [← h, hi0])]
    · by_cases hi1 : i.val = 1
      · rw [sum_fin_two_of_eq_zero hn _ (fun r hr0 hr1 ↦ by simp [a, hi1, hr0, hr1])]
        simp only [a, Matrix.of_apply, hi1, hj0, false_and, true_and, or_true,
          ↓reduceIte, one_ne_zero, zero_ne_one]
        by_cases hm0 : m.val = 0
        · simp only [hm0, ↓reduceIte]; ring
        · by_cases hm1 : m.val = 1
          · simp only [hm1, one_ne_zero, ↓reduceIte]; linear_combination (t ^ 2 / 2) * hI
          · simp [hm0, hm1]
      · have hsum0 : ∑ r : Fin n, a t i r * a t j r = 0 := Finset.sum_eq_zero fun r _ ↦ by
          by_cases hr0 : r.val = 0
          · simp [a, hi0, hi1, show i ≠ r from fun h ↦ hi0 (by rw [h, hr0])]
          · by_cases hr1 : r.val = 1
            · simp [a, hi0, hi1, show i ≠ r from fun h ↦ hi1 (by rw [h, hr1])]
            · simp [a, hj0, hr0, hr1]
        rw [hsum0]
        simp [hi0, hi1, hj0, show i ≠ j from fun h ↦ hi0 (by rw [h, hj0])]
    · by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
      · rw [sum_fin_two_of_eq_zero hn _ (fun r hr0 hr1 ↦ by simp [a, hi1, hr0, hr1])]
        simp only [a, Matrix.of_apply, hi1, hj1, false_and, true_and, ↓reduceIte, one_ne_zero]
        by_cases hm0 : m.val = 0
        · simp only [hm0, ↓reduceIte]
          linear_combination ((1 - t ^ 2) ^ 2 - (1 - t ^ 2 / 2) * (1 - t ^ 2)) * hI
        · by_cases hm1 : m.val = 1
          · simp only [hm1, one_ne_zero, ↓reduceIte]; ring
          · simp [hm0, hm1]
      · have hsum0 : ∑ r : Fin n, a t i r * a t j r = 0 := Finset.sum_eq_zero fun r _ ↦ by
          by_cases hr0 : r.val = 0
          · simp [a, hj0, hj1, show j ≠ r from fun h ↦ hj0 (by rw [h, hr0])]
          · by_cases hr1 : r.val = 1
            · simp [a, hj0, hj1, show j ≠ r from fun h ↦ hj1 (by rw [h, hr1])]
            · simp [a, hi1, hr0, hr1]
        rw [hsum0]
        simp [hi1, hj0, hj1, show i ≠ j from fun h ↦ hj1 (by rw [← h, hi1])]
      · have hsum0 : ∑ r : Fin n, a t i r * a t j r = 0 := Finset.sum_eq_zero fun r _ ↦ by
          by_cases hr0 : r.val = 0
          · simp [a, hi0, hi1, show i ≠ r from fun h ↦ hi0 (by rw [h, hr0])]
          · by_cases hr1 : r.val = 1
            · simp [a, hi0, hi1, show i ≠ r from fun h ↦ hi1 (by rw [h, hr1])]
            · simp [a, hj1, hr0, hr1]
        rw [hsum0]
        simp [hi0, hi1, hj1, show i ≠ j from fun h ↦ hi1 (by rw [h, hj1])]
      · by_cases hij : i = j
        · subst hij
          rw [Finset.sum_eq_single i]
          · simp only [a, Matrix.of_apply, hi0, hi1, false_and, or_self, ↓reduceIte]
            by_cases hm0 : m.val = 0
            · simp only [hm0, ↓reduceIte]
              linear_combination t ^ 2 * hs2_sq - (1 - t ^ 2) * hI
            · by_cases hm1 : m.val = 1
              · simp only [hm1, one_ne_zero, ↓reduceIte]; ring
              · simp [hm0, hm1]
          · intro r _ hri; simp [a, hi0, hi1, Ne.symm hri]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        · have hsum0 : ∑ r : Fin n, a t i r * a t j r = 0 := Finset.sum_eq_zero fun r _ ↦ by
            by_cases hir : i = r
            · subst hir; simp [a, hi0, hi1, hj0, hj1, Ne.symm hij]
            · simp [a, hi0, hi1, hir]
          rw [hsum0]
          simp [hi0, hi1, hj0, hj1, hij]
  refine degeneratesTo_of_basisMul_tendsto hdet cₜ hmul fun i j m ↦ ?_
  have hcont : Continuous (fun t : ℂ ↦ cₜ t (i, j, m)) := by
    dsimp only [cₜ]
    split_ifs <;> fun_prop
  have hzero : cₜ 0 (i, j, m) = iAlgStruct n (i, j, m) := by
    simp only [cₜ, iAlgStruct_apply]
    by_cases hij : i = j
    · subst hij
      have h01 : ¬(i.val = 0 ∧ i.val = 1) ∧ ¬(i.val = 1 ∧ i.val = 0) := by omega
      simp only [h01.1, h01.2, or_self, ↓reduceIte]
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · by_cases hi1 : i.val = 1
        · simp [hi1]
        · simp [hi0, hi1]
    · have h00 : ¬(i.val = 0 ∧ j.val = 0) := fun h ↦ hij (Fin.ext (by omega))
      have h11 : ¬(i.val = 1 ∧ j.val = 1) := fun h ↦ hij (Fin.ext (by omega))
      simp [hij, h00, h11]
  rw [← hzero]
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Degeneration `E_n → N_n`. -/
theorem degeneratesTo_eAlgStruct_nilpGenericStruct (n : ℕ) :
    DegeneratesTo (eAlgStruct n) (nilpGenericStruct n) := by
  let cₜ : ℂ → AlgStruct ℂ n := fun t p ↦
    if p.1 = p.2.1 ∧ 0 < p.1.val ∧ p.2.2.val = 0 then 1
    else if p.1 = p.2.1 ∧ p.1.val = 0 ∧ p.2.2.val = 0 then t ^ 2 else 0
  refine degeneratesTo_of_diagonal_scaling
    (fun t i ↦ if i.val = 0 then t ^ 2 else t)
    (fun t ht i ↦ by split_ifs <;> simp [ht]) cₜ (fun t _ i j m ↦ ?_) (fun i j m ↦ ?_)
  · by_cases hij : i = j
    · subst hij
      by_cases hm : m.val = 0
      · by_cases hi : i.val = 0
        · simp [eAlgStruct_apply, cₜ, hi, hm]
        · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi
          simp [eAlgStruct_apply, cₜ, hi, hipos, hm]; ring
      · simp [eAlgStruct_apply, cₜ, hm]
    · simp [eAlgStruct_apply, cₜ, hij]
  · simp only [cₜ, nilpGenericStruct_apply]
    split_ifs
    · exact tendsto_const_nhds
    · exact tendsto_sq_zero
    · exact tendsto_const_nhds

/-- Degeneration `N_n → N_{n,r}` (in particular for `r ≤ n - 1`). -/
theorem degeneratesTo_nilpGenericStruct_nilpPadStruct (n r : ℕ) :
    DegeneratesTo (nilpGenericStruct n) (nilpPadStruct n r) := by
  let cₜ : ℂ → AlgStruct ℂ n := fun t p ↦
    if p.1 = p.2.1 ∧ 0 < p.1.val ∧ p.1.val ≤ r ∧ p.2.2.val = 0 then 1
    else if p.1 = p.2.1 ∧ r < p.1.val ∧ p.2.2.val = 0 then t ^ 2 else 0
  refine degeneratesTo_of_diagonal_scaling
    (fun t i ↦ if i.val ≤ r then 1 else t)
    (fun t ht i ↦ by split_ifs <;> simp [ht]) cₜ (fun t _ i j m ↦ ?_) (fun i j m ↦ ?_)
  · by_cases hij : i = j
    · subst hij
      by_cases hm : m.val = 0
      · by_cases hi0 : i.val = 0
        · simp [nilpGenericStruct_apply, cₜ, hi0, hm]
        · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
          by_cases hir : i.val ≤ r
          · simp [nilpGenericStruct_apply, cₜ, hipos, hir, hm]
          · have hri : r < i.val := by omega
            simp [nilpGenericStruct_apply, cₜ, hipos, hir, hri, hm]; ring
      · simp [nilpGenericStruct_apply, cₜ, hm]
    · simp [nilpGenericStruct_apply, cₜ, hij]
  · simp only [cₜ, nilpPadStruct_apply]
    split_ifs
    · exact tendsto_const_nhds
    · exact tendsto_sq_zero
    · exact tendsto_const_nhds

end Degenerations

/-! ### 2. Irreducibility and rigidity of `E^n` -/

section IrreducibilityAndRigidity

/-- The subvariety of nilpotent algebras in `varietyEn n` equals the Zariski closure of the orbit
of `N_n`. -/
theorem varietyEn_nilpotent_eq_zariskiClosure_orbit (n : ℕ) :
    {c ∈ varietyEn n | NonAssocAlgebra.IsNilpotent ℂ c.Alg} =
      MvPolynomial.zariskiClosure ℂ (orbit (nilpGenericStruct n)) := by
  have hcl : IsZariskiClosed {c ∈ varietyEn n | NonAssocAlgebra.IsNilpotent ℂ c.Alg} := by
    have heq : {c ∈ varietyEn n | NonAssocAlgebra.IsNilpotent ℂ c.Alg} =
        varietyEn n ∩ varietyOfIdentities n (nilpotentIdentities ℂ 2) := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_varietyOfIdentities_iff]
      refine and_congr_right fun hc ↦ ⟨fun hnilp ↦ ?_, fun hsat ↦ ?_⟩
      · obtain ⟨r, _, hiso⟩ := (varietyEn_isNilpotent_iff hc).mp hnilp
        obtain ⟨e⟩ := isomorphic_iff_nonempty_algEquiv.mp hiso
        rw [satisfiesIdentities_congr e, satisfiesIdentities_nilpotentIdentities_iff]
        intro w hw v
        have hbot := lowerPower_three_eq_bot_of_triple_zero (nilpPadStruct_triple_zero n r)
        have hmem : ∀ (u : FreeMagma (Fin 3)),
            FreeMagma.lift v u ∈ NonAssocAlgebra.lowerPower ℂ (nilpPadStruct n r).Alg
              (magmaWeight u) := fun u ↦ by
          induction u with
          | ih1 a => rw [magmaWeight_of, NonAssocAlgebra.lowerPower_one]; trivial
          | ih2 u₁ u₂ ih₁ ih₂ =>
            have hwpos : ∀ t : FreeMagma (Fin 3), 1 ≤ magmaWeight t := fun t ↦ by
              induction t with
              | ih1 _ => simp [magmaWeight_of]
              | ih2 _ _ h₁ h₂ => rw [magmaWeight_mul]; omega
            rw [map_mul, magmaWeight_mul]
            exact NonAssocAlgebra.mul_mem_lowerPower (hwpos u₁) (hwpos u₂) ih₁ ih₂
        have hmw : magmaWeight w = 3 := hw
        exact (Submodule.mem_bot ℂ).mp (hbot ▸ hmw ▸ hmem w)
      · rw [NonAssocAlgebra.isNilpotent_iff ℂ c.Alg]
        refine ⟨3, by omega, lowerPower_three_eq_bot_of_triple_zero fun x y z ↦ ?_⟩
        let v : Fin 3 → c.Alg := ![x, y, z]
        have hL := freeMagma_lift_eq_zero_of_nilpotent hsat
          ((FreeMagma.of (0 : Fin 3) * FreeMagma.of 1) * FreeMagma.of 2)
          (by simp [magmaWeight_mul, magmaWeight_of]) v
        have hR := freeMagma_lift_eq_zero_of_nilpotent hsat
          (FreeMagma.of (2 : Fin 3) * (FreeMagma.of 0 * FreeMagma.of 1))
          (by simp [magmaWeight_mul, magmaWeight_of]) v
        simpa [v] using And.intro hL hR
    rw [heq]
    have hInter := isZariskiClosed_sInter
      (A := {varietyEn n, varietyOfIdentities n (nilpotentIdentities ℂ 2)})
      (by rintro S (rfl | rfl)
          · exact isZariskiClosed_varietyEn n
          · exact isZariskiClosed_varietyOfIdentities n _)
    simpa [Set.sInter_pair] using hInter
  apply subset_antisymm
  · intro c ⟨hc, hnilp⟩
    obtain ⟨r, _, hiso⟩ := (varietyEn_isNilpotent_iff hc).mp hnilp
    exact degeneratesTo_def.mp
      ((degeneratesTo_nilpGenericStruct_nilpPadStruct n r).trans
        (DegeneratesTo.of_isomorphic hiso.symm))
  · refine hcl.closure_le_iff.mpr ?_
    rintro _ ⟨g, rfl⟩
    have hnilp : NonAssocAlgebra.IsNilpotent ℂ (nilpGenericStruct n).Alg := by
      rw [nilpGenericStruct_def]
      exact isNilpotent_nilpPadStruct n (n - 1)
    exact ⟨(isInvariant_varietyEn n g _).mpr (nilpGenericStruct_mem_varietyEn n),
      (NonAssocAlgebra.isNilpotent_congr (conjActionAlgEquiv g (nilpGenericStruct n))).mp hnilp⟩

/-- The nilpotent subvariety of `varietyEn n` is irreducible in the Zariski topology. -/
theorem isIrreducible_varietyEn_nilpotent (n : ℕ) :
    @IsIrreducible _ (zariskiTopology ℂ n)
      {c ∈ varietyEn n | NonAssocAlgebra.IsNilpotent ℂ c.Alg} := by
  rw [varietyEn_nilpotent_eq_zariskiClosure_orbit]
  exact isIrreducible_zariskiClosure_orbit (nilpGenericStruct n)

/-- Every algebra `c ∈ varietyEn n` is a degeneration of `eAlgStruct n`. -/
theorem degeneratesTo_eAlgStruct_of_mem_varietyEn {n : ℕ} {c : AlgStruct ℂ n}
    (hc : c ∈ varietyEn n) : DegeneratesTo (eAlgStruct n) c := by
  rcases varietyEn_classification hc with
    ⟨r, _, hiso⟩ | ⟨k, hk1, hkn, hiso⟩ | ⟨k, hk2, hkn, hiso⟩
  · exact ((degeneratesTo_eAlgStruct_nilpGenericStruct n).trans
      (degeneratesTo_nilpGenericStruct_nilpPadStruct n r)).trans
      (DegeneratesTo.of_isomorphic hiso.symm)
  · exact (degeneratesTo_eAlgStruct_ePadStruct hk1 hkn).trans
      (DegeneratesTo.of_isomorphic hiso.symm)
  · exact ((degeneratesTo_eAlgStruct_iAlgStruct (by omega)).trans
      (degeneratesTo_iAlgStruct_iPadStruct hk2 hkn)).trans
      (DegeneratesTo.of_isomorphic hiso.symm)

/-- The variety `varietyEn n` equals the Zariski closure of the `GL_n(ℂ)`-orbit of `eAlgStruct n`.
-/
theorem varietyEn_eq_zariskiClosure_orbit (n : ℕ) :
    varietyEn n = MvPolynomial.zariskiClosure ℂ (orbit (eAlgStruct n)) := by
  apply subset_antisymm
  · intro c hc; exact degeneratesTo_def.mp (degeneratesTo_eAlgStruct_of_mem_varietyEn hc)
  · refine (isZariskiClosed_varietyEn n).closure_le_iff.mpr ?_
    rintro _ ⟨g, rfl⟩
    exact (isInvariant_varietyEn n g _).mpr (eAlgStruct_mem_varietyEn n)

/-- The variety `varietyEn n` is irreducible in the Zariski topology. -/
theorem isIrreducible_varietyEn (n : ℕ) :
    @IsIrreducible _ (zariskiTopology ℂ n) (varietyEn n) := by
  rw [varietyEn_eq_zariskiClosure_orbit]
  exact isIrreducible_zariskiClosure_orbit (eAlgStruct n)

/-- The algebra `E_n` (`eAlgStruct n`) is rigid in `varietyEn n`. -/
theorem isRigidIn_varietyEn_eAlgStruct (n : ℕ) :
    IsRigidIn (varietyEn n) (eAlgStruct n) := by
  rw [isRigidIn_iff_zariskiClosure_orbit_mem_irreducibleComponentsIn_of_isLocallyClosed
    (isZariskiClosed_varietyEn n) (fun g c hc ↦ (isInvariant_varietyEn n g c).mpr hc)
    (eAlgStruct_mem_varietyEn n) (isLocallyClosed_orbit (eAlgStruct n))]
  rw [mem_irreducibleComponentsIn_iff, ← varietyEn_eq_zariskiClosure_orbit n]
  exact ⟨⟨subset_rfl, isIrreducible_varietyEn n⟩, fun _ hW _ ↦ hW.1⟩

end IrreducibilityAndRigidity

end Papers.arxiv_2303_00862
