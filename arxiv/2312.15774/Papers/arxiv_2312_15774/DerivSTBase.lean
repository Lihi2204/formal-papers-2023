module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v2),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15774.IntersectionST

import Mathlib.Tactic

/-!
# Base Identities for `(T, S)` Cavity Derivatives

This module provides the last-spin two-factor evaluations, canonical factor list `stFactors`,
`replicaSign` finite-sum identities, and `stInterCorrection` single- and pair-hit sum
evaluations needed for Lemmas `derivative T` and `derivative S` in Section 4.3 of
Sheng–Wu (`arXiv:2312.15774v2`).

## Main declarations

- `nu0_basisLastSpinFactor_t_t`, `nu0_basisLastSpinFactor_t_s`,
  `nu0_basisLastSpinFactor_s_t`, `nu0_basisLastSpinFactor_s_s`: two-factor last-spin
  evaluations on disjoint fresh replicas.
- `stFactors`, `countT_stFactors`, `countS_stFactors`: canonical `(a, b)` factor list.
- `stInterCorrection_eq_sum`, `sum_factorHits_single`, `sum_pairHit_offdiag`: finite-sum
  identities for cavity-derivative intersection corrections.

## Source correspondence

- `main.tex` (`arXiv:2312.15774v2`): Section 4.3
  (`\label{derivative T}`, `\label{derivative S}`).
-/

public section

open Finset Filter
open scoped BigOperators

namespace Papers.arxiv_2312_15774

/-! ### 1. Last-Spin `nu0Fixed` Evaluations and `stFactors` -/

private noncomputable def spinEmb1 {m : ℕ} (x₀ : Fin m) : Fin 1 ↪ Fin m where
  toFun _ := x₀
  inj' i j _ := Subsingleton.elim i j

@[simp]
private lemma spinEmb1_apply {m : ℕ} (x₀ : Fin m) (i : Fin 1) : spinEmb1 x₀ i = x₀ := rfl

private noncomputable def spinEmb2 {m : ℕ} {x₀ x₁ : Fin m} (h01 : x₀ ≠ x₁) : Fin 2 ↪ Fin m where
  toFun := ![x₀, x₁]
  inj' i j h := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (h01 h)
    · exact False.elim (h01 h.symm)
    · rfl

@[simp]
private lemma spinEmb2_zero {m : ℕ} {x₀ x₁ : Fin m} (h01 : x₀ ≠ x₁) :
    spinEmb2 h01 0 = x₀ := rfl

@[simp]
private lemma spinEmb2_one {m : ℕ} {x₀ x₁ : Fin m} (h01 : x₀ ≠ x₁) :
    spinEmb2 h01 1 = x₁ := rfl

private noncomputable def spinEmb3 {m : ℕ} {x₀ x₁ x₂ : Fin m} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂)
    (h12 : x₁ ≠ x₂) : Fin 3 ↪ Fin m where
  toFun := ![x₀, x₁, x₂]
  inj' i j h := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (h01 h)
    · exact False.elim (h02 h)
    · exact False.elim (h01 h.symm)
    · rfl
    · exact False.elim (h12 h)
    · exact False.elim (h02 h.symm)
    · exact False.elim (h12 h.symm)
    · rfl

@[simp]
private lemma spinEmb3_zero {m : ℕ} {x₀ x₁ x₂ : Fin m}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) : spinEmb3 h01 h02 h12 0 = x₀ := rfl

@[simp]
private lemma spinEmb3_one {m : ℕ} {x₀ x₁ x₂ : Fin m}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) : spinEmb3 h01 h02 h12 1 = x₁ := rfl

@[simp]
private lemma spinEmb3_two {m : ℕ} {x₀ x₁ x₂ : Fin m}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) : spinEmb3 h01 h02 h12 2 = x₂ := rfl

private noncomputable def spinEmb4 {m : ℕ} {x₀ x₁ x₂ x₃ : Fin m} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂)
    (h03 : x₀ ≠ x₃) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) : Fin 4 ↪ Fin m where
  toFun := ![x₀, x₁, x₂, x₃]
  inj' i j h := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (h01 h)
    · exact False.elim (h02 h)
    · exact False.elim (h03 h)
    · exact False.elim (h01 h.symm)
    · rfl
    · exact False.elim (h12 h)
    · exact False.elim (h13 h)
    · exact False.elim (h02 h.symm)
    · exact False.elim (h12 h.symm)
    · rfl
    · exact False.elim (h23 h)
    · exact False.elim (h03 h.symm)
    · exact False.elim (h13 h.symm)
    · exact False.elim (h23 h.symm)
    · rfl

@[simp]
private lemma spinEmb4_zero {m : ℕ} {x₀ x₁ x₂ x₃ : Fin m} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂)
    (h03 : x₀ ≠ x₃) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    spinEmb4 h01 h02 h03 h12 h13 h23 0 = x₀ := rfl

@[simp]
private lemma spinEmb4_one {m : ℕ} {x₀ x₁ x₂ x₃ : Fin m} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂)
    (h03 : x₀ ≠ x₃) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    spinEmb4 h01 h02 h03 h12 h13 h23 1 = x₁ := rfl

@[simp]
private lemma spinEmb4_two {m : ℕ} {x₀ x₁ x₂ x₃ : Fin m} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂)
    (h03 : x₀ ≠ x₃) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    spinEmb4 h01 h02 h03 h12 h13 h23 2 = x₂ := rfl

@[simp]
private lemma spinEmb4_three {m : ℕ} {x₀ x₁ x₂ x₃ : Fin m} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂)
    (h03 : x₀ ≠ x₃) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    spinEmb4 h01 h02 h03 h12 h13 h23 3 = x₃ := rfl

private lemma nu0Fixed_reindex {S m n : ℕ} (β D h : ℝ) (e : Fin m ↪ Fin n)
    (F : (Fin m → Spin S) → ℝ) :
    nu0Fixed β D h (fun s ↦ F (s ∘ e)) = nu0Fixed β D h F := by
  simp only [nu0Fixed_def, nu0Single_reindex]

private lemma nu0Fixed_congr_reindex {S m n : ℕ} (β D h : ℝ) (e : Fin m ↪ Fin n)
    {F₁ : (Fin n → Spin S) → ℝ} {F₂ : (Fin m → Spin S) → ℝ}
    (hF : ∀ s, F₁ s = F₂ (s ∘ e)) :
    nu0Fixed β D h F₁ = nu0Fixed β D h F₂ := by
  rw [show F₁ = fun s ↦ F₂ (s ∘ e) from funext hF]
  exact nu0Fixed_reindex β D h e F₂

private lemma nu0Fixed_t_eq_zero {S : ℕ} {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β)
    (hβ : β < betaTilde S) :
    nu0Fixed (S := S) β D h
      (fun s : Fin 2 → Spin S ↦ (s 0).toReal * (s 1).toReal - fixedPointQ S β D h) = 0 := by
  have h0 := nu0_basisLastSpinFactor_eq_zero (N := 1) (S := S) (n := 0) (m := 2)
    Nat.le.refl D h hβ0 hβ (Fin.castAddEmb 2) .t (r₁ := 0) (r₂ := 1)
    (by decide) (by simp) (by simp)
  have h1 := nu0_lastSpin_eq (N := 1) (S := S) (n := 2) Nat.le.refl β D h
    (fun s : Fin 2 → Spin S ↦ (s 0).toReal * (s 1).toReal - fixedPointQ S β D h)
  rw [← h1]; convert h0 using 2; ext σ
  simp [basisLastSpinFactor_t, lastSpinProd_def, lastSpin_def, lastSiteIdx_def]

private lemma nu0Fixed_s_eq_zero {S : ℕ} {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β)
    (hβ : β < betaTilde S) :
    nu0Fixed (S := S) β D h
      (fun s : Fin 1 → Spin S ↦ (s 0).toReal ^ 2 - fixedPointP S β D h) = 0 := by
  have h0 := nu0_basisLastSpinFactor_eq_zero (N := 1) (S := S) (n := 0) (m := 2)
    Nat.le.refl D h hβ0 hβ (Fin.castAddEmb 2) .s (r₁ := 0) (r₂ := 1)
    (by decide) (by simp) (by simp)
  have h1 := nu0_lastSpin_eq (N := 1) (S := S) (n := 2) Nat.le.refl β D h
    (fun s : Fin 2 → Spin S ↦ (s 0).toReal ^ 2 - fixedPointP S β D h)
  have h2 : nu0Fixed (S := S) β D h
      (fun s : Fin 1 → Spin S ↦ (s 0).toReal ^ 2 - fixedPointP S β D h) =
      nu0Fixed (S := S) β D h
        (fun s : Fin 2 → Spin S ↦ (s 0).toReal ^ 2 - fixedPointP S β D h) :=
    (nu0Fixed_congr_reindex β D h (spinEmb1 (0 : Fin 2)) fun s ↦ by simp).symm
  rw [h2, ← h1]; convert h0 using 2; ext σ
  simp [basisLastSpinFactor_s, lastSpinProd_def, lastSpin_def, lastSiteIdx_def, sq]

/-- Single-spin coupling coefficient arising when multiplying `T`-factor last spins
by `s_a s_b` under `nu0Fixed`. -/
noncomputable def coeffT (S : ℕ) (β D h : ℝ) {m : ℕ} (j₁ j₂ a b : Fin m) : ℝ :=
  if a = b then
    constI5 S β D h + if a = j₁ ∨ a = j₂ then constE S β D h else 0
  else
    constI3 S β D h +
      if (a = j₁ ∧ b = j₂) ∨ (a = j₂ ∧ b = j₁) then constF S β D h + constG S β D h
      else if a = j₁ ∨ a = j₂ ∨ b = j₁ ∨ b = j₂ then constG S β D h else 0

/-- Unfolding lemma for `coeffT`. -/
theorem coeffT_def (S : ℕ) (β D h : ℝ) {m : ℕ} (j₁ j₂ a b : Fin m) :
    coeffT S β D h j₁ j₂ a b =
      if a = b then
        constI5 S β D h + if a = j₁ ∨ a = j₂ then constE S β D h else 0
      else
        constI3 S β D h +
          if (a = j₁ ∧ b = j₂) ∨ (a = j₂ ∧ b = j₁) then constF S β D h + constG S β D h
          else if a = j₁ ∨ a = j₂ ∨ b = j₁ ∨ b = j₂ then constG S β D h else 0 := by rfl

/-- Single-spin coupling coefficient arising when multiplying `S`-factor last spins
by `s_a s_b` under `nu0Fixed`. -/
noncomputable def coeffS (S : ℕ) (β D h : ℝ) {m : ℕ} (j₁ a b : Fin m) : ℝ :=
  if a = b then
    constK4 S β D h + if a = j₁ then constD S β D h else 0
  else
    constK3 S β D h + if a = j₁ ∨ b = j₁ then constE S β D h else 0

/-- Unfolding lemma for `coeffS`. -/
theorem coeffS_def (S : ℕ) (β D h : ℝ) {m : ℕ} (j₁ a b : Fin m) :
    coeffS S β D h j₁ a b =
      if a = b then
        constK4 S β D h + if a = j₁ then constD S β D h else 0
      else
        constK3 S β D h + if a = j₁ ∨ b = j₁ then constE S β D h else 0 := by rfl

/-- Evaluation of `((s j₁) * (s j₂) - q) * ((s a) * (s b))` under `nu0Fixed`. -/
theorem nu0Fixed_t_mul {S m : ℕ} (β D h : ℝ) {j₁ j₂ a b : Fin m} (hj : j₁ ≠ j₂) :
    nu0Fixed (S := S) β D h (fun s ↦
        ((s j₁).toReal * (s j₂).toReal - fixedPointQ S β D h) *
          ((s a).toReal * (s b).toReal)) =
      coeffT S β D h j₁ j₂ a b := by
  have hcl := claim_constants_ST S β D h
  rw [coeffT_def]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    by_cases ha1 : a = j₁
    · subst ha1
      simp only [true_or, ↓reduceIte, ← hcl.2.2.1, add_sub_cancel]
      rw [constI4_def]
      exact nu0Fixed_congr_reindex β D h (spinEmb2 hj) fun s ↦ by
        simp only [Function.comp_apply, spinEmb2_zero, spinEmb2_one, sq]
    · by_cases ha2 : a = j₂
      · subst ha2
        simp only [or_true, ↓reduceIte, ← hcl.2.2.1, add_sub_cancel]
        rw [constI4_def]
        exact nu0Fixed_congr_reindex β D h (spinEmb2 hj.symm) fun s ↦ by
          simp only [Function.comp_apply, spinEmb2_zero, spinEmb2_one, sq]; ring
      · simp only [ha1, ha2, or_self, ↓reduceIte, add_zero]
        rw [constI5_def]
        exact nu0Fixed_congr_reindex β D h (spinEmb3 hj (Ne.symm ha1) (Ne.symm ha2))
          fun s ↦ by simp only [Function.comp_apply, spinEmb3_zero, spinEmb3_one, spinEmb3_two, sq]
  · simp only [hab, ↓reduceIte]
    by_cases hpair : (a = j₁ ∧ b = j₂) ∨ (a = j₂ ∧ b = j₁)
    · simp only [hpair, ↓reduceIte]
      have hid : constI3 S β D h + (constF S β D h + constG S β D h) = constI1 S β D h := by
        linarith [hcl.1, hcl.2.1]
      rw [hid, constI1_def]
      exact nu0Fixed_congr_reindex β D h (spinEmb2 hj) fun s ↦ by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [Function.comp_apply, spinEmb2_zero, spinEmb2_one]
        · simp only [Function.comp_apply, spinEmb2_zero, spinEmb2_one]; ring
    · simp only [hpair, ↓reduceIte]
      have hG : constI3 S β D h + constG S β D h = constI2 S β D h := by linarith [hcl.2.1]
      by_cases ha1 : a = j₁
      · subst ha1; have hb2 : b ≠ j₂ := fun h0 ↦ hpair (Or.inl ⟨rfl, h0⟩)
        simp only [true_or, ↓reduceIte, hG]
        rw [constI2_def]
        exact nu0Fixed_congr_reindex β D h (spinEmb3 hj hab hb2.symm) fun s ↦ by
          simp only [Function.comp_apply, spinEmb3_zero, spinEmb3_one, spinEmb3_two]
      · by_cases ha2 : a = j₂
        · subst ha2; have hb1 : b ≠ j₁ := fun h0 ↦ hpair (Or.inr ⟨rfl, h0⟩)
          simp only [or_true, true_or, ↓reduceIte, hG]
          rw [constI2_def]
          exact nu0Fixed_congr_reindex β D h (spinEmb3 hj.symm hab hb1.symm) fun s ↦ by
            simp only [Function.comp_apply, spinEmb3_zero, spinEmb3_one, spinEmb3_two]; ring
        · by_cases hb1 : b = j₁
          · subst hb1; simp only [or_true, true_or, ↓reduceIte, hG]
            rw [constI2_def]
            exact nu0Fixed_congr_reindex β D h (spinEmb3 hj (Ne.symm ha1) (Ne.symm ha2))
              fun s ↦ by
                simp only [Function.comp_apply, spinEmb3_zero, spinEmb3_one, spinEmb3_two]; ring
          · by_cases hb2 : b = j₂
            · subst hb2; simp only [or_true, ↓reduceIte, hG]
              rw [constI2_def]
              exact nu0Fixed_congr_reindex β D h (spinEmb3 hj.symm (Ne.symm ha2) (Ne.symm ha1))
                fun s ↦ by
                  simp only [Function.comp_apply, spinEmb3_zero, spinEmb3_one, spinEmb3_two]; ring
            · simp only [ha1, ha2, hb1, hb2, or_self, ↓reduceIte, add_zero]
              rw [constI3_def]
              exact nu0Fixed_congr_reindex β D h
                (spinEmb4 hj (Ne.symm ha1) (Ne.symm hb1) (Ne.symm ha2) (Ne.symm hb2) hab)
                fun s ↦ by
                  simp only [Function.comp_apply, spinEmb4_zero, spinEmb4_one, spinEmb4_two,
                    spinEmb4_three]

/-- Evaluation of `((s j₁)^2 - p) * ((s a) * (s b))` under `nu0Fixed`. -/
theorem nu0Fixed_s_mul {S m : ℕ} (β D h : ℝ) (j₁ a b : Fin m) :
    nu0Fixed (S := S) β D h (fun s ↦
        ((s j₁).toReal ^ 2 - fixedPointP S β D h) * ((s a).toReal * (s b).toReal)) =
      coeffS S β D h j₁ a b := by
  have hcl := claim_constants_ST S β D h
  rw [coeffS_def]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]
    by_cases ha1 : a = j₁
    · subst ha1
      simp only [↓reduceIte, ← hcl.2.2.2.2, add_sub_cancel]
      rw [constK2_def]
      exact nu0Fixed_congr_reindex β D h (spinEmb1 a) fun s ↦ by
        simp only [Function.comp_apply, spinEmb1_apply, sq]
    · simp only [ha1, ↓reduceIte, add_zero]
      rw [constK4_def]
      exact nu0Fixed_congr_reindex β D h (spinEmb2 (Ne.symm ha1)) fun s ↦ by
        simp only [Function.comp_apply, spinEmb2_zero, spinEmb2_one, sq]
  · simp only [hab, ↓reduceIte]
    by_cases ha1 : a = j₁
    · subst ha1
      simp only [true_or, ↓reduceIte, ← hcl.2.2.2.1, add_sub_cancel]
      rw [constK1_def]
      exact nu0Fixed_congr_reindex β D h (spinEmb2 hab) fun s ↦ by
        simp only [Function.comp_apply, spinEmb2_zero, spinEmb2_one]
    · by_cases hb1 : b = j₁
      · subst hb1
        simp only [or_true, ↓reduceIte, ← hcl.2.2.2.1, add_sub_cancel]
        rw [constK1_def]
        exact nu0Fixed_congr_reindex β D h (spinEmb2 (Ne.symm ha1)) fun s ↦ by
          simp only [Function.comp_apply, spinEmb2_zero, spinEmb2_one]; ring
      · simp only [ha1, hb1, or_self, ↓reduceIte, add_zero]
        rw [constK3_def]
        exact nu0Fixed_congr_reindex β D h (spinEmb3 (Ne.symm ha1) (Ne.symm hb1) hab)
          fun s ↦ by simp only [Function.comp_apply, spinEmb3_zero, spinEmb3_one, spinEmb3_two]

private lemma nu0Fixed_sub {S n : ℕ} (β D h : ℝ) (F₁ F₂ : (Fin n → Spin S) → ℝ) :
    nu0Fixed β D h (fun s ↦ F₁ s - F₂ s) = nu0Fixed β D h F₁ - nu0Fixed β D h F₂ := by
  simp only [nu0Fixed_def, nu0Single_sub]

private lemma nu0Fixed_const_mul {S n : ℕ} (β D h c : ℝ) (F : (Fin n → Spin S) → ℝ) :
    nu0Fixed β D h (fun s ↦ c * F s) = c * nu0Fixed β D h F := by
  simp only [nu0Fixed_def, nu0Single_const_mul]

/-- Two-factor last-spin evaluation for disjoint `.t` factors under `nu0`. -/
theorem nu0_basisLastSpinFactor_t_t {N S n m : ℕ} (hN : 1 ≤ N) {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (e : Fin n ↪ Fin m)
    {j₁ j₂ u₁ u₂ : Fin m} (hj : j₁ ≠ j₂) (hu : u₁ ≠ u₂)
    (hju1 : j₁ ≠ u₁) (hju2 : j₁ ≠ u₂) (hju3 : j₂ ≠ u₁) (hju4 : j₂ ≠ u₂) :
    nu0 (N := N) (S := S) hN β D h (fun σ ↦
        basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h) e .t j₁ j₂ σ *
          basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h) e .t u₁ u₂ σ) =
      constI3 S β D h := by
  let q := fixedPointQ S β D h
  have h0 : nu0 (N := N) (S := S) hN β D h (fun σ ↦
      basisLastSpinFactor hN (fixedPointP S β D h) q e .t j₁ j₂ σ *
        basisLastSpinFactor hN (fixedPointP S β D h) q e .t u₁ u₂ σ) =
      nu0Fixed β D h (fun s : Fin m → Spin S ↦
        ((s j₁).toReal * (s j₂).toReal - q) * ((s u₁).toReal * (s u₂).toReal - q)) := by
    rw [← nu0_lastSpin_eq hN β D h]
    congr 1; ext σ; simp [basisLastSpinFactor_t, lastSpinProd_def, lastSpin_def, lastSiteIdx_def]
  rw [h0]
  have hsub : (fun s : Fin m → Spin S ↦
      ((s j₁).toReal * (s j₂).toReal - q) * ((s u₁).toReal * (s u₂).toReal - q)) =
      fun s ↦ ((s j₁).toReal * (s j₂).toReal - q) * ((s u₁).toReal * (s u₂).toReal) -
        q * ((s j₁).toReal * (s j₂).toReal - q) := funext fun _ ↦ by ring
  rw [hsub, nu0Fixed_sub, nu0Fixed_const_mul, nu0Fixed_t_mul β D h hj]
  have hz : nu0Fixed (S := S) β D h (fun s : Fin m → Spin S ↦ (s j₁).toReal * (s j₂).toReal - q) =
      0 :=
    (nu0Fixed_congr_reindex β D h (spinEmb2 hj) fun s ↦ by simp [q]).trans
      (nu0Fixed_t_eq_zero D h hβ0 hβ)
  rw [hz, mul_zero, sub_zero]
  simp [coeffT, hu, hju1.symm, hju2.symm, hju3.symm, hju4.symm]

/-- Two-factor last-spin evaluation for disjoint `.t` and `.s` factors under `nu0`. -/
theorem nu0_basisLastSpinFactor_t_s {N S n m : ℕ} (hN : 1 ≤ N) {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (e : Fin n ↪ Fin m)
    {j₁ j₂ u₁ u₂ : Fin m} (hj : j₁ ≠ j₂) (hju1 : j₁ ≠ u₁) (hju2 : j₂ ≠ u₁) :
    nu0 (N := N) (S := S) hN β D h (fun σ ↦
        basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h) e .t j₁ j₂ σ *
          basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h) e .s u₁ u₂ σ) =
      constI5 S β D h := by
  let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  have h0 : nu0 (N := N) (S := S) hN β D h (fun σ ↦
      basisLastSpinFactor hN p q e .t j₁ j₂ σ *
        basisLastSpinFactor hN p q e .s u₁ u₂ σ) =
      nu0Fixed β D h (fun s : Fin m → Spin S ↦
        ((s j₁).toReal * (s j₂).toReal - q) * ((s u₁).toReal ^ 2 - p)) := by
    rw [← nu0_lastSpin_eq hN β D h]
    congr 1; ext σ
    simp [basisLastSpinFactor_t, basisLastSpinFactor_s, lastSpinProd_def, lastSpin_def,
      lastSiteIdx_def, sq]
  rw [h0]
  have hsub : (fun s : Fin m → Spin S ↦
      ((s j₁).toReal * (s j₂).toReal - q) * ((s u₁).toReal ^ 2 - p)) =
      fun s ↦ ((s j₁).toReal * (s j₂).toReal - q) * ((s u₁).toReal * (s u₁).toReal) -
        p * ((s j₁).toReal * (s j₂).toReal - q) := funext fun _ ↦ by ring
  rw [hsub, nu0Fixed_sub, nu0Fixed_const_mul, nu0Fixed_t_mul β D h hj]
  have hz : nu0Fixed (S := S) β D h (fun s : Fin m → Spin S ↦ (s j₁).toReal * (s j₂).toReal - q) =
      0 :=
    (nu0Fixed_congr_reindex β D h (spinEmb2 hj) fun s ↦ by simp [q]).trans
      (nu0Fixed_t_eq_zero D h hβ0 hβ)
  rw [hz, mul_zero, sub_zero]
  simp [coeffT, hju1.symm, hju2.symm]

/-- Two-factor last-spin evaluation for disjoint `.s` and `.t` factors under `nu0`. -/
theorem nu0_basisLastSpinFactor_s_t {N S n m : ℕ} (hN : 1 ≤ N) {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (e : Fin n ↪ Fin m)
    {j₁ j₂ u₁ u₂ : Fin m} (hu : u₁ ≠ u₂) (hju1 : j₁ ≠ u₁) (hju2 : j₁ ≠ u₂) :
    nu0 (N := N) (S := S) hN β D h (fun σ ↦
        basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h) e .s j₁ j₂ σ *
          basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h) e .t u₁ u₂ σ) =
      constK3 S β D h := by
  let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  have h0 : nu0 (N := N) (S := S) hN β D h (fun σ ↦
      basisLastSpinFactor hN p q e .s j₁ j₂ σ *
        basisLastSpinFactor hN p q e .t u₁ u₂ σ) =
      nu0Fixed β D h (fun s : Fin m → Spin S ↦
        ((s j₁).toReal ^ 2 - p) * ((s u₁).toReal * (s u₂).toReal - q)) := by
    rw [← nu0_lastSpin_eq hN β D h]
    congr 1; ext σ
    simp [basisLastSpinFactor_t, basisLastSpinFactor_s, lastSpinProd_def, lastSpin_def,
      lastSiteIdx_def, sq]
  rw [h0]
  have hsub : (fun s : Fin m → Spin S ↦
      ((s j₁).toReal ^ 2 - p) * ((s u₁).toReal * (s u₂).toReal - q)) =
      fun s ↦ ((s j₁).toReal ^ 2 - p) * ((s u₁).toReal * (s u₂).toReal) -
        q * ((s j₁).toReal ^ 2 - p) := funext fun _ ↦ by ring
  rw [hsub, nu0Fixed_sub, nu0Fixed_const_mul, nu0Fixed_s_mul β D h j₁]
  have hz : nu0Fixed (S := S) β D h (fun s : Fin m → Spin S ↦ (s j₁).toReal ^ 2 - p) = 0 :=
    (nu0Fixed_congr_reindex β D h (spinEmb1 j₁) fun s ↦ by simp [p]).trans
      (nu0Fixed_s_eq_zero D h hβ0 hβ)
  rw [hz, mul_zero, sub_zero]
  simp [coeffS, hu, hju1.symm, hju2.symm]

/-- Two-factor last-spin evaluation for disjoint `.s` factors under `nu0`. -/
theorem nu0_basisLastSpinFactor_s_s {N S n m : ℕ} (hN : 1 ≤ N) {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (e : Fin n ↪ Fin m)
    {j₁ j₂ u₁ u₂ : Fin m} (hju : j₁ ≠ u₁) :
    nu0 (N := N) (S := S) hN β D h (fun σ ↦
        basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h) e .s j₁ j₂ σ *
          basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h) e .s u₁ u₂ σ) =
      constK4 S β D h := by
  let p := fixedPointP S β D h
  have h0 : nu0 (N := N) (S := S) hN β D h (fun σ ↦
      basisLastSpinFactor hN p (fixedPointQ S β D h) e .s j₁ j₂ σ *
        basisLastSpinFactor hN p (fixedPointQ S β D h) e .s u₁ u₂ σ) =
      nu0Fixed β D h (fun s : Fin m → Spin S ↦
        ((s j₁).toReal ^ 2 - p) * ((s u₁).toReal ^ 2 - p)) := by
    rw [← nu0_lastSpin_eq hN β D h]
    congr 1; ext σ
    simp [basisLastSpinFactor_s, lastSpinProd_def, lastSpin_def, lastSiteIdx_def, sq]
  rw [h0]
  have hsub : (fun s : Fin m → Spin S ↦
      ((s j₁).toReal ^ 2 - p) * ((s u₁).toReal ^ 2 - p)) =
      fun s ↦ ((s j₁).toReal ^ 2 - p) * ((s u₁).toReal * (s u₁).toReal) -
        p * ((s j₁).toReal ^ 2 - p) := funext fun _ ↦ by ring
  rw [hsub, nu0Fixed_sub, nu0Fixed_const_mul, nu0Fixed_s_mul β D h j₁]
  have hz : nu0Fixed (S := S) β D h (fun s : Fin m → Spin S ↦ (s j₁).toReal ^ 2 - p) = 0 :=
    (nu0Fixed_congr_reindex β D h (spinEmb1 j₁) fun s ↦ by simp [p]).trans
      (nu0Fixed_s_eq_zero D h hβ0 hβ)
  rw [hz, mul_zero, sub_zero]
  simp [coeffS, hju.symm]

/-- Canonical factor list containing `a` `.t` indices followed by `b` `.s` indices. -/
def stFactors (a b : ℕ) : List (BasisIdx 0) :=
  List.replicate a .t ++ List.replicate b .s

theorem stFactors_length (a b : ℕ) : (stFactors a b).length = a + b := by
  simp [stFactors]

theorem stFactors_get_lt {a b : ℕ} {i : Fin (stFactors a b).length} (hi : i.1 < a) :
    (stFactors a b).get i = .t := by
  have hlen : i.1 < (List.replicate a (BasisIdx.t : BasisIdx 0)).length := by simp [hi]
  rw [List.get_eq_getElem]
  simp only [stFactors, List.getElem_append_left hlen, List.getElem_replicate]

theorem stFactors_get_ge {a b : ℕ} {i : Fin (stFactors a b).length} (hi : a ≤ i.1) :
    (stFactors a b).get i = .s := by
  have hlen : (List.replicate a (BasisIdx.t : BasisIdx 0)).length ≤ i.1 := by simp [hi]
  rw [List.get_eq_getElem]
  simp only [stFactors, List.getElem_append_right hlen, List.getElem_replicate]

theorem countT_stFactors (a b : ℕ) : countT (stFactors a b) Finset.univ = a := by
  rw [countT_def]
  have hf : Finset.filter (fun v : Fin (stFactors a b).length ↦ (stFactors a b).get v = .t)
      Finset.univ = Finset.univ.filter (fun v : Fin (stFactors a b).length ↦ v.1 < a) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_or_ge v.1 a with hv | hv
    · rw [stFactors_get_lt hv]; simp [hv]
    · rw [stFactors_get_ge hv]; simp [not_lt.mpr hv]
  rw [hf]
  have hcard : Finset.card (Finset.univ.filter (fun v : Fin (stFactors a b).length ↦ v.1 < a)) =
      Finset.card (Finset.univ : Finset (Fin a)) :=
    Finset.card_bij (fun v hv ↦ ⟨v.1, (Finset.mem_filter.mp hv).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin a → ℕ) h))
      (fun w _ ↦ ⟨⟨w.1, by rw [stFactors_length]; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, rfl⟩)
  simpa using hcard

theorem countS_stFactors (a b : ℕ) : countS (stFactors a b) Finset.univ = b := by
  have hadd := countT_add_countS (stFactors a b) Finset.univ
  rw [countT_stFactors] at hadd
  simp only [Finset.card_univ, Fintype.card_fin, stFactors_length] at hadd
  omega

/-! ### 2. `replicaSign` and `stInterCorrection` Finite-Sum Identities -/

private lemma sum_replicaSign (M : ℕ) (a : Fin (2 * M)) :
    ∑ b : Fin (2 * M), replicaSign M a b = 0 := by
  let e : Fin (M + M) ≃ Fin (2 * M) := Fin.castOrderIso (by omega) |>.toEquiv
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  have h1 : ∀ i : Fin M, replicaSign M a (e (Fin.castAdd M i)) = if a.1 < M then 1 else -1 :=
    fun i ↦ by simp [replicaSign_def, e, i.2]
  have h2 : ∀ i : Fin M, replicaSign M a (e (Fin.natAdd M i)) = if a.1 < M then -1 else 1 :=
    fun i ↦ by
      rcases lt_or_ge a.1 M with ha | ha
      · simp [replicaSign_def, e, ha]
      · simp [replicaSign_def, e, not_lt.mpr ha]
  simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  split_ifs <;> ring

/-- Off-diagonal row sum of `replicaSign M a b` equals `-1`. -/
theorem sum_replicaSign_fix_ne {M : ℕ} (a : Fin (2 * M)) :
    ∑ b : Fin (2 * M), (if a = b then 0 else replicaSign M a b) = -1 := by
  have hadd : ∑ b : Fin (2 * M), ((if a = b then replicaSign M a b else 0) +
      (if a = b then 0 else replicaSign M a b)) =
      ∑ b : Fin (2 * M), replicaSign M a b :=
    Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
  rw [Finset.sum_add_distrib, sum_replicaSign] at hadd
  have hdiag : ∑ b : Fin (2 * M), (if a = b then replicaSign M a b else 0) = 1 := by
    rw [Finset.sum_ite_eq]; simp [replicaSign_def]
  linarith

/-- Doubly-punctured row sum of `replicaSign M a b` for `a ≠ a'` both `< M` equals `-2`. -/
theorem sum_replicaSign_fix_ne2 {M : ℕ} {a a' : Fin (2 * M)} (ha : a.1 < M)
    (ha' : a'.1 < M) (haa' : a ≠ a') :
    ∑ b : Fin (2 * M), (if a = b ∨ b = a' then 0 else replicaSign M a b) = -2 := by
  have hdecomp : ∀ b : Fin (2 * M), (if a = b ∨ b = a' then 0 else replicaSign M a b) =
      (if a = b then 0 else replicaSign M a b) - (if b = a' then replicaSign M a b else 0) :=
    fun b ↦ by
      by_cases hb1 : a = b <;> by_cases hb2 : b = a'
      · exact False.elim (haa' (hb1.trans hb2))
      · simp [hb1, hb2]
      · subst hb2; simp [hb1]
      · simp [hb1, hb2]
  simp_rw [hdecomp, Finset.sum_sub_distrib, sum_replicaSign_fix_ne, Finset.sum_ite_eq']
  simp [replicaSign_def, ha, ha']; norm_num

/-- Expanded sum form of `stInterCorrection` separating diagonal and off-diagonal hits. -/
theorem stInterCorrection_eq_sum (S : ℕ) (β D h : ℝ) (N : ℕ)
    (factors : List (BasisIdx 0)) {K : ℕ} (emb : Fin (0 + 2 * factors.length) ↪ Fin K)
    (x y : Fin K) (t : Finset (Fin factors.length)) :
    let cT := countT factors t; let cS := countS factors t
    let singleTerm : Fin factors.length → ℝ := fun u ↦
      if factors.get u = .t then scaledVarA1 N S β D h * nuST N S β D h (cT - 1) cS
      else scaledCovC1 N S β D h * nuST N S β D h cT (cS - 1)
    let diagTerm : Fin factors.length → ℝ := fun u ↦
      if factors.get u = .t then scaledCovC1 N S β D h * nuST N S β D h (cT - 1) cS
      else scaledVarB1 N S β D h * nuST N S β D h cT (cS - 1)
    stInterCorrection S β D h N factors emb x y t =
      if x = y then
        nuST N S β D h cT (cS + 1) +
          ∑ u ∈ t, if factorHits factors emb u x then diagTerm u else 0
      else
        nuST N S β D h (cT + 1) cS +
          (∑ u ∈ t, if factorHits factors emb u x then singleTerm u else 0) +
          (∑ u ∈ t, if factorHits factors emb u y then singleTerm u else 0) +
          (if ∃ u ∈ t, factorHits factors emb u x ∧ factorHits factors emb u y then
             scaledVarA2 N S β D h * nuST N S β D h (cT - 1) cS else 0) := by
  classical
  dsimp only; rw [stInterCorrection_def]; dsimp only
  simp only [← Finset.sum_filter]
  split_ifs with hxy hboth
  · rfl
  · obtain ⟨u, hu, hux, huy⟩ := hboth
    have hft : factors.get u = .t := by
      rcases basisIdx0_eq_t_or_s (factors.get u) with h0 | h0
      · exact h0
      · exfalso; rw [factorHits_def, h0] at hux huy; exact hxy (hux.trans huy.symm)
    have hfx : t.filter (fun w ↦ factorHits factors emb w x) = {u} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hu, hux⟩, fun w hw ↦
        factorHits_eq_of_eq (Finset.mem_filter.mp hw).2 hux⟩
    have hfy : t.filter (fun w ↦ factorHits factors emb w y) = {u} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hu, huy⟩, fun w hw ↦
        factorHits_eq_of_eq (Finset.mem_filter.mp hw).2 huy⟩
    rw [hfx, hfy, Finset.sum_singleton]
    simp only [hft, ↓reduceIte]; ring
  · ring

/-- Map from `Fin (2 * M)` into the lower (coupled) block of `Fin (4 * M)`. -/
noncomputable def derivCaFun (M : ℕ) (a : Fin (2 * M)) : Fin (4 * M) :=
  Fin.cast (by omega) (Fin.castAdd (2 * M) a)

/-- Unfolding lemma for `derivCaFun`. -/
theorem derivCaFun_def (M : ℕ) (a : Fin (2 * M)) :
    derivCaFun M a = Fin.cast (by omega) (Fin.castAdd (2 * M) a) := by rfl

/-- Map from `Fin (2 * M)` into the upper (decoupled) block of `Fin (4 * M)`. -/
noncomputable def derivNaFun (M : ℕ) (a : Fin (2 * M)) : Fin (4 * M) :=
  Fin.cast (by omega) (Fin.natAdd (2 * M) a)

/-- Unfolding lemma for `derivNaFun`. -/
theorem derivNaFun_def (M : ℕ) (a : Fin (2 * M)) :
    derivNaFun M a = Fin.cast (by omega) (Fin.natAdd (2 * M) a) := by rfl

/-- Lift of `Fin M` into the first half of `Fin (2 * M)`. -/
noncomputable def derivLiftM (M : ℕ) (x : Fin M) : Fin (2 * M) :=
  Fin.cast (by omega) (Fin.castAdd M x)

theorem derivLiftM_val (M : ℕ) (x : Fin M) : (derivLiftM M x).1 = x.1 := by rfl

theorem derivCa_inj (M : ℕ) : Function.Injective (derivCaFun M) :=
  fun _ _ h ↦ Fin.ext (by simpa [derivCaFun] using congrArg (Fin.val : Fin (4 * M) → ℕ) h)

theorem derivNa_inj (M : ℕ) : Function.Injective (derivNaFun M) :=
  fun _ _ h ↦ Fin.ext (by
    have hv := congrArg (Fin.val : Fin (4 * M) → ℕ) h
    simp only [derivNaFun, Fin.val_cast, Fin.val_natAdd] at hv; omega)

theorem derivCa_liftM {M : ℕ} (emb : Fin M ↪ Fin (4 * M))
    (hemb : ∀ x : Fin M, (emb x).1 = x.1) (x : Fin M) :
    derivCaFun M (derivLiftM M x) = emb x :=
  Fin.ext (by simp [derivCaFun, derivLiftM_val, hemb x])

private lemma derivCa_eq_emb_iff {M : ℕ} (emb : Fin M ↪ Fin (4 * M))
    (hemb : ∀ x : Fin M, (emb x).1 = x.1) (a : Fin (2 * M)) (x : Fin M) :
    derivCaFun M a = emb x ↔ a = derivLiftM M x := by
  constructor
  · intro h; apply Fin.ext
    have hv := congrArg (Fin.val : Fin (4 * M) → ℕ) h
    simpa [derivCaFun, derivLiftM_val, hemb x] using hv
  · intro h; subst h; exact derivCa_liftM emb hemb x

theorem derivLiftM_lt (M : ℕ) (x : Fin M) : (derivLiftM M x).1 < M := x.2

theorem derivNa_ne_emb_r₁ (factors : List (BasisIdx 0))
    (M : ℕ) (hM : M = 0 + 2 * factors.length) (emb : Fin (0 + 2 * factors.length) ↪ Fin (4 * M))
    (hemb : ∀ x, (emb x).1 = x.1) (a : Fin (2 * M)) (v : Fin factors.length) :
    derivNaFun M a ≠ emb (freshR1 0 factors.length v) := fun h ↦ by
  have hv := congrArg (Fin.val : Fin (4 * M) → ℕ) h
  simp only [derivNaFun, Fin.val_cast, Fin.val_natAdd, hemb] at hv
  omega

theorem derivNa_ne_emb_r₂ (factors : List (BasisIdx 0))
    (M : ℕ) (hM : M = 0 + 2 * factors.length) (emb : Fin (0 + 2 * factors.length) ↪ Fin (4 * M))
    (hemb : ∀ x, (emb x).1 = x.1) (a : Fin (2 * M)) (v : Fin factors.length) :
    derivNaFun M a ≠ emb (freshR2 0 factors.length v) := fun h ↦ by
  have hv := congrArg (Fin.val : Fin (4 * M) → ℕ) h
  simp only [derivNaFun, Fin.val_cast, Fin.val_natAdd, hemb] at hv
  omega

theorem not_factorHits_derivNa (factors : List (BasisIdx 0))
    (M : ℕ) (hM : M = 0 + 2 * factors.length) (emb : Fin (0 + 2 * factors.length) ↪ Fin (4 * M))
    (hemb : ∀ x, (emb x).1 = x.1) (u : Fin factors.length) (a : Fin (2 * M)) :
    ¬ factorHits factors emb u (derivNaFun M a) := by
  rw [factorHits_def]
  rcases basisIdx0_eq_t_or_s (factors.get u) with h0 | h0 <;> simp only [h0]
  · rintro (h | h)
    · exact derivNa_ne_emb_r₁ factors M hM emb hemb a u h
    · exact derivNa_ne_emb_r₂ factors M hM emb hemb a u h
  · exact derivNa_ne_emb_r₁ factors M hM emb hemb a u

private lemma factorHits_derivCa_iff_t (factors : List (BasisIdx 0)) (M : ℕ)
    (hM : M = 0 + 2 * factors.length) (emb : Fin (0 + 2 * factors.length) ↪ Fin (4 * M))
    (hemb : ∀ x, (emb x).1 = x.1) {u : Fin factors.length} (hft : factors.get u = .t)
    (a : Fin (2 * M)) :
    factorHits factors emb u (derivCaFun M a) ↔
      a = derivLiftM M (Fin.cast hM.symm (freshR1 0 factors.length u)) ∨
        a = derivLiftM M (Fin.cast hM.symm (freshR2 0 factors.length u)) := by
  subst hM
  rw [factorHits_def, hft]; simp only
  rw [derivCa_eq_emb_iff emb hemb, derivCa_eq_emb_iff emb hemb]
  rfl

private lemma factorHits_derivCa_iff_s (factors : List (BasisIdx 0)) (M : ℕ)
    (hM : M = 0 + 2 * factors.length) (emb : Fin (0 + 2 * factors.length) ↪ Fin (4 * M))
    (hemb : ∀ x, (emb x).1 = x.1) {u : Fin factors.length} (hfs : factors.get u = .s)
    (a : Fin (2 * M)) :
    factorHits factors emb u (derivCaFun M a) ↔
      a = derivLiftM M (Fin.cast hM.symm (freshR1 0 factors.length u)) := by
  subst hM
  rw [factorHits_def, hfs]; simp only
  exact derivCa_eq_emb_iff emb hemb a _

theorem factorHits_derivCa_lt (factors : List (BasisIdx 0)) (M : ℕ)
    (hM : M = 0 + 2 * factors.length) (emb : Fin (0 + 2 * factors.length) ↪ Fin (4 * M))
    (hemb : ∀ x, (emb x).1 = x.1) {u : Fin factors.length} {a : Fin (2 * M)}
    (hu : factorHits factors emb u (derivCaFun M a)) : a.1 < M := by
  rcases basisIdx0_eq_t_or_s (factors.get u) with h0 | h0
  · rw [factorHits_derivCa_iff_t factors M hM emb hemb h0] at hu
    rcases hu with rfl | rfl <;> exact derivLiftM_lt M _
  · rw [factorHits_derivCa_iff_s factors M hM emb hemb h0] at hu
    subst hu; exact derivLiftM_lt M _

theorem not_factorHits_of_ne_r12 (factors : List (BasisIdx 0)) (M : ℕ)
    (_hM : M = 0 + 2 * factors.length) (emb : Fin (0 + 2 * factors.length) ↪ Fin (4 * M))
    (_hemb : ∀ x, (emb x).1 = x.1) {v₀ u : Fin factors.length} (hvu : u ≠ v₀) :
    ¬ factorHits factors emb u (emb (freshR1 0 factors.length v₀)) ∧
      ¬ factorHits factors emb u (emb (freshR2 0 factors.length v₀)) := by
  constructor <;> intro h
  · have h1 : factorHits factors emb v₀ (emb (freshR1 0 factors.length v₀)) := by
      rw [factorHits_def]
      rcases basisIdx0_eq_t_or_s (factors.get v₀) with h0 | h0 <;> rw [h0]
      exact Or.inl rfl
    exact hvu (factorHits_eq_of_eq h h1)
  · rcases basisIdx0_eq_t_or_s (factors.get u) with h0 | h0
    · rw [factorHits_def, h0] at h; rcases h with h | h
      · exact freshR1_ne_freshR2 u v₀ (emb.injective h).symm
      · exact hvu (freshR2_inj (emb.injective h).symm)
    · rw [factorHits_def, h0] at h
      exact freshR1_ne_freshR2 u v₀ (emb.injective h).symm

/-- Single-hit sum over coupled replicas `derivCaFun M a`. -/
theorem sum_factorHits_single (factors : List (BasisIdx 0)) (t : Finset (Fin factors.length))
    (M : ℕ) (hM : M = 0 + 2 * factors.length) (emb : Fin (0 + 2 * factors.length) ↪ Fin (4 * M))
    (hemb : ∀ x, (emb x).1 = x.1) (f : Fin factors.length → ℝ) :
    (∑ a : Fin (2 * M), ∑ u ∈ t, if factorHits factors emb u (derivCaFun M a) then f u else 0) =
      (∑ u ∈ t with factors.get u = .t, 2 * f u) +
        ∑ u ∈ t with factors.get u = .s, f u := by
  classical
  rw [Finset.sum_comm]
  have hpart : t = (t.filter (fun u ↦ factors.get u = .t)) ∪
      (t.filter (fun u ↦ factors.get u = .s)) := by
    ext u; simp only [Finset.mem_union, Finset.mem_filter]
    rcases basisIdx0_eq_t_or_s (factors.get u) with h0 | h0 <;> rw [h0]
    · exact ⟨fun hu ↦ Or.inl ⟨hu, rfl⟩, by rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu⟩
    · exact ⟨fun hu ↦ Or.inr ⟨hu, rfl⟩, by rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu⟩
  have hdisj : Disjoint (t.filter (fun u ↦ factors.get u = .t))
      (t.filter (fun u ↦ factors.get u = .s)) :=
    Finset.disjoint_filter.mpr fun u _ h1 h2 ↦ by rw [h1] at h2; cases h2
  have hst : (BasisIdx.s : BasisIdx 0) ≠ .t := fun h0 ↦ by cases h0
  have hin : ∀ u ∈ t, ∑ a : Fin (2 * M),
      (if factorHits factors emb u (derivCaFun M a) then f u else 0) =
      if factors.get u = .t then 2 * f u else f u := fun u _ ↦ by
    rcases basisIdx0_eq_t_or_s (factors.get u) with h0 | h0
    · simp only [h0, ↓reduceIte]
      have hiff : ∀ a : Fin (2 * M), factorHits factors emb u (derivCaFun M a) ↔
          a = derivLiftM M (Fin.cast hM.symm (freshR1 0 factors.length u)) ∨
            a = derivLiftM M (Fin.cast hM.symm (freshR2 0 factors.length u)) :=
        factorHits_derivCa_iff_t factors M hM emb hemb h0
      simp_rw [hiff]
      have hne : derivLiftM M (Fin.cast hM.symm (freshR1 0 factors.length u)) ≠
          derivLiftM M (Fin.cast hM.symm (freshR2 0 factors.length u)) := fun h ↦ by
        have hv := congrArg (Fin.val : Fin (2 * M) → ℕ) h
        simp only [derivLiftM_val, Fin.val_cast] at hv
        exact freshR1_ne_freshR2 (n := 0) (L := factors.length) u u (Fin.ext hv)
      have hsplit : ∀ a : Fin (2 * M), (if a = derivLiftM M (Fin.cast hM.symm
          (freshR1 0 factors.length u)) ∨ a = derivLiftM M (Fin.cast hM.symm
          (freshR2 0 factors.length u)) then f u else 0) =
          (if a = derivLiftM M (Fin.cast hM.symm (freshR1 0 factors.length u)) then f u else 0) +
          (if a = derivLiftM M (Fin.cast hM.symm (freshR2 0 factors.length u)) then f u else 0) :=
        fun a ↦ by
          by_cases h1 : a = derivLiftM M (Fin.cast hM.symm (freshR1 0 factors.length u)) <;>
            by_cases h2 : a = derivLiftM M (Fin.cast hM.symm (freshR2 0 factors.length u))
          · exact False.elim (hne (h1.symm.trans h2))
          · subst h1; simp [hne]
          · subst h2; simp [hne.symm]
          · simp [h1, h2]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp; ring
    · simp only [h0, hst, ↓reduceIte]
      have hiff : ∀ a : Fin (2 * M), factorHits factors emb u (derivCaFun M a) ↔
          a = derivLiftM M (Fin.cast hM.symm (freshR1 0 factors.length u)) :=
        factorHits_derivCa_iff_s factors M hM emb hemb h0
      simp_rw [hiff, Finset.sum_ite_eq']
      simp
  calc
    ∑ u ∈ t, ∑ a : Fin (2 * M), (if factorHits factors emb u (derivCaFun M a) then f u else 0)
        = ∑ u ∈ t, (if factors.get u = .t then 2 * f u else f u) :=
          Finset.sum_congr rfl fun u hu ↦ hin u hu
    _ = ∑ u ∈ (t.filter (fun u ↦ factors.get u = .t)) ∪
          (t.filter (fun u ↦ factors.get u = .s)),
          (if factors.get u = .t then 2 * f u else f u) := by rw [← hpart]
    _ = (∑ u ∈ t with factors.get u = .t, 2 * f u) +
          ∑ u ∈ t with factors.get u = .s, f u := by
        rw [Finset.sum_union hdisj]; congr 1
        · exact Finset.sum_congr rfl fun u hu ↦ by
            simp only [(Finset.mem_filter.mp hu).2, ↓reduceIte]
        · exact Finset.sum_congr rfl fun u hu ↦ by
            simp only [(Finset.mem_filter.mp hu).2, hst, ↓reduceIte]

/-- Off-diagonal pair-hit sum over coupled replicas `(derivCaFun M a, derivCaFun M b)`. -/
theorem sum_pairHit_offdiag (S : ℕ) (β D h : ℝ) (N : ℕ)
    (factors : List (BasisIdx 0)) (t : Finset (Fin factors.length)) (M : ℕ)
    (hM : M = 0 + 2 * factors.length) (emb : Fin (0 + 2 * factors.length) ↪ Fin (4 * M))
    (hemb : ∀ x, (emb x).1 = x.1) :
    let cT := countT factors t; let cS := countS factors t
    (∑ a : Fin (2 * M), ∑ b : Fin (2 * M), if a = b then 0 else
      replicaSign M a b *
        (if ∃ u ∈ t, factorHits factors emb u (derivCaFun M a) ∧
            factorHits factors emb u (derivCaFun M b) then
          scaledVarA2 N S β D h * nuST N S β D h (cT - 1) cS else 0)) =
      2 * (cT : ℝ) * (scaledVarA2 N S β D h * nuST N S β D h (cT - 1) cS) := by
  classical
  dsimp only
  let C := scaledVarA2 N S β D h * nuST N S β D h (countT factors t - 1) (countS factors t)
  have hst : (BasisIdx.s : BasisIdx 0) ≠ .t := fun h0 ↦ by cases h0
  have hrewrite : ∀ a b : Fin (2 * M), (if a = b then 0 else
      replicaSign M a b *
        (if ∃ u ∈ t, factorHits factors emb u (derivCaFun M a) ∧
            factorHits factors emb u (derivCaFun M b) then C else 0)) =
      ∑ u ∈ t, if a ≠ b ∧ factorHits factors emb u (derivCaFun M a) ∧
          factorHits factors emb u (derivCaFun M b) then replicaSign M a b * C else 0 := by
    intro a b
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, ↓reduceIte]
      by_cases hex : ∃ u ∈ t, factorHits factors emb u (derivCaFun M a) ∧
          factorHits factors emb u (derivCaFun M b)
      · obtain ⟨u, hu, hua, hub⟩ := hex
        have huniq : ∀ w ∈ t, (a ≠ b ∧ factorHits factors emb w (derivCaFun M a) ∧
            factorHits factors emb w (derivCaFun M b)) ↔ w = u := fun w _ ↦
          ⟨fun ⟨_, hwa, _⟩ ↦ factorHits_eq_of_eq hwa hua, fun h0 ↦ ⟨hab, h0 ▸ hua, h0 ▸ hub⟩⟩
        have hpos : (if ∃ u ∈ t, factorHits factors emb u (derivCaFun M a) ∧
            factorHits factors emb u (derivCaFun M b) then C else 0) = C := by
          simp [show ∃ u ∈ t, factorHits factors emb u (derivCaFun M a) ∧
            factorHits factors emb u (derivCaFun M b) from ⟨u, hu, hua, hub⟩]
        rw [hpos]; symm
        calc
          ∑ w ∈ t, (if a ≠ b ∧ factorHits factors emb w (derivCaFun M a) ∧
              factorHits factors emb w (derivCaFun M b) then replicaSign M a b * C else 0)
              = ∑ w ∈ t, (if u = w then replicaSign M a b * C else 0) :=
                Finset.sum_congr rfl fun w hw ↦ by simp [huniq w hw, eq_comm]
          _ = replicaSign M a b * C := Finset.sum_ite_eq_of_mem t u _ hu
      · have hzero : (if ∃ u ∈ t, factorHits factors emb u (derivCaFun M a) ∧
            factorHits factors emb u (derivCaFun M b) then C else 0) = 0 := by simp [hex]
        rw [hzero, mul_zero]; symm
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        split_ifs with h0
        · exact False.elim (hex ⟨w, hw, h0.2⟩)
        · rfl
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hrewrite a b]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  rw [Finset.sum_comm]
  have hterm : ∀ u ∈ t, (∑ a : Fin (2 * M), ∑ b : Fin (2 * M),
      if a ≠ b ∧ factorHits factors emb u (derivCaFun M a) ∧
          factorHits factors emb u (derivCaFun M b) then replicaSign M a b * C else 0) =
      if factors.get u = .t then 2 * C else 0 := fun u _ ↦ by
    rcases basisIdx0_eq_t_or_s (factors.get u) with h0 | h0
    · simp only [h0, ↓reduceIte]
      let p₁ := derivLiftM M (Fin.cast hM.symm (freshR1 0 factors.length u))
      let p₂ := derivLiftM M (Fin.cast hM.symm (freshR2 0 factors.length u))
      have hp12 : p₁ ≠ p₂ := fun h ↦ by
        have hv := congrArg (Fin.val : Fin (2 * M) → ℕ) h
        simp only [p₁, p₂, derivLiftM_val, Fin.val_cast] at hv
        exact freshR1_ne_freshR2 (n := 0) (L := factors.length) u u (Fin.ext hv)
      have h1_lt : p₁.1 < M := derivLiftM_lt M _
      have h2_lt : p₂.1 < M := derivLiftM_lt M _
      have hpair_iff : ∀ a b : Fin (2 * M),
          (a ≠ b ∧ factorHits factors emb u (derivCaFun M a) ∧
            factorHits factors emb u (derivCaFun M b)) ↔
            (a = p₁ ∧ b = p₂) ∨ (a = p₂ ∧ b = p₁) := fun a b ↦ by
        rw [factorHits_derivCa_iff_t factors M hM emb hemb h0,
          factorHits_derivCa_iff_t factors M hM emb hemb h0]
        constructor
        · rintro ⟨hab, ha | ha, hb | hb⟩ <;> subst ha <;> subst hb
          · exact False.elim (hab rfl)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact False.elim (hab rfl)
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hp12, Or.inl rfl, Or.inr rfl⟩
          · exact ⟨hp12.symm, Or.inr rfl, Or.inl rfl⟩
      have hinner : ∀ a : Fin (2 * M), (∑ b : Fin (2 * M),
          if a ≠ b ∧ factorHits factors emb u (derivCaFun M a) ∧
              factorHits factors emb u (derivCaFun M b) then replicaSign M a b * C else 0) =
          (if a = p₁ then C else 0) + (if a = p₂ then C else 0) := fun a ↦ by
        simp_rw [hpair_iff]
        by_cases ha1 : a = p₁
        · subst ha1; simp only [hp12, ↓reduceIte, true_and, false_and, or_false]
          rw [Finset.sum_ite_eq']; simp [replicaSign_def, h1_lt, h2_lt]
        · by_cases ha2 : a = p₂
          · subst ha2; simp only [ha1, ↓reduceIte, true_and, false_and, false_or]
            rw [Finset.sum_ite_eq']; simp [replicaSign_def, h1_lt, h2_lt]
          · simp [ha1, ha2]
      simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp; ring
    · simp only [h0, hst, ↓reduceIte]
      apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro b _
      split_ifs with h
      · rw [factorHits_derivCa_iff_s factors M hM emb hemb h0,
          factorHits_derivCa_iff_s factors M hM emb hemb h0] at h
        exact False.elim (h.1 (h.2.1.trans h.2.2.symm))
      · rfl
  rw [Finset.sum_congr rfl fun u hu ↦ hterm u hu, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  dsimp only [C]; simp only [countT_def]; ring

end Papers.arxiv_2312_15774
