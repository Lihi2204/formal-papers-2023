module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Belousov, S. Derkachov, S. Kharchev, S.
   Khoroshkin, "Hypergeometric identities related to Ruijsenaars systems", arXiv:2303.07350,
   https://arxiv.org/abs/2303.07350, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.033.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/-
Copyright (c) 2026 The Formal Papers contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2303_07350.Combinatorics
public import Papers.arxiv_2303_07350.SymmetricQPochhammer
public import TauCeti.Analysis.Contour.Residue.Quotient
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Trigonometric Hypergeometric Summands, Symmetries, and Diagonal Regularity

Definitions, algebraic symmetries, standard-to-symmetric bridges, and diagonal residue
cancellation (Lemma 1 and Corollary 1) for the trigonometric hypergeometric identity of
Belousov, Derkachov, Kharchev, and Khoroshkin (*Hypergeometric identities related to
Ruijsenaars systems*, `arXiv:2303.07350`).

## Main declarations

- **Standard & symmetric summands/sums**: `Papers.arxiv_2303_07350.trigTermLHS`,
  `Papers.arxiv_2303_07350.trigTermRHS`, `Papers.arxiv_2303_07350.trigSumLHS`,
  `Papers.arxiv_2303_07350.trigSumRHS`, `Papers.arxiv_2303_07350.symNumU`,
  `Papers.arxiv_2303_07350.symTermU`, `Papers.arxiv_2303_07350.symNumV`,
  `Papers.arxiv_2303_07350.symTermV`, `Papers.arxiv_2303_07350.symSumU`,
  `Papers.arxiv_2303_07350.symSumV`, `Papers.arxiv_2303_07350.symDiffW`.
- **Bridge, involution, permutation, homogeneity, and diagonal vanishing**:
  `symTermU_eq_mul_trigTermLHS`, `symTermV_eq_mul_trigTermRHS`, `symSumU_eq_mul_trigSumLHS`,
  `symSumV_eq_mul_trigSumRHS`, `symNumU_inv_swap`, `symTermU_inv_swap`, `symSumU_inv_swap`,
  `trigTermLHS_inv_swap`, `trigSumLHS_inv_swap`, `symSumU_perm`, `symSumV_perm`, `symSumU_smul`,
  `symSumV_smul`, `symSumU_eq_zero_of_eq_inv_mul`, `symSumV_eq_zero_of_eq_inv_mul`.
- **Pairing identity and diagonal residue cancellation**:
  `symNumU_eq_swapShift_of_mem_groupI`, `lemmap1_residue_u`, `lemmap1_residue_v`,
  `corollaryp1_residue_u`, `corollaryp1_residue_v`, `corollaryp1_nonneg_order_u`,
  `corollaryp1_nonneg_order_v`, `corollaryp1_analyticAt_u`, `corollaryp1_analyticAt_v`,
  `analyticAt_trigSumRHS_update_u`, `analyticAt_trigSumLHS_update_v`.

## Source correspondence

Source file: `main.tex`:
- `\label{I5}`: `trigTermLHS`, `trigTermRHS`, `trigSumLHS`, `trigSumRHS`.
- `\label{p4}`, `\label{p11}`: `symNumU`, `symTermU`, `symNumV`,
  `symTermV`, `symSumU`, `symSumV`, `symDiffW`.
- `\label{p13}`, `\label{p14}`: `symNumU_eq_swapShift_of_mem_groupI`.
- `\label{p14-2}`: `symTermU_inv_swap`, `symSumU_inv_swap`, `trigTermLHS_inv_swap`.
- `\label{p28}`: `symSumU_eq_zero_of_eq_inv_mul`, `symSumV_eq_zero_of_eq_inv_mul`.
- `\label{lemmap1}`: `lemmap1_residue_u`, `lemmap1_residue_v`.
- `\label{corollaryp1}`: `corollaryp1_residue_u`, `corollaryp1_residue_v`,
  `corollaryp1_analyticAt_u`, `corollaryp1_analyticAt_v`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2303_07350

/-! ### Standard and symmetric trigonometric summands and sums -/

section FieldDefs

variable {K : Type*} [Field K]

/-- Summand of the left-hand side of the trigonometric hypergeometric identity. -/
def trigTermLHS (q t : K) {n : ℕ} (u v : Fin n → K) (k : Fin n → ℕ) : K :=
  (∏ i : Fin n, TauCeti.qPochhammer (q * t) q (k i) / TauCeti.qPochhammer q q (k i)) *
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
      TauCeti.qPochhammer (t⁻¹ * q ^ (-(k j : ℤ)) * (u i / u j)) q (k i) /
        TauCeti.qPochhammer (q ^ (-(k j : ℤ)) * (u i / u j)) q (k i)) *
    (∏ a : Fin n, ∏ j : Fin n,
      TauCeti.qPochhammer (t * (u j / v a)) q (k j) / TauCeti.qPochhammer (u j / v a) q (k j))
/-- Summand of the right-hand side of the trigonometric hypergeometric identity. -/
def trigTermRHS (q t : K) {n : ℕ} (u v : Fin n → K) (k : Fin n → ℕ) : K :=
  (∏ a : Fin n, TauCeti.qPochhammer (q * t) q (k a) / TauCeti.qPochhammer q q (k a)) *
    (∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
      TauCeti.qPochhammer (t⁻¹ * q ^ (-(k a : ℤ)) * (v a / v b)) q (k b) /
        TauCeti.qPochhammer (q ^ (-(k a : ℤ)) * (v a / v b)) q (k b)) *
    (∏ a : Fin n, ∏ j : Fin n,
      TauCeti.qPochhammer (t * (u j / v a)) q (k a) / TauCeti.qPochhammer (u j / v a) q (k a))
/-- Left-hand side sum of the trigonometric hypergeometric identity over `weakCompositions n M`. -/
def trigSumLHS (q t : K) {n : ℕ} (M : ℕ) (u v : Fin n → K) : K :=
  ∑ k ∈ weakCompositions n M, trigTermLHS q t u v k
/-- Right-hand side sum of the trigonometric hypergeometric identity over `weakCompositions n M`. -/
def trigSumRHS (q t : K) {n : ℕ} (M : ℕ) (u v : Fin n → K) : K :=
  ∑ k ∈ weakCompositions n M, trigTermRHS q t u v k
/-- Symmetric $q$-Pochhammer numerator `U_k(u; v; t)`, parameterized by square-root
variables `sq`, `st`, `su`, `sv`. -/
def symNumU (sq st : K) {n : ℕ} (su sv : Fin n → K) (k : Fin n → ℕ) : K :=
  (∏ i : Fin n, symQPochhammerNat (sq * st) sq (k i)) *
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
      symQPochhammerNat (st⁻¹ * sq ^ (-(k j : ℤ)) * (su i / su j)) sq (k i)) *
    (∏ a : Fin n, ∏ j : Fin n, symQPochhammerNat (st * (su j / sv a)) sq (k j))
/-- Symmetric left-hand side summand `\mathcal{U}_k(u; v) = U_k(u; v; t) / U_k(u; v; 1)`. -/
def symTermU (sq st : K) {n : ℕ} (su sv : Fin n → K) (k : Fin n → ℕ) : K :=
  symNumU sq st su sv k / symNumU sq 1 su sv k
/-- Symmetric $q$-Pochhammer numerator for the right-hand side summand. -/
def symNumV (sq st : K) {n : ℕ} (su sv : Fin n → K) (k : Fin n → ℕ) : K :=
  (∏ a : Fin n, symQPochhammerNat (sq * st) sq (k a)) *
    (∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
      symQPochhammerNat (st⁻¹ * sq ^ (-(k a : ℤ)) * (sv a / sv b)) sq (k b)) *
    (∏ a : Fin n, ∏ j : Fin n, symQPochhammerNat (st * (su j / sv a)) sq (k a))
/-- Symmetric right-hand side summand `\mathcal{V}_k(u; v)`. -/
def symTermV (sq st : K) {n : ℕ} (su sv : Fin n → K) (k : Fin n → ℕ) : K :=
  symNumV sq st su sv k / symNumV sq 1 su sv k
/-- Symmetric left-hand side sum over `weakCompositions n M`. -/
def symSumU (sq st : K) {n : ℕ} (M : ℕ) (su sv : Fin n → K) : K :=
  ∑ k ∈ weakCompositions n M, symTermU sq st su sv k
/-- Symmetric right-hand side sum over `weakCompositions n M`. -/
def symSumV (sq st : K) {n : ℕ} (M : ℕ) (su sv : Fin n → K) : K :=
  ∑ k ∈ weakCompositions n M, symTermV sq st su sv k
/-- Difference `W_M = symSumU - symSumV` between the two sides of the symmetric trigonometric
hypergeometric identity. -/
def symDiffW (sq st : K) {n : ℕ} (M : ℕ) (su sv : Fin n → K) : K :=
  symSumU sq st M su sv - symSumV sq st M su sv

/-- Definitional unfolding of `trigTermLHS`. -/
theorem trigTermLHS_def (q t : K) {n : ℕ} (u v : Fin n → K) (k : Fin n → ℕ) :
    trigTermLHS q t u v k =
      (∏ i : Fin n, TauCeti.qPochhammer (q * t) q (k i) / TauCeti.qPochhammer q q (k i)) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
          TauCeti.qPochhammer (t⁻¹ * q ^ (-(k j : ℤ)) * (u i / u j)) q (k i) /
            TauCeti.qPochhammer (q ^ (-(k j : ℤ)) * (u i / u j)) q (k i)) *
        (∏ a : Fin n, ∏ j : Fin n,
          TauCeti.qPochhammer (t * (u j / v a)) q (k j) /
            TauCeti.qPochhammer (u j / v a) q (k j)) :=
  rfl

/-- Definitional unfolding of `trigTermRHS`. -/
theorem trigTermRHS_def (q t : K) {n : ℕ} (u v : Fin n → K) (k : Fin n → ℕ) :
    trigTermRHS q t u v k =
      (∏ a : Fin n, TauCeti.qPochhammer (q * t) q (k a) / TauCeti.qPochhammer q q (k a)) *
        (∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
          TauCeti.qPochhammer (t⁻¹ * q ^ (-(k a : ℤ)) * (v a / v b)) q (k b) /
            TauCeti.qPochhammer (q ^ (-(k a : ℤ)) * (v a / v b)) q (k b)) *
        (∏ a : Fin n, ∏ j : Fin n,
          TauCeti.qPochhammer (t * (u j / v a)) q (k a) /
            TauCeti.qPochhammer (u j / v a) q (k a)) :=
  rfl

/-- Definitional unfolding of `trigSumLHS`. -/
theorem trigSumLHS_def (q t : K) {n : ℕ} (M : ℕ) (u v : Fin n → K) :
    trigSumLHS q t M u v = ∑ k ∈ weakCompositions n M, trigTermLHS q t u v k := rfl

/-- Definitional unfolding of `trigSumRHS`. -/
theorem trigSumRHS_def (q t : K) {n : ℕ} (M : ℕ) (u v : Fin n → K) :
    trigSumRHS q t M u v = ∑ k ∈ weakCompositions n M, trigTermRHS q t u v k := rfl

/-- Definitional unfolding of `symNumU`. -/
theorem symNumU_def (sq st : K) {n : ℕ} (su sv : Fin n → K) (k : Fin n → ℕ) :
    symNumU sq st su sv k =
      (∏ i : Fin n, symQPochhammerNat (sq * st) sq (k i)) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
          symQPochhammerNat (st⁻¹ * sq ^ (-(k j : ℤ)) * (su i / su j)) sq (k i)) *
        (∏ a : Fin n, ∏ j : Fin n, symQPochhammerNat (st * (su j / sv a)) sq (k j)) := rfl

/-- Definitional unfolding of `symTermU`. -/
theorem symTermU_def (sq st : K) {n : ℕ} (su sv : Fin n → K) (k : Fin n → ℕ) :
    symTermU sq st su sv k = symNumU sq st su sv k / symNumU sq 1 su sv k := rfl

/-- Definitional unfolding of `symNumV`. -/
theorem symNumV_def (sq st : K) {n : ℕ} (su sv : Fin n → K) (k : Fin n → ℕ) :
    symNumV sq st su sv k =
      (∏ a : Fin n, symQPochhammerNat (sq * st) sq (k a)) *
        (∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
          symQPochhammerNat (st⁻¹ * sq ^ (-(k a : ℤ)) * (sv a / sv b)) sq (k b)) *
        (∏ a : Fin n, ∏ j : Fin n, symQPochhammerNat (st * (su j / sv a)) sq (k a)) := rfl

/-- Definitional unfolding of `symTermV`. -/
theorem symTermV_def (sq st : K) {n : ℕ} (su sv : Fin n → K) (k : Fin n → ℕ) :
    symTermV sq st su sv k = symNumV sq st su sv k / symNumV sq 1 su sv k := rfl

/-- Definitional unfolding of `symSumU`. -/
theorem symSumU_def (sq st : K) {n : ℕ} (M : ℕ) (su sv : Fin n → K) :
    symSumU sq st M su sv = ∑ k ∈ weakCompositions n M, symTermU sq st su sv k := rfl

/-- Definitional unfolding of `symSumV`. -/
theorem symSumV_def (sq st : K) {n : ℕ} (M : ℕ) (su sv : Fin n → K) :
    symSumV sq st M su sv = ∑ k ∈ weakCompositions n M, symTermV sq st su sv k := rfl

/-- Definitional unfolding of `symDiffW`. -/
theorem symDiffW_def (sq st : K) {n : ℕ} (M : ℕ) (su sv : Fin n → K) :
    symDiffW sq st M su sv = symSumU sq st M su sv - symSumV sq st M su sv := rfl

@[simp] theorem trigTermLHS_zero (q t : K) {n : ℕ} (u v : Fin n → K) :
    trigTermLHS q t u v 0 = 1 := by simp [trigTermLHS]
@[simp] theorem trigTermRHS_zero (q t : K) {n : ℕ} (u v : Fin n → K) :
    trigTermRHS q t u v 0 = 1 := by simp [trigTermRHS]
@[simp] theorem trigSumLHS_zero_right (q t : K) {n : ℕ} (u v : Fin n → K) :
    trigSumLHS q t 0 u v = 1 := by simp [trigSumLHS]
@[simp] theorem trigSumLHS_zero_left_succ (q t : K) (M : ℕ) (u v : Fin 0 → K) :
    trigSumLHS q t (M + 1) u v = 0 := by simp [trigSumLHS]
@[simp] theorem trigSumRHS_zero_right (q t : K) {n : ℕ} (u v : Fin n → K) :
    trigSumRHS q t 0 u v = 1 := by simp [trigSumRHS]
@[simp] theorem trigSumRHS_zero_left_succ (q t : K) (M : ℕ) (u v : Fin 0 → K) :
    trigSumRHS q t (M + 1) u v = 0 := by simp [trigSumRHS]
@[simp] theorem symNumU_zero (sq st : K) {n : ℕ} (su sv : Fin n → K) :
    symNumU sq st su sv 0 = 1 := by simp [symNumU]
@[simp] theorem symTermU_zero (sq st : K) {n : ℕ} (su sv : Fin n → K) :
    symTermU sq st su sv 0 = 1 := by simp [symTermU]
@[simp] theorem symNumV_zero (sq st : K) {n : ℕ} (su sv : Fin n → K) :
    symNumV sq st su sv 0 = 1 := by simp [symNumV]
@[simp] theorem symTermV_zero (sq st : K) {n : ℕ} (su sv : Fin n → K) :
    symTermV sq st su sv 0 = 1 := by simp [symTermV]
@[simp] theorem symSumU_zero_right (sq st : K) {n : ℕ} (su sv : Fin n → K) :
    symSumU sq st 0 su sv = 1 := by simp [symSumU]
@[simp] theorem symSumU_zero_left_succ (sq st : K) (M : ℕ) (su sv : Fin 0 → K) :
    symSumU sq st (M + 1) su sv = 0 := by simp [symSumU]
@[simp] theorem symSumV_zero_right (sq st : K) {n : ℕ} (su sv : Fin n → K) :
    symSumV sq st 0 su sv = 1 := by simp [symSumV]
@[simp] theorem symSumV_zero_left_succ (sq st : K) (M : ℕ) (su sv : Fin 0 → K) :
    symSumV sq st (M + 1) su sv = 0 := by simp [symSumV]
@[simp] theorem symDiffW_zero_right (sq st : K) {n : ℕ} (su sv : Fin n → K) :
    symDiffW sq st 0 su sv = 0 := by simp [symDiffW]
@[simp] theorem symDiffW_zero_left (sq st : K) (M : ℕ) (su sv : Fin 0 → K) :
    symDiffW sq st M su sv = 0 := by cases M <;> simp [symDiffW]

end FieldDefs

/-! ### Product expansions, involution `τ`, and `(1.5)` ↔ `(2.1)` bridge -/

section FieldAlgebra

variable {K : Type*} [Field K]

/-- Simplified denominator expansion `symNumU sq 1 su sv k`. -/
theorem symNumU_one_eq_den (sq : K) {n : ℕ} (su sv : Fin n → K) (k : Fin n → ℕ) :
    symNumU sq 1 su sv k =
      (∏ i : Fin n, symQPochhammerNat sq sq (k i)) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
          symQPochhammerNat (sq ^ (-(k j : ℤ)) * (su i / su j)) sq (k i)) *
        (∏ a : Fin n, ∏ j : Fin n, symQPochhammerNat (su j / sv a) sq (k j)) := by simp [symNumU]
/-- Simplified denominator expansion `symNumV sq 1 su sv k`. -/
theorem symNumV_one_eq_den (sq : K) {n : ℕ} (su sv : Fin n → K) (k : Fin n → ℕ) :
    symNumV sq 1 su sv k =
      (∏ a : Fin n, symQPochhammerNat sq sq (k a)) *
        (∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
          symQPochhammerNat (sq ^ (-(k a : ℤ)) * (sv a / sv b)) sq (k b)) *
        (∏ a : Fin n, ∏ j : Fin n, symQPochhammerNat (su j / sv a) sq (k a)) := by simp [symNumV]
/-- Product-of-ratios expansion of `symTermU` matching `\label{Uk}` and `\label{p4}`. -/
theorem symTermU_eq_prod (sq st : K) {n : ℕ} (su sv : Fin n → K) (k : Fin n → ℕ) :
    symTermU sq st su sv k =
      (∏ i : Fin n, symQPochhammerNat (sq * st) sq (k i) / symQPochhammerNat sq sq (k i)) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
          symQPochhammerNat (st⁻¹ * sq ^ (-(k j : ℤ)) * (su i / su j)) sq (k i) /
            symQPochhammerNat (sq ^ (-(k j : ℤ)) * (su i / su j)) sq (k i)) *
        (∏ a : Fin n, ∏ j : Fin n, symQPochhammerNat (st * (su j / sv a)) sq (k j) /
          symQPochhammerNat (su j / sv a) sq (k j)) := by
  rw [symTermU, symNumU, symNumU_one_eq_den]; simp only [Finset.prod_div_distrib, div_mul_div_comm]
/-- Product-of-ratios expansion of `symTermV` matching `\label{Uk}` and `\label{p4}`. -/
theorem symTermV_eq_prod (sq st : K) {n : ℕ} (su sv : Fin n → K) (k : Fin n → ℕ) :
    symTermV sq st su sv k =
      (∏ a : Fin n, symQPochhammerNat (sq * st) sq (k a) / symQPochhammerNat sq sq (k a)) *
        (∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
          symQPochhammerNat (st⁻¹ * sq ^ (-(k a : ℤ)) * (sv a / sv b)) sq (k b) /
            symQPochhammerNat (sq ^ (-(k a : ℤ)) * (sv a / sv b)) sq (k b)) *
        (∏ a : Fin n, ∏ j : Fin n, symQPochhammerNat (st * (su j / sv a)) sq (k a) /
          symQPochhammerNat (su j / sv a) sq (k a)) := by
  rw [symTermV, symNumV, symNumV_one_eq_den]; simp only [Finset.prod_div_distrib, div_mul_div_comm]

private theorem prod_erase_eq_ite {M : Type*} [CommMonoid M] {n : ℕ} (i : Fin n) (f : Fin n → M) :
    (∏ j ∈ Finset.univ.erase i, f j) = ∏ j : Fin n, if j = i then 1 else f j := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ if j = i then (1 : M) else f j)
    (Finset.mem_univ i)]; simp only [↓reduceIte, one_mul]
  exact Finset.prod_congr rfl fun j hj ↦ by simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]

private theorem prod_erase_comm {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → Fin n → M) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, f i j) =
      ∏ j : Fin n, ∏ i ∈ Finset.univ.erase j, f i j := by
  have hL : ∀ i, (∏ j ∈ Finset.univ.erase i, f i j) = ∏ j : Fin n, if j = i then 1 else f i j :=
    fun i ↦ prod_erase_eq_ite i (f i)
  have hR : ∀ j, (∏ i ∈ Finset.univ.erase j, f i j) = ∏ i : Fin n, if j = i then 1 else f i j :=
    fun j ↦ by rw [prod_erase_eq_ite j (fun i ↦ f i j)]; simp_rw [eq_comm]
  simp_rw [hL, hR]; exact Finset.prod_comm

private theorem prod_erase_perm {M : Type*} [CommMonoid M] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : Fin n → Fin n → M) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, f (σ i) (σ j)) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, f i j := by
  simp_rw [fun i ↦ prod_erase_eq_ite i (fun j ↦ f (σ i) (σ j)), fun i ↦ prod_erase_eq_ite i (f i)]
  exact (Finset.prod_congr rfl fun i _ ↦ Fintype.prod_equiv σ _ _ fun j ↦ by
    simp [σ.injective.eq_iff]).trans (Fintype.prod_equiv σ _ _ fun _ ↦ rfl)

/-- The involution `τ : (u_i, v_a) ↦ (v_i⁻¹, u_a⁻¹)` sends `symNumU` to
`symNumV`. -/
theorem symNumU_inv_swap (sq st : K) {n : ℕ} (su sv : Fin n → K) (k : Fin n → ℕ) :
    symNumU sq st (fun i ↦ (sv i)⁻¹) (fun a ↦ (su a)⁻¹) k = symNumV sq st su sv k := by
  rw [symNumU, symNumV, prod_erase_comm (fun i j ↦ symQPochhammerNat
    (st⁻¹ * sq ^ (-(k j : ℤ)) * ((sv i)⁻¹ / (sv j)⁻¹)) sq (k i)), Finset.prod_comm]
  simp only [inv_div_inv]
/-- The involution `τ` sends `symNumV` to `symNumU`. -/
theorem symNumV_inv_swap (sq st : K) {n : ℕ} (su sv : Fin n → K) (k : Fin n → ℕ) :
    symNumV sq st (fun i ↦ (sv i)⁻¹) (fun a ↦ (su a)⁻¹) k = symNumU sq st su sv k := by
  simpa only [inv_inv] using (symNumU_inv_swap sq st (fun i ↦ (sv i)⁻¹) (fun a ↦ (su a)⁻¹) k).symm
/-- The involution `τ` exchanges `symTermU` and `symTermV`. -/
theorem symTermU_inv_swap (sq st : K) {n : ℕ} (su sv : Fin n → K) (k : Fin n → ℕ) :
    symTermU sq st (fun i ↦ (sv i)⁻¹) (fun a ↦ (su a)⁻¹) k = symTermV sq st su sv k := by
  rw [symTermU, symTermV, symNumU_inv_swap, symNumU_inv_swap]
/-- The involution `τ` exchanges `symTermV` and `symTermU`. -/
theorem symTermV_inv_swap (sq st : K) {n : ℕ} (su sv : Fin n → K) (k : Fin n → ℕ) :
    symTermV sq st (fun i ↦ (sv i)⁻¹) (fun a ↦ (su a)⁻¹) k = symTermU sq st su sv k := by
  rw [symTermV, symTermU, symNumV_inv_swap, symNumV_inv_swap]
/-- The involution `τ` exchanges `symSumU` and `symSumV`. -/
theorem symSumU_inv_swap (sq st : K) {n : ℕ} (M : ℕ) (su sv : Fin n → K) :
    symSumU sq st M (fun i ↦ (sv i)⁻¹) (fun a ↦ (su a)⁻¹) = symSumV sq st M su sv := by
  simp only [symSumU, symSumV, symTermU_inv_swap]
/-- The involution `τ` exchanges `symSumV` and `symSumU`. -/
theorem symSumV_inv_swap (sq st : K) {n : ℕ} (M : ℕ) (su sv : Fin n → K) :
    symSumV sq st M (fun i ↦ (sv i)⁻¹) (fun a ↦ (su a)⁻¹) = symSumU sq st M su sv := by
  simp only [symSumV, symSumU, symTermV_inv_swap]
/-- The involution `τ` negates `symDiffW`. -/
theorem symDiffW_inv_swap (sq st : K) {n : ℕ} (M : ℕ) (su sv : Fin n → K) :
    symDiffW sq st M (fun i ↦ (sv i)⁻¹) (fun a ↦ (su a)⁻¹) = -symDiffW sq st M su sv := by
  rw [symDiffW, symDiffW, symSumU_inv_swap, symSumV_inv_swap, neg_sub]
/-- The involution `τ` sends `trigTermLHS` to `trigTermRHS`. -/
theorem trigTermLHS_inv_swap (q t : K) {n : ℕ} (u v : Fin n → K) (k : Fin n → ℕ) :
    trigTermLHS q t (fun i ↦ (v i)⁻¹) (fun a ↦ (u a)⁻¹) k = trigTermRHS q t u v k := by
  rw [trigTermLHS, trigTermRHS, prod_erase_comm (fun i j ↦
    TauCeti.qPochhammer (t⁻¹ * q ^ (-(k j : ℤ)) * ((v i)⁻¹ / (v j)⁻¹)) q (k i) /
      TauCeti.qPochhammer (q ^ (-(k j : ℤ)) * ((v i)⁻¹ / (v j)⁻¹)) q (k i)), Finset.prod_comm]
  simp only [inv_div_inv]
/-- The involution `τ` sends `trigTermRHS` to `trigTermLHS`. -/
theorem trigTermRHS_inv_swap (q t : K) {n : ℕ} (u v : Fin n → K) (k : Fin n → ℕ) :
    trigTermRHS q t (fun i ↦ (v i)⁻¹) (fun a ↦ (u a)⁻¹) k = trigTermLHS q t u v k := by
  simpa only [inv_inv] using (trigTermLHS_inv_swap q t (fun i ↦ (v i)⁻¹) (fun a ↦ (u a)⁻¹) k).symm
/-- The involution `τ` exchanges `trigSumLHS` and `trigSumRHS`. -/
theorem trigSumLHS_inv_swap (q t : K) {n : ℕ} (M : ℕ) (u v : Fin n → K) :
    trigSumLHS q t M (fun i ↦ (v i)⁻¹) (fun a ↦ (u a)⁻¹) = trigSumRHS q t M u v := by
  simp only [trigSumLHS, trigSumRHS, trigTermLHS_inv_swap]
/-- The involution `τ` exchanges `trigSumRHS` and `trigSumLHS`. -/
theorem trigSumRHS_inv_swap (q t : K) {n : ℕ} (M : ℕ) (u v : Fin n → K) :
    trigSumRHS q t M (fun i ↦ (v i)⁻¹) (fun a ↦ (u a)⁻¹) = trigSumLHS q t M u v := by
  simp only [trigSumRHS, trigSumLHS, trigTermRHS_inv_swap]

/-! #### Bridge between `(1.5)` and `(2.1)` -/

private def symPrefactor (sz sq : K) (m : ℕ) : K :=
  (-1 : K) ^ m * sz⁻¹ ^ m * sq⁻¹ ^ (m * (m - 1) / 2)

private def symUConst (sq : K) {n : ℕ} (su sv : Fin n → K) (k : Fin n → ℕ) : K :=
  (∏ i : Fin n, symPrefactor sq sq (k i)) *
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
      symPrefactor (sq ^ (-(k j : ℤ)) * (su i / su j)) sq (k i)) *
    (∏ a : Fin n, ∏ j : Fin n, symPrefactor (su j / sv a) sq (k j))

private theorem symUConst_ne_zero {sq : K} (hsq : sq ≠ 0) {n : ℕ} {su sv : Fin n → K}
    (hsu : ∀ i, su i ≠ 0) (hsv : ∀ a, sv a ≠ 0) (k : Fin n → ℕ) : symUConst sq su sv k ≠ 0 := by
  have hp : ∀ {sz : K} (m : ℕ), sz ≠ 0 → symPrefactor sz sq m ≠ 0 := fun m hsz ↦
    mul_ne_zero (mul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero m (inv_ne_zero hsz))) (pow_ne_zero _ (inv_ne_zero hsq))
  exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hp (k i) hsq)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
      hp _ (mul_ne_zero (zpow_ne_zero _ hsq) (div_ne_zero (hsu i) (hsu j)))))
    (Finset.prod_ne_zero_iff.mpr fun a _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
      hp (k j) (div_ne_zero (hsu j) (hsv a)))

private theorem sq_zpow_sq (x : K) (m : ℤ) : (x ^ m) ^ 2 = (x ^ 2) ^ m := by
  rw [← zpow_natCast (x ^ m) 2, ← zpow_mul, mul_comm m _, zpow_mul, zpow_natCast]

private theorem symNumU_eq_mul_trigNum {sq st : K} (hsq : sq ≠ 0) (hst : st ≠ 0)
    {n : ℕ} {su sv : Fin n → K} (hsu : ∀ i, su i ≠ 0) (hsv : ∀ a, sv a ≠ 0) (k : Fin n → ℕ) :
    symNumU sq st su sv k = st ^ (-2 * ((∑ i, k i : ℕ) : ℤ)) * symUConst sq su sv k *
      ((∏ i : Fin n, TauCeti.qPochhammer (sq ^ 2 * st ^ 2) (sq ^ 2) (k i)) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
          TauCeti.qPochhammer
            ((st ^ 2)⁻¹ * (sq ^ 2) ^ (-(k j : ℤ)) * (su i ^ 2 / su j ^ 2)) (sq ^ 2) (k i)) *
        (∏ a : Fin n, ∏ j : Fin n,
          TauCeti.qPochhammer (st ^ 2 * (su j ^ 2 / sv a ^ 2)) (sq ^ 2) (k j))) := by
  rw [symNumU, symUConst]
  have hmul : ∀ {sa sz : K} (m : ℕ), sa ≠ 0 → sz ≠ 0 → symQPochhammerNat (sa * sz) sq m =
      sa⁻¹ ^ m * symPrefactor sz sq m * TauCeti.qPochhammer (sa ^ 2 * sz ^ 2) (sq ^ 2) m :=
    fun m hsa hsz ↦ by
      rw [symQPochhammerNat_eq_qPochhammer (mul_ne_zero hsa hsz) hsq]
      simp only [symPrefactor, mul_inv, mul_pow]; ring
  have hfac1 : ∀ i : Fin n, symQPochhammerNat (sq * st) sq (k i) = st⁻¹ ^ (k i) *
      symPrefactor sq sq (k i) * TauCeti.qPochhammer (sq ^ 2 * st ^ 2) (sq ^ 2) (k i) := fun i ↦ by
    rw [mul_comm sq st, hmul _ hst hsq, mul_comm (st ^ 2)]
  have hfac2 : ∀ i j : Fin n,
      symQPochhammerNat (st⁻¹ * sq ^ (-(k j : ℤ)) * (su i / su j)) sq (k i) =
        st ^ (k i) * symPrefactor (sq ^ (-(k j : ℤ)) * (su i / su j)) sq (k i) *
          TauCeti.qPochhammer
            ((st ^ 2)⁻¹ * (sq ^ 2) ^ (-(k j : ℤ)) * (su i ^ 2 / su j ^ 2)) (sq ^ 2) (k i) :=
    fun i j ↦ by
      rw [mul_assoc st⁻¹, hmul _ (inv_ne_zero hst)
        (mul_ne_zero (zpow_ne_zero _ hsq) (div_ne_zero (hsu i) (hsu j))), inv_inv]
      congr 2; rw [inv_pow, mul_pow, div_pow, sq_zpow_sq, mul_assoc]
  have hfac3 : ∀ a j : Fin n, symQPochhammerNat (st * (su j / sv a)) sq (k j) =
      st⁻¹ ^ (k j) * symPrefactor (su j / sv a) sq (k j) *
        TauCeti.qPochhammer (st ^ 2 * (su j ^ 2 / sv a ^ 2)) (sq ^ 2) (k j) := fun a j ↦ by
    rw [hmul _ hst (div_ne_zero (hsu j) (hsv a)), div_pow]
  have hst_pow : (∏ i : Fin n, st⁻¹ ^ (k i)) *
      (∏ i : Fin n, ∏ _j ∈ Finset.univ.erase i, st ^ (k i)) *
      (∏ _a : Fin n, ∏ j : Fin n, st⁻¹ ^ (k j)) = st ^ (-2 * ((∑ i, k i : ℕ) : ℤ)) := by
    cases n with
    | zero => simp
    | succ n =>
      have h1 : ∏ i : Fin (n + 1), st⁻¹ ^ (k i) = st ^ (-((∑ i, k i : ℕ) : ℤ)) := by
        rw [Finset.prod_pow_eq_pow_sum, inv_pow, ← zpow_natCast, ← zpow_neg]
      have h2 : (∏ i : Fin (n + 1), ∏ _j ∈ Finset.univ.erase i, st ^ (k i)) =
          st ^ ((n : ℤ) * ((∑ i, k i : ℕ) : ℤ)) := by
        have hin : ∀ i : Fin (n + 1), (∏ _j ∈ Finset.univ.erase i, st ^ (k i)) = (st ^ n) ^ (k i) :=
          fun i ↦ by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, ← pow_mul, ← pow_mul, mul_comm]
        rw [Finset.prod_congr rfl fun i _ ↦ hin i, Finset.prod_pow_eq_pow_sum, ← pow_mul,
          ← zpow_natCast, Nat.cast_mul]
      have h3 : (∏ _a : Fin (n + 1), ∏ j : Fin (n + 1), st⁻¹ ^ (k j)) =
          st ^ (-(((n : ℤ) + 1) * ((∑ i, k i : ℕ) : ℤ))) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum,
          ← pow_mul, inv_pow, ← zpow_natCast, ← zpow_neg, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          mul_comm _ ((n : ℤ) + 1)]
      rw [h3, h1, h2, ← zpow_add₀ hst, ← zpow_add₀ hst]; congr 1; ring
  simp_rw [hfac1, hfac2, hfac3, Finset.prod_mul_distrib]; rw [← hst_pow]; ring

/-- Bridge between `symTermU` and `trigTermLHS` (`(2.1)` ↔ `(1.5)`). -/
theorem symTermU_eq_mul_trigTermLHS {sq st : K} (hsq : sq ≠ 0) (hst : st ≠ 0)
    {n M : ℕ} {su sv : Fin n → K} (hsu : ∀ i, su i ≠ 0) (hsv : ∀ a, sv a ≠ 0)
    {k : Fin n → ℕ} (hk : k ∈ weakCompositions n M) :
    symTermU sq st su sv k = st ^ (-2 * (M : ℤ)) *
      trigTermLHS (sq ^ 2) (st ^ 2) (fun i ↦ su i ^ 2) (fun a ↦ sv a ^ 2) k := by
  rw [mem_weakCompositions] at hk
  rw [symTermU, trigTermLHS, symNumU_eq_mul_trigNum hsq hst hsu hsv k,
    symNumU_eq_mul_trigNum hsq one_ne_zero hsu hsv k, hk]
  simp only [one_zpow, one_mul, mul_one, one_pow, inv_one,
    Finset.prod_div_distrib, div_mul_div_comm]
  rw [mul_assoc (st ^ (-2 * (M : ℤ))), mul_div_assoc,
    mul_div_mul_left _ _ (symUConst_ne_zero hsq hsu hsv k)]
/-- Bridge between `symTermV` and `trigTermRHS` (`(2.1)` ↔ `(1.5)`). -/
theorem symTermV_eq_mul_trigTermRHS {sq st : K} (hsq : sq ≠ 0) (hst : st ≠ 0)
    {n M : ℕ} {su sv : Fin n → K} (hsu : ∀ i, su i ≠ 0) (hsv : ∀ a, sv a ≠ 0)
    {k : Fin n → ℕ} (hk : k ∈ weakCompositions n M) :
    symTermV sq st su sv k = st ^ (-2 * (M : ℤ)) *
      trigTermRHS (sq ^ 2) (st ^ 2) (fun i ↦ su i ^ 2) (fun a ↦ sv a ^ 2) k := by
  have h := symTermU_eq_mul_trigTermLHS hsq hst
    (su := fun i ↦ (sv i)⁻¹) (sv := fun a ↦ (su a)⁻¹)
    (fun i ↦ inv_ne_zero (hsv i)) (fun a ↦ inv_ne_zero (hsu a)) hk
  rw [symTermU_inv_swap] at h; rw [h, ← trigTermLHS_inv_swap]; simp only [inv_pow]
/-- Bridge between `symSumU` and `trigSumLHS`. -/
theorem symSumU_eq_mul_trigSumLHS {sq st : K} (hsq : sq ≠ 0) (hst : st ≠ 0)
    {n : ℕ} (M : ℕ) {su sv : Fin n → K} (hsu : ∀ i, su i ≠ 0) (hsv : ∀ a, sv a ≠ 0) :
    symSumU sq st M su sv = st ^ (-2 * (M : ℤ)) *
      trigSumLHS (sq ^ 2) (st ^ 2) M (fun i ↦ su i ^ 2) (fun a ↦ sv a ^ 2) := by
  rw [symSumU, trigSumLHS, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk ↦ symTermU_eq_mul_trigTermLHS hsq hst hsu hsv hk
/-- Bridge between `symSumV` and `trigSumRHS`. -/
theorem symSumV_eq_mul_trigSumRHS {sq st : K} (hsq : sq ≠ 0) (hst : st ≠ 0)
    {n : ℕ} (M : ℕ) {su sv : Fin n → K} (hsu : ∀ i, su i ≠ 0) (hsv : ∀ a, sv a ≠ 0) :
    symSumV sq st M su sv = st ^ (-2 * (M : ℤ)) *
      trigSumRHS (sq ^ 2) (st ^ 2) M (fun i ↦ su i ^ 2) (fun a ↦ sv a ^ 2) := by
  rw [symSumV, trigSumRHS, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk ↦ symTermV_eq_mul_trigTermRHS hsq hst hsu hsv hk

/-! ### Permutation symmetry, homogeneity, and vanishing on `u_i = t⁻¹ v_i` -/

private theorem prod3_perm {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (f : ℕ → K)
    (g : ℕ → ℕ → K → K) (h : ℕ → K → K) (u v : Fin n → K) (k : Fin n → ℕ) :
    (∏ i : Fin n, f (k i)) * (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, g (k i) (k j) ((u ∘ σ) i /
        (u ∘ σ) j)) * (∏ a : Fin n, ∏ j : Fin n, h (k j) ((u ∘ σ) j / (v ∘ τ) a)) =
      (∏ i : Fin n, f (k (σ.symm i))) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, g (k (σ.symm i)) (k (σ.symm j)) (u i / u j)) *
        (∏ a : Fin n, ∏ j : Fin n, h (k (σ.symm j)) (u j / v a)) := by
  rw [(Fintype.prod_equiv σ.symm (fun i ↦ f (k (σ.symm i))) (fun i ↦ f (k i)) fun _ ↦ rfl).symm,
    show (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, g (k i) (k j) ((u ∘ σ) i / (u ∘ σ) j)) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, g (k (σ.symm i)) (k (σ.symm j)) (u i / u j) from by
        simpa [Function.comp_apply] using prod_erase_perm σ fun i j ↦
          g (k (σ.symm i)) (k (σ.symm j)) (u i / u j),
    Fintype.prod_equiv τ _ (fun a ↦ ∏ j : Fin n, h (k (σ.symm j)) (u j / v a)) fun _ ↦
      Fintype.prod_equiv σ _ _ fun _ ↦ by simp [Function.comp_apply]]

/-- Permutation invariance of `symSumU`. -/
theorem symSumU_perm (sq st : K) {n : ℕ} (M : ℕ) (σ τ : Equiv.Perm (Fin n)) (su sv : Fin n → K) :
    symSumU sq st M (su ∘ σ) (sv ∘ τ) = symSumU sq st M su sv := by
  have hnum : ∀ (s : K) (k : Fin n → ℕ),
      symNumU sq s (su ∘ σ) (sv ∘ τ) k = symNumU sq s su sv (k ∘ σ.symm) := fun s k ↦
    prod3_perm σ τ (fun m ↦ symQPochhammerNat (sq * s) sq m)
      (fun mi mj r ↦ symQPochhammerNat (s⁻¹ * sq ^ (-(mj : ℤ)) * r) sq mi)
      (fun mj r ↦ symQPochhammerNat (s * r) sq mj) su sv k
  rw [symSumU, symSumU]; simp_rw [symTermU, hnum]
  exact sum_weakCompositions_comp_perm n M σ.symm (symTermU sq st su sv)
/-- Permutation invariance of `symSumV`. -/
theorem symSumV_perm (sq st : K) {n : ℕ} (M : ℕ) (σ τ : Equiv.Perm (Fin n)) (su sv : Fin n → K) :
    symSumV sq st M (su ∘ σ) (sv ∘ τ) = symSumV sq st M su sv := by
  rw [← symSumU_inv_swap, ← symSumU_inv_swap]
  exact symSumU_perm sq st M τ σ (fun i ↦ (sv i)⁻¹) (fun a ↦ (su a)⁻¹)
/-- Permutation invariance of `symDiffW`. -/
theorem symDiffW_perm (sq st : K) {n : ℕ} (M : ℕ) (σ τ : Equiv.Perm (Fin n)) (su sv : Fin n → K) :
    symDiffW sq st M (su ∘ σ) (sv ∘ τ) = symDiffW sq st M su sv := by
  rw [symDiffW, symDiffW, symSumU_perm, symSumV_perm]
/-- Permutation invariance of `trigSumLHS`. -/
theorem trigSumLHS_perm (q t : K) {n : ℕ} (M : ℕ) (σ τ : Equiv.Perm (Fin n)) (u v : Fin n → K) :
    trigSumLHS q t M (u ∘ σ) (v ∘ τ) = trigSumLHS q t M u v := by
  have hterm : ∀ k : Fin n → ℕ,
      trigTermLHS q t (u ∘ σ) (v ∘ τ) k = trigTermLHS q t u v (k ∘ σ.symm) := fun k ↦
    prod3_perm σ τ (fun m ↦ TauCeti.qPochhammer (q * t) q m / TauCeti.qPochhammer q q m)
      (fun mi mj r ↦ TauCeti.qPochhammer (t⁻¹ * q ^ (-(mj : ℤ)) * r) q mi /
        TauCeti.qPochhammer (q ^ (-(mj : ℤ)) * r) q mi)
      (fun mj r ↦ TauCeti.qPochhammer (t * r) q mj / TauCeti.qPochhammer r q mj) u v k
  rw [trigSumLHS, trigSumLHS]; simp_rw [hterm]
  exact sum_weakCompositions_comp_perm n M σ.symm (trigTermLHS q t u v)
/-- Permutation invariance of `trigSumRHS`. -/
theorem trigSumRHS_perm (q t : K) {n : ℕ} (M : ℕ) (σ τ : Equiv.Perm (Fin n)) (u v : Fin n → K) :
    trigSumRHS q t M (u ∘ σ) (v ∘ τ) = trigSumRHS q t M u v := by
  rw [← trigSumLHS_inv_swap, ← trigSumLHS_inv_swap]
  exact trigSumLHS_perm q t M τ σ (fun i ↦ (v i)⁻¹) (fun a ↦ (u a)⁻¹)

/-- Degree-zero homogeneity of `symSumU` under simultaneous scaling `su, sv ↦ c * ·` (`c ≠ 0`). -/
theorem symSumU_smul (sq st : K) {n : ℕ} (M : ℕ) {c : K} (hc : c ≠ 0) (su sv : Fin n → K) :
    symSumU sq st M (fun i ↦ c * su i) (fun a ↦ c * sv a) = symSumU sq st M su sv := by
  simp only [symSumU, symTermU, symNumU, mul_div_mul_left _ _ hc]
/-- Degree-zero homogeneity of `symSumV`. -/
theorem symSumV_smul (sq st : K) {n : ℕ} (M : ℕ) {c : K} (hc : c ≠ 0) (su sv : Fin n → K) :
    symSumV sq st M (fun i ↦ c * su i) (fun a ↦ c * sv a) = symSumV sq st M su sv := by
  simp only [symSumV, symTermV, symNumV, mul_div_mul_left _ _ hc]
/-- Degree-zero homogeneity of `symDiffW`. -/
theorem symDiffW_smul (sq st : K) {n : ℕ} (M : ℕ) {c : K} (hc : c ≠ 0) (su sv : Fin n → K) :
    symDiffW sq st M (fun i ↦ c * su i) (fun a ↦ c * sv a) = symDiffW sq st M su sv := by
  rw [symDiffW, symDiffW, symSumU_smul sq st M hc, symSumV_smul sq st M hc]
/-- Degree-zero homogeneity of `trigSumLHS`. -/
theorem trigSumLHS_smul (q t : K) {n : ℕ} (M : ℕ) {c : K} (hc : c ≠ 0) (u v : Fin n → K) :
    trigSumLHS q t M (fun i ↦ c * u i) (fun a ↦ c * v a) = trigSumLHS q t M u v := by
  simp only [trigSumLHS, trigTermLHS, mul_div_mul_left _ _ hc]
/-- Degree-zero homogeneity of `trigSumRHS`. -/
theorem trigSumRHS_smul (q t : K) {n : ℕ} (M : ℕ) {c : K} (hc : c ≠ 0) (u v : Fin n → K) :
    trigSumRHS q t M (fun i ↦ c * u i) (fun a ↦ c * v a) = trigSumRHS q t M u v := by
  simp only [trigSumRHS, trigTermRHS, mul_div_mul_left _ _ hc]

private theorem exists_pos_coord_of_mem_weakCompositions {n M : ℕ} (hM : 1 ≤ M) {k : Fin n → ℕ}
    (hk : k ∈ weakCompositions n M) : ∃ j₀ : Fin n, 1 ≤ k j₀ := by
  rw [mem_weakCompositions] at hk
  by_contra hno; push Not at hno
  have hsum : ∑ j, k j = 0 := Finset.sum_eq_zero fun j _ ↦ by have := hno j; omega
  omega

/-- Vanishing of `symSumU` on `su i = st⁻¹ * sv i` when `M ≥ 1`. -/
theorem symSumU_eq_zero_of_eq_inv_mul (sq : K) {st : K} (hst : st ≠ 0) {n M : ℕ} (hM : 1 ≤ M)
    {su sv : Fin n → K} (hsv : ∀ a, sv a ≠ 0) (hplane : ∀ i, su i = st⁻¹ * sv i) :
    symSumU sq st M su sv = 0 := by
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  obtain ⟨j₀, hj₀⟩ := exists_pos_coord_of_mem_weakCompositions hM hk
  obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' hj₀
  have hfac : symQPochhammerNat (st * (su j₀ / sv j₀)) sq (k j₀) = 0 := by
    rw [hplane j₀, mul_div_cancel_right₀ _ (hsv j₀), mul_inv_cancel₀ hst, hm',
      symQPochhammerNat_succ_left]; simp
  have hC : (∏ a : Fin n, ∏ j : Fin n, symQPochhammerNat (st * (su j / sv a)) sq (k j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j₀) (Finset.prod_eq_zero (Finset.mem_univ j₀) hfac)
  rw [symTermU, symNumU, hC, mul_zero, zero_div]
/-- Vanishing of `symSumV` on `su i = st⁻¹ * sv i` when `M ≥ 1`. -/
theorem symSumV_eq_zero_of_eq_inv_mul (sq : K) {st : K} (hst : st ≠ 0) {n M : ℕ} (hM : 1 ≤ M)
    {su sv : Fin n → K} (hsv : ∀ a, sv a ≠ 0) (hplane : ∀ i, su i = st⁻¹ * sv i) :
    symSumV sq st M su sv = 0 := by
  have hsu : ∀ i, su i ≠ 0 := fun i ↦ by rw [hplane i]; exact mul_ne_zero (inv_ne_zero hst) (hsv i)
  rw [← symSumU_inv_swap]
  exact symSumU_eq_zero_of_eq_inv_mul sq hst hM (fun a ↦ inv_ne_zero (hsu a))
    (fun i ↦ by rw [hplane i]; field_simp [hst, hsv i])
/-- Vanishing of `symDiffW` on `su i = st⁻¹ * sv i`. -/
theorem symDiffW_eq_zero_of_eq_inv_mul (sq : K) {st : K} (hst : st ≠ 0) {n M : ℕ}
    {su sv : Fin n → K} (hsv : ∀ a, sv a ≠ 0) (hplane : ∀ i, su i = st⁻¹ * sv i) :
    symDiffW sq st M su sv = 0 := by
  cases M with
  | zero => simp
  | succ M =>
    rw [symDiffW, symSumU_eq_zero_of_eq_inv_mul sq hst (Nat.succ_pos _) hsv hplane,
      symSumV_eq_zero_of_eq_inv_mul sq hst (Nat.succ_pos _) hsv hplane, sub_zero]
/-- Vanishing of `trigSumLHS` on `u i = t⁻¹ * v i` when `M ≥ 1`. -/
theorem trigSumLHS_eq_zero_of_eq_inv_mul (q : K) {t : K} (ht : t ≠ 0) {n M : ℕ} (hM : 1 ≤ M)
    {u v : Fin n → K} (hv : ∀ a, v a ≠ 0) (hplane : ∀ i, u i = t⁻¹ * v i) :
    trigSumLHS q t M u v = 0 := by
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  obtain ⟨j₀, hj₀⟩ := exists_pos_coord_of_mem_weakCompositions hM hk
  obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' hj₀
  have hfac : TauCeti.qPochhammer (t * (u j₀ / v j₀)) q (k j₀) = 0 := by
    rw [hplane j₀, mul_div_cancel_right₀ _ (hv j₀), mul_inv_cancel₀ ht, hm']
    exact TauCeti.qPochhammer_one_left_succ q m'
  have hC : (∏ a : Fin n, ∏ j : Fin n, TauCeti.qPochhammer (t * (u j / v a)) q (k j) /
      TauCeti.qPochhammer (u j / v a) q (k j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j₀)
      (Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hfac, zero_div]))
  rw [trigTermLHS, hC, mul_zero]
/-- Vanishing of `trigSumRHS` on `u i = t⁻¹ * v i` when `M ≥ 1`. -/
theorem trigSumRHS_eq_zero_of_eq_inv_mul (q : K) {t : K} (ht : t ≠ 0) {n M : ℕ} (hM : 1 ≤ M)
    {u v : Fin n → K} (hv : ∀ a, v a ≠ 0) (hplane : ∀ i, u i = t⁻¹ * v i) :
    trigSumRHS q t M u v = 0 := by
  have hu : ∀ i, u i ≠ 0 := fun i ↦ by rw [hplane i]; exact mul_ne_zero (inv_ne_zero ht) (hv i)
  rw [← trigSumLHS_inv_swap]
  exact trigSumLHS_eq_zero_of_eq_inv_mul q ht hM (fun a ↦ inv_ne_zero (hu a))
    (fun i ↦ by rw [hplane i]; field_simp [ht, hv i])

/-! ### Pairing identity `\label{p13}` / `\label{p14}` and reduced denominators -/

private theorem split_prod_pair {n : ℕ} {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂)
    (f : Fin n → K) (g : Fin n → Fin n → K) (h : Fin n → Fin n → K) :
    (∏ i : Fin n, f i) * (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, g i j) *
        (∏ a : Fin n, ∏ j : Fin n, h a j) = (f i₁ * f i₂ * g i₁ i₂ * g i₂ i₁) *
      (∏ j ∈ (Finset.univ.erase i₁).erase i₂, g i₁ j * g i₂ j * g j i₁ * g j i₂) *
      (∏ a : Fin n, h a i₁ * h a i₂) * ((∏ i ∈ (Finset.univ.erase i₁).erase i₂, f i) *
        (∏ i ∈ (Finset.univ.erase i₁).erase i₂,
          ∏ j ∈ ((Finset.univ.erase i₁).erase i₂).erase i, g i j) *
        (∏ a : Fin n, ∏ j ∈ (Finset.univ.erase i₁).erase i₂, h a j)) := by
  set S : Finset (Fin n) := (Finset.univ.erase i₁).erase i₂
  have hi₂_mem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ i₂⟩
  have hi₁_mem : i₁ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i₁⟩
  have hpair : ∀ φ : Fin n → K, (∏ i : Fin n, φ i) = φ i₁ * φ i₂ * ∏ i ∈ S, φ i := fun φ ↦ by
    rw [← Finset.mul_prod_erase Finset.univ φ (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase (Finset.univ.erase i₁) φ hi₂_mem, mul_assoc]
  have hg_S : ∀ i ∈ S, (∏ j ∈ Finset.univ.erase i, g i j) =
      (g i i₁ * g i i₂) * ∏ j ∈ S.erase i, g i j := fun i hiS ↦ by
    have hm1 : i₁ ∈ Finset.univ.erase i := Finset.mem_erase.mpr
      ⟨(Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hiS)).symm, Finset.mem_univ i₁⟩
    have hm2 : i₂ ∈ (Finset.univ.erase i).erase i₁ := Finset.mem_erase.mpr ⟨hi.symm,
      Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hiS).symm, Finset.mem_univ i₂⟩⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) (g i) hm1,
      ← Finset.mul_prod_erase ((Finset.univ.erase i).erase i₁) (g i) hm2,
      show ((Finset.univ.erase i).erase i₁).erase i₂ = S.erase i by
        ext x; simp only [S, Finset.mem_erase]; tauto, mul_assoc]
  have hg : (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, g i j) = (g i₁ i₂ * g i₂ i₁) *
      (∏ j ∈ S, g i₁ j * g i₂ j * g j i₁ * g j i₂) * (∏ i ∈ S, ∏ j ∈ S.erase i, g i j) := by
    rw [hpair (fun i ↦ ∏ j ∈ Finset.univ.erase i, g i j),
      ← Finset.mul_prod_erase (Finset.univ.erase i₁) (g i₁) hi₂_mem,
      ← Finset.mul_prod_erase (Finset.univ.erase i₂) (g i₂) hi₁_mem,
      show (Finset.univ.erase i₂).erase i₁ = S by ext x; simp only [S, Finset.mem_erase]; tauto,
      Finset.prod_congr rfl hg_S]; simp_rw [Finset.prod_mul_distrib]; ring
  rw [hpair f, hg, show (∏ a : Fin n, ∏ j : Fin n, h a j) =
    (∏ a : Fin n, h a i₁ * h a i₂) * ∏ a : Fin n, ∏ j ∈ S, h a j by
      simp_rw [fun a ↦ hpair (h a), Finset.prod_mul_distrib]]; ring

/-- Product-pair comparison lemma across the pairing involution `swapShift`. -/
theorem symProd_pair_eq {sq st : K} (hsq : sq ≠ 0) {n M : ℕ}
    (su sv : Fin n → K) {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂) {p : ℤ} {k : Fin n → ℕ}
    (hk : k ∈ groupI n M i₁ i₂ p) (hu : su i₁ = sq ^ p * su i₂) (g₁ g₂ : Fin n → Fin n → K)
    (hg₁ : ∀ i j, ¬ (i = i₁ ∧ j = i₂) → ¬ (i = i₂ ∧ j = i₁) →
      g₁ i j = symQPochhammerNat (st⁻¹ * sq ^ (-(k j : ℤ)) * (su i / su j)) sq (k i))
    (hg₂ : ∀ i j, ¬ (i = i₁ ∧ j = i₂) → ¬ (i = i₂ ∧ j = i₁) →
      g₂ i j = symQPochhammerNat
        (st⁻¹ * sq ^ (-(swapShift i₁ i₂ p k j : ℤ)) * (su i / su j)) sq (swapShift i₁ i₂ p k i))
    (hA : symQPochhammerNat (sq * st) sq (k i₁) * symQPochhammerNat (sq * st) sq (k i₂) *
        g₁ i₁ i₂ * g₁ i₂ i₁ = symQPochhammerNat (sq * st) sq (swapShift i₁ i₂ p k i₁) *
        symQPochhammerNat (sq * st) sq (swapShift i₁ i₂ p k i₂) * g₂ i₁ i₂ * g₂ i₂ i₁) :
    (∏ i : Fin n, symQPochhammerNat (sq * st) sq (k i)) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, g₁ i j) *
        (∏ a : Fin n, ∏ j : Fin n, symQPochhammerNat (st * (su j / sv a)) sq (k j)) =
      (∏ i : Fin n, symQPochhammerNat (sq * st) sq (swapShift i₁ i₂ p k i)) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, g₂ i j) *
        (∏ a : Fin n, ∏ j : Fin n,
          symQPochhammerNat (st * (su j / sv a)) sq (swapShift i₁ i₂ p k j)) := by
  set k' := swapShift i₁ i₂ p k; set S := (Finset.univ.erase i₁).erase i₂
  rw [split_prod_pair hi, split_prod_pair hi, mem_groupI] at *
  rcases hk with ⟨_, hlo, hhi⟩
  have h1 : 0 ≤ (k i₂ : ℤ) - p := by omega
  have h2 : 0 ≤ (k i₁ : ℤ) + p := by omega
  have hk'1 : k' i₁ = ((k i₂ : ℤ) - p).toNat := swapShift_apply_left hi p k
  have hk'2 : k' i₂ = ((k i₁ : ℤ) + p).toNat := swapShift_apply_right i₁ i₂ p k
  have hk'S : ∀ i ∈ S, k' i = k i := fun i hiS ↦ swapShift_apply_of_ne
    (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hiS)) (Finset.ne_of_mem_erase hiS) p k
  have hBprod : (∏ j ∈ S, g₁ i₁ j * g₁ i₂ j * g₁ j i₁ * g₁ j i₂) =
      ∏ j ∈ S, g₂ i₁ j * g₂ i₂ j * g₂ j i₁ * g₂ j i₂ := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj1 : j ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
    have hj2 : j ≠ i₂ := Finset.ne_of_mem_erase hj
    rw [hg₁ i₁ j (fun h ↦ hj2 h.2) (fun h ↦ hi h.1),
      hg₁ i₂ j (fun h ↦ hi.symm h.1) (fun h ↦ hj1 h.2),
      hg₁ j i₁ (fun h ↦ hj1 h.1) (fun h ↦ hj2 h.1), hg₁ j i₂ (fun h ↦ hj1 h.1) (fun h ↦ hj2 h.1),
      hg₂ i₁ j (fun h ↦ hj2 h.2) (fun h ↦ hi h.1),
      hg₂ i₂ j (fun h ↦ hi.symm h.1) (fun h ↦ hj1 h.2),
      hg₂ j i₁ (fun h ↦ hj1 h.1) (fun h ↦ hj2 h.1), hg₂ j i₂ (fun h ↦ hj1 h.1) (fun h ↦ hj2 h.1)]
    have hk'j := hk'S j hj
    have h12 : symQPochhammerNat (st⁻¹ * sq ^ (-(k j : ℤ)) * (su i₁ / su j)) sq (k i₁) *
          symQPochhammerNat (st⁻¹ * sq ^ (-(k j : ℤ)) * (su i₂ / su j)) sq (k i₂) =
        symQPochhammerNat (st⁻¹ * sq ^ (-(k' j : ℤ)) * (su i₁ / su j)) sq (k' i₁) *
          symQPochhammerNat (st⁻¹ * sq ^ (-(k' j : ℤ)) * (su i₂ / su j)) sq (k' i₂) := by
      rw [hk'j, hk'1, hk'2, show st⁻¹ * sq ^ (-(k j : ℤ)) * (su i₁ / su j) =
        sq ^ p * (st⁻¹ * sq ^ (-(k j : ℤ)) * (su i₂ / su j)) by rw [hu, mul_div_assoc]; ring]
      exact symQPochhammerNat_shift_mul hsq h2 h1
    have h34 : symQPochhammerNat (st⁻¹ * sq ^ (-(k i₁ : ℤ)) * (su j / su i₁)) sq (k j) =
        symQPochhammerNat (st⁻¹ * sq ^ (-(k' i₂ : ℤ)) * (su j / su i₂)) sq (k' j) := by
      rw [hk'j, hu, mul_comm (sq ^ p) (su i₂), ← div_div, div_eq_mul_inv (su j / su i₂),
        show -((k' i₂ : ℤ)) = -(k i₁ : ℤ) - p by rw [hk'2]; omega, zpow_sub₀ hsq,
        div_eq_mul_inv (sq ^ (-(k i₁ : ℤ)))]; congr 1; ring
    have h43 : symQPochhammerNat (st⁻¹ * sq ^ (-(k i₂ : ℤ)) * (su j / su i₂)) sq (k j) =
        symQPochhammerNat (st⁻¹ * sq ^ (-(k' i₁ : ℤ)) * (su j / su i₁)) sq (k' j) := by
      rw [hk'j, hu, mul_comm (sq ^ p) (su i₂), ← div_div, div_eq_mul_inv (su j / su i₂),
        show -(k i₂ : ℤ) = -((k' i₁ : ℤ)) - p by rw [hk'1]; omega, zpow_sub₀ hsq,
        div_eq_mul_inv (sq ^ (-((k' i₁ : ℤ))))]; congr 1; ring
    rw [mul_assoc _ (symQPochhammerNat (st⁻¹ * sq ^ (-(k i₁ : ℤ)) * (su j / su i₁)) sq (k j)),
      h12, h34, h43]; ring
  have hCprod : (∏ a : Fin n, symQPochhammerNat (st * (su i₁ / sv a)) sq (k i₁) *
        symQPochhammerNat (st * (su i₂ / sv a)) sq (k i₂)) =
      ∏ a : Fin n, symQPochhammerNat (st * (su i₁ / sv a)) sq (k' i₁) *
        symQPochhammerNat (st * (su i₂ / sv a)) sq (k' i₂) :=
    Finset.prod_congr rfl fun a _ ↦ by
      rw [hk'1, hk'2, show st * (su i₁ / sv a) = sq ^ p * (st * (su i₂ / sv a)) by
        rw [hu, mul_div_assoc]; ring]
      exact symQPochhammerNat_shift_mul hsq h2 h1
  have htail : (∏ i ∈ S, symQPochhammerNat (sq * st) sq (k i)) *
        (∏ i ∈ S, ∏ j ∈ S.erase i, g₁ i j) *
        (∏ a : Fin n, ∏ j ∈ S, symQPochhammerNat (st * (su j / sv a)) sq (k j)) =
      (∏ i ∈ S, symQPochhammerNat (sq * st) sq (k' i)) * (∏ i ∈ S, ∏ j ∈ S.erase i, g₂ i j) *
        (∏ a : Fin n, ∏ j ∈ S, symQPochhammerNat (st * (su j / sv a)) sq (k' j)) := by
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun i hiS ↦ by rw [hk'S i hiS])
      (Finset.prod_congr rfl fun i hiS ↦ Finset.prod_congr rfl fun j hjS ↦ ?_))
      (Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun j hjS ↦ by rw [hk'S j hjS])
    have hi1 : i ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hiS)
    have hi2 : i ≠ i₂ := Finset.ne_of_mem_erase hiS
    rw [hg₁ i j (fun h ↦ hi1 h.1) (fun h ↦ hi2 h.1), hg₂ i j (fun h ↦ hi1 h.1) (fun h ↦ hi2 h.1),
      hk'S i hiS, hk'S j (Finset.mem_of_mem_erase hjS)]
  rw [hA, hBprod, hCprod, htail]

/-- Pairing identity `\label{p13}` / `\label{p14}`: at `su i₁ = sq ^ p * su i₂`, `symNumU` agrees
at `k ∈ groupI n M i₁ i₂ p` and `swapShift i₁ i₂ p k ∈ groupII n M i₁ i₂ p`. -/
theorem symNumU_eq_swapShift_of_mem_groupI {sq st : K} (hsq : sq ≠ 0) {n M : ℕ}
    (su sv : Fin n → K) {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂) {p : ℤ} {k : Fin n → ℕ}
    (hk : k ∈ groupI n M i₁ i₂ p) (hsu₂ : su i₂ ≠ 0) (hu : su i₁ = sq ^ p * su i₂) :
    symNumU sq st su sv k = symNumU sq st su sv (swapShift i₁ i₂ p k) := by
  rw [symNumU, symNumU]
  refine symProd_pair_eq hsq su sv hi hk hu _ _ (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) ?_
  set k' := swapShift i₁ i₂ p k; rw [mem_groupI] at hk; rcases hk with ⟨_, hlo, hhi⟩
  have hr12 : su i₁ / su i₂ = sq ^ p := by rw [hu, mul_div_cancel_right₀ _ hsu₂]
  have hr21 : su i₂ / su i₁ = sq ^ (-p) := by
    rw [hu, div_mul_eq_div_div_swap, div_self hsu₂, one_div, zpow_neg]
  have hk'1 : k' i₁ = ((k i₂ : ℤ) - p).toNat := swapShift_apply_left hi p k
  have hk'2 : k' i₂ = ((k i₁ : ℤ) + p).toNat := swapShift_apply_right i₁ i₂ p k
  have href1 := symQPochhammerNat_reflect_mul (su := st) hsq (m := k i₁) (n := k i₂) (p := p)
    (by omega) (by omega)
  have href2 := symQPochhammerNat_reflect_mul (su := st) hsq (m := k i₂) (n := k i₁) (p := -p)
    (by omega) (by omega)
  rw [show st⁻¹ * sq ^ (-(k i₂ : ℤ)) * (su i₁ / su i₂) = sq ^ (-((k i₂ : ℤ) + -p)) * st⁻¹ by
      rw [hr12, mul_assoc st⁻¹, ← zpow_add₀ hsq, mul_comm st⁻¹]; congr 2; ring,
    show st⁻¹ * sq ^ (-(k i₁ : ℤ)) * (su i₂ / su i₁) = sq ^ (-((k i₁ : ℤ) + p)) * st⁻¹ by
      rw [hr21, mul_assoc st⁻¹, ← zpow_add₀ hsq, mul_comm st⁻¹]; congr 2; ring,
    show st⁻¹ * sq ^ (-(k' i₂ : ℤ)) * (su i₁ / su i₂) = sq ^ (-(k i₁ : ℤ)) * st⁻¹ by
      rw [hr12, hk'2, mul_assoc st⁻¹, ← zpow_add₀ hsq, mul_comm st⁻¹]; congr 2; omega,
    show st⁻¹ * sq ^ (-(k' i₁ : ℤ)) * (su i₂ / su i₁) = sq ^ (-(k i₂ : ℤ)) * st⁻¹ by
      rw [hr21, hk'1, mul_assoc st⁻¹, ← zpow_add₀ hsq, mul_comm st⁻¹]; congr 2; omega, hk'1, hk'2]
  have hsign : (-1 : K) ^ p * (-1 : K) ^ (-p) = 1 := by
    rw [← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), add_neg_cancel, zpow_zero]
  have hL : symQPochhammerNat (sq * st) sq (k i₁) * symQPochhammerNat (sq * st) sq (k i₂) *
      symQPochhammerNat (sq ^ (-((k i₂ : ℤ) + -p)) * st⁻¹) sq (k i₁) *
      symQPochhammerNat (sq ^ (-((k i₁ : ℤ) + p)) * st⁻¹) sq (k i₂) =
    (symQPochhammerNat (sq * st) sq (k i₁) *
      symQPochhammerNat (sq ^ (-((k i₁ : ℤ) + p)) * st⁻¹) sq (k i₂)) *
    (symQPochhammerNat (sq * st) sq (k i₂) *
      symQPochhammerNat (sq ^ (-((k i₂ : ℤ) + -p)) * st⁻¹) sq (k i₁)) := by ring
  rw [hL, href1, href2, show ((k i₂ : ℤ) + -p).toNat = ((k i₂ : ℤ) - p).toNat by omega,
    show ((k i₁ : ℤ) - -p).toNat = ((k i₁ : ℤ) + p).toNat by omega]
  calc _ = ((-1 : K) ^ p * (-1 : K) ^ (-p)) *
        (symQPochhammerNat (sq * st) sq ((k i₂ : ℤ) - p).toNat *
          symQPochhammerNat (sq * st) sq ((k i₁ : ℤ) + p).toNat *
          symQPochhammerNat (sq ^ (-(k i₁ : ℤ)) * st⁻¹) sq ((k i₂ : ℤ) - p).toNat *
          symQPochhammerNat (sq ^ (-(k i₂ : ℤ)) * st⁻¹) sq ((k i₁ : ℤ) + p).toNat) := by ring
    _ = _ := by rw [hsign, one_mul]

end FieldAlgebra

end Papers.arxiv_2303_07350

end
