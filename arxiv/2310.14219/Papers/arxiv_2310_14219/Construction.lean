module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu Liu and Chaoping Xing, "Nonlinear codes with low redundancy",
arXiv:2310.14219 (v1, 2023), https://arxiv.org/abs/2310.14219.
Original paper copyright (c) 2023 Shu Liu and Chaoping Xing, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.MDSDefect

import Mathlib.NumberTheory.Bertrand

/-!
# Section 3 (Core): Explicit Construction of Nonlinear Codes with Low Redundancy

This module formalizes the core construction, minimum distance proof, and pigeonhole cardinality
bound from Section 3 of Shu Liu and Chaoping Xing, *"Nonlinear codes with low redundancy"*
(`arXiv:2310.14219v1`, lines 374–431). Corollaries 3.4, 3.5, 3.7, Remarks 1 and 2, and Examples
3.3, 3.6, and 3.8 are formalized in `Papers.arxiv_2310_14219.Comparisons`.

## Main declarations

* `Papers.arxiv_2310_14219.leastPrimeGe`, `Papers.arxiv_2310_14219.codePrime`,
  `Papers.arxiv_2310_14219.leastPrimeGe_lt_two_mul`,
  `Papers.arxiv_2310_14219.codePrime_lt_two_mul_right`:
  the smallest prime $\ell \ge m$ (resp. $\ell \ge \max\{q, n\}$) and its Bertrand postulate upper
  bound $\ell < 2n$.
* `Papers.arxiv_2310_14219.momentSum`, `Papers.arxiv_2310_14219.vtModulus`,
  `Papers.arxiv_2310_14219.vtRsCode`, `Papers.arxiv_2310_14219.mem_vtRsCode`,
  `Papers.arxiv_2310_14219.mem_vtRsCode_iff_zmod`:
  the check-sum functions $t_j(\mathbf{x}) = \sum_{i=1}^n i^j x_i$ and the
  nonlinear code $\mathcal{C}_d(\mathbf{b}) \subseteq [0, q-1]^n$.
* `Papers.arxiv_2310_14219.sum_erased_eq_of_mem_vtRsCode`,
  `Papers.arxiv_2310_14219.sum_pow_mul_erased_zmod_eq_of_mem_vtRsCode`,
  `Papers.arxiv_2310_14219.isUnit_det_transpose_vandermonde_vtRsCode`,
  `Papers.arxiv_2310_14219.mulVec_transpose_vandermonde_vtRsCode_injective`,
  `Papers.arxiv_2310_14219.eq_of_mem_vtRsCode_of_card_compl_le`,
  `Papers.arxiv_2310_14219.lemma_3_1_canCorrectErasures`,
  `Papers.arxiv_2310_14219.lemma_3_1`, `Papers.arxiv_2310_14219.lemma_3_1_codePrime`,
  `Papers.arxiv_2310_14219.lemma_3_1_hammingMinDist`:
  Lemma 3.1 and its Vandermonde erasure-recovery proof.
* `Papers.arxiv_2310_14219.exists_card_vtRsCode_mul_ge_pow`,
  `Papers.arxiv_2310_14219.theorem_3_2_nat`, `Papers.arxiv_2310_14219.theorem_3_2_of_prime`,
  `Papers.arxiv_2310_14219.theorem_3_2`,
  `Papers.arxiv_2310_14219.minRedundancy_le_logb_of_prime`:
  Theorem 3.2 and the induced upper bound on $r_q(n, d)$.

## Source correspondence

* `main.tex` (Section 3, lines 374–431):
  * Line 381 and Equations `\label{eq:5}`, `\label{eq:6}` (lines 382–393):
    `leastPrimeGe`, `codePrime`, `momentSum`, `vtModulus`, `vtRsCode`.
  * Lemma 3.1 (`\label{lem:3.1}`, lines 396–415):
    `lemma_3_1_canCorrectErasures`, `lemma_3_1`, `lemma_3_1_codePrime`, `lemma_3_1_hammingMinDist`.
  * Theorem 3.2 (`\label{thm:3.2}`, lines 417–430):
    `exists_card_vtRsCode_mul_ge_pow`, `theorem_3_2_nat`, `theorem_3_2_of_prime`, `theorem_3_2`,
    `minRedundancy_le_logb_of_prime`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_14219

open Finset
open scoped Matrix

/-! ### 1. Least prime $\ell \ge \max\{q, n\}$ and Bertrand's postulate bound -/

section LeastPrime

/-- The smallest prime number greater than or equal to `m`. -/
def leastPrimeGe (m : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes m)

/-- Definitional expansion of `leastPrimeGe`. -/
theorem leastPrimeGe_def (m : ℕ) :
    leastPrimeGe m = Nat.find (Nat.exists_infinite_primes m) := rfl

/-- `leastPrimeGe m` is prime. -/
theorem prime_leastPrimeGe (m : ℕ) : Nat.Prime (leastPrimeGe m) :=
  (Nat.find_spec (Nat.exists_infinite_primes m)).2

/-- `leastPrimeGe m` is at least `m`. -/
theorem le_leastPrimeGe (m : ℕ) : m ≤ leastPrimeGe m :=
  (Nat.find_spec (Nat.exists_infinite_primes m)).1

/-- Any prime `p ≥ m` is at least `leastPrimeGe m`. -/
theorem leastPrimeGe_le_of_prime {m p : ℕ} (hp : Nat.Prime p) (hmp : m ≤ p) :
    leastPrimeGe m ≤ p :=
  Nat.find_min' (Nat.exists_infinite_primes m) ⟨hmp, hp⟩

/-- When `p` is prime, `leastPrimeGe p = p`. -/
@[simp]
theorem leastPrimeGe_eq_self_of_prime {p : ℕ} (hp : Nat.Prime p) :
    leastPrimeGe p = p :=
  le_antisymm (leastPrimeGe_le_of_prime hp le_rfl) (le_leastPrimeGe p)

/-- `leastPrimeGe m` is always at least `2`. -/
theorem two_le_leastPrimeGe (m : ℕ) : 2 ≤ leastPrimeGe m :=
  (prime_leastPrimeGe m).two_le

/-- By Bertrand's postulate, for `2 ≤ m`, the smallest prime `leastPrimeGe m ≥ m` satisfies
`leastPrimeGe m < 2 * m`. -/
theorem leastPrimeGe_lt_two_mul {m : ℕ} (hm : 2 ≤ m) : leastPrimeGe m < 2 * m := by
  by_cases hp : Nat.Prime m
  · rw [leastPrimeGe_eq_self_of_prime hp]; omega
  · obtain ⟨p, hp_prime, hmp, hp_le⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (m - 1) (by omega)
    have hle : leastPrimeGe m ≤ p := leastPrimeGe_le_of_prime hp_prime (by omega)
    omega

/-- The prime parameter $\ell = \mathrm{codePrime}(q, n)$, defined as the smallest prime satisfying
$\ell \ge \max\{q, n\}$ (Section 3, line 381). -/
def codePrime (q n : ℕ) : ℕ :=
  leastPrimeGe (max q n)

/-- Definitional expansion of `codePrime`. -/
theorem codePrime_def (q n : ℕ) : codePrime q n = leastPrimeGe (max q n) := rfl

/-- `codePrime q n` is prime. -/
theorem prime_codePrime (q n : ℕ) : Nat.Prime (codePrime q n) :=
  prime_leastPrimeGe (max q n)

/-- `max q n ≤ codePrime q n`. -/
theorem max_le_codePrime (q n : ℕ) : max q n ≤ codePrime q n :=
  le_leastPrimeGe (max q n)

/-- `q ≤ codePrime q n`. -/
theorem left_le_codePrime (q n : ℕ) : q ≤ codePrime q n :=
  le_trans (le_max_left q n) (max_le_codePrime q n)

/-- `n ≤ codePrime q n`. -/
theorem right_le_codePrime (q n : ℕ) : n ≤ codePrime q n :=
  le_trans (le_max_right q n) (max_le_codePrime q n)

/-- When `2 ≤ n` and `q ≤ n`, `codePrime q n < 2 * n`. -/
theorem codePrime_lt_two_mul_right {q n : ℕ} (hn2 : 2 ≤ n) (hqn : q ≤ n) :
    codePrime q n < 2 * n := by
  rw [codePrime_def, max_eq_right hqn]
  exact leastPrimeGe_lt_two_mul hn2

end LeastPrime

/-! ### 2. Check-sum functions $t_j(\mathbf{x})$ and code $\mathcal{C}_d(\mathbf{b})$ -/

section CodeDefinition

/-- The $j$-th moment check-sum function $t_j(\mathbf{x}) = \sum_{i=1}^n i^j x_i$
on $q$-ary words $\mathbf{x} \in [0, q-1]^n$, where 0-indexed coordinates `i : Fin n` correspond to
1-indexed positions `(i : ℕ) + 1`. -/
def momentSum {q n : ℕ} (j : ℕ) (x : Fin n → Fin q) : ℕ :=
  ∑ i : Fin n, ((i : ℕ) + 1) ^ j * (x i : ℕ)

/-- Definitional expansion of `momentSum`. -/
theorem momentSum_def {q n : ℕ} (j : ℕ) (x : Fin n → Fin q) :
    momentSum j x = ∑ i : Fin n, ((i : ℕ) + 1) ^ j * (x i : ℕ) := rfl

/-- At $j = 0$, $t_0(\mathbf{x}) = \sum_{i=1}^n x_i$. -/
@[simp]
theorem momentSum_zero {q n : ℕ} (x : Fin n → Fin q) :
    momentSum 0 x = ∑ i : Fin n, (x i : ℕ) := by
  simp [momentSum_def]

/-- The modulus $(d - 1)(q - 1) + 1$ for the zeroth check-sum $t_0(\boldsymbol{\alpha})$ in
`\label{eq:6}`. -/
def vtModulus (q d : ℕ) : ℕ :=
  (d - 1) * (q - 1) + 1

/-- Definitional expansion of `vtModulus`. -/
theorem vtModulus_def (q d : ℕ) : vtModulus q d = (d - 1) * (q - 1) + 1 := rfl

/-- `vtModulus q d` is strictly positive. -/
theorem vtModulus_pos (q d : ℕ) : 0 < vtModulus q d :=
  Nat.succ_pos _

/-- The nonlinear code $\mathcal{C}_d(\mathbf{b}) \subseteq [0, q-1]^n$ defined by
the congruences $t_{j+1}(\boldsymbol{\alpha}) \equiv b_j \pmod{\ell}$ for $0 \le j < d - 2$ and
$t_0(\boldsymbol{\alpha}) \equiv b_0 \pmod{(d - 1)(q - 1) + 1}$. -/
def vtRsCode (q n d ℓ : ℕ) (b₀ : ℕ) (b : Fin (d - 2) → ℕ) : Finset (Fin n → Fin q) :=
  Finset.univ.filter fun α ↦
    (∀ j : Fin (d - 2), momentSum ((j : ℕ) + 1) α % ℓ = b j % ℓ) ∧
      momentSum 0 α % vtModulus q d = b₀ % vtModulus q d

/-- Definitional expansion of `vtRsCode`. -/
theorem vtRsCode_def (q n d ℓ : ℕ) (b₀ : ℕ) (b : Fin (d - 2) → ℕ) :
    vtRsCode q n d ℓ b₀ b =
      Finset.univ.filter fun α ↦
        (∀ j : Fin (d - 2), momentSum ((j : ℕ) + 1) α % ℓ = b j % ℓ) ∧
          momentSum 0 α % vtModulus q d = b₀ % vtModulus q d := rfl

/-- Membership characterization for `vtRsCode`. -/
@[simp, grind =]
theorem mem_vtRsCode {q n d ℓ b₀ : ℕ} {b : Fin (d - 2) → ℕ} {α : Fin n → Fin q} :
    α ∈ vtRsCode q n d ℓ b₀ b ↔
      (∀ j : Fin (d - 2), momentSum ((j : ℕ) + 1) α % ℓ = b j % ℓ) ∧
        momentSum 0 α % vtModulus q d = b₀ % vtModulus q d := by
  simp [vtRsCode_def]

/-- Characterization of membership in `vtRsCode` with the higher-moment congruences expressed in
`ZMod ℓ`. -/
theorem mem_vtRsCode_iff_zmod {q n d ℓ b₀ : ℕ} {b : Fin (d - 2) → ℕ} {α : Fin n → Fin q} :
    α ∈ vtRsCode q n d ℓ b₀ b ↔
      (∀ j : Fin (d - 2), (momentSum ((j : ℕ) + 1) α : ZMod ℓ) = (b j : ZMod ℓ)) ∧
        momentSum 0 α % vtModulus q d = b₀ % vtModulus q d := by
  rw [mem_vtRsCode]
  refine and_congr_left fun _ ↦ forall_congr' fun j ↦ ?_
  rw [ZMod.natCast_eq_natCast_iff']

end CodeDefinition

/-! ### 3. Lemma 3.1: Vandermonde erasure recovery and minimum distance -/

section Lemma31

/-- For any word `α : Fin n → Fin q` and subset `E : Finset (Fin n)` of cardinality at most
`d - 1`, the sum of coordinates over `E` is strictly less than `vtModulus q d`. -/
theorem sum_erased_lt_vtModulus {q n d : ℕ} (α : Fin n → Fin q) {E : Finset (Fin n)}
    (hE : E.card ≤ d - 1) :
    ∑ i ∈ E, (α i : ℕ) < vtModulus q d := by
  have hle : ∑ i ∈ E, (α i : ℕ) ≤ ∑ _i ∈ E, (q - 1) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := (α i).isLt
    omega
  rw [Finset.sum_const, smul_eq_mul] at hle
  have hmul : E.card * (q - 1) ≤ (d - 1) * (q - 1) := Nat.mul_le_mul_right (q - 1) hE
  rw [vtModulus_def]
  omega

/-- First step in the proof of Lemma 3.1 (lines 399–401): if two codewords
`α, β ∈ vtRsCode q n d ℓ b₀ b` agree outside an erased subset `E` with `E.card ≤ d - 1`, then the
sums of their erased coordinates `∑ i ∈ E, (α i : ℕ)` and `∑ i ∈ E, (β i : ℕ)` are equal in `ℕ`. -/
theorem sum_erased_eq_of_mem_vtRsCode {q n d ℓ b₀ : ℕ} {b : Fin (d - 2) → ℕ}
    {α β : Fin n → Fin q} (hα : α ∈ vtRsCode q n d ℓ b₀ b) (hβ : β ∈ vtRsCode q n d ℓ b₀ b)
    {E : Finset (Fin n)} (hE : E.card ≤ d - 1) (hagree : ∀ i ∉ E, α i = β i) :
    ∑ i ∈ E, (α i : ℕ) = ∑ i ∈ E, (β i : ℕ) := by
  have h0 : momentSum 0 α % vtModulus q d = momentSum 0 β % vtModulus q d := by
    rw [(mem_vtRsCode.mp hα).2, (mem_vtRsCode.mp hβ).2]
  rw [momentSum_zero, momentSum_zero,
    ← Finset.sum_add_sum_compl E (fun i ↦ (α i : ℕ)),
    ← Finset.sum_add_sum_compl E (fun i ↦ (β i : ℕ))] at h0
  have hcompl : ∑ i ∈ Eᶜ, (α i : ℕ) = ∑ i ∈ Eᶜ, (β i : ℕ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hagree i (Finset.mem_compl.mp hi)]
  rw [hcompl] at h0
  have hmod :
      (∑ i ∈ E, (α i : ℕ)) ≡ (∑ i ∈ E, (β i : ℕ)) [MOD vtModulus q d] :=
    Nat.ModEq.add_right_cancel' (∑ i ∈ Eᶜ, (β i : ℕ)) h0
  rw [Nat.ModEq, Nat.mod_eq_of_lt (sum_erased_lt_vtModulus α hE),
    Nat.mod_eq_of_lt (sum_erased_lt_vtModulus β hE)] at hmod
  exact hmod

/-- Second step in the proof of Lemma 3.1 (lines 400–404): if two codewords
`α, β ∈ vtRsCode q n d ℓ b₀ b` agree outside `E` with `E.card ≤ d - 1`, then for every
`0 ≤ j < d - 1`, their $j$-th moment sums over `E` are equal in `ZMod ℓ`. -/
theorem sum_pow_mul_erased_zmod_eq_of_mem_vtRsCode {q n d ℓ b₀ : ℕ} {b : Fin (d - 2) → ℕ}
    {α β : Fin n → Fin q} (hα : α ∈ vtRsCode q n d ℓ b₀ b) (hβ : β ∈ vtRsCode q n d ℓ b₀ b)
    {E : Finset (Fin n)} (hE : E.card ≤ d - 1) (hagree : ∀ i ∉ E, α i = β i)
    {j : ℕ} (hj : j < d - 1) :
    ∑ i ∈ E, (((i : ℕ) + 1 : ZMod ℓ) ^ j) * ((α i : ℕ) : ZMod ℓ) =
      ∑ i ∈ E, (((i : ℕ) + 1 : ZMod ℓ) ^ j) * ((β i : ℕ) : ZMod ℓ) := by
  rcases j with _ | m
  · simp only [pow_zero, one_mul, ← Nat.cast_sum]
    exact congrArg (Nat.cast : ℕ → ZMod ℓ) (sum_erased_eq_of_mem_vtRsCode hα hβ hE hagree)
  · have hm : m < d - 2 := by omega
    let j' : Fin (d - 2) := ⟨m, hm⟩
    have hmom : (momentSum (m + 1) α : ZMod ℓ) = (momentSum (m + 1) β : ZMod ℓ) := by
      rw [(mem_vtRsCode_iff_zmod.mp hα).1 j', (mem_vtRsCode_iff_zmod.mp hβ).1 j']
    have hcast : ∀ γ : Fin n → Fin q,
        (momentSum (m + 1) γ : ZMod ℓ) =
          (∑ i ∈ E, (((i : ℕ) + 1 : ZMod ℓ) ^ (m + 1)) * ((γ i : ℕ) : ZMod ℓ)) +
            (∑ i ∈ Eᶜ, (((i : ℕ) + 1 : ZMod ℓ) ^ (m + 1)) * ((γ i : ℕ) : ZMod ℓ)) := by
      intro γ
      rw [momentSum_def, Nat.cast_sum, ← Finset.sum_add_sum_compl E]
      push_cast
      rfl
    rw [hcast α, hcast β] at hmom
    have hcompl :
        ∑ i ∈ Eᶜ, (((i : ℕ) + 1 : ZMod ℓ) ^ (m + 1)) * ((α i : ℕ) : ZMod ℓ) =
          ∑ i ∈ Eᶜ, (((i : ℕ) + 1 : ZMod ℓ) ^ (m + 1)) * ((β i : ℕ) : ZMod ℓ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hagree i (Finset.mem_compl.mp hi)]
    rw [hcompl] at hmom
    exact add_right_cancel hmom

/-- Invertibility of the transpose Vandermonde matrix in the proof of Lemma 3.1 (lines 405–413):
for any injective sequence of positions `k : Fin m → Fin n`, when `Nat.Prime ℓ` and `n ≤ ℓ`, the
evaluation points `((k i : ℕ) + 1 : ZMod ℓ)` are pairwise distinct in the prime field `ZMod ℓ`, so
`((Matrix.vandermonde fun i : Fin m ↦ ((k i : ℕ) + 1 : ZMod ℓ))ᵀ).det` is a unit. -/
theorem isUnit_det_transpose_vandermonde_vtRsCode {m n ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hnℓ : n ≤ ℓ)
    {k : Fin m → Fin n} (hk : Function.Injective k) :
    IsUnit ((Matrix.vandermonde fun i : Fin m ↦ ((k i : ℕ) + 1 : ZMod ℓ))ᵀ).det := by
  have : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
  rw [Matrix.det_transpose, Matrix.det_vandermonde, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  rw [Finset.mem_Ioi] at hj
  intro hsub
  have heq1 : ((k j : ℕ) + 1 : ZMod ℓ) = ((k i : ℕ) + 1 : ZMod ℓ) := sub_eq_zero.mp hsub
  have heq2 : ((k j : ℕ) : ZMod ℓ) = ((k i : ℕ) : ZMod ℓ) := add_right_cancel heq1
  rw [ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (lt_of_lt_of_le (k j).isLt hnℓ),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (k i).isLt hnℓ)] at heq2
  have hji : j = i := hk (Fin.ext heq2)
  exact hj.ne' hji

/-- Multiplication by the transpose Vandermonde matrix
`(Matrix.vandermonde fun i : Fin m ↦ ((k i : ℕ) + 1 : ZMod ℓ))ᵀ` is injective on `Fin m → ZMod ℓ`
when `Nat.Prime ℓ`, `n ≤ ℓ`, and `k : Fin m → Fin n` is injective (lines 405–413). -/
theorem mulVec_transpose_vandermonde_vtRsCode_injective {m n ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    (hnℓ : n ≤ ℓ) {k : Fin m → Fin n} (hk : Function.Injective k) :
    Function.Injective
      ((Matrix.vandermonde fun i : Fin m ↦ ((k i : ℕ) + 1 : ZMod ℓ))ᵀ).mulVec := by
  let V := (Matrix.vandermonde fun i : Fin m ↦ ((k i : ℕ) + 1 : ZMod ℓ))ᵀ
  have hdet : IsUnit V.det := isUnit_det_transpose_vandermonde_vtRsCode hℓ hnℓ hk
  intro u v huv
  calc u = (1 : Matrix (Fin m) (Fin m) (ZMod ℓ)).mulVec u := (Matrix.one_mulVec u).symm
    _ = (V⁻¹ * V).mulVec u := by rw [Matrix.nonsing_inv_mul V hdet]
    _ = V⁻¹.mulVec (V.mulVec u) := (Matrix.mulVec_mulVec u V⁻¹ V).symm
    _ = V⁻¹.mulVec (V.mulVec v) := by rw [huv]
    _ = (V⁻¹ * V).mulVec v := Matrix.mulVec_mulVec v V⁻¹ V
    _ = (1 : Matrix (Fin m) (Fin m) (ZMod ℓ)).mulVec v := by rw [Matrix.nonsing_inv_mul V hdet]
    _ = v := Matrix.one_mulVec v

/-- Erasure uniqueness for `vtRsCode` (lines 399–415): if `Nat.Prime ℓ`, `q ≤ ℓ`, `n ≤ ℓ`, and two
codewords `α, β ∈ vtRsCode q n d ℓ b₀ b` agree outside a subset `E : Finset (Fin n)` of size
`E.card ≤ d - 1`, then solving the Vandermonde system over `ZMod ℓ` shows `α = β`. -/
theorem eq_of_mem_vtRsCode_of_card_compl_le {q n d ℓ b₀ : ℕ} {b : Fin (d - 2) → ℕ}
    (hℓ : Nat.Prime ℓ) (hqℓ : q ≤ ℓ) (hnℓ : n ≤ ℓ)
    {α β : Fin n → Fin q} (hα : α ∈ vtRsCode q n d ℓ b₀ b) (hβ : β ∈ vtRsCode q n d ℓ b₀ b)
    {E : Finset (Fin n)} (hE : E.card ≤ d - 1) (hagree : ∀ i ∉ E, α i = β i) :
    α = β := by
  let e : Fin E.card ≃ E := E.equivFin.symm
  let k : Fin E.card → Fin n := fun m ↦ (e m).1
  have hk : Function.Injective k := Subtype.val_injective.comp e.injective
  let V : Matrix (Fin E.card) (Fin E.card) (ZMod ℓ) :=
    (Matrix.vandermonde fun m : Fin E.card ↦ ((k m : ℕ) + 1 : ZMod ℓ))ᵀ
  have hmul :
      V.mulVec (fun m : Fin E.card ↦ ((α (k m) : ℕ) : ZMod ℓ)) =
        V.mulVec (fun m : Fin E.card ↦ ((β (k m) : ℕ) : ZMod ℓ)) := by
    ext j
    simp only [V, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply]
    have hsum_eq : ∀ γ : Fin n → Fin q,
        (∑ m : Fin E.card, (((k m : ℕ) + 1 : ZMod ℓ) ^ (j : ℕ)) * ((γ (k m) : ℕ) : ZMod ℓ)) =
          ∑ i ∈ E, (((i : ℕ) + 1 : ZMod ℓ) ^ (j : ℕ)) * ((γ i : ℕ) : ZMod ℓ) := by
      intro γ
      rw [← Finset.sum_attach E]
      exact Fintype.sum_equiv e _ _ fun m ↦ rfl
    rw [hsum_eq α, hsum_eq β]
    exact sum_pow_mul_erased_zmod_eq_of_mem_vtRsCode hα hβ hE hagree (lt_of_lt_of_le j.isLt hE)
  have hvec := mulVec_transpose_vandermonde_vtRsCode_injective hℓ hnℓ hk hmul
  funext i
  by_cases hi : i ∈ E
  · let m : Fin E.card := e.symm ⟨i, hi⟩
    have hm : k m = i := by
      simp [k, m]
    have hz := congrFun hvec m
    rw [hm] at hz
    rw [ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (lt_of_lt_of_le (α i).isLt hqℓ),
      Nat.mod_eq_of_lt (lt_of_lt_of_le (β i).isLt hqℓ)] at hz
    exact Fin.ext hz
  · exact hagree i hi

/-- **Lemma 3.1 (`\label{lem:3.1}`, lines 396–415)**: for `3 ≤ d`, `Nat.Prime ℓ`, `q ≤ ℓ`, and
`n ≤ ℓ`, any two distinct codewords `α, β ∈ vtRsCode q n d ℓ b₀ b` have Hamming distance at least
`d`. -/
theorem lemma_3_1 {q n d ℓ b₀ : ℕ} {b : Fin (d - 2) → ℕ}
    (hd : 3 ≤ d) (hℓ : Nat.Prime ℓ) (hqℓ : q ≤ ℓ) (hnℓ : n ≤ ℓ)
    {α : Fin n → Fin q} (hα : α ∈ vtRsCode q n d ℓ b₀ b)
    {β : Fin n → Fin q} (hβ : β ∈ vtRsCode q n d ℓ b₀ b) (hne : α ≠ β) :
    d ≤ hammingDist α β := by
  by_contra hlt
  let E : Finset (Fin n) := Finset.univ.filter fun i ↦ α i ≠ β i
  have hE : E.card ≤ d - 1 :=
    (Nat.lt_iff_le_pred (Nat.zero_lt_of_lt hd)).mp (lt_of_not_ge hlt)
  have hagree : ∀ i ∉ E, α i = β i := fun i hi ↦ by simpa [E] using hi
  exact hne (eq_of_mem_vtRsCode_of_card_compl_le hℓ hqℓ hnℓ hα hβ hE hagree)

/-- **Erasure-correction formulation of Lemma 3.1** (line 399): for `3 ≤ d`, `d - 1 ≤ n`,
`Nat.Prime ℓ`, `q ≤ ℓ`, and `n ≤ ℓ`, the code `vtRsCode q n d ℓ b₀ b` can correct `d - 1` erasure
errors. -/
theorem lemma_3_1_canCorrectErasures {q n d ℓ : ℕ} (b₀ : ℕ) (b : Fin (d - 2) → ℕ)
    (hd : 3 ≤ d) (hdn : d - 1 ≤ n) (hℓ : Nat.Prime ℓ) (hqℓ : q ≤ ℓ) (hnℓ : n ≤ ℓ) :
    TauCeti.CanCorrectErasures (vtRsCode q n d ℓ b₀ b : Set (Fin n → Fin q)) (d - 1) := by
  rw [TauCeti.canCorrectErasures_iff_le_hammingDist (by omega) (by simpa using hdn)]
  intro α hα β hβ hne
  exact lemma_3_1 hd hℓ hqℓ hnℓ hα hβ hne

/-- Specialization of `lemma_3_1` to the canonical prime `ℓ = codePrime q n`. -/
theorem lemma_3_1_codePrime {q n d b₀ : ℕ} {b : Fin (d - 2) → ℕ} (hd : 3 ≤ d)
    {α : Fin n → Fin q} (hα : α ∈ vtRsCode q n d (codePrime q n) b₀ b)
    {β : Fin n → Fin q} (hβ : β ∈ vtRsCode q n d (codePrime q n) b₀ b) (hne : α ≠ β) :
    d ≤ hammingDist α β :=
  lemma_3_1 hd (prime_codePrime q n) (left_le_codePrime q n) (right_le_codePrime q n) hα hβ hne

/-- Minimum Hamming distance formulation of Lemma 3.1 when `vtRsCode q n d ℓ b₀ b` has at least two
distinct codewords. -/
theorem lemma_3_1_hammingMinDist {q n d ℓ b₀ : ℕ} {b : Fin (d - 2) → ℕ}
    (hd : 3 ≤ d) (hℓ : Nat.Prime ℓ) (hqℓ : q ≤ ℓ) (hnℓ : n ≤ ℓ)
    (hnt : (vtRsCode q n d ℓ b₀ b : Set (Fin n → Fin q)).Nontrivial) :
    d ≤ (vtRsCode q n d ℓ b₀ b : Set (Fin n → Fin q)).hammingMinDist :=
  (Set.le_hammingMinDist_iff hnt).mpr fun _ hα _ hβ hne ↦ lemma_3_1 hd hℓ hqℓ hnℓ hα hβ hne

end Lemma31

/-! ### 4. Theorem 3.2: Pigeonhole lower bound on $A_q(n, d)$ -/

section Theorem32

/-- Pigeonhole / partition principle from the proof of Theorem 3.2 (lines 422–430): as
`(b₀, b)` ranges over `[0, (d - 1)(q - 1)] × [0, ℓ - 1]^{d - 2}`, the codes `vtRsCode q n d ℓ b₀ b`
partition `[0, q - 1]^n`, so there exists a parameter choice `(b₀, b)` whose code cardinality
satisfies `q ^ n ≤ |C_d(b)| * (((d - 1)(q - 1) + 1) * ℓ ^ (d - 2))`. -/
theorem exists_card_vtRsCode_mul_ge_pow (q n d : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ (b₀ : ℕ) (_ : b₀ < vtModulus q d) (b : Fin (d - 2) → Fin ℓ),
      q ^ n ≤ (vtRsCode q n d ℓ b₀ (fun j ↦ (b j : ℕ))).card * (vtModulus q d * ℓ ^ (d - 2)) := by
  let B := Fin (vtModulus q d) × (Fin (d - 2) → Fin ℓ)
  let syn : (Fin n → Fin q) → B := fun α ↦
    (⟨momentSum 0 α % vtModulus q d, Nat.mod_lt _ (vtModulus_pos q d)⟩,
      fun j ↦ ⟨momentSum ((j : ℕ) + 1) α % ℓ, Nat.mod_lt _ hℓ⟩)
  let f : B → ℕ := fun p ↦ (vtRsCode q n d ℓ (p.1 : ℕ) (fun j ↦ (p.2 j : ℕ))).card
  have hfiber : ∀ p : B,
      (Finset.univ.filter fun α : Fin n → Fin q ↦ syn α = p) =
        vtRsCode q n d ℓ (p.1 : ℕ) (fun j ↦ (p.2 j : ℕ)) := by
    rintro ⟨b₀, b⟩
    ext α
    dsimp only [B, syn]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_vtRsCode, Prod.mk.injEq,
      Fin.ext_iff, funext_iff]
    rw [and_comm]
    refine and_congr (forall_congr' fun j ↦ ?_) ?_
    · rw [Nat.mod_eq_of_lt (b j).isLt]
    · rw [Nat.mod_eq_of_lt b₀.isLt]
  have hsum : ∑ p : B, f p = q ^ n := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := syn) (s := (Finset.univ : Finset (Fin n → Fin q)))
      (t := (Finset.univ : Finset B)) (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact congrArg Finset.card (hfiber p).symm
  have hB_nonempty : (Finset.univ : Finset B).Nonempty :=
    ⟨(⟨0, vtModulus_pos q d⟩, fun _ ↦ ⟨0, hℓ⟩), Finset.mem_univ _⟩
  obtain ⟨p₀, -, hp₀⟩ := Finset.exists_max_image Finset.univ f hB_nonempty
  refine ⟨(p₀.1 : ℕ), p₀.1.isLt, p₀.2, ?_⟩
  have hle : ∑ p : B, f p ≤ ∑ _p : B, f p₀ :=
    Finset.sum_le_sum fun p hp ↦ hp₀ p hp
  rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_comm] at hle
  exact hle

/-- Natural-number formulation of Theorem 3.2 for any prime `ℓ` with `q ≤ ℓ` and `n ≤ ℓ`:
`q ^ n ≤ A_q(n, d) * (((d - 1)(q - 1) + 1) * ℓ ^ (d - 2))`. -/
theorem theorem_3_2_nat {q n d ℓ : ℕ} (hd : 3 ≤ d) (hℓ : Nat.Prime ℓ) (hqℓ : q ≤ ℓ)
    (hnℓ : n ≤ ℓ) :
    q ^ n ≤ TauCeti.maxHammingCodeCard q n d * (((d - 1) * (q - 1) + 1) * ℓ ^ (d - 2)) := by
  obtain ⟨b₀, -, b, hcard⟩ := exists_card_vtRsCode_mul_ge_pow q n d hℓ.one_le
  have hle : (vtRsCode q n d ℓ b₀ (fun j ↦ (b j : ℕ))).card ≤ TauCeti.maxHammingCodeCard q n d :=
    TauCeti.card_le_maxHammingCodeCard
      (fun α hα β hβ hne ↦ lemma_3_1 hd hℓ hqℓ hnℓ hα hβ hne)
      (Fintype.card_fin n) (Fintype.card_fin q)
  rw [vtModulus_def] at hcard
  exact hcard.trans (Nat.mul_le_mul_right _ hle)

/-- Real-division formulation of Theorem 3.2 for any prime `ℓ` with `q ≤ ℓ` and `n ≤ ℓ`. -/
theorem theorem_3_2_of_prime {q n d ℓ : ℕ} (hd : 3 ≤ d) (hℓ : Nat.Prime ℓ) (hqℓ : q ≤ ℓ)
    (hnℓ : n ≤ ℓ) :
    (q : ℝ) ^ n / ((((d - 1) * (q - 1) + 1 : ℕ) : ℝ) * (ℓ : ℝ) ^ (d - 2)) ≤
      (TauCeti.maxHammingCodeCard q n d : ℝ) := by
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
  have hden_pos : (0 : ℝ) < (((d - 1) * (q - 1) + 1 : ℕ) : ℝ) * (ℓ : ℝ) ^ (d - 2) := by
    positivity
  rw [div_le_iff₀ hden_pos]
  exact_mod_cast theorem_3_2_nat hd hℓ hqℓ hnℓ

/-- **Theorem 3.2 (`\label{thm:3.2}`, lines 417–420)**: for `3 ≤ d` and the smallest prime
`ℓ = codePrime q n ≥ max q n`,
$$A_q(n, d) \ge \frac{q^n}{((d - 1)(q - 1) + 1) \ell^{d - 2}}.$$ -/
theorem theorem_3_2 {q n d : ℕ} (hd : 3 ≤ d) :
    (q : ℝ) ^ n / ((((d - 1) * (q - 1) + 1 : ℕ) : ℝ) * (codePrime q n : ℝ) ^ (d - 2)) ≤
      (TauCeti.maxHammingCodeCard q n d : ℝ) :=
  theorem_3_2_of_prime hd (prime_codePrime q n) (left_le_codePrime q n) (right_le_codePrime q n)

/-- Upper bound on the minimal nonlinear redundancy $r_q(n, d)$ induced by Theorem 3.2 for any
prime `ℓ` with `q ≤ ℓ` and `n ≤ ℓ`:
$$r_q(n, d) \le \log_q\!\bigl(((d - 1)(q - 1) + 1)\ell^{d - 2}\bigr).$$ -/
theorem minRedundancy_le_logb_of_prime {q n d ℓ : ℕ} (hq : 2 ≤ q) (hd : 3 ≤ d)
    (hℓ : Nat.Prime ℓ) (hqℓ : q ≤ ℓ) (hnℓ : n ≤ ℓ) :
    TauCeti.minRedundancy q n d ≤
      Real.logb q ((((d - 1) * (q - 1) + 1 : ℕ) : ℝ) * (ℓ : ℝ) ^ (d - 2)) := by
  rw [TauCeti.minRedundancy_def]
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < q := by positivity
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
  have hden_pos : (0 : ℝ) < (((d - 1) * (q - 1) + 1 : ℕ) : ℝ) * (ℓ : ℝ) ^ (d - 2) := by
    positivity
  have hdiv_pos :
      (0 : ℝ) < (q : ℝ) ^ n / ((((d - 1) * (q - 1) + 1 : ℕ) : ℝ) * (ℓ : ℝ) ^ (d - 2)) :=
    div_pos (pow_pos hq_pos n) hden_pos
  have hlog := Real.logb_le_logb_of_le hq1 hdiv_pos (theorem_3_2_of_prime hd hℓ hqℓ hnℓ)
  rw [Real.logb_div (pow_pos hq_pos n).ne' hden_pos.ne', Real.logb_pow,
    Real.logb_self_eq_one hq1, mul_one] at hlog
  linarith

end Theorem32

end Papers.arxiv_2310_14219
