module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Cao, Hong Yen Tran, Son Hoang Dau,
   Xun Yi, Emanuele Viterbo, Chen Feng, Yu-Chih Huang, Jingge Zhu, Stanislav Kruglik, Han Mao
   Kiah, "Committed Private Information Retrieval", arXiv:2302.01733,
   https://arxiv.org/abs/2302.01733. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Crypto.Game
public import Papers.arxiv_2302_01733.BilinearGGM
public import Papers.arxiv_2302_01733.LaiMalavolta
public import Papers.arxiv_2302_01733.PIR

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Function Binding of Lai–Malavolta LMC in the Generic Bilinear Group Model (Lemma 3)

This module formalizes **Lemma 3** (`lem:binding`, `main.tex:805-808`) and Definition 10
(`def:binding`, `main.tex:789-803`) from Quang Cao et al., *"Committed Private Information
Retrieval"* (`arXiv:2302.01733`), unconditionally under standard Lean axioms in the Type-III
generic bilinear group model (GBGM). It also establishes the generalized $q$-combination
function-binding bound and a concrete prime-order parameter family witness.

## Main definitions

* `Papers.arxiv_2302_01733.lmVerifyExp`: exponent-level verification check for Algorithm 1.
* `Papers.arxiv_2302_01733.lmFunctionBindingGame`: Definition 10 (`def:binding`) function-binding
  security game for the Lai–Malavolta LMC in the Type-III GBGM.
* `Papers.arxiv_2302_01733.lmMultiBindingGame`: generalized $q$-combination function-binding game
  in the Type-III GBGM.

## Main results

* `Papers.arxiv_2302_01733.succProbability_lmFunctionBindingGame_le` and
  `Papers.arxiv_2302_01733.laiMalavolta_functionBinding_gbgm`: **Lemma 3** (`lem:binding`),
  concrete and asymptotic GBGM function binding of the Lai–Malavolta LMC.
* `Papers.arxiv_2302_01733.succProbability_lmMultiBindingGame_le` and
  `Papers.arxiv_2302_01733.laiMalavolta_multiBinding_gbgm`: concrete and asymptotic GBGM
  $q$-combination function binding.
* `Papers.arxiv_2302_01733.exists_prime_family_inv_negligible`: non-degenerate prime-order
  parameter family witness establishing joint satisfiability of the asymptotic hypotheses.
-/

public section

namespace Papers.arxiv_2302_01733

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp Polynomial
open scoped NNReal ENNReal

/-! ### Polynomial-Growth and Negligibility Helpers -/

/-- If `f : ℕ → ℕ` is polynomially bounded, then so is `n ↦ (f n).choose 2`. -/
theorem polynomiallyBounded_choose_two {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    PolynomiallyBounded (fun n ↦ (f n).choose 2) := by
  refine (hf.pow 2).mono_of_le fun n ↦ ?_
  dsimp only
  rw [Nat.choose_two_right, sq]
  exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left (f n) (Nat.sub_le (f n) 1))

/-- A polynomially bounded numerator divided by a sequence whose reciprocal is negligible is
negligible. -/
theorem negligible_poly_div {p f : ℕ → ℕ} (hf : PolynomiallyBounded f)
    (hp : Negligible fun lam ↦ (p lam : ℝ≥0)⁻¹) :
    Negligible fun lam ↦ (f lam : ℝ≥0) / (p lam : ℝ≥0) := by
  simpa only [div_eq_mul_inv] using hp.polynomiallyBounded_mul hf

/-! ### Lai–Malavolta Function Binding in GBGM (Lemma 3) -/

/-- Exponent-level Algorithm 1 verification check: $u \cdot f_{\mathbf{c}}(\alpha) =
y \cdot \alpha^{n+1} + v$ in $\mathbb{Z}_p$ (`lmVerify_iff_exponent`). -/
@[expose] noncomputable def lmVerifyExp {p n : ℕ} (α u : ZMod p) (c : Fin n → ZMod p)
    (y v : ZMod p) : Bool :=
  decide (u * (lmPolyC c).eval α = y * α ^ (n + 1) + v)

/-- Characterization of `lmVerifyExp` as the exponent-level verification equation. -/
theorem lmVerifyExp_eq_true_iff {p n : ℕ} (α u : ZMod p) (c : Fin n → ZMod p)
    (y v : ZMod p) :
    lmVerifyExp α u c y v = true ↔ u * (lmPolyC c).eval α = y * α ^ (n + 1) + v :=
  decide_eq_true_iff

/-- Definition 10 (`def:binding`, `main.tex:789-803`) function-binding security game for the
Lai–Malavolta LMC in the Type-III generic bilinear group model. -/
@[expose] noncomputable def lmFunctionBindingGame
    {p n : ℕ} {S₁ S₂ S_T : Type}
    [NeZero p] [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂] [Fintype S_T]
    (hS₁ : Nonempty (ZMod p ↪ S₁)) (hS₂ : Nonempty (ZMod p ↪ S₂)) (hST : Nonempty (ZMod p ↪ S_T))
    (A : LMGGMInput n S₁ S₂ S_T →
      ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T)
        (((Fin n → ZMod p) × ZMod p) × (Unit → S₁) × (Unit → S₂))) : Game :=
  lmBilinearGame hS₁ hS₂ hST
    (fun α (cy : (Fin n → ZMod p) × ZMod p) (u v : Unit → ZMod p) ↦
      lmVerifyExp α (u ()) cy.1 cy.2 (v ()) &&
        decide (¬ ∃ x : Fin n → ZMod p, ∑ j : Fin n, cy.1 j * x j = cy.2)) A

/-- **Concrete Lemma 3 (`lem:binding`)**: in the Type-III generic bilinear group model over prime
order `p` with dimension `n ≥ 1`, any `T`-query adversary breaks Definition 10 function binding of
the Lai–Malavolta LMC with probability at most
`(((3 * T + 3 * n + 5).choose 2) * (3 * n) + 2 * n) / p`. -/
theorem succProbability_lmFunctionBindingGame_le
    {p n T : ℕ} {S₁ S₂ S_T : Type}
    [NeZero p] [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂] [Fintype S_T]
    (hS₁ : Nonempty (ZMod p ↪ S₁)) (hS₂ : Nonempty (ZMod p ↪ S₂)) (hST : Nonempty (ZMod p ↪ S_T))
    (hp : p.Prime) (hn : 1 ≤ n)
    {A : LMGGMInput n S₁ S₂ S_T →
      ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T)
        (((Fin n → ZMod p) × ZMod p) × (Unit → S₁) × (Unit → S₂))}
    (hA : ∀ inp, (A inp).IsQueryBounded T) :
    (lmFunctionBindingGame hS₁ hS₂ hST A).succProbability ≤
      (((3 * T + 3 * n + 5).choose 2 * (3 * n) + 2 * n : ℕ) : ℝ≥0) / p := by
  have : Fact p.Prime := ⟨hp⟩
  let W : ZMod p → ((Fin n → ZMod p) × ZMod p) → (Unit → ZMod p) → (Unit → ZMod p) → Bool :=
    fun α cy u v ↦
      lmVerifyExp α (u ()) cy.1 cy.2 (v ()) &&
        decide (¬ ∃ x : Fin n → ZMod p, ∑ j : Fin n, cy.1 j * x j = cy.2)
  have hbound :=
    succProbability_lmBilinearGame_le hS₁ hS₂ hST hp W hA (2 * n) fun ⟨c, y⟩ P₁ P₂ _ hP₂ ↦ by
    by_cases hno : ¬ ∃ x : Fin n → ZMod p, ∑ j : Fin n, c j * x j = y
    · obtain ⟨rfl, hy⟩ := (not_exists_dotProduct_eq_iff c y).mp hno
      let R : (ZMod p)[X] := C y * X ^ (n + 1) + P₂ ()
      have hRne : R ≠ 0 := by
        intro hR0
        have hcoeff := congrArg (fun Q : (ZMod p)[X] ↦ Q.coeff (n + 1)) hR0
        simp only [R, coeff_add, coeff_C_mul_X_pow, ↓reduceIte, (hP₂ ()).2, add_zero,
          coeff_zero] at hcoeff
        exact hy hcoeff
      have hRdeg : R.natDegree ≤ 2 * n := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (hP₂ ()).1)
        exact (Polynomial.natDegree_C_mul_X_pow_le y (n + 1)).trans (by omega)
      have hsub : (Finset.univ.filter fun α : ZMod p ↦
          W α (0, y) (fun i ↦ (P₁ i).eval α) (fun j ↦ (P₂ j).eval α) = true) ⊆
          Finset.univ.filter fun α : ZMod p ↦ R.eval α = 0 := by
        intro α hα
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
          lmVerifyExp, decide_eq_true_eq] at hα ⊢
        have hc0 : (lmPolyC (0 : Fin n → ZMod p)).eval α = 0 := by
          rw [eval_lmPolyC]; simp
        rw [hc0, mul_zero] at hα
        simpa [R, eval_add, eval_mul, eval_C, eval_pow, eval_X] using hα.1.symm
      exact (Finset.card_le_card hsub).trans (card_filter_poly_eval_zero_le hp hRne hRdeg)
    · have hfilt : (Finset.univ.filter fun α : ZMod p ↦
          W α (c, y) (fun i ↦ (P₁ i).eval α) (fun j ↦ (P₂ j).eval α) = true) = ∅ := by
        ext α
        simp [W, not_not.mp hno]
      rw [hfilt, Finset.card_empty]
      exact Nat.zero_le _
  have hcard : 3 * T + 3 * n + 3 + Fintype.card Unit + Fintype.card Unit = 3 * T + 3 * n + 5 := by
    simp only [Fintype.card_unit]
  rw [hcard] at hbound
  exact hbound

/-- **Lemma 3 (`lem:binding`, `main.tex:805-808`)**: asymptotic function binding of the
Lai–Malavolta LMC in the Type-III generic bilinear group model. For polynomially bounded dimension
`n(λ)` and query budget `T(λ)` and prime group orders `p(λ)` with `1 / p(λ)` negligible, every
`T`-query adversary family has negligible function-binding winning probability. -/
theorem laiMalavolta_functionBinding_gbgm
    {p n T : ℕ → ℕ}
    {S₁ S₂ S_T : ℕ → Type}
    [∀ lam, NeZero (p lam)]
    [∀ lam, Fintype (S₁ lam)] [∀ lam, DecidableEq (S₁ lam)]
    [∀ lam, Fintype (S₂ lam)] [∀ lam, DecidableEq (S₂ lam)]
    [∀ lam, Fintype (S_T lam)]
    (hS₁ : ∀ lam, Nonempty (ZMod (p lam) ↪ S₁ lam))
    (hS₂ : ∀ lam, Nonempty (ZMod (p lam) ↪ S₂ lam))
    (hST : ∀ lam, Nonempty (ZMod (p lam) ↪ S_T lam))
    (hp : ∀ lam, (p lam).Prime)
    (hn : ∀ lam, 1 ≤ n lam)
    (hpolyN : PolynomiallyBounded n)
    (hpolyT : PolynomiallyBounded T)
    (hnegP : Negligible fun lam ↦ (p lam : ℝ≥0)⁻¹)
    (A : ∀ lam, LMGGMInput (n lam) (S₁ lam) (S₂ lam) (S_T lam) →
      ProbOracleComp (BilinearGroupOracleSpec (p lam) (S₁ lam) (S₂ lam) (S_T lam))
        (((Fin (n lam) → ZMod (p lam)) × ZMod (p lam)) × (Unit → S₁ lam) × (Unit → S₂ lam)))
    (hA : ∀ lam inp, (A lam inp).IsQueryBounded (T lam)) :
    Negligible fun lam ↦
      (lmFunctionBindingGame (hS₁ lam) (hS₂ lam) (hST lam) (A lam)).succProbability := by
  have hnum : PolynomiallyBounded
      (fun lam ↦ (3 * T lam + 3 * n lam + 5).choose 2 * (3 * n lam) + 2 * n lam) := by
    have hq : PolynomiallyBounded (fun lam ↦ 3 * T lam + 3 * n lam + 5) :=
      (((PolynomiallyBounded.const 3).mul hpolyT).add
        ((PolynomiallyBounded.const 3).mul hpolyN)).add (PolynomiallyBounded.const 5)
    exact ((polynomiallyBounded_choose_two hq).mul
      ((PolynomiallyBounded.const 3).mul hpolyN)).add
      ((PolynomiallyBounded.const 2).mul hpolyN)
  exact negligible_of_le (negligible_poly_div hnum hnegP) fun lam ↦
    succProbability_lmFunctionBindingGame_le (hS₁ lam) (hS₂ lam) (hST lam)
      (hp lam) (hn lam) (hA lam)

/-- Generalized $q$-combination function-binding game for the Lai–Malavolta LMC in the Type-III
GBGM: an adversary outputs a single commitment `C` and $q$ openings `(c_r, y_r, w_r)` that all pass
Algorithm 1 verification while the linear system `∀ r, c_r · x = y_r` has no solution `x`. -/
@[expose] noncomputable def lmMultiBindingGame
    {p n q : ℕ} {S₁ S₂ S_T : Type}
    [NeZero p] [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂] [Fintype S_T]
    (hS₁ : Nonempty (ZMod p ↪ S₁)) (hS₂ : Nonempty (ZMod p ↪ S₂)) (hST : Nonempty (ZMod p ↪ S_T))
    (A : LMGGMInput n S₁ S₂ S_T →
      ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T)
        (((Fin q → Fin n → ZMod p) × (Fin q → ZMod p)) × (Unit → S₁) × (Fin q → S₂))) : Game :=
  lmBilinearGame hS₁ hS₂ hST
    (fun α (cy : (Fin q → Fin n → ZMod p) × (Fin q → ZMod p))
        (u : Unit → ZMod p) (v : Fin q → ZMod p) ↦
      decide ((∀ r : Fin q, lmVerifyExp α (u ()) (cy.1 r) (cy.2 r) (v r) = true) ∧
        ¬ ∃ x : Fin n → ZMod p, ∀ r : Fin q, ∑ j : Fin n, cy.1 r j * x j = cy.2 r)) A

/-- **Concrete generalized function binding** of the Lai–Malavolta LMC in the Type-III GBGM:
for any number of openings `q`, every `T`-query adversary wins `lmMultiBindingGame A` with
probability at most `(((3 * T + 3 * n + 4 + q).choose 2) * (3 * n) + 2 * n) / p`. -/
theorem succProbability_lmMultiBindingGame_le
    {p n q T : ℕ} {S₁ S₂ S_T : Type}
    [NeZero p] [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂] [Fintype S_T]
    (hS₁ : Nonempty (ZMod p ↪ S₁)) (hS₂ : Nonempty (ZMod p ↪ S₂)) (hST : Nonempty (ZMod p ↪ S_T))
    (hp : p.Prime) (hn : 1 ≤ n)
    {A : LMGGMInput n S₁ S₂ S_T →
      ProbOracleComp (BilinearGroupOracleSpec p S₁ S₂ S_T)
        (((Fin q → Fin n → ZMod p) × (Fin q → ZMod p)) × (Unit → S₁) × (Fin q → S₂))}
    (hA : ∀ inp, (A inp).IsQueryBounded T) :
    (lmMultiBindingGame hS₁ hS₂ hST A).succProbability ≤
      (((3 * T + 3 * n + 4 + q).choose 2 * (3 * n) + 2 * n : ℕ) : ℝ≥0) / p := by
  have : Fact p.Prime := ⟨hp⟩
  let W : ZMod p → ((Fin q → Fin n → ZMod p) × (Fin q → ZMod p)) →
      (Unit → ZMod p) → (Fin q → ZMod p) → Bool :=
    fun α cy u v ↦
      decide ((∀ r : Fin q, lmVerifyExp α (u ()) (cy.1 r) (cy.2 r) (v r) = true) ∧
        ¬ ∃ x : Fin n → ZMod p, ∀ r : Fin q, ∑ j : Fin n, cy.1 r j * x j = cy.2 r)
  have hbound :=
    succProbability_lmBilinearGame_le hS₁ hS₂ hST hp W hA (2 * n) fun ⟨cs, ys⟩ P₁ P₂ hP₁ hP₂ ↦ by
    by_cases hno : ¬ ∃ x : Fin n → ZMod p, ∀ r : Fin q, ∑ j : Fin n, cs r j * x j = ys r
    · let x₀ : Fin n → ZMod p := fun j ↦ (P₁ ()).coeff (j.val + 1)
      have hex : ∃ r₀ : Fin q, ∑ j : Fin n, cs r₀ j * x₀ j ≠ ys r₀ := by
        by_contra hall
        push Not at hall
        exact hno ⟨x₀, hall⟩
      obtain ⟨r₀, hr₀⟩ := hex
      let R : (ZMod p)[X] := P₁ () * lmPolyC (cs r₀) - C (ys r₀) * X ^ (n + 1) - P₂ r₀
      have hRne : R ≠ 0 := by
        intro hR0
        have hcoeff := congrArg (fun Q : (ZMod p)[X] ↦ Q.coeff (n + 1)) hR0
        simp only [R, coeff_sub, coeff_mul_lmPolyC_of_natDegree_le (hP₁ ()),
          coeff_C_mul_X_pow, ↓reduceIte, (hP₂ r₀).2, sub_zero, coeff_zero] at hcoeff
        exact hr₀ (sub_eq_zero.mp hcoeff)
      have hRdeg : R.natDegree ≤ 2 * n := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (hP₂ r₀).1)
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_mul_le (p := P₁ ()) (q := lmPolyC (cs r₀))).trans
            (by have := hP₁ (); have := natDegree_lmPolyC_le (cs r₀); omega)
        · exact (Polynomial.natDegree_C_mul_X_pow_le (ys r₀) (n + 1)).trans (by omega)
      have hsub : (Finset.univ.filter fun α : ZMod p ↦
          W α (cs, ys) (fun i ↦ (P₁ i).eval α) (fun j ↦ (P₂ j).eval α) = true) ⊆
          Finset.univ.filter fun α : ZMod p ↦ R.eval α = 0 := by
        intro α hα
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hα ⊢
        have hv := hα.1 r₀
        simp only [lmVerifyExp, decide_eq_true_eq] at hv
        simp only [R, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
        rw [hv]
        ring
      exact (Finset.card_le_card hsub).trans (card_filter_poly_eval_zero_le hp hRne hRdeg)
    · have hfilt : (Finset.univ.filter fun α : ZMod p ↦
          W α (cs, ys) (fun i ↦ (P₁ i).eval α) (fun j ↦ (P₂ j).eval α) = true) = ∅ := by
        ext α
        simp [W, not_not.mp hno]
      rw [hfilt, Finset.card_empty]
      exact Nat.zero_le _
  have hcard : 3 * T + 3 * n + 3 + Fintype.card Unit + Fintype.card (Fin q) =
      3 * T + 3 * n + 4 + q := by
    simp only [Fintype.card_unit, Fintype.card_fin]
  rw [hcard] at hbound
  exact hbound

/-- Asymptotic $q$-combination function binding of the Lai–Malavolta LMC in the Type-III GBGM. -/
theorem laiMalavolta_multiBinding_gbgm
    {p n q T : ℕ → ℕ}
    {S₁ S₂ S_T : ℕ → Type}
    [∀ lam, NeZero (p lam)]
    [∀ lam, Fintype (S₁ lam)] [∀ lam, DecidableEq (S₁ lam)]
    [∀ lam, Fintype (S₂ lam)] [∀ lam, DecidableEq (S₂ lam)]
    [∀ lam, Fintype (S_T lam)]
    (hS₁ : ∀ lam, Nonempty (ZMod (p lam) ↪ S₁ lam))
    (hS₂ : ∀ lam, Nonempty (ZMod (p lam) ↪ S₂ lam))
    (hST : ∀ lam, Nonempty (ZMod (p lam) ↪ S_T lam))
    (hp : ∀ lam, (p lam).Prime)
    (hn : ∀ lam, 1 ≤ n lam)
    (hpolyN : PolynomiallyBounded n)
    (hpolyQ : PolynomiallyBounded q)
    (hpolyT : PolynomiallyBounded T)
    (hnegP : Negligible fun lam ↦ (p lam : ℝ≥0)⁻¹)
    (A : ∀ lam, LMGGMInput (n lam) (S₁ lam) (S₂ lam) (S_T lam) →
      ProbOracleComp (BilinearGroupOracleSpec (p lam) (S₁ lam) (S₂ lam) (S_T lam))
        (((Fin (q lam) → Fin (n lam) → ZMod (p lam)) × (Fin (q lam) → ZMod (p lam))) ×
          (Unit → S₁ lam) × (Fin (q lam) → S₂ lam)))
    (hA : ∀ lam inp, (A lam inp).IsQueryBounded (T lam)) :
    Negligible fun lam ↦
      (lmMultiBindingGame (hS₁ lam) (hS₂ lam) (hST lam) (A lam)).succProbability := by
  have hnum : PolynomiallyBounded
      (fun lam ↦ (3 * T lam + 3 * n lam + 4 + q lam).choose 2 * (3 * n lam) + 2 * n lam) := by
    have hq : PolynomiallyBounded (fun lam ↦ 3 * T lam + 3 * n lam + 4 + q lam) :=
      ((((PolynomiallyBounded.const 3).mul hpolyT).add
        ((PolynomiallyBounded.const 3).mul hpolyN)).add
        (PolynomiallyBounded.const 4)).add hpolyQ
    exact ((polynomiallyBounded_choose_two hq).mul
      ((PolynomiallyBounded.const 3).mul hpolyN)).add
      ((PolynomiallyBounded.const 2).mul hpolyN)
  exact negligible_of_le (negligible_poly_div hnum hnegP) fun lam ↦
    succProbability_lmMultiBindingGame_le (hS₁ lam) (hS₂ lam) (hST lam)
      (hp lam) (hn lam) (hA lam)

/-! ### Non-Degenerate Asymptotic Parameter Witness -/

/-- Non-degenerate prime-order group parameter family witness: there exists a sequence of primes
`p(λ) ≥ 2^λ` such that `1 / p(λ)` is negligible in `λ`, establishing joint satisfiability of the
asymptotic hypotheses of Lemma 3 (`laiMalavolta_functionBinding_gbgm`) and Lemma 2
(`comPIR_k_verifiable`). -/
theorem exists_prime_family_inv_negligible :
    ∃ p : ℕ → ℕ, (∀ lam, (p lam).Prime) ∧ (∀ lam, 2 ^ lam ≤ p lam) ∧
      Negligible fun lam ↦ (p lam : ℝ≥0)⁻¹ := by
  let p : ℕ → ℕ := fun lam ↦ Classical.choose (Nat.exists_infinite_primes (2 ^ lam))
  have hp_spec (lam : ℕ) : 2 ^ lam ≤ p lam ∧ (p lam).Prime :=
    Classical.choose_spec (Nat.exists_infinite_primes (2 ^ lam))
  refine ⟨p, fun lam ↦ (hp_spec lam).2, fun lam ↦ (hp_spec lam).1, ?_⟩
  have hgeom : Negligible fun lam ↦ ((2 : ℝ≥0)⁻¹) ^ lam :=
    negligible_geometric (by norm_num)
  refine negligible_of_le hgeom fun lam ↦ ?_
  rw [inv_pow]
  have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ lam := by positivity
  have hle : ((2 : ℝ≥0) ^ lam) ≤ (p lam : ℝ≥0) := by
    have hnat := (hp_spec lam).1
    exact_mod_cast hnat
  exact inv_anti₀ hpos hle

end Papers.arxiv_2302_01733
