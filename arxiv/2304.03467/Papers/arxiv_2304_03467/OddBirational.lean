module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "Higher-order
   generalizations of the $A_6^{(1)}$- and $A_4^{(1)}$-surface type $q$-Painlev\'e equations",
   arXiv:2304.03467 (v5), https://arxiv.org/abs/2304.03467v5. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03467.Defs
public import Papers.arxiv_2304_03467.AffineWeylLifts

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Odd Periodic Reduction ($n = 2N + 1$): Coordinate Ring, Birational Generators, and Core Relations

This module sets up the rational function field $K(a_0, \dots, a_{2N}, b, c, f_1, \dots, f_{2N})$,
constructs the birational automorphisms $s_1, \dots, s_{2N}, w_1, r, \pi$ generating the extended
affine Weyl group action of $\widetilde{W}((A_{2N} \rtimes A_1)^{(1)})$ in Section 3.3 of Nakazono
(`arXiv:2304.03467v5`, Lemma `\label{lemma:n=odd_f_Weyl}`), and verifies the type-$A_{2N}$ Coxeter
relations and $w_1$-conjugation relations.

## Main declarations

- `Papers.arxiv_2304_03467.OddVar`, `Papers.arxiv_2304_03467.oddA`,
  `Papers.arxiv_2304_03467.oddB`, `Papers.arxiv_2304_03467.oddC`,
  `Papers.arxiv_2304_03467.oddF`, `Papers.arxiv_2304_03467.oddQ`,
  `Papers.arxiv_2304_03467.oddProdOdd`, `Papers.arxiv_2304_03467.oddProdEven`,
  `Papers.arxiv_2304_03467.oddProdOddTail`, `Papers.arxiv_2304_03467.oddPiDenom`,
  `Papers.arxiv_2304_03467.oddPiCoeff`: coordinates, products, non-vanishing, and identities.
- `Papers.arxiv_2304_03467.oddBiratS`, `Papers.arxiv_2304_03467.oddBiratW1`,
  `Papers.arxiv_2304_03467.oddBiratR`, `Papers.arxiv_2304_03467.oddBiratPi`: birational
  automorphisms and their explicit actions on coordinates and products.
- `Papers.arxiv_2304_03467.oddBiratS_isLiftable`, `Papers.arxiv_2304_03467.oddBiratW1_conj_s`:
  type-$A_{2N}$ Coxeter relations and $w_1$-conjugation for the birational generators.

## Source correspondence

- `main.tex` (`arXiv:2304.03467v5`, Section 3.3):
  - `\label{eqns:WA2N_para}`, `\label{eqns:WA2N_f}`: `oddBiratS`, `oddBiratW1`, `oddBiratR`,
    `oddBiratPi`, their coordinate-action lemmas, `oddBiratS_isLiftable`, and `oddBiratW1_conj_s`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2304_03467

section OddVariables

/-- Coordinate index type for the odd periodic reduction ($n = 2N + 1$):
parameters $a_0, \dots, a_{2N}$, $b$, $c$, and variables $f_1, \dots, f_{2N}$ (0-indexed). -/
abbrev OddVar (N : ℕ) :=
  Fin (2 * N + 1) ⊕ Unit ⊕ Unit ⊕ Fin (2 * N)

/-- Parameter coordinate $a_j$ (`j : Fin (2 * N + 1)`) in `RatFun K (OddVar N)`. -/
noncomputable def oddA (K : Type*) [Field K] (N : ℕ) (j : Fin (2 * N + 1)) :
    RatFun K (OddVar N) :=
  MvPolynomial.fractionRingX K (OddVar N) (Sum.inl j)
/-- Parameter coordinate $b$ in `RatFun K (OddVar N)`. -/
noncomputable def oddB (K : Type*) [Field K] (N : ℕ) : RatFun K (OddVar N) :=
  MvPolynomial.fractionRingX K (OddVar N) (Sum.inr (Sum.inl ()))
/-- Parameter coordinate $c$ in `RatFun K (OddVar N)`. -/
noncomputable def oddC (K : Type*) [Field K] (N : ℕ) : RatFun K (OddVar N) :=
  MvPolynomial.fractionRingX K (OddVar N) (Sum.inr (Sum.inr (Sum.inl ())))
/-- Dependent variable $f_{j+1}$ (`j : Fin (2 * N)`) in `RatFun K (OddVar N)`. -/
noncomputable def oddF (K : Type*) [Field K] (N : ℕ) (j : Fin (2 * N)) :
    RatFun K (OddVar N) :=
  MvPolynomial.fractionRingX K (OddVar N) (Sum.inr (Sum.inr (Sum.inr j)))
/-- Product parameter $q = \prod_{j=0}^{2N} a_j$ in `RatFun K (OddVar N)`. -/
noncomputable def oddQ (K : Type*) [Field K] (N : ℕ) : RatFun K (OddVar N) :=
  ∏ j : Fin (2 * N + 1), oddA K N j
/-- Product of odd-indexed variables $\prod_{k=1}^N f_{2k-1}$ in `RatFun K (OddVar N)`. -/
noncomputable def oddProdOdd (K : Type*) [Field K] (N : ℕ) : RatFun K (OddVar N) :=
  ∏ k : Fin N, oddF K N ⟨2 * k.1, by omega⟩
/-- Product of even-indexed variables $\prod_{k=1}^N f_{2k}$ in `RatFun K (OddVar N)`. -/
noncomputable def oddProdEven (K : Type*) [Field K] (N : ℕ) : RatFun K (OddVar N) :=
  ∏ k : Fin N, oddF K N ⟨2 * k.1 + 1, by omega⟩
/-- Product of odd-indexed variables excluding $f_1$: $\prod_{k=2}^N f_{2k-1}$. -/
noncomputable def oddProdOddTail (K : Type*) [Field K] (N : ℕ) : RatFun K (OddVar N) :=
  ∏ k : Fin (N - 1), oddF K N ⟨2 * k.1 + 2, by omega⟩
/-- Denominator product $\prod_{k=1}^{2N-1} a_k^{2N-k}$ appearing in $\pi(f_{2N})$. -/
noncomputable def oddPiDenom (K : Type*) [Field K] (N : ℕ) : RatFun K (OddVar N) :=
  ∏ k : Fin (2 * N - 1), oddA K N ⟨k.1 + 1, by omega⟩ ^ (2 * N - k.1 - 1)
/-- Coefficient $q^{2N} a_0 b / \prod_{k=1}^{2N-1} a_k^{2N-k}$ appearing in $\pi(f_{2N})$. -/
noncomputable def oddPiCoeff (K : Type*) [Field K] (N : ℕ) : RatFun K (OddVar N) :=
  oddQ K N ^ (2 * N) * oddA K N ⟨0, by omega⟩ * oddB K N / oddPiDenom K N

/-- Definitional unfolding of `oddA`. -/
lemma oddA_def (K : Type*) [Field K] (N : ℕ) (j : Fin (2 * N + 1)) :
    oddA K N j = MvPolynomial.fractionRingX K (OddVar N) (Sum.inl j) := rfl
/-- Definitional unfolding of `oddB`. -/
lemma oddB_def (K : Type*) [Field K] (N : ℕ) :
    oddB K N = MvPolynomial.fractionRingX K (OddVar N) (Sum.inr (Sum.inl ())) := rfl
/-- Definitional unfolding of `oddC`. -/
lemma oddC_def (K : Type*) [Field K] (N : ℕ) :
    oddC K N = MvPolynomial.fractionRingX K (OddVar N) (Sum.inr (Sum.inr (Sum.inl ()))) := rfl
/-- Definitional unfolding of `oddF`. -/
lemma oddF_def (K : Type*) [Field K] (N : ℕ) (j : Fin (2 * N)) :
    oddF K N j = MvPolynomial.fractionRingX K (OddVar N) (Sum.inr (Sum.inr (Sum.inr j))) := rfl
/-- Definitional unfolding of `oddQ`. -/
lemma oddQ_def (K : Type*) [Field K] (N : ℕ) :
    oddQ K N = ∏ j : Fin (2 * N + 1), oddA K N j := rfl
/-- Definitional unfolding of `oddProdOdd`. -/
lemma oddProdOdd_def (K : Type*) [Field K] (N : ℕ) :
    oddProdOdd K N = ∏ k : Fin N, oddF K N ⟨2 * k.1, by omega⟩ := rfl
/-- Definitional unfolding of `oddProdEven`. -/
lemma oddProdEven_def (K : Type*) [Field K] (N : ℕ) :
    oddProdEven K N = ∏ k : Fin N, oddF K N ⟨2 * k.1 + 1, by omega⟩ := rfl
/-- Definitional unfolding of `oddProdOddTail`. -/
lemma oddProdOddTail_def (K : Type*) [Field K] (N : ℕ) :
    oddProdOddTail K N = ∏ k : Fin (N - 1), oddF K N ⟨2 * k.1 + 2, by omega⟩ := rfl
/-- Definitional unfolding of `oddPiDenom`. -/
lemma oddPiDenom_def (K : Type*) [Field K] (N : ℕ) :
    oddPiDenom K N =
      ∏ k : Fin (2 * N - 1), oddA K N ⟨k.1 + 1, by omega⟩ ^ (2 * N - k.1 - 1) := rfl
/-- Definitional unfolding of `oddPiCoeff`. -/
lemma oddPiCoeff_def (K : Type*) [Field K] (N : ℕ) :
    oddPiCoeff K N =
      oddQ K N ^ (2 * N) * oddA K N ⟨0, by omega⟩ * oddB K N / oddPiDenom K N := rfl

/-- Each coordinate `oddA K N j` is non-zero in `RatFun K (OddVar N)`. -/
lemma oddA_ne_zero (K : Type*) [Field K] (N : ℕ) (j : Fin (2 * N + 1)) : oddA K N j ≠ 0 :=
  MvPolynomial.fractionRingX_ne_zero (K := K) (ι := OddVar N) (Sum.inl j)
/-- The coordinate `oddB K N` is non-zero in `RatFun K (OddVar N)`. -/
lemma oddB_ne_zero (K : Type*) [Field K] (N : ℕ) : oddB K N ≠ 0 :=
  MvPolynomial.fractionRingX_ne_zero (K := K) (ι := OddVar N) (Sum.inr (Sum.inl ()))
/-- The coordinate `oddC K N` is non-zero in `RatFun K (OddVar N)`. -/
lemma oddC_ne_zero (K : Type*) [Field K] (N : ℕ) : oddC K N ≠ 0 :=
  MvPolynomial.fractionRingX_ne_zero (K := K) (ι := OddVar N) (Sum.inr (Sum.inr (Sum.inl ())))
/-- Each coordinate `oddF K N j` is non-zero in `RatFun K (OddVar N)`. -/
lemma oddF_ne_zero (K : Type*) [Field K] (N : ℕ) (j : Fin (2 * N)) : oddF K N j ≠ 0 :=
  MvPolynomial.fractionRingX_ne_zero (K := K) (ι := OddVar N) (Sum.inr (Sum.inr (Sum.inr j)))
/-- The product parameter `oddQ K N` is non-zero. -/
lemma oddQ_ne_zero (K : Type*) [Field K] (N : ℕ) : oddQ K N ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦ oddA_ne_zero K N j
/-- The odd-index variable product `oddProdOdd K N` is non-zero. -/
lemma oddProdOdd_ne_zero (K : Type*) [Field K] (N : ℕ) : oddProdOdd K N ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ oddF_ne_zero K N _
/-- The even-index variable product `oddProdEven K N` is non-zero. -/
lemma oddProdEven_ne_zero (K : Type*) [Field K] (N : ℕ) : oddProdEven K N ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ oddF_ne_zero K N _
/-- The tail odd-index variable product `oddProdOddTail K N` is non-zero. -/
lemma oddProdOddTail_ne_zero (K : Type*) [Field K] (N : ℕ) : oddProdOddTail K N ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ oddF_ne_zero K N _
/-- The denominator product `oddPiDenom K N` is non-zero. -/
lemma oddPiDenom_ne_zero (K : Type*) [Field K] (N : ℕ) : oddPiDenom K N ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (oddA_ne_zero K N _)
/-- The coefficient `oddPiCoeff K N` is non-zero. -/
lemma oddPiCoeff_ne_zero (K : Type*) [Field K] (N : ℕ) : oddPiCoeff K N ≠ 0 :=
  div_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (oddQ_ne_zero K N)) (oddA_ne_zero K N _))
      (oddB_ne_zero K N))
    (oddPiDenom_ne_zero K N)

/-- Shifting the index of `cSignPow` by `1` inverts its value. -/
lemma cSignPow_succ {K : Type*} [Field K] (c : K) (m : ℕ) :
    cSignPow c (m + 1) = (cSignPow c m)⁻¹ := by
  rw [cSignPow_def, cSignPow_def]; by_cases hm : Even m
  · simp [hm, Nat.not_even_iff_odd.mpr hm.add_one]
  · simp [hm, (Nat.not_even_iff_odd.mp hm).add_one]

/-- For non-zero `c`, `cSignPow c m` is non-zero. -/
lemma cSignPow_ne_zero {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (m : ℕ) :
    cSignPow c m ≠ 0 := by
  rw [cSignPow_def]; split_ifs; exacts [pow_ne_zero 2 hc, inv_ne_zero (pow_ne_zero 2 hc)]

/-- Extensionality for `K`-algebra automorphisms of `RatFun K (OddVar N)` by coordinate images. -/
lemma oddRatFunAlgEquiv_ext {K : Type*} [Field K] {N : ℕ}
    {φ ψ : RatFun K (OddVar N) ≃ₐ[K] RatFun K (OddVar N)}
    (ha : ∀ j : Fin (2 * N + 1), φ (oddA K N j) = ψ (oddA K N j))
    (hb : φ (oddB K N) = ψ (oddB K N)) (hc : φ (oddC K N) = ψ (oddC K N))
    (hf : ∀ j : Fin (2 * N), φ (oddF K N j) = ψ (oddF K N j)) : φ = ψ :=
  ratFunAlgEquiv_ext fun
    | Sum.inl j => ha j
    | Sum.inr (Sum.inl ()) => hb
    | Sum.inr (Sum.inr (Sum.inl ())) => hc
    | Sum.inr (Sum.inr (Sum.inr j)) => hf j

/-- Standard evaluation point `(a_j = 1, b = 1, c = 1, f_j = 0)` used for non-vanishing proofs
in `RatFun K (OddVar N)` over an arbitrary field `K`. -/
def oddEvalPt (K : Type*) [Field K] (N : ℕ) : OddVar N → K
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl ()) => 1
  | Sum.inr (Sum.inr (Sum.inl ())) => 1
  | Sum.inr (Sum.inr (Sum.inr _)) => 0

/-- A polynomial evaluating to `1` at `oddEvalPt K N` is non-zero in `RatFun K (OddVar N)`. -/
lemma oddPoly_ne_zero_of_eval_one {K : Type*} [Field K] {N : ℕ}
    (P : MvPolynomial (OddVar N) K) (h : MvPolynomial.eval (oddEvalPt K N) P = 1) :
    algebraMap (MvPolynomial (OddVar N) K) (RatFun K (OddVar N)) P ≠ 0 :=
  algebraMap_mvPolynomial_ne_zero P
    (mvPolynomial_ne_zero_of_eval_ne_zero P _ (by rw [h]; exact one_ne_zero))

private noncomputable abbrev oddXA (K : Type*) [Field K] (N : ℕ) (j : Fin (2 * N + 1)) :
    MvPolynomial (OddVar N) K := MvPolynomial.X (Sum.inl j)
private noncomputable abbrev oddXB (K : Type*) [Field K] (N : ℕ) :
    MvPolynomial (OddVar N) K := MvPolynomial.X (Sum.inr (Sum.inl ()))
private noncomputable abbrev oddXC (K : Type*) [Field K] (N : ℕ) :
    MvPolynomial (OddVar N) K := MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl ())))
private noncomputable abbrev oddXF (K : Type*) [Field K] (N : ℕ) (j : Fin (2 * N)) :
    MvPolynomial (OddVar N) K := MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr j)))

/-- Splitting the first factor $f_1$ out of `oddProdOdd`. -/
lemma oddProdOdd_eq_mul_tail (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddProdOdd K N = oddF K N ⟨0, by omega⟩ * oddProdOddTail K N := by
  rw [oddProdOdd_def, oddProdOddTail_def,
    ← Fintype.prod_equiv (finCongr (show N - 1 + 1 = N by omega)) _ _ (fun _ ↦ rfl),
    Fin.prod_univ_succ]; congr 1

/-- Polynomial product form of `oddPiCoeff`:
$q^{2N} a_0 b / \prod_{k=1}^{2N-1} a_k^{2N-k} = a_0^{2N+1} (\prod_{k=1}^{2N} a_k^k) b$. -/
lemma oddPiCoeff_eq (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddPiCoeff K N =
      oddA K N ⟨0, by omega⟩ ^ (2 * N + 1) *
        (∏ k : Fin (2 * N), oddA K N ⟨k.1 + 1, by omega⟩ ^ (k.1 + 1)) * oddB K N := by
  rw [oddPiCoeff_def, div_eq_iff (oddPiDenom_ne_zero K N), oddQ_def, oddPiDenom_def]
  have hq : ∏ j : Fin (2 * N + 1), oddA K N j =
      oddA K N ⟨0, by omega⟩ * ∏ k : Fin (2 * N), oddA K N ⟨k.1 + 1, by omega⟩ := by
    rw [Fin.prod_univ_succ]; rfl
  have hprod :
      (∏ k : Fin (2 * N), oddA K N ⟨k.1 + 1, by omega⟩ ^ (k.1 + 1)) *
        (∏ k : Fin (2 * N - 1), oddA K N ⟨k.1 + 1, by omega⟩ ^ (2 * N - k.1 - 1)) =
      ∏ k : Fin (2 * N), oddA K N ⟨k.1 + 1, by omega⟩ ^ (2 * N) := by
    rw [← Fintype.prod_equiv (finCongr (show 2 * N - 1 + 1 = 2 * N by omega)) _ _ (fun _ ↦ rfl),
      ← Fintype.prod_equiv (finCongr (show 2 * N - 1 + 1 = 2 * N by omega)) _ _ (fun _ ↦ rfl),
      Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, mul_right_comm, ← Finset.prod_mul_distrib]
    congr 1
    · exact Finset.prod_congr rfl fun k _ ↦ by
        simp only [finCongr_apply, Fin.val_cast, Fin.val_castSucc]; rw [← pow_add]; congr 1; omega
    · congr 1; simp; omega
  rw [hq, mul_pow, ← Finset.prod_pow, ← hprod]; ring

private lemma oddPiCoeff_eq_prod_univ (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddPiCoeff K N =
      (∏ j : Fin (2 * N + 1), oddA K N j ^ (if j.1 = 0 then 2 * N + 1 else j.1)) * oddB K N := by
  rw [oddPiCoeff_eq K N hN, Fin.prod_univ_succ]; rfl

private lemma oddA_prod_mul_pow_oddQ (K : Type*) [Field K] (N : ℕ)
    (e d : Fin (2 * N + 1) → ℕ) (M : ℕ) (h : ∀ j, e j + d j = M) :
    (∏ j : Fin (2 * N + 1), (oddA K N j)⁻¹ ^ e j) * oddQ K N ^ M =
      ∏ j : Fin (2 * N + 1), oddA K N j ^ d j := by
  rw [oddQ_def, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [inv_pow, ← h j, pow_add, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (oddA_ne_zero K N j)), one_mul]

/-- Non-vanishing of `cSignPow (oddC K N) m - oddA K N j ^ (2 * N + 1) * oddF K N i`. -/
lemma cSignPow_sub_pow_mul_oddF_ne_zero (K : Type*) [Field K] (N : ℕ)
    (m : ℕ) (j : Fin (2 * N + 1)) (i : Fin (2 * N)) :
    cSignPow (oddC K N) m - oddA K N j ^ (2 * N + 1) * oddF K N i ≠ 0 := by
  have hc2 : oddC K N ^ 2 ≠ 0 := pow_ne_zero 2 (oddC_ne_zero K N)
  rw [cSignPow_def]; split_ifs
  · have hP := oddPoly_ne_zero_of_eval_one (N := N) (K := K)
      (oddXC K N ^ 2 - oddXA K N j ^ (2 * N + 1) * oddXF K N i) (by simp [oddEvalPt])
    simp only [map_sub, map_mul, map_pow, ← MvPolynomial.fractionRingX_apply, ← oddC_def,
      ← oddA_def, ← oddF_def] at hP
    exact hP
  · have hP' : 1 - oddC K N ^ 2 * oddA K N j ^ (2 * N + 1) * oddF K N i ≠ 0 := by
      have hP := oddPoly_ne_zero_of_eval_one (N := N) (K := K)
        (1 - oddXC K N ^ 2 * oddXA K N j ^ (2 * N + 1) * oddXF K N i) (by simp [oddEvalPt])
      simp only [map_sub, map_one, map_mul, map_pow, ← MvPolynomial.fractionRingX_apply,
        ← oddC_def, ← oddA_def, ← oddF_def] at hP
      exact hP
    intro h0; apply hP'
    have hm : oddC K N ^ 2 * ((oddC K N ^ 2)⁻¹ - oddA K N j ^ (2 * N + 1) * oddF K N i) = 0 := by
      rw [h0, mul_zero]
    rw [mul_sub, mul_inv_cancel₀ hc2] at hm; linear_combination hm

/-- Non-vanishing of `oddA K N j ^ (2 * N + 1) * cSignPow (oddC K N) m - oddF K N i`. -/
lemma pow_mul_cSignPow_sub_oddF_ne_zero (K : Type*) [Field K] (N : ℕ)
    (m : ℕ) (j : Fin (2 * N + 1)) (i : Fin (2 * N)) :
    oddA K N j ^ (2 * N + 1) * cSignPow (oddC K N) m - oddF K N i ≠ 0 := by
  have hc2 : oddC K N ^ 2 ≠ 0 := pow_ne_zero 2 (oddC_ne_zero K N)
  rw [cSignPow_def]; split_ifs
  · have hP := oddPoly_ne_zero_of_eval_one (N := N) (K := K)
      (oddXA K N j ^ (2 * N + 1) * oddXC K N ^ 2 - oddXF K N i) (by simp [oddEvalPt])
    simp only [map_sub, map_mul, map_pow, ← MvPolynomial.fractionRingX_apply, ← oddC_def,
      ← oddA_def, ← oddF_def] at hP
    exact hP
  · have hP' : oddA K N j ^ (2 * N + 1) - oddC K N ^ 2 * oddF K N i ≠ 0 := by
      have hP := oddPoly_ne_zero_of_eval_one (N := N) (K := K)
        (oddXA K N j ^ (2 * N + 1) - oddXC K N ^ 2 * oddXF K N i) (by simp [oddEvalPt])
      simp only [map_sub, map_mul, map_pow, ← MvPolynomial.fractionRingX_apply, ← oddC_def,
        ← oddA_def, ← oddF_def] at hP
      exact hP
    intro h0; apply hP'
    have hm : oddC K N ^ 2 * (oddA K N j ^ (2 * N + 1) * (oddC K N ^ 2)⁻¹ - oddF K N i) = 0 := by
      rw [h0, mul_zero]
    rwa [mul_sub, mul_left_comm, mul_inv_cancel₀ hc2, mul_one] at hm

/-- Non-vanishing of `oddProdEven K N + oddPiCoeff K N / oddC K N` for `1 ≤ N`. -/
lemma oddProdEven_add_oddPiCoeff_div_oddC_ne_zero (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddProdEven K N + oddPiCoeff K N / oddC K N ≠ 0 := by
  have hc := oddC_ne_zero K N
  have hP := oddPoly_ne_zero_of_eval_one (N := N) (K := K)
    (oddXC K N * (∏ k : Fin N, oddXF K N ⟨2 * k.1 + 1, by omega⟩) +
      oddXA K N ⟨0, by omega⟩ ^ (2 * N + 1) *
        (∏ k : Fin (2 * N), oddXA K N ⟨k.1 + 1, by omega⟩ ^ (k.1 + 1)) * oddXB K N) (by
      simp only [map_add, map_mul, map_pow, map_prod, MvPolynomial.eval_X, oddEvalPt, one_pow,
        Finset.prod_const_one, mul_one, one_mul]
      rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin N)) rfl, zero_add])
  have hP' : oddC K N * oddProdEven K N + oddPiCoeff K N ≠ 0 := by
    rw [oddPiCoeff_eq K N hN, oddProdEven_def]
    simpa only [map_add, map_mul, map_pow, map_prod, ← MvPolynomial.fractionRingX_apply, ← oddC_def,
      ← oddA_def, ← oddB_def, ← oddF_def] using hP
  intro h0; apply hP'
  have hm : oddC K N * (oddProdEven K N + oddPiCoeff K N / oddC K N) = 0 := by rw [h0, mul_zero]
  rwa [mul_add, mul_div_cancel₀ _ hc] at hm

/-- Characterization of cyclic adjacency to `⟨k.1 + 1, _⟩` in `Fin (2 * N + 1)`. -/
lemma cycleAdj_oddSIdx_iff {N : ℕ} (k : Fin (2 * N)) (j : Fin (2 * N + 1)) :
    cycleAdj j ⟨k.1 + 1, by omega⟩ ↔
      j = ⟨k.1, by omega⟩ ∨ j = ⟨(k.1 + 2) % (2 * N + 1), Nat.mod_lt _ (by omega)⟩ := by
  rw [cycleAdj_def]; have hj := j.isLt; have hk := k.isLt
  constructor
  · rintro (h | h) <;> dsimp at h
    · left; ext; dsimp
      by_cases hj1 : j.1 + 1 < 2 * N + 1
      · rw [Nat.mod_eq_of_lt hj1] at h; omega
      · rw [show j.1 + 1 = 2 * N + 1 by omega, Nat.mod_self] at h; omega
    · right; ext; dsimp; exact h.symm
  · rintro (rfl | rfl)
    · left; dsimp; exact Nat.mod_eq_of_lt (by omega)
    · right; rfl

end OddVariables

section OddBirationalGenerators

private lemma rat_cSign_factor_eq {F : Type*} [Field F] (A c f : F) (m : ℕ) (hc : c ≠ 0) :
    (cSignPow c m - A * f) / (A * cSignPow c m - f) =
      (if Even m then c ^ 2 - A * f else 1 - c ^ 2 * A * f) /
        (if Even m then A * c ^ 2 - f else A - c ^ 2 * f) := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  rw [cSignPow_def]; split_ifs
  · rfl
  · rw [show (c ^ 2)⁻¹ - A * f = (1 - c ^ 2 * A * f) / c ^ 2 by field_simp,
      show A * (c ^ 2)⁻¹ - f = (A - c ^ 2 * f) / c ^ 2 by field_simp,
      div_div_div_cancel_right₀ hc2]

private lemma oddAlgEquivOfRatInvolutive_spec {K : Type*} [Field K] {N : ℕ}
    (Y : OddVar N → RatFun K (OddVar N)) (P Q : OddVar N → MvPolynomial (OddVar N) K)
    (hY : ∀ v, Y v =
      algebraMap (MvPolynomial (OddVar N) K) (RatFun K (OddVar N)) (P v) /
        algebraMap (MvPolynomial (OddVar N) K) (RatFun K (OddVar N)) (Q v))
    (hQ : ∀ v, MvPolynomial.aeval Y (Q v) ≠ 0)
    (hPQ : ∀ v, MvPolynomial.aeval Y (P v) / MvPolynomial.aeval Y (Q v) =
      MvPolynomial.fractionRingX K (OddVar N) v) :
    ∃ φ : RatFun K (OddVar N) ≃ₐ[K] RatFun K (OddVar N), φ * φ = 1 ∧
      (∀ j : Fin (2 * N + 1), φ (oddA K N j) = Y (Sum.inl j)) ∧
      φ (oddB K N) = Y (Sum.inr (Sum.inl ())) ∧
      φ (oddC K N) = Y (Sum.inr (Sum.inr (Sum.inl ()))) ∧
      (∀ j : Fin (2 * N), φ (oddF K N j) = Y (Sum.inr (Sum.inr (Sum.inr j)))) :=
  ⟨algEquivOfRatInvolutive Y P Q hY hQ hPQ, algEquivOfRatInvolutive_mul_self Y P Q hY hQ hPQ,
    fun j ↦ algEquivOfRatInvolutive_fractionRingX Y P Q hY hQ hPQ (Sum.inl j),
    algEquivOfRatInvolutive_fractionRingX Y P Q hY hQ hPQ _,
    algEquivOfRatInvolutive_fractionRingX Y P Q hY hQ hPQ _,
    fun _ ↦ algEquivOfRatInvolutive_fractionRingX Y P Q hY hQ hPQ _⟩

/-- Existence of the involutive birational reflection $s_{k+1}$ (`k : Fin (2 * N)`) on
`RatFun K (OddVar N)`. -/
lemma oddBiratS_exists (K : Type*) [Field K] (N : ℕ) (k : Fin (2 * N)) :
    ∃ φ : RatFun K (OddVar N) ≃ₐ[K] RatFun K (OddVar N),
      φ * φ = 1 ∧
      (∀ j : Fin (2 * N + 1), φ (oddA K N j) =
        if j = ⟨k.1 + 1, by omega⟩ then (oddA K N ⟨k.1 + 1, by omega⟩)⁻¹
        else if cycleAdj j ⟨k.1 + 1, by omega⟩ then oddA K N ⟨k.1 + 1, by omega⟩ * oddA K N j
        else oddA K N j) ∧
      φ (oddB K N) = oddB K N ∧
      φ (oddC K N) = oddC K N ∧
      (∀ j : Fin (2 * N), φ (oddF K N j) =
        if j.1 + 1 = k.1 then
          oddF K N j *
            (cSignPow (oddC K N) k.1 - oddA K N ⟨k.1 + 1, by omega⟩ ^ (2 * N + 1) * oddF K N k) /
            (oddA K N ⟨k.1 + 1, by omega⟩ ^ (2 * N + 1) * cSignPow (oddC K N) k.1 - oddF K N k)
        else if j.1 = k.1 + 1 then
          oddF K N j *
            (oddA K N ⟨k.1 + 1, by omega⟩ ^ (2 * N + 1) * cSignPow (oddC K N) k.1 - oddF K N k) /
            (cSignPow (oddC K N) k.1 - oddA K N ⟨k.1 + 1, by omega⟩ ^ (2 * N + 1) * oddF K N k)
        else oddF K N j) := by
  let idx : Fin (2 * N + 1) := ⟨k.1 + 1, by omega⟩
  let A : RatFun K (OddVar N) := oddA K N idx ^ (2 * N + 1)
  let c : RatFun K (OddVar N) := oddC K N; let fk : RatFun K (OddVar N) := oddF K N k
  have ha := oddA_ne_zero K N idx; have hA : A ≠ 0 := pow_ne_zero _ ha
  have hc := oddC_ne_zero K N; have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hL1 : cSignPow c k.1 - A * fk ≠ 0 := cSignPow_sub_pow_mul_oddF_ne_zero K N k.1 idx k
  have hL2 : A * cSignPow c k.1 - fk ≠ 0 := pow_mul_cSignPow_sub_oddF_ne_zero K N k.1 idx k
  let P1 : MvPolynomial (OddVar N) K :=
    if Even k.1 then oddXC K N ^ 2 - oddXA K N idx ^ (2 * N + 1) * oddXF K N k
    else 1 - oddXC K N ^ 2 * oddXA K N idx ^ (2 * N + 1) * oddXF K N k
  let P2 : MvPolynomial (OddVar N) K :=
    if Even k.1 then oddXA K N idx ^ (2 * N + 1) * oddXC K N ^ 2 - oddXF K N k
    else oddXA K N idx ^ (2 * N + 1) - oddXC K N ^ 2 * oddXF K N k
  let Y : OddVar N → RatFun K (OddVar N) := fun v ↦ match v with
    | Sum.inl j => if j = idx then (oddA K N idx)⁻¹
      else if cycleAdj j idx then oddA K N idx * oddA K N j else oddA K N j
    | Sum.inr (Sum.inl ()) => oddB K N
    | Sum.inr (Sum.inr (Sum.inl ())) => oddC K N
    | Sum.inr (Sum.inr (Sum.inr j)) =>
      if j.1 + 1 = k.1 then oddF K N j * (cSignPow c k.1 - A * fk) / (A * cSignPow c k.1 - fk)
      else if j.1 = k.1 + 1 then oddF K N j * (A * cSignPow c k.1 - fk) / (cSignPow c k.1 - A * fk)
      else oddF K N j
  let P : OddVar N → MvPolynomial (OddVar N) K := fun v ↦ match v with
    | Sum.inl j => if j = idx then 1
      else if cycleAdj j idx then oddXA K N idx * oddXA K N j else oddXA K N j
    | Sum.inr (Sum.inl ()) => oddXB K N
    | Sum.inr (Sum.inr (Sum.inl ())) => oddXC K N
    | Sum.inr (Sum.inr (Sum.inr j)) =>
      if j.1 + 1 = k.1 then oddXF K N j * P1
      else if j.1 = k.1 + 1 then oddXF K N j * P2 else oddXF K N j
  let Q : OddVar N → MvPolynomial (OddVar N) K := fun v ↦ match v with
    | Sum.inl j => if j = idx then oddXA K N idx else 1
    | Sum.inr (Sum.inl ()) => 1
    | Sum.inr (Sum.inr (Sum.inl ())) => 1
    | Sum.inr (Sum.inr (Sum.inr j)) =>
      if j.1 + 1 = k.1 then P2 else if j.1 = k.1 + 1 then P1 else 1
  have hY_idx : Y (Sum.inl idx) = (oddA K N idx)⁻¹ := by simp [Y]
  have hY_c : Y (Sum.inr (Sum.inr (Sum.inl ()))) = c := rfl
  have hY_fk : Y (Sum.inr (Sum.inr (Sum.inr k))) = fk := by
    simp only [Y, ite_eq_right (show ¬ k.1 + 1 = k.1 by omega),
      ite_eq_right (show ¬ k.1 = k.1 + 1 by omega), fk]
  have hP1_eval : MvPolynomial.aeval Y P1 =
      (if Even k.1 then 1 else c ^ 2) * A⁻¹ * (A * cSignPow c k.1 - fk) := by
    simp only [P1]; by_cases he : Even k.1
    · simp only [he, ↓reduceIte, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, hY_idx,
        hY_c, hY_fk, inv_pow, cSignPow_def, A]; field_simp
    · simp only [he, ↓reduceIte, map_sub, map_one, map_mul, map_pow, MvPolynomial.aeval_X, hY_idx,
        hY_c, hY_fk, inv_pow, cSignPow_def, A]; field_simp; rw [mul_sub, mul_div_cancel₀ _ hc2]
  have hP2_eval : MvPolynomial.aeval Y P2 =
      (if Even k.1 then 1 else c ^ 2) * A⁻¹ * (cSignPow c k.1 - A * fk) := by
    simp only [P2]; by_cases he : Even k.1
    · simp only [he, ↓reduceIte, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, hY_idx,
        hY_c, hY_fk, inv_pow, cSignPow_def, A]; field_simp
    · simp only [he, ↓reduceIte, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, hY_idx,
        hY_c, hY_fk, inv_pow, cSignPow_def, A]
      field_simp; rw [mul_sub, mul_div_cancel₀ _ hc2]; ring
  have hfac_ne : (if Even k.1 then (1 : RatFun K (OddVar N)) else c ^ 2) * A⁻¹ ≠ 0 :=
    mul_ne_zero (by split_ifs; exacts [one_ne_zero, hc2]) (inv_ne_zero hA)
  have hP12 :
      algebraMap (MvPolynomial (OddVar N) K) (RatFun K (OddVar N)) P1 /
        algebraMap (MvPolynomial (OddVar N) K) (RatFun K (OddVar N)) P2 =
      (cSignPow c k.1 - A * fk) / (A * cSignPow c k.1 - fk) := by
    rw [rat_cSign_factor_eq A c fk k.1 hc]; simp only [P1, P2]
    split_ifs <;> simp [oddA_def, oddC_def, oddF_def, A, c, fk]
  have hY : ∀ v, Y v =
      algebraMap (MvPolynomial (OddVar N) K) (RatFun K (OddVar N)) (P v) /
        algebraMap (MvPolynomial (OddVar N) K) (RatFun K (OddVar N)) (Q v) := by
    rintro (j | (⟨⟩ | (⟨⟩ | j)))
    · simp only [Y, P, Q]; split_ifs <;> simp [oddA_def]
    · simp [Y, P, Q, oddB_def]
    · simp [Y, P, Q, oddC_def]
    · simp only [Y, P, Q]; by_cases h1 : j.1 + 1 = k.1
      · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h1, map_mul,
          ← MvPolynomial.fractionRingX_apply, ← oddF_def, mul_div_assoc, mul_div_assoc, hP12]
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h1]; by_cases h2 : j.1 = k.1 + 1
        · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_left h2, map_mul,
            ← MvPolynomial.fractionRingX_apply, ← oddF_def, mul_div_assoc, mul_div_assoc]
          congr 1; simpa only [inv_div] using (congrArg Inv.inv hP12).symm
        · simp [h2, oddF_def]
  have hQ : ∀ v, MvPolynomial.aeval Y (Q v) ≠ 0 := by
    rintro (j | (⟨⟩ | (⟨⟩ | j)))
    · simp only [Q]; split_ifs with hj
      · subst hj; simp [hY_idx, ha]
      · simp
    · simp [Q]
    · simp [Q]
    · simp only [Q]; split_ifs
      · rw [hP2_eval]; exact mul_ne_zero hfac_ne hL1
      · rw [hP1_eval]; exact mul_ne_zero hfac_ne hL2
      · simp
  have hPQ : ∀ v, MvPolynomial.aeval Y (P v) / MvPolynomial.aeval Y (Q v) =
      MvPolynomial.fractionRingX K (OddVar N) v := by
    rintro (j | (⟨⟩ | (⟨⟩ | j)))
    · simp only [P, Q]; by_cases hj : j = idx
      · subst hj; simp [hY_idx, oddA_def]
      · by_cases hadj : cycleAdj j idx
        · simp only [hj, hadj, ↓reduceIte, map_mul, map_one, div_one, MvPolynomial.aeval_X, Y,
            ← oddA_def]; rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
        · simp [hj, hadj, Y, oddA_def]
    · simp [P, Q, Y, oddB_def]
    · simp [P, Q, Y, oddC_def]
    · simp only [P, Q, ← oddF_def]; by_cases h1 : j.1 + 1 = k.1
      · simp only [h1, ↓reduceIte, map_mul, MvPolynomial.aeval_X, hP1_eval, hP2_eval, Y]
        rw [div_eq_iff (mul_ne_zero hfac_ne hL1), div_mul_eq_mul_div, div_eq_iff hL2]; ring
      · by_cases h2 : j.1 = k.1 + 1
        · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, map_mul,
            MvPolynomial.aeval_X, hP1_eval, hP2_eval]
          simp only [Y, ite_eq_right h1, ite_eq_left h2]
          rw [div_eq_iff (mul_ne_zero hfac_ne hL2), div_mul_eq_mul_div, div_eq_iff hL1]; ring
        · simp [h1, h2, Y]
  exact oddAlgEquivOfRatInvolutive_spec Y P Q hY hQ hPQ

/-- Birational reflection $s_{k+1}$ (`k : Fin (2 * N)`) on `RatFun K (OddVar N)` from
`\eqref{eqns:WA2N_para}` and `\eqref{eqns:WA2N_f}`. -/
noncomputable def oddBiratS (K : Type*) [Field K] (N : ℕ) (k : Fin (2 * N)) :
    RatFun K (OddVar N) ≃ₐ[K] RatFun K (OddVar N) :=
  (oddBiratS_exists K N k).choose

/-- Each `oddBiratS K N k` is an involution. -/
@[simp] lemma oddBiratS_mul_self (K : Type*) [Field K] (N : ℕ) (k : Fin (2 * N)) :
    oddBiratS K N k * oddBiratS K N k = 1 := (oddBiratS_exists K N k).choose_spec.1
/-- Squared involution law `(oddBiratS K N k) ^ 2 = 1`. -/
@[simp] lemma oddBiratS_sq (K : Type*) [Field K] (N : ℕ) (k : Fin (2 * N)) :
    oddBiratS K N k ^ 2 = 1 := by rw [sq, oddBiratS_mul_self]
/-- Inverse of `oddBiratS K N k` is itself. -/
@[simp] lemma oddBiratS_inv (K : Type*) [Field K] (N : ℕ) (k : Fin (2 * N)) :
    (oddBiratS K N k)⁻¹ = oddBiratS K N k := inv_eq_of_mul_eq_one_right (oddBiratS_mul_self K N k)
/-- Action of `oddBiratS` on `oddA`. -/
lemma oddBiratS_oddA (K : Type*) [Field K] (N : ℕ) (k : Fin (2 * N)) (j : Fin (2 * N + 1)) :
    oddBiratS K N k (oddA K N j) =
      if j = ⟨k.1 + 1, by omega⟩ then (oddA K N ⟨k.1 + 1, by omega⟩)⁻¹
      else if cycleAdj j ⟨k.1 + 1, by omega⟩ then oddA K N ⟨k.1 + 1, by omega⟩ * oddA K N j
      else oddA K N j := (oddBiratS_exists K N k).choose_spec.2.1 j
/-- Action of `oddBiratS` on `oddB`. -/
@[simp] lemma oddBiratS_oddB (K : Type*) [Field K] (N : ℕ) (k : Fin (2 * N)) :
    oddBiratS K N k (oddB K N) = oddB K N := (oddBiratS_exists K N k).choose_spec.2.2.1
/-- Action of `oddBiratS` on `oddC`. -/
@[simp] lemma oddBiratS_oddC (K : Type*) [Field K] (N : ℕ) (k : Fin (2 * N)) :
    oddBiratS K N k (oddC K N) = oddC K N := (oddBiratS_exists K N k).choose_spec.2.2.2.1
/-- Action of `oddBiratS` on `oddF`. -/
lemma oddBiratS_oddF (K : Type*) [Field K] (N : ℕ) (k j : Fin (2 * N)) :
    oddBiratS K N k (oddF K N j) =
      if j.1 + 1 = k.1 then
        oddF K N j *
          (cSignPow (oddC K N) k.1 - oddA K N ⟨k.1 + 1, by omega⟩ ^ (2 * N + 1) * oddF K N k) /
          (oddA K N ⟨k.1 + 1, by omega⟩ ^ (2 * N + 1) * cSignPow (oddC K N) k.1 - oddF K N k)
      else if j.1 = k.1 + 1 then
        oddF K N j *
          (oddA K N ⟨k.1 + 1, by omega⟩ ^ (2 * N + 1) * cSignPow (oddC K N) k.1 - oddF K N k) /
          (cSignPow (oddC K N) k.1 - oddA K N ⟨k.1 + 1, by omega⟩ ^ (2 * N + 1) * oddF K N k)
      else oddF K N j := (oddBiratS_exists K N k).choose_spec.2.2.2.2 j

/-- Numeric-index form of `oddBiratS_oddA`. -/
lemma oddBiratS_oddA_eq (K : Type*) [Field K] (N : ℕ) (k : Fin (2 * N)) (j : Fin (2 * N + 1)) :
    oddBiratS K N k (oddA K N j) =
      if j.1 = k.1 + 1 then (oddA K N ⟨k.1 + 1, by omega⟩)⁻¹
      else if j.1 = k.1 ∨ j.1 = (k.1 + 2) % (2 * N + 1) then
        oddA K N ⟨k.1 + 1, by omega⟩ * oddA K N j
      else oddA K N j := by
  rw [oddBiratS_oddA]; simp only [cycleAdj_oddSIdx_iff, Fin.ext_iff]
/-- Action of `oddBiratS k` on its own root coordinate $a_{k+1}$. -/
lemma oddBiratS_oddA_self (K : Type*) [Field K] (N : ℕ) (k : Fin (2 * N)) :
    oddBiratS K N k (oddA K N ⟨k.1 + 1, by omega⟩) = (oddA K N ⟨k.1 + 1, by omega⟩)⁻¹ := by
  rw [oddBiratS_oddA_eq, ite_eq_left rfl]
/-- Action of `oddBiratS k` on its left neighbor coordinate $a_k$. -/
lemma oddBiratS_oddA_left (K : Type*) [Field K] (N : ℕ) (k : Fin (2 * N)) :
    oddBiratS K N k (oddA K N ⟨k.1, by omega⟩) =
      oddA K N ⟨k.1 + 1, by omega⟩ * oddA K N ⟨k.1, by omega⟩ := by
  rw [oddBiratS_oddA_eq, ite_eq_right (by dsimp; omega), ite_eq_left (Or.inl rfl)]
/-- Action of `oddBiratS k` on its right neighbor coordinate $a_{(k+2) \bmod (2N+1)}$. -/
lemma oddBiratS_oddA_right (K : Type*) [Field K] (N : ℕ) (k : Fin (2 * N)) :
    oddBiratS K N k (oddA K N ⟨(k.1 + 2) % (2 * N + 1), Nat.mod_lt _ (by omega)⟩) =
      oddA K N ⟨k.1 + 1, by omega⟩ *
        oddA K N ⟨(k.1 + 2) % (2 * N + 1), Nat.mod_lt _ (by omega)⟩ := by
  have hk := k.isLt
  have hne : (k.1 + 2) % (2 * N + 1) ≠ k.1 + 1 := by
    by_cases h2 : k.1 + 2 < 2 * N + 1
    · rw [Nat.mod_eq_of_lt h2]; omega
    · rw [show k.1 + 2 = 2 * N + 1 by omega, Nat.mod_self]; omega
  rw [oddBiratS_oddA_eq, ite_eq_right hne, ite_eq_left (Or.inr rfl)]
/-- Action of `oddBiratS k` on any non-adjacent coordinate $a_j$. -/
lemma oddBiratS_oddA_other (K : Type*) [Field K] (N : ℕ) (k : Fin (2 * N))
    (j : Fin (2 * N + 1)) (h1 : j.1 ≠ k.1 + 1) (h2 : j.1 ≠ k.1)
    (h3 : j.1 ≠ (k.1 + 2) % (2 * N + 1)) : oddBiratS K N k (oddA K N j) = oddA K N j := by
  rw [oddBiratS_oddA_eq, ite_eq_right h1, ite_eq_right (by rintro (h | h) <;> contradiction)]

private lemma oddBiratS_prod_pow (K : Type*) [Field K] (N : ℕ) (k : Fin (2 * N))
    (e : Fin (2 * N + 1) → ℕ) (d : ℕ)
    (hd : e ⟨k.1, by omega⟩ + e ⟨(k.1 + 2) % (2 * N + 1), Nat.mod_lt _ (by omega)⟩ =
      2 * e ⟨k.1 + 1, by omega⟩ + d) :
    oddBiratS K N k (∏ j : Fin (2 * N + 1), oddA K N j ^ e j) =
      oddA K N ⟨k.1 + 1, by omega⟩ ^ d * ∏ j : Fin (2 * N + 1), oddA K N j ^ e j := by
  have hk := k.isLt
  have hmod : (k.1 + 2) % (2 * N + 1) = if k.1 + 2 < 2 * N + 1 then k.1 + 2 else 0 := by
    split_ifs with h2
    · exact Nat.mod_eq_of_lt h2
    · rw [show k.1 + 2 = 2 * N + 1 by omega, Nat.mod_self]
  let idx : Fin (2 * N + 1) := ⟨k.1 + 1, by omega⟩
  let jl : Fin (2 * N + 1) := ⟨k.1, by omega⟩
  let jr : Fin (2 * N + 1) := ⟨(k.1 + 2) % (2 * N + 1), Nat.mod_lt _ (by omega)⟩
  have hlr : jl ≠ jr := by
    intro h; have h' := congrArg Fin.val h; dsimp [jl, jr] at h'; rw [hmod] at h'
    split_ifs at h' <;> omega
  have hli : jl ≠ idx := by intro h; have := congrArg Fin.val h; dsimp [jl, idx] at this; omega
  have hri : jr ≠ idx := by
    intro h; have h' := congrArg Fin.val h; dsimp [jr, idx] at h'; rw [hmod] at h'
    split_ifs at h'; omega
  let f : Fin (2 * N + 1) → RatFun K (OddVar N) := fun j ↦
    if j = idx then (oddA K N idx ^ (2 * e idx))⁻¹
    else if j = jl ∨ j = jr then oddA K N idx ^ e j else 1
  have hfac : ∀ j : Fin (2 * N + 1),
      oddBiratS K N k (oddA K N j ^ e j) = f j * oddA K N j ^ e j := by
    intro j; rw [map_pow, oddBiratS_oddA]; simp only [cycleAdj_oddSIdx_iff k j, f]
    have ha := oddA_ne_zero K N idx
    by_cases hji : j = idx
    · subst hji; dsimp only [idx]; rw [ite_eq_left rfl, ite_eq_left rfl, inv_pow,
        two_mul (e _), pow_add]; field_simp
    · by_cases hadj : j = jl ∨ j = jr
      · rw [ite_eq_right hji, ite_eq_left hadj, ite_eq_right hji, ite_eq_left hadj, mul_pow]
      · rw [ite_eq_right hji, ite_eq_right hadj, ite_eq_right hji, ite_eq_right hadj, one_mul]
  rw [map_prod]; simp_rw [hfac, Finset.prod_mul_distrib]; congr 1
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ idx),
    ← Finset.mul_prod_erase (Finset.univ.erase idx) f
      (Finset.mem_erase.mpr ⟨hli, Finset.mem_univ _⟩),
    ← Finset.mul_prod_erase ((Finset.univ.erase idx).erase jl) f
      (Finset.mem_erase.mpr ⟨hlr.symm, Finset.mem_erase.mpr ⟨hri, Finset.mem_univ _⟩⟩),
    Finset.prod_eq_one (fun j hj ↦ by
      simp only [Finset.mem_erase] at hj; simp [f, hj.1, hj.2.1, hj.2.2.1]), mul_one]
  simp only [f, ↓reduceIte, hli, hri, true_or, or_true]
  have ha := oddA_ne_zero K N idx; have hd' : e jl + e jr = 2 * e idx + d := hd
  rw [← mul_assoc, mul_assoc ((oddA K N idx ^ (2 * e idx))⁻¹), ← pow_add, hd', pow_add]
  field_simp; rfl

/-- Each reflection `oddBiratS K N k` fixes `oddQ K N`. -/
@[simp] lemma oddBiratS_oddQ (K : Type*) [Field K] (N : ℕ) (k : Fin (2 * N)) :
    oddBiratS K N k (oddQ K N) = oddQ K N := by
  simpa only [pow_one, pow_zero, one_mul, oddQ_def] using
    oddBiratS_prod_pow K N k (fun _ ↦ 1) 0 (by omega)

/-- Action of `oddBiratS K N k` on `oddPiCoeff K N`: scales by $a_1^{2N+1}$ for $k = 0$
(paper $s_1$) and fixes `oddPiCoeff` for all $k \ge 1$ (paper $s_2, \dots, s_{2N}$). -/
lemma oddBiratS_oddPiCoeff (K : Type*) [Field K] (N : ℕ) (k : Fin (2 * N)) :
    oddBiratS K N k (oddPiCoeff K N) =
      if k.1 = 0 then oddA K N ⟨1, by have := k.isLt; omega⟩ ^ (2 * N + 1) * oddPiCoeff K N
      else oddPiCoeff K N := by
  have hk := k.isLt; have hN : 1 ≤ N := by omega
  let e : Fin (2 * N + 1) → ℕ := fun j ↦ if j.1 = 0 then 2 * N + 1 else j.1
  rw [oddPiCoeff_eq_prod_univ K N hN, map_mul, oddBiratS_oddB]
  by_cases hk0 : k.1 = 0
  · rw [ite_eq_left hk0, oddBiratS_prod_pow K N k e (2 * N + 1) (by
      simp only [e, hk0, ↓reduceIte, zero_add]
      rw [Nat.mod_eq_of_lt (by omega : 2 < 2 * N + 1)]; simp; omega), mul_assoc]
    congr 2; congr 1; ext; dsimp; omega
  · rw [ite_eq_right hk0, oddBiratS_prod_pow K N k e 0 (by
      simp only [e, add_zero, ite_eq_right hk0, ite_eq_right (show k.1 + 1 ≠ 0 by omega)]
      by_cases h2 : k.1 + 2 < 2 * N + 1
      · rw [Nat.mod_eq_of_lt h2, ite_eq_right (by omega)]; omega
      · rw [show k.1 + 2 = 2 * N + 1 by omega, Nat.mod_self, ite_eq_left rfl]; omega),
      pow_zero, one_mul]

private lemma oddBiratS_oddF_mul_factor (K : Type*) [Field K] (N : ℕ) (k m : Fin (2 * N)) :
    let φ := (cSignPow (oddC K N) k.1 - oddA K N ⟨k.1 + 1, by omega⟩ ^ (2 * N + 1) * oddF K N k) /
      (oddA K N ⟨k.1 + 1, by omega⟩ ^ (2 * N + 1) * cSignPow (oddC K N) k.1 - oddF K N k)
    oddBiratS K N k (oddF K N m) =
      (if m.1 + 1 = k.1 then φ else if m.1 = k.1 + 1 then φ⁻¹ else 1) * oddF K N m := by
  intro φ; rw [oddBiratS_oddF]; by_cases h1 : m.1 + 1 = k.1
  · rw [ite_eq_left h1, ite_eq_left h1]; dsimp only [φ]; ring
  · rw [ite_eq_right h1, ite_eq_right h1]; by_cases h2 : m.1 = k.1 + 1
    · rw [ite_eq_left h2, ite_eq_left h2]; dsimp only [φ]; rw [inv_div]; ring
    · rw [ite_eq_right h2, ite_eq_right h2, one_mul]

private lemma oddBiratS_prod_f (K : Type*) [Field K] (N : ℕ) (k : Fin (2 * N)) (r : ℕ)
    (hr : r ≤ 1) :
    have hN : 1 ≤ N := by have := k.isLt; omega
    oddBiratS K N k (∏ m : Fin N, oddF K N ⟨2 * m.1 + r, by omega⟩) =
      (if k.1 = 0 ∧ r = 1 then
        (oddA K N ⟨1, by omega⟩ ^ (2 * N + 1) * cSignPow (oddC K N) 0 - oddF K N ⟨0, by omega⟩) /
          (cSignPow (oddC K N) 0 - oddA K N ⟨1, by omega⟩ ^ (2 * N + 1) * oddF K N ⟨0, by omega⟩)
       else if k.1 = 2 * N - 1 ∧ r = 0 then
        (cSignPow (oddC K N) (2 * N - 1) -
            oddA K N ⟨2 * N, by omega⟩ ^ (2 * N + 1) * oddF K N ⟨2 * N - 1, by omega⟩) /
          (oddA K N ⟨2 * N, by omega⟩ ^ (2 * N + 1) * cSignPow (oddC K N) (2 * N - 1) -
            oddF K N ⟨2 * N - 1, by omega⟩)
       else 1) * ∏ m : Fin N, oddF K N ⟨2 * m.1 + r, by omega⟩ := by
  intro hN; have hk := k.isLt; let idx : Fin (2 * N + 1) := ⟨k.1 + 1, by omega⟩
  let φ : RatFun K (OddVar N) :=
    (cSignPow (oddC K N) k.1 - oddA K N idx ^ (2 * N + 1) * oddF K N k) /
      (oddA K N idx ^ (2 * N + 1) * cSignPow (oddC K N) k.1 - oddF K N k)
  have hφ : φ ≠ 0 := div_ne_zero (cSignPow_sub_pow_mul_oddF_ne_zero K N k.1 idx k)
    (pow_mul_cSignPow_sub_oddF_ne_zero K N k.1 idx k)
  let g : Fin N → RatFun K (OddVar N) := fun m ↦
    if 2 * m.1 + r + 1 = k.1 then φ else if 2 * m.1 + r = k.1 + 1 then φ⁻¹ else 1
  rw [map_prod]
  simp_rw [show ∀ m : Fin N, oddBiratS K N k (oddF K N ⟨2 * m.1 + r, by omega⟩) =
    g m * oddF K N ⟨2 * m.1 + r, by omega⟩ from fun m ↦ oddBiratS_oddF_mul_factor K N k _,
    Finset.prod_mul_distrib]; congr 1
  by_cases hpar : k.1 % 2 = r
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact Finset.prod_eq_one fun m _ ↦ by
      dsimp only [g]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · by_cases hk0 : k.1 = 0
    · have hr1 : r = 1 := by omega
      subst hr1; rw [ite_eq_left ⟨hk0, rfl⟩, Finset.prod_eq_single (⟨0, by omega⟩ : Fin N)]
      · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
        dsimp only [g]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        simp only [φ, idx, hk_eq, inv_div]
      · intro m _ hm; have : m.1 ≠ 0 := fun h ↦ hm (Fin.ext h)
        dsimp only [g]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · by_cases hkl : k.1 = 2 * N - 1
      · have hr0 : r = 0 := by omega
        subst hr0; rw [ite_eq_right (by omega), ite_eq_left ⟨hkl, rfl⟩,
          Finset.prod_eq_single (⟨N - 1, by omega⟩ : Fin N)]
        · have hk_eq : k = ⟨2 * N - 1, by omega⟩ := Fin.ext hkl
          have hi_eq : idx = ⟨2 * N, by omega⟩ := by ext; dsimp [idx]; omega
          dsimp only [g]; rw [ite_eq_left (by omega)]; simp only [φ, hi_eq, hk_eq]
        · intro m _ hm; have : m.1 ≠ N - 1 := fun h ↦ hm (Fin.ext h)
          dsimp only [g]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        let m1 : Fin N := ⟨(k.1 - 1) / 2, by omega⟩; let m2 : Fin N := ⟨(k.1 + 1) / 2, by omega⟩
        have hne : m1 ≠ m2 := by intro h; have := congrArg Fin.val h; dsimp [m1, m2] at this; omega
        rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ m1),
          ← Finset.mul_prod_erase (Finset.univ.erase m1) g
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
          Finset.prod_eq_one (fun m hm ↦ by
            simp only [Finset.mem_erase] at hm
            have hne1 : m.1 ≠ m1.1 := fun h ↦ hm.2.1 (Fin.ext h)
            have hne2 : m.1 ≠ m2.1 := fun h ↦ hm.1 (Fin.ext h)
            dsimp only [g, m1, m2] at hne1 hne2 ⊢
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]), mul_one]
        have hg1 : g m1 = φ := by dsimp only [g, m1]; rw [ite_eq_left (by omega)]
        have hg2 : g m2 = φ⁻¹ := by
          dsimp only [g, m2]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [hg1, hg2, mul_inv_cancel₀ hφ]

/-- Action of `oddBiratS` on `oddProdOdd`. -/
lemma oddBiratS_oddProdOdd (K : Type*) [Field K] (N : ℕ) (k : Fin (2 * N)) :
    have hN : 1 ≤ N := by have := k.isLt; omega
    oddBiratS K N k (oddProdOdd K N) =
      if k.1 = 2 * N - 1 then
        ((cSignPow (oddC K N) (2 * N - 1) -
            oddA K N ⟨2 * N, by omega⟩ ^ (2 * N + 1) * oddF K N ⟨2 * N - 1, by omega⟩) /
          (oddA K N ⟨2 * N, by omega⟩ ^ (2 * N + 1) * cSignPow (oddC K N) (2 * N - 1) -
            oddF K N ⟨2 * N - 1, by omega⟩)) * oddProdOdd K N
      else oddProdOdd K N := by
  intro hN; have h := oddBiratS_prod_f K N k 0 (by omega)
  simp only [add_zero, ← oddProdOdd_def, Nat.zero_ne_one, and_false, ↓reduceIte, and_true] at h
  rw [h]; split_ifs <;> simp

/-- Action of `oddBiratS` on `oddProdEven`. -/
lemma oddBiratS_oddProdEven (K : Type*) [Field K] (N : ℕ) (k : Fin (2 * N)) :
    have hN : 1 ≤ N := by have := k.isLt; omega
    oddBiratS K N k (oddProdEven K N) =
      if k.1 = 0 then
        ((oddA K N ⟨1, by omega⟩ ^ (2 * N + 1) * cSignPow (oddC K N) 0 - oddF K N ⟨0, by omega⟩) /
          (cSignPow (oddC K N) 0 - oddA K N ⟨1, by omega⟩ ^ (2 * N + 1) * oddF K N ⟨0, by omega⟩)) *
          oddProdEven K N
      else oddProdEven K N := by
  intro hN; have h := oddBiratS_prod_f K N k 1 (by omega)
  simp only [← oddProdEven_def, and_true, Nat.one_ne_zero, and_false, ↓reduceIte] at h
  rw [h]; split_ifs <;> simp

private lemma prod_finNeg_oddA (K : Type*) [Field K] (N : ℕ) :
    (∏ j : Fin (2 * N + 1), (oddA K N (finNeg j))⁻¹) = (oddQ K N)⁻¹ := by
  rw [Finset.prod_inv_distrib, oddQ_def]; congr 1
  exact Fintype.prod_equiv ⟨finNeg, finNeg, finNeg_finNeg, finNeg_finNeg⟩ _ _ fun _ ↦ rfl

/-- Existence of the involutive birational automorphism $w_1$ on `RatFun K (OddVar N)`. -/
lemma oddBiratW1_exists (K : Type*) [Field K] (N : ℕ) :
    ∃ φ : RatFun K (OddVar N) ≃ₐ[K] RatFun K (OddVar N), φ * φ = 1 ∧
      (∀ j : Fin (2 * N + 1), φ (oddA K N j) = (oddA K N (finNeg j))⁻¹) ∧
      φ (oddB K N) = oddQ K N ^ (2 * N + 1) * oddB K N ∧
      φ (oddC K N) = (oddC K N)⁻¹ ∧
      (∀ j : Fin (2 * N), φ (oddF K N j) = oddF K N (Fin.rev j)) := by
  let Y : OddVar N → RatFun K (OddVar N) := fun v ↦ match v with
    | Sum.inl j => (oddA K N (finNeg j))⁻¹
    | Sum.inr (Sum.inl ()) => oddQ K N ^ (2 * N + 1) * oddB K N
    | Sum.inr (Sum.inr (Sum.inl ())) => (oddC K N)⁻¹
    | Sum.inr (Sum.inr (Sum.inr j)) => oddF K N (Fin.rev j)
  let P : OddVar N → MvPolynomial (OddVar N) K := fun v ↦ match v with
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl ()) => (∏ j : Fin (2 * N + 1), oddXA K N j) ^ (2 * N + 1) * oddXB K N
    | Sum.inr (Sum.inr (Sum.inl ())) => 1
    | Sum.inr (Sum.inr (Sum.inr j)) => oddXF K N (Fin.rev j)
  let Q : OddVar N → MvPolynomial (OddVar N) K := fun v ↦ match v with
    | Sum.inl j => oddXA K N (finNeg j) | Sum.inr (Sum.inl ()) => 1
    | Sum.inr (Sum.inr (Sum.inl ())) => oddXC K N | Sum.inr (Sum.inr (Sum.inr _)) => 1
  refine oddAlgEquivOfRatInvolutive_spec Y P Q
    (fun v ↦ by rcases v with j | (⟨⟩ | (⟨⟩ | j)) <;>
      simp [Y, P, Q, oddA_def, oddB_def, oddC_def, oddF_def, oddQ_def])
    (fun v ↦ by rcases v with j | (⟨⟩ | (⟨⟩ | j)) <;> simp [Q, Y, oddA_ne_zero, oddC_ne_zero])
    (fun v ↦ by
      rcases v with j | (⟨⟩ | (⟨⟩ | j))
      · simp [P, Q, Y, oddA_def]
      · simp only [P, Q, map_mul, map_pow, map_prod, map_one, div_one, MvPolynomial.aeval_X, Y,
          prod_finNeg_oddA, oddB_def]
        rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (oddQ_ne_zero K N)), one_mul]
      · simp [P, Q, Y, oddC_def]
      · simp [P, Q, Y, oddF_def])

/-- Birational involution $w_1$ on `RatFun K (OddVar N)` from `\eqref{eqns:WA2N_para}` and
`\eqref{eqns:WA2N_f}`. -/
noncomputable def oddBiratW1 (K : Type*) [Field K] (N : ℕ) :
    RatFun K (OddVar N) ≃ₐ[K] RatFun K (OddVar N) := (oddBiratW1_exists K N).choose
/-- `oddBiratW1` is an involution. -/
@[simp] lemma oddBiratW1_mul_self (K : Type*) [Field K] (N : ℕ) :
    oddBiratW1 K N * oddBiratW1 K N = 1 := (oddBiratW1_exists K N).choose_spec.1
/-- Squared involution law `oddBiratW1 ^ 2 = 1`. -/
@[simp] lemma oddBiratW1_sq (K : Type*) [Field K] (N : ℕ) : oddBiratW1 K N ^ 2 = 1 := by
  rw [sq, oddBiratW1_mul_self]
/-- Inverse of `oddBiratW1` is itself. -/
@[simp] lemma oddBiratW1_inv (K : Type*) [Field K] (N : ℕ) : (oddBiratW1 K N)⁻¹ = oddBiratW1 K N :=
  inv_eq_of_mul_eq_one_right (oddBiratW1_mul_self K N)
/-- Action of `oddBiratW1` on `oddA`. -/
@[simp] lemma oddBiratW1_oddA (K : Type*) [Field K] (N : ℕ) (j : Fin (2 * N + 1)) :
    oddBiratW1 K N (oddA K N j) = (oddA K N (finNeg j))⁻¹ :=
  (oddBiratW1_exists K N).choose_spec.2.1 j
/-- Action of `oddBiratW1` on `oddB`. -/
@[simp] lemma oddBiratW1_oddB (K : Type*) [Field K] (N : ℕ) :
    oddBiratW1 K N (oddB K N) = oddQ K N ^ (2 * N + 1) * oddB K N :=
  (oddBiratW1_exists K N).choose_spec.2.2.1
/-- Action of `oddBiratW1` on `oddC`. -/
@[simp] lemma oddBiratW1_oddC (K : Type*) [Field K] (N : ℕ) :
    oddBiratW1 K N (oddC K N) = (oddC K N)⁻¹ := (oddBiratW1_exists K N).choose_spec.2.2.2.1
/-- Action of `oddBiratW1` on `oddF`. -/
@[simp] lemma oddBiratW1_oddF (K : Type*) [Field K] (N : ℕ) (j : Fin (2 * N)) :
    oddBiratW1 K N (oddF K N j) = oddF K N (Fin.rev j) :=
  (oddBiratW1_exists K N).choose_spec.2.2.2.2 j
/-- Action of `oddBiratW1` on `oddQ`. -/
@[simp] lemma oddBiratW1_oddQ (K : Type*) [Field K] (N : ℕ) :
    oddBiratW1 K N (oddQ K N) = (oddQ K N)⁻¹ := by
  conv_lhs => rw [oddQ_def]; rw [map_prod]
  simp only [oddBiratW1_oddA, prod_finNeg_oddA]
/-- `oddBiratW1` maps `oddProdOdd` to `oddProdEven`. -/
@[simp] lemma oddBiratW1_oddProdOdd (K : Type*) [Field K] (N : ℕ) :
    oddBiratW1 K N (oddProdOdd K N) = oddProdEven K N := by
  rw [oddProdOdd_def, oddProdEven_def, map_prod]; simp only [oddBiratW1_oddF]
  exact Fintype.prod_equiv Fin.revPerm _ _ fun k ↦ by
    congr 1; ext; dsimp [Fin.revPerm, Fin.rev]; omega
/-- `oddBiratW1` maps `oddProdEven` to `oddProdOdd`. -/
@[simp] lemma oddBiratW1_oddProdEven (K : Type*) [Field K] (N : ℕ) :
    oddBiratW1 K N (oddProdEven K N) = oddProdOdd K N := by
  rw [oddProdEven_def, oddProdOdd_def, map_prod]; simp only [oddBiratW1_oddF]
  exact Fintype.prod_equiv Fin.revPerm _ _ fun k ↦ by
    congr 1; ext; dsimp [Fin.revPerm, Fin.rev]; omega

/-- Action of `oddBiratW1` on `oddPiCoeff`:
$w_1(\mathrm{oddPiCoeff}) = (\prod_{k=1}^{2N} a_k^k) b$. -/
lemma oddBiratW1_oddPiCoeff (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratW1 K N (oddPiCoeff K N) =
      (∏ k : Fin (2 * N), oddA K N ⟨k.1 + 1, by omega⟩ ^ (k.1 + 1)) * oddB K N := by
  let e : Fin (2 * N + 1) → ℕ := fun j ↦ if j.1 = 0 then 2 * N + 1 else j.1
  let d : Fin (2 * N + 1) → ℕ := fun j ↦ if j.1 = 0 then 0 else j.1
  rw [oddPiCoeff_eq_prod_univ K N hN, map_mul, map_prod, oddBiratW1_oddB, ← mul_assoc]
  have hre : (∏ j : Fin (2 * N + 1), oddBiratW1 K N (oddA K N j ^ e j)) =
      ∏ j : Fin (2 * N + 1), (oddA K N j)⁻¹ ^ e (finNeg j) :=
    Fintype.prod_equiv ⟨finNeg, finNeg, finNeg_finNeg, finNeg_finNeg⟩ _ _ fun j ↦ by
      simp only [map_pow, oddBiratW1_oddA, Equiv.coe_fn_mk, finNeg_finNeg]
  rw [hre, oddA_prod_mul_pow_oddQ K N (fun j ↦ e (finNeg j)) d (2 * N + 1) (fun j ↦ by
    have hj := j.isLt; dsimp only [e, d]
    by_cases hj0 : j.1 = 0
    · have hfn : (finNeg j).1 = 0 := by rw [finNeg_val, hj0, Nat.sub_zero, Nat.mod_self]
      rw [ite_eq_left hfn, ite_eq_left hj0, add_zero]
    · have hfn : (finNeg j).1 = 2 * N + 1 - j.1 := by
        rw [finNeg_val, Nat.mod_eq_of_lt (by omega)]
      rw [ite_eq_right (by omega : (finNeg j).1 ≠ 0), ite_eq_right hj0, hfn]; omega)]
  rw [Fin.prod_univ_succ]; dsimp only [d]
  simp only [Fin.val_zero, ↓reduceIte, pow_zero, one_mul, Fin.val_succ, Nat.succ_ne_zero]; rfl

/-- Alternative form of `oddBiratW1_oddPiCoeff`:
$w_1(\mathrm{oddPiCoeff}) = a_0^{-(2N+1)} \mathrm{oddPiCoeff}$. -/
lemma oddBiratW1_oddPiCoeff_eq_mul (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratW1 K N (oddPiCoeff K N) =
      (oddA K N ⟨0, by omega⟩ ^ (2 * N + 1))⁻¹ * oddPiCoeff K N := by
  rw [oddBiratW1_oddPiCoeff K N hN, oddPiCoeff_eq K N hN]
  have ha0 : oddA K N ⟨0, by omega⟩ ^ (2 * N + 1) ≠ 0 := pow_ne_zero _ (oddA_ne_zero K N _)
  field_simp

private lemma prod_finSubFrom_one_oddA (K : Type*) [Field K] (N : ℕ) :
    (∏ j : Fin (2 * N + 1), (oddA K N (finSubFrom 1 j))⁻¹) = (oddQ K N)⁻¹ := by
  rw [Finset.prod_inv_distrib, oddQ_def]; congr 1
  exact Fintype.prod_equiv
    ⟨finSubFrom 1, finSubFrom 1, finSubFrom_finSubFrom 1, finSubFrom_finSubFrom 1⟩ _ _ fun _ ↦ rfl

private lemma oddR_piCoeff_identity (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    (oddA K N (finSubFrom 1 ⟨0, by omega⟩))⁻¹ ^ (2 * N + 1) *
        (∏ k : Fin (2 * N), (oddA K N (finSubFrom 1 ⟨k.1 + 1, by omega⟩))⁻¹ ^ (k.1 + 1)) *
        (oddQ K N ^ (2 * N + 2) * oddB K N) =
      oddPiCoeff K N := by
  let e : Fin (2 * N + 1) → ℕ := fun j ↦ if j.1 = 0 then 2 * N + 1 else j.1
  have hlhs : (oddA K N (finSubFrom 1 ⟨0, by omega⟩))⁻¹ ^ (2 * N + 1) *
      (∏ k : Fin (2 * N), (oddA K N (finSubFrom 1 ⟨k.1 + 1, by omega⟩))⁻¹ ^ (k.1 + 1)) =
      ∏ j : Fin (2 * N + 1), (oddA K N j)⁻¹ ^ e (finSubFrom 1 j) := by
    have h1 : (∏ j : Fin (2 * N + 1), (oddA K N (finSubFrom 1 j))⁻¹ ^ e j) =
        (oddA K N (finSubFrom 1 ⟨0, by omega⟩))⁻¹ ^ (2 * N + 1) *
          (∏ k : Fin (2 * N), (oddA K N (finSubFrom 1 ⟨k.1 + 1, by omega⟩))⁻¹ ^ (k.1 + 1)) := by
      rw [Fin.prod_univ_succ]; rfl
    rw [← h1]
    exact Fintype.prod_equiv
      ⟨finSubFrom 1, finSubFrom 1, finSubFrom_finSubFrom 1, finSubFrom_finSubFrom 1⟩ _ _ fun j ↦ by
        simp only [Equiv.coe_fn_mk, finSubFrom_finSubFrom]
  rw [hlhs, ← mul_assoc, oddA_prod_mul_pow_oddQ K N (fun j ↦ e (finSubFrom 1 j)) e (2 * N + 2)
    (fun j ↦ by
      have hj := j.isLt; dsimp only [e]
      by_cases hj0 : j.1 = 0
      · have hs : (finSubFrom 1 j).1 = 1 := by
          rw [finSubFrom_val, hj0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [ite_eq_right (by omega : (finSubFrom 1 j).1 ≠ 0), ite_eq_left hj0, hs]; omega
      · by_cases hj1 : j.1 = 1
        · have hs : (finSubFrom 1 j).1 = 0 := by
            rw [finSubFrom_val, hj1, show 1 + (2 * N + 1 - 1) = 2 * N + 1 by omega, Nat.mod_self]
          rw [ite_eq_left hs, ite_eq_right hj0, hj1]
        · have hs : (finSubFrom 1 j).1 = 2 * N + 2 - j.1 := by
            rw [finSubFrom_val, Nat.mod_eq_of_lt (by omega)]; omega
          rw [ite_eq_right (by omega : (finSubFrom 1 j).1 ≠ 0), ite_eq_right hj0, hs]; omega),
    ← oddPiCoeff_eq_prod_univ K N hN]

/-- Existence of the involutive birational diagram reflection $r = \pi w_1$ on
`RatFun K (OddVar N)`. -/
lemma oddBiratR_exists (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    ∃ φ : RatFun K (OddVar N) ≃ₐ[K] RatFun K (OddVar N),
      φ * φ = 1 ∧
      (∀ j : Fin (2 * N + 1), φ (oddA K N j) = (oddA K N (finSubFrom 1 j))⁻¹) ∧
      φ (oddB K N) = oddQ K N ^ (2 * N + 2) * oddB K N ∧
      φ (oddC K N) = oddC K N ∧
      (∀ j : Fin (2 * N), φ (oddF K N j) =
        if hj : j.1 = 0 then
          -(oddC K N ^ 4 / oddProdOdd K N) * (oddProdEven K N + oddPiCoeff K N / oddC K N)
        else oddF K N ⟨2 * N - j.1, by omega⟩) := by
  let Y : OddVar N → RatFun K (OddVar N) := fun v ↦ match v with
    | Sum.inl j => (oddA K N (finSubFrom 1 j))⁻¹
    | Sum.inr (Sum.inl ()) => oddQ K N ^ (2 * N + 2) * oddB K N
    | Sum.inr (Sum.inr (Sum.inl ())) => oddC K N
    | Sum.inr (Sum.inr (Sum.inr j)) =>
      if hj : j.1 = 0 then
        -(oddC K N ^ 4 / oddProdOdd K N) * (oddProdEven K N + oddPiCoeff K N / oddC K N)
      else oddF K N ⟨2 * N - j.1, by omega⟩
  let P : OddVar N → MvPolynomial (OddVar N) K := fun v ↦ match v with
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl ()) => (∏ j : Fin (2 * N + 1), oddXA K N j) ^ (2 * N + 2) * oddXB K N
    | Sum.inr (Sum.inr (Sum.inl ())) => oddXC K N
    | Sum.inr (Sum.inr (Sum.inr j)) =>
      if hj : j.1 = 0 then
        -(oddXC K N ^ 3 * (oddXC K N * (∏ k : Fin N, oddXF K N ⟨2 * k.1 + 1, by omega⟩) +
          oddXA K N ⟨0, by omega⟩ ^ (2 * N + 1) *
            (∏ k : Fin (2 * N), oddXA K N ⟨k.1 + 1, by omega⟩ ^ (k.1 + 1)) * oddXB K N))
      else oddXF K N ⟨2 * N - j.1, by omega⟩
  let Q : OddVar N → MvPolynomial (OddVar N) K := fun v ↦ match v with
    | Sum.inl j => oddXA K N (finSubFrom 1 j)
    | Sum.inr (Sum.inl ()) => 1
    | Sum.inr (Sum.inr (Sum.inl ())) => 1
    | Sum.inr (Sum.inr (Sum.inr j)) =>
      if j.1 = 0 then ∏ k : Fin N, oddXF K N ⟨2 * k.1, by omega⟩ else 1
  have hY_even : (∏ k : Fin N, Y (Sum.inr (Sum.inr (Sum.inr ⟨2 * k.1 + 1, by omega⟩)))) =
      oddProdEven K N := by
    rw [oddProdEven_def]; refine Fintype.prod_equiv Fin.revPerm _ _ fun k ↦ ?_
    simp only [Y, show 2 * k.1 + 1 ≠ 0 by omega, ↓reduceDIte]
    congr 1; ext; dsimp [Fin.revPerm, Fin.rev]; omega
  have hY_tail : (∏ k : Fin (N - 1), Y (Sum.inr (Sum.inr (Sum.inr ⟨2 * k.1 + 2, by omega⟩)))) =
      oddProdOddTail K N := by
    rw [oddProdOddTail_def]; refine Fintype.prod_equiv Fin.revPerm _ _ fun k ↦ ?_
    simp only [Y, show 2 * k.1 + 2 ≠ 0 by omega, ↓reduceDIte]
    congr 1; ext; dsimp [Fin.revPerm, Fin.rev]; omega
  have hQ0 : MvPolynomial.aeval Y (∏ k : Fin N, oddXF K N ⟨2 * k.1, by omega⟩) =
      -(oddC K N ^ 4 / oddF K N ⟨0, by omega⟩) *
        (oddProdEven K N + oddPiCoeff K N / oddC K N) := by
    rw [map_prod, ← Fintype.prod_equiv (finCongr (show N - 1 + 1 = N by omega)) _ _ (fun _ ↦ rfl),
      Fin.prod_univ_succ]
    simp only [MvPolynomial.aeval_X, finCongr_apply, Fin.val_cast, Fin.val_zero, mul_zero,
      Fin.val_succ]
    rw [show (∏ x : Fin (N - 1), Y (Sum.inr (Sum.inr (Sum.inr ⟨2 * (x.1 + 1), by omega⟩)))) =
        oddProdOddTail K N from (Finset.prod_congr rfl fun k _ ↦ by congr 4).trans hY_tail]
    simp only [Y, ↓reduceDIte, oddProdOdd_eq_mul_tail K N hN]
    have hpt := oddProdOddTail_ne_zero K N; have hf0 := oddF_ne_zero K N ⟨0, by omega⟩; field_simp
  refine oddAlgEquivOfRatInvolutive_spec Y P Q
    (fun v ↦ by
      rcases v with j | (⟨⟩ | (⟨⟩ | j))
      · simp [Y, P, Q, oddA_def]
      · simp [Y, P, Q, oddB_def, oddQ_def, oddA_def]
      · simp [Y, P, Q, oddC_def]
      · simp only [Y, P, Q]; by_cases hj : j.1 = 0
        · simp only [hj, ↓reduceDIte, ↓reduceIte, map_neg, map_mul, map_add, map_pow, map_prod,
            ← MvPolynomial.fractionRingX_apply, ← oddA_def, ← oddB_def, ← oddC_def, ← oddF_def,
            ← oddProdEven_def]
          rw [oddPiCoeff_eq K N hN]
          have hc := oddC_ne_zero K N; have hp := oddProdOdd_ne_zero K N
          rw [oddProdOdd_def] at hp ⊢; field_simp
        · simp [hj, oddF_def])
    (fun v ↦ by
      rcases v with j | (⟨⟩ | (⟨⟩ | j))
      · simp [Q, Y, oddA_ne_zero]
      · simp [Q]
      · simp [Q]
      · simp only [Q]; split_ifs
        · rw [hQ0]; exact mul_ne_zero
            (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 4 (oddC_ne_zero K N)) (oddF_ne_zero K N _)))
            (oddProdEven_add_oddPiCoeff_div_oddC_ne_zero K N hN)
        · simp)
    (fun v ↦ by
      rcases v with j | (⟨⟩ | (⟨⟩ | j))
      · simp [P, Q, Y, oddA_def]
      · simp only [P, Q, map_mul, map_pow, map_prod, map_one, div_one, MvPolynomial.aeval_X, Y,
          prod_finSubFrom_one_oddA, oddB_def]
        rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (oddQ_ne_zero K N)), one_mul]
      · simp [P, Q, Y, oddC_def]
      · simp only [P, Q, ← oddF_def]; by_cases hj : j.1 = 0
        · rw [show j = ⟨0, by omega⟩ from Fin.ext hj]
          simp only [↓reduceDIte, ↓reduceIte, hQ0, map_neg, map_mul, map_add, map_pow, map_prod,
            MvPolynomial.aeval_X, hY_even]
          rw [oddR_piCoeff_identity K N hN]
          change -(oddC K N ^ 3 * (oddC K N * oddProdEven K N + oddPiCoeff K N)) /
              (-(oddC K N ^ 4 / oddF K N ⟨0, by omega⟩) *
                (oddProdEven K N + oddPiCoeff K N / oddC K N)) = oddF K N ⟨0, by omega⟩
          have hc := oddC_ne_zero K N; have hf0 := oddF_ne_zero K N ⟨0, by omega⟩
          have hsum := oddProdEven_add_oddPiCoeff_div_oddC_ne_zero K N hN
          rw [div_eq_iff (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 4 hc) hf0)) hsum)]
          field_simp
        · simp only [hj, ↓reduceDIte, ↓reduceIte, map_one, div_one, MvPolynomial.aeval_X, Y]
          rw [dite_eq_right (show ¬ 2 * N - j.1 = 0 by omega)]
          congr 1; ext; dsimp; omega)

/-- Birational diagram involution $r = \pi w_1$ on `RatFun K (OddVar N)`. -/
noncomputable def oddBiratR (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    RatFun K (OddVar N) ≃ₐ[K] RatFun K (OddVar N) := (oddBiratR_exists K N hN).choose
/-- `oddBiratR` is an involution. -/
@[simp] lemma oddBiratR_mul_self (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratR K N hN * oddBiratR K N hN = 1 := (oddBiratR_exists K N hN).choose_spec.1
/-- Squared involution law `oddBiratR ^ 2 = 1`. -/
@[simp] lemma oddBiratR_sq (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratR K N hN ^ 2 = 1 := by rw [sq, oddBiratR_mul_self]
/-- Inverse of `oddBiratR` is itself. -/
@[simp] lemma oddBiratR_inv (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    (oddBiratR K N hN)⁻¹ = oddBiratR K N hN :=
  inv_eq_of_mul_eq_one_right (oddBiratR_mul_self K N hN)
/-- Action of `oddBiratR` on `oddA`. -/
@[simp] lemma oddBiratR_oddA (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) (j : Fin (2 * N + 1)) :
    oddBiratR K N hN (oddA K N j) = (oddA K N (finSubFrom 1 j))⁻¹ :=
  (oddBiratR_exists K N hN).choose_spec.2.1 j
/-- Action of `oddBiratR` on `oddB`. -/
@[simp] lemma oddBiratR_oddB (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratR K N hN (oddB K N) = oddQ K N ^ (2 * N + 2) * oddB K N :=
  (oddBiratR_exists K N hN).choose_spec.2.2.1
/-- Action of `oddBiratR` on `oddC`. -/
@[simp] lemma oddBiratR_oddC (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratR K N hN (oddC K N) = oddC K N := (oddBiratR_exists K N hN).choose_spec.2.2.2.1
/-- Action of `oddBiratR` on `oddF`. -/
lemma oddBiratR_oddF (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) (j : Fin (2 * N)) :
    oddBiratR K N hN (oddF K N j) =
      if hj : j.1 = 0 then
        -(oddC K N ^ 4 / oddProdOdd K N) * (oddProdEven K N + oddPiCoeff K N / oddC K N)
      else oddF K N ⟨2 * N - j.1, by omega⟩ := (oddBiratR_exists K N hN).choose_spec.2.2.2.2 j
/-- Action of `oddBiratR` on `oddQ`. -/
@[simp] lemma oddBiratR_oddQ (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratR K N hN (oddQ K N) = (oddQ K N)⁻¹ := by
  conv_lhs => rw [oddQ_def, map_prod]
  simp only [oddBiratR_oddA, prod_finSubFrom_one_oddA]
/-- `oddBiratR` fixes `oddPiCoeff`. -/
@[simp] lemma oddBiratR_oddPiCoeff (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratR K N hN (oddPiCoeff K N) = oddPiCoeff K N := by
  conv_lhs => rw [oddPiCoeff_eq K N hN, map_mul, map_mul, map_pow, map_prod]
  simpa only [oddBiratR_oddA, oddBiratR_oddB, map_pow] using oddR_piCoeff_identity K N hN
/-- `oddBiratR` fixes `oddProdEven`. -/
@[simp] lemma oddBiratR_oddProdEven (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratR K N hN (oddProdEven K N) = oddProdEven K N := by
  rw [oddProdEven_def, map_prod]; refine Fintype.prod_equiv Fin.revPerm _ _ fun k ↦ ?_
  rw [oddBiratR_oddF, dite_eq_right (by simp)]; congr 1; ext; dsimp [Fin.revPerm, Fin.rev]; omega
/-- `oddBiratR` fixes `oddProdOddTail`. -/
@[simp] lemma oddBiratR_oddProdOddTail (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratR K N hN (oddProdOddTail K N) = oddProdOddTail K N := by
  rw [oddProdOddTail_def, map_prod]; refine Fintype.prod_equiv Fin.revPerm _ _ fun k ↦ ?_
  rw [oddBiratR_oddF, dite_eq_right (by simp)]; congr 1; ext; dsimp [Fin.revPerm, Fin.rev]; omega

/-- Cyclic birational automorphism $\pi = r w_1$ on `RatFun K (OddVar N)` from
`\eqref{eqns:WA2N_para}` and `\eqref{eqns:WA2N_f}`. -/
noncomputable def oddBiratPi (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    RatFun K (OddVar N) ≃ₐ[K] RatFun K (OddVar N) := oddBiratR K N hN * oddBiratW1 K N
/-- Definitional unfolding of `oddBiratPi`. -/
lemma oddBiratPi_def (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratPi K N hN = oddBiratR K N hN * oddBiratW1 K N := rfl
/-- Explicit factorization `(oddBiratPi K N hN)⁻¹ = oddBiratW1 * oddBiratR`. -/
lemma oddBiratPi_inv_eq (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    (oddBiratPi K N hN)⁻¹ = oddBiratW1 K N * oddBiratR K N hN := by
  rw [oddBiratPi_def, mul_inv_rev, oddBiratW1_inv, oddBiratR_inv]
/-- Relation `(π * w₁) ^ 2 = 1` for the birational generators. -/
lemma oddBiratPi_mul_oddBiratW1_sq (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    (oddBiratPi K N hN * oddBiratW1 K N) ^ 2 = 1 := by
  rw [oddBiratPi_def, mul_assoc, oddBiratW1_mul_self, mul_one, oddBiratR_sq]
/-- Action of `oddBiratPi` on `oddA`: $\pi(a_j) = a_{(j+1) \bmod (2N+1)}$. -/
@[simp] lemma oddBiratPi_oddA (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) (j : Fin (2 * N + 1)) :
    oddBiratPi K N hN (oddA K N j) =
      oddA K N ⟨(j.1 + 1) % (2 * N + 1), Nat.mod_lt _ (by omega)⟩ := by
  rw [oddBiratPi_def, AlgEquiv.mul_apply, oddBiratW1_oddA, map_inv₀, oddBiratR_oddA, inv_inv]
  congr 1; ext; simp only [finSubFrom_val, finNeg_val]; by_cases hj : j.1 = 0
  · simp [hj, Nat.mod_eq_of_lt (by omega : 1 < 2 * N + 1)]
  · rw [Nat.mod_eq_of_lt (by omega : 2 * N + 1 - j.1 < 2 * N + 1)]; congr 1; omega
/-- Action of `oddBiratPi` on `oddB`: $\pi(b) = q b$. -/
@[simp] lemma oddBiratPi_oddB (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratPi K N hN (oddB K N) = oddQ K N * oddB K N := by
  rw [oddBiratPi_def, AlgEquiv.mul_apply, oddBiratW1_oddB, map_mul, map_pow, oddBiratR_oddQ,
    oddBiratR_oddB, inv_pow, ← mul_assoc, pow_succ _ (2 * N + 1), ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (oddQ_ne_zero K N)), one_mul]
/-- Action of `oddBiratPi` on `oddC`: $\pi(c) = c^{-1}$. -/
@[simp] lemma oddBiratPi_oddC (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratPi K N hN (oddC K N) = (oddC K N)⁻¹ := by
  rw [oddBiratPi_def, AlgEquiv.mul_apply, oddBiratW1_oddC, map_inv₀, oddBiratR_oddC]
/-- Action of `oddBiratPi` on `oddQ`: $\pi(q) = q$. -/
@[simp] lemma oddBiratPi_oddQ (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratPi K N hN (oddQ K N) = oddQ K N := by
  rw [oddBiratPi_def, AlgEquiv.mul_apply, oddBiratW1_oddQ, map_inv₀, oddBiratR_oddQ, inv_inv]
/-- Action of `oddBiratPi` on `oddF j` for `j.1 + 1 < 2 * N`: $\pi(f_j) = f_{j+1}$. -/
lemma oddBiratPi_oddF_lt (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (j : Fin (2 * N)) (hj : j.1 + 1 < 2 * N) :
    oddBiratPi K N hN (oddF K N j) = oddF K N ⟨j.1 + 1, hj⟩ := by
  rw [oddBiratPi_def, AlgEquiv.mul_apply, oddBiratW1_oddF, oddBiratR_oddF,
    dite_eq_right (by simp only [Fin.val_rev]; omega)]
  congr 1; ext; simp only [Fin.val_rev]; omega
/-- Action of `oddBiratPi` on the last variable $f_{2N}$ (`oddF ⟨2 * N - 1, _⟩`). -/
lemma oddBiratPi_oddF_last (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratPi K N hN (oddF K N ⟨2 * N - 1, by omega⟩) =
      -(oddC K N ^ 4 / oddProdOdd K N) * (oddProdEven K N + oddPiCoeff K N / oddC K N) := by
  rw [oddBiratPi_def, AlgEquiv.mul_apply, oddBiratW1_oddF, oddBiratR_oddF,
    dite_eq_left (by simp only [Fin.val_rev]; omega)]
/-- `oddBiratPi` maps `oddProdOdd` to `oddProdEven`. -/
@[simp] lemma oddBiratPi_oddProdOdd (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratPi K N hN (oddProdOdd K N) = oddProdEven K N := by
  rw [oddBiratPi_def, AlgEquiv.mul_apply, oddBiratW1_oddProdOdd, oddBiratR_oddProdEven]
/-- `oddBiratPi` maps `oddProdEven` to `oddProdOddTail * oddBiratPi (oddF ⟨2 * N - 1, _⟩)`. -/
lemma oddBiratPi_oddProdEven (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratPi K N hN (oddProdEven K N) =
      oddProdOddTail K N * oddBiratPi K N hN (oddF K N ⟨2 * N - 1, by omega⟩) := by
  rw [oddProdEven_def, map_prod,
    ← Fintype.prod_equiv (finCongr (show N - 1 + 1 = N by omega)) _ _ (fun _ ↦ rfl),
    Fin.prod_univ_castSucc, oddProdOddTail_def]; congr 1
  · exact Finset.prod_congr rfl fun k _ ↦ by
      rw [oddBiratPi_oddF_lt K N hN _ (by simp; omega)]; congr 1
  · congr 2; ext; simp; omega
/-- Action of `oddBiratPi` on `oddPiCoeff`:
$\pi(\mathrm{oddPiCoeff}) = a_1^{2N+1} \mathrm{oddPiCoeff}$. -/
lemma oddBiratPi_oddPiCoeff (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratPi K N hN (oddPiCoeff K N) =
      oddA K N ⟨1, by omega⟩ ^ (2 * N + 1) * oddPiCoeff K N := by
  rw [oddBiratPi_def, AlgEquiv.mul_apply, oddBiratW1_oddPiCoeff_eq_mul K N hN, map_mul, map_inv₀,
    map_pow, oddBiratR_oddA, oddBiratR_oddPiCoeff, inv_pow, inv_inv,
    show finSubFrom 1 (⟨0, by omega⟩ : Fin (2 * N + 1)) = ⟨1, by omega⟩ by
      ext; simp only [finSubFrom_val, Nat.sub_zero, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)]
/-- Action of `(oddBiratPi K N hN)⁻¹` on `oddA`. -/
@[simp] lemma oddBiratPi_inv_oddA (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) (j : Fin (2 * N + 1)) :
    (oddBiratPi K N hN)⁻¹ (oddA K N j) =
      oddA K N ⟨(j.1 + 2 * N) % (2 * N + 1), Nat.mod_lt _ (by omega)⟩ :=
  (AlgEquiv.symm_apply_eq (oddBiratPi K N hN)).mpr <| by
    rw [oddBiratPi_oddA]; congr 1; ext; dsimp
    rw [Nat.add_mod ((j.1 + 2 * N) % (2 * N + 1)), Nat.mod_mod, ← Nat.add_mod,
      show j.1 + 2 * N + 1 = j.1 + (2 * N + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
/-- Action of `(oddBiratPi K N hN)⁻¹` on `oddB`: $\pi^{-1}(b) = q^{-1} b$. -/
@[simp] lemma oddBiratPi_inv_oddB (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    (oddBiratPi K N hN)⁻¹ (oddB K N) = (oddQ K N)⁻¹ * oddB K N :=
  (AlgEquiv.symm_apply_eq (oddBiratPi K N hN)).mpr <| by
    rw [map_mul, map_inv₀, oddBiratPi_oddQ K N hN, oddBiratPi_oddB K N hN, ← mul_assoc,
      inv_mul_cancel₀ (oddQ_ne_zero K N), one_mul]
/-- Action of `(oddBiratPi K N hN)⁻¹` on `oddC`: $\pi^{-1}(c) = c^{-1}$. -/
@[simp] lemma oddBiratPi_inv_oddC (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    (oddBiratPi K N hN)⁻¹ (oddC K N) = (oddC K N)⁻¹ :=
  (AlgEquiv.symm_apply_eq (oddBiratPi K N hN)).mpr <| by
    rw [map_inv₀, oddBiratPi_oddC K N hN, inv_inv]
/-- Action of `(oddBiratPi K N hN)⁻¹` on `oddQ`: $\pi^{-1}(q) = q$. -/
@[simp] lemma oddBiratPi_inv_oddQ (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    (oddBiratPi K N hN)⁻¹ (oddQ K N) = oddQ K N :=
  (AlgEquiv.symm_apply_eq (oddBiratPi K N hN)).mpr (oddBiratPi_oddQ K N hN).symm
/-- Action of `(oddBiratPi K N hN)⁻¹` on `oddF j` for `0 < j.1`: $\pi^{-1}(f_j) = f_{j-1}$. -/
lemma oddBiratPi_inv_oddF_pos (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (j : Fin (2 * N)) (hj : 0 < j.1) :
    (oddBiratPi K N hN)⁻¹ (oddF K N j) = oddF K N ⟨j.1 - 1, by omega⟩ :=
  (AlgEquiv.symm_apply_eq (oddBiratPi K N hN)).mpr <| by
    rw [oddBiratPi_oddF_lt K N hN _ (by dsimp; omega)]; congr 1; ext; dsimp; omega
/-- Action of `(oddBiratPi K N hN)⁻¹` on `oddF 0` (paper $f_1$). -/
lemma oddBiratPi_inv_oddF_zero (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    (oddBiratPi K N hN)⁻¹ (oddF K N ⟨0, by omega⟩) =
      -((oddC K N ^ 4)⁻¹ / oddProdEven K N) *
        (oddProdOdd K N + oddC K N * (oddA K N ⟨0, by omega⟩ ^ (2 * N + 1))⁻¹ *
          oddPiCoeff K N) := by
  rw [oddBiratPi_inv_eq, AlgEquiv.mul_apply, oddBiratR_oddF, dite_eq_left rfl]
  simp only [map_mul, map_neg, map_div₀, map_add, map_pow, oddBiratW1_oddC, oddBiratW1_oddProdOdd,
    oddBiratW1_oddProdEven, oddBiratW1_oddPiCoeff_eq_mul K N hN, inv_pow]
  have hc := oddC_ne_zero K N; have hpe := oddProdEven_ne_zero K N
  have ha0 : oddA K N ⟨0, by omega⟩ ^ (2 * N + 1) ≠ 0 := pow_ne_zero _ (oddA_ne_zero K N _)
  field_simp

end OddBirationalGenerators

section OddCoreRelations

private lemma oddBiratS_comm_of_nonadj (K : Type*) [Field K] (N : ℕ) {i j : Fin (2 * N)}
    (hij : i ≠ j) (hnadj : ¬ (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1)) :
    oddBiratS K N i * oddBiratS K N j = oddBiratS K N j * oddBiratS K N i := by
  have hfixA : ∀ u v : Fin (2 * N), u.1 ≠ v.1 → ¬ (v.1 + 1 = u.1 ∨ u.1 + 1 = v.1) →
      oddBiratS K N v (oddA K N ⟨u.1 + 1, by omega⟩) = oddA K N ⟨u.1 + 1, by omega⟩ := by
    intro u v huv hna; have hu := u.isLt; have hv := v.isLt
    apply oddBiratS_oddA_other <;> dsimp <;> try omega
    by_cases h2 : v.1 + 2 < 2 * N + 1
    · rw [Nat.mod_eq_of_lt h2]; omega
    · rw [show v.1 + 2 = 2 * N + 1 by omega, Nat.mod_self]; omega
  have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  let idxi : Fin (2 * N + 1) := ⟨i.1 + 1, by omega⟩
  let idxj : Fin (2 * N + 1) := ⟨j.1 + 1, by omega⟩
  have hsj_ai : oddBiratS K N j (oddA K N idxi) = oddA K N idxi := hfixA i j hval hnadj
  have hsi_aj : oddBiratS K N i (oddA K N idxj) = oddA K N idxj :=
    hfixA j i hval.symm (by tauto)
  have hsj_fi : oddBiratS K N j (oddF K N i) = oddF K N i := by
    rw [oddBiratS_oddF, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hsi_fj : oddBiratS K N i (oddF K N j) = oddF K N j := by
    rw [oddBiratS_oddF, ite_eq_right (by omega), ite_eq_right (by omega)]
  apply oddRatFunAlgEquiv_ext
  · intro m; simp only [AlgEquiv.mul_apply]
    by_cases hmi : m = idxi
    · subst hmi; rw [hsj_ai, oddBiratS_oddA_self, map_inv₀, hsj_ai]
    · by_cases hmj : m = idxj
      · subst hmj; rw [hsi_aj, oddBiratS_oddA_self, map_inv₀, hsi_aj]
      · let gi : RatFun K (OddVar N) := if cycleAdj m idxi then oddA K N idxi else 1
        let gj : RatFun K (OddVar N) := if cycleAdj m idxj then oddA K N idxj else 1
        have hsi_m : oddBiratS K N i (oddA K N m) = gi * oddA K N m := by
          rw [oddBiratS_oddA, ite_eq_right hmi]; dsimp only [gi, idxi]; split_ifs <;> simp
        have hsj_m : oddBiratS K N j (oddA K N m) = gj * oddA K N m := by
          rw [oddBiratS_oddA, ite_eq_right hmj]; dsimp only [gj, idxj]; split_ifs <;> simp
        have hsi_gj : oddBiratS K N i gj = gj := by dsimp only [gj]; split_ifs <;> simp [hsi_aj]
        have hsj_gi : oddBiratS K N j gi = gi := by dsimp only [gi]; split_ifs <;> simp [hsj_ai]
        rw [hsj_m, hsi_m, map_mul, map_mul, hsi_m, hsj_m, hsi_gj, hsj_gi]; ring
  · simp
  · simp
  · intro m; simp only [AlgEquiv.mul_apply]
    let φi := (cSignPow (oddC K N) i.1 - oddA K N idxi ^ (2 * N + 1) * oddF K N i) /
      (oddA K N idxi ^ (2 * N + 1) * cSignPow (oddC K N) i.1 - oddF K N i)
    let φj := (cSignPow (oddC K N) j.1 - oddA K N idxj ^ (2 * N + 1) * oddF K N j) /
      (oddA K N idxj ^ (2 * N + 1) * cSignPow (oddC K N) j.1 - oddF K N j)
    have hsc : ∀ (u : Fin (2 * N)) (n : ℕ),
        oddBiratS K N u (cSignPow (oddC K N) n) = cSignPow (oddC K N) n := fun u n ↦ by
      rw [cSignPow_def]; split_ifs <;> simp
    have hsi_φj : oddBiratS K N i φj = φj := by
      simp only [φj, map_div₀, map_sub, map_mul, map_pow, hsi_aj, hsi_fj, hsc]
    have hsj_φi : oddBiratS K N j φi = φi := by
      simp only [φi, map_div₀, map_sub, map_mul, map_pow, hsj_ai, hsj_fi, hsc]
    let gi : RatFun K (OddVar N) :=
      if m.1 + 1 = i.1 then φi else if m.1 = i.1 + 1 then φi⁻¹ else 1
    let gj : RatFun K (OddVar N) :=
      if m.1 + 1 = j.1 then φj else if m.1 = j.1 + 1 then φj⁻¹ else 1
    have hsi_m : oddBiratS K N i (oddF K N m) = gi * oddF K N m :=
      oddBiratS_oddF_mul_factor K N i m
    have hsj_m : oddBiratS K N j (oddF K N m) = gj * oddF K N m :=
      oddBiratS_oddF_mul_factor K N j m
    have hsi_gj : oddBiratS K N i gj = gj := by dsimp only [gj]; split_ifs <;> simp [hsi_φj]
    have hsj_gi : oddBiratS K N j gi = gi := by dsimp only [gi]; split_ifs <;> simp [hsj_φi]
    rw [hsj_m, hsi_m, map_mul, map_mul, hsi_m, hsj_m, hsi_gj, hsj_gi]; ring

private lemma oddBiratS_braid (K : Type*) [Field K] (N : ℕ) {i j : Fin (2 * N)}
    (hij : j.1 = i.1 + 1) :
    oddBiratS K N i * oddBiratS K N j * oddBiratS K N i =
      oddBiratS K N j * oddBiratS K N i * oddBiratS K N j := by
  have hi := i.isLt; have hj := j.isLt
  let idxi : Fin (2 * N + 1) := ⟨i.1 + 1, by omega⟩
  let idxj : Fin (2 * N + 1) := ⟨j.1 + 1, by omega⟩
  have hai_ne := oddA_ne_zero K N idxi; have haj_ne := oddA_ne_zero K N idxj
  have hsi_ai : oddBiratS K N i (oddA K N idxi) = (oddA K N idxi)⁻¹ := oddBiratS_oddA_self K N i
  have hsj_aj : oddBiratS K N j (oddA K N idxj) = (oddA K N idxj)⁻¹ := oddBiratS_oddA_self K N j
  have hsj_ai : oddBiratS K N j (oddA K N idxi) = oddA K N idxj * oddA K N idxi := by
    rw [show idxi = ⟨j.1, by omega⟩ by ext; dsimp [idxi]; omega]; exact oddBiratS_oddA_left K N j
  have hsi_aj : oddBiratS K N i (oddA K N idxj) = oddA K N idxi * oddA K N idxj := by
    rw [show idxj = ⟨(i.1 + 2) % (2 * N + 1), Nat.mod_lt _ (by omega)⟩ by
      ext; dsimp [idxj]; rw [Nat.mod_eq_of_lt (by omega)]; omega]
    exact oddBiratS_oddA_right K N i
  let A : RatFun K (OddVar N) := oddA K N idxi ^ (2 * N + 1)
  let B : RatFun K (OddVar N) := oddA K N idxj ^ (2 * N + 1)
  let L : RatFun K (OddVar N) := cSignPow (oddC K N) i.1
  let x : RatFun K (OddVar N) := oddF K N i; let y : RatFun K (OddVar N) := oddF K N j
  have hA : A ≠ 0 := pow_ne_zero _ hai_ne; have hB : B ≠ 0 := pow_ne_zero _ haj_ne
  have hL : L ≠ 0 := cSignPow_ne_zero (oddC_ne_zero K N) i.1
  have hLj : cSignPow (oddC K N) j.1 = L⁻¹ := by rw [hij, cSignPow_succ]
  have hL1 : L - A * x ≠ 0 := cSignPow_sub_pow_mul_oddF_ne_zero K N i.1 idxi i
  have hL2 : A * L - x ≠ 0 := pow_mul_cSignPow_sub_oddF_ne_zero K N i.1 idxi i
  have hM1 : 1 - B * L * y ≠ 0 := fun h ↦
    (hLj ▸ cSignPow_sub_pow_mul_oddF_ne_zero K N j.1 idxj j) <| by
      rw [show L⁻¹ - B * y = (1 - B * L * y) / L by field_simp, h, zero_div]
  have hM2 : B - L * y ≠ 0 := fun h ↦
    (hLj ▸ pow_mul_cSignPow_sub_oddF_ne_zero K N j.1 idxj j) <| by
      rw [show B * L⁻¹ - y = (B - L * y) / L by field_simp, h, zero_div]
  have hsi_A : oddBiratS K N i A = A⁻¹ := by simp only [A, map_pow, hsi_ai, inv_pow]
  have hsi_B : oddBiratS K N i B = A * B := by simp only [B, A, map_pow, hsi_aj, mul_pow]
  have hsj_A : oddBiratS K N j A = B * A := by simp only [A, B, map_pow, hsj_ai, mul_pow]
  have hsj_B : oddBiratS K N j B = B⁻¹ := by simp only [B, map_pow, hsj_aj, inv_pow]
  have hsi_L : oddBiratS K N i L = L := by dsimp only [L]; rw [cSignPow_def]; split_ifs <;> simp
  have hsj_L : oddBiratS K N j L = L := by dsimp only [L]; rw [cSignPow_def]; split_ifs <;> simp
  have hsi_x : oddBiratS K N i x = x := by
    rw [oddBiratS_oddF, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hsj_y : oddBiratS K N j y = y := by
    rw [oddBiratS_oddF, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hsi_y : oddBiratS K N i y = y * (A * L - x) / (L - A * x) := by
    rw [oddBiratS_oddF, ite_eq_right (by omega), ite_eq_left hij]
  have hsj_x : oddBiratS K N j x = x * (1 - B * L * y) / (B - L * y) := by
    rw [oddBiratS_oddF, ite_eq_left hij.symm, hLj]; dsimp only [B, x, y, idxj]; field_simp
  have hbraid_x : (oddBiratS K N i * oddBiratS K N j * oddBiratS K N i) x =
      (oddBiratS K N j * oddBiratS K N i * oddBiratS K N j) x := by
    let numX := L - A * x - A * B * L * y * (A * L - x)
    let denX := A * B * (L - A * x) - L * y * (A * L - x)
    have hnumX_eq : 1 - A * B * L * (y * (A * L - x) / (L - A * x)) = numX / (L - A * x) := by
      dsimp only [numX]; field_simp
    have hdenX_eq : A * B - L * (y * (A * L - x) / (L - A * x)) = denX / (L - A * x) := by
      dsimp only [denX]; field_simp
    have hdenX : denX ≠ 0 := fun h0 ↦
      ((map_ne_zero_iff _ (oddBiratS K N i).injective).mpr hM2) <| by
        rw [map_sub, map_mul, hsi_B, hsi_L, hsi_y, hdenX_eq, h0, zero_div]
    have hsij_x : oddBiratS K N i (oddBiratS K N j x) = x * numX / denX := by
      rw [hsj_x, map_div₀, map_mul, map_sub, map_sub, map_one, map_mul, map_mul, map_mul,
        hsi_x, hsi_B, hsi_L, hsi_y, hnumX_eq, hdenX_eq, mul_div_assoc,
        div_div_div_cancel_right₀ hL1, ← mul_div_assoc]
    have hsj_numX : oddBiratS K N j numX = numX := by
      dsimp only [numX]; simp only [map_sub, map_mul, hsj_L, hsj_A, hsj_B, hsj_x, hsj_y]
      field_simp; ring
    have hsj_denX : oddBiratS K N j denX = ((1 - B * L * y) / (B - L * y)) * denX := by
      dsimp only [denX]; simp only [map_sub, map_mul, hsj_L, hsj_A, hsj_B, hsj_x, hsj_y]
      field_simp; ring
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      hsi_x, hsij_x, map_div₀, map_mul, hsj_x, hsj_numX, hsj_denX]; field_simp
  have hbraid_y : (oddBiratS K N i * oddBiratS K N j * oddBiratS K N i) y =
      (oddBiratS K N j * oddBiratS K N i * oddBiratS K N j) y := by
    let numY := A * B * L * (B - L * y) - x * (1 - B * L * y)
    let denY := L * (B - L * y) - A * B * x * (1 - B * L * y)
    have hnumY_eq : B * A * L - x * (1 - B * L * y) / (B - L * y) = numY / (B - L * y) := by
      dsimp only [numY]; field_simp
    have hdenY_eq : L - B * A * (x * (1 - B * L * y) / (B - L * y)) = denY / (B - L * y) := by
      dsimp only [denY]; field_simp
    have hdenY : denY ≠ 0 := fun h0 ↦
      ((map_ne_zero_iff _ (oddBiratS K N j).injective).mpr hL1) <| by
        rw [map_sub, map_mul, hsj_L, hsj_A, hsj_x, hdenY_eq, h0, zero_div]
    have hsji_y : oddBiratS K N j (oddBiratS K N i y) = y * numY / denY := by
      rw [hsi_y, map_div₀, map_mul, map_sub, map_sub, map_mul, map_mul,
        hsj_y, hsj_A, hsj_L, hsj_x, hnumY_eq, hdenY_eq, mul_div_assoc,
        div_div_div_cancel_right₀ hM2, ← mul_div_assoc]
    have hsi_numY : oddBiratS K N i numY = numY := by
      dsimp only [numY]; simp only [map_sub, map_mul, map_one, hsi_L, hsi_A, hsi_B, hsi_x, hsi_y]
      field_simp; ring
    have hsi_denY : oddBiratS K N i denY = ((A * L - x) / (L - A * x)) * denY := by
      dsimp only [denY]; simp only [map_sub, map_mul, map_one, hsi_L, hsi_A, hsi_B, hsi_x, hsi_y]
      field_simp; ring
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      hsj_y, hsji_y, map_div₀, map_mul, hsi_y, hsi_numY, hsi_denY]; field_simp
  apply oddRatFunAlgEquiv_ext
  · intro m; simp only [AlgEquiv.mul_apply]
    by_cases hmi : m = idxi
    · subst hmi; simp only [hsi_ai, hsj_ai, hsi_aj, hsj_aj, map_inv₀, map_mul]; field_simp
    · by_cases hmj : m = idxj
      · subst hmj; simp only [hsi_ai, hsj_ai, hsi_aj, hsj_aj, map_inv₀, map_mul]; field_simp
      · let gi : RatFun K (OddVar N) := if cycleAdj m idxi then oddA K N idxi else 1
        let gj : RatFun K (OddVar N) := if cycleAdj m idxj then oddA K N idxj else 1
        have hsi_m : oddBiratS K N i (oddA K N m) = gi * oddA K N m := by
          rw [oddBiratS_oddA, ite_eq_right hmi]; dsimp only [gi, idxi]; split_ifs <;> simp
        have hsj_m : oddBiratS K N j (oddA K N m) = gj * oddA K N m := by
          rw [oddBiratS_oddA, ite_eq_right hmj]; dsimp only [gj, idxj]; split_ifs <;> simp
        have hgi_id : oddBiratS K N i (oddBiratS K N j gi) * gi = oddBiratS K N j gi := by
          dsimp only [gi]; split_ifs
          · rw [hsj_ai, map_mul, hsi_aj, hsi_ai]; field_simp
          · simp
        have hgj_id : oddBiratS K N j (oddBiratS K N i gj) * gj = oddBiratS K N i gj := by
          dsimp only [gj]; split_ifs
          · rw [hsi_aj, map_mul, hsj_ai, hsj_aj]; field_simp
          · simp
        rw [hsi_m, map_mul, hsj_m, map_mul, map_mul, hsi_m, map_mul, map_mul, hsj_m]
        linear_combination (oddBiratS K N i gj * oddA K N m) * hgi_id -
          (oddBiratS K N j gi * oddA K N m) * hgj_id
  · simp
  · simp
  · intro m; by_cases hmi : m = i
    · rw [hmi]; exact hbraid_x
    · by_cases hmj : m = j
      · rw [hmj]; exact hbraid_y
      · by_cases hml : m.1 + 1 = i.1
        · have hsi_my : oddBiratS K N i (oddF K N m * y) = oddF K N m * y := by
            rw [map_mul, oddBiratS_oddF, ite_eq_left hml, hsi_y]
            change oddF K N m * (L - A * x) / (A * L - x) * (y * (A * L - x) / (L - A * x)) = _
            rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hL2 hL1)]; ring
          have hsj_my : oddBiratS K N j (oddF K N m * y) = oddF K N m * y := by
            rw [map_mul, oddBiratS_oddF, ite_eq_right (by omega), ite_eq_right (by omega), hsj_y]
          have hboth : (oddBiratS K N i * oddBiratS K N j * oddBiratS K N i) (oddF K N m * y) =
              (oddBiratS K N j * oddBiratS K N i * oddBiratS K N j) (oddF K N m * y) := by
            simp only [AlgEquiv.mul_apply, hsi_my, hsj_my]
          rw [map_mul, map_mul, ← hbraid_y] at hboth
          exact mul_right_cancel₀ ((map_ne_zero_iff _
            (oddBiratS K N i * oddBiratS K N j * oddBiratS K N i).injective).mpr
            (oddF_ne_zero K N j)) hboth
        · by_cases hmr : m.1 = j.1 + 1
          · have hsi_xm : oddBiratS K N i (x * oddF K N m) = x * oddF K N m := by
              rw [map_mul, hsi_x, oddBiratS_oddF, ite_eq_right (by omega), ite_eq_right (by omega)]
            have hsj_xm : oddBiratS K N j (x * oddF K N m) = x * oddF K N m := by
              rw [map_mul, hsj_x, oddBiratS_oddF, ite_eq_right (by omega), ite_eq_left hmr, hLj]
              change x * (1 - B * L * y) / (B - L * y) *
                (oddF K N m * (B * L⁻¹ - y) / (L⁻¹ - B * y)) = x * oddF K N m
              field_simp [hL, hM1, hM2]
            have hboth : (oddBiratS K N i * oddBiratS K N j * oddBiratS K N i) (x * oddF K N m) =
                (oddBiratS K N j * oddBiratS K N i * oddBiratS K N j) (x * oddF K N m) := by
              simp only [AlgEquiv.mul_apply, hsi_xm, hsj_xm]
            rw [map_mul, map_mul, ← hbraid_x] at hboth
            exact mul_left_cancel₀ ((map_ne_zero_iff _
              (oddBiratS K N i * oddBiratS K N j * oddBiratS K N i).injective).mpr
              (oddF_ne_zero K N i)) hboth
          · have hsi_m : oddBiratS K N i (oddF K N m) = oddF K N m := by
              rw [oddBiratS_oddF, ite_eq_right hml,
                ite_eq_right (fun h ↦ hmj (Fin.ext (h.trans hij.symm)))]
            have hsj_m : oddBiratS K N j (oddF K N m) = oddF K N m := by
              rw [oddBiratS_oddF, ite_eq_right (fun h ↦ hmi (Fin.ext (by omega))), ite_eq_right hmr]
            simp only [AlgEquiv.mul_apply, hsi_m, hsj_m]

/-- The birational generators `oddBiratS K N` satisfy the type-$A_{2N}$ Coxeter relations. -/
lemma oddBiratS_isLiftable (K : Type*) [Field K] (N : ℕ) :
    CoxeterMatrix.IsLiftable (CoxeterMatrix.A (2 * N)) (oddBiratS K N) := by
  intro i j
  change (oddBiratS K N i * oddBiratS K N j) ^
    (if i = j then 1 else if j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 then 3 else 2) = 1
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right hij]; by_cases hadj : j.1 + 1 = i.1 ∨ i.1 + 1 = j.1
    · rw [ite_eq_left hadj]
      have hbr : oddBiratS K N i * oddBiratS K N j * oddBiratS K N i =
          oddBiratS K N j * oddBiratS K N i * oddBiratS K N j :=
        hadj.elim (fun h ↦ (oddBiratS_braid K N h.symm).symm) (fun h ↦ oddBiratS_braid K N h.symm)
      rw [show (oddBiratS K N i * oddBiratS K N j) ^ 3 =
          (oddBiratS K N i * oddBiratS K N j * oddBiratS K N i) *
            (oddBiratS K N j * oddBiratS K N i * oddBiratS K N j) by
          rw [pow_succ, sq]; simp only [mul_assoc],
        hbr]
      simp only [mul_assoc]; rw [← mul_assoc (oddBiratS K N j) (oddBiratS K N j),
        oddBiratS_mul_self, one_mul, ← mul_assoc (oddBiratS K N i) (oddBiratS K N i),
        oddBiratS_mul_self, one_mul, oddBiratS_mul_self]
    · rw [ite_eq_right hadj, sq, mul_assoc, ← mul_assoc (oddBiratS K N j),
        ← oddBiratS_comm_of_nonadj K N hij hadj, mul_assoc, ← mul_assoc (oddBiratS K N i),
        oddBiratS_mul_self, one_mul, oddBiratS_mul_self]

/-- Conjugation of `oddBiratS K N k` by `oddBiratW1 K N` gives `oddBiratS K N (Fin.rev k)`. -/
lemma oddBiratW1_conj_s (K : Type*) [Field K] (N : ℕ) (k : Fin (2 * N)) :
    oddBiratW1 K N * oddBiratS K N k * (oddBiratW1 K N)⁻¹ = oddBiratS K N (Fin.rev k) := by
  have hk := k.isLt
  have hrev_idx : finNeg (⟨(Fin.rev k).1 + 1, by omega⟩ : Fin (2 * N + 1)) =
      ⟨k.1 + 1, by omega⟩ := by
    ext; simp only [finNeg_val, Fin.val_rev]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hrev_idx' : finNeg (⟨k.1 + 1, by omega⟩ : Fin (2 * N + 1)) =
      ⟨(Fin.rev k).1 + 1, by omega⟩ := by rw [← hrev_idx, finNeg_finNeg]
  have hcSign_rev : cSignPow (oddC K N) (Fin.rev k).1 = (cSignPow (oddC K N) k.1)⁻¹ := by
    have hpar : Even (Fin.rev k).1 ↔ ¬ Even k.1 := by simp only [Fin.val_rev, Nat.even_iff]; omega
    rw [cSignPow_def, cSignPow_def]; by_cases he : Even k.1
    · rw [ite_eq_right (fun h ↦ hpar.mp h he), ite_eq_left he]
    · rw [ite_eq_left (hpar.mpr he), ite_eq_right he, inv_inv]
  rw [oddBiratW1_inv]; apply oddRatFunAlgEquiv_ext
  · intro j; simp only [AlgEquiv.mul_apply, oddBiratW1_oddA, map_inv₀, oddBiratS_oddA]
    have heq_iff : finNeg j = ⟨k.1 + 1, by omega⟩ ↔ j = ⟨(Fin.rev k).1 + 1, by omega⟩ :=
      ⟨fun h ↦ by rw [← finNeg_finNeg j, h, hrev_idx'], fun h ↦ by rw [h, hrev_idx]⟩
    have hadj_iff : cycleAdj (finNeg j) ⟨k.1 + 1, by omega⟩ ↔
        cycleAdj j ⟨(Fin.rev k).1 + 1, by omega⟩ := by
      rw [← hrev_idx, finNeg_eq_finSubFrom, finNeg_eq_finSubFrom, cycleAdj_finSubFrom]
    by_cases h1 : j = ⟨(Fin.rev k).1 + 1, by omega⟩
    · rw [ite_eq_left (heq_iff.mpr h1), ite_eq_left h1, map_inv₀, oddBiratW1_oddA,
        hrev_idx', inv_inv]
    · rw [ite_eq_right (mt heq_iff.mp h1), ite_eq_right h1]
      by_cases h2 : cycleAdj j ⟨(Fin.rev k).1 + 1, by omega⟩
      · rw [ite_eq_left (hadj_iff.mpr h2), ite_eq_left h2, map_mul, oddBiratW1_oddA,
          oddBiratW1_oddA, hrev_idx', finNeg_finNeg, mul_inv, inv_inv, inv_inv]
      · rw [ite_eq_right (mt hadj_iff.mp h2), ite_eq_right h2, oddBiratW1_oddA,
          finNeg_finNeg, inv_inv]
  · simp only [AlgEquiv.mul_apply, oddBiratW1_oddB, map_mul, map_pow, oddBiratS_oddQ,
      oddBiratS_oddB, oddBiratW1_oddQ, inv_pow, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ (oddQ_ne_zero K N)), one_mul]
  · simp
  · intro j; simp only [AlgEquiv.mul_apply, oddBiratW1_oddF, oddBiratS_oddF]
    have h1_iff : (Fin.rev j).1 + 1 = k.1 ↔ j.1 = (Fin.rev k).1 + 1 := by
      simp only [Fin.val_rev]; omega
    have h2_iff : (Fin.rev j).1 = k.1 + 1 ↔ j.1 + 1 = (Fin.rev k).1 := by
      simp only [Fin.val_rev]; omega
    have hc_w1 : oddBiratW1 K N (cSignPow (oddC K N) k.1) = (cSignPow (oddC K N) k.1)⁻¹ := by
      rw [cSignPow_def]; split_ifs <;> simp [inv_pow]
    have ha_ne : oddA K N ⟨(Fin.rev k).1 + 1, by omega⟩ ^ (2 * N + 1) ≠ 0 :=
      pow_ne_zero _ (oddA_ne_zero K N _)
    by_cases h1 : j.1 + 1 = (Fin.rev k).1
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left (h2_iff.mpr h1)]
      simp only [map_div₀, map_mul, map_sub, map_pow, oddBiratW1_oddF, Fin.rev_rev,
        oddBiratW1_oddA, hrev_idx', hc_w1, hcSign_rev, inv_pow]; field_simp
    · rw [ite_eq_right h1]; by_cases h2 : j.1 = (Fin.rev k).1 + 1
      · rw [ite_eq_left h2, ite_eq_left (h1_iff.mpr h2)]
        simp only [map_div₀, map_mul, map_sub, map_pow, oddBiratW1_oddF, Fin.rev_rev,
          oddBiratW1_oddA, hrev_idx', hc_w1, hcSign_rev, inv_pow]; field_simp
      · rw [ite_eq_right h2, ite_eq_right (mt h1_iff.mp h2), ite_eq_right (mt h2_iff.mp h1),
          oddBiratW1_oddF, Fin.rev_rev]

end OddCoreRelations

end Papers.arxiv_2304_03467
