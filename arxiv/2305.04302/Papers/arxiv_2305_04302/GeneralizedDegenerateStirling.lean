module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, Hye Kyung Kim,
   "Generalized degenerate stirling numbers arising from degenerate boson normal ordering",
   arXiv:2305.04302 (v1), https://arxiv.org/abs/2305.04302v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import PaperLib.RingTheory.WeylAlgebra.Hypergeometric
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Generalized Degenerate Stirling Numbers, Bell Polynomials, and Normal Ordering

This module formalizes generalized degenerate $(r, s)$-Stirling numbers of the second kind
$S_\lambda^{(r, s)}(n, k)$, generalized degenerate $(r, s)$-Bell polynomials
$\phi_{n, \lambda}^{(r, s)}(x)$ and numbers $\phi_{n, \lambda}^{(r, s)}$, their classical
$\lambda \to 0$ limits $S_{r, s}(n, k)$ and $\phi_n^{(r, s)}(x)$, and boson and differential
normal ordering over Weyl pairs, polynomial differential operators, and smooth real functions,
under standard Lean axioms.

## Main declarations

- `genDegFactPoly`, `genDegStirlingSecond`, `genDegFactPoly_eq_sum_genDegStirlingSecond`,
  `eval_genDegFactPoly_eq_sum_genDegStirlingSecond`,
  `eq_genDegStirlingSecond_of_sum_descPochhammer`: generalized degenerate factorial polynomials
  and generalized degenerate $(r, s)$-Stirling numbers of the second kind.
- `genStirlingSecond`, `cast_genStirlingSecond`, `genStirlingSecond_one_one`,
  `tendsto_genDegStirlingSecond_zero`: non-degenerate $(r, s)$-Stirling numbers and the
  classical limit $\lim_{\lambda \to 0} S_\lambda^{(r, s)}(n, k) = S_{r, s}(n, k)$.
- `isWeylPair_listProd_genDegNormalOrder`, `isWeylPair_pow_normalOrder`, `polyMulX`, `polyDeriv`,
  `isWeylPair_polyMulX_polyDeriv`, `poly_normal_ordering_genDegStirlingSecond`, `smoothMulX`,
  `smoothDeriv`, `isWeylPair_smoothMulX_smoothDeriv`,
  `contDiff_normal_ordering_genDegStirlingSecond`, `polyDeriv_sq_mul_polyMulX_sq`,
  `poly_normal_ordering_4_2_2`: normal ordering in Weyl pairs, polynomial differential operators,
  smooth functions, and the $(n, r, s) = (2, 4, 2)$ example.
- `genDegBellPoly`, `genDegBellEval`, `genDegBellNumber`, `genBellPoly`, `genBellEval`,
  `genBellNumber`, `genBellEval_eq_sum_Icc`, `tendsto_genDegBellEval_zero`: generalized
  degenerate and classical $(r, s)$-Bell polynomials and numbers.

## Source correspondence

Source file: `main.tex` (`arXiv:2305.04302v1`):

- Section 1 (line 199), Section 2 Eqs. (11)–(15), Remark 1, Worked Example (lines 205–285):
  `genDegFactPoly`, `genDegStirlingSecond`, `genStirlingSecond`,
  `isWeylPair_listProd_genDegNormalOrder`, `isWeylPair_pow_normalOrder`,
  `poly_normal_ordering_genDegStirlingSecond`, `contDiff_normal_ordering_genDegStirlingSecond`,
  `poly_normal_ordering_4_2_2`, `genDegBellPoly`, `genDegBellEval`, `genDegBellNumber`,
  `genBellPoly`, `genBellEval`, `genBellNumber`, `genBellEval_eq_sum_Icc`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Polynomial
open scoped Topology fwdDiff

namespace Papers.arxiv_2305_04302

/-! ### Generalized degenerate factorial polynomials and Stirling numbers -/

/-- The generalized degenerate factorial polynomial
$\prod_{j=0}^{n-1} \bigl((X + j(r - s))_s - (n - 1 - j)\lambda\bigr) \in A[X]$. -/
noncomputable def genDegFactPoly (A : Type*) [CommRing A] (lam : A) (r s n : ℕ) : A[X] :=
  ∏ j ∈ Finset.range n,
    ((descPochhammer A s).comp (Polynomial.X + Polynomial.C ((j * (r - s) : ℕ) : A)) -
      Polynomial.C (((n - 1 - j : ℕ) : A) * lam))

/-- Unfolding identity for `genDegFactPoly`. -/
theorem genDegFactPoly_def (A : Type*) [CommRing A] (lam : A) (r s n : ℕ) :
    genDegFactPoly A lam r s n = ∏ j ∈ Finset.range n,
      ((descPochhammer A s).comp (Polynomial.X + Polynomial.C ((j * (r - s) : ℕ) : A)) -
        Polynomial.C (((n - 1 - j : ℕ) : A) * lam)) := rfl

/-- Base value `genDegFactPoly A lam r s 0 = 1`. -/
@[simp] theorem genDegFactPoly_zero (A : Type*) [CommRing A] (lam : A) (r s : ℕ) :
    genDegFactPoly A lam r s 0 = 1 := by simp [genDegFactPoly_def]

/-- Shift-product recurrence for `genDegFactPoly` in $n$. -/
theorem genDegFactPoly_succ (A : Type*) [CommRing A] (lam : A) (r s n : ℕ) :
    genDegFactPoly A lam r s (n + 1) =
      (genDegFactPoly A lam r s n).comp (Polynomial.X + Polynomial.C ((r - s : ℕ) : A)) *
        (descPochhammer A s - Polynomial.C ((n : A) * lam)) := by
  rw [genDegFactPoly_def, Finset.prod_range_succ']
  simp only [zero_mul, Nat.cast_zero, map_zero, add_zero, Polynomial.comp_X,
    show n + 1 - 1 - 0 = n by omega]
  rw [mul_comm, genDegFactPoly_def, Polynomial.prod_comp]
  rw [mul_comm (descPochhammer A s - Polynomial.C ((n : A) * lam))]
  refine congrArg (· * (descPochhammer A s - Polynomial.C ((n : A) * lam))) ?_
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Polynomial.sub_comp, Polynomial.C_comp, Polynomial.comp_assoc, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.C_comp]
  have harg : (Polynomial.X + Polynomial.C ((r - s : ℕ) : A)) +
      Polynomial.C ((j * (r - s) : ℕ) : A) =
      Polynomial.X + Polynomial.C (((j + 1) * (r - s) : ℕ) : A) := by
    rw [add_assoc, ← map_add, ← Nat.cast_add, add_comm (r - s), Nat.succ_mul]
  rw [harg, show n + 1 - 1 - (j + 1) = n - 1 - j by omega]

/-- Reindexing `genDegFactPoly` over `Finset.Icc 1 n`. -/
theorem genDegFactPoly_eq_prod_Icc (A : Type*) [CommRing A] (lam : A) (r s n : ℕ) :
    genDegFactPoly A lam r s n = ∏ k ∈ Finset.Icc 1 n,
      ((descPochhammer A s).comp (Polynomial.X + Polynomial.C (((k - 1) * (r - s) : ℕ) : A)) -
        Polynomial.C (((n - k : ℕ) : A) * lam)) := by
  rw [genDegFactPoly_def]
  exact Finset.prod_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Finset.mem_range.mp hj)⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
      by rw [Finset.mem_Icc] at hk; omega⟩)
    (fun j _ ↦ by rw [Nat.add_sub_cancel, show n - (j + 1) = n - 1 - j by omega])

/-- Ring homomorphisms preserve `genDegFactPoly`. -/
theorem map_genDegFactPoly {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (lam : A) (r s n : ℕ) :
    (genDegFactPoly A lam r s n).map f = genDegFactPoly B (f lam) r s n := by
  simp [genDegFactPoly_def, Polynomial.map_prod, Polynomial.map_comp, descPochhammer_map]

section GenDegStirling
variable {A : Type*} [CommRing A]

/-- Evaluation formula for `genDegFactPoly` indexed over `Finset.range n`. -/
theorem eval_genDegFactPoly (lam x : A) (r s n : ℕ) :
    (genDegFactPoly A lam r s n).eval x = ∏ j ∈ Finset.range n,
      ((descPochhammer A s).eval (x + ((j * (r - s) : ℕ) : A)) -
        ((n - 1 - j : ℕ) : A) * lam) := by
  simp [genDegFactPoly_def, Polynomial.eval_prod, Polynomial.eval_comp]

/-- Evaluation formula for `genDegFactPoly` indexed over `Finset.Icc 1 n`. -/
theorem eval_genDegFactPoly_eq_prod_Icc (lam x : A) (r s n : ℕ) :
    (genDegFactPoly A lam r s n).eval x = ∏ k ∈ Finset.Icc 1 n,
      ((descPochhammer A s).eval (x + (((k - 1) * (r - s) : ℕ) : A)) -
        ((n - k : ℕ) : A) * lam) := by
  rw [genDegFactPoly_eq_prod_Icc, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp [Polynomial.eval_comp]

private lemma descPochhammer_comp_X_add_C_natDegree_le (s : ℕ) (c : A) :
    ((descPochhammer A s).comp (Polynomial.X + Polynomial.C c)).natDegree ≤ s := by
  refine le_trans Polynomial.natDegree_comp_le ?_
  have h1 : (descPochhammer A s).natDegree ≤ s := by
    rw [← descPochhammer_map (Int.castRingHom A)]
    exact le_trans Polynomial.natDegree_map_le (by simp)
  have h2 : (Polynomial.X + Polynomial.C c : A[X]).natDegree ≤ 1 :=
    Polynomial.natDegree_add_le_of_degree_le Polynomial.natDegree_X_le
      (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1)
  exact le_trans (Nat.mul_le_mul_left _ h2) (by omega)

/-- Upper bound `(genDegFactPoly A lam r s n).natDegree ≤ n * s`. -/
theorem natDegree_genDegFactPoly_le (lam : A) (r s n : ℕ) :
    (genDegFactPoly A lam r s n).natDegree ≤ n * s := by
  rw [genDegFactPoly_def]; refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  have hle : ∀ j ∈ Finset.range n,
      ((descPochhammer A s).comp (Polynomial.X + Polynomial.C ((j * (r - s) : ℕ) : A)) -
        Polynomial.C (((n - 1 - j : ℕ) : A) * lam)).natDegree ≤ s := fun j _ ↦ by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le
      (descPochhammer_comp_X_add_C_natDegree_le (A := A) s _)
      (by rw [Polynomial.natDegree_C]; exact Nat.zero_le s))
  exact le_trans (Finset.sum_le_sum hle) (by simp)

private lemma monic_descPochhammer_comp_X_add_C (s : ℕ) (c : A) :
    ((descPochhammer A s).comp (Polynomial.X + Polynomial.C c)).Monic :=
  (TauCeti.monic_descPochhammer s).comp_X_add_C c

private lemma natDegree_descPochhammer_comp_X_add_C [Nontrivial A] (s : ℕ) (c : A) :
    ((descPochhammer A s).comp (Polynomial.X + Polynomial.C c)).natDegree = s := by
  have hmon : (Polynomial.X + Polynomial.C c : A[X]).Monic := Polynomial.monic_X_add_C c
  have hdeg1 : (Polynomial.X + Polynomial.C c : A[X]).natDegree = 1 :=
    Polynomial.natDegree_X_add_C c
  have hmul : (descPochhammer A s).leadingCoeff *
      (Polynomial.X + Polynomial.C c : A[X]).leadingCoeff ^ (descPochhammer A s).natDegree ≠
      0 := by
    rw [(TauCeti.monic_descPochhammer s).leadingCoeff, hmon.leadingCoeff, one_pow, one_mul]
    exact one_ne_zero
  rw [Polynomial.natDegree_comp_eq_of_mul_ne_zero hmul, TauCeti.descPochhammer_natDegree,
    hdeg1, mul_one]

/-- `genDegFactPoly A lam r s n` is monic whenever $1 \le s$. -/
theorem monic_genDegFactPoly (lam : A) (r : ℕ) {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    (genDegFactPoly A lam r s n).Monic := by
  nontriviality A; rw [genDegFactPoly_def]
  refine Polynomial.monic_prod_of_monic _ _ fun j _ ↦ ?_
  have hm := monic_descPochhammer_comp_X_add_C s ((j * (r - s) : ℕ) : A)
  refine hm.sub_of_left ?_
  rw [Polynomial.degree_eq_natDegree hm.ne_zero, natDegree_descPochhammer_comp_X_add_C]
  exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hs)

/-- Over a nontrivial commutative ring $A$, `(genDegFactPoly A lam r s n).natDegree = n * s`. -/
@[simp] theorem natDegree_genDegFactPoly [Nontrivial A] (lam : A) (r s n : ℕ) :
    (genDegFactPoly A lam r s n).natDegree = n * s := by
  cases s with
  | zero => exact Nat.le_zero.mp (by simpa using natDegree_genDegFactPoly_le lam r 0 n)
  | succ s =>
    have hmon : ∀ j ∈ Finset.range n, ((descPochhammer A (s + 1)).comp
        (Polynomial.X + Polynomial.C ((j * (r - (s + 1)) : ℕ) : A)) -
        Polynomial.C (((n - 1 - j : ℕ) : A) * lam)).Monic := fun j _ ↦ by
      have hm := monic_descPochhammer_comp_X_add_C (s + 1) ((j * (r - (s + 1)) : ℕ) : A)
      refine hm.sub_of_left ?_
      rw [Polynomial.degree_eq_natDegree hm.ne_zero, natDegree_descPochhammer_comp_X_add_C]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (Nat.succ_pos s))
    have hdeg : ∀ j ∈ Finset.range n, ((descPochhammer A (s + 1)).comp
        (Polynomial.X + Polynomial.C ((j * (r - (s + 1)) : ℕ) : A)) -
        Polynomial.C (((n - 1 - j : ℕ) : A) * lam)).natDegree = s + 1 := fun j _ ↦ by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by
        rw [natDegree_descPochhammer_comp_X_add_C, Polynomial.natDegree_C]; exact Nat.succ_pos s),
        natDegree_descPochhammer_comp_X_add_C]
    rw [genDegFactPoly_def, Polynomial.natDegree_prod_of_monic _ _ hmon,
      Finset.sum_congr rfl hdeg, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Uniqueness of falling-Pochhammer basis coordinates over any commutative ring $A$. -/
theorem eq_of_sum_descPochhammer_eq :
    ∀ (N : ℕ) (a b : ℕ → A),
      (∑ j ∈ Finset.range N, Polynomial.C (a j) * descPochhammer A j) =
        (∑ j ∈ Finset.range N, Polynomial.C (b j) * descPochhammer A j) →
      ∀ m < N, a m = b m
  | 0, _, _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | N + 1, a, b, h, m, hm => by
    have hc := congrArg (fun p : A[X] ↦ p.coeff N) h
    simp only [Finset.sum_range_succ, coeff_add, finsetSum_coeff, coeff_C_mul,
      coeff_descPochhammer, Nat.signedStirlingFirst_self, Int.cast_one, mul_one] at hc
    have hlow : ∀ c : ℕ → A, ∑ j ∈ Finset.range N, c j * (Nat.signedStirlingFirst j N : A) = 0 :=
      fun c ↦ Finset.sum_eq_zero fun j hj ↦ by
        rw [Nat.signedStirlingFirst_eq_zero_of_lt (Finset.mem_range.mp hj), Int.cast_zero, mul_zero]
    rw [hlow a, hlow b, zero_add, zero_add] at hc
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, hc] at h
      exact eq_of_sum_descPochhammer_eq N a b (add_right_cancel h) m hlt
    · exact hc

/-- Generalized degenerate $(r, s)$-Stirling numbers of the second kind
$S_\lambda^{(r, s)}(n, k)$. -/
noncomputable def genDegStirlingSecond (lam : A) (r s n k : ℕ) : A :=
  ∑ m ∈ Finset.range (n * s + 1), (genDegFactPoly A lam r s n).coeff m * (m.stirlingSecond k : A)

/-- Unfolding identity for `genDegStirlingSecond`. -/
theorem genDegStirlingSecond_def (lam : A) (r s n k : ℕ) :
    genDegStirlingSecond lam r s n k =
      ∑ m ∈ Finset.range (n * s + 1),
        (genDegFactPoly A lam r s n).coeff m * (m.stirlingSecond k : A) := rfl

/-- Generalized degenerate $(r, s)$-Stirling numbers vanish above $n s$ ($n s < k$). -/
theorem genDegStirlingSecond_eq_zero_of_lt (lam : A) {r s n k : ℕ} (h : n * s < k) :
    genDegStirlingSecond lam r s n k = 0 := by
  rw [genDegStirlingSecond_def]
  exact Finset.sum_eq_zero fun m hm ↦ by
    simp [Nat.stirlingSecond_eq_zero_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hm) h)]

/-- Base value $S_\lambda^{(r, s)}(0, k) = \delta_{k, 0}$. -/
@[simp] theorem genDegStirlingSecond_zero_n (lam : A) (r s k : ℕ) :
    genDegStirlingSecond lam r s 0 k = if k = 0 then 1 else 0 := by
  rw [genDegStirlingSecond_def, zero_mul, Finset.range_one, Finset.sum_singleton,
    genDegFactPoly_zero]
  cases k <;> simp

/-- Top-diagonal value $S_\lambda^{(r, s)}(n, n s) = 1$ whenever $1 \le s$. -/
@[simp] theorem genDegStirlingSecond_top (lam : A) (r : ℕ) {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    genDegStirlingSecond lam r s n (n * s) = 1 := by
  nontriviality A; rw [genDegStirlingSecond_def, Finset.sum_range_succ]
  have hlow : ∑ m ∈ Finset.range (n * s),
      (genDegFactPoly A lam r s n).coeff m * (m.stirlingSecond (n * s) : A) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      simp [Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_range.mp hm)]
  have hlead : (genDegFactPoly A lam r s n).coeff (n * s) = 1 := by
    rw [← natDegree_genDegFactPoly (A := A) lam r s n]
    exact (monic_genDegFactPoly lam r hs n).leadingCoeff
  simp [hlow, hlead, Nat.stirlingSecond_self]

/-- Ring homomorphisms preserve `genDegStirlingSecond`. -/
theorem map_genDegStirlingSecond {B : Type*} [CommRing B] (f : A →+* B)
    (lam : A) (r s n k : ℕ) :
    f (genDegStirlingSecond lam r s n k) = genDegStirlingSecond (f lam) r s n k := by
  simp [genDegStirlingSecond_def, ← map_genDegFactPoly]

private lemma poly_eq_sum_descPochhammer (P : A[X]) (N : ℕ) (hN : P.natDegree ≤ N) :
    P = ∑ k ∈ Finset.range (N + 1), Polynomial.C
      (∑ m ∈ Finset.range (N + 1), P.coeff m * (m.stirlingSecond k : A)) * descPochhammer A k := by
  calc P = ∑ m ∈ Finset.range (N + 1), Polynomial.C (P.coeff m) * (X : A[X]) ^ m := by
        simpa [Polynomial.C_mul_X_pow_eq_monomial] using
          Polynomial.as_sum_range' P (N + 1) (Nat.lt_succ_of_le hN)
    _ = ∑ m ∈ Finset.range (N + 1), Polynomial.C (P.coeff m) *
          ∑ k ∈ Finset.range (N + 1), (m.stirlingSecond k : A) • descPochhammer A k := by
        refine Finset.sum_congr rfl fun m hm ↦ congrArg (C _ * ·) ?_
        rw [X_pow_eq_sum_stirlingSecond_descPochhammer A m]
        exact Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hm; omega))
          fun k _ hk ↦ by
            have hmk : m < k := by simp only [Finset.mem_range, not_lt] at hk; omega
            simp [Nat.stirlingSecond_eq_zero_of_lt hmk]
    _ = ∑ m ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          Polynomial.C (P.coeff m * (m.stirlingSecond k : A)) * descPochhammer A k := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [smul_eq_C_mul, ← mul_assoc, ← map_mul]
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [map_sum, Finset.sum_mul]

/-- Polynomial falling-Pochhammer expansion of `genDegFactPoly A lam r s n`. -/
theorem genDegFactPoly_eq_sum_genDegStirlingSecond (lam : A) (r s n : ℕ) :
    genDegFactPoly A lam r s n = ∑ k ∈ Finset.range (n * s + 1),
      Polynomial.C (genDegStirlingSecond lam r s n k) * descPochhammer A k :=
  poly_eq_sum_descPochhammer (genDegFactPoly A lam r s n) (n * s)
    (natDegree_genDegFactPoly_le lam r s n)

/-- Evaluation falling-Pochhammer expansion of `genDegFactPoly`. -/
theorem eval_genDegFactPoly_eq_sum_genDegStirlingSecond (lam x : A) (r s n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, ((descPochhammer A s).eval (x + (((k - 1) * (r - s) : ℕ) : A)) -
        ((n - k : ℕ) : A) * lam) =
      ∑ k ∈ Finset.range (n * s + 1),
        genDegStirlingSecond lam r s n k * (descPochhammer A k).eval x := by
  rw [← eval_genDegFactPoly_eq_prod_Icc, genDegFactPoly_eq_sum_genDegStirlingSecond]
  simp [Polynomial.eval_finsetSum]

/-- Uniqueness of coordinates in the falling-Pochhammer basis for `genDegFactPoly`. -/
theorem eq_genDegStirlingSecond_of_sum_descPochhammer (lam : A) (r s n : ℕ) (c : ℕ → A)
    (hc : genDegFactPoly A lam r s n =
      ∑ k ∈ Finset.range (n * s + 1), Polynomial.C (c k) * descPochhammer A k)
    {k : ℕ} (hk : k ≤ n * s) : c k = genDegStirlingSecond lam r s n k :=
  eq_of_sum_descPochhammer_eq (n * s + 1) c (genDegStirlingSecond lam r s n)
    (hc.symm.trans (genDegFactPoly_eq_sum_genDegStirlingSecond lam r s n)) k
    (Nat.lt_succ_of_le hk)

end GenDegStirling

/-! ### Non-degenerate (r, s)-Stirling numbers and the classical limit -/

section GenStirling

/-- Generalized (non-degenerate) $(r, s)$-Stirling numbers of the second kind $S_{r, s}(n, k)$. -/
def genStirlingSecond (r s : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => ∑ j ∈ Finset.range (n * s + 1), ∑ i ∈ Finset.range (s + 1),
      if j + i = k then
        genStirlingSecond r s n j * s.choose i * (j + n * (r - s)).descFactorial (s - i)
      else 0

/-- Pattern-matching characterization of `genStirlingSecond`. -/
theorem genStirlingSecond_def (r s n k : ℕ) :
    genStirlingSecond r s n k = match n with
      | 0 => if k = 0 then 1 else 0
      | m + 1 => ∑ j ∈ Finset.range (m * s + 1), ∑ i ∈ Finset.range (s + 1),
          if j + i = k then
            genStirlingSecond r s m j * s.choose i * (j + m * (r - s)).descFactorial (s - i)
          else 0 := by cases n <;> rfl

/-- Vanishing above the top degree: $S_{r, s}(n, k) = 0$ for $n s < k$. -/
theorem genStirlingSecond_eq_zero_of_lt_top {r s n k : ℕ} (h : n * s < k) :
    genStirlingSecond r s n k = 0 := by
  cases n with
  | zero => simp [genStirlingSecond_def, show k ≠ 0 by omega]
  | succ m =>
    rw [genStirlingSecond_def]
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun i hi ↦ ?_
    have hj' : j ≤ m * s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hi' : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hms : (m + 1) * s = m * s + s := Nat.succ_mul m s
    simp [show j + i ≠ k by omega]

/-- Vanishing below $s$: $S_{r, s}(n, k) = 0$ whenever $1 \le n$ and $k < s$. -/
theorem genStirlingSecond_eq_zero_of_lt_s {r s n k : ℕ} (hn : 1 ≤ n) (hk : k < s) :
    genStirlingSecond r s n k = 0 := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    rw [genStirlingSecond_def]
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with hji
    · cases m with
      | zero =>
        rw [zero_mul, Finset.range_one, Finset.mem_singleton] at hj; subst hj
        rw [zero_add] at hji; subst hji
        simp [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 0 < s - i)]
      | succ m' => rw [ih (Nat.succ_pos m') (by omega : j < s), zero_mul, zero_mul]
    · rfl

private lemma descPochhammer_mul_comp_sub {A : Type*} [CommRing A] (j i : ℕ) :
    descPochhammer A j * (descPochhammer A i).comp (Polynomial.X - Polynomial.C (j : A)) =
      descPochhammer A (j + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [descPochhammer_succ_right, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.natCast_comp, ← mul_assoc, ih, show j + (i + 1) = (j + i) + 1 by omega,
      descPochhammer_succ_right]
    congr 1; simp only [Nat.cast_add, C_eq_natCast]; ring

private lemma descPochhammer_comp_add_C {A : Type*} [CommRing A] (s : ℕ) (y : A) :
    (descPochhammer A s).comp (Polynomial.X + Polynomial.C y) = ∑ i ∈ Finset.range (s + 1),
      Polynomial.C ((s.choose i : A) * (descPochhammer A (s - i)).eval y) *
        descPochhammer A i := by
  have hadd := degenerateDescFactorial_add (A := A[X]) (1 : A[X]) Polynomial.X (Polynomial.C y) s
  rw [show degenerateDescFactorial (1 : A[X]) (Polynomial.X + Polynomial.C y) s =
      (descPochhammer A s).comp (Polynomial.X + Polynomial.C y) by
    rw [degenerateDescFactorial_one_left, ← descPochhammer_map (Polynomial.C (R := A)),
      Polynomial.eval_map]; rfl] at hadd
  rw [hadd]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : degenerateDescFactorial (1 : A[X]) Polynomial.X i = descPochhammer A i := by
    rw [degenerateDescFactorial_one_left, ← descPochhammer_map (Polynomial.C (R := A)),
      Polynomial.eval_map]; simp
  have hy : degenerateDescFactorial (1 : A[X]) (Polynomial.C y) (s - i) =
      Polynomial.C ((descPochhammer A (s - i)).eval y) := by
    rw [degenerateDescFactorial_one_left, ← descPochhammer_map (Polynomial.C (R := A)),
      Polynomial.eval_map, ← Polynomial.eval_map (p := descPochhammer A (s - i)),
      ← Polynomial.eval₂_at_apply]
    simp [Polynomial.eval₂_eq_eval_map]
  rw [hi, hy, ← C_eq_natCast, mul_assoc, mul_comm (descPochhammer A i), ← mul_assoc, ← map_mul]

private lemma descPochhammer_mul_descPochhammer_comp_add {A : Type*} [CommRing A] (j s m : ℕ) :
    descPochhammer A j * (descPochhammer A s).comp (Polynomial.X + Polynomial.C (m : A)) =
      ∑ i ∈ Finset.range (s + 1),
        Polynomial.C ((s.choose i * (j + m).descFactorial (s - i) : ℕ) : A) *
          descPochhammer A (j + i) := by
  have hcomp := congrArg (fun p : A[X] ↦ p.comp (Polynomial.X - Polynomial.C (j : A)))
    (descPochhammer_comp_add_C s ((j + m : ℕ) : A))
  have harg : (Polynomial.X + Polynomial.C ((j + m : ℕ) : A)).comp
      (Polynomial.X - Polynomial.C (j : A)) = Polynomial.X + Polynomial.C (m : A) := by
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, Nat.cast_add, map_add]
    abel
  rw [Polynomial.comp_assoc, harg, Polynomial.sum_comp] at hcomp
  rw [hcomp, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, ← mul_assoc,
    mul_comm (descPochhammer A j) (Polynomial.C _), mul_assoc (Polynomial.C _),
    descPochhammer_mul_comp_sub, descPochhammer_eval_eq_descFactorial, Nat.cast_mul]

/-- Cast compatibility: `(genStirlingSecond r s n k : A) = genDegStirlingSecond 0 r s n k`. -/
@[simp] theorem cast_genStirlingSecond {A : Type*} [CommRing A] (r s n k : ℕ) :
    (genStirlingSecond r s n k : A) = genDegStirlingSecond (0 : A) r s n k := by
  have hpoly : ∀ n : ℕ, genDegFactPoly A 0 r s n = ∑ k ∈ Finset.range (n * s + 1),
      Polynomial.C (genStirlingSecond r s n k : A) * descPochhammer A k := by
    intro n; induction n with
    | zero => simp [genStirlingSecond_def]
    | succ n ih =>
      have hfac : genDegFactPoly A 0 r s (n + 1) = genDegFactPoly A 0 r s n *
          (descPochhammer A s).comp (Polynomial.X + Polynomial.C ((n * (r - s) : ℕ) : A)) := by
        rw [genDegFactPoly_def, Finset.prod_range_succ]; simp [genDegFactPoly_def]
      rw [hfac, ih, Finset.sum_mul]
      simp_rw [mul_assoc, descPochhammer_mul_descPochhammer_comp_add, Finset.mul_sum, ← mul_assoc]
      simp_rw [← map_mul, ← Nat.cast_mul, ← Nat.mul_assoc]
      have hite : ∀ j ∈ Finset.range (n * s + 1), ∀ i ∈ Finset.range (s + 1),
          Polynomial.C (((genStirlingSecond r s n j * s.choose i *
              (j + n * (r - s)).descFactorial (s - i) : ℕ) : A)) *
            descPochhammer A (j + i) = ∑ k ∈ Finset.range ((n + 1) * s + 1), if k = j + i then
            Polynomial.C (((genStirlingSecond r s n j * s.choose i *
                (j + n * (r - s)).descFactorial (s - i) : ℕ) : A)) *
              descPochhammer A k else 0 := fun j hj i hi ↦ by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp [Finset.sum_ite_eq', show j + i < (n + 1) * s + 1 by rw [Nat.succ_mul]; omega]
      calc _ = ∑ j ∈ Finset.range (n * s + 1), ∑ i ∈ Finset.range (s + 1),
              ∑ k ∈ Finset.range ((n + 1) * s + 1), if k = j + i then Polynomial.C
                (((genStirlingSecond r s n j * s.choose i *
                    (j + n * (r - s)).descFactorial (s - i) : ℕ) : A)) *
                  descPochhammer A k else 0 :=
            Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦ hite j hj i hi
        _ = ∑ k ∈ Finset.range ((n + 1) * s + 1), ∑ j ∈ Finset.range (n * s + 1),
              ∑ i ∈ Finset.range (s + 1), if j + i = k then Polynomial.C
                (((genStirlingSecond r s n j * s.choose i *
                    (j + n * (r - s)).descFactorial (s - i) : ℕ) : A)) *
                  descPochhammer A k else 0 := by
            simp_rw [Finset.sum_comm (s := Finset.range (s + 1))]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by simp [eq_comm]
        _ = _ := Finset.sum_congr rfl fun k _ ↦ by
            rw [genStirlingSecond_def, Nat.cast_sum, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Nat.cast_sum, map_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by
              split_ifs <;> simp
  by_cases hk : k ≤ n * s
  · exact eq_genDegStirlingSecond_of_sum_descPochhammer (0 : A) r s n
      (fun j ↦ (genStirlingSecond r s n j : A)) (hpoly n) hk
  · rw [genStirlingSecond_eq_zero_of_lt_top (by omega),
      genDegStirlingSecond_eq_zero_of_lt _ (by omega), Nat.cast_zero]

/-- Specialization $S_{1, 1}(n, k) = S_2(n, k)$ to ordinary Stirling numbers of the second kind. -/
theorem genStirlingSecond_one_one (n k : ℕ) :
    genStirlingSecond 1 1 n k = n.stirlingSecond k := by
  by_cases hk : k ≤ n
  · have hpoly : genDegFactPoly ℤ 0 1 1 n = ∑ j ∈ Finset.range (n + 1),
        Polynomial.C (n.stirlingSecond j : ℤ) * descPochhammer ℤ j := by
      have h1 : genDegFactPoly ℤ 0 1 1 n = (X : ℤ[X]) ^ n := by
        rw [genDegFactPoly_def]
        calc ∏ j ∈ Finset.range n,
              ((descPochhammer ℤ 1).comp (X + C ↑(j * (1 - 1))) - C (↑(n - 1 - j) * 0))
            = ∏ _j ∈ Finset.range n, (X : ℤ[X]) :=
              Finset.prod_congr rfl fun _ _ ↦ by simp
          _ = (X : ℤ[X]) ^ n := by simp
      rw [h1, X_pow_eq_sum_stirlingSecond_descPochhammer ℤ n]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_C_mul]
    have heq := eq_genDegStirlingSecond_of_sum_descPochhammer (0 : ℤ) 1 1 n
      (fun j ↦ (n.stirlingSecond j : ℤ)) (by simpa using hpoly) (by simpa using hk)
    rw [← cast_genStirlingSecond] at heq; exact Int.ofNat.inj heq.symm
  · rw [genStirlingSecond_eq_zero_of_lt_top (by simpa using by omega : n * 1 < k),
      Nat.stirlingSecond_eq_zero_of_lt (by omega)]

private lemma continuous_sum_range {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_coeff_prod_sub_C_mul (f : ℕ → ℝ[X]) (g : ℕ → ℝ) (n m : ℕ) :
    Continuous
      (fun lam : ℝ ↦ (∏ j ∈ Finset.range n, (f j - Polynomial.C (g j * lam))).coeff m) := by
  induction n generalizing m with
  | zero => simp [continuous_const]
  | succ n ih =>
    simp_rw [Finset.prod_range_succ, Polynomial.coeff_mul]
    refine continuous_sum_range _ _ fun ij _ ↦ (ih ij.1).mul ?_
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C]; split_ifs <;> fun_prop

/-- Continuity of `genDegStirlingSecond` in the parameter $\lambda \in \mathbb{R}$. -/
theorem continuous_genDegStirlingSecond (r s n k : ℕ) :
    Continuous (fun lam : ℝ ↦ genDegStirlingSecond lam r s n k) := by
  simp_rw [genDegStirlingSecond_def]
  refine continuous_sum_range _ _ fun m _ ↦ Continuous.mul ?_ continuous_const
  simpa only [genDegFactPoly_def] using continuous_coeff_prod_sub_C_mul
    (fun j ↦ (descPochhammer ℝ s).comp (Polynomial.X + Polynomial.C ((j * (r - s) : ℕ) : ℝ)))
    (fun j ↦ ((n - 1 - j : ℕ) : ℝ)) n m

/-- Classical limit $\lim_{\lambda \to 0} S_\lambda^{(r, s)}(n, k) = S_{r, s}(n, k)$. -/
theorem tendsto_genDegStirlingSecond_zero (r s n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ genDegStirlingSecond lam r s n k) (𝓝 0)
      (𝓝 (genStirlingSecond r s n k : ℝ)) := by
  simpa only [cast_genStirlingSecond] using (continuous_genDegStirlingSecond r s n k).tendsto 0

end GenStirling

/-! ### Weyl-pair normal ordering, differential operators, and worked example -/

section NormalOrdering

private lemma isWeylPair_aeval_mul_x_pow {A B : Type*} [CommRing A] [Ring B] [Algebra A B]
    {x d : B} (h : IsWeylPair (fun _ : Unit ↦ x) (fun _ : Unit ↦ d)) (P : A[X]) (m : ℕ) :
    Polynomial.aeval (x * d) P * x ^ m =
      x ^ m * Polynomial.aeval (x * d) (P.comp (Polynomial.X + Polynomial.C (m : A))) := by
  induction P using Polynomial.induction_on with
  | C a => simp only [Polynomial.aeval_C, Polynomial.C_comp]; exact Algebra.commutes a (x ^ m)
  | add P Q hP hQ => simp only [map_add, Polynomial.add_comp, add_mul, mul_add, hP, hQ]
  | monomial n a _ =>
    have hX : Polynomial.aeval (x * d) (Polynomial.X : A[X]) * x ^ m = x ^ m *
        Polynomial.aeval (x * d)
          ((Polynomial.X : A[X]).comp (Polynomial.X + Polynomial.C (m : A))) := by
      simpa using h.euler_mul_x_pow () m
    have hpow : ∀ k : ℕ, Polynomial.aeval (x * d) ((Polynomial.X : A[X]) ^ k) * x ^ m = x ^ m *
        Polynomial.aeval (x * d)
          (((Polynomial.X : A[X]) ^ k).comp (Polynomial.X + Polynomial.C (m : A))) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ, map_mul, mul_assoc, hX, ← mul_assoc, ihk, mul_assoc,
          Polynomial.mul_comp, map_mul]
    rw [map_mul, mul_assoc, hpow, ← mul_assoc]
    simp only [Polynomial.aeval_C, Algebra.commutes a (x ^ m)]
    rw [mul_assoc]
    congr 1
    rw [Polynomial.mul_comp, Polynomial.C_comp, map_mul, Polynomial.aeval_C]

private lemma isWeylPair_aeval_descPochhammer {A B : Type*} [CommRing A] [Ring B] [Algebra A B]
    {x d : B} (h : IsWeylPair (fun _ : Unit ↦ x) (fun _ : Unit ↦ d)) (k : ℕ) :
    Polynomial.aeval (x * d) (descPochhammer A k) = x ^ k * d ^ k := by
  have hprod : Polynomial.aeval (x * d) (descPochhammer A k) =
      (Finset.range k).noncommProd (fun ν : ℕ ↦ x * d - (ν : B))
        (IsWeylPair.euler_sub_natCast_pairwise_commute
          (fun _ : Unit ↦ x) (fun _ : Unit ↦ d) () (Finset.range k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, map_mul, map_sub, Polynomial.aeval_X, map_natCast, ih,
        ← Finset.noncommProd_insert_of_notMem' _ _ _ _ Finset.notMem_range_self]
      · exact Finset.noncommProd_congr Finset.range_add_one.symm (fun _ _ ↦ rfl) _
      · exact IsWeylPair.euler_sub_natCast_pairwise_commute
          (fun _ : Unit ↦ x) (fun _ : Unit ↦ d) () (insert k (Finset.range k))
  rw [hprod, h.x_pow_mul_d_pow_eq_prod_euler () k]

/-- Factor rewriting in single-mode Weyl pairs for $s \le r$. -/
theorem isWeylPair_listProd_factor_eq {A B : Type*} [CommRing A] [Ring B] [Algebra A B]
    (x d : B) (lam : A) {r s : ℕ} (hsr : s ≤ r) (n : ℕ) :
    ((List.range n).map fun k : ℕ ↦
        x ^ (r - s) * (x ^ s * d ^ s - algebraMap A B ((k : A) * lam))).prod =
      ((List.range n).map fun k : ℕ ↦
        x ^ r * d ^ s - algebraMap A B ((k : A) * lam) * x ^ (r - s)).prod := by
  congr 1; refine List.map_congr_left fun k _ ↦ ?_
  rw [mul_sub, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hsr,
    Algebra.commutes ((k : A) * lam) (x ^ (r - s))]

/-- Degenerate boson normal ordering for any single-mode Weyl pair $(x, d)$ with $s \le r$. -/
theorem isWeylPair_listProd_genDegNormalOrder {A B : Type*} [CommRing A] [Ring B] [Algebra A B]
    {x d : B} (h : IsWeylPair (fun _ : Unit ↦ x) (fun _ : Unit ↦ d))
    (lam : A) {r s : ℕ} (hsr : s ≤ r) (n : ℕ) :
    (((List.range n).map fun k : ℕ ↦
        x ^ (r - s) * (x ^ s * d ^ s - algebraMap A B ((k : A) * lam))).prod =
      ((List.range n).map fun k : ℕ ↦
        x ^ r * d ^ s - algebraMap A B ((k : A) * lam) * x ^ (r - s)).prod) ∧
    (((List.range n).map fun k : ℕ ↦
        x ^ r * d ^ s - algebraMap A B ((k : A) * lam) * x ^ (r - s)).prod =
      x ^ (n * (r - s)) * ∑ k ∈ Finset.range (n * s + 1),
        algebraMap A B (genDegStirlingSecond lam r s n k) * (x ^ k * d ^ k)) := by
  refine ⟨isWeylPair_listProd_factor_eq x d lam hsr n, ?_⟩
  rw [← isWeylPair_listProd_factor_eq x d lam hsr n]
  have haeval : ((List.range n).map fun k : ℕ ↦
      x ^ (r - s) * (x ^ s * d ^ s - algebraMap A B ((k : A) * lam))).prod =
      x ^ (n * (r - s)) * Polynomial.aeval (x * d) (genDegFactPoly A lam r s n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, ih, genDegFactPoly_succ, map_mul, mul_assoc,
        ← mul_assoc (Polynomial.aeval (x * d) (genDegFactPoly A lam r s n)),
        isWeylPair_aeval_mul_x_pow h (genDegFactPoly A lam r s n) (r - s)]
      have hpow : x ^ (n * (r - s)) *
          (x ^ (r - s) *
            Polynomial.aeval (x * d) ((genDegFactPoly A lam r s n).comp
              (Polynomial.X + Polynomial.C ((r - s : ℕ) : A)))) =
          x ^ ((n + 1) * (r - s)) *
            Polynomial.aeval (x * d) ((genDegFactPoly A lam r s n).comp
              (Polynomial.X + Polynomial.C ((r - s : ℕ) : A))) := by
        rw [← mul_assoc, ← pow_add, ← Nat.succ_mul]
      have hfac : x ^ s * d ^ s - algebraMap A B (n : A) * algebraMap A B lam =
          Polynomial.aeval (x * d) (descPochhammer A s - Polynomial.C ((n : A) * lam)) := by
        rw [← map_mul, map_sub, Polynomial.aeval_C, isWeylPair_aeval_descPochhammer h s]
      rw [← mul_assoc (x ^ (n * (r - s))), hpow, mul_assoc (x ^ ((n + 1) * (r - s))),
        hfac, ← map_mul]
  rw [haeval, genDegFactPoly_eq_sum_genDegStirlingSecond, map_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, isWeylPair_aeval_descPochhammer h k]

/-- Classical $(r, s)$-normal ordering in any single-mode Weyl pair $(x, d)$ for $1 \le n$ and
$s \le r$. -/
theorem isWeylPair_pow_normalOrder {B : Type*} [Ring B]
    {x d : B} (h : IsWeylPair (fun _ : Unit ↦ x) (fun _ : Unit ↦ d))
    {r s n : ℕ} (hn : 1 ≤ n) (hsr : s ≤ r) :
    (x ^ r * d ^ s) ^ n = x ^ (n * (r - s)) * ∑ k ∈ Finset.Icc s (n * s),
        (genStirlingSecond r s n k : B) * (x ^ k * d ^ k) := by
  have h2 := (isWeylPair_listProd_genDegNormalOrder (A := ℤ) h 0 hsr n).2
  have hmap : ((List.range n).map fun k : ℕ ↦
      x ^ r * d ^ s - algebraMap ℤ B ((k : ℤ) * 0) * x ^ (r - s)) =
      List.replicate n (x ^ r * d ^ s) := List.ext_get (by simp) fun i _ _ ↦ by simp
  rw [hmap, List.prod_replicate] at h2
  rw [h2]; congr 1
  have hle : s ≤ n * s := Nat.le_mul_of_pos_left s hn
  have hsub : ∑ k ∈ Finset.Icc s (n * s),
        algebraMap ℤ B (genDegStirlingSecond 0 r s n k) * (x ^ k * d ^ k) =
      ∑ k ∈ Finset.range (n * s + 1),
        algebraMap ℤ B (genDegStirlingSecond 0 r s n k) * (x ^ k * d ^ k) := by
    refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (by
      rw [Finset.mem_Icc] at hk; exact Nat.lt_succ_of_le hk.2)) fun k hk1 hk2 ↦ ?_
    rw [Finset.mem_range] at hk1; rw [Finset.mem_Icc, not_and_or, not_le] at hk2
    have hks : k < s := hk2.elim id (fun hgt ↦ absurd (Nat.lt_succ_iff.mp hk1) hgt)
    rw [← cast_genStirlingSecond (A := ℤ), genStirlingSecond_eq_zero_of_lt_s hn hks]; simp
  rw [← hsub]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : (genDegStirlingSecond (0 : ℤ) r s n k : ℤ) = (genStirlingSecond r s n k : ℤ) :=
    (cast_genStirlingSecond (A := ℤ) r s n k).symm
  rw [hc, map_natCast]

/-- Multiplication by `Polynomial.X` as an $A$-linear endomorphism of $A[X]$. -/
noncomputable def polyMulX (A : Type*) [CommRing A] : Module.End A A[X] :=
  LinearMap.mulLeft A Polynomial.X

/-- Unfolding identity for `polyMulX`. -/
theorem polyMulX_def (A : Type*) [CommRing A] : polyMulX A = LinearMap.mulLeft A Polynomial.X := rfl

/-- Application formula `polyMulX A p = X * p`. -/
@[simp] theorem polyMulX_apply (A : Type*) [CommRing A] (p : A[X]) :
    polyMulX A p = Polynomial.X * p := rfl

/-- Power application formula `(polyMulX A ^ k) p = X ^ k * p`. -/
@[simp] theorem polyMulX_pow_apply (A : Type*) [CommRing A] (k : ℕ) (p : A[X]) :
    (polyMulX A ^ k) p = Polynomial.X ^ k * p := by
  induction k generalizing p with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, polyMulX_apply, ih, pow_succ', mul_assoc]

/-- Formal differentiation as an $A$-linear endomorphism of $A[X]$. -/
noncomputable def polyDeriv (A : Type*) [CommRing A] : Module.End A A[X] := Polynomial.derivative

/-- Unfolding identity for `polyDeriv`. -/
theorem polyDeriv_def (A : Type*) [CommRing A] : polyDeriv A = Polynomial.derivative := rfl

/-- Application formula `polyDeriv A p = Polynomial.derivative p`. -/
@[simp] theorem polyDeriv_apply (A : Type*) [CommRing A] (p : A[X]) :
    polyDeriv A p = Polynomial.derivative p := rfl

/-- Power application formula `(polyDeriv A ^ k) p = Polynomial.derivative^[k] p`. -/
theorem polyDeriv_pow_apply (A : Type*) [CommRing A] (k : ℕ) (p : A[X]) :
    (polyDeriv A ^ k) p = Polynomial.derivative^[k] p := by rw [pow_apply_eq_iterate]; rfl

/-- `(polyDeriv A ^ k) (X ^ p) = (p.descFactorial k : A) • X ^ (p - k)` in $A[X]$. -/
theorem polyDeriv_pow_X_pow (A : Type*) [CommRing A] (k p : ℕ) :
    (polyDeriv A ^ k) ((Polynomial.X : A[X]) ^ p) =
      (p.descFactorial k : A) • (Polynomial.X : A[X]) ^ (p - k) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.map_smul, polyDeriv_apply,
      Polynomial.derivative_X_pow]
    rcases lt_trichotomy p k with hlt | rfl | hgt
    · have h1 : p.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      have h2 : p.descFactorial (k + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_lt hlt)
      rw [h1, h2]; simp
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_self p)]; simp
    · have hle : p - k = (p - k - 1) + 1 := by omega
      rw [hle, Nat.cast_add, Nat.cast_one]
      simp only [smul_eq_C_mul]
      have hdf : p.descFactorial (k + 1) = p.descFactorial k * (p - k) := by
        rw [Nat.descFactorial_succ, mul_comm]
      rw [hdf, hle]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one]
      have hexp : p - k - 1 + 1 - 1 = p - (k + 1) := by omega
      rw [add_tsub_cancel_right, hexp]; ring

/-- `polyMulX A` and `polyDeriv A` form a single-mode Weyl pair in `Module.End A A[X]`. -/
theorem isWeylPair_polyMulX_polyDeriv (A : Type*) [CommRing A] :
    IsWeylPair (fun _ : Unit ↦ polyMulX A) (fun _ : Unit ↦ polyDeriv A) := by
  refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ h ↦ absurd rfl h, fun _ ↦ ?_⟩
  exact LinearMap.ext fun p ↦ by simp [mul_apply_eq_comp, add_comm]

/-- Polynomial differential-operator normal ordering in `Module.End A A[X]` for $s \le r$. -/
theorem poly_normal_ordering_genDegStirlingSecond (A : Type*) [CommRing A]
    (lam : A) {r s : ℕ} (hsr : s ≤ r) (n : ℕ) :
    ((List.range n).map fun k : ℕ ↦
        polyMulX A ^ r * polyDeriv A ^ s - ((k : A) * lam) • polyMulX A ^ (r - s)).prod =
      polyMulX A ^ (n * (r - s)) * ∑ k ∈ Finset.range (n * s + 1),
        (genDegStirlingSecond lam r s n k) • (polyMulX A ^ k * polyDeriv A ^ k) := by
  simpa only [Algebra.smul_def] using
    (isWeylPair_listProd_genDegNormalOrder (isWeylPair_polyMulX_polyDeriv A) lam hsr n).2

/-- Identification $S_\lambda^{(1, 1)}(n, k) = S_{2, \lambda}(n, k)$ for all $n, k \in \mathbb{N}$.
-/
theorem genDegStirlingSecond_one_one_eq {A : Type*} [CommRing A] (lam : A) (n k : ℕ) :
    genDegStirlingSecond lam 1 1 n k = degenerateStirlingSecond lam n k := by
  have hsum : genDegFactPoly A lam 1 1 n = degenerateDescPochhammer A lam n := by
    rw [genDegFactPoly_def, degenerateDescPochhammer_def]
    have href : (∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C ((j : A) * lam))) =
        ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (((n - 1 - j : ℕ) : A) * lam)) :=
      (Finset.prod_range_reflect (fun j ↦ Polynomial.X - Polynomial.C ((j : A) * lam)) n).symm
    rw [href]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [descPochhammer_one]
  rw [genDegFactPoly_eq_sum_genDegStirlingSecond,
    degenerateDescPochhammer_eq_sum_degenerateStirlingSecond] at hsum
  have hsum' : ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (genDegStirlingSecond lam 1 1 n k) * descPochhammer A k =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (degenerateStirlingSecond lam n k) * descPochhammer A k := by
    simpa only [mul_one, smul_eq_C_mul] using hsum
  by_cases hk : k ≤ n
  · exact eq_of_sum_descPochhammer_eq (n + 1) _ _ hsum' k (Nat.lt_succ_of_le hk)
  · rw [genDegStirlingSecond_eq_zero_of_lt lam (by simpa using by omega : n * 1 < k),
      degenerateStirlingSecond_eq_zero_of_lt lam (by omega)]

/-- Submodule of smooth functions $C^\infty(\mathbb{R}, \mathbb{R})$. -/
noncomputable def smoothSubmodule : Submodule ℝ (ℝ → ℝ) where
  carrier := {f : ℝ → ℝ | ContDiff ℝ (⊤ : ℕ∞) f}
  zero_mem' := by change ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ ↦ (0 : ℝ)); exact contDiff_const
  add_mem' {f g} hf hg := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ f y + g y)
    exact (hf : ContDiff ℝ (⊤ : ℕ∞) f).add (hg : ContDiff ℝ (⊤ : ℕ∞) g)
  smul_mem' c {f} hf := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ c • f y)
    exact (hf : ContDiff ℝ (⊤ : ℕ∞) f).const_smul c

/-- Membership characterization for `smoothSubmodule`. -/
@[simp] theorem mem_smoothSubmodule_iff {f : ℝ → ℝ} :
    f ∈ smoothSubmodule ↔ ContDiff ℝ (⊤ : ℕ∞) f := Iff.rfl

/-- Multiplication by $x$ as an $\mathbb{R}$-linear endomorphism of `smoothSubmodule`. -/
noncomputable def smoothMulX : Module.End ℝ smoothSubmodule where
  toFun f := ⟨fun x ↦ x * f.1 x, mem_smoothSubmodule_iff.mpr (contDiff_id.mul
    (mem_smoothSubmodule_iff.mp f.2))⟩
  map_add' _ _ := Subtype.ext (funext fun x ↦ by simp [mul_add])
  map_smul' _ _ := Subtype.ext (funext fun x ↦ by simp; ring)

/-- Application formula for `smoothMulX`. -/
@[simp] theorem coe_smoothMulX_apply (f : smoothSubmodule) (x : ℝ) :
    (smoothMulX f).1 x = x * f.1 x := rfl

/-- Power application formula `(smoothMulX ^ k) f x = x ^ k * f x`. -/
@[simp] theorem coe_smoothMulX_pow_apply (k : ℕ) (f : smoothSubmodule) (x : ℝ) :
    ((smoothMulX ^ k) f).1 x = x ^ k * f.1 x := by
  induction k generalizing f with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, coe_smoothMulX_apply, ih, pow_succ']; ring

/-- Differentiation as an $\mathbb{R}$-linear endomorphism of `smoothSubmodule`. -/
noncomputable def smoothDeriv : Module.End ℝ smoothSubmodule where
  toFun f := ⟨deriv f.1, mem_smoothSubmodule_iff.mpr
    (by
      have h : ContDiff ℝ (⊤ : ℕ∞) f.1 := mem_smoothSubmodule_iff.mp f.2
      exact (contDiff_infty_iff_deriv.mp h).2)⟩
  map_add' f g := Subtype.ext (funext fun x ↦
    deriv_add ((mem_smoothSubmodule_iff.mp f.2).differentiable (by simp) x)
      ((mem_smoothSubmodule_iff.mp g.2).differentiable (by simp) x))
  map_smul' c f := Subtype.ext (funext fun x ↦ by
    have hsm : ((c • f : smoothSubmodule) : ℝ → ℝ) = fun y ↦ c * f.1 y := rfl
    change deriv (c • f : smoothSubmodule).1 x = c * deriv f.1 x
    rw [hsm]
    exact deriv_const_mul c ((mem_smoothSubmodule_iff.mp f.2).differentiable (by simp) x))

/-- Application formula for `smoothDeriv`. -/
@[simp] theorem coe_smoothDeriv_apply (f : smoothSubmodule) (x : ℝ) :
    (smoothDeriv f).1 x = deriv f.1 x := rfl

/-- Power application formula `(smoothDeriv ^ k) f x = iteratedDeriv k f x`. -/
@[simp] theorem coe_smoothDeriv_pow_apply (k : ℕ) (f : smoothSubmodule) (x : ℝ) :
    ((smoothDeriv ^ k) f).1 x = iteratedDeriv k f.1 x := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih (smoothDeriv f)]
    exact congrFun (iteratedDeriv_succ' (f := f.1) (n := k)).symm x

/-- `smoothMulX` and `smoothDeriv` form a single-mode Weyl pair on `smoothSubmodule`. -/
theorem isWeylPair_smoothMulX_smoothDeriv :
    IsWeylPair (fun _ : Unit ↦ smoothMulX) (fun _ : Unit ↦ smoothDeriv) := by
  refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ h ↦ absurd rfl h, fun _ ↦ ?_⟩
  refine LinearMap.ext fun f ↦ Subtype.ext (funext fun x ↦ ?_)
  simp only [mul_apply_eq_comp, coe_smoothDeriv_apply, coe_smoothMulX_apply, LinearMap.add_apply,
    Submodule.coe_add, Pi.add_apply, one_apply_eq_self]
  have hf : DifferentiableAt ℝ f.1 x :=
    (mem_smoothSubmodule_iff.mp f.2).differentiable (by simp) x
  have hprod := deriv_fun_mul (differentiableAt_id : DifferentiableAt ℝ (fun y : ℝ ↦ y) x) hf
  change deriv (fun y ↦ y * f.1 y) x = deriv (fun y : ℝ ↦ y) x * f.1 x + x * deriv f.1 x at hprod
  have hmx : (smoothMulX f).1 = fun y ↦ y * f.1 y := rfl
  rw [hmx, hprod, deriv_id'']; ring

/-- Smooth-function normal ordering in `Module.End ℝ smoothSubmodule` for $s \le r$. -/
theorem smooth_normal_ordering_genDegStirlingSecond (lam : ℝ) {r s : ℕ} (hsr : s ≤ r) (n : ℕ) :
    ((List.range n).map fun k : ℕ ↦
        smoothMulX ^ r * smoothDeriv ^ s - ((k : ℝ) * lam) • smoothMulX ^ (r - s)).prod =
      smoothMulX ^ (n * (r - s)) * ∑ k ∈ Finset.range (n * s + 1),
        (genDegStirlingSecond lam r s n k) • (smoothMulX ^ k * smoothDeriv ^ k) := by
  simpa only [Algebra.smul_def] using
    (isWeylPair_listProd_genDegNormalOrder isWeylPair_smoothMulX_smoothDeriv lam hsr n).2

/-- Evaluation of the normal-ordered smooth operator product as `List.foldr`. -/
theorem list_prod_smoothOp_eval (lam : ℝ) (r s n : ℕ) (f : smoothSubmodule) (x : ℝ) :
    (((List.range n).map fun k : ℕ ↦
        smoothMulX ^ r * smoothDeriv ^ s -
          ((k : ℝ) * lam) • smoothMulX ^ (r - s)).prod f).1 x =
      ((List.range n).foldr (fun k (g : ℝ → ℝ) (y : ℝ) ↦
        y ^ r * iteratedDeriv s g y - (k : ℝ) * lam * y ^ (r - s) * g y) f.1) x := by
  let op : ℕ → Module.End ℝ smoothSubmodule := fun k ↦
    smoothMulX ^ r * smoothDeriv ^ s - ((k : ℝ) * lam) • smoothMulX ^ (r - s)
  have hfold : ∀ (l : List ℕ) (g : smoothSubmodule) (y : ℝ), ((l.map op).prod g).1 y =
      (l.foldr (fun k (h : ℝ → ℝ) (z : ℝ) ↦
        z ^ r * iteratedDeriv s h z - (k : ℝ) * lam * z ^ (r - s) * h z) g.1) y := by
    intro l; induction l with
    | nil => intro g y; rfl
    | cons k ks ih =>
      intro g y; simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
      have hop : (op k ((ks.map op).prod g)).1 y =
          y ^ r * iteratedDeriv s ((ks.map op).prod g).1 y -
          (k : ℝ) * lam * y ^ (r - s) * ((ks.map op).prod g).1 y := by
        simp only [op, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
          Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          coe_smoothMulX_pow_apply, coe_smoothDeriv_pow_apply]; ring
      rw [hop, show ((ks.map op).prod g).1 = ks.foldr (fun k (h : ℝ → ℝ) (z : ℝ) ↦
        z ^ r * iteratedDeriv s h z - (k : ℝ) * lam * z ^ (r - s) * h z) g.1 from
        funext fun z ↦ ih g z]; rfl
  exact hfold (List.range n) f x

/-- Smooth-function normal ordering for $f \in C^\infty(\mathbb{R}, \mathbb{R})$ with $s \le r$. -/
theorem contDiff_normal_ordering_genDegStirlingSecond (lam : ℝ) {r s : ℕ} (hsr : s ≤ r) (n : ℕ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : ℝ) :
    ((List.range n).foldr (fun k (g : ℝ → ℝ) (y : ℝ) ↦
        y ^ r * iteratedDeriv s g y - (k : ℝ) * lam * y ^ (r - s) * g y) f) x =
      x ^ (n * (r - s)) * ∑ k ∈ Finset.range (n * s + 1),
        genDegStirlingSecond lam r s n k * (x ^ k * iteratedDeriv k f x) := by
  let fs : smoothSubmodule := ⟨f, mem_smoothSubmodule_iff.mpr hf⟩
  have h := congrArg (fun (T : Module.End ℝ smoothSubmodule) ↦ (T fs).1 x)
    (smooth_normal_ordering_genDegStirlingSecond lam hsr n)
  rw [list_prod_smoothOp_eval lam r s n fs x] at h
  refine h.trans ?_
  simp only [mul_apply_eq_comp, LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
    Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coe_smoothMulX_pow_apply,
    coe_smoothDeriv_pow_apply]; rfl

/-- Degenerate Euler-operator normal ordering on $C^\infty(\mathbb{R}, \mathbb{R})$
($r = s = 1$). -/
theorem contDiff_normal_ordering_degenerateStirlingSecond (lam : ℝ) (n : ℕ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : ℝ) :
    ((List.range n).foldr
        (fun k (g : ℝ → ℝ) (y : ℝ) ↦ y * deriv g y - (k : ℝ) * lam * g y) f) x =
      ∑ k ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam n k * (x ^ k * iteratedDeriv k f x) := by
  have h := contDiff_normal_ordering_genDegStirlingSecond lam (le_refl 1) n hf x
  simp only [Nat.sub_self, pow_zero, mul_zero, one_mul, mul_one, iteratedDeriv_one] at h
  simpa only [pow_one, genDegStirlingSecond_one_one_eq] using h

/-- Worked example identity $D^2 X^2 = X^2 D^2 + 4 X D + 2$ in `Module.End A A[X]`. -/
theorem polyDeriv_sq_mul_polyMulX_sq (A : Type*) [CommRing A] :
    polyDeriv A ^ 2 * polyMulX A ^ 2 = polyMulX A ^ 2 * polyDeriv A ^ 2 +
      (4 : A) • (polyMulX A * polyDeriv A) + (2 : A) • (1 : Module.End A A[X]) := by
  refine LinearMap.ext fun p ↦ ?_
  simp only [pow_two, mul_apply_eq_comp, polyDeriv_apply, polyMulX_apply, LinearMap.add_apply,
    LinearMap.smul_apply, one_apply_eq_self]
  rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, Polynomial.derivative_add,
    Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, Polynomial.derivative_mul,
    Polynomial.derivative_X, one_mul, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_X, one_mul]
  simp only [smul_eq_C_mul, map_ofNat]; ring

private lemma genDegStirlingSecond_4_2_2_eval {A : Type*} [CommRing A] (lam : A) {k : ℕ}
    (hk : k ≤ 4) :
    genDegStirlingSecond lam 4 2 2 k =
      if k = 4 then 1 else if k = 3 then 8 else if k = 2 then 12 - lam
      else if k = 1 then -4 * lam else -2 * lam := by
  let c : ℕ → A := fun j ↦
    if j = 4 then 1 else if j = 3 then 8 else if j = 2 then 12 - lam
    else if j = 1 then -4 * lam else if j = 0 then -2 * lam else 0
  have hexp : genDegFactPoly A lam 4 2 2 = Polynomial.C (1 : A) * descPochhammer A 4 +
      Polynomial.C (8 : A) * descPochhammer A 3 + Polynomial.C (12 - lam) * descPochhammer A 2 +
      Polynomial.C (-4 * lam) * descPochhammer A 1 +
      Polynomial.C (-2 * lam) * descPochhammer A 0 := by
    have hdp2 : (descPochhammer A 2).comp (Polynomial.X + Polynomial.C (2 : A)) =
        (Polynomial.X + Polynomial.C (2 : A)) * (Polynomial.X + Polynomial.C (1 : A)) := by
      simp [descPochhammer_succ_right, map_ofNat]; ring
    have hdp2_0 : (descPochhammer A 2).comp (Polynomial.X + Polynomial.C (0 : A)) =
        Polynomial.X * (Polynomial.X - 1) := by
      rw [descPochhammer_succ_right, descPochhammer_one, Polynomial.C_0, add_zero,
        Polynomial.comp_X]
      simp
    have hdp3 : descPochhammer A 3 = Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) := by
      rw [descPochhammer_succ_right, descPochhammer_succ_right, descPochhammer_one]; simp
    have hdp4 : descPochhammer A 4 =
        Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) * (Polynomial.X - 3) := by
      rw [descPochhammer_succ_right, hdp3]; simp
    rw [genDegFactPoly_def, Finset.prod_range_succ, Finset.prod_range_one]
    simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul,
      show 2 - 1 - 0 = 1 by omega, show 2 - 1 - 1 = 0 by omega, show (4 : ℕ) - 2 = 2 by omega,
      show 1 * 2 = 2 by omega, Nat.cast_ofNat]
    rw [hdp2_0, hdp2, hdp4, hdp3, descPochhammer_succ_right, descPochhammer_one,
      descPochhammer_zero]
    simp only [Polynomial.C_1, Polynomial.C_0, map_sub, map_mul, map_neg, map_ofNat]
    ring
  have hsum : genDegFactPoly A lam 4 2 2 =
      ∑ j ∈ Finset.range (2 * 2 + 1), Polynomial.C (c j) * descPochhammer A j := by
    rw [hexp]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c]
    norm_num; ring
  rw [(eq_genDegStirlingSecond_of_sum_descPochhammer lam 4 2 2 c hsum hk).symm]
  rcases (by omega : k = 4 ∨ k = 3 ∨ k = 2 ∨ k = 1 ∨ k = 0) with rfl | rfl | rfl | rfl | rfl <;>
    simp [c]

/-- Exact evaluation $S_\lambda^{(4, 2)}(2, 4) = 1$. -/
theorem genDegStirlingSecond_4_2_2_4 {A : Type*} [CommRing A] (lam : A) :
    genDegStirlingSecond lam 4 2 2 4 = 1 := genDegStirlingSecond_top lam 4 (by decide) 2

/-- Exact evaluation $S_\lambda^{(4, 2)}(2, 3) = 8$. -/
theorem genDegStirlingSecond_4_2_2_3 {A : Type*} [CommRing A] (lam : A) :
    genDegStirlingSecond lam 4 2 2 3 = 8 := by
  simpa using genDegStirlingSecond_4_2_2_eval lam (k := 3) (by decide)

/-- Exact evaluation $S_\lambda^{(4, 2)}(2, 2) = 12 - \lambda$. -/
theorem genDegStirlingSecond_4_2_2_2 {A : Type*} [CommRing A] (lam : A) :
    genDegStirlingSecond lam 4 2 2 2 = 12 - lam := by
  simpa using genDegStirlingSecond_4_2_2_eval lam (k := 2) (by decide)

/-- Exact evaluation $S_\lambda^{(4, 2)}(2, 1) = -4\lambda$. -/
theorem genDegStirlingSecond_4_2_2_1 {A : Type*} [CommRing A] (lam : A) :
    genDegStirlingSecond lam 4 2 2 1 = -4 * lam := by
  simpa using genDegStirlingSecond_4_2_2_eval lam (k := 1) (by decide)

/-- Exact evaluation $S_\lambda^{(4, 2)}(2, 0) = -2\lambda$. -/
theorem genDegStirlingSecond_4_2_2_0 {A : Type*} [CommRing A] (lam : A) :
    genDegStirlingSecond lam 4 2 2 0 = -2 * lam := by
  simpa using genDegStirlingSecond_4_2_2_eval lam (k := 0) (by decide)

/-- Worked example normal ordering for $(n, r, s) = (2, 4, 2)$ in `Module.End A A[X]`. -/
theorem poly_normal_ordering_4_2_2 (A : Type*) [CommRing A] (lam : A) :
    (polyMulX A ^ 4 * polyDeriv A ^ 2) *
        (polyMulX A ^ 4 * polyDeriv A ^ 2 - lam • polyMulX A ^ 2) =
      polyMulX A ^ 4 * (polyMulX A ^ 4 * polyDeriv A ^ 4 +
        (8 : A) • (polyMulX A ^ 3 * polyDeriv A ^ 3) +
        (12 - lam) • (polyMulX A ^ 2 * polyDeriv A ^ 2) -
        (4 * lam) • (polyMulX A * polyDeriv A) - (2 * lam) • (1 : Module.End A A[X])) := by
  have h := poly_normal_ordering_genDegStirlingSecond A lam (r := 4) (s := 2) (by decide) 2
  rw [show List.range 2 = [0, 1] from rfl] at h
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Nat.cast_zero,
    zero_mul, zero_smul, sub_zero, Nat.cast_one, one_mul, show (4 : ℕ) - 2 = 2 from rfl,
    show 2 * (4 - 2) = 4 from rfl, show 2 * 2 + 1 = 5 from rfl] at h
  rw [h]; congr 1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one, mul_one, genDegStirlingSecond_4_2_2_0, genDegStirlingSecond_4_2_2_1,
    genDegStirlingSecond_4_2_2_2, genDegStirlingSecond_4_2_2_3, genDegStirlingSecond_4_2_2_4,
    one_smul, neg_mul, neg_smul, sub_eq_add_neg]; abel

end NormalOrdering

/-! ### Generalized degenerate (r, s)-Bell polynomials and numbers -/

/-- The generalized degenerate $(r, s)$-Bell polynomial $\phi_{n, \lambda}^{(r, s)}(X) \in A[X]$. -/
noncomputable def genDegBellPoly (A : Type*) [CommRing A] (lam : A) (r s n : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (n * s + 1), Polynomial.C (genDegStirlingSecond lam r s n k) * Polynomial.X ^ k

/-- Unfolding identity for `genDegBellPoly`. -/
theorem genDegBellPoly_def (A : Type*) [CommRing A] (lam : A) (r s n : ℕ) :
    genDegBellPoly A lam r s n = ∑ k ∈ Finset.range (n * s + 1),
      Polynomial.C (genDegStirlingSecond lam r s n k) * Polynomial.X ^ k := rfl

/-- Evaluated generalized degenerate $(r, s)$-Bell polynomial $\phi_{n, \lambda}^{(r, s)}(x)$. -/
noncomputable def genDegBellEval {A : Type*} [CommRing A] (lam x : A) (r s n : ℕ) : A :=
  ∑ k ∈ Finset.range (n * s + 1), genDegStirlingSecond lam r s n k * x ^ k

/-- Unfolding identity for `genDegBellEval`. -/
theorem genDegBellEval_def {A : Type*} [CommRing A] (lam x : A) (r s n : ℕ) :
    genDegBellEval lam x r s n =
      ∑ k ∈ Finset.range (n * s + 1), genDegStirlingSecond lam r s n k * x ^ k := rfl

/-- Generalized degenerate $(r, s)$-Bell number
$\phi_{n, \lambda}^{(r, s)} = \phi_{n, \lambda}^{(r, s)}(1)$. -/
noncomputable def genDegBellNumber {A : Type*} [CommRing A] (lam : A) (r s n : ℕ) : A :=
  genDegBellEval lam 1 r s n

/-- Unfolding identity for `genDegBellNumber`. -/
theorem genDegBellNumber_def {A : Type*} [CommRing A] (lam : A) (r s n : ℕ) :
    genDegBellNumber lam r s n = genDegBellEval lam 1 r s n := rfl

/-- The classical $(r, s)$-Bell polynomial $\phi_n^{(r, s)}(X) \in A[X]$. -/
noncomputable def genBellPoly (A : Type*) [CommSemiring A] (r s n : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (n * s + 1), Polynomial.C (genStirlingSecond r s n k : A) * Polynomial.X ^ k

/-- Unfolding identity for `genBellPoly`. -/
theorem genBellPoly_def (A : Type*) [CommSemiring A] (r s n : ℕ) :
    genBellPoly A r s n = ∑ k ∈ Finset.range (n * s + 1),
      Polynomial.C (genStirlingSecond r s n k : A) * Polynomial.X ^ k := rfl

/-- Evaluated classical $(r, s)$-Bell polynomial $\phi_n^{(r, s)}(x) \in A$. -/
def genBellEval {A : Type*} [CommSemiring A] (x : A) (r s n : ℕ) : A :=
  ∑ k ∈ Finset.range (n * s + 1), (genStirlingSecond r s n k : A) * x ^ k

/-- Unfolding identity for `genBellEval`. -/
theorem genBellEval_def {A : Type*} [CommSemiring A] (x : A) (r s n : ℕ) :
    genBellEval x r s n =
      ∑ k ∈ Finset.range (n * s + 1), (genStirlingSecond r s n k : A) * x ^ k := rfl

/-- Classical $(r, s)$-Bell number $\phi_n^{(r, s)} = \phi_n^{(r, s)}(1) \in \mathbb{N}$. -/
def genBellNumber (r s n : ℕ) : ℕ := genBellEval 1 r s n

/-- Unfolding identity for `genBellNumber`. -/
theorem genBellNumber_def (r s n : ℕ) : genBellNumber r s n = genBellEval 1 r s n := rfl

/-- Evaluation of `genDegBellPoly` equals `genDegBellEval`. -/
@[simp] theorem eval_genDegBellPoly {A : Type*} [CommRing A] (lam x : A) (r s n : ℕ) :
    (genDegBellPoly A lam r s n).eval x = genDegBellEval lam x r s n := by
  simp [genDegBellPoly_def, genDegBellEval_def, Polynomial.eval_finsetSum]

/-- Coefficient extraction from `genDegBellPoly`. -/
@[simp] theorem coeff_genDegBellPoly {A : Type*} [CommRing A] (lam : A) (r s n k : ℕ) :
    (genDegBellPoly A lam r s n).coeff k = genDegStirlingSecond lam r s n k := by
  rw [genDegBellPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact (genDegStirlingSecond_eq_zero_of_lt lam (by omega)).symm

/-- Reindexed classical $(r, s)$-Bell polynomial for $1 \le n$. -/
theorem genBellEval_eq_sum_Icc {A : Type*} [CommSemiring A] (x : A)
    {r s n : ℕ} (hn : 1 ≤ n) :
    genBellEval x r s n = ∑ k ∈ Finset.Icc s (n * s), (genStirlingSecond r s n k : A) * x ^ k := by
  rw [genBellEval_def]; symm
  refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (by
    rw [Finset.mem_Icc] at hk; omega)) fun k hk1 hk2 ↦ ?_
  rw [Finset.mem_range] at hk1; rw [Finset.mem_Icc, not_and_or, not_le] at hk2
  rw [genStirlingSecond_eq_zero_of_lt_s hn (hk2.elim id
    (fun hgt ↦ absurd (Nat.lt_succ_iff.mp hk1) hgt)), Nat.cast_zero, zero_mul]

/-- Identification of `genBellEval` with `genDegBellEval` at $\lambda = 0$. -/
theorem genBellEval_eq_genDegBellEval_zero {A : Type*} [CommRing A] (x : A) (r s n : ℕ) :
    genBellEval x r s n = genDegBellEval (0 : A) x r s n := by
  simp [genBellEval_def, genDegBellEval_def]

/-- Cast compatibility for `genBellEval` on natural-number arguments. -/
@[simp] theorem cast_genBellEval {A : Type*} [CommRing A] (m r s n : ℕ) :
    (genBellEval m r s n : A) = genDegBellEval (0 : A) (m : A) r s n := by
  simp [genBellEval_def, genDegBellEval_def]

/-- Cast compatibility for `genBellNumber`. -/
@[simp] theorem cast_genBellNumber {A : Type*} [CommRing A] (r s n : ℕ) :
    (genBellNumber r s n : A) = genDegBellNumber (0 : A) r s n := by
  rw [genBellNumber_def, genDegBellNumber_def, genBellEval_def, genDegBellEval_def]
  simp

/-- Specialization $\phi_{n, \lambda}^{(1, 1)}(x) = \phi_{n, \lambda}(x)$. -/
theorem genDegBellEval_one_one {A : Type*} [CommRing A] (lam x : A) (n : ℕ) :
    genDegBellEval lam x 1 1 n = degenerateBellPoly lam x n := by
  simp [genDegBellEval_def, degenerateBellPoly_def, genDegStirlingSecond_one_one_eq]

/-- Classical limit $\lim_{\lambda \to 0} \phi_{n, \lambda}^{(r, s)}(x) = \phi_n^{(r, s)}(x)$. -/
theorem tendsto_genDegBellEval_zero (x : ℝ) (r s n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ genDegBellEval lam x r s n) (𝓝 0) (𝓝 (genBellEval x r s n)) := by
  have hc : Continuous (fun lam : ℝ ↦ genDegBellEval lam x r s n) := by
    simp_rw [genDegBellEval_def]
    exact continuous_sum_range _ _ fun k _ ↦
      (continuous_genDegStirlingSecond r s n k).mul continuous_const
  simpa only [genBellEval_eq_genDegBellEval_zero] using hc.tendsto 0

end Papers.arxiv_2305_04302
