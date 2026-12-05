module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slava Naprienko, "Free fermionic Schur
   functions", arXiv:2301.12110, https://arxiv.org/abs/2301.12110, DOI:
   https://doi.org/10.1016/j.aim.2023.109413. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2301_12110.Defs
public import Papers.arxiv_2301_12110.YangBaxter

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Partition Functions of the Free Fermionic Six-Vertex Model

This module formalizes Section 3.4 of Slava Naprienko, *Free fermionic Schur functions*
(`arXiv:2301.12110`), establishing determinant and closed-product formulas for partition functions
under type-2, domain-wall, Berele–Regev, dual domain-wall, two-sided box, and mixed two-row
boundary conditions.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2301_12110

/-! ### Vandermonde-type determinants (`lem:vandermondetype` and Remark) -/

section Vandermonde

open Polynomial (C X eval evalRingHom natDegree)

private theorem mvSum_ne_zero {ι : Type*} (a b : ι) :
    (MvPolynomial.X a + MvPolynomial.X b : MvPolynomial ι ℤ) ≠ 0 := fun h ↦ by
  have := congrArg (MvPolynomial.eval fun _ ↦ (1 : ℤ)) h; simp at this

private theorem filter_lt_image_val (n m : ℕ) (hm : m ≤ n) :
    range m = (univ.filter fun k : Fin n ↦ k.val < m).image Fin.val := by
  ext r; simp only [mem_range, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun hr ↦ ⟨⟨r, lt_of_lt_of_le hr hm⟩, hr, rfl⟩, fun ⟨_, hk, hkr⟩ ↦ hkr ▸ hk⟩

private theorem prod_lt_comm {R : Type*} [CommMonoid R] {n : ℕ} (f : Fin n → Fin n → R) :
    (∏ j : Fin n, ∏ i : Fin n with i < j, f i j) =
      ∏ i : Fin n, ∏ j : Fin n with i < j, f i j := by
  simp_rw [prod_filter]; rw [prod_comm]

private theorem filter_castSucc_image {M : ℕ} (P : Fin (M + 1) → Prop) [DecidablePred P]
    (hlast : ¬ P (Fin.last M)) :
    (univ.filter P) = (univ.filter fun r : Fin M ↦ P r.castSucc).image Fin.castSucc := by
  ext k; exact Fin.lastCases (by simp [hlast]) (fun _ ↦ by simp) k

private theorem prod_filter_castSucc {R : Type*} [CommMonoid R] {M : ℕ}
    (P : Fin (M + 1) → Prop) [DecidablePred P] (hlast : ¬ P (Fin.last M)) (f : Fin (M + 1) → R) :
    (∏ k : Fin (M + 1) with P k, f k) = ∏ r : Fin M with P r.castSucc, f r.castSucc := by
  rw [filter_castSucc_image P hlast, prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective M h)]

private theorem prod_filter_gt_castSucc {R : Type*} [CommMonoid R] {M : ℕ} (c : Fin M)
    (f : Fin (M + 1) → R) :
    (∏ k : Fin (M + 1) with c.castSucc < k, f k) =
      f (Fin.last M) * ∏ r : Fin M with c < r, f r.castSucc := by
  rw [show (univ.filter fun k : Fin (M + 1) ↦ c.castSucc < k) = insert (Fin.last M)
      ((univ.filter fun r : Fin M ↦ c < r).image Fin.castSucc) by
      ext k; exact Fin.lastCases (by simp [Fin.castSucc_lt_last c])
        (fun r ↦ by simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last r]) k,
    prod_insert (by simp [Fin.castSucc_ne_last]),
    prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective M h)]

private theorem prod_filter_succ {R : Type*} [CommMonoid R] {n : ℕ}
    (P : Fin (n + 1) → Prop) [DecidablePred P] (h0 : ¬ P 0) (f : Fin (n + 1) → R) :
    (∏ k : Fin (n + 1) with P k, f k) = ∏ r : Fin n with P r.succ, f r.succ := by
  rw [show (univ.filter P) = (univ.filter fun r : Fin n ↦ P r.succ).image Fin.succ by
      ext k; cases k using Fin.cases <;> simp [h0],
    prod_image (fun _ _ _ _ h ↦ Fin.succ_injective n h)]

private theorem prod_split_le_gt {R : Type*} [CommMonoid R] {M : ℕ} (c : Fin M) (f : Fin M → R) :
    (∏ k : Fin M, f k) = (∏ k : Fin M with k ≤ c, f k) * (∏ k : Fin M with c < k, f k) := by
  rw [← prod_union (disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h1 h2)]
  congr 1; ext k; simp [le_or_gt]

private theorem natDegree_prod_deg_le_one {D : Type*} [CommRing D] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial D) (hf : ∀ i ∈ s, (f i).natDegree ≤ 1) :
    (∏ i ∈ s, f i).natDegree ≤ s.card :=
  (Polynomial.natDegree_prod_le s f).trans ((sum_le_card_nsmul s _ 1 hf).trans (by simp))

private def eval4Hom {R : Type*} [CommRing R] {n : ℕ} (f₀ f₁ f₂ f₃ : Fin n → R) :
    MvPolynomial (Fin 4 × Fin n) ℤ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) fun p ↦
    match p.1 with | 0 => f₀ p.2 | 1 => f₁ p.2 | 2 => f₂ p.2 | 3 => f₃ p.2

private def vandermondeLinearMat {R : Type*} [CommRing R] {n : ℕ}
    (x a c d : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    (∏ k : Fin n with k.val < n - 1 - j.val, (x i - a k)) *
      (∏ k : Fin n with n - j.val ≤ k.val, (c k * x i + d k))

private theorem map_vandermondeLinearMat_det {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {n : ℕ} (x a c d : Fin n → R) :
    f (vandermondeLinearMat x a c d).det =
      (vandermondeLinearMat (f ∘ x) (f ∘ a) (f ∘ c) (f ∘ d)).det := by
  rw [RingHom.map_det]; congr 1; ext i j; simp [vandermondeLinearMat, map_mul, map_prod]

private theorem natDegree_vandermondeRow0 {D : Type*} [CommRing D] {n : ℕ}
    (a c d : Fin (n + 1) → D) (j : Fin (n + 1)) :
    (((∏ k : Fin (n + 1) with k.val < n - j.val, (X - C (a k))) *
      (∏ k : Fin (n + 1) with n + 1 - j.val ≤ k.val,
        (C (c k) * X + C (d k)))) : Polynomial D).natDegree ≤ n := by
  refine (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_prod_deg_le_one _ _ fun _ _ ↦ Polynomial.natDegree_X_sub_C_le _)
    (natDegree_prod_deg_le_one _ _ fun _ _ ↦ (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
        (by simp))))).trans ?_
  rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ _ _ ↦ by omega)]
  let x₀ : Fin (n + 1) := ⟨n - j.val, by omega⟩
  exact (card_le_card (t := univ.erase x₀) fun k hk ↦ mem_erase.mpr
    ⟨fun h ↦ by simp [x₀, h] at hk; omega, mem_univ k⟩).trans_eq (by simp)

private theorem vandermondeLinear_det_domain {D : Type*} [CommRing D] [IsDomain D] :
    ∀ {n : ℕ} (x a c d : Fin n → D),
      (∀ i j : Fin n, x i ≠ a j) → Function.Injective x →
      (vandermondeLinearMat x a c d).det =
        ∏ i : Fin n, ∏ j : Fin n with i < j, ((c j * a i + d j) * (x i - x j))
  | 0, _, _, _, _, _, _ => by simp [vandermondeLinearMat]
  | n + 1, x, a, c, d, hxa, hxx => by
    have ih := vandermondeLinear_det_domain (x ∘ Fin.succ) (a ∘ Fin.succ) (c ∘ Fin.succ)
      (d ∘ Fin.succ) (fun i j ↦ hxa i.succ j.succ) (hxx.comp (Fin.succ_injective n))
    let xP : Fin (n + 1) → Polynomial D := Fin.cons X (fun i : Fin n ↦ C (x i.succ))
    let M := vandermondeLinearMat xP (C ∘ a) (C ∘ c) (C ∘ d)
    let tail : D := ∏ i : Fin n, ∏ j : Fin n with i < j,
      ((c j.succ * a i.succ + d j.succ) * (x i.succ - x j.succ))
    let Q : Polynomial D :=
      (∏ j : Fin n, C (c j.succ * a 0 + d j.succ) * (X - C (x j.succ))) * C tail
    have hP_eval (z : D) :
        eval z M.det = (vandermondeLinearMat (Fin.cons z (x ∘ Fin.succ)) a c d).det := by
      simpa only [M, Polynomial.coe_evalRingHom, Function.comp_def,
        show (fun i ↦ eval z (xP i)) = Fin.cons z (x ∘ Fin.succ) from
          funext (Fin.cases (by simp [xP]) fun _ ↦ by simp [xP]), Polynomial.eval_C] using
        map_vandermondeLinearMat_det (evalRingHom z) xP (C ∘ a) (C ∘ c) (C ∘ d)
    have hdegP : M.det.natDegree ≤ n := by
      rw [Matrix.det_succ_row_zero M]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
      rw [show ((-1 : Polynomial D) ^ (j : ℕ)) = C ((-1 : D) ^ (j : ℕ)) by simp,
        show M.submatrix Fin.succ j.succAbove =
          ((vandermondeLinearMat x a c d).submatrix Fin.succ j.succAbove).map C by
          ext r s; simp [M, vandermondeLinearMat, xP, map_mul, map_prod],
        ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact Polynomial.natDegree_mul_le.trans (by
        rw [Polynomial.natDegree_C, Nat.add_zero]
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by
          simpa [M, vandermondeLinearMat, xP] using natDegree_vandermondeRow0 a c d j))
    have hdegQ : Q.natDegree ≤ n := Polynomial.natDegree_mul_le.trans (by
      rw [Polynomial.natDegree_C, Nat.add_zero]
      simpa using natDegree_prod_deg_le_one univ
        (fun j : Fin n ↦ C (c j.succ * a 0 + d j.succ) * (X - C (x j.succ))) fun _ _ ↦
        (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C_le _))
    let pts : Fin (n + 1) → D := Fin.cons (a 0) (fun r : Fin n ↦ x r.succ)
    have hPQ : M.det = Q := sub_eq_zero.mp <|
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (M.det - Q) (f := pts)
        (fun i j hij ↦ by
          cases i using Fin.cases <;> cases j using Fin.cases <;>
            simp only [pts, Fin.cons_zero, Fin.cons_succ] at hij
          exacts [rfl, absurd hij.symm (hxa _ 0), absurd hij (hxa _ 0), hxx hij]) (fun m ↦ by
        rw [Polynomial.eval_sub, sub_eq_zero]
        rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨r, rfl⟩
        · let N := vandermondeLinearMat (Fin.cons (a 0) (x ∘ Fin.succ)) a c d
          simp only [pts, Fin.cons_zero, hP_eval]; change N.det = _
          rw [Matrix.det_succ_row_zero N, Fintype.sum_eq_single (Fin.last n)]
          · rw [show N 0 (Fin.last n) = ∏ k : Fin n, (c k.succ * a 0 + d k.succ) by
                simp only [N, vandermondeLinearMat, Matrix.of_apply, Fin.val_last,
                  Nat.add_sub_cancel, Nat.sub_self, Nat.not_lt_zero, filter_false, prod_empty,
                  one_mul, Fin.cons_zero]; rw [prod_filter_succ _ (by simp)]; simp,
              show N.submatrix Fin.succ (Fin.last n).succAbove = Matrix.of fun i j : Fin n ↦
                  (x i.succ - a 0) * vandermondeLinearMat (x ∘ Fin.succ) (a ∘ Fin.succ)
                    (c ∘ Fin.succ) (d ∘ Fin.succ) i j by
                ext i j; simp only [N, Fin.succAbove_last, Matrix.submatrix_apply,
                  vandermondeLinearMat, Matrix.of_apply, Fin.cons_succ, Function.comp_apply,
                  Fin.val_castSucc, Nat.add_sub_cancel]
                rw [prod_filter, Fin.prod_univ_succ,
                  show (if (0 : Fin (n + 1)).val < n - j.val then x i.succ - a 0 else 1) =
                    x i.succ - a 0 by
                    split_ifs with h; · rfl
                    · exact absurd (by simp [Nat.sub_pos_of_lt j.isLt]) h,
                  ← prod_filter, prod_filter_succ _ (by simp; omega), mul_assoc]
                congr 1; congr 1 <;>
                  exact prod_congr (filter_congr fun _ _ ↦ by simp only [Fin.val_succ]; omega)
                    fun _ _ ↦ rfl,
              Matrix.det_mul_column, ih]
            simp only [Q, tail, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C, Fin.val_last, Function.comp_apply,
              prod_mul_distrib]
            rw [show (∏ i : Fin n, (a 0 - x i.succ)) = ∏ i : Fin n, (-1 : D) * (x i.succ - a 0)
              from prod_congr rfl fun _ _ ↦ by ring, prod_mul_distrib, prod_const, card_fin]; ring
          · intro j hj
            simp [N, vandermondeLinearMat, prod_eq_zero
              (show (0 : Fin (n + 1)) ∈ univ.filter fun k : Fin (n + 1) ↦ k.val < n - j.val by
                have := j.isLt; have : j.val ≠ n := fun h ↦ hj (Fin.ext h); simp; omega)]
        · simp only [pts, Fin.cons_succ, hP_eval, Q, Polynomial.eval_mul, Polynomial.eval_prod,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          rw [Matrix.det_zero_of_row_eq (Fin.succ_ne_zero r).symm
            (funext fun _ ↦ by simp [vandermondeLinearMat]),
            prod_eq_zero (mem_univ r) (by simp), zero_mul]) <|
        ((Polynomial.natDegree_sub_le M.det Q).trans (max_le hdegP hdegQ)).trans_lt (by simp)
    have hev0 := congrArg (eval (x 0)) hPQ
    rw [hP_eval, show Fin.cons (x 0) (x ∘ Fin.succ) = x from funext (Fin.cases rfl fun _ ↦ rfl)]
      at hev0
    rw [hev0, Fin.prod_univ_succ]; simp only [Q, tail, Polynomial.eval_mul, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; congr 1
    · rw [prod_filter_succ _ (by simp)]; simp [Fin.succ_pos]
    · exact prod_congr rfl fun _ _ ↦ by
        rw [prod_filter_succ _ (by simp)]; simp [Fin.succ_lt_succ_iff]

private theorem vandermondeLinear_det {R : Type*} [CommRing R] {n : ℕ} (x a c d : Fin n → R) :
    (vandermondeLinearMat x a c d).det =
      ∏ i : Fin n, ∏ j : Fin n with i < j, ((c j * a i + d j) * (x i - x j)) := by
  let u (t : Fin 4) (i : Fin n) : MvPolynomial (Fin 4 × Fin n) ℤ := MvPolynomial.X (t, i)
  have hφ := congrArg (eval4Hom x a c d) (vandermondeLinear_det_domain (u 0) (u 1) (u 2) (u 3)
    (fun _ _ h ↦ by have := MvPolynomial.X_injective h; simp at this)
    (fun _ _ h ↦ congrArg Prod.snd (MvPolynomial.X_injective h)))
  simpa only [map_vandermondeLinearMat_det, eval4Hom, u, Function.comp_def,
    MvPolynomial.eval₂Hom_X', map_prod, map_mul, map_add, map_sub] using hφ

private theorem vandermondeLinear_det_rat {K : Type*} [Field K] {n : ℕ}
    (x a c d : Fin n → K) (hcd : ∀ i k : Fin n, c k * x i + d k ≠ 0) :
    (Matrix.of fun i j : Fin n ↦
      (∏ k : Fin n with k.val < n - 1 - j.val, (x i - a k)) /
        (∏ k : Fin n with k.val ≤ n - 1 - j.val, (c k * x i + d k))).det =
      (∏ i : Fin n, ∏ j : Fin n with i < j, ((c j * a i + d j) * (x i - x j))) /
        (∏ i : Fin n, ∏ j : Fin n, (c j * x i + d j)) := by
  rw [eq_div_iff (prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun k _ ↦ hcd i k),
    mul_comm, ← Matrix.det_mul_column, ← vandermondeLinear_det x a c d]
  congr 1; ext i j; simp only [Matrix.of_apply, vandermondeLinearMat]
  rw [show (∏ k : Fin n, (c k * x i + d k)) =
      (∏ k : Fin n with k.val ≤ n - 1 - j.val, (c k * x i + d k)) *
      (∏ k : Fin n with n - j.val ≤ k.val, (c k * x i + d k)) by
      rw [← prod_union (disjoint_filter.mpr fun _ _ _ _ ↦ by omega)]; congr 1; ext k; simp; omega,
    mul_comm (∏ k : Fin n with k.val ≤ n - 1 - j.val, _), mul_assoc,
    mul_div_cancel₀ _ (prod_ne_zero_iff.mpr fun k _ ↦ hcd i k), mul_comm]

/-- **Proposition `lem:vandermondetype`** (cleared-denominator polynomial form over any commutative
ring $R$): evaluation of the Vandermonde-type determinant. -/
theorem vandermondeType_det_poly {R : Type*} [CommRing R] {n : ℕ} (x a b : Fin n → R) :
    (Matrix.of fun i j : Fin n ↦
      (∏ k : Fin n with k.val < n - 1 - j.val, (x i - a k)) *
        (∏ k : Fin n with n - j.val ≤ k.val, (1 - b k * x i))).det =
      ∏ i : Fin n, ∏ j : Fin n with i < j, ((1 - a i * b j) * (x i - x j)) :=
  (congrArg Matrix.det (Matrix.ext fun _ _ ↦
    congrArg _ (prod_congr rfl fun _ _ ↦ by ring))).trans
    ((vandermondeLinear_det x a (fun k ↦ -b k) (fun _ ↦ 1)).trans
      (prod_congr rfl fun _ _ ↦ prod_congr rfl fun _ _ ↦ by ring))

/-- **Proposition `lem:vandermondetype`** (rational form over a field $K$, Section 3.4, eq. 925):
explicit evaluation of the rational Vandermonde-type determinant. -/
theorem vandermondeType_det {K : Type*} [Field K] {n : ℕ} (x a b : Fin n → K)
    (hbx : ∀ i k : Fin n, 1 - b k * x i ≠ 0) :
    (Matrix.of fun i j : Fin n ↦
      (∏ k : Fin n with k.val < n - 1 - j.val, (x i - a k)) /
        (∏ k : Fin n with k.val ≤ n - 1 - j.val, (1 - b k * x i))).det =
      (∏ i : Fin n, ∏ j : Fin n with i < j, ((1 - a i * b j) * (x i - x j))) /
        (∏ i : Fin n, ∏ j : Fin n, (1 - b j * x i)) :=
  (congrArg Matrix.det (Matrix.ext fun _ _ ↦
      congrArg _ (prod_congr rfl fun _ _ ↦ by ring))).trans
    ((vandermondeLinear_det_rat x a (fun k ↦ -b k) (fun _ ↦ 1) fun i k ↦ by
        simpa [sub_eq_add_neg, add_comm] using hbx i k).trans
      (by congr 1 <;> exact prod_congr rfl fun _ _ ↦ prod_congr rfl fun _ _ ↦ by ring))

/-- **Proposition `lem:vandermondetype`** (sequence form for `shiftedPowNat` and
`dualShiftedPowNat` on $\mathbb{Z} \to K$, used for $A_{\rho_n; a, b}(x)$ in Section 5). -/
theorem vandermondeType_det_seq {K : Type*} [Field K] {n : ℕ} (x : Fin n → K)
    (a b : ℤ → K) (hbx : ∀ i k : Fin n, 1 - b ((k : ℤ) + 1) * x i ≠ 0) :
    (Matrix.of fun i j : Fin n ↦
      shiftedPowNat (x i) a (n - 1 - j.val) /
        dualShiftedPowNat (x i) b (n - j.val)).det =
      (∏ i : Fin n, ∏ j : Fin n with i < j,
        ((1 - a ((i : ℤ) + 1) * b ((j : ℤ) + 1)) * (x i - x j))) /
        (∏ i : Fin n, ∏ j : Fin n, (1 - b ((j : ℤ) + 1) * x i)) := by
  rw [← vandermondeType_det x (fun k : Fin n ↦ a ((k : ℤ) + 1))
    (fun k : Fin n ↦ b ((k : ℤ) + 1)) hbx]
  congr 1; ext i j; simp only [Matrix.of_apply, shiftedPowNat_def, dualShiftedPowNat_def]
  rw [filter_lt_image_val n (n - 1 - j.val) (by omega),
    filter_lt_image_val n (n - j.val) (by omega),
    show (univ.filter fun k : Fin n ↦ k.val < n - j.val) =
      (univ.filter fun k : Fin n ↦ k.val ≤ n - 1 - j.val) from
      filter_congr fun _ _ ↦ by have := j.isLt; omega,
    prod_image (fun _ _ _ _ h ↦ Fin.ext h), prod_image (fun _ _ _ _ h ↦ Fin.ext h)]

/-- **Remark (Section 3.4, lines 932–937)** (cleared-denominator polynomial form over any
commutative ring $R$): symmetric rational Vandermonde variant. -/
theorem vandermondeRemark_det_poly {R : Type*} [CommRing R] {n : ℕ} (x a b : Fin n → R) :
    (Matrix.of fun i j : Fin n ↦
      (∏ k : Fin n with k.val < n - 1 - j.val, (x i - a k)) *
        (∏ k : Fin n with n - j.val ≤ k.val, (x i - b k))).det =
      ∏ i : Fin n, ∏ j : Fin n with i < j, ((a i - b j) * (x i - x j)) :=
  (congrArg Matrix.det (Matrix.ext fun _ _ ↦
    congrArg _ (prod_congr rfl fun _ _ ↦ by ring))).trans
    ((vandermondeLinear_det x a (fun _ ↦ 1) (fun k ↦ -b k)).trans
      (prod_congr rfl fun _ _ ↦ prod_congr rfl fun _ _ ↦ by ring))

/-- **Remark (Section 3.4, lines 932–937)** (rational form over a field $K$). -/
theorem vandermondeRemark_det {K : Type*} [Field K] {n : ℕ} (x a b : Fin n → K)
    (hxb : ∀ i k : Fin n, x i - b k ≠ 0) :
    (Matrix.of fun i j : Fin n ↦
      (∏ k : Fin n with k.val < n - 1 - j.val, (x i - a k)) /
        (∏ k : Fin n with k.val ≤ n - 1 - j.val, (x i - b k))).det =
      (∏ i : Fin n, ∏ j : Fin n with i < j, ((a i - b j) * (x i - x j))) /
        (∏ i : Fin n, ∏ j : Fin n, (x i - b j)) :=
  (congrArg Matrix.det (Matrix.ext fun _ _ ↦
      congrArg _ (prod_congr rfl fun _ _ ↦ by ring))).trans
    ((vandermondeLinear_det_rat x a (fun _ ↦ 1) (fun k ↦ -b k) fun i k ↦ by
        simpa [sub_eq_add_neg] using hxb i k).trans
      (by congr 1 <;> exact prod_congr rfl fun _ _ ↦ prod_congr rfl fun _ _ ↦ by ring))

end Vandermonde

/-! ### Type-2 determinant (`lem:determinantfortype2`) and DWBC (`thm:dwbc`) -/

section Type2AndDWBC

open Polynomial (C X eval evalRingHom natDegree)

/-- Column boundary state $e_{m_1(\alpha)} \otimes \dots \otimes e_{m_M(\alpha)}$ with `true`
precisely at the columns in `Set.range α`. -/
def botStateOfCols {n M : ℕ} (α : Fin n → Fin M) : ColState M :=
  fun k ↦ decide (k ∈ Set.range α)

theorem botStateOfCols_def {n M : ℕ} (α : Fin n → Fin M) :
    botStateOfCols α = fun k ↦ decide (k ∈ Set.range α) := by rfl

@[simp, grind =]
theorem botStateOfCols_apply {n M : ℕ} (α : Fin n → Fin M) (k : Fin M) :
    botStateOfCols α k = decide (k ∈ Set.range α) := by rfl

/-- Partition function $Z_\alpha(x, y; a, b)$ of the type-2 $n \times M$ six-vertex model
(Section 3.4, Figure 4). -/
def type2PartitionFn {R : Type*} [CommRing R] {n M : ℕ} (a b : Fin M → R)
    (x y : Fin n → R) (α : Fin n → Fin M) : R :=
  gridPartitionFn (fun i k ↦ vertexWeight (x i) (y i) (a k) (b k))
    (fun _ ↦ true) (fun _ ↦ false) (fun _ ↦ false) (botStateOfCols α)

theorem type2PartitionFn_def {R : Type*} [CommRing R] {n M : ℕ} (a b : Fin M → R)
    (x y : Fin n → R) (α : Fin n → Fin M) :
    type2PartitionFn a b x y α =
      gridPartitionFn (fun i k ↦ vertexWeight (x i) (y i) (a k) (b k))
        (fun _ ↦ true) (fun _ ↦ false) (fun _ ↦ false) (botStateOfCols α) := by rfl

/-- Row-transfer-operator representation of $Z_\alpha(x, y; a, b)$ (Section 3.4, eq. 905). -/
theorem type2PartitionFn_eq_prod_opC {R : Type*} [CommRing R] {n M : ℕ}
    (a b : Fin M → R) (x y : Fin n → R) (α : Fin n → Fin M) :
    type2PartitionFn a b x y α =
      (List.ofFn fun i : Fin n ↦ opC a b (x i) (y i)).prod
        (fun _ ↦ false) (botStateOfCols α) := by
  rw [type2PartitionFn_def, gridPartitionFn_eq_prod_rowTransferOp]; simp only [opC_def, opM_def]

private theorem vertexWeight_match' {R : Type*} [CommRing R] (x y a b : R) (l t bt r : Bool) :
    vertexWeight x y a b l t bt r =
      match l, t, bt, r with
      | false, false, false, false => 1 - b * x
      | true,  true,  true,  true  => y + a
      | false, true,  true,  false => 1 + b * y
      | true,  false, false, true  => x - a
      | false, true,  false, true  => 1 - a * b
      | true,  false, true,  false => x + y
      | _,     _,     _,     _     => 0 := by
  cases l <;> cases t <;> cases bt <;> cases r <;>
    simp [vertexWeight_def, VertexWeights.eval_eq_zero_of_ne_sum]

private def opCDiv {R : Type*} [CommRing R] :
    ∀ {M : ℕ} (_a _b : Fin M → R) (_x _y : R), Matrix (ColState M) (ColState M) R
  | 0, _, _, _, _ => 0
  | M + 1, a, b, x, y => Matrix.of fun v w ↦
      opCDiv (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) x y (v ∘ Fin.castSucc) (w ∘ Fin.castSucc) *
          vertexWeight x y (a (Fin.last M)) (b (Fin.last M)) false
            (v (Fin.last M)) (w (Fin.last M)) false +
        opD (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) x y (v ∘ Fin.castSucc) (w ∘ Fin.castSucc) *
          if !(v (Fin.last M)) && w (Fin.last M) then 1 else 0

private theorem smul_opCDiv {R : Type*} [CommRing R] :
    ∀ {M : ℕ} (a b : Fin M → R) (x y : R), (x + y) • opCDiv a b x y = opC a b x y
  | 0, _, _, _, _ => by ext v w; simp [opCDiv, opC_def, opM_def]
  | M + 1, a, b, x, y => by
    ext v w
    have hL := congrFun (congrFun (smul_opCDiv (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) x y)
      (v ∘ Fin.castSucc)) (w ∘ Fin.castSucc)
    simp only [Matrix.smul_apply, smul_eq_mul, opCDiv, Matrix.of_apply, opC_def, opM_def,
      rowTransferOp_succ, Fintype.sum_bool] at hL ⊢
    rw [mul_add, ← mul_assoc, hL, mul_left_comm, opD_def, opM_def, add_comm]
    cases v (Fin.last M) <;> cases w (Fin.last M) <;> simp [vertexWeight_match']

private theorem map_vertexWeight {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x y a b : R) (l t bt r : Bool) :
    f (vertexWeight x y a b l t bt r) = vertexWeight (f x) (f y) (f a) (f b) l t bt r := by
  cases l <;> cases t <;> cases bt <;> cases r <;> simp [vertexWeight_match']

private theorem map_opM' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {M : ℕ}
    (a b : Fin M → R) (x y : R) (l r : Bool) :
    (opM a b x y l r).map f = opM (f ∘ a) (f ∘ b) (f x) (f y) l r := by
  ext v w; simp [opM_def, rowTransferOp_apply, map_sum, map_prod, map_vertexWeight]

private theorem map_opCDiv {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    ∀ {M : ℕ} (a b : Fin M → R) (x y : R),
      (opCDiv a b x y).map f = opCDiv (f ∘ a) (f ∘ b) (f x) (f y)
  | 0, _, _, _, _ => by ext v w; simp [opCDiv]
  | M + 1, a, b, x, y => by
    ext v w
    have ih := congrFun (congrFun (map_opCDiv f (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) x y)
      (v ∘ Fin.castSucc)) (w ∘ Fin.castSucc)
    have hD := congrFun (congrFun (map_opM' f (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) x y true true)
      (v ∘ Fin.castSucc)) (w ∘ Fin.castSucc)
    simp only [Matrix.map_apply, opCDiv, Matrix.of_apply, map_add, map_mul, Function.comp_apply,
      opD_def] at ih hD ⊢
    rw [ih, hD, map_vertexWeight]
    cases v (Fin.last M) <;> cases w (Fin.last M) <;> simp [Function.comp_assoc]

private theorem rowTransferOp_path_count {R : Type*} [CommRing R] {m : ℕ}
    (W : Fin m → Bool → Bool → Bool → Bool → R) (s : Bool)
    (hW : ∀ k l t bt r, (if s then r else l).toNat + t.toNat ≠ bt.toNat + (if s then l else r).toNat
      → W k l t bt r = 0) :
    ∀ {l r : Bool} {v w : ColState m}, rowTransferOp W l r v w ≠ 0 →
      (if s then r else l).toNat + ∑ k : Fin m, (v k).toNat =
        (∑ k : Fin m, (w k).toNat) + (if s then l else r).toNat := by
  induction m with
  | zero => intro l r v w hne; by_cases hlr : l = r <;> simp_all [rowTransferOp_zero]
  | succ m ih =>
    intro l r v w hne; rw [rowTransferOp_succ, Fintype.sum_bool] at hne
    obtain ⟨mid, hm⟩ : ∃ mid : Bool, rowTransferOp (fun k ↦ W k.castSucc) l mid (v ∘ Fin.castSucc)
        (w ∘ Fin.castSucc) * W (Fin.last m) mid (v (Fin.last m)) (w (Fin.last m)) r ≠ 0 := by
      by_contra h; push Not at h; exact hne (by simp [h])
    have h1 := ih (fun k ↦ W k.castSucc) (fun k ↦ hW k.castSucc) (left_ne_zero_of_mul hm)
    have h2 : (if s then r else mid).toNat + (v (Fin.last m)).toNat =
        (w (Fin.last m)).toNat + (if s then mid else r).toNat :=
      by_contra fun h ↦ right_ne_zero_of_mul hm (hW (Fin.last m) _ _ _ _ h)
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Function.comp_apply] at h1; cases s <;> simp at h1 h2 ⊢ <;> omega

private theorem opM_path_count {R : Type*} [CommRing R] {M : ℕ} (a b : Fin M → R) (x y : R)
    (l r : Bool) {v w : ColState M} (hne : opM a b x y l r v w ≠ 0) :
    l.toNat + ∑ k : Fin M, (v k).toNat = (∑ k : Fin M, (w k).toNat) + r.toNat := by
  simpa [opM_def] using rowTransferOp_path_count (fun k ↦ vertexWeight x y (a k) (b k)) false
    (fun _ _ _ _ _ h ↦ vertexWeight_eq_zero_of_ne_sum _ _ _ _ h) (by simpa [opM_def] using hne)

private theorem opCDiv_path_count {R : Type*} [CommRing R] :
    ∀ {M : ℕ} (a b : Fin M → R) (x y : R) {v w : ColState M},
      opCDiv a b x y v w ≠ 0 → 1 + ∑ k : Fin M, (v k).toNat = ∑ k : Fin M, (w k).toNat
  | 0, _, _, _, _, _, _, hne => by simp [opCDiv] at hne
  | M + 1, a, b, x, y, v, w, hne => by
    rw [opCDiv, Matrix.of_apply] at hne; rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    by_cases h1 : opCDiv (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) x y (v ∘ Fin.castSucc)
        (w ∘ Fin.castSucc) * vertexWeight x y (a (Fin.last M)) (b (Fin.last M)) false
        (v (Fin.last M)) (w (Fin.last M)) false = 0
    · rw [h1, zero_add] at hne
      have hd := opM_path_count (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) x y true true
        (by simpa [opD_def] using left_ne_zero_of_mul hne)
      cases hv : v (Fin.last M) <;> cases hw : w (Fin.last M) <;> simp_all
    · have ih := opCDiv_path_count (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) x y
        (left_ne_zero_of_mul h1)
      have hloc : (0 : ℕ) + (v (Fin.last M)).toNat = (w (Fin.last M)).toNat + 0 :=
        by_contra fun h ↦ right_ne_zero_of_mul h1 (vertexWeight_eq_zero_of_ne_sum _ _ _ _ h)
      simp only [Function.comp_apply] at ih; omega

private theorem natDegree_vertexWeight_le {D : Type*} [CommRing D] (a b x : D) (l t bt r : Bool) :
    (vertexWeight (C x) X (C a) (C b) l t bt r).natDegree ≤ bt.toNat := by
  cases l <;> cases t <;> cases bt <;> cases r <;> simp only [vertexWeight_match',
    Bool.toNat_false, Bool.toNat_true, Polynomial.natDegree_zero, ← map_mul, ← Polynomial.C_1,
    ← map_sub, Polynomial.natDegree_C, Polynomial.natDegree_add_C, Polynomial.natDegree_C_add,
    le_rfl, zero_le, Polynomial.natDegree_X_le]
  exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

private theorem natDegree_opM_le {D : Type*} [CommRing D] :
    ∀ {M : ℕ} (a b : Fin M → D) (x : D) (l r : Bool) (v w : ColState M),
      (opM (C ∘ a) (C ∘ b) (C x) X l r v w).natDegree ≤ ∑ k : Fin M, (w k).toNat
  | 0, _, _, _, _, _, _, _ => by simp [opM_def, rowTransferOp_zero]; split_ifs <;> simp
  | M + 1, a, b, x, l, r, v, w => by
    rw [opM_def, rowTransferOp_succ, Fintype.sum_bool, Fin.sum_univ_castSucc]
    have ih (mid : Bool) := natDegree_opM_le (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) x l mid
      (v ∘ Fin.castSucc) (w ∘ Fin.castSucc)
    simp only [opM_def, Function.comp_apply] at ih
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_) <;>
      exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (ih _)
        (natDegree_vertexWeight_le (a (Fin.last M)) (b (Fin.last M)) x _ _ _ _))

private theorem natDegree_opCDiv_le {D : Type*} [CommRing D] :
    ∀ {M : ℕ} (a b : Fin M → D) (x : D) (v w : ColState M),
      (opCDiv (C ∘ a) (C ∘ b) (C x) X v w).natDegree ≤ ∑ k : Fin M, (v k).toNat
  | 0, _, _, _, _, _ => by simp [opCDiv]
  | M + 1, a, b, x, v, w => by
    rw [opCDiv, Matrix.of_apply, Fin.sum_univ_castSucc]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · by_cases hvw : v (Fin.last M) = w (Fin.last M)
      · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add
          (natDegree_opCDiv_le (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) x _ _)
          (hvw ▸ natDegree_vertexWeight_le _ _ x false _ _ false))
      · cases hv : v (Fin.last M) <;> cases hw' : w (Fin.last M) <;>
          simp_all [vertexWeight_match']
    · by_cases hd0 : opD ((C ∘ a) ∘ Fin.castSucc) ((C ∘ b) ∘ Fin.castSucc)
          (C x) X (v ∘ Fin.castSucc) (w ∘ Fin.castSucc) = 0
      · simp [hd0]
      · have hcnt := opM_path_count ((C ∘ a) ∘ Fin.castSucc) ((C ∘ b) ∘ Fin.castSucc)
          (C x) X true true (by simpa [opD_def] using hd0)
        simp only [Bool.toNat_true, Function.comp_apply] at hcnt
        rw [opD_def]; refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add
          ((natDegree_opM_le (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) x true true _ _).trans
            (by simp only [Function.comp_apply]; omega))
          (by cases v (Fin.last M) <;> cases w (Fin.last M) <;> simp))

private theorem opCDiv_partial_symm_y {R : Type*} [CommRing R] {M : ℕ}
    (a b : Fin M → R) (x₁ y₁ x₂ y₂ : R) :
    (x₁ + y₁) • (opCDiv a b x₁ y₁ * opCDiv a b x₂ y₂) =
      (x₁ + y₂) • (opCDiv a b x₁ y₂ * opCDiv a b x₂ y₁) := by
  let u : Fin 4 → MvPolynomial (Fin 4 ⊕ Fin 2 × Fin M) ℤ := fun t ↦ MvPolynomial.X (Sum.inl t)
  let uM (t : Fin 2) (k : Fin M) : MvPolynomial (Fin 4 ⊕ Fin 2 × Fin M) ℤ :=
    MvPolynomial.X (Sum.inr (t, k))
  let D := opCDiv (uM 0) (uM 1)
  have hL (p q r s) : ((r + q) * (r + s)) • ((p + q) • (D p q * D r s)) =
      (r + q) • (opC (uM 0) (uM 1) p q * opC (uM 0) (uM 1) r s) := by
    rw [← smul_opCDiv, ← smul_opCDiv, smul_mul_smul_comm, smul_smul, smul_smul]; congr 1; ring
  have hmul : ((u 2 + u 1) * (u 2 + u 3)) • ((u 0 + u 1) • (D (u 0) (u 1) * D (u 2) (u 3))) =
      ((u 2 + u 1) * (u 2 + u 3)) • ((u 0 + u 3) • (D (u 0) (u 3) * D (u 2) (u 1))) := by
    rw [hL, mul_comm (u 2 + u 1), hL]
    exact opC_partial_symm_y (uM 0) (uM 1) (u 0) (u 1) (u 2) (u 3)
  have huniv : (u 0 + u 1) • (D (u 0) (u 1) * D (u 2) (u 3)) =
      (u 0 + u 3) • (D (u 0) (u 3) * D (u 2) (u 1)) := Matrix.ext fun v w ↦ by
    have h := congrFun (congrFun hmul v) w; simp only [Matrix.smul_apply, smul_eq_mul] at h ⊢
    exact mul_left_cancel₀ (mul_ne_zero (mvSum_ne_zero (Sum.inl 2) (Sum.inl 1))
      (mvSum_ne_zero (Sum.inl 2) (Sum.inl 3))) h
  let φ : MvPolynomial (Fin 4 ⊕ Fin 2 × Fin M) ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    fun | Sum.inl 0 => x₁ | Sum.inl 1 => y₁ | Sum.inl 2 => x₂ | Sum.inl 3 => y₂
        | Sum.inr (0, k) => a k | Sum.inr (1, k) => b k
  have hsmul (r) (N : Matrix (ColState M) (ColState M) _) : (r • N).map φ = φ r • N.map φ :=
    Matrix.ext fun _ _ ↦ by simp
  simpa only [D, hsmul, Matrix.map_mul, map_opCDiv, φ, uM, u, Function.comp_def,
    MvPolynomial.eval₂Hom_X', map_add] using congrArg (fun N ↦ N.map φ) huniv

private theorem prod_opCDiv_eq_zero_of_neg {D : Type*} [CommRing D] [IsDomain D] {M : ℕ}
    (a b : Fin M → D) :
    ∀ {n : ℕ} (x y : Fin n → D) (i j : Fin n), i < j → y j = -x i →
      (∀ k : Fin n, i.val ≤ k.val → k.val < j.val → x k + y k ≠ 0) →
      (List.ofFn fun r : Fin n ↦ opCDiv a b (x r) (y r)).prod = 0
  | 0, _, _, i, _, _, _, _ => Fin.elim0 i
  | 1, _, _, i, j, hij, _, _ => by exfalso; have := i.isLt; have := j.isLt; omega
  | n + 2, x, y, i, j, hij, hyj, hxy => by
    rw [List.ofFn_succ', List.prod_concat]
    by_cases hjL : j = Fin.last (n + 1)
    · subst hjL
      rw [List.ofFn_succ' (f := fun r : Fin (n + 1) ↦ opCDiv a b (x r.castSucc) (y r.castSucc)),
        List.prod_concat, mul_assoc]
      let k : Fin (n + 2) := (Fin.last n).castSucc
      let y' := Function.update
        (Function.update y k (y (Fin.last (n + 1)))) (Fin.last (n + 1)) (y k)
      have hy'_eq (r : Fin (n + 1)) (hr : r.val < n) : y' r.castSucc = y r.castSucc := by
        simp [y', Fin.ne_of_lt (Fin.castSucc_lt_last r),
          show r.castSucc ≠ k from fun h ↦ by have := congrArg Fin.val h; dsimp [k] at this; omega]
      let P (f : Fin (n + 2) → D) :=
        (List.ofFn fun r : Fin n ↦ opCDiv a b (x r.castSucc.castSucc) (f r.castSucc.castSucc)).prod
      have hswap : (x k + y k) • (P y * (opCDiv a b (x k) (y k) *
          opCDiv a b (x (Fin.last (n + 1))) (y (Fin.last (n + 1))))) = 0 := by
        rw [show P y = P y' from congrArg List.prod (congrArg List.ofFn
            (funext fun r ↦ by rw [hy'_eq r.castSucc r.isLt])),
          ← mul_smul_comm, opCDiv_partial_symm_y, mul_smul_comm]
        by_cases hik : i = k
        · subst hik; rw [hyj, add_neg_cancel, zero_smul]
        · have hy'k : y' k = y (Fin.last (n + 1)) := by
            simp [y', k, Fin.ne_of_lt (Fin.castSucc_lt_last (Fin.last n))]
          have hih := prod_opCDiv_eq_zero_of_neg a b (fun r ↦ x r.castSucc) (fun r ↦ y' r.castSucc)
            (i.castPred (Fin.ne_of_lt hij)) (Fin.last n)
            (by change i.val < n; have := Fin.lt_def.mp hij
                have : i.val ≠ n := fun h ↦ hik (Fin.ext h); omega)
            (by change y' k = -x i; rw [hy'k, hyj]) fun r hri hrn ↦ by
              simpa [hy'_eq r hrn] using hxy r.castSucc hri (lt_trans hrn (Nat.lt_succ_self n))
          rw [← mul_assoc, show P y' * opCDiv a b (x k) (y (Fin.last (n + 1))) =
              (List.ofFn fun r : Fin (n + 1) ↦ opCDiv a b (x r.castSucc) (y' r.castSucc)).prod by
              rw [List.ofFn_succ', List.prod_concat, hy'k], hih, zero_mul, smul_zero]
      exact Matrix.ext fun v w ↦
        (mul_eq_zero.mp (by simpa [P] using congrFun (congrFun hswap v) w)).resolve_left
          (hxy k (by dsimp [k]; have := Fin.lt_def.mp hij; omega) (by dsimp [k]; simp))
    · rw [prod_opCDiv_eq_zero_of_neg a b (fun r ↦ x r.castSucc) (fun r ↦ y r.castSucc)
        (i.castPred (Fin.ne_of_lt (lt_of_lt_of_le hij (Fin.le_last j)))) (j.castPred hjL)
        hij hyj (fun r hri hrj ↦ hxy r.castSucc hri hrj), zero_mul]

private def type2Div {R : Type*} [CommRing R] {n M : ℕ} (a b : Fin M → R)
    (x y : Fin n → R) (α : Fin n → Fin M) : R :=
  (List.ofFn fun i : Fin n ↦ opCDiv a b (x i) (y i)).prod (fun _ ↦ false) (botStateOfCols α)

private theorem list_ofFn_smul_prod {R α : Type*} [CommRing R] [Fintype α] [DecidableEq α] :
    ∀ {n : ℕ} (c : Fin n → R) (A : Fin n → Matrix α α R),
      (List.ofFn fun i ↦ c i • A i).prod = (∏ i : Fin n, c i) • (List.ofFn A).prod
  | 0, _, _ => by simp
  | n + 1, c, A => by
    rw [List.ofFn_succ, List.prod_cons, list_ofFn_smul_prod, List.ofFn_succ, List.prod_cons,
      Fin.prod_univ_succ, smul_mul_smul_comm]

private theorem type2PartitionFn_eq_mul_type2Div {R : Type*} [CommRing R] {n M : ℕ}
    (a b : Fin M → R) (x y : Fin n → R) (α : Fin n → Fin M) :
    type2PartitionFn a b x y α = (∏ i : Fin n, (x i + y i)) * type2Div a b x y α := by
  rw [type2PartitionFn_eq_prod_opC]; simp_rw [← smul_opCDiv, list_ofFn_smul_prod]; rfl

private theorem map_list_prod_matrix {R S α : Type*} [CommRing R] [CommRing S]
    [Fintype α] [DecidableEq α] (f : R →+* S) (L : List (Matrix α α R)) :
    (L.prod).map f = (L.map fun A ↦ A.map f).prod := by
  induction L with
  | nil => ext i j; by_cases hij : i = j <;> simp [hij]
  | cons A L ih => simp [Matrix.map_mul, ih]

private theorem map_type2Div {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n M : ℕ}
    (a b : Fin M → R) (x y : Fin n → R) (α : Fin n → Fin M) :
    f (type2Div a b x y α) = type2Div (f ∘ a) (f ∘ b) (f ∘ x) (f ∘ y) α := by
  change (((List.ofFn fun i : Fin n ↦ opCDiv a b (x i) (y i)).prod).map f) _ _ = _
  rw [map_list_prod_matrix, List.map_ofFn]
  change (List.ofFn fun i : Fin n ↦ (opCDiv a b (x i) (y i)).map f).prod _ _ = _
  simp_rw [map_opCDiv]; rfl

private theorem natDegree_prod_opCDiv_update_le {D : Type*} [CommRing D] {M : ℕ}
    (a b : Fin M → D) :
    ∀ {n : ℕ} (x y : Fin n → D) (j : Fin n) (v w : ColState M),
      ((List.ofFn fun r : Fin n ↦ opCDiv (C ∘ a) (C ∘ b) (C (x r))
          (Function.update (C ∘ y) j X r)).prod v w).natDegree ≤
        (∑ k : Fin M, (v k).toNat) + j.val
  | 0, _, _, j, _, _ => Fin.elim0 j
  | n + 1, x, y, j, v, w => by
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun u _ ↦ ?_
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · rw [show (List.ofFn fun r : Fin n ↦ opCDiv (C ∘ a) (C ∘ b) (C (x r.succ))
          (Function.update (C ∘ y) 0 X r.succ)).prod =
          ((List.ofFn fun r : Fin n ↦ opCDiv a b (x r.succ) (y r.succ)).prod).map C by
          rw [map_list_prod_matrix, List.map_ofFn]
          exact congrArg List.prod (congrArg List.ofFn (funext fun _ ↦ by simp [map_opCDiv])),
        Matrix.map_apply]
      exact Polynomial.natDegree_mul_le.trans (by
        rw [Polynomial.natDegree_C, Nat.add_zero]; simpa using natDegree_opCDiv_le a b (x 0) v u)
    · rw [show opCDiv (C ∘ a) (C ∘ b) (C (x 0)) (Function.update (C ∘ y) j'.succ X 0) =
          (opCDiv a b (x 0) (y 0)).map C by
          simp [map_opCDiv, Function.update_of_ne (Fin.succ_ne_zero j').symm], Matrix.map_apply]
      by_cases h0 : opCDiv a b (x 0) (y 0) v u = 0
      · simp [h0]
      · have hcnt := opCDiv_path_count a b (x 0) (y 0) h0
        refine Polynomial.natDegree_mul_le.trans ?_; rw [Polynomial.natDegree_C, zero_add]
        have heq (i : Fin n) : Function.update (C ∘ y) j'.succ X i.succ =
            Function.update (C ∘ (y ∘ Fin.succ)) j' X i := by
          simp [Function.update_apply, Fin.succ_inj]
        simp_rw [heq]
        exact (natDegree_prod_opCDiv_update_le a b (x ∘ Fin.succ) (y ∘ Fin.succ) j' u w).trans
          (by simp only [Fin.val_succ]; omega)

private theorem type2Div_step_domain {D : Type*} [CommRing D] [IsDomain D] {n M : ℕ}
    (a b : Fin M → D) {x : Fin n → D} (hxx : Function.Injective x) (y : Fin n → D)
    (α : Fin n → Fin M) (j : Fin n) (hxy : ∀ k : Fin n, k.val < j.val → x k + y k ≠ 0) :
    type2Div a b x y α * (∏ i : Fin n with i < j, (x i - x j)) =
      (∏ i : Fin n with i < j, (x i + y j)) * type2Div a b x (Function.update y j (-x j)) α := by
  let L : Polynomial D := type2Div (C ∘ a) (C ∘ b) (C ∘ x) (Function.update (C ∘ y) j X) α *
    C (∏ i : Fin n with i < j, (x i - x j))
  let Rpoly : Polynomial D := (∏ i : Fin n with i < j, (C (x i) + X)) *
    C (type2Div a b x (Function.update y j (-x j)) α)
  have hL_eval (z : D) : eval z L =
      type2Div a b x (Function.update y j z) α * (∏ i : Fin n with i < j, (x i - x j)) := by
    simp only [L, Polynomial.eval_mul, Polynomial.eval_C]; congr 1
    simpa only [Polynomial.coe_evalRingHom,
      show eval z ∘ Function.update (C ∘ y) j X = Function.update y j z from
        funext fun r ↦ by by_cases hr : r = j <;> simp [hr],
      show eval z ∘ (C ∘ a) = a by ext; simp, show eval z ∘ (C ∘ b) = b by ext; simp,
      show eval z ∘ (C ∘ x) = x by ext; simp] using
      map_type2Div (evalRingHom z) (C ∘ a) (C ∘ b) (C ∘ x) (Function.update (C ∘ y) j X) α
  have hdegL : L.natDegree ≤ j.val := Polynomial.natDegree_mul_le.trans (by
    rw [Polynomial.natDegree_C, Nat.add_zero]
    simpa [type2Div] using
      natDegree_prod_opCDiv_update_le a b x y j (fun _ ↦ false) (botStateOfCols α))
  have hdegR : Rpoly.natDegree ≤ j.val := Polynomial.natDegree_mul_le.trans (by
    rw [Polynomial.natDegree_C, Nat.add_zero]
    have hc := card_image_of_injective (univ.filter fun i : Fin n ↦ i < j) Fin.val_injective
    rw [show (univ.filter fun i : Fin n ↦ i < j) = (univ.filter fun i : Fin n ↦ i.val < j.val)
      from rfl, ← filter_lt_image_val n j.val (le_of_lt j.isLt), card_range] at hc
    exact (natDegree_prod_deg_le_one _ (fun i ↦ C (x i) + X) fun _ _ ↦
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)).trans
      hc.symm.le)
  have hLR : L = Rpoly := sub_eq_zero.mp <|
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (L - Rpoly)
      (f := fun r : Fin (j.val + 1) ↦ -x ⟨r.val, by omega⟩)
      (fun _ _ h ↦ Fin.ext (Fin.mk.inj (hxx (neg_inj.mp h)))) (fun r ↦ by
        rw [Polynomial.eval_sub, sub_eq_zero, hL_eval]
        simp only [Rpoly, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X]
        by_cases hrj : r.val = j.val
        · rw [show (⟨r.val, by omega⟩ : Fin n) = j from Fin.ext hrj, mul_comm]
          exact congrArg (· * _) (prod_congr rfl fun _ _ ↦ by ring)
        · let r' : Fin n := ⟨r.val, by omega⟩
          have hij : r' < j := by change r.val < j.val; omega
          have h0 := prod_opCDiv_eq_zero_of_neg a b x (Function.update y j (-x r')) r' j hij
            (by simp) fun k _ hkj ↦ by
              rw [Function.update_of_ne (ne_of_lt (Fin.lt_def.mpr hkj))]; exact hxy k hkj
          rw [show type2Div a b x (Function.update y j (-x r')) α = 0 by simp [type2Div, h0],
            prod_eq_zero (f := fun i : Fin n ↦ x i + -x r') (mem_filter.mpr ⟨mem_univ r', hij⟩)
              (by ring), zero_mul, zero_mul])
      (((Polynomial.natDegree_sub_le L Rpoly).trans (max_le hdegL hdegR)).trans_lt (by simp))
  have hev := congrArg (eval (y j)) hLR; rw [hL_eval, Function.update_eq_self] at hev
  simpa [Rpoly, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X] using hev

private theorem type2Div_factor_y_domain {D : Type*} [CommRing D] [IsDomain D] {n M : ℕ}
    (a b : Fin M → D) {x y : Fin n → D} (hxx : Function.Injective x)
    (hxy : ∀ i : Fin n, x i + y i ≠ 0) (α : Fin n → Fin M) :
    type2Div a b x y α * (∏ i : Fin n, ∏ j : Fin n with i < j, (x i - x j)) =
      (∏ i : Fin n, ∏ j : Fin n with i < j, (x i + y j)) * type2Div a b x (-x) α := by
  let yStage (m : ℕ) (r : Fin n) : D := if r.val < m then y r else -x r
  have hrec : ∀ m ≤ n, type2Div a b x (yStage m) α *
        (∏ j : Fin n with j.val < m, ∏ i : Fin n with i < j, (x i - x j)) =
      (∏ j : Fin n with j.val < m, ∏ i : Fin n with i < j, (x i + y j)) *
        type2Div a b x (-x) α := fun m ↦ by
    induction m with
    | zero => intro _; simp [show yStage 0 = -x from funext fun r ↦ by simp [yStage]]
    | succ m ih =>
      intro hm; let j : Fin n := ⟨m, hm⟩
      have hupd : Function.update (yStage (m + 1)) j (-x j) = yStage m := funext fun r ↦ by
        by_cases hr : r = j
        · subst hr; simp [yStage, j]
        · have : r.val ≠ m := fun h ↦ hr (Fin.ext h)
          simp only [Function.update_of_ne hr, yStage]; split_ifs <;> first | rfl | omega
      have hstep := type2Div_step_domain a b hxx (yStage (m + 1)) α j fun k hkj ↦ by
        simpa [yStage, show k.val < m + 1 by dsimp [j] at hkj; omega] using hxy k
      rw [hupd, show yStage (m + 1) j = y j by simp [yStage, j]] at hstep
      rw [show (univ.filter fun r : Fin n ↦ r.val < m + 1) =
            insert j (univ.filter fun r : Fin n ↦ r.val < m) by
            ext r; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, j]; omega,
        prod_insert (by simp [j]), prod_insert (by simp [j]), ← mul_assoc, hstep,
        mul_assoc, ih (Nat.le_of_succ_le hm), mul_assoc]
  simpa only [show yStage n = y from funext fun r ↦ by dsimp [yStage]; rw [ite_eq_left r.isLt],
    show (univ.filter fun r : Fin n ↦ r.val < n) = univ by ext; simp, prod_lt_comm]
    using hrec n le_rfl

private theorem ite_mul_ite_zero {R : Type*} [MulZeroClass R] {p q : Prop}
    [Decidable p] [Decidable q] (a b : R) :
    (if p then a else 0) * (if q then b else 0) = if p ∧ q then a * b else 0 := by
  split_ifs <;> simp_all

private theorem opD_cancel_apply {R : Type*} [CommRing R] :
    ∀ {M : ℕ} (a b : Fin M → R) (x : R) (v w : ColState M),
      opD a b x (-x) v w =
        if v = w then ∏ k : Fin M, ((if v k then (-1 : R) else 1) * (x - a k)) else 0
  | 0, _, _, _, v, w => by rw [Subsingleton.elim v w]; simp [opD_def, opM_def]
  | M + 1, a, b, x, v, w => by
    rw [opD_def, opM_def, rowTransferOp_succ, Fintype.sum_bool]
    have hfalse : rowTransferOp (fun k ↦ vertexWeight x (-x) (a k.castSucc) (b k.castSucc))
        true false (v ∘ Fin.castSucc) (w ∘ Fin.castSucc) = 0 := by
      have hc : opC (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) x (-x) = 0 := by
        rw [← smul_opCDiv, add_neg_cancel, zero_smul]
      simpa [opC_def, opM_def] using congrFun (congrFun hc (v ∘ Fin.castSucc)) (w ∘ Fin.castSucc)
    have hvwL : vertexWeight x (-x) (a (Fin.last M)) (b (Fin.last M)) true (v (Fin.last M))
        (w (Fin.last M)) true = if v (Fin.last M) = w (Fin.last M) then
          (if v (Fin.last M) then (-1 : R) else 1) * (x - a (Fin.last M)) else 0 := by
      cases v (Fin.last M) <;> cases w (Fin.last M) <;> simp [vertexWeight_match', neg_add_eq_sub]
    have ih := opD_cancel_apply (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) x
      (v ∘ Fin.castSucc) (w ∘ Fin.castSucc)
    simp only [opD_def, opM_def, Function.comp_apply] at ih
    rw [hfalse, zero_mul, add_zero, ih, hvwL, ite_mul_ite_zero, Fin.prod_univ_castSucc]
    exact ite_congr (propext ⟨fun ⟨hp, hl⟩ ↦ funext (Fin.lastCases hl (congrFun hp)),
      fun h ↦ ⟨congrArg (· ∘ _) h, congrFun h _⟩⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)

private theorem opCDiv_cancel_apply {R : Type*} [CommRing R] :
    ∀ {M : ℕ} (a b : Fin M → R) (x : R) (v w : ColState M),
      opCDiv a b x (-x) v w =
        ∑ c : Fin M, if v c = false ∧ w = Function.update v c true then
            (-1 : R) ^ ((univ.filter fun k : Fin M ↦ k < c ∧ v k = true).card) *
              (∏ k : Fin M with k < c, (x - a k)) * (∏ k : Fin M with c < k, (1 - b k * x))
          else 0
  | 0, _, _, _, _, _ => by simp [opCDiv]
  | M + 1, a, b, x, v, w => by
    have hvwL : vertexWeight x (-x) (a (Fin.last M)) (b (Fin.last M)) false (v (Fin.last M))
        (w (Fin.last M)) false =
        if v (Fin.last M) = w (Fin.last M) then 1 - b (Fin.last M) * x else 0 := by
      cases v (Fin.last M) <;> cases w (Fin.last M) <;> simp [vertexWeight_match', sub_eq_add_neg]
    rw [opCDiv, Matrix.of_apply, Fin.sum_univ_castSucc, hvwL,
      opCDiv_cancel_apply (a ∘ Fin.castSucc) (b ∘ Fin.castSucc), opD_cancel_apply]
    simp only [Function.comp_apply, sum_mul]; congr 1
    · refine sum_congr rfl fun c _ ↦ ?_
      have hneL := (Fin.ne_of_lt (Fin.castSucc_lt_last c)).symm
      rw [ite_mul_ite_zero]
      refine ite_congr (propext ⟨fun ⟨⟨h1, h2⟩, hl⟩ ↦ ⟨h1, funext (Fin.lastCases
          (by simp [hl, Function.update_of_ne hneL]) fun r ↦ by
            simpa [Function.update_apply, Fin.castSucc_inj] using congrFun h2 r)⟩,
        fun ⟨h1, hw⟩ ↦ ⟨⟨h1, funext fun r ↦ by
            simpa [Function.update_apply, Fin.castSucc_inj] using congrFun hw r.castSucc⟩,
          by simpa [Function.update_of_ne hneL] using (congrFun hw (Fin.last M)).symm⟩⟩)
        (fun _ ↦ ?_) (fun _ ↦ rfl)
      have hnotlt : ¬ (Fin.last M < c.castSucc) := not_lt_of_ge (le_of_lt (Fin.castSucc_lt_last c))
      have hc1 := filter_castSucc_image (fun k : Fin (M + 1) ↦ k < c.castSucc ∧ v k = true)
        (by simp [hnotlt])
      simp only [Fin.castSucc_lt_castSucc_iff] at hc1
      rw [hc1, card_image_of_injective _ (Fin.castSucc_injective M),
        prod_filter_castSucc (fun k : Fin (M + 1) ↦ k < c.castSucc) hnotlt,
        prod_filter_gt_castSucc c]; simp only [Fin.castSucc_lt_castSucc_iff]; ring
    · rw [ite_mul_ite_zero]
      refine ite_congr (propext ⟨fun ⟨hp, hl⟩ ↦ by
          cases hv : v (Fin.last M) <;> cases hw' : w (Fin.last M) <;> simp [hv, hw'] at hl
          exact ⟨rfl, funext (Fin.lastCases (by simp [hw']) fun r ↦ by
            simpa [Function.update_of_ne (Fin.ne_of_lt (Fin.castSucc_lt_last r))]
              using (congrFun hp r).symm)⟩,
        fun ⟨hv, hw⟩ ↦ ⟨funext fun r ↦ by
            simpa [Function.update_of_ne (Fin.ne_of_lt (Fin.castSucc_lt_last r))]
              using (congrFun hw r.castSucc).symm, by simp [hv, hw]⟩⟩) (fun _ ↦ ?_) (fun _ ↦ rfl)
      have hcard := filter_castSucc_image
        (fun k : Fin (M + 1) ↦ k < Fin.last M ∧ v k = true) (by simp)
      simp only [Fin.castSucc_lt_last, true_and] at hcard
      rw [mul_one, filter_false_of_mem fun k _ ↦ not_lt_of_ge (Fin.le_last k), prod_empty, mul_one,
        prod_filter_castSucc (fun k : Fin (M + 1) ↦ k < Fin.last M) (by simp),
        filter_true_of_mem fun r _ ↦ Fin.castSucc_lt_last r, prod_mul_distrib,
        show (∏ r : Fin M, (if v r.castSucc = true then (-1 : R) else 1)) =
          (-1 : R) ^ (univ.filter fun r : Fin M ↦ v r.castSucc = true).card by
          rw [← prod_filter]; simp, hcard, card_image_of_injective _ (Fin.castSucc_injective M)]

private theorem type2Div_cancel_eq_det {R : Type*} [CommRing R] {M : ℕ} (a b : Fin M → R) :
    ∀ {n : ℕ} (x : Fin n → R) {α : Fin n → Fin M}, StrictAnti α →
      type2Div a b x (-x) α =
        (Matrix.of fun i j : Fin n ↦ (∏ k : Fin M with k < α j, (x i - a k)) *
          (∏ k : Fin M with α j < k, (1 - b k * x i))).det
  | 0, _, α, _ => by
    simp [type2Div,
      show botStateOfCols α = fun _ ↦ false from funext fun _ ↦ by simp [botStateOfCols]]
  | n + 1, x, α, hα => by
    let Mat : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j ↦
      (∏ k : Fin M with k < α j, (x i - a k)) * (∏ k : Fin M with α j < k, (1 - b k * x i))
    rw [type2Div, show (List.ofFn fun i : Fin (n + 1) ↦ opCDiv a b (x i) ((-x) i)) =
        (List.ofFn fun i : Fin n ↦ opCDiv a b (x i.castSucc) (-x i.castSucc)).concat
          (opCDiv a b (x (Fin.last n)) (-x (Fin.last n))) by rw [List.ofFn_succ']; rfl,
      List.prod_concat, Matrix.mul_apply]
    let vSub (j : Fin (n + 1)) : ColState M := botStateOfCols (α ∘ j.succAbove)
    have hvSub_false (j : Fin (n + 1)) : vSub j (α j) = false :=
      decide_eq_false fun ⟨r, hr⟩ ↦ Fin.succAbove_ne j r (hα.injective hr)
    have hvSub_upd (j : Fin (n + 1)) : Function.update (vSub j) (α j) true = botStateOfCols α :=
      funext fun k ↦ by
        by_cases hk : k = α j
        · subst hk; simp [botStateOfCols_apply]
        · simp only [Function.update_of_ne hk, vSub, botStateOfCols_apply, decide_eq_decide,
            Set.mem_range, Function.comp_apply]
          exact ⟨fun ⟨r, hr⟩ ↦ ⟨j.succAbove r, hr⟩, fun ⟨m, hm⟩ ↦
            let ⟨r, hr⟩ := Fin.exists_succAbove_eq (fun h : m = j ↦ hk (hm ▸ congrArg α h))
            ⟨r, hr ▸ hm⟩⟩
    have hvSub_true {j₁ j₂ : Fin (n + 1)} (hne : j₁ ≠ j₂) : vSub j₂ (α j₁) = true := by
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne; simp [vSub, botStateOfCols_apply]
    have hvSub_inj : Function.Injective vSub := fun j₁ j₂ hj ↦ by_contra fun hne ↦ by
      have hf := hvSub_false j₁; rw [hj, hvSub_true hne] at hf; exact Bool.false_ne_true hf.symm
    have hmem_range {v : ColState M} {c : Fin M} (h : botStateOfCols α = Function.update v c true) :
        c ∈ Set.range α := by
      simpa [botStateOfCols_apply] using show botStateOfCols α c = true by rw [h]; simp
    rw [← sum_subset (subset_univ (univ.image vSub)), sum_image fun _ _ _ _ h ↦ hvSub_inj h,
      Matrix.det_succ_row Mat (Fin.last n)]
    · refine sum_congr rfl fun j _ ↦ ?_
      rw [show (List.ofFn fun i : Fin n ↦ opCDiv a b (x i.castSucc) (-x i.castSucc)).prod
          (fun _ ↦ false) (vSub j) = (Mat.submatrix (Fin.last n).succAbove j.succAbove).det from
          (type2Div_cancel_eq_det a b (x ∘ Fin.castSucc)
            (hα.comp_strictMono (Fin.strictMono_succAbove j))).trans (congrArg Matrix.det
              (Matrix.ext fun _ _ ↦ by simp [Mat, Fin.succAbove_last])),
        opCDiv_cancel_apply, Fintype.sum_eq_single (α j)]
      · rw [ite_eq_left ⟨hvSub_false j, (hvSub_upd j).symm⟩]
        have hcard : (univ.filter fun k : Fin M ↦ k < α j ∧ vSub j k = true).card = n - j.val := by
          rw [show (univ.filter fun k : Fin M ↦ k < α j ∧ vSub j k = true) =
              (univ.filter fun r : Fin (n + 1) ↦ j < r).image α by
              ext k; simp only [mem_filter, mem_univ, true_and, mem_image, vSub,
                botStateOfCols_apply, decide_eq_true_eq, Set.mem_range, Function.comp_apply]
              exact ⟨fun ⟨hlt, r, hr⟩ ↦ ⟨j.succAbove r, hα.lt_iff_gt.mp (hr ▸ hlt), hr⟩,
                fun ⟨r, hr, h⟩ ↦ h ▸ ⟨hα hr,
                  let ⟨m, hm⟩ := Fin.exists_succAbove_eq (ne_of_gt hr); ⟨m, hm ▸ rfl⟩⟩⟩,
            card_image_of_injective _ hα.injective, ← card_range (n - j.val)]
          exact card_bij (fun r _ ↦ r.val - j.val - 1)
            (fun _ hr ↦ mem_range.mpr (by have := (mem_filter.mp hr).2; omega))
            (fun _ h₁ _ h₂ h ↦ Fin.ext (by
              have := (mem_filter.mp h₁).2; have := (mem_filter.mp h₂).2; omega))
            fun m hm ↦ ⟨⟨j.val + 1 + m, by have := mem_range.mp hm; omega⟩,
              mem_filter.mpr ⟨mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩, by dsimp; omega⟩
        rw [hcard, show (-1 : R) ^ (n - j.val) = (-1 : R) ^ ((Fin.last n : ℕ) + (j : ℕ)) by
            rw [show (Fin.last n : ℕ) + (j : ℕ) = (n - j.val) + 2 * j.val by simp; omega,
              pow_add, pow_mul]; simp]; dsimp only [Mat, Matrix.of_apply]; ring
      · intro c hc; rw [ite_eq_right]; rintro ⟨hvc, hupd⟩
        obtain ⟨j', rfl⟩ := hmem_range hupd; refine hc (congrArg α ?_)
        by_contra hne; rw [hvSub_true hne] at hvc; exact Bool.false_ne_true hvc.symm
    · intro v _ hvnot
      rw [opCDiv_cancel_apply, sum_eq_zero fun c _ ↦ by
          rw [ite_eq_right]; rintro ⟨hvc, hupd⟩; obtain ⟨j, rfl⟩ := hmem_range hupd
          apply hvnot; refine mem_image.mpr ⟨j, mem_univ j, funext fun k ↦ ?_⟩
          by_cases hk : k = α j
          · subst hk; rw [hvSub_false, hvc]
          · have h1 := congrFun hupd k; have h2 := congrFun (hvSub_upd j).symm k
            rw [Function.update_of_ne hk] at h1 h2; exact h2.symm.trans h1, mul_zero]

/-- **Proposition `lem:determinantfortype2`** (cleared-denominator polynomial form over any
commutative ring $R$, Section 3.4, eq. 899): determinant formula for $Z_\alpha(x, y; a, b)$ when
$\alpha_1 > \dots > \alpha_n$ (`StrictAnti α`). -/
theorem type2PartitionFn_det_poly {R : Type*} [CommRing R] {n M : ℕ}
    (a b : Fin M → R) (x y : Fin n → R) {α : Fin n → Fin M} (hα : StrictAnti α) :
    type2PartitionFn a b x y α *
        (∏ i : Fin n, ∏ j : Fin n with i < j, (x i - x j)) =
      (∏ i : Fin n, (x i + y i)) *
        (∏ i : Fin n, ∏ j : Fin n with i < j, (x i + y j)) *
        (Matrix.of fun i j : Fin n ↦
          (∏ k : Fin M with k < α j, (x i - a k)) *
            (∏ k : Fin M with α j < k, (1 - b k * x i))).det := by
  rw [type2PartitionFn_eq_mul_type2Div, mul_assoc, mul_assoc]; congr 1
  let uL (t : Fin 2) (k : Fin M) : MvPolynomial ((Fin 2 × Fin M) ⊕ (Fin 2 × Fin n)) ℤ :=
    MvPolynomial.X (Sum.inl (t, k))
  let uR (t : Fin 2) (i : Fin n) : MvPolynomial ((Fin 2 × Fin M) ⊕ (Fin 2 × Fin n)) ℤ :=
    MvPolynomial.X (Sum.inr (t, i))
  have huniv := type2Div_factor_y_domain (uL 0) (uL 1) (x := uR 0) (y := uR 1)
    (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj (MvPolynomial.X_injective h))).2)
    (fun i ↦ mvSum_ne_zero (Sum.inr (0, i)) (Sum.inr (1, i))) α
  rw [type2Div_cancel_eq_det (uL 0) (uL 1) (uR 0) hα] at huniv
  let φ : MvPolynomial ((Fin 2 × Fin M) ⊕ (Fin 2 × Fin n)) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) fun
      | Sum.inl (0, k) => a k | Sum.inl (1, k) => b k
      | Sum.inr (0, i) => x i | Sum.inr (1, i) => y i
  have hφ := congrArg φ huniv
  simp only [map_mul, map_type2Div, RingHom.map_det, show φ ∘ uL 0 = a by ext; simp [φ, uL],
    show φ ∘ uL 1 = b by ext; simp [φ, uL], show φ ∘ uR 0 = x by ext; simp [φ, uR],
    show φ ∘ uR 1 = y by ext; simp [φ, uR]] at hφ
  rw [show (RingHom.mapMatrix φ) (Matrix.of fun i j : Fin n ↦
        (∏ k : Fin M with k < α j, (uR 0 i - uL 0 k)) *
          (∏ k : Fin M with α j < k, (1 - uL 1 k * uR 0 i))) =
      Matrix.of fun i j : Fin n ↦ (∏ k : Fin M with k < α j, (x i - a k)) *
        (∏ k : Fin M with α j < k, (1 - b k * x i)) from Matrix.ext fun i j ↦ by
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_mul, map_prod,
        map_sub, map_one, φ, uL, uR, MvPolynomial.eval₂Hom_X']] at hφ
  simpa [φ, uR, map_prod, map_sub, map_add] using hφ

/-- **Proposition `lem:determinantfortype2`** (rational form over a field $K$, Section 3.4,
eq. 899 with corrected inner product index $k$). -/
theorem type2PartitionFn_det {K : Type*} [Field K] {n M : ℕ}
    (a b : Fin M → K) (x y : Fin n → K) {α : Fin n → Fin M} (hα : StrictAnti α)
    (hbx : ∀ (i : Fin n) (k : Fin M), 1 - b k * x i ≠ 0)
    (hxx : ∀ i j : Fin n, i < j → x i ≠ x j) :
    type2PartitionFn a b x y α /
        (∏ i : Fin n, ∏ k : Fin M, (1 - b k * x i)) =
      (∏ i : Fin n, (x i + y i)) *
        (∏ i : Fin n, ∏ j : Fin n with i < j, ((x i + y j) / (x i - x j))) *
        (Matrix.of fun i j : Fin n ↦
          (∏ k : Fin M with k < α j, (x i - a k)) /
            (∏ k : Fin M with k ≤ α j, (1 - b k * x i))).det := by
  let rowDen (i : Fin n) : K := ∏ k : Fin M, (1 - b k * x i)
  let D : K := (Matrix.of fun i j : Fin n ↦
    (∏ k : Fin M with k < α j, (x i - a k)) / (∏ k : Fin M with k ≤ α j, (1 - b k * x i))).det
  have hden_ne : (∏ i : Fin n, rowDen i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun k _ ↦ hbx i k
  have hxx_ne : (∏ i : Fin n, ∏ j : Fin n with i < j, (x i - x j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (hxx i j (mem_filter.mp hj).2)
  have hdet_rel : (∏ i : Fin n, rowDen i) * D = (Matrix.of fun i j : Fin n ↦
      (∏ k : Fin M with k < α j, (x i - a k)) *
        (∏ k : Fin M with α j < k, (1 - b k * x i))).det := by
    rw [← Matrix.det_mul_column]; congr 1; ext i j; simp only [Matrix.of_apply, rowDen]
    rw [prod_split_le_gt (α j) (fun k ↦ 1 - b k * x i), mul_comm (∏ k : Fin M with k ≤ α j, _),
      mul_assoc, mul_div_cancel₀ _ (prod_ne_zero_iff.mpr fun k _ ↦ hbx i k), mul_comm]
  change type2PartitionFn a b x y α / (∏ i : Fin n, rowDen i) = (∏ i : Fin n, (x i + y i)) * _ * D
  simp_rw [prod_div_distrib]; rw [div_eq_iff hden_ne]; apply mul_right_cancel₀ hxx_ne
  rw [type2PartitionFn_det_poly a b x y hα, ← hdet_rel]
  linear_combination -(∏ i : Fin n, (x i + y i)) * ((∏ i : Fin n, rowDen i) * D) *
    div_mul_cancel₀ (∏ i : Fin n, ∏ j : Fin n with i < j, (x i + y j)) hxx_ne

/-- The strictly decreasing staircase index tuple $\rho_n = (n - 1, n - 2, \dots, 0)$ on `Fin n`
(corresponding to the paper's 1-indexed $(n, n - 1, \dots, 1)$). -/
def rhoAnti (n : ℕ) : Fin n → Fin n := fun j ↦ ⟨n - 1 - j.val, by omega⟩

@[simp, grind =]
theorem coe_rhoAnti (n : ℕ) (j : Fin n) : (rhoAnti n j : ℕ) = n - 1 - j.val := by rfl

/-- `rhoAnti n` is strictly antitone. -/
theorem strictAnti_rhoAnti (n : ℕ) : StrictAnti (rhoAnti n) := fun i j hij ↦ by
  have := Fin.lt_def.mp hij; change n - 1 - j.val < n - 1 - i.val; omega

/-- `rhoAnti n` is an involution (`rhoAnti n (rhoAnti n j) = j`). -/
@[simp, grind =]
theorem rhoAnti_rhoAnti (n : ℕ) (j : Fin n) : rhoAnti n (rhoAnti n j) = j :=
  Fin.ext (by have := j.isLt; simp [rhoAnti]; omega)

/-- **Theorem `thm:dwbc`** (Domain Wall Boundary Conditions, Section 3.4, eq. 944): unconditional
closed-product formula for $Z_{\rho_n; a, b}(x; y)$ over any commutative ring $R$. -/
theorem dwbc_partitionFn {R : Type*} [CommRing R] {n : ℕ} (a b x y : Fin n → R) :
    type2PartitionFn a b x y (rhoAnti n) =
      (∏ i : Fin n, (x i + y i)) *
        ∏ i : Fin n, ∏ j : Fin n with i < j, ((x i + y j) * (1 - a i * b j)) := by
  let u (t : Fin 4) (i : Fin n) : MvPolynomial (Fin 4 × Fin n) ℤ := MvPolynomial.X (t, i)
  have hpoly := type2PartitionFn_det_poly (u 0) (u 1) (u 2) (u 3) (strictAnti_rhoAnti n)
  rw [show (Matrix.of fun i j : Fin n ↦ (∏ k : Fin n with k < rhoAnti n j, (u 2 i - u 0 k)) *
      (∏ k : Fin n with rhoAnti n j < k, (1 - u 1 k * u 2 i))) =
      Matrix.of fun i j : Fin n ↦ (∏ k : Fin n with k.val < n - 1 - j.val, (u 2 i - u 0 k)) *
        (∏ k : Fin n with n - j.val ≤ k.val, (1 - u 1 k * u 2 i)) from Matrix.ext fun i j ↦ by
      simp only [Matrix.of_apply]; congr 2; refine filter_congr fun k _ ↦ ?_
      have := j.isLt; simp only [Fin.lt_def, coe_rhoAnti]; constructor <;> intro <;> omega,
    vandermondeType_det_poly] at hpoly
  have hcancel := mul_right_cancel₀
    (prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun j hj h0 ↦
      ne_of_lt (mem_filter.mp hj).2
        (Prod.mk.inj (MvPolynomial.X_injective (sub_eq_zero.mp h0))).2)
    (hpoly.trans (show _ = ((∏ i : Fin n, (u 2 i + u 3 i)) *
        ∏ i : Fin n, ∏ j : Fin n with i < j, ((u 2 i + u 3 j) * (1 - u 0 i * u 1 j))) *
        (∏ i : Fin n, ∏ j : Fin n with i < j, (u 2 i - u 2 j)) by
      simp_rw [prod_mul_distrib]; ring))
  simpa only [type2PartitionFn_eq_mul_type2Div, map_mul, map_type2Div, eval4Hom, u,
    Function.comp_def, MvPolynomial.eval₂Hom_X', map_prod, map_add, map_sub, map_one] using
    congrArg (eval4Hom a b x y) hcancel

end Type2AndDWBC

/-! ### Berele–Regev factorization (`lem:bereleregevf`), dual DWBC, and box value -/

section BereleRegevAndBox

/-- Partition function $Z^*_\beta(x, y; a, b)$ on $n$ rows and $M_1$ columns with left boundary
all `false` ($0$), right boundary all `true` ($1$), top boundary `botStateOfCols β`, and bottom
boundary all `false` ($0$) (Figure `fig:factorization`, left half). -/
def starPartitionFn {R : Type*} [CommRing R] {n M₁ : ℕ}
    (a b : Fin M₁ → R) (x y : Fin n → R) (β : Fin n → Fin M₁) : R :=
  gridPartitionFn (fun i k ↦ vertexWeight (x i) (y i) (a k) (b k))
    (fun _ ↦ false) (fun _ ↦ true) (botStateOfCols β) (fun _ ↦ false)

theorem starPartitionFn_def {R : Type*} [CommRing R] {n M₁ : ℕ}
    (a b : Fin M₁ → R) (x y : Fin n → R) (β : Fin n → Fin M₁) :
    starPartitionFn a b x y β =
      gridPartitionFn (fun i k ↦ vertexWeight (x i) (y i) (a k) (b k))
        (fun _ ↦ false) (fun _ ↦ true) (botStateOfCols β) (fun _ ↦ false) := by rfl

/-- Berele–Regev-type two-sided partition function $Z^{BR}_{\alpha, \beta}(x, y; a, b)$ on $n$
rows and $M_1 + M_2$ columns with parameters `Fin.append aL aR`, `Fin.append bL bR`, empty
left/right boundaries, top boundary `Fin.append (botStateOfCols β) (fun _ ↦ false)`, and bottom
boundary `Fin.append (fun _ ↦ false) (botStateOfCols α)` (Section 3.4, eq. 1017). -/
def bereleRegevPartitionFn {R : Type*} [CommRing R] {n M₁ M₂ : ℕ}
    (aL bL : Fin M₁ → R) (aR bR : Fin M₂ → R) (x y : Fin n → R)
    (β : Fin n → Fin M₁) (α : Fin n → Fin M₂) : R :=
  gridPartitionFn
    (fun i k ↦ vertexWeight (x i) (y i) (Fin.append aL aR k) (Fin.append bL bR k))
    (fun _ ↦ false) (fun _ ↦ false)
    (Fin.append (botStateOfCols β) (fun _ ↦ false))
    (Fin.append (fun _ ↦ false) (botStateOfCols α))

theorem bereleRegevPartitionFn_def {R : Type*} [CommRing R] {n M₁ M₂ : ℕ}
    (aL bL : Fin M₁ → R) (aR bR : Fin M₂ → R) (x y : Fin n → R)
    (β : Fin n → Fin M₁) (α : Fin n → Fin M₂) :
    bereleRegevPartitionFn aL bL aR bR x y β α =
      gridPartitionFn
        (fun i k ↦ vertexWeight (x i) (y i) (Fin.append aL aR k) (Fin.append bL bR k))
        (fun _ ↦ false) (fun _ ↦ false)
        (Fin.append (botStateOfCols β) (fun _ ↦ false))
        (Fin.append (fun _ ↦ false) (botStateOfCols α)) := by rfl

private theorem card_botStateOfCols_eq {n M : ℕ} {β : Fin n → Fin M} (hβ : Function.Injective β) :
    ∑ k : Fin M, (botStateOfCols β k).toNat = n := by
  rw [show (∑ k : Fin M, (botStateOfCols β k).toNat) =
      (univ.filter fun k : Fin M ↦ botStateOfCols β k = true).card by
      rw [card_filter]; exact sum_congr rfl fun k _ ↦ by cases botStateOfCols β k <;> simp,
    show (univ.filter fun k : Fin M ↦ botStateOfCols β k = true) = univ.image β by
      ext; simp [botStateOfCols_apply, eq_comm], card_image_of_injective _ hβ, card_fin]

/-- **Proposition `lem:bereleregevf`** (Berele–Regev-type factorization, Section 3.4, eq. 1018):
when $\beta : \mathrm{Fin}\,n \to \mathrm{Fin}\,M_1$ is injective ($n$ paths enter the left half at
the top), all $n$ paths must cross the $n$ middle horizontal edges from left to right, so
$Z^{BR}_{\alpha, \beta}(x, y; a, b) = Z^*_\beta(x, y; a_L, b_L)\, Z_\alpha(x, y; a_R, b_R)$. -/
theorem bereleRegev_factorization {R : Type*} [CommRing R] {n M₁ M₂ : ℕ}
    (aL bL : Fin M₁ → R) (aR bR : Fin M₂ → R) (x y : Fin n → R)
    {β : Fin n → Fin M₁} (hβ : Function.Injective β) (α : Fin n → Fin M₂) :
    bereleRegevPartitionFn aL bL aR bR x y β α =
      starPartitionFn aL bL x y β * type2PartitionFn aR bR x y α := by
  rw [bereleRegevPartitionFn_def, starPartitionFn_def, type2PartitionFn_def,
    gridPartitionFn_def, gridPartitionFn_def, gridPartitionFn_def]
  let SL := {v : Fin (n + 1) → ColState M₁ //
    v 0 = botStateOfCols β ∧ v (Fin.last n) = fun _ ↦ false}
  let SR := {v : Fin (n + 1) → ColState M₂ //
    v 0 = (fun _ ↦ false) ∧ v (Fin.last n) = botStateOfCols α}
  let SAll := {v : Fin (n + 1) → ColState (M₁ + M₂) //
      v 0 = Fin.append (botStateOfCols β) (fun _ ↦ false) ∧
      v (Fin.last n) = Fin.append (fun _ ↦ false) (botStateOfCols α)}
  let wL (v : Fin (n + 1) → ColState M₁) (m : Fin n → Bool) : R :=
    ∏ i : Fin n, opM aL bL (x i) (y i) false (m i) (v i.castSucc) (v i.succ)
  let wR (v : Fin (n + 1) → ColState M₂) (m : Fin n → Bool) : R :=
    ∏ i : Fin n, opM aR bR (x i) (y i) (m i) false (v i.castSucc) (v i.succ)
  let projL (v : Fin (n + 1) → ColState (M₁ + M₂)) (r) (k : Fin M₁) := v r (Fin.castAdd M₂ k)
  let projR (v : Fin (n + 1) → ColState (M₁ + M₂)) (r) (k : Fin M₂) := v r (Fin.natAdd M₁ k)
  have hpL (s : SAll) : projL s.1 0 = botStateOfCols β ∧ projL s.1 (Fin.last n) = fun _ ↦ false :=
    ⟨funext fun k ↦ by simp [projL, s.2.1], funext fun k ↦ by simp [projL, s.2.2]⟩
  have hrow (v : Fin (n + 1) → ColState (M₁ + M₂)) :
      (∏ i : Fin n, rowTransferOp (fun k ↦ vertexWeight (x i) (y i) (Fin.append aL aR k)
        (Fin.append bL bR k)) false false (v i.castSucc) (v i.succ)) =
      ∑ m : Fin n → Bool, wL (projL v) m * wR (projR v) m := by
    simp_rw [wL, wR, projL, projR, rowTransferOp_add, ← opM_def, Fin.append_left, Fin.append_right,
      opM_def, rowTransferOp_apply]; rw [Fintype.prod_sum]; simp_rw [prod_mul_distrib]
  have hcollapse (s : SAll) :
      (∑ m : Fin n → Bool, wL (projL s.1) m * wR (projR s.1) m) =
        wL (projL s.1) (fun _ ↦ true) * wR (projR s.1) (fun _ ↦ true) := by
    refine Fintype.sum_eq_single (fun _ ↦ true) fun m hm ↦ by_contra fun hmul ↦ ?_
    have hcons : ∀ (r : ℕ) (hr : r ≤ n), (∑ k : Fin M₁, (projL s.1 0 k).toNat) =
        (∑ k : Fin M₁, (projL s.1 ⟨r, Nat.lt_succ_of_le hr⟩ k).toNat) +
          ∑ i : Fin n with i.val < r, (m i).toNat := fun r ↦ by
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have hc := opM_path_count aL bL (x ⟨r, hr⟩) (y ⟨r, hr⟩) false (m ⟨r, hr⟩)
          fun h0 ↦ left_ne_zero_of_mul hmul (prod_eq_zero (mem_univ ⟨r, hr⟩) h0)
        rw [ih (Nat.le_of_succ_le hr), show (univ.filter fun i : Fin n ↦ i.val < r + 1) =
            insert ⟨r, hr⟩ (univ.filter fun i : Fin n ↦ i.val < r) by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega,
          sum_insert (by simp)]; dsimp at hc ⊢; omega
    have htot := hcons n le_rfl
    rw [(hpL s).1, card_botStateOfCols_eq hβ,
      show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl, (hpL s).2,
      show (univ.filter fun i : Fin n ↦ i.val < n) = univ by ext; simp] at htot
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, m i₀ = false := by
      by_contra hall; apply hm; funext i; cases hmi : m i <;> simp_all
    have hlt : ∑ i : Fin n, (m i).toNat < n :=
      (sum_lt_sum (g := fun _ ↦ 1) (fun i _ ↦ by cases m i <;> simp)
        ⟨i₀, mem_univ i₀, by simp [hi₀]⟩).trans_eq (by simp)
    simp only [Bool.toNat_false, sum_const_zero, zero_add] at htot; omega
  let e : SAll ≃ SL × SR :=
    ⟨fun s ↦ (⟨projL s.1, hpL s⟩, ⟨projR s.1,
        ⟨funext fun k ↦ by simp [projR, s.2.1], funext fun k ↦ by simp [projR, s.2.2]⟩⟩),
      fun p ↦ ⟨fun r ↦ Fin.append (p.1.1 r) (p.2.1 r),
        ⟨funext fun _ ↦ by simp [p.1.2.1, p.2.2.1], funext fun _ ↦ by simp [p.1.2.2, p.2.2.2]⟩⟩,
      fun _ ↦ Subtype.ext (funext fun _ ↦ funext fun k ↦
        Fin.addCases (fun _ ↦ by simp [projL]) (fun _ ↦ by simp [projR]) k),
      fun ⟨_, _⟩ ↦ Prod.ext (Subtype.ext (funext fun _ ↦ funext fun k ↦ Fin.append_left _ _ k))
        (Subtype.ext (funext fun _ ↦ funext fun k ↦ Fin.append_right _ _ k))⟩
  simp_rw [hrow, hcollapse]
  refine (Fintype.sum_equiv e _
    (fun p : SL × SR ↦ wL p.1.1 (fun _ ↦ true) * wR p.2.1 (fun _ ↦ true)) (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_prod_type]; simp_rw [← opM_def]
  exact (sum_mul_sum (univ : Finset SL) (univ : Finset SR)
    (fun pL ↦ wL pL.1 (fun _ ↦ true)) (fun pR ↦ wR pR.1 (fun _ ↦ true))).symm

private theorem vertexWeight_refl_comp {R : Type*} [CommRing R] (x y a b : R) (l t bt r : Bool) :
    (x + y) ^ r.toNat * (1 - a * b) ^ bt.toNat * vertexWeight x y a b l t bt r =
      (x + y) ^ l.toNat * (1 - a * b) ^ t.toNat * vertexWeight y x (-a) (-b) r (!t) (!bt) l := by
  cases l <;> cases t <;> cases bt <;> cases r <;> simp only [Bool.not_false, Bool.not_true,
    Bool.toNat_false, Bool.toNat_true, pow_zero, pow_one, vertexWeight_match'] <;> ring

private theorem map_gridPartitionFn_vertexWeight {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {n m : ℕ} (a b : Fin m → R) (x y : Fin n → R)
    (lB rB : Fin n → Bool) (tB bB : ColState m) :
    f (gridPartitionFn (fun i k ↦ vertexWeight (x i) (y i) (a k) (b k)) lB rB tB bB) =
      gridPartitionFn (fun i k ↦ vertexWeight (f (x i)) (f (y i)) (f (a k)) (f (b k)))
        lB rB tB bB := by
  simp [gridPartitionFn_def, rowTransferOp_apply, map_sum, map_prod, map_vertexWeight]

private def rhoEquiv (n : ℕ) : Fin n ≃ Fin n :=
  ⟨rhoAnti n, rhoAnti n, rhoAnti_rhoAnti n, rhoAnti_rhoAnti n⟩

private theorem starDWBC_mul_eq_domain {D : Type*} [CommRing D] [IsDomain D] {n : ℕ}
    (aL bL x y : Fin n → D) (hx_ne : ∀ i : Fin n, x i + y i ≠ 0)
    (hab_ne : ∀ k : Fin n, 1 - aL k * bL k ≠ 0) :
    (∏ i : Fin n, (x i + y i)) * starPartitionFn aL bL x y (rhoAnti n) =
      (∏ k : Fin n, (1 - aL k * bL k)) *
        type2PartitionFn (fun k ↦ -aL (rhoAnti n k)) (fun k ↦ -bL (rhoAnti n k)) y x
          (rhoAnti n) := by
  have hrho_succ (k : Fin n) : (rhoAnti n k).succ = rhoAnti (n + 1) k.castSucc :=
    Fin.ext (by have := k.isLt; simp [coe_rhoAnti]; omega)
  have hrho_cast (k : Fin n) : (rhoAnti n k).castSucc = rhoAnti (n + 1) k.succ :=
    Fin.ext (by have := k.isLt; simp [coe_rhoAnti]; omega)
  have hr0 : rhoAnti (n + 1) 0 = Fin.last n := Fin.ext (by simp [coe_rhoAnti])
  have hrL : rhoAnti (n + 1) (Fin.last n) = 0 := Fin.ext (by simp [coe_rhoAnti])
  have htel {c : D} (f : Fin (n + 1) → Bool) :
      c ^ (f 0).toNat * ∏ i : Fin n, c ^ (f i.succ).toNat =
        (∏ i : Fin n, c ^ (f i.castSucc).toNat) * c ^ (f (Fin.last n)).toNat :=
    (Fin.prod_univ_succ fun i ↦ c ^ (f i).toNat).symm.trans
      (Fin.prod_univ_castSucc fun i ↦ c ^ (f i).toNat)
  rw [starPartitionFn_def, type2PartitionFn_def, gridPartitionFn_def, gridPartitionFn_def,
    show botStateOfCols (rhoAnti n) = fun _ ↦ true from funext fun k ↦ by
      simp only [botStateOfCols_apply, decide_eq_true_eq]; exact ⟨rhoAnti n k, rhoAnti_rhoAnti n k⟩,
    mul_sum, mul_sum]
  simp_rw [rowTransferOp_apply]
  let fV (a b : Bool) (s : {v : Fin (n + 1) → ColState n //
      v 0 = (fun _ ↦ a) ∧ v (Fin.last n) = fun _ ↦ b}) :
      {v : Fin (n + 1) → ColState n // v 0 = (fun _ ↦ !a) ∧ v (Fin.last n) = fun _ ↦ !b} :=
    ⟨fun r k ↦ !(s.1 r (rhoAnti n k)),
      ⟨funext fun _ ↦ by simp [s.2.1], funext fun _ ↦ by simp [s.2.2]⟩⟩
  let eV := Equiv.mk (fV true false) (fV false true)
    (fun _ ↦ Subtype.ext (funext fun _ ↦ funext fun _ ↦ by simp [fV]))
    (fun _ ↦ Subtype.ext (funext fun _ ↦ funext fun _ ↦ by simp [fV]))
  let fH (a b : Bool) (h : {h : Fin (n + 1) → Bool // h 0 = a ∧ h (Fin.last n) = b}) :
      {h : Fin (n + 1) → Bool // h 0 = b ∧ h (Fin.last n) = a} :=
    ⟨fun m ↦ h.1 (rhoAnti (n + 1) m), ⟨by dsimp; rw [hr0, h.2.2], by dsimp; rw [hrL, h.2.1]⟩⟩
  let eH := Equiv.mk (fH false true) (fH true false)
    (fun _ ↦ Subtype.ext (funext fun _ ↦ by simp [fH]))
    (fun _ ↦ Subtype.ext (funext fun _ ↦ by simp [fH]))
  refine Fintype.sum_equiv eV _ _ fun s ↦ ?_
  have hcol (k : Fin n) : (∏ i : Fin n, (1 - aL k * bL k) ^ (s.1 i.succ k).toNat) *
      (1 - aL k * bL k) = ∏ i : Fin n, (1 - aL k * bL k) ^ (s.1 i.castSucc k).toNat := by
    simpa [s.2.1, s.2.2, mul_comm] using htel (c := 1 - aL k * bL k) (fun i ↦ s.1 i k)
  rw [Fintype.prod_sum, Fintype.prod_sum, mul_sum, mul_sum]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ eH) _ _ fun h ↦ ?_
  have hrow (i : Fin n) : (∏ k : Fin n, (x i + y i) ^ ((h i).1 k.succ).toNat) =
      (∏ k : Fin n, (x i + y i) ^ ((h i).1 k.castSucc).toNat) * (x i + y i) := by
    simpa [(h i).2.1, (h i).2.2] using htel (c := x i + y i) (h i).1
  have hreidx (i : Fin n) : (∏ k : Fin n, vertexWeight (y i) (x i) (-aL k) (-bL k)
        ((h i).1 k.succ) (!(s.1 i.castSucc k)) (!(s.1 i.succ k)) ((h i).1 k.castSucc)) =
      ∏ k : Fin n, vertexWeight (y i) (x i) (-aL (rhoAnti n k)) (-bL (rhoAnti n k))
        ((eH (h i)).1 k.castSucc) ((eV s).1 i.castSucc k) ((eV s).1 i.succ k)
        ((eH (h i)).1 k.succ) := Fintype.prod_equiv (rhoEquiv n) _ _ fun k ↦ by
    simp only [rhoEquiv, Equiv.coe_fn_mk, eH, eV, fH, fV, ← hrho_succ, ← hrho_cast, rhoAnti_rhoAnti]
  have hstep := prod_congr (s₁ := (univ : Finset (Fin n))) rfl fun i _ ↦
    prod_congr (s₁ := (univ : Finset (Fin n))) rfl fun k _ ↦
      vertexWeight_refl_comp (x i) (y i) (aL k) (bL k)
        ((h i).1 k.castSucc) (s.1 i.castSucc k) (s.1 i.succ k) ((h i).1 k.succ)
  simp_rw [prod_mul_distrib, hrow, hreidx, prod_mul_distrib] at hstep
  rw [prod_comm (f := fun (i k : Fin n) ↦ (1 - aL k * bL k) ^ (s.1 i.castSucc k).toNat)] at hstep
  simp_rw [← hcol, prod_mul_distrib] at hstep
  rw [prod_comm (f := fun (k i : Fin n) ↦ (1 - aL k * bL k) ^ (s.1 i.succ k).toNat)] at hstep
  apply mul_left_cancel₀
    (a := (∏ i : Fin n, ∏ k : Fin n, (x i + y i) ^ ((h i).1 k.castSucc).toNat) *
      ∏ i : Fin n, ∏ k : Fin n, (1 - aL k * bL k) ^ (s.1 i.succ k).toNat)
    (mul_ne_zero
      (prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (hx_ne i))
      (prod_ne_zero_iff.mpr fun _ _ ↦ prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (hab_ne k)))
  simp_rw [Equiv.piCongrRight_apply, Pi.map_apply]; linear_combination hstep

/-- **Dual DWBC formula** (Section 3.4, eq. 1033): closed-product evaluation of the left-half
domain-wall partition function $Z^*_{\rho_n}(x, y; a_{[-n+1..0]}, b_{[-n+1..0]})$. -/
theorem starDWBC_partitionFn {R : Type*} [CommRing R] {n : ℕ} (a b : ℤ → R) (x y : Fin n → R) :
    starPartitionFn (fun k : Fin n ↦ a ((k : ℤ) - n + 1))
        (fun k : Fin n ↦ b ((k : ℤ) - n + 1)) x y (rhoAnti n) =
      (∏ i : Fin n, (1 - dualSeq a ((i : ℤ) + 1) * dualSeq b ((i : ℤ) + 1))) *
        ∏ i : Fin n, ∏ j : Fin n with i < j,
          ((x j + y i) * (1 - dualSeq a ((i : ℤ) + 1) * dualSeq b ((j : ℤ) + 1))) := by
  let u (t : Fin 4) (i : Fin n) : MvPolynomial (Fin 4 × Fin n) ℤ := MvPolynomial.X (t, i)
  have hrel := starDWBC_mul_eq_domain (u 0) (u 1) (u 2) (u 3)
    (fun i ↦ mvSum_ne_zero (2, i) (3, i)) fun k h ↦ by
      have := congrArg (MvPolynomial.eval fun _ ↦ (0 : ℤ)) h; simp [u] at this
  have hxy_p : (∏ i : Fin n, (u 2 i + u 3 i)) = ∏ i : Fin n, (u 3 i + u 2 i) :=
    prod_congr rfl fun _ _ ↦ add_comm _ _
  rw [dwbc_partitionFn, hxy_p, mul_left_comm (∏ k, (1 - u 0 k * u 1 k))] at hrel
  have hφ := congrArg (eval4Hom (fun k : Fin n ↦ a ((k : ℤ) - n + 1))
    (fun k : Fin n ↦ b ((k : ℤ) - n + 1)) x y) (mul_left_cancel₀
      (hxy_p ▸ prod_ne_zero_iff.mpr fun i _ ↦ mvSum_ne_zero (2, i) (3, i)) hrel)
  simp only [starPartitionFn_def, map_gridPartitionFn_vertexWeight, eval4Hom, u,
    MvPolynomial.eval₂Hom_X', map_prod, map_mul, map_sub, map_add, map_neg, map_one] at hφ
  have hdual (c : ℤ → R) (i : Fin n) :
      -c (((rhoAnti n i : ℕ) : ℤ) - n + 1) = dualSeq c ((i : ℤ) + 1) := by
    have h1 : i.val ≤ n - 1 := Nat.le_sub_one_of_lt i.isLt; have h2 : 1 ≤ n := by omega
    simp only [coe_rhoAnti, dualSeq_apply, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]
    exact congrArg (fun z ↦ -c z) (by ring)
  rw [starPartitionFn_def, hφ, Fintype.prod_equiv (rhoEquiv n) _
    (fun i : Fin n ↦ 1 - dualSeq a ((i : ℤ) + 1) * dualSeq b ((i : ℤ) + 1)) fun i ↦ by
      simp only [rhoEquiv, Equiv.coe_fn_mk]
      rw [← hdual a (rhoAnti n i), ← hdual b (rhoAnti n i), rhoAnti_rhoAnti, neg_mul_neg]]
  exact congrArg _ (prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ by
    rw [hdual a i, hdual b j, add_comm (y i)])

/-- **Proposition `lem:boxvalue`** (Section 3.4, eq. 1034, with the corrected diagonal factor
$\prod_{i=1}^n (1 - a'_i b'_i)$): closed-product evaluation of the two-sided $n \times 2n$ box
partition function $Z^{BR}_{\rho_n, \rho_n}(x, y; a, b)$. -/
theorem boxValue_partitionFn {R : Type*} [CommRing R] {n : ℕ} (a b : ℤ → R) (x y : Fin n → R) :
    bereleRegevPartitionFn
        (fun k : Fin n ↦ a ((k : ℤ) - n + 1)) (fun k : Fin n ↦ b ((k : ℤ) - n + 1))
        (fun k : Fin n ↦ a ((k : ℤ) + 1)) (fun k : Fin n ↦ b ((k : ℤ) + 1))
        x y (rhoAnti n) (rhoAnti n) =
      (∏ i : Fin n, ∏ j : Fin n, (x i + y j)) *
        (∏ i : Fin n, (1 - dualSeq a ((i : ℤ) + 1) * dualSeq b ((i : ℤ) + 1))) *
        ∏ i : Fin n, ∏ j : Fin n with i < j,
          ((1 - a ((i : ℤ) + 1) * b ((j : ℤ) + 1)) *
            (1 - dualSeq a ((i : ℤ) + 1) * dualSeq b ((j : ℤ) + 1))) := by
  have hsplit (i : Fin n) : (∏ j : Fin n, (x i + y j)) = (x i + y i) *
      (∏ j : Fin n with i < j, (x i + y j)) * (∏ j : Fin n with j < i, (x i + y j)) := by
    conv_lhs => rw [show (univ : Finset (Fin n)) = insert i
        ((univ.filter fun j : Fin n ↦ i < j) ∪ (univ.filter fun j : Fin n ↦ j < i)) by
        ext j; simp; omega, prod_insert (by simp),
      prod_union (disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_gt h1 h2)]
    ring
  rw [bereleRegev_factorization _ _ _ _ x y (strictAnti_rhoAnti n).injective (rhoAnti n),
    starDWBC_partitionFn, dwbc_partitionFn]
  simp_rw [hsplit, prod_mul_distrib, prod_lt_comm (fun j i ↦ x i + y j)]; ring

end BereleRegevAndBox

/-! ### Double factorial geometric progression (`eq:geomprog`) -/

section GeomProg

/-- Two-row mixed partition function
$\langle 0 \mid C(x, y; a, b)\widehat{C}(z, w; a, b) \mid 0 \rangle$ on $m$ columns
(Section 3.4, eq. 1202). -/
def twoRowMixedPartitionFn {R : Type*} [CommRing R] {m : ℕ} (a b : Fin m → R) (x y z w : R) : R :=
  (opC a b x y * dualOpC a b z w) (fun _ ↦ false) (fun _ ↦ false)

theorem twoRowMixedPartitionFn_def {R : Type*} [CommRing R] {m : ℕ}
    (a b : Fin m → R) (x y z w : R) :
    twoRowMixedPartitionFn a b x y z w =
      (opC a b x y * dualOpC a b z w) (fun _ ↦ false) (fun _ ↦ false) := by rfl

private theorem dualOpM_path_count {R : Type*} [CommRing R] {m : ℕ} (a b : Fin m → R) (x y : R)
    (l r : Bool) {v w : ColState m} (hne : dualOpM a b x y l r v w ≠ 0) :
    r.toNat + ∑ k : Fin m, (v k).toNat = (∑ k : Fin m, (w k).toNat) + l.toNat := by
  simpa [dualOpM_def] using rowTransferOp_path_count (fun k ↦ dualVertexWeight x y (a k) (b k)) true
    (fun _ _ _ _ _ h ↦ dualVertexWeight_eq_zero_of_ne_sum _ _ _ _ h)
    (by simpa [dualOpM_def] using hne)

private theorem rowTransferOp_zero_zero {R : Type*} [CommRing R] {m : ℕ}
    (W : Fin m → Bool → Bool → Bool → Bool → R) (b : Bool) (f : Fin m → R)
    (h0 : ∀ k, W k (!b) false false b = 0) (h1 : ∀ k, W k b false false b = f k) :
    rowTransferOp W b b (fun _ ↦ false) (fun _ ↦ false) = ∏ k : Fin m, f k := by
  induction m with
  | zero => simp [rowTransferOp_zero]
  | succ m ih =>
    rw [rowTransferOp_succ, Fintype.sum_bool, Fin.prod_univ_castSucc,
      ← ih (fun k ↦ W k.castSucc) (fun k ↦ f k.castSucc)
        (fun k ↦ h0 k.castSucc) (fun k ↦ h1 k.castSucc)]
    cases b <;> simp only [Bool.not_false, Bool.not_true] at h0 h1 ⊢ <;>
      simp [h0 (Fin.last m), h1 (Fin.last m)]

private theorem mul_allFalse_of_diag {R : Type*} [CommRing R] {m : ℕ}
    (A B : Matrix (ColState m) (ColState m) R)
    (hA : ∀ u, A (fun _ ↦ false) u ≠ 0 → ∑ k : Fin m, (u k).toNat = 0) :
    (A * B) (fun _ ↦ false) (fun _ ↦ false) =
      A (fun _ ↦ false) (fun _ ↦ false) * B (fun _ ↦ false) (fun _ ↦ false) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (fun _ ↦ false)]
  intro u hu; by_contra hne; apply hu; funext k
  have h0 := sum_eq_zero_iff.mp (hA u (left_ne_zero_of_mul hne)) k (mem_univ k)
  cases hk : u k <;> simp_all

private theorem opD_zero_zero {R : Type*} [CommRing R] {m : ℕ} (a b : Fin m → R) (x y : R) :
    opD a b x y (fun _ ↦ false) (fun _ ↦ false) = ∏ k : Fin m, (x - a k) := by
  rw [opD_def, opM_def]; exact rowTransferOp_zero_zero _ true _
    (fun _ ↦ vertexWeight_eq_zero_of_ne_sum _ _ _ _ (by simp)) (fun _ ↦ vertexWeight_tfft _ _ _ _)

private theorem dualOpD_zero_zero {R : Type*} [CommRing R] {m : ℕ} (a b : Fin m → R) (z w : R) :
    dualOpD a b z w (fun _ ↦ false) (fun _ ↦ false) = ∏ k : Fin m, (z - b k) := by
  rw [dualOpD_def, dualOpM_def]; exact rowTransferOp_zero_zero _ true _
    (fun _ ↦ dualVertexWeight_eq_zero_of_ne_sum _ _ _ _ (by simp))
    (fun _ ↦ dualVertexWeight_tfft _ _ _ _)

private theorem opD_mul_dualOpD_zero_zero {R : Type*} [CommRing R] {m : ℕ}
    (a b : Fin m → R) (x y z w : R) :
    (opD a b x y * dualOpD a b z w) (fun _ ↦ false) (fun _ ↦ false) =
      (∏ k : Fin m, (x - a k)) * (∏ k : Fin m, (z - b k)) := by
  rw [mul_allFalse_of_diag _ _ fun u hne ↦ by
      have := opM_path_count a b x y true true (by simpa [opD_def] using hne); simp_all,
    opD_zero_zero, dualOpD_zero_zero]

/-- Combinatorial sum expansion of the two-row mixed partition function
$\langle 0 \mid C(x, y; a, b)\widehat{C}(z, w; a, b) \mid 0 \rangle$ over turning columns $k$. -/
theorem twoRowMixedPartitionFn_eq_sum {R : Type*} [CommRing R] :
    ∀ {m : ℕ} (a b : Fin m → R) (x y z w : R),
      twoRowMixedPartitionFn a b x y z w =
        ∑ k : Fin m, (1 - a k * b k) * (x + y) *
          (∏ i : Fin m with i < k, (x - a i) * (z - b i)) *
          (∏ i : Fin m with k < i, (1 - b i * x) * (1 - a i * z))
  | 0, _, _, _, _, _, _ => by simp [twoRowMixedPartitionFn_def, Matrix.mul_apply, opC_def, opM_def]
  | m + 1, a, b, x, y, z, w => by
    rw [twoRowMixedPartitionFn_def, Matrix.mul_apply]
    let e : ColState (m + 1) ≃ ColState m × Bool :=
      ⟨fun u ↦ (u ∘ Fin.castSucc, u (Fin.last m)), fun p ↦ Fin.snoc p.1 p.2,
        fun _ ↦ funext (Fin.lastCases (by simp) fun _ ↦ by simp),
        fun _ ↦ Prod.ext (funext fun _ ↦ by simp) (by simp)⟩
    rw [Fintype.sum_equiv e _ (fun p ↦ opC a b x y (fun _ ↦ false) (Fin.snoc p.1 p.2) *
        dualOpC a b z w (Fin.snoc p.1 p.2) (fun _ ↦ false))
      (fun u ↦ by rw [show Fin.snoc (e u).1 (e u).2 = u from e.left_inv u]),
      Fintype.sum_prod_type, sum_comm, Fintype.sum_bool, add_comm]
    let a' := a ∘ Fin.castSucc; let b' := b ∘ Fin.castSucc
    have hstep (c : Bool) (u' : ColState m) : opC a b x y (fun _ ↦ false) (Fin.snoc u' c) *
          dualOpC a b z w (Fin.snoc u' c) (fun _ ↦ false) =
        cond c
          ((opD a' b' x y (fun _ ↦ false) u' * dualOpD a' b' z w u' (fun _ ↦ false)) *
            ((1 - a (Fin.last m) * b (Fin.last m)) * (x + y)))
          ((opC a' b' x y (fun _ ↦ false) u' * dualOpC a' b' z w u' (fun _ ↦ false)) *
            ((1 - b (Fin.last m) * x) * (1 - a (Fin.last m) * z))) := by
      cases c <;> simp only [a', b', opC_def, opD_def, opM_def, dualOpC_def, dualOpD_def,
          dualOpM_def, rowTransferOp_succ, Fintype.sum_bool, Fin.snoc_last,
          show ∀ d, Fin.snoc u' d ∘ Fin.castSucc = u' from fun _ ↦ funext fun _ ↦ by simp,
          show ((fun _ : Fin (m + 1) ↦ false) ∘ Fin.castSucc) = fun _ ↦ false from rfl,
          Function.comp_apply, vertexWeight_ffff, dualVertexWeight_ffff, vertexWeight_tftf,
          dualVertexWeight_ttff, Bool.cond_true, Bool.cond_false] <;>
        (rw [vertexWeight_eq_zero_of_ne_sum _ _ _ _ (by simp),
          dualVertexWeight_eq_zero_of_ne_sum _ _ _ _ (by simp)]; ring)
    simp_rw [hstep, Bool.cond_true, Bool.cond_false, ← sum_mul, ← Matrix.mul_apply,
      ← twoRowMixedPartitionFn_def, opD_mul_dualOpD_zero_zero, twoRowMixedPartitionFn_eq_sum]
    rw [Fin.sum_univ_castSucc, sum_mul]
    refine congrArg₂ (HAdd.hAdd : R → R → R) (sum_congr rfl fun r _ ↦ ?_) ?_
    · rw [prod_filter_castSucc (fun i : Fin (m + 1) ↦ i < r.castSucc) (by simp [Fin.le_last]),
        prod_filter_gt_castSucc r]
      simp only [Fin.castSucc_lt_castSucc_iff, a', b', Function.comp_apply]; ring
    · rw [prod_filter_castSucc (fun i : Fin (m + 1) ↦ i < Fin.last m) (by simp),
        filter_true_of_mem fun i _ ↦ Fin.castSucc_lt_last i,
        filter_false_of_mem fun i _ ↦ not_lt_of_ge (Fin.le_last i)]
      simp only [prod_empty, mul_one, a', b', Function.comp_apply, prod_mul_distrib]; ring

/-- Evaluation of `twoRowMixedPartitionFn` via the mixed Yang–Baxter relation `mixed_rel_AA_CC_DD`
(Section 3.4, eq. 1201–1202). -/
theorem twoRowMixedPartitionFn_eval_via_ybe {R : Type*} [CommRing R] {m : ℕ}
    (a b : Fin m → R) (x y z w : R) :
    (1 - x * z) * twoRowMixedPartitionFn a b x y z w =
      (x + y) * ((∏ i : Fin m, (1 - b i * x)) * (∏ i : Fin m, (1 - a i * z)) -
        (∏ i : Fin m, (x - a i)) * (∏ i : Fin m, (z - b i))) := by
  have hybe := congrFun (congrFun (mixed_rel_AA_CC_DD a b x y z w) (fun _ ↦ false)) (fun _ ↦ false)
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    ← twoRowMixedPartitionFn_def] at hybe
  rw [show (opA a b x y * dualOpA a b z w) (fun _ ↦ false) (fun _ ↦ false) =
        (∏ i : Fin m, (1 - b i * x)) * (∏ i : Fin m, (1 - a i * z)) by
        rw [mul_allFalse_of_diag _ _ fun u hne ↦ by
            have hc := opM_path_count a b x y false false (by simpa [opA_def] using hne); simp_all,
          opA_def, opM_def, dualOpA_def, dualOpM_def,
          rowTransferOp_zero_zero _ false _ (fun _ ↦ vertexWeight_eq_zero_of_ne_sum _ _ _ _
            (by simp)) (fun _ ↦ vertexWeight_ffff _ _ _ _),
          rowTransferOp_zero_zero _ false _ (fun _ ↦ dualVertexWeight_eq_zero_of_ne_sum _ _ _ _
            (by simp)) (fun _ ↦ dualVertexWeight_ffff _ _ _ _)],
      show (dualOpC a b z w * opC a b x y) (fun _ ↦ false) (fun _ ↦ false) = 0 from
        sum_eq_zero fun u _ ↦ by_contra fun hne ↦ by
          have hc := dualOpM_path_count a b z w true false
            (by simpa [dualOpC_def] using left_ne_zero_of_mul hne); simp at hc,
      show (dualOpD a b z w * opD a b x y) (fun _ ↦ false) (fun _ ↦ false) =
        (∏ i : Fin m, (z - b i)) * (∏ i : Fin m, (x - a i)) by
        rw [mul_allFalse_of_diag _ _ fun u hne ↦ by
            have hc := dualOpM_path_count a b z w true true (by simpa [dualOpD_def] using hne)
            simp_all, dualOpD_zero_zero, opD_zero_zero]] at hybe
  linear_combination -hybe

/-- Cleared-denominator polynomial identity for the double factorial geometric progression over
any commutative ring $R$. -/
theorem doubleFactorial_geomProg_poly {R : Type*} [CommRing R] {m : ℕ}
    (a b : Fin m → R) (x z : R) :
    (1 - x * z) *
        (∑ k : Fin m, (1 - a k * b k) *
          (∏ i : Fin m with i < k, (x - a i) * (z - b i)) *
          (∏ i : Fin m with k < i, (1 - b i * x) * (1 - a i * z))) =
      (∏ i : Fin m, (1 - b i * x)) * (∏ i : Fin m, (1 - a i * z)) -
        (∏ i : Fin m, (x - a i)) * (∏ i : Fin m, (z - b i)) := by
  let uS (t : Fin 3) : MvPolynomial (Fin 3 ⊕ Fin 2 × Fin m) ℤ := MvPolynomial.X (Sum.inl t)
  let uV (t : Fin 2) (i : Fin m) := (MvPolynomial.X (Sum.inr (t, i)) : MvPolynomial (Fin 3 ⊕ _) ℤ)
  let S := ∑ k : Fin m, (1 - uV 0 k * uV 1 k) *
    (∏ i : Fin m with i < k, (uS 0 - uV 0 i) * (uS 2 - uV 1 i)) *
    (∏ i : Fin m with k < i, (1 - uV 1 i * uS 0) * (1 - uV 0 i * uS 2))
  have hrel := twoRowMixedPartitionFn_eval_via_ybe (uV 0) (uV 1) (uS 0) (uS 1) (uS 2) 0
  rw [show twoRowMixedPartitionFn (uV 0) (uV 1) (uS 0) (uS 1) (uS 2) 0 = (uS 0 + uS 1) * S by
      rw [twoRowMixedPartitionFn_eq_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring,
    mul_left_comm] at hrel
  let φ : MvPolynomial (Fin 3 ⊕ Fin 2 × Fin m) ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    fun | Sum.inl 0 => x | Sum.inl 1 => 0 | Sum.inl 2 => z
        | Sum.inr (0, i) => a i | Sum.inr (1, i) => b i
  simpa [φ, S, uS, uV, map_sum, map_prod, map_mul, map_sub, map_one] using
    congrArg φ (mul_left_cancel₀ (mvSum_ne_zero (Sum.inl 0) (Sum.inl 1)) hrel)

/-- **Proposition `eq:geomprog`** (Sum of the double factorial geometric progression, Section 3.4,
eq. 1184, with corrected $(z; a)^{m+1}$ denominator):
$$\sum_{k=0}^m (1 - a_{k+1} b_{k+1})
  \frac{(x \mid a)^k}{(x; b)^{k+1}} \frac{(z \mid b)^k}{(z; a)^{k+1}}
= \frac{1 - \frac{(x \mid a)^{m+1}}{(x; b)^{m+1}}
  \frac{(z \mid b)^{m+1}}{(z; a)^{m+1}}}{1 - xz}.$$ -/
theorem doubleFactorial_geomProg {K : Type*} [Field K] (m : ℕ) (a b : ℤ → K) (x z : K)
    (hxz : 1 - x * z ≠ 0) (hbx : ∀ k ≤ m, 1 - b ((k : ℤ) + 1) * x ≠ 0)
    (haz : ∀ k ≤ m, 1 - a ((k : ℤ) + 1) * z ≠ 0) :
    (∑ k ∈ Finset.range (m + 1), (1 - a ((k : ℤ) + 1) * b ((k : ℤ) + 1)) *
        (shiftedPowNat x a k / dualShiftedPowNat x b (k + 1)) *
        (shiftedPowNat z b k / dualShiftedPowNat z a (k + 1))) =
      (1 - (shiftedPowNat x a (m + 1) / dualShiftedPowNat x b (m + 1)) *
        (shiftedPowNat z b (m + 1) / dualShiftedPowNat z a (m + 1))) / (1 - x * z) := by
  have hD (c : ℤ → K) (t : K) :
      dualShiftedPowNat t c (m + 1) = ∏ i : Fin (m + 1), (1 - c ((i : ℤ) + 1) * t) := by
    rw [dualShiftedPowNat_def, ← Fin.prod_univ_eq_prod_range]
  have hD_ne {c : ℤ → K} {t : K} (h : ∀ k ≤ m, 1 - c ((k : ℤ) + 1) * t ≠ 0) :
      dualShiftedPowNat t c (m + 1) ≠ 0 :=
    (hD c t).symm ▸ prod_ne_zero_iff.mpr fun i _ ↦ h i.val (Nat.lt_succ_iff.mp i.isLt)
  have hdual_split (c : ℤ → K) (t : K) (k : Fin (m + 1)) :
      dualShiftedPowNat t c (m + 1) = dualShiftedPowNat t c (k.val + 1) *
        ∏ i : Fin (m + 1) with k < i, (1 - c ((i : ℤ) + 1) * t) := by
    rw [hD, prod_split_le_gt k, dualShiftedPowNat_def,
      filter_lt_image_val (m + 1) (k.val + 1) (Nat.succ_le_of_lt k.isLt),
      prod_image (fun _ _ _ _ h ↦ Fin.ext h)]; congr 2
  have hshift_eq (c : ℤ → K) (t : K) (k : Fin (m + 1)) :
      shiftedPowNat t c k.val = ∏ i : Fin (m + 1) with i < k, (t - c ((i : ℤ) + 1)) := by
    rw [shiftedPowNat_def, filter_lt_image_val (m + 1) k.val (le_of_lt k.isLt),
      prod_image (fun _ _ _ _ h ↦ Fin.ext h)]; rfl
  rw [eq_div_iff hxz, mul_comm _ (1 - x * z), ← Fin.sum_univ_eq_sum_range]
  apply mul_right_cancel₀ (mul_ne_zero (hD_ne hbx) (hD_ne haz)); rw [mul_assoc, sum_mul]
  conv_rhs => rw [sub_mul, one_mul, div_mul_div_comm,
    div_mul_cancel₀ _ (mul_ne_zero (hD_ne hbx) (hD_ne haz)), hD b x, hD a z, shiftedPowNat_def,
    shiftedPowNat_def, ← Fin.prod_univ_eq_prod_range, ← Fin.prod_univ_eq_prod_range,
    ← doubleFactorial_geomProg_poly (fun i : Fin (m + 1) ↦ a ((i : ℤ) + 1))
      (fun i : Fin (m + 1) ↦ b ((i : ℤ) + 1)) x z]
  refine congrArg _ (sum_congr rfl fun k _ ↦ ?_)
  have hdb_k := hdual_split b x k; have hda_k := hdual_split a z k
  rw [hdb_k, hda_k, prod_mul_distrib, prod_mul_distrib,
    show ∀ p q r s t u v : K, p * q * r * ((s * t) * (u * v)) =
      p * (q * s) * (r * u) * (t * v) from fun _ _ _ _ _ _ _ ↦ by ring,
    div_mul_cancel₀ _ (left_ne_zero_of_mul (hdb_k ▸ hD_ne hbx)),
    div_mul_cancel₀ _ (left_ne_zero_of_mul (hda_k ▸ hD_ne haz)),
    hshift_eq a x k, hshift_eq b z k]; ring

end GeomProg

end Papers.arxiv_2301_12110
