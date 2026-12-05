module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki,
"Multivariate Hahn polynomials and difference equations", arXiv:2305.09170 (v3),
https://arxiv.org/abs/2305.09170. Original paper copyright (c) 2023-2025 Ryu Sasaki,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2305_09170.BivariateTypeTwo
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Bivariate Krawtchouk and Meixner Type-Two Eigenpolynomials

This module extends `Papers.arxiv_2305_09170.BivariateTypeTwo` with the two-variable Krawtchouk
and Meixner type-two eigenpolynomials, reduced difference operator, forward/backward shift
relations, eigenrelation, recursions, and the `t → +∞` scaling limit (`arXiv:2305.09170v3`).

## Main declarations

* `Papers.arxiv_2305_09170.krawtchoukTypeTwoBivPoly`,
  `Papers.arxiv_2305_09170.eval_krawtchoukTypeTwoBivPoly`,
  `Papers.arxiv_2305_09170.krawtchoukTypeTwoBivPoly_zero`,
  `Papers.arxiv_2305_09170.krawtchoukTypeTwoBivPoly_one`,
  `Papers.arxiv_2305_09170.totalDegree_krawtchoukTypeTwoBivPoly_le`,
  `Papers.arxiv_2305_09170.eval_krawtchoukTypeTwoBivPoly_zero_self`,
  `Papers.arxiv_2305_09170.eval_krawtchoukTypeTwoBivPoly_self_zero`: bivariate
  Krawtchouk/Meixner type-two eigenpolynomials and boundary values.
* `Papers.arxiv_2305_09170.krawtchoukReducedBivDiffOp`,
  `Papers.arxiv_2305_09170.krawtchoukReducedBivDiffOp_eq_factored`,
  `Papers.arxiv_2305_09170.krawtchoukBivForwardOp`,
  `Papers.arxiv_2305_09170.krawtchoukTypeTwoBivPoly_forward_shift`,
  `Papers.arxiv_2305_09170.krawtchoukTypeTwoBivPoly_backward_shift`,
  `Papers.arxiv_2305_09170.krawtchoukReducedBivDiffOp_krawtchoukTypeTwoBivPoly`,
  `Papers.arxiv_2305_09170.krawtchoukTypeTwoBivPoly_backward_recursion`,
  `krawtchoukReducedBivDiffOp_add_krawtchoukBivForwardOp_comp_bivBackwardOp`,
  `Papers.arxiv_2305_09170.krawtchoukTypeTwoBivPoly_forward_recursion`: shifts, eigenrelation,
  and recursions.
* `Papers.arxiv_2305_09170.tendsto_eval_hahnTypeTwoBivPoly_div_ascPochhammer_eq_krawtchouk`:
  `t → +∞` scaling limit from `hahnTypeTwoBivPoly (α * t) (β * t) m / (α * t)_m` to
  `(-1)^m * krawtchoukTypeTwoBivPoly α β m`.

## Source correspondence

* `main.tex` (`arXiv:2305.09170v3`):
  * Section 5, eqs. (5.6), (5.8), (5.10)–(5.14), and Section 6, eq. (6.7):
    `krawtchoukTypeTwoBivPoly` and its shifts, eigenrelation, recursions, and `t → +∞` limit.
-/

@[expose] public section

namespace Papers.arxiv_2305_09170

open MvPolynomial Finset

/-! ### Helper Lemmas -/

private lemma vec2_eq (v : Fin 2 → ℝ) : v = ![v 0, v 1] := by
  funext i; fin_cases i <;> rfl

private lemma eval_aeval_mv {R : Type*} [CommRing R] (v : Fin 2 → R)
    (q : MvPolynomial (Fin 2) R) (g : Polynomial R) :
    eval v (Polynomial.aeval q g) = g.eval (eval v q) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
  have hcomp : (eval v).comp (algebraMap R (MvPolynomial (Fin 2) R)) = RingHom.id R := by
    ext r; simp
  rw [hcomp, Polynomial.eval₂_id]

private lemma ascPochhammer_eval_neg_natCast_self (m : ℕ) :
    (ascPochhammer ℝ m).eval (-(m : ℝ)) = (-1 : ℝ) ^ m * (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      show -((m + 1 : ℕ) : ℝ) + 1 = -(m : ℝ) by push_cast; ring, ih, pow_succ, Nat.factorial_succ]
    push_cast; ring

private lemma ascPochhammer_eval_neg_sub_succ (n : ℕ) (x : ℝ) :
    (ascPochhammer ℝ n).eval (-x) - (ascPochhammer ℝ n).eval (-(x + 1)) =
      (n : ℝ) * (ascPochhammer ℝ (n - 1)).eval (-x) := by
  cases n with
  | zero => simp
  | succ n =>
    have h1 := congrArg (fun p : Polynomial ℝ ↦ p.eval (-x)) (ascPochhammer_succ_right ℝ n)
    have h2 := congrArg (fun p : Polynomial ℝ ↦ p.eval (-(x + 1))) (ascPochhammer_succ_left ℝ n)
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast,
      Polynomial.eval_comp, Polynomial.eval_one, show -(x + 1) + 1 = -x by ring] at h1 h2
    rw [Nat.add_sub_cancel, h1, h2]; push_cast; ring

private lemma ascPochhammer_eval_neg_mul_succ (n : ℕ) (a : ℝ) :
    a * (ascPochhammer ℝ n).eval (-a + 1) = (a - (n : ℝ)) * (ascPochhammer ℝ n).eval (-a) := by
  have h1 := congrArg (fun p : Polynomial ℝ ↦ p.eval (-a)) (ascPochhammer_succ_left ℝ n)
  have h2 := congrArg (fun p : Polynomial ℝ ↦ p.eval (-a)) (ascPochhammer_succ_right ℝ n)
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_natCast] at h1 h2
  linarith

private lemma ascPochhammer_eval_mul_shift (n : ℕ) (a : ℝ) :
    a * (ascPochhammer ℝ n).eval (-a + 1) = -((ascPochhammer ℝ (n + 1)).eval (-a)) := by
  have h := congrArg (fun p : Polynomial ℝ ↦ p.eval (-a)) (ascPochhammer_succ_left ℝ n)
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_one] at h
  linarith

private lemma totalDegree_aeval_neg_X_le (i : Fin 2) (g : Polynomial ℝ) :
    (Polynomial.aeval (-X i : MvPolynomial (Fin 2) ℝ) g).totalDegree ≤ g.natDegree := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
  refine totalDegree_finsetSum_le fun d hd ↦ ?_
  have hd_le : d ≤ g.natDegree := Polynomial.le_natDegree_of_mem_supp _ hd
  have hC : (algebraMap ℝ (MvPolynomial (Fin 2) ℝ) (g.coeff d) * (-X i) ^ d).totalDegree ≤
      ((-X i : MvPolynomial (Fin 2) ℝ) ^ d).totalDegree := by
    simpa [Algebra.smul_def] using
      totalDegree_smul_le (g.coeff d) ((-X i : MvPolynomial (Fin 2) ℝ) ^ d)
  have hneg1 : (-X i : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    rw [show (-X i : MvPolynomial (Fin 2) ℝ) = (-1 : ℝ) • X i by simp]
    exact (totalDegree_smul_le _ _).trans (by rw [totalDegree_X])
  have hpow : ((-X i : MvPolynomial (Fin 2) ℝ) ^ d).totalDegree ≤ d :=
    (totalDegree_pow _ _).trans (by nlinarith)
  exact hC.trans (hpow.trans hd_le)

private lemma choose_mul_sub_eq_succ_mul {n k : ℕ} (hkn : k ≤ n) :
    ((n + 1).choose k : ℝ) * ((n + 1 - k : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by
  exact_mod_cast (by
    calc (n + 1).choose k * (n + 1 - k) = (n + 1 - k) * (n + 1).choose k := mul_comm _ _
      _ = (n + 1) * n.choose k := by
          have h1 : (n + 1).choose k = (n + 1).choose (n + 1 - k) :=
            (Nat.choose_symm (by omega)).symm
          have h2 : n.choose k = n.choose (n - k) := (Nat.choose_symm hkn).symm
          rw [h1, h2, show n + 1 - k = (n - k) + 1 by omega, mul_comm]
          exact (Nat.add_one_mul_choose_eq n (n - k)).symm)

private lemma choose_succ_mul_succ_eq {n k : ℕ} :
    (((n + 1).choose (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by
  exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm

private lemma sum_pascal_combine (m : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (m + 1), (m.choose k : ℝ) * f k +
      ∑ k ∈ range (m + 1), (m.choose k : ℝ) * f (k + 1) =
        ∑ k ∈ range (m + 2), ((m + 1).choose k : ℝ) * f k := by
  have hA : ∑ k ∈ range (m + 1), (m.choose k : ℝ) * f k =
      ∑ k ∈ range (m + 2), (m.choose k : ℝ) * f k := by
    rw [sum_range_succ _ (m + 1), Nat.choose_succ_self]; simp
  have hB : ∑ k ∈ range (m + 1), (m.choose k : ℝ) * f (k + 1) =
      ∑ k ∈ range (m + 2), (if k = 0 then 0 else (m.choose (k - 1) : ℝ)) * f k := by
    rw [sum_range_succ' _ (m + 1)]; simp [Nat.add_eq_zero_iff]
  rw [hA, hB, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hch : ((m + 1).choose (k + 1) : ℝ) = (m.choose (k + 1) : ℝ) + (m.choose k : ℝ) := by
      exact_mod_cast (Nat.choose_succ_succ m k).trans (add_comm _ _)
    linear_combination -f (k + 1) * hch

private lemma bivShift_C_local {R : Type*} [CommRing R] (dx dy c : R) :
    bivShift dx dy (C c : MvPolynomial (Fin 2) R) = C c :=
  AlgEquiv.commutes (bivShift dx dy) c

private lemma bivShift_linear_sum_sub_local (m : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    bivShift 1 0 ((X 0 + X 1 - C (m : ℝ)) * p) =
        (X 0 + X 1 + 1 - C (m : ℝ)) * bivShift 1 0 p ∧
      bivShift 0 1 ((X 0 + X 1 - C (m : ℝ)) * p) =
        (X 0 + X 1 + 1 - C (m : ℝ)) * bivShift 0 1 p := by
  simp only [map_mul, map_sub, map_add, bivShift_X_zero, bivShift_X_one, bivShift_C_local]
  rw [C.map_one, C.map_zero]
  exact ⟨by ring, by ring⟩

/-! ### Krawtchouk and Meixner Type-Two Bivariate Polynomials -/

/-- The degree-`m` two-variable Krawtchouk/Meixner type-two eigenpolynomial
`∑ k=0^m (-1)^k C(m, k) (β / α)^k (-X₀)_k (-X₁)_{m - k}` in `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def krawtchoukTypeTwoBivPoly (α β : ℝ) (m : ℕ) : MvPolynomial (Fin 2) ℝ :=
  ∑ k ∈ range (m + 1),
    C ((-1 : ℝ) ^ k * (m.choose k : ℝ) * (β / α) ^ k) *
      Polynomial.aeval (-X 0) (ascPochhammer ℝ k) *
      Polynomial.aeval (-X 1) (ascPochhammer ℝ (m - k))

/-- Definitional expansion of `krawtchoukTypeTwoBivPoly`. -/
theorem krawtchoukTypeTwoBivPoly_def (α β : ℝ) (m : ℕ) :
    krawtchoukTypeTwoBivPoly α β m =
      ∑ k ∈ range (m + 1),
        C ((-1 : ℝ) ^ k * (m.choose k : ℝ) * (β / α) ^ k) *
          Polynomial.aeval (-X 0) (ascPochhammer ℝ k) *
          Polynomial.aeval (-X 1) (ascPochhammer ℝ (m - k)) := rfl

/-- Pointwise evaluation of `krawtchoukTypeTwoBivPoly` at `![x, y]`. -/
theorem eval_krawtchoukTypeTwoBivPoly (α β : ℝ) (m : ℕ) (x y : ℝ) :
    eval ![x, y] (krawtchoukTypeTwoBivPoly α β m) =
      ∑ k ∈ range (m + 1),
        (-1 : ℝ) ^ k * (m.choose k : ℝ) * (β / α) ^ k *
          (ascPochhammer ℝ k).eval (-x) * (ascPochhammer ℝ (m - k)).eval (-y) := by
  rw [krawtchoukTypeTwoBivPoly_def, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [map_mul, eval_C, eval_aeval_mv, map_neg, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]

@[simp, grind =]
theorem krawtchoukTypeTwoBivPoly_zero (α β : ℝ) : krawtchoukTypeTwoBivPoly α β 0 = 1 := by
  simp [krawtchoukTypeTwoBivPoly_def]

/-- Degree-`1` evaluation `krawtchoukTypeTwoBivPoly α β 1 = C (β / α) * X 0 - X 1`. -/
theorem krawtchoukTypeTwoBivPoly_one (α β : ℝ) :
    krawtchoukTypeTwoBivPoly α β 1 = C (β / α) * X 0 - X 1 := by
  rw [krawtchoukTypeTwoBivPoly_def, sum_range_succ, sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, pow_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one, one_mul, map_one, ascPochhammer_zero, ascPochhammer_one, Polynomial.aeval_X,
    pow_one, Nat.choose_self]
  rw [show C (-1 * (β / α)) = -C (β / α) by rw [neg_one_mul, map_neg]]
  ring

/-- The total degree of `krawtchoukTypeTwoBivPoly α β m` is at most `m`. -/
theorem totalDegree_krawtchoukTypeTwoBivPoly_le (α β : ℝ) (m : ℕ) :
    (krawtchoukTypeTwoBivPoly α β m).totalDegree ≤ m := by
  rw [krawtchoukTypeTwoBivPoly_def]
  refine totalDegree_finsetSum_le fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have h0 : (Polynomial.aeval (-X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ)
      (ascPochhammer ℝ k)).totalDegree ≤ k := by
    simpa [ascPochhammer_natDegree] using totalDegree_aeval_neg_X_le 0 (ascPochhammer ℝ k)
  have h1 : (Polynomial.aeval (-X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ)
      (ascPochhammer ℝ (m - k))).totalDegree ≤ m - k := by
    simpa [ascPochhammer_natDegree] using totalDegree_aeval_neg_X_le 1 (ascPochhammer ℝ (m - k))
  have hC0 : (C ((-1 : ℝ) ^ k * (m.choose k : ℝ) * (β / α) ^ k) *
      Polynomial.aeval (-X (0 : Fin 2)) (ascPochhammer ℝ k)).totalDegree ≤ k :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact h0)
  have hmul : (C ((-1 : ℝ) ^ k * (m.choose k : ℝ) * (β / α) ^ k) *
      Polynomial.aeval (-X (0 : Fin 2)) (ascPochhammer ℝ k) *
      Polynomial.aeval (-X (1 : Fin 2)) (ascPochhammer ℝ (m - k))).totalDegree ≤ k + (m - k) :=
    (totalDegree_mul _ _).trans (Nat.add_le_add hC0 h1)
  omega

/-- Special boundary value at `(x, y) = (0, m)`: `(-1)^m * m!`. -/
theorem eval_krawtchoukTypeTwoBivPoly_zero_self (α β : ℝ) (m : ℕ) :
    eval ![0, (m : ℝ)] (krawtchoukTypeTwoBivPoly α β m) = (-1 : ℝ) ^ m * (m.factorial : ℝ) := by
  rw [eval_krawtchoukTypeTwoBivPoly, sum_eq_single 0]
  · simp [ascPochhammer_eval_neg_natCast_self]
  · intro k _ hk0; rw [neg_zero, ascPochhammer_ne_zero_eval_zero ℝ hk0, mul_zero, zero_mul]
  · simp

/-- Special boundary value at `(x, y) = (m, 0)`: `(β / α)^m * m!`. -/
theorem eval_krawtchoukTypeTwoBivPoly_self_zero (α β : ℝ) (m : ℕ) :
    eval ![(m : ℝ), 0] (krawtchoukTypeTwoBivPoly α β m) = (β / α) ^ m * (m.factorial : ℝ) := by
  rw [eval_krawtchoukTypeTwoBivPoly, sum_eq_single m]
  · simp only [Nat.sub_self, Nat.choose_self, Nat.cast_one, mul_one, ascPochhammer_zero,
      Polynomial.eval_one, ascPochhammer_eval_neg_natCast_self]
    have hneg : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    linear_combination (β / α) ^ m * (m.factorial : ℝ) * hneg
  · intro k hk _
    have hne : m - k ≠ 0 := by have := mem_range.mp hk; omega
    rw [neg_zero, ascPochhammer_ne_zero_eval_zero ℝ hne, mul_zero]
  · simp

/-- The reduced two-variable Krawtchouk difference operator
`p ↦ X₀ * β * (p - τ_{-1, 1} p) + X₁ * α * (p - τ_{1, -1} p)` on `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def krawtchoukReducedBivDiffOp (α β : ℝ) :
    MvPolynomial (Fin 2) ℝ →ₗ[ℝ] MvPolynomial (Fin 2) ℝ where
  toFun p := X 0 * C β * (p - bivShift (-1) 1 p) + X 1 * C α * (p - bivShift 1 (-1) p)
  map_add' p q := by simp only [map_add]; ring
  map_smul' r p := by
    simp only [Algebra.smul_def, map_mul, AlgEquiv.commutes, RingHom.id_apply]; ring

/-- Definitional expansion of `krawtchoukReducedBivDiffOp`. -/
theorem krawtchoukReducedBivDiffOp_def (α β : ℝ) :
    krawtchoukReducedBivDiffOp α β =
      { toFun := fun p ↦ X 0 * C β * (p - bivShift (-1) 1 p) +
          X 1 * C α * (p - bivShift 1 (-1) p)
        map_add' := fun p q ↦ by simp only [map_add]; ring
        map_smul' := fun r p ↦ by
          simp only [Algebra.smul_def, map_mul, AlgEquiv.commutes, RingHom.id_apply]; ring } := rfl

/-- Pointwise formula for `krawtchoukReducedBivDiffOp`. -/
theorem krawtchoukReducedBivDiffOp_apply (α β : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    krawtchoukReducedBivDiffOp α β p =
      X 0 * C β * (p - bivShift (-1) 1 p) + X 1 * C α * (p - bivShift 1 (-1) p) := rfl

/-- Factored form of `krawtchoukReducedBivDiffOp`. -/
theorem krawtchoukReducedBivDiffOp_eq_factored (α β : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    krawtchoukReducedBivDiffOp α β p =
      X 1 * C α * bivShift 0 (-1) (bivShift 0 1 p - bivShift 1 0 p) -
        X 0 * C β * bivShift (-1) 0 (bivShift 0 1 p - bivShift 1 0 p) := by
  rw [krawtchoukReducedBivDiffOp_apply]
  simp only [map_sub, bivShift_comp_apply, neg_add_cancel, zero_add]
  norm_num; ring

/-- The bivariate Krawtchouk forward recursion difference operator
`\mathcal{F}_K^{(i)} = α τ_{1,0} + β τ_{0,1}`. -/
noncomputable def krawtchoukBivForwardOp (α β : ℝ) :
    MvPolynomial (Fin 2) ℝ →ₗ[ℝ] MvPolynomial (Fin 2) ℝ where
  toFun p := C α * bivShift 1 0 p + C β * bivShift 0 1 p
  map_add' p q := by simp only [map_add]; ring
  map_smul' r p := by
    simp only [Algebra.smul_def, map_mul, AlgEquiv.commutes, RingHom.id_apply]; ring

/-- Definitional expansion of `krawtchoukBivForwardOp`. -/
theorem krawtchoukBivForwardOp_def (α β : ℝ) :
    krawtchoukBivForwardOp α β =
      { toFun := fun p ↦ C α * bivShift 1 0 p + C β * bivShift 0 1 p
        map_add' := fun p q ↦ by simp only [map_add]; ring
        map_smul' := fun r p ↦ by
          simp only [Algebra.smul_def, map_mul, AlgEquiv.commutes, RingHom.id_apply]; ring } := rfl

/-- Pointwise formula for `krawtchoukBivForwardOp`. -/
theorem krawtchoukBivForwardOp_apply (α β : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    krawtchoukBivForwardOp α β p = C α * bivShift 1 0 p + C β * bivShift 0 1 p := rfl

/-- Forward shift relation for `krawtchoukTypeTwoBivPoly`. -/
theorem krawtchoukTypeTwoBivPoly_forward_shift (α β : ℝ) (m : ℕ) (hα : α ≠ 0) :
    bivShift 0 1 (krawtchoukTypeTwoBivPoly α β m) -
      bivShift 1 0 (krawtchoukTypeTwoBivPoly α β m) =
        C (-((m : ℝ) * (α + β) / α)) * krawtchoukTypeTwoBivPoly α β (m - 1) := by
  cases m with
  | zero => simp
  | succ n =>
    apply MvPolynomial.funext; intro v; rw [vec2_eq v]
    set x := v 0; set y := v 1
    simp only [map_sub, map_mul, eval_C, eval_bivShift, add_zero, eval_krawtchoukTypeTwoBivPoly,
      Nat.add_sub_cancel, ← sum_sub_distrib]
    have hsplit : ∀ k ∈ range (n + 2),
        (-1 : ℝ) ^ k * ((n + 1).choose k : ℝ) * (β / α) ^ k *
            (ascPochhammer ℝ k).eval (-x) * (ascPochhammer ℝ (n + 1 - k)).eval (-(y + 1)) -
          (-1 : ℝ) ^ k * ((n + 1).choose k : ℝ) * (β / α) ^ k *
            (ascPochhammer ℝ k).eval (-(x + 1)) * (ascPochhammer ℝ (n + 1 - k)).eval (-y) =
          (-1 : ℝ) ^ k * ((n + 1).choose k : ℝ) * (β / α) ^ k *
              (ascPochhammer ℝ k).eval (-x) *
              (-((n + 1 - k : ℕ) : ℝ) * (ascPochhammer ℝ (n - k)).eval (-y)) +
            (-1 : ℝ) ^ k * ((n + 1).choose k : ℝ) * (β / α) ^ k *
              ((k : ℝ) * (ascPochhammer ℝ (k - 1)).eval (-x)) *
              (ascPochhammer ℝ (n + 1 - k)).eval (-y) := by
      intro k _
      have hy : (ascPochhammer ℝ (n + 1 - k)).eval (-(y + 1)) -
          (ascPochhammer ℝ (n + 1 - k)).eval (-y) =
          -((n + 1 - k : ℕ) : ℝ) * (ascPochhammer ℝ (n - k)).eval (-y) := by
        have h := ascPochhammer_eval_neg_sub_succ (n + 1 - k) y
        rw [show n + 1 - k - 1 = n - k by omega] at h; linarith
      have hx := ascPochhammer_eval_neg_sub_succ k x
      linear_combination
        (-1 : ℝ) ^ k * ((n + 1).choose k : ℝ) * (β / α) ^ k *
          ((ascPochhammer ℝ k).eval (-x) * hy + (ascPochhammer ℝ (n + 1 - k)).eval (-y) * hx)
    rw [sum_congr rfl hsplit, sum_add_distrib]
    have hS1 : ∑ k ∈ range (n + 2),
        (-1 : ℝ) ^ k * ((n + 1).choose k : ℝ) * (β / α) ^ k *
          (ascPochhammer ℝ k).eval (-x) *
          (-((n + 1 - k : ℕ) : ℝ) * (ascPochhammer ℝ (n - k)).eval (-y)) =
        ∑ k ∈ range (n + 1), (-((n : ℝ) + 1)) *
          ((-1 : ℝ) ^ k * (n.choose k : ℝ) * (β / α) ^ k *
            (ascPochhammer ℝ k).eval (-x) * (ascPochhammer ℝ (n - k)).eval (-y)) := by
      rw [sum_range_succ]; simp only [Nat.sub_self, Nat.cast_zero, neg_zero, zero_mul, mul_zero,
        add_zero]
      refine sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hch := choose_mul_sub_eq_succ_mul hkn
      rw [show n + 1 - k = n - k + 1 by omega] at hch
      rw [show n + 1 - k = n - k + 1 by omega]
      calc _ = (-1 : ℝ) ^ k * (β / α) ^ k * (ascPochhammer ℝ k).eval (-x) *
            (ascPochhammer ℝ (n - k)).eval (-y) *
            (-(((n + 1).choose k : ℝ) * ((n - k + 1 : ℕ) : ℝ))) := by ring
        _ = (-1 : ℝ) ^ k * (β / α) ^ k * (ascPochhammer ℝ k).eval (-x) *
            (ascPochhammer ℝ (n - k)).eval (-y) *
            (-(((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ))) := by rw [hch]
        _ = _ := by push_cast; ring
    have hS2 : ∑ k ∈ range (n + 2),
        (-1 : ℝ) ^ k * ((n + 1).choose k : ℝ) * (β / α) ^ k *
          ((k : ℝ) * (ascPochhammer ℝ (k - 1)).eval (-x)) *
          (ascPochhammer ℝ (n + 1 - k)).eval (-y) =
        ∑ k ∈ range (n + 1), (-((n : ℝ) + 1) * (β / α)) *
          ((-1 : ℝ) ^ k * (n.choose k : ℝ) * (β / α) ^ k *
            (ascPochhammer ℝ k).eval (-x) * (ascPochhammer ℝ (n - k)).eval (-y)) := by
      rw [sum_range_succ']; simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [show n + 1 - (k + 1) = n - k by omega, Nat.add_sub_cancel, pow_succ, pow_succ]
      have hch : (((n + 1).choose (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := choose_succ_mul_succ_eq
      calc _ = (-1 : ℝ) ^ k * (-1 : ℝ) * (β / α) ^ k * (β / α) * (ascPochhammer ℝ k).eval (-x) *
            (ascPochhammer ℝ (n - k)).eval (-y) *
            ((((n + 1).choose (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by ring
        _ = (-1 : ℝ) ^ k * (-1 : ℝ) * (β / α) ^ k * (β / α) * (ascPochhammer ℝ k).eval (-x) *
            (ascPochhammer ℝ (n - k)).eval (-y) *
            (((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ)) := by rw [hch]
        _ = _ := by push_cast; ring
    rw [hS1, hS2, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    push_cast; field_simp [hα]; ring

/-- Pointwise forward shift relation for `krawtchoukTypeTwoBivPoly`. -/
theorem eval_krawtchoukTypeTwoBivPoly_forward_shift (α β x y : ℝ) (m : ℕ) (hα : α ≠ 0) :
    eval ![x, y + 1] (krawtchoukTypeTwoBivPoly α β m) -
      eval ![x + 1, y] (krawtchoukTypeTwoBivPoly α β m) =
        -((m : ℝ) * (α + β) / α) * eval ![x, y] (krawtchoukTypeTwoBivPoly α β (m - 1)) := by
  have h := congrArg (eval ![x, y]) (krawtchoukTypeTwoBivPoly_forward_shift α β m hα)
  simpa [eval_bivShift] using h

/-- Backward shift relation for `krawtchoukTypeTwoBivPoly`. -/
theorem krawtchoukTypeTwoBivPoly_backward_shift (α β : ℝ) (m : ℕ) (hα : α ≠ 0) :
    X 1 * C α * bivShift 0 (-1) (krawtchoukTypeTwoBivPoly α β m) -
      X 0 * C β * bivShift (-1) 0 (krawtchoukTypeTwoBivPoly α β m) =
        -(C α * krawtchoukTypeTwoBivPoly α β (m + 1)) := by
  apply MvPolynomial.funext; intro v; rw [vec2_eq v]
  set x := v 0; set y := v 1
  simp only [map_sub, map_mul, map_neg, eval_X, eval_C, Matrix.cons_val_zero,
    Matrix.cons_val_one, eval_bivShift, add_zero, eval_krawtchoukTypeTwoBivPoly, mul_sum,
    ← sum_sub_distrib]
  let f : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * (β / α) ^ k *
    (ascPochhammer ℝ k).eval (-x) * (ascPochhammer ℝ (m + 1 - k)).eval (-y)
  have hstep : ∀ k ∈ range (m + 1),
      y * α * ((-1 : ℝ) ^ k * (m.choose k : ℝ) * (β / α) ^ k *
          (ascPochhammer ℝ k).eval (-x) * (ascPochhammer ℝ (m - k)).eval (-(y + -1))) -
        x * β * ((-1 : ℝ) ^ k * (m.choose k : ℝ) * (β / α) ^ k *
          (ascPochhammer ℝ k).eval (-(x + -1)) * (ascPochhammer ℝ (m - k)).eval (-y)) =
      -α * ((m.choose k : ℝ) * f k + (m.choose k : ℝ) * f (k + 1)) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hx1 : x * (ascPochhammer ℝ k).eval (-(x + -1)) =
        -((ascPochhammer ℝ (k + 1)).eval (-x)) := by
      rw [show -(x + -1) = -x + 1 by ring]; exact ascPochhammer_eval_mul_shift k x
    have hy1 : y * (ascPochhammer ℝ (m - k)).eval (-(y + -1)) =
        -((ascPochhammer ℝ (m + 1 - k)).eval (-y)) := by
      rw [show m + 1 - k = (m - k) + 1 by omega, show -(y + -1) = -y + 1 by ring]
      exact ascPochhammer_eval_mul_shift (m - k) y
    dsimp only [f]
    rw [show m + 1 - (k + 1) = m - k by omega, pow_succ, pow_succ]
    calc _ = (-1 : ℝ) ^ k * (m.choose k : ℝ) * (β / α) ^ k *
          (α * (ascPochhammer ℝ k).eval (-x) * (y * (ascPochhammer ℝ (m - k)).eval (-(y + -1))) -
            β * (x * (ascPochhammer ℝ k).eval (-(x + -1))) *
              (ascPochhammer ℝ (m - k)).eval (-y)) := by ring
      _ = (-1 : ℝ) ^ k * (m.choose k : ℝ) * (β / α) ^ k *
          (-α * (ascPochhammer ℝ k).eval (-x) * (ascPochhammer ℝ (m + 1 - k)).eval (-y) +
            β * (ascPochhammer ℝ (k + 1)).eval (-x) * (ascPochhammer ℝ (m - k)).eval (-y)) := by
          rw [hy1, hx1]; ring
      _ = _ := by field_simp [hα]; ring
  rw [sum_congr rfl hstep, ← mul_sum, sum_add_distrib, sum_pascal_combine, mul_sum,
    show m + 1 + 1 = m + 2 by ring, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ ↦ ?_; dsimp only [f]; ring

/-- Pointwise backward shift relation for `krawtchoukTypeTwoBivPoly`. -/
theorem eval_krawtchoukTypeTwoBivPoly_backward_shift (α β x y : ℝ) (m : ℕ) (hα : α ≠ 0) :
    y * α * eval ![x, y - 1] (krawtchoukTypeTwoBivPoly α β m) -
      x * β * eval ![x - 1, y] (krawtchoukTypeTwoBivPoly α β m) =
        -α * eval ![x, y] (krawtchoukTypeTwoBivPoly α β (m + 1)) := by
  have h := congrArg (eval ![x, y]) (krawtchoukTypeTwoBivPoly_backward_shift α β m hα)
  simpa [eval_bivShift, sub_eq_add_neg] using h

/-- Eigenrelation `\widetilde{\mathcal H}_{K,\mathrm{red}} P_{Km} = m(α + β) P_{Km}` for
`krawtchoukTypeTwoBivPoly`. -/
theorem krawtchoukReducedBivDiffOp_krawtchoukTypeTwoBivPoly (α β : ℝ) (m : ℕ) (hα : α ≠ 0) :
    krawtchoukReducedBivDiffOp α β (krawtchoukTypeTwoBivPoly α β m) =
      ((m : ℝ) * (α + β)) • krawtchoukTypeTwoBivPoly α β m := by
  cases m with
  | zero => rw [krawtchoukTypeTwoBivPoly_zero, krawtchoukReducedBivDiffOp_eq_factored]; simp
  | succ n =>
    rw [krawtchoukReducedBivDiffOp_eq_factored, krawtchoukTypeTwoBivPoly_forward_shift α β _ hα,
      Nat.add_sub_cancel]
    simp only [map_mul, bivShift_C_local]
    have hlhs :
        X 1 * C α * (C (-(((n + 1 : ℕ) : ℝ) * (α + β) / α)) *
            bivShift 0 (-1) (krawtchoukTypeTwoBivPoly α β n)) -
          X 0 * C β * (C (-(((n + 1 : ℕ) : ℝ) * (α + β) / α)) *
            bivShift (-1) 0 (krawtchoukTypeTwoBivPoly α β n)) =
          C (-(((n + 1 : ℕ) : ℝ) * (α + β) / α)) *
            (X 1 * C α * bivShift 0 (-1) (krawtchoukTypeTwoBivPoly α β n) -
              X 0 * C β * bivShift (-1) 0 (krawtchoukTypeTwoBivPoly α β n)) := by ring
    rw [hlhs, krawtchoukTypeTwoBivPoly_backward_shift α β n hα, Algebra.smul_def, algebraMap_eq]
    have hc : -(((n + 1 : ℕ) : ℝ) * (α + β) / α) * -α = ((n + 1 : ℕ) : ℝ) * (α + β) := by
      field_simp [hα]
    calc C (-(((n + 1 : ℕ) : ℝ) * (α + β) / α)) * -(C α * krawtchoukTypeTwoBivPoly α β (n + 1))
        = (C (-(((n + 1 : ℕ) : ℝ) * (α + β) / α)) * (-C α)) *
            krawtchoukTypeTwoBivPoly α β (n + 1) := by ring
      _ = C (-(((n + 1 : ℕ) : ℝ) * (α + β) / α) * -α) *
            krawtchoukTypeTwoBivPoly α β (n + 1) := by simp only [← map_neg, ← map_mul]
      _ = _ := by rw [hc]

/-- Backward recursion relation for `krawtchoukTypeTwoBivPoly`. -/
theorem krawtchoukTypeTwoBivPoly_backward_recursion (α β : ℝ) (m : ℕ) :
    bivBackwardOp (krawtchoukTypeTwoBivPoly α β m) =
      (X 0 + X 1 - C (m : ℝ)) * krawtchoukTypeTwoBivPoly α β m := by
  apply MvPolynomial.funext; intro v; rw [vec2_eq v]
  set x := v 0; set y := v 1
  rw [bivBackwardOp_apply]
  simp only [map_add, map_mul, map_sub, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
    eval_bivShift, add_zero, eval_krawtchoukTypeTwoBivPoly, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hx := ascPochhammer_eval_neg_mul_succ k x
  have hy := ascPochhammer_eval_neg_mul_succ (m - k) y
  rw [show -(x + -1) = -x + 1 by ring, show -(y + -1) = -y + 1 by ring]
  set c := (-1 : ℝ) ^ k * (m.choose k : ℝ) * (β / α) ^ k
  calc x * (c * (ascPochhammer ℝ k).eval (-x + 1) * (ascPochhammer ℝ (m - k)).eval (-y)) +
        y * (c * (ascPochhammer ℝ k).eval (-x) * (ascPochhammer ℝ (m - k)).eval (-y + 1))
      = c * ((x * (ascPochhammer ℝ k).eval (-x + 1)) * (ascPochhammer ℝ (m - k)).eval (-y) +
          (ascPochhammer ℝ k).eval (-x) * (y * (ascPochhammer ℝ (m - k)).eval (-y + 1))) := by ring
    _ = c * (((x - (k : ℝ)) + (y - ((m - k : ℕ) : ℝ))) *
          (ascPochhammer ℝ k).eval (-x) * (ascPochhammer ℝ (m - k)).eval (-y)) := by
        rw [hx, hy]; ring
    _ = _ := by rw [Nat.cast_sub hkm]; ring

/-- Pointwise backward recursion relation for `krawtchoukTypeTwoBivPoly`. -/
theorem eval_krawtchoukTypeTwoBivPoly_backward_recursion (α β x y : ℝ) (m : ℕ) :
    x * eval ![x - 1, y] (krawtchoukTypeTwoBivPoly α β m) +
      y * eval ![x, y - 1] (krawtchoukTypeTwoBivPoly α β m) =
        (x + y - (m : ℝ)) * eval ![x, y] (krawtchoukTypeTwoBivPoly α β m) := by
  have h := congrArg (eval ![x, y]) (krawtchoukTypeTwoBivPoly_backward_recursion α β m)
  simpa [bivBackwardOp_apply, eval_bivShift, sub_eq_add_neg] using h

/-- Krawtchouk operator identity
`\widetilde{\mathcal H}_{K,\mathrm{red}} + \mathcal{F}_K \mathcal{G} = (α + β)(X₀ + X₁ + 1)`. -/
theorem krawtchoukReducedBivDiffOp_add_krawtchoukBivForwardOp_comp_bivBackwardOp (α β : ℝ)
    (p : MvPolynomial (Fin 2) ℝ) :
    krawtchoukReducedBivDiffOp α β p + krawtchoukBivForwardOp α β (bivBackwardOp p) =
      C (α + β) * (X 0 + X 1 + 1) * p := by
  apply MvPolynomial.funext; intro v; rw [vec2_eq v]
  rw [krawtchoukReducedBivDiffOp_apply, krawtchoukBivForwardOp_apply]
  simp only [map_add, map_mul, map_sub, bivBackwardOp_apply, eval_X, eval_C, map_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, eval_bivShift, add_zero]
  norm_num; ring

/-- Forward recursion relation for `krawtchoukTypeTwoBivPoly`. -/
theorem krawtchoukTypeTwoBivPoly_forward_recursion (α β : ℝ) (m : ℕ) (hα : α ≠ 0) :
    krawtchoukBivForwardOp α β (krawtchoukTypeTwoBivPoly α β m) =
      C (α + β) * krawtchoukTypeTwoBivPoly α β m := by
  let L : MvPolynomial (Fin 2) ℝ := X 0 + X 1 + 1 - C (m : ℝ)
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have he := congrArg (eval ![(m : ℝ), 0]) h0; simp [L] at he
  have hfg1 : krawtchoukBivForwardOp α β (bivBackwardOp (krawtchoukTypeTwoBivPoly α β m)) =
      L * (C (α + β) * krawtchoukTypeTwoBivPoly α β m) := by
    have hop := krawtchoukReducedBivDiffOp_add_krawtchoukBivForwardOp_comp_bivBackwardOp α β
      (krawtchoukTypeTwoBivPoly α β m)
    rw [krawtchoukReducedBivDiffOp_krawtchoukTypeTwoBivPoly α β m hα, Algebra.smul_def,
      algebraMap_eq] at hop
    have hsub : krawtchoukBivForwardOp α β (bivBackwardOp (krawtchoukTypeTwoBivPoly α β m)) =
        (C (α + β) * (X 0 + X 1 + 1) - C ((m : ℝ) * (α + β))) *
          krawtchoukTypeTwoBivPoly α β m := by
      linear_combination hop
    rw [hsub, show C (α + β) * (X 0 + X 1 + 1) - C ((m : ℝ) * (α + β)) = L * C (α + β) by
      simp only [L, map_mul]; ring, mul_assoc]
  have hfg2 : krawtchoukBivForwardOp α β (bivBackwardOp (krawtchoukTypeTwoBivPoly α β m)) =
      L * krawtchoukBivForwardOp α β (krawtchoukTypeTwoBivPoly α β m) := by
    rw [krawtchoukTypeTwoBivPoly_backward_recursion, krawtchoukBivForwardOp_apply]
    obtain ⟨hs1, hs2⟩ := bivShift_linear_sum_sub_local m (krawtchoukTypeTwoBivPoly α β m)
    rw [hs1, hs2, krawtchoukBivForwardOp_apply]; ring
  exact mul_left_cancel₀ hL_ne (hfg2.symm.trans hfg1)

/-- Pointwise forward recursion relation for `krawtchoukTypeTwoBivPoly`. -/
theorem eval_krawtchoukTypeTwoBivPoly_forward_recursion (α β x y : ℝ) (m : ℕ) (hα : α ≠ 0) :
    α * eval ![x + 1, y] (krawtchoukTypeTwoBivPoly α β m) +
      β * eval ![x, y + 1] (krawtchoukTypeTwoBivPoly α β m) =
        (α + β) * eval ![x, y] (krawtchoukTypeTwoBivPoly α β m) := by
  have h := congrArg (eval ![x, y]) (krawtchoukTypeTwoBivPoly_forward_recursion α β m hα)
  simpa [krawtchoukBivForwardOp_apply, eval_bivShift] using h

private lemma tendsto_ascPochhammer_div_pow (a c : ℝ) (n : ℕ) :
    Filter.Tendsto (fun t : ℝ ↦ (ascPochhammer ℝ n).eval (a * t + c) / t ^ n)
      Filter.atTop (nhds (a ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ᶠ t : ℝ in Filter.atTop,
        ((ascPochhammer ℝ n).eval (a * t + c) / t ^ n) * (a + (c + (n : ℝ)) / t) =
          (ascPochhammer ℝ (n + 1)).eval (a * t + c) / t ^ (n + 1) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, pow_succ]
      field_simp [ht.ne']; ring
    refine Filter.Tendsto.congr' hstep ?_
    have hmul : Filter.Tendsto (fun t : ℝ ↦ a + (c + (n : ℝ)) / t) Filter.atTop (nhds (a + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)
    simpa [pow_succ, add_zero] using ih.mul hmul

/-- Scaling limit `t → +∞` from `hahnTypeTwoBivPoly (α * t) (β * t) m / (α * t)_m` to
`(-1)^m * krawtchoukTypeTwoBivPoly α β m`. -/
theorem tendsto_eval_hahnTypeTwoBivPoly_div_ascPochhammer_eq_krawtchouk
    (α β x y : ℝ) (m : ℕ) (hα : α ≠ 0) :
    Filter.Tendsto
      (fun t : ℝ ↦ eval ![x, y] (hahnTypeTwoBivPoly (α * t) (β * t) m) /
        (ascPochhammer ℝ m).eval (α * t))
      Filter.atTop
      (nhds ((-1 : ℝ) ^ m * eval ![x, y] (krawtchoukTypeTwoBivPoly α β m))) := by
  have hrew : ∀ t : ℝ,
      eval ![x, y] (hahnTypeTwoBivPoly (α * t) (β * t) m) / (ascPochhammer ℝ m).eval (α * t) =
        (-1 : ℝ) ^ m * ∑ k ∈ range (m + 1),
          (-1 : ℝ) ^ k * (m.choose k : ℝ) *
            (((ascPochhammer ℝ k).eval (β * t + ((m - k : ℕ) : ℝ)) *
                (ascPochhammer ℝ (m - k)).eval (α * t + (k : ℝ))) /
              (ascPochhammer ℝ m).eval (α * t)) *
            (ascPochhammer ℝ k).eval (-x) * (ascPochhammer ℝ (m - k)).eval (-y) := by
    intro t
    rw [eval_hahnTypeTwoBivPoly, ← sum_range_reflect, sum_div, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hsub1 : m + 1 - 1 - k = m - k := by omega
    have hsub2 : m - (m - k) = k := Nat.sub_sub_self hkm
    have hch : (m.choose (m - k) : ℝ) = (m.choose k : ℝ) := by
      exact_mod_cast Nat.choose_symm hkm
    have harg : α * t + (m : ℝ) - ((m - k : ℕ) : ℝ) = α * t + (k : ℝ) := by
      rw [Nat.cast_sub hkm]; ring
    have hneg : (-1 : ℝ) ^ m * (-1 : ℝ) ^ k = (-1 : ℝ) ^ (m - k) := by
      have h1 : (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m - k) * (-1 : ℝ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkm]
      have h2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      calc (-1 : ℝ) ^ m * (-1 : ℝ) ^ k
          = (-1 : ℝ) ^ (m - k) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by rw [h1]; ring
        _ = (-1 : ℝ) ^ (m - k) := by rw [h2, mul_one]
    rw [hsub1, hsub2, hch, harg, ← hneg]; ring
  simp_rw [hrew, eval_krawtchoukTypeTwoBivPoly, mul_sum]
  refine tendsto_finsetSum _ fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hratio : Filter.Tendsto
      (fun t : ℝ ↦
        ((ascPochhammer ℝ k).eval (β * t + ((m - k : ℕ) : ℝ)) *
            (ascPochhammer ℝ (m - k)).eval (α * t + (k : ℝ))) /
          (ascPochhammer ℝ m).eval (α * t))
      Filter.atTop (nhds ((β / α) ^ k)) := by
    have hdiv : ∀ᶠ t : ℝ in Filter.atTop,
        (((ascPochhammer ℝ k).eval (β * t + ((m - k : ℕ) : ℝ)) / t ^ k) *
            ((ascPochhammer ℝ (m - k)).eval (α * t + (k : ℝ)) / t ^ (m - k))) /
            ((ascPochhammer ℝ m).eval (α * t) / t ^ m) =
          ((ascPochhammer ℝ k).eval (β * t + ((m - k : ℕ) : ℝ)) *
            (ascPochhammer ℝ (m - k)).eval (α * t + (k : ℝ))) /
          (ascPochhammer ℝ m).eval (α * t) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      have hpow : t ^ k * t ^ (m - k) = t ^ m := by rw [← pow_add, Nat.add_sub_of_le hkm]
      have ht_ne : t ^ m ≠ 0 := pow_ne_zero m ht.ne'
      rw [div_mul_div_comm, hpow, div_div_div_cancel_right₀ ht_ne]
    refine Filter.Tendsto.congr' hdiv ?_
    have hnum := (tendsto_ascPochhammer_div_pow β ((m - k : ℕ) : ℝ) k).mul
      (tendsto_ascPochhammer_div_pow α (k : ℝ) (m - k))
    have hden := tendsto_ascPochhammer_div_pow α 0 m
    simp only [add_zero] at hden
    have hαm_ne : α ^ m ≠ 0 := pow_ne_zero m hα
    have hlim : (β ^ k * α ^ (m - k)) / α ^ m = (β / α) ^ k := by
      have hαpow : α ^ k * α ^ (m - k) = α ^ m := by rw [← pow_add, Nat.add_sub_of_le hkm]
      rw [← hαpow, div_pow]; field_simp [pow_ne_zero k hα, pow_ne_zero (m - k) hα]
    rw [← hlim]; exact hnum.div hden hαm_ne
  let c₁ : ℝ := (-1 : ℝ) ^ k * (m.choose k : ℝ)
  let c₂ : ℝ := (ascPochhammer ℝ k).eval (-x)
  let c₃ : ℝ := (ascPochhammer ℝ (m - k)).eval (-y)
  have hterm : Filter.Tendsto
      (fun t : ℝ ↦ (-1 : ℝ) ^ m * (c₁ *
        (((ascPochhammer ℝ k).eval (β * t + ((m - k : ℕ) : ℝ)) *
            (ascPochhammer ℝ (m - k)).eval (α * t + (k : ℝ))) /
          (ascPochhammer ℝ m).eval (α * t)) * c₂ * c₃))
      Filter.atTop
      (nhds ((-1 : ℝ) ^ m * (c₁ * (β / α) ^ k * c₂ * c₃))) := by
    have h1 := ((tendsto_const_nhds (x := c₁)).mul hratio).mul (tendsto_const_nhds (x := c₂))
    exact (tendsto_const_nhds (x := (-1 : ℝ) ^ m)).mul (h1.mul (tendsto_const_nhds (x := c₃)))
  simpa only [c₁, c₂, c₃, mul_assoc] using hterm

end Papers.arxiv_2305_09170
