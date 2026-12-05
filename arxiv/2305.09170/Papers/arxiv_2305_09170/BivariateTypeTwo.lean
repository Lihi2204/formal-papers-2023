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

public import PaperLib.Algebra.MvPolynomial.Taylor
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Bivariate Type-Two Hahn Eigenpolynomials, Shifts, and Recursions

This module formalizes the two-variable type-two Hahn eigenpolynomials, the reduced 2D
difference operator, forward/backward shift relations, eigenrelation, and forward/backward
difference recursions (`arXiv:2305.09170v3`).

## Main declarations

* `Papers.arxiv_2305_09170.bivShift`: bivariate Taylor shift automorphism on
  `MvPolynomial (Fin 2) R`.
* `Papers.arxiv_2305_09170.hahnTypeTwoBivPoly`,
  `Papers.arxiv_2305_09170.eval_hahnTypeTwoBivPoly`,
  `Papers.arxiv_2305_09170.hahnTypeTwoBivPoly_zero`,
  `Papers.arxiv_2305_09170.hahnTypeTwoBivPoly_one`,
  `Papers.arxiv_2305_09170.totalDegree_hahnTypeTwoBivPoly_le`,
  `Papers.arxiv_2305_09170.eval_hahnTypeTwoBivPoly_self_zero`,
  `Papers.arxiv_2305_09170.eval_hahnTypeTwoBivPoly_zero_self`: explicit bivariate Hahn
  type-two polynomial, low-degree evaluations, total-degree bound, and boundary values.
* `Papers.arxiv_2305_09170.hahnReducedBivDiffOp`,
  `Papers.arxiv_2305_09170.hahnReducedBivDiffOp_eq_factored`,
  `Papers.arxiv_2305_09170.hahnTypeTwoBivPoly_forward_shift`,
  `Papers.arxiv_2305_09170.hahnTypeTwoBivPoly_backward_shift`,
  `Papers.arxiv_2305_09170.hahnReducedBivDiffOp_hahnTypeTwoBivPoly`: reduced 2D difference
  operator, shifts, and eigenrelation.
* `Papers.arxiv_2305_09170.bivForwardOp`, `Papers.arxiv_2305_09170.bivBackwardOp`,
  `Papers.arxiv_2305_09170.hahnTypeTwoBivPoly_backward_recursion`,
  `Papers.arxiv_2305_09170.hahnReducedBivDiffOp_add_bivForwardOp_comp_bivBackwardOp`,
  `Papers.arxiv_2305_09170.hahnTypeTwoBivPoly_forward_recursion`: forward and backward
  difference recursions.

## Source correspondence

* `main.tex` (`arXiv:2305.09170v3`):
  * `\label{sec:hieig}`, `\label{Hifact}`:
    `hahnReducedBivDiffOp`, `hahnReducedBivDiffOp_eq_factored`.
  * `\label{theo:Pishape}`:
    `hahnTypeTwoBivPoly`, `hahnReducedBivDiffOp_hahnTypeTwoBivPoly`.
  * `\label{rema:special}`:
    `eval_hahnTypeTwoBivPoly_self_zero`, `eval_hahnTypeTwoBivPoly_zero_self`.
  * `\label{prop:PiForbac}`:
    `hahnTypeTwoBivPoly_forward_shift`, `hahnTypeTwoBivPoly_backward_shift`.
  * `\label{theo:rec}`:
    `bivForwardOp`, `bivBackwardOp`, `hahnTypeTwoBivPoly_forward_recursion`,
    `hahnTypeTwoBivPoly_backward_recursion`,
    `hahnReducedBivDiffOp_add_bivForwardOp_comp_bivBackwardOp`.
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

/-! ### 1. Bivariate Shift Automorphisms -/

section BivShift

/-- The bivariate Taylor shift `R`-algebra automorphism `p(X₀, X₁) ↦ p(X₀ + dx, X₁ + dy)` on
`MvPolynomial (Fin 2) R`. -/
noncomputable def bivShift {R : Type*} [CommRing R] (dx dy : R) :
    MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R :=
  taylorAlgEquiv ![dx, dy]

/-- Definitional expansion of `bivShift`. -/
theorem bivShift_def {R : Type*} [CommRing R] (dx dy : R) :
    bivShift dx dy = taylorAlgEquiv ![dx, dy] := rfl

/-- Action of `bivShift` via `MvPolynomial.taylor`. -/
@[grind =]
theorem bivShift_apply {R : Type*} [CommRing R] (dx dy : R) (p : MvPolynomial (Fin 2) R) :
    bivShift dx dy p = taylor ![dx, dy] p := rfl

@[simp]
theorem bivShift_zero {R : Type*} [CommRing R] : bivShift (0 : R) 0 = 1 := by
  have h : (![0, 0] : Fin 2 → R) = 0 := by funext i; fin_cases i <;> rfl
  rw [bivShift_def, h, taylorAlgEquiv_zero]

@[simp]
theorem bivShift_symm {R : Type*} [CommRing R] (dx dy : R) :
    (bivShift dx dy).symm = bivShift (-dx) (-dy) := by
  have h : -(![dx, dy] : Fin 2 → R) = ![-dx, -dy] := by funext i; fin_cases i <;> rfl
  rw [bivShift_def, taylorAlgEquiv_symm, h, bivShift_def]

/-- Composition of two bivariate Taylor shifts adds their shift vectors. -/
theorem bivShift_comp_apply {R : Type*} [CommRing R] (dx₁ dy₁ dx₂ dy₂ : R)
    (p : MvPolynomial (Fin 2) R) :
    bivShift dx₁ dy₁ (bivShift dx₂ dy₂ p) = bivShift (dx₁ + dx₂) (dy₁ + dy₂) p := by
  have h : (![dx₁, dy₁] : Fin 2 → R) + ![dx₂, dy₂] = ![dx₁ + dx₂, dy₁ + dy₂] := by
    funext i; fin_cases i <;> rfl
  rw [bivShift_apply, bivShift_apply, bivShift_apply, taylor_taylor, h]

@[simp, grind =]
theorem bivShift_X_zero {R : Type*} [CommRing R] (dx dy : R) :
    bivShift dx dy (X 0 : MvPolynomial (Fin 2) R) = X 0 + C dx := by
  simp [bivShift_apply]

@[simp, grind =]
theorem bivShift_X_one {R : Type*} [CommRing R] (dx dy : R) :
    bivShift dx dy (X 1 : MvPolynomial (Fin 2) R) = X 1 + C dy := by
  simp [bivShift_apply]

@[simp]
private lemma bivShift_C {R : Type*} [CommRing R] (dx dy c : R) :
    bivShift dx dy (C c : MvPolynomial (Fin 2) R) = C c :=
  AlgEquiv.commutes (bivShift dx dy) c

@[simp, grind =]
theorem eval_bivShift {R : Type*} [CommRing R] (dx dy x y : R) (p : MvPolynomial (Fin 2) R) :
    eval ![x, y] (bivShift dx dy p) = eval ![x + dx, y + dy] p := by
  have h : (![x, y] : Fin 2 → R) + ![dx, dy] = ![x + dx, y + dy] := by
    funext i; fin_cases i <;> rfl
  rw [bivShift_apply, eval_taylor, h]

end BivShift

/-! ### 2. Two-Variable Hahn Type-Two Polynomials -/

/-- The degree-`m` two-variable Hahn type-two eigenpolynomial
`∑ k=0^m (-1)^k C(m, k) (β + k)_{m-k} (α + m - k)_k (-X₀)_{m-k} (-X₁)_k` in
`MvPolynomial (Fin 2) ℝ`. -/
noncomputable def hahnTypeTwoBivPoly (α β : ℝ) (m : ℕ) : MvPolynomial (Fin 2) ℝ :=
  ∑ k ∈ range (m + 1),
    C ((-1 : ℝ) ^ k * (m.choose k : ℝ) * (ascPochhammer ℝ (m - k)).eval (β + (k : ℝ)) *
        (ascPochhammer ℝ k).eval (α + (m : ℝ) - (k : ℝ))) *
      Polynomial.aeval (-X 0) (ascPochhammer ℝ (m - k)) *
      Polynomial.aeval (-X 1) (ascPochhammer ℝ k)

/-- Definitional expansion of `hahnTypeTwoBivPoly`. -/
theorem hahnTypeTwoBivPoly_def (α β : ℝ) (m : ℕ) :
    hahnTypeTwoBivPoly α β m =
      ∑ k ∈ range (m + 1),
        C ((-1 : ℝ) ^ k * (m.choose k : ℝ) * (ascPochhammer ℝ (m - k)).eval (β + (k : ℝ)) *
            (ascPochhammer ℝ k).eval (α + (m : ℝ) - (k : ℝ))) *
          Polynomial.aeval (-X 0) (ascPochhammer ℝ (m - k)) *
          Polynomial.aeval (-X 1) (ascPochhammer ℝ k) := rfl

/-- Pointwise evaluation of `hahnTypeTwoBivPoly` at `![x, y]`. -/
theorem eval_hahnTypeTwoBivPoly (α β : ℝ) (m : ℕ) (x y : ℝ) :
    eval ![x, y] (hahnTypeTwoBivPoly α β m) =
      ∑ k ∈ range (m + 1),
        (-1 : ℝ) ^ k * (m.choose k : ℝ) * (ascPochhammer ℝ (m - k)).eval (β + (k : ℝ)) *
          (ascPochhammer ℝ k).eval (α + (m : ℝ) - (k : ℝ)) *
          (ascPochhammer ℝ (m - k)).eval (-x) * (ascPochhammer ℝ k).eval (-y) := by
  rw [hahnTypeTwoBivPoly_def, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [map_mul, eval_C, eval_aeval_mv, map_neg, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]

@[simp, grind =]
theorem hahnTypeTwoBivPoly_zero (α β : ℝ) : hahnTypeTwoBivPoly α β 0 = 1 := by
  simp [hahnTypeTwoBivPoly_def]

/-- Degree-`1` evaluation `hahnTypeTwoBivPoly α β 1 = C α * X 1 - C β * X 0`. -/
theorem hahnTypeTwoBivPoly_one (α β : ℝ) :
    hahnTypeTwoBivPoly α β 1 = C α * X 1 - C β * X 0 := by
  rw [hahnTypeTwoBivPoly_def, sum_range_succ, sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, pow_zero, Nat.choose_zero_right, Nat.cast_one,
    Nat.cast_zero, add_zero, sub_zero, ascPochhammer_zero, Polynomial.eval_one, mul_one,
    ascPochhammer_one, Polynomial.eval_X, map_one, pow_one, Nat.choose_self, one_mul,
    Polynomial.aeval_X, add_sub_cancel_right]
  rw [show C (-1 * α) = -C α by rw [neg_one_mul, map_neg]]
  ring

/-- The total degree of `hahnTypeTwoBivPoly α β m` is at most `m`. -/
theorem totalDegree_hahnTypeTwoBivPoly_le (α β : ℝ) (m : ℕ) :
    (hahnTypeTwoBivPoly α β m).totalDegree ≤ m := by
  rw [hahnTypeTwoBivPoly_def]
  refine totalDegree_finsetSum_le fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have h0 : (Polynomial.aeval (-X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ)
      (ascPochhammer ℝ (m - k))).totalDegree ≤ m - k := by
    simpa [ascPochhammer_natDegree] using totalDegree_aeval_neg_X_le 0 (ascPochhammer ℝ (m - k))
  have h1 : (Polynomial.aeval (-X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ)
      (ascPochhammer ℝ k)).totalDegree ≤ k := by
    simpa [ascPochhammer_natDegree] using totalDegree_aeval_neg_X_le 1 (ascPochhammer ℝ k)
  have hC0 : (C ((-1 : ℝ) ^ k * (m.choose k : ℝ) *
        (ascPochhammer ℝ (m - k)).eval (β + (k : ℝ)) *
        (ascPochhammer ℝ k).eval (α + (m : ℝ) - (k : ℝ))) *
      Polynomial.aeval (-X (0 : Fin 2)) (ascPochhammer ℝ (m - k))).totalDegree ≤ m - k :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact h0)
  have hmul : (C ((-1 : ℝ) ^ k * (m.choose k : ℝ) *
        (ascPochhammer ℝ (m - k)).eval (β + (k : ℝ)) *
        (ascPochhammer ℝ k).eval (α + (m : ℝ) - (k : ℝ))) *
      Polynomial.aeval (-X (0 : Fin 2)) (ascPochhammer ℝ (m - k)) *
      Polynomial.aeval (-X (1 : Fin 2)) (ascPochhammer ℝ k)).totalDegree ≤ (m - k) + k :=
    (totalDegree_mul _ _).trans (Nat.add_le_add hC0 h1)
  omega

/-- Special boundary value at `(x, y) = (m, 0)`: `(-1)^m * m! * (β)_m`. -/
theorem eval_hahnTypeTwoBivPoly_self_zero (α β : ℝ) (m : ℕ) :
    eval ![(m : ℝ), 0] (hahnTypeTwoBivPoly α β m) =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) * (ascPochhammer ℝ m).eval β := by
  rw [eval_hahnTypeTwoBivPoly, sum_eq_single 0]
  · simp [ascPochhammer_eval_neg_natCast_self]; ring
  · intro k _ hk0; rw [neg_zero, ascPochhammer_ne_zero_eval_zero ℝ hk0, mul_zero]
  · simp

/-- Special boundary value at `(x, y) = (0, m)`: `m! * (α)_m`. -/
theorem eval_hahnTypeTwoBivPoly_zero_self (α β : ℝ) (m : ℕ) :
    eval ![0, (m : ℝ)] (hahnTypeTwoBivPoly α β m) =
      (m.factorial : ℝ) * (ascPochhammer ℝ m).eval α := by
  rw [eval_hahnTypeTwoBivPoly, sum_eq_single m]
  · simp only [Nat.sub_self, Nat.choose_self, Nat.cast_one, mul_one, ascPochhammer_zero,
      Polynomial.eval_one, add_sub_cancel_right, neg_zero, ascPochhammer_eval_neg_natCast_self]
    have hneg : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    linear_combination (m.factorial : ℝ) * (ascPochhammer ℝ m).eval α * hneg
  · intro k hk _
    have hne : m - k ≠ 0 := by have := mem_range.mp hk; omega
    rw [neg_zero, ascPochhammer_ne_zero_eval_zero ℝ hne, mul_zero, zero_mul]
  · simp

/-! ### 3. Reduced 2D Difference Operator, Shifts, Eigenrelation, and Recursions -/

/-- The reduced two-variable difference operator
`p ↦ X₀(X₁ + β)(p - τ_{-1, 1} p) + X₁(X₀ + α)(p - τ_{1, -1} p)` on `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def hahnReducedBivDiffOp (α β : ℝ) :
    MvPolynomial (Fin 2) ℝ →ₗ[ℝ] MvPolynomial (Fin 2) ℝ where
  toFun p :=
    X 0 * (X 1 + C β) * (p - bivShift (-1) 1 p) +
      X 1 * (X 0 + C α) * (p - bivShift 1 (-1) p)
  map_add' p q := by simp only [map_add]; ring
  map_smul' r p := by
    simp only [Algebra.smul_def, map_mul, AlgEquiv.commutes, RingHom.id_apply]; ring

/-- Definitional expansion of `hahnReducedBivDiffOp`. -/
theorem hahnReducedBivDiffOp_def (α β : ℝ) :
    hahnReducedBivDiffOp α β =
      { toFun := fun p ↦ X 0 * (X 1 + C β) * (p - bivShift (-1) 1 p) +
          X 1 * (X 0 + C α) * (p - bivShift 1 (-1) p)
        map_add' := fun p q ↦ by simp only [map_add]; ring
        map_smul' := fun r p ↦ by
          simp only [Algebra.smul_def, map_mul, AlgEquiv.commutes, RingHom.id_apply]; ring } := rfl

/-- Pointwise formula for `hahnReducedBivDiffOp`. -/
theorem hahnReducedBivDiffOp_apply (α β : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    hahnReducedBivDiffOp α β p =
      X 0 * (X 1 + C β) * (p - bivShift (-1) 1 p) +
        X 1 * (X 0 + C α) * (p - bivShift 1 (-1) p) := rfl

/-- Factored form of `hahnReducedBivDiffOp` via `(τ_{0,1} - τ_{1,0})`. -/
theorem hahnReducedBivDiffOp_eq_factored (α β : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    hahnReducedBivDiffOp α β p =
      X 1 * (X 0 + C α) * bivShift 0 (-1) (bivShift 0 1 p - bivShift 1 0 p) -
        X 0 * (X 1 + C β) * bivShift (-1) 0 (bivShift 0 1 p - bivShift 1 0 p) := by
  rw [hahnReducedBivDiffOp_apply]
  simp only [map_sub, bivShift_comp_apply, neg_add_cancel, zero_add]
  norm_num; ring

/-- Forward shift relation for `hahnTypeTwoBivPoly`. -/
theorem hahnTypeTwoBivPoly_forward_shift (α β : ℝ) (m : ℕ) :
    bivShift 0 1 (hahnTypeTwoBivPoly α β m) - bivShift 1 0 (hahnTypeTwoBivPoly α β m) =
      C ((m : ℝ) * ((m : ℝ) + α + β - 1)) * hahnTypeTwoBivPoly (α + 1) (β + 1) (m - 1) := by
  cases m with
  | zero => simp
  | succ n =>
    apply MvPolynomial.funext; intro v; rw [vec2_eq v]
    set x := v 0; set y := v 1
    simp only [map_sub, map_mul, eval_C, eval_bivShift, add_zero, eval_hahnTypeTwoBivPoly,
      Nat.add_sub_cancel, ← sum_sub_distrib]
    have hsplit : ∀ k ∈ range (n + 2),
        (-1 : ℝ) ^ k * ((n + 1).choose k : ℝ) *
            (ascPochhammer ℝ (n + 1 - k)).eval (β + (k : ℝ)) *
            (ascPochhammer ℝ k).eval (α + ((n + 1 : ℕ) : ℝ) - (k : ℝ)) *
            (ascPochhammer ℝ (n + 1 - k)).eval (-x) * (ascPochhammer ℝ k).eval (-(y + 1)) -
          (-1 : ℝ) ^ k * ((n + 1).choose k : ℝ) *
            (ascPochhammer ℝ (n + 1 - k)).eval (β + (k : ℝ)) *
            (ascPochhammer ℝ k).eval (α + ((n + 1 : ℕ) : ℝ) - (k : ℝ)) *
            (ascPochhammer ℝ (n + 1 - k)).eval (-(x + 1)) * (ascPochhammer ℝ k).eval (-y) =
          (-1 : ℝ) ^ k * ((n + 1).choose k : ℝ) *
              (ascPochhammer ℝ (n + 1 - k)).eval (β + (k : ℝ)) *
              (ascPochhammer ℝ k).eval (α + ((n + 1 : ℕ) : ℝ) - (k : ℝ)) *
              (ascPochhammer ℝ (n + 1 - k)).eval (-x) *
              (-(k : ℝ) * (ascPochhammer ℝ (k - 1)).eval (-y)) +
            (-1 : ℝ) ^ k * ((n + 1).choose k : ℝ) *
              (ascPochhammer ℝ (n + 1 - k)).eval (β + (k : ℝ)) *
              (ascPochhammer ℝ k).eval (α + ((n + 1 : ℕ) : ℝ) - (k : ℝ)) *
              ((n + 1 - k : ℕ) : ℝ) * (ascPochhammer ℝ (n - k)).eval (-x) *
              (ascPochhammer ℝ k).eval (-y) := by
      intro k _
      have hy : (ascPochhammer ℝ k).eval (-(y + 1)) - (ascPochhammer ℝ k).eval (-y) =
          -(k : ℝ) * (ascPochhammer ℝ (k - 1)).eval (-y) := by
        linarith [ascPochhammer_eval_neg_sub_succ k y]
      have hx : (ascPochhammer ℝ (n + 1 - k)).eval (-x) -
          (ascPochhammer ℝ (n + 1 - k)).eval (-(x + 1)) =
          ((n + 1 - k : ℕ) : ℝ) * (ascPochhammer ℝ (n - k)).eval (-x) := by
        simpa [show n + 1 - k - 1 = n - k by omega] using
          ascPochhammer_eval_neg_sub_succ (n + 1 - k) x
      linear_combination
        (-1 : ℝ) ^ k * ((n + 1).choose k : ℝ) *
          (ascPochhammer ℝ (n + 1 - k)).eval (β + (k : ℝ)) *
          (ascPochhammer ℝ k).eval (α + ((n + 1 : ℕ) : ℝ) - (k : ℝ)) *
          ((ascPochhammer ℝ (n + 1 - k)).eval (-x) * hy + (ascPochhammer ℝ k).eval (-y) * hx)
    rw [sum_congr rfl hsplit, sum_add_distrib]
    have hS1 : ∑ k ∈ range (n + 2),
        (-1 : ℝ) ^ k * ((n + 1).choose k : ℝ) *
          (ascPochhammer ℝ (n + 1 - k)).eval (β + (k : ℝ)) *
          (ascPochhammer ℝ k).eval (α + ((n + 1 : ℕ) : ℝ) - (k : ℝ)) *
          (ascPochhammer ℝ (n + 1 - k)).eval (-x) *
          (-(k : ℝ) * (ascPochhammer ℝ (k - 1)).eval (-y)) =
        ∑ k ∈ range (n + 1), ((n + 1 : ℝ) * (α + (n : ℝ) - (k : ℝ))) *
          ((-1 : ℝ) ^ k * (n.choose k : ℝ) *
            (ascPochhammer ℝ (n - k)).eval (β + 1 + (k : ℝ)) *
            (ascPochhammer ℝ k).eval (α + 1 + (n : ℝ) - (k : ℝ)) *
            (ascPochhammer ℝ (n - k)).eval (-x) * (ascPochhammer ℝ k).eval (-y)) := by
      rw [sum_range_succ']
      simp only [Nat.cast_zero, neg_zero, zero_mul, mul_zero, add_zero]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [show n + 1 - (k + 1) = n - k by omega, Nat.add_sub_cancel,
        show β + ((k + 1 : ℕ) : ℝ) = β + 1 + (k : ℝ) by push_cast; ring,
        show α + ((n + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = α + (n : ℝ) - (k : ℝ) by push_cast; ring,
        ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        show α + (n : ℝ) - (k : ℝ) + 1 = α + 1 + (n : ℝ) - (k : ℝ) by ring, pow_succ]
      push_cast
      have hch : (((n + 1).choose (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := choose_succ_mul_succ_eq
      push_cast at hch
      calc _ = (-1 : ℝ) ^ k * (ascPochhammer ℝ (n - k)).eval (β + 1 + (k : ℝ)) *
            (ascPochhammer ℝ k).eval (α + 1 + (n : ℝ) - (k : ℝ)) *
            (ascPochhammer ℝ (n - k)).eval (-x) * (ascPochhammer ℝ k).eval (-y) *
            (α + (n : ℝ) - (k : ℝ)) * ((((n + 1).choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1)) := by
              ring
        _ = (-1 : ℝ) ^ k * (ascPochhammer ℝ (n - k)).eval (β + 1 + (k : ℝ)) *
            (ascPochhammer ℝ k).eval (α + 1 + (n : ℝ) - (k : ℝ)) *
            (ascPochhammer ℝ (n - k)).eval (-x) * (ascPochhammer ℝ k).eval (-y) *
            (α + (n : ℝ) - (k : ℝ)) * (((n : ℝ) + 1) * (n.choose k : ℝ)) := by
              rw [hch]
        _ = _ := by ring
    have hS2 : ∑ k ∈ range (n + 2),
        (-1 : ℝ) ^ k * ((n + 1).choose k : ℝ) *
          (ascPochhammer ℝ (n + 1 - k)).eval (β + (k : ℝ)) *
          (ascPochhammer ℝ k).eval (α + ((n + 1 : ℕ) : ℝ) - (k : ℝ)) *
          ((n + 1 - k : ℕ) : ℝ) * (ascPochhammer ℝ (n - k)).eval (-x) *
          (ascPochhammer ℝ k).eval (-y) =
        ∑ k ∈ range (n + 1), ((n + 1 : ℝ) * (β + (k : ℝ))) *
          ((-1 : ℝ) ^ k * (n.choose k : ℝ) *
            (ascPochhammer ℝ (n - k)).eval (β + 1 + (k : ℝ)) *
            (ascPochhammer ℝ k).eval (α + 1 + (n : ℝ) - (k : ℝ)) *
            (ascPochhammer ℝ (n - k)).eval (-x) * (ascPochhammer ℝ k).eval (-y)) := by
      rw [sum_range_succ]; simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      refine sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [show n + 1 - k = (n - k) + 1 by omega, ascPochhammer_succ_left, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, show β + (k : ℝ) + 1 = β + 1 + (k : ℝ) by ring,
        show α + ((n + 1 : ℕ) : ℝ) - (k : ℝ) = α + 1 + (n : ℝ) - (k : ℝ) by push_cast; ring]
      have hch := choose_mul_sub_eq_succ_mul hkn
      rw [show n + 1 - k = n - k + 1 by omega] at hch
      calc _ = (-1 : ℝ) ^ k * (ascPochhammer ℝ (n - k)).eval (β + 1 + (k : ℝ)) *
            (ascPochhammer ℝ k).eval (α + 1 + (n : ℝ) - (k : ℝ)) *
            (ascPochhammer ℝ (n - k)).eval (-x) * (ascPochhammer ℝ k).eval (-y) *
            (β + (k : ℝ)) * (((n + 1).choose k : ℝ) * ((n - k + 1 : ℕ) : ℝ)) := by ring
        _ = (-1 : ℝ) ^ k * (ascPochhammer ℝ (n - k)).eval (β + 1 + (k : ℝ)) *
            (ascPochhammer ℝ k).eval (α + 1 + (n : ℝ) - (k : ℝ)) *
            (ascPochhammer ℝ (n - k)).eval (-x) * (ascPochhammer ℝ k).eval (-y) *
            (β + (k : ℝ)) * (((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ)) := by rw [hch]
        _ = _ := by push_cast; ring
    rw [hS1, hS2, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_; push_cast; ring

/-- Pointwise forward shift relation for `hahnTypeTwoBivPoly`. -/
theorem eval_hahnTypeTwoBivPoly_forward_shift (α β x y : ℝ) (m : ℕ) :
    eval ![x, y + 1] (hahnTypeTwoBivPoly α β m) - eval ![x + 1, y] (hahnTypeTwoBivPoly α β m) =
      (m : ℝ) * ((m : ℝ) + α + β - 1) *
        eval ![x, y] (hahnTypeTwoBivPoly (α + 1) (β + 1) (m - 1)) := by
  have h := congrArg (eval ![x, y]) (hahnTypeTwoBivPoly_forward_shift α β m)
  simpa [eval_bivShift] using h

/-- Backward shift relation for `hahnTypeTwoBivPoly`. -/
theorem hahnTypeTwoBivPoly_backward_shift (α β : ℝ) (m : ℕ) :
    X 1 * (X 0 + C α) * bivShift 0 (-1) (hahnTypeTwoBivPoly (α + 1) (β + 1) m) -
      X 0 * (X 1 + C β) * bivShift (-1) 0 (hahnTypeTwoBivPoly (α + 1) (β + 1) m) =
        hahnTypeTwoBivPoly α β (m + 1) := by
  apply MvPolynomial.funext; intro v; rw [vec2_eq v]
  set x := v 0; set y := v 1
  simp only [map_sub, map_mul, map_add, eval_X, eval_C, Matrix.cons_val_zero,
    Matrix.cons_val_one, eval_bivShift, add_zero, eval_hahnTypeTwoBivPoly, mul_sum,
    ← sum_sub_distrib]
  let f : ℕ → ℝ := fun k ↦
    (-1 : ℝ) ^ k * (ascPochhammer ℝ (m + 1 - k)).eval (β + (k : ℝ)) *
      (ascPochhammer ℝ k).eval (α + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) *
      (ascPochhammer ℝ (m + 1 - k)).eval (-x) * (ascPochhammer ℝ k).eval (-y)
  have hstep : ∀ k ∈ range (m + 1),
      y * (x + α) *
          ((-1 : ℝ) ^ k * (m.choose k : ℝ) * (ascPochhammer ℝ (m - k)).eval (β + 1 + (k : ℝ)) *
            (ascPochhammer ℝ k).eval (α + 1 + (m : ℝ) - (k : ℝ)) *
            (ascPochhammer ℝ (m - k)).eval (-x) * (ascPochhammer ℝ k).eval (-(y + -1))) -
        x * (y + β) *
          ((-1 : ℝ) ^ k * (m.choose k : ℝ) * (ascPochhammer ℝ (m - k)).eval (β + 1 + (k : ℝ)) *
            (ascPochhammer ℝ k).eval (α + 1 + (m : ℝ) - (k : ℝ)) *
            (ascPochhammer ℝ (m - k)).eval (-(x + -1)) * (ascPochhammer ℝ k).eval (-y)) =
      (m.choose k : ℝ) * f k + (m.choose k : ℝ) * f (k + 1) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hxm : m + 1 - k = (m - k) + 1 := by omega
    have hy1 : y * (ascPochhammer ℝ k).eval (-(y + -1)) =
        -((ascPochhammer ℝ (k + 1)).eval (-y)) := by
      rw [show -(y + -1) = -y + 1 by ring]; exact ascPochhammer_eval_mul_shift k y
    have hx1 : x * (ascPochhammer ℝ (m - k)).eval (-(x + -1)) =
        -((ascPochhammer ℝ (m + 1 - k)).eval (-x)) := by
      rw [hxm, show -(x + -1) = -x + 1 by ring]; exact ascPochhammer_eval_mul_shift (m - k) x
    have hxr : (ascPochhammer ℝ (m + 1 - k)).eval (-x) =
        (ascPochhammer ℝ (m - k)).eval (-x) * (-x + ((m - k : ℕ) : ℝ)) := by
      rw [hxm, ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_natCast]
    have hyr : (ascPochhammer ℝ (k + 1)).eval (-y) =
        (ascPochhammer ℝ k).eval (-y) * (-y + (k : ℝ)) := by
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast]
    have hbr : (ascPochhammer ℝ (m + 1 - k)).eval (β + (k : ℝ)) =
        (β + (k : ℝ)) * (ascPochhammer ℝ (m - k)).eval (β + 1 + (k : ℝ)) := by
      rw [hxm, ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        show β + (k : ℝ) + 1 = β + 1 + (k : ℝ) by ring]
    have har : (ascPochhammer ℝ (k + 1)).eval (α + ((m + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) =
        (α + (m : ℝ) - (k : ℝ)) *
          (ascPochhammer ℝ k).eval (α + 1 + (m : ℝ) - (k : ℝ)) := by
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        show α + ((m + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = α + (m : ℝ) - (k : ℝ) by push_cast; ring,
        show α + (m : ℝ) - (k : ℝ) + 1 = α + 1 + (m : ℝ) - (k : ℝ) by ring]
    have hvar : -(x + α) * (ascPochhammer ℝ (m - k)).eval (-x) *
          (ascPochhammer ℝ (k + 1)).eval (-y) +
        (y + β) * (ascPochhammer ℝ (m + 1 - k)).eval (-x) * (ascPochhammer ℝ k).eval (-y) =
        (β + (k : ℝ)) * (ascPochhammer ℝ (m + 1 - k)).eval (-x) * (ascPochhammer ℝ k).eval (-y) -
          (α + (m : ℝ) - (k : ℝ)) * (ascPochhammer ℝ (m - k)).eval (-x) *
            (ascPochhammer ℝ (k + 1)).eval (-y) := by
      rw [hxr, hyr, Nat.cast_sub hkm]; ring
    dsimp only [f]
    rw [show m + 1 - (k + 1) = m - k by omega,
      show α + ((m + 1 : ℕ) : ℝ) - (k : ℝ) = α + 1 + (m : ℝ) - (k : ℝ) by push_cast; ring,
      show β + ((k + 1 : ℕ) : ℝ) = β + 1 + (k : ℝ) by push_cast; ring, hbr, har, pow_succ]
    calc _ = (-1 : ℝ) ^ k * (m.choose k : ℝ) * (ascPochhammer ℝ (m - k)).eval (β + 1 + (k : ℝ)) *
            (ascPochhammer ℝ k).eval (α + 1 + (m : ℝ) - (k : ℝ)) *
            ((x + α) * (ascPochhammer ℝ (m - k)).eval (-x) *
                (y * (ascPochhammer ℝ k).eval (-(y + -1))) -
              (y + β) * (x * (ascPochhammer ℝ (m - k)).eval (-(x + -1))) *
                (ascPochhammer ℝ k).eval (-y)) := by ring
      _ = (-1 : ℝ) ^ k * (m.choose k : ℝ) * (ascPochhammer ℝ (m - k)).eval (β + 1 + (k : ℝ)) *
            (ascPochhammer ℝ k).eval (α + 1 + (m : ℝ) - (k : ℝ)) *
            ((β + (k : ℝ)) * (ascPochhammer ℝ (m + 1 - k)).eval (-x) *
                (ascPochhammer ℝ k).eval (-y) -
              (α + (m : ℝ) - (k : ℝ)) * (ascPochhammer ℝ (m - k)).eval (-x) *
                (ascPochhammer ℝ (k + 1)).eval (-y)) := by rw [hy1, hx1, ← hvar]; ring
      _ = _ := by ring
  rw [sum_congr rfl hstep, sum_add_distrib, sum_pascal_combine]
  refine sum_congr rfl fun k _ ↦ ?_; dsimp only [f]; ring

/-- Pointwise backward shift relation for `hahnTypeTwoBivPoly`. -/
theorem eval_hahnTypeTwoBivPoly_backward_shift (α β x y : ℝ) (m : ℕ) :
    y * (x + α) * eval ![x, y - 1] (hahnTypeTwoBivPoly (α + 1) (β + 1) m) -
      x * (y + β) * eval ![x - 1, y] (hahnTypeTwoBivPoly (α + 1) (β + 1) m) =
        eval ![x, y] (hahnTypeTwoBivPoly α β (m + 1)) := by
  have h := congrArg (eval ![x, y]) (hahnTypeTwoBivPoly_backward_shift α β m)
  simpa [eval_bivShift, sub_eq_add_neg] using h

/-- Eigenrelation `\widetilde{\mathcal H}_{\mathrm{red}} P_m = m(m + α + β - 1) P_m` for
`hahnTypeTwoBivPoly`. -/
theorem hahnReducedBivDiffOp_hahnTypeTwoBivPoly (α β : ℝ) (m : ℕ) :
    hahnReducedBivDiffOp α β (hahnTypeTwoBivPoly α β m) =
      ((m : ℝ) * ((m : ℝ) + α + β - 1)) • hahnTypeTwoBivPoly α β m := by
  cases m with
  | zero => rw [hahnTypeTwoBivPoly_zero, hahnReducedBivDiffOp_eq_factored]; simp
  | succ n =>
    rw [hahnReducedBivDiffOp_eq_factored, hahnTypeTwoBivPoly_forward_shift, Nat.add_sub_cancel]
    simp only [map_mul, bivShift_C]
    have hlhs :
        X 1 * (X 0 + C α) * (C ((n + 1 : ℕ) : ℝ) * C (((n + 1 : ℕ) : ℝ) + α + β - 1) *
            bivShift 0 (-1) (hahnTypeTwoBivPoly (α + 1) (β + 1) n)) -
          X 0 * (X 1 + C β) * (C ((n + 1 : ℕ) : ℝ) * C (((n + 1 : ℕ) : ℝ) + α + β - 1) *
            bivShift (-1) 0 (hahnTypeTwoBivPoly (α + 1) (β + 1) n)) =
          C (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + α + β - 1)) *
            (X 1 * (X 0 + C α) * bivShift 0 (-1) (hahnTypeTwoBivPoly (α + 1) (β + 1) n) -
              X 0 * (X 1 + C β) * bivShift (-1) 0 (hahnTypeTwoBivPoly (α + 1) (β + 1) n)) := by
      rw [map_mul]; ring
    rw [hlhs, hahnTypeTwoBivPoly_backward_shift, Algebra.smul_def, algebraMap_eq]

/-- The bivariate forward recursion difference operator
`\mathcal{F}^{(i)} = (X₀ + α) τ_{1,0} + (X₁ + β) τ_{0,1}`. -/
noncomputable def bivForwardOp (α β : ℝ) :
    MvPolynomial (Fin 2) ℝ →ₗ[ℝ] MvPolynomial (Fin 2) ℝ where
  toFun p := (X 0 + C α) * bivShift 1 0 p + (X 1 + C β) * bivShift 0 1 p
  map_add' p q := by simp only [map_add]; ring
  map_smul' r p := by
    simp only [Algebra.smul_def, map_mul, AlgEquiv.commutes, RingHom.id_apply]; ring

/-- Definitional expansion of `bivForwardOp`. -/
theorem bivForwardOp_def (α β : ℝ) :
    bivForwardOp α β =
      { toFun := fun p ↦ (X 0 + C α) * bivShift 1 0 p + (X 1 + C β) * bivShift 0 1 p
        map_add' := fun p q ↦ by simp only [map_add]; ring
        map_smul' := fun r p ↦ by
          simp only [Algebra.smul_def, map_mul, AlgEquiv.commutes, RingHom.id_apply]; ring } := rfl

/-- Pointwise formula for `bivForwardOp`. -/
theorem bivForwardOp_apply (α β : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    bivForwardOp α β p = (X 0 + C α) * bivShift 1 0 p + (X 1 + C β) * bivShift 0 1 p := rfl

/-- The bivariate backward recursion difference operator
`\mathcal{G}^{(i)} = X₀ τ_{-1,0} + X₁ τ_{0,-1}`. -/
noncomputable def bivBackwardOp :
    MvPolynomial (Fin 2) ℝ →ₗ[ℝ] MvPolynomial (Fin 2) ℝ where
  toFun p := X 0 * bivShift (-1) 0 p + X 1 * bivShift 0 (-1) p
  map_add' p q := by simp only [map_add]; ring
  map_smul' r p := by
    simp only [Algebra.smul_def, map_mul, AlgEquiv.commutes, RingHom.id_apply]; ring

/-- Definitional expansion of `bivBackwardOp`. -/
theorem bivBackwardOp_def :
    bivBackwardOp =
      { toFun := fun p ↦ X 0 * bivShift (-1) 0 p + X 1 * bivShift 0 (-1) p
        map_add' := fun p q ↦ by simp only [map_add]; ring
        map_smul' := fun r p ↦ by
          simp only [Algebra.smul_def, map_mul, AlgEquiv.commutes, RingHom.id_apply]; ring } := rfl

/-- Pointwise formula for `bivBackwardOp`. -/
theorem bivBackwardOp_apply (p : MvPolynomial (Fin 2) ℝ) :
    bivBackwardOp p = X 0 * bivShift (-1) 0 p + X 1 * bivShift 0 (-1) p := rfl

private lemma bivShift_linear_sum_sub (m : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    bivShift 1 0 ((X 0 + X 1 - C (m : ℝ)) * p) =
        (X 0 + X 1 + 1 - C (m : ℝ)) * bivShift 1 0 p ∧
      bivShift 0 1 ((X 0 + X 1 - C (m : ℝ)) * p) =
        (X 0 + X 1 + 1 - C (m : ℝ)) * bivShift 0 1 p := by
  simp only [map_mul, map_sub, map_add, bivShift_X_zero, bivShift_X_one, bivShift_C]
  rw [C.map_one, C.map_zero]
  exact ⟨by ring, by ring⟩

/-- Backward recursion relation for `hahnTypeTwoBivPoly`. -/
theorem hahnTypeTwoBivPoly_backward_recursion (α β : ℝ) (m : ℕ) :
    bivBackwardOp (hahnTypeTwoBivPoly α β m) =
      (X 0 + X 1 - C (m : ℝ)) * hahnTypeTwoBivPoly α β m := by
  apply MvPolynomial.funext; intro v; rw [vec2_eq v]
  set x := v 0; set y := v 1
  rw [bivBackwardOp_apply]
  simp only [map_add, map_mul, map_sub, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
    eval_bivShift, add_zero, eval_hahnTypeTwoBivPoly, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hx := ascPochhammer_eval_neg_mul_succ (m - k) x
  have hy := ascPochhammer_eval_neg_mul_succ k y
  rw [show -(x + -1) = -x + 1 by ring, show -(y + -1) = -y + 1 by ring]
  set c := (-1 : ℝ) ^ k * (m.choose k : ℝ) * (ascPochhammer ℝ (m - k)).eval (β + (k : ℝ)) *
    (ascPochhammer ℝ k).eval (α + (m : ℝ) - (k : ℝ))
  calc x * (c * (ascPochhammer ℝ (m - k)).eval (-x + 1) * (ascPochhammer ℝ k).eval (-y)) +
        y * (c * (ascPochhammer ℝ (m - k)).eval (-x) * (ascPochhammer ℝ k).eval (-y + 1))
      = c * ((x * (ascPochhammer ℝ (m - k)).eval (-x + 1)) * (ascPochhammer ℝ k).eval (-y) +
          (ascPochhammer ℝ (m - k)).eval (-x) * (y * (ascPochhammer ℝ k).eval (-y + 1))) := by ring
    _ = c * (((x - ((m - k : ℕ) : ℝ)) + (y - (k : ℝ))) *
          (ascPochhammer ℝ (m - k)).eval (-x) * (ascPochhammer ℝ k).eval (-y)) := by
        rw [hx, hy]; ring
    _ = _ := by rw [Nat.cast_sub hkm]; ring

/-- Pointwise backward recursion relation for `hahnTypeTwoBivPoly`. -/
theorem eval_hahnTypeTwoBivPoly_backward_recursion (α β x y : ℝ) (m : ℕ) :
    x * eval ![x - 1, y] (hahnTypeTwoBivPoly α β m) +
      y * eval ![x, y - 1] (hahnTypeTwoBivPoly α β m) =
        (x + y - (m : ℝ)) * eval ![x, y] (hahnTypeTwoBivPoly α β m) := by
  have h := congrArg (eval ![x, y]) (hahnTypeTwoBivPoly_backward_recursion α β m)
  simpa [bivBackwardOp_apply, eval_bivShift, sub_eq_add_neg] using h

/-- Operator identity `\widetilde{\mathcal H}_{\mathrm{red}} + \mathcal{F}\mathcal{G} =
(X₀ + X₁ + 1)(X₀ + X₁ + α + β)`. -/
theorem hahnReducedBivDiffOp_add_bivForwardOp_comp_bivBackwardOp (α β : ℝ)
    (p : MvPolynomial (Fin 2) ℝ) :
    hahnReducedBivDiffOp α β p + bivForwardOp α β (bivBackwardOp p) =
      (X 0 + X 1 + 1) * (X 0 + X 1 + C (α + β)) * p := by
  apply MvPolynomial.funext; intro v; rw [vec2_eq v]
  rw [hahnReducedBivDiffOp_apply, bivForwardOp_apply]
  simp only [map_add, map_mul, map_sub, bivBackwardOp_apply, eval_X, eval_C, map_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, eval_bivShift, add_zero]
  norm_num; ring

/-- Forward recursion relation for `hahnTypeTwoBivPoly`. -/
theorem hahnTypeTwoBivPoly_forward_recursion (α β : ℝ) (m : ℕ) :
    bivForwardOp α β (hahnTypeTwoBivPoly α β m) =
      (X 0 + X 1 + C (α + β + (m : ℝ))) * hahnTypeTwoBivPoly α β m := by
  let L : MvPolynomial (Fin 2) ℝ := X 0 + X 1 + 1 - C (m : ℝ)
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have he := congrArg (eval ![(m : ℝ), 0]) h0; simp [L] at he
  have hfg1 : bivForwardOp α β (bivBackwardOp (hahnTypeTwoBivPoly α β m)) =
      L * ((X 0 + X 1 + C (α + β + (m : ℝ))) * hahnTypeTwoBivPoly α β m) := by
    have hop := hahnReducedBivDiffOp_add_bivForwardOp_comp_bivBackwardOp α β
      (hahnTypeTwoBivPoly α β m)
    rw [hahnReducedBivDiffOp_hahnTypeTwoBivPoly, Algebra.smul_def, algebraMap_eq] at hop
    have hsub : bivForwardOp α β (bivBackwardOp (hahnTypeTwoBivPoly α β m)) =
        ((X 0 + X 1 + 1) * (X 0 + X 1 + C (α + β)) -
          C ((m : ℝ) * ((m : ℝ) + α + β - 1))) * hahnTypeTwoBivPoly α β m := by
      linear_combination hop
    rw [hsub, show (X 0 + X 1 + 1) * (X 0 + X 1 + C (α + β)) -
        C ((m : ℝ) * ((m : ℝ) + α + β - 1)) = L * (X 0 + X 1 + C (α + β + (m : ℝ))) by
      simp only [L, map_mul, map_add, map_sub, map_one]; ring, mul_assoc]
  have hfg2 : bivForwardOp α β (bivBackwardOp (hahnTypeTwoBivPoly α β m)) =
      L * bivForwardOp α β (hahnTypeTwoBivPoly α β m) := by
    rw [hahnTypeTwoBivPoly_backward_recursion, bivForwardOp_apply]
    obtain ⟨hs1, hs2⟩ := bivShift_linear_sum_sub m (hahnTypeTwoBivPoly α β m)
    rw [hs1, hs2, bivForwardOp_apply]; ring
  exact mul_left_cancel₀ hL_ne (hfg2.symm.trans hfg1)

/-- Pointwise forward recursion relation for `hahnTypeTwoBivPoly`. -/
theorem eval_hahnTypeTwoBivPoly_forward_recursion (α β x y : ℝ) (m : ℕ) :
    (x + α) * eval ![x + 1, y] (hahnTypeTwoBivPoly α β m) +
      (y + β) * eval ![x, y + 1] (hahnTypeTwoBivPoly α β m) =
        (x + y + α + β + (m : ℝ)) * eval ![x, y] (hahnTypeTwoBivPoly α β m) := by
  have h := congrArg (eval ![x, y]) (hahnTypeTwoBivPoly_forward_recursion α β m)
  simpa [bivForwardOp_apply, eval_bivShift, add_assoc] using h

end Papers.arxiv_2305_09170
