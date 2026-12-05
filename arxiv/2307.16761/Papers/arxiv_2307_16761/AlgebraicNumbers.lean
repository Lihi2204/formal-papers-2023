module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali K. Uncu, James H. Davenport, Matthew
   England, "SMT-Solving Induction Proofs of Inequalities", arXiv:2307.16761,
   https://arxiv.org/abs/2307.16761. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Option.Defs
public import Papers.arxiv_2307_16761.QFNRA
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebraic Number Substitution and Linear-Degree Reduction

Formalizes the algebraic-number encoding `y² = 5 ∧ y > 0` for `√5` in Section 4.1 (`main.tex:304`)
and Section 6 (`main.tex:390`), together with the linear-degree reduction modulo `y² = 5` described
in Section 5.2 (`main.tex:350`) of Uncu, Davenport, and England,
*"SMT-Solving Induction Proofs of Inequalities"* (`arXiv:2307.16761`).

## Main definitions

* `Papers.arxiv_2307_16761.quadPoly`: the monic quadratic polynomial `Y² - a`.
* `Papers.arxiv_2307_16761.linearizeModSq`: remainder of a univariate polynomial modulo `Y² - a`.
* `Papers.arxiv_2307_16761.mvLinearizeVar`: reduction of a multivariate polynomial
  `p(x₁, ..., xₖ, y)` modulo `y² - a` to degree at most `1` in `y`.

## Main results

* `Papers.arxiv_2307_16761.sq_eq_and_pos_iff_eq_sqrt` and
  `Papers.arxiv_2307_16761.sqrt_five_iff`: `y² = a ∧ y > 0 ↔ y = √a` for `a > 0`
  (`main.tex:304`).
* `Papers.arxiv_2307_16761.exists_with_sqrt_iff_exists_poly`: equisatisfiability of replacing
  `√a` by a fresh real variable `y` constrained by `y² = a ∧ y > 0` (`main.tex:304, 390`).
* `Papers.arxiv_2307_16761.mvLinearizeVar_degreeOf_le_one`: the reduced multivariate polynomial
  has degree at most `1` in the algebraic-number variable `y` (`main.tex:350`).
* `Papers.arxiv_2307_16761.eval₂_mvLinearizeVar`: evaluation agrees identically with the
  original polynomial whenever `y² = a` (`main.tex:350`).
* `Papers.arxiv_2307_16761.qfnra_sqrt_linearization_equisatisfiable`: full equisatisfiability
  of a `QF_NRA` system with `√a`, its polynomial encoding with `y² = a ∧ y > 0`, and its
  `y`-linearized form (`main.tex:304, 350`).
-/

public section

namespace Papers.arxiv_2307_16761

open MvPolynomial

/-! ### Square-Root Encoding (`main.tex:304, 390`) -/

/-- For `a > 0`, a real number `y` satisfies `y² = a ∧ y > 0` iff `y = √a`. -/
theorem sq_eq_and_pos_iff_eq_sqrt {a y : ℝ} (ha : 0 < a) :
    (y ^ 2 = a ∧ 0 < y) ↔ y = Real.sqrt a := by
  constructor
  · rintro ⟨hsq, hy⟩
    exact ((Real.sqrt_eq_iff_eq_sq ha.le hy.le).mpr hsq.symm).symm
  · rintro rfl
    exact ⟨Real.sq_sqrt ha.le, Real.sqrt_pos.mpr ha⟩

/-- The `SignPattern` encoding (`main.tex:304, 390`): `y² = 5 ∧ y > 0 ↔ y = √5`. -/
theorem sqrt_five_iff (y : ℝ) :
    (y ^ 2 = 5 ∧ 0 < y) ↔ y = Real.sqrt 5 :=
  sq_eq_and_pos_iff_eq_sqrt (by norm_num)

/-- **Equisatisfiability of algebraic-number substitution (`main.tex:304, 390`)**:
for any `a > 0`, satisfiability of `P(x, √a)` is equivalent to satisfiability of
`y² = a ∧ y > 0 ∧ P(x, y)` with fresh variable `y`. -/
theorem exists_with_sqrt_iff_exists_poly {α : Type*} {a : ℝ} (ha : 0 < a)
    (P : α → ℝ → Prop) :
    (∃ x : α, P x (Real.sqrt a)) ↔ (∃ x : α, ∃ y : ℝ, y ^ 2 = a ∧ 0 < y ∧ P x y) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, Real.sqrt a, Real.sq_sqrt ha.le, Real.sqrt_pos.mpr ha, hx⟩
  · rintro ⟨x, y, hsq, hy, hP⟩
    have hy_eq : y = Real.sqrt a := (sq_eq_and_pos_iff_eq_sqrt ha).mp ⟨hsq, hy⟩
    rw [hy_eq] at hP
    exact ⟨x, hP⟩

/-! ### Univariate Reduction Modulo `Y² - a` -/

/-- The monic quadratic polynomial `Y² - a ∈ R[Y]`. -/
noncomputable def quadPoly {R : Type*} [CommRing R] (a : R) : Polynomial R :=
  Polynomial.X ^ 2 - Polynomial.C a

/-- `Y² - a` is monic over any commutative ring `R`. -/
theorem quadPoly_monic {R : Type*} [CommRing R] (a : R) : (quadPoly a).Monic := by
  rw [quadPoly]
  by_cases hnt : Nontrivial R
  · have hlt : (Polynomial.C a).degree < (Polynomial.X ^ 2 : Polynomial R).degree := by
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    exact (Polynomial.monic_X_pow 2).sub_of_left hlt
  · have hsub : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
    exact Subsingleton.elim _ _

/-- Over any nontrivial commutative ring, `deg(Y² - a) = 2`. -/
theorem quadPoly_degree {R : Type*} [CommRing R] [Nontrivial R] (a : R) :
    (quadPoly a).degree = 2 := by
  rw [quadPoly]
  have hlt : (Polynomial.C a).degree < (Polynomial.X ^ 2 : Polynomial R).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
  rfl

/-- Remainder of a univariate polynomial `p ∈ R[Y]` modulo `Y² - a`. -/
noncomputable def linearizeModSq {R : Type*} [CommRing R] (a : R) (p : Polynomial R) :
    Polynomial R :=
  p %ₘ quadPoly a

/-- Reducing modulo `Y² - a` produces a polynomial of degree at most `1` (`main.tex:350`). -/
theorem linearizeModSq_degree_le_one {R : Type*} [CommRing R] [Nontrivial R]
    (a : R) (p : Polynomial R) :
    (linearizeModSq a p).degree ≤ 1 := by
  have hlt : (linearizeModSq a p).degree < 2 := by
    rw [linearizeModSq, ← quadPoly_degree a]
    exact Polynomial.degree_modByMonic_lt p (quadPoly_monic a)
  cases hd : (linearizeModSq a p).degree with
  | bot => exact bot_le
  | coe n =>
    rw [hd] at hlt
    have hn : n < 2 := WithBot.coe_lt_coe.mp hlt
    have hle : n ≤ 1 := Nat.lt_succ_iff.mp hn
    exact WithBot.coe_le_coe.mpr hle

/-- Explicit linear form `A + B * Y` of `linearizeModSq a p`. -/
theorem linearizeModSq_eq_linear {R : Type*} [CommRing R] [Nontrivial R]
    (a : R) (p : Polynomial R) :
    linearizeModSq a p =
      Polynomial.C ((linearizeModSq a p).coeff 0) +
        Polynomial.C ((linearizeModSq a p).coeff 1) * Polynomial.X := by
  have hdeg := linearizeModSq_degree_le_one a p
  have h := Polynomial.eq_X_add_C_of_degree_le_one hdeg
  rw [add_comm] at h
  exact h

/-- Evaluation of `linearizeModSq a p` agrees with `p` at every `y` satisfying `y² = f a`. -/
theorem eval₂_linearizeModSq {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {a : R} {y : S} (hy : y ^ 2 = f a) (p : Polynomial R) :
    Polynomial.eval₂ f y (linearizeModSq a p) = Polynomial.eval₂ f y p := by
  have hdiv := Polynomial.modByMonic_add_div p (quadPoly a)
  have heval := congr_arg (Polynomial.eval₂ f y) hdiv
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul] at heval
  have hq : Polynomial.eval₂ f y (quadPoly a) = 0 := by
    simp [quadPoly, hy]
  rw [hq, zero_mul, add_zero] at heval
  exact heval

/-! ### Multivariate Linearization Modulo `y² = a` (`main.tex:350`) -/

/-- Reduce a multivariate polynomial `p ∈ R[x₁, ..., xₖ, y]` (with `none` representing `y` and
`some i` representing `xᵢ`) modulo `y² - a` so that `y` appears only to degree `≤ 1`
(`main.tex:350`). -/
noncomputable def mvLinearizeVar {k : ℕ} {R : Type*} [CommRing R]
    (a : R) (p : MvPolynomial (Option (Fin k)) R) : MvPolynomial (Option (Fin k)) R :=
  (MvPolynomial.optionEquivLeft R (Fin k)).symm
    (linearizeModSq (MvPolynomial.C a) (MvPolynomial.optionEquivLeft R (Fin k) p))

private theorem optionEquivLeft_rename_some {k : ℕ} {R : Type*} [CommRing R]
    (q : MvPolynomial (Fin k) R) :
    MvPolynomial.optionEquivLeft R (Fin k) (MvPolynomial.rename some q) = Polynomial.C q := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    simp [MvPolynomial.optionEquivLeft_C]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp [map_mul, MvPolynomial.rename_X, hp, MvPolynomial.optionEquivLeft_X_some]

private theorem optionEquivLeft_symm_C {k : ℕ} {R : Type*} [CommRing R]
    (q : MvPolynomial (Fin k) R) :
    (MvPolynomial.optionEquivLeft R (Fin k)).symm (Polynomial.C q) =
      MvPolynomial.rename some q := by
  apply (MvPolynomial.optionEquivLeft R (Fin k)).injective
  simp [optionEquivLeft_rename_some]

private theorem degreeOf_none_rename_some {k : ℕ} {R : Type*} [CommRing R]
    (q : MvPolynomial (Fin k) R) :
    (MvPolynomial.rename some q).degreeOf (none : Option (Fin k)) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    simp [MvPolynomial.degreeOf_C]
  | add p q hp hq =>
    rw [map_add]
    have hle := MvPolynomial.degreeOf_add_le (none : Option (Fin k))
      (MvPolynomial.rename some p) (MvPolynomial.rename some q)
    omega
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.rename_X,
      MvPolynomial.degreeOf_mul_X_of_ne (MvPolynomial.rename some p) (by simp), hp]

/-- **Linear-degree bound (`main.tex:350`)**: `mvLinearizeVar a p` has degree at most `1` in the
algebraic-number variable `y` (`none`). -/
theorem mvLinearizeVar_degreeOf_le_one {k : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (a : R) (p : MvPolynomial (Option (Fin k)) R) :
    (mvLinearizeVar a p).degreeOf (none : Option (Fin k)) ≤ 1 := by
  let r := linearizeModSq (MvPolynomial.C a) (MvPolynomial.optionEquivLeft R (Fin k) p)
  have hlin : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X :=
    linearizeModSq_eq_linear (MvPolynomial.C a) (MvPolynomial.optionEquivLeft R (Fin k) p)
  have hmv : mvLinearizeVar a p =
      MvPolynomial.rename some (r.coeff 0) +
        MvPolynomial.rename some (r.coeff 1) * MvPolynomial.X none := by
    rw [mvLinearizeVar]
    change (MvPolynomial.optionEquivLeft R (Fin k)).symm r = _
    conv_lhs => rw [hlin]
    rw [map_add, map_mul, optionEquivLeft_symm_C, optionEquivLeft_symm_C,
      MvPolynomial.optionEquivLeft_symm_X]
  rw [hmv]
  have h0 : (MvPolynomial.rename some (r.coeff 0)).degreeOf (none : Option (Fin k)) = 0 :=
    degreeOf_none_rename_some (r.coeff 0)
  have h1 : (MvPolynomial.rename some (r.coeff 1) * MvPolynomial.X none).degreeOf
      (none : Option (Fin k)) ≤ 1 := by
    calc (MvPolynomial.rename some (r.coeff 1) * MvPolynomial.X none).degreeOf none
        ≤ (MvPolynomial.rename some (r.coeff 1)).degreeOf none + 1 :=
          MvPolynomial.degreeOf_mul_X_self none _
      _ = 1 := by rw [degreeOf_none_rename_some]
  calc (MvPolynomial.rename some (r.coeff 0) +
          MvPolynomial.rename some (r.coeff 1) * MvPolynomial.X none).degreeOf none
      ≤ max ((MvPolynomial.rename some (r.coeff 0)).degreeOf none)
          ((MvPolynomial.rename some (r.coeff 1) * MvPolynomial.X none).degreeOf none) :=
        MvPolynomial.degreeOf_add_le none _ _
    _ ≤ 1 := by omega

private theorem eval₂_eq_eval₂_optionEquivLeft {k : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : Fin k → S) (y : S) (q : MvPolynomial (Option (Fin k)) R) :
    MvPolynomial.eval₂ φ (Option.elim' y x) q =
      Polynomial.eval₂ (MvPolynomial.eval₂Hom φ x) y
        (MvPolynomial.optionEquivLeft R (Fin k) q) := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    simp [MvPolynomial.optionEquivLeft_C]
  | add p q hp hq =>
    simp [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    cases i with
    | none =>
      simp [map_mul, Polynomial.eval₂_mul, MvPolynomial.optionEquivLeft_X_none, hp]
    | some j =>
      simp [map_mul, Polynomial.eval₂_mul, MvPolynomial.optionEquivLeft_X_some, hp]

/-- **Evaluation invariance under `y`-linearization (`main.tex:350`)**: whenever `y² = φ a`,
evaluating `mvLinearizeVar a p` at `(x, y)` gives the exact same value as `p(x, y)`. -/
theorem eval₂_mvLinearizeVar {k : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : Fin k → S) {a : R} {y : S} (hy : y ^ 2 = φ a)
    (p : MvPolynomial (Option (Fin k)) R) :
    MvPolynomial.eval₂ φ (Option.elim' y x) (mvLinearizeVar a p) =
      MvPolynomial.eval₂ φ (Option.elim' y x) p := by
  rw [eval₂_eq_eval₂_optionEquivLeft, mvLinearizeVar, AlgEquiv.apply_symm_apply,
    eval₂_eq_eval₂_optionEquivLeft]
  have hya : y ^ 2 = MvPolynomial.eval₂Hom φ x (MvPolynomial.C a) := by
    simpa using hy
  exact eval₂_linearizeModSq (MvPolynomial.eval₂Hom φ x) hya _

/-- **Equisatisfiability of algebraic-number encoding and `y`-linearization (`main.tex:304, 350`)**:
for any `a ∈ ℚ` with `0 < (a : ℝ)` (in particular `a = 5`) and any finite conjunctive system of
rational polynomial atoms `pᵢ(x₁, ..., xₖ, y) σᵢ 0`, the following are equivalent:
1. `∃ x ∈ ℝᵏ` satisfying all atoms with `y = √a`;
2. `∃ (x, y) ∈ ℝᵏ × ℝ` satisfying `y² = a ∧ y > 0` and all original atoms `pᵢ(x, y) σᵢ 0`;
3. `∃ (x, y) ∈ ℝᵏ × ℝ` satisfying `y² = a ∧ y > 0` and all `y`-linearized atoms
   `(mvLinearizeVar a (pᵢ))(x, y) σᵢ 0` (each of degree `≤ 1` in `y`). -/
theorem qfnra_sqrt_linearization_equisatisfiable {k n : ℕ} {a : ℚ} (ha : (0 : ℝ) < a)
    (p : Fin n → MvPolynomial (Option (Fin k)) ℚ) (σ : Fin n → ComparisonOp) :
    ((∃ x : Fin k → ℝ,
        ∀ i, (σ i).eval
          (MvPolynomial.eval₂ (Rat.castHom ℝ) (Option.elim' (Real.sqrt a) x) (p i)) 0) ↔
      (∃ (x : Fin k → ℝ) (y : ℝ), y ^ 2 = a ∧ 0 < y ∧
        ∀ i, (σ i).eval
          (MvPolynomial.eval₂ (Rat.castHom ℝ) (Option.elim' y x) (p i)) 0)) ∧
    ((∃ (x : Fin k → ℝ) (y : ℝ), y ^ 2 = a ∧ 0 < y ∧
        ∀ i, (σ i).eval
          (MvPolynomial.eval₂ (Rat.castHom ℝ) (Option.elim' y x) (p i)) 0) ↔
      (∃ (x : Fin k → ℝ) (y : ℝ), y ^ 2 = a ∧ 0 < y ∧
        ∀ i, (σ i).eval
          (MvPolynomial.eval₂ (Rat.castHom ℝ) (Option.elim' y x) (mvLinearizeVar a (p i))) 0)) := by
  constructor
  · exact exists_with_sqrt_iff_exists_poly ha fun x y ↦
      ∀ i, (σ i).eval (MvPolynomial.eval₂ (Rat.castHom ℝ) (Option.elim' y x) (p i)) 0
  · constructor
    · rintro ⟨x, y, hsq, hy, hall⟩
      refine ⟨x, y, hsq, hy, fun i ↦ ?_⟩
      have hsq' : y ^ 2 = Rat.castHom ℝ a := by simpa using hsq
      rw [eval₂_mvLinearizeVar (Rat.castHom ℝ) x hsq' (p i)]
      exact hall i
    · rintro ⟨x, y, hsq, hy, hall⟩
      refine ⟨x, y, hsq, hy, fun i ↦ ?_⟩
      have hsq' : y ^ 2 = Rat.castHom ℝ a := by simpa using hsq
      rw [← eval₂_mvLinearizeVar (Rat.castHom ℝ) x hsq' (p i)]
      exact hall i

/-- Non-degenerate witness (`main.tex:304, 350`): reducing the degree-5 polynomial
`p(x, y) = y⁵ - 2 x y³ + y² - 7` modulo `y² = 5` yields a `y`-linear polynomial
(`degreeOf none ≤ 1`) whose evaluation at `(x, √5)` agrees with `-2 + (25 - 10 x) √5`. -/
theorem witness_sqrt_five_degree_five_linearization :
    let p : MvPolynomial (Option (Fin 1)) ℚ :=
      X none ^ 5 - C 2 * X (some 0) * X none ^ 3 + X none ^ 2 - C 7
    (mvLinearizeVar (5 : ℚ) p).degreeOf none ≤ 1 ∧
      ∀ x : ℝ,
        MvPolynomial.eval₂ (Rat.castHom ℝ) (Option.elim' (Real.sqrt 5) ![x])
          (mvLinearizeVar (5 : ℚ) p) = -2 + (25 - 10 * x) * Real.sqrt 5 := by
  intro p
  refine ⟨mvLinearizeVar_degreeOf_le_one (5 : ℚ) p, fun x ↦ ?_⟩
  have hsq : (Real.sqrt 5) ^ 2 = Rat.castHom ℝ (5 : ℚ) := by
    simp
  rw [eval₂_mvLinearizeVar (Rat.castHom ℝ) ![x] hsq p]
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpow3 : (Real.sqrt 5) ^ 3 = 5 * Real.sqrt 5 := by
    calc (Real.sqrt 5) ^ 3 = (Real.sqrt 5) ^ 2 * Real.sqrt 5 := by ring
      _ = 5 * Real.sqrt 5 := by rw [hsq5]
  have hpow5 : (Real.sqrt 5) ^ 5 = 25 * Real.sqrt 5 := by
    calc (Real.sqrt 5) ^ 5 = ((Real.sqrt 5) ^ 2) ^ 2 * Real.sqrt 5 := by ring
      _ = 25 * Real.sqrt 5 := by rw [hsq5]; ring
  simp only [p, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C,
    Option.elim'_none, Option.elim'_some, Matrix.cons_val_zero]
  rw [hpow5, hpow3, hsq5]
  norm_num
  ring

end Papers.arxiv_2307_16761
