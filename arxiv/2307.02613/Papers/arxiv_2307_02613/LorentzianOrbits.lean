module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Correa, Andreas Fring, Octavio
   Quintana, "Infinite affine, hyperbolic and Lorentzian Weyl groups with their associated
   Calogero models", arXiv:2307.02613, https://arxiv.org/abs/2307.02613, DOI:
   https://doi.org/10.1088/1751-8121/ad1d8f. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02613.Defs
public import PaperLib.Algebra.LinearRecurrence.TwoSidedLucas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Lorentzian `(A₂)_{-2}` Kac–Moody Coxeter Orbits (§2.4)

This module formalizes Subsection 2.4 of Correa–Fring–Quintana (`arXiv:2307.02613`):

1. The integer unit `sigmaLUnit : (Matrix (Fin 5) (Fin 5) ℤ)ˣ` representing the Lorentzian
   Coxeter element `σ_L = σ_{-2} σ_{-1} σ_0 σ_1 σ_2` (Eq. (437)) on root coordinates, together
   with its two-sided action `a2ExtWeylRep_sigmaL_zpow` and 5th-order recurrence
   `M̃^{k+5} = M̃^{k+4} + 3 M̃^{k+3} + 3 M̃^{k+2} + M̃^{k+1} - M̃^k` (Eq. (490), `k : ℤ`).
2. Exact characteristic polynomial `sigmaLMat_charpoly` and factorization `sigmaLCharPoly_factor`
   of `X^5 - X^4 - 3 X^3 - 3 X^2 - X + 1` over `ℝ` as `(X + 1)(X^2 - 3X + 1)(X^2 + X + 1)`, plus
   verification of all five complex eigenvalues `λ₁ = -1`, `λ_{2/3} = φ^{±2} = (3 ± √5)/2`, and
   `λ_{4/5} = ω^{±1}` (Eq. (498)).
3. The closed-form root-orbit formula `sigmaL_zpow_eq_closed` for `σ_L^k(α)` for all `k : ℤ`
   expressed on two-sided Lucas sequences `LinearRecurrence.lucasVZ 1 (-1)` and trigonometric
   sequences `cos (2πk/3)`, `sin (2πk/3)` (repaired Eqs. (506–525)), the shift identities
   `c_ν^p(k) = c_ν^q(k - 1) = c_ν^l(k - 2)` (Eq. (527)), the Fibonacci identities for `c_0^μ(k)`
   (repaired Eqs. (514–516)), and `sigmaL_infinite_order`.
4. Seven Case-1 counterexamples for the sign/phase/omitted-alternation/swapped discrepancies in
   Eqs. (507), (510), (514), (515), (516), (518), and (524).

## Source correspondence

* `LorentzianWeyl.tex` §2.4 (Eqs. (437–529)).

## Formalization Notes

Seven discrepancies in printed Eqs. (506–525) (all Case-1 repairs proved below):
* Eq. (507) (`c_{-2}^n`): prints `+ 10 sin(2πk/3 - π/6)` instead of `- 10 sin(2πk/3 - π/6)`.
* Eq. (510) (`c_{-1}^m`): prints `- 10 sin(2πk/3 - π/6)` instead of `+ 10 sin(2πk/3 - π/6)`.
* Eq. (514) (`c_0^m`): prints `4(L_{2k} - 2) = F_k^2` instead of
  `4(L_{2k} - 2(-1)^k) = 20 F_k^2`.
* Eq. (515) (`c_0^n`): prints `4(L_{2k} - 3 L_{2k+1} + 1) = F_k F_{k-1}` instead of
  `4(L_{2k} - 3 L_{2k+1} + (-1)^k) = 20 F_k (F_k - 3 F_{k+1})`.
* Eq. (516) (`c_0^p`): prints `4(L_{2k-1} + 1) = F_k(F_k - 3 F_{k+1})` instead of
  `4(L_{2k-1} + (-1)^k) = 20 F_k F_{k-1}`.
* Eq. (518) (`c_1^m`): prints `+ (10/√3) cos(2πk/3 + π/6)` instead of
  `+ (10/√3) cos(2πk/3 - π/6)`.
* Eq. (524) (`c_2^n`): prints `+ (10/√3) cos(π/6 - 2πk/3)` instead of
  `+ (10/√3) cos(π/6 + 2πk/3)`.
-/

public section

namespace Papers.arxiv_2307_02613

open LinearMap LinearRecurrence Real
open scoped Matrix Polynomial

private lemma lor_vec5_ext {α : Type*} {a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : α}
    (h₀ : a₀ = b₀) (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) (h₄ : a₄ = b₄) :
    ![a₀, a₁, a₂, a₃, a₄] = ![b₀, b₁, b₂, b₃, b₄] := by
  ext i; fin_cases i <;> assumption

private lemma lor_fin5_fun_ext {α : Type*} {f g : Fin 5 → α}
    (h₀ : f 0 = g 0) (h₁ : f 1 = g 1) (h₂ : f 2 = g 2) (h₃ : f 3 = g 3) (h₄ : f 4 = g 4) :
    f = g := by
  ext i; fin_cases i <;> assumption

/-! ### Unit matrix, two-sided group action, and 5th-order recurrence -/

/-- Inverse of `sigmaLMat` over `ℤ`, formed by reversing the simple reflections. -/
def sigmaLMatInv : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.reflMatrix a2ExtCartanMatrix 4 *
    Matrix.reflMatrix a2ExtCartanMatrix 3 *
    Matrix.reflMatrix a2ExtCartanMatrix 2 *
    Matrix.reflMatrix a2ExtCartanMatrix 1 *
    Matrix.reflMatrix a2ExtCartanMatrix 0

theorem sigmaLMat_mul_inv : sigmaLMat * sigmaLMatInv = 1 := by
  rw [sigmaLMat_def, sigmaHMat_def, sigmaAMat_def, sigmaLMatInv]
  calc
    (Matrix.reflMatrix a2ExtCartanMatrix 0 * (Matrix.reflMatrix a2ExtCartanMatrix 1 *
        (Matrix.reflMatrix a2ExtCartanMatrix 2 * Matrix.reflMatrix a2ExtCartanMatrix 3 *
          Matrix.reflMatrix a2ExtCartanMatrix 4))) *
      (Matrix.reflMatrix a2ExtCartanMatrix 4 * Matrix.reflMatrix a2ExtCartanMatrix 3 *
        Matrix.reflMatrix a2ExtCartanMatrix 2 * Matrix.reflMatrix a2ExtCartanMatrix 1 *
        Matrix.reflMatrix a2ExtCartanMatrix 0)
      = Matrix.reflMatrix a2ExtCartanMatrix 0 * Matrix.reflMatrix a2ExtCartanMatrix 1 *
          Matrix.reflMatrix a2ExtCartanMatrix 2 * Matrix.reflMatrix a2ExtCartanMatrix 3 *
          (Matrix.reflMatrix a2ExtCartanMatrix 4 * Matrix.reflMatrix a2ExtCartanMatrix 4) *
          Matrix.reflMatrix a2ExtCartanMatrix 3 * Matrix.reflMatrix a2ExtCartanMatrix 2 *
          Matrix.reflMatrix a2ExtCartanMatrix 1 * Matrix.reflMatrix a2ExtCartanMatrix 0 := by
          simp only [mul_assoc]
    _ = Matrix.reflMatrix a2ExtCartanMatrix 0 * Matrix.reflMatrix a2ExtCartanMatrix 1 *
          Matrix.reflMatrix a2ExtCartanMatrix 2 *
          (Matrix.reflMatrix a2ExtCartanMatrix 3 * Matrix.reflMatrix a2ExtCartanMatrix 3) *
          Matrix.reflMatrix a2ExtCartanMatrix 2 * Matrix.reflMatrix a2ExtCartanMatrix 1 *
          Matrix.reflMatrix a2ExtCartanMatrix 0 := by
          rw [a2ExtReflMatrix_sq 4, mul_one]; simp only [mul_assoc]
    _ = Matrix.reflMatrix a2ExtCartanMatrix 0 * Matrix.reflMatrix a2ExtCartanMatrix 1 *
          (Matrix.reflMatrix a2ExtCartanMatrix 2 * Matrix.reflMatrix a2ExtCartanMatrix 2) *
          Matrix.reflMatrix a2ExtCartanMatrix 1 * Matrix.reflMatrix a2ExtCartanMatrix 0 := by
          rw [a2ExtReflMatrix_sq 3, mul_one]; simp only [mul_assoc]
    _ = Matrix.reflMatrix a2ExtCartanMatrix 0 *
          (Matrix.reflMatrix a2ExtCartanMatrix 1 * Matrix.reflMatrix a2ExtCartanMatrix 1) *
          Matrix.reflMatrix a2ExtCartanMatrix 0 := by
          rw [a2ExtReflMatrix_sq 2, mul_one]; simp only [mul_assoc]
    _ = 1 := by rw [a2ExtReflMatrix_sq 1, mul_one, a2ExtReflMatrix_sq 0]

theorem sigmaLMatInv_mul : sigmaLMatInv * sigmaLMat = 1 := by
  rw [sigmaLMat_def, sigmaHMat_def, sigmaAMat_def, sigmaLMatInv]
  calc
    (Matrix.reflMatrix a2ExtCartanMatrix 4 * Matrix.reflMatrix a2ExtCartanMatrix 3 *
        Matrix.reflMatrix a2ExtCartanMatrix 2 * Matrix.reflMatrix a2ExtCartanMatrix 1 *
        Matrix.reflMatrix a2ExtCartanMatrix 0) *
      (Matrix.reflMatrix a2ExtCartanMatrix 0 * (Matrix.reflMatrix a2ExtCartanMatrix 1 *
        (Matrix.reflMatrix a2ExtCartanMatrix 2 * Matrix.reflMatrix a2ExtCartanMatrix 3 *
          Matrix.reflMatrix a2ExtCartanMatrix 4)))
      = Matrix.reflMatrix a2ExtCartanMatrix 4 * Matrix.reflMatrix a2ExtCartanMatrix 3 *
          Matrix.reflMatrix a2ExtCartanMatrix 2 * Matrix.reflMatrix a2ExtCartanMatrix 1 *
          (Matrix.reflMatrix a2ExtCartanMatrix 0 * Matrix.reflMatrix a2ExtCartanMatrix 0) *
          Matrix.reflMatrix a2ExtCartanMatrix 1 * Matrix.reflMatrix a2ExtCartanMatrix 2 *
          Matrix.reflMatrix a2ExtCartanMatrix 3 * Matrix.reflMatrix a2ExtCartanMatrix 4 := by
          simp only [mul_assoc]
    _ = Matrix.reflMatrix a2ExtCartanMatrix 4 * Matrix.reflMatrix a2ExtCartanMatrix 3 *
          Matrix.reflMatrix a2ExtCartanMatrix 2 *
          (Matrix.reflMatrix a2ExtCartanMatrix 1 * Matrix.reflMatrix a2ExtCartanMatrix 1) *
          Matrix.reflMatrix a2ExtCartanMatrix 2 * Matrix.reflMatrix a2ExtCartanMatrix 3 *
          Matrix.reflMatrix a2ExtCartanMatrix 4 := by
          rw [a2ExtReflMatrix_sq 0, mul_one]; simp only [mul_assoc]
    _ = Matrix.reflMatrix a2ExtCartanMatrix 4 * Matrix.reflMatrix a2ExtCartanMatrix 3 *
          (Matrix.reflMatrix a2ExtCartanMatrix 2 * Matrix.reflMatrix a2ExtCartanMatrix 2) *
          Matrix.reflMatrix a2ExtCartanMatrix 3 * Matrix.reflMatrix a2ExtCartanMatrix 4 := by
          rw [a2ExtReflMatrix_sq 1, mul_one]; simp only [mul_assoc]
    _ = Matrix.reflMatrix a2ExtCartanMatrix 4 *
          (Matrix.reflMatrix a2ExtCartanMatrix 3 * Matrix.reflMatrix a2ExtCartanMatrix 3) *
          Matrix.reflMatrix a2ExtCartanMatrix 4 := by
          rw [a2ExtReflMatrix_sq 2, mul_one]; simp only [mul_assoc]
    _ = 1 := by rw [a2ExtReflMatrix_sq 3, mul_one, a2ExtReflMatrix_sq 4]

/-- `sigmaLMat` bundled as a unit in `GL₅(ℤ)`. -/
def sigmaLUnit : (Matrix (Fin 5) (Fin 5) ℤ)ˣ where
  val := sigmaLMat
  inv := sigmaLMatInv
  val_inv := sigmaLMat_mul_inv
  inv_val := sigmaLMatInv_mul

@[simp]
theorem sigmaLUnit_val : (sigmaLUnit : Matrix (Fin 5) (Fin 5) ℤ) = sigmaLMat := (rfl)

theorem sigmaLUnit_inv_val :
    ((sigmaLUnit⁻¹ : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) : Matrix (Fin 5) (Fin 5) ℤ) = sigmaLMatInv :=
  (rfl)

/-- Action of `σ_L^k` (`k : ℤ`) on integer root coordinates via `(sigmaLUnit ^ k).val`. -/
theorem a2ExtWeylRep_sigmaL_zpow (k : ℤ) (c : Fin 5 → ℤ) :
    a2ExtWeylRep (sigmaL ^ k) (a2ExtRootVec c) =
      a2ExtRootVec ((sigmaLUnit ^ k).val *ᵥ c) := by
  have h1 : ∀ c' : Fin 5 → ℤ,
      a2ExtWeylRep sigmaL (a2ExtRootVec c') = a2ExtRootVec (sigmaLMat *ᵥ c') := by
    intro c'
    rw [sigmaL_def, sigmaLMat_def, sigmaHMat_def, sigmaAMat_def, map_mul, map_mul, map_mul,
      map_mul, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
      a2ExtWeylRep_simple, a2ExtWeylRep_simple, a2ExtWeylRep_simple, a2ExtWeylRep_simple,
      a2ExtWeylRep_simple]
    simp only [a2ExtSimpleRefl_rootVec, Matrix.mulVec_mulVec, mul_assoc]
  have h1inv : ∀ c' : Fin 5 → ℤ,
      a2ExtWeylRep sigmaL⁻¹ (a2ExtRootVec c') = a2ExtRootVec (sigmaLMatInv *ᵥ c') := by
    intro c'
    have sinv (i : Fin 5) : (a2ExtCoxeterMatrix.simple i)⁻¹ = a2ExtCoxeterMatrix.simple i :=
      a2ExtCoxeterMatrix.toCoxeterSystem.inv_simple i
    have hinv : sigmaL⁻¹ = a2ExtCoxeterMatrix.simple 4 * a2ExtCoxeterMatrix.simple 3 *
        a2ExtCoxeterMatrix.simple 2 * a2ExtCoxeterMatrix.simple 1 *
        a2ExtCoxeterMatrix.simple 0 := by
      simp only [sigmaL_def, mul_inv_rev, sinv, mul_assoc]
    rw [hinv, sigmaLMatInv, map_mul, map_mul, map_mul, map_mul, mul_apply_eq_comp,
      mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, a2ExtWeylRep_simple,
      a2ExtWeylRep_simple, a2ExtWeylRep_simple, a2ExtWeylRep_simple, a2ExtWeylRep_simple]
    simp only [a2ExtSimpleRefl_rootVec, Matrix.mulVec_mulVec, mul_assoc]
  have hnat : ∀ (n : ℕ) (c' : Fin 5 → ℤ),
      a2ExtWeylRep (sigmaL ^ n) (a2ExtRootVec c') =
        a2ExtRootVec ((sigmaLUnit ^ n).val *ᵥ c') := by
    intro n
    induction n with
    | zero => intro c'; simp
    | succ n ih =>
      intro c'
      rw [pow_succ, map_mul, mul_apply_eq_comp, h1, ih]
      simp only [pow_succ, Units.val_mul, Matrix.mulVec_mulVec, sigmaLUnit_val]
  have hneg : ∀ (n : ℕ) (c' : Fin 5 → ℤ),
      a2ExtWeylRep (sigmaL⁻¹ ^ n) (a2ExtRootVec c') =
        a2ExtRootVec ((sigmaLUnit⁻¹ ^ n).val *ᵥ c') := by
    intro n
    induction n with
    | zero => intro c'; simp
    | succ n ih =>
      intro c'
      rw [pow_succ, map_mul, mul_apply_eq_comp, h1inv, ih]
      simp only [pow_succ, Units.val_mul, Matrix.mulVec_mulVec, sigmaLUnit_inv_val]
  cases k with
  | ofNat n => simpa using hnat n c
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, zpow_negSucc, ← inv_pow]
    exact hneg (n + 1) c

/-- Two-sided 5th-order recurrence for powers of `sigmaLUnit` (`k : ℤ`, Eq. (490)). -/
theorem sigmaLUnit_recurrence (k : ℤ) :
    (sigmaLUnit ^ (k + 5)).val =
      (sigmaLUnit ^ (k + 4)).val + (3 : ℤ) • (sigmaLUnit ^ (k + 3)).val +
        (3 : ℤ) • (sigmaLUnit ^ (k + 2)).val + (sigmaLUnit ^ (k + 1)).val -
        (sigmaLUnit ^ k).val := by
  have hstep := congrArg (fun M ↦ (sigmaLUnit ^ k).val * M) sigmaLMat_recurrence
  have hpow (m : ℕ) : (sigmaLUnit ^ k).val * sigmaLMat ^ m = (sigmaLUnit ^ (k + (m : ℤ))).val := by
    rw [zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, sigmaLUnit_val]
  have hpow1 : (sigmaLUnit ^ k).val * sigmaLMat = (sigmaLUnit ^ (k + 1)).val := by
    simpa only [pow_one, Nat.cast_one] using hpow 1
  rw [mul_sub, mul_add, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_one,
    hpow 5, hpow 4, hpow 3, hpow 2, hpow1] at hstep
  exact hstep

private lemma twoSided_orderFive_unique {V : Type*} [AddCommGroup V] [Module ℝ V]
    (u v : ℤ → V)
    (hu : ∀ j : ℤ, u (j + 5) = u (j + 4) + (3 : ℝ) • u (j + 3) +
      (3 : ℝ) • u (j + 2) + u (j + 1) - u j)
    (hv : ∀ j : ℤ, v (j + 5) = v (j + 4) + (3 : ℝ) • v (j + 3) +
      (3 : ℝ) • v (j + 2) + v (j + 1) - v j)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) (h4 : u 4 = v 4) :
    ∀ k : ℤ, u k = v k := by
  let d : ℤ → V := fun j ↦ u j - v j
  have hd : ∀ j : ℤ, d (j + 5) = d (j + 4) + (3 : ℝ) • d (j + 3) +
      (3 : ℝ) • d (j + 2) + d (j + 1) - d j := by
    intro j
    dsimp [d]
    rw [hu j, hv j]
    module
  have hd0 : d 0 = 0 := sub_eq_zero.mpr h0
  have hd1 : d 1 = 0 := sub_eq_zero.mpr h1
  have hd2 : d 2 = 0 := sub_eq_zero.mpr h2
  have hd3 : d 3 = 0 := sub_eq_zero.mpr h3
  have hd4 : d 4 = 0 := sub_eq_zero.mpr h4
  have hfwd : ∀ n : ℕ, d n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | _ | _ | _ | m
      · exact hd0
      · exact hd1
      · exact hd2
      · exact hd3
      · exact hd4
      · have hstep := hd m
        have hm0 : d (m : ℤ) = 0 := ih m (by omega)
        have hm1 : d ((m : ℤ) + 1) = 0 := by simpa using ih (m + 1) (by omega)
        have hm2 : d ((m : ℤ) + 2) = 0 := by simpa using ih (m + 2) (by omega)
        have hm3 : d ((m : ℤ) + 3) = 0 := by simpa using ih (m + 3) (by omega)
        have hm4 : d ((m : ℤ) + 4) = 0 := by simpa using ih (m + 4) (by omega)
        rw [show ((m + 5 : ℕ) : ℤ) = (m : ℤ) + 5 by push_cast; ring, hstep, hm0, hm1, hm2, hm3,
          hm4]
        module
  have hbwd : ∀ n : ℕ,
      d (-n) = 0 ∧ d (-n + 1) = 0 ∧ d (-n + 2) = 0 ∧ d (-n + 3) = 0 ∧ d (-n + 4) = 0 := by
    intro n
    induction n with
    | zero => simpa using ⟨hd0, hd1, hd2, hd3, hd4⟩
    | succ n ih =>
      obtain ⟨hn0, hn1, hn2, hn3, hn4⟩ := ih
      have ha : -(n + 1 : ℕ) + 1 = -(n : ℤ) := by push_cast; ring
      have hb : -(n + 1 : ℕ) + 2 = -(n : ℤ) + 1 := by push_cast; ring
      have hc : -(n + 1 : ℕ) + 3 = -(n : ℤ) + 2 := by push_cast; ring
      have hd' : -(n + 1 : ℕ) + 4 = -(n : ℤ) + 3 := by push_cast; ring
      have he : -(n + 1 : ℕ) + 5 = -(n : ℤ) + 4 := by push_cast; ring
      have hstep := hd (-(n + 1 : ℕ))
      rw [he, hd', hc, hb, ha, hn4, hn3, hn2, hn1, hn0] at hstep
      refine ⟨?_, ha ▸ hn0, hb ▸ hn1, hc ▸ hn2, hd' ▸ hn3⟩
      simp only [smul_zero, add_zero, zero_sub] at hstep
      exact neg_eq_zero.mp hstep.symm
  intro k
  refine sub_eq_zero.mp ?_
  cases k with
  | ofNat n => exact hfwd n
  | negSucc n => exact (hbwd (n + 1)).1

/-! ### Characteristic polynomial and eigenvalues of `M̃` -/

/-- Characteristic polynomial of `M̃ = sigmaLMat` (Eq. (494)). -/
theorem sigmaLMat_charpoly :
    sigmaLMat.charpoly =
      Polynomial.X ^ 5 - Polynomial.X ^ 4 - Polynomial.C 3 * Polynomial.X ^ 3 -
        Polynomial.C 3 * Polynomial.X ^ 2 - Polynomial.X + 1 := by
  let p : ℤ[X] := Polynomial.X ^ 5 - Polynomial.X ^ 4 - Polynomial.C 3 * Polynomial.X ^ 3 -
    Polynomial.C 3 * Polynomial.X ^ 2 - Polynomial.X + 1
  have hd_lhs : sigmaLMat.charpoly.natDegree = 5 := by
    simp [Matrix.charpoly_natDegree_eq_dim]
  have hd_rhs : p.natDegree ≤ 5 := by
    dsimp [p]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le (Polynomial.natDegree_X_pow_le 5)
            ((Polynomial.natDegree_X_pow_le 4).trans (by decide)))
      · exact (Polynomial.natDegree_C_mul_le 3 _).trans
          ((Polynomial.natDegree_X_pow_le 3).trans (by decide))
    · exact (Polynomial.natDegree_C_mul_le 3 _).trans
        ((Polynomial.natDegree_X_pow_le 2).trans (by decide))
  have hd : (sigmaLMat.charpoly - p).natDegree < Fintype.card (Fin 6) := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt (by omega) (by omega))
  refine sub_eq_zero.mp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (sigmaLMat.charpoly - p) (f := fun i : Fin 6 ↦ (i.val : ℤ))
    (fun i j hij ↦ Fin.ext (Int.ofNat.inj hij)) ?_ hd)
  intro i
  rw [Polynomial.eval_sub, Matrix.eval_charpoly, sigmaLMat_eq]
  dsimp [p]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
  fin_cases i <;>
    (rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
     simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four,
       Matrix.submatrix_apply, Matrix.sub_apply, Fin.succAbove]
     decide)

/-- Exact factorization of the Lorentzian characteristic polynomial (Eq. (494)). -/
theorem sigmaLCharPoly_factor :
    (Polynomial.X ^ 5 - Polynomial.X ^ 4 - 3 * Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 -
        Polynomial.X + 1 : ℝ[X]) =
      (Polynomial.X + 1) * (Polynomial.X ^ 2 - 3 * Polynomial.X + 1) *
        (Polynomial.X ^ 2 + Polynomial.X + 1) := by
  ring

/-- The five eigenvalues `λ₁, …, λ₅` of the Lorentzian recurrence (Eq. (498)). -/
noncomputable def lorEig (j : Fin 5) : ℂ :=
  match j with
  | 0 => -1
  | 1 => ((3 + Real.sqrt 5) / 2 : ℝ)
  | 2 => ((3 - Real.sqrt 5) / 2 : ℝ)
  | 3 => Complex.exp (2 * Real.pi * Complex.I / 3)
  | 4 => Complex.exp (-2 * Real.pi * Complex.I / 3)

theorem lorEig_one_eq_goldenRatio_sq :
    lorEig 1 = ((Real.goldenRatio : ℂ) ^ 2) := by
  dsimp [lorEig, Real.goldenRatio]
  push_cast
  have hs5 : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  linear_combination -hs5 / 4

theorem lorEig_two_eq_goldenConj_sq :
    lorEig 2 = ((Real.goldenConj : ℂ) ^ 2) := by
  dsimp [lorEig, Real.goldenConj]
  push_cast
  have hs5 : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  linear_combination -hs5 / 4

/-- All five `lorEig j` satisfy `x^5 - x^4 - 3x^3 - 3x^2 - x + 1 = 0` over `ℂ`. -/
theorem lorEig_isRoot (j : Fin 5) :
    (Polynomial.X ^ 5 - Polynomial.X ^ 4 - 3 * Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 -
        Polynomial.X + 1 : ℂ[X]).IsRoot (lorEig j) := by
  have hfac :
      (Polynomial.X ^ 5 - Polynomial.X ^ 4 - 3 * Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 -
          Polynomial.X + 1 : ℂ[X]) =
        (Polynomial.X + 1) * (Polynomial.X ^ 2 - 3 * Polynomial.X + 1) *
          (Polynomial.X ^ 2 + Polynomial.X + 1) := by
    ring
  rw [Polynomial.IsRoot, hfac, Polynomial.eval_mul, Polynomial.eval_mul]
  have hs5 : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hquad34 : ∀ z : ℂ, z = Complex.exp (2 * Real.pi * Complex.I / 3) ∨
      z = Complex.exp (-2 * Real.pi * Complex.I / 3) → z ^ 2 + z + 1 = 0 := by
    intro z hz
    have hcube : z ^ 3 = 1 := by
      rcases hz with rfl | rfl
      · have hexp : (3 : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by ring
        rw [← Complex.exp_nat_mul, Nat.cast_ofNat, hexp, Complex.exp_two_pi_mul_I]
      · have hexp : (3 : ℂ) * (-2 * Real.pi * Complex.I / 3) = -(2 * Real.pi * Complex.I) := by
          ring
        rw [← Complex.exp_nat_mul, Nat.cast_ofNat, hexp, Complex.exp_neg,
          Complex.exp_two_pi_mul_I, inv_one]
    have hne : z - 1 ≠ 0 := by
      rcases hz with rfl | rfl <;> intro h
      · have hre := congrArg Complex.re (sub_eq_zero.mp h)
        rw [show (2 : ℂ) * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Complex.exp_ofReal_mul_I_re, Complex.one_re,
          show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.cos_pi_div_three] at hre
        norm_num at hre
      · have hre := congrArg Complex.re (sub_eq_zero.mp h)
        rw [show (-2 * (Real.pi : ℂ) * Complex.I / 3) =
            (((-2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_ofReal_mul_I_re, Complex.one_re,
          show -2 * Real.pi / 3 = -(2 * Real.pi / 3) by ring, Real.cos_neg,
          show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.cos_pi_div_three] at hre
        norm_num at hre
    exact (mul_eq_zero.mp
      (by linear_combination hcube : (z - 1) * (z ^ 2 + z + 1) = 0)).resolve_left hne
  fin_cases j
  · simp [lorEig]
  · refine mul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _
    simp only [lorEig, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
    push_cast
    linear_combination hs5 / 4
  · refine mul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _
    simp only [lorEig, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
    push_cast
    linear_combination hs5 / 4
  · refine mul_eq_zero_of_right _ ?_
    simp only [lorEig, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    exact hquad34 _ (Or.inl rfl)
  · refine mul_eq_zero_of_right _ ?_
    simp only [lorEig, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    exact hquad34 _ (Or.inr rfl)

/-! ### Lucas, Fibonacci, and trigonometric basis sequences -/

/-- Two-sided Lucas numbers `L_m = φ^m + φ̄^m` (`m : ℤ`) as `LinearRecurrence.lucasVZ 1 (-1) m`. -/
noncomputable def lorLucas (m : ℤ) : ℝ :=
  LinearRecurrence.lucasVZ (1 : ℝ) (-1) m

/-- Two-sided Fibonacci numbers `F_m` (`m : ℤ`) as `LinearRecurrence.lucasUZ 1 (-1) m`. -/
noncomputable def lorFib (m : ℤ) : ℝ :=
  LinearRecurrence.lucasUZ (1 : ℝ) (-1) m

theorem lorLucas_eq_zpow (m : ℤ) :
    lorLucas m = Real.goldenRatio ^ m + Real.goldenConj ^ m := by
  have hsum : Real.goldenRatio + Real.goldenConj = (1 : ℝ) := by
    dsimp [Real.goldenRatio, Real.goldenConj]; ring
  have hprod : Real.goldenRatio * Real.goldenConj = (-1 : ℝ) := by
    dsimp [Real.goldenRatio, Real.goldenConj]
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination -hs5 / 4
  have h1 : Real.goldenRatio ≠ 0 := by positivity
  have h2 : Real.goldenConj ≠ 0 := by
    intro h
    rw [h, mul_zero] at hprod
    norm_num at hprod
  rw [lorLucas, ← hprod, ← hsum]
  exact LinearRecurrence.lucasVZ_eq_add_zpow h1 h2 m

theorem lorFib_eq_div_zpow (m : ℤ) :
    lorFib m = (Real.goldenRatio ^ m - Real.goldenConj ^ m) / Real.sqrt 5 := by
  have hsum : Real.goldenRatio + Real.goldenConj = (1 : ℝ) := by
    dsimp [Real.goldenRatio, Real.goldenConj]; ring
  have hprod : Real.goldenRatio * Real.goldenConj = (-1 : ℝ) := by
    dsimp [Real.goldenRatio, Real.goldenConj]
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination -hs5 / 4
  have hdiff : Real.goldenRatio - Real.goldenConj = Real.sqrt 5 := by
    dsimp [Real.goldenRatio, Real.goldenConj]; ring
  have h1 : Real.goldenRatio ≠ 0 := by positivity
  have h2 : Real.goldenConj ≠ 0 := by
    intro h
    rw [h, mul_zero] at hprod
    norm_num at hprod
  have hne : Real.goldenRatio ≠ Real.goldenConj := by
    rw [← sub_ne_zero, hdiff]; positivity
  rw [lorFib, ← hprod, ← hsum, LinearRecurrence.lucasUZ_eq_div_zpow h1 h2 hne m, hdiff]

theorem lorFib_natCast (n : ℕ) : lorFib (n : ℤ) = (Nat.fib n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lorFib, LinearRecurrence.lucasUZ_zero]
  | one => simp [lorFib, LinearRecurrence.lucasUZ_one]
  | more n ih0 ih1 =>
    rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, lorFib,
      LinearRecurrence.lucasUZ_add_two (by norm_num)]
    simp only [Nat.fib_add_two, Nat.cast_add, one_mul, neg_one_mul, sub_neg_eq_add]
    rw [← lorFib, ← lorFib, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, ih0, ih1]
    ring

theorem lorLucas_zero : lorLucas 0 = 2 := by
  simp [lorLucas, LinearRecurrence.lucasVZ_zero]

theorem lorLucas_one : lorLucas 1 = 1 := by
  simp [lorLucas, LinearRecurrence.lucasVZ_one]

theorem lorLucas_add_two (m : ℤ) : lorLucas (m + 2) = lorLucas (m + 1) + lorLucas m := by
  simp [lorLucas, LinearRecurrence.lucasVZ_add_two]

private lemma lorLucas_even_rec (c : ℤ) (j : ℤ) :
    lorLucas (2 * (j + 2) + c) = 3 * lorLucas (2 * (j + 1) + c) - lorLucas (2 * j + c) := by
  have ha := lorLucas_add_two (2 * j + c)
  have hb := lorLucas_add_two (2 * j + c + 1)
  have hc := lorLucas_add_two (2 * j + c + 2)
  rw [show 2 * (j + 2) + c = 2 * j + c + 2 + 2 by ring, hc,
    show 2 * j + c + 2 + 1 = 2 * j + c + 1 + 2 by ring, hb,
    show 2 * (j + 1) + c = 2 * j + c + 2 by ring,
    show 2 * j + c + 1 + 1 = 2 * j + c + 2 by ring]
  linear_combination -ha

private lemma lorLucas_rec5 (c : ℤ) (j : ℤ) :
    lorLucas (2 * (j + 5) + c) =
      lorLucas (2 * (j + 4) + c) + 3 * lorLucas (2 * (j + 3) + c) +
        3 * lorLucas (2 * (j + 2) + c) + lorLucas (2 * (j + 1) + c) - lorLucas (2 * j + c) := by
  have h0 := lorLucas_even_rec c j
  have h1 := lorLucas_even_rec c (j + 1)
  have h2 := lorLucas_even_rec c (j + 2)
  have h3 := lorLucas_even_rec c (j + 3)
  rw [show j + 3 + 2 = j + 5 by ring, show j + 3 + 1 = j + 4 by ring] at h3
  rw [show j + 2 + 2 = j + 4 by ring, show j + 2 + 1 = j + 3 by ring] at h2
  rw [show j + 1 + 2 = j + 3 by ring, show j + 1 + 1 = j + 2 by ring] at h1
  linear_combination h3 + 2 * h2 + 2 * h1 + h0

private lemma lor_neg_one_pow_rec5 (j : ℤ) :
    (-1 : ℝ) ^ (j + 5) =
      (-1 : ℝ) ^ (j + 4) + 3 * (-1 : ℝ) ^ (j + 3) + 3 * (-1 : ℝ) ^ (j + 2) +
        (-1 : ℝ) ^ (j + 1) - (-1 : ℝ) ^ j := by
  have h1 : (-1 : ℝ) ^ (j + 1) = -((-1 : ℝ) ^ j) := by
    rw [zpow_add₀ (by norm_num)]; norm_num
  have h2 : (-1 : ℝ) ^ (j + 2) = (-1 : ℝ) ^ j := by
    rw [zpow_add₀ (by norm_num)]; norm_num
  have h3 : (-1 : ℝ) ^ (j + 3) = -((-1 : ℝ) ^ j) := by
    rw [zpow_add₀ (by norm_num)]; norm_num
  have h4 : (-1 : ℝ) ^ (j + 4) = (-1 : ℝ) ^ j := by
    rw [zpow_add₀ (by norm_num)]; norm_num
  have h5 : (-1 : ℝ) ^ (j + 5) = -((-1 : ℝ) ^ j) := by
    rw [zpow_add₀ (by norm_num)]; norm_num
  rw [h5, h4, h3, h2, h1]; ring

private lemma lor_cos_mod3_rec (θ : ℝ) (j : ℤ) :
    Real.cos (2 * Real.pi * (j + 2) / 3 + θ) + Real.cos (2 * Real.pi * (j + 1) / 3 + θ) +
        Real.cos (2 * Real.pi * j / 3 + θ) = 0 := by
  rw [show 2 * Real.pi * (j + 2) / 3 + θ = (2 * Real.pi * j / 3 + θ) + 4 * Real.pi / 3 by ring,
    show 2 * Real.pi * (j + 1) / 3 + θ = (2 * Real.pi * j / 3 + θ) + 2 * Real.pi / 3 by ring]
  rw [Real.cos_add (2 * Real.pi * j / 3 + θ) (4 * Real.pi / 3),
    Real.cos_add (2 * Real.pi * j / 3 + θ) (2 * Real.pi / 3)]
  have hc2 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; norm_num
  have hs2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hc4 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]; norm_num
  have hs4 : Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]; ring
  rw [hc2, hs2, hc4, hs4]; ring

private lemma lor_sin_mod3_rec (θ : ℝ) (j : ℤ) :
    Real.sin (2 * Real.pi * (j + 2) / 3 + θ) + Real.sin (2 * Real.pi * (j + 1) / 3 + θ) +
        Real.sin (2 * Real.pi * j / 3 + θ) = 0 := by
  rw [show 2 * Real.pi * (j + 2) / 3 + θ = (2 * Real.pi * j / 3 + θ) + 4 * Real.pi / 3 by ring,
    show 2 * Real.pi * (j + 1) / 3 + θ = (2 * Real.pi * j / 3 + θ) + 2 * Real.pi / 3 by ring]
  rw [Real.sin_add (2 * Real.pi * j / 3 + θ) (4 * Real.pi / 3),
    Real.sin_add (2 * Real.pi * j / 3 + θ) (2 * Real.pi / 3)]
  have hc2 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; norm_num
  have hs2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hc4 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]; norm_num
  have hs4 : Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]; ring
  rw [hc2, hs2, hc4, hs4]; ring

private lemma lor_cos_rec5 (θ : ℝ) (j : ℤ) :
    Real.cos (2 * Real.pi * ((j + 5 : ℤ) : ℝ) / 3 + θ) =
      Real.cos (2 * Real.pi * ((j + 4 : ℤ) : ℝ) / 3 + θ) +
        3 * Real.cos (2 * Real.pi * ((j + 3 : ℤ) : ℝ) / 3 + θ) +
        3 * Real.cos (2 * Real.pi * ((j + 2 : ℤ) : ℝ) / 3 + θ) +
        Real.cos (2 * Real.pi * ((j + 1 : ℤ) : ℝ) / 3 + θ) -
        Real.cos (2 * Real.pi * (j : ℝ) / 3 + θ) := by
  have h0 := lor_cos_mod3_rec θ j
  have h1 := lor_cos_mod3_rec θ (j + 1)
  have h2 := lor_cos_mod3_rec θ (j + 2)
  have h3 := lor_cos_mod3_rec θ (j + 3)
  push_cast at h0 h1 h2 h3 ⊢
  ring_nf at h0 h1 h2 h3 ⊢
  linear_combination h3 - 2 * h2 - 2 * h1 + h0

private lemma lor_sin_rec5 (θ : ℝ) (j : ℤ) :
    Real.sin (2 * Real.pi * ((j + 5 : ℤ) : ℝ) / 3 + θ) =
      Real.sin (2 * Real.pi * ((j + 4 : ℤ) : ℝ) / 3 + θ) +
        3 * Real.sin (2 * Real.pi * ((j + 3 : ℤ) : ℝ) / 3 + θ) +
        3 * Real.sin (2 * Real.pi * ((j + 2 : ℤ) : ℝ) / 3 + θ) +
        Real.sin (2 * Real.pi * ((j + 1 : ℤ) : ℝ) / 3 + θ) -
        Real.sin (2 * Real.pi * (j : ℝ) / 3 + θ) := by
  have h0 := lor_sin_mod3_rec θ j
  have h1 := lor_sin_mod3_rec θ (j + 1)
  have h2 := lor_sin_mod3_rec θ (j + 2)
  have h3 := lor_sin_mod3_rec θ (j + 3)
  push_cast at h0 h1 h2 h3 ⊢
  ring_nf at h0 h1 h2 h3 ⊢
  linear_combination h3 - 2 * h2 - 2 * h1 + h0

/-! ### Closed-form Lorentzian orbit coefficients and shift identities (Eqs. (506–527)) -/

/-- Scaled Lorentzian matrix entries `c̃_ν^μ(k) = 20 c_ν^μ(k)` for `ν ∈ Fin 5` (`-2, -1, 0, 1, 2`)
and `μ ∈ {0, 3, 4}` (`p, m, n`), with `q` and `l` given by the shift Eq. (527). -/
noncomputable def lorCTildePMN (nu : Fin 5) (k : ℤ) (mu : Fin 3) : ℝ :=
  match nu, mu with
  | 0, 0 =>
    lorLucas (2 * k + 1) + 10 * Real.sqrt 3 * Real.cos (2 * Real.pi * k / 3 - Real.pi / 6) +
      4 * (-1 : ℝ) ^ k
  | 0, 1 =>
    lorLucas (2 * k + 2) + 10 * Real.sin (2 * Real.pi * k / 3 + Real.pi / 6) - 8 * (-1 : ℝ) ^ k
  | 0, 2 =>
    lorLucas (2 * k) - lorLucas (2 * k + 5) -
      10 * Real.sin (2 * Real.pi * k / 3 - Real.pi / 6) + 4 * (-1 : ℝ) ^ k
  | 1, 0 =>
    -lorLucas (2 * k) + 2 * lorLucas (2 * k + 1) +
      10 * Real.sqrt 3 * Real.sin (2 * Real.pi * k / 3)
  | 1, 1 =>
    2 * lorLucas (2 * k) + lorLucas (2 * k + 1) + 10 * Real.sin (2 * Real.pi * k / 3 - Real.pi / 6)
  | 1, 2 =>
    -lorLucas (2 * k) - 8 * lorLucas (2 * k + 1) + 10 * Real.cos (2 * Real.pi * k / 3)
  | 2, 0 => 4 * (lorLucas (2 * k - 1) + (-1 : ℝ) ^ k)
  | 2, 1 => 4 * (lorLucas (2 * k) - 2 * (-1 : ℝ) ^ k)
  | 2, 2 => 4 * (lorLucas (2 * k) - 3 * lorLucas (2 * k + 1) + (-1 : ℝ) ^ k)
  | 3, 0 =>
    4 * lorLucas (2 * k + 1) - 5 * lorLucas (2 * k) + 10 * Real.cos (2 * Real.pi * k / 3) -
      4 * (-1 : ℝ) ^ k
  | 3, 1 =>
    4 * lorLucas (2 * k) - lorLucas (2 * k + 1) +
      10 / Real.sqrt 3 * Real.cos (2 * Real.pi * k / 3 - Real.pi / 6) + 8 * (-1 : ℝ) ^ k
  | 3, 2 =>
    7 * lorLucas (2 * k) - 10 * lorLucas (2 * k + 1) -
      10 / Real.sqrt 3 * Real.sin (2 * Real.pi * k / 3) - 4 * (-1 : ℝ) ^ k
  | 4, 0 =>
    5 * lorLucas (2 * k + 1) - 7 * lorLucas (2 * k) +
      10 * Real.sin (2 * Real.pi * k / 3 + Real.pi / 6) + 4 * (-1 : ℝ) ^ k
  | 4, 1 =>
    5 * lorLucas (2 * k) - 2 * lorLucas (2 * k + 1) +
      10 / Real.sqrt 3 * Real.sin (2 * Real.pi * k / 3) - 8 * (-1 : ℝ) ^ k
  | 4, 2 =>
    -11 * lorLucas (2 * k - 1) +
      10 / Real.sqrt 3 * Real.cos (2 * Real.pi * k / 3 + Real.pi / 6) + 4 * (-1 : ℝ) ^ k

/-- Normalized `(A₂)_{-2}` matrix entry `c_ν^μ(k) = c̃_ν^μ(k) / 20` for `ν, μ ∈ Fin 5`. -/
noncomputable def lorC (nu mu : Fin 5) (k : ℤ) : ℝ :=
  match mu with
  | 0 => lorCTildePMN nu k 0 / 20
  | 1 => lorCTildePMN nu (k + 1) 0 / 20
  | 2 => lorCTildePMN nu (k + 2) 0 / 20
  | 3 => lorCTildePMN nu k 1 / 20
  | 4 => lorCTildePMN nu k 2 / 20

/-- Shift identity Eq. (527): `c_ν^p(k) = c_ν^q(k - 1) = c_ν^l(k - 2)` for all `k : ℤ`. -/
theorem sigmaL_shift_coeffs (nu : Fin 5) (k : ℤ) :
    lorC nu 0 k = lorC nu 1 (k - 1) ∧ lorC nu 1 (k - 1) = lorC nu 2 (k - 2) := by
  simp only [lorC]
  refine ⟨?_, ?_⟩ <;> congr 2 <;> ring

/-- Exact closed-form root coordinates of `σ_L^k(α)` (repaired Eqs. (506–527)). -/
noncomputable def sigmaLClosedCoeffs (k : ℤ) (p q l m n : ℤ) : Fin 5 → ℝ :=
  fun nu ↦
    lorC nu 0 k * p + lorC nu 1 k * q + lorC nu 2 k * l + lorC nu 3 k * m + lorC nu 4 k * n

/-- Exact closed-form vector `σ_L^k(α)` in `ℝ^{3+4}` for all `k : ℤ`. -/
noncomputable def sigmaLClosedRootVec (k : ℤ) (p q l m n : ℤ) : Fin 7 → ℝ :=
  ∑ i : Fin 5, sigmaLClosedCoeffs k p q l m n i • a2ExtSimpleRoot i

private lemma lorCTildePMN_rec5 (nu : Fin 5) (mu : Fin 3) (j : ℤ) :
    lorCTildePMN nu (j + 5) mu =
      lorCTildePMN nu (j + 4) mu + 3 * lorCTildePMN nu (j + 3) mu +
        3 * lorCTildePMN nu (j + 2) mu + lorCTildePMN nu (j + 1) mu -
        lorCTildePMN nu j mu := by
  have hlm1 : lorLucas (2 * (j + 5) - 1) =
      lorLucas (2 * (j + 4) - 1) + 3 * lorLucas (2 * (j + 3) - 1) +
        3 * lorLucas (2 * (j + 2) - 1) + lorLucas (2 * (j + 1) - 1) - lorLucas (2 * j - 1) := by
    simpa only [sub_eq_add_neg] using lorLucas_rec5 (-1) j
  have hl0 : lorLucas (2 * (j + 5)) =
      lorLucas (2 * (j + 4)) + 3 * lorLucas (2 * (j + 3)) +
        3 * lorLucas (2 * (j + 2)) + lorLucas (2 * (j + 1)) - lorLucas (2 * j) := by
    simpa only [add_zero] using lorLucas_rec5 0 j
  have hl1 := lorLucas_rec5 1 j
  have hl2 := lorLucas_rec5 2 j
  have hl5 := lorLucas_rec5 5 j
  have hs := lor_neg_one_pow_rec5 j
  have hc0 := lor_cos_rec5 0 j
  have hcm := lor_cos_rec5 (-Real.pi / 6) j
  have hcp := lor_cos_rec5 (Real.pi / 6) j
  have hs0 := lor_sin_rec5 0 j
  have hsm := lor_sin_rec5 (-Real.pi / 6) j
  have hsp := lor_sin_rec5 (Real.pi / 6) j
  simp only [add_zero] at hc0 hs0
  simp only [show ∀ x : ℝ, x + -Real.pi / 6 = x - Real.pi / 6 from fun x ↦ by ring] at hcm hsm
  fin_cases nu <;> fin_cases mu
  · dsimp [lorCTildePMN]; linear_combination hl1 + 10 * Real.sqrt 3 * hcm + 4 * hs
  · dsimp [lorCTildePMN]; linear_combination hl2 + 10 * hsp - 8 * hs
  · dsimp [lorCTildePMN]; linear_combination hl0 - hl5 - 10 * hsm + 4 * hs
  · dsimp [lorCTildePMN]; linear_combination -hl0 + 2 * hl1 + 10 * Real.sqrt 3 * hs0
  · dsimp [lorCTildePMN]; linear_combination 2 * hl0 + hl1 + 10 * hsm
  · dsimp [lorCTildePMN]; linear_combination -hl0 - 8 * hl1 + 10 * hc0
  · dsimp [lorCTildePMN]; linear_combination 4 * hlm1 + 4 * hs
  · dsimp [lorCTildePMN]; linear_combination 4 * hl0 - 8 * hs
  · dsimp [lorCTildePMN]; linear_combination 4 * hl0 - 12 * hl1 + 4 * hs
  · dsimp [lorCTildePMN]; linear_combination 4 * hl1 - 5 * hl0 + 10 * hc0 - 4 * hs
  · dsimp [lorCTildePMN]; linear_combination 4 * hl0 - hl1 + (10 / Real.sqrt 3) * hcm + 8 * hs
  · dsimp [lorCTildePMN]; linear_combination 7 * hl0 - 10 * hl1 - (10 / Real.sqrt 3) * hs0 - 4 * hs
  · dsimp [lorCTildePMN]; linear_combination 5 * hl1 - 7 * hl0 + 10 * hsp + 4 * hs
  · dsimp [lorCTildePMN]; linear_combination 5 * hl0 - 2 * hl1 + (10 / Real.sqrt 3) * hs0 - 8 * hs
  · dsimp [lorCTildePMN]; linear_combination -11 * hlm1 + (10 / Real.sqrt 3) * hcp + 4 * hs

private lemma lorC_rec5 (nu mu : Fin 5) (j : ℤ) :
    lorC nu mu (j + 5) =
      lorC nu mu (j + 4) + 3 * lorC nu mu (j + 3) + 3 * lorC nu mu (j + 2) +
        lorC nu mu (j + 1) - lorC nu mu j := by
  fin_cases mu
  · simp only [lorC]; linear_combination (lorCTildePMN_rec5 nu 0 j) / 20
  · have h := lorCTildePMN_rec5 nu 0 (j + 1)
    simp only [lorC]
    rw [show j + 5 + 1 = j + 1 + 5 by ring, show j + 4 + 1 = j + 1 + 4 by ring,
      show j + 3 + 1 = j + 1 + 3 by ring, show j + 2 + 1 = j + 1 + 2 by ring,
      show j + 1 + 1 = j + 1 + 1 by ring]
    linear_combination h / 20
  · have h := lorCTildePMN_rec5 nu 0 (j + 2)
    simp only [lorC]
    rw [show j + 5 + 2 = j + 2 + 5 by ring, show j + 4 + 2 = j + 2 + 4 by ring,
      show j + 3 + 2 = j + 2 + 3 by ring, show j + 2 + 2 = j + 2 + 2 by ring,
      show j + 1 + 2 = j + 2 + 1 by ring]
    linear_combination h / 20
  · simp only [lorC]; linear_combination (lorCTildePMN_rec5 nu 1 j) / 20
  · simp only [lorC]; linear_combination (lorCTildePMN_rec5 nu 2 j) / 20

private lemma lorLucas_small :
    lorLucas (-1) = -1 ∧ lorLucas 0 = 2 ∧ lorLucas 1 = 1 ∧ lorLucas 2 = 3 ∧
      lorLucas 3 = 4 ∧ lorLucas 4 = 7 ∧ lorLucas 5 = 11 ∧ lorLucas 6 = 18 ∧
      lorLucas 7 = 29 ∧ lorLucas 8 = 47 ∧ lorLucas 9 = 76 ∧ lorLucas 10 = 123 ∧
      lorLucas 11 = 199 ∧ lorLucas 12 = 322 ∧ lorLucas 13 = 521 := by
  have hstep (a b c : ℤ) (hb : b = a + 1) (hc : c = a + 2) :
      lorLucas c = lorLucas b + lorLucas a := by
    subst hb hc; exact lorLucas_add_two a
  have h0 : lorLucas 0 = 2 := lorLucas_zero
  have h1 : lorLucas 1 = 1 := lorLucas_one
  have hm1 : lorLucas (-1) = -1 := by linarith [hstep (-1) 0 1 rfl rfl]
  have h2 : lorLucas 2 = 3 := by linarith [hstep 0 1 2 rfl rfl]
  have h3 : lorLucas 3 = 4 := by linarith [hstep 1 2 3 rfl rfl]
  have h4 : lorLucas 4 = 7 := by linarith [hstep 2 3 4 rfl rfl]
  have h5 : lorLucas 5 = 11 := by linarith [hstep 3 4 5 rfl rfl]
  have h6 : lorLucas 6 = 18 := by linarith [hstep 4 5 6 rfl rfl]
  have h7 : lorLucas 7 = 29 := by linarith [hstep 5 6 7 rfl rfl]
  have h8 : lorLucas 8 = 47 := by linarith [hstep 6 7 8 rfl rfl]
  have h9 : lorLucas 9 = 76 := by linarith [hstep 7 8 9 rfl rfl]
  have h10 : lorLucas 10 = 123 := by linarith [hstep 8 9 10 rfl rfl]
  have h11 : lorLucas 11 = 199 := by linarith [hstep 9 10 11 rfl rfl]
  have h12 : lorLucas 12 = 322 := by linarith [hstep 10 11 12 rfl rfl]
  have h13 : lorLucas 13 = 521 := by linarith [hstep 11 12 13 rfl rfl]
  exact ⟨hm1, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

private lemma lorTrig_small :
    (Real.cos (0 : ℝ) = 1 ∧ Real.sin (0 : ℝ) = 0 ∧
      Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 ∧ Real.sin (Real.pi / 6) = 1 / 2 ∧
      Real.cos (-Real.pi / 6) = Real.sqrt 3 / 2 ∧ Real.sin (-Real.pi / 6) = -1 / 2) ∧
    (Real.cos (2 * Real.pi / 3) = -1 / 2 ∧ Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 ∧
      Real.cos (2 * Real.pi / 3 - Real.pi / 6) = 0 ∧
      Real.sin (2 * Real.pi / 3 - Real.pi / 6) = 1 ∧
      Real.cos (2 * Real.pi / 3 + Real.pi / 6) = -Real.sqrt 3 / 2 ∧
      Real.sin (2 * Real.pi / 3 + Real.pi / 6) = 1 / 2) ∧
    (Real.cos (4 * Real.pi / 3) = -1 / 2 ∧ Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 ∧
      Real.cos (4 * Real.pi / 3 - Real.pi / 6) = -Real.sqrt 3 / 2 ∧
      Real.sin (4 * Real.pi / 3 - Real.pi / 6) = -1 / 2 ∧
      Real.cos (4 * Real.pi / 3 + Real.pi / 6) = 0 ∧
      Real.sin (4 * Real.pi / 3 + Real.pi / 6) = -1) := by
  have c6 : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have s6 : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have cm6 : Real.cos (-Real.pi / 6) = Real.sqrt 3 / 2 := by
    rw [show -Real.pi / 6 = -(Real.pi / 6) by ring, Real.cos_neg, c6]
  have sm6 : Real.sin (-Real.pi / 6) = -1 / 2 := by
    rw [show -Real.pi / 6 = -(Real.pi / 6) by ring, Real.sin_neg, s6]; ring
  have c23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have s23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have c23m : Real.cos (2 * Real.pi / 3 - Real.pi / 6) = 0 := by
    rw [show 2 * Real.pi / 3 - Real.pi / 6 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have s23m : Real.sin (2 * Real.pi / 3 - Real.pi / 6) = 1 := by
    rw [show 2 * Real.pi / 3 - Real.pi / 6 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have c23p : Real.cos (2 * Real.pi / 3 + Real.pi / 6) = -Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 + Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub, c6]
    ring
  have s23p : Real.sin (2 * Real.pi / 3 + Real.pi / 6) = 1 / 2 := by
    rw [show 2 * Real.pi / 3 + Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub, s6]
  have c43 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]; ring
  have s43 : Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]; ring
  have c43m : Real.cos (4 * Real.pi / 3 - Real.pi / 6) = -Real.sqrt 3 / 2 := by
    rw [show 4 * Real.pi / 3 - Real.pi / 6 = Real.pi / 6 + Real.pi by ring, Real.cos_add_pi, c6]
    ring
  have s43m : Real.sin (4 * Real.pi / 3 - Real.pi / 6) = -1 / 2 := by
    rw [show 4 * Real.pi / 3 - Real.pi / 6 = Real.pi / 6 + Real.pi by ring, Real.sin_add_pi, s6]
    ring
  have c43p : Real.cos (4 * Real.pi / 3 + Real.pi / 6) = 0 := by
    rw [show 4 * Real.pi / 3 + Real.pi / 6 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two]; ring
  have s43p : Real.sin (4 * Real.pi / 3 + Real.pi / 6) = -1 := by
    rw [show 4 * Real.pi / 3 + Real.pi / 6 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  exact ⟨⟨Real.cos_zero, Real.sin_zero, c6, s6, cm6, sm6⟩,
    ⟨c23, s23, c23m, s23m, c23p, s23p⟩,
    ⟨c43, s43, c43m, s43m, c43p, s43p⟩⟩

private def sigmaLMat0 : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j : Fin 5 ↦
    match i.val, j.val with
    | 0, 2 => 2 | 0, 3 => 1 | 0, 4 => -2
    | 1, 0 => 1 | 1, 2 => 2 | 1, 3 => 1 | 1, 4 => -2
    | 2, 1 => 1 | 2, 2 => 2 | 2, 3 => 1 | 2, 4 => -2
    | 3, 2 => 2 | 3, 4 => -1
    | 4, 2 => 1 | 4, 3 => 1 | 4, 4 => -1
    | _, _ => 0

private lemma sigmaLMat_eq0 : sigmaLMat = sigmaLMat0 := sigmaLMat_eq

private lemma lorTrig_eval_zero :
    Real.cos (2 * Real.pi * ((0 : ℤ) : ℝ) / 3) = 1 ∧
      Real.sin (2 * Real.pi * ((0 : ℤ) : ℝ) / 3) = 0 ∧
      Real.cos (2 * Real.pi * ((0 : ℤ) : ℝ) / 3 - Real.pi / 6) = Real.sqrt 3 / 2 ∧
      Real.sin (2 * Real.pi * ((0 : ℤ) : ℝ) / 3 - Real.pi / 6) = -1 / 2 ∧
      Real.cos (2 * Real.pi * ((0 : ℤ) : ℝ) / 3 + Real.pi / 6) = Real.sqrt 3 / 2 ∧
      Real.sin (2 * Real.pi * ((0 : ℤ) : ℝ) / 3 + Real.pi / 6) = 1 / 2 := by
  obtain ⟨⟨hc0, hs0, hc6, hs6, hcm6, hsm6⟩, _, _⟩ := lorTrig_small
  simp only [Int.cast_zero, mul_zero, zero_div, zero_sub, zero_add]
  refine ⟨hc0, hs0, ?_, ?_, hc6, hs6⟩
  · rw [← neg_div]; exact hcm6
  · rw [← neg_div]; exact hsm6

private lemma lorTrig_eval_one :
    Real.cos (2 * Real.pi * ((1 : ℤ) : ℝ) / 3) = -1 / 2 ∧
      Real.sin (2 * Real.pi * ((1 : ℤ) : ℝ) / 3) = Real.sqrt 3 / 2 ∧
      Real.cos (2 * Real.pi * ((1 : ℤ) : ℝ) / 3 - Real.pi / 6) = 0 ∧
      Real.sin (2 * Real.pi * ((1 : ℤ) : ℝ) / 3 - Real.pi / 6) = 1 ∧
      Real.cos (2 * Real.pi * ((1 : ℤ) : ℝ) / 3 + Real.pi / 6) = -Real.sqrt 3 / 2 ∧
      Real.sin (2 * Real.pi * ((1 : ℤ) : ℝ) / 3 + Real.pi / 6) = 1 / 2 := by
  obtain ⟨_, ⟨hc23, hs23, hc23m, hs23m, hc23p, hs23p⟩, _⟩ := lorTrig_small
  simp only [Int.cast_one, mul_one]
  exact ⟨hc23, hs23, hc23m, hs23m, hc23p, hs23p⟩

private lemma lorTrig_eval_two :
    Real.cos (2 * Real.pi * ((2 : ℤ) : ℝ) / 3) = -1 / 2 ∧
      Real.sin (2 * Real.pi * ((2 : ℤ) : ℝ) / 3) = -Real.sqrt 3 / 2 ∧
      Real.cos (2 * Real.pi * ((2 : ℤ) : ℝ) / 3 - Real.pi / 6) = -Real.sqrt 3 / 2 ∧
      Real.sin (2 * Real.pi * ((2 : ℤ) : ℝ) / 3 - Real.pi / 6) = -1 / 2 ∧
      Real.cos (2 * Real.pi * ((2 : ℤ) : ℝ) / 3 + Real.pi / 6) = 0 ∧
      Real.sin (2 * Real.pi * ((2 : ℤ) : ℝ) / 3 + Real.pi / 6) = -1 := by
  obtain ⟨_, _, ⟨hc43, hs43, hc43m, hs43m, hc43p, hs43p⟩⟩ := lorTrig_small
  have h24 : 2 * Real.pi * ((2 : ℤ) : ℝ) / 3 = 4 * Real.pi / 3 := by push_cast; ring
  rw [h24]
  exact ⟨hc43, hs43, hc43m, hs43m, hc43p, hs43p⟩

private lemma lorTrig_shift3 (k : ℤ) :
    (∀ θ : ℝ, Real.cos (2 * Real.pi * ((k + 3 : ℤ) : ℝ) / 3 + θ) =
      Real.cos (2 * Real.pi * (k : ℝ) / 3 + θ)) ∧
    (∀ θ : ℝ, Real.sin (2 * Real.pi * ((k + 3 : ℤ) : ℝ) / 3 + θ) =
      Real.sin (2 * Real.pi * (k : ℝ) / 3 + θ)) := by
  refine ⟨fun θ ↦ ?_, fun θ ↦ ?_⟩
  · rw [show 2 * Real.pi * ((k + 3 : ℤ) : ℝ) / 3 + θ =
      (2 * Real.pi * (k : ℝ) / 3 + θ) + 2 * Real.pi by push_cast; ring, Real.cos_add_two_pi]
  · rw [show 2 * Real.pi * ((k + 3 : ℤ) : ℝ) / 3 + θ =
      (2 * Real.pi * (k : ℝ) / 3 + θ) + 2 * Real.pi by push_cast; ring, Real.sin_add_two_pi]

private lemma lorTrig_eval_of_mod3 {n m : ℤ} (hm : m = n + 3) {c0 s0 cm sm cp sp : ℝ}
    (h : Real.cos (2 * Real.pi * (n : ℝ) / 3) = c0 ∧
      Real.sin (2 * Real.pi * (n : ℝ) / 3) = s0 ∧
      Real.cos (2 * Real.pi * (n : ℝ) / 3 - Real.pi / 6) = cm ∧
      Real.sin (2 * Real.pi * (n : ℝ) / 3 - Real.pi / 6) = sm ∧
      Real.cos (2 * Real.pi * (n : ℝ) / 3 + Real.pi / 6) = cp ∧
      Real.sin (2 * Real.pi * (n : ℝ) / 3 + Real.pi / 6) = sp) :
    Real.cos (2 * Real.pi * (m : ℝ) / 3) = c0 ∧
      Real.sin (2 * Real.pi * (m : ℝ) / 3) = s0 ∧
      Real.cos (2 * Real.pi * (m : ℝ) / 3 - Real.pi / 6) = cm ∧
      Real.sin (2 * Real.pi * (m : ℝ) / 3 - Real.pi / 6) = sm ∧
      Real.cos (2 * Real.pi * (m : ℝ) / 3 + Real.pi / 6) = cp ∧
      Real.sin (2 * Real.pi * (m : ℝ) / 3 + Real.pi / 6) = sp := by
  subst hm
  have hsh := lorTrig_shift3 n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [add_zero] using (hsh.1 0).trans (by simpa only [add_zero] using h.1)
  · simpa only [add_zero] using (hsh.2 0).trans (by simpa only [add_zero] using h.2.1)
  · rw [show 2 * Real.pi * ((n + 3 : ℤ) : ℝ) / 3 - Real.pi / 6 =
      2 * Real.pi * ((n + 3 : ℤ) : ℝ) / 3 + (-Real.pi / 6) by ring, hsh.1 (-Real.pi / 6)]
    simpa only [show 2 * Real.pi * (n : ℝ) / 3 + (-Real.pi / 6) =
      2 * Real.pi * (n : ℝ) / 3 - Real.pi / 6 by ring] using h.2.2.1
  · rw [show 2 * Real.pi * ((n + 3 : ℤ) : ℝ) / 3 - Real.pi / 6 =
      2 * Real.pi * ((n + 3 : ℤ) : ℝ) / 3 + (-Real.pi / 6) by ring, hsh.2 (-Real.pi / 6)]
    simpa only [show 2 * Real.pi * (n : ℝ) / 3 + (-Real.pi / 6) =
      2 * Real.pi * (n : ℝ) / 3 - Real.pi / 6 by ring] using h.2.2.2.1
  · exact (hsh.1 (Real.pi / 6)).trans h.2.2.2.2.1
  · exact (hsh.2 (Real.pi / 6)).trans h.2.2.2.2.2

private lemma lorCTildePMN_small_p (nu : Fin 5) (k : Fin 7) :
    lorCTildePMN nu k 0 = 20 * (((sigmaLMat ^ (k : ℕ)) nu 0 : ℤ) : ℝ) := by
  obtain ⟨hm1, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := lorLucas_small
  have ht0 := lorTrig_eval_zero
  have ht1 := lorTrig_eval_one
  have ht2 := lorTrig_eval_two
  have ht3 := lorTrig_eval_of_mod3 (m := (3 : ℤ)) rfl ht0
  have ht4 := lorTrig_eval_of_mod3 (m := (4 : ℤ)) rfl ht1
  have ht5 := lorTrig_eval_of_mod3 (m := (5 : ℤ)) rfl ht2
  have ht6 := lorTrig_eval_of_mod3 (m := (6 : ℤ)) rfl ht3
  rw [sigmaLMat_eq0]
  have hp : ∀ (j : Fin 7) (v : Fin 5 → ℤ),
      (∀ i, (sigmaLMat0 ^ (j : ℕ)) i 0 = v i) →
        lorCTildePMN nu j 0 = 20 * ((v nu : ℤ) : ℝ) →
        lorCTildePMN nu j 0 = 20 * (((sigmaLMat0 ^ (j : ℕ)) nu 0 : ℤ) : ℝ) := by
    intro j v hv hEq
    rwa [hv nu]
  fin_cases k
  · refine hp 0 ![1, 0, 0, 0, 0] (by decide) ?_
    fin_cases nu <;> dsimp [lorCTildePMN] <;>
      simp only [ht0, h0, h1, hm1, mul_zero, add_zero, zpow_zero] <;>
      ring_nf; norm_num
  · refine hp 1 ![0, 1, 0, 0, 0] (by decide) ?_
    fin_cases nu <;> dsimp [lorCTildePMN] <;>
      simp only [ht1, h1, h2, h3] <;>
      ring_nf; norm_num
  · refine hp 2 ![0, 0, 1, 0, 0] (by decide) ?_
    fin_cases nu <;> dsimp [lorCTildePMN] <;>
      simp only [ht2, h3, h4, h5] <;>
      ring_nf <;> norm_num
  · refine hp 3 ![2, 2, 2, 2, 1] (by decide) ?_
    fin_cases nu <;> dsimp [lorCTildePMN] <;>
      simp only [ht3, h5, h6, h7] <;>
      ring_nf; norm_num
  · refine hp 4 ![4, 6, 6, 3, 3] (by decide) ?_
    fin_cases nu <;> dsimp [lorCTildePMN] <;>
      simp only [ht4, h7, h8, h9] <;>
      ring_nf; norm_num
  · refine hp 5 ![9, 13, 15, 9, 6] (by decide) ?_
    fin_cases nu <;> dsimp [lorCTildePMN] <;>
      simp only [ht5, h9, h10, h11] <;>
      ring_nf <;> norm_num
  · refine hp 6 ![27, 36, 40, 24, 18] (by decide) ?_
    fin_cases nu <;> dsimp [lorCTildePMN] <;>
      simp only [ht6, h11, h12, h13] <;>
      ring_nf; norm_num

private lemma lorCTildePMN_small_mn (nu : Fin 5) (k : Fin 5) :
    lorCTildePMN nu k 1 = 20 * (((sigmaLMat ^ (k : ℕ)) nu 3 : ℤ) : ℝ) ∧
      lorCTildePMN nu k 2 = 20 * (((sigmaLMat ^ (k : ℕ)) nu 4 : ℤ) : ℝ) := by
  obtain ⟨hm1, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := lorLucas_small
  have ht0 := lorTrig_eval_zero
  have ht1 := lorTrig_eval_one
  have ht2 := lorTrig_eval_two
  have ht3 := lorTrig_eval_of_mod3 (m := (3 : ℤ)) rfl ht0
  have ht4 := lorTrig_eval_of_mod3 (m := (4 : ℤ)) rfl ht1
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
  rw [sigmaLMat_eq0]
  have hmn : ∀ (j : Fin 5) (v3 v4 : Fin 5 → ℤ),
      (∀ i, (sigmaLMat0 ^ (j : ℕ)) i 3 = v3 i) →
      (∀ i, (sigmaLMat0 ^ (j : ℕ)) i 4 = v4 i) →
      (lorCTildePMN nu j 1 = 20 * ((v3 nu : ℤ) : ℝ) ∧
        lorCTildePMN nu j 2 = 20 * ((v4 nu : ℤ) : ℝ)) →
      lorCTildePMN nu j 1 = 20 * (((sigmaLMat0 ^ (j : ℕ)) nu 3 : ℤ) : ℝ) ∧
        lorCTildePMN nu j 2 = 20 * (((sigmaLMat0 ^ (j : ℕ)) nu 4 : ℤ) : ℝ) := by
    intro j v3 v4 hv3 hv4 hEq
    rwa [hv3 nu, hv4 nu]
  fin_cases k
  · refine hmn 0 ![0, 0, 0, 1, 0] ![0, 0, 0, 0, 1] (by decide) (by decide) ?_
    fin_cases nu <;> refine ⟨?_, ?_⟩ <;> dsimp [lorCTildePMN] <;>
      simp only [ht0, hm1, h0, h1, h2, h5, mul_zero, add_zero, sub_zero, zpow_zero] <;>
      (field_simp [hs3_ne]; ring_nf)
  · refine hmn 1 ![1, 1, 1, 0, 1] ![-2, -2, -2, -1, -1] (by decide) (by decide) ?_
    fin_cases nu <;> refine ⟨?_, ?_⟩ <;> dsimp [lorCTildePMN] <;>
      simp only [ht1, h1, h2, h3, h4, h7] <;>
      (field_simp [hs3_ne]; ring_nf)
  · refine hmn 2 ![0, 1, 1, 1, 0] ![-3, -5, -5, -3, -2] (by decide) (by decide) ?_
    fin_cases nu <;> refine ⟨?_, ?_⟩ <;> dsimp [lorCTildePMN] <;>
      simp only [ht2, h3, h4, h5, h6, h9] <;>
      (field_simp [hs3_ne]; ring_nf)
  · refine hmn 3 ![3, 3, 4, 2, 2] ![-9, -12, -14, -8, -6] (by decide) (by decide) ?_
    fin_cases nu <;> refine ⟨?_, ?_⟩ <;> dsimp [lorCTildePMN] <;>
      simp only [ht3, h5, h6, h7, h8, h11] <;>
      (field_simp [hs3_ne]; ring_nf)
  · refine hmn 4 ![6, 9, 9, 6, 4] ![-24, -33, -36, -22, -16] (by decide) (by decide) ?_
    fin_cases nu <;> refine ⟨?_, ?_⟩ <;> dsimp [lorCTildePMN] <;>
      simp only [ht4, h7, h8, h9, h10, h13] <;>
      (field_simp [hs3_ne]; ring_nf)

private lemma sigmaLMat_pow_col12 (k : Fin 5) (nu : Fin 5) :
    ((sigmaLMat ^ (k : ℕ)) nu 1 = (sigmaLMat ^ ((k : ℕ) + 1)) nu 0) ∧
      ((sigmaLMat ^ (k : ℕ)) nu 2 = (sigmaLMat ^ ((k : ℕ) + 2)) nu 0) := by
  have hcol1 : ∀ i : ℕ, (sigmaLMat ^ i) nu 1 = (sigmaLMat ^ (i + 1)) nu 0 := by
    intro i
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_five, sigmaLMat_eq0]
    have hM0 : sigmaLMat0 0 0 = 0 := by decide
    have hM1 : sigmaLMat0 1 0 = 1 := by decide
    have hM2 : sigmaLMat0 2 0 = 0 := by decide
    have hM3 : sigmaLMat0 3 0 = 0 := by decide
    have hM4 : sigmaLMat0 4 0 = 0 := by decide
    simp [hM0, hM1, hM2, hM3, hM4]
  have hcol2 : ∀ i : ℕ, (sigmaLMat ^ i) nu 2 = (sigmaLMat ^ (i + 1)) nu 1 := by
    intro i
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_five, sigmaLMat_eq0]
    have hM0 : sigmaLMat0 0 1 = 0 := by decide
    have hM1 : sigmaLMat0 1 1 = 0 := by decide
    have hM2 : sigmaLMat0 2 1 = 1 := by decide
    have hM3 : sigmaLMat0 3 1 = 0 := by decide
    have hM4 : sigmaLMat0 4 1 = 0 := by decide
    simp [hM0, hM1, hM2, hM3, hM4]
  exact ⟨hcol1 k.val, by rw [hcol2 k.val, hcol1 (k.val + 1)]⟩

/-- Exact closed-form formula for the `(A₂)_{-2}`-Lorentzian Coxeter orbit `σ_L^k(α)` for all
`k : ℤ` (repaired Eqs. (506–527)). -/
theorem sigmaL_zpow_eq_closed (k : ℤ) (p q l m n : ℤ) :
    a2ExtWeylRep (sigmaL ^ k) (a2ExtRootVec ![p, q, l, m, n]) =
      sigmaLClosedRootVec k p q l m n := by
  rw [a2ExtWeylRep_sigmaL_zpow, a2ExtRootVec_def]
  dsimp [sigmaLClosedRootVec]
  refine congrArg (fun c : Fin 5 → ℝ ↦ ∑ i : Fin 5, c i • a2ExtSimpleRoot i)
    (funext fun idx ↦ ?_)
  have hcast :
      (((sigmaLUnit ^ k).val *ᵥ ![p, q, l, m, n]) idx : ℝ) =
      sigmaLClosedCoeffs k p q l m n idx := by
    let u : ℤ → Fin 5 → ℝ := fun j i ↦ (((sigmaLUnit ^ j).val *ᵥ ![p, q, l, m, n]) i : ℝ)
    let v : ℤ → Fin 5 → ℝ := fun j i ↦ sigmaLClosedCoeffs j p q l m n i
    have hu : ∀ j : ℤ, u (j + 5) =
        u (j + 4) + (3 : ℝ) • u (j + 3) + (3 : ℝ) • u (j + 2) + u (j + 1) - u j := by
      intro j
      ext i
      have hr := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℤ ↦ ((M *ᵥ ![p, q, l, m, n]) i : ℝ))
        (sigmaLUnit_recurrence j)
      rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.smul_mulVec] at hr
      simp only [u, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
        Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hr ⊢
      exact hr
    have hv : ∀ j : ℤ, v (j + 5) =
        v (j + 4) + (3 : ℝ) • v (j + 3) + (3 : ℝ) • v (j + 2) + v (j + 1) - v j := by
      intro j
      ext i
      dsimp [v, sigmaLClosedCoeffs]
      have r0 := lorC_rec5 i 0 j
      have r1 := lorC_rec5 i 1 j
      have r2 := lorC_rec5 i 2 j
      have r3 := lorC_rec5 i 3 j
      have r4 := lorC_rec5 i 4 j
      linear_combination (p : ℝ) * r0 + (q : ℝ) * r1 + (l : ℝ) * r2 + (m : ℝ) * r3 + (n : ℝ) * r4
    have hinit : ∀ j : Fin 5, u (j : ℤ) = v (j : ℤ) := by
      intro j
      ext i
      dsimp [u, v, sigmaLClosedCoeffs]
      have hpow : (sigmaLUnit ^ (j : ℤ)).val = sigmaLMat ^ (j : ℕ) := by
        rw [zpow_natCast, Units.val_pow_eq_pow_val, sigmaLUnit_val]
      rw [hpow, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
      have hp0 := lorCTildePMN_small_p i ⟨j.val, by omega⟩
      have hp1 := lorCTildePMN_small_p i ⟨j.val + 1, by omega⟩
      have hp2 := lorCTildePMN_small_p i ⟨j.val + 2, by omega⟩
      have hmn := lorCTildePMN_small_mn i j
      obtain ⟨hc1, hc2⟩ := sigmaLMat_pow_col12 j i
      have c0 : lorC i 0 (j : ℤ) = ((sigmaLMat ^ (j : ℕ)) i 0 : ℝ) := by
        dsimp [lorC]; linarith
      have c1 : lorC i 1 (j : ℤ) = ((sigmaLMat ^ (j : ℕ)) i 1 : ℝ) := by
        dsimp [lorC]
        rw [show ((j : ℤ) + 1) = (((⟨j.val + 1, by omega⟩ : Fin 7) : ℕ) : ℤ) by push_cast; ring]
        rw [hp1, ← hc1]
        ring
      have c2 : lorC i 2 (j : ℤ) = ((sigmaLMat ^ (j : ℕ)) i 2 : ℝ) := by
        dsimp [lorC]
        rw [show ((j : ℤ) + 2) = (((⟨j.val + 2, by omega⟩ : Fin 7) : ℕ) : ℤ) by push_cast; ring]
        rw [hp2, ← hc2]
        ring
      have c3 : lorC i 3 (j : ℤ) = ((sigmaLMat ^ (j : ℕ)) i 3 : ℝ) := by
        dsimp [lorC]; linarith [hmn.1]
      have c4 : lorC i 4 (j : ℤ) = ((sigmaLMat ^ (j : ℕ)) i 4 : ℝ) := by
        dsimp [lorC]; linarith [hmn.2]
      rw [c0, c1, c2, c3, c4]
      simp [Int.cast_add, Int.cast_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
    exact congrFun (twoSided_orderFive_unique u v hu hv
      (hinit 0) (hinit 1) (hinit 2) (hinit 3) (hinit 4) k) idx
  exact hcast

/-! ### Exact Fibonacci identities (repaired Eqs. (514–516)) -/

private lemma lor_phi_psi_identities :
    Real.goldenRatio + Real.goldenConj = 1 ∧
      Real.goldenRatio * Real.goldenConj = -1 ∧
      (Real.goldenRatio - Real.goldenConj) ^ 2 = 5 := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  dsimp [Real.goldenRatio, Real.goldenConj]
  refine ⟨by ring, by linear_combination -hs5 / 4, by linear_combination hs5⟩

theorem lorCTilde_c0m_eq_fibSq (k : ℤ) :
    lorCTildePMN 2 k 1 = 20 * lorFib k ^ 2 := by
  obtain ⟨_, hprod, _⟩ := lor_phi_psi_identities
  have hl := lorLucas_eq_zpow (2 * k)
  have hf := lorFib_eq_div_zpow k
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hab : Real.goldenRatio ^ k * Real.goldenConj ^ k = (-1 : ℝ) ^ k := by
    rw [← mul_zpow, hprod]
  have ha2 : Real.goldenRatio ^ (2 * k) = (Real.goldenRatio ^ k) ^ 2 := by
    rw [mul_comm, zpow_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  have hb2 : Real.goldenConj ^ (2 * k) = (Real.goldenConj ^ k) ^ 2 := by
    rw [mul_comm, zpow_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  dsimp [lorCTildePMN]
  rw [hl, hf, ha2, hb2]
  have h1 : 4 * ((Real.goldenRatio ^ k) ^ 2 + (Real.goldenConj ^ k) ^ 2 - 2 * (-1 : ℝ) ^ k) =
      20 * ((Real.goldenRatio ^ k - Real.goldenConj ^ k) ^ 2 / Real.sqrt 5 ^ 2) := by
    rw [hs5]
    linear_combination 8 * hab
  calc
    4 * ((Real.goldenRatio ^ k) ^ 2 + (Real.goldenConj ^ k) ^ 2 - 2 * (-1 : ℝ) ^ k)
      = 20 * ((Real.goldenRatio ^ k - Real.goldenConj ^ k) ^ 2 / Real.sqrt 5 ^ 2) := h1
    _ = 20 * ((Real.goldenRatio ^ k - Real.goldenConj ^ k) / Real.sqrt 5) ^ 2 := by rw [div_pow]

theorem lorCTilde_c0n_eq_fib (k : ℤ) :
    lorCTildePMN 2 k 2 = 20 * (lorFib k * (lorFib k - 3 * lorFib (k + 1))) := by
  obtain ⟨hsum, hprod, _⟩ := lor_phi_psi_identities
  have hl0 := lorLucas_eq_zpow (2 * k)
  have hl1 := lorLucas_eq_zpow (2 * k + 1)
  have hf0 := lorFib_eq_div_zpow k
  have hf1 := lorFib_eq_div_zpow (k + 1)
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hgp_ne : Real.goldenRatio ≠ 0 := by positivity
  have hgc_ne : Real.goldenConj ≠ 0 := by
    intro h; rw [h, mul_zero] at hprod; norm_num at hprod
  have hab : Real.goldenRatio ^ k * Real.goldenConj ^ k = (-1 : ℝ) ^ k := by
    rw [← mul_zpow, hprod]
  have ha2 : Real.goldenRatio ^ (2 * k) = (Real.goldenRatio ^ k) ^ 2 := by
    rw [mul_comm, zpow_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  have hb2 : Real.goldenConj ^ (2 * k) = (Real.goldenConj ^ k) ^ 2 := by
    rw [mul_comm, zpow_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  have ha21 : Real.goldenRatio ^ (2 * k + 1) = (Real.goldenRatio ^ k) ^ 2 * Real.goldenRatio := by
    rw [zpow_add₀ hgp_ne, zpow_one, ha2]
  have hb21 : Real.goldenConj ^ (2 * k + 1) = (Real.goldenConj ^ k) ^ 2 * Real.goldenConj := by
    rw [zpow_add₀ hgc_ne, zpow_one, hb2]
  have ha1 : Real.goldenRatio ^ (k + 1) = Real.goldenRatio ^ k * Real.goldenRatio := by
    rw [zpow_add₀ hgp_ne, zpow_one]
  have hb1 : Real.goldenConj ^ (k + 1) = Real.goldenConj ^ k * Real.goldenConj := by
    rw [zpow_add₀ hgc_ne, zpow_one]
  dsimp [lorCTildePMN]
  rw [hl0, hl1, hf0, hf1, ha2, hb2, ha21, hb21, ha1, hb1]
  have hnum :
      (Real.goldenRatio ^ k - Real.goldenConj ^ k) *
        ((Real.goldenRatio ^ k - Real.goldenConj ^ k) -
          3 * (Real.goldenRatio ^ k * Real.goldenRatio -
            Real.goldenConj ^ k * Real.goldenConj)) =
      ((Real.goldenRatio ^ k) ^ 2 + (Real.goldenConj ^ k) ^ 2 -
        3 * ((Real.goldenRatio ^ k) ^ 2 * Real.goldenRatio +
          (Real.goldenConj ^ k) ^ 2 * Real.goldenConj) + (-1 : ℝ) ^ k) := by
    rw [← hab]
    linear_combination -3 * (Real.goldenRatio ^ k * Real.goldenConj ^ k) * hsum
  calc
    4 * ((Real.goldenRatio ^ k) ^ 2 + (Real.goldenConj ^ k) ^ 2 -
        3 * ((Real.goldenRatio ^ k) ^ 2 * Real.goldenRatio +
          (Real.goldenConj ^ k) ^ 2 * Real.goldenConj) + (-1 : ℝ) ^ k)
      = 20 * (((Real.goldenRatio ^ k - Real.goldenConj ^ k) *
          ((Real.goldenRatio ^ k - Real.goldenConj ^ k) -
            3 * (Real.goldenRatio ^ k * Real.goldenRatio -
              Real.goldenConj ^ k * Real.goldenConj))) / Real.sqrt 5 ^ 2) := by
        rw [hs5, hnum]; ring
    _ = 20 * (((Real.goldenRatio ^ k - Real.goldenConj ^ k) / Real.sqrt 5) *
          ((Real.goldenRatio ^ k - Real.goldenConj ^ k) / Real.sqrt 5 -
            3 * ((Real.goldenRatio ^ k * Real.goldenRatio -
              Real.goldenConj ^ k * Real.goldenConj) / Real.sqrt 5))) := by
        rw [show Real.sqrt 5 ^ 2 = Real.sqrt 5 * Real.sqrt 5 from sq _]; ring

theorem lorCTilde_c0p_eq_fib (k : ℤ) :
    lorCTildePMN 2 k 0 = 20 * (lorFib k * lorFib (k - 1)) := by
  obtain ⟨hsum, hprod, _⟩ := lor_phi_psi_identities
  have hl := lorLucas_eq_zpow (2 * k - 1)
  have hf0 := lorFib_eq_div_zpow k
  have hf1 := lorFib_eq_div_zpow (k - 1)
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hgp_ne : Real.goldenRatio ≠ 0 := by positivity
  have hgc_ne : Real.goldenConj ≠ 0 := by
    intro h; rw [h, mul_zero] at hprod; norm_num at hprod
  have hginv : Real.goldenRatio⁻¹ = -Real.goldenConj := by
    rw [inv_eq_of_mul_eq_one_right (by rw [mul_neg, hprod, neg_neg])]
  have hcinv : Real.goldenConj⁻¹ = -Real.goldenRatio := by
    rw [inv_eq_of_mul_eq_one_right (by rw [mul_neg, mul_comm, hprod, neg_neg])]
  have hab : Real.goldenRatio ^ k * Real.goldenConj ^ k = (-1 : ℝ) ^ k := by
    rw [← mul_zpow, hprod]
  have ha2m1 : Real.goldenRatio ^ (2 * k - 1) =
      (Real.goldenRatio ^ k) ^ 2 * Real.goldenRatio⁻¹ := by
    rw [zpow_sub₀ hgp_ne, zpow_one, mul_comm 2 k, zpow_mul,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, div_eq_mul_inv]
  have hb2m1 : Real.goldenConj ^ (2 * k - 1) =
      (Real.goldenConj ^ k) ^ 2 * Real.goldenConj⁻¹ := by
    rw [zpow_sub₀ hgc_ne, zpow_one, mul_comm 2 k, zpow_mul,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, div_eq_mul_inv]
  have ham1 : Real.goldenRatio ^ (k - 1) = Real.goldenRatio ^ k * Real.goldenRatio⁻¹ := by
    rw [zpow_sub₀ hgp_ne, zpow_one, div_eq_mul_inv]
  have hbm1 : Real.goldenConj ^ (k - 1) = Real.goldenConj ^ k * Real.goldenConj⁻¹ := by
    rw [zpow_sub₀ hgc_ne, zpow_one, div_eq_mul_inv]
  dsimp [lorCTildePMN]
  rw [hl, hf0, hf1, ha2m1, hb2m1, ham1, hbm1]
  have hnum :
      (Real.goldenRatio ^ k - Real.goldenConj ^ k) *
        (Real.goldenRatio ^ k * Real.goldenRatio⁻¹ -
          Real.goldenConj ^ k * Real.goldenConj⁻¹) =
      (Real.goldenRatio ^ k) ^ 2 * Real.goldenRatio⁻¹ +
        (Real.goldenConj ^ k) ^ 2 * Real.goldenConj⁻¹ + (-1 : ℝ) ^ k := by
    rw [hginv, hcinv, ← hab]
    linear_combination (Real.goldenRatio ^ k * Real.goldenConj ^ k) * hsum
  calc
    4 * ((Real.goldenRatio ^ k) ^ 2 * Real.goldenRatio⁻¹ +
        (Real.goldenConj ^ k) ^ 2 * Real.goldenConj⁻¹ + (-1 : ℝ) ^ k)
      = 20 * (((Real.goldenRatio ^ k - Real.goldenConj ^ k) *
          (Real.goldenRatio ^ k * Real.goldenRatio⁻¹ -
            Real.goldenConj ^ k * Real.goldenConj⁻¹)) / Real.sqrt 5 ^ 2) := by
        rw [hs5, hnum]; ring
    _ = 20 * (((Real.goldenRatio ^ k - Real.goldenConj ^ k) / Real.sqrt 5) *
          ((Real.goldenRatio ^ k * Real.goldenRatio⁻¹ -
            Real.goldenConj ^ k * Real.goldenConj⁻¹) / Real.sqrt 5)) := by
        rw [show Real.sqrt 5 ^ 2 = Real.sqrt 5 * Real.sqrt 5 from sq _]; ring

/-! ### Infinite order of `σ_L` -/

private def lorCone (v : Fin 5 → ℤ) : Prop :=
  0 ≤ v 4 ∧ v 4 ≤ v 3 ∧ v 3 ≤ v 2 ∧ v 4 ≤ v 0 ∧ v 0 ≤ v 1 ∧ 1 ≤ v 2

private lemma lorCone_step {v : Fin 5 → ℤ} (hv : lorCone v) :
    lorCone (sigmaLMat *ᵥ v) ∧ 1 ≤ (sigmaLMat *ᵥ v) 0 := by
  rcases hv with ⟨h4, h43, h32, h40, h01, h2⟩
  have hr0 : (sigmaLMat *ᵥ v) 0 = 2 * v 2 + v 3 - 2 * v 4 := by
    rw [sigmaLMat_eq]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
  have hr1 : (sigmaLMat *ᵥ v) 1 = v 0 + 2 * v 2 + v 3 - 2 * v 4 := by
    rw [sigmaLMat_eq]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
  have hr2 : (sigmaLMat *ᵥ v) 2 = v 1 + 2 * v 2 + v 3 - 2 * v 4 := by
    rw [sigmaLMat_eq]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
  have hr3 : (sigmaLMat *ᵥ v) 3 = 2 * v 2 - v 4 := by
    rw [sigmaLMat_eq]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
  have hr4 : (sigmaLMat *ᵥ v) 4 = v 2 + v 3 - v 4 := by
    rw [sigmaLMat_eq]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
  dsimp only [lorCone]
  rw [hr0, hr1, hr2, hr3, hr4]
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, by omega⟩

/-- The Lorentzian Coxeter element `σ_L = σ_{-2} σ_{-1} σ_0 σ_1 σ_2` has infinite order in
`W((A₂)_{-2})` (Eq. (529)). -/
theorem sigmaL_infinite_order : ¬IsOfFinOrder sigmaL := by
  intro hfin
  rw [isOfFinOrder_iff_pow_eq_one] at hfin
  obtain ⟨k, hk_pos, hpow⟩ := hfin
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos) with ⟨m, rfl⟩
  have hact := congrArg (fun w ↦ a2ExtWeylRep w (a2ExtRootVec ![0, 0, 1, 0, 0])) hpow
  rw [map_one, FunLike.coe_one_eq_id, id_eq, ← zpow_natCast sigmaL, a2ExtWeylRep_sigmaL_zpow,
    zpow_natCast, Units.val_pow_eq_pow_val, sigmaLUnit_val] at hact
  have hinv : ∀ n : ℕ,
      lorCone (sigmaLMat ^ (n + 1) *ᵥ ![0, 0, 1, 0, 0]) ∧
        1 ≤ (sigmaLMat ^ (n + 1) *ᵥ ![0, 0, 1, 0, 0]) 0 := by
    intro n
    induction n with
    | zero =>
      have h0 : lorCone ![0, 0, 1, 0, 0] := by dsimp [lorCone]; omega
      simpa using lorCone_step h0
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact lorCone_step ih.1
  have hpos : (1 : ℤ) ≤ (sigmaLMat ^ (m + 1) *ᵥ ![0, 0, 1, 0, 0]) 0 := (hinv m).2
  have hcoord6 := congrFun hact 6
  rw [a2ExtRootVec_apply_coords, a2ExtRootVec_apply_coords] at hcoord6
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_zero] at hcoord6
  change (((sigmaLMat ^ (m + 1) *ᵥ ![0, 0, 1, 0, 0]) 0 : ℤ) : ℝ) = 0 at hcoord6
  have hzero : (sigmaLMat ^ (m + 1) *ᵥ ![0, 0, 1, 0, 0]) 0 = 0 := by exact_mod_cast hcoord6
  omega

/-! ### Seven Case-1 counterexamples to printed Eqs. (507–524) -/

/-- Case-1 counterexample to Eq. (507): at `k = 1`, `n = 1` (`p = q = l = m = 0`), the true
scaled coefficient `20 c_{-2}^n(1)` equals `-40`, whereas printed Eq. (507) gives `-20`. -/
theorem eq507_printed_counterexample :
    lorLucas 2 - lorLucas 7 + 10 * Real.sin (2 * Real.pi * (1 : ℤ) / 3 - Real.pi / 6) +
        4 * (-1 : ℝ) ^ (1 : ℤ) ≠
      20 * ((sigmaLMat 0 4 : ℤ) : ℝ) := by
  obtain ⟨_, _, _, h2, _, _, _, _, h7, _⟩ := lorLucas_small
  have hs := lorTrig_small.2.1.2.2.2.1
  have hm04 : sigmaLMat 0 4 = -2 := by rw [sigmaLMat_eq0]; decide
  rw [hm04, h2, h7, show 2 * Real.pi * ((1 : ℤ) : ℝ) / 3 - Real.pi / 6 =
    2 * Real.pi / 3 - Real.pi / 6 by norm_num, hs]
  norm_num

/-- Case-1 counterexample to Eq. (510): at `k = 1`, `m = 1` (`p = q = l = n = 0`), the true
scaled coefficient `20 c_{-1}^m(1)` equals `20`, whereas Eq. (510) as printed evaluates to `0`. -/
theorem eq510_printed_counterexample :
    2 * lorLucas 2 + lorLucas 3 - 10 * Real.sin (2 * Real.pi * (1 : ℤ) / 3 - Real.pi / 6) ≠
      20 * ((sigmaLMat 1 3 : ℤ) : ℝ) := by
  obtain ⟨_, _, _, h2, h3, _⟩ := lorLucas_small
  have hs := lorTrig_small.2.1.2.2.2.1
  have hm13 : sigmaLMat 1 3 = 1 := by rw [sigmaLMat_eq0]; decide
  rw [hm13, h2, h3, show 2 * Real.pi * ((1 : ℤ) : ℝ) / 3 - Real.pi / 6 =
    2 * Real.pi / 3 - Real.pi / 6 by norm_num, hs]
  norm_num

/-- Case-1 counterexample to Eq. (514): at `k = 1`, `20 c_0^m(1) = 20`, whereas printed
`4 (L_2 - 2)` evaluates to `4` (missing `(-1)^k`) and printed `F_1^2` evaluates to `1` (missing
factor `20`). -/
theorem eq514_printed_counterexample :
    4 * (lorLucas 2 - 2) ≠ 20 * ((sigmaLMat 2 3 : ℤ) : ℝ) ∧
      lorFib 1 ^ 2 ≠ 20 * ((sigmaLMat 2 3 : ℤ) : ℝ) := by
  obtain ⟨_, _, _, h2, _⟩ := lorLucas_small
  have hm23 : sigmaLMat 2 3 = 1 := by rw [sigmaLMat_eq0]; decide
  have hf1 : lorFib 1 = 1 := by simpa using lorFib_natCast 1
  rw [hm23, h2, hf1]
  constructor <;> norm_num

/-- Case-1 counterexample to Eq. (515): at `k = 1`, `20 c_0^n(1) = -40`, whereas printed
`4 (L_2 - 3 L_3 + 1)` evaluates to `-32` and `F_1 F_0` (swapped from `c_0^p`) evaluates to `0`. -/
theorem eq515_printed_counterexample :
    4 * (lorLucas 2 - 3 * lorLucas 3 + 1) ≠ 20 * ((sigmaLMat 2 4 : ℤ) : ℝ) ∧
      lorFib 1 * lorFib 0 ≠ 20 * ((sigmaLMat 2 4 : ℤ) : ℝ) := by
  obtain ⟨_, _, _, h2, h3, _⟩ := lorLucas_small
  have hm24 : sigmaLMat 2 4 = -2 := by rw [sigmaLMat_eq0]; decide
  have hf0 : lorFib 0 = 0 := by simpa using lorFib_natCast 0
  have hf1 : lorFib 1 = 1 := by simpa using lorFib_natCast 1
  rw [hm24, h2, h3, hf0, hf1]
  constructor <;> norm_num

/-- Case-1 counterexample to Eq. (516): at `k = 1`, `20 c_0^p(1) = 0`, whereas printed
`4 (L_1 + 1)` evaluates to `8` and `F_1(F_1 - 3 F_2)` (swapped from `c_0^n`) evaluates to `-2`. -/
theorem eq516_printed_counterexample :
    4 * (lorLucas 1 + 1) ≠ 20 * ((sigmaLMat 2 0 : ℤ) : ℝ) ∧
      lorFib 1 * (lorFib 1 - 3 * lorFib 2) ≠ 20 * ((sigmaLMat 2 0 : ℤ) : ℝ) := by
  obtain ⟨_, _, h1, _⟩ := lorLucas_small
  have hm20 : sigmaLMat 2 0 = 0 := by rw [sigmaLMat_eq0]; decide
  have hf1 : lorFib 1 = 1 := by simpa using lorFib_natCast 1
  have hf2 : lorFib 2 = 1 := by simpa using lorFib_natCast 2
  rw [hm20, h1, hf1, hf2]
  constructor <;> norm_num

/-- Case-1 counterexample to Eq. (518): at `k = 1`, `20 c_1^m(1) = 0`, whereas Eq. (518) as
printed (with `+ π/6` instead of `- π/6`) evaluates to `-5`. -/
theorem eq518_printed_counterexample :
    4 * lorLucas 2 - lorLucas 3 +
        10 / Real.sqrt 3 * Real.cos (2 * Real.pi * (1 : ℤ) / 3 + Real.pi / 6) +
        8 * (-1 : ℝ) ^ (1 : ℤ) ≠
      20 * ((sigmaLMat 3 3 : ℤ) : ℝ) := by
  obtain ⟨_, _, _, h2, h3, _⟩ := lorLucas_small
  have hc := lorTrig_small.2.1.2.2.2.2.1
  have hm33 : sigmaLMat 3 3 = 0 := by rw [sigmaLMat_eq0]; decide
  have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
  rw [hm33, h2, h3, show 2 * Real.pi * ((1 : ℤ) : ℝ) / 3 + Real.pi / 6 =
    2 * Real.pi / 3 + Real.pi / 6 by norm_num, hc]
  field_simp [hs3_ne]
  norm_num

/-- Case-1 counterexample to Eq. (524): at `k = 1`, `20 c_2^n(1) = -20`, whereas Eq. (524) as
printed (with `- 2πk/3` instead of `+ 2πk/3`) evaluates to `-15`. -/
theorem eq524_printed_counterexample :
    -11 * lorLucas 1 +
        10 / Real.sqrt 3 * Real.cos (Real.pi / 6 - 2 * Real.pi * (1 : ℤ) / 3) +
        4 * (-1 : ℝ) ^ (1 : ℤ) ≠
      20 * ((sigmaLMat 4 4 : ℤ) : ℝ) := by
  obtain ⟨_, _, h1, _⟩ := lorLucas_small
  have hc := lorTrig_small.2.1.2.2.1
  have hm44 : sigmaLMat 4 4 = -1 := by rw [sigmaLMat_eq0]; decide
  rw [hm44, h1, show Real.pi / 6 - 2 * Real.pi * ((1 : ℤ) : ℝ) / 3 =
    -(2 * Real.pi / 3 - Real.pi / 6) by norm_num, Real.cos_neg, hc]
  norm_num

end Papers.arxiv_2307_02613

