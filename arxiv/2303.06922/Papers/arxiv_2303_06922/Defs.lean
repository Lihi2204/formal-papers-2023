module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huyile Liang, Yaling Wang, Yi Wang,
   "Analytic aspects of generalized central trinomial coefficients", arXiv:2303.06922,
   https://arxiv.org/abs/2303.06922, DOI: https://doi.org/10.1016/j.jmaa.2023.127424. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Interlacing.Basic
public import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.StieltjesMoment
public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.Combinatorics.Enumerative.CentralTrinomial
public import PaperLib.Combinatorics.Enumerative.RecursiveMatrix
public import PaperLib.Combinatorics.Riordan.Basic
public import PaperLib.Combinatorics.Riordan.Sequence
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Combinatorics.Enumerative.Catalan

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Recurrences for Generalized Central Trinomial Coefficients

Core mathematical definitions and basic identities for Huyile Liang, Yaling Wang, and Yi Wang,
*Analytic aspects of generalized central trinomial coefficients* (`arXiv:2303.06922`, JMAA 2023):

- Usual trinomial entries `trinomialEntry n k = C(n, 2k) C(2k, k)`, the infinite matrix
  `trinomialMatrix`, and the central trinomial polynomials `centralTrinomialPoly n`.
- Generalized central trinomial coefficients `genCentralTrinomial b c n`, Laurent-expansion
  triangle `genTrinomialLaurent` / `genTrinomialTriangle`, and generalized Motzkin numbers
  `genMotzkin b c n`, together with their formal generating series and three-term recurrences.
- Strict interlacing (`StrictlyInterlaces`), log-convexity (`IsLogConvex`), Stieltjes moment
  sequences (`IsStieltjesMoment`), and NICE polynomial matrices (`IsNicePoly`, `IsNiceFinMatrix`,
  `IsNiceMatrix`).
-/

public section

namespace Papers.arxiv_2303_06922

open scoped BigOperators Nat PowerSeries
open Polynomial

/-! ### 1. Usual Central Trinomial Entries, Matrix, and Polynomials -/

/-- The `(n, k)`-entry `T(n, k) = C(n, 2k) C(2k, k) = n! / (k! k! (n - 2k)!)` of the central
trinomial triangle (`main.tex` Eq. (1.1)). -/
def trinomialEntry (n k : ℕ) : ℕ :=
  n.choose (2 * k) * (2 * k).choose k

/-- Definitional unfolding of `trinomialEntry`. -/
theorem trinomialEntry_def (n k : ℕ) :
    trinomialEntry n k = n.choose (2 * k) * (2 * k).choose k := by
  rw [trinomialEntry]

@[simp]
theorem trinomialEntry_zero_right (n : ℕ) : trinomialEntry n 0 = 1 := by
  simp [trinomialEntry]

@[simp]
theorem trinomialEntry_zero_left (k : ℕ) : trinomialEntry 0 k = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp [trinomialEntry]
  | succ k => simp [trinomialEntry, Nat.choose_eq_zero_of_lt (show 0 < 2 * (k + 1) by omega)]

/-- `trinomialEntry n k = 0` whenever `n < 2 * k`. -/
theorem trinomialEntry_eq_zero_of_lt {n k : ℕ} (h : n < 2 * k) : trinomialEntry n k = 0 := by
  simp [trinomialEntry, Nat.choose_eq_zero_of_lt h]

/-- `trinomialEntry n k > 0` whenever `2 * k ≤ n`. -/
theorem trinomialEntry_pos_of_le {n k : ℕ} (h : 2 * k ≤ n) : 0 < trinomialEntry n k :=
  Nat.mul_pos (Nat.choose_pos h) (Nat.choose_pos (by omega))

/-- Factorial identity `k! * k! * (n - 2k)! * T(n, k) = n!` for `2 * k ≤ n` (`main.tex` (1.1)). -/
theorem factorial_mul_trinomialEntry {n k : ℕ} (h : 2 * k ≤ n) :
    k ! * k ! * (n - 2 * k)! * trinomialEntry n k = n ! := by
  have h1 : (2 * k).choose k * k ! * k ! = (2 * k)! := by
    simpa [two_mul, Nat.add_sub_cancel] using Nat.choose_mul_factorial_mul_factorial
      (show k ≤ 2 * k by omega)
  have h2 : n.choose (2 * k) * ((2 * k)! * (n - 2 * k)!) = n ! := by
    simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial h
  calc
    k ! * k ! * (n - 2 * k)! * trinomialEntry n k
        = n.choose (2 * k) * (((2 * k).choose k * k ! * k !) * (n - 2 * k)!) := by
          rw [trinomialEntry_def]; ring
    _ = n.choose (2 * k) * ((2 * k)! * (n - 2 * k)!) := by rw [h1]
    _ = n ! := h2

/-- Real factorial formula `T(n, k) = n! / (k! k! (n - 2k)!)` for `2 * k ≤ n`. -/
theorem trinomialEntry_cast_eq_div {n k : ℕ} (h : 2 * k ≤ n) :
    (trinomialEntry n k : ℝ) = (n ! : ℝ) / ((k ! : ℝ) * (k ! : ℝ) * ((n - 2 * k)! : ℝ)) := by
  have hden : (k ! : ℝ) * (k ! : ℝ) * ((n - 2 * k)! : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hden]
  have hnat : (trinomialEntry n k : ℝ) * ((k ! : ℝ) * (k ! : ℝ) * ((n - 2 * k)! : ℝ)) =
      ((k ! * k ! * (n - 2 * k)! * trinomialEntry n k : ℕ) : ℝ) := by
    push_cast; ring
  rw [hnat, factorial_mul_trinomialEntry h]

/-- Row sum identity `∑_{k=0}^{⌊n/2⌋} T(n, k) = T_n` linking `trinomialEntry` to
`Nat.centralTrinomial`. -/
theorem sum_trinomialEntry_eq_centralTrinomial (n : ℕ) :
    ∑ k ∈ Finset.range (n / 2 + 1), trinomialEntry n k = Nat.centralTrinomial n := by
  simpa [trinomialEntry] using (Nat.centralTrinomial_eq_sum_choose n).symm

/-- The infinite matrix `T = [T(n, k)]_{n, k ≥ 0}` of central trinomial entries (`main.tex` (2.1)).
-/
def trinomialMatrix : Matrix ℕ ℕ ℝ :=
  Matrix.of fun n k ↦ (trinomialEntry n k : ℝ)

/-- Definitional unfolding of `trinomialMatrix`. -/
theorem trinomialMatrix_def :
    trinomialMatrix = Matrix.of fun n k ↦ (trinomialEntry n k : ℝ) := by
  rw [trinomialMatrix]

@[simp]
theorem trinomialMatrix_apply (n k : ℕ) : trinomialMatrix n k = (trinomialEntry n k : ℝ) := by
  rw [trinomialMatrix]; rfl

/-- The `n`-th central trinomial polynomial `\mathscr{T}_n(x) = ∑_{k=0}^{⌊n/2⌋} T(n, k) x^k`
(`main.tex` §2). -/
noncomputable def centralTrinomialPoly (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n / 2 + 1), C (trinomialEntry n k : ℝ) * X ^ k

/-- Definitional unfolding of `centralTrinomialPoly`. -/
theorem centralTrinomialPoly_def (n : ℕ) :
    centralTrinomialPoly n =
      ∑ k ∈ Finset.range (n / 2 + 1), C (trinomialEntry n k : ℝ) * X ^ k := by
  rw [centralTrinomialPoly]

@[simp]
theorem coeff_centralTrinomialPoly (n k : ℕ) :
    (centralTrinomialPoly n).coeff k = (trinomialEntry n k : ℝ) := by
  rw [centralTrinomialPoly]
  change (lcoeff ℝ k) (∑ j ∈ Finset.range (n / 2 + 1), C (trinomialEntry n j : ℝ) * X ^ j) = _
  rw [map_sum]
  simp only [lcoeff_apply, coeff_C_mul_X_pow]
  by_cases hk : k ∈ Finset.range (n / 2 + 1)
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro h; exact absurd hk h
  · rw [Finset.sum_eq_zero]
    · have hlt : n < 2 * k := by simp only [Finset.mem_range] at hk; omega
      simp [trinomialEntry_eq_zero_of_lt hlt]
    · intro j hj
      have hjk : k ≠ j := fun h ↦ hk (h ▸ hj)
      simp [hjk]

theorem eval_centralTrinomialPoly (n : ℕ) (x : ℝ) :
    (centralTrinomialPoly n).eval x =
      ∑ k ∈ Finset.range (n / 2 + 1), (trinomialEntry n k : ℝ) * x ^ k := by
  rw [centralTrinomialPoly]
  change (evalRingHom x) (∑ k ∈ Finset.range (n / 2 + 1), C (trinomialEntry n k : ℝ) * X ^ k) = _
  rw [map_sum]
  simp

@[simp]
theorem eval_zero_centralTrinomialPoly (n : ℕ) : (centralTrinomialPoly n).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_centralTrinomialPoly, trinomialEntry_zero_right,
    Nat.cast_one]

@[simp]
theorem eval_one_centralTrinomialPoly (n : ℕ) :
    (centralTrinomialPoly n).eval 1 = (Nat.centralTrinomial n : ℝ) := by
  rw [eval_centralTrinomialPoly]
  simp only [one_pow, mul_one, ← Nat.cast_sum, sum_trinomialEntry_eq_centralTrinomial]

theorem natDegree_centralTrinomialPoly (n : ℕ) : (centralTrinomialPoly n).natDegree = n / 2 := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_centralTrinomialPoly, trinomialEntry_eq_zero_of_lt (by omega), Nat.cast_zero]
  · apply le_natDegree_of_ne_zero
    rw [coeff_centralTrinomialPoly]
    exact Nat.cast_ne_zero.mpr (trinomialEntry_pos_of_le (by omega)).ne'

theorem leadingCoeff_centralTrinomialPoly_pos (n : ℕ) :
    0 < (centralTrinomialPoly n).leadingCoeff := by
  rw [leadingCoeff, natDegree_centralTrinomialPoly, coeff_centralTrinomialPoly]
  exact Nat.cast_pos.mpr (trinomialEntry_pos_of_le (by omega))

theorem centralTrinomialPoly_ne_zero (n : ℕ) : centralTrinomialPoly n ≠ 0 :=
  leadingCoeff_ne_zero.mp (leadingCoeff_centralTrinomialPoly_pos n).ne'

theorem coeff_centralTrinomialPoly_nonneg (n k : ℕ) : 0 ≤ (centralTrinomialPoly n).coeff k := by
  rw [coeff_centralTrinomialPoly]; exact Nat.cast_nonneg _

@[simp]
theorem centralTrinomialPoly_zero : centralTrinomialPoly 0 = 1 := by
  ext k; simp [coeff_centralTrinomialPoly, coeff_one]

@[simp]
theorem centralTrinomialPoly_one : centralTrinomialPoly 1 = 1 := by
  ext k
  rw [coeff_centralTrinomialPoly, coeff_one]
  cases k with
  | zero => simp
  | succ k => simp [trinomialEntry_eq_zero_of_lt (show 1 < 2 * (k + 1) by omega)]

theorem centralTrinomialPoly_two : centralTrinomialPoly 2 = 1 + C 2 * X := by
  ext k
  rw [coeff_centralTrinomialPoly]
  match k with
  | 0 => simp
  | 1 => simp [trinomialEntry, coeff_one]
  | k + 2 =>
    rw [trinomialEntry_eq_zero_of_lt (by omega), Nat.cast_zero, coeff_add, coeff_one,
      coeff_C_mul_X]
    simp

theorem centralTrinomialPoly_three : centralTrinomialPoly 3 = 1 + C 6 * X := by
  ext k
  rw [coeff_centralTrinomialPoly]
  match k with
  | 0 => simp
  | 1 => simp [trinomialEntry, coeff_one]
  | k + 2 =>
    rw [trinomialEntry_eq_zero_of_lt (by omega), Nat.cast_zero, coeff_add, coeff_one,
      coeff_C_mul_X]
    simp

/-! ### 2. Generalized Central Trinomial Coefficients, Laurent Triangle, and Motzkin Numbers -/

section Generalized

variable {R : Type*} [CommRing R]

/-- The generalized central trinomial coefficient `T_n(b, c)`, defined as the coefficient of `X^n`
in `(X^2 + b X + c)^n` (`main.tex` §1). -/
noncomputable def genCentralTrinomial (b c : R) (n : ℕ) : R :=
  ((X ^ 2 + C b * X + C c : R[X]) ^ n).coeff n

/-- Definitional unfolding of `genCentralTrinomial`. -/
theorem genCentralTrinomial_def (b c : R) (n : ℕ) :
    genCentralTrinomial b c n = ((X ^ 2 + C b * X + C c : R[X]) ^ n).coeff n := by
  rw [genCentralTrinomial]

/-- The `(n, k)`-entry `T_{n, k}(b, c)` of the Laurent expansion `(x + b + c/x)^n = ∑ T_{n,k} x^k`
for `k : ℤ`, computed as the coefficient of `X^(n + k)` in `(X^2 + b X + c)^n` (`main.tex` (3.1)).
-/
noncomputable def genTrinomialLaurent (b c : R) (n : ℕ) (k : ℤ) : R :=
  if 0 ≤ (n : ℤ) + k then ((X ^ 2 + C b * X + C c : R[X]) ^ n).coeff ((n : ℤ) + k).toNat else 0

/-- Definitional unfolding of `genTrinomialLaurent`. -/
theorem genTrinomialLaurent_def (b c : R) (n : ℕ) (k : ℤ) :
    genTrinomialLaurent b c n k =
      if 0 ≤ (n : ℤ) + k then ((X ^ 2 + C b * X + C c : R[X]) ^ n).coeff ((n : ℤ) + k).toNat
      else 0 := by
  rw [genTrinomialLaurent]

/-- The nonnegative-column lower triangular matrix `T^+(b, c) = [T_{n, k}(b, c)]_{n, k ≥ 0}`
(`main.tex` (3.3)). -/
noncomputable def genTrinomialTriangle (b c : R) (n k : ℕ) : R :=
  ((X ^ 2 + C b * X + C c : R[X]) ^ n).coeff (n + k)

/-- Definitional unfolding of `genTrinomialTriangle`. -/
theorem genTrinomialTriangle_def (b c : R) (n k : ℕ) :
    genTrinomialTriangle b c n k = ((X ^ 2 + C b * X + C c : R[X]) ^ n).coeff (n + k) := by
  rw [genTrinomialTriangle]

@[simp]
theorem genTrinomialLaurent_natCast (b c : R) (n k : ℕ) :
    genTrinomialLaurent b c n (k : ℤ) = genTrinomialTriangle b c n k := by
  have h : (0 : ℤ) ≤ (n : ℤ) + (k : ℤ) := by positivity
  rw [genTrinomialLaurent, genTrinomialTriangle, ite_eq_left h]
  congr 1

@[simp]
theorem genTrinomialTriangle_zero_right (b c : R) (n : ℕ) :
    genTrinomialTriangle b c n 0 = genCentralTrinomial b c n := by
  simp [genTrinomialTriangle, genCentralTrinomial]

@[simp]
theorem genTrinomialLaurent_zero_right (b c : R) (n : ℕ) :
    genTrinomialLaurent b c n 0 = genCentralTrinomial b c n := by
  simpa using genTrinomialLaurent_natCast b c n 0

@[simp]
theorem genTrinomialTriangle_zero_left (b c : R) (k : ℕ) :
    genTrinomialTriangle b c 0 k = if k = 0 then 1 else 0 := by
  simp [genTrinomialTriangle, coeff_one]

@[simp]
theorem genCentralTrinomial_zero (b c : R) : genCentralTrinomial b c 0 = 1 := by
  simp [genCentralTrinomial]

@[simp]
theorem genCentralTrinomial_one (b c : R) : genCentralTrinomial b c 1 = b := by
  simp [genCentralTrinomial]

theorem genCentralTrinomial_two (b c : R) : genCentralTrinomial b c 2 = b ^ 2 + 2 * c := by
  rw [genCentralTrinomial, pow_two]
  have h : (X ^ 2 + C b * X + C c : R[X]) * (X ^ 2 + C b * X + C c) =
      X ^ 4 + C (2 * b) * X ^ 3 + C (b ^ 2 + 2 * c) * X ^ 2 + C (2 * b * c) * X + C (c ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  rw [h]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

theorem genCentralTrinomial_three (b c : R) :
    genCentralTrinomial b c 3 = b ^ 3 + 6 * b * c := by
  rw [genCentralTrinomial]
  have h : (X ^ 2 + C b * X + C c : R[X]) ^ 3 =
      X ^ 6 + C (3 * b) * X ^ 5 + C (3 * b ^ 2 + 3 * c) * X ^ 4 +
        C (b ^ 3 + 6 * b * c) * X ^ 3 + C (3 * b ^ 2 * c + 3 * c ^ 2) * X ^ 2 +
        C (3 * b * c ^ 2) * X + C (c ^ 3) := by
    simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  rw [h]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

/-- Functoriality of `genTrinomialTriangle` under ring homomorphisms. -/
theorem map_genTrinomialTriangle {S : Type*} [CommRing S] (f : R →+* S) (b c : R) (n k : ℕ) :
    f (genTrinomialTriangle b c n k) = genTrinomialTriangle (f b) (f c) n k := by
  rw [genTrinomialTriangle, genTrinomialTriangle, ← coeff_map, Polynomial.map_pow]
  simp

/-- Functoriality of `genCentralTrinomial` under ring homomorphisms. -/
theorem map_genCentralTrinomial {S : Type*} [CommRing S] (f : R →+* S) (b c : R) (n : ℕ) :
    f (genCentralTrinomial b c n) = genCentralTrinomial (f b) (f c) n := by
  simpa [genTrinomialTriangle_zero_right] using map_genTrinomialTriangle f b c n 0

/-- Lower-triangular vanishing `T_{n, k}(b, c) = 0` for `n < k`. -/
theorem genTrinomialTriangle_eq_zero_of_lt (b c : R) {n k : ℕ} (h : n < k) :
    genTrinomialTriangle b c n k = 0 := by
  rw [genTrinomialTriangle]
  apply coeff_eq_zero_of_natDegree_lt
  have hd : (X ^ 2 + C b * X + C c : R[X]).natDegree ≤ 2 := by
    compute_degree!
  calc ((X ^ 2 + C b * X + C c : R[X]) ^ n).natDegree
      ≤ n * (X ^ 2 + C b * X + C c : R[X]).natDegree := natDegree_pow_le
    _ ≤ n * 2 := Nat.mul_le_mul_left n hd
    _ < n + k := by omega

/-- Trinomial expansion of `(X^2 + b X + c)^n` at coefficient `m`. -/
private lemma coeff_quad_pow (b c : R) (n m : ℕ) :
    ((X ^ 2 + C b * X + C c : R[X]) ^ n).coeff m =
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r : R) * b ^ (n - r) *
          ∑ j ∈ Finset.range (r + 1),
            if n + r - 2 * j = m then (r.choose j : R) * c ^ j else 0 := by
  have h1 : (X ^ 2 + C b * X + C c : R[X]) ^ n =
      ((X ^ 2 + C c) + C b * X) ^ n := by ring
  rw [h1, add_pow]
  change (lcoeff R m) (∑ r ∈ Finset.range (n + 1),
    (X ^ 2 + C c : R[X]) ^ r * (C b * X) ^ (n - r) * (n.choose r : R[X])) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [lcoeff_apply]
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have h2 : (X ^ 2 + C c : R[X]) ^ r * (C b * X) ^ (n - r) * (n.choose r : R[X]) =
      C ((n.choose r : R) * b ^ (n - r)) *
        ∑ j ∈ Finset.range (r + 1), C ((r.choose j : R) * c ^ j) * X ^ (n + r - 2 * j) := by
    rw [add_comm (X ^ 2) (C c), add_pow, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp : 2 * (r - j) + (n - r) = n + r - 2 * j := by omega
    rw [mul_pow, ← C_pow, ← C_pow, ← pow_mul, ← C_eq_natCast, ← C_eq_natCast]
    calc (C (c ^ j) * X ^ (2 * (r - j)) * C (r.choose j : R)) * (C (b ^ (n - r)) * X ^ (n - r)) *
          C (n.choose r : R)
        = C ((n.choose r : R) * b ^ (n - r)) *
            (C ((r.choose j : R) * c ^ j) * (X ^ (2 * (r - j)) * X ^ (n - r))) := by
          simp only [map_mul]; ring
      _ = C ((n.choose r : R) * b ^ (n - r)) *
            (C ((r.choose j : R) * c ^ j) * X ^ (n + r - 2 * j)) := by
          rw [← pow_add, hexp]
  rw [h2, coeff_C_mul]
  congr 1
  change (lcoeff R m) (∑ j ∈ Finset.range (r + 1),
    C ((r.choose j : R) * c ^ j) * X ^ (n + r - 2 * j)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lcoeff_apply, coeff_C_mul_X_pow]
  simp only [eq_comm]

/-- Explicit summation formula for `T_{n, k}(b, c)` (`main.tex` (3.2)):
`T_{n, k}(b, c) = ∑_{j=0}^{⌊(n-k)/2⌋} C(n, k + 2j) C(k + 2j, j) b^{n - k - 2j} c^j`. -/
theorem genTrinomialTriangle_eq_sum (b c : R) (n k : ℕ) :
    genTrinomialTriangle b c n k =
      ∑ j ∈ Finset.range ((n - k) / 2 + 1),
        (n.choose (k + 2 * j) * (k + 2 * j).choose j : R) * b ^ (n - k - 2 * j) * c ^ j := by
  by_cases hkn : k ≤ n
  · rw [genTrinomialTriangle, coeff_quad_pow]
    have hinner : ∀ r ∈ Finset.range (n + 1),
        (n.choose r : R) * b ^ (n - r) *
          (∑ j ∈ Finset.range (r + 1),
            if n + r - 2 * j = n + k then (r.choose j : R) * c ^ j else 0) =
          if k ≤ r ∧ (r - k) % 2 = 0 then
            (n.choose r * r.choose ((r - k) / 2) : R) * b ^ (n - r) * c ^ ((r - k) / 2)
          else 0 := by
      intro r hr
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      by_cases hcond : k ≤ r ∧ (r - k) % 2 = 0
      · rw [ite_eq_left hcond]
        have hjmem : (r - k) / 2 ∈ Finset.range (r + 1) := by
          rw [Finset.mem_range]; omega
        rw [Finset.sum_eq_single ((r - k) / 2)]
        · rw [ite_eq_left (by omega)]; ring
        · intro j hj hne
          have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [ite_eq_right]; omega
        · intro h; exact absurd hjmem h
      · rw [ite_eq_right hcond, Finset.sum_eq_zero, mul_zero]
        intro j hj
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [ite_eq_right]; omega
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun j _ ↦ k + 2 * j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, by omega, by omega⟩
    · intro j₁ _ j₂ _ heq; omega
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      refine ⟨(r - k) / 2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      have h1 : (k + 2 * j - k) / 2 = j := by omega
      have h2 : n - (k + 2 * j) = n - k - 2 * j := by omega
      rw [h1, h2]
  · rw [genTrinomialTriangle_eq_zero_of_lt b c (by omega)]
    have hsub : n - k = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [hsub]
    simp [Nat.choose_eq_zero_of_lt (show n < k by omega)]

/-- Explicit summation formula for `T_n(b, c)` (`main.tex` (1.2)). -/
theorem genCentralTrinomial_eq_sum (b c : R) (n : ℕ) :
    genCentralTrinomial b c n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (trinomialEntry n k : R) * b ^ (n - 2 * k) * c ^ k := by
  simpa [genTrinomialTriangle_zero_right, trinomialEntry] using
    genTrinomialTriangle_eq_sum b c n 0

/-- Bridge: `T_n(1, 1) = Nat.centralTrinomial n`. -/
theorem genCentralTrinomial_one_one (n : ℕ) :
    genCentralTrinomial (1 : R) 1 n = (Nat.centralTrinomial n : R) := by
  rw [genCentralTrinomial_eq_sum, ← sum_trinomialEntry_eq_centralTrinomial]
  simp

/-- Bridge: `eval x (centralTrinomialPoly n) = T_n(1, x)`. -/
theorem eval_centralTrinomialPoly_eq_genCentralTrinomial (n : ℕ) (x : ℝ) :
    (centralTrinomialPoly n).eval x = genCentralTrinomial 1 x n := by
  rw [eval_centralTrinomialPoly, genCentralTrinomial_eq_sum]
  simp

/-- Symmetry `T_{n, -k}(b, c) = c^k T_{n, k}(b, c)` (`main.tex` §3). -/
theorem genTrinomialLaurent_neg (b c : R) (n k : ℕ) :
    genTrinomialLaurent b c n (-(k : ℤ)) = c ^ k * genTrinomialTriangle b c n k := by
  by_cases hkn : k ≤ n
  · have hnn : (0 : ℤ) ≤ (n : ℤ) + (-(k : ℤ)) := by omega
    have hto : ((n : ℤ) + (-(k : ℤ))).toNat = n - k := by omega
    rw [genTrinomialLaurent, ite_eq_left hnn, hto, coeff_quad_pow, genTrinomialTriangle_eq_sum]
    have hinner : ∀ r ∈ Finset.range (n + 1),
        (n.choose r : R) * b ^ (n - r) *
          (∑ j ∈ Finset.range (r + 1),
            if n + r - 2 * j = n - k then (r.choose j : R) * c ^ j else 0) =
          if k ≤ r ∧ (r - k) % 2 = 0 then
            (n.choose r * r.choose ((r + k) / 2) : R) * b ^ (n - r) * c ^ ((r + k) / 2)
          else 0 := by
      intro r hr
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      by_cases hcond : k ≤ r ∧ (r - k) % 2 = 0
      · rw [ite_eq_left hcond]
        have hjmem : (r + k) / 2 ∈ Finset.range (r + 1) := by
          rw [Finset.mem_range]; omega
        rw [Finset.sum_eq_single ((r + k) / 2)]
        · rw [ite_eq_left (by omega)]; ring
        · intro j hj hne
          have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [ite_eq_right]; omega
        · intro h; exact absurd hjmem h
      · rw [ite_eq_right hcond, Finset.sum_eq_zero, mul_zero]
        intro j hj
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [ite_eq_right]; omega
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun j _ ↦ k + 2 * j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, by omega, by omega⟩
    · intro j₁ _ j₂ _ heq; omega
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      refine ⟨(r - k) / 2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      have h1 : (k + 2 * j + k) / 2 = k + j := by omega
      have h2 : n - (k + 2 * j) = n - k - 2 * j := by omega
      have hsym : (k + 2 * j).choose (k + j) = (k + 2 * j).choose j := by
        rw [← Nat.choose_symm (show j ≤ k + 2 * j by omega)]
        congr 1; omega
      rw [h1, h2, hsym, pow_add]; ring
  · have hlt : n < k := by omega
    have hneg : ¬ (0 : ℤ) ≤ (n : ℤ) + (-(k : ℤ)) := by omega
    rw [genTrinomialLaurent, ite_eq_right hneg, genTrinomialTriangle_eq_zero_of_lt b c hlt,
      mul_zero]

/-- Column-0 recurrence `T_{n+1, 0}(b, c) = b T_{n, 0}(b, c) + 2 c T_{n, 1}(b, c)`
(`main.tex` (3.12)). -/
theorem genTrinomialTriangle_succ_zero (b c : R) (n : ℕ) :
    genTrinomialTriangle b c (n + 1) 0 =
      b * genTrinomialTriangle b c n 0 + 2 * c * genTrinomialTriangle b c n 1 := by
  rw [genTrinomialTriangle, pow_succ, add_zero]
  set P : R[X] := (X ^ 2 + C b * X + C c) ^ n
  have hmul : P * (X ^ 2 + C b * X + C c) =
      P * X ^ 2 + C b * (P * X) + C c * P := by ring
  rw [hmul, coeff_add, coeff_add, coeff_mul_X_pow', coeff_C_mul, coeff_mul_X, coeff_C_mul]
  cases n with
  | zero =>
    have hP : P = 1 := pow_zero _
    simp [hP, genTrinomialTriangle, coeff_one]
  | succ m =>
    have hle : 2 ≤ m + 1 + 1 := by omega
    rw [ite_eq_left hle, show m + 1 + 1 - 2 = m by omega]
    have hneg1 : P.coeff m = c * genTrinomialTriangle b c (m + 1) 1 := by
      have hsym := genTrinomialLaurent_neg b c (m + 1) 1
      have hnn : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) + (-(1 : ℕ) : ℤ) := by omega
      have hto : (((m + 1 : ℕ) : ℤ) + (-(1 : ℕ) : ℤ)).toNat = m := by omega
      rw [genTrinomialLaurent, ite_eq_left hnn, hto, pow_one] at hsym
      exact hsym
    rw [hneg1]
    simp only [genTrinomialTriangle, add_zero, P]
    ring

/-- Interior recurrence
`T_{n+1, k+1}(b, c) = T_{n, k}(b, c) + b T_{n, k+1}(b, c) + c T_{n, k+2}(b, c)`
(`main.tex` (3.13)). -/
theorem genTrinomialTriangle_succ_succ (b c : R) (n k : ℕ) :
    genTrinomialTriangle b c (n + 1) (k + 1) =
      genTrinomialTriangle b c n k + b * genTrinomialTriangle b c n (k + 1) +
        c * genTrinomialTriangle b c n (k + 2) := by
  rw [genTrinomialTriangle, pow_succ]
  set P : R[X] := (X ^ 2 + C b * X + C c) ^ n
  have hmul : P * (X ^ 2 + C b * X + C c) =
      P * X ^ 2 + C b * (P * X) + C c * P := by ring
  rw [hmul, coeff_add, coeff_add, coeff_mul_X_pow', coeff_C_mul,
    show n + 1 + (k + 1) = (n + k + 1) + 1 by omega, coeff_mul_X, coeff_C_mul]
  have hle : 2 ≤ n + k + 1 + 1 := by omega
  rw [ite_eq_left hle, show n + k + 1 + 1 - 2 = n + k by omega]
  simp only [genTrinomialTriangle, P]
  rw [show n + k + 1 = n + (k + 1) by omega, show n + (k + 1) + 1 = n + (k + 2) by omega]

/-- Derivative-coefficient recurrence for `(X^2 + b X + c)^n` giving Eq. (1.4):
`(n + 2) T_{n+2}(b, c) = (2n + 3) b T_{n+1}(b, c) - (n + 1)(b^2 - 4c) T_n(b, c)`. -/
theorem genCentralTrinomial_recurrence (b c : R) (n : ℕ) :
    ((n + 2 : ℕ) : R) * genCentralTrinomial b c (n + 2) =
      ((2 * n + 3 : ℕ) : R) * b * genCentralTrinomial b c (n + 1) -
        ((n + 1 : ℕ) : R) * (b ^ 2 - 4 * c) * genCentralTrinomial b c n := by
  set Q : R[X] := X ^ 2 + C b * X + C c
  have hQ' : derivative Q = C 2 * X + C b := by
    simp [Q, derivative_add, derivative_mul, derivative_pow]
  have halg : (C 2 * X ^ 2 + C b * X : R[X]) = C 2 * Q - C b * X - C (2 * c) := by
    simp only [Q, map_mul, map_ofNat]; ring
  have hderiv2 : X * derivative (Q ^ (n + 1)) =
      C ((n + 1 : ℕ) : R) * (C 2 * Q - C b * X - C (2 * c)) * Q ^ n := by
    rw [derivative_pow, hQ', Nat.add_sub_cancel]
    have hstep : X * (C ((n + 1 : ℕ) : R) * Q ^ n * (C 2 * X + C b)) =
        C ((n + 1 : ℕ) : R) * (C 2 * X ^ 2 + C b * X) * Q ^ n := by ring
    rw [hstep, halg]
  have hcoeffA : (X * derivative (Q ^ (n + 1))).coeff (n + 2) =
      ((n + 2 : ℕ) : R) * genTrinomialTriangle b c (n + 1) 1 := by
    rw [coeff_X_mul, coeff_derivative, show n + 1 + 1 = n + 2 by omega]
    simp only [genTrinomialTriangle, Q]
    push_cast; ring
  have hcoeffB : (C ((n + 1 : ℕ) : R) * (C 2 * Q - C b * X - C (2 * c)) * Q ^ n).coeff (n + 2) =
      ((n + 1 : ℕ) : R) * (2 * genTrinomialTriangle b c (n + 1) 1 -
        b * genTrinomialTriangle b c n 1 - 2 * c * genTrinomialTriangle b c n 2) := by
    have hmul : C ((n + 1 : ℕ) : R) * (C 2 * Q - C b * X - C (2 * c)) * Q ^ n =
        C ((n + 1 : ℕ) : R) * (C 2 * Q ^ (n + 1) - C b * (X * Q ^ n) - C (2 * c) * Q ^ n) := by
      rw [pow_succ]; ring
    rw [hmul, coeff_C_mul, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_mul,
      coeff_C_mul]
    simp only [genTrinomialTriangle, Q]
  have hrel1 : ((n + 2 : ℕ) : R) * genTrinomialTriangle b c (n + 1) 1 =
      ((n + 1 : ℕ) : R) * (2 * genTrinomialTriangle b c (n + 1) 1 -
        b * genTrinomialTriangle b c n 1 - 2 * c * genTrinomialTriangle b c n 2) := by
    rw [← hcoeffA, hderiv2, hcoeffB]
  have h312_n := genTrinomialTriangle_succ_zero b c n
  have h312_s := genTrinomialTriangle_succ_zero b c (n + 1)
  have h313_0 := genTrinomialTriangle_succ_succ b c n 0
  simp only [genTrinomialTriangle_zero_right, zero_add] at h312_n h312_s h313_0
  have hrel2 : ((n + 2 : ℕ) : R) * genTrinomialTriangle b c (n + 1) 1 =
      ((n + 1 : ℕ) : R) * (2 * genCentralTrinomial b c n + b * genTrinomialTriangle b c n 1) := by
    have hc2 : 2 * c * genTrinomialTriangle b c n 2 =
        2 * genTrinomialTriangle b c (n + 1) 1 - 2 * genCentralTrinomial b c n -
          2 * b * genTrinomialTriangle b c n 1 := by
      linear_combination -2 * h313_0
    rw [hc2] at hrel1
    linear_combination hrel1
  have hcast : ((2 * n + 3 : ℕ) : R) = ((n + 2 : ℕ) : R) + ((n + 1 : ℕ) : R) := by
    push_cast; ring
  rw [hcast]
  linear_combination ((n + 2 : ℕ) : R) * h312_s + 2 * c * hrel2 -
    ((n + 1 : ℕ) : R) * b * h312_n

/-- Recurrence for the central trinomial polynomials (`main.tex` (2.2)):
`(n + 2) \mathscr{T}_{n+2}(x) = (2n + 3) \mathscr{T}_{n+1}(x) + (n + 1)(4x - 1) \mathscr{T}_n(x)`.
-/
theorem centralTrinomialPoly_recurrence (n : ℕ) :
    C ((n + 2 : ℕ) : ℝ) * centralTrinomialPoly (n + 2) =
      C ((2 * n + 3 : ℕ) : ℝ) * centralTrinomialPoly (n + 1) +
        C ((n + 1 : ℕ) : ℝ) * (C 4 * X - 1) * centralTrinomialPoly n := by
  apply Polynomial.funext
  intro x
  simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one,
    eval_centralTrinomialPoly_eq_genCentralTrinomial]
  have h := genCentralTrinomial_recurrence (1 : ℝ) x n
  linear_combination h

/-- Recurrence for the usual central trinomial coefficients (`main.tex` (2.3)):
`(n + 2) T_{n+2} = (2n + 3) T_{n+1} + 3 (n + 1) T_n`. -/
theorem centralTrinomial_recurrence (n : ℕ) :
    (n + 2) * Nat.centralTrinomial (n + 2) =
      (2 * n + 3) * Nat.centralTrinomial (n + 1) + 3 * (n + 1) * Nat.centralTrinomial n := by
  have h := genCentralTrinomial_recurrence (1 : ℤ) 1 n
  simp only [genCentralTrinomial_one_one] at h
  zify
  push_cast at h ⊢
  linarith

/-- The generalized Motzkin number `M_n(b, c)` (`main.tex` (3.10)):
`M_n(b, c) = ∑_{k=0}^{⌊n/2⌋} C(n, 2k) C_k b^{n - 2k} c^k` where `C_k = catalan k` is the `k`-th
Catalan number. -/
def genMotzkin (b c : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n / 2 + 1),
    (n.choose (2 * k) * catalan k : R) * b ^ (n - 2 * k) * c ^ k

/-- Definitional unfolding of `genMotzkin`. -/
theorem genMotzkin_def (b c : R) (n : ℕ) :
    genMotzkin b c n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (n.choose (2 * k) * catalan k : R) * b ^ (n - 2 * k) * c ^ k := by
  rw [genMotzkin]

@[simp]
theorem genMotzkin_zero (b c : R) : genMotzkin b c 0 = 1 := by
  simp [genMotzkin]

@[simp]
theorem genMotzkin_one (b c : R) : genMotzkin b c 1 = b := by
  simp [genMotzkin]

theorem genMotzkin_two (b c : R) : genMotzkin b c 2 = b ^ 2 + c := by
  rw [genMotzkin]
  rw [show 2 / 2 + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [catalan_one]

/-- Functoriality of `genMotzkin` under ring homomorphisms. -/
theorem map_genMotzkin {S : Type*} [CommRing S] (f : R →+* S) (b c : R) (n : ℕ) :
    f (genMotzkin b c n) = genMotzkin (f b) (f c) n := by
  simp [genMotzkin, map_sum, map_mul, map_pow]

/-- Formal generating series `\mathscr{T}(b, c; x) = ∑_{n ≥ 0} T_n(b, c) x^n`. -/
noncomputable def genCentralTrinomialSeries (b c : R) : R⟦X⟧ :=
  PowerSeries.mk (genCentralTrinomial b c)

/-- Definitional unfolding of `genCentralTrinomialSeries`. -/
theorem genCentralTrinomialSeries_def (b c : R) :
    genCentralTrinomialSeries b c = PowerSeries.mk (genCentralTrinomial b c) := by
  rw [genCentralTrinomialSeries]

@[simp]
theorem coeff_genCentralTrinomialSeries (b c : R) (n : ℕ) :
    PowerSeries.coeff n (genCentralTrinomialSeries b c) = genCentralTrinomial b c n := by
  simp [genCentralTrinomialSeries]

@[simp]
theorem constantCoeff_genCentralTrinomialSeries (b c : R) :
    PowerSeries.constantCoeff (genCentralTrinomialSeries b c) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_genCentralTrinomialSeries,
    genCentralTrinomial_zero]

/-- Formal generating series `\mathscr{M}(b, c; x) = ∑_{n ≥ 0} M_n(b, c) x^n`. -/
noncomputable def genMotzkinSeries (b c : R) : R⟦X⟧ :=
  PowerSeries.mk (genMotzkin b c)

/-- Definitional unfolding of `genMotzkinSeries`. -/
theorem genMotzkinSeries_def (b c : R) :
    genMotzkinSeries b c = PowerSeries.mk (genMotzkin b c) := by
  rw [genMotzkinSeries]

@[simp]
theorem coeff_genMotzkinSeries (b c : R) (n : ℕ) :
    PowerSeries.coeff n (genMotzkinSeries b c) = genMotzkin b c n := by
  simp [genMotzkinSeries]

@[simp]
theorem constantCoeff_genMotzkinSeries (b c : R) :
    PowerSeries.constantCoeff (genMotzkinSeries b c) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_genMotzkinSeries, genMotzkin_zero]

end Generalized

/-! ### 3. Strict Interlacing, Log-Convexity, Stieltjes Moment Sequences, and NICE Matrices -/

/-- Strict interlacing `g ≺ f` of positive-leading real-rooted polynomials (`main.tex` §2):
both `g` and `f` are positive-leading real-rooted, `deg g ≤ deg f ≤ deg g + 1`, and their
descending root lists satisfy `r_1(f) > r_1(g) > r_2(f) > r_2(g) > ⋯`. This includes the
paper's degree-`0` convention `a ≺ b x + c` for `a > 0`, `b, c ≥ 0`, `b + c > 0`. -/
def StrictlyInterlaces (g f : ℝ[X]) : Prop :=
  g.IsPosLeadRealRooted ∧ f.IsPosLeadRealRooted ∧
    (f.natDegree = g.natDegree ∨ f.natDegree = g.natDegree + 1) ∧
    (∀ (i : ℕ) (hi : i < g.sortedRootsDesc.length) (hi' : i < f.sortedRootsDesc.length),
      g.sortedRootsDesc[i] < f.sortedRootsDesc[i]) ∧
    (∀ (i : ℕ) (hi : i < g.sortedRootsDesc.length) (hi' : i + 1 < f.sortedRootsDesc.length),
      f.sortedRootsDesc[i + 1] < g.sortedRootsDesc[i])

/-- Definitional unfolding of `StrictlyInterlaces`. -/
theorem strictlyInterlaces_def (g f : ℝ[X]) :
    StrictlyInterlaces g f =
      (g.IsPosLeadRealRooted ∧ f.IsPosLeadRealRooted ∧
        (f.natDegree = g.natDegree ∨ f.natDegree = g.natDegree + 1) ∧
        (∀ (i : ℕ) (hi : i < g.sortedRootsDesc.length) (hi' : i < f.sortedRootsDesc.length),
          g.sortedRootsDesc[i] < f.sortedRootsDesc[i]) ∧
        (∀ (i : ℕ) (hi : i < g.sortedRootsDesc.length) (hi' : i + 1 < f.sortedRootsDesc.length),
          f.sortedRootsDesc[i + 1] < g.sortedRootsDesc[i])) := by
  rw [StrictlyInterlaces]

@[simp]
theorem strictlyInterlaces_iff (g f : ℝ[X]) :
    StrictlyInterlaces g f ↔
      g.IsPosLeadRealRooted ∧ f.IsPosLeadRealRooted ∧
        (f.natDegree = g.natDegree ∨ f.natDegree = g.natDegree + 1) ∧
        (∀ (i : ℕ) (hi : i < g.sortedRootsDesc.length) (hi' : i < f.sortedRootsDesc.length),
          g.sortedRootsDesc[i] < f.sortedRootsDesc[i]) ∧
        (∀ (i : ℕ) (hi : i < g.sortedRootsDesc.length) (hi' : i + 1 < f.sortedRootsDesc.length),
          f.sortedRootsDesc[i + 1] < g.sortedRootsDesc[i]) := by
  rw [StrictlyInterlaces]

/-- Strict interlacing implies weak interlacing `HasInterlacingRoots` from
`PaperLib.Analysis.Interlacing.Basic`. -/
theorem StrictlyInterlaces.hasInterlacingRoots {g f : ℝ[X]} (h : StrictlyInterlaces g f) :
    g.HasInterlacingRoots f := by
  obtain ⟨hg, hf, hdeg, h1, h2⟩ := h
  rw [hasInterlacingRoots_iff]
  refine ⟨?_, fun i hi hi' ↦ (h1 i hi hi').le, fun i hi hi' ↦ (h2 i hi hi').le⟩
  rwa [length_sortedRootsDesc_of_splits hf.splits, length_sortedRootsDesc_of_splits hg.splits]

/-- A nonnegative real sequence `a : ℕ → ℝ` is **log-convex** (`main.tex` §3) if
`a_i a_{j+1} ≥ a_{i+1} a_j` for all `0 ≤ i < j`. -/
def IsLogConvex (a : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ a k) ∧ ∀ i j, i < j → a (i + 1) * a j ≤ a i * a (j + 1)

/-- Definitional unfolding of `IsLogConvex`. -/
theorem isLogConvex_def (a : ℕ → ℝ) :
    IsLogConvex a = ((∀ k, 0 ≤ a k) ∧ ∀ i j, i < j → a (i + 1) * a j ≤ a i * a (j + 1)) := by
  rw [IsLogConvex]

@[simp]
theorem isLogConvex_iff (a : ℕ → ℝ) :
    IsLogConvex a ↔ (∀ k, 0 ≤ a k) ∧ ∀ i j, i < j → a (i + 1) * a j ≤ a i * a (j + 1) := by
  rw [IsLogConvex]

/-- A real sequence `a : ℕ → ℝ` is a **Stieltjes moment (SM)** sequence (`main.tex` (3.17)) if
there exists a finite nonnegative Borel measure `μ` supported on `[0, +∞)` (`μ (Set.Iio 0) = 0`)
such that `a_k = ∫ x^k dμ(x)` for all `k ≥ 0`. -/
def IsStieltjesMoment (a : ℕ → ℝ) : Prop :=
  ∃ μ : MeasureTheory.Measure ℝ,
    MeasureTheory.IsFiniteMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
      ∀ k : ℕ, MeasureTheory.Integrable (fun x : ℝ ↦ x ^ k) μ ∧ ∫ x : ℝ, x ^ k ∂μ = a k

/-- Definitional unfolding of `IsStieltjesMoment`. -/
theorem isStieltjesMoment_def (a : ℕ → ℝ) :
    IsStieltjesMoment a =
      (∃ μ : MeasureTheory.Measure ℝ,
        MeasureTheory.IsFiniteMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
          ∀ k : ℕ, MeasureTheory.Integrable (fun x : ℝ ↦ x ^ k) μ ∧ ∫ x : ℝ, x ^ k ∂μ = a k) := by
  rw [IsStieltjesMoment]

@[simp]
theorem isStieltjesMoment_iff (a : ℕ → ℝ) :
    IsStieltjesMoment a ↔
      ∃ μ : MeasureTheory.Measure ℝ,
        MeasureTheory.IsFiniteMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
          ∀ k : ℕ, MeasureTheory.Integrable (fun x : ℝ ↦ x ^ k) μ ∧ ∫ x : ℝ, x ^ k ∂μ = a k := by
  rw [IsStieltjesMoment]

/-- The bivariate polynomial ring `ℤ[b, c]` (`X 0 = b`, `X 1 = c`) for NICE matrices. -/
abbrev PolyBC : Type := MvPolynomial (Fin 2) ℤ

/-- Indeterminate `b = X 0` in `PolyBC`. -/
noncomputable def bPoly : PolyBC := MvPolynomial.X 0

/-- Indeterminate `c = X 1` in `PolyBC`. -/
noncomputable def cPoly : PolyBC := MvPolynomial.X 1

/-- Substitution `f(b^2 - k c, c)` mapping `ℕ[x, y]` into `ℤ[b, c]` (`k = 2` gives `b^2 - 2c` for
Theorem 3.9; `k = 1` gives `b^2 - c` for Section 4 Motzkin numbers). -/
noncomputable def niceSubst (k : ℕ) : MvPolynomial (Fin 2) ℕ →+* PolyBC :=
  MvPolynomial.eval₂Hom (Nat.castRingHom PolyBC) ![bPoly ^ 2 - (k : PolyBC) * cPoly, cPoly]

theorem niceSubst_X_zero (k : ℕ) :
    niceSubst k (MvPolynomial.X 0) = bPoly ^ 2 - (k : PolyBC) * cPoly := by
  simp [niceSubst]

theorem niceSubst_X_one (k : ℕ) : niceSubst k (MvPolynomial.X 1) = cPoly := by
  simp [niceSubst]

/-- A polynomial `p ∈ ℤ[b, c]` has the `k`-NICE parity form (`k = 2` is the paper's NICE form)
for parity `m` if `p = b^(m % 2) * f(b^2 - k c, c)` for some `f ∈ ℕ[x, y]`. -/
def IsNicePoly (k m : ℕ) (p : PolyBC) : Prop :=
  ∃ f : MvPolynomial (Fin 2) ℕ, p = bPoly ^ (m % 2) * niceSubst k f

/-- Definitional unfolding of `IsNicePoly`. -/
theorem isNicePoly_def (k m : ℕ) (p : PolyBC) :
    IsNicePoly k m p = (∃ f : MvPolynomial (Fin 2) ℕ, p = bPoly ^ (m % 2) * niceSubst k f) := by
  rw [IsNicePoly]

@[simp]
theorem isNicePoly_iff (k m : ℕ) (p : PolyBC) :
    IsNicePoly k m p ↔ ∃ f : MvPolynomial (Fin 2) ℕ, p = bPoly ^ (m % 2) * niceSubst k f := by
  rw [IsNicePoly]

/-- A finite `m × n` matrix over `ℤ[b, c]` is `k`-NICE (`k = 2` is the paper's NICE definition,
`main.tex` §3) if every `2 × 2` minor `(i₀ < i₁, j₀ < j₁)` satisfies
`IsNicePoly k (i₀ + i₁ + j₀ + j₁)`. -/
def IsNiceFinMatrix (k : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) PolyBC) : Prop :=
  ∀ (i₀ i₁ : Fin m) (j₀ j₁ : Fin n), i₀ < i₁ → j₀ < j₁ →
    IsNicePoly k (i₀.val + i₁.val + j₀.val + j₁.val) (A i₀ j₀ * A i₁ j₁ - A i₀ j₁ * A i₁ j₀)

/-- Definitional unfolding of `IsNiceFinMatrix`. -/
theorem isNiceFinMatrix_def (k : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) PolyBC) :
    IsNiceFinMatrix k A =
      (∀ (i₀ i₁ : Fin m) (j₀ j₁ : Fin n), i₀ < i₁ → j₀ < j₁ →
        IsNicePoly k (i₀.val + i₁.val + j₀.val + j₁.val)
          (A i₀ j₀ * A i₁ j₁ - A i₀ j₁ * A i₁ j₀)) := by
  rw [IsNiceFinMatrix]

/-- An infinite matrix `A : Matrix ℕ ℕ PolyBC` is `k`-NICE (`k = 2` is the paper's NICE definition)
if every `2 × 2` minor `(i₀ < i₁, j₀ < j₁)` satisfies `IsNicePoly k (i₀ + i₁ + j₀ + j₁)`. -/
def IsNiceMatrix (k : ℕ) (A : Matrix ℕ ℕ PolyBC) : Prop :=
  ∀ (i₀ i₁ j₀ j₁ : ℕ), i₀ < i₁ → j₀ < j₁ →
    IsNicePoly k (i₀ + i₁ + j₀ + j₁) (A i₀ j₀ * A i₁ j₁ - A i₀ j₁ * A i₁ j₀)

/-- Definitional unfolding of `IsNiceMatrix`. -/
theorem isNiceMatrix_def (k : ℕ) (A : Matrix ℕ ℕ PolyBC) :
    IsNiceMatrix k A =
      (∀ (i₀ i₁ j₀ j₁ : ℕ), i₀ < i₁ → j₀ < j₁ →
        IsNicePoly k (i₀ + i₁ + j₀ + j₁) (A i₀ j₀ * A i₁ j₁ - A i₀ j₁ * A i₁ j₀)) := by
  rw [IsNiceMatrix]

end Papers.arxiv_2303_06922
