module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yayun Wu, "The generalized Bernoulli
   numbers and its relation with the Riemann zeta function at odd-integer arguments",
   arXiv:2308.12521, https://arxiv.org/abs/2308.12521. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2308_12521.BernoulliCoefficients

/-!
# Triangular Linear System, Partial-Fraction Weights, and Logistic Polynomials

This module constructs and solves the unit-upper-triangular rational linear system governing the
partial-fraction weights $w_l$ and proves the reflection symmetry of the logistic generating
polynomials $P_m(X)$:

- the standard scaling factor $S_m$ (`stdFactor`);
- the unit-upper-triangular matrix $A_m$ (`coeffMatrix`) with entries $b_{i+1}^{(l+1)}$ and
  $\det(A_m) = 1$;
- the closed-form solution $w_l^{(m)}$ (`wCoeff`, `wStd`) via Stirling numbers of the second kind,
  uniqueness via invertibility of $A_m$, row-sum vanishing $\sum_{l=1}^m w_l = 0$ for $m \ge 2$,
  and explicit vectors for $m \in \{3, 5, 7\}$;
- the logistic generating polynomial $P_m(X)$ (`logisticPoly`), differential recurrence
  $P_{m+1}(X) = X(1 - X) P_m'(X)$, reflection oddness $P_m(1 - X) + P_m(X) = 0$ and vanishing
  at $1/2$ for odd $m \ge 3$, and the identity
  $\sum_{l=1}^{2n+1} w^{\mathrm{std}}_l X^l = (-1)^{n+1} P_{2n+1}(X)$.

## Source correspondence

Formalizes the linear-algebraic and polynomial constructions of
`Generalized_Bernoulli_numbers_and__Riemann_zeta_function.tex`
(`arXiv:2308.12521`):

- Section 2, Equation (5), and Section 4, Theorem 4.1 (`wStd_three_eq`, `wStd_five_eq`,
  `wStd_seven_eq`);
- Section 3.1, Step 3 (`stdFactor`, `coeffMatrix`, `wCoeff`, `coeffMatrix_isUpperTriangular`,
  `det_coeffMatrix`, `coeffMatrix_mulVec_wCoeff`, `eq_wCoeff_of_coeffMatrix_mulVec_eq`,
  `sum_wCoeff_eq_zero`), and Corollary 3.1 (`stdFactor_def`, `wStd_def`);
- Section 3.2, removable singularity cancellation at $u = 0$ (`logisticPoly_succ`,
  `logisticPoly_comp_one_sub_add_self`, `eval_logisticPoly_half_eq_zero`,
  `sum_wStd_div_two_pow_odd`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_12521

open Finset
open scoped Matrix

/-- The standard scaling factor $S_m \in \mathbb{Q}$ defined by
$S_m = (-1)^{(m-1)/2} (m - 1)!$ for odd $m$ and $S_m = (-1)^{(m+2)/2} (m - 1)!$ for even $m$. -/
def stdFactor (m : ℕ) : ℚ :=
  if m % 2 = 1 then
    (-1 : ℚ) ^ ((m - 1) / 2) * ((m - 1).factorial : ℚ)
  else
    (-1 : ℚ) ^ ((m + 2) / 2) * ((m - 1).factorial : ℚ)

/-- Definitional formula for `stdFactor`. -/
theorem stdFactor_def (m : ℕ) :
    stdFactor m =
      if m % 2 = 1 then
        (-1 : ℚ) ^ ((m - 1) / 2) * ((m - 1).factorial : ℚ)
      else
        (-1 : ℚ) ^ ((m + 2) / 2) * ((m - 1).factorial : ℚ) := by rfl

/-- Evaluation of `stdFactor` at odd arguments $2n + 1$. -/
@[simp, grind =]
theorem stdFactor_odd (n : ℕ) :
    stdFactor (2 * n + 1) = (-1 : ℚ) ^ n * ((2 * n).factorial : ℚ) := by
  rw [stdFactor_def, ite_eq_left (by omega)]
  simp

/-- Evaluation of `stdFactor` at even arguments $2n$. -/
@[simp, grind =]
theorem stdFactor_even (n : ℕ) :
    stdFactor (2 * n) = (-1 : ℚ) ^ (n + 1) * ((2 * n - 1).factorial : ℚ) := by
  rw [stdFactor_def, ite_eq_right (by omega)]
  congr 2
  omega

/-- `stdFactor m` is nonzero for every $m \in \mathbb{N}$. -/
theorem stdFactor_ne_zero (m : ℕ) : stdFactor m ≠ 0 := by
  rw [stdFactor_def]
  split_ifs <;> positivity [Nat.factorial_pos (m - 1)]

/-- The $m \times m$ coefficient matrix $A_m$ with $(i, l)$-entry $b_{i+1}^{(l+1)}$. -/
noncomputable def coeffMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun i l ↦ bCoeff (l.1 + 1) (i.1 + 1)

/-- Definitional formula for `coeffMatrix`. -/
theorem coeffMatrix_def (m : ℕ) :
    coeffMatrix m = Matrix.of fun i l ↦ bCoeff (l.1 + 1) (i.1 + 1) := by rfl

/-- Entrywise evaluation of `coeffMatrix`. -/
@[simp, grind =]
theorem coeffMatrix_apply (m : ℕ) (i l : Fin m) :
    coeffMatrix m i l = bCoeff (l.1 + 1) (i.1 + 1) := by rfl

/-- The coefficient matrix `coeffMatrix m` is upper triangular. -/
theorem coeffMatrix_isUpperTriangular (m : ℕ) : (coeffMatrix m).IsUpperTriangular := by
  intro i l hli
  exact bCoeff_eq_zero_of_lt (Nat.succ_lt_succ hli)

/-- Every diagonal entry of `coeffMatrix m` equals $1$. -/
theorem coeffMatrix_diag_eq_one (m : ℕ) (i : Fin m) : coeffMatrix m i i = 1 :=
  bCoeff_self (i.1 + 1) (Nat.succ_pos i.1)

/-- The determinant of `coeffMatrix m` is $1$. -/
@[simp, grind =]
theorem det_coeffMatrix (m : ℕ) : (coeffMatrix m).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (coeffMatrix_isUpperTriangular m)]
  simp

/-- `coeffMatrix m` is a unit in the matrix ring. -/
theorem isUnit_coeffMatrix (m : ℕ) : IsUnit (coeffMatrix m) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_coeffMatrix]; exact isUnit_one)

/-- Left multiplication by `coeffMatrix m` is injective on `Fin m → ℚ`. -/
theorem coeffMatrix_mulVec_injective (m : ℕ) : Function.Injective (coeffMatrix m).mulVec := by
  intro v₁ v₂ h
  obtain ⟨u, hu⟩ := isUnit_coeffMatrix m
  have h1 := congrArg (u⁻¹ : Matrix (Fin m) (Fin m) ℚ).mulVec h
  rw [← hu] at h1
  simpa [Matrix.mulVec_mulVec] using h1

/-- The closed-form solution coefficients
$$w_l = -\frac{S}{(m - 1)!} (-1)^{m - l} (l - 1)!\, \genfrac{\{}{\}}{0pt}{}{m}{l} \in \mathbb{Q}$$
for $1 \le l \le m$, extended by $0$ outside $1 \le l \le m$. -/
def wCoeff (m : ℕ) (S : ℚ) (l : ℕ) : ℚ :=
  if 1 ≤ l ∧ l ≤ m then
    -(S / ((m - 1).factorial : ℚ)) * (-1 : ℚ) ^ (m - l) * ((l - 1).factorial : ℚ) *
      (Nat.stirlingSecond m l : ℚ)
  else 0

/-- Definitional formula for `wCoeff`. -/
theorem wCoeff_def (m : ℕ) (S : ℚ) (l : ℕ) :
    wCoeff m S l =
      if 1 ≤ l ∧ l ≤ m then
        -(S / ((m - 1).factorial : ℚ)) * (-1 : ℚ) ^ (m - l) * ((l - 1).factorial : ℚ) *
          (Nat.stirlingSecond m l : ℚ)
      else 0 := by rfl

/-- Boundary vanishing `wCoeff m S 0 = 0`. -/
@[simp, grind =]
theorem wCoeff_zero_right (m : ℕ) (S : ℚ) : wCoeff m S 0 = 0 := by
  rw [wCoeff_def, ite_eq_right (by omega)]

/-- Vanishing `wCoeff m S l = 0` when $m < l$. -/
theorem wCoeff_eq_zero_of_lt {m l : ℕ} (S : ℚ) (h : m < l) : wCoeff m S l = 0 := by
  rw [wCoeff_def, ite_eq_right (by omega)]

/-- Explicit formula for `wCoeff m S l` when $1 \le l \le m$. -/
theorem wCoeff_apply_of_le {m l : ℕ} (S : ℚ) (hl : 1 ≤ l) (hlm : l ≤ m) :
    wCoeff m S l =
      -(S / ((m - 1).factorial : ℚ)) * (-1 : ℚ) ^ (m - l) * ((l - 1).factorial : ℚ) *
        (Nat.stirlingSecond m l : ℚ) := by
  rw [wCoeff_def, ite_eq_left ⟨hl, hlm⟩]

/-- Standard solution vector `wStd m l = wCoeff m (stdFactor m) l`. -/
def wStd (m l : ℕ) : ℚ := wCoeff m (stdFactor m) l

/-- Definitional formula for `wStd`. -/
theorem wStd_def (m l : ℕ) : wStd m l = wCoeff m (stdFactor m) l := by rfl

/-- The vector $l \mapsto w_{l+1}$ defined by `wCoeff` solves the linear system
$A_m W^{(m)} = [0, \dots, 0, -S]^T$. -/
theorem coeffMatrix_mulVec_wCoeff (m : ℕ) (S : ℚ) :
    (coeffMatrix m).mulVec (fun l : Fin m ↦ wCoeff m S (l.1 + 1)) =
      fun i ↦ if i.1 + 1 = m then -S else 0 := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  have hm1 : 1 ≤ m := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  have hi_le : i.1 + 1 ≤ m := i.2
  have hfin :
      ∑ l : Fin m, coeffMatrix m i l * wCoeff m S (l.1 + 1) =
        ∑ k ∈ Finset.Icc 1 m, bCoeff k (i.1 + 1) * wCoeff m S k := by
    simp_rw [coeffMatrix_apply]
    rw [Fin.sum_univ_eq_sum_range (n := m)
      (fun l ↦ bCoeff (l + 1) (i.1 + 1) * wCoeff m S (l + 1))]
    refine Finset.sum_bij (fun l _ ↦ l + 1) ?_ ?_ ?_ ?_
    · intro l hl; rw [Finset.mem_range] at hl; rw [Finset.mem_Icc]; omega
    · intro l₁ _ l₂ _ h; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro l _; rfl
  rw [hfin]
  have hterm : ∀ k ∈ Finset.Icc 1 m,
      bCoeff k (i.1 + 1) * wCoeff m S k =
        (-(S / ((m - 1).factorial : ℚ)) * ((i.1).factorial : ℚ) *
            (-1 : ℚ) ^ (m - (i.1 + 1))) *
          ((Nat.stirlingSecond m k : ℚ) * (Nat.signedStirlingFirst k (i.1 + 1) : ℚ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : 1 ≤ k := hk.1
    have hkm : k ≤ m := hk.2
    rw [bCoeff_eq_factorial_mul_stirlingFirst_div (Nat.succ_pos i.1),
      wCoeff_apply_of_le S hk1 hkm, show i.1 + 1 - 1 = i.1 by omega]
    have hk0 : ((k - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    by_cases hik : i.1 + 1 ≤ k
    · have hsign : (-1 : ℚ) ^ (m - k) * (Nat.stirlingFirst k (i.1 + 1) : ℚ) =
          (-1 : ℚ) ^ (m - (i.1 + 1)) * (Nat.signedStirlingFirst k (i.1 + 1) : ℚ) := by
        rw [Nat.signedStirlingFirst_def]
        push_cast
        have hpow : (-1 : ℚ) ^ (m - (i.1 + 1)) * (-1 : ℚ) ^ (k - (i.1 + 1)) =
            (-1 : ℚ) ^ (m - k) := by
          rw [← pow_add]
          have heven : m - (i.1 + 1) + (k - (i.1 + 1)) = (m - k) + 2 * (k - (i.1 + 1)) := by
            omega
          rw [heven, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
        rw [← mul_assoc, hpow]
      calc
        (i.1.factorial : ℚ) * (Nat.stirlingFirst k (i.1 + 1) : ℚ) / ((k - 1).factorial : ℚ) *
            (-(S / ((m - 1).factorial : ℚ)) * (-1 : ℚ) ^ (m - k) * ((k - 1).factorial : ℚ) *
              (Nat.stirlingSecond m k : ℚ))
            = -(S / ((m - 1).factorial : ℚ)) * (i.1.factorial : ℚ) *
                (Nat.stirlingSecond m k : ℚ) *
                ((-1 : ℚ) ^ (m - k) * (Nat.stirlingFirst k (i.1 + 1) : ℚ)) := by
              field_simp [hk0]
        _ = (-(S / ((m - 1).factorial : ℚ)) * (i.1.factorial : ℚ) *
              (-1 : ℚ) ^ (m - (i.1 + 1))) *
              ((Nat.stirlingSecond m k : ℚ) * (Nat.signedStirlingFirst k (i.1 + 1) : ℚ)) := by
            rw [hsign]; ring
    · have hki : k < i.1 + 1 := by omega
      rw [Nat.stirlingFirst_eq_zero_of_lt hki, Nat.signedStirlingFirst_eq_zero_of_lt hki]
      simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hrange :
      ∑ k ∈ Finset.Icc 1 m,
          (Nat.stirlingSecond m k : ℚ) * (Nat.signedStirlingFirst k (i.1 + 1) : ℚ) =
        ∑ k ∈ Finset.range (m + 1),
          (Nat.stirlingSecond m k : ℚ) * (Nat.signedStirlingFirst k (i.1 + 1) : ℚ) := by
    rw [Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ m + 1)]
    have h0 : ∑ k ∈ Finset.Ico 0 1,
        (Nat.stirlingSecond m k : ℚ) * (Nat.signedStirlingFirst k (i.1 + 1) : ℚ) = 0 := by
      have hm0 : Nat.stirlingSecond m 0 = 0 := by
        obtain ⟨m₀, rfl⟩ := Nat.exists_eq_add_of_le' hm1
        exact Nat.stirlingSecond_succ_zero m₀
      simp [hm0]
    rw [h0, zero_add]
    exact Finset.sum_congr (by ext k; simp [Finset.mem_Icc, Finset.mem_Ico]) fun _ _ ↦ rfl
  rw [hrange]
  have horth :
      ∑ k ∈ Finset.range (m + 1),
          (Nat.stirlingSecond m k : ℚ) * (Nat.signedStirlingFirst k (i.1 + 1) : ℚ) =
        if m = i.1 + 1 then 1 else 0 := by
    have h := Nat.sum_stirlingSecond_mul_signedStirlingFirst m (i.1 + 1)
    have hq := congrArg (Int.cast (R := ℚ)) h
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one,
      Int.cast_zero] using hq
  rw [horth]
  by_cases him : i.1 + 1 = m
  · rw [ite_eq_left him, ite_eq_left him.symm, him, Nat.sub_self, pow_zero, mul_one, mul_one]
    have hm0 : ((m - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show i.1 = m - 1 by omega]
    field_simp [hm0]
  · rw [ite_eq_right him, ite_eq_right (Ne.symm him), mul_zero]

/-- Uniqueness of the solution to the linear system $A_m w = [0, \dots, 0, -S]^T$. -/
theorem eq_wCoeff_of_coeffMatrix_mulVec_eq (m : ℕ) (S : ℚ) {w : Fin m → ℚ}
    (hw : (coeffMatrix m).mulVec w = fun i ↦ if i.1 + 1 = m then -S else 0) (l : Fin m) :
    w l = wCoeff m S (l.1 + 1) := by
  have heq : w = fun l : Fin m ↦ wCoeff m S (l.1 + 1) :=
    coeffMatrix_mulVec_injective m (hw.trans (coeffMatrix_mulVec_wCoeff m S).symm)
  exact congrFun heq l

/-- Vanishing row sum $\sum_{l=1}^m w_l = 0$ for every $m \ge 2$. -/
theorem sum_wCoeff_eq_zero (m : ℕ) (hm : 2 ≤ m) (S : ℚ) :
    ∑ l ∈ Finset.Icc 1 m, wCoeff m S l = 0 := by
  have hm0 : 0 < m := by omega
  have hrow := congrFun (coeffMatrix_mulVec_wCoeff m S) ⟨0, hm0⟩
  dsimp only at hrow
  rw [ite_eq_right (by omega), Matrix.mulVec, dotProduct] at hrow
  have hfin :
      ∑ l : Fin m, coeffMatrix m ⟨0, hm0⟩ l * wCoeff m S (l.1 + 1) =
        ∑ l ∈ Finset.Icc 1 m, wCoeff m S l := by
    have hb : ∀ l : Fin m, coeffMatrix m ⟨0, hm0⟩ l = 1 := fun l ↦
      bCoeff_one_right (l.1 + 1) (Nat.succ_pos l.1)
    simp_rw [hb, one_mul]
    rw [Fin.sum_univ_eq_sum_range (n := m) (fun l ↦ wCoeff m S (l + 1))]
    refine Finset.sum_bij (fun l _ ↦ l + 1) ?_ ?_ ?_ ?_
    · intro l hl; rw [Finset.mem_range] at hl; rw [Finset.mem_Icc]; omega
    · intro l₁ _ l₂ _ h; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro l _; rfl
  exact hfin.symm.trans hrow

/-- Vanishing row sum $\sum_{l=1}^m w^{\mathrm{std}}_l = 0$ for every $m \ge 2$. -/
theorem sum_wStd_eq_zero (m : ℕ) (hm : 2 ≤ m) :
    ∑ l ∈ Finset.Icc 1 m, wStd m l = 0 := sum_wCoeff_eq_zero m hm (stdFactor m)

/-- Top entry $w_m = -S$ for every $m \ge 1$. -/
@[simp, grind =]
theorem wCoeff_self (m : ℕ) (hm : 1 ≤ m) (S : ℚ) : wCoeff m S m = -S := by
  rw [wCoeff_apply_of_le S hm le_rfl, Nat.sub_self, pow_zero, mul_one,
    Nat.stirlingSecond_self, Nat.cast_one, mul_one]
  have hm0 : ((m - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hm0]

/-- Top standard entry $w^{\mathrm{std}}_m = -S_m$ for every $m \ge 1$. -/
@[simp, grind =]
theorem wStd_self (m : ℕ) (hm : 1 ≤ m) : wStd m m = -stdFactor m :=
  wCoeff_self m hm (stdFactor m)

/-- Explicit values of `wStd 3 l` for $l = 1, 2, 3$: $(1, -3, 2)$. -/
theorem wStd_three_eq : wStd 3 1 = 1 ∧ wStd 3 2 = -3 ∧ wStd 3 3 = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [wStd_def, wCoeff_apply_of_le _ (by omega) (by omega), stdFactor_odd 1]
    norm_num [Nat.stirlingSecond]

/-- Explicit values of `wStd 5 l` for $l = 1, \dots, 5$: $(-1, 15, -50, 60, -24)$. -/
theorem wStd_five_eq :
    wStd 5 1 = -1 ∧ wStd 5 2 = 15 ∧ wStd 5 3 = -50 ∧ wStd 5 4 = 60 ∧ wStd 5 5 = -24 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [wStd_def, wCoeff_apply_of_le _ (by omega) (by omega), stdFactor_odd 2]
    norm_num [Nat.stirlingSecond]

/-- Explicit values of `wStd 7 l` for $l = 1, \dots, 7$:
$(1, -63, 602, -2100, 3360, -2520, 720)$. -/
theorem wStd_seven_eq :
    wStd 7 1 = 1 ∧ wStd 7 2 = -63 ∧ wStd 7 3 = 602 ∧ wStd 7 4 = -2100 ∧
      wStd 7 5 = 3360 ∧ wStd 7 6 = -2520 ∧ wStd 7 7 = 720 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [wStd_def, wCoeff_apply_of_le _ (by omega) (by omega), stdFactor_odd 3]
    norm_num [Nat.stirlingSecond]

/-- The logistic generating polynomial
$P_m(X) = \sum_{l=1}^m (-1)^{l-1} (l - 1)!\, \genfrac{\{}{\}}{0pt}{}{m}{l} X^l$ in
$\mathbb{Q}[X]$. -/
noncomputable def logisticPoly (m : ℕ) : Polynomial ℚ :=
  ∑ l ∈ Finset.Icc 1 m,
    Polynomial.C ((-1 : ℚ) ^ (l - 1) * ((l - 1).factorial : ℚ) *
      (Nat.stirlingSecond m l : ℚ)) * Polynomial.X ^ l

/-- Definitional formula for `logisticPoly`. -/
theorem logisticPoly_def (m : ℕ) :
    logisticPoly m =
      ∑ l ∈ Finset.Icc 1 m,
        Polynomial.C ((-1 : ℚ) ^ (l - 1) * ((l - 1).factorial : ℚ) *
          (Nat.stirlingSecond m l : ℚ)) * Polynomial.X ^ l := by rfl

private lemma coeff_logisticPoly_zero (m : ℕ) : (logisticPoly m).coeff 0 = 0 := by
  rw [logisticPoly_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]

private lemma coeff_logisticPoly_succ {m k : ℕ} :
    (logisticPoly m).coeff (k + 1) =
      (-1 : ℚ) ^ k * (k.factorial : ℚ) * (Nat.stirlingSecond m (k + 1) : ℚ) := by
  rw [logisticPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hkm : k + 1 ≤ m
  · have hk_mem : k + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, hkm⟩
    have hite : ∀ x ∈ Finset.Icc 1 m,
        (-1 : ℚ) ^ (x - 1) * ((x - 1).factorial : ℚ) * (Nat.stirlingSecond m x : ℚ) *
            (if k + 1 = x then 1 else 0) =
          if x = k + 1 then
            (-1 : ℚ) ^ (x - 1) * ((x - 1).factorial : ℚ) * (Nat.stirlingSecond m x : ℚ)
          else 0 := fun x _ ↦ by
      by_cases h : x = k + 1
      · subst h; simp
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' (Finset.Icc 1 m) (k + 1),
      ite_eq_left hk_mem, Nat.add_sub_cancel]
  · have hsum0 :
        ∑ x ∈ Finset.Icc 1 m,
          (-1 : ℚ) ^ (x - 1) * ((x - 1).factorial : ℚ) * (Nat.stirlingSecond m x : ℚ) *
            (if k + 1 = x then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxm : x ≤ m := (Finset.mem_Icc.mp hx).2
      rw [ite_eq_right (by omega), mul_zero]
    rw [hsum0, Nat.stirlingSecond_eq_zero_of_lt (by omega : m < k + 1), Nat.cast_zero, mul_zero]

/-- Base evaluation `logisticPoly 0 = 0`. -/
@[simp, grind =]
theorem logisticPoly_zero : logisticPoly 0 = 0 := by simp [logisticPoly_def]

/-- First logistic polynomial `logisticPoly 1 = X`. -/
@[simp, grind =]
theorem logisticPoly_one : logisticPoly 1 = Polynomial.X := by
  rw [logisticPoly_def, show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton]
  norm_num [Nat.stirlingSecond]

/-- Second logistic polynomial `logisticPoly 2 = X - X^2`. -/
@[simp, grind =]
theorem logisticPoly_two : logisticPoly 2 = Polynomial.X - Polynomial.X ^ 2 := by
  rw [logisticPoly_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  norm_num [Nat.stirlingSecond]; ring

/-- Differential recurrence for `logisticPoly`:
$P_{m+1}(X) = X (1 - X) P_m'(X)$ for every $m \ge 1$. -/
theorem logisticPoly_succ (m : ℕ) (hm : 1 ≤ m) :
    logisticPoly (m + 1) =
      Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (logisticPoly m) := by
  have hmul :
      Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (logisticPoly m) =
        Polynomial.X * Polynomial.derivative (logisticPoly m) -
          Polynomial.X ^ 2 * Polynomial.derivative (logisticPoly m) := by ring
  rw [hmul]
  ext r
  rw [Polynomial.coeff_sub]
  rcases r with _ | (_ | k)
  · simp [coeff_logisticPoly_zero]
  · obtain ⟨m₀, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [coeff_logisticPoly_succ, Polynomial.coeff_X_mul, Polynomial.coeff_derivative,
      coeff_logisticPoly_succ, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, one_mul,
      Nat.stirlingSecond_one_right, Nat.stirlingSecond_one_right, Polynomial.coeff_X_pow_mul']
    simp
  · rw [coeff_logisticPoly_succ, Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul',
      ite_eq_left (by omega : 2 ≤ k + 2), show k + 2 - 2 = k by omega,
      Polynomial.coeff_derivative, Polynomial.coeff_derivative,
      coeff_logisticPoly_succ, coeff_logisticPoly_succ,
      Nat.stirlingSecond_succ_succ m (k + 1)]
    have hfac : ((k + 1).factorial : ℚ) = ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpow : (-1 : ℚ) ^ (k + 1) = -((-1 : ℚ) ^ k) := by rw [pow_succ]; ring
    rw [hfac, hpow]; push_cast; ring

private lemma neg_one_pow_mul_derivative (m : ℕ) (P : Polynomial ℚ) :
    Polynomial.derivative ((-1 : Polynomial ℚ) ^ m * P) =
      (-1 : Polynomial ℚ) ^ m * Polynomial.derivative P := by
  have h1 : (-1 : Polynomial ℚ) ^ m = Polynomial.C ((-1 : ℚ) ^ m) := by simp
  rw [h1, Polynomial.derivative_C_mul]

/-- General reflection identity for `logisticPoly`:
$P_m(1 - X) = (-1)^m P_m(X)$ for every $m \ge 2$. -/
theorem logisticPoly_comp_one_sub (m : ℕ) (hm : 2 ≤ m) :
    (logisticPoly m).comp (1 - Polynomial.X) =
      (-1 : Polynomial ℚ) ^ m * logisticPoly m := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [logisticPoly_two, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.pow_comp,
      Polynomial.X_comp]; ring
  | succ m hm ih =>
    rw [logisticPoly_succ m (by omega), Polynomial.mul_comp, Polynomial.mul_comp,
      Polynomial.X_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
    have hderiv := congrArg Polynomial.derivative ih
    rw [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_sub, neg_one_pow_mul_derivative] at hderiv
    have hcomp_deriv :
        (Polynomial.derivative (logisticPoly m)).comp (1 - Polynomial.X) =
          (-1 : Polynomial ℚ) ^ (m + 1) * Polynomial.derivative (logisticPoly m) := by
      rw [pow_succ]; linear_combination -hderiv
    rw [hcomp_deriv]; ring

/-- Oddness under $X \mapsto 1 - X$: for every odd integer $m \ge 3$,
$P_m(1 - X) + P_m(X) = 0$. -/
theorem logisticPoly_comp_one_sub_add_self (m : ℕ) (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    (logisticPoly m).comp (1 - Polynomial.X) + logisticPoly m = 0 := by
  rw [logisticPoly_comp_one_sub m (by omega)]
  have hm1 : (-1 : Polynomial ℚ) ^ m = -1 := by
    obtain ⟨k, hk⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    rw [hk, pow_add, pow_mul]; norm_num
  rw [hm1]; ring

/-- Polynomial connection between `wStd` and `logisticPoly` for odd $m = 2n + 1$:
$\sum_{l=1}^{2n+1} w^{\mathrm{std}}_l X^l = (-1)^{n+1} P_{2n+1}(X)$. -/
theorem sum_wStd_mul_X_pow_odd (n : ℕ) :
    (∑ l ∈ Finset.Icc 1 (2 * n + 1), Polynomial.C (wStd (2 * n + 1) l) * Polynomial.X ^ l) =
      (-1 : Polynomial ℚ) ^ (n + 1) * logisticPoly (2 * n + 1) := by
  rw [logisticPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  have hlm : l ≤ 2 * n + 1 := (Finset.mem_Icc.mp hl).2
  have hfac0 : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow : (-1 : ℚ) ^ (2 * n + 1 - l) = (-1 : ℚ) ^ (l - 1) := by
    have heven : 2 * n + 1 - l + (l - 1) = 2 * n := by omega
    calc
      (-1 : ℚ) ^ (2 * n + 1 - l)
          = (-1 : ℚ) ^ (2 * n + 1 - l) * ((-1 : ℚ) ^ (l - 1) * (-1 : ℚ) ^ (l - 1)) := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = (-1 : ℚ) ^ (2 * n + 1 - l + (l - 1)) * (-1 : ℚ) ^ (l - 1) := by
            rw [← mul_assoc, ← pow_add]
      _ = (-1 : ℚ) ^ (l - 1) := by rw [heven, pow_mul, neg_one_sq, one_pow, one_mul]
  have hcoeff :
      wStd (2 * n + 1) l =
        (-1 : ℚ) ^ (n + 1) * ((-1 : ℚ) ^ (l - 1) * ((l - 1).factorial : ℚ) *
          (Nat.stirlingSecond (2 * n + 1) l : ℚ)) := by
    rw [wStd_def, wCoeff_apply_of_le _ hl1 hlm, stdFactor_odd n, Nat.add_sub_cancel, hpow]
    have hdiv : (-1 : ℚ) ^ n * ((2 * n).factorial : ℚ) / ((2 * n).factorial : ℚ) =
        (-1 : ℚ) ^ n := mul_div_cancel_right₀ _ hfac0
    rw [hdiv, pow_succ]; ring
  rw [hcoeff, map_mul, map_pow, map_neg, map_one]; ring

/-- The odd logistic polynomial $P_m(X)$ vanishes at $X = 1/2$ for every odd $m \ge 3$. -/
theorem eval_logisticPoly_half_eq_zero (m : ℕ) (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    (logisticPoly m).eval (1 / 2 : ℚ) = 0 := by
  have hev := congrArg (Polynomial.eval (1 / 2 : ℚ))
    (logisticPoly_comp_one_sub_add_self m hm hodd)
  rw [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_zero, show (1 - 1 / 2 : ℚ) = 1 / 2 by norm_num] at hev
  linarith

/-- Cancellation at $u = 0$ for the partial-fraction weights:
$\sum_{l=1}^{2n+1} w^{\mathrm{std}}_l / 2^l = 0$ for every $n \ge 1$. -/
theorem sum_wStd_div_two_pow_odd (n : ℕ) (hn : 1 ≤ n) :
    ∑ l ∈ Finset.Icc 1 (2 * n + 1), wStd (2 * n + 1) l * (1 / 2 : ℚ) ^ l = 0 := by
  have hev := congrArg (Polynomial.evalRingHom (1 / 2 : ℚ)) (sum_wStd_mul_X_pow_odd n)
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, Polynomial.coe_evalRingHom,
    Polynomial.eval_C, Polynomial.eval_X] at hev
  rw [hev, eval_logisticPoly_half_eq_zero (2 * n + 1) (by omega) (by omega), mul_zero]

end Papers.arxiv_2308_12521
