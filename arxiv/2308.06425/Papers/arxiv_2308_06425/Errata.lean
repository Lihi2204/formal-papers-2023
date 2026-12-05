module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Chern, Robson da Silva, James A.
   Sellers, "Elementary Proofs of Arithmetic Properties for Schur-Type Overpartitions Modulo
   Small Powers of 2", arXiv:2308.06425v1, https://arxiv.org/abs/2308.06425. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06425.Mod16Base

/-!
# Counterexamples to Intermediate Proof-Display Slips in `arXiv:2308.06425v1`

Every numbered lemma and theorem in `arXiv:2308.06425v1` holds verbatim, while three unnumbered
intermediate display equations inside proofs contain typographical exponent or factor slips that
are mathematically false as printed. This module formalizes self-contained counterexamples for all
three displays under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2308_06425.erratum_line321_printed_display_ne`: disproof of the intermediate
  display on `main.tex` line 321 (proof of Theorem 8, `\eqref{8diss}`/`\eqref{8diss_4}`), which
  prints $f_{24}^6$ in place of $f_{24}^2$ in the odd term of the substituted $1/(f_1 f_3)$ factor.
* `Papers.arxiv_2308_06425.erratum_line375_printed_display_ne`: disproof of the intermediate
  display on `main.tex` line 375 (proof of Theorem 9, `\eqref{eq22.6.1}`), which carries an
  extraneous $f_{12}$ factor in $-4 f_2^2 f_6^3 f_{12}$ modulo $16$.
* `Papers.arxiv_2308_06425.erratum_line425_printed_display_ne`: disproof of the intermediate
  display on `main.tex` line 425 (proof of Theorem 9, `\eqref{eq22.6.3}`), which prints
  $8 q^2 f_2 f_6^3 f_{24}^3$ in place of $8 q^2 f_2 f_6^3 f_{12}^3$ modulo $16$.

## Source correspondence

`arXiv:2308.06425v1`, `main.tex` lines 321, 371/374/375, and 425; paired with the repaired
identities in `Papers.arxiv_2308_06425.Dissections` and
`Papers.arxiv_2308_06425.Mod16Base`.
-/

public section

namespace Papers.arxiv_2308_06425

open PowerSeries (X coeff dissect expand pentagonalSeries)
open scoped PowerSeries

/-! ### 1. Coefficient and Cancellation Helpers -/

private lemma mul_left_cancel_X {R : Type*} [CommRing R] {f g : R⟦X⟧}
    (h : X * f = X * g) : f = g := by
  ext n
  have hc := congrArg (coeff (n + 1)) h
  rw [← pow_one (X : R⟦X⟧), PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul'] at hc
  simpa using hc

private lemma coeff_one_pentagonalSeries {R : Type*} [CommRing R] :
    coeff 1 (pentagonalSeries R) = -1 := by
  have h := PowerSeries.coeff_pentagonalSeries_pentagonal (R := R) 1
  have hp : pentagonal (1 : ℤ) = 1 := by rw [pentagonal_def]; decide
  rw [hp] at h
  simpa using h

private lemma coeff_one_pentagonalSeries_pow {R : Type*} [CommRing R] (k : ℕ) :
    coeff 1 (pentagonalSeries R ^ k) = -(k : R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_pentagonalSeries,
      coeff_one_pentagonalSeries, ih]

private lemma coeff_expand_pentagonalSeries_pow_self {R : Type*} [CommRing R]
    {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    coeff m (expand m hm (pentagonalSeries R) ^ k) = -(k : R) := by
  have h := PowerSeries.coeff_expand_mul m hm (pentagonalSeries R ^ k) 1
  rw [mul_one, map_pow] at h
  rw [h, coeff_one_pentagonalSeries_pow]

private lemma expand_three_inv_pow_four_int :
    Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ) ^ 4) =
      expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) ^ 14 *
          Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 14 *
            expand 24 (NeZero.ne 24) (pentagonalSeries ℤ) ^ 4) +
        (4 : ℕ) • (X ^ 3 * (expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) ^ 2 *
          expand 24 (NeZero.ne 24) (pentagonalSeries ℤ) ^ 4 *
          Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 10))) := by
  have h := congrArg (expand 3 (NeZero.ne 3)) (lemma_L4_inv_pow_four (R := ℤ))
  simp only [map_add, map_nsmul, map_mul, map_pow, PowerSeries.expand_X,
    PowerSeries.expand_ringInverse_of_isUnit (NeZero.ne 3),
    PowerSeries.isUnit_pentagonalSeries, PowerSeries.isUnit_expand_pentagonalSeries,
    IsUnit.mul_iff, isUnit_pow_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_self,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl,
    expand_expand_eq (NeZero.ne 3) (NeZero.ne 8) (NeZero.ne 24) rfl] at h
  exact h

/-! ### 2. Erratum 1: Intermediate Display in the Proof of Theorem 8 (`main.tex` line 321) -/

/-- Counterexample showing that replacing $f_{24}^2$ by $f_{24}^6$ in the odd term of the
substituted $1/(f_1 f_3)$ factor inside the $4$-dissection of `schurSeries ℤ` at residue
$0 \pmod 4$ yields an unequal formal power series. -/
theorem erratum_line321_printed_display_ne :
    dissect 4 0 (schurSeries ℤ) ≠
      expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 3 *
        expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 7 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) ^ 3) *
        ((expand 8 (NeZero.ne 8) (pentagonalSeries ℤ) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) ^ 5 *
            Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 *
              expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) *
              expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 4 *
              expand 24 (NeZero.ne 24) (pentagonalSeries ℤ) ^ 2) +
          X * (expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 5 *
            expand 24 (NeZero.ne 24) (pentagonalSeries ℤ) ^ 6 *
            Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 4 *
              expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 2 *
              expand 8 (NeZero.ne 8) (pentagonalSeries ℤ) ^ 2 *
              expand 12 (NeZero.ne 12) (pentagonalSeries ℤ)))) *
        (expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) ^ 14 *
            Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 14 *
              expand 24 (NeZero.ne 24) (pentagonalSeries ℤ) ^ 4) +
          (4 : ℕ) • (X ^ 3 * (expand 12 (NeZero.ne 12) (pentagonalSeries ℤ) ^ 2 *
            expand 24 (NeZero.ne 24) (pentagonalSeries ℤ) ^ 4 *
            Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 10))))) := by
  intro h
  set f₁ := pentagonalSeries ℤ
  set f₂ := expand 2 (NeZero.ne 2) f₁
  set f₃ := expand 3 (NeZero.ne 3) f₁
  set f₄ := expand 4 (NeZero.ne 4) f₁
  set f₆ := expand 6 (NeZero.ne 6) f₁
  set f₈ := expand 8 (NeZero.ne 8) f₁
  set f₁₂ := expand 12 (NeZero.ne 12) f₁
  set f₂₄ := expand 24 (NeZero.ne 24) f₁
  have hP_unit : IsUnit (f₄ ^ 3 * f₆ ^ 7 * Ring.inverse (f₂ ^ 2 * f₁₂ ^ 3)) := by
    refine ((isUnit_eta_pow (NeZero.ne 4) 3).mul (isUnit_eta_pow (NeZero.ne 6) 7)).mul ?_
    exact isUnit_ringInverse_of_isUnit
      ((isUnit_eta_pow (NeZero.ne 2) 2).mul (isUnit_eta_pow (NeZero.ne 12) 3))
  have hB_unit : IsUnit (Ring.inverse (f₃ ^ 4)) :=
    isUnit_ringInverse_of_isUnit (isUnit_eta_pow (NeZero.ne 3) 4)
  have hsplit : dissect 4 0 (schurSeries ℤ) =
      (f₄ ^ 3 * f₆ ^ 7 * Ring.inverse (f₂ ^ 2 * f₁₂ ^ 3)) *
        (Ring.inverse (f₁ * f₃) * Ring.inverse (f₃ ^ 4)) := by
    rw [dissect_four_zero_schurSeries, mul_assoc (f₄ ^ 3 * f₆ ^ 7),
      ← ringInverse_mul_of_isUnit ((PowerSeries.isUnit_pentagonalSeries ℤ).mul
        (PowerSeries.isUnit_expand_pentagonalSeries ℤ (NeZero.ne 3)))
        (isUnit_eta_pow (NeZero.ne 3) 4),
      ← ringInverse_mul_of_isUnit ((isUnit_eta_pow (NeZero.ne 2) 2).mul
        (isUnit_eta_pow (NeZero.ne 12) 3))
        (((PowerSeries.isUnit_pentagonalSeries ℤ).mul
          (PowerSeries.isUnit_expand_pentagonalSeries ℤ (NeZero.ne 3))).mul
          (isUnit_eta_pow (NeZero.ne 3) 4))]
    congr 2
    ring
  rw [hsplit, ← expand_three_inv_pow_four_int] at h
  have hA : Ring.inverse (f₁ * f₃) =
      f₈ ^ 2 * f₁₂ ^ 5 * Ring.inverse (f₂ ^ 2 * f₄ * f₆ ^ 4 * f₂₄ ^ 2) +
        X * (f₄ ^ 5 * f₂₄ ^ 6 * Ring.inverse (f₂ ^ 4 * f₆ ^ 2 * f₈ ^ 2 * f₁₂)) :=
    hB_unit.mul_right_cancel (hP_unit.mul_left_cancel h)
  rw [lemma_L3_inv_prod] at hA
  have hX := mul_left_cancel_X (add_left_cancel hA)
  set A₁ := f₄ ^ 5 * f₂₄ ^ 2 * Ring.inverse (f₂ ^ 4 * f₆ ^ 2 * f₈ ^ 2 * f₁₂)
  have hA₁_unit : IsUnit A₁ := by
    refine ((isUnit_eta_pow (NeZero.ne 4) 5).mul (isUnit_eta_pow (NeZero.ne 24) 2)).mul ?_
    exact isUnit_ringInverse_of_isUnit
      ((((isUnit_eta_pow (NeZero.ne 2) 4).mul (isUnit_eta_pow (NeZero.ne 6) 2)).mul
        (isUnit_eta_pow (NeZero.ne 8) 2)).mul
        (PowerSeries.isUnit_expand_pentagonalSeries ℤ (NeZero.ne 12)))
  have h1 : (1 : ℤ⟦X⟧) = f₂₄ ^ 4 := by
    refine hA₁_unit.mul_left_cancel ?_
    calc
      A₁ * 1 = A₁ := mul_one A₁
      _ = f₄ ^ 5 * f₂₄ ^ 6 * Ring.inverse (f₂ ^ 4 * f₆ ^ 2 * f₈ ^ 2 * f₁₂) := hX
      _ = A₁ * f₂₄ ^ 4 := by simp only [A₁]; ring
  have hc := congrArg (coeff 24) h1
  rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (by decide),
    coeff_expand_pentagonalSeries_pow_self] at hc
  norm_num at hc

/-! ### 3. Erratum 2: Intermediate Display in the Proof of Theorem 9 (`main.tex` line 375) -/

/-- Counterexample showing that including an extraneous $f_{12}$ factor in the second term of
the modulo-$16$ $16$-dissection of `schurSeries (ZMod 16)` at residue $15 \pmod{16}$ yields an
unequal formal power series over $\mathbb{Z}/16\mathbb{Z}$. -/
theorem erratum_line375_printed_display_ne :
    dissect 16 15 (schurSeries (ZMod 16)) ≠
      (2 : ℕ) • (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 16)) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 3 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 2)) -
        (4 : ℕ) • (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 3 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 16))) := by
  intro h
  rw [dissect_sixteen_fifteen_schurSeries_zmod16] at h
  set f₂ := expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16))
  set f₆ := expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16))
  set f₁₂ := expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 16))
  have h4 : (4 : ℕ) • (f₂ ^ 2 * f₆ ^ 3) = (4 : ℕ) • (f₂ ^ 2 * f₆ ^ 3 * f₁₂) := by
    linear_combination -h
  have hu : IsUnit (f₂ ^ 2 * f₆ ^ 3) :=
    (isUnit_eta_pow (NeZero.ne 2) 2).mul (isUnit_eta_pow (NeZero.ne 6) 3)
  have h12 : (4 : ℕ) • (1 : (ZMod 16)⟦X⟧) = (4 : ℕ) • f₁₂ := by
    refine hu.mul_left_cancel ?_
    calc
      f₂ ^ 2 * f₆ ^ 3 * (4 : ℕ) • (1 : (ZMod 16)⟦X⟧) = (4 : ℕ) • (f₂ ^ 2 * f₆ ^ 3) := by
        simp only [nsmul_eq_mul]; ring
      _ = (4 : ℕ) • (f₂ ^ 2 * f₆ ^ 3 * f₁₂) := h4
      _ = f₂ ^ 2 * f₆ ^ 3 * (4 : ℕ) • f₁₂ := by simp only [nsmul_eq_mul]; ring
  have hc := congrArg (coeff 12) h12
  rw [map_nsmul, map_nsmul, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by decide),
    show f₁₂ = f₁₂ ^ 1 by ring, coeff_expand_pentagonalSeries_pow_self] at hc
  exact absurd hc (by decide)

/-! ### 4. Erratum 3: Intermediate Display in the Proof of Theorem 9 (`main.tex` line 425) -/

/-- Counterexample showing that replacing $8 q^2 f_2 f_6^3 f_{12}^3$ by
$8 q^2 f_2 f_6^3 f_{24}^3$ in the modulo-$16$ $32$-dissection of `schurSeries (ZMod 16)` at
residue $11 \pmod{32}$ yields an unequal formal power series over $\mathbb{Z}/16\mathbb{Z}$. -/
theorem erratum_line425_printed_display_ne :
    dissect 32 11 (schurSeries (ZMod 16)) ≠
      (8 : ℕ) • (X ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 3 *
          expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 16)) ^ 3) +
        (8 : ℕ) • (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 4) -
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16)) ^ 3 *
          expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 16)) ^ 5 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 8 *
          Ring.inverse (pentagonalSeries (ZMod 16) *
            expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16)) ^ 2 *
            expand 8 (NeZero.ne 8) (pentagonalSeries (ZMod 16)) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 16)) ^ 4) +
        (8 : ℕ) • (X ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 16)) *
          expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 16)) ^ 3 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16)) ^ 7 *
          Ring.inverse (pentagonalSeries (ZMod 16))) := by
  intro h
  rw [dissect_thirtytwo_eleven_schurSeries_zmod16] at h
  set f₂ := expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 16))
  set f₆ := expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 16))
  set f₁₂ := expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 16))
  set f₂₄ := expand 24 (NeZero.ne 24) (pentagonalSeries (ZMod 16))
  have h8 : (8 : ℕ) • (X ^ 2 * f₂ * f₆ ^ 3 * f₁₂ ^ 3) =
      (8 : ℕ) • (X ^ 2 * f₂ * f₆ ^ 3 * f₂₄ ^ 3) := by
    linear_combination h
  have hX2 : X * (X * (f₂ * f₆ ^ 3 * (8 : ℕ) • (f₁₂ ^ 3))) =
      X * (X * (f₂ * f₆ ^ 3 * (8 : ℕ) • (f₂₄ ^ 3))) := by
    calc
      X * (X * (f₂ * f₆ ^ 3 * (8 : ℕ) • (f₁₂ ^ 3))) =
          (8 : ℕ) • (X ^ 2 * f₂ * f₆ ^ 3 * f₁₂ ^ 3) := by simp only [nsmul_eq_mul]; ring
      _ = (8 : ℕ) • (X ^ 2 * f₂ * f₆ ^ 3 * f₂₄ ^ 3) := h8
      _ = X * (X * (f₂ * f₆ ^ 3 * (8 : ℕ) • (f₂₄ ^ 3))) := by simp only [nsmul_eq_mul]; ring
  have hu : IsUnit (f₂ * f₆ ^ 3) :=
    (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 16) (NeZero.ne 2)).mul
      (isUnit_eta_pow (NeZero.ne 6) 3)
  have h12 : (8 : ℕ) • (f₁₂ ^ 3) = (8 : ℕ) • (f₂₄ ^ 3) :=
    hu.mul_left_cancel (mul_left_cancel_X (mul_left_cancel_X hX2))
  have hc := congrArg (coeff 12) h12
  rw [map_nsmul, map_nsmul, coeff_expand_pentagonalSeries_pow_self, ← map_pow,
    PowerSeries.coeff_expand_of_not_dvd 24 (NeZero.ne 24) _ (by decide)] at hc
  exact absurd hc (by decide)

end Papers.arxiv_2308_06425
