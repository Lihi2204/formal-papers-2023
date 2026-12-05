module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, "Extended
   Blumberg-Dieckmann Series", arXiv:2306.12565, https://arxiv.org/abs/2306.12565. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12565.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Finite Alternating Trigonometric Products for Extended Blumberg–Dieckmann Series

Finite alternating trigonometric and mixed exponential-trigonometric product identities from
Robert Reynolds, *Extended Blumberg–Dieckmann Series* (`arXiv:2306.12565`), proved under standard
Lean axioms via the root-of-unity factorization `α_j = (-1)^j * exp(I * π * j / (2*n + 1))` and
the finite alternating secant sum `sum_alternating_csec`.

## Main declarations

- `Papers.arxiv_2306_12565.cos_pi_div_add_ne_zero`
- `Papers.arxiv_2306_12565.prod_alternating_tan_sub_pi_div_four`
- `Papers.arxiv_2306_12565.prod_alternating_sin_sub_one_div_add_one`
- `Papers.arxiv_2306_12565.prod_alternating_cos_add_sin` (Example 7)
- `Papers.arxiv_2306_12565.prod_alternating_sin_ratio_exp_csec` (Example 22)
- `Papers.arxiv_2306_12565.prod_alternating_euler_csec_sin` (Example 29)

## Source correspondence (`main.tex`)

- `main.tex:298-308` (Example 7), `main.tex:537-565` (Example 22),
  `main.tex:661-668` (Example 29).

## Formalization Notes

None for Examples 7, 22, and 29. See `Papers/arxiv_2306_12565/BranchCutTrigProducts.lean`,
`Papers/arxiv_2306_12565/SymmetricTrigProducts.lean`, and `README.md#formalization-notes` for
branch-cut restrictions in Examples 8–10.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2306_12565

/-! ### Root-of-unity factorization and nonvanishing helpers -/

private lemma odd_neg_one_pow (n : ℕ) : (-1 : ℂ) ^ (2 * n + 1) = -1 :=
  Odd.neg_one_pow ⟨n, rfl⟩

private lemma neg_one_zpow_neg_one_pow (n : ℕ) : (-1 : ℂ) ^ ((-1 : ℤ) ^ n) = -1 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [Even.neg_one_pow ⟨k, rfl⟩, zpow_one]
  · rw [Odd.neg_one_pow ⟨k, rfl⟩, zpow_neg_one, inv_neg, inv_one]

private lemma prod_range_zpow_neg_one_pow {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    ∏ j ∈ Finset.range (2 * n + 1), c ^ ((-1 : ℤ) ^ j) = c := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Finset.prod_range_succ,
      Finset.prod_range_succ, ih, Odd.neg_one_pow ⟨k, rfl⟩,
      Even.neg_one_pow ⟨k + 1, by ring⟩, zpow_neg_one, zpow_one, mul_assoc,
      inv_mul_cancel₀ hc, mul_one]

private lemma two_mul_exp_mul_cos (z : ℂ) :
    2 * Complex.exp (Complex.I * z) * Complex.cos z = Complex.exp (2 * Complex.I * z) + 1 := by
  rw [Complex.cos]
  have h1 : Complex.exp (Complex.I * z) * Complex.exp (z * Complex.I) =
      Complex.exp (2 * Complex.I * z) := by rw [← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp (Complex.I * z) * Complex.exp (-z * Complex.I) = 1 := by
    rw [← Complex.exp_add, show Complex.I * z + -z * Complex.I = 0 by ring, Complex.exp_zero]
  linear_combination h1 + h2

private lemma cos_add_pi_div_ne_zero (n : ℕ) {θ : ℂ}
    (hθ : Complex.cos ((2 * (n : ℂ) + 1) * θ) ≠ 0) (j : ℕ) :
    Complex.cos (θ + (Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1)) ≠ 0 := by
  intro h0
  set N : ℕ := 2 * n + 1
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_cast : (N : ℂ) = 2 * (n : ℂ) + 1 := by dsimp [N]; push_cast; ring
  have hexp1 : Complex.exp (2 * Complex.I * (θ + (Real.pi : ℂ) * (j : ℂ) / (N : ℂ))) = -1 := by
    have h := two_mul_exp_mul_cos (θ + (Real.pi : ℂ) * (j : ℂ) / (N : ℂ))
    rw [hN_cast] at h ⊢; rw [h0, mul_zero] at h; exact eq_neg_of_add_eq_zero_left h.symm
  have hpow : Complex.exp (2 * Complex.I * ((N : ℂ) * θ)) = -1 := by
    have hmul : 2 * Complex.I * ((N : ℂ) * θ) + 2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) =
        (N : ℂ) * (2 * Complex.I * (θ + (Real.pi : ℂ) * (j : ℂ) / (N : ℂ))) := by field_simp [hN]
    have hexp_j : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ)) = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) =
        (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    calc Complex.exp (2 * Complex.I * ((N : ℂ) * θ))
        = Complex.exp (2 * Complex.I * ((N : ℂ) * θ) +
            2 * (Real.pi : ℂ) * Complex.I * (j : ℂ)) := by rw [Complex.exp_add, hexp_j, mul_one]
      _ = -1 := by rw [hmul, Complex.exp_nat_mul, hexp1, odd_neg_one_pow n]
  have h2 := two_mul_exp_mul_cos ((N : ℂ) * θ)
  rw [hpow, neg_add_cancel] at h2
  rcases mul_eq_zero.mp h2 with h | h
  · exact mul_ne_zero two_ne_zero (Complex.exp_ne_zero _) h
  · exact hθ (by rwa [← hN_cast])

/-- Shifted cosine `cos (π * j / (2*n + 1) + θ)` is nonzero whenever
`cos ((2*n + 1) * θ) ≠ 0`. -/
lemma cos_pi_div_add_ne_zero (n : ℕ) {θ : ℂ}
    (hθ : Complex.cos ((2 * (n : ℂ) + 1) * θ) ≠ 0) (j : ℕ) :
    Complex.cos ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + θ) ≠ 0 := by
  simpa [add_comm] using cos_add_pi_div_ne_zero n hθ j

/-- Nonvanishing of `cos z` guarantees `sin z - 1 ≠ 0` and `sin z + 1 ≠ 0`. -/
lemma sin_pm_one_ne_zero_of_cos_ne_zero {z : ℂ} (hz : Complex.cos z ≠ 0) :
    Complex.sin z - 1 ≠ 0 ∧ Complex.sin z + 1 ≠ 0 := by
  refine ⟨fun h0 ↦ hz ?_, fun h0 ↦ hz ?_⟩
  · have hsq := Complex.sin_sq_add_cos_sq z
    rw [sub_eq_zero.mp h0, one_pow] at hsq; exact sq_eq_zero_iff.mp (by linear_combination hsq)
  · have hsq := Complex.sin_sq_add_cos_sq z
    rw [eq_neg_of_add_eq_zero_left h0, neg_one_sq] at hsq
    exact sq_eq_zero_iff.mp (by linear_combination hsq)

private lemma prod_one_sub_mul_altRoot (n : ℕ) (w : ℂ) :
    ∏ j ∈ Finset.range (2 * n + 1),
      (1 - w * ((-1 : ℂ) ^ j * Complex.exp (Complex.I * (Real.pi : ℂ) /
        (2 * (n : ℂ) + 1)) ^ j)) = 1 - w ^ (2 * n + 1) := by
  have hcop : Nat.Coprime (n + 1) (2 * n + 1) :=
    Nat.coprime_of_dvd' fun _ _ h1 h2 ↦ by
      simpa [show 2 * (n + 1) - (2 * n + 1) = 1 by omega] using
        Nat.dvd_sub (Nat.dvd_mul_left_of_dvd h1 2) h2
  have hprim := Complex.isPrimitiveRoot_exp_of_coprime (n + 1) (2 * n + 1) (by omega) hcop
  have hζ_eq : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (((n + 1 : ℕ) : ℂ) / ((2 * n + 1 : ℕ) : ℂ))) =
      -Complex.exp (Complex.I * (Real.pi : ℂ) / (2 * (n : ℂ) + 1)) := by
    have hN : (2 * (n : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * n + 1 ≠ 0)
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (((n + 1 : ℕ) : ℂ) / ((2 * n + 1 : ℕ) : ℂ)) =
        (Real.pi : ℂ) * Complex.I + Complex.I * (Real.pi : ℂ) / (2 * (n : ℂ) + 1) by
        push_cast; field_simp [hN]; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  rw [hζ_eq] at hprim
  have hpow := hprim.pow_sub_pow_eq_prod_sub_mul (1 : ℂ) w (by omega)
  rw [one_pow, Polynomial.nthRootsFinset, ← Multiset.toFinset_eq hprim.nthRoots_one_nodup] at hpow
  simp only [Finset.prod_mk] at hpow
  rw [hprim.nthRoots_eq (one_pow (2 * n + 1)), Multiset.map_map] at hpow
  symm; refine Eq.trans hpow ?_
  change ∏ j ∈ Finset.range (2 * n + 1),
      (1 - (-Complex.exp (Complex.I * (Real.pi : ℂ) / (2 * (n : ℂ) + 1))) ^ j * 1 * w) = _
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [neg_eq_neg_one_mul (Complex.exp _), mul_pow, mul_one, mul_comm _ w]

private lemma prod_one_add_mul_altRoot (n : ℕ) (w : ℂ) :
    ∏ j ∈ Finset.range (2 * n + 1),
      (1 + w * ((-1 : ℂ) ^ j * Complex.exp (Complex.I * (Real.pi : ℂ) /
        (2 * (n : ℂ) + 1)) ^ j)) = 1 + w ^ (2 * n + 1) := by
  have hneg : (-w) ^ (2 * n + 1) = -(w ^ (2 * n + 1)) := by
    rw [neg_eq_neg_one_mul w, mul_pow, odd_neg_one_pow n, neg_one_mul]
  simpa [neg_mul, sub_neg_eq_add, hneg] using prod_one_sub_mul_altRoot n (-w)

/-! ### Core alternating tangent and sine-ratio products -/

private lemma neg_I_mul_tan_sub_pi_div_four {ψ : ℂ} (hψ : Complex.cos ψ ≠ 0) :
    -Complex.I * Complex.tan (ψ / 2 - (Real.pi : ℂ) / 4) =
      (1 + Complex.I * Complex.exp (Complex.I * ψ)) /
        (1 - Complex.I * Complex.exp (Complex.I * ψ)) ∧
    1 - Complex.I * Complex.exp (Complex.I * ψ) ≠ 0 := by
  have hprod : (1 + Complex.I * Complex.exp (Complex.I * ψ)) *
      (1 - Complex.I * Complex.exp (Complex.I * ψ)) =
      2 * Complex.exp (Complex.I * ψ) * Complex.cos ψ := by
    rw [two_mul_exp_mul_cos, show Complex.exp (2 * Complex.I * ψ) =
      Complex.exp (Complex.I * ψ) ^ 2 by rw [sq, ← Complex.exp_add]; congr 1; ring]
    linear_combination -Complex.exp (Complex.I * ψ) ^ 2 * Complex.I_sq
  have h2_ne : 1 - Complex.I * Complex.exp (Complex.I * ψ) ≠ 0 := right_ne_zero_of_mul (by
    rw [hprod]; exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)) hψ)
  set u : ℂ := ψ / 2 - (Real.pi : ℂ) / 4
  have hexp_2u : Complex.exp (2 * Complex.I * u) = -Complex.I * Complex.exp (Complex.I * ψ) := by
    rw [show 2 * Complex.I * u = Complex.I * ψ + -((Real.pi : ℂ) / 2 * Complex.I) by
      dsimp [u]; ring, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I,
      Complex.inv_I]; ring
  have hden1 : Complex.exp (u * Complex.I) + Complex.exp (-u * Complex.I) ≠ 0 := fun h0 ↦ by
    have h2 := two_mul_exp_mul_cos u
    rw [Complex.cos, h0, zero_div, mul_zero, hexp_2u] at h2
    exact h2_ne (by linear_combination -h2)
  refine ⟨?_, h2_ne⟩
  rw [Complex.tan_eq_sin_div_cos, Complex.sin, Complex.cos, div_div_div_cancel_right₀ two_ne_zero,
    mul_div_assoc', show -Complex.I * ((Complex.exp (-u * Complex.I) -
      Complex.exp (u * Complex.I)) * Complex.I) =
      Complex.exp (-u * Complex.I) - Complex.exp (u * Complex.I) by
      linear_combination -(Complex.exp (-u * Complex.I) - Complex.exp (u * Complex.I)) *
        Complex.I_sq]
  have hm : Complex.exp (u * Complex.I) * Complex.exp (u * Complex.I) =
      -Complex.I * Complex.exp (Complex.I * ψ) := by
    rw [← Complex.exp_add, show u * Complex.I + u * Complex.I = 2 * Complex.I * u by ring, hexp_2u]
  have hi : Complex.exp (u * Complex.I) * Complex.exp (-u * Complex.I) = 1 := by
    rw [← Complex.exp_add, show u * Complex.I + -u * Complex.I = 0 by ring, Complex.exp_zero]
  apply (div_eq_div_iff hden1 h2_ne).mpr
  rw [show Complex.I * Complex.exp (Complex.I * ψ) =
    -(Complex.exp (u * Complex.I) * Complex.exp (u * Complex.I)) by rw [hm]; ring]
  linear_combination 2 * Complex.exp (u * Complex.I) * hi

/-- Alternating finite product of `tan ((θ + π*j/(2*n+1)) / 2 - π/4)`. -/
theorem prod_alternating_tan_sub_pi_div_four (n : ℕ) {θ : ℂ}
    (hθ : Complex.cos ((2 * (n : ℂ) + 1) * θ) ≠ 0) :
    ∏ j ∈ Finset.range (2 * n + 1),
      (Complex.tan ((θ + (Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1)) / 2 -
        (Real.pi : ℂ) / 4)) ^ ((-1 : ℤ) ^ j) =
      (-1 : ℂ) ^ n *
        (Complex.tan ((2 * (n : ℂ) + 1) * θ / 2 - (Real.pi : ℂ) / 4)) ^ ((-1 : ℤ) ^ n) := by
  set w : ℂ := Complex.I * Complex.exp (Complex.I * θ)
  set ζ : ℂ := Complex.exp (Complex.I * (Real.pi : ℂ) / (2 * (n : ℂ) + 1))
  have hwN : w ^ (2 * n + 1) = (-1 : ℂ) ^ n * Complex.I *
      Complex.exp (Complex.I * ((2 * (n : ℂ) + 1) * θ)) := by
    dsimp [w]; rw [mul_pow, pow_add, pow_mul, Complex.I_sq, pow_one, ← Complex.exp_nat_mul]
    push_cast; congr 2; ring
  have hratio : ∏ j ∈ Finset.range (2 * n + 1),
      (1 + w * ((-1 : ℂ) ^ j * ζ ^ j)) / (1 - w * ((-1 : ℂ) ^ j * ζ ^ j)) =
      (1 + w ^ (2 * n + 1)) / (1 - w ^ (2 * n + 1)) := by
    rw [Finset.prod_div_distrib, prod_one_add_mul_altRoot, prod_one_sub_mul_altRoot]
  have hlhs_term : ∀ j : ℕ, (1 + w * ((-1 : ℂ) ^ j * ζ ^ j)) / (1 - w * ((-1 : ℂ) ^ j * ζ ^ j)) =
      (-Complex.I) ^ ((-1 : ℤ) ^ j) *
        (Complex.tan ((θ + (Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1)) / 2 -
          (Real.pi : ℂ) / 4)) ^ ((-1 : ℤ) ^ j) := fun j ↦ by
    set ψ : ℂ := θ + (Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1)
    have hfacts := neg_I_mul_tan_sub_pi_div_four (cos_add_pi_div_ne_zero n hθ j)
    have hwal : w * ((-1 : ℂ) ^ j * ζ ^ j) =
        (-1 : ℂ) ^ j * (Complex.I * Complex.exp (Complex.I * ψ)) := by
      dsimp [w, ζ, ψ]; rw [← Complex.exp_nat_mul]
      rw [show Complex.I * Complex.exp (Complex.I * θ) *
          ((-1 : ℂ) ^ j * Complex.exp ((j : ℂ) * (Complex.I * (Real.pi : ℂ) /
            (2 * (n : ℂ) + 1)))) =
          (-1 : ℂ) ^ j * (Complex.I * (Complex.exp (Complex.I * θ) *
            Complex.exp ((j : ℂ) * (Complex.I * (Real.pi : ℂ) / (2 * (n : ℂ) + 1))))) by ring,
        ← Complex.exp_add]
      congr 3; ring
    rw [hwal, ← mul_zpow]
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [Even.neg_one_pow ⟨k, rfl⟩, Even.neg_one_pow ⟨k, rfl⟩, one_mul, zpow_one, hfacts.1]
    · rw [odd_neg_one_pow k, Odd.neg_one_pow ⟨k, rfl⟩, neg_one_mul, sub_neg_eq_add,
        zpow_neg_one, hfacts.1, inv_div]; ring
  have hlhs_prod : ∏ j ∈ Finset.range (2 * n + 1),
      (1 + w * ((-1 : ℂ) ^ j * ζ ^ j)) / (1 - w * ((-1 : ℂ) ^ j * ζ ^ j)) =
      (-Complex.I) * ∏ j ∈ Finset.range (2 * n + 1),
        (Complex.tan ((θ + (Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1)) / 2 -
          (Real.pi : ℂ) / 4)) ^ ((-1 : ℤ) ^ j) := by
    rw [Finset.prod_congr rfl fun j _ ↦ hlhs_term j, Finset.prod_mul_distrib,
      prod_range_zpow_neg_one_pow (neg_ne_zero.mpr Complex.I_ne_zero) n]
  have hrhs_facts := neg_I_mul_tan_sub_pi_div_four hθ
  have hrhs_prod : (1 + w ^ (2 * n + 1)) / (1 - w ^ (2 * n + 1)) =
      (-Complex.I) * ((-1 : ℂ) ^ n *
        (Complex.tan ((2 * (n : ℂ) + 1) * θ / 2 - (Real.pi : ℂ) / 4)) ^ ((-1 : ℤ) ^ n)) := by
    rw [hwN]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [Even.neg_one_pow ⟨k, rfl⟩, Even.neg_one_pow ⟨k, rfl⟩, one_mul, one_mul, zpow_one,
        hrhs_facts.1]
    · rw [odd_neg_one_pow k, Odd.neg_one_pow ⟨k, rfl⟩, zpow_neg_one, neg_one_mul]
      calc (1 + -Complex.I * Complex.exp (Complex.I * ((2 * ((2 * k + 1 : ℕ) : ℂ) + 1) * θ))) /
            (1 - -Complex.I * Complex.exp (Complex.I * ((2 * ((2 * k + 1 : ℕ) : ℂ) + 1) * θ)))
          = (-Complex.I * Complex.tan ((2 * ((2 * k + 1 : ℕ) : ℂ) + 1) * θ / 2 -
              (Real.pi : ℂ) / 4))⁻¹ := by rw [hrhs_facts.1, inv_div]; ring_nf
        _ = (-Complex.I) * (-1 * (Complex.tan ((2 * ((2 * k + 1 : ℕ) : ℂ) + 1) * θ / 2 -
              (Real.pi : ℂ) / 4))⁻¹) := by
            rw [mul_inv_rev, inv_neg, Complex.inv_I]; ring
  exact mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero)
    (hlhs_prod.symm.trans (hratio.trans hrhs_prod))

/-- Auxiliary complex sine ratio `(sin z - 1) / (sin z + 1)`. -/
noncomputable def sinRatio (z : ℂ) : ℂ :=
  (Complex.sin z - 1) / (Complex.sin z + 1)

/-- Definitional unfolding lemma for `sinRatio`. -/
lemma sinRatio_def (z : ℂ) : sinRatio z = (Complex.sin z - 1) / (Complex.sin z + 1) := by
  rw [sinRatio]

private lemma tan_sub_pi_div_four_sq {ψ : ℂ} (hψ : Complex.cos ψ ≠ 0) :
    Complex.tan (ψ / 2 - (Real.pi : ℂ) / 4) ^ 2 = -sinRatio ψ := by
  have hfacts := neg_I_mul_tan_sub_pi_div_four hψ
  rw [show Complex.tan (ψ / 2 - (Real.pi : ℂ) / 4) ^ 2 =
      -(((1 + Complex.I * Complex.exp (Complex.I * ψ)) /
          (1 - Complex.I * Complex.exp (Complex.I * ψ))) ^ 2) by
    rw [← hfacts.1, mul_pow, neg_sq, Complex.I_sq]; ring, sinRatio]
  set E : ℂ := Complex.exp (Complex.I * ψ)
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have hsin : Complex.sin ψ = (E⁻¹ - E) * Complex.I / 2 := by
    rw [Complex.sin, show ψ * Complex.I = Complex.I * ψ by ring,
      show -ψ * Complex.I = -(Complex.I * ψ) by ring, Complex.exp_neg]
  rw [div_pow, neg_inj, div_eq_div_iff (pow_ne_zero 2 hfacts.2)
    (sin_pm_one_ne_zero_of_cos_ne_zero hψ).2, hsin]
  field_simp [hE]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ring_nf; rw [hI3, hI2]; ring

/-- Alternating finite product of `(sin(π*j/(2*n+1) + θ) - 1) / (sin(π*j/(2*n+1) + θ) + 1)`. -/
theorem prod_alternating_sin_sub_one_div_add_one (n : ℕ) {θ : ℂ}
    (hθ : Complex.cos ((2 * (n : ℂ) + 1) * θ) ≠ 0) :
    ∏ j ∈ Finset.range (2 * n + 1),
      ((Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + θ) - 1) /
        (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + θ) + 1)) ^
        ((-1 : ℤ) ^ j) =
      ((Complex.sin ((2 * (n : ℂ) + 1) * θ) - 1) /
        (Complex.sin ((2 * (n : ℂ) + 1) * θ) + 1)) ^ ((-1 : ℤ) ^ n) := by
  have hsq := congrArg (fun z : ℂ ↦ z ^ 2) (prod_alternating_tan_sub_pi_div_four n hθ)
  rw [← Finset.prod_pow, mul_pow, show ((-1 : ℂ) ^ n) ^ 2 = 1 by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow], one_mul] at hsq
  have hlhs : ∏ j ∈ Finset.range (2 * n + 1),
      ((Complex.tan ((θ + (Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1)) / 2 -
        (Real.pi : ℂ) / 4)) ^ ((-1 : ℤ) ^ j)) ^ 2 =
      (-1 : ℂ) * ∏ j ∈ Finset.range (2 * n + 1),
        sinRatio ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + θ) ^ ((-1 : ℤ) ^ j) := by
    rw [← prod_range_zpow_neg_one_pow (by norm_num : (-1 : ℂ) ≠ 0) n, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm ((-1 : ℤ) ^ j) ((2 : ℕ) : ℤ), zpow_mul, zpow_natCast,
      tan_sub_pi_div_four_sq (cos_add_pi_div_ne_zero n hθ j), add_comm θ _, ← neg_one_mul, mul_zpow]
  have hrhs : ((Complex.tan ((2 * (n : ℂ) + 1) * θ / 2 - (Real.pi : ℂ) / 4)) ^
        ((-1 : ℤ) ^ n)) ^ 2 =
      (-1 : ℂ) * sinRatio ((2 * (n : ℂ) + 1) * θ) ^ ((-1 : ℤ) ^ n) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm ((-1 : ℤ) ^ n) ((2 : ℕ) : ℤ), zpow_mul, zpow_natCast,
      tan_sub_pi_div_four_sq hθ, ← neg_one_mul, mul_zpow, neg_one_zpow_neg_one_pow]
  rw [hlhs, hrhs] at hsq
  exact mul_left_cancel₀ (by norm_num : (-1 : ℂ) ≠ 0) hsq

/-- Alternating finite product of `sinRatio (π * j / (2*n + 1) + θ)`. -/
lemma prod_alternating_sinRatio (n : ℕ) {θ : ℂ}
    (hθ : Complex.cos ((2 * (n : ℂ) + 1) * θ) ≠ 0) :
    ∏ j ∈ Finset.range (2 * n + 1),
      sinRatio ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + θ) ^ ((-1 : ℤ) ^ j) =
      sinRatio ((2 * (n : ℂ) + 1) * θ) ^ ((-1 : ℤ) ^ n) :=
  prod_alternating_sin_sub_one_div_add_one n hθ

/-- Alternating finite product of integer-power ratios `sinRatio(·)^p / sinRatio(·)^q`. -/
lemma prod_sinRatio_div_zpow (n : ℕ) {a b : ℂ}
    (ha : Complex.cos ((2 * (n : ℂ) + 1) * a) ≠ 0)
    (hb : Complex.cos ((2 * (n : ℂ) + 1) * b) ≠ 0) (p q : ℤ) :
    ∏ j ∈ Finset.range (2 * n + 1),
      (sinRatio ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + a) ^ p /
        sinRatio ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + b) ^ q) ^
        ((-1 : ℤ) ^ j) =
      (sinRatio ((2 * (n : ℂ) + 1) * a) ^ p /
        sinRatio ((2 * (n : ℂ) + 1) * b) ^ q) ^ ((-1 : ℤ) ^ n) := by
  have hpow : ∀ {θ : ℂ} (hθ : Complex.cos ((2 * (n : ℂ) + 1) * θ) ≠ 0) (k : ℤ),
      ∏ j ∈ Finset.range (2 * n + 1),
        (sinRatio ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + θ) ^ k) ^ ((-1 : ℤ) ^ j) =
        (sinRatio ((2 * (n : ℂ) + 1) * θ) ^ k) ^ ((-1 : ℤ) ^ n) := fun {θ} hθ k ↦ by
    simp_rw [← zpow_mul, mul_comm k ((-1 : ℤ) ^ _), zpow_mul]
    rw [Finset.prod_zpow, prod_alternating_sinRatio n hθ]
  simp_rw [div_zpow]; rw [Finset.prod_div_distrib, hpow ha p, hpow hb q]

/-- Algebraic rewrite `((sin u - 1) * (sin v + 1)) / ((sin u + 1) * (sin v - 1))`
to `sinRatio u / sinRatio v`. -/
lemma sinRatio_div_eq_sub_add (u v : ℂ) :
    ((Complex.sin u - 1) * (Complex.sin v + 1)) / ((Complex.sin u + 1) * (Complex.sin v - 1)) =
      sinRatio u / sinRatio v := by dsimp [sinRatio]; rw [div_div_div_eq]

/-- Algebraic rewrite `((sin u + 1) * (sin v - 1)) / ((sin u - 1) * (sin v + 1))`
to `sinRatio v / sinRatio u`. -/
lemma sinRatio_div_eq_add_sub (u v : ℂ) :
    ((Complex.sin u + 1) * (Complex.sin v - 1)) / ((Complex.sin u - 1) * (Complex.sin v + 1)) =
      sinRatio v / sinRatio u := by dsimp [sinRatio]; rw [div_div_div_eq]; ring

/-- Algebraic rewrite `((-1 + sin u) * (1 + sin v)) / ((1 + sin u) * (-1 + sin v))`
to `sinRatio u / sinRatio v`. -/
lemma sinRatio_div_eq_neg_one (u v : ℂ) :
    ((-1 + Complex.sin u) * (1 + Complex.sin v)) / ((1 + Complex.sin u) * (-1 + Complex.sin v)) =
      sinRatio u / sinRatio v := by dsimp [sinRatio]; rw [div_div_div_eq]; ring

/-- Nonvanishing of `sinRatio z` when `cos z ≠ 0`. -/
lemma sinRatio_ne_zero {z : ℂ} (hz : Complex.cos z ≠ 0) : sinRatio z ≠ 0 :=
  div_ne_zero (sin_pm_one_ne_zero_of_cos_ne_zero hz).1
    (sin_pm_one_ne_zero_of_cos_ne_zero hz).2

/-- Reflection `sinRatio (-z) = (sinRatio z)⁻¹`. -/
lemma sinRatio_neg (z : ℂ) : sinRatio (-z) = (sinRatio z)⁻¹ := by
  rw [sinRatio, sinRatio, Complex.sin_neg, inv_div,
    show -Complex.sin z - 1 = -(Complex.sin z + 1) by ring,
    show -Complex.sin z + 1 = -(Complex.sin z - 1) by ring, neg_div_neg_eq]

/-- Period-half reflection `sinRatio (π - z) = sinRatio z`. -/
lemma sinRatio_pi_sub (z : ℂ) : sinRatio ((Real.pi : ℂ) - z) = sinRatio z := by
  rw [sinRatio, sinRatio, Complex.sin_pi_sub]

/-! ### Example 7 (`main.tex:298-308`) -/

private lemma sin_cos_half_sub_pi_div_four_ne_zero {z : ℂ} (hz : Complex.cos z ≠ 0) :
    Complex.sin (z / 2 - (Real.pi : ℂ) / 4) ≠ 0 ∧
      Complex.cos (z / 2 - (Real.pi : ℂ) / 4) ≠ 0 := by
  refine ⟨fun h0 ↦ hz ?_, fun h0 ↦ hz ?_⟩ <;>
  · rw [show z = 2 * (z / 2 - (Real.pi : ℂ) / 4) + (Real.pi : ℂ) / 2 by ring,
      Complex.cos_add_pi_div_two, Complex.sin_two_mul, h0]; ring

private lemma cos_add_sin_div_cos_sub_sin {x y : ℂ}
    (hx : Complex.cos x ≠ 0) (hy : Complex.cos y ≠ 0) :
    (Complex.cos ((x + y) / 2) + Complex.sin ((x - y) / 2)) /
      (Complex.cos ((x + y) / 2) - Complex.sin ((x - y) / 2)) =
      Complex.tan (y / 2 - (Real.pi : ℂ) / 4) / Complex.tan (x / 2 - (Real.pi : ℂ) / 4) := by
  set u : ℂ := x / 2 - (Real.pi : ℂ) / 4
  set v : ℂ := y / 2 - (Real.pi : ℂ) / 4
  obtain ⟨hsin_u, hcos_u⟩ := sin_cos_half_sub_pi_div_four_ne_zero hx
  obtain ⟨_, hcos_v⟩ := sin_cos_half_sub_pi_div_four_ne_zero hy
  rw [show (x + y) / 2 = u + v + (Real.pi : ℂ) / 2 by dsimp [u, v]; ring,
    show (x - y) / 2 = u - v by dsimp [u, v]; ring, Complex.cos_add_pi_div_two,
    Complex.sin_add u v, Complex.sin_sub u v,
    show -(Complex.sin u * Complex.cos v + Complex.cos u * Complex.sin v) +
      (Complex.sin u * Complex.cos v - Complex.cos u * Complex.sin v) =
      -2 * Complex.cos u * Complex.sin v by ring,
    show -(Complex.sin u * Complex.cos v + Complex.cos u * Complex.sin v) -
      (Complex.sin u * Complex.cos v - Complex.cos u * Complex.sin v) =
      -2 * Complex.sin u * Complex.cos v by ring,
    Complex.tan_eq_sin_div_cos, Complex.tan_eq_sin_div_cos, div_div_div_eq]
  field_simp [hsin_u, hcos_u, hcos_v]

/-- **Example 7 (`main.tex:298-308`)**: finite alternating product of cosine and sine
sums/differences in terms of sine and tangent functions. -/
theorem prod_alternating_cos_add_sin (n : ℕ) {m r : ℂ}
    (hm : Complex.cos ((2 * (n : ℂ) + 1) * m) ≠ 0)
    (hr : Complex.cos ((2 * (n : ℂ) + 1) * r) ≠ 0) :
    ∏ j ∈ Finset.range (2 * n + 1),
      ((Complex.cos (1 / 2 * (m + 2 * (j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + r)) +
          Complex.sin ((m - r) / 2)) /
        (Complex.cos ((m + 2 * m * (n : ℂ) + 2 * (j : ℂ) * (Real.pi : ℂ) + r +
            2 * (n : ℂ) * r) / (2 + 4 * (n : ℂ))) -
          Complex.sin ((m - r) / 2))) ^ ((-1 : ℤ) ^ j) =
      (-Complex.sin (1 / 4 * (m * (2 + 4 * (n : ℂ)) + (Real.pi : ℂ))) /
        (Complex.tan (1 / 4 * ((Real.pi : ℂ) + 2 * r + 4 * (n : ℂ) * r)) *
          Complex.sin (m * (1 / 2 + (n : ℂ)) - (Real.pi : ℂ) / 4))) ^ ((-1 : ℤ) ^ n) := by
  have hN : (2 * (n : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * n + 1 ≠ 0)
  have hcongr : ∏ j ∈ Finset.range (2 * n + 1),
      ((Complex.cos (1 / 2 * (m + 2 * (j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + r)) +
          Complex.sin ((m - r) / 2)) /
        (Complex.cos ((m + 2 * m * (n : ℂ) + 2 * (j : ℂ) * (Real.pi : ℂ) + r +
            2 * (n : ℂ) * r) / (2 + 4 * (n : ℂ))) -
          Complex.sin ((m - r) / 2))) ^ ((-1 : ℤ) ^ j) =
      (∏ j ∈ Finset.range (2 * n + 1),
        Complex.tan ((r + (Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1)) / 2 -
          (Real.pi : ℂ) / 4) ^ ((-1 : ℤ) ^ j)) /
      (∏ j ∈ Finset.range (2 * n + 1),
        Complex.tan ((m + (Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1)) / 2 -
          (Real.pi : ℂ) / 4) ^ ((-1 : ℤ) ^ j)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    set X : ℂ := m + (Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1)
    set Y : ℂ := r + (Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1)
    rw [show 1 / 2 * (m + 2 * (j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + r) = (X + Y) / 2 by
        dsimp [X, Y]; rw [add_comm 1 (2 * (n : ℂ))]; field_simp [hN]; ring,
      show (m + 2 * m * (n : ℂ) + 2 * (j : ℂ) * (Real.pi : ℂ) + r + 2 * (n : ℂ) * r) /
          (2 + 4 * (n : ℂ)) = (X + Y) / 2 by
        dsimp [X, Y]; rw [show (2 : ℂ) + 4 * (n : ℂ) = 2 * (2 * (n : ℂ) + 1) by ring]
        field_simp [hN]; ring,
      show (m - r) / 2 = (X - Y) / 2 by dsimp [X, Y]; ring,
      cos_add_sin_div_cos_sub_sin (cos_add_pi_div_ne_zero n hm j) (cos_add_pi_div_ne_zero n hr j),
      div_zpow]
  rw [hcongr, prod_alternating_tan_sub_pi_div_four n hr, prod_alternating_tan_sub_pi_div_four n hm,
    mul_div_mul_left _ _ (pow_ne_zero n (by norm_num)), ← div_zpow]
  congr 1
  set U : ℂ := (2 * (n : ℂ) + 1) * m / 2 - (Real.pi : ℂ) / 4
  set V : ℂ := (2 * (n : ℂ) + 1) * r / 2 - (Real.pi : ℂ) / 4
  obtain ⟨hsinU, hcosU⟩ := sin_cos_half_sub_pi_div_four_ne_zero hm
  obtain ⟨hsinV, hcosV⟩ := sin_cos_half_sub_pi_div_four_ne_zero hr
  rw [show 1 / 4 * (m * (2 + 4 * (n : ℂ)) + (Real.pi : ℂ)) = U + (Real.pi : ℂ) / 2 by
      dsimp [U]; ring,
    show m * (1 / 2 + (n : ℂ)) - (Real.pi : ℂ) / 4 = U by dsimp [U]; ring,
    show 1 / 4 * ((Real.pi : ℂ) + 2 * r + 4 * (n : ℂ) * r) = V + (Real.pi : ℂ) / 2 by
      dsimp [V]; ring]
  simp_rw [Complex.tan_eq_sin_div_cos, Complex.sin_add_pi_div_two, Complex.cos_add_pi_div_two]
  field_simp [hsinU, hcosU, hsinV, hcosV]

/-! ### Example 22 (`main.tex:537-565`) -/

private lemma sin_ratio_sq_identity {t : ℂ} (hcos4 : Complex.cos (4 * t) ≠ 0)
    (hcos2 : Complex.cos (2 * t) ≠ 0) :
    (ccsc (2 * t + (Real.pi : ℂ) / 4) * csec (t + (Real.pi : ℂ) / 4) *
        (Complex.cos (3 * t) - Complex.sin t) / 2) ^ 2 =
      sinRatio (4 * t) / sinRatio (2 * t) := by
  have hden1 : 2 * Complex.sin (2 * t + (Real.pi : ℂ) / 4) ^ 2 = 1 + Complex.sin (4 * t) := by
    have h := Complex.cos_two_mul (2 * t + (Real.pi : ℂ) / 4)
    rw [show 2 * (2 * t + (Real.pi : ℂ) / 4) = 4 * t + (Real.pi : ℂ) / 2 by ring,
      Complex.cos_add_pi_div_two] at h
    linear_combination 2 * Complex.sin_sq_add_cos_sq (2 * t + (Real.pi : ℂ) / 4) + h
  have hden2 : 2 * Complex.cos (t + (Real.pi : ℂ) / 4) ^ 2 = 1 - Complex.sin (2 * t) := by
    have h := Complex.cos_two_mul (t + (Real.pi : ℂ) / 4)
    rw [show 2 * (t + (Real.pi : ℂ) / 4) = 2 * t + (Real.pi : ℂ) / 2 by ring,
      Complex.cos_add_pi_div_two] at h
    linear_combination -h
  have hsin_ne : Complex.sin (2 * t + (Real.pi : ℂ) / 4) ≠ 0 := fun h0 ↦ by
    rw [h0, sq, mul_zero, mul_zero] at hden1
    exact (sin_pm_one_ne_zero_of_cos_ne_zero hcos4).2 (by linear_combination -hden1)
  have hcos_ne : Complex.cos (t + (Real.pi : ℂ) / 4) ≠ 0 := fun h0 ↦ by
    rw [h0, sq, mul_zero, mul_zero] at hden2
    exact (sin_pm_one_ne_zero_of_cos_ne_zero hcos2).1 (by linear_combination hden2)
  have hnum_sq : (Complex.cos (3 * t) - Complex.sin t) ^ 2 =
      (1 - Complex.sin (4 * t)) * (1 + Complex.sin (2 * t)) := by
    have hnum : Complex.cos (3 * t) - Complex.sin t =
        (Complex.cos (2 * t) - Complex.sin (2 * t)) * (Complex.cos t + Complex.sin t) := by
      have hca := Complex.cos_add (2 * t) t; have hss := Complex.sin_sub (2 * t) t
      rw [show 2 * t + t = 3 * t by ring] at hca; rw [show 2 * t - t = t by ring] at hss
      linear_combination hca - hss
    have hs4 := Complex.sin_two_mul (2 * t); rw [show 2 * (2 * t) = 4 * t by ring] at hs4
    rw [hnum, mul_pow,
      show (Complex.cos (2 * t) - Complex.sin (2 * t)) ^ 2 = 1 - Complex.sin (4 * t) by
        linear_combination Complex.sin_sq_add_cos_sq (2 * t) + hs4,
      show (Complex.cos t + Complex.sin t) ^ 2 = 1 + Complex.sin (2 * t) by
        linear_combination Complex.sin_sq_add_cos_sq t - Complex.sin_two_mul t]
  rw [ccsc_eq_inv_sin, csec_eq_inv_cos, sinRatio, sinRatio]
  calc ((Complex.sin (2 * t + (Real.pi : ℂ) / 4))⁻¹ * (Complex.cos (t + (Real.pi : ℂ) / 4))⁻¹ *
          (Complex.cos (3 * t) - Complex.sin t) / 2) ^ 2
      = (Complex.cos (3 * t) - Complex.sin t) ^ 2 /
          ((2 * Complex.sin (2 * t + (Real.pi : ℂ) / 4) ^ 2) *
            (2 * Complex.cos (t + (Real.pi : ℂ) / 4) ^ 2)) := by field_simp [hsin_ne, hcos_ne]
    _ = ((1 - Complex.sin (4 * t)) * (1 + Complex.sin (2 * t))) /
          ((1 + Complex.sin (4 * t)) * (1 - Complex.sin (2 * t))) := by rw [hnum_sq, hden1, hden2]
    _ = ((Complex.sin (4 * t) - 1) / (Complex.sin (4 * t) + 1)) /
          ((Complex.sin (2 * t) - 1) / (Complex.sin (2 * t) + 1)) := by
          rw [div_div_div_eq,
            show (1 - Complex.sin (4 * t)) * (1 + Complex.sin (2 * t)) =
              -((Complex.sin (4 * t) - 1) * (Complex.sin (2 * t) + 1)) by ring,
            show (1 + Complex.sin (4 * t)) * (1 - Complex.sin (2 * t)) =
              -((Complex.sin (4 * t) + 1) * (Complex.sin (2 * t) - 1)) by ring, neg_div_neg_eq]

/-- **Example 22 (`main.tex:537-565`)**: finite alternating product of `(2n+1)`-st integer
powers of sine ratios and Euler exponential secant factors for general `x : ℂ`. -/
theorem prod_alternating_sin_ratio_exp_csec (n : ℕ) {x : ℂ}
    (hx1 : Complex.cos ((2 * (n : ℂ) + 1) * x) ≠ 0)
    (hx2 : Complex.cos ((2 * (n : ℂ) + 1) * (x / 2)) ≠ 0) :
    ∏ j ∈ Finset.range (2 * n + 1),
      (((Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / 2) + 1) *
          (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x) - 1)) /
        ((Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / 2) - 1) *
          (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x) + 1))) ^
        ((-1 : ℤ) ^ j * (2 * (n : ℤ) + 1)) *
      (Complex.cos (2 * Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ)) *
          (csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / 2) -
            csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x))) -
        Complex.I * Complex.sin (2 * Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ)) *
          (csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / 2) -
            csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x)))) =
      (2 : ℂ) ^ (-2 * (-1 : ℤ) ^ n * (2 * (n : ℤ) + 1)) *
      (Complex.I * Complex.sin (4 * Complex.exp (Complex.I * (Real.pi : ℂ) * (n : ℂ)) *
          (2 * (n : ℂ) + 1) * Complex.sin (1 / 4 * (2 * (n : ℂ) * x + x)) ^ 2 *
          (csec (((n : ℂ) + 1 / 2) * x) + 2) * csec (2 * (n : ℂ) * x + x)) +
        Complex.cos (4 * Complex.exp (Complex.I * (Real.pi : ℂ) * (n : ℂ)) *
          (2 * (n : ℂ) + 1) * Complex.sin (1 / 4 * (2 * (n : ℂ) * x + x)) ^ 2 *
          (csec (((n : ℂ) + 1 / 2) * x) + 2) * csec (2 * (n : ℂ) * x + x))) *
      (ccsc (1 / 4 * (4 * (n : ℂ) * x + 2 * x + (Real.pi : ℂ))) *
        csec (1 / 4 * (2 * (n : ℂ) * x + x + (Real.pi : ℂ))) *
        (Complex.cos (3 / 4 * (2 * (n : ℂ) * x + x)) -
          Complex.sin (1 / 4 * (2 * (n : ℂ) * x + x)))) ^
        (2 * (-1 : ℤ) ^ n * (2 * (n : ℤ) + 1)) := by
  rw [Finset.prod_mul_distrib]
  refine Eq.trans (congrArg₂ (· * ·)
    (x' := (2 : ℂ) ^ (-2 * (-1 : ℤ) ^ n * (2 * (n : ℤ) + 1)) *
      (ccsc (1 / 4 * (4 * (n : ℂ) * x + 2 * x + (Real.pi : ℂ))) *
        csec (1 / 4 * (2 * (n : ℂ) * x + x + (Real.pi : ℂ))) *
        (Complex.cos (3 / 4 * (2 * (n : ℂ) * x + x)) -
          Complex.sin (1 / 4 * (2 * (n : ℂ) * x + x)))) ^
        (2 * (-1 : ℤ) ^ n * (2 * (n : ℤ) + 1)))
    (y' := Complex.I * Complex.sin (4 * Complex.exp (Complex.I * (Real.pi : ℂ) * (n : ℂ)) *
          (2 * (n : ℂ) + 1) * Complex.sin (1 / 4 * (2 * (n : ℂ) * x + x)) ^ 2 *
          (csec (((n : ℂ) + 1 / 2) * x) + 2) * csec (2 * (n : ℂ) * x + x)) +
        Complex.cos (4 * Complex.exp (Complex.I * (Real.pi : ℂ) * (n : ℂ)) *
          (2 * (n : ℂ) + 1) * Complex.sin (1 / 4 * (2 * (n : ℂ) * x + x)) ^ 2 *
          (csec (((n : ℂ) + 1 / 2) * x) + 2) * csec (2 * (n : ℂ) * x + x))) ?_ ?_) (by ring)
  · simp_rw [sinRatio_div_eq_add_sub, zpow_mul, Finset.prod_zpow]
    have hprod := prod_sinRatio_div_zpow n hx1 hx2 1 1
    simp only [zpow_one] at hprod
    rw [hprod]
    set t : ℂ := 1 / 4 * (2 * (n : ℂ) * x + x)
    have ht4 : (2 * (n : ℂ) + 1) * x = 4 * t := by dsimp [t]; ring
    have ht2 : (2 * (n : ℂ) + 1) * (x / 2) = 2 * t := by dsimp [t]; ring
    rw [ht4, ht2, ← sin_ratio_sq_identity (by rwa [← ht4]) (by rwa [← ht2]),
      show 2 * t + (Real.pi : ℂ) / 4 = 1 / 4 * (4 * (n : ℂ) * x + 2 * x + (Real.pi : ℂ)) by
        dsimp [t]; ring,
      show t + (Real.pi : ℂ) / 4 = 1 / 4 * (2 * (n : ℂ) * x + x + (Real.pi : ℂ)) by
        dsimp [t]; ring,
      show 3 * t = 3 / 4 * (2 * (n : ℂ) * x + x) by dsimp [t]; ring,
      div_pow, show ∀ Y : ℂ, Y ^ 2 / (2 : ℂ) ^ 2 = (2 : ℂ) ^ (-2 : ℤ) * Y ^ (2 : ℤ) by
        intro Y; norm_num; ring,
      mul_zpow, mul_zpow]
  · have hcos_sin_neg : ∀ z : ℂ,
        Complex.cos z - Complex.I * Complex.sin z = Complex.exp (-z * Complex.I) := fun z ↦ by
      rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    have hcos_sin_pos : ∀ z : ℂ,
        Complex.I * Complex.sin z + Complex.cos z = Complex.exp (z * Complex.I) := fun z ↦ by
      rw [Complex.exp_mul_I]; ring
    have hexp_pi_nat : ∀ k : ℕ, Complex.exp (Complex.I * (Real.pi : ℂ) * (k : ℂ)) =
        (-1 : ℂ) ^ k := fun k ↦ by
      rw [show Complex.I * (Real.pi : ℂ) * (k : ℂ) = (k : ℂ) * ((Real.pi : ℂ) * Complex.I) by
        ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    simp_rw [hcos_sin_neg, hcos_sin_pos, hexp_pi_nat]
    rw [← Complex.exp_sum]; congr 1
    simp_rw [show ∀ j : ℕ, -(2 * (-1 : ℂ) ^ j * (csec ((Real.pi : ℂ) * (j : ℂ) /
        (2 * (n : ℂ) + 1) + x / 2) - csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x))) *
        Complex.I = (-2 * Complex.I) * ((-1 : ℂ) ^ j * csec ((Real.pi : ℂ) * (j : ℂ) /
        (2 * (n : ℂ) + 1) + x / 2) - (-1 : ℂ) ^ j * csec ((Real.pi : ℂ) * (j : ℂ) /
        (2 * (n : ℂ) + 1) + x)) by intro j; ring,
      ← Finset.mul_sum, Finset.sum_sub_distrib, sum_alternating_csec n hx2,
      sum_alternating_csec n hx1]
    set u : ℂ := ((n : ℂ) + 1 / 2) * x
    have hcu : Complex.cos u ≠ 0 := by
      rwa [show u = (2 * (n : ℂ) + 1) * (x / 2) by dsimp [u]; ring]
    have hsin_sq : 2 * Complex.sin (u / 2) ^ 2 = 1 - Complex.cos u := by
      have h := Complex.cos_two_mul (u / 2); rw [show 2 * (u / 2) = u by ring] at h
      linear_combination 2 * Complex.sin_sq_add_cos_sq (u / 2) + h
    rw [show 2 * (x / 2) * (n : ℂ) + x / 2 = u by dsimp [u]; ring,
      show 2 * x * (n : ℂ) + x = 2 * u by dsimp [u]; ring,
      show 1 / 4 * (2 * (n : ℂ) * x + x) = u / 2 by dsimp [u]; ring,
      show 2 * (n : ℂ) * x + x = 2 * u by dsimp [u]; ring]
    simp_rw [csec_eq_inv_cos]
    have hmul_rhs : 4 * (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) * Complex.sin (u / 2) ^ 2 *
        ((Complex.cos u)⁻¹ + 2) * (Complex.cos (2 * u))⁻¹ * Complex.I =
        2 * (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) * (1 - Complex.cos u) *
          ((Complex.cos u)⁻¹ + 2) * (Complex.cos (2 * u))⁻¹ * Complex.I := by
      linear_combination 2 * (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) *
        ((Complex.cos u)⁻¹ + 2) * (Complex.cos (2 * u))⁻¹ * Complex.I * hsin_sq
    rw [hmul_rhs, Complex.cos_two_mul]
    have h2cos : 2 * Complex.cos u ^ 2 - 1 ≠ 0 := by
      rw [← Complex.cos_two_mul]; rwa [show 2 * u = (2 * (n : ℂ) + 1) * x by dsimp [u]; ring]
    field_simp [hcu, h2cos]; ring

/-! ### Example 29 (`main.tex:661-668`) -/

/-- **Example 29 (`main.tex:661-668`, Finite trigonometric Euler form)**: alternating finite
product of `(1 - 2 / (1 + sec(j*π/(1+2*n)) * sin m))`. -/
theorem prod_alternating_euler_csec_sin (n : ℕ) {m : ℂ}
    (hm : Complex.cos ((2 * (n : ℂ) + 1) * m) ≠ 0) :
    ∏ j ∈ Finset.range (2 * n + 1),
      (1 - 2 / (1 + csec ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ))) * Complex.sin m)) ^
        ((-1 : ℤ) ^ j) =
      -(Complex.sin (m / 2 + m * (n : ℂ) - (Real.pi : ℂ) / 4) /
          Complex.sin (m / 2 + m * (n : ℂ) + (Real.pi : ℂ) / 4)) ^ (2 * (-1 : ℤ) ^ n) := by
  have hm_neg : Complex.cos ((2 * (n : ℂ) + 1) * (-m)) ≠ 0 := by rwa [mul_neg, Complex.cos_neg]
  have hcos0 : Complex.cos ((2 * (n : ℂ) + 1) * (0 : ℂ)) ≠ 0 := by simp
  have h7 := prod_alternating_cos_add_sin n hm hm_neg
  have hN : (1 + 2 * (n : ℂ)) ≠ 0 := by exact_mod_cast (by omega : 1 + 2 * n ≠ 0)
  have hlhs_rel : ∀ j : ℕ,
      1 - 2 / (1 + csec ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ))) * Complex.sin m) =
      -((Complex.cos (1 / 2 * (m + 2 * (j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + (-m))) +
            Complex.sin ((m - -m) / 2)) /
          (Complex.cos ((m + 2 * m * (n : ℂ) + 2 * (j : ℂ) * (Real.pi : ℂ) + (-m) +
              2 * (n : ℂ) * (-m)) / (2 + 4 * (n : ℂ))) -
            Complex.sin ((m - -m) / 2)))⁻¹ := fun j ↦ by
    set α : ℂ := (j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ))
    have hα_eq : α = (Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + 0 := by dsimp [α]; ring
    have hcos_α : Complex.cos α ≠ 0 := by rw [hα_eq]; exact cos_pi_div_add_ne_zero n hcos0 j
    have hcos_sq : Complex.cos α ^ 2 - Complex.sin m ^ 2 =
        Complex.cos (α + m) * Complex.cos (α - m) := by
      rw [Complex.cos_add, Complex.cos_sub]
      linear_combination -Complex.cos α ^ 2 * (Complex.sin_sq_add_cos_sq m) +
        Complex.sin m ^ 2 * (Complex.sin_sq_add_cos_sq α)
    have hprod_ne : Complex.cos α ^ 2 - Complex.sin m ^ 2 ≠ 0 := by
      rw [hcos_sq]; exact mul_ne_zero
        (by rw [hα_eq, add_zero, add_comm]; exact cos_add_pi_div_ne_zero n hm j)
        (by rw [hα_eq, add_zero, sub_eq_add_neg, add_comm]; exact cos_add_pi_div_ne_zero n hm_neg j)
    have hcsm : Complex.cos α + Complex.sin m ≠ 0 := fun h0 ↦
      hprod_ne (by linear_combination (Complex.cos α - Complex.sin m) * h0)
    rw [show 1 / 2 * (m + 2 * (j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + (-m)) = α by
        dsimp [α]; ring,
      show (m + 2 * m * (n : ℂ) + 2 * (j : ℂ) * (Real.pi : ℂ) + (-m) + 2 * (n : ℂ) * (-m)) /
          (2 + 4 * (n : ℂ)) = α by
        dsimp [α]; rw [show (2 : ℂ) + 4 * (n : ℂ) = 2 * (1 + 2 * (n : ℂ)) by ring]
        field_simp [hN]; ring,
      show (m - -m) / 2 = m by ring, csec_eq_inv_cos, inv_div,
      show 1 + (Complex.cos α)⁻¹ * Complex.sin m = (Complex.cos α + Complex.sin m) / Complex.cos α
        by field_simp [hcos_α],
      div_div_eq_mul_div, one_sub_div hcsm, ← neg_div]
    congr 1; ring
  calc ∏ j ∈ Finset.range (2 * n + 1),
        (1 - 2 / (1 + csec ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ))) * Complex.sin m)) ^
          ((-1 : ℤ) ^ j)
      = (-1 : ℂ) * (∏ j ∈ Finset.range (2 * n + 1),
          ((Complex.cos (1 / 2 * (m + 2 * (j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + (-m))) +
                Complex.sin ((m - -m) / 2)) /
              (Complex.cos ((m + 2 * m * (n : ℂ) + 2 * (j : ℂ) * (Real.pi : ℂ) + (-m) +
                  2 * (n : ℂ) * (-m)) / (2 + 4 * (n : ℂ))) -
                Complex.sin ((m - -m) / 2))) ^ ((-1 : ℤ) ^ j))⁻¹ := by
          rw [← prod_range_zpow_neg_one_pow (by norm_num : (-1 : ℂ) ≠ 0) n,
            ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [hlhs_rel j, ← neg_one_mul, mul_zpow, inv_zpow]
    _ = -(Complex.sin (m / 2 + m * (n : ℂ) - (Real.pi : ℂ) / 4) /
            Complex.sin (m / 2 + m * (n : ℂ) + (Real.pi : ℂ) / 4)) ^ (2 * (-1 : ℤ) ^ n) := by
        rw [h7, ← inv_zpow]
        set u : ℂ := m / 2 + m * (n : ℂ)
        have hsin_minus : Complex.sin (u - (Real.pi : ℂ) / 4) ≠ 0 := fun h0 ↦ hm (by
          rw [show (2 * (n : ℂ) + 1) * m = 2 * (u - (Real.pi : ℂ) / 4) + (Real.pi : ℂ) / 2 by
            dsimp [u]; ring, Complex.cos_add_pi_div_two, Complex.sin_two_mul, h0]; ring)
        have hsin_plus : Complex.sin (u + (Real.pi : ℂ) / 4) ≠ 0 := fun h0 ↦ hm (by
          rw [show (2 * (n : ℂ) + 1) * m = 2 * (u + (Real.pi : ℂ) / 4) - (Real.pi : ℂ) / 2 by
            dsimp [u]; ring, Complex.cos_sub_pi_div_two, Complex.sin_two_mul, h0]; ring)
        have hcos_minus : Complex.cos (u - (Real.pi : ℂ) / 4) =
            Complex.sin (u + (Real.pi : ℂ) / 4) := by
          rw [← Complex.sin_add_pi_div_two]; congr 1; ring
        rw [show 1 / 4 * (m * (2 + 4 * (n : ℂ)) + (Real.pi : ℂ)) = u + (Real.pi : ℂ) / 4 by
            dsimp [u]; ring,
          show 1 / 4 * ((Real.pi : ℂ) + 2 * (-m) + 4 * (n : ℂ) * (-m)) =
            -(u - (Real.pi : ℂ) / 4) by dsimp [u]; ring,
          show m * (1 / 2 + (n : ℂ)) - (Real.pi : ℂ) / 4 = u - (Real.pi : ℂ) / 4 by
            dsimp [u]; ring,
          Complex.tan_neg, Complex.tan_eq_sin_div_cos, hcos_minus,
          show (-Complex.sin (u + (Real.pi : ℂ) / 4) /
              (-(Complex.sin (u - (Real.pi : ℂ) / 4) / Complex.sin (u + (Real.pi : ℂ) / 4)) *
                Complex.sin (u - (Real.pi : ℂ) / 4)))⁻¹ =
            (Complex.sin (u - (Real.pi : ℂ) / 4) / Complex.sin (u + (Real.pi : ℂ) / 4)) ^
              (2 : ℤ) from by field_simp [hsin_minus, hsin_plus],
          ← zpow_mul, mul_comm (2 : ℤ) ((-1 : ℤ) ^ n)]
        ring

end Papers.arxiv_2306_12565
