module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Detlefs, Wolfdieter Lang, "Improved
   Formula for the Multi-Section of the Linear Three-Term Recurrence Sequence",
   arXiv:2304.12937, https://arxiv.org/abs/2304.12937. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12937.MultiSection
public import Papers.arxiv_2304_12937.HoradamChebyshev
public import PaperLib.Algebra.LinearRecurrence.ChebyshevSection
public import PaperLib.RingTheory.PowerSeries.Multisection

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Multi-Section Theorems for Horadam Sequences and Chebyshev Polynomials

Formalization of Sections 4 and 5 of Gary Detlefs and Wolfdieter Lang, *"Improved Formula for
the Multi-Section of the Linear Three-Term Recurrence Sequence"* (`arXiv:2304.12937`), under
standard Lean axioms.

## Main declarations

* `lucasTriangleT`, `lucasTriangleT_elkins`, `lucasTriangleRowPoly`, `lucasTriangle_ogf`:
  OEIS A034807 Lucas--Chebyshev triangle, Elkins's factorial closed form, and Jovovic's o.g.f.
* `horadamSumVal`, `horadamSumVal_eq_sum_elkins`, `lemma1_part_i`, `lemma1_part_ii`,
  `lemma1_part_iii`, `lemma1_part_iii_div`: Horadam trace sum `SUM(r, s; m)` and Lemma 1.
* `lemma2_eq52`, `lemma2_eq53`, `lemma2_eq54`, `arrayAR`, `arrayAS`,
  `sum_arrayAR_add_sum_arrayAS_eq`, `section5_poly_identity`: Lemma 2 bisections, Section 5
  anti-diagonal arrays `AR` and `AS`, and the Section 5 polynomial factorization identity.
* `gsmlOgf`, `gsmlOgf_eq`, `gsmlOgf_eq_div`, `gsmlOgf_eq_gh01mlOgf`, `signTwistC`,
  `complexSignTwistC`, `chebS_multisection_eq`, `chebS_multisection_zero_eq`,
  `chebS_multisection_complex`, `chebS_multisection_zero_complex`: `GSml` and `S` multi-sections.
* `gh01mlOgf`, `ghmlOgf`, `gh01mlOgf_eq`, `gh01mlOgf_chebR_eq`, `horadam01Z_multisection_eq`,
  `horadam01Z_multisection_zero_eq`, `horadam01Seq_multisection_eq`,
  `horadam01Seq_multisection_zero_eq`, `ghmlOgf_eq_gsmlOgf`, `ghmlOgf_eq`,
  `ghmlOgf_eq_of_horadamSeq_multisection`, `horadamSeq_multisection_eq`,
  `horadamZ_multisection_eq`: `GH01ml`, `H01`, `GHml`, and `H` multi-section theorems.

## Source correspondence

* Section 4: Eq. (30) (`horadamSeq_multisection_eq`, `horadamZ_multisection_eq`,
  `horadamSeq_multisection_comm`), Eqs. (31)–(36) (`horadamSumVal`, `horadamSumVal_eq_sum_elkins`,
  `lucasTriangleT`, `lucasTriangleT_elkins`, `lucasTriangleRowPoly`, `lucasTriangle_ogf`),
  Lemma 1 Eqs. (37)–(39) (`lemma1_part_i`..`lemma1_part_iii`), Example 2 Eq. (40)
  (`fibonacci_trisection_part0`..`part2`, `fibonacci_trisection_part1_source_discrepancy`),
  Eqs. (41)–(49) & Examples 4–5 (`ghmlOgf`, `ghmlOgf_eq`, `horadam01Z_multisection_eq`,
  `horadam01Seq_multisection_eq`, `gh01mlOgf`, `gh01mlOgf_eq`, `gh01mlOgf_chebR_eq`, `signTwistC`,
  `complexSignTwistC`, `complexSignTwistC_one_periodic`, `chebS_multisection_eq`,
  `chebS_multisection_zero_eq`, `gsmlOgf`, `gsmlOgf_eq_gh01mlOgf`, `gsmlOgf_eq`,
  `chebyshev_trisection_examples`).
* Section 5: Eq. (50) (`ghmlOgf_eq_gsmlOgf`, `ghmlOgf_eq_of_gsmlOgf`), Eq. (51) & arrays
  (`arrayAR`, `arrayAS`, `arrayAR_antidiag_eq_zero`, `arrayAS_antidiag_eq_zero`,
  `sum_arrayAR_add_sum_arrayAS_eq`, `section5_poly_identity`,
  `gsmlOgf_natCast_eq_of_section5_poly`), and Lemma 2 Eqs. (52)–(54) (`lemma2_eq52`..`lemma2_eq54`).
  (Alternative bisections and generating-function examples live in `BisectionAndExamples`.)

## Formalization Notes

1. **Sign error in Example 2, Eq. (40) (`arXiv:2304.12937`, line 304):**
   Line 304 prints `-i^n (S(n, -4i) + i S(n - 1, -4i))` for `F(3n + 1)`; the prefactor is `+i^n`
   (`F(1) = 1` vs `-1` at `n = 0`; see `fibonacci_trisection_part1` and
   `fibonacci_trisection_part1_source_discrepancy`).
2. **Typesetting omissions in Eq. (43) and Section 5 array prose (`arXiv:2304.12937`,
   lines 328, 480, 488):**
   Line 328 prints `H0(r', s'; n - 1)` for `H01(r', s'; n - 1)`, and lines 480 and 488 omit the
   column multiplier `-y` on column `i = 1` from `(1 - y x + x^2)` in `AR(l, i)` and `AS(l, i)`
   while including it in the anti-diagonal sums; `arrayAR` and `arrayAS` include `(1, -y, 1)`.
-/

@[expose] public section

namespace Papers.arxiv_2304_12937

open scoped PowerSeries

private lemma eq_mul_unit_inv_of_mul_eq {R : Type*} [CommRing R] {d f num : R}
    (hd : IsUnit d) (h : d * f = num) : f = num * ((hd.unit⁻¹ : Rˣ) : R) := by
  have hinv : ((hd.unit⁻¹ : Rˣ) : R) * d = 1 := hd.unit.inv_mul
  rw [← one_mul f, ← hinv, mul_assoc, h, mul_comm]

private lemma rescale_C_eq' {R : Type*} [CommRing R] (x c : R) :
    PowerSeries.rescale x (PowerSeries.C c) = PowerSeries.C c := by
  ext n; rcases eq_or_ne n 0 with rfl | hn
  · simp [PowerSeries.coeff_rescale]
  · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C, ite_eq_right hn, mul_zero]

/-! ### 1. Lucas Triangle (OEIS A034807), Elkins & Jovovic Formulas, `SUM`, and Lemma 1 -/

section LucasTriangleAndLemma1

/-- The irregular Lucas--Chebyshev triangle `T(n, k)` (OEIS A034807). -/
def lucasTriangleT (n k : ℕ) : ℕ := Polynomial.lucasTriangle n k

/-- Definitional formula for `lucasTriangleT`. -/
theorem lucasTriangleT_def (n k : ℕ) : lucasTriangleT n k = Polynomial.lucasTriangle n k := rfl

@[simp] theorem lucasTriangleT_zero_zero : lucasTriangleT 0 0 = 2 :=
  Polynomial.lucasTriangle_zero_zero

@[simp] theorem lucasTriangleT_zero_succ (k : ℕ) : lucasTriangleT 0 (k + 1) = 0 :=
  Polynomial.lucasTriangle_zero_succ k

/-- Row `0` characterization `lucasTriangleT 0 k = if k = 0 then 2 else 0`. -/
theorem lucasTriangleT_zero (k : ℕ) : lucasTriangleT 0 k = if k = 0 then 2 else 0 := by
  cases k <;> simp

theorem lucasTriangleT_one_zero : lucasTriangleT 1 0 = 1 :=
  Polynomial.lucasTriangle_one_zero

@[simp] theorem lucasTriangleT_one_succ (k : ℕ) : lucasTriangleT 1 (k + 1) = 0 :=
  Polynomial.lucasTriangle_one_succ k

/-- Row `1` characterization `lucasTriangleT 1 k = if k = 0 then 1 else 0`. -/
theorem lucasTriangleT_one (k : ℕ) : lucasTriangleT 1 k = if k = 0 then 1 else 0 := by
  cases k with
  | zero => exact lucasTriangleT_one_zero
  | succ k => simp

@[simp] theorem lucasTriangleT_add_two_zero (n : ℕ) :
    lucasTriangleT (n + 2) 0 = lucasTriangleT (n + 1) 0 :=
  Polynomial.lucasTriangle_add_two_zero n

@[simp] theorem lucasTriangleT_add_two_succ (n k : ℕ) :
    lucasTriangleT (n + 2) (k + 1) = lucasTriangleT (n + 1) (k + 1) + lucasTriangleT n k :=
  Polynomial.lucasTriangle_add_two_succ n k

@[simp] theorem lucasTriangleT_col_zero {n : ℕ} (hn : 1 ≤ n) : lucasTriangleT n 0 = 1 :=
  Polynomial.lucasTriangle_col_zero hn

/-- Support bound `lucasTriangleT n k = 0` whenever `n / 2 < k`. -/
theorem lucasTriangleT_eq_zero_of_lt {n k : ℕ} (hk : n / 2 < k) : lucasTriangleT n k = 0 :=
  Polynomial.lucasTriangle_eq_zero_of_lt hk

/-- Binomial identity `lucasTriangleT n k = choose (n - k) k + choose (n - k - 1) (k - 1)`. -/
theorem lucasTriangleT_eq_choose_add {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    lucasTriangleT n k = Nat.choose (n - k) k + Nat.choose (n - k - 1) (k - 1) :=
  Polynomial.lucasTriangle_eq_choose_add hn hk

/-- **Elkins's factorial closed form** over `ℚ`. -/
theorem lucasTriangleT_elkins {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n / 2) :
    (lucasTriangleT n k : ℚ) =
      (n : ℚ) * (Nat.factorial (n - 1 - k) : ℚ) /
        ((Nat.factorial k : ℚ) * (Nat.factorial (n - 2 * k) : ℚ)) := by
  have h := Polynomial.lucasTriangle_cast_eq_div (K := ℚ) hn hk; push_cast at h; exact h

/-- **Elkins's factorial closed form** over any characteristic-zero field `K`. -/
theorem lucasTriangleT_elkins_field {K : Type*} [Field K] [CharZero K] {n k : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n / 2) :
    (lucasTriangleT n k : K) =
      (n : K) * (Nat.factorial (n - 1 - k) : K) /
        ((Nat.factorial k : K) * (Nat.factorial (n - 2 * k) : K)) := by
  have h := Polynomial.lucasTriangle_cast_eq_div (K := K) hn hk; push_cast at h; exact h

/-- The `n`-th row polynomial of the Lucas triangle evaluated at `y`. -/
noncomputable def lucasTriangleRowPoly (R : Type*) [Semiring R] (y : R) (n : ℕ) : R :=
  (Polynomial.lucasTrianglePoly R n).eval y

/-- Definitional formula for `lucasTriangleRowPoly`. -/
theorem lucasTriangleRowPoly_def (R : Type*) [Semiring R] (y : R) (n : ℕ) :
    lucasTriangleRowPoly R y n = (Polynomial.lucasTrianglePoly R n).eval y := rfl

/-- Explicit finite-sum expansion of `lucasTriangleRowPoly R y n`. -/
theorem lucasTriangleRowPoly_eq_sum (R : Type*) [CommSemiring R] (y : R) (n : ℕ) :
    lucasTriangleRowPoly R y n =
      ∑ k ∈ Finset.range (n / 2 + 1), (lucasTriangleT n k : R) * y ^ k := by
  rw [lucasTriangleRowPoly_def, Polynomial.lucasTrianglePoly_def]
  change (Polynomial.evalRingHom y) _ = _; rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (Polynomial.monomial k (Polynomial.lucasTriangle n k : R)).eval y = _
  rw [Polynomial.eval_monomial, lucasTriangleT_def]

@[simp] theorem lucasTriangleRowPoly_zero (R : Type*) [Semiring R] (y : R) :
    lucasTriangleRowPoly R y 0 = 2 := by
  rw [lucasTriangleRowPoly_def, Polynomial.lucasTrianglePoly_zero, Polynomial.eval_ofNat]

@[simp] theorem lucasTriangleRowPoly_one (R : Type*) [Semiring R] (y : R) :
    lucasTriangleRowPoly R y 1 = 1 := by
  rw [lucasTriangleRowPoly_def, Polynomial.lucasTrianglePoly_one, Polynomial.eval_one]

/-- Two-step recurrence for `lucasTriangleRowPoly`. -/
theorem lucasTriangleRowPoly_add_two (R : Type*) [CommSemiring R] (y : R) (n : ℕ) :
    lucasTriangleRowPoly R y (n + 2) =
      lucasTriangleRowPoly R y (n + 1) + y * lucasTriangleRowPoly R y n := by
  simp only [lucasTriangleRowPoly_def, Polynomial.lucasTrianglePoly_add_two,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]

/-- **Jovovic's generating function for the Lucas triangle row polynomials.** -/
theorem lucasTriangle_ogf (R : Type*) [CommRing R] (y : R) :
    (1 - PowerSeries.X - PowerSeries.C y * PowerSeries.X ^ 2) *
        PowerSeries.mk (lucasTriangleRowPoly R y) =
      2 - PowerSeries.X :=
  Polynomial.ogf_lucasTrianglePoly R y

/-- Explicit unit-inverse fraction formula for Jovovic's Lucas triangle generating function. -/
theorem lucasTriangle_ogf_eq_div (R : Type*) [CommRing R] (y : R) :
    PowerSeries.mk (lucasTriangleRowPoly R y) =
      (2 - PowerSeries.X) * ((isUnit_horadamDenomSeries (1 : R) y).unit⁻¹).val := by
  refine eq_mul_unit_inv_of_mul_eq (isUnit_horadamDenomSeries (1 : R) y) ?_
  simpa only [map_one, one_mul] using lucasTriangle_ogf R y

/-- The Horadam multi-section trace polynomial `SUM(r, s; m)`. -/
noncomputable def horadamSumVal {R : Type*} [Semiring R] (r s : R) (m : ℕ) : R :=
  LinearRecurrence.horadamSum r s m

/-- Definitional formula for `horadamSumVal`. -/
theorem horadamSumVal_def {R : Type*} [Semiring R] (r s : R) (m : ℕ) :
    horadamSumVal r s m = LinearRecurrence.horadamSum r s m := rfl

@[simp] theorem horadamSumVal_zero {R : Type*} [Semiring R] (r s : R) :
    horadamSumVal r s 0 = 2 := LinearRecurrence.horadamSum_zero r s

@[simp] theorem horadamSumVal_one {R : Type*} [Semiring R] (r s : R) :
    horadamSumVal r s 1 = r := LinearRecurrence.horadamSum_one r s

/-- Two-step recurrence for `horadamSumVal`. -/
theorem horadamSumVal_add_two {R : Type*} [CommSemiring R] (r s : R) (m : ℕ) :
    horadamSumVal r s (m + 2) = r * horadamSumVal r s (m + 1) + s * horadamSumVal r s m :=
  LinearRecurrence.horadamSum_add_two r s m

/-- Row-polynomial evaluation form of `horadamSumVal` for `r ≠ 0`. -/
theorem horadamSumVal_eq_pow_mul_lucasTriangleRowPoly {K : Type*} [Field K]
    {r : K} (hr : r ≠ 0) (s : K) (m : ℕ) :
    horadamSumVal r s m = r ^ m * lucasTriangleRowPoly K (s / r ^ 2) m :=
  LinearRecurrence.horadamSum_eq_pow_mul_eval hr s m

/-- Explicit Lucas-triangle sum formula for `horadamSumVal r s m` when `r ≠ 0`. -/
theorem horadamSumVal_eq_sum_elkins {K : Type*} [Field K]
    {r : K} (hr : r ≠ 0) (s : K) (m : ℕ) :
    horadamSumVal r s m =
      r ^ m * ∑ k ∈ Finset.range (m / 2 + 1), (lucasTriangleT m k : K) * (s / r ^ 2) ^ k := by
  rw [horadamSumVal_eq_pow_mul_lucasTriangleRowPoly hr s m, lucasTriangleRowPoly_eq_sum]

/-- Horadam trace sum identity `horadamSumVal r s m = horadamSeq 2 r r s m`. -/
theorem lemma1_part_i {R : Type*} [CommRing R] (r s : R) (m : ℕ) :
    horadamSumVal r s m = horadamSeq 2 r r s m :=
  LinearRecurrence.horadamSum_eq_horadam r s m

/-- Two-sided Horadam trace identity
`horadamSumVal r s m = s * horadam01Z r s (m - 1) + horadam01Z r s (m + 1)`. -/
theorem lemma1_part_ii {K : Type*} [Field K] (r : K) {s : K} (hs : s ≠ 0) (m : ℕ) :
    horadamSumVal r s m =
      s * horadam01Z r s ((m : ℤ) - 1) + horadam01Z r s ((m : ℤ) + 1) :=
  LinearRecurrence.horadamSum_eq_lucasUZ r hs m

/-- One-sided shifted Horadam trace identity
`horadamSumVal r s (m + 1) = s * horadam01Seq r s m + horadam01Seq r s (m + 2)`. -/
theorem lemma1_part_ii_nat {R : Type*} [CommRing R] (r s : R) (m : ℕ) :
    horadamSumVal r s (m + 1) = s * horadam01Seq r s m + horadam01Seq r s (m + 2) :=
  LinearRecurrence.horadamSum_succ_eq_horadam r s m

/-- Chebyshev `R` representation of `horadamSumVal` over a commutative ring: whenever
`σ ^ 2 = -s` and `σ * y = r`, `horadamSumVal r s m = σ ^ m * chebR R m y`. -/
theorem lemma1_part_iii {R : Type*} [CommRing R] {r s σ y : R}
    (hσ : σ ^ 2 = -s) (hy : σ * y = r) (m : ℕ) :
    horadamSumVal r s m = σ ^ m * chebR R m y := by
  rw [horadamSumVal_def, chebR_eq_chebyshevC,
    LinearRecurrence.pow_mul_chebyshevC_eq_horadamSum hσ hy m]

/-- Chebyshev `R` representation of `horadamSumVal` over a field `K`: whenever `σ ^ 2 = -s` and
`σ ≠ 0`, `horadamSumVal r s m = σ ^ m * chebR K m (r / σ)`. -/
theorem lemma1_part_iii_div {K : Type*} [Field K] {r s σ : K}
    (hσ : σ ^ 2 = -s) (hσ0 : σ ≠ 0) (m : ℕ) :
    horadamSumVal r s m = σ ^ m * chebR K m (r / σ) :=
  lemma1_part_iii hσ (mul_div_cancel₀ r hσ0) m

end LucasTriangleAndLemma1

/-! ### 2. Alternative Chebyshev Bisections and Polynomial `m`-Section Identity -/

section Lemma2AndSection5Arrays

/-- First alternative odd-index Chebyshev bisection:
`chebS R (2 * m - 1) y = chebS R (m - 1) y * chebR R m y`. -/
theorem lemma2_eq52 (R : Type*) [CommRing R] (m : ℤ) (y : R) :
    chebS R (2 * m - 1) y = chebS R (m - 1) y * chebR R m y := by
  have h := congr_arg (Polynomial.eval y) (Polynomial.Chebyshev.S_two_mul_sub_one R m)
  simpa only [Polynomial.eval_mul, ← chebS_def, ← chebR_eq_chebyshevC] using h

/-- Second alternative even-index Chebyshev bisection:
`chebS R (2 * (m - 1)) y = 1 + chebS R (m - 2) y * chebR R m y`. -/
theorem lemma2_eq53 (R : Type*) [CommRing R] (m : ℤ) (y : R) :
    chebS R (2 * (m - 1)) y = 1 + chebS R (m - 2) y * chebR R m y := by
  have h := congr_arg (Polynomial.eval y) (Polynomial.Chebyshev.S_two_mul_sub_two R m)
  simpa only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, ← chebS_def,
    ← chebR_eq_chebyshevC] using h

/-- Even-index alternative Chebyshev bisection:
`chebS R (2 * m) y = chebS R m y * chebR R m y - 1`. -/
theorem lemma2_eq54 (R : Type*) [CommRing R] (m : ℤ) (y : R) :
    chebS R (2 * m) y = chebS R m y * chebR R m y - 1 := by
  have h := congr_arg (Polynomial.eval y) (Polynomial.Chebyshev.S_two_mul R m)
  simpa only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, ← chebS_def,
    ← chebR_eq_chebyshevC] using h

/-- Natural-number specialization of `lemma2_eq52` for `m ≥ 1`. -/
theorem lemma2_eq52_nat (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) (y : R) :
    chebS R (2 * m - 1 : ℕ) y = chebS R (m - 1 : ℕ) y * chebR R m y := by
  have h := lemma2_eq52 R m y
  rwa [show (2 : ℤ) * (m : ℤ) - 1 = ((2 * m - 1 : ℕ) : ℤ) by omega,
    show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega] at h

/-- Natural-number specialization of `lemma2_eq53` for `m ≥ 1`. -/
theorem lemma2_eq53_nat (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) (y : R) :
    chebS R (2 * (m - 1) : ℕ) y = 1 + chebS R ((m : ℤ) - 2) y * chebR R m y := by
  have h := lemma2_eq53 R m y
  rwa [show (2 : ℤ) * ((m : ℤ) - 1) = ((2 * (m - 1) : ℕ) : ℤ) by omega] at h

/-- Natural-number specialization of `lemma2_eq54`. -/
theorem lemma2_eq54_nat (R : Type*) [CommRing R] (m : ℕ) (y : R) :
    chebS R (2 * m : ℕ) y = chebS R m y * chebR R m y - 1 := by
  have h := lemma2_eq54 R m y
  rwa [show (2 : ℤ) * (m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; ring] at h

/-- Column weights `(1, -y, 1)` from `1 - y * X + X ^ 2`. -/
def section5ColWeight (R : Type*) [CommRing R] (y : R) (i : Fin 3) : R :=
  if i = 0 then 1 else if i = 1 then -y else 1

/-- Definitional formula for `section5ColWeight`. -/
theorem section5ColWeight_def (R : Type*) [CommRing R] (y : R) (i : Fin 3) :
    section5ColWeight R y i = if i = 0 then 1 else if i = 1 then -y else 1 := rfl

@[simp] theorem section5ColWeight_zero (R : Type*) [CommRing R] (y : R) :
    section5ColWeight R y 0 = 1 := rfl

@[simp] theorem section5ColWeight_one (R : Type*) [CommRing R] (y : R) :
    section5ColWeight R y 1 = -y := rfl

@[simp] theorem section5ColWeight_two (R : Type*) [CommRing R] (y : R) :
    section5ColWeight R y 2 = 1 := rfl

private lemma sum_section5ColWeight (R : Type*) [CommRing R] (y : R) :
    ∑ i : Fin 3, Polynomial.C (section5ColWeight R y i) * Polynomial.X ^ (i : ℕ) =
      1 - Polynomial.C y * Polynomial.X + Polynomial.X ^ 2 := by
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, Fin.val_two,
    section5ColWeight_zero, section5ColWeight_one, section5ColWeight_two, map_one, map_neg]; ring

/-- The `(l, i)` entry (`l < m`, `i : Fin 3`) of the `R`-term anti-diagonal array. -/
noncomputable def arrayAR (R : Type*) [CommRing R] (m : ℕ) (y : R) (l : ℕ) (i : Fin 3) :
    Polynomial R :=
  Polynomial.C (section5ColWeight R y i * (-chebR R m y * chebS R l y)) *
    Polynomial.X ^ (m + l + (i : ℕ))

/-- Definitional formula for `arrayAR`. -/
theorem arrayAR_def (R : Type*) [CommRing R] (m : ℕ) (y : R) (l : ℕ) (i : Fin 3) :
    arrayAR R m y l i =
      Polynomial.C (section5ColWeight R y i * (-chebR R m y * chebS R l y)) *
        Polynomial.X ^ (m + l + (i : ℕ)) := rfl

/-- The `(l, i)` entry (`l < m`, `i : Fin 3`) of the pure-`S` anti-diagonal array. -/
noncomputable def arrayAS (R : Type*) [CommRing R] (m : ℕ) (y : R) (l : ℕ) (i : Fin 3) :
    Polynomial R :=
  Polynomial.C (section5ColWeight R y i) *
    (Polynomial.C (chebS R l y) * Polynomial.X ^ (l + (i : ℕ)) +
      Polynomial.C (chebS R (m + l) y) * Polynomial.X ^ (m + l + (i : ℕ)))

/-- Definitional formula for `arrayAS`. -/
theorem arrayAS_def (R : Type*) [CommRing R] (m : ℕ) (y : R) (l : ℕ) (i : Fin 3) :
    arrayAS R m y l i =
      Polynomial.C (section5ColWeight R y i) *
        (Polynomial.C (chebS R l y) * Polynomial.X ^ (l + (i : ℕ)) +
          Polynomial.C (chebS R (m + l) y) * Polynomial.X ^ (m + l + (i : ℕ))) := rfl

/-- Anti-diagonal cancellation in `arrayAR` for `2 ≤ j`. -/
theorem arrayAR_antidiag_eq_zero (R : Type*) [CommRing R] (m : ℕ) (y : R) {j : ℕ}
    (hj : 2 ≤ j) :
    arrayAR R m y j 0 + arrayAR R m y (j - 1) 1 + arrayAR R m y (j - 2) 2 = 0 := by
  have hrec := chebS_add_two R ((j : ℤ) - 2) y
  rw [show (j : ℤ) - 2 + 2 = (j : ℤ) by ring, show (j : ℤ) - 2 + 1 = ((j - 1 : ℕ) : ℤ) by omega,
    show (j : ℤ) - 2 = ((j - 2 : ℕ) : ℤ) by omega] at hrec
  simp only [arrayAR_def, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero,
    section5ColWeight_zero, section5ColWeight_one, section5ColWeight_two,
    show m + (j - 1) + 1 = m + j by omega, show m + (j - 2) + 2 = m + j by omega,
    map_one, map_mul, map_neg]
  have hS : Polynomial.C (chebS R j y) =
      Polynomial.C y * Polynomial.C (chebS R (j - 1 : ℕ) y) -
        Polynomial.C (chebS R (j - 2 : ℕ) y) := by rw [hrec, map_sub, map_mul]
  linear_combination -Polynomial.C (chebR R m y) * Polynomial.X ^ (m + j) * hS

/-- Anti-diagonal cancellation in `arrayAS` for `2 ≤ j`. -/
theorem arrayAS_antidiag_eq_zero (R : Type*) [CommRing R] (m : ℕ) (y : R) {j : ℕ}
    (hj : 2 ≤ j) :
    arrayAS R m y j 0 + arrayAS R m y (j - 1) 1 + arrayAS R m y (j - 2) 2 = 0 := by
  have hrec1 := chebS_add_two R ((j : ℤ) - 2) y
  rw [show (j : ℤ) - 2 + 2 = (j : ℤ) by ring, show (j : ℤ) - 2 + 1 = ((j - 1 : ℕ) : ℤ) by omega,
    show (j : ℤ) - 2 = ((j - 2 : ℕ) : ℤ) by omega] at hrec1
  have hrec2 := chebS_add_two R ((m : ℤ) + (j : ℤ) - 2) y
  rw [show (m : ℤ) + (j : ℤ) - 2 + 2 = (m : ℤ) + (j : ℤ) by ring,
    show (m : ℤ) + (j : ℤ) - 2 + 1 = (m : ℤ) + ((j - 1 : ℕ) : ℤ) by omega,
    show (m : ℤ) + (j : ℤ) - 2 = (m : ℤ) + ((j - 2 : ℕ) : ℤ) by omega] at hrec2
  simp only [arrayAS_def, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero,
    show (j - 1) + 1 = j by omega, show (j - 2) + 2 = j by omega,
    show m + (j - 1) + 1 = m + j by omega, show m + (j - 2) + 2 = m + j by omega,
    section5ColWeight_zero, section5ColWeight_one, section5ColWeight_two, map_one, map_neg]
  have hS1 : Polynomial.C (chebS R j y) =
      Polynomial.C y * Polynomial.C (chebS R (j - 1 : ℕ) y) -
        Polynomial.C (chebS R (j - 2 : ℕ) y) := by rw [hrec1, map_sub, map_mul]
  have hS2 : Polynomial.C (chebS R ((m : ℤ) + (j : ℤ)) y) =
      Polynomial.C y * Polynomial.C (chebS R ((m : ℤ) + ((j - 1 : ℕ) : ℤ)) y) -
        Polynomial.C (chebS R ((m : ℤ) + ((j - 2 : ℕ) : ℤ)) y) := by
    rw [hrec2, map_sub, map_mul]
  linear_combination Polynomial.X ^ j * hS1 + Polynomial.X ^ (m + j) * hS2

/-- **Array decomposition identity:** the sum of all entries of `arrayAR` and `arrayAS` equals
the right-hand side of `section5_poly_identity`. -/
theorem sum_arrayAR_add_sum_arrayAS_eq (R : Type*) [CommRing R] (m : ℕ) (y : R) :
    (∑ l ∈ Finset.range m, ∑ i : Fin 3, arrayAR R m y l i) +
      (∑ l ∈ Finset.range m, ∑ i : Fin 3, arrayAS R m y l i) =
      (1 - Polynomial.C y * Polynomial.X + Polynomial.X ^ 2) *
        ∑ l ∈ Finset.range m, Polynomial.X ^ l *
          (Polynomial.C (chebS R l y) -
            Polynomial.C (chebS R l y * chebR R m y - chebS R (m + l) y) *
              Polynomial.X ^ m) := by
  rw [← Finset.sum_add_distrib, ← sum_section5ColWeight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp1 : (Polynomial.X : Polynomial R) ^ (i : ℕ) * Polynomial.X ^ l =
      Polynomial.X ^ (l + (i : ℕ)) := by rw [← pow_add, add_comm]
  have hp2 : (Polynomial.X : Polynomial R) ^ (i : ℕ) * (Polynomial.X ^ l * Polynomial.X ^ m) =
      Polynomial.X ^ (m + l + (i : ℕ)) := by rw [← pow_add, ← pow_add]; congr 1; omega
  simp only [arrayAR_def, arrayAS_def, mul_sub, mul_add, map_mul, map_neg, map_sub, mul_assoc]
  rw [← hp1, ← hp2]; ring

/-- Polynomial `m`-section factorization identity for `1 - C (chebR R m y) * X ^ m + X ^ (2 * m)`.
-/
theorem section5_poly_identity (R : Type*) [CommRing R] (m : ℕ) (y : R) :
    1 - Polynomial.C (chebR R m y) * Polynomial.X ^ m + Polynomial.X ^ (2 * m) =
      (1 - Polynomial.C y * Polynomial.X + Polynomial.X ^ 2) *
        ∑ l ∈ Finset.range m, Polynomial.X ^ l *
          (Polynomial.C (chebS R l y) -
            Polynomial.C (chebS R l y * chebR R m y - chebS R (m + l) y) *
              Polynomial.X ^ m) := by
  have h := Polynomial.Chebyshev.one_sub_C_mul_X_pow_add_X_pow_two_mul R m y
  simpa only [← chebR_eq_chebyshevC, ← chebS_def] using h

end Lemma2AndSection5Arrays

/-! ### 3. Main Theorems for `GSml`, Sign Twists, and `S` -/

section MultisectionSAndGSml

/-- The `l`-th part of the `m`-section ordinary generating function `GSml(m, l; y; X)`. -/
noncomputable def gsmlOgf (R : Type*) [CommRing R] (m : ℕ) (l : ℤ) (y : R) : PowerSeries R :=
  PowerSeries.mk fun n : ℕ ↦ chebS R ((m : ℤ) * n + l) y

/-- Definitional formula for `gsmlOgf`. -/
theorem gsmlOgf_def (R : Type*) [CommRing R] (m : ℕ) (l : ℤ) (y : R) :
    gsmlOgf R m l y = PowerSeries.mk fun n : ℕ ↦ chebS R ((m : ℤ) * n + l) y := rfl

@[simp] theorem coeff_gsmlOgf (R : Type*) [CommRing R] (m : ℕ) (l : ℤ) (y : R) (n : ℕ) :
    PowerSeries.coeff n (gsmlOgf R m l y) = chebS R ((m : ℤ) * n + l) y :=
  PowerSeries.coeff_mk n _

/-- Agreement of `gsmlOgf R m (l : ℤ) y` with `sectionOgf m l (ogfChebS R y)` for `m, l : ℕ`. -/
theorem gsmlOgf_natCast_eq_sectionOgf (R : Type*) [CommRing R] (m l : ℕ) (y : R) :
    gsmlOgf R m (l : ℤ) y = sectionOgf m l (ogfChebS R y) := by
  ext n; rw [coeff_gsmlOgf, coeff_sectionOgf, coeff_ogfChebS, Nat.cast_add, Nat.cast_mul]

/-- **Main Theorem for `GSml`:** for all `m : ℕ` and all `l : ℤ` (including `l = -1, -2`),
`(1 - C (chebR R m y) * X + X ^ 2) * gsmlOgf R m l y =`
`C (chebS R l y) - C (chebS R l y * chebR R m y - chebS R (m + l) y) * X`. -/
theorem gsmlOgf_eq (R : Type*) [CommRing R] (m : ℕ) (l : ℤ) (y : R) :
    (1 - PowerSeries.C (chebR R m y) * PowerSeries.X + PowerSeries.X ^ 2) *
        gsmlOgf R m l y =
      PowerSeries.C (chebS R l y) -
        PowerSeries.C (chebS R l y * chebR R m y - chebS R (m + l) y) * PowerSeries.X := by
  ext n; rw [add_mul, sub_mul, one_mul]; simp only [mul_assoc]
  rcases n with _ | _ | n
  · simp only [map_add, map_sub, coeff_gsmlOgf, Nat.cast_zero, mul_zero, zero_add,
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, sub_zero, add_zero]
  · simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul']; ring
  · have hcs := congr_arg (Polynomial.eval y)
      (Polynomial.Chebyshev.S_mul_add R m 2 ((m : ℤ) * ((n : ℤ) + 1) + l - m))
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
      show (2 : ℤ) - 1 = 1 by ring, show (2 : ℤ) - 2 = 0 by ring,
      Polynomial.Chebyshev.S_one, Polynomial.Chebyshev.S_zero, Polynomial.one_comp,
      Polynomial.eval_X, mul_one, ← chebS_def, ← chebR_eq_chebyshevC] at hcs
    rw [show (m : ℤ) * 2 + ((m : ℤ) * ((n : ℤ) + 1) + l - m) =
        (m : ℤ) * ((n + 2 : ℕ) : ℤ) + l by push_cast; ring,
      show (m : ℤ) + ((m : ℤ) * ((n : ℤ) + 1) + l - m) =
        (m : ℤ) * ((n + 1 : ℕ) : ℤ) + l by push_cast; ring,
      show (m : ℤ) * ((n : ℤ) + 1) + l - m = (m : ℤ) * (n : ℤ) + l by ring] at hcs
    simp only [map_add, map_sub, sub_mul, coeff_gsmlOgf, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul', show 2 ≤ n + 1 + 1 by omega,
      ↓reduceIte, show n + 1 + 1 - 2 = n by omega, PowerSeries.coeff_C, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, PowerSeries.coeff_X, ite_eq_right (by omega : n + 1 + 1 ≠ 1)]
    linear_combination hcs

/-- Polynomial-factorization derivation of `gsmlOgf` for `m ≠ 0` and `l < m` via
`section5_poly_identity`. -/
theorem gsmlOgf_natCast_eq_of_section5_poly (R : Type*) [CommRing R] {m : ℕ} (hm : m ≠ 0)
    {l : ℕ} (hl : l < m) (y : R) :
    (1 - PowerSeries.C (chebR R m y) * PowerSeries.X + PowerSeries.X ^ 2) *
        gsmlOgf R m (l : ℤ) y =
      PowerSeries.C (chebS R l y) -
        PowerSeries.C (chebS R l y * chebR R m y - chebS R (m + l) y) * PowerSeries.X := by
  let Q : Polynomial R := 1 - Polynomial.C y * Polynomial.X + Polynomial.X ^ 2
  let M : Polynomial R := ∑ k ∈ Finset.range m, Polynomial.X ^ k *
    (Polynomial.C (chebS R k y) -
      Polynomial.C (chebS R k y * chebR R m y - chebS R (m + k) y) * Polynomial.X ^ m)
  let Rm : Polynomial R := 1 - Polynomial.C (chebR R m y) * Polynomial.X + Polynomial.X ^ 2
  have hQ : (Q : PowerSeries R) * ogfChebS R y = ((1 : Polynomial R) : PowerSeries R) := by
    simpa [Q] using one_sub_mul_ogfChebS R y
  have hMQ : (M : PowerSeries R) * (Q : PowerSeries R) =
      PowerSeries.expand m hm (Rm : PowerSeries R) := by
    rw [← Polynomial.coe_mul, mul_comm M Q, ← section5_poly_identity R m y]
    simp only [Rm, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, map_add, map_sub, map_one, map_mul,
      map_pow, PowerSeries.expand_C, PowerSeries.expand_X, ← pow_mul, mul_comm m 2]
  have hsec := PowerSeries.mul_multisection_eq_of_mul_eq hm hQ hMQ hl
  rw [mul_one, ← sectionOgf_def, ← gsmlOgf_natCast_eq_sectionOgf] at hsec
  have hRm : (Rm : PowerSeries R) =
      1 - PowerSeries.C (chebR R m y) * PowerSeries.X + PowerSeries.X ^ 2 := by simp [Rm]
  rw [← hRm, hsec]
  have hterm : ∀ k N : ℕ,
      (Polynomial.X ^ k * (Polynomial.C (chebS R k y) -
        Polynomial.C (chebS R k y * chebR R m y - chebS R (m + k) y) * Polynomial.X ^ m)).coeff N =
      (if N = k then chebS R k y else 0) -
        (if N = k + m then chebS R k y * chebR R m y - chebS R (m + k) y else 0) := by
    intro k N
    have hp : Polynomial.X ^ k * (Polynomial.C (chebS R k y) -
        Polynomial.C (chebS R k y * chebR R m y - chebS R (m + k) y) * Polynomial.X ^ m) =
      Polynomial.C (chebS R k y) * Polynomial.X ^ k -
        Polynomial.C (chebS R k y * chebR R m y - chebS R (m + k) y) * Polynomial.X ^ (k + m) := by
      ring
    rw [hp, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
  ext n; rw [PowerSeries.coeff_multisection, Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
  simp_rw [hterm]
  rcases n with _ | _ | n
  · rw [mul_zero, zero_add, Finset.sum_eq_single l]
    · simp [hm]
    · intro k hk hkl; rw [Finset.mem_range] at hk
      rw [ite_eq_right hkl.symm, ite_eq_right (by omega), sub_zero]
    · exact fun hmem ↦ (hmem (Finset.mem_range.mpr hl)).elim
  · rw [zero_add, mul_one, Finset.sum_eq_single l]
    · simp [hm, add_comm l m]
    · intro k hk hkl; rw [Finset.mem_range] at hk
      rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
    · exact fun hmem ↦ (hmem (Finset.mem_range.mpr hl)).elim
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    have h2m : 2 * m ≤ m * (n + 2) := by nlinarith
    have hsum0 : ∑ x ∈ Finset.range m,
        ((if m * (n + 2) + l = x then chebS R (x : ℤ) y else 0) -
          (if m * (n + 2) + l = x + m then
            chebS R (x : ℤ) y * chebR R (m : ℤ) y - chebS R ((m : ℤ) + (x : ℤ)) y else 0)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk; rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
    rw [hsum0]; simp

/-- Explicit unit-inverse fraction formula for `gsmlOgf R m l y`. -/
theorem gsmlOgf_eq_div (R : Type*) [CommRing R] (m : ℕ) (l : ℤ) (y : R) :
    gsmlOgf R m l y =
      (PowerSeries.C (chebS R l y) -
          PowerSeries.C (chebS R l y * chebR R m y - chebS R (m + l) y) * PowerSeries.X) *
        ((isUnit_chebSDenomSeries R (chebR R m y)).unit⁻¹).val :=
  eq_mul_unit_inv_of_mul_eq (isUnit_chebSDenomSeries R (chebR R m y)) (gsmlOgf_eq R m l y)

/-- Specialization of `gsmlOgf_eq` at `l = -1`. -/
theorem gsmlOgf_neg_one_eq (R : Type*) [CommRing R] (m : ℕ) (y : R) :
    (1 - PowerSeries.C (chebR R m y) * PowerSeries.X + PowerSeries.X ^ 2) *
        gsmlOgf R m (-1) y =
      PowerSeries.C (chebS R ((m : ℤ) - 1) y) * PowerSeries.X := by
  have h := gsmlOgf_eq R m (-1) y
  rwa [chebS_neg_one, zero_mul, zero_sub, map_zero, map_neg, neg_mul, sub_neg_eq_add, zero_add,
    show (m : ℤ) + (-1 : ℤ) = (m : ℤ) - 1 by ring] at h

/-- Specialization of `gsmlOgf_eq` at `l = -2`. -/
theorem gsmlOgf_neg_two_eq (R : Type*) [CommRing R] (m : ℕ) (y : R) :
    (1 - PowerSeries.C (chebR R m y) * PowerSeries.X + PowerSeries.X ^ 2) *
        gsmlOgf R m (-2) y =
      -1 + PowerSeries.C (chebS R m y) * PowerSeries.X := by
  have h := gsmlOgf_eq R m (-2) y
  have hR : -chebR R m y - chebS R ((m : ℤ) + (-2 : ℤ)) y = -chebS R m y := by
    rw [chebR_def, show (m : ℤ) + (-2 : ℤ) = (m : ℤ) - 2 by ring]; ring
  rwa [chebS_neg_two, neg_one_mul, hR, map_neg, map_one, map_neg, neg_mul, sub_neg_eq_add] at h

/-- The `l`-th part of the `m`-section ordinary generating function `GH01ml(r, s; m, l; X)`. -/
noncomputable def gh01mlOgf {R : Type*} [CommRing R] (r s : R) (m l : ℕ) : PowerSeries R :=
  sectionOgf m l (ogfHoradam01 r s)

/-- Definitional formula for `gh01mlOgf`. -/
theorem gh01mlOgf_def {R : Type*} [CommRing R] (r s : R) (m l : ℕ) :
    gh01mlOgf r s m l = sectionOgf m l (ogfHoradam01 r s) := rfl

@[simp] theorem coeff_gh01mlOgf {R : Type*} [CommRing R] (r s : R) (m l n : ℕ) :
    PowerSeries.coeff n (gh01mlOgf r s m l) = horadam01Seq r s (m * n + l) := by
  rw [gh01mlOgf_def, coeff_sectionOgf, coeff_ogfHoradam01]

/-- Power-series constructor form of `gh01mlOgf`. -/
theorem gh01mlOgf_eq_mk {R : Type*} [CommRing R] (r s : R) (m l : ℕ) :
    gh01mlOgf r s m l = PowerSeries.mk fun n : ℕ ↦ horadam01Seq r s (m * n + l) := by
  ext n; simp

/-- The `l`-th part of the `m`-section ordinary generating function `GHml(p, q; r, s; m, l; X)`. -/
noncomputable def ghmlOgf {R : Type*} [CommRing R] (p q r s : R) (m l : ℕ) : PowerSeries R :=
  sectionOgf m l (ogfHoradam p q r s)

/-- Definitional formula for `ghmlOgf`. -/
theorem ghmlOgf_def {R : Type*} [CommRing R] (p q r s : R) (m l : ℕ) :
    ghmlOgf p q r s m l = sectionOgf m l (ogfHoradam p q r s) := rfl

@[simp] theorem coeff_ghmlOgf {R : Type*} [CommRing R] (p q r s : R) (m l n : ℕ) :
    PowerSeries.coeff n (ghmlOgf p q r s m l) = horadamSeq p q r s (m * n + l) := by
  rw [ghmlOgf_def, coeff_sectionOgf, coeff_ogfHoradam]

/-- Power-series constructor form of `ghmlOgf`. -/
theorem ghmlOgf_eq_mk {R : Type*} [CommRing R] (p q r s : R) (m l : ℕ) :
    ghmlOgf p q r s m l = PowerSeries.mk fun n : ℕ ↦ horadamSeq p q r s (m * n + l) := by
  ext n; simp

/-- Identification `gh01mlOgf r s m l = ghmlOgf 0 1 r s m l`. -/
theorem gh01mlOgf_eq_ghmlOgf {R : Type*} [CommRing R] (r s : R) (m l : ℕ) :
    gh01mlOgf r s m l = ghmlOgf 0 1 r s m l := by
  ext n; simp [horadam01Seq_def]

/-- **Relation between `GSml` and `GH01ml`:** for `σ ^ 2 = -s` (`σ ≠ 0`) and `m, l : ℕ`. -/
theorem gsmlOgf_eq_gh01mlOgf {K : Type*} [Field K] {r s σ : K}
    (hσ : σ ^ 2 = -s) (hσ0 : σ ≠ 0) (m l : ℕ) :
    gsmlOgf K m (l : ℤ) (r / σ) =
      PowerSeries.C (σ⁻¹ ^ l) * (gh01mlOgf r s m (l + 1)).rescale (σ⁻¹ ^ m) := by
  ext n; rw [coeff_gsmlOgf, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, coeff_gh01mlOgf]
  have hred := horadam01Seq_succ_eq_chebS hσ (mul_div_cancel₀ r hσ0) (m * n + l)
  rw [show m * n + (l + 1) = m * n + l + 1 by ring, hred,
    show (m : ℤ) * (n : ℤ) + (l : ℤ) = ((m * n + l : ℕ) : ℤ) by push_cast; ring]
  have hcancel : σ⁻¹ ^ l * (σ⁻¹ ^ m) ^ n * σ ^ (m * n + l) = 1 := by
    rw [← pow_mul, ← pow_add, add_comm l (m * n), ← mul_pow, inv_mul_cancel₀ hσ0, one_pow]
  calc chebS K (m * n + l : ℕ) (r / σ)
      = (σ⁻¹ ^ l * (σ⁻¹ ^ m) ^ n * σ ^ (m * n + l)) * chebS K (m * n + l : ℕ) (r / σ) := by
          rw [hcancel, one_mul]
    _ = σ⁻¹ ^ l * ((σ⁻¹ ^ m) ^ n * (σ ^ (m * n + l) * chebS K (m * n + l : ℕ) (r / σ))) := by
          ring

/-- Companion relation at `l = -1` for `1 ≤ m`. -/
theorem gsmlOgf_neg_one_eq_gh01mlOgf {K : Type*} [Field K] {r s σ : K}
    (hσ : σ ^ 2 = -s) (hσ0 : σ ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    gsmlOgf K m (-1) (r / σ) =
      PowerSeries.C σ * (gh01mlOgf r s m 0).rescale (σ⁻¹ ^ m) := by
  ext n; rw [coeff_gsmlOgf, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, coeff_gh01mlOgf]
  rcases n with _ | k
  · simp
  · have hpos : 1 ≤ m * (k + 1) := by nlinarith
    have hred := horadam01Seq_succ_eq_chebS hσ (mul_div_cancel₀ r hσ0) (m * (k + 1) - 1)
    rw [show m * (k + 1) + 0 = (m * (k + 1) - 1) + 1 by omega, hred,
      show (m : ℤ) * ((k + 1 : ℕ) : ℤ) + (-1 : ℤ) = ((m * (k + 1) - 1 : ℕ) : ℤ) by omega]
    have hpow : σ * (σ⁻¹ ^ m) ^ (k + 1) * σ ^ (m * (k + 1) - 1) = 1 := by
      have hsucc : m * (k + 1) = (m * (k + 1) - 1) + 1 := by omega
      rw [← pow_mul]; nth_rw 1 [hsucc]; rw [pow_succ, inv_pow]
      have hne : σ ^ (m * (k + 1) - 1) ≠ 0 := pow_ne_zero _ hσ0
      field_simp
    calc chebS K (m * (k + 1) - 1 : ℕ) (r / σ)
        = (σ * (σ⁻¹ ^ m) ^ (k + 1) * σ ^ (m * (k + 1) - 1)) *
            chebS K (m * (k + 1) - 1 : ℕ) (r / σ) := by rw [hpow, one_mul]
      _ = σ * ((σ⁻¹ ^ m) ^ (k + 1) *
            (σ ^ (m * (k + 1) - 1) * chebS K (m * (k + 1) - 1 : ℕ) (r / σ))) := by ring

/-- The algebraic sign twist `c(s, m) = σ ^ m / τ` where `σ ^ 2 = -s` and `τ ^ 2 = (-s) ^ m`. -/
noncomputable def signTwistC {K : Type*} [Field K] {s : K} (hs : s ≠ 0) (m : ℤ)
    {σ τ : K} (hσ : σ ^ 2 = -s) (hτ : τ ^ 2 = (-s) ^ m) : K :=
  ((Polynomial.Chebyshev.signTwistUnit hs m hσ hτ : Kˣ) : K)

/-- Definitional formula for `signTwistC`. -/
theorem signTwistC_def {K : Type*} [Field K] {s : K} (hs : s ≠ 0) (m : ℤ)
    {σ τ : K} (hσ : σ ^ 2 = -s) (hτ : τ ^ 2 = (-s) ^ m) :
    signTwistC hs m hσ hτ = ((Polynomial.Chebyshev.signTwistUnit hs m hσ hτ : Kˣ) : K) := rfl

/-- Quotient evaluation `signTwistC hs m hσ hτ = σ ^ m / τ`. -/
theorem signTwistC_eq_div {K : Type*} [Field K] {s : K} (hs : s ≠ 0) (m : ℤ)
    {σ τ : K} (hσ : σ ^ 2 = -s) (hτ : τ ^ 2 = (-s) ^ m) :
    signTwistC hs m hσ hτ = σ ^ m / τ :=
  Polynomial.Chebyshev.signTwistUnit_def hs m hσ hτ

/-- Square identity `signTwistC hs m hσ hτ ^ 2 = 1`. -/
theorem signTwistC_sq {K : Type*} [Field K] {s : K} (hs : s ≠ 0) (m : ℤ)
    {σ τ : K} (hσ : σ ^ 2 = -s) (hτ : τ ^ 2 = (-s) ^ m) :
    signTwistC hs m hσ hτ ^ 2 = 1 := by
  rw [signTwistC_def, ← Units.val_pow_eq_pow_val, Polynomial.Chebyshev.signTwistUnit_sq,
    Units.val_one]

/-- Dichotomy `signTwistC hs m hσ hτ = 1 ∨ signTwistC hs m hσ hτ = -1`. -/
theorem signTwistC_mem_pos_neg_one {K : Type*} [Field K] {s : K} (hs : s ≠ 0) (m : ℤ)
    {σ τ : K} (hσ : σ ^ 2 = -s) (hτ : τ ^ 2 = (-s) ^ m) :
    signTwistC hs m hσ hτ = 1 ∨ signTwistC hs m hσ hτ = -1 :=
  sq_eq_one_iff.mp (signTwistC_sq hs m hσ hτ)

/-- Non-vanishing of `signTwistC`. -/
theorem signTwistC_ne_zero {K : Type*} [Field K] {s : K} (hs : s ≠ 0) (m : ℤ)
    {σ τ : K} (hσ : σ ^ 2 = -s) (hτ : τ ^ 2 = (-s) ^ m) : signTwistC hs m hσ hτ ≠ 0 :=
  Units.ne_zero _

/-- The principal-branch complex sign twist
`c(s, m) = (Complex.sqrt (-s)) ^ m / Complex.sqrt ((-s) ^ m)` for `s ≠ 0` in `ℂ`. -/
noncomputable def complexSignTwistC {s : ℂ} (hs : s ≠ 0) (m : ℤ) : ℂ :=
  ((Polynomial.Chebyshev.complexSignTwist hs m : ℂˣ) : ℂ)

/-- Definitional formula for `complexSignTwistC`. -/
theorem complexSignTwistC_def {s : ℂ} (hs : s ≠ 0) (m : ℤ) :
    complexSignTwistC hs m = ((Polynomial.Chebyshev.complexSignTwist hs m : ℂˣ) : ℂ) := rfl

/-- Quotient evaluation for `complexSignTwistC`. -/
theorem complexSignTwistC_eq_div {s : ℂ} (hs : s ≠ 0) (m : ℤ) :
    complexSignTwistC hs m = (Complex.sqrt (-s)) ^ m / Complex.sqrt ((-s) ^ m) :=
  Polynomial.Chebyshev.complexSignTwist_def hs m

/-- Square identity `complexSignTwistC hs m ^ 2 = 1`. -/
theorem complexSignTwistC_sq {s : ℂ} (hs : s ≠ 0) (m : ℤ) : complexSignTwistC hs m ^ 2 = 1 := by
  rw [complexSignTwistC_def, ← Units.val_pow_eq_pow_val, Polynomial.Chebyshev.complexSignTwist_sq,
    Units.val_one]

/-- Dichotomy `complexSignTwistC hs m = 1 ∨ complexSignTwistC hs m = -1`. -/
theorem complexSignTwistC_mem_pos_neg_one {s : ℂ} (hs : s ≠ 0) (m : ℤ) :
    complexSignTwistC hs m = 1 ∨ complexSignTwistC hs m = -1 :=
  sq_eq_one_iff.mp (complexSignTwistC_sq hs m)

/-- For `s = -1`, `complexSignTwistC` equals `1` for every `m : ℤ`. -/
theorem complexSignTwistC_neg_one (m : ℤ) :
    complexSignTwistC (s := (-1 : ℂ)) (by norm_num) m = 1 := by
  rw [complexSignTwistC_eq_div, neg_neg, one_zpow, Complex.sqrt_one, one_zpow, div_one]

private lemma I_zpow_four : Complex.I ^ (4 : ℤ) = 1 := by
  rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast,
    show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq, neg_one_sq]

/-- Period-`4` invariance `c(1, m + 4) = c(1, m)` for `s = 1` over `ℂ`. -/
theorem complexSignTwistC_one_add_four (m : ℤ) :
    complexSignTwistC (s := (1 : ℂ)) one_ne_zero (m + 4) =
      complexSignTwistC (s := (1 : ℂ)) one_ne_zero m := by
  rw [complexSignTwistC_eq_div, complexSignTwistC_eq_div, Complex.sqrt_neg_one,
    zpow_add₀ Complex.I_ne_zero, I_zpow_four, mul_one,
    zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    show (-1 : ℂ) ^ (4 : ℤ) = 1 by rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast]; norm_num,
    mul_one]

/-- Explicit values of `c(1, m)` for `m = 1, 2, 3, 4` (`1, -1, -1, 1`, OEIS A087960). -/
theorem complexSignTwistC_one_values :
    complexSignTwistC (s := (1 : ℂ)) one_ne_zero 1 = 1 ∧
      complexSignTwistC (s := (1 : ℂ)) one_ne_zero 2 = -1 ∧
      complexSignTwistC (s := (1 : ℂ)) one_ne_zero 3 = -1 ∧
      complexSignTwistC (s := (1 : ℂ)) one_ne_zero 4 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [complexSignTwistC_eq_div, zpow_one, zpow_one, Complex.sqrt_neg_one,
      div_self Complex.I_ne_zero]
  · rw [complexSignTwistC_eq_div, Complex.sqrt_neg_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
      zpow_natCast, zpow_natCast, Complex.I_sq, neg_one_sq, Complex.sqrt_one, div_one]
  · rw [complexSignTwistC_eq_div, Complex.sqrt_neg_one, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl,
      zpow_natCast, zpow_natCast, show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring,
      Complex.I_sq, neg_one_mul, show (-1 : ℂ) ^ 3 = -1 by norm_num, Complex.sqrt_neg_one,
      neg_div, div_self Complex.I_ne_zero]
  · rw [complexSignTwistC_eq_div, Complex.sqrt_neg_one, I_zpow_four,
      show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast,
      show (-1 : ℂ) ^ 4 = 1 by norm_num, Complex.sqrt_one, div_one]

/-- Complete period-`4` formula for `c(1, m)` (OEIS A087960) across all `m : ℤ`. -/
theorem complexSignTwistC_one_periodic (m : ℤ) :
    complexSignTwistC (s := (1 : ℂ)) one_ne_zero m =
      if m % 4 = 1 ∨ m % 4 = 0 then 1 else -1 := by
  have hmod := complexSignTwistC_one_add_four
  have hstep : ∀ a z : ℤ,
      complexSignTwistC (s := (1 : ℂ)) one_ne_zero (4 * z + a) =
        complexSignTwistC (s := (1 : ℂ)) one_ne_zero a := by
    intro a z; induction z using Int.induction_on with
    | zero => simp
    | succ k ih => rw [show 4 * ((k : ℤ) + 1) + a = (4 * (k : ℤ) + a) + 4 by ring, hmod, ih]
    | pred k ih =>
      have h1 := hmod (4 * (-(k : ℤ) - 1) + a)
      rw [show (4 * (-(k : ℤ) - 1) + a) + 4 = 4 * (-(k : ℤ)) + a by ring, ih] at h1; exact h1.symm
  have hred : complexSignTwistC (s := (1 : ℂ)) one_ne_zero m =
      complexSignTwistC (s := (1 : ℂ)) one_ne_zero (m % 4) := by
    have hq := hstep (m % 4) (m / 4); rw [Int.mul_ediv_add_emod] at hq; exact hq
  rw [hred]
  obtain ⟨h1, h2, h3, h4⟩ := complexSignTwistC_one_values
  obtain h | h | h | h : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  · rw [h, ite_eq_left (by decide), ← hmod 0, zero_add]; exact h4
  · rw [h, ite_eq_left (by decide)]; exact h1
  · rw [h, ite_eq_right (by decide)]; exact h2
  · rw [h, ite_eq_right (by decide)]; exact h3

private lemma chebR_eval_eq_signTwist_mul {K : Type*} [Field K] {s : K} (hs : s ≠ 0) (m : ℤ)
    {σ τ : K} (hσ : σ ^ 2 = -s) (hτ : τ ^ 2 = (-s) ^ m) (y : K) :
    (Polynomial.Chebyshev.C K m).eval y =
      ((Polynomial.Chebyshev.signTwistUnit hs m hσ hτ : Kˣ) : K) *
        (signTwistC hs m hσ hτ * chebR K m y) := by
  rw [← signTwistC_def, ← mul_assoc, ← sq, signTwistC_sq hs m hσ hτ, one_mul, chebR_eq_chebyshevC]

/-- **Main Theorem for `S` (general remainder `l`).** -/
theorem chebS_multisection_eq {K : Type*} [Field K] {s : K} (hs : s ≠ 0) (m n l : ℤ)
    {σ τ : K} (hσ : σ ^ 2 = -s) (hτ : τ ^ 2 = (-s) ^ m) (y : K) :
    chebS K (m * n + l) y =
      signTwistC hs m hσ hτ ^ (n - 1) *
        (chebS K (m + l) y * chebS K (n - 1) (signTwistC hs m hσ hτ * chebR K m y) -
          signTwistC hs m hσ hτ * chebS K l y *
            chebS K (n - 2) (signTwistC hs m hσ hτ * chebR K m y)) := by
  have h := Polynomial.Chebyshev.S_mul_add_units K
    (Polynomial.Chebyshev.signTwistUnit hs m hσ hτ)
    (Polynomial.Chebyshev.signTwistUnit_sq hs m hσ hτ) m n l
    (chebR_eval_eq_signTwist_mul hs m hσ hτ y)
  simp only [← chebS_def, Units.val_zpow_eq_zpow_val] at h
  change chebS K (m * n + l) y =
    signTwistC hs m hσ hτ ^ (n - 1) * chebS K (m + l) y *
        chebS K (n - 1) (signTwistC hs m hσ hτ * chebR K m y) -
      signTwistC hs m hσ hτ ^ n * chebS K l y *
        chebS K (n - 2) (signTwistC hs m hσ hτ * chebR K m y) at h
  have hpow : signTwistC hs m hσ hτ ^ (n - 1) * signTwistC hs m hσ hτ =
      signTwistC hs m hσ hτ ^ n := by
    rw [← zpow_add_one₀ (signTwistC_ne_zero hs m hσ hτ), sub_add_cancel]
  rw [h]; linear_combination
    chebS K l y * chebS K (n - 2) (signTwistC hs m hσ hτ * chebR K m y) * hpow

/-- **Main Theorem for `S` (homogeneous case `l = 0`).** -/
theorem chebS_multisection_zero_eq {K : Type*} [Field K] {s : K} (hs : s ≠ 0) (m n : ℤ)
    {σ τ : K} (hσ : σ ^ 2 = -s) (hτ : τ ^ 2 = (-s) ^ m) (y : K) :
    chebS K (m * n) y =
      signTwistC hs m hσ hτ ^ n *
        (chebS K n (signTwistC hs m hσ hτ * chebR K m y) +
          signTwistC hs m hσ hτ * chebS K (m - 2) y *
            chebS K (n - 1) (signTwistC hs m hσ hτ * chebR K m y)) := by
  have h := Polynomial.Chebyshev.S_mul_units K
    (Polynomial.Chebyshev.signTwistUnit hs m hσ hτ)
    (Polynomial.Chebyshev.signTwistUnit_sq hs m hσ hτ) m n
    (chebR_eval_eq_signTwist_mul hs m hσ hτ y)
  simp only [← chebS_def, Units.val_zpow_eq_zpow_val] at h
  change chebS K (m * n) y =
    signTwistC hs m hσ hτ ^ n * chebS K n (signTwistC hs m hσ hτ * chebR K m y) +
      signTwistC hs m hσ hτ ^ (n - 1) * chebS K (m - 2) y *
        chebS K (n - 1) (signTwistC hs m hσ hτ * chebR K m y) at h
  have hc_ne : signTwistC hs m hσ hτ ≠ 0 := signTwistC_ne_zero hs m hσ hτ
  have hpow : signTwistC hs m hσ hτ ^ n * signTwistC hs m hσ hτ =
      signTwistC hs m hσ hτ ^ (n - 1) := by
    have hc_sq : signTwistC hs m hσ hτ ^ (2 : ℤ) = 1 := by simpa using signTwistC_sq hs m hσ hτ
    calc signTwistC hs m hσ hτ ^ n * signTwistC hs m hσ hτ
        = signTwistC hs m hσ hτ ^ (n + 1) := (zpow_add_one₀ hc_ne n).symm
      _ = signTwistC hs m hσ hτ ^ (n + 1) * signTwistC hs m hσ hτ ^ (-2 : ℤ) := by
          rw [zpow_neg, hc_sq, inv_one, mul_one]
      _ = signTwistC hs m hσ hτ ^ (n - 1) := by
          rw [← zpow_add₀ hc_ne, show n + 1 + -2 = n - 1 by ring]
  rw [h]; linear_combination
    -(chebS K (m - 2) y * chebS K (n - 1) (signTwistC hs m hσ hτ * chebR K m y) * hpow)

/-- **Complex Main Theorem for `S` (general remainder `l`):** using `complexSignTwistC hs m`. -/
theorem chebS_multisection_complex {s : ℂ} (hs : s ≠ 0) (m n l : ℤ) (y : ℂ) :
    chebS ℂ (m * n + l) y =
      complexSignTwistC hs m ^ (n - 1) *
        (chebS ℂ (m + l) y * chebS ℂ (n - 1) (complexSignTwistC hs m * chebR ℂ m y) -
          complexSignTwistC hs m * chebS ℂ l y *
            chebS ℂ (n - 2) (complexSignTwistC hs m * chebR ℂ m y)) :=
  chebS_multisection_eq hs m n l (Complex.cpow_ofNat_inv_pow (-s) 2)
    (Complex.cpow_ofNat_inv_pow ((-s) ^ m) 2) y

/-- **Complex Main Theorem for `S` (homogeneous case `l = 0`):** using `complexSignTwistC hs m`.
-/
theorem chebS_multisection_zero_complex {s : ℂ} (hs : s ≠ 0) (m n : ℤ) (y : ℂ) :
    chebS ℂ (m * n) y =
      complexSignTwistC hs m ^ n *
        (chebS ℂ n (complexSignTwistC hs m * chebR ℂ m y) +
          complexSignTwistC hs m * chebS ℂ (m - 2) y *
            chebS ℂ (n - 1) (complexSignTwistC hs m * chebR ℂ m y)) :=
  chebS_multisection_zero_eq hs m n (Complex.cpow_ofNat_inv_pow (-s) 2)
    (Complex.cpow_ofNat_inv_pow ((-s) ^ m) 2) y

end MultisectionSAndGSml

/-! ### 4. Main Theorems for `GH01ml`, `H01`, `GHml`, Eq. (50), and `H` -/

section MultisectionHoradam

/-- Invertibility of `1 - C (horadamSumVal r s m) * X + C ((-s) ^ m) * X ^ 2`. -/
theorem isUnit_multisectionDenomSeries {R : Type*} [CommRing R] (r s : R) (m : ℕ) :
    IsUnit (1 - PowerSeries.C (horadamSumVal r s m) * PowerSeries.X +
      PowerSeries.C ((-s) ^ m) * PowerSeries.X ^ 2) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]; simp

/-- **Main Theorem for `GH01ml` (`horadamSumVal` form).** -/
theorem gh01mlOgf_eq {R : Type*} [CommRing R] (r s : R) (m l : ℕ) :
    (1 - PowerSeries.C (horadamSumVal r s m) * PowerSeries.X +
          PowerSeries.C ((-s) ^ m) * PowerSeries.X ^ 2) *
        gh01mlOgf r s m l =
      PowerSeries.C (horadam01Seq r s l) -
        PowerSeries.C
            (horadam01Seq r s l * horadamSumVal r s m - horadam01Seq r s (m + l)) *
          PowerSeries.X := by
  rw [gh01mlOgf_eq_mk, horadamSumVal_def]; simp only [horadam01Seq_def, horadamSeq_def]
  exact LinearRecurrence.ogf_horadam_zero_one_multisection r s m l

/-- Explicit unit-inverse fraction formula for `gh01mlOgf r s m l`. -/
theorem gh01mlOgf_eq_div {R : Type*} [CommRing R] (r s : R) (m l : ℕ) :
    gh01mlOgf r s m l =
      (PowerSeries.C (horadam01Seq r s l) -
          PowerSeries.C
              (horadam01Seq r s l * horadamSumVal r s m - horadam01Seq r s (m + l)) *
            PowerSeries.X) *
        ((isUnit_multisectionDenomSeries r s m).unit⁻¹).val :=
  eq_mul_unit_inv_of_mul_eq (isUnit_multisectionDenomSeries r s m) (gh01mlOgf_eq r s m l)

/-- **Main Theorem for `GH01ml` (Chebyshev `R` form):** for `σ ^ 2 = -s` (`σ ≠ 0`). -/
theorem gh01mlOgf_chebR_eq {K : Type*} [Field K] {r s σ : K}
    (hσ : σ ^ 2 = -s) (hσ0 : σ ≠ 0) (m l : ℕ) :
    (1 - PowerSeries.C (σ ^ m * chebR K m (r / σ)) * PowerSeries.X +
          PowerSeries.C ((-s) ^ m) * PowerSeries.X ^ 2) *
        gh01mlOgf r s m l =
      PowerSeries.C (horadam01Seq r s l) -
        PowerSeries.C
            (σ ^ m * horadam01Seq r s l * chebR K m (r / σ) - horadam01Seq r s (m + l)) *
          PowerSeries.X := by
  have h := gh01mlOgf_eq r s m l
  rwa [lemma1_part_iii_div hσ hσ0 m,
    show horadam01Seq r s l * (σ ^ m * chebR K m (r / σ)) =
      σ ^ m * horadam01Seq r s l * chebR K m (r / σ) by ring] at h

/-- Explicit unit-inverse fraction formula for `gh01mlOgf r s m l` in Chebyshev `R` form. -/
theorem gh01mlOgf_chebR_eq_div {K : Type*} [Field K] {r s σ : K}
    (hσ : σ ^ 2 = -s) (hσ0 : σ ≠ 0) (m l : ℕ) :
    gh01mlOgf r s m l =
      (PowerSeries.C (horadam01Seq r s l) -
          PowerSeries.C
              (σ ^ m * horadam01Seq r s l * chebR K m (r / σ) - horadam01Seq r s (m + l)) *
            PowerSeries.X) *
        ((isUnit_multisectionDenomSeries r s m).unit⁻¹).val := by
  have hmul :
      (1 - PowerSeries.C (horadamSumVal r s m) * PowerSeries.X +
            PowerSeries.C ((-s) ^ m) * PowerSeries.X ^ 2) *
          gh01mlOgf r s m l =
        PowerSeries.C (horadam01Seq r s l) -
          PowerSeries.C
              (σ ^ m * horadam01Seq r s l * chebR K m (r / σ) - horadam01Seq r s (m + l)) *
            PowerSeries.X := by
    rw [lemma1_part_iii_div hσ hσ0 m]; exact gh01mlOgf_chebR_eq hσ hσ0 m l
  exact eq_mul_unit_inv_of_mul_eq (isUnit_multisectionDenomSeries r s m) hmul

private lemma fin2_cayley_hamilton {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A ^ 2 = Matrix.trace A • A + (-Matrix.det A) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma mat_zpow_nat_mul {K : Type*} [Field K] {A : Matrix (Fin 2) (Fin 2) K}
    (hdet : IsUnit A.det) (m : ℕ) (n : ℤ) : A ^ ((m : ℤ) * n) = (A ^ m) ^ n := by
  have hdetm : IsUnit (A ^ m).det := by rw [Matrix.det_pow]; exact hdet.pow m
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show (m : ℤ) * ((k : ℤ) + 1) = (m : ℤ) * k + (m : ℤ) by ring, Matrix.zpow_add hdet, ih,
      zpow_natCast A m, zpow_natCast (A ^ m) k, ← pow_succ, ← zpow_natCast (A ^ m) (k + 1),
      Nat.cast_add, Nat.cast_one]
  | pred k ih =>
    have hadd : (m : ℤ) * (-(k : ℤ) - 1) + (m : ℤ) = (m : ℤ) * (-(k : ℤ)) := by ring
    calc A ^ ((m : ℤ) * (-(k : ℤ) - 1))
        = (A ^ ((m : ℤ) * (-(k : ℤ) - 1)) * A ^ (m : ℤ)) * (A ^ m)⁻¹ := by
          rw [zpow_natCast, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetm, Matrix.mul_one]
      _ = (A ^ m) ^ (-(k : ℤ) - 1) := by
          rw [← Matrix.zpow_add hdet, hadd, ih, ← Matrix.zpow_sub_one hdetm]

private lemma mat_zpow_eq_horadam01Z {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K)
    {r' s' : K} (hs' : s' ≠ 0) (hA : A ^ 2 = r' • A + s' • (1 : Matrix (Fin 2) (Fin 2) K))
    (n : ℤ) :
    A ^ n = horadam01Z r' s' n • A +
      (s' * horadam01Z r' s' (n - 1)) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  have hdet : IsUnit A.det := by
    have hmul : A * ((1 / s') • A - (r' / s') • (1 : Matrix (Fin 2) (Fin 2) K)) = 1 := by
      rw [mul_sub, Matrix.mul_smul, ← sq, hA, Matrix.mul_smul, Matrix.mul_one, smul_add,
        smul_smul, smul_smul, one_div_mul_cancel hs', one_smul,
        show (1 / s') * r' = r' / s' by ring]; abel
    exact isUnit_iff_exists_inv.mpr ⟨Matrix.det ((1 / s') • A - (r' / s') • 1),
      by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩
  let M : ℤ → Matrix (Fin 2) (Fin 2) K := fun k ↦
    horadam01Z r' s' k • A + (s' * horadam01Z r' s' (k - 1)) • (1 : Matrix (Fin 2) (Fin 2) K)
  change A ^ n = M n
  have hM0 : M 0 = 1 := by
    dsimp only [M]; rw [horadam01Z_zero, zero_smul, zero_sub, horadam01Z_neg_one r' s',
      mul_one_div_cancel hs', one_smul, zero_add]
  have hMstep : ∀ k : ℤ, M (k + 1) = M k * A := fun k ↦ by
    dsimp only [M]; rw [add_mul, Matrix.smul_mul, ← sq, hA, Matrix.smul_mul, Matrix.one_mul,
      smul_add, smul_smul, smul_smul, add_sub_cancel_right, horadam01Z_add_one r' hs' k]; module
  symm; induction n using Int.induction_on with
  | zero => rw [zpow_zero, hM0]
  | succ k ih => rw [Matrix.zpow_add_one hdet k, hMstep k, ih]
  | pred k ih =>
    have hsub : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
    calc M (-(k : ℤ) - 1) = (M (-(k : ℤ) - 1) * A) * A⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
      _ = A ^ (-(k : ℤ) - 1) := by
          rw [← hMstep, hsub, ih, ← Matrix.zpow_sub_one hdet (-(k : ℤ))]

/-- **Main Theorem for two-sided `H01` (general remainder `l`).** -/
theorem horadam01Z_multisection_eq {K : Type*} [Field K] (r : K) {s : K} (hs : s ≠ 0)
    (m : ℕ) (l n : ℤ) :
    horadam01Z r s (m * n + l) =
      horadam01Z r s (m + l) * horadam01Z (horadamSumVal r s m) (-((-s) ^ m)) n +
        horadam01Z r s l * (-((-s) ^ m)) *
          horadam01Z (horadamSumVal r s m) (-((-s) ^ m)) (n - 1) := by
  have hdetQ : IsUnit (qMatrix r s).det := by
    rw [det_qMatrix]; exact IsUnit.mk0 (-s) (neg_ne_zero.mpr hs)
  let A : Matrix (Fin 2) (Fin 2) K := qMatrix r s ^ m
  have htrA : Matrix.trace A = horadamSumVal r s m := by
    rw [show A = qMatrix r s ^ (m : ℤ) from (zpow_natCast (qMatrix r s) m).symm,
      qMatrix_zpow_horadam01Z r hs m, Matrix.trace_fin_two]
    simp only [Matrix.of_apply, ↓reduceIte, lemma1_part_ii r hs m,
      show (1 : Fin 2) ≠ 0 by decide]; ring
  have hA2 : A ^ 2 =
      horadamSumVal r s m • A + (-((-s) ^ m)) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    have hch := fin2_cayley_hamilton A; rwa [htrA, det_qMatrix_pow] at hch
  have hs' : (-((-s) ^ m) : K) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero m (neg_ne_zero.mpr hs))
  have hAn := mat_zpow_eq_horadam01Z A hs' hA2 n
  have hpow_split : qMatrix r s ^ ((m : ℤ) * n + l) =
      horadam01Z (horadamSumVal r s m) (-((-s) ^ m)) n • qMatrix r s ^ ((m : ℤ) + l) +
        ((-((-s) ^ m)) * horadam01Z (horadamSumVal r s m) (-((-s) ^ m)) (n - 1)) •
          qMatrix r s ^ l := by
    have h1 : qMatrix r s ^ ((m : ℤ) * n + l) = A ^ n * qMatrix r s ^ l := by
      rw [Matrix.zpow_add hdetQ, mat_zpow_nat_mul hdetQ m n]
    have h2 : A * qMatrix r s ^ l = qMatrix r s ^ ((m : ℤ) + l) := by
      rw [Matrix.zpow_add hdetQ, zpow_natCast]
    rw [h1, hAn, add_mul, Matrix.smul_mul, h2, Matrix.smul_mul, Matrix.one_mul]
  have h10 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 0) hpow_split
  rw [qMatrix_zpow_horadam01Z r hs ((m : ℤ) * n + l)] at h10
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h10
  rw [qMatrix_zpow_horadam01Z r hs ((m : ℤ) + l), qMatrix_zpow_horadam01Z r hs l] at h10
  simp only [Matrix.of_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h10
  rw [h10]; ring

/-- **Main Theorem for two-sided `H01` (Chebyshev `R` form):** for `σ ^ 2 = -s` (`σ ≠ 0`). -/
theorem horadam01Z_multisection_chebR_eq {K : Type*} [Field K] (r : K) {s σ : K}
    (hσ : σ ^ 2 = -s) (hσ0 : σ ≠ 0) (m : ℕ) (l n : ℤ) :
    horadam01Z r s (m * n + l) =
      horadam01Z r s (m + l) * horadam01Z (σ ^ m * chebR K m (r / σ)) (-((-s) ^ m)) n +
        horadam01Z r s l * (-((-s) ^ m)) *
          horadam01Z (σ ^ m * chebR K m (r / σ)) (-((-s) ^ m)) (n - 1) := by
  have hs : s ≠ 0 := fun h0 ↦ hσ0 (sq_eq_zero_iff.mp (by rw [h0, neg_zero] at hσ; exact hσ))
  have h := horadam01Z_multisection_eq r hs m l n; rwa [lemma1_part_iii_div hσ hσ0 m] at h

/-- **Main Theorem for two-sided `H01` (homogeneous case `l = 0`).** -/
theorem horadam01Z_multisection_zero_eq {K : Type*} [Field K] (r : K) {s : K} (hs : s ≠ 0)
    (m : ℕ) (n : ℤ) :
    horadam01Z r s (m * n) =
      horadam01Z r s m * horadam01Z (horadamSumVal r s m) (-((-s) ^ m)) n := by
  simpa using horadam01Z_multisection_eq r hs m 0 n

/-- **Main Theorem for two-sided `H01` (homogeneous Chebyshev `R` form `l = 0`).** -/
theorem horadam01Z_multisection_zero_chebR_eq {K : Type*} [Field K] (r : K) {s σ : K}
    (hσ : σ ^ 2 = -s) (hσ0 : σ ≠ 0) (m : ℕ) (n : ℤ) :
    horadam01Z r s (m * n) =
      horadam01Z r s m * horadam01Z (σ ^ m * chebR K m (r / σ)) (-((-s) ^ m)) n := by
  simpa using horadam01Z_multisection_chebR_eq r hσ hσ0 m 0 n

/-- **Main Theorem for one-sided `H01` over any commutative ring (general remainder `l`).** -/
theorem horadam01Seq_multisection_eq {R : Type*} [CommRing R] (r s : R) (m l n : ℕ)
    (h : 1 ≤ n ∨ l = 0) :
    horadam01Seq r s (m * n + l) =
      horadam01Seq r s (m + l) * horadam01Seq (horadamSumVal r s m) (-((-s) ^ m)) n +
        horadam01Seq r s l * (-((-s) ^ m)) *
          horadam01Seq (horadamSumVal r s m) (-((-s) ^ m)) (n - 1) := by
  simp only [horadam01Seq_def, horadamSeq_def, horadamSumVal_def]
  exact LinearRecurrence.horadam_zero_one_mul_add r s m l n h

/-- **Main Theorem for one-sided `H01` over a field (all `n : ℕ`, including `n = 0`).** -/
theorem horadam01Seq_multisection_eq_z {K : Type*} [Field K] (r : K) {s : K} (hs : s ≠ 0)
    (m l n : ℕ) :
    horadam01Seq r s (m * n + l) =
      horadam01Seq r s (m + l) * horadam01Seq (horadamSumVal r s m) (-((-s) ^ m)) n +
        horadam01Seq r s l * (-((-s) ^ m)) *
          horadam01Z (horadamSumVal r s m) (-((-s) ^ m)) ((n : ℤ) - 1) := by
  have h := horadam01Z_multisection_eq r hs m (l : ℤ) (n : ℤ)
  rwa [show (m : ℤ) * (n : ℤ) + (l : ℤ) = ((m * n + l : ℕ) : ℤ) by push_cast; ring,
    show (m : ℤ) + (l : ℤ) = ((m + l : ℕ) : ℤ) by push_cast; ring,
    horadam01Z_natCast, horadam01Z_natCast, horadam01Z_natCast, horadam01Z_natCast] at h

/-- **Main Theorem for one-sided `H01` (Chebyshev `R` form over a commutative ring).** -/
theorem horadam01Seq_multisection_chebR_eq {R : Type*} [CommRing R] {r s σ y : R}
    (hσ : σ ^ 2 = -s) (hy : σ * y = r) (m l n : ℕ) (h : 1 ≤ n ∨ l = 0) :
    horadam01Seq r s (m * n + l) =
      horadam01Seq r s (m + l) * horadam01Seq (σ ^ m * chebR R m y) (-((-s) ^ m)) n +
        horadam01Seq r s l * (-((-s) ^ m)) *
          horadam01Seq (σ ^ m * chebR R m y) (-((-s) ^ m)) (n - 1) := by
  have h0 := horadam01Seq_multisection_eq r s m l n h; rwa [lemma1_part_iii hσ hy m] at h0

/-- **Main Theorem for one-sided `H01` (homogeneous case `l = 0`).** -/
theorem horadam01Seq_multisection_zero_eq {R : Type*} [CommRing R] (r s : R) (m n : ℕ) :
    horadam01Seq r s (m * n) =
      horadam01Seq r s m * horadam01Seq (horadamSumVal r s m) (-((-s) ^ m)) n := by
  simp only [horadam01Seq_def, horadamSeq_def, horadamSumVal_def]
  exact LinearRecurrence.horadam_zero_one_mul r s m n

/-- **Main Theorem for one-sided `H01` (homogeneous Chebyshev `R` form `l = 0`).** -/
theorem horadam01Seq_multisection_zero_chebR_eq {R : Type*} [CommRing R] {r s σ y : R}
    (hσ : σ ^ 2 = -s) (hy : σ * y = r) (m n : ℕ) :
    horadam01Seq r s (m * n) =
      horadam01Seq r s m * horadam01Seq (σ ^ m * chebR R m y) (-((-s) ^ m)) n := by
  have h := horadam01Seq_multisection_zero_eq r s m n; rwa [lemma1_part_iii hσ hy m] at h

/-- **Equivalence between `H01` and `S` multi-sections** at `y = r / σ`. -/
theorem chebS_multisection_of_horadam01Z {K : Type*} [Field K] {r s σ τ : K}
    (hs : s ≠ 0) (hσ : σ ^ 2 = -s) (m : ℤ) (hτ : τ ^ 2 = (-s) ^ m) (n l : ℤ) :
    chebS K (m * n + l) (r / σ) =
      signTwistC hs m hσ hτ ^ (n - 1) *
        (chebS K (m + l) (r / σ) *
            chebS K (n - 1) (signTwistC hs m hσ hτ * chebR K m (r / σ)) -
          signTwistC hs m hσ hτ * chebS K l (r / σ) *
            chebS K (n - 2) (signTwistC hs m hσ hτ * chebR K m (r / σ))) :=
  chebS_multisection_eq hs m n l hσ hτ (r / σ)

/-- Rescaled reduction of `GHml` to `GSml` for `σ ^ 2 = -s` (`σ ≠ 0`) and all `m, l : ℕ`. -/
theorem ghmlOgf_eq_gsmlOgf {K : Type*} [Field K] (p q : K) {r s σ : K}
    (hσ : σ ^ 2 = -s) (hσ0 : σ ≠ 0) (m l : ℕ) :
    ghmlOgf p q r s m l =
      PowerSeries.C (q * σ ^ ((l : ℤ) - 1)) *
          (gsmlOgf K m ((l : ℤ) - 1) (r / σ)).rescale (σ ^ m) +
        PowerSeries.C (p * s * σ ^ ((l : ℤ) - 2)) *
          (gsmlOgf K m ((l : ℤ) - 2) (r / σ)).rescale (σ ^ m) := by
  have hs : s ≠ 0 := fun h0 ↦ hσ0 (sq_eq_zero_iff.mp (by rw [h0, neg_zero] at hσ; exact hσ))
  ext n; simp only [coeff_ghmlOgf, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    coeff_gsmlOgf]
  have h1 := horadam01Z_eq_chebS (r := r) hσ hσ0 ((m * n + l : ℕ) : ℤ)
  have h2 := horadam01Z_eq_chebS (r := r) hσ hσ0 (((m * n + l : ℕ) : ℤ) - 1)
  rw [show (((m * n + l : ℕ) : ℤ) - 1) = ((l : ℤ) - 1) + (m : ℤ) * (n : ℤ) by push_cast; ring,
    zpow_add₀ hσ0, zpow_mul, zpow_natCast, zpow_natCast] at h1
  rw [show (((m * n + l : ℕ) : ℤ) - 1 - 1) = ((l : ℤ) - 2) + (m : ℤ) * (n : ℤ) by
      push_cast; ring,
    zpow_add₀ hσ0, zpow_mul, zpow_natCast, zpow_natCast] at h2
  rw [horadamSeq_eq_horadam01Z p q r hs (m * n + l), h1, h2,
    show (m : ℤ) * (n : ℤ) + ((l : ℤ) - 1) = ((l : ℤ) - 1) + (m : ℤ) * (n : ℤ) by ring,
    show (m : ℤ) * (n : ℤ) + ((l : ℤ) - 2) = ((l : ℤ) - 2) + (m : ℤ) * (n : ℤ) by ring]; ring

/-- **Main Theorem for `GHml`.** -/
theorem ghmlOgf_eq {R : Type*} [CommRing R] (p q r s : R) (m l : ℕ) :
    (1 - PowerSeries.C (horadamSumVal r s m) * PowerSeries.X +
          PowerSeries.C ((-s) ^ m) * PowerSeries.X ^ 2) *
        ghmlOgf p q r s m l =
      PowerSeries.C (horadamSeq p q r s l) -
        PowerSeries.C
            (horadamSeq p q r s l * horadamSumVal r s m - horadamSeq p q r s (m + l)) *
          PowerSeries.X := by
  rw [ghmlOgf_eq_mk, horadamSumVal_def]; simp only [horadamSeq_def]
  exact LinearRecurrence.ogf_horadam_multisection p q r s m l

/-- Derivation of `ghmlOgf_eq` from `gsmlOgf_eq` via `ghmlOgf_eq_gsmlOgf`. -/
theorem ghmlOgf_eq_of_gsmlOgf {K : Type*} [Field K] (p q : K) {r s σ : K}
    (hσ : σ ^ 2 = -s) (hσ0 : σ ≠ 0) (m l : ℕ) :
    (1 - PowerSeries.C (horadamSumVal r s m) * PowerSeries.X +
          PowerSeries.C ((-s) ^ m) * PowerSeries.X ^ 2) *
        ghmlOgf p q r s m l =
      PowerSeries.C (horadamSeq p q r s l) -
        PowerSeries.C
            (horadamSeq p q r s l * horadamSumVal r s m - horadamSeq p q r s (m + l)) *
          PowerSeries.X := by
  have hs : s ≠ 0 := fun h0 ↦ hσ0 (sq_eq_zero_iff.mp (by rw [h0, neg_zero] at hσ; exact hσ))
  let y : K := r / σ
  have hden :
      1 - PowerSeries.C (horadamSumVal r s m) * PowerSeries.X +
          PowerSeries.C ((-s) ^ m) * PowerSeries.X ^ 2 =
        (1 - PowerSeries.C (chebR K m y) * PowerSeries.X + PowerSeries.X ^ 2).rescale
          (σ ^ m) := by
    rw [map_add, map_sub, map_one, map_mul, rescale_C_eq', PowerSeries.rescale_X,
      map_pow (PowerSeries.rescale (σ ^ m)) PowerSeries.X 2, PowerSeries.rescale_X, ← mul_assoc,
      ← map_mul, mul_comm (chebR K m y) (σ ^ m), ← lemma1_part_iii_div hσ hσ0 m, mul_pow,
      ← map_pow (PowerSeries.C : K →+* PowerSeries K) (σ ^ m) 2, ← pow_mul, mul_comm m 2,
      pow_mul, hσ]
  have h1 := congr_arg (PowerSeries.rescale (σ ^ m)) (gsmlOgf_eq K m ((l : ℤ) - 1) y)
  have h2 := congr_arg (PowerSeries.rescale (σ ^ m)) (gsmlOgf_eq K m ((l : ℤ) - 2) y)
  simp only [map_mul, map_sub, rescale_C_eq', PowerSeries.rescale_X] at h1 h2
  rw [ghmlOgf_eq_gsmlOgf p q hσ hσ0 m l, hden, mul_add,
    mul_left_comm _ (PowerSeries.C (q * σ ^ ((l : ℤ) - 1))),
    mul_left_comm _ (PowerSeries.C (p * s * σ ^ ((l : ℤ) - 2))), h1, h2]
  have hs0 : horadam01Z r s (l : ℤ) = σ ^ ((l : ℤ) - 1) * chebS K ((l : ℤ) - 1) y :=
    horadam01Z_eq_chebS hσ hσ0 l
  have hs1 : horadam01Z r s ((l : ℤ) - 1) = σ ^ ((l : ℤ) - 2) * chebS K ((l : ℤ) - 2) y := by
    have h := horadam01Z_eq_chebS (r := r) hσ hσ0 ((l : ℤ) - 1)
    rwa [show (l : ℤ) - 1 - 1 = (l : ℤ) - 2 by ring] at h
  have hm0 : horadam01Z r s ((m + l : ℕ) : ℤ) =
      σ ^ m * σ ^ ((l : ℤ) - 1) * chebS K ((m : ℤ) + ((l : ℤ) - 1)) y := by
    have h := horadam01Z_eq_chebS (r := r) hσ hσ0 ((m + l : ℕ) : ℤ)
    rwa [show (((m + l : ℕ) : ℤ) - 1) = (m : ℤ) + ((l : ℤ) - 1) by push_cast; ring,
      zpow_add₀ hσ0, zpow_natCast] at h
  have hm1 : horadam01Z r s (((m + l : ℕ) : ℤ) - 1) =
      σ ^ m * σ ^ ((l : ℤ) - 2) * chebS K ((m : ℤ) + ((l : ℤ) - 2)) y := by
    have h := horadam01Z_eq_chebS (r := r) hσ hσ0 (((m + l : ℕ) : ℤ) - 1)
    rwa [show (((m + l : ℕ) : ℤ) - 1 - 1) = (m : ℤ) + ((l : ℤ) - 2) by push_cast; ring,
      zpow_add₀ hσ0, zpow_natCast] at h
  rw [horadamSeq_eq_horadam01Z p q r hs l, hs0, hs1,
    horadamSeq_eq_horadam01Z p q r hs (m + l), hm0, hm1, lemma1_part_iii_div hσ hσ0 m]
  have hterm : ∀ a b R c σm : K,
      PowerSeries.C a * (PowerSeries.C b -
          (PowerSeries.C b * PowerSeries.C R - PowerSeries.C c) *
            (PowerSeries.C σm * PowerSeries.X)) =
        PowerSeries.C (a * b) - PowerSeries.C (a * b * R * σm - a * c * σm) * PowerSeries.X := by
    intro a b R c σm; simp only [map_mul, map_sub, sub_mul, mul_sub]; ring
  have hsum : ∀ u1 v1 u2 v2 : K,
      (PowerSeries.C u1 - PowerSeries.C v1 * PowerSeries.X) +
        (PowerSeries.C u2 - PowerSeries.C v2 * PowerSeries.X) =
        PowerSeries.C (u1 + u2) - PowerSeries.C (v1 + v2) * PowerSeries.X := by
    intro u1 v1 u2 v2; simp only [map_add, add_mul]; ring
  rw [hterm, hterm, hsum]; dsimp only [y]
  congr 1
  · congr 1; ring
  · congr 2; ring

/-- Explicit unit-inverse fraction formula for `ghmlOgf p q r s m l`. -/
theorem ghmlOgf_eq_div {R : Type*} [CommRing R] (p q r s : R) (m l : ℕ) :
    ghmlOgf p q r s m l =
      (PowerSeries.C (horadamSeq p q r s l) -
          PowerSeries.C
              (horadamSeq p q r s l * horadamSumVal r s m - horadamSeq p q r s (m + l)) *
            PowerSeries.X) *
        ((isUnit_multisectionDenomSeries r s m).unit⁻¹).val :=
  eq_mul_unit_inv_of_mul_eq (isUnit_multisectionDenomSeries r s m) (ghmlOgf_eq p q r s m l)

/-- Derivation of `ghmlOgf_eq` directly from `horadamSeq_multisection_eq`. -/
theorem ghmlOgf_eq_of_horadamSeq_multisection {R : Type*} [CommRing R] (p q r s : R)
    (m l : ℕ)
    (hseq : ∀ n : ℕ, horadamSeq p q r s (m * n + l) =
      horadamSeq (horadamSeq p q r s l) (horadamSeq p q r s (m + l))
        (horadamSumVal r s m) (-((-s) ^ m)) n) :
    (1 - PowerSeries.C (horadamSumVal r s m) * PowerSeries.X +
          PowerSeries.C ((-s) ^ m) * PowerSeries.X ^ 2) *
        ghmlOgf p q r s m l =
      PowerSeries.C (horadamSeq p q r s l) -
        PowerSeries.C
            (horadamSeq p q r s l * horadamSumVal r s m - horadamSeq p q r s (m + l)) *
          PowerSeries.X := by
  have hogf : ghmlOgf p q r s m l =
      ogfHoradam (horadamSeq p q r s l) (horadamSeq p q r s (m + l))
        (horadamSumVal r s m) (-((-s) ^ m)) := by
    ext n; rw [coeff_ghmlOgf, coeff_ogfHoradam, hseq n]
  rw [hogf]
  have h := one_sub_mul_ogfHoradam (horadamSeq p q r s l) (horadamSeq p q r s (m + l))
    (horadamSumVal r s m) (-((-s) ^ m))
  simpa only [map_neg, neg_mul, sub_neg_eq_add] using h

/-- Equivalence between the sequence-level Horadam multi-section identity and `ghmlOgf_eq`. -/
theorem horadamSeq_multisection_iff_ghmlOgf {R : Type*} [CommRing R] (p q r s : R) (m l : ℕ) :
    (∀ n : ℕ, horadamSeq p q r s (m * n + l) =
      horadamSeq (horadamSeq p q r s l) (horadamSeq p q r s (m + l))
        (horadamSumVal r s m) (-((-s) ^ m)) n) ↔
      (1 - PowerSeries.C (horadamSumVal r s m) * PowerSeries.X +
            PowerSeries.C ((-s) ^ m) * PowerSeries.X ^ 2) *
          ghmlOgf p q r s m l =
        PowerSeries.C (horadamSeq p q r s l) -
          PowerSeries.C
              (horadamSeq p q r s l * horadamSumVal r s m - horadamSeq p q r s (m + l)) *
            PowerSeries.X := by
  refine ⟨ghmlOgf_eq_of_horadamSeq_multisection p q r s m l, fun h n ↦ ?_⟩
  have h1 := one_sub_mul_ogfHoradam (horadamSeq p q r s l) (horadamSeq p q r s (m + l))
    (horadamSumVal r s m) (-((-s) ^ m))
  simp only [map_neg, neg_mul, sub_neg_eq_add] at h1
  have hu := (isUnit_multisectionDenomSeries r s m).mul_right_inj.mp (h.trans h1.symm)
  simpa only [coeff_ghmlOgf, coeff_ogfHoradam] using congr_arg (PowerSeries.coeff n) hu

/-- **Main Theorem for `H` (one-sided over any commutative ring).** -/
theorem horadamSeq_multisection_eq {R : Type*} [CommRing R] (p q r s : R) (m l n : ℕ) :
    horadamSeq p q r s (m * n + l) =
      horadamSeq (horadamSeq p q r s l) (horadamSeq p q r s (m + l))
        (horadamSumVal r s m) (-((-s) ^ m)) n := by
  simp only [horadamSeq_def, horadamSumVal_def]
  exact LinearRecurrence.horadam_mul_add p q r s m l n

/-- **Main Theorem for `H` (Chebyshev `R` form over any commutative ring).** -/
theorem horadamSeq_multisection_chebR_eq {R : Type*} [CommRing R] (p q : R) {r s σ y : R}
    (hσ : σ ^ 2 = -s) (hy : σ * y = r) (m l n : ℕ) :
    horadamSeq p q r s (m * n + l) =
      horadamSeq (horadamSeq p q r s l) (horadamSeq p q r s (m + l))
        (σ ^ m * chebR R m y) (-((-s) ^ m)) n := by
  have h := horadamSeq_multisection_eq p q r s m l n; rwa [lemma1_part_iii hσ hy m] at h

/-- **Index-stride symmetry `m ↔ n` for `H`.** -/
theorem horadamSeq_multisection_comm {R : Type*} [CommRing R] (p q r s : R) (m l n : ℕ) :
    horadamSeq (horadamSeq p q r s l) (horadamSeq p q r s (m + l))
        (horadamSumVal r s m) (-((-s) ^ m)) n =
      horadamSeq (horadamSeq p q r s l) (horadamSeq p q r s (n + l))
        (horadamSumVal r s n) (-((-s) ^ n)) m := by
  rw [← horadamSeq_multisection_eq p q r s m l n, ← horadamSeq_multisection_eq p q r s n l m,
    mul_comm m n]

/-- **Main Theorem for two-sided `H` over a field `K`.** -/
theorem horadamZ_multisection_eq {K : Type*} [Field K] (p q r : K) {s : K} (hs : s ≠ 0)
    (m : ℕ) (l n : ℤ) :
    horadamZ p q r s (m * n + l) =
      horadamZ (horadamZ p q r s l) (horadamZ p q r s (m + l))
        (horadamSumVal r s m) (-((-s) ^ m)) n := by
  let r' : K := horadamSumVal r s m
  let s' : K := -((-s) ^ m)
  have h1 := horadam01Z_multisection_eq r hs m l n
  have h2 := horadam01Z_multisection_eq r hs m (l - 1) n
  rw [horadamZ_def, horadamZ_def, horadamZ_def, horadamZ_def,
    show (m : ℤ) * n + l - 1 = (m : ℤ) * n + (l - 1) by ring,
    show (m : ℤ) + l - 1 = (m : ℤ) + (l - 1) by ring, h1, h2]
  change q * (horadam01Z r s (m + l) * horadam01Z r' s' n +
        horadam01Z r s l * s' * horadam01Z r' s' (n - 1)) +
      p * s * (horadam01Z r s (m + (l - 1)) * horadam01Z r' s' n +
        horadam01Z r s (l - 1) * s' * horadam01Z r' s' (n - 1)) =
    (q * horadam01Z r s (m + l) + p * s * horadam01Z r s (m + (l - 1))) * horadam01Z r' s' n +
      (q * horadam01Z r s l + p * s * horadam01Z r s (l - 1)) * s' * horadam01Z r' s' (n - 1)
  ring

/-- **Main Theorem for two-sided `H` (homogeneous case `l = 0`).** -/
theorem horadamZ_multisection_zero_eq {K : Type*} [Field K] (p q r : K) {s : K} (hs : s ≠ 0)
    (m : ℕ) (n : ℤ) :
    horadamZ p q r s (m * n) =
      horadamZ p (horadamZ p q r s m) (horadamSumVal r s m) (-((-s) ^ m)) n := by
  simpa [horadamZ_zero p q r hs] using horadamZ_multisection_eq p q r hs m 0 n

/-- **Main Theorem for two-sided `H` (Chebyshev `R` form).** -/
theorem horadamZ_multisection_chebR_eq {K : Type*} [Field K] (p q : K) {r s σ : K}
    (hσ : σ ^ 2 = -s) (hσ0 : σ ≠ 0) (m : ℕ) (l n : ℤ) :
    horadamZ p q r s (m * n + l) =
      horadamZ (horadamZ p q r s l) (horadamZ p q r s (m + l))
        (σ ^ m * chebR K m (r / σ)) (-((-s) ^ m)) n := by
  have hs : s ≠ 0 := fun h0 ↦ hσ0 (sq_eq_zero_iff.mp (by rw [h0, neg_zero] at hσ; exact hσ))
  have h := horadamZ_multisection_eq p q r hs m l n; rwa [lemma1_part_iii_div hσ hσ0 m] at h

end MultisectionHoradam

/-! ### 5. Examples (Fibonacci Trisection, Chebyshev Trisection) and Source Discrepancy -/

section ExamplesAndWitnesses

private lemma nat_fib_eq_horadam01Seq (n : ℕ) :
    (Nat.fib n : ℂ) = horadam01Seq (1 : ℂ) 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 => rw [Nat.fib_add_two, Nat.cast_add, horadam01Seq_add_two, ih0, ih1]; ring

private lemma horadamSumVal_fib_three : horadamSumVal (1 : ℂ) 1 3 = 4 := by
  rw [lemma1_part_i]; simp; norm_num

private lemma four_div_I_eq : (4 : ℂ) / Complex.I = -4 * Complex.I := by
  rw [div_eq_iff Complex.I_ne_zero, mul_assoc, ← sq, Complex.I_sq]; norm_num

private lemma I_zpow_sub_one_eq (n : ℕ) :
    Complex.I ^ ((n : ℤ) - 1) = -Complex.I ^ n * Complex.I := by
  have h2 : Complex.I ^ (2 : ℤ) = -1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, Complex.I_sq]
  rw [show (n : ℤ) - 1 = ((n : ℤ) + 1) - 2 by ring, zpow_sub₀ Complex.I_ne_zero, h2,
    div_neg, div_one, zpow_add_one₀ Complex.I_ne_zero, zpow_natCast]; ring

private lemma horadam01Seq_four_one_chebS (k : ℕ) :
    horadam01Seq (4 : ℂ) 1 k =
      Complex.I ^ ((k : ℤ) - 1) * chebS ℂ ((k : ℤ) - 1) (-4 * Complex.I) := by
  have h := horadam01Seq_eq_chebS (K := ℂ) (r := 4) (s := 1) Complex.I_sq Complex.I_ne_zero k
  rwa [four_div_I_eq] at h

private lemma fib_trisection_seq_eq (p q : ℂ) (l : ℕ)
    (hp : horadamSeq (0 : ℂ) 1 1 1 l = p) (hq : horadamSeq (0 : ℂ) 1 1 1 (3 + l) = q)
    (n : ℕ) : (Nat.fib (3 * n + l) : ℂ) = horadamSeq p q 4 1 n := by
  have hm := horadamSeq_multisection_eq (0 : ℂ) 1 1 1 3 l n
  rw [hp, hq, horadamSumVal_fib_three, show -((-(1 : ℂ)) ^ 3) = 1 by norm_num] at hm
  simpa [nat_fib_eq_horadam01Seq, horadam01Seq_def] using hm

private lemma fib_chebS_comb (ε : ℂ) (n : ℕ) :
    horadam01Seq (4 : ℂ) 1 (n + 1) + ε * horadam01Seq (4 : ℂ) 1 n =
      Complex.I ^ n * (chebS ℂ n (-4 * Complex.I) -
        ε * Complex.I * chebS ℂ ((n : ℤ) - 1) (-4 * Complex.I)) := by
  have ha := horadam01Seq_four_one_chebS (n + 1)
  have hb := horadam01Seq_four_one_chebS n
  rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, zpow_natCast] at ha
  rw [I_zpow_sub_one_eq] at hb; rw [ha, hb]; ring

/-- Fibonacci trisection, part `l = 0`:
`F(3n) = H(0, 2; 4, 1; n) = 2 * H01(4, 1; n) = 2 * I ^ (n - 1) * S(n - 1, -4 * I)`. -/
theorem fibonacci_trisection_part0 (n : ℕ) :
    (Nat.fib (3 * n) : ℂ) = horadamSeq (0 : ℂ) 2 4 1 n ∧
      (Nat.fib (3 * n) : ℂ) = 2 * horadam01Seq (4 : ℂ) 1 n ∧
      (Nat.fib (3 * n) : ℂ) =
        2 * Complex.I ^ ((n : ℤ) - 1) * chebS ℂ ((n : ℤ) - 1) (-4 * Complex.I) := by
  have h1 := fib_trisection_seq_eq 0 2 0 (by simp) (by simp; norm_num) n
  have h2 : (Nat.fib (3 * n) : ℂ) = 2 * horadam01Seq (4 : ℂ) 1 n := by
    have hm := horadam01Seq_multisection_zero_eq (1 : ℂ) 1 3 n
    have h3 : horadam01Seq (1 : ℂ) 1 3 = 2 := by simp; norm_num
    rw [h3, horadamSumVal_fib_three, show -((-(1 : ℂ)) ^ 3) = 1 by norm_num] at hm
    simpa [nat_fib_eq_horadam01Seq] using hm
  exact ⟨by simpa using h1, h2, by rw [h2, horadam01Seq_four_one_chebS n, mul_assoc]⟩

/-- Fibonacci trisection, part `l = 1` (with positive prefactor `+I ^ n`):
`F(3n + 1) = H(1, 3; 4, 1; n) = H01(4, 1; n + 1) - H01(4, 1; n) =`
`+I ^ n * (S(n, -4 * I) + I * S(n - 1, -4 * I))`. -/
theorem fibonacci_trisection_part1 (n : ℕ) :
    (Nat.fib (3 * n + 1) : ℂ) = horadamSeq (1 : ℂ) 3 4 1 n ∧
      (Nat.fib (3 * n + 1) : ℂ) = horadam01Seq (4 : ℂ) 1 (n + 1) - horadam01Seq (4 : ℂ) 1 n ∧
      (Nat.fib (3 * n + 1) : ℂ) =
        Complex.I ^ n * (chebS ℂ n (-4 * Complex.I) +
          Complex.I * chebS ℂ ((n : ℤ) - 1) (-4 * Complex.I)) := by
  have h1 := fib_trisection_seq_eq 1 3 1 (by simp) (by simp; norm_num) n
  have h2 : (Nat.fib (3 * n + 1) : ℂ) =
      horadam01Seq (4 : ℂ) 1 (n + 1) - horadam01Seq (4 : ℂ) 1 n := by
    rw [h1]; cases n with
    | zero => simp
    | succ k => rw [horadamSeq_succ_eq_horadam01Seq, horadam01Seq_add_two]; ring
  have h3 : (Nat.fib (3 * n + 1) : ℂ) =
      Complex.I ^ n * (chebS ℂ n (-4 * Complex.I) +
        Complex.I * chebS ℂ ((n : ℤ) - 1) (-4 * Complex.I)) := by
    have hc := fib_chebS_comb (-1) n; rw [h2]; linear_combination hc
  exact ⟨h1, h2, h3⟩

/-- Fibonacci trisection, part `l = 2`:
`F(3n + 2) = H(1, 5; 4, 1; n) = H01(4, 1; n + 1) + H01(4, 1; n) =`
`I ^ n * (S(n, -4 * I) - I * S(n - 1, -4 * I))`. -/
theorem fibonacci_trisection_part2 (n : ℕ) :
    (Nat.fib (3 * n + 2) : ℂ) = horadamSeq (1 : ℂ) 5 4 1 n ∧
      (Nat.fib (3 * n + 2) : ℂ) = horadam01Seq (4 : ℂ) 1 (n + 1) + horadam01Seq (4 : ℂ) 1 n ∧
      (Nat.fib (3 * n + 2) : ℂ) =
        Complex.I ^ n * (chebS ℂ n (-4 * Complex.I) -
          Complex.I * chebS ℂ ((n : ℤ) - 1) (-4 * Complex.I)) := by
  have h1 := fib_trisection_seq_eq 1 5 2 (by simp) (by simp; norm_num) n
  have h2 : (Nat.fib (3 * n + 2) : ℂ) =
      horadam01Seq (4 : ℂ) 1 (n + 1) + horadam01Seq (4 : ℂ) 1 n := by
    rw [h1]; cases n with
    | zero => simp
    | succ k => rw [horadamSeq_succ_eq_horadam01Seq, horadam01Seq_add_two]; ring
  have h3 : (Nat.fib (3 * n + 2) : ℂ) =
      Complex.I ^ n * (chebS ℂ n (-4 * Complex.I) -
        Complex.I * chebS ℂ ((n : ℤ) - 1) (-4 * Complex.I)) := by
    have hc := fib_chebS_comb 1 n; rw [h2]; linear_combination hc
  exact ⟨h1, h2, h3⟩

/-- Concrete witness at `n = 0` confirming `+I ^ n` (and refuting `-I ^ n`) in
`fibonacci_trisection_part1`. -/
theorem fibonacci_trisection_part1_source_discrepancy :
    (Nat.fib (3 * 0 + 1) : ℂ) = 1 ∧
      Complex.I ^ (0 : ℕ) * (chebS ℂ 0 (-4 * Complex.I) +
        Complex.I * chebS ℂ ((0 : ℤ) - 1) (-4 * Complex.I)) = 1 ∧
      -Complex.I ^ (0 : ℕ) * (chebS ℂ 0 (-4 * Complex.I) +
        Complex.I * chebS ℂ ((0 : ℤ) - 1) (-4 * Complex.I)) ≠
        (Nat.fib (3 * 0 + 1) : ℂ) := by
  have hf : (Nat.fib (3 * 0 + 1) : ℂ) = 1 := by simp
  have hneg : -Complex.I ^ (0 : ℕ) * (chebS ℂ 0 (-4 * Complex.I) +
      Complex.I * chebS ℂ ((0 : ℤ) - 1) (-4 * Complex.I)) = -1 := by simp
  refine ⟨hf, by simp, ?_⟩; rw [hf, hneg]; norm_num

/-- Chebyshev `S` trisection identities and `m = 3` generating-function equations for
indeterminate `y : R`. -/
theorem chebyshev_trisection_examples (R : Type*) [CommRing R] (y : R) (n : ℤ) :
    chebR R 3 y = y * (y ^ 2 - 3) ∧
      chebS R (3 * n) y = chebS R n (chebR R 3 y) + y * chebS R (n - 1) (chebR R 3 y) ∧
      chebS R (3 * n + 2) y = chebS R 2 y * chebS R n (chebR R 3 y) ∧
      (1 - PowerSeries.C (chebR R 3 y) * PowerSeries.X + PowerSeries.X ^ 2) *
          gsmlOgf R 3 0 y = 1 + PowerSeries.C y * PowerSeries.X ∧
      (1 - PowerSeries.C (chebR R 3 y) * PowerSeries.X + PowerSeries.X ^ 2) *
          gsmlOgf R 3 1 y = PowerSeries.C y + PowerSeries.X ∧
      (1 - PowerSeries.C (chebR R 3 y) * PowerSeries.X + PowerSeries.X ^ 2) *
          gsmlOgf R 3 2 y = PowerSeries.C (y ^ 2 - 1) := by
  have hS3 : chebS R 3 y = y * (y ^ 2 - 2) := by
    have h := chebS_add_two R 1 y
    rw [show (1 : ℤ) + 2 = 3 by ring, show (1 : ℤ) + 1 = 2 by ring, chebS_two, chebS_one] at h
    rw [h]; ring
  have hR3 : chebR R 3 y = y * (y ^ 2 - 3) := by
    rw [chebR_def, show (3 : ℤ) - 2 = 1 by ring, hS3, chebS_one]; ring
  have hS4 : chebS R 4 y = 1 - 3 * y ^ 2 + y ^ 4 := by
    have h := chebS_add_two R 2 y
    rw [show (2 : ℤ) + 2 = 4 by ring, show (2 : ℤ) + 1 = 3 by ring, hS3, chebS_two] at h
    rw [h]; ring
  have hS5 : chebS R 5 y = chebS R 2 y * chebR R 3 y := by
    have h := lemma2_eq52 R 3 y
    rwa [show (2 : ℤ) * 3 - 1 = 5 by ring, show (3 : ℤ) - 1 = 2 by ring] at h
  have hpoly0 : chebS R (3 * n) y =
      chebS R n (chebR R 3 y) + y * chebS R (n - 1) (chebR R 3 y) := by
    have h := congr_arg (Polynomial.eval y) (Polynomial.Chebyshev.S_mul R 3 n)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, ← chebS_def,
      ← chebR_eq_chebyshevC] at h
    rwa [show (3 : ℤ) - 2 = 1 by ring, chebS_one] at h
  have hpoly2 : chebS R (3 * n + 2) y = chebS R 2 y * chebS R n (chebR R 3 y) := by
    have h := congr_arg (Polynomial.eval y) (Polynomial.Chebyshev.S_mul_add R 3 n 2)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp, ← chebS_def,
      ← chebR_eq_chebyshevC] at h
    rw [show (3 : ℤ) + 2 = 5 by ring, hS5, mul_assoc, ← mul_sub] at h
    have hrec := chebS_add_one R (n - 1) (chebR R 3 y)
    rw [show n - 1 + 1 = n by ring, show n - 1 - 1 = n - 2 by ring] at hrec; rw [h, ← hrec]
  have hogf0 := gsmlOgf_eq R 3 0 y
  have hogf1 := gsmlOgf_eq R 3 1 y
  have hogf2 := gsmlOgf_eq R 3 2 y
  rw [add_zero, chebS_zero, one_mul, show ((3 : ℕ) : ℤ) = 3 by rfl, hR3, hS3,
    show y * (y ^ 2 - 3) - y * (y ^ 2 - 2) = -y by ring, map_neg, neg_mul, sub_neg_eq_add,
    map_one, ← hR3] at hogf0
  rw [show ((3 : ℕ) : ℤ) + 1 = 4 by ring, show ((3 : ℕ) : ℤ) = 3 by rfl, chebS_one, hR3,
    hS4, show y * (y * (y ^ 2 - 3)) - (1 - 3 * y ^ 2 + y ^ 4) = -1 by ring, map_neg, map_one,
    neg_mul, one_mul, sub_neg_eq_add, ← hR3] at hogf1
  rw [show ((3 : ℕ) : ℤ) + 2 = 5 by ring, show ((3 : ℕ) : ℤ) = 3 by rfl, hS5, sub_self,
    map_zero, zero_mul, sub_zero, chebS_two] at hogf2
  exact ⟨hR3, hpoly0, hpoly2, hogf0, hogf1, hogf2⟩

end ExamplesAndWitnesses

end Papers.arxiv_2304_12937
