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

public import PaperLib.Algebra.LinearRecurrence.ChebyshevSection
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ZPow

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# General Linear Three-Term Recurrence, Transfer Matrix, and Chebyshev Polynomials

This module formalizes Section 3 of Gary Detlefs and Wolfdieter Lang, *"Improved Formula for the
Multi-Section of the Linear Three-Term Recurrence Sequence"* (`arXiv:2304.12937`), building on
`PaperLib.Algebra.LinearRecurrence.ChebyshevSection` under standard Lean axioms.

We develop:
* the general Horadam sequence `horadamSeq p q r s n` and unit-seed sequence `horadam01Seq r s n`
  over commutative rings, together with their two-sided integer-indexed extensions `horadam01Z`
  and `horadamZ` over fields, seed-reduction identities, and negative-index reflections;
* the Binet--de Moivre closed-form formula `horadam01Z_binet` (and `horadamZ_binet`) under the
  non-degeneracy hypothesis `r ^ 2 + 4 * s ≠ 0`, together with the concrete parabolic
  counterexample `binet_degenerate_counterexample` at `(r, s) = (2, -1)`;
* the `2 × 2` transfer matrix `qMatrix r s`, its trace, determinant, Cayley--Hamilton identity,
  and natural-number and integer powers expressed both via Cayley--Hamilton and via evaluated
  Chebyshev polynomials `chebS`;
* the monic Chebyshev `T`-polynomial `chebR`, the repaired trace identity `trace_qMatrix_zpow`
  carrying the `(√(-s)) ^ n` prefactor (with the concrete counterexample
  `trace_qMatrix_unscaled_counterexample` to the unscaled trace claim), the Cassini--Simson
  identity `cassini_simson_chebS` (including its determinant derivation), the `H01`-to-`S`
  reduction `horadam01Z_eq_chebS`, and the formal power series generating functions `ogfHoradam01`,
  `ogfHoradam`, and `ogfChebS`.

## Main declarations

* `Papers.arxiv_2304_12937.horadamSeq`, `Papers.arxiv_2304_12937.horadam01Seq`,
  `Papers.arxiv_2304_12937.horadam01Z`, `Papers.arxiv_2304_12937.horadamZ`:
  one-sided and two-sided Horadam sequences and seed-reduction / negative-reflection laws.
* `Papers.arxiv_2304_12937.binetRoot`, `Papers.arxiv_2304_12937.horadam01Z_binet`,
  `Papers.arxiv_2304_12937.horadamZ_binet`,
  `Papers.arxiv_2304_12937.horadam01Z_binet_complex`,
  `Papers.arxiv_2304_12937.binet_degenerate_counterexample`:
  Binet--de Moivre formulas for non-degenerate signatures and parabolic counterexample.
* `Papers.arxiv_2304_12937.qMatrix`, `Papers.arxiv_2304_12937.chebS`,
  `Papers.arxiv_2304_12937.qMatrix_pow_cayleyHamilton`,
  `Papers.arxiv_2304_12937.qMatrix_pow_chebS`,
  `Papers.arxiv_2304_12937.qMatrix_zpow_cayleyHamilton`,
  `Papers.arxiv_2304_12937.qMatrix_zpow_chebS`:
  transfer matrix, evaluated Chebyshev `S`-polynomials, and natural/integer matrix powers.
* `Papers.arxiv_2304_12937.chebR`, `Papers.arxiv_2304_12937.trace_qMatrix_pow`,
  `Papers.arxiv_2304_12937.trace_qMatrix_zpow`,
  `Papers.arxiv_2304_12937.trace_qMatrix_unscaled_counterexample`:
  monic Chebyshev `R`-polynomials and repaired transfer-matrix trace identities.
* `Papers.arxiv_2304_12937.cassini_simson_chebS`,
  `Papers.arxiv_2304_12937.cassini_simson_chebS_of_det`,
  `Papers.arxiv_2304_12937.horadam01Z_eq_chebS`:
  Cassini--Simson identity and reduction of `H01` to `S`.
* `Papers.arxiv_2304_12937.ogfHoradam01`, `Papers.arxiv_2304_12937.ogfHoradam`,
  `Papers.arxiv_2304_12937.ogfChebS`,
  `Papers.arxiv_2304_12937.one_sub_mul_ogfHoradam01`,
  `Papers.arxiv_2304_12937.ogfHoradam_eq_add_mul_ogfHoradam01`,
  `Papers.arxiv_2304_12937.one_sub_mul_ogfHoradam`,
  `Papers.arxiv_2304_12937.one_sub_mul_ogfChebS`:
  ordinary generating functions for `H01`, `H`, and `S`.

## Source correspondence

* `arXiv:2304.12937`, Section 3 (*General linear three term recurrence*):
  * Eq. (14): `horadamSeq_add_two`, `horadamSeq_of_two_le`, `horadamZ_add_two`, `horadamZ_add_one`
  * Eq. (15): `horadamSeq_zero`, `horadamSeq_one`, `horadamZ_zero`, `horadamZ_one`
  * Eq. (16) and negative seeds: `horadamZ_def`, `horadamSeq_eq_horadam01Z`,
    `horadamSeq_succ_eq_horadam01Seq`, `horadam01Z_neg_one`, `horadam01Z_neg_two`
  * Eq. (17): `horadam01Z_neg_reflection`, `horadamZ_neg_reflection`
  * Eq. (18) (repaired with `r ^ 2 + 4 * s ≠ 0`): `binetRoot`, `binetRoot_ne_zero`,
    `neg_div_binetRoot_eq`, `horadam01Z_binet`, `horadam01Seq_binet`, `horadamZ_binet`,
    `horadam01Z_binet_complex`, `horadamZ_binet_complex`, `binet_degenerate_counterexample`
  * Eq. (19): `qMatrix`, `trace_qMatrix`, `det_qMatrix`, `qMatrix_sq`
  * Eq. (20): `qMatrix_pow_succ_cayleyHamilton`, `qMatrix_pow_cayleyHamilton`,
    `qMatrix_zpow_cayleyHamilton`
  * Eq. (21): `chebS`, `chebS_natCast_eq_horadamSeq`, `chebS_neg_one`, `chebS_neg_sub_two`
  * Eq. (22): `qMatrix_pow_chebS`, `qMatrix_zpow_chebS`, `qMatrix_zpow_horadam01Z`
  * Eq. (23) (repaired with `(√(-s)) ^ n`): `chebR`, `chebR_eq_chebyshevC`,
    `chebR_eq_two_mul_chebyshevT`, `trace_qMatrix_pow`, `trace_qMatrix_zpow`,
    `trace_qMatrix_unscaled_counterexample`
  * Eq. (24): `cassini_simson_chebS`, `det_qMatrix_pow`, `det_qMatrix_zpow`,
    `cassini_simson_chebS_of_det`
  * Eq. (25): `horadam01Seq_succ_eq_chebS`, `horadam01Z_eq_chebS`
  * Eq. (26): `ogfHoradam01`, `one_sub_mul_ogfHoradam01`, `ogfHoradam01_eq_X_mul_inv`
  * Eq. (27): `ogfHoradam`, `ogfHoradam_eq_add_mul_ogfHoradam01`
  * Eq. (28): `one_sub_mul_ogfHoradam`, `ogfHoradam_eq_mul_inv`
  * Eq. (29): `ogfChebS`, `one_sub_mul_ogfChebS`, `ogfChebS_eq_inv`

## Formalization Notes

1. **Missing non-degeneracy hypothesis in Eq. (18) (Binet--de Moivre formula):**
   Section 3 assumes only that the integer signature `(r, s)` has `r ≠ 0` and `s ≠ 0`, which
   permits parabolic signatures with `r ^ 2 + 4 * s = 0` such as `(r, s) = (2, -1)`. In that
   case `λ(r, s) = r / 2 = -s / λ(r, s)`, so the denominator `λ(r, s) - (-s / λ(r, s))` in Eq. (18)
   vanishes (`0 / 0 = 0` under totalized division), whereas `H01(2, -1; 1) = 1 ≠ 0`
   (`binet_degenerate_counterexample`). Adding `r ^ 2 + 4 * s ≠ 0` repairs the formula
   (`horadam01Z_binet`).
2. **Missing `(√(-s)) ^ n` prefactor in Eq. (23) (trace of `Q ^ n`):**
   Eq. (23) writes `(1 / 2) * Tr(Q ^ n(r, s)) = (1 / 2) * (S(n, r / √(-s)) - S(n - 2, r / √(-s)))`,
   omitting the `(√(-s)) ^ n` prefactor present in Eq. (22). At `n = 2`, `(r, s) = (2, -4)`
   (`√(-s) = 2`), `(1 / 2) * Tr(Q ^ 2) = -2` whereas `(1 / 2) * R(2, 1) = -1 / 2`
   (`trace_qMatrix_unscaled_counterexample`). Including `(√(-s)) ^ n` gives the exact identity
   `trace_qMatrix_zpow`. (The prose immediately following Eq. (23) also writes
   `R(n, x) = T(n, x / 2) / 2` in place of `R(n, x) = 2 * T(n, x / 2) = S(n, x) - S(n - 2, x)`.)
-/

@[expose] public section

namespace Papers.arxiv_2304_12937

private theorem fin2_matrix_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private theorem fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

private theorem fin2_zero_ne_one : (0 : Fin 2) ≠ 1 := by decide

/-! ### Horadam sequences `H(p, q; r, s; n)` and `H01(r, s; n)` -/

section HoradamSequences

section CommRing

variable {R : Type*} [CommRing R]

/-- The general Horadam sequence `H(p, q; r, s; n)` over a commutative ring `R`, satisfying
`H(0) = p`, `H(1) = q`, and `H(n + 2) = r * H(n + 1) + s * H(n)`. -/
def horadamSeq (p q r s : R) (n : ℕ) : R :=
  LinearRecurrence.horadam p q r s n

/-- Definitional formula for `horadamSeq`. -/
theorem horadamSeq_def (p q r s : R) (n : ℕ) :
    horadamSeq p q r s n = LinearRecurrence.horadam p q r s n :=
  rfl

/-- Initial value `horadamSeq p q r s 0 = p`. -/
@[simp]
theorem horadamSeq_zero (p q r s : R) : horadamSeq p q r s 0 = p := by
  rw [horadamSeq_def, LinearRecurrence.horadam_zero]

/-- Initial value `horadamSeq p q r s 1 = q`. -/
@[simp]
theorem horadamSeq_one (p q r s : R) : horadamSeq p q r s 1 = q := by
  rw [horadamSeq_def, LinearRecurrence.horadam_one]

/-- Three-term recurrence `horadamSeq p q r s (n + 2) = r * horadamSeq p q r s (n + 1) +
s * horadamSeq p q r s n`. -/
@[simp]
theorem horadamSeq_add_two (p q r s : R) (n : ℕ) :
    horadamSeq p q r s (n + 2) = r * horadamSeq p q r s (n + 1) + s * horadamSeq p q r s n := by
  simp only [horadamSeq_def, LinearRecurrence.horadam_add_two]

/-- Three-term recurrence for `horadamSeq` indexed by `n ≥ 2`. -/
theorem horadamSeq_of_two_le (p q r s : R) {n : ℕ} (hn : 2 ≤ n) :
    horadamSeq p q r s n = r * horadamSeq p q r s (n - 1) + s * horadamSeq p q r s (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  exact horadamSeq_add_two p q r s m

/-- The unit-seed Horadam sequence `H01(r, s; n) = H(0, 1; r, s; n)`. -/
def horadam01Seq (r s : R) (n : ℕ) : R :=
  horadamSeq 0 1 r s n

/-- Definitional formula for `horadam01Seq`. -/
theorem horadam01Seq_def (r s : R) (n : ℕ) :
    horadam01Seq r s n = horadamSeq 0 1 r s n :=
  rfl

/-- Initial value `horadam01Seq r s 0 = 0`. -/
@[simp]
theorem horadam01Seq_zero (r s : R) : horadam01Seq r s 0 = 0 := by
  rw [horadam01Seq_def, horadamSeq_zero]

/-- Initial value `horadam01Seq r s 1 = 1`. -/
@[simp]
theorem horadam01Seq_one (r s : R) : horadam01Seq r s 1 = 1 := by
  rw [horadam01Seq_def, horadamSeq_one]

/-- Three-term recurrence `horadam01Seq r s (n + 2) = r * horadam01Seq r s (n + 1) +
s * horadam01Seq r s n`. -/
@[simp]
theorem horadam01Seq_add_two (r s : R) (n : ℕ) :
    horadam01Seq r s (n + 2) = r * horadam01Seq r s (n + 1) + s * horadam01Seq r s n := by
  simp only [horadam01Seq_def, horadamSeq_add_two]

/-- Three-term recurrence for `horadam01Seq` indexed by `n ≥ 2`. -/
theorem horadam01Seq_of_two_le (r s : R) {n : ℕ} (hn : 2 ≤ n) :
    horadam01Seq r s n = r * horadam01Seq r s (n - 1) + s * horadam01Seq r s (n - 2) := by
  rw [horadam01Seq_def, horadamSeq_of_two_le 0 1 r s hn]
  rfl

/-- Reduction of `horadamSeq p q r s (n + 1)` to `horadam01Seq r s` over any commutative ring. -/
theorem horadamSeq_succ_eq_horadam01Seq (p q r s : R) (n : ℕ) :
    horadamSeq p q r s (n + 1) = q * horadam01Seq r s (n + 1) + p * s * horadam01Seq r s n := by
  rw [horadamSeq_def, LinearRecurrence.horadam_succ_eq_lucasU,
    ← LinearRecurrence.horadam_zero_one_eq_lucasU,
    ← LinearRecurrence.horadam_zero_one_eq_lucasU]
  simp_rw [← horadamSeq_def, ← horadam01Seq_def]
  ring

end CommRing

section Field

variable {K : Type*} [Field K]

/-- Two-sided integer-indexed extension `H01(r, s; n)` over a field `K`, agreeing with
`horadam01Seq r s` on non-negative indices and extended to `ℤ` via `LinearRecurrence.lucasUZ`. -/
def horadam01Z (r s : K) (n : ℤ) : K :=
  LinearRecurrence.lucasUZ r (-s) n

/-- Definitional formula for `horadam01Z`. -/
theorem horadam01Z_def (r s : K) (n : ℤ) :
    horadam01Z r s n = LinearRecurrence.lucasUZ r (-s) n :=
  rfl

/-- Agreement of `horadam01Z` with `horadam01Seq` on non-negative integer indices. -/
@[simp]
theorem horadam01Z_natCast (r s : K) (n : ℕ) :
    horadam01Z r s n = horadam01Seq r s n := by
  rw [horadam01Z_def, LinearRecurrence.lucasUZ_natCast,
    ← LinearRecurrence.horadam_zero_one_eq_lucasU,
    ← horadamSeq_def, ← horadam01Seq_def]

/-- Value of `horadam01Z` at `0`. -/
@[simp]
theorem horadam01Z_zero (r s : K) : horadam01Z r s 0 = 0 := by
  rw [horadam01Z_def, LinearRecurrence.lucasUZ_zero]

/-- Value of `horadam01Z` at `1`. -/
@[simp]
theorem horadam01Z_one (r s : K) : horadam01Z r s 1 = 1 := by
  rw [horadam01Z_def, LinearRecurrence.lucasUZ_one]

/-- Evaluation of `horadam01Z` at a negated natural index `-n`. -/
theorem horadam01Z_neg_natCast (r s : K) (n : ℕ) :
    horadam01Z r s (-n) = -horadam01Seq r s n / (-s) ^ n := by
  rw [horadam01Z_def, LinearRecurrence.lucasUZ_neg_natCast,
    ← LinearRecurrence.horadam_zero_one_eq_lucasU,
    ← horadamSeq_def, ← horadam01Seq_def]

/-- Value of `horadam01Z` at `-1`: `horadam01Z r s (-1) = 1 / s`. -/
theorem horadam01Z_neg_one (r s : K) : horadam01Z r s (-1) = 1 / s := by
  have h := horadam01Z_neg_natCast r s 1
  simp only [Nat.cast_one, horadam01Seq_one, pow_one] at h
  rw [h, neg_div_neg_eq]

/-- Value of `horadam01Z` at `-2`: `horadam01Z r s (-2) = -r / s ^ 2`. -/
theorem horadam01Z_neg_two (r s : K) : horadam01Z r s (-2) = -r / s ^ 2 := by
  have h := horadam01Z_neg_natCast r s 2
  have h2 : horadam01Seq r s 2 = r := by simp
  simp only [Nat.cast_ofNat, h2, neg_sq] at h
  exact h

/-- Negative-index reflection law `horadam01Z r s n = -((-s) ^ n) * horadam01Z r s (-n)` for
`s ≠ 0` and all `n : ℤ`. -/
theorem horadam01Z_neg_reflection (r : K) {s : K} (hs : s ≠ 0) (n : ℤ) :
    horadam01Z r s n = -((-s) ^ n) * horadam01Z r s (-n) := by
  have hneg : (-s : K) ≠ 0 := neg_ne_zero.mpr hs
  have h := LinearRecurrence.lucasUZ_neg (p := r) hneg n
  rw [← horadam01Z_def, ← horadam01Z_def] at h
  have hpow : (-s) ^ n ≠ 0 := zpow_ne_zero n hneg
  rw [h]
  field_simp

/-- Two-sided recurrence for `horadam01Z` when `s ≠ 0`. -/
theorem horadam01Z_add_two (r : K) {s : K} (hs : s ≠ 0) (n : ℤ) :
    horadam01Z r s (n + 2) = r * horadam01Z r s (n + 1) + s * horadam01Z r s n := by
  have hneg : (-s : K) ≠ 0 := neg_ne_zero.mpr hs
  have h := LinearRecurrence.lucasUZ_add_two (p := r) hneg n
  rw [← horadam01Z_def, ← horadam01Z_def, ← horadam01Z_def] at h
  rw [h]
  ring

/-- Shifted two-sided recurrence for `horadam01Z` when `s ≠ 0`. -/
theorem horadam01Z_add_one (r : K) {s : K} (hs : s ≠ 0) (n : ℤ) :
    horadam01Z r s (n + 1) = r * horadam01Z r s n + s * horadam01Z r s (n - 1) := by
  have h := horadam01Z_add_two r hs (n - 1)
  have i1 : n - 1 + 2 = n + 1 := by ring
  have i2 : n - 1 + 1 = n := by ring
  rwa [i1, i2] at h

/-- Two-sided integer-indexed general Horadam sequence `H(p, q; r, s; n)` over a field `K`,
defined via `q * H01(r, s; n) + p * s * H01(r, s; n - 1)`. -/
def horadamZ (p q r s : K) (n : ℤ) : K :=
  q * horadam01Z r s n + p * s * horadam01Z r s (n - 1)

/-- Definitional formula for `horadamZ`. -/
theorem horadamZ_def (p q r s : K) (n : ℤ) :
    horadamZ p q r s n = q * horadam01Z r s n + p * s * horadam01Z r s (n - 1) :=
  rfl

/-- Initial value `horadamZ p q r s 0 = p` when `s ≠ 0`. -/
theorem horadamZ_zero (p q r : K) {s : K} (hs : s ≠ 0) : horadamZ p q r s 0 = p := by
  rw [horadamZ_def, zero_sub, horadam01Z_zero, horadam01Z_neg_one]
  field_simp
  ring

/-- Initial value `horadamZ p q r s 1 = q`. -/
@[simp]
theorem horadamZ_one (p q r s : K) : horadamZ p q r s 1 = q := by
  rw [horadamZ_def, sub_self, horadam01Z_one, horadam01Z_zero]
  ring

/-- Agreement of `horadamZ` with `horadamSeq` on all `n : ℕ` when `s ≠ 0`. -/
theorem horadamZ_natCast (p q r : K) {s : K} (hs : s ≠ 0) (n : ℕ) :
    horadamZ p q r s n = horadamSeq p q r s n := by
  cases n with
  | zero =>
    simp only [Nat.cast_zero, horadamSeq_zero]
    exact horadamZ_zero p q r hs
  | succ m =>
    have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
    rw [horadamZ_def, hsub, horadam01Z_natCast, horadam01Z_natCast,
      horadamSeq_succ_eq_horadam01Seq]

/-- Seed-reduction identity expressing `horadamSeq p q r s n` in terms of `horadam01Z` for all
`n : ℕ` (including `n = 0`) when `s ≠ 0`. -/
theorem horadamSeq_eq_horadam01Z (p q r : K) {s : K} (hs : s ≠ 0) (n : ℕ) :
    horadamSeq p q r s n = q * horadam01Z r s n + p * s * horadam01Z r s ((n : ℤ) - 1) := by
  rw [← horadamZ_natCast p q r hs n, horadamZ_def]

/-- Two-sided recurrence for `horadamZ` when `s ≠ 0`. -/
theorem horadamZ_add_two (p q r : K) {s : K} (hs : s ≠ 0) (n : ℤ) :
    horadamZ p q r s (n + 2) = r * horadamZ p q r s (n + 1) + s * horadamZ p q r s n := by
  rw [horadamZ_def, horadamZ_def, horadamZ_def]
  have h1 := horadam01Z_add_two r hs n
  have h2 := horadam01Z_add_two r hs (n - 1)
  have i1 : n - 1 + 2 = n + 1 := by ring
  have i2 : n - 1 + 1 = n := by ring
  have i3 : n + 2 - 1 = n + 1 := by ring
  have i4 : n + 1 - 1 = n := by ring
  rw [i1, i2] at h2
  rw [i3, i4, h1, h2]
  ring

/-- Shifted two-sided recurrence for `horadamZ` when `s ≠ 0`. -/
theorem horadamZ_add_one (p q r : K) {s : K} (hs : s ≠ 0) (n : ℤ) :
    horadamZ p q r s (n + 1) = r * horadamZ p q r s n + s * horadamZ p q r s (n - 1) := by
  have h := horadamZ_add_two p q r hs (n - 1)
  have i1 : n - 1 + 2 = n + 1 := by ring
  have i2 : n - 1 + 1 = n := by ring
  rwa [i1, i2] at h

/-- Negative-index reflection law `horadamZ p q r s n = (-s) ^ n * horadamZ p (p * r - q) r s (-n)`
for `s ≠ 0` and all `n : ℤ`. -/
theorem horadamZ_neg_reflection (p q r : K) {s : K} (hs : s ≠ 0) (n : ℤ) :
    horadamZ p q r s n = (-s) ^ n * horadamZ p (p * r - q) r s (-n) := by
  rw [horadamZ_def, horadamZ_def]
  have hn := horadam01Z_neg_reflection r hs n
  have hn1 := horadam01Z_neg_reflection r hs (n - 1)
  have hrec := horadam01Z_add_two r hs (-n - 1)
  have i1 : -(n - 1) = -n + 1 := by ring
  have i2 : -n - 1 + 2 = -n + 1 := by ring
  have i3 : -n - 1 + 1 = -n := by ring
  rw [i1] at hn1
  rw [i2, i3] at hrec
  have hpow : (-s) ^ (n - 1) = (-s) ^ n * (-s)⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ (neg_ne_zero.mpr hs), zpow_neg_one]
  rw [hn, hn1, hpow, hrec]
  field_simp
  ring

end Field

end HoradamSequences

/-! ### Binet--de Moivre formula and parabolic counterexample -/

section BinetFormula

/-- Characteristic root `λ(r, s) = (r + Δ) / 2` where `Δ ^ 2 = r ^ 2 + 4 * s`. -/
def binetRoot {K : Type*} [Field K] (r Δ : K) : K :=
  (r + Δ) / 2

/-- Definitional formula for `binetRoot`. -/
theorem binetRoot_def {K : Type*} [Field K] (r Δ : K) :
    binetRoot r Δ = (r + Δ) / 2 :=
  rfl

private theorem binetRoot_mul_conj {K : Type*} [Field K] [NeZero (2 : K)] {r s Δ : K}
    (hΔ : Δ ^ 2 = r ^ 2 + 4 * s) :
    binetRoot r Δ * ((r - Δ) / 2) = -s := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  rw [binetRoot_def]
  have hsq : (r + Δ) * (r - Δ) = -4 * s := by
    linear_combination -hΔ
  field_simp
  linear_combination hsq

/-- When `s ≠ 0` and `Δ ^ 2 = r ^ 2 + 4 * s` in a field of characteristic `≠ 2`, `binetRoot r Δ`
is nonzero. -/
theorem binetRoot_ne_zero {K : Type*} [Field K] [NeZero (2 : K)] {r s Δ : K}
    (hs : s ≠ 0) (hΔ : Δ ^ 2 = r ^ 2 + 4 * s) :
    binetRoot r Δ ≠ 0 := by
  intro h0
  have hmul := binetRoot_mul_conj hΔ
  rw [h0, zero_mul] at hmul
  exact hs (neg_eq_zero.mp hmul.symm)

/-- Companion root identity `-s / binetRoot r Δ = (r - Δ) / 2`. -/
theorem neg_div_binetRoot_eq {K : Type*} [Field K] [NeZero (2 : K)] {r s Δ : K}
    (hs : s ≠ 0) (hΔ : Δ ^ 2 = r ^ 2 + 4 * s) :
    -s / binetRoot r Δ = (r - Δ) / 2 := by
  have hne : binetRoot r Δ ≠ 0 := binetRoot_ne_zero hs hΔ
  rw [div_eq_iff hne, mul_comm]
  exact (binetRoot_mul_conj hΔ).symm

/-- Vieta sum identity `binetRoot r Δ + (-s / binetRoot r Δ) = r`. -/
theorem binetRoot_add_neg_div {K : Type*} [Field K] [NeZero (2 : K)] {r s Δ : K}
    (hs : s ≠ 0) (hΔ : Δ ^ 2 = r ^ 2 + 4 * s) :
    binetRoot r Δ + (-s / binetRoot r Δ) = r := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  rw [neg_div_binetRoot_eq hs hΔ, binetRoot_def]
  field_simp
  ring

/-- Vieta product identity `binetRoot r Δ * (-s / binetRoot r Δ) = -s`. -/
theorem binetRoot_mul_neg_div {K : Type*} [Field K] [NeZero (2 : K)] {r s Δ : K}
    (hs : s ≠ 0) (hΔ : Δ ^ 2 = r ^ 2 + 4 * s) :
    binetRoot r Δ * (-s / binetRoot r Δ) = -s :=
  mul_div_cancel₀ (-s) (binetRoot_ne_zero hs hΔ)

/-- Root difference identity `binetRoot r Δ - (-s / binetRoot r Δ) = Δ`. -/
theorem binetRoot_sub_neg_div {K : Type*} [Field K] [NeZero (2 : K)] {r s Δ : K}
    (hs : s ≠ 0) (hΔ : Δ ^ 2 = r ^ 2 + 4 * s) :
    binetRoot r Δ - (-s / binetRoot r Δ) = Δ := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  rw [neg_div_binetRoot_eq hs hΔ, binetRoot_def]
  field_simp
  ring

/-- **Binet--de Moivre formula for two-sided `H01`:** when `s ≠ 0`, `Δ ^ 2 = r ^ 2 + 4 * s`, and
`Δ ≠ 0` in a field of characteristic `≠ 2`,
`horadam01Z r s n = (λ ^ n - (-s / λ) ^ n) / (λ - (-s / λ))` for all `n : ℤ`. -/
theorem horadam01Z_binet {K : Type*} [Field K] [NeZero (2 : K)] {r s Δ : K}
    (hs : s ≠ 0) (hΔ : Δ ^ 2 = r ^ 2 + 4 * s) (hΔ0 : Δ ≠ 0) (n : ℤ) :
    horadam01Z r s n =
      (binetRoot r Δ ^ n - (-s / binetRoot r Δ) ^ n) /
        (binetRoot r Δ - (-s / binetRoot r Δ)) := by
  have hlam : binetRoot r Δ ≠ 0 := binetRoot_ne_zero hs hΔ
  have hmu : -s / binetRoot r Δ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hs) hlam
  have hne : binetRoot r Δ ≠ -s / binetRoot r Δ := by
    rw [← sub_ne_zero, binetRoot_sub_neg_div hs hΔ]
    exact hΔ0
  have h := LinearRecurrence.lucasUZ_eq_div_zpow hlam hmu hne n
  rw [binetRoot_add_neg_div hs hΔ, binetRoot_mul_neg_div hs hΔ, ← horadam01Z_def] at h
  exact h

/-- **Binet--de Moivre formula for `horadam01Seq`:** natural-number specialization of
`horadam01Z_binet`. -/
theorem horadam01Seq_binet {K : Type*} [Field K] [NeZero (2 : K)] {r s Δ : K}
    (hs : s ≠ 0) (hΔ : Δ ^ 2 = r ^ 2 + 4 * s) (hΔ0 : Δ ≠ 0) (n : ℕ) :
    horadam01Seq r s n =
      (binetRoot r Δ ^ n - (-s / binetRoot r Δ) ^ n) /
        (binetRoot r Δ - (-s / binetRoot r Δ)) := by
  have h := horadam01Z_binet hs hΔ hΔ0 n
  simpa only [horadam01Z_natCast, zpow_natCast] using h

/-- **Binet--de Moivre formula for general two-sided Horadam sequences `horadamZ`:** when `s ≠ 0`,
`Δ ^ 2 = r ^ 2 + 4 * s`, and `Δ ≠ 0`, `horadamZ p q r s n` equals
`((q - p * (-s / λ)) * λ ^ n - (q - p * λ) * (-s / λ) ^ n) / (λ - (-s / λ))` for all `n : ℤ`. -/
theorem horadamZ_binet {K : Type*} [Field K] [NeZero (2 : K)] (p q : K) {r s Δ : K}
    (hs : s ≠ 0) (hΔ : Δ ^ 2 = r ^ 2 + 4 * s) (hΔ0 : Δ ≠ 0) (n : ℤ) :
    horadamZ p q r s n =
      ((q - p * (-s / binetRoot r Δ)) * binetRoot r Δ ^ n -
          (q - p * binetRoot r Δ) * (-s / binetRoot r Δ) ^ n) /
        (binetRoot r Δ - (-s / binetRoot r Δ)) := by
  rw [horadamZ_def, horadam01Z_binet hs hΔ hΔ0 n, horadam01Z_binet hs hΔ hΔ0 (n - 1)]
  generalize hlam_eq : binetRoot r Δ = lam
  generalize hmu_eq : -s / lam = mu
  have hlam : lam ≠ 0 := hlam_eq ▸ binetRoot_ne_zero hs hΔ
  have hmu : mu ≠ 0 := hmu_eq ▸ div_ne_zero (neg_ne_zero.mpr hs) hlam
  have hmul : lam * mu = -s := by
    rw [← hmu_eq]
    exact mul_div_cancel₀ (-s) hlam
  have hs_eq : s = -(lam * mu) := by
    rw [hmul, neg_neg]
  have h1 : s * lam ^ (n - 1) = -mu * lam ^ n := by
    rw [hs_eq, sub_eq_add_neg, zpow_add₀ hlam, zpow_neg_one]
    have hcancel : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam
    calc
      -(lam * mu) * (lam ^ n * lam⁻¹)
        = -(mu * lam ^ n * (lam * lam⁻¹)) := by ring
      _ = -mu * lam ^ n := by rw [hcancel]; ring
  have h2 : s * mu ^ (n - 1) = -lam * mu ^ n := by
    rw [hs_eq, sub_eq_add_neg, zpow_add₀ hmu, zpow_neg_one]
    have hcancel : mu * mu⁻¹ = 1 := mul_inv_cancel₀ hmu
    calc
      -(lam * mu) * (mu ^ n * mu⁻¹)
        = -(lam * mu ^ n * (mu * mu⁻¹)) := by ring
      _ = -lam * mu ^ n := by rw [hcancel]; ring
  have hnum :
      q * (lam ^ n - mu ^ n) + p * s * (lam ^ (n - 1) - mu ^ (n - 1)) =
        (q - p * mu) * lam ^ n - (q - p * lam) * mu ^ n := by
    calc
      q * (lam ^ n - mu ^ n) + p * s * (lam ^ (n - 1) - mu ^ (n - 1))
        = q * (lam ^ n - mu ^ n) + p * (s * lam ^ (n - 1) - s * mu ^ (n - 1)) := by ring
      _ = q * (lam ^ n - mu ^ n) + p * (-mu * lam ^ n - -lam * mu ^ n) := by rw [h1, h2]
      _ = (q - p * mu) * lam ^ n - (q - p * lam) * mu ^ n := by ring
  simp_rw [← mul_div_assoc]
  rw [← add_div, hnum]

/-- Complex Binet--de Moivre formula for `horadam01Z` using `Δ = Complex.sqrt (r ^ 2 + 4 * s)`. -/
theorem horadam01Z_binet_complex {r s : ℂ} (hs : s ≠ 0) (hdisc : r ^ 2 + 4 * s ≠ 0) (n : ℤ) :
    horadam01Z r s n =
      (binetRoot r (Complex.sqrt (r ^ 2 + 4 * s)) ^ n -
          (-s / binetRoot r (Complex.sqrt (r ^ 2 + 4 * s))) ^ n) /
        (binetRoot r (Complex.sqrt (r ^ 2 + 4 * s)) -
          (-s / binetRoot r (Complex.sqrt (r ^ 2 + 4 * s)))) := by
  have hΔ : Complex.sqrt (r ^ 2 + 4 * s) ^ 2 = r ^ 2 + 4 * s :=
    Complex.cpow_ofNat_inv_pow (r ^ 2 + 4 * s) 2
  have hΔ0 : Complex.sqrt (r ^ 2 + 4 * s) ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hΔ
    exact hdisc hΔ.symm
  exact horadam01Z_binet hs hΔ hΔ0 n

/-- Complex Binet--de Moivre formula for `horadamZ` using `Δ = Complex.sqrt (r ^ 2 + 4 * s)`. -/
theorem horadamZ_binet_complex (p q : ℂ) {r s : ℂ} (hs : s ≠ 0) (hdisc : r ^ 2 + 4 * s ≠ 0)
    (n : ℤ) :
    horadamZ p q r s n =
      ((q - p * (-s / binetRoot r (Complex.sqrt (r ^ 2 + 4 * s)))) *
            binetRoot r (Complex.sqrt (r ^ 2 + 4 * s)) ^ n -
          (q - p * binetRoot r (Complex.sqrt (r ^ 2 + 4 * s))) *
            (-s / binetRoot r (Complex.sqrt (r ^ 2 + 4 * s))) ^ n) /
        (binetRoot r (Complex.sqrt (r ^ 2 + 4 * s)) -
          (-s / binetRoot r (Complex.sqrt (r ^ 2 + 4 * s)))) := by
  have hΔ : Complex.sqrt (r ^ 2 + 4 * s) ^ 2 = r ^ 2 + 4 * s :=
    Complex.cpow_ofNat_inv_pow (r ^ 2 + 4 * s) 2
  have hΔ0 : Complex.sqrt (r ^ 2 + 4 * s) ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hΔ
    exact hdisc hΔ.symm
  exact horadamZ_binet p q hs hΔ hΔ0 n

/-- Concrete parabolic counterexample showing that the Binet--de Moivre quotient fails without
`r ^ 2 + 4 * s ≠ 0`: for the nonzero signature `(r, s) = (2, -1)`, `r ^ 2 + 4 * s = 0`, the
Binet denominator vanishes (`0 / 0 = 0`), while `horadam01Seq (2 : ℚ) (-1) 1 = 1 ≠ 0`. -/
theorem binet_degenerate_counterexample :
    (2 : ℚ) ≠ 0 ∧ (-1 : ℚ) ≠ 0 ∧ (2 : ℚ) ^ 2 + 4 * (-1) = 0 ∧
      binetRoot (2 : ℚ) 0 - (-(-1 : ℚ) / binetRoot (2 : ℚ) 0) = 0 ∧
      (binetRoot (2 : ℚ) 0 ^ (1 : ℤ) - (-(-1 : ℚ) / binetRoot (2 : ℚ) 0) ^ (1 : ℤ)) /
          (binetRoot (2 : ℚ) 0 - (-(-1 : ℚ) / binetRoot (2 : ℚ) 0)) = 0 ∧
      horadam01Seq (2 : ℚ) (-1) 1 = 1 ∧ horadam01Seq (2 : ℚ) (-1) 1 ≠ 0 := by
  rw [binetRoot_def, horadam01Seq_one]
  norm_num

end BinetFormula

/-! ### Transfer matrix `Q(r, s)`, Chebyshev `S`-polynomials, and powers `Q ^ n` -/

section TransferMatrix

section ChebS

/-- Evaluated rescaled Chebyshev polynomial `S(n, x) = (Polynomial.Chebyshev.S R n).eval x`
for `n : ℤ` and `x : R`. -/
noncomputable def chebS (R : Type*) [CommRing R] (n : ℤ) (x : R) : R :=
  (Polynomial.Chebyshev.S R n).eval x

/-- Definitional formula for `chebS`. -/
theorem chebS_def (R : Type*) [CommRing R] (n : ℤ) (x : R) :
    chebS R n x = (Polynomial.Chebyshev.S R n).eval x :=
  rfl

/-- Value `chebS R 0 x = 1`. -/
@[simp]
theorem chebS_zero (R : Type*) [CommRing R] (x : R) : chebS R 0 x = 1 := by
  rw [chebS_def, Polynomial.Chebyshev.S_zero, Polynomial.eval_one]

/-- Value `chebS R 1 x = x`. -/
@[simp]
theorem chebS_one (R : Type*) [CommRing R] (x : R) : chebS R 1 x = x := by
  rw [chebS_def, Polynomial.Chebyshev.S_one, Polynomial.eval_X]

/-- Value `chebS R (-1) x = 0`. -/
@[simp]
theorem chebS_neg_one (R : Type*) [CommRing R] (x : R) : chebS R (-1) x = 0 := by
  rw [chebS_def, Polynomial.Chebyshev.S_neg_one, Polynomial.eval_zero]

/-- Value `chebS R (-2) x = -1`. -/
@[simp]
theorem chebS_neg_two (R : Type*) [CommRing R] (x : R) : chebS R (-2) x = -1 := by
  rw [chebS_def, Polynomial.Chebyshev.S_neg_two, Polynomial.eval_neg, Polynomial.eval_one]

/-- Value `chebS R 2 x = x ^ 2 - 1`. -/
theorem chebS_two (R : Type*) [CommRing R] (x : R) : chebS R 2 x = x ^ 2 - 1 := by
  rw [chebS_def, Polynomial.Chebyshev.S_two, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]

/-- Two-step recurrence `chebS R (n + 2) x = x * chebS R (n + 1) x - chebS R n x`. -/
theorem chebS_add_two (R : Type*) [CommRing R] (n : ℤ) (x : R) :
    chebS R (n + 2) x = x * chebS R (n + 1) x - chebS R n x := by
  simp only [chebS_def, Polynomial.Chebyshev.S_add_two, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_X]

/-- Shifted two-step recurrence `chebS R (n + 1) x = x * chebS R n x - chebS R (n - 1) x`. -/
theorem chebS_add_one (R : Type*) [CommRing R] (n : ℤ) (x : R) :
    chebS R (n + 1) x = x * chebS R n x - chebS R (n - 1) x := by
  simp only [chebS_def, Polynomial.Chebyshev.S_add_one, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_X]

/-- Negative-index symmetry `chebS R (-n - 2) x = -chebS R n x`. -/
theorem chebS_neg_sub_two (R : Type*) [CommRing R] (n : ℤ) (x : R) :
    chebS R (-n - 2) x = -chebS R n x := by
  simp only [chebS_def, Polynomial.Chebyshev.S_neg_sub_two, Polynomial.eval_neg]

/-- Negative-index reflection `chebS R n x = -chebS R (-n - 2) x` for all `n : ℤ`. -/
theorem chebS_neg_reflection (R : Type*) [CommRing R] (n : ℤ) (x : R) :
    chebS R n x = -chebS R (-n - 2) x := by
  have h := chebS_neg_sub_two R (-n - 2) x
  have hidx : -(-n - 2) - 2 = n := by ring
  rw [hidx] at h
  rw [h]

/-- Identification `chebS R n x = horadamSeq 1 x x (-1) n` for all `n : ℕ`. -/
theorem chebS_natCast_eq_horadamSeq (R : Type*) [CommRing R] (n : ℕ) (x : R) :
    chebS R n x = horadamSeq 1 x x (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    have hidx1 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
    have hidx2 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    rw [hidx1, chebS_add_two, ← hidx2, ih1, ih0, horadamSeq_add_two]
    ring

end ChebS

section CommRing

variable {R : Type*} [CommRing R]

/-- The `2 × 2` transfer matrix `Q(r, s)` with top row `(r, s)` and bottom row `(1, 0)`. -/
def qMatrix (r s : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then r else s) else (if j = 0 then 1 else 0)

/-- Definitional formula for `qMatrix`. -/
theorem qMatrix_def (r s : R) :
    qMatrix r s = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then r else s) else (if j = 0 then 1 else 0) :=
  rfl

/-- Entrywise evaluation of `qMatrix`. -/
@[simp]
theorem qMatrix_apply (r s : R) (i j : Fin 2) :
    qMatrix r s i j =
      if i = 0 then (if j = 0 then r else s) else (if j = 0 then 1 else 0) :=
  rfl

/-- Top-left entry of `qMatrix r s`. -/
theorem qMatrix_zero_zero (r s : R) : qMatrix r s 0 0 = r := by
  simp

/-- Top-right entry of `qMatrix r s`. -/
theorem qMatrix_zero_one (r s : R) : qMatrix r s 0 1 = s := by
  simp

/-- Bottom-left entry of `qMatrix r s`. -/
theorem qMatrix_one_zero (r s : R) : qMatrix r s 1 0 = 1 := by
  simp

/-- Bottom-right entry of `qMatrix r s`. -/
theorem qMatrix_one_one (r s : R) : qMatrix r s 1 1 = 0 := by
  simp

/-- Trace of the transfer matrix: `Matrix.trace (qMatrix r s) = r`. -/
@[simp]
theorem trace_qMatrix (r s : R) : Matrix.trace (qMatrix r s) = r := by
  rw [Matrix.trace_fin_two]
  simp

/-- Determinant of the transfer matrix: `Matrix.det (qMatrix r s) = -s`. -/
@[simp]
theorem det_qMatrix (r s : R) : Matrix.det (qMatrix r s) = -s := by
  rw [Matrix.det_fin_two]
  simp

/-- Cayley--Hamilton relation for `qMatrix r s`: `qMatrix r s ^ 2 = r • qMatrix r s + s • 1`. -/
theorem qMatrix_sq (r s : R) :
    qMatrix r s ^ 2 = r • qMatrix r s + s • (1 : Matrix (Fin 2) (Fin 2) R) := by
  apply fin2_matrix_ext <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- Determinant of natural-number powers of `qMatrix r s`:
`Matrix.det (qMatrix r s ^ n) = (-s) ^ n`. -/
theorem det_qMatrix_pow (r s : R) (n : ℕ) :
    Matrix.det (qMatrix r s ^ n) = (-s) ^ n := by
  rw [Matrix.det_pow, det_qMatrix]

/-- Cayley--Hamilton Chebyshev expansion of positive powers `qMatrix r s ^ (n + 1)` over any
commutative ring `R` whenever `σ ^ 2 = -s` and `σ * y = r`. -/
theorem qMatrix_pow_succ_cayleyHamilton {r s σ y : R}
    (hσ : σ ^ 2 = -s) (hy : σ * y = r) (n : ℕ) :
    qMatrix r s ^ (n + 1) =
      (σ ^ (n + 1) * chebS R (n + 1) y) • (1 : Matrix (Fin 2) (Fin 2) R) +
        (σ ^ n * chebS R n y) • (qMatrix r s - r • (1 : Matrix (Fin 2) (Fin 2) R)) := by
  induction n with
  | zero =>
    simp only [zero_add, pow_one, chebS_one, pow_zero, Nat.cast_zero,
      chebS_zero, one_mul, one_smul, hy]
    apply fin2_matrix_ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih, add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
    have hqsub : (qMatrix r s - r • (1 : Matrix (Fin 2) (Fin 2) R)) * qMatrix r s =
        s • (1 : Matrix (Fin 2) (Fin 2) R) := by
      rw [sub_mul, Matrix.smul_mul, Matrix.one_mul, ← sq, qMatrix_sq]
      apply fin2_matrix_ext <;> simp
    have hqsplit : qMatrix r s =
        r • (1 : Matrix (Fin 2) (Fin 2) R) +
          (qMatrix r s - r • (1 : Matrix (Fin 2) (Fin 2) R)) := by
      apply fin2_matrix_ext <;> simp
    rw [hqsub, smul_smul]
    nth_rw 1 [hqsplit]
    rw [smul_add, smul_smul]
    have hscalar :
        σ ^ (k + 1) * chebS R (↑k + 1) y * r + σ ^ k * chebS R (↑k) y * s =
          σ ^ (k + 1 + 1) * chebS R (↑(k + 1) + 1) y := by
      have hrec := chebS_add_two R k y
      have hidx : (↑(k + 1) + 1 : ℤ) = (↑k : ℤ) + 2 := by push_cast; ring
      rw [hidx, hrec]
      have hs : s = -σ ^ 2 := by rw [hσ, neg_neg]
      rw [← hy, hs]
      ring
    rw [← hscalar]
    module

/-- Cayley--Hamilton Chebyshev expansion of all natural powers `qMatrix r s ^ n` over any
commutative ring `R` whenever `σ ^ 2 = -s` and `σ * y = r`. -/
theorem qMatrix_pow_cayleyHamilton {r s σ y : R}
    (hσ : σ ^ 2 = -s) (hy : σ * y = r) (n : ℕ) :
    qMatrix r s ^ n =
      (σ ^ n * chebS R n y) • (1 : Matrix (Fin 2) (Fin 2) R) +
        ((if n = 0 then 0 else σ ^ (n - 1)) * chebS R ((n : ℤ) - 1) y) •
          (qMatrix r s - r • (1 : Matrix (Fin 2) (Fin 2) R)) := by
  cases n with
  | zero =>
    simp
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, Nat.cast_succ, add_sub_cancel_right]
    exact qMatrix_pow_succ_cayleyHamilton hσ hy k

/-- Explicit `2 × 2` Chebyshev matrix form of `qMatrix r s ^ n` for all `n : ℕ` over any
commutative ring `R` whenever `σ ^ 2 = -s` and `σ * y = r`. -/
theorem qMatrix_pow_chebS {r s σ y : R}
    (hσ : σ ^ 2 = -s) (hy : σ * y = r) (n : ℕ) :
    qMatrix r s ^ n = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then
        if j = 0 then σ ^ n * chebS R n y
        else (if n = 0 then 0 else s * σ ^ (n - 1)) * chebS R ((n : ℤ) - 1) y
      else
        if j = 0 then (if n = 0 then 0 else σ ^ (n - 1)) * chebS R ((n : ℤ) - 1) y
        else -(σ ^ n * chebS R ((n : ℤ) - 2) y) := by
  rw [qMatrix_pow_cayleyHamilton hσ hy n]
  cases n with
  | zero =>
    apply fin2_matrix_ext <;> simp
  | succ k =>
    have hrec := chebS_add_one R k y
    have hidx1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have hidx2 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
    have hidx3 : ((k + 1 : ℕ) : ℤ) - 2 = (k : ℤ) - 1 := by push_cast; ring
    rw [hidx1] at hrec
    apply fin2_matrix_ext <;>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.one_apply, qMatrix_apply, Matrix.of_apply, smul_eq_mul,
        fin2_zero_ne_one, hidx2, hidx3]
    · ring
    · ring
    · ring
    · rw [hrec, ← hy]
      ring

end CommRing

section Field

variable {K : Type*} [Field K]

/-- Determinant of integer powers of `qMatrix r s` over a field `K` with `s ≠ 0`:
`Matrix.det (qMatrix r s ^ n) = (-s) ^ n` for all `n : ℤ`. -/
theorem det_qMatrix_zpow (r : K) {s : K} (hs : s ≠ 0) (n : ℤ) :
    Matrix.det (qMatrix r s ^ n) = (-s) ^ n := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, det_qMatrix_pow]
  | negSucc m =>
    have hpow_det : IsUnit (qMatrix r s ^ (m + 1)).det := by
      rw [det_qMatrix_pow]
      exact IsUnit.pow (m + 1) (IsUnit.mk0 (-s) (neg_ne_zero.mpr hs))
    have hmul : Matrix.det (qMatrix r s ^ (m + 1)) *
        Matrix.det ((qMatrix r s ^ (m + 1))⁻¹) = 1 := by
      rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ hpow_det, Matrix.det_one]
    rw [det_qMatrix_pow] at hmul
    rw [zpow_negSucc, zpow_negSucc]
    exact (inv_eq_of_mul_eq_one_right hmul).symm

/-- Explicit `2 × 2` Chebyshev matrix form of `qMatrix r s ^ n` for all `n : ℤ` over a field `K`
with `s ≠ 0` and `σ ^ 2 = -s`. -/
theorem qMatrix_zpow_chebS {r s σ : K} (hs : s ≠ 0) (hσ : σ ^ 2 = -s) (n : ℤ) :
    qMatrix r s ^ n = σ ^ n • Matrix.of fun i j : Fin 2 ↦
      if i = 0 then
        if j = 0 then chebS K n (r / σ) else (s / σ) * chebS K (n - 1) (r / σ)
      else
        if j = 0 then (1 / σ) * chebS K (n - 1) (r / σ) else -chebS K (n - 2) (r / σ) := by
  have hσ0 : σ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hσ
    exact hs (neg_eq_zero.mp hσ.symm)
  have hdet : IsUnit (qMatrix r s).det := by
    rw [det_qMatrix]
    exact IsUnit.mk0 (-s) (neg_ne_zero.mpr hs)
  let M : ℤ → Matrix (Fin 2) (Fin 2) K := fun m ↦
    σ ^ m • Matrix.of fun i j : Fin 2 ↦
      if i = 0 then
        if j = 0 then chebS K m (r / σ) else (s / σ) * chebS K (m - 1) (r / σ)
      else
        if j = 0 then (1 / σ) * chebS K (m - 1) (r / σ) else -chebS K (m - 2) (r / σ)
  change qMatrix r s ^ n = M n
  have hM0 : M 0 = 1 := by
    apply fin2_matrix_ext <;> simp [M]
  have hMstep : ∀ m : ℤ, M (m + 1) = M m * qMatrix r s := by
    intro m
    have hrec1 := chebS_add_one K m (r / σ)
    have hrec2 := chebS_add_one K (m - 1) (r / σ)
    have i1 : m - 1 + 1 = m := by ring
    have i2 : m - 1 - 1 = m - 2 := by ring
    have i3 : m + 1 - 1 = m := by ring
    have i4 : m + 1 - 2 = m - 1 := by ring
    rw [i1, i2] at hrec2
    have hs_eq : s = -σ ^ 2 := by rw [hσ, neg_neg]
    apply fin2_matrix_ext <;>
      simp only [M, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, qMatrix_apply,
        Fin.sum_univ_two, ↓reduceIte, fin2_one_ne_zero, smul_eq_mul, i3, i4]
    · rw [hrec1, zpow_add₀ hσ0 m 1, zpow_one, hs_eq]
      field_simp
      ring
    · rw [zpow_add₀ hσ0 m 1, zpow_one]
      field_simp
      ring
    · rw [hrec2, zpow_add₀ hσ0 m 1, zpow_one]
      field_simp
      ring
    · rw [zpow_add₀ hσ0 m 1, zpow_one, hs_eq]
      field_simp
      ring
  symm
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero, hM0]
  | succ k ih =>
    rw [Matrix.zpow_add_one hdet k, hMstep k, ih]
  | pred k ih =>
    have hsub : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
    calc
      M (-(k : ℤ) - 1) = M (-(k : ℤ) - 1) * (qMatrix r s * (qMatrix r s)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
      _ = (M (-(k : ℤ) - 1) * qMatrix r s) * (qMatrix r s)⁻¹ := by
        rw [Matrix.mul_assoc]
      _ = M (-(k : ℤ)) * (qMatrix r s)⁻¹ := by
        rw [← hMstep, hsub]
      _ = qMatrix r s ^ (-(k : ℤ)) * (qMatrix r s)⁻¹ := by
        rw [ih]
      _ = qMatrix r s ^ (-(k : ℤ) - 1) := by
        rw [← Matrix.zpow_sub_one hdet (-(k : ℤ))]

/-- Cayley--Hamilton Chebyshev expansion of integer powers `qMatrix r s ^ n` for all `n : ℤ`
over a field `K` with `s ≠ 0` and `σ ^ 2 = -s`. -/
theorem qMatrix_zpow_cayleyHamilton {r s σ : K} (hs : s ≠ 0) (hσ : σ ^ 2 = -s) (n : ℤ) :
    qMatrix r s ^ n =
      σ ^ n • (chebS K n (r / σ) • (1 : Matrix (Fin 2) (Fin 2) K) +
        (chebS K (n - 1) (r / σ) * (1 / σ)) •
          (qMatrix r s - r • (1 : Matrix (Fin 2) (Fin 2) K))) := by
  have hσ0 : σ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hσ
    exact hs (neg_eq_zero.mp hσ.symm)
  rw [qMatrix_zpow_chebS hs hσ n]
  have hrec := chebS_add_one K (n - 1) (r / σ)
  have i1 : n - 1 + 1 = n := by ring
  have i2 : n - 1 - 1 = n - 2 := by ring
  rw [i1, i2] at hrec
  have hs_eq : s = -σ ^ 2 := by rw [hσ, neg_neg]
  apply fin2_matrix_ext <;>
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.of_apply, qMatrix_apply, ↓reduceIte, fin2_one_ne_zero, fin2_zero_ne_one,
      smul_eq_mul]
  · ring
  · rw [hs_eq]
    field_simp
    ring
  · ring
  · rw [hrec]
    field_simp
    ring

/-- Representation of `qMatrix r s ^ n` directly in terms of `horadam01Z r s` for all `n : ℤ`. -/
theorem qMatrix_zpow_horadam01Z (r : K) {s : K} (hs : s ≠ 0) (n : ℤ) :
    qMatrix r s ^ n = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then
        if j = 0 then horadam01Z r s (n + 1) else s * horadam01Z r s n
      else
        if j = 0 then horadam01Z r s n else s * horadam01Z r s (n - 1) := by
  have hdet : IsUnit (qMatrix r s).det := by
    rw [det_qMatrix]
    exact IsUnit.mk0 (-s) (neg_ne_zero.mpr hs)
  let M : ℤ → Matrix (Fin 2) (Fin 2) K := fun m ↦
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then
        if j = 0 then horadam01Z r s (m + 1) else s * horadam01Z r s m
      else
        if j = 0 then horadam01Z r s m else s * horadam01Z r s (m - 1)
  change qMatrix r s ^ n = M n
  have hM0 : M 0 = 1 := by
    apply fin2_matrix_ext <;>
      simp only [M, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, fin2_one_ne_zero,
        fin2_zero_ne_one, zero_add, horadam01Z_one, horadam01Z_zero, mul_zero, zero_sub,
        horadam01Z_neg_one]
    exact mul_one_div_cancel hs
  have hMstep : ∀ m : ℤ, M (m + 1) = M m * qMatrix r s := by
    intro m
    have hrec1 := horadam01Z_add_one r hs (m + 1)
    have hrec2 := horadam01Z_add_one r hs m
    have i1 : m + 1 - 1 = m := by ring
    rw [i1] at hrec1
    apply fin2_matrix_ext <;>
      simp only [M, Matrix.mul_apply, Matrix.of_apply, qMatrix_apply, Fin.sum_univ_two,
        ↓reduceIte, fin2_one_ne_zero, i1]
    · rw [hrec1]
      ring
    · ring
    · rw [hrec2]
      ring
    · ring
  symm
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero, hM0]
  | succ k ih =>
    rw [Matrix.zpow_add_one hdet k, hMstep k, ih]
  | pred k ih =>
    have hsub : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
    calc
      M (-(k : ℤ) - 1) = M (-(k : ℤ) - 1) * (qMatrix r s * (qMatrix r s)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
      _ = (M (-(k : ℤ) - 1) * qMatrix r s) * (qMatrix r s)⁻¹ := by
        rw [Matrix.mul_assoc]
      _ = M (-(k : ℤ)) * (qMatrix r s)⁻¹ := by
        rw [← hMstep, hsub]
      _ = qMatrix r s ^ (-(k : ℤ)) * (qMatrix r s)⁻¹ := by
        rw [ih]
      _ = qMatrix r s ^ (-(k : ℤ) - 1) := by
        rw [← Matrix.zpow_sub_one hdet (-(k : ℤ))]

end Field

end TransferMatrix

/-! ### Trace identity, Cassini--Simson identity, `H01`-to-`S` reduction, and o.g.f.s -/

section TraceCassiniReductionOGF

/-- The monic Chebyshev `T`-polynomial `R(n, x) = S(n, x) - S(n - 2, x) = 2 * T(n, x / 2)`. -/
noncomputable def chebR (R : Type*) [CommRing R] (n : ℤ) (x : R) : R :=
  chebS R n x - chebS R (n - 2) x

/-- Definitional formula for `chebR`. -/
theorem chebR_def (R : Type*) [CommRing R] (n : ℤ) (x : R) :
    chebR R n x = chebS R n x - chebS R (n - 2) x :=
  rfl

/-- Identification of `chebR R n x` with the evaluated rescaled Chebyshev polynomial
`Polynomial.Chebyshev.C R n`. -/
theorem chebR_eq_chebyshevC (R : Type*) [CommRing R] (n : ℤ) (x : R) :
    chebR R n x = (Polynomial.Chebyshev.C R n).eval x := by
  rw [chebR_def, chebS_def, chebS_def, Polynomial.Chebyshev.C_eq_S_sub_S_sub_two,
    Polynomial.eval_sub]

/-- Value `chebR R 0 x = 2`. -/
@[simp]
theorem chebR_zero (R : Type*) [CommRing R] (x : R) : chebR R 0 x = 2 := by
  rw [chebR_eq_chebyshevC, Polynomial.Chebyshev.C_zero, Polynomial.eval_ofNat]

/-- Value `chebR R 1 x = x`. -/
@[simp]
theorem chebR_one (R : Type*) [CommRing R] (x : R) : chebR R 1 x = x := by
  rw [chebR_eq_chebyshevC, Polynomial.Chebyshev.C_one, Polynomial.eval_X]

/-- Evenness `chebR R (-n) x = chebR R n x`. -/
theorem chebR_neg (R : Type*) [CommRing R] (n : ℤ) (x : R) :
    chebR R (-n) x = chebR R n x := by
  rw [chebR_eq_chebyshevC, chebR_eq_chebyshevC, Polynomial.Chebyshev.C_neg]

/-- Two-step recurrence `chebR R (n + 2) x = x * chebR R (n + 1) x - chebR R n x`. -/
theorem chebR_add_two (R : Type*) [CommRing R] (n : ℤ) (x : R) :
    chebR R (n + 2) x = x * chebR R (n + 1) x - chebR R n x := by
  simp only [chebR_eq_chebyshevC, Polynomial.Chebyshev.C_add_two, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_X]

/-- Relation `chebR K n x = 2 * (Polynomial.Chebyshev.T K n).eval (x / 2)` over a field of
characteristic `≠ 2`. -/
theorem chebR_eq_two_mul_chebyshevT (K : Type*) [Field K] [NeZero (2 : K)] (n : ℤ) (x : K) :
    chebR K n x = 2 * (Polynomial.Chebyshev.T K n).eval (x / 2) := by
  rw [chebR_eq_chebyshevC]
  have h := congr_arg (Polynomial.eval (x / 2)) (Polynomial.Chebyshev.C_comp_two_mul_X K n)
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X] at h
  have h2 : (2 : K) * (x / 2) = x := mul_div_cancel₀ x (NeZero.ne 2)
  rwa [h2] at h

/-- **Repaired trace identity (natural-number powers):** over any commutative ring `R` with
`σ ^ 2 = -s` and `σ * y = r`, `Matrix.trace (qMatrix r s ^ n) = σ ^ n * chebR R n y`. -/
theorem trace_qMatrix_pow {R : Type*} [CommRing R] {r s σ y : R}
    (hσ : σ ^ 2 = -s) (hy : σ * y = r) (n : ℕ) :
    Matrix.trace (qMatrix r s ^ n) = σ ^ n * chebR R n y := by
  rw [qMatrix_pow_chebS hσ hy n, Matrix.trace_fin_two]
  simp only [Matrix.of_apply, ↓reduceIte, fin2_one_ne_zero, chebR_def]
  ring

/-- **Repaired trace identity (all integer powers):** over a field `K` with `s ≠ 0` and
`σ ^ 2 = -s`, `Matrix.trace (qMatrix r s ^ n) = σ ^ n * chebR K n (r / σ)` for all `n : ℤ`. -/
theorem trace_qMatrix_zpow {K : Type*} [Field K] {r s σ : K}
    (hs : s ≠ 0) (hσ : σ ^ 2 = -s) (n : ℤ) :
    Matrix.trace (qMatrix r s ^ n) = σ ^ n * chebR K n (r / σ) := by
  rw [qMatrix_zpow_chebS hs hσ n, Matrix.trace_fin_two]
  simp only [Matrix.smul_apply, Matrix.of_apply, ↓reduceIte, fin2_one_ne_zero,
    smul_eq_mul, chebR_def]
  ring

/-- **Repaired half-trace identity in terms of Chebyshev `T`-polynomials:** over a field `K` of
characteristic `≠ 2` with `s ≠ 0` and `σ ^ 2 = -s`, `(1 / 2) * Matrix.trace (qMatrix r s ^ n)`
equals `σ ^ n * (Polynomial.Chebyshev.T K n).eval (r / (2 * σ))`. -/
theorem half_trace_qMatrix_zpow {K : Type*} [Field K] [NeZero (2 : K)] {r s σ : K}
    (hs : s ≠ 0) (hσ : σ ^ 2 = -s) (n : ℤ) :
    (1 / 2 : K) * Matrix.trace (qMatrix r s ^ n) =
      σ ^ n * (Polynomial.Chebyshev.T K n).eval (r / (2 * σ)) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  rw [trace_qMatrix_zpow hs hσ n, chebR_eq_two_mul_chebyshevT]
  have hdiv : (r / σ) / 2 = r / (2 * σ) := by
    rw [div_div, mul_comm σ 2]
  rw [hdiv]
  field_simp

/-- Concrete counterexample showing that the unscaled trace identity without `(√(-s)) ^ n` fails:
at `n = 2`, `(r, s) = (2, -4)` (`σ = 2`), `(1 / 2) * Tr(Q ^ 2) = -2 ≠ -1 / 2 = (1 / 2) * R(2, 1)`.
-/
theorem trace_qMatrix_unscaled_counterexample :
    (1 / 2 : ℚ) * Matrix.trace (qMatrix (2 : ℚ) (-4) ^ (2 : ℤ)) = -2 ∧
      (1 / 2 : ℚ) * chebR ℚ 2 (2 / 2) = -1 / 2 ∧
      (1 / 2 : ℚ) * Matrix.trace (qMatrix (2 : ℚ) (-4) ^ (2 : ℤ)) ≠
        (1 / 2 : ℚ) * chebR ℚ 2 (2 / 2) := by
  have htr : Matrix.trace (qMatrix (2 : ℚ) (-4) ^ (2 : ℤ)) = -4 := by
    have h := trace_qMatrix_zpow (K := ℚ) (r := 2) (s := -4) (σ := 2)
      (by norm_num) (by norm_num) 2
    rw [h, chebR_eq_chebyshevC, Polynomial.Chebyshev.C_two]
    norm_num
  have hr : chebR ℚ 2 (2 / 2) = -1 := by
    rw [chebR_eq_chebyshevC, Polynomial.Chebyshev.C_two]
    norm_num
  rw [htr, hr]
  norm_num

/-- **Cassini--Simson identity for Chebyshev `S`-polynomials:**
`chebS R n y ^ 2 - chebS R (n - 1) y * chebS R (n + 1) y = 1` for all `n : ℤ` and `y : R`. -/
theorem cassini_simson_chebS (R : Type*) [CommRing R] (n : ℤ) (y : R) :
    chebS R n y ^ 2 - chebS R (n - 1) y * chebS R (n + 1) y = 1 := by
  have hsq := congr_arg (Polynomial.eval y) (Polynomial.Chebyshev.S_sq_add_S_sq R (n - 1))
  have hrec := chebS_add_one R n y
  have idx : n - 1 + 1 = n := by ring
  rw [idx] at hsq
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, ← chebS_def] at hsq
  rw [hrec]
  linear_combination hsq

/-- Derivation of the Cassini--Simson identity from `det (qMatrix r s ^ (n + 1)) = (-s) ^ (n + 1)`.
-/
theorem cassini_simson_chebS_of_det {K : Type*} [Field K] {r s σ : K}
    (hs : s ≠ 0) (hσ : σ ^ 2 = -s) (n : ℤ) :
    chebS K n (r / σ) ^ 2 - chebS K (n - 1) (r / σ) * chebS K (n + 1) (r / σ) = 1 := by
  have hσ0 : σ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hσ
    exact hs (neg_eq_zero.mp hσ.symm)
  have hdet1 := det_qMatrix_zpow r hs (n + 1)
  have hq := qMatrix_zpow_chebS (r := r) hs hσ (n + 1)
  have hdet2 : Matrix.det (qMatrix r s ^ (n + 1)) =
      (-s) ^ (n + 1) *
        (chebS K n (r / σ) ^ 2 - chebS K (n - 1) (r / σ) * chebS K (n + 1) (r / σ)) := by
    rw [hq, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
    have i1 : n + 1 - 1 = n := by ring
    have i2 : n + 1 - 2 = n - 1 := by ring
    have hs_eq : s = -σ ^ 2 := by rw [hσ, neg_neg]
    have hpow : (σ ^ (n + 1)) ^ 2 = (-s) ^ (n + 1) := by
      rw [← zpow_natCast (σ ^ (n + 1)) 2, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hσ]
    simp only [Matrix.of_apply, ↓reduceIte, fin2_one_ne_zero, i1, i2]
    rw [hpow, hs_eq]
    field_simp
    ring
  have hne : (-s) ^ (n + 1) ≠ 0 := zpow_ne_zero (n + 1) (neg_ne_zero.mpr hs)
  apply mul_left_cancel₀ hne
  rw [mul_one, ← hdet2, hdet1]

/-- Reduction of `horadam01Seq r s (n + 1)` to `chebS R n y` over any commutative ring `R`
whenever `σ ^ 2 = -s` and `σ * y = r`. -/
theorem horadam01Seq_succ_eq_chebS {R : Type*} [CommRing R] {r s σ y : R}
    (hσ : σ ^ 2 = -s) (hy : σ * y = r) (n : ℕ) :
    horadam01Seq r s (n + 1) = σ ^ n * chebS R n y := by
  rw [horadam01Seq_def, horadamSeq_def, chebS_def]
  exact (LinearRecurrence.pow_mul_chebyshevS_eq_horadam hσ hy n).symm

/-- **Reduction of `H01` to Chebyshev `S`-polynomials across all `n : ℤ`:** over a field `K`
with `σ ^ 2 = -s` and `σ ≠ 0`, `horadam01Z r s n = σ ^ (n - 1) * chebS K (n - 1) (r / σ)`. -/
theorem horadam01Z_eq_chebS {K : Type*} [Field K] {r s σ : K}
    (hσ : σ ^ 2 = -s) (hσ0 : σ ≠ 0) (n : ℤ) :
    horadam01Z r s n = σ ^ (n - 1) * chebS K (n - 1) (r / σ) := by
  have hs : s ≠ 0 := by
    intro h0
    rw [h0, neg_zero] at hσ
    exact hσ0 (sq_eq_zero_iff.mp hσ)
  cases n with
  | ofNat m =>
    cases m with
    | zero =>
      simp
    | succ k =>
      have hsucc := horadam01Seq_succ_eq_chebS hσ (mul_div_cancel₀ r hσ0) k
      have hidx : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
      rw [Int.ofNat_eq_natCast, horadam01Z_natCast, hidx, zpow_natCast, hsucc]
  | negSucc m =>
    rw [horadam01Z_neg_reflection r hs (Int.negSucc m)]
    have hpos : -Int.negSucc m = ((m + 1 : ℕ) : ℤ) := by omega
    have hsub : Int.negSucc m - 1 = -(m : ℤ) - 2 := by omega
    rw [hpos, horadam01Z_natCast, horadam01Seq_succ_eq_chebS hσ (mul_div_cancel₀ r hσ0) m,
      hsub, chebS_neg_sub_two]
    have hs_eq : -s = σ ^ (2 : ℤ) := by
      rw [← hσ, zpow_two, sq]
    have hpow1 : (-s) ^ Int.negSucc m = σ ^ (2 * Int.negSucc m) := by
      rw [hs_eq, ← zpow_mul]
    have hpow2 : σ ^ (2 * Int.negSucc m) * σ ^ (m : ℤ) = σ ^ (-(m : ℤ) - 2) := by
      rw [← zpow_add₀ hσ0]
      congr 1
      omega
    calc
      -((-s) ^ Int.negSucc m) * (σ ^ m * chebS K m (r / σ))
        = -(((-s) ^ Int.negSucc m * σ ^ (m : ℤ)) * chebS K m (r / σ)) := by
            rw [zpow_natCast]
            ring
      _ = -(σ ^ (-(m : ℤ) - 2) * chebS K m (r / σ)) := by
            rw [hpow1, hpow2]
      _ = σ ^ (-(m : ℤ) - 2) * -chebS K m (r / σ) := by ring

/-- Reduction of `horadam01Seq r s n` to `chebS` for all `n : ℕ` (including `n = 0`) over a
field `K` with `σ ^ 2 = -s` and `σ ≠ 0`. -/
theorem horadam01Seq_eq_chebS {K : Type*} [Field K] {r s σ : K}
    (hσ : σ ^ 2 = -s) (hσ0 : σ ≠ 0) (n : ℕ) :
    horadam01Seq r s n = σ ^ ((n : ℤ) - 1) * chebS K ((n : ℤ) - 1) (r / σ) := by
  rw [← horadam01Z_natCast, horadam01Z_eq_chebS hσ hσ0 n]

/-- Ordinary generating function `GH01(r, s; X)` of `{H01(r, s; n)}_{n ≥ 0}` in `PowerSeries R`. -/
noncomputable def ogfHoradam01 {R : Type*} [CommRing R] (r s : R) : PowerSeries R :=
  PowerSeries.mk (horadam01Seq r s)

/-- Definitional formula for `ogfHoradam01`. -/
theorem ogfHoradam01_def {R : Type*} [CommRing R] (r s : R) :
    ogfHoradam01 r s = PowerSeries.mk (horadam01Seq r s) :=
  rfl

/-- Coefficient extraction for `ogfHoradam01`. -/
@[simp]
theorem coeff_ogfHoradam01 {R : Type*} [CommRing R] (r s : R) (n : ℕ) :
    PowerSeries.coeff n (ogfHoradam01 r s) = horadam01Seq r s n :=
  PowerSeries.coeff_mk n _

/-- Ordinary generating function `GH(p, q; r, s; X)` of `{H(p, q; r, s; n)}_{n ≥ 0}` in
`PowerSeries R`. -/
noncomputable def ogfHoradam {R : Type*} [CommRing R] (p q r s : R) : PowerSeries R :=
  PowerSeries.mk (horadamSeq p q r s)

/-- Definitional formula for `ogfHoradam`. -/
theorem ogfHoradam_def {R : Type*} [CommRing R] (p q r s : R) :
    ogfHoradam p q r s = PowerSeries.mk (horadamSeq p q r s) :=
  rfl

/-- Coefficient extraction for `ogfHoradam`. -/
@[simp]
theorem coeff_ogfHoradam {R : Type*} [CommRing R] (p q r s : R) (n : ℕ) :
    PowerSeries.coeff n (ogfHoradam p q r s) = horadamSeq p q r s n :=
  PowerSeries.coeff_mk n _

/-- Ordinary generating function `GS(y; X)` of `{S(n, y)}_{n ≥ 0}` in `PowerSeries R`. -/
noncomputable def ogfChebS (R : Type*) [CommRing R] (y : R) : PowerSeries R :=
  PowerSeries.mk (fun n : ℕ ↦ chebS R n y)

/-- Definitional formula for `ogfChebS`. -/
theorem ogfChebS_def (R : Type*) [CommRing R] (y : R) :
    ogfChebS R y = PowerSeries.mk (fun n : ℕ ↦ chebS R n y) :=
  rfl

/-- Coefficient extraction for `ogfChebS`. -/
@[simp]
theorem coeff_ogfChebS (R : Type*) [CommRing R] (y : R) (n : ℕ) :
    PowerSeries.coeff n (ogfChebS R y) = chebS R n y :=
  PowerSeries.coeff_mk n _

/-- Rational generating function identity `(1 - C r * X - C s * X ^ 2) * ogfHoradam01 r s = X`. -/
theorem one_sub_mul_ogfHoradam01 {R : Type*} [CommRing R] (r s : R) :
    (1 - PowerSeries.C r * PowerSeries.X - PowerSeries.C s * PowerSeries.X ^ 2) *
        ogfHoradam01 r s =
      PowerSeries.X := by
  have hseq : horadam01Seq r s = LinearRecurrence.horadam 0 1 r s := by
    ext n
    rw [horadam01Seq_def, horadamSeq_def]
  rw [ogfHoradam01_def, hseq]
  exact LinearRecurrence.ogf_horadam_zero_one r s

/-- Decomposition of the general Horadam generating function in terms of `ogfHoradam01`:
`ogfHoradam p q r s = C p + (C q + C p * C s * X) * ogfHoradam01 r s`. -/
theorem ogfHoradam_eq_add_mul_ogfHoradam01 {R : Type*} [CommRing R] (p q r s : R) :
    ogfHoradam p q r s =
      PowerSeries.C p +
        (PowerSeries.C q + PowerSeries.C p * PowerSeries.C s * PowerSeries.X) *
          ogfHoradam01 r s := by
  ext n
  rw [coeff_ogfHoradam]
  rcases n with _ | m
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_mul, map_add, map_mul, map_mul,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, mul_zero, add_zero,
      ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_ogfHoradam01, horadam01Seq_zero,
      mul_zero, add_zero, horadamSeq_zero]
  · rw [map_add, PowerSeries.coeff_succ_C, zero_add, add_mul, map_add,
      mul_assoc (PowerSeries.C p * PowerSeries.C s) PowerSeries.X (ogfHoradam01 r s),
      mul_assoc (PowerSeries.C p) (PowerSeries.C s) (PowerSeries.X * ogfHoradam01 r s),
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, coeff_ogfHoradam01, coeff_ogfHoradam01,
      horadamSeq_succ_eq_horadam01Seq]
    ring

/-- Rational generating function identity
`(1 - C r * X - C s * X ^ 2) * ogfHoradam p q r s = C p - C (p * r - q) * X`. -/
theorem one_sub_mul_ogfHoradam {R : Type*} [CommRing R] (p q r s : R) :
    (1 - PowerSeries.C r * PowerSeries.X - PowerSeries.C s * PowerSeries.X ^ 2) *
        ogfHoradam p q r s =
      PowerSeries.C p - PowerSeries.C (p * r - q) * PowerSeries.X := by
  have hseq : horadamSeq p q r s = LinearRecurrence.horadam p q r s := by
    ext n
    rw [horadamSeq_def]
  rw [ogfHoradam_def, hseq]
  exact LinearRecurrence.ogf_horadam p q r s

/-- Rational generating function identity
`(1 - C y * X + X ^ 2) * ogfChebS R y = 1`. -/
theorem one_sub_mul_ogfChebS (R : Type*) [CommRing R] (y : R) :
    (1 - PowerSeries.C y * PowerSeries.X + PowerSeries.X ^ 2) * ogfChebS R y = 1 := by
  have hser : ogfChebS R y = Polynomial.Chebyshev.chebyshevSSeries R y := by
    ext n
    rw [coeff_ogfChebS, Polynomial.Chebyshev.coeff_chebyshevSSeries, chebS_def]
  rw [hser]
  exact Polynomial.Chebyshev.one_sub_add_X_sq_mul_chebyshevSSeries R y

/-- Invertibility of the Horadam denominator series `1 - C r * X - C s * X ^ 2` in
`PowerSeries R`. -/
theorem isUnit_horadamDenomSeries {R : Type*} [CommRing R] (r s : R) :
    IsUnit (1 - PowerSeries.C r * PowerSeries.X - PowerSeries.C s * PowerSeries.X ^ 2) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp

/-- Explicit unit-inverse fraction formula for `ogfHoradam01 r s` in `PowerSeries R`. -/
theorem ogfHoradam01_eq_X_mul_inv {R : Type*} [CommRing R] (r s : R) :
    ogfHoradam01 r s =
      PowerSeries.X * ((isUnit_horadamDenomSeries r s).unit⁻¹).val := by
  have hinv :
      ((isUnit_horadamDenomSeries r s).unit⁻¹).val *
        (1 - PowerSeries.C r * PowerSeries.X - PowerSeries.C s * PowerSeries.X ^ 2) = 1 :=
    (isUnit_horadamDenomSeries r s).unit.inv_mul
  rw [← one_mul (ogfHoradam01 r s)]
  nth_rw 1 [← hinv]
  rw [mul_assoc, one_sub_mul_ogfHoradam01, mul_comm]

/-- Explicit unit-inverse fraction formula for `ogfHoradam p q r s` in `PowerSeries R`. -/
theorem ogfHoradam_eq_mul_inv {R : Type*} [CommRing R] (p q r s : R) :
    ogfHoradam p q r s =
      (PowerSeries.C p - PowerSeries.C (p * r - q) * PowerSeries.X) *
        ((isUnit_horadamDenomSeries r s).unit⁻¹).val := by
  have hinv :
      ((isUnit_horadamDenomSeries r s).unit⁻¹).val *
        (1 - PowerSeries.C r * PowerSeries.X - PowerSeries.C s * PowerSeries.X ^ 2) = 1 :=
    (isUnit_horadamDenomSeries r s).unit.inv_mul
  rw [← one_mul (ogfHoradam p q r s)]
  nth_rw 1 [← hinv]
  rw [mul_assoc, one_sub_mul_ogfHoradam, mul_comm]

/-- Invertibility of the Chebyshev denominator series `1 - C y * X + X ^ 2` in `PowerSeries R`. -/
theorem isUnit_chebSDenomSeries (R : Type*) [CommRing R] (y : R) :
    IsUnit (1 - PowerSeries.C y * PowerSeries.X + PowerSeries.X ^ 2) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp

/-- Explicit unit-inverse fraction formula for `ogfChebS R y` in `PowerSeries R`. -/
theorem ogfChebS_eq_inv (R : Type*) [CommRing R] (y : R) :
    ogfChebS R y = ((isUnit_chebSDenomSeries R y).unit⁻¹).val := by
  have hinv :
      ((isUnit_chebSDenomSeries R y).unit⁻¹).val *
        (1 - PowerSeries.C y * PowerSeries.X + PowerSeries.X ^ 2) = 1 :=
    (isUnit_chebSDenomSeries R y).unit.inv_mul
  rw [← one_mul (ogfChebS R y)]
  nth_rw 1 [← hinv]
  rw [mul_assoc, one_sub_mul_ogfChebS, mul_one]

end TraceCassiniReductionOGF

/-! ### Non-vacuity witnesses on non-degenerate Horadam signatures -/

section Witnesses

/-- Non-vacuity witness for a hyperbolic Horadam signature `(p, q; r, s) = (2, 5; 3, 4)`
(`r ^ 2 + 4 * s = 25 = 5 ^ 2 ≠ 0`) and complex transfer-matrix signature `(r, s) = (3, 1)`
(`σ = Complex.I`): verifies Binet--de Moivre, negative reflection, transfer-matrix powers,
repaired trace, Cassini--Simson, and `H01`-to-`S` reduction simultaneously. -/
example :
    horadamZ (2 : ℚ) 5 3 4 (-2) = (-4 : ℚ) ^ (-2 : ℤ) * horadamZ 2 (2 * 3 - 5) 3 4 2 ∧
      horadam01Z (3 : ℚ) 4 3 = (binetRoot 3 5 ^ (3 : ℤ) - (-4 / binetRoot 3 5) ^ (3 : ℤ)) /
        (binetRoot 3 5 - (-4 / binetRoot 3 5)) ∧
      Matrix.trace (qMatrix (3 : ℂ) 1 ^ (3 : ℤ)) =
        Complex.I ^ (3 : ℤ) * chebR ℂ 3 (3 / Complex.I) ∧
      chebS ℤ 4 3 ^ 2 - chebS ℤ 3 3 * chebS ℤ 5 3 = 1 ∧
      horadam01Z (3 : ℂ) 1 (-2) = Complex.I ^ (-3 : ℤ) * chebS ℂ (-3) (3 / Complex.I) := by
  refine ⟨horadamZ_neg_reflection (K := ℚ) 2 5 3 (s := 4) (by norm_num) (-2),
    horadam01Z_binet (K := ℚ) (r := 3) (s := 4) (Δ := 5)
      (by norm_num) (by norm_num) (by norm_num) 3,
    trace_qMatrix_zpow one_ne_zero Complex.I_sq 3,
    cassini_simson_chebS ℤ 4 3, ?_⟩
  simpa using horadam01Z_eq_chebS (r := (3 : ℂ)) (s := 1) Complex.I_sq Complex.I_ne_zero (-2)

end Witnesses

end Papers.arxiv_2304_12937
