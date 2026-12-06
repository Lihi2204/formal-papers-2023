module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilizimbeye Edjeou, Bernadette Faye, "Pell
   and Pell-Lucas numbers as difference of two repdigits", arXiv:2310.08422,
   https://arxiv.org/abs/2310.08422v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_08422/README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import PaperLib.NumberTheory.Zsqrtd.PellUnitHeight
public import Papers.arxiv_2310_08422.RepdigitDiff

import PaperLib.NumberTheory.EulerBrick.PythagoreanProduct
import PaperLib.NumberTheory.FibonacciPolynomial.ChebyshevRoots
import TauCeti.NumberTheory.Height.NumberField

/-!
# Definitions, Binet Formulas, Size Bounds, and Heights for `arXiv:2310.08422`

This module formalizes Section 1 and the Section 2 height setup of
Bilizimbéyé Edjeou and Bernadette Faye, *"Pell and Pell-Lucas Numbers as difference of two
repdigits"* (`arXiv:2310.08422v1`): Pell and Pell-Lucas sequence properties over `Nat.pell` and
`Nat.pellLucas`, characteristic roots `1 ± √2`, Binet formulas, size bounds, base-`10`
repdigit-difference predicates and exponent bounds, and the quadratic field `ℚ(1 + √2)` with its
Weil heights.

## Main declarations

* `Papers.arxiv_2310_08422.pell_intCast_eq_lucasU`,
  `Papers.arxiv_2310_08422.pell_intCast_eq_pellY`,
  `Papers.arxiv_2310_08422.pell_strictMono`,
  `Papers.arxiv_2310_08422.pellLucas_intCast_eq_lucasV`,
  `Papers.arxiv_2310_08422.pellLucas_intCast_eq_two_mul_pellX`,
  `Papers.arxiv_2310_08422.pellLucas_strictMonoOn`,
  `Papers.arxiv_2310_08422.pellLucas_mod_four`,
  `Papers.arxiv_2310_08422.pellLucas_ne_five`:
  Pell and Pell-Lucas bridges, monotonicity, and `Q_n % 4 = 2`.
* `Papers.arxiv_2310_08422.pellAlpha`, `Papers.arxiv_2310_08422.pellBeta`,
  `Papers.arxiv_2310_08422.pellAlpha_eq_fundUnit`,
  `Papers.arxiv_2310_08422.pell_eq_binet`, `Papers.arxiv_2310_08422.pellLucas_eq_binet`,
  `Papers.arxiv_2310_08422.pell_size_bounds`,
  `Papers.arxiv_2310_08422.pellLucas_size_bounds`:
  roots, Binet formulas, and exponential size bounds.
* `Papers.arxiv_2310_08422.IsPellRepdigitDiff`,
  `Papers.arxiv_2310_08422.IsPellLucasRepdigitDiff`,
  `Papers.arxiv_2310_08422.isPellRepdigitDiff_m_le_n`,
  `Papers.arxiv_2310_08422.isPellLucasRepdigitDiff_m_le_n`,
  `Papers.arxiv_2310_08422.two_mul_lt_add_three_of_pell_eq_diff`,
  `Papers.arxiv_2310_08422.two_mul_lt_add_five_of_pellLucas_eq_diff`:
  repdigit-difference Diophantine predicates, witness ordering, recognizer and `Nat.IsRepdigit`
  bridges, and large-`k` exponent bounds.
* `Papers.arxiv_2310_08422.pellField`, `Papers.arxiv_2310_08422.finrank_pellField`,
  `Papers.arxiv_2310_08422.absLogHeight₁_sqrt_two`,
  `Papers.arxiv_2310_08422.absLogHeight₁_pellAlpha`: `ℚ(1 + √2)` and logarithmic height API.

## Source correspondence

* `main.tex` (Section 1): `Nat.pell`, `Nat.pellLucas`,
  `Papers.arxiv_2310_08422.pellAlpha`, `Papers.arxiv_2310_08422.pellBeta`,
  `Papers.arxiv_2310_08422.pell_eq_binet`, `Papers.arxiv_2310_08422.pellLucas_eq_binet`;
  `\label{eq:sizePn}` (`Papers.arxiv_2310_08422.pell_size_bounds`);
  `\label{eq:siezQn}` (`Papers.arxiv_2310_08422.pellLucas_size_bounds`);
  `\label{Main1a}` (`Papers.arxiv_2310_08422.IsPellRepdigitDiff`,
  `Papers.arxiv_2310_08422.isPellRepdigitDiff_m_le_n`,
  `Papers.arxiv_2310_08422.two_mul_lt_add_three_of_pell_eq_diff`);
  `\label{Main1b}` (`Papers.arxiv_2310_08422.IsPellLucasRepdigitDiff`,
  `Papers.arxiv_2310_08422.isPellLucasRepdigitDiff_m_le_n`,
  `Papers.arxiv_2310_08422.two_mul_lt_add_five_of_pellLucas_eq_diff`).
* `main.tex` (Section 2):
  `\label{eq:height}` (`NumberField.absLogHeight₁_add_le`, `NumberField.absLogHeight₁_sub_le`,
  `NumberField.absLogHeight₁_mul_le`, `NumberField.absLogHeight₁_inv`,
  `NumberField.absLogHeight₁_pow`, `Papers.arxiv_2310_08422.absLogHeight₁_sqrt_two`,
  `Papers.arxiv_2310_08422.absLogHeight₁_pellAlpha`).

## Formalization Notes

None (see `Papers.arxiv_2310_08422.ReductionLemmas` and `PellLucasProof` for `\label{weber}`
and `\label{Main1}`).
-/

public section

namespace Papers.arxiv_2310_08422

open IntermediateField

/-! ### Fundamental Solution at `d = 2` -/

/-- Minimal positive signed Pell coordinates `(fundX 2, fundY 2) = (1, 1)` at `d = 2`. -/
theorem fundX_two_and_fundY_two : Pell.fundX 2 = 1 ∧ Pell.fundY 2 = 1 :=
  Pell.fundX_and_fundY_eq_of_isSignedPellSolution_one (by decide)
    (Pell.isSignedPellSolution_iff.mpr (Or.inr (by norm_num))) le_rfl

/-- At `d = 2`, the minimal positive signed Pell `x`-coordinate equals `1`. -/
theorem fundX_two : Pell.fundX 2 = 1 := fundX_two_and_fundY_two.1

/-- At `d = 2`, the minimal positive signed Pell `y`-coordinate equals `1`. -/
theorem fundY_two : Pell.fundY 2 = 1 := fundX_two_and_fundY_two.2

/-- At `d = 2`, the fundamental signed Pell norm sign equals `-1` (`1^2 - 2 · 1^2 = -1`). -/
theorem fundSign_two : Pell.fundSign 2 = -1 := by
  rw [Pell.fundSign_def, fundX_two, fundY_two]
  norm_num

/-! ### Bridges and Monotonicity for `Nat.pell` and `Nat.pellLucas` -/

/-- The Pell sequence `Nat.pell` is strictly increasing across all natural numbers `n ≥ 0`. -/
theorem pell_strictMono : StrictMono Nat.pell :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rcases n with _ | k
    · decide
    · rw [Nat.pell_add_two]
      have hpos := Nat.pell_pos (n := k + 1) (by omega)
      omega

/-- Strict monotonicity of `Nat.pell` restricted to `{n : ℕ | 1 ≤ n}`. -/
theorem pell_strictMonoOn : StrictMonoOn Nat.pell {n : ℕ | 1 ≤ n} :=
  fun _ _ _ _ hlt ↦ pell_strictMono hlt

/-- Cast to any commutative ring `R`, `Nat.pell n` equals `LinearRecurrence.lucasU 2 (-1) n`. -/
theorem pell_cast_eq_lucasU {R : Type*} [CommRing R] (n : ℕ) :
    (Nat.pell n : R) = LinearRecurrence.lucasU (2 : R) (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [Nat.pell_add_two, LinearRecurrence.lucasU_add_two]; push_cast; rw [ih0, ih1]; ring

/-- Integer cast identity `(Nat.pell n : ℤ) = LinearRecurrence.lucasU 2 (-1) n`. -/
theorem pell_intCast_eq_lucasU (n : ℕ) :
    (Nat.pell n : ℤ) = LinearRecurrence.lucasU (2 : ℤ) (-1) n :=
  pell_cast_eq_lucasU n

/-- Exact bridge `(Nat.pell n : ℤ) = Pell.pellY 2 n` between Pell numbers and the `y`-coordinates
of powers of `1 + √2` in `ℤ[√2]`. -/
theorem pell_intCast_eq_pellY (n : ℕ) : (Nat.pell n : ℤ) = Pell.pellY 2 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [fundY_two]
  | more k ih0 ih1 =>
    have hy1 := Pell.pellY_succ 2 k
    have hx1 := Pell.pellX_succ 2 k
    have hy2 : Pell.pellY 2 (k + 2) =
        Pell.pellX 2 (k + 1) * Pell.fundY 2 + Pell.pellY 2 (k + 1) * Pell.fundX 2 :=
      Pell.pellY_succ 2 (k + 1)
    rw [fundX_two, fundY_two] at hy1 hx1 hy2
    rw [Nat.pell_add_two]
    push_cast
    rw [ih0, ih1]
    omega

/-- Modulo-`4` invariant: every Pell-Lucas number satisfies `Nat.pellLucas n % 4 = 2`. -/
theorem pellLucas_mod_four (n : ℕ) : Nat.pellLucas n % 4 = 2 := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k ih0 ih1 => rw [Nat.pellLucas_add_two]; omega

/-- No Pell-Lucas number equals `5` (since `Q_n % 4 = 2` while `5 % 4 = 1`). -/
theorem pellLucas_ne_five (n : ℕ) : Nat.pellLucas n ≠ 5 := by
  have hmod := pellLucas_mod_four n; omega

/-- Cast to any commutative ring `R`, `Nat.pellLucas n` equals
`LinearRecurrence.lucasV 2 (-1) n`. -/
theorem pellLucas_cast_eq_lucasV {R : Type*} [CommRing R] (n : ℕ) :
    (Nat.pellLucas n : R) = LinearRecurrence.lucasV (2 : R) (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [Nat.pellLucas_add_two, LinearRecurrence.lucasV_add_two]; push_cast; rw [ih0, ih1]; ring

/-- Integer cast identity `(Nat.pellLucas n : ℤ) = LinearRecurrence.lucasV 2 (-1) n`. -/
theorem pellLucas_intCast_eq_lucasV (n : ℕ) :
    (Nat.pellLucas n : ℤ) = LinearRecurrence.lucasV (2 : ℤ) (-1) n :=
  pellLucas_cast_eq_lucasV n

/-- Exact bridge `(Nat.pellLucas n : ℤ) = 2 * Pell.pellX 2 n` between Pell-Lucas numbers and
twice the `x`-coordinates of powers of `1 + √2` in `ℤ[√2]`. -/
theorem pellLucas_intCast_eq_two_mul_pellX (n : ℕ) :
    (Nat.pellLucas n : ℤ) = 2 * Pell.pellX 2 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [fundX_two]
  | more k ih0 ih1 =>
    have hx1 := Pell.pellX_succ 2 k
    have hy1 := Pell.pellY_succ 2 k
    have hx2 : Pell.pellX 2 (k + 2) =
        Pell.pellX 2 (k + 1) * Pell.fundX 2 + 2 * Pell.pellY 2 (k + 1) * Pell.fundY 2 :=
      Pell.pellX_succ 2 (k + 1)
    rw [fundX_two, fundY_two] at hx1 hy1 hx2
    rw [Nat.pellLucas_add_two]
    push_cast
    rw [ih0, ih1]
    omega

/-- For `1 ≤ m < n`, `Nat.pellLucas m < Nat.pellLucas n` (`Nat.pellLucas` is strictly increasing
on `{n : ℕ | 1 ≤ n}`). -/
theorem pellLucas_strictMonoOn : StrictMonoOn Nat.pellLucas {n : ℕ | 1 ≤ n} := by
  intro m hm n _ hmn
  have hlt := Pell.pellX_lt_pellX_of_lt (by decide) Int.not_isSquare_two hm hmn
  have hmEq := pellLucas_intCast_eq_two_mul_pellX m
  have hnEq := pellLucas_intCast_eq_two_mul_pellX n
  omega

/-! ### Characteristic Roots, Binet Formulas, and Size Bounds -/

/-- Dominant characteristic root `α = 1 + √2` of `x^2 - 2 x - 1 = 0`. -/
@[expose] noncomputable def pellAlpha : ℝ := 1 + Real.sqrt 2

/-- Conjugate characteristic root `β = 1 - √2` of `x^2 - 2 x - 1 = 0`. -/
@[expose] noncomputable def pellBeta : ℝ := 1 - Real.sqrt 2

/-- Definitional formula for `Papers.arxiv_2310_08422.pellAlpha`. -/
theorem pellAlpha_def : pellAlpha = 1 + Real.sqrt 2 := rfl

/-- Definitional formula for `Papers.arxiv_2310_08422.pellBeta`. -/
theorem pellBeta_def : pellBeta = 1 - Real.sqrt 2 := rfl

/-- Trace identity `α + β = 2`. -/
theorem pellAlpha_add_pellBeta : pellAlpha + pellBeta = 2 := by
  rw [pellAlpha_def, pellBeta_def]; ring

/-- Norm identity `α * β = -1`. -/
theorem pellAlpha_mul_pellBeta : pellAlpha * pellBeta = -1 := by
  rw [pellAlpha_def, pellBeta_def]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Root-difference identity `α - β = 2 √2`. -/
theorem pellAlpha_sub_pellBeta : pellAlpha - pellBeta = 2 * Real.sqrt 2 := by
  rw [pellAlpha_def, pellBeta_def]; ring

/-- Characteristic quadratic identity `α^2 = 2 α + 1`. -/
theorem pellAlpha_sq : pellAlpha ^ 2 = 2 * pellAlpha + 1 := by
  rw [pellAlpha_def]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Characteristic quadratic identity `β^2 = 2 β + 1`. -/
theorem pellBeta_sq : pellBeta ^ 2 = 2 * pellBeta + 1 := by
  rw [pellBeta_def]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Strict lower bound `2 < α`. -/
theorem two_lt_pellAlpha : 2 < pellAlpha := by
  rw [pellAlpha_def]
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  linarith

/-- Strict lower bound `1 < α`. -/
theorem one_lt_pellAlpha : 1 < pellAlpha := by linarith [two_lt_pellAlpha]

/-- Strict positivity `0 < α`. -/
theorem pellAlpha_pos : 0 < pellAlpha := by linarith [two_lt_pellAlpha]

/-- Nonvanishing `α ≠ 0`. -/
theorem pellAlpha_ne_zero : pellAlpha ≠ 0 := pellAlpha_pos.ne'

/-- Upper bound `α < 5 / 2` (`√2 < 3 / 2`). -/
theorem pellAlpha_lt_five_halves : pellAlpha < 5 / 2 := by
  rw [pellAlpha_def]
  have hsq : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Upper bound `α^2 < 6` (`3 + 2 √2 < 6`, in particular `α^2 < 10`). -/
theorem pellAlpha_sq_lt_six : pellAlpha ^ 2 < 6 := by
  rw [pellAlpha_sq, pellAlpha_def]
  have hsq : (2 * Real.sqrt 2) ^ 2 < (3 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hlt : 2 * Real.sqrt 2 < 3 := by nlinarith [Real.sqrt_nonneg 2]
  linarith

/-- Reciprocal conjugate identity `β = -α⁻¹`. -/
theorem pellBeta_eq_neg_inv_pellAlpha : pellBeta = -pellAlpha⁻¹ := by
  have hmul := pellAlpha_mul_pellBeta; have hne := pellAlpha_ne_zero
  field_simp [hne]; linarith

/-- Absolute conjugate magnitude `|β| = α⁻¹`. -/
theorem abs_pellBeta_eq_inv_pellAlpha : |pellBeta| = pellAlpha⁻¹ := by
  rw [pellBeta_eq_neg_inv_pellAlpha, abs_neg, abs_of_pos (inv_pos.mpr pellAlpha_pos)]

/-- Exact identification `pellAlpha = Pell.fundUnit 2`. -/
theorem pellAlpha_eq_fundUnit : pellAlpha = Pell.fundUnit 2 := by
  rw [pellAlpha_def, Pell.fundUnit_def, fundX_two, fundY_two]; norm_num

/-- Exact identification `pellBeta = Pell.fundConj 2`. -/
theorem pellBeta_eq_fundConj : pellBeta = Pell.fundConj 2 := by
  rw [pellBeta_def, Pell.fundConj_def, fundX_two, fundY_two]; norm_num

/-- **Binet formula for Pell numbers**: `(P_n : ℝ) = (α^n - β^n) / (α - β)` for all `n ≥ 0`. -/
theorem pell_eq_binet (n : ℕ) :
    (Nat.pell n : ℝ) = (pellAlpha ^ n - pellBeta ^ n) / (pellAlpha - pellBeta) := by
  have hsub_ne : pellAlpha - pellBeta ≠ 0 := by
    rw [pellAlpha_sub_pellBeta]
    exact mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr two_pos)
  have hbinet := LinearRecurrence.sub_mul_lucasU_eq_sub_pow pellAlpha pellBeta n
  rw [pellAlpha_add_pellBeta, pellAlpha_mul_pellBeta, ← pell_cast_eq_lucasU n] at hbinet
  rw [eq_div_iff hsub_ne, mul_comm]
  exact hbinet

/-- **Binet formula for Pell-Lucas numbers**: `(Q_n : ℝ) = α^n + β^n` for all `n ≥ 0`. -/
theorem pellLucas_eq_binet (n : ℕ) :
    (Nat.pellLucas n : ℝ) = pellAlpha ^ n + pellBeta ^ n := by
  have hbinet := LinearRecurrence.lucasV_eq_add_pow pellAlpha pellBeta n
  rw [pellAlpha_add_pellBeta, pellAlpha_mul_pellBeta, ← pellLucas_cast_eq_lucasV n] at hbinet
  exact hbinet

private lemma pellAlpha_pow_add_two (k : ℕ) :
    pellAlpha ^ (k + 2) = 2 * pellAlpha ^ (k + 1) + pellAlpha ^ k := by
  calc pellAlpha ^ (k + 2) = pellAlpha ^ k * pellAlpha ^ 2 := by ring
    _ = pellAlpha ^ k * (2 * pellAlpha + 1) := by rw [pellAlpha_sq]
    _ = 2 * pellAlpha ^ (k + 1) + pellAlpha ^ k := by ring

private lemma pell_size_bounds_shift :
    ∀ m : ℕ, pellAlpha ^ m ≤ (Nat.pell (m + 2) : ℝ) ∧
      (Nat.pell (m + 2) : ℝ) ≤ pellAlpha ^ (m + 1) := by
  intro m
  induction m using Nat.twoStepInduction with
  | zero =>
    have h2 : Nat.pell 2 = 2 := Nat.pell_two
    simp only [pow_zero, zero_add, pow_one, h2, Nat.cast_ofNat]
    exact ⟨by norm_num, two_lt_pellAlpha.le⟩
  | one =>
    have h3 : Nat.pell 3 = 5 := Nat.pell_three
    rw [show 1 + 2 = 3 from rfl, h3, Nat.cast_ofNat, pow_one, pellAlpha_sq]
    exact ⟨by linarith [pellAlpha_lt_five_halves], by linarith [two_lt_pellAlpha]⟩
  | more k ih0 ih1 =>
    have hrec : (Nat.pell (k + 4) : ℝ) =
        2 * (Nat.pell (k + 3) : ℝ) + (Nat.pell (k + 2) : ℝ) := by
      exact_mod_cast Nat.pell_add_two (k + 2)
    refine ⟨?_, ?_⟩
    · rw [show k + 2 + 2 = k + 4 by omega, hrec, pellAlpha_pow_add_two k]
      linarith [ih0.1, ih1.1]
    · rw [show k + 2 + 2 = k + 4 by omega, show k + 2 + 1 = (k + 1) + 2 by omega, hrec,
        pellAlpha_pow_add_two (k + 1)]
      linarith [ih0.2, ih1.2]

/-- **Size bounds for Pell numbers**: for `n ≥ 2`,
`α^{n - 2} ≤ P_n ≤ α^{n - 1}`. -/
theorem pell_size_bounds {n : ℕ} (hn : 2 ≤ n) :
    pellAlpha ^ (n - 2) ≤ (Nat.pell n : ℝ) ∧ (Nat.pell n : ℝ) ≤ pellAlpha ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 + m - 2 = m by omega, show 2 + m - 1 = m + 1 by omega, add_comm 2 m]
  exact pell_size_bounds_shift m

private lemma pellLucas_size_bounds_shift :
    ∀ m : ℕ, pellAlpha ^ m ≤ (Nat.pellLucas (m + 1) : ℝ) ∧
      (Nat.pellLucas (m + 1) : ℝ) ≤ pellAlpha ^ (m + 2) := by
  intro m
  induction m using Nat.twoStepInduction with
  | zero =>
    simp only [pow_zero, zero_add, Nat.pellLucas_one, Nat.cast_ofNat, pellAlpha_sq]
    exact ⟨by norm_num, by linarith [two_lt_pellAlpha]⟩
  | one =>
    have h2 : Nat.pellLucas 2 = 6 := Nat.pellLucas_two
    have hcube : pellAlpha ^ 3 = 5 * pellAlpha + 2 := by
      linear_combination (pellAlpha + 2) * pellAlpha_sq
    rw [show 1 + 1 = 2 from rfl, show 1 + 2 = 3 from rfl, h2, Nat.cast_ofNat, pow_one, hcube]
    exact ⟨by linarith [pellAlpha_lt_five_halves], by linarith [two_lt_pellAlpha]⟩
  | more k ih0 ih1 =>
    have hrec : (Nat.pellLucas (k + 3) : ℝ) =
        2 * (Nat.pellLucas (k + 2) : ℝ) + (Nat.pellLucas (k + 1) : ℝ) := by
      exact_mod_cast Nat.pellLucas_add_two (k + 1)
    refine ⟨?_, ?_⟩
    · rw [show k + 2 + 1 = k + 3 by omega, hrec, pellAlpha_pow_add_two k]
      linarith [ih0.1, ih1.1]
    · rw [show k + 2 + 1 = k + 3 by omega, show k + 2 + 2 = (k + 2) + 2 by omega, hrec,
        pellAlpha_pow_add_two (k + 2)]
      linarith [ih0.2, ih1.2]

/-- **Size bounds for Pell-Lucas numbers**: for `n ≥ 1`,
`α^{n - 1} ≤ Q_n ≤ α^{n + 1}`. -/
theorem pellLucas_size_bounds {n : ℕ} (hn : 1 ≤ n) :
    pellAlpha ^ (n - 1) ≤ (Nat.pellLucas n : ℝ) ∧
      (Nat.pellLucas n : ℝ) ≤ pellAlpha ^ (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 1 + m - 1 = m by omega, show 1 + m + 1 = m + 2 by omega, add_comm 1 m]
  exact pellLucas_size_bounds_shift m

/-! ### Repdigit-Difference Diophantine Equations (`\label{Main1a}` & `\label{Main1b}`) -/

/-- Predicate asserting that `P_k` is expressible as a difference of two base-`10` repdigits
`a₁ * Nat.repunit 10 n - a₂ * Nat.repunit 10 m` (`= a₁ · (10^n - 1) / 9 - a₂ · (10^m - 1) / 9`)
with `1 ≤ a₁, a₂ ≤ 9`, `2 ≤ n`, and `1 ≤ m`. -/
@[expose] def IsPellRepdigitDiff (k : ℕ) : Prop :=
  ∃ (a₁ a₂ n m : ℕ), 1 ≤ a₁ ∧ a₁ ≤ 9 ∧ 1 ≤ a₂ ∧ a₂ ≤ 9 ∧ 2 ≤ n ∧ 1 ≤ m ∧
    (Nat.pell k : ℤ) = (a₁ * Nat.repunit 10 n : ℤ) - (a₂ * Nat.repunit 10 m : ℤ)

/-- Definitional formula for `Papers.arxiv_2310_08422.IsPellRepdigitDiff`. -/
theorem isPellRepdigitDiff_def (k : ℕ) :
    IsPellRepdigitDiff k =
      (∃ (a₁ a₂ n m : ℕ), 1 ≤ a₁ ∧ a₁ ≤ 9 ∧ 1 ≤ a₂ ∧ a₂ ≤ 9 ∧ 2 ≤ n ∧ 1 ≤ m ∧
        (Nat.pell k : ℤ) = (a₁ * Nat.repunit 10 n : ℤ) - (a₂ * Nat.repunit 10 m : ℤ)) := rfl

/-- Unfolding characterization of `Papers.arxiv_2310_08422.IsPellRepdigitDiff`. -/
@[simp, grind =]
theorem isPellRepdigitDiff_iff {k : ℕ} :
    IsPellRepdigitDiff k ↔
      ∃ (a₁ a₂ n m : ℕ), 1 ≤ a₁ ∧ a₁ ≤ 9 ∧ 1 ≤ a₂ ∧ a₂ ≤ 9 ∧ 2 ≤ n ∧ 1 ≤ m ∧
        (Nat.pell k : ℤ) = (a₁ * Nat.repunit 10 n : ℤ) - (a₂ * Nat.repunit 10 m : ℤ) := Iff.rfl

/-- Quotient characterization of `IsPellRepdigitDiff` directly in terms of `(10 ^ n - 1) / 9`. -/
theorem isPellRepdigitDiff_iff_div_nine {k : ℕ} :
    IsPellRepdigitDiff k ↔
      ∃ (a₁ a₂ n m : ℕ), 1 ≤ a₁ ∧ a₁ ≤ 9 ∧ 1 ≤ a₂ ∧ a₂ ≤ 9 ∧ 2 ≤ n ∧ 1 ≤ m ∧
        (Nat.pell k : ℤ) =
          (a₁ : ℤ) * (((10 ^ n - 1) / 9 : ℕ) : ℤ) - (a₂ : ℤ) * (((10 ^ m - 1) / 9 : ℕ) : ℤ) := by
  simp only [isPellRepdigitDiff_iff, repunit_ten_eq]

/-- Bridge between `IsPellRepdigitDiff` and `Nat.IsRepdigit 10`. -/
theorem isPellRepdigitDiff_iff_isRepdigit {k : ℕ} :
    IsPellRepdigitDiff k ↔
      ∃ r₁ r₂ : ℕ, Nat.IsRepdigit 10 r₁ ∧ 10 ≤ r₁ ∧ Nat.IsRepdigit 10 r₂ ∧
        (Nat.pell k : ℤ) = (r₁ : ℤ) - (r₂ : ℤ) := by
  constructor
  · rintro ⟨a₁, a₂, n, m, ha₁1, ha₁9, ha₂1, ha₂9, hn, hm, heq⟩
    refine ⟨a₁ * Nat.repunit 10 n, a₂ * Nat.repunit 10 m,
      isRepdigit_mul_repunit (by omega) ha₁1 (by omega), ?_,
      isRepdigit_mul_repunit hm ha₂1 (by omega), heq⟩
    have hrep : 10 ≤ Nat.repunit 10 n := by
      have h2 : Nat.repunit 10 2 ≤ Nat.repunit 10 n := by
        rcases eq_or_lt_of_le hn with rfl | hlt
        · exact le_rfl
        · exact (strictMono_repunit (by decide) hlt).le
      have h11 : Nat.repunit 10 2 = 11 := by decide
      omega
    exact le_trans hrep (Nat.le_mul_of_pos_left _ ha₁1)
  · rintro ⟨r₁, r₂, ⟨n, a₁, hn1, ha₁1, ha₁10, rfl⟩, hr₁, ⟨m, a₂, hm1, ha₂1, ha₂10, rfl⟩, heq⟩
    have hn2 : 2 ≤ n := by
      rcases eq_or_lt_of_le hn1 with rfl | hlt
      · have h1 : Nat.repunit 10 1 = 1 := by decide
        rw [h1] at hr₁; omega
      · omega
    exact ⟨a₁, a₂, n, m, ha₁1, by omega, ha₂1, by omega, hn2, hm1, heq⟩

private lemma repdigit_sub_pos_m_le_n {N a₁ a₂ n m : ℕ} (hN : 0 < N) (ha₁9 : a₁ ≤ 9)
    (ha₂1 : 1 ≤ a₂)
    (heq : (N : ℤ) = (a₁ * Nat.repunit 10 n : ℤ) - (a₂ * Nat.repunit 10 m : ℤ)) :
    m ≤ n ∧ (m = n → a₂ < a₁) := by
  have hlt : a₂ * Nat.repunit 10 m < a₁ * Nat.repunit 10 n := by omega
  have hmn : m ≤ n := by
    by_contra! hgt
    have h1 : a₁ * Nat.repunit 10 n < Nat.repunit 10 m :=
      mul_repunit_lt_repunit (by decide) hgt (by omega)
    have h2 : Nat.repunit 10 m ≤ a₂ * Nat.repunit 10 m :=
      Nat.le_mul_of_pos_left _ ha₂1
    omega
  refine ⟨hmn, fun h_eq ↦ ?_⟩
  subst h_eq
  rcases m with _ | m'
  · simp at hlt
  · exact (Nat.mul_lt_mul_right (Nat.repunit_pos 10 (by omega))).mp hlt

/-- For `1 ≤ k`, any base-`10` repdigit-difference representation of `P_k` satisfies `m ≤ n`, and
`m = n` forces `a₂ < a₁`. -/
theorem isPellRepdigitDiff_m_le_n {k a₁ a₂ n m : ℕ} (hk : 1 ≤ k) (ha₁9 : a₁ ≤ 9) (ha₂1 : 1 ≤ a₂)
    (heq : (Nat.pell k : ℤ) = (a₁ * Nat.repunit 10 n : ℤ) - (a₂ * Nat.repunit 10 m : ℤ)) :
    m ≤ n ∧ (m = n → a₂ < a₁) :=
  repdigit_sub_pos_m_le_n (Nat.pell_pos hk) ha₁9 ha₂1 heq

/-- Fast Boolean recognizer equivalence for `IsPellRepdigitDiff k` when `1 ≤ k`. -/
theorem isPellRepdigitDiff_iff_isRepdigitDiffMinLen {k : ℕ} (hk : 1 ≤ k) :
    IsPellRepdigitDiff k ↔ isRepdigitDiffMinLen 10 2 (Nat.pell k) = true := by
  rw [isRepdigitDiffMinLen_eq_true_iff_int (Nat.pell_pos hk), isPellRepdigitDiff_iff]
  refine ⟨fun ⟨a₁, a₂, n, m, ha₁1, ha₁9, ha₂1, ha₂9, hn, hm, heq⟩ ↦ ?_,
    fun ⟨n, hn, m, hm, _, a₁, ha₁1, ha₁10, a₂, ha₂1, ha₂10, heq⟩ ↦
      ⟨a₁, a₂, n, m, ha₁1, by omega, ha₂1, by omega, hn, hm, heq⟩⟩
  have hmn := (isPellRepdigitDiff_m_le_n hk ha₁9 ha₂1 heq).1
  exact ⟨n, hn, m, hm, hmn, a₁, ha₁1, by omega, a₂, ha₂1, by omega, heq⟩

/-- Concrete witness: `P_6 = 70 = 77 - 7` satisfies `IsPellRepdigitDiff 6`. -/
theorem isPellRepdigitDiff_six : IsPellRepdigitDiff 6 := by
  rw [isPellRepdigitDiff_iff_isRepdigitDiffMinLen (by decide)]
  decide

/-- Concrete non-witness: `P_1 = 1` does not satisfy `IsPellRepdigitDiff 1`. -/
theorem not_isPellRepdigitDiff_one : ¬ IsPellRepdigitDiff 1 := by
  rw [isPellRepdigitDiff_iff_isRepdigitDiffMinLen le_rfl]
  decide

/-- Predicate asserting that `Q_k` is expressible as a difference of two base-`10` repdigits
`a₁ * Nat.repunit 10 n - a₂ * Nat.repunit 10 m` (`= a₁ · (10^n - 1) / 9 - a₂ · (10^m - 1) / 9`)
with `1 ≤ a₁, a₂ ≤ 9`, `2 ≤ n`, and `1 ≤ m`. -/
@[expose] def IsPellLucasRepdigitDiff (k : ℕ) : Prop :=
  ∃ (a₁ a₂ n m : ℕ), 1 ≤ a₁ ∧ a₁ ≤ 9 ∧ 1 ≤ a₂ ∧ a₂ ≤ 9 ∧ 2 ≤ n ∧ 1 ≤ m ∧
    (Nat.pellLucas k : ℤ) = (a₁ * Nat.repunit 10 n : ℤ) - (a₂ * Nat.repunit 10 m : ℤ)

/-- Definitional formula for `Papers.arxiv_2310_08422.IsPellLucasRepdigitDiff`. -/
theorem isPellLucasRepdigitDiff_def (k : ℕ) :
    IsPellLucasRepdigitDiff k =
      (∃ (a₁ a₂ n m : ℕ), 1 ≤ a₁ ∧ a₁ ≤ 9 ∧ 1 ≤ a₂ ∧ a₂ ≤ 9 ∧ 2 ≤ n ∧ 1 ≤ m ∧
        (Nat.pellLucas k : ℤ) =
          (a₁ * Nat.repunit 10 n : ℤ) - (a₂ * Nat.repunit 10 m : ℤ)) := rfl

/-- Unfolding characterization of `Papers.arxiv_2310_08422.IsPellLucasRepdigitDiff`. -/
@[simp, grind =]
theorem isPellLucasRepdigitDiff_iff {k : ℕ} :
    IsPellLucasRepdigitDiff k ↔
      ∃ (a₁ a₂ n m : ℕ), 1 ≤ a₁ ∧ a₁ ≤ 9 ∧ 1 ≤ a₂ ∧ a₂ ≤ 9 ∧ 2 ≤ n ∧ 1 ≤ m ∧
        (Nat.pellLucas k : ℤ) =
          (a₁ * Nat.repunit 10 n : ℤ) - (a₂ * Nat.repunit 10 m : ℤ) := Iff.rfl

/-- Quotient characterization of `IsPellLucasRepdigitDiff` directly in terms of
`(10 ^ n - 1) / 9`. -/
theorem isPellLucasRepdigitDiff_iff_div_nine {k : ℕ} :
    IsPellLucasRepdigitDiff k ↔
      ∃ (a₁ a₂ n m : ℕ), 1 ≤ a₁ ∧ a₁ ≤ 9 ∧ 1 ≤ a₂ ∧ a₂ ≤ 9 ∧ 2 ≤ n ∧ 1 ≤ m ∧
        (Nat.pellLucas k : ℤ) =
          (a₁ : ℤ) * (((10 ^ n - 1) / 9 : ℕ) : ℤ) - (a₂ : ℤ) * (((10 ^ m - 1) / 9 : ℕ) : ℤ) := by
  simp only [isPellLucasRepdigitDiff_iff, repunit_ten_eq]

/-- Bridge between `IsPellLucasRepdigitDiff` and `Nat.IsRepdigit 10`. -/
theorem isPellLucasRepdigitDiff_iff_isRepdigit {k : ℕ} :
    IsPellLucasRepdigitDiff k ↔
      ∃ r₁ r₂ : ℕ, Nat.IsRepdigit 10 r₁ ∧ 10 ≤ r₁ ∧ Nat.IsRepdigit 10 r₂ ∧
        (Nat.pellLucas k : ℤ) = (r₁ : ℤ) - (r₂ : ℤ) := by
  constructor
  · rintro ⟨a₁, a₂, n, m, ha₁1, ha₁9, ha₂1, ha₂9, hn, hm, heq⟩
    refine ⟨a₁ * Nat.repunit 10 n, a₂ * Nat.repunit 10 m,
      isRepdigit_mul_repunit (by omega) ha₁1 (by omega), ?_,
      isRepdigit_mul_repunit hm ha₂1 (by omega), heq⟩
    have hrep : 10 ≤ Nat.repunit 10 n := by
      have h2 : Nat.repunit 10 2 ≤ Nat.repunit 10 n := by
        rcases eq_or_lt_of_le hn with rfl | hlt
        · exact le_rfl
        · exact (strictMono_repunit (by decide) hlt).le
      have h11 : Nat.repunit 10 2 = 11 := by decide
      omega
    exact le_trans hrep (Nat.le_mul_of_pos_left _ ha₁1)
  · rintro ⟨r₁, r₂, ⟨n, a₁, hn1, ha₁1, ha₁10, rfl⟩, hr₁, ⟨m, a₂, hm1, ha₂1, ha₂10, rfl⟩, heq⟩
    have hn2 : 2 ≤ n := by
      rcases eq_or_lt_of_le hn1 with rfl | hlt
      · have h1 : Nat.repunit 10 1 = 1 := by decide
        rw [h1] at hr₁; omega
      · omega
    exact ⟨a₁, a₂, n, m, ha₁1, by omega, ha₂1, by omega, hn2, hm1, heq⟩

/-- For every `k : ℕ`, any base-`10` repdigit-difference representation of `Q_k` satisfies `m ≤ n`,
and `m = n` forces `a₂ < a₁`. -/
theorem isPellLucasRepdigitDiff_m_le_n {k a₁ a₂ n m : ℕ} (ha₁9 : a₁ ≤ 9) (ha₂1 : 1 ≤ a₂)
    (heq : (Nat.pellLucas k : ℤ) = (a₁ * Nat.repunit 10 n : ℤ) - (a₂ * Nat.repunit 10 m : ℤ)) :
    m ≤ n ∧ (m = n → a₂ < a₁) :=
  repdigit_sub_pos_m_le_n (Nat.pellLucas_pos k) ha₁9 ha₂1 heq

/-- Fast Boolean recognizer equivalence for `IsPellLucasRepdigitDiff k` for all `k : ℕ`. -/
theorem isPellLucasRepdigitDiff_iff_isRepdigitDiffMinLen (k : ℕ) :
    IsPellLucasRepdigitDiff k ↔ isRepdigitDiffMinLen 10 2 (Nat.pellLucas k) = true := by
  rw [isRepdigitDiffMinLen_eq_true_iff_int (Nat.pellLucas_pos k), isPellLucasRepdigitDiff_iff]
  refine ⟨fun ⟨a₁, a₂, n, m, ha₁1, ha₁9, ha₂1, ha₂9, hn, hm, heq⟩ ↦ ?_,
    fun ⟨n, hn, m, hm, _, a₁, ha₁1, ha₁10, a₂, ha₂1, ha₂10, heq⟩ ↦
      ⟨a₁, a₂, n, m, ha₁1, by omega, ha₂1, by omega, hn, hm, heq⟩⟩
  have hmn := (isPellLucasRepdigitDiff_m_le_n ha₁9 ha₂1 heq).1
  exact ⟨n, hn, m, hm, hmn, a₁, ha₁1, by omega, a₂, ha₂1, by omega, heq⟩

/-- Concrete witness: `Q_7 = 478 = 555 - 77` satisfies `IsPellLucasRepdigitDiff 7`. -/
theorem isPellLucasRepdigitDiff_seven : IsPellLucasRepdigitDiff 7 := by
  rw [isPellLucasRepdigitDiff_iff_isRepdigitDiffMinLen]
  decide

/-- Concrete non-witness: `Q_6 = 198` does not satisfy `IsPellLucasRepdigitDiff 6`. -/
theorem not_isPellLucasRepdigitDiff_six : ¬ IsPellLucasRepdigitDiff 6 := by
  rw [isPellLucasRepdigitDiff_iff_isRepdigitDiffMinLen]
  decide

private lemma exp_cmp_of_repdigit_diff {N n m a₁ a₂ e : ℕ} (hN : 0 < N) (hm : 1 ≤ m)
    (hmn : m ≤ n) (ha₁1 : 1 ≤ a₁) (ha₂9 : a₂ ≤ 9)
    (heq : (N : ℤ) = (a₁ * Nat.repunit 10 n : ℤ) - (a₂ * Nat.repunit 10 m : ℤ))
    (hub : (N : ℝ) ≤ pellAlpha ^ e) (hn2 : 2 ≤ n) :
    ¬ (e + 4 ≤ 2 * n) := by
  intro hge
  have hlt_rep : a₂ * Nat.repunit 10 m < a₁ * Nat.repunit 10 n := by omega
  have hN_nat : N = a₁ * Nat.repunit 10 n - a₂ * Nat.repunit 10 m := by omega
  have hpow_nat : 10 ^ (n - 1) ≤ 9 * N := by
    rw [hN_nat]
    exact pow_pred_le_mul_sub_one_repunit_sub (by decide) hm hmn ha₁1 (by omega) hlt_rep
  have hpow_real : (10 : ℝ) ^ (n - 1) ≤ 9 * (N : ℝ) := by exact_mod_cast hpow_nat
  have he_le : e ≤ 2 * (n - 2) := by omega
  have hα_pow : pellAlpha ^ e ≤ (10 : ℝ) ^ (n - 2) := by
    calc pellAlpha ^ e
        ≤ pellAlpha ^ (2 * (n - 2)) := pow_le_pow_right₀ one_lt_pellAlpha.le he_le
      _ = (pellAlpha ^ 2) ^ (n - 2) := by rw [pow_mul]
      _ ≤ (10 : ℝ) ^ (n - 2) :=
        pow_le_pow_left₀ (sq_nonneg _) (by linarith [pellAlpha_sq_lt_six]) (n - 2)
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ (n - 2) := by positivity
  have h10_step : (10 : ℝ) ^ (n - 1) = 10 * (10 : ℝ) ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  linarith

/-- **Exponent bound for Pell repdigit differences**: if `k ≥ 66` (in particular for `k ≥ 150`),
`1 ≤ m ≤ n`, `1 ≤ a₁`, `a₂ ≤ 9`, and `P_k = a₁ * R_n - a₂ * R_m`, then
`2 * n < k + 3` and `n < k`. -/
theorem two_mul_lt_add_three_of_pell_eq_diff {k a₁ a₂ n m : ℕ} (hk : 66 ≤ k) (hm : 1 ≤ m)
    (hmn : m ≤ n) (ha₁1 : 1 ≤ a₁) (ha₂9 : a₂ ≤ 9)
    (heq : (Nat.pell k : ℤ) = (a₁ * Nat.repunit 10 n : ℤ) - (a₂ * Nat.repunit 10 m : ℤ)) :
    2 * n < k + 3 ∧ n < k := by
  have h2n : 2 * n < k + 3 := by
    rcases lt_or_ge n 2 with hn1 | hn2
    · omega
    · by_contra! hge
      exact exp_cmp_of_repdigit_diff (Nat.pell_pos (by omega)) hm hmn ha₁1 ha₂9 heq
        (pell_size_bounds (by omega)).2 hn2 (by omega)
  exact ⟨h2n, by omega⟩

/-- **Exponent bound for Pell-Lucas repdigit differences**: if `k ≥ 66` (in particular for
`k ≥ 150`), `1 ≤ m ≤ n`, `1 ≤ a₁`, `a₂ ≤ 9`, and `Q_k = a₁ * R_n - a₂ * R_m`,
then `2 * n < k + 5` and `n < k`. -/
theorem two_mul_lt_add_five_of_pellLucas_eq_diff {k a₁ a₂ n m : ℕ} (hk : 66 ≤ k) (hm : 1 ≤ m)
    (hmn : m ≤ n) (ha₁1 : 1 ≤ a₁) (ha₂9 : a₂ ≤ 9)
    (heq : (Nat.pellLucas k : ℤ) = (a₁ * Nat.repunit 10 n : ℤ) - (a₂ * Nat.repunit 10 m : ℤ)) :
    2 * n < k + 5 ∧ n < k := by
  have h2n : 2 * n < k + 5 := by
    rcases lt_or_ge n 2 with hn1 | hn2
    · omega
    · by_contra! hge
      exact exp_cmp_of_repdigit_diff (Nat.pellLucas_pos k) hm hmn ha₁1 ha₂9 heq
        (pellLucas_size_bounds (by omega)).2 hn2 (by omega)
  exact ⟨h2n, by omega⟩

/-! ### Quadratic Field `pellField = ℚ(1 + √2)` and Logarithmic Heights -/

/-- The real quadratic intermediate field `ℚ(1 + √2) = ℚ⟮Pell.fundUnit 2⟯ ⊆ ℝ`. -/
@[expose] noncomputable def pellField : IntermediateField ℚ ℝ := ℚ⟮Pell.fundUnit 2⟯

/-- Definitional formula for `Papers.arxiv_2310_08422.pellField`. -/
theorem pellField_def : pellField = ℚ⟮Pell.fundUnit 2⟯ := rfl

/-- `pellField` is finite-dimensional over `ℚ`. -/
scoped instance instFiniteDimensionalPellField : FiniteDimensional ℚ pellField :=
  IntermediateField.adjoin.finiteDimensional
    (Pell.isIntegral_int_fundUnit (d := 2) (by decide)).tower_top

/-- The degree `[pellField : ℚ]` equals `2`. -/
theorem finrank_pellField : Module.finrank ℚ pellField = 2 :=
  Pell.finrank_adjoin_fundUnit (by decide) Int.not_isSquare_two

/-- `pellAlpha = 1 + √2` belongs to `pellField`. -/
theorem pellAlpha_mem_pellField : pellAlpha ∈ pellField := by
  rw [pellAlpha_eq_fundUnit, pellField_def]
  exact IntermediateField.mem_adjoin_simple_self ℚ (Pell.fundUnit 2)

/-- `Real.sqrt 2` belongs to `pellField`. -/
theorem sqrt_two_mem_pellField : Real.sqrt 2 ∈ pellField := by
  rw [show Real.sqrt 2 = pellAlpha - 1 by rw [pellAlpha_def]; ring]
  exact pellField.sub_mem pellAlpha_mem_pellField pellField.one_mem

/-- `pellBeta = 1 - √2` belongs to `pellField`. -/
theorem pellBeta_mem_pellField : pellBeta ∈ pellField := by
  rw [pellBeta_def]; exact pellField.sub_mem pellField.one_mem sqrt_two_mem_pellField

/-- Every rational cast `(q : ℝ)` belongs to `pellField`. -/
theorem ratCast_mem_pellField (q : ℚ) : (q : ℝ) ∈ pellField := pellField.algebraMap_mem q

/-- Every natural cast `(n : ℝ)` belongs to `pellField`. -/
theorem natCast_mem_pellField (n : ℕ) : (n : ℝ) ∈ pellField := pellField.natCast_mem n

/-- Every integer cast `(z : ℝ)` belongs to `pellField`. -/
theorem intCast_mem_pellField (z : ℤ) : (z : ℝ) ∈ pellField := pellField.intCast_mem z

/-- Every element of `pellField` is algebraic over `ℚ`. -/
theorem isAlgebraic_of_mem_pellField {x : ℝ} (hx : x ∈ pellField) : IsAlgebraic ℚ x :=
  IsAlgebraic.algHom pellField.val (Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : pellField))

/-- Absolute logarithmic Weil height `h(√2) = (log 2) / 2`. -/
theorem absLogHeight₁_sqrt_two : NumberField.absLogHeight₁ (Real.sqrt 2) = Real.log 2 / 2 := by
  have h2 := NumberField.absLogHeight₁_pow (Real.sqrt 2) 2
  rw [Real.sq_sqrt zero_le_two, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    NumberField.absLogHeight₁_natCast] at h2
  norm_num at h2; linarith

/-- Absolute logarithmic Weil height `h(α) = (log α) / 2` for `α = 1 + √2`. -/
theorem absLogHeight₁_pellAlpha : NumberField.absLogHeight₁ pellAlpha = Real.log pellAlpha / 2 := by
  rw [pellAlpha_eq_fundUnit]
  exact Pell.absLogHeight₁_fundUnit (by decide) Int.not_isSquare_two

end Papers.arxiv_2310_08422
