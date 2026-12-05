module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-fu Chou, "Early-Stopped Technique for
   BCH Decoding Algorithm Under Tolerant Fault Probability", arXiv:2306.08533 (v1),
   https://arxiv.org/abs/2306.08533. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_08533/README.md.
-/

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite-Field Multiplicative Complexity Analysis of Early-Stopped BCH Decoding

This module formalizes the finite-field multiplicative complexity bounds and complexity
reduction ratios for early-stopped Berlekamp–Massey (BM) decoding of binary BCH codes from
Hong-fu Chou, *Early-Stopped Technique for BCH Decoding Algorithm Under Tolerant Fault
Probability* (`arXiv:2306.08533v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_08533.complexityESBM`, `Papers.arxiv_2306_08533.complexityHV`,
  `Papers.arxiv_2306_08533.complexityBM`, `Papers.arxiv_2306_08533.complexityES3`:
  finite-field multiplicative complexity upper bounds for the conventional early-stopped BM
  decoder ($t e + e^2 - 1$), the Hong–Vetterli decoder ($2 t e + \frac{1}{2}(e^2 - e)$), the
  conventional BM decoder ($2 e t - 1$), and the consecutive-zero early-stopped decoder
  ($2 e (e + \kappa) - 1$), together with `@[simp, grind =]` `_def` unfolding equations.
* `Papers.arxiv_2306_08533.complexityReductionRatio`: relative multiplicative complexity
  reduction ratio $1 - C_{\mathrm{new}} / C_{\mathrm{ref}}$.
* `Papers.arxiv_2306_08533.two_mul_complexityHV`: exact divisibility identity
  $2 C_{\mathrm{HV}}(t, e) = 4 t e + (e^2 - e)$.
* `Papers.arxiv_2306_08533.complexityES3_le_complexityESBM_iff`,
  `Papers.arxiv_2306_08533.complexityES3_lt_complexityESBM_iff`,
  `Papers.arxiv_2306_08533.complexityES3_le_complexityBM_iff`,
  `Papers.arxiv_2306_08533.complexityES3_lt_complexityBM_iff`,
  `Papers.arxiv_2306_08533.complexityES3_le_complexityHV_iff`,
  `Papers.arxiv_2306_08533.complexityES3_lt_complexityHV_iff`,
  `Papers.arxiv_2306_08533.complexityES3_ne_complexityHV`: exact error-count crossover
  thresholds comparing the consecutive-zero early-stopped decoder against `ESBM`, `BM`, and
  `HV`.
* `Papers.arxiv_2306_08533.complexityReductionRatio_ES3_ESBM_eq`,
  `Papers.arxiv_2306_08533.complexityReductionRatio_ES3_ESBM_rat`,
  `Papers.arxiv_2306_08533.complexityReductionRatio_ES3_ESBM_anti_err`: closed-form rational
  identities and anti-monotonicity in the error count $e$ for the complexity reduction ratio
  relative to `ESBM`.
* `Papers.arxiv_2306_08533.benchmark_t72_e2_k6`,
  `Papers.arxiv_2306_08533.benchmark_t72_e1_k6`,
  `Papers.arxiv_2306_08533.benchmark_t72_k6_crossovers`,
  `Papers.arxiv_2306_08533.benchmark_t72_k6_upper_bound`: exact verification of the
  $(t = 72, \kappa = 6)$ benchmarks ($78.91\% \approx 79\%$ at $e = 2$, $81.94\% > 80\%$ at
  $e = 1$, global upper bound $59/72$ for $e \ge 1$, crossover at $e = 60$ against `ESBM`,
  crossover at $e = 66$ against `BM`, and strict improvement over `HV` across $1 \le e \le 72$).

## Source correspondence

Formalizes Section 3, Table I, and Figure 1 (`COMPXESBM.eps`) of
`esbm010821.tex`:
* Table I: `complexityESBM`, `complexityHV`, `complexityBM`, `complexityES3`.
* Section 3 & Figure 1: `complexityReductionRatio`,
  `complexityES3_le_complexityESBM_iff`, `complexityES3_le_complexityBM_iff`,
  `complexityES3_le_complexityHV_iff`, `complexityReductionRatio_ES3_ESBM_eq`,
  `complexityReductionRatio_ES3_ESBM_anti_err`, `benchmark_t72_e2_k6`,
  `benchmark_t72_e1_k6`, `benchmark_t72_k6_crossovers`, and `benchmark_t72_k6_upper_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_08533

/-! ### 1. Finite-Field Multiplicative Complexity Bounds -/

/-- Upper bound on the finite-field multiplicative complexity of the conventional early-stopped
Berlekamp–Massey decoder for error-correction capability `t` and channel error count `e`. -/
def complexityESBM (t e : ℕ) : ℕ :=
  t * e + e ^ 2 - 1

/-- Definitional unfolding of `complexityESBM`. -/
@[simp, grind =]
theorem complexityESBM_def (t e : ℕ) :
    complexityESBM t e = t * e + e ^ 2 - 1 :=
  rfl

/-- Upper bound on the finite-field multiplicative complexity of the Hong–Vetterli
early-stopped decoder for error-correction capability `t` and channel error count `e`. -/
def complexityHV (t e : ℕ) : ℕ :=
  2 * t * e + (e ^ 2 - e) / 2

/-- Definitional unfolding of `complexityHV`. -/
@[simp, grind =]
theorem complexityHV_def (t e : ℕ) :
    complexityHV t e = 2 * t * e + (e ^ 2 - e) / 2 :=
  rfl

/-- Upper bound on the finite-field multiplicative complexity of the conventional
Berlekamp–Massey decoder for error-correction capability `t` and channel error count `e`. -/
def complexityBM (t e : ℕ) : ℕ :=
  2 * e * t - 1

/-- Definitional unfolding of `complexityBM`. -/
@[simp, grind =]
theorem complexityBM_def (t e : ℕ) :
    complexityBM t e = 2 * e * t - 1 :=
  rfl

/-- Upper bound on the finite-field multiplicative complexity of the consecutive-zero
early-stopped Berlekamp–Massey decoder for channel error count `e` and window length `κ`. -/
def complexityES3 (e κ : ℕ) : ℕ :=
  2 * e * (e + κ) - 1

/-- Definitional unfolding of `complexityES3`. -/
@[simp, grind =]
theorem complexityES3_def (e κ : ℕ) :
    complexityES3 e κ = 2 * e * (e + κ) - 1 :=
  rfl

/-- Relative multiplicative complexity reduction ratio `1 - cNew / cRef` achieved by a decoder
with complexity bound `cNew` relative to a reference decoder with complexity bound `cRef`. -/
noncomputable def complexityReductionRatio (cNew cRef : ℕ) : ℝ :=
  1 - (cNew : ℝ) / (cRef : ℝ)

/-- Definitional unfolding of `complexityReductionRatio`. -/
@[simp, grind =]
theorem complexityReductionRatio_def (cNew cRef : ℕ) :
    complexityReductionRatio cNew cRef = 1 - (cNew : ℝ) / (cRef : ℝ) :=
  rfl

/-! ### 2. Exact Divisibility and Crossover Thresholds -/

private lemma two_mul_sub_self_div_two (e : ℕ) :
    2 * ((e ^ 2 - e) / 2) = e ^ 2 - e := by
  rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : k ≤ 2 * k ^ 2 := by nlinarith
    have h : (k + k) ^ 2 - (k + k) = 2 * (2 * k ^ 2 - k) := by
      rw [Nat.sub_eq_iff_eq_add (by nlinarith)]
      calc
        (k + k) ^ 2 = 4 * k ^ 2 := by ring
        _ = 2 * (2 * k ^ 2 - k) + (k + k) := by omega
    rw [h, Nat.mul_div_right _ (by decide)]
  · have h : (2 * k + 1) ^ 2 - (2 * k + 1) = 2 * (2 * k ^ 2 + k) := by
      rw [Nat.sub_eq_iff_eq_add (by nlinarith)]
      ring
    rw [h, Nat.mul_div_right _ (by decide)]

/-- Exact integer division identity showing that `e ^ 2 - e` is even for every `e : ℕ`, so
`2 * complexityHV t e = 4 * t * e + (e ^ 2 - e)` without remainder. -/
theorem two_mul_complexityHV (t e : ℕ) :
    2 * complexityHV t e = 4 * t * e + (e ^ 2 - e) := by
  rw [complexityHV_def, mul_add, two_mul_sub_self_div_two]
  ring

private lemma sub_one_le_sub_one_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a - 1 ≤ b - 1 ↔ a ≤ b := by
  omega

private lemma sub_one_lt_sub_one_iff {a b : ℕ} (ha : 1 ≤ a) :
    a - 1 < b - 1 ↔ a < b := by
  omega

private lemma complexityHV_mul_two_add (t e : ℕ) (he : 1 ≤ e) :
    2 * complexityHV t e + e = 4 * t * e + e ^ 2 := by
  have he2 : e ≤ e ^ 2 := by nlinarith
  rw [two_mul_complexityHV]
  omega

private lemma mul_le_mul_left_iff_pos {e a b : ℕ} (he : 1 ≤ e) :
    e * a ≤ e * b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra! hab
    have hlt : e * b < e * a := by nlinarith
    omega
  · intro h
    nlinarith

private lemma mul_lt_mul_left_iff_pos {e a b : ℕ} (he : 1 ≤ e) :
    e * a < e * b ↔ a < b := by
  constructor
  · intro h
    by_contra! hab
    have hle : e * b ≤ e * a := by nlinarith
    omega
  · intro h
    nlinarith

/-- Crossover characterization comparing `complexityES3 e κ` with `complexityESBM t e`
(`≤`): for `1 ≤ e`, `complexityES3 e κ ≤ complexityESBM t e` holds if and only if
`e + 2 * κ ≤ t`. -/
theorem complexityES3_le_complexityESBM_iff {t e κ : ℕ} (he : 1 ≤ e) :
    complexityES3 e κ ≤ complexityESBM t e ↔ e + 2 * κ ≤ t := by
  have h1 : 1 ≤ 2 * e * (e + κ) := by nlinarith
  have h2 : 1 ≤ t * e + e ^ 2 := by nlinarith
  have hmul : 2 * e * (e + κ) ≤ t * e + e ^ 2 ↔
      e * (e + 2 * κ) ≤ e * t := by
    have ha : 2 * e * (e + κ) = e ^ 2 + e * (e + 2 * κ) := by ring
    have hb : t * e + e ^ 2 = e ^ 2 + e * t := by ring
    rw [ha, hb]
    omega
  rw [complexityES3_def, complexityESBM_def, sub_one_le_sub_one_iff h1 h2, hmul,
    mul_le_mul_left_iff_pos he]

/-- Strict crossover characterization comparing `complexityES3 e κ` with `complexityESBM t e`
(`<`): for `1 ≤ e`, `complexityES3 e κ < complexityESBM t e` holds if and only if
`e + 2 * κ < t`. -/
theorem complexityES3_lt_complexityESBM_iff {t e κ : ℕ} (he : 1 ≤ e) :
    complexityES3 e κ < complexityESBM t e ↔ e + 2 * κ < t := by
  have h1 : 1 ≤ 2 * e * (e + κ) := by nlinarith
  have hmul : 2 * e * (e + κ) < t * e + e ^ 2 ↔
      e * (e + 2 * κ) < e * t := by
    have ha : 2 * e * (e + κ) = e ^ 2 + e * (e + 2 * κ) := by ring
    have hb : t * e + e ^ 2 = e ^ 2 + e * t := by ring
    rw [ha, hb]
    omega
  rw [complexityES3_def, complexityESBM_def, sub_one_lt_sub_one_iff h1, hmul,
    mul_lt_mul_left_iff_pos he]

/-- Crossover characterization comparing `complexityES3 e κ` with `complexityBM t e` (`≤`):
for `1 ≤ e`, `complexityES3 e κ ≤ complexityBM t e` holds if and only if `e + κ ≤ t`. -/
theorem complexityES3_le_complexityBM_iff {t e κ : ℕ} (he : 1 ≤ e) :
    complexityES3 e κ ≤ complexityBM t e ↔ e + κ ≤ t := by
  rw [complexityES3_def, complexityBM_def]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have h2 : 2 ≤ 2 * e * (e + κ) := by nlinarith
    have hne1 : 2 * e * (e + κ) - 1 ≠ 0 := by omega
    have hne2 : ¬ (e + κ ≤ 0) := by omega
    simp [hne1, hne2]
  · have h1 : 1 ≤ 2 * e * (e + κ) := by nlinarith
    have h2 : 1 ≤ 2 * e * t := by nlinarith
    have hmul : 2 * e * (e + κ) ≤ 2 * e * t ↔ e * (e + κ) ≤ e * t := by
      have ha : 2 * e * (e + κ) = 2 * (e * (e + κ)) := by ring
      have hb : 2 * e * t = 2 * (e * t) := by ring
      rw [ha, hb]
      omega
    rw [sub_one_le_sub_one_iff h1 h2, hmul, mul_le_mul_left_iff_pos he]

/-- Strict crossover characterization comparing `complexityES3 e κ` with `complexityBM t e`
(`<`): for `1 ≤ e`, `complexityES3 e κ < complexityBM t e` holds if and only if
`e + κ < t`. -/
theorem complexityES3_lt_complexityBM_iff {t e κ : ℕ} (he : 1 ≤ e) :
    complexityES3 e κ < complexityBM t e ↔ e + κ < t := by
  have h1 : 1 ≤ 2 * e * (e + κ) := by nlinarith
  have hmul : 2 * e * (e + κ) < 2 * e * t ↔ e * (e + κ) < e * t := by
    have ha : 2 * e * (e + κ) = 2 * (e * (e + κ)) := by ring
    have hb : 2 * e * t = 2 * (e * t) := by ring
    rw [ha, hb]
    omega
  rw [complexityES3_def, complexityBM_def, sub_one_lt_sub_one_iff h1, hmul,
    mul_lt_mul_left_iff_pos he]

/-- Crossover characterization comparing `complexityES3 e κ` with `complexityHV t e` (`≤`):
for `1 ≤ e`, `complexityES3 e κ ≤ complexityHV t e` holds if and only if
`3 * e + 4 * κ + 1 ≤ 4 * t`. -/
theorem complexityES3_le_complexityHV_iff {t e κ : ℕ} (he : 1 ≤ e) :
    complexityES3 e κ ≤ complexityHV t e ↔ 3 * e + 4 * κ + 1 ≤ 4 * t := by
  have h1 : 1 ≤ 2 * e * (e + κ) := by nlinarith
  have hhv := complexityHV_mul_two_add t e he
  have hstep : complexityES3 e κ ≤ complexityHV t e ↔
      3 * e ^ 2 + 4 * e * κ + e ≤ 4 * t * e + 2 := by
    rw [complexityES3_def]
    have ha : 2 * (2 * e * (e + κ)) + e = 4 * e ^ 2 + 4 * e * κ + e := by ring
    omega
  rw [hstep]
  constructor
  · intro h
    by_cases he1 : e = 1
    · subst he1
      omega
    · by_cases he2 : e = 2
      · subst he2
        omega
      · have he3 : 3 ≤ e := by omega
        by_contra! hlt
        have hmul : 4 * t * e ≤ 3 * e ^ 2 + 4 * e * κ := by nlinarith
        omega
  · intro h
    have hmul : 3 * e ^ 2 + 4 * e * κ + e ≤ 4 * t * e := by nlinarith
    omega

/-- Strict crossover characterization comparing `complexityES3 e κ` with `complexityHV t e`
(`<`): for `1 ≤ e`, `complexityES3 e κ < complexityHV t e` holds if and only if
`3 * e + 4 * κ < 4 * t`. -/
theorem complexityES3_lt_complexityHV_iff {t e κ : ℕ} (he : 1 ≤ e) :
    complexityES3 e κ < complexityHV t e ↔ 3 * e + 4 * κ < 4 * t := by
  have h1 : 1 ≤ 2 * e * (e + κ) := by nlinarith
  have hhv := complexityHV_mul_two_add t e he
  have hstep : complexityES3 e κ < complexityHV t e ↔
      3 * e ^ 2 + 4 * e * κ + e < 4 * t * e + 2 := by
    rw [complexityES3_def]
    have ha : 2 * (2 * e * (e + κ)) + e = 4 * e ^ 2 + 4 * e * κ + e := by ring
    omega
  rw [hstep]
  constructor
  · intro h
    by_cases he1 : e = 1
    · subst he1
      omega
    · by_cases he2 : e = 2
      · subst he2
        omega
      · have he3 : 3 ≤ e := by omega
        by_contra! hlt
        have hmul : 4 * t * e ≤ 3 * e ^ 2 + 4 * e * κ := by nlinarith
        omega
  · intro h
    have hmul : 3 * e ^ 2 + 4 * e * κ + e ≤ 4 * t * e := by nlinarith
    omega

/-- Non-coincidence of `complexityES3` and `complexityHV`: for every `1 ≤ e`,
`complexityES3 e κ ≠ complexityHV t e`. -/
theorem complexityES3_ne_complexityHV {t e κ : ℕ} (he : 1 ≤ e) :
    complexityES3 e κ ≠ complexityHV t e := by
  intro heq
  have hle : complexityES3 e κ ≤ complexityHV t e := le_of_eq heq
  have hlt : complexityES3 e κ < complexityHV t e :=
    (complexityES3_lt_complexityHV_iff he).mpr
      ((complexityES3_le_complexityHV_iff he).mp hle)
  omega

/-! ### 3. Complexity Reduction Ratio and Monotonicity in Error Count -/

private lemma complexityES3_cast_real (e κ : ℕ) (he : 1 ≤ e) :
    (complexityES3 e κ : ℝ) = 2 * (e : ℝ) * (e + κ) - 1 := by
  have h1 : 1 ≤ 2 * e * (e + κ) := by nlinarith
  rw [complexityES3_def, Nat.cast_sub h1]
  push_cast
  ring

private lemma complexityESBM_cast_real (t e : ℕ) (he : 1 ≤ e) :
    (complexityESBM t e : ℝ) = (t : ℝ) * e + e ^ 2 - 1 := by
  have h1 : 1 ≤ t * e + e ^ 2 := by nlinarith
  rw [complexityESBM_def, Nat.cast_sub h1]
  push_cast
  ring

private lemma complexityESBM_pos_real (t e : ℕ) (he : 1 ≤ e) (ht : 1 ≤ t) :
    (0 : ℝ) < (t : ℝ) * e + e ^ 2 - 1 := by
  have h2 : 2 ≤ t * e + e ^ 2 := by nlinarith
  have h2R : (2 : ℝ) ≤ (t : ℝ) * e + e ^ 2 := by exact_mod_cast h2
  linarith

/-- Rational identity for the complexity reduction ratio of `complexityES3 e κ` relative to
`complexityESBM t e` in terms of `t * e`. -/
theorem complexityReductionRatio_ES3_ESBM_rat {t e κ : ℕ} (he : 1 ≤ e) (ht : 1 ≤ t) :
    complexityReductionRatio (complexityES3 e κ) (complexityESBM t e) =
      ((t : ℝ) * e - e ^ 2 - 2 * e * κ) / (t * e + e ^ 2 - 1) := by
  have hpos : (0 : ℝ) < (t : ℝ) * e + e ^ 2 - 1 := complexityESBM_pos_real t e he ht
  have hden : (t : ℝ) * e + e ^ 2 - 1 ≠ 0 := ne_of_gt hpos
  rw [complexityReductionRatio_def, complexityES3_cast_real e κ he,
    complexityESBM_cast_real t e he, one_sub_div hden]
  congr 1
  ring

/-- Closed-form identity for the complexity reduction ratio of `complexityES3 e κ` relative to
`complexityESBM t e` normalized by `e`. -/
theorem complexityReductionRatio_ES3_ESBM_eq {t e κ : ℕ} (he : 1 ≤ e) (ht : 1 ≤ t) :
    complexityReductionRatio (complexityES3 e κ) (complexityESBM t e) =
      ((t : ℝ) - e - 2 * κ) / (t + e - 1 / (e : ℝ)) := by
  have heR : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpos : (0 : ℝ) < (t : ℝ) * e + e ^ 2 - 1 := complexityESBM_pos_real t e he ht
  have hden : -1 + (e : ℝ) * t + e ^ 2 ≠ 0 := by linarith
  have hden' : (t : ℝ) * e + e ^ 2 - 1 ≠ 0 := by linarith
  rw [complexityReductionRatio_ES3_ESBM_rat he ht]
  field_simp [heR, hden, hden']

/-- Anti-monotonicity of the complexity reduction ratio in the channel error count `e`: whenever
`1 ≤ e₁ ≤ e₂`, `1 ≤ t`, and `2 * κ ≤ t`, the complexity reduction ratio relative to
`complexityESBM` at `e₂` is at most that at `e₁`. -/
theorem complexityReductionRatio_ES3_ESBM_anti_err {t e₁ e₂ κ : ℕ}
    (he₁ : 1 ≤ e₁) (he₁₂ : e₁ ≤ e₂) (ht : 1 ≤ t) (htk : 2 * κ ≤ t) :
    complexityReductionRatio (complexityES3 e₂ κ) (complexityESBM t e₂) ≤
      complexityReductionRatio (complexityES3 e₁ κ) (complexityESBM t e₁) := by
  have he₂ : 1 ≤ e₂ := le_trans he₁ he₁₂
  rw [complexityReductionRatio_def, complexityReductionRatio_def,
    complexityES3_cast_real e₂ κ he₂, complexityESBM_cast_real t e₂ he₂,
    complexityES3_cast_real e₁ κ he₁, complexityESBM_cast_real t e₁ he₁]
  have hD₁ : (0 : ℝ) < (t : ℝ) * e₁ + e₁ ^ 2 - 1 := complexityESBM_pos_real t e₁ he₁ ht
  have hD₂ : (0 : ℝ) < (t : ℝ) * e₂ + e₂ ^ 2 - 1 := complexityESBM_pos_real t e₂ he₂ ht
  suffices hdiv : (2 * (e₁ : ℝ) * (e₁ + κ) - 1) / ((t : ℝ) * e₁ + e₁ ^ 2 - 1) ≤
      (2 * (e₂ : ℝ) * (e₂ + κ) - 1) / ((t : ℝ) * e₂ + e₂ ^ 2 - 1) by
    linarith
  rw [div_le_div_iff₀ hD₁ hD₂]
  have hnat_sum : e₁ + e₂ ≤ 2 * e₁ * e₂ := by nlinarith
  have hnat_bracket : 2 * κ * (e₁ * e₂ + 1) + (e₁ + e₂) ≤ t * (2 * e₁ * e₂ + 1) := by
    rcases Nat.eq_zero_or_pos κ with rfl | hκ
    · nlinarith
    · nlinarith
  have hR_bracket : 2 * (κ : ℝ) * (e₁ * e₂ + 1) + (e₁ + e₂) ≤
      (t : ℝ) * (2 * e₁ * e₂ + 1) := by
    exact_mod_cast hnat_bracket
  have he₁₂R : (0 : ℝ) ≤ (e₂ : ℝ) - e₁ := by
    have hle : (e₁ : ℝ) ≤ e₂ := by exact_mod_cast he₁₂
    linarith
  have hdiff :
      (2 * (e₂ : ℝ) * (e₂ + κ) - 1) * ((t : ℝ) * e₁ + e₁ ^ 2 - 1) -
        (2 * (e₁ : ℝ) * (e₁ + κ) - 1) * ((t : ℝ) * e₂ + e₂ ^ 2 - 1) =
      ((e₂ : ℝ) - e₁) *
        ((t : ℝ) * (2 * e₁ * e₂ + 1) - 2 * κ * (e₁ * e₂ + 1) - (e₁ + e₂)) := by
    ring
  have hnonneg :
      0 ≤ (2 * (e₂ : ℝ) * (e₂ + κ) - 1) * ((t : ℝ) * e₁ + e₁ ^ 2 - 1) -
        (2 * (e₁ : ℝ) * (e₁ + κ) - 1) * ((t : ℝ) * e₂ + e₂ ^ 2 - 1) := by
    rw [hdiff]
    exact mul_nonneg he₁₂R (by linarith)
  linarith

/-! ### 4. Concrete Benchmarks for `(t = 72, κ = 6)` -/

/-- Benchmark at `t = 72`, `e = 2`, and `κ = 6`: `complexityES3 2 6 = 31`,
`complexityESBM 72 2 = 147`, and the complexity reduction ratio is `116 / 147 > 78 / 100`
(approximately `78.91%`, reported as `79%`). -/
theorem benchmark_t72_e2_k6 :
    complexityES3 2 6 = 31 ∧
    complexityESBM 72 2 = 147 ∧
    complexityReductionRatio (complexityES3 2 6) (complexityESBM 72 2) = 116 / 147 ∧
    (78 : ℝ) / 100 < complexityReductionRatio (complexityES3 2 6) (complexityESBM 72 2) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · simp only [complexityES3_def, complexityESBM_def, complexityReductionRatio_def]
    norm_num
  · simp only [complexityES3_def, complexityESBM_def, complexityReductionRatio_def]
    norm_num

/-- Benchmark at `t = 72`, `e = 1`, and `κ = 6`: `complexityES3 1 6 = 13`,
`complexityESBM 72 1 = 72`, and the complexity reduction ratio is `59 / 72 > 80 / 100`
(approximately `81.94%`, exceeding `80%`). -/
theorem benchmark_t72_e1_k6 :
    complexityES3 1 6 = 13 ∧
    complexityESBM 72 1 = 72 ∧
    complexityReductionRatio (complexityES3 1 6) (complexityESBM 72 1) = 59 / 72 ∧
    (80 : ℝ) / 100 < complexityReductionRatio (complexityES3 1 6) (complexityESBM 72 1) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · simp only [complexityES3_def, complexityESBM_def, complexityReductionRatio_def]
    norm_num
  · simp only [complexityES3_def, complexityESBM_def, complexityReductionRatio_def]
    norm_num

/-- Crossover and dominance summary at `t = 72` and `κ = 6`: `complexityES3` meets
`complexityESBM` at `e = 60`, meets `complexityBM` at `e = 66`, and remains strictly below
`complexityHV` for every error count `1 ≤ e ≤ 72`. -/
theorem benchmark_t72_k6_crossovers :
    complexityES3 60 6 = complexityESBM 72 60 ∧
    complexityES3 66 6 = complexityBM 72 66 ∧
    ∀ e : ℕ, 1 ≤ e → e ≤ 72 → complexityES3 e 6 < complexityHV 72 e := by
  refine ⟨by decide, by decide, ?_⟩
  intro e he he72
  rw [complexityES3_lt_complexityHV_iff he]
  omega

/-- Global complexity-reduction envelope at `t = 72` and `κ = 6`: for every `e ≥ 1`,
`complexityReductionRatio (complexityES3 e 6) (complexityESBM 72 e) ≤ 59 / 72`, and for
`e ≥ 60` the ratio is nonpositive. -/
theorem benchmark_t72_k6_upper_bound {e : ℕ} (he : 1 ≤ e) :
    complexityReductionRatio (complexityES3 e 6) (complexityESBM 72 e) ≤ 59 / 72 ∧
      (60 ≤ e → complexityReductionRatio (complexityES3 e 6) (complexityESBM 72 e) ≤ 0) := by
  refine ⟨?_, fun he60 ↦ ?_⟩
  · calc
      complexityReductionRatio (complexityES3 e 6) (complexityESBM 72 e)
          ≤ complexityReductionRatio (complexityES3 1 6) (complexityESBM 72 1) :=
            complexityReductionRatio_ES3_ESBM_anti_err (by decide) he (by decide) (by decide)
      _ = 59 / 72 := benchmark_t72_e1_k6.2.2.1
  · rw [complexityReductionRatio_ES3_ESBM_rat he (by decide)]
    have hden : (0 : ℝ) < (72 : ℝ) * (e : ℝ) + (e : ℝ) ^ 2 - 1 := by
      have h2 : (2 : ℕ) ≤ 72 * e + e ^ 2 := by nlinarith
      have h2R : (2 : ℝ) ≤ (72 : ℝ) * (e : ℝ) + (e : ℝ) ^ 2 := by exact_mod_cast h2
      linarith
    have hnum_nat : 72 * e ≤ e ^ 2 + 12 * e := by nlinarith
    have hnum : (72 : ℝ) * (e : ℝ) - (e : ℝ) ^ 2 - 2 * (e : ℝ) * 6 ≤ 0 := by
      have hR : (72 : ℝ) * (e : ℝ) ≤ (e : ℝ) ^ 2 + 12 * (e : ℝ) := by exact_mod_cast hnum_nat
      linarith
    exact div_nonpos_of_nonpos_of_nonneg hnum hden.le

end Papers.arxiv_2306_08533

end
