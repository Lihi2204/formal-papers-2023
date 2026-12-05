module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey B. Campbell, "Visible Point Vector
   Partition Identities for Hyperpyramid Lattices", arXiv:2309.16094,
   https://arxiv.org/abs/2309.16094. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16094.ConeVPV
public import Papers.arxiv_2309_16094.HessenbergExp
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.RingTheory.PowerSeries.Binomial

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Sequences `α(k)`, `β(k)` and Repaired Section 1 Fractional Binomial Products

This module formalizes the Section 3 integer sequences `α(k)` (`\eqref{21.05}`) and `β(k)`
(`\eqref{21.06}`), together with the formal multivariate power-series binomial products from
Section 1 (`\eqref{21.21i}`–`\eqref{21.23i}`), from Geoffrey B. Campbell's *Visible Point
Vector Partition Identities for Hyperpyramid Lattices* (`arXiv:2309.16094`) in Lean with standard
Lean axioms.

## Main declarations

- **Section 3 `α(k)` (`exp(z / (z - 1)) = ∑ α(k) z^k / k!`)**:
  - `Papers.arxiv_2309_16094.alphaSeq`,
    `Papers.arxiv_2309_16094.alphaSeq_eq_det_campbellExpMatrix`,
    `Papers.arxiv_2309_16094.cexp_z_div_z_sub_one_eq_tsum_alphaSeq`:
    recurrence definition, Campbell Hessenberg-determinant correspondence, and `\eqref{21.05}`.
  - `Papers.arxiv_2309_16094.alphaSeq_table_le_30`,
    `Papers.arxiv_2309_16094.alphaSeq_mod_ten`,
    `Papers.arxiv_2309_16094.alphaSeq_coprime_factorial_le_23`,
    `Papers.arxiv_2309_16094.alphaSeq_24_dvd_19`: all 31 table entries `0 ≤ k ≤ 30`, the
    all-`k` congruence `α(k) ≡ 1 or 9 (mod 10)`, coprimality `gcd(α(k), k!) = 1` for `k ≤ 23`,
    and the counterexample `19 ∣ α(24)` refuting coprimality up to `k = 34`.
- **Section 3 `β(k)` (`exp(z / (1 - z^2)) = ∑ β(k) z^k / k!`)**:
  - `Papers.arxiv_2309_16094.betaSeq`,
    `Papers.arxiv_2309_16094.betaSeq_eq_det_campbellExpMatrix`,
    `Papers.arxiv_2309_16094.cexp_z_div_one_sub_sq_eq_tsum_betaSeq`,
    `Papers.arxiv_2309_16094.betaSeq_table_le_11`: recurrence, determinant correspondence,
    repaired `\eqref{21.06}`, and `β(0)..β(11)` (correcting `β(9) = 1013545 ≠ 202709`).
- **Section 1 repaired binomial products (`\eqref{21.21i}`–`\eqref{21.23i}`)**:
  - `Papers.arxiv_2309_16094.hyperpyramidPolyKernel`,
    `Papers.arxiv_2309_16094.repairedBinomialFactor`,
    `Papers.arxiv_2309_16094.printedBinomialFactor`,
    `Papers.arxiv_2309_16094.hasProd_repairedBinomial_eq_campbellExpSeries`,
    `Papers.arxiv_2309_16094.hasProd_repaired21_21i`,
    `Papers.arxiv_2309_16094.hasProd_repaired21_22i`,
    `Papers.arxiv_2309_16094.hasProd_repaired21_23i`,
    `Papers.arxiv_2309_16094.printed21_21i_discrepancy`,
    `Papers.arxiv_2309_16094.printed21_22i_discrepancy`,
    `Papers.arxiv_2309_16094.printed21_23i_discrepancy`: exact algebraic `HasProd`
    identification of the repaired `(1 - m)^{-1/d}` expansions with the `campbellExpSeries` of
    `\eqref{21.17i}`–`\eqref{21.19i}`, strict pyramid support `a_i < a_last`, and witnesses
    showing why the printed `(1 + m)^{1/d}` series and omitted constant term `1` disagree.

## Source correspondence

- Section 1 (`\eqref{21.21i}`–`\eqref{21.23i}`): `hasProd_repaired21_21i`–`hasProd_repaired21_23i`
  and `printed21_21i_discrepancy`–`printed21_23i_discrepancy`.
- Section 3 (`\eqref{21.05}`–`\eqref{21.06}`): `alphaSeq` and `betaSeq` sections.

## Formalization Notes

- Section 1 (`\eqref{21.21i}`–`\eqref{21.23i}`): the binomial expansions print `(1 + m)^{1/d}`
  (positive sign inside `1 + m` and positive exponent `+1/d`) instead of `(1 - m)^{-1/d}`
  (all terms positive, matching `\eqref{21.17i}`–`\eqref{21.19i}`), causing the `y^0 z^2`
  (resp. `z^2`) coefficient to be `0` rather than `1`, and omit the constant term `1`.
- Section 3 (`\eqref{21.05}`): `gcd(α(k), k!) = 1` fails at `k = 24`, where `19 ∣ α(24)` and
  `gcd(|α(24)|, 24!) = 19`.
- Section 3 (`\eqref{21.06}`): prints `202709 z^9 / 9!` instead of `1013545 z^9 / 9!`
  (`1013545 = 5 * 202709`).
-/

public section

namespace Papers.arxiv_2309_16094

open Finset
open scoped BigOperators Nat PowerSeries Topology

/-! ### Section 3 Sequence `α(k)` (`\eqref{21.05}`) -/

section AlphaSequence

/-- Auxiliary state-pair recurrence step used to compute `alphaSeq`. -/
@[expose] def alphaStep : ℕ → ℤ × ℤ
  | 0 => (1, -1)
  | 1 => (-1, -1)
  | n + 2 =>
    let p := alphaStep (n + 1)
    (p.2, (2 * (n : ℤ) + 3) * p.2 - ((n : ℤ) + 2) * ((n : ℤ) + 1) * p.1)

/-- Integer sequence `α(k)` appearing in `\eqref{21.05}` (`exp(z / (z - 1)) = ∑ α(k) z^k / k!`).
-/
@[expose] def alphaSeq (n : ℕ) : ℤ :=
  (alphaStep n).1

private lemma alphaStep_snd (n : ℕ) : (alphaStep n).2 = alphaSeq (n + 1) := by
  cases n <;> rfl

/-- Definitional equation for `alphaSeq`. -/
theorem alphaSeq_def :
    alphaSeq 0 = 1 ∧ alphaSeq 1 = -1 ∧ alphaSeq 2 = -1 ∧
      ∀ n : ℕ, alphaSeq (n + 3) = (2 * (n : ℤ) + 3) * alphaSeq (n + 2) -
        ((n : ℤ) + 2) * ((n : ℤ) + 1) * alphaSeq (n + 1) := by
  refine ⟨rfl, rfl, rfl, fun n ↦ ?_⟩
  change (alphaStep (n + 3)).1 = _
  change (alphaStep (n + 2)).2 = _
  dsimp [alphaStep]
  rw [alphaStep_snd (n + 1)]
  rfl

@[simp] theorem alphaSeq_zero : alphaSeq 0 = 1 := rfl
@[simp] theorem alphaSeq_one : alphaSeq 1 = -1 := rfl
@[simp] theorem alphaSeq_two : alphaSeq 2 = -1 := rfl

/-- Three-term linear recurrence `α(n + 3) + (n + 2)(n + 1) α(n + 1) = (2n + 3) α(n + 2)`. -/
theorem alphaSeq_recurrence (n : ℕ) :
    alphaSeq (n + 3) + ((n : ℤ) + 2) * ((n : ℤ) + 1) * alphaSeq (n + 1) =
      (2 * (n : ℤ) + 3) * alphaSeq (n + 2) := by
  rw [alphaSeq_def.2.2.2 n]
  ring

/-- Shifted recurrence matching the paper's `α(n) + (n - 1)(n - 2) α(n - 2) = (2n - 3) α(n - 1)`
for `n ≥ 3`. -/
theorem alphaSeq_recurrence_ge_three {n : ℕ} (hn : 3 ≤ n) :
    alphaSeq n + ((n : ℤ) - 1) * ((n : ℤ) - 2) * alphaSeq (n - 2) =
      (2 * (n : ℤ) - 3) * alphaSeq (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h := alphaSeq_recurrence m
  push_cast
  simpa only [show m + 3 - 2 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega] using
    (by linear_combination h : alphaSeq (m + 3) +
      ((m : ℤ) + 3 - 1) * ((m : ℤ) + 3 - 2) * alphaSeq (m + 1) =
        (2 * ((m : ℤ) + 3) - 3) * alphaSeq (m + 2))

private lemma one_sub_X_sq_mul_mk_succ :
    ((1 : ℚ⟦X⟧) - 2 * PowerSeries.X + PowerSeries.X ^ 2) *
        (PowerSeries.mk fun n ↦ ((n + 1 : ℕ) : ℚ)) = 1 := by
  ext n
  rcases n with _ | _ | n
  · simp [PowerSeries.coeff_mul]
  · simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, PowerSeries.coeff_X]
    ring
  · rw [PowerSeries.coeff_one, ite_eq_right (by omega), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsplit : ∑ i ∈ Finset.range (n + 3),
        ((1 : ℚ⟦X⟧) - 2 * PowerSeries.X + PowerSeries.X ^ 2).coeff i *
          (PowerSeries.mk fun m ↦ ((m + 1 : ℕ) : ℚ)).coeff (n + 2 - i) =
        ∑ i ∈ Finset.range 3,
          ((1 : ℚ⟦X⟧) - 2 * PowerSeries.X + PowerSeries.X ^ 2).coeff i *
            (PowerSeries.mk fun m ↦ ((m + 1 : ℕ) : ℚ)).coeff (n + 2 - i) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hi3 ↦ ?_
      rw [Finset.mem_range] at hi hi3
      have hc : ((1 : ℚ⟦X⟧) - 2 * PowerSeries.X + PowerSeries.X ^ 2).coeff i = 0 := by
        simp [PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
          show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega]
      rw [hc, zero_mul]
    rw [hsplit]
    simp [Finset.sum_range_succ, PowerSeries.coeff_one, PowerSeries.coeff_X,
      PowerSeries.coeff_X_pow]
    ring

private lemma factorial_mul_coeff_alphaSeries (n : ℕ) :
    (n ! : ℚ) * (campbellExpSeries (fun k ↦ -(k : ℚ))).coeff n = (alphaSeq n : ℚ) := by
  let F : ℚ⟦X⟧ := campbellExpSeries fun k ↦ -(k : ℚ)
  have hderiv : d⁄dX F = (PowerSeries.mk fun k ↦ -((k + 1 : ℕ) : ℚ)) * F := by
    change d⁄dX (campbellExpSeries fun k ↦ -(k : ℚ)) = _
    rw [derivative_campbellExpSeries (R := ℚ)]
  have hmk_neg : (PowerSeries.mk fun k ↦ -((k + 1 : ℕ) : ℚ)) =
      -(PowerSeries.mk fun k ↦ ((k + 1 : ℕ) : ℚ)) := by
    ext k; simp
  have hode : ((1 : ℚ⟦X⟧) - PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2) * d⁄dX F = -F := by
    calc ((1 : ℚ⟦X⟧) - PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2) * d⁄dX F
        = -(((1 : ℚ⟦X⟧) - 2 * PowerSeries.X + PowerSeries.X ^ 2) *
            (PowerSeries.mk fun k ↦ ((k + 1 : ℕ) : ℚ)) * F) := by
          rw [hderiv, hmk_neg, show (PowerSeries.C (2 : ℚ) : ℚ⟦X⟧) = 2 from rfl]; ring
      _ = -F := by rw [one_sub_X_sq_mul_mk_succ, one_mul]
  have h0 : F.coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_campbellExpSeries]
  have hc1 : F.coeff 1 = -1 := by
    have hm := congrArg (PowerSeries.coeff 0) hode
    rw [map_neg, PowerSeries.coeff_mul] at hm
    simpa [PowerSeries.coeff_derivative, PowerSeries.coeff_one, PowerSeries.coeff_X,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, h0] using hm
  have hc2 : F.coeff 2 = -(1 : ℚ) / 2 := by
    have hm := congrArg (PowerSeries.coeff 1) hode
    rw [map_neg, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ] at hm
    simp [PowerSeries.coeff_derivative, PowerSeries.coeff_one, PowerSeries.coeff_X,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hc1] at hm
    linarith
  have hrec : ∀ m : ℕ, ((m + 3 : ℕ) : ℚ) * F.coeff (m + 3) -
      2 * ((m + 2 : ℕ) : ℚ) * F.coeff (m + 2) + ((m + 1 : ℕ) : ℚ) * F.coeff (m + 1) =
      -F.coeff (m + 2) := by
    intro m
    have hm := congrArg (PowerSeries.coeff (m + 2)) hode
    rw [map_neg, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hm
    have hsplit : ∑ i ∈ Finset.range (m + 3),
        ((1 : ℚ⟦X⟧) - PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2).coeff i *
          (d⁄dX F).coeff (m + 2 - i) =
        ∑ i ∈ Finset.range 3,
          ((1 : ℚ⟦X⟧) - PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2).coeff i *
            (d⁄dX F).coeff (m + 2 - i) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hi3 ↦ ?_
      rw [Finset.mem_range] at hi hi3
      have hc : ((1 : ℚ⟦X⟧) - PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2).coeff i = 0 := by
        simp [PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
          PowerSeries.coeff_X_pow, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega]
      rw [hc, zero_mul]
    rw [hsplit] at hm
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add,
      map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      PowerSeries.coeff_X_pow, PowerSeries.coeff_derivative] at hm
    norm_num at hm
    rw [show m + 2 + 1 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega] at hm
    push_cast at hm ⊢; linarith
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | m
    · simp [show (campbellExpSeries fun k ↦ -(k : ℚ)) = F from rfl, h0]
    · simp [show (campbellExpSeries fun k ↦ -(k : ℚ)) = F from rfl, hc1]
    · rw [show (campbellExpSeries fun k ↦ -(k : ℚ)) = F from rfl, hc2]; norm_num
    · have ih2 := ih (m + 2) (by omega)
      have ih1 := ih (m + 1) (by omega)
      have hm := hrec m
      have hlhs : ((m + 3)! : ℚ) * F.coeff (m + 3) =
          ((m + 2)! : ℚ) * (((m + 3 : ℕ) : ℚ) * F.coeff (m + 3)) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; ring
      rw [show (campbellExpSeries fun k ↦ -(k : ℚ)) = F from rfl] at *
      rw [hlhs, show ((m + 3 : ℕ) : ℚ) * F.coeff (m + 3) =
          (2 * ((m + 2 : ℕ) : ℚ) - 1) * F.coeff (m + 2) -
            ((m + 1 : ℕ) : ℚ) * F.coeff (m + 1) by linarith]
      calc ((m + 2)! : ℚ) * ((2 * ((m + 2 : ℕ) : ℚ) - 1) * F.coeff (m + 2) -
              ((m + 1 : ℕ) : ℚ) * F.coeff (m + 1))
          = (2 * ((m + 2 : ℕ) : ℚ) - 1) * (((m + 2)! : ℚ) * F.coeff (m + 2)) -
              ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * (((m + 1)! : ℚ) * F.coeff (m + 1)) := by
            rw [Nat.factorial_succ (m + 1), Nat.cast_mul]; ring
        _ = (2 * ((m + 2 : ℕ) : ℚ) - 1) * (alphaSeq (m + 2) : ℚ) -
              ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * (alphaSeq (m + 1) : ℚ) := by
            rw [ih2, ih1]
        _ = (alphaSeq (m + 3) : ℚ) := by
            rw [alphaSeq_def.2.2.2 m]; push_cast; ring

/-- Campbell Hessenberg-determinant representation of `alphaSeq`: `(alphaSeq n : ℚ)` equals the
`n × n` Campbell exponential matrix determinant with `g k = -k`. -/
theorem alphaSeq_eq_det_campbellExpMatrix (n : ℕ) :
    (alphaSeq n : ℚ) = (campbellExpMatrix (fun k ↦ -(k : ℚ)) n).det := by
  rw [← factorial_mul_coeff_alphaSeries n,
    ← factorial_mul_coeff_campbellExpSeries (R := ℚ) (fun k ↦ -(k : ℚ)) n]

/-- **Section 3 (`\eqref{21.05}`, exponential generating function)**: for `‖z‖ < 1`,
`exp(z / (z - 1)) = ∑_{n ≥ 0} α(n) z^n / n!`. -/
theorem cexp_z_div_z_sub_one_eq_tsum_alphaSeq {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.exp (z / (z - 1)) = ∑' n : ℕ, (alphaSeq n : ℂ) / (n ! : ℂ) * z ^ n := by
  have hts := tsum_campbellExp_of_poly_bound (g := fun k ↦ -(k : ℂ)) (C := 1) (d := 1)
    (fun k ↦ by
      rw [norm_neg, ← Nat.cast_add_one, Complex.norm_natCast]
      simp [Nat.cast_add_one]) hz
  push_cast at hts
  have hsum : (∑' k : ℕ, -((k : ℂ) + 1) * z ^ (k + 1) / ((k : ℂ) + 1)) = z / (z - 1) := by
    have h1 : HasSum (fun n : ℕ ↦ z ^ (n + 1)) (z * (1 - z)⁻¹) := by
      simpa [pow_succ'] using (hasSum_geometric_of_norm_lt_one hz).mul_left z
    have h2 := h1.neg
    have heq : (fun n : ℕ ↦ -(z ^ (n + 1))) =
        fun k : ℕ ↦ -((k : ℂ) + 1) * z ^ (k + 1) / ((k : ℂ) + 1) := by
      ext1 k
      have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      field_simp [hk]
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by subst h; simp at hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by subst h; simp at hz
    have hval : -(z * (1 - z)⁻¹) = z / (z - 1) := by field_simp [h1z, hz1]; ring
    rw [heq, hval] at h2; exact h2.tsum_eq
  rw [← hsum, ← hts]
  refine tsum_congr fun n ↦ ?_
  have hdet := congrArg (algebraMap ℚ ℂ) (alphaSeq_eq_det_campbellExpMatrix n)
  rw [map_intCast, RingHom.map_det, mapMatrix_campbellExpMatrix] at hdet
  have hg : (fun k : ℕ ↦ algebraMap ℚ ℂ (-(k : ℚ))) = fun k : ℕ ↦ -(k : ℂ) := by ext k; simp
  rw [hg] at hdet; rw [hdet]

/-- Explicit 31-entry table for `α(0)..α(30)` matching Section 3 of `arXiv:2309.16094`. -/
@[expose] def alphaTable (n : Fin 31) : ℤ :=
  #[1, -1, -1, -1, 1, 19, 151, 1091, 7841, 56519, 396271, 2442439, 7701409, -145269541,
    -4833158329, -104056218421, -2002667085119, -37109187217649, -679877731030049,
    -12440309297451121, -227773259993414719, -4155839606711748061, -74724654677947488521,
    -1293162252850914402221, -20381626111249718908319, -244110863655032038665001,
    267543347653261450406351, 172316772106087159102974551, 8944973491570029894272392801,
    361702062324149751903132843499, 13353699077321671584329389125031][n.1]!

/-- Verification of all `31` values `α(0)..α(30)` in the Section 3 table. -/
theorem alphaSeq_table_le_30 (n : Fin 31) : alphaSeq n.1 = alphaTable n := by
  revert n; decide

/-- Every value `α(k)` is odd (`α(k) ≡ 1 (mod 2)`). -/
theorem alphaSeq_mod_two (k : ℕ) : (alphaSeq k : ZMod 2) = 1 := by
  have hx : ∀ x : ZMod 2, (x + 2) * (x + 1) = 0 ∧ 2 * x + 3 = 1 := by decide
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | m
    · decide
    · decide
    · decide
    · rw [alphaSeq_def.2.2.2 m]; push_cast
      rw [ih (m + 2) (by omega), ih (m + 1) (by omega), (hx m).1, zero_mul, sub_zero, (hx m).2,
        one_mul]

/-- Mod-5 periodicity: `(α(5m), ..., α(5m + 4)) ≡ ±(1, 4, 4, 4, 1) (mod 5)` according to
the parity of `m`. -/
theorem alphaSeq_zmod5_block (m : ℕ) :
    ((alphaSeq (5 * m) : ZMod 5), (alphaSeq (5 * m + 1) : ZMod 5),
      (alphaSeq (5 * m + 2) : ZMod 5), (alphaSeq (5 * m + 3) : ZMod 5),
      (alphaSeq (5 * m + 4) : ZMod 5)) =
      if Even m then (1, 4, 4, 4, 1) else (4, 1, 1, 1, 4) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hstep : ∀ k : ℕ, (alphaSeq (k + 3) : ZMod 5) =
        (2 * (k : ZMod 5) + 3) * (alphaSeq (k + 2) : ZMod 5) -
          ((k : ZMod 5) + 2) * ((k : ZMod 5) + 1) * (alphaSeq (k + 1) : ZMod 5) := fun k ↦ by
      rw [alphaSeq_def.2.2.2 k]; push_cast; rfl
    have hm5 : (5 : ZMod 5) * (m : ZMod 5) = 0 := by rw [show (5 : ZMod 5) = 0 by decide, zero_mul]
    have h50 : (5 : ZMod 5) = 0 := by decide
    have h3 : (alphaSeq (5 * m + 3) : ZMod 5) = if Even m then 4 else 1 := by
      have := congrArg (fun x : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 ↦ x.2.2.2.1) ih
      simpa [apply_ite] using this
    have h4 : (alphaSeq (5 * m + 4) : ZMod 5) = if Even m then 1 else 4 := by
      have := congrArg (fun x : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 ↦ x.2.2.2.2) ih
      simpa [apply_ite] using this
    have h5 : (alphaSeq (5 * (m + 1)) : ZMod 5) = if Even (m + 1) then 1 else 4 := by
      rw [show 5 * (m + 1) = (5 * m + 2) + 3 by omega, hstep (5 * m + 2)]
      push_cast; simp only [hm5, zero_add, h3, h4, Nat.even_add_one]; split_ifs <;> decide
    have h6 : (alphaSeq (5 * (m + 1) + 1) : ZMod 5) = if Even (m + 1) then 4 else 1 := by
      rw [show 5 * (m + 1) + 1 = (5 * m + 3) + 3 by omega, hstep (5 * m + 3)]
      push_cast; simp only [hm5, zero_add, h4, show (alphaSeq (5 * m + 5) : ZMod 5) =
        (alphaSeq (5 * (m + 1)) : ZMod 5) from by ring_nf, h5, Nat.even_add_one]
      split_ifs <;> decide
    have h7 : (alphaSeq (5 * (m + 1) + 2) : ZMod 5) = if Even (m + 1) then 4 else 1 := by
      rw [show 5 * (m + 1) + 2 = (5 * m + 4) + 3 by omega, hstep (5 * m + 4)]
      push_cast; simp only [hm5, zero_add, show 5 * m + 4 + 2 = 5 * (m + 1) + 1 by omega,
        show 5 * m + 4 + 1 = 5 * (m + 1) by omega, h5, h6, Nat.even_add_one]; split_ifs <;> decide
    have h8 : (alphaSeq (5 * (m + 1) + 3) : ZMod 5) = if Even (m + 1) then 4 else 1 := by
      rw [show 5 * (m + 1) + 3 = (5 * (m + 1)) + 3 by omega, hstep (5 * (m + 1))]
      push_cast; simp only [h50, zero_mul, zero_add, h6, h7, Nat.even_add_one]; split_ifs <;> decide
    have h9 : (alphaSeq (5 * (m + 1) + 4) : ZMod 5) = if Even (m + 1) then 1 else 4 := by
      rw [show 5 * (m + 1) + 4 = (5 * (m + 1) + 1) + 3 by omega, hstep (5 * (m + 1) + 1)]
      push_cast; simp only [h50, zero_mul, zero_add, show 5 * (m + 1) + 1 + 2 = 5 * (m + 1) + 3 by
        omega, show 5 * (m + 1) + 1 + 1 = 5 * (m + 1) + 2 by omega, h7, h8, Nat.even_add_one]
      split_ifs <;> decide
    split_ifs with he
    · simp only [he, ite_true] at h5 h6 h7 h8 h9; simp only [h5, h6, h7, h8, h9]
    · simp only [he, ite_false] at h5 h6 h7 h8 h9; simp only [h5, h6, h7, h8, h9]

/-- Every `α(k)` ends in `1` or `9` in base 10 (`α(k) % 10 = 1 ∨ α(k) % 10 = 9`). -/
theorem alphaSeq_mod_ten (k : ℕ) : alphaSeq k % 10 = 1 ∨ alphaSeq k % 10 = 9 := by
  have h2 : alphaSeq k % 2 = 1 := by
    have hz := alphaSeq_mod_two k
    have hd : (2 : ℤ) ∣ alphaSeq k - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      (by push_cast; rw [hz, sub_self])
    omega
  have h5 : alphaSeq k % 5 = 1 ∨ alphaSeq k % 5 = 4 := by
    let m := k / 5
    have hm : k = 5 * m + k % 5 := (Nat.div_add_mod k 5).symm
    have hrem : k % 5 < 5 := Nat.mod_lt k (by decide)
    have hb := alphaSeq_zmod5_block m
    have hz5 : (alphaSeq k : ZMod 5) = 1 ∨ (alphaSeq k : ZMod 5) = 4 := by
      have hc : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
      rcases Nat.even_or_odd m with he | ho
      · simp only [he, ite_true] at hb
        rcases hc with r | r | r | r | r <;> rw [hm, r]
        · exact Or.inl (congrArg (fun x : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 ↦ x.1) hb)
        · exact Or.inr (congrArg (fun x : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 ↦ x.2.1) hb)
        · exact Or.inr
            (congrArg (fun x : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 ↦ x.2.2.1) hb)
        · exact Or.inr
            (congrArg (fun x : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 ↦ x.2.2.2.1) hb)
        · exact Or.inl
            (congrArg (fun x : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 ↦ x.2.2.2.2) hb)
      · simp only [Nat.not_even_iff_odd.mpr ho, ite_false] at hb
        rcases hc with r | r | r | r | r <;> rw [hm, r]
        · exact Or.inr (congrArg (fun x : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 ↦ x.1) hb)
        · exact Or.inl (congrArg (fun x : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 ↦ x.2.1) hb)
        · exact Or.inl
            (congrArg (fun x : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 ↦ x.2.2.1) hb)
        · exact Or.inl
            (congrArg (fun x : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 ↦ x.2.2.2.1) hb)
        · exact Or.inr
            (congrArg (fun x : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 ↦ x.2.2.2.2) hb)
    rcases hz5 with h | h
    · have hd : (5 : ℤ) ∣ alphaSeq k - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
        (by push_cast; rw [h, sub_self]); omega
    · have hd : (5 : ℤ) ∣ alphaSeq k - 4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
        (by push_cast; rw [h]; decide); omega
  omega

private lemma coprime_factorial_of_prime_ndvd {m n : ℕ}
    (h : ∀ p : ℕ, p ≤ n → Nat.Prime p → ¬p ∣ m) : Nat.Coprime m n ! := by
  by_contra hc
  have hgt : 1 < Nat.gcd m n ! := Nat.lt_of_le_of_ne
    (Nat.gcd_pos_of_pos_right _ (Nat.factorial_pos n)) (fun heq ↦ hc heq.symm)
  let p := (Nat.gcd m n !).minFac
  have hp : Nat.Prime p := Nat.minFac_prime hgt.ne'
  have hpdvd : p ∣ Nat.gcd m n ! := Nat.minFac_dvd _
  have hle : p ≤ n := by
    by_contra! hn
    have hcop : ∀ k ≤ n, Nat.Coprime p k ! := fun k hk ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.factorial_succ]
        exact (hp.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt k.succ_pos (by omega))).mul_right (ih (by omega))
    exact hp.not_dvd_one ((hcop n le_rfl).dvd_of_dvd_mul_left
      (by simpa using (hpdvd.trans (Nat.gcd_dvd_right _ _)).mul_right 1))
  exact h p hle hp (hpdvd.trans (Nat.gcd_dvd_left _ _))

private lemma prime_le_24_mem (p : Fin 25) (hp : Nat.Prime p.1) :
    p.1 ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by
  revert p hp; decide

private lemma alphaTable_ndvd_primes (j : Fin 24)
    (q : ℕ) (hq : q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ)) (hqj : q ≤ j.1) :
    ¬q ∣ (alphaTable ⟨j.1, by omega⟩).natAbs := by
  revert j q hq hqj; decide

/-- Coprimality `gcd(|α(k)|, k!) = 1` holds for all `0 ≤ k ≤ 23`. -/
theorem alphaSeq_coprime_factorial_le_23 (k : Fin 24) :
    Nat.Coprime (alphaSeq k.1).natAbs k.1 ! := by
  refine coprime_factorial_of_prime_ndvd fun p hpk hp hdiv ↦ ?_
  have hmem := prime_le_24_mem ⟨p, by omega⟩ hp
  have htab := alphaSeq_table_le_30 ⟨k.1, by omega⟩
  exact alphaTable_ndvd_primes k p hmem hpk (by simpa [htab] using hdiv)

/-- **Section 3 erratum witness**: at `k = 24`, `19 ∣ α(24)` and `gcd(|α(24)|, 24!) = 19 ≠ 1`,
refuting the paper's claim that `gcd(α(k), k!) = 1` holds for all `k ≤ 34`. -/
theorem alphaSeq_24_dvd_19 :
    (19 : ℤ) ∣ alphaSeq 24 ∧ Nat.gcd (alphaSeq 24).natAbs (24)! = 19 := by
  have h24 : alphaSeq 24 = -19 * 1072717163749985205701 := by decide
  refine ⟨⟨-1072717163749985205701, by rw [h24]; ring⟩, ?_⟩
  have hnat : (alphaSeq 24).natAbs = 19 * 1072717163749985205701 := by rw [h24]; decide
  have hndvd : ∀ q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ),
      ¬q ∣ 1072717163749985205701 := by decide
  have hcop : Nat.Coprime 1072717163749985205701 (24)! :=
    coprime_factorial_of_prime_ndvd fun p hp24 hp hdiv ↦
      hndvd p (prime_le_24_mem ⟨p, Nat.lt_succ_of_le hp24⟩ hp) hdiv
  have h19dvd : 19 ∣ (24)! := Nat.dvd_factorial (by decide) (by decide)
  have hdvd : Nat.gcd (19 * 1072717163749985205701) (24)! ∣ 19 := by
    have h1 : Nat.gcd (19 * 1072717163749985205701) (24)! ∣
        1072717163749985205701 * 19 := by
      rw [mul_comm]; exact Nat.gcd_dvd_left _ _
    have hcop2 := Nat.Coprime.coprime_dvd_left
      (Nat.gcd_dvd_right (19 * 1072717163749985205701) (24)!) hcop.symm
    exact hcop2.dvd_of_dvd_mul_left h1
  rw [hnat]
  exact Nat.dvd_antisymm hdvd (Nat.dvd_gcd (dvd_mul_right 19 _) h19dvd)

end AlphaSequence

/-! ### Section 3 Sequence `β(k)` (`\eqref{21.06}`) -/

section BetaSequence

/-- Auxiliary 4-tuple recurrence step used to compute `betaSeq`. -/
@[expose] def betaStep : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (1, 1, 1, 7)
  | n + 1 =>
    let p := betaStep n
    (p.2.1, p.2.2.1, p.2.2.2, p.2.2.2 + 2 * ((n : ℤ) + 3) * ((n : ℤ) + 2) * p.2.2.1 +
      ((n : ℤ) + 3) * ((n : ℤ) + 2) * p.2.1 -
      ((n : ℤ) + 3) * ((n : ℤ) + 2) * ((n : ℤ) + 1) * (n : ℤ) * p.1)

/-- Integer sequence `β(k)` in `\eqref{21.06}` (`exp(z / (1 - z^2)) = ∑ β(k) z^k / k!`). -/
@[expose] def betaSeq (n : ℕ) : ℤ := (betaStep n).1

private lemma betaStep_proj (n : ℕ) : (betaStep n).2.1 = betaSeq (n + 1) ∧
    (betaStep n).2.2.1 = betaSeq (n + 2) ∧ (betaStep n).2.2.2 = betaSeq (n + 3) := ⟨rfl, rfl, rfl⟩

/-- Definitional equation for `betaSeq`. -/
theorem betaSeq_def :
    betaSeq 0 = 1 ∧ betaSeq 1 = 1 ∧ betaSeq 2 = 1 ∧ betaSeq 3 = 7 ∧
      ∀ n : ℕ, betaSeq (n + 4) = betaSeq (n + 3) +
        2 * ((n : ℤ) + 3) * ((n : ℤ) + 2) * betaSeq (n + 2) +
        ((n : ℤ) + 3) * ((n : ℤ) + 2) * betaSeq (n + 1) -
        ((n : ℤ) + 3) * ((n : ℤ) + 2) * ((n : ℤ) + 1) * (n : ℤ) * betaSeq n := by
  refine ⟨rfl, rfl, rfl, rfl, fun n ↦ ?_⟩
  change (betaStep (n + 4)).1 = _
  dsimp [betaStep]
  rw [(betaStep_proj n).1, (betaStep_proj n).2.1, (betaStep_proj n).2.2]
  rfl

@[simp] theorem betaSeq_zero : betaSeq 0 = 1 := rfl
@[simp] theorem betaSeq_one : betaSeq 1 = 1 := rfl
@[simp] theorem betaSeq_two : betaSeq 2 = 1 := rfl
@[simp] theorem betaSeq_three : betaSeq 3 = 7 := rfl

private lemma one_sub_X_sq_sq_mul_mk_odd :
    ((1 : ℚ⟦X⟧) - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4) *
        (PowerSeries.mk fun n ↦ if Odd (n + 1) then ((n + 1 : ℕ) : ℚ) else 0) =
      1 + PowerSeries.X ^ 2 := by
  ext n
  rcases n with _ | _ | _ | _ | n
  · simp [PowerSeries.coeff_mul]
  · simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, PowerSeries.coeff_X_pow]
  · simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, PowerSeries.coeff_X_pow]
    norm_num [show Odd 3 from ⟨1, rfl⟩, show ¬Odd 2 from by decide]
  · simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, PowerSeries.coeff_X_pow]
    norm_num [show ¬Odd 4 from by decide, show ¬Odd 2 from by decide]
  · rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
      ite_eq_right (by omega), ite_eq_right (by omega), add_zero, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsplit : ∑ i ∈ Finset.range (n + 5),
        ((1 : ℚ⟦X⟧) - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4).coeff i *
          (PowerSeries.mk fun m ↦ if Odd (m + 1) then ((m + 1 : ℕ) : ℚ) else 0).coeff
            (n + 4 - i) =
        ∑ i ∈ Finset.range 5,
          ((1 : ℚ⟦X⟧) - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4).coeff i *
            (PowerSeries.mk fun m ↦ if Odd (m + 1) then ((m + 1 : ℕ) : ℚ) else 0).coeff
              (n + 4 - i) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hi5 ↦ ?_
      rw [Finset.mem_range] at hi hi5
      have hc : ((1 : ℚ⟦X⟧) - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4).coeff i = 0 := by
        simp [PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
          show i ≠ 0 by omega, show i ≠ 2 by omega, show i ≠ 4 by omega]
      rw [hc, zero_mul]
    rw [hsplit]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add,
      map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
    norm_num
    have h4 : Odd (n + 5) ↔ Odd (n + 1) := by
      rw [show n + 5 = (n + 1) + 4 by omega, Nat.odd_add]; simp [show Even 4 by decide]
    have h2 : Odd (n + 3) ↔ Odd (n + 1) := by
      rw [show n + 3 = (n + 1) + 2 by omega, Nat.odd_add]; simp [show Even 2 by decide]
    simp only [show n + 4 + 1 = n + 5 by omega, show n + 2 + 1 = n + 3 by omega, h4, h2]
    split_ifs <;> ring

private lemma factorial_mul_coeff_betaSeries (n : ℕ) :
    (n ! : ℚ) * (campbellExpSeries fun k ↦ if Odd k then (k : ℚ) else 0).coeff n =
      (betaSeq n : ℚ) := by
  let g : ℕ → ℚ := fun k ↦ if Odd k then (k : ℚ) else 0
  let B : ℚ⟦X⟧ := campbellExpSeries g
  have hderiv : d⁄dX B = (PowerSeries.mk fun k ↦ g (k + 1)) * B := by
    change d⁄dX (campbellExpSeries g) = _
    rw [derivative_campbellExpSeries (R := ℚ)]
  have hode : ((1 : ℚ⟦X⟧) - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4) * d⁄dX B =
      (1 + PowerSeries.X ^ 2) * B := by
    calc ((1 : ℚ⟦X⟧) - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4) * d⁄dX B
        = (((1 : ℚ⟦X⟧) - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4) *
            (PowerSeries.mk fun k ↦ if Odd (k + 1) then ((k + 1 : ℕ) : ℚ) else 0)) * B := by
          rw [hderiv]; simp only [g, Nat.cast_add_one]; ring
      _ = (1 + PowerSeries.X ^ 2) * B := by rw [one_sub_X_sq_sq_mul_mk_odd]
  have hb0 : B.coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_campbellExpSeries]
  have hb1 : B.coeff 1 = 1 := by
    have hm := congrArg (PowerSeries.coeff 0) hode
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hm
    simpa [PowerSeries.coeff_derivative, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
      hb0] using hm
  have hb2 : B.coeff 2 = 1 / 2 := by
    have hm := congrArg (PowerSeries.coeff 1) hode
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ] at hm
    simp [PowerSeries.coeff_derivative, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
      hb0, hb1] at hm
    linarith
  have hb3 : B.coeff 3 = 7 / 6 := by
    have hm := congrArg (PowerSeries.coeff 2) hode
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hm
    simp [Finset.sum_range_succ, PowerSeries.coeff_derivative, PowerSeries.coeff_one,
      PowerSeries.coeff_X_pow, hb0, hb1, hb2] at hm
    linarith
  have hrec : ∀ m : ℕ, ((m + 4 : ℕ) : ℚ) * B.coeff (m + 4) -
      2 * ((m + 2 : ℕ) : ℚ) * B.coeff (m + 2) + (m : ℚ) * B.coeff m =
      B.coeff (m + 3) + B.coeff (m + 1) := by
    intro m
    have hm := congrArg (PowerSeries.coeff (m + 3)) hode
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hm
    have hsplitL : ∑ i ∈ Finset.range (m + 4),
        ((1 : ℚ⟦X⟧) - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4).coeff i *
          (d⁄dX B).coeff (m + 3 - i) =
        ∑ i ∈ Finset.range (min 5 (m + 4)),
          ((1 : ℚ⟦X⟧) - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4).coeff i *
            (d⁄dX B).coeff (m + 3 - i) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (min_le_right _ _)) fun i hi hi5 ↦ ?_
      rw [Finset.mem_range] at hi hi5
      have hc : ((1 : ℚ⟦X⟧) - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4).coeff i = 0 := by
        simp [PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
          show i ≠ 0 by omega, show i ≠ 2 by omega, show i ≠ 4 by omega]
      rw [hc, zero_mul]
    have hsplitR : ∑ i ∈ Finset.range (m + 4),
        ((1 : ℚ⟦X⟧) + PowerSeries.X ^ 2).coeff i * B.coeff (m + 3 - i) =
        ∑ i ∈ Finset.range 3,
          ((1 : ℚ⟦X⟧) + PowerSeries.X ^ 2).coeff i * B.coeff (m + 3 - i) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hi3 ↦ ?_
      rw [Finset.mem_range] at hi hi3
      have hc : ((1 : ℚ⟦X⟧) + PowerSeries.X ^ 2).coeff i = 0 := by
        simp [PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
          show i ≠ 0 by omega, show i ≠ 2 by omega]
      rw [hc, zero_mul]
    rw [hsplitL, hsplitR] at hm
    rcases m with _ | m
    · simp [Finset.sum_range_succ, PowerSeries.coeff_derivative, PowerSeries.coeff_one,
        PowerSeries.coeff_X_pow, hb2, hb3] at hm ⊢
      linarith
    · rw [show min 5 (m + 1 + 4) = 5 by omega] at hm
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add,
        map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow, PowerSeries.coeff_derivative] at hm
      norm_num at hm
      rw [show m + 1 + 3 + 1 = m + 5 by omega, show m + 2 + 1 = m + 3 by omega,
        show m + 1 + 3 = m + 4 by omega] at hm
      rw [show m + 1 + 4 = m + 5 by omega, show m + 1 + 2 = m + 3 by omega,
        show m + 1 + 3 = m + 4 by omega]
      push_cast at hm ⊢
      linarith
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | _ | m
    · simp [show (campbellExpSeries fun k ↦ if Odd k then (k : ℚ) else 0) = B from rfl, hb0]
    · simp [show (campbellExpSeries fun k ↦ if Odd k then (k : ℚ) else 0) = B from rfl, hb1]
    · rw [show (campbellExpSeries fun k ↦ if Odd k then (k : ℚ) else 0) = B from rfl, hb2]
      norm_num
    · rw [show (campbellExpSeries fun k ↦ if Odd k then (k : ℚ) else 0) = B from rfl, hb3]
      norm_num
    · have ih3 := ih (m + 3) (by omega)
      have ih2 := ih (m + 2) (by omega)
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      have hm := hrec m
      have hlhs : ((m + 4)! : ℚ) * B.coeff (m + 4) =
          ((m + 3)! : ℚ) * (((m + 4 : ℕ) : ℚ) * B.coeff (m + 4)) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; ring
      rw [show (campbellExpSeries fun k ↦ if Odd k then (k : ℚ) else 0) = B from rfl] at *
      rw [hlhs, show ((m + 4 : ℕ) : ℚ) * B.coeff (m + 4) =
          B.coeff (m + 3) + B.coeff (m + 1) + 2 * ((m + 2 : ℕ) : ℚ) * B.coeff (m + 2) -
            (m : ℚ) * B.coeff m by linarith]
      have hfac1 : ((m + 3)! : ℚ) * B.coeff (m + 1) =
          ((m + 3 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) * (((m + 1)! : ℚ) * B.coeff (m + 1)) := by
        rw [Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1), Nat.cast_mul, Nat.cast_mul]
        ring
      have hfac2 : ((m + 3)! : ℚ) * (2 * ((m + 2 : ℕ) : ℚ) * B.coeff (m + 2)) =
          2 * ((m + 3 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) * (((m + 2)! : ℚ) * B.coeff (m + 2)) := by
        rw [Nat.factorial_succ (m + 2), Nat.cast_mul]; ring
      have hfac0 : ((m + 3)! : ℚ) * ((m : ℚ) * B.coeff m) =
          ((m + 3 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * (m : ℚ) *
            ((m ! : ℚ) * B.coeff m) := by
        rw [Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1), Nat.factorial_succ m,
          Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]; ring
      rw [mul_sub, mul_add, mul_add, hfac1, hfac2, hfac0, ih3, ih2, ih1, ih0, betaSeq_def.2.2.2.2 m]
      push_cast; ring

/-- Campbell Hessenberg-determinant representation of `betaSeq`: `(betaSeq n : ℚ)` equals the
`n × n` Campbell exponential matrix determinant with `g k = k` for odd `k` and `0` for even `k`. -/
theorem betaSeq_eq_det_campbellExpMatrix (n : ℕ) :
    (betaSeq n : ℚ) = (campbellExpMatrix (fun k ↦ if Odd k then (k : ℚ) else 0) n).det := by
  rw [← factorial_mul_coeff_betaSeries n,
    ← factorial_mul_coeff_campbellExpSeries (R := ℚ)
      (fun k ↦ if Odd k then (k : ℚ) else 0) n]

/-- **Section 3 (`\eqref{21.06}`, exponential generating function)**: for `‖z‖ < 1`,
`exp(z / (1 - z^2)) = ∑_{n ≥ 0} β(n) z^n / n!`. -/
theorem cexp_z_div_one_sub_sq_eq_tsum_betaSeq {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.exp (z / (1 - z ^ 2)) = ∑' n : ℕ, (betaSeq n : ℂ) / (n ! : ℂ) * z ^ n := by
  classical
  have hts := tsum_campbellExp_of_poly_bound
    (g := fun k ↦ if Odd k then (k : ℂ) else 0) (C := 1) (d := 1)
    (fun k ↦ by
      split_ifs
      · rw [← Nat.cast_add_one, Complex.norm_natCast]; simp [Nat.cast_add_one]
      · simp only [norm_zero, pow_one, one_mul]; exact Nat.cast_add_one_pos k |>.le) hz
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
  have h1 : HasSum (fun n : ℕ ↦ z ^ (2 * n + 1)) (z / (1 - z ^ 2)) := by
    have hs := (hasSum_geometric_of_norm_lt_one hz2).mul_left z
    rw [show z * (1 - z ^ 2)⁻¹ = z / (1 - z ^ 2) from div_eq_mul_inv _ _] at hs
    refine hs.congr_fun fun n ↦ by rw [pow_succ', pow_mul]
  let f : ℕ → ℂ := fun k ↦ (if Odd (k + 1) then ((k : ℂ) + 1) else 0) * z ^ (k + 1) / ((k : ℂ) + 1)
  have hemb : Function.Injective (fun n : ℕ ↦ 2 * n) := fun _ _ h ↦
    Nat.mul_left_cancel (by decide) h
  have h2 : HasSum f (z / (1 - z ^ 2)) := by
    refine (hemb.hasSum_iff fun k hk ↦ ?_).mp ?_
    · have heven : ¬Odd (k + 1) := by
        rw [Nat.not_odd_iff_even]
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact False.elim (hk ⟨m, by ring⟩)
        · exact ⟨m + 1, by ring⟩
      simp [f, heven]
    · refine h1.congr_fun fun n ↦ ?_
      have hk0 : (2 * n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * n)
      simp only [Function.comp_apply, f]
      have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
      rw [ite_eq_left hodd]; push_cast; field_simp [hk0]
  have hsum : (∑' k : ℕ, (if Odd (k + 1) then ((k : ℂ) + 1) else 0) *
      z ^ (k + 1) / ((k : ℂ) + 1)) = z / (1 - z ^ 2) := h2.tsum_eq
  rw [← hsum]
  push_cast at hts
  rw [← hts]
  refine tsum_congr fun n ↦ ?_
  have hdet := congrArg (algebraMap ℚ ℂ) (betaSeq_eq_det_campbellExpMatrix n)
  rw [map_intCast, RingHom.map_det, mapMatrix_campbellExpMatrix] at hdet
  have hg : (fun k : ℕ ↦ algebraMap ℚ ℂ (if Odd k then (k : ℚ) else 0)) =
      fun k : ℕ ↦ if Odd k then (k : ℂ) else 0 := by ext k; split_ifs <;> simp
  rw [hg] at hdet; rw [hdet]

/-- Exact values of `β(0)..β(11)` and correction `β(9) = 1013545 = 5 * 202709 ≠ 202709`. -/
theorem betaSeq_table_le_11 :
    betaSeq 0 = 1 ∧ betaSeq 1 = 1 ∧ betaSeq 2 = 1 ∧ betaSeq 3 = 7 ∧
    betaSeq 4 = 25 ∧ betaSeq 5 = 181 ∧ betaSeq 6 = 1201 ∧ betaSeq 7 = 10291 ∧
    betaSeq 8 = 97777 ∧ betaSeq 9 = 1013545 ∧ betaSeq 10 = 12202561 ∧
    betaSeq 11 = 151573951 ∧ betaSeq 9 = 5 * 202709 ∧ betaSeq 9 ≠ 202709 := by
  decide

end BetaSequence

/-! ### Section 1 Repaired Fractional Binomial Products (`\eqref{21.21i}`–`\eqref{21.23i}`) -/

section Section1BinomialProducts

/-- Multivariate polynomial kernel `k ↦ ∏_{i : Fin n} (1 + X_i + ... + X_i^{k-1})` over `ℚ`
representing the `(z^k / k)` logarithm coefficient of `\eqref{21.17i}`–`\eqref{21.19i}`. -/
@[expose] noncomputable def hyperpyramidPolyKernel (n : ℕ) : ℕ → MvPolynomial (Fin n) ℚ
  | 0 => 0
  | k + 1 => ∏ i : Fin n, ∑ j ∈ Finset.range (k + 1), (MvPolynomial.X i) ^ j

@[simp] theorem hyperpyramidPolyKernel_zero (n : ℕ) : hyperpyramidPolyKernel n 0 = 0 := rfl

@[simp] theorem hyperpyramidPolyKernel_succ (n k : ℕ) :
    hyperpyramidPolyKernel n (k + 1) =
      ∏ i : Fin n, ∑ j ∈ Finset.range (k + 1), (MvPolynomial.X i) ^ j := rfl

/-- Complex evaluation of `hyperpyramidPolyKernel` matches the complex hyperpyramid kernel
`∏_{i < n} ∑_{j < k} q_i^j`. -/
theorem eval_hyperpyramidPolyKernel (n : ℕ) (q : Fin n → ℂ) (k : ℕ) :
    MvPolynomial.eval q ((MvPolynomial.map (algebraMap ℚ ℂ)) (hyperpyramidPolyKernel n k)) =
      if k = 0 then 0 else ∏ i : Fin n, ∑ j ∈ Finset.range k, q i ^ j := by
  cases k with
  | zero => simp
  | succ k => simp [hyperpyramidPolyKernel, map_prod, map_sum, MvPolynomial.eval_X]

private lemma derivative_binomialSeries {A : Type*} [CommRing A] [Algebra ℚ A] (r : ℚ) :
    (1 + PowerSeries.X) * d⁄dX (PowerSeries.binomialSeries A r) =
      r • PowerSeries.binomialSeries A r := by
  ext k
  have hchoose : ∀ m : ℕ, ((m + 1 : ℕ) : ℚ) * Ring.choose r (m + 1) =
      (r - (m : ℚ)) * Ring.choose r m := fun m ↦ by
    have hm1 := Ring.descPochhammer_eq_factorial_smul_choose r (m + 1)
    have hm := Ring.descPochhammer_eq_factorial_smul_choose r m
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, hm, Polynomial.smeval_sub,
      Polynomial.smeval_X, ← Polynomial.C_eq_natCast, Polynomial.smeval_C] at hm1
    simp only [nsmul_eq_mul, zsmul_eq_mul, npow_one, npow_zero, mul_one, Int.cast_natCast] at hm1
    have hfac : ((m + 1)! : ℚ) = (m ! : ℚ) * ((m + 1 : ℕ) : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; ring
    rw [hfac, mul_assoc] at hm1
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    linarith
  cases k with
  | zero => simp [PowerSeries.coeff_mul, PowerSeries.coeff_derivative, Algebra.smul_def]
  | succ k =>
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsplit : ∑ i ∈ Finset.range (k + 2),
        ((1 + PowerSeries.X : A⟦X⟧).coeff i *
          (d⁄dX (PowerSeries.binomialSeries A r)).coeff (k + 1 - i)) =
        ∑ i ∈ Finset.range 2,
          ((1 + PowerSeries.X : A⟦X⟧).coeff i *
            (d⁄dX (PowerSeries.binomialSeries A r)).coeff (k + 1 - i)) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hi2 ↦ ?_
      rw [Finset.mem_range] at hi hi2
      simp [PowerSeries.coeff_one, PowerSeries.coeff_X, show i ≠ 0 by omega, show i ≠ 1 by omega]
    rw [hsplit]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add,
      PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_derivative,
      PowerSeries.binomialSeries_coeff, PowerSeries.coeff_smul]
    norm_num
    have hlin : ((k : ℚ) + 2) * Ring.choose r (k + 2) + ((k : ℚ) + 1) * Ring.choose r (k + 1) =
        r * Ring.choose r (k + 1) := by
      have h1 := hchoose (k + 1); simp only [Nat.cast_add, Nat.cast_one] at h1; linarith
    have hlinA := congrArg (algebraMap ℚ A) hlin
    simp only [map_add, map_mul, map_natCast, map_ofNat] at hlinA
    simp only [Algebra.smul_def]; push_cast at hlinA ⊢; linear_combination hlinA

private lemma logOf_binomialSeries_subst {A : Type*} [CommRing A] [Algebra ℚ A]
    {u : A⟦X⟧} (hu : PowerSeries.constantCoeff u = 0) (r : ℚ) :
    PowerSeries.logOf ((PowerSeries.binomialSeries A r).subst u) =
      r • PowerSeries.logOf (1 + u) := by
  have hsub : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu
  have hf_const : PowerSeries.constantCoeff ((PowerSeries.binomialSeries A r).subst u) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_subst' hsub]
    simp only [PowerSeries.binomialSeries_coeff]
    rw [finsum_eq_single _ 0]
    · simp [Algebra.smul_def]
    · intro d hd
      have : PowerSeries.coeff 0 (u ^ d) = 0 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hu, zero_pow hd]
      simp [this]
  have h1u_const : PowerSeries.constantCoeff (1 + u) = 1 := by simp [hu]
  have hf_unit : IsUnit ((PowerSeries.binomialSeries A r).subst u) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (hf_const ▸ isUnit_one)
  have h1u_unit : IsUnit (1 + u) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (h1u_const ▸ isUnit_one)
  have hode : (1 + u) * d⁄dX ((PowerSeries.binomialSeries A r).subst u) =
      r • (d⁄dX u * (PowerSeries.binomialSeries A r).subst u) := by
    rw [PowerSeries.derivative_subst hsub]
    have halg := congrArg (PowerSeries.substAlgHom hsub) (derivative_binomialSeries (A := A) r)
    simp only [map_mul, map_add, map_one, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hsub,
      AlgHom.map_smul_of_tower] at halg
    calc (1 + u) * (PowerSeries.subst u (d⁄dX (PowerSeries.binomialSeries A r)) * d⁄dX u)
        = ((1 + u) * PowerSeries.subst u (d⁄dX (PowerSeries.binomialSeries A r))) * d⁄dX u := by
          ring
      _ = (r • PowerSeries.subst u (PowerSeries.binomialSeries A r)) * d⁄dX u := by rw [halg]
      _ = r • (d⁄dX u * PowerSeries.subst u (PowerSeries.binomialSeries A r)) := by
          rw [smul_mul_assoc]; congr 1; ring
  have hlogDeriv : PowerSeries.logDeriv ((PowerSeries.binomialSeries A r).subst u) =
      r • PowerSeries.logDeriv (1 + u) := by
    apply h1u_unit.mul_left_cancel; apply hf_unit.mul_right_cancel
    have hl1 : PowerSeries.logDeriv ((PowerSeries.binomialSeries A r).subst u) *
        ((PowerSeries.binomialSeries A r).subst u) =
        d⁄dX ((PowerSeries.binomialSeries A r).subst u) :=
      PowerSeries.logDeriv_mul _ hf_const
    have hl2 : PowerSeries.logDeriv (1 + u) * (1 + u) = d⁄dX u := by
      simpa using PowerSeries.logDeriv_mul (1 + u) h1u_const
    have hgoal : (1 + u) *
        PowerSeries.logDeriv (PowerSeries.subst u (PowerSeries.binomialSeries A r)) *
        PowerSeries.subst u (PowerSeries.binomialSeries A r) =
        (1 + u) * (r • PowerSeries.logDeriv (1 + u)) *
          PowerSeries.subst u (PowerSeries.binomialSeries A r) := by
      have h1' : (1 + u) *
          PowerSeries.logDeriv (PowerSeries.subst u (PowerSeries.binomialSeries A r)) *
          PowerSeries.subst u (PowerSeries.binomialSeries A r) =
          r • (d⁄dX u * PowerSeries.subst u (PowerSeries.binomialSeries A r)) := by
        rw [mul_assoc, hl1, hode]
      rw [h1', ← hl2]; simp only [Algebra.smul_def]; ring
    exact hgoal
  have hd : d⁄dX (PowerSeries.logOf ((PowerSeries.binomialSeries A r).subst u)) =
      d⁄dX (r • PowerSeries.logOf (1 + u)) := by
    have hsmul : d⁄dX (r • PowerSeries.logOf (1 + u)) = r • d⁄dX (PowerSeries.logOf (1 + u)) := by
      ext m
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
        PowerSeries.coeff_derivative]
      simp only [Algebra.smul_def]; ring
    rw [← PowerSeries.logDeriv_def, hsmul, ← PowerSeries.logDeriv_def, hlogDeriv]
  have : HasUniqueDiv A := .of_module_rat A
  ext k
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_logOf hf_const,
      show PowerSeries.constantCoeff (r • PowerSeries.logOf (1 + u)) =
        r • PowerSeries.constantCoeff (PowerSeries.logOf (1 + u)) from by simp [Algebra.smul_def],
      PowerSeries.constantCoeff_logOf h1u_const, smul_zero]
  | succ k =>
    have hc := congrArg (PowerSeries.coeff k) hd
    simp only [PowerSeries.coeff_derivative] at hc
    have hmul : ((k + 1 : ℕ) •
        PowerSeries.coeff (k + 1) (PowerSeries.logOf ((PowerSeries.binomialSeries A r).subst u))) =
        ((k + 1 : ℕ) • PowerSeries.coeff (k + 1) (r • PowerSeries.logOf (1 + u))) := by
      simpa [nsmul_eq_mul, mul_comm] using hc
    exact nsmul_right_injective (Nat.succ_ne_zero k) hmul

/-- Monomial `∏_{i : Fin n} X_i^{p_i} * Z^{p_n}` in `(MvPolynomial (Fin n) ℚ)⟦X⟧` attached to
`p : PosNonnegStrictVPV n`. -/
noncomputable def pyramidZTerm {n : ℕ}
    (p : {v : Fin (n + 1) → ℕ // v ∈ PosNonnegStrictPyramid n ∧ IsNatVPV v}) :
    (MvPolynomial (Fin n) ℚ)⟦X⟧ :=
  PowerSeries.C (MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm (fun i : Fin n ↦ p.1 i.castSucc)) (1 : ℚ)) *
    PowerSeries.X ^ p.1 (Fin.last n)

@[simp]
theorem constantCoeff_pyramidZTerm {n : ℕ}
    (p : {v : Fin (n + 1) → ℕ // v ∈ PosNonnegStrictPyramid n ∧ IsNatVPV v}) :
    PowerSeries.constantCoeff (pyramidZTerm p) = 0 := by
  have hb : p.1 (Fin.last n) ≠ 0 := Nat.ne_of_gt p.2.1.2
  simp [pyramidZTerm, map_mul, map_pow, zero_pow hb]

/-- Repaired Section 1 binomial factor `(1 - m Z^b)^{-1/b}` in `(MvPolynomial (Fin n) ℚ)⟦X⟧`. -/
noncomputable def repairedBinomialFactor {n : ℕ}
    (p : {v : Fin (n + 1) → ℕ // v ∈ PosNonnegStrictPyramid n ∧ IsNatVPV v}) :
    (MvPolynomial (Fin n) ℚ)⟦X⟧ :=
  (PowerSeries.binomialSeries (MvPolynomial (Fin n) ℚ) (-(p.1 (Fin.last n) : ℚ)⁻¹)).subst
    (-pyramidZTerm p)

/-- Printed Section 1 binomial factor `(1 + m Z^b)^{1/b}` in `(MvPolynomial (Fin n) ℚ)⟦X⟧`. -/
noncomputable def printedBinomialFactor {n : ℕ}
    (p : {v : Fin (n + 1) → ℕ // v ∈ PosNonnegStrictPyramid n ∧ IsNatVPV v}) :
    (MvPolynomial (Fin n) ℚ)⟦X⟧ :=
  (PowerSeries.binomialSeries (MvPolynomial (Fin n) ℚ) ((p.1 (Fin.last n) : ℚ)⁻¹)).subst
    (pyramidZTerm p)

@[simp]
theorem constantCoeff_repairedBinomialFactor {n : ℕ}
    (p : {v : Fin (n + 1) → ℕ // v ∈ PosNonnegStrictPyramid n ∧ IsNatVPV v}) :
    PowerSeries.constantCoeff (repairedBinomialFactor p) = 1 := by
  have hsub : PowerSeries.HasSubst (-pyramidZTerm p) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [repairedBinomialFactor, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_subst' hsub, finsum_eq_single _ 0]
  · simp
  · intro d hd
    have h0 : PowerSeries.coeff 0 ((-pyramidZTerm p) ^ d) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, map_neg,
        constantCoeff_pyramidZTerm, neg_zero, zero_pow hd]
    simp [h0]

private lemma logOf_repairedBinomialFactor {n : ℕ}
    (p : {v : Fin (n + 1) → ℕ // v ∈ PosNonnegStrictPyramid n ∧ IsNatVPV v}) :
    PowerSeries.logOf (repairedBinomialFactor p) =
      PowerSeries.mk fun k ↦ if k = 0 then 0 else
        (if p.1 (Fin.last n) ∣ k then
          (k : ℚ)⁻¹ • (MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦
              (k / p.1 (Fin.last n)) * p.1 i.castSucc) (1 : ℚ))
        else 0) := by
  have hlog := logOf_binomialSeries_subst (A := MvPolynomial (Fin n) ℚ)
    (u := -pyramidZTerm p) (by simp) (-(p.1 (Fin.last n) : ℚ)⁻¹)
  change PowerSeries.logOf (repairedBinomialFactor p) = _ at hlog
  let b := p.1 (Fin.last n)
  have hb : 0 < b := p.2.1.2
  let m : MvPolynomial (Fin n) ℚ := MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ p.1 i.castSucc) 1
  have hlog1 : PowerSeries.logOf (1 + (-pyramidZTerm p)) =
      PowerSeries.mk fun j ↦ if j = 0 then 0 else
        (if b ∣ j then -((j / b : ℕ) : ℚ)⁻¹ • m ^ (j / b) else 0) := by
    have h1 : (1 + (-pyramidZTerm p) : (MvPolynomial (Fin n) ℚ)⟦X⟧) =
        (1 - PowerSeries.C m * PowerSeries.X).subst (PowerSeries.X ^ b) := by
      have hxsub := PowerSeries.HasSubst.X_pow (R := MvPolynomial (Fin n) ℚ) hb.ne'
      have hC : PowerSeries.subst (PowerSeries.X ^ b) (PowerSeries.C m) = PowerSeries.C m := by
        rw [← PowerSeries.coe_substAlgHom hxsub]; exact (PowerSeries.substAlgHom hxsub).commutes m
      rw [PowerSeries.subst_sub hxsub, ← PowerSeries.coe_substAlgHom hxsub, map_one, map_mul,
        PowerSeries.coe_substAlgHom, hC, PowerSeries.subst_X hxsub]
      simp [pyramidZTerm, m, b, sub_eq_add_neg]
    have hlog_lin := PowerSeries.logOf_one_sub_C_mul_X m
    have hsubst_log : PowerSeries.logOf ((1 - PowerSeries.C m * PowerSeries.X).subst
        (PowerSeries.X ^ b : (MvPolynomial (Fin n) ℚ)⟦X⟧)) =
        (PowerSeries.logOf (1 - PowerSeries.C m * PowerSeries.X)).subst
          (PowerSeries.X ^ b : (MvPolynomial (Fin n) ℚ)⟦X⟧) := by
      have : HasUniqueDiv (MvPolynomial (Fin n) ℚ) := HasUniqueDiv.of_module_rat _
      have hxsub := PowerSeries.HasSubst.X_pow (R := MvPolynomial (Fin n) ℚ) hb.ne'
      have hsx : PowerSeries.constantCoeff (PowerSeries.X ^ b : (MvPolynomial (Fin n) ℚ)⟦X⟧) = 0 :=
        by simp [zero_pow hb.ne']
      rw [PowerSeries.logOf_eq, PowerSeries.logOf_eq]
      have h1' : (1 - PowerSeries.C m * PowerSeries.X).subst (PowerSeries.X ^ b) -
            (1 : (MvPolynomial (Fin n) ℚ)⟦X⟧) =
          ((1 - PowerSeries.C m * PowerSeries.X : (MvPolynomial (Fin n) ℚ)⟦X⟧) -
            (1 : (MvPolynomial (Fin n) ℚ)⟦X⟧)).subst (PowerSeries.X ^ b) := by
        simp only [← PowerSeries.coe_substAlgHom hxsub, map_sub, map_one]
      rw [h1', ← PowerSeries.subst_comp_subst_apply
        (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)) hxsub]
    rw [h1, hsubst_log, hlog_lin]; ext j
    rw [PowerSeries.coeff_subst_X_pow hb.ne', PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · simp only [hj0, ↓reduceIte]; split_ifs with hbj
      · simp [Algebra.smul_def, map_neg]
      · simp
  rw [hlog, hlog1]; ext k
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  split_ifs with hk0 hbk
  · subst hk0; simp
  · have hpow : m ^ (k / b) = MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ (k / b) * p.1 i.castSucc) (1 : ℚ) := by
      have hlin : (k / b) • (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ p.1 i.castSucc) =
          Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ (k / b) * p.1 i.castSucc := by
        ext i; simp [smul_eq_mul]
      rw [← hlin]; simp [m, MvPolynomial.monomial_pow, one_pow]
    have hmul : (-(b : ℚ)⁻¹) * (-((k / b : ℕ) : ℚ)⁻¹) = (k : ℚ)⁻¹ := by
      have hkb : (b : ℚ) * ((k / b : ℕ) : ℚ) = (k : ℚ) := by
        norm_cast; exact Nat.mul_div_cancel' hbk
      rw [neg_mul_neg, ← mul_inv, hkb]
    rw [hpow, smul_smul, hmul]
  · simp

private noncomputable def pyramidRayFinset (n N : ℕ) :
    Finset {v : Fin (n + 1) → ℕ // v ∈ PosNonnegStrictPyramid n ∧ IsNatVPV v} := by
  classical
  exact ((Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).attach).filterMap
    (fun v ↦ if h : (fun i ↦ (v.1 i).1) ∈ PosNonnegStrictPyramid n ∧
        IsNatVPV (fun i ↦ (v.1 i).1) then some ⟨fun i ↦ (v.1 i).1, h⟩ else none)
    (fun _ _ _ h1 h2 ↦ by
      split_ifs at h1 <;> simp at h1; split_ifs at h2 <;> simp at h2
      have h12 := congrArg Subtype.val (h1.trans h2.symm)
      apply Subtype.ext; funext i; exact Fin.ext (congrFun h12 i))

private lemma mem_pyramidRayFinset {n N : ℕ}
    {p : {v : Fin (n + 1) → ℕ // v ∈ PosNonnegStrictPyramid n ∧ IsNatVPV v}} :
    p ∈ pyramidRayFinset n N ↔ p.1 (Fin.last n) ≤ N := by
  classical
  dsimp only [pyramidRayFinset]; rw [Finset.mem_filterMap]
  constructor
  · rintro ⟨q, _, hq⟩; split_ifs at hq with hh; simp only [Option.some.injEq] at hq
    subst hq; exact Nat.lt_succ_iff.mp (q.1 (Fin.last n)).2
  · intro hp
    have hle : ∀ i : Fin (n + 1), p.1 i < N + 1 := fun i ↦
      Fin.lastCases (Nat.lt_succ_of_le hp)
        (fun j ↦ Nat.lt_succ_of_lt ((p.2.1.1 j).trans_le hp)) i
    refine ⟨⟨fun i ↦ ⟨p.1 i, hle i⟩, Finset.mem_univ _⟩, Finset.mem_attach _ _, ?_⟩
    rw [dite_eq_left p.2]

private lemma coeff_pow_eq_of_coeff_le {A : Type*} [CommRing A] {L₁ L₂ : A⟦X⟧}
    (h1 : PowerSeries.constantCoeff L₁ = 0) (h2 : PowerSeries.constantCoeff L₂ = 0) {k : ℕ}
    (hle : ∀ m ≤ k, PowerSeries.coeff m L₁ = PowerSeries.coeff m L₂) (d : ℕ) :
    (∀ m ≤ k, PowerSeries.coeff m (L₁ ^ d) = PowerSeries.coeff m (L₂ ^ d)) ∧
      (k < d → PowerSeries.coeff k (L₁ ^ d) = 0 ∧ PowerSeries.coeff k (L₂ ^ d) = 0) := by
  have hdvd : ∀ (L : A⟦X⟧) (m : ℕ), PowerSeries.constantCoeff L = 0 →
      ∀ j < m, PowerSeries.coeff j (L ^ m) = 0 := fun L m hL ↦ PowerSeries.X_pow_dvd_iff.mp
        (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr (by simpa using hL)) m)
  constructor
  · induction d with
    | zero => intro m _; simp
    | succ d ih =>
      intro m hm; rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have hab' : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
      rw [ih ab.1 (by omega), hle ab.2 (by omega)]
  · intro hk; exact ⟨hdvd L₁ d h1 k hk, hdvd L₂ d h2 k hk⟩

private lemma coeff_subst_exp_eq_of_coeff_le {A : Type*} [CommRing A] [Algebra ℚ A]
    {L₁ L₂ : A⟦X⟧} (h1 : PowerSeries.constantCoeff L₁ = 0)
    (h2 : PowerSeries.constantCoeff L₂ = 0) {k : ℕ}
    (hle : ∀ m ≤ k, PowerSeries.coeff m L₁ = PowerSeries.coeff m L₂) :
    PowerSeries.coeff k ((PowerSeries.exp A).subst L₁) =
      PowerSeries.coeff k ((PowerSeries.exp A).subst L₂) := by
  have hs1 : PowerSeries.HasSubst L₁ := PowerSeries.HasSubst.of_constantCoeff_zero' h1
  have hs2 : PowerSeries.HasSubst L₂ := PowerSeries.HasSubst.of_constantCoeff_zero' h2
  rw [PowerSeries.coeff_subst' hs1, PowerSeries.coeff_subst' hs2,
    finsum_eq_sum_of_support_subset (s := Finset.range (k + 1)),
    finsum_eq_sum_of_support_subset (s := Finset.range (k + 1))]
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [(coeff_pow_eq_of_coeff_le h1 h2 hle d).1 k le_rfl]
  · intro d hd; simp only [Finset.coe_range, Set.mem_Iio]; by_contra! hk
    simp only [Function.mem_support, ne_eq] at hd
    exact hd (by rw [(coeff_pow_eq_of_coeff_le h1 h2 hle d).2 (by omega) |>.2, smul_zero])
  · intro d hd; simp only [Finset.coe_range, Set.mem_Iio]; by_contra! hk
    simp only [Function.mem_support, ne_eq] at hd
    exact hd (by rw [(coeff_pow_eq_of_coeff_le h1 h2 hle d).2 (by omega) |>.1, smul_zero])

private lemma prod_univ_range_eq_sum_monomial (n m : ℕ) :
    (∏ i : Fin n, ∑ j ∈ Finset.range (m + 1), (MvPolynomial.X i : MvPolynomial (Fin n) ℚ) ^ j) =
      ∑ g : Fin n → Fin (m + 1),
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (g i).1) (1 : ℚ) := by
  rw [Finset.prod_univ_sum]
  refine Finset.sum_bij (fun f hf i ↦ ⟨f i, Finset.mem_range.mp (Fintype.mem_piFinset.mp hf i)⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro f₁ _ f₂ _ heq; ext i; exact congrArg (fun g : Fin n → Fin (m + 1) ↦ (g i).1) heq
  · intro g _
    refine ⟨fun i ↦ (g i).1, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (g i).2, rfl⟩
  · intro f _
    have hprod : ∀ t : Finset (Fin n),
        (∏ i ∈ t, (MvPolynomial.X i : MvPolynomial (Fin n) ℚ) ^ f i) =
          MvPolynomial.monomial (∑ i ∈ t, Finsupp.single i (f i)) (1 : ℚ) := fun t ↦ by
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, MvPolynomial.X_pow_eq_monomial, ih,
          MvPolynomial.monomial_mul_monomial, one_mul]
    have heval : ∀ (t : Finset (Fin n)) (j : Fin n),
        (∑ i ∈ t, Finsupp.single i (f i)) j = if j ∈ t then f j else 0 := fun t j ↦ by
      classical induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
        by_cases hja : a = j
        · subst hja; simp [Finset.mem_insert, ha]
        · simp [hja, Ne.symm hja, Finset.mem_insert]
    rw [hprod Finset.univ, show (∑ i : Fin n, Finsupp.single i (f i)) =
      Finsupp.equivFunOnFinite.symm fun i ↦ f i from by ext j; simpa using heval Finset.univ j]

/-- **Main formal Section 1 product theorem (`\eqref{21.21i}`–`\eqref{21.23i}`, all dimensions)**:
over the discrete topology on `MvPolynomial (Fin n) ℚ`, the infinite product of
`repairedBinomialFactor` over all primitive VPVs in `PosNonnegStrictPyramid n` converges formally
to `campbellExpSeries (hyperpyramidPolyKernel n)`. -/
theorem hasProd_repairedBinomial_eq_campbellExpSeries (n : ℕ) :
    let _ : TopologicalSpace (MvPolynomial (Fin n) ℚ) := ⊥
    let _ : TopologicalSpace ((MvPolynomial (Fin n) ℚ)⟦X⟧) :=
      PowerSeries.WithPiTopology.instTopologicalSpace (MvPolynomial (Fin n) ℚ)
    HasProd (repairedBinomialFactor (n := n))
      (campbellExpSeries (hyperpyramidPolyKernel n)) := by
  let _ : TopologicalSpace (MvPolynomial (Fin n) ℚ) := ⊥
  have _ : DiscreteTopology (MvPolynomial (Fin n) ℚ) := ⟨rfl⟩
  let _ : TopologicalSpace ((MvPolynomial (Fin n) ℚ)⟦X⟧) :=
    PowerSeries.WithPiTopology.instTopologicalSpace (MvPolynomial (Fin n) ℚ)
  change Filter.Tendsto (fun s : Finset _ ↦ ∏ p ∈ s, repairedBinomialFactor p)
    Filter.atTop (𝓝 (campbellExpSeries (hyperpyramidPolyKernel n)))
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]; intro k
  rw [nhds_discrete, Filter.tendsto_pure, Filter.eventually_atTop]
  refine ⟨pyramidRayFinset n k, fun s hs ↦ ?_⟩
  let P : (MvPolynomial (Fin n) ℚ)⟦X⟧ := ∏ p ∈ s, repairedBinomialFactor p
  have hP1 : PowerSeries.constantCoeff P = 1 := by
    simp only [P, map_prod, constantCoeff_repairedBinomialFactor, Finset.prod_const_one]
  have hlogP : PowerSeries.logOf P =
      ∑ p ∈ s, PowerSeries.logOf (repairedBinomialFactor p) := by
    dsimp only [P]; clear hs hP1 P; induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      have ht1 : PowerSeries.constantCoeff (∏ p ∈ t, repairedBinomialFactor p) = 1 := by
        simp only [map_prod, constantCoeff_repairedBinomialFactor, Finset.prod_const_one]
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        PowerSeries.logOf_mul (constantCoeff_repairedBinomialFactor a) ht1, ih]
  let L₁ := PowerSeries.logOf P
  let L₂ := campbellLogSeries (hyperpyramidPolyKernel n)
  have hL_coeff : ∀ m ≤ k, PowerSeries.coeff m L₁ = PowerSeries.coeff m L₂ := fun m hm ↦ by
    cases m with
    | zero =>
      simp only [L₁, L₂, PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.constantCoeff_logOf hP1, constantCoeff_campbellLogSeries]
    | succ m =>
      have hm1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
      simp only [L₁, hlogP, map_sum, logOf_repairedBinomialFactor, PowerSeries.coeff_mk,
        ite_eq_right hm1, L₂, coeff_campbellLogSeries]
      rw [hyperpyramidPolyKernel_succ, prod_univ_range_eq_sum_monomial, Finset.smul_sum]
      have hfilt : (∑ x ∈ s, if x.1 (Fin.last n) ∣ m + 1 then
          ((m + 1 : ℕ) : ℚ)⁻¹ • MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦
            ((m + 1) / x.1 (Fin.last n)) * x.1 i.castSucc) (1 : ℚ) else 0) =
          ∑ x ∈ s.filter (fun p ↦ p.1 (Fin.last n) ∣ m + 1),
            ((m + 1 : ℕ) : ℚ)⁻¹ • MvPolynomial.monomial
              (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦
                ((m + 1) / x.1 (Fin.last n)) * x.1 i.castSucc) (1 : ℚ) :=
        (Finset.sum_filter _ _).symm
      rw [hfilt]
      refine Finset.sum_bij'
        (fun p hp ↦ fun i : Fin n ↦
          ⟨((m + 1) / p.1 (Fin.last n)) * p.1 i.castSucc, by
            have hdiv : p.1 (Fin.last n) ∣ m + 1 := (Finset.mem_filter.mp hp).2
            have hdpos : 0 < (m + 1) / p.1 (Fin.last n) :=
              Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) hdiv) p.2.1.2
            exact (Nat.mul_lt_mul_of_pos_left (p.2.1.1 i) hdpos).trans_eq
              (Nat.div_mul_cancel hdiv)⟩)
        (fun g _ ↦ (posNonnegStrictPyramidFactorEquiv n
          ⟨Fin.snoc (fun i ↦ (g i).1) (m + 1), ⟨fun i ↦ by simpa using (g i).2, by simp⟩⟩).1)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun g _ ↦ by
          let x : {v : Fin (n + 1) → ℕ // v ∈ PosNonnegStrictPyramid n} :=
            ⟨Fin.snoc (fun i ↦ (g i).1) (m + 1), ⟨fun i ↦ by simpa using (g i).2, by simp⟩⟩
          let f := posNonnegStrictPyramidFactorEquiv n x
          have hlast : f.2.1 * f.1.1 (Fin.last n) = m + 1 := by
            simpa [f, posNonnegStrictPyramidFactorEquiv_apply_snd_coe,
              posNonnegStrictPyramidFactorEquiv_apply_fst_coe, x] using
              Nat.mul_div_cancel' (natTupleGcd_dvd x.1 (Fin.last n))
          have hdvd : f.1.1 (Fin.last n) ∣ m + 1 := ⟨f.2.1, by rw [mul_comm, hlast]⟩
          exact Finset.mem_filter.mpr
            ⟨hs (mem_pyramidRayFinset.mpr ((Nat.le_of_dvd (Nat.succ_pos m) hdvd).trans hm)), hdvd⟩)
        (fun p hp ↦ by
          have hdiv : p.1 (Fin.last n) ∣ m + 1 := (Finset.mem_filter.mp hp).2
          let d := (m + 1) / p.1 (Fin.last n)
          have hdpos : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) hdiv) p.2.1.2
          have heq : (⟨Fin.snoc (fun i ↦ d * p.1 i.castSucc) (m + 1),
              ⟨fun i ↦ by
                have hlt := p.2.1.1 i
                simpa using Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left hlt hdpos)
                  (Nat.div_mul_cancel hdiv), by simp⟩⟩ :
              {v : Fin (n + 1) → ℕ // v ∈ PosNonnegStrictPyramid n}) =
              (posNonnegStrictPyramidFactorEquiv n).symm (p, ⟨d, hdpos⟩) := by
            apply Subtype.ext; ext j; refine Fin.lastCases ?_ (fun i ↦ by simp) j
            simpa [d] using (Nat.div_mul_cancel hdiv).symm
          exact (congrArg (fun z ↦ (posNonnegStrictPyramidFactorEquiv n z).1) heq).trans
            (congrArg Prod.fst ((posNonnegStrictPyramidFactorEquiv n).right_inv (p, ⟨d, hdpos⟩))))
        (fun g _ ↦ by
          let x : {v : Fin (n + 1) → ℕ // v ∈ PosNonnegStrictPyramid n} :=
            ⟨Fin.snoc (fun i ↦ (g i).1) (m + 1), ⟨fun i ↦ by simpa using (g i).2, by simp⟩⟩
          let f := posNonnegStrictPyramidFactorEquiv n x
          have hlast : f.2.1 * f.1.1 (Fin.last n) = m + 1 := by
            simpa [f, posNonnegStrictPyramidFactorEquiv_apply_snd_coe,
              posNonnegStrictPyramidFactorEquiv_apply_fst_coe, x] using
              Nat.mul_div_cancel' (natTupleGcd_dvd x.1 (Fin.last n))
          have hdiv_eq : (m + 1) / f.1.1 (Fin.last n) = f.2.1 := by
            rw [← hlast, Nat.mul_div_cancel _ f.1.2.1.2]
          ext i; dsimp only; rw [hdiv_eq]
          simpa [f, posNonnegStrictPyramidFactorEquiv_apply_snd_coe,
            posNonnegStrictPyramidFactorEquiv_apply_fst_coe, x] using
            Nat.mul_div_cancel' (natTupleGcd_dvd x.1 i.castSucc))
        (fun _ _ ↦ rfl)
  have hP_exp : P = (PowerSeries.exp (MvPolynomial (Fin n) ℚ)).subst L₁ :=
    (PowerSeries.subst_exp_logOf hP1).symm
  have hG_exp : campbellExpSeries (hyperpyramidPolyKernel n) =
      (PowerSeries.exp (MvPolynomial (Fin n) ℚ)).subst L₂ := rfl
  change PowerSeries.coeff k P = PowerSeries.coeff k (campbellExpSeries (hyperpyramidPolyKernel n))
  rw [hP_exp, hG_exp]
  exact coeff_subst_exp_eq_of_coeff_le
    (PowerSeries.constantCoeff_logOf hP1) (constantCoeff_campbellLogSeries _) hL_coeff

/-- **Pyramid support property (`\eqref{21.21i}`–`\eqref{21.23i}`)**: every nonzero monomial
`x^e z^k` appearing in `campbellExpSeries (hyperpyramidPolyKernel n)` has constant term `1` at
`k = 0` and satisfies `∀ i : Fin n, e i < k` whenever `1 ≤ k`. -/
theorem support_campbellExpSeries_hyperpyramid (n k : ℕ) (e : Fin n →₀ ℕ) :
    (k = 0 → (PowerSeries.coeff 0 (campbellExpSeries (hyperpyramidPolyKernel n))).coeff e =
        if e = 0 then 1 else 0) ∧
    (1 ≤ k → ((PowerSeries.coeff k (campbellExpSeries (hyperpyramidPolyKernel n))).coeff e ≠ 0) →
        ∀ i : Fin n, e i < k) := by
  constructor
  · rintro rfl
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_campbellExpSeries]
    by_cases he : e = 0
    · subst he; simp
    · simp [he, MvPolynomial.coeff_one, Ne.symm he]
  · intro hk hne i
    have hprod := hasProd_repairedBinomial_eq_campbellExpSeries n
    let _ : TopologicalSpace (MvPolynomial (Fin n) ℚ) := ⊥
    have _ : DiscreteTopology (MvPolynomial (Fin n) ℚ) := ⟨rfl⟩
    let _ : TopologicalSpace ((MvPolynomial (Fin n) ℚ)⟦X⟧) :=
      PowerSeries.WithPiTopology.instTopologicalSpace (MvPolynomial (Fin n) ℚ)
    change Filter.Tendsto (fun s : Finset _ ↦ ∏ p ∈ s, repairedBinomialFactor p)
      Filter.atTop (𝓝 (campbellExpSeries (hyperpyramidPolyKernel n))) at hprod
    rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at hprod
    have hev := Filter.eventually_atTop.mp ((hprod k)
      ((isOpen_discrete
        {PowerSeries.coeff k (campbellExpSeries (hyperpyramidPolyKernel n))}).mem_nhds rfl))
    obtain ⟨s, hs⟩ := hev
    have hcs := hs s le_rfl
    change PowerSeries.coeff k (∏ p ∈ s, repairedBinomialFactor p) =
      PowerSeries.coeff k (campbellExpSeries (hyperpyramidPolyKernel n)) at hcs
    rw [← hcs] at hne
    have hterm_supp : ∀ p : {v : Fin (n + 1) → ℕ // v ∈ PosNonnegStrictPyramid n ∧ IsNatVPV v},
        ∀ m : ℕ, ∀ f : Fin n →₀ ℕ,
          (PowerSeries.coeff m (repairedBinomialFactor p)).coeff f ≠ 0 →
            (m = 0 ∧ f = 0) ∨ (1 ≤ m ∧ f i < m) := by
      intro p m f hfn
      rw [repairedBinomialFactor] at hfn
      have hsub : PowerSeries.HasSubst (-pyramidZTerm p) :=
        PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
      rw [PowerSeries.coeff_subst' hsub, finsum_eq_sum_of_support_subset
        (s := Finset.range (m + 1))] at hfn
      · simp only [PowerSeries.binomialSeries_coeff, smul_assoc, one_smul,
          MvPolynomial.coeff_sum] at hfn
        have hex : ∃ d ∈ Finset.range (m + 1),
            (Ring.choose (-(p.1 (Fin.last n) : ℚ)⁻¹) d •
              PowerSeries.coeff m ((-pyramidZTerm p) ^ d)).coeff f ≠ 0 := by
          by_contra! h0; exact hfn (Finset.sum_eq_zero h0)
        obtain ⟨d, _, hd⟩ := hex
        rcases d with _ | d
        · simp only [pow_zero, Ring.choose_zero_right, one_smul, PowerSeries.coeff_one] at hd
          split_ifs at hd with hm0
          · subst hm0; by_cases hf0 : f = 0
            · exact Or.inl ⟨rfl, hf0⟩
            · simp [MvPolynomial.coeff_one, Ne.symm hf0] at hd
          · simp at hd
        · have hlin : (d + 1) • (Finsupp.equivFunOnFinite.symm fun j : Fin n ↦ p.1 j.castSucc) =
              Finsupp.equivFunOnFinite.symm fun j : Fin n ↦ (d + 1) * p.1 j.castSucc := by
            ext j; simp [smul_eq_mul]
          have hpow : (-pyramidZTerm p) ^ (d + 1) =
              PowerSeries.C (MvPolynomial.monomial
                (Finsupp.equivFunOnFinite.symm fun j : Fin n ↦ (d + 1) * p.1 j.castSucc)
                ((-1 : ℚ) ^ (d + 1))) * PowerSeries.X ^ ((d + 1) * p.1 (Fin.last n)) := by
            rw [neg_eq_neg_one_mul, mul_pow, pyramidZTerm, mul_pow, ← map_pow PowerSeries.C,
              ← pow_mul, MvPolynomial.monomial_pow, one_pow, hlin, mul_comm (p.1 (Fin.last n)) _,
              ← mul_assoc]
            congr 1
            have hneg1 : (-1 : (MvPolynomial (Fin n) ℚ)⟦X⟧) ^ (d + 1) =
                PowerSeries.C (MvPolynomial.C ((-1 : ℚ) ^ (d + 1))) := by
              rw [← map_one PowerSeries.C, ← map_neg, ← map_pow, ← MvPolynomial.C_1,
                ← map_neg, ← map_pow]
            rw [hneg1, ← map_mul, ← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial,
              smul_eq_mul, mul_one]
          rw [hpow, PowerSeries.coeff_C_mul_X_pow] at hd
          split_ifs at hd with hm_eq
          · simp only [MvPolynomial.coeff_smul, ne_eq] at hd
            have hcoeff : f = Finsupp.equivFunOnFinite.symm
                fun j : Fin n ↦ (d + 1) * p.1 j.castSucc := by
              by_contra hne_f; apply hd; simp [MvPolynomial.coeff_monomial, Ne.symm hne_f]
            right
            refine ⟨by rw [hm_eq]; exact Nat.mul_pos (Nat.succ_pos d) p.2.1.2, ?_⟩
            rw [hcoeff]; simp only [Finsupp.equivFunOnFinite_symm_apply_apply]; rw [hm_eq]
            exact Nat.mul_lt_mul_of_pos_left (p.2.1.1 i) (Nat.succ_pos d)
          · simp at hd
      · intro d hd
        simp only [Finset.coe_range, Set.mem_Iio]; by_contra! hm
        have hX : PowerSeries.X ^ d ∣ (-pyramidZTerm p) ^ d :=
          pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr (by simp)) d
        simp only [Function.mem_support, ne_eq] at hd
        exact hd (by rw [PowerSeries.X_pow_dvd_iff.mp hX m (by omega), smul_zero])
    have hprod_supp : ∀ t : Finset _, ∀ m : ℕ, ∀ f : Fin n →₀ ℕ,
        (PowerSeries.coeff m (∏ p ∈ t, repairedBinomialFactor p)).coeff f ≠ 0 →
          (m = 0 ∧ f = 0) ∨ (1 ≤ m ∧ f i < m) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro m f hf; simp only [Finset.prod_empty, PowerSeries.coeff_one] at hf
        split_ifs at hf with hm0
        · subst hm0; by_cases hf0 : f = 0
          · exact Or.inl ⟨rfl, hf0⟩
          · simp [MvPolynomial.coeff_one, Ne.symm hf0] at hf
        · simp at hf
      | insert a t ha ih =>
        intro m f hf
        rw [Finset.prod_insert ha, PowerSeries.coeff_mul, MvPolynomial.coeff_sum] at hf
        have hex : ∃ ab ∈ Finset.antidiagonal m,
            ((PowerSeries.coeff ab.1 (repairedBinomialFactor a)) *
              (PowerSeries.coeff ab.2 (∏ p ∈ t, repairedBinomialFactor p))).coeff f ≠ 0 := by
          by_contra! h0; exact hf (Finset.sum_eq_zero h0)
        obtain ⟨⟨m₁, m₂⟩, hm_eq, hmul⟩ := hex
        rw [Finset.mem_antidiagonal] at hm_eq; rw [MvPolynomial.coeff_mul] at hmul
        have hex2 : ∃ fg ∈ Finset.antidiagonal f,
            (PowerSeries.coeff m₁ (repairedBinomialFactor a)).coeff fg.1 *
              (PowerSeries.coeff m₂ (∏ p ∈ t, repairedBinomialFactor p)).coeff fg.2 ≠ 0 := by
          by_contra! h0; exact hmul (Finset.sum_eq_zero h0)
        obtain ⟨⟨f₁, f₂⟩, hf_eq, hmul2⟩ := hex2
        rw [Finset.mem_antidiagonal] at hf_eq
        have h1 := hterm_supp a m₁ f₁ (left_ne_zero_of_mul hmul2)
        have h2 := ih m₂ f₂ (right_ne_zero_of_mul hmul2)
        have hfi : f i = f₁ i + f₂ i := by rw [← hf_eq, Finsupp.add_apply]
        have hz0 : (0 : Fin n →₀ ℕ) i = 0 := rfl
        rcases h1 with ⟨rfl, rfl⟩ | ⟨hm1, hf1⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨hm2, hf2⟩
        · exact Or.inl ⟨hm_eq.symm, by simpa using hf_eq.symm⟩
        · exact Or.inr ⟨by omega, by rw [hfi, hz0]; omega⟩
        · exact Or.inr ⟨by omega, by rw [hfi, hz0]; omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
    rcases hprod_supp s k e hne with ⟨rfl, _⟩ | ⟨_, hi⟩
    · omega
    · exact hi

/-- **Section 1 (`\eqref{21.21i}`, repaired 2D product)**: formal `HasProd` of
`(1 - y^a z^b)^{-1/b}` over `{0 ≤ a < b, gcd(a, b) = 1}` equals
`campbellExpSeries (hyperpyramidPolyKernel 1)`, whose `z^b` polynomial coefficients are supported
on `a < b` (plus `1` at degree `0`). -/
theorem hasProd_repaired21_21i :
    let _ : TopologicalSpace (MvPolynomial (Fin 1) ℚ) := ⊥
    let _ : TopologicalSpace ((MvPolynomial (Fin 1) ℚ)⟦X⟧) :=
      PowerSeries.WithPiTopology.instTopologicalSpace (MvPolynomial (Fin 1) ℚ)
    HasProd (repairedBinomialFactor (n := 1))
      (campbellExpSeries (hyperpyramidPolyKernel 1)) :=
  hasProd_repairedBinomial_eq_campbellExpSeries 1

/-- **Section 1 (`\eqref{21.22i}`, repaired 3D product)**: formal `HasProd` of
`(1 - x^a y^b z^c)^{-1/c}` over `{0 ≤ a, b < c, gcd(a, b, c) = 1}` equals
`campbellExpSeries (hyperpyramidPolyKernel 2)`. -/
theorem hasProd_repaired21_22i :
    let _ : TopologicalSpace (MvPolynomial (Fin 2) ℚ) := ⊥
    let _ : TopologicalSpace ((MvPolynomial (Fin 2) ℚ)⟦X⟧) :=
      PowerSeries.WithPiTopology.instTopologicalSpace (MvPolynomial (Fin 2) ℚ)
    HasProd (repairedBinomialFactor (n := 2))
      (campbellExpSeries (hyperpyramidPolyKernel 2)) :=
  hasProd_repairedBinomial_eq_campbellExpSeries 2

/-- **Section 1 (`\eqref{21.23i}`, repaired 4D product)**: formal `HasProd` of
`(1 - w^a x^b y^c z^d)^{-1/d}` over `{0 ≤ a, b, c < d, gcd(a, b, c, d) = 1}` equals
`campbellExpSeries (hyperpyramidPolyKernel 3)`. -/
theorem hasProd_repaired21_23i :
    let _ : TopologicalSpace (MvPolynomial (Fin 3) ℚ) := ⊥
    let _ : TopologicalSpace ((MvPolynomial (Fin 3) ℚ)⟦X⟧) :=
      PowerSeries.WithPiTopology.instTopologicalSpace (MvPolynomial (Fin 3) ℚ)
    HasProd (repairedBinomialFactor (n := 3))
      (campbellExpSeries (hyperpyramidPolyKernel 3)) :=
  hasProd_repairedBinomial_eq_campbellExpSeries 3

/-- Unit `z`-axis visible point vector `(0, ..., 0, 1)` in `PosNonnegStrictPyramid n`. -/
@[expose] def axisUnitVPV (n : ℕ) :
    {v : Fin (n + 1) → ℕ // v ∈ PosNonnegStrictPyramid n ∧ IsNatVPV v} :=
  ⟨Fin.snoc 0 1,
    ⟨mem_posNonnegStrictPyramid_iff.mpr ⟨fun i ↦ by simp, by simp⟩,
      (isNatVPV_def _).mpr (by simp [natTupleGcd_snoc])⟩⟩

/-- **Section 1 (`\eqref{21.21i}`–`\eqref{21.23i}`) literal discrepancy witness**: setting the
non-`z` variables to `0` maps every finite product of the printed `(1 + m)^{1/d}` factors
(containing `axisUnitVPV n`) to `1 + Z`, whose `Z^2` coefficient is `0`, whereas the true
`\eqref{21.17i}`–`\eqref{21.19i}` product at `Z^2` has `y^0 z^2` (resp. `z^2`) coefficient `1`. -/
theorem printed_binomial_z_sq_discrepancy (n : ℕ)
    (s : Finset {v : Fin (n + 1) → ℕ // v ∈ PosNonnegStrictPyramid n ∧ IsNatVPV v})
    (hs : axisUnitVPV n ∈ s) :
    PowerSeries.coeff 2
        ((∏ p ∈ s, printedBinomialFactor p).map (MvPolynomial.eval (0 : Fin n → ℚ))) = 0 ∧
      MvPolynomial.eval (0 : Fin n → ℚ)
        (PowerSeries.coeff 2 (campbellExpSeries (hyperpyramidPolyKernel n))) = 1 := by
  have heval_p : ∀ p : {v : Fin (n + 1) → ℕ // v ∈ PosNonnegStrictPyramid n ∧ IsNatVPV v},
      (printedBinomialFactor p).map (MvPolynomial.eval (0 : Fin n → ℚ)) =
        if p = axisUnitVPV n then 1 + PowerSeries.X else 1 := fun p ↦ by
    by_cases hp : p = axisUnitVPV n
    · subst hp; rw [ite_eq_left rfl, printedBinomialFactor]
      have h0 : (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦
          (axisUnitVPV n).1 i.castSucc) = 0 := by ext i; simp [axisUnitVPV]
      have hz0 : pyramidZTerm (axisUnitVPV n) = PowerSeries.X := by
        rw [pyramidZTerm, h0]; simp [axisUnitVPV]
      have h1 : ((axisUnitVPV n).1 (Fin.last n) : ℚ)⁻¹ = 1 := by simp [axisUnitVPV]
      have hXsub : PowerSeries.HasSubst (PowerSeries.X : (MvPolynomial (Fin n) ℚ)⟦X⟧) :=
        PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
      rw [hz0, h1, show (1 : ℚ) = ((1 : ℕ) : ℚ) from rfl, PowerSeries.binomialSeries_nat 1,
        pow_one, PowerSeries.subst_add hXsub, ← PowerSeries.coe_substAlgHom hXsub, map_one,
        PowerSeries.coe_substAlgHom, PowerSeries.subst_X hXsub]
      simp [map_add]
    · rw [ite_eq_right hp]
      have hex : ∃ i : Fin n, 1 ≤ p.1 i.castSucc := by
        by_contra! hall; apply hp; apply Subtype.ext; ext j
        refine Fin.lastCases ?_ (fun i ↦ by simp [axisUnitVPV, Nat.lt_one_iff.mp (hall i)]) j
        have hgcd : natTupleGcd p.1 = 1 := p.2.2
        have hsnoc : p.1 = Fin.snoc (fun i : Fin n ↦ p.1 i.castSucc) (p.1 (Fin.last n)) := by
          ext k; refine Fin.lastCases (by simp) (fun i ↦ by simp) k
        have hinit0 : (fun i : Fin n ↦ p.1 i.castSucc) = 0 := by
          ext i; exact Nat.lt_one_iff.mp (hall i)
        rw [hsnoc, hinit0] at hgcd
        simp [axisUnitVPV, show p.1 (Fin.last n) = 1 from by simpa [natTupleGcd_snoc] using hgcd]
      obtain ⟨i₀, hi₀⟩ := hex
      let e := Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ p.1 i.castSucc
      have he_ne : e i₀ ≠ 0 := by simp [e]; omega
      have hm0 : MvPolynomial.eval (0 : Fin n → ℚ) (MvPolynomial.monomial e (1 : ℚ)) = 0 := by
        rw [MvPolynomial.eval_monomial, one_mul]
        exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr he_ne) (by simp [zero_pow he_ne])
      have hz_map : (pyramidZTerm p).map (MvPolynomial.eval (0 : Fin n → ℚ)) = 0 := by
        rw [pyramidZTerm, map_mul, PowerSeries.map_C, hm0, map_zero, zero_mul]
      rw [printedBinomialFactor]
      have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp :
        PowerSeries.constantCoeff (pyramidZTerm p) = 0)
      ext m
      have hpow0 : ∀ d : ℕ, d ≠ 0 →
          MvPolynomial.eval (0 : Fin n → ℚ) (PowerSeries.coeff m ((pyramidZTerm p) ^ d)) = 0 :=
        fun d hd ↦ by
          have := congrArg (PowerSeries.coeff m)
            (show (PowerSeries.map (MvPolynomial.eval (0 : Fin n → ℚ))) ((pyramidZTerm p) ^ d) =
              0 by rw [map_pow, hz_map, zero_pow hd])
          rw [PowerSeries.coeff_map] at this; exact this
      rw [PowerSeries.coeff_map, PowerSeries.coeff_subst' hsub,
        finsum_eq_sum_of_support_subset _ (s := Finset.range (m + 1)) (fun d hd ↦ by
          simp only [Finset.coe_range, Set.mem_Iio]; by_contra! hm
          simp only [Function.mem_support, ne_eq] at hd
          have hX : PowerSeries.X ^ d ∣ (pyramidZTerm p) ^ d :=
            pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr (by simp)) d
          exact hd (by rw [PowerSeries.X_pow_dvd_iff.mp hX m (by omega), smul_zero])),
        map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos m))]
      · simp [PowerSeries.coeff_one]
      · intro d _ hd; rw [Algebra.smul_def, map_mul, hpow0 d hd, mul_zero]
  constructor
  · rw [map_prod, ← Finset.mul_prod_erase s _ hs, heval_p (axisUnitVPV n), ite_eq_left rfl,
      Finset.prod_eq_one (fun p hp ↦ by rw [heval_p p, ite_eq_right (Finset.ne_of_mem_erase hp)]),
      mul_one, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]; norm_num
  · rw [coeff_campbellExpSeries, Algebra.smul_def, map_mul,
      RingHom.map_det (MvPolynomial.eval (0 : Fin n → ℚ)), mapMatrix_campbellExpMatrix]
    have hker : (fun k ↦ MvPolynomial.eval (0 : Fin n → ℚ) (hyperpyramidPolyKernel n k)) =
        fun k ↦ if k = 0 then (0 : ℚ) else 1 := funext fun k ↦ by
      cases k with
      | zero => simp
      | succ k =>
        simp only [hyperpyramidPolyKernel_succ, Nat.succ_ne_zero, ite_false, map_prod, map_sum,
          map_pow, MvPolynomial.eval_X, Pi.zero_apply]
        exact Finset.prod_eq_one fun i _ ↦ (Finset.sum_eq_single_of_mem 0
          (Finset.mem_range.mpr (Nat.succ_pos k)) (fun j _ hj ↦ by simp [zero_pow hj])).trans
          (by simp)
    have hdet2 : (campbellExpMatrix (fun k ↦ if k = 0 then (0 : ℚ) else 1) 2).det = 2 := by
      rw [Matrix.det_fin_two]; simp [campbellExpMatrix_apply]; norm_num
    rw [hker, hdet2]; norm_num

/-- **2D (`\eqref{21.21i}`) literal discrepancy**: the printed `+1/b` series has `y^0 z^2`
coefficient `0`, whereas `\eqref{21.17i}` has `1`. -/
theorem printed21_21i_discrepancy
    (s : Finset {v : Fin 2 → ℕ // v ∈ PosNonnegStrictPyramid 1 ∧ IsNatVPV v})
    (hs : axisUnitVPV 1 ∈ s) :
    PowerSeries.coeff 2 ((∏ p ∈ s, printedBinomialFactor p).map
        (MvPolynomial.eval (0 : Fin 1 → ℚ))) = 0 ∧
      MvPolynomial.eval (0 : Fin 1 → ℚ)
        (PowerSeries.coeff 2 (campbellExpSeries (hyperpyramidPolyKernel 1))) = 1 :=
  printed_binomial_z_sq_discrepancy 1 s hs

/-- **3D (`\eqref{21.22i}`) literal discrepancy**: the printed `+1/c` series has `x^0 y^0 z^2`
coefficient `0`, whereas `\eqref{21.18i}` has `1`. -/
theorem printed21_22i_discrepancy
    (s : Finset {v : Fin 3 → ℕ // v ∈ PosNonnegStrictPyramid 2 ∧ IsNatVPV v})
    (hs : axisUnitVPV 2 ∈ s) :
    PowerSeries.coeff 2 ((∏ p ∈ s, printedBinomialFactor p).map
        (MvPolynomial.eval (0 : Fin 2 → ℚ))) = 0 ∧
      MvPolynomial.eval (0 : Fin 2 → ℚ)
        (PowerSeries.coeff 2 (campbellExpSeries (hyperpyramidPolyKernel 2))) = 1 :=
  printed_binomial_z_sq_discrepancy 2 s hs

/-- **4D (`\eqref{21.23i}`) literal discrepancy**: the printed `+1/d` series has `w^0 x^0 y^0 z^2`
coefficient `0`, whereas `\eqref{21.19i}` has `1`. -/
theorem printed21_23i_discrepancy
    (s : Finset {v : Fin 4 → ℕ // v ∈ PosNonnegStrictPyramid 3 ∧ IsNatVPV v})
    (hs : axisUnitVPV 3 ∈ s) :
    PowerSeries.coeff 2 ((∏ p ∈ s, printedBinomialFactor p).map
        (MvPolynomial.eval (0 : Fin 3 → ℚ))) = 0 ∧
      MvPolynomial.eval (0 : Fin 3 → ℚ)
        (PowerSeries.coeff 2 (campbellExpSeries (hyperpyramidPolyKernel 3))) = 1 :=
  printed_binomial_z_sq_discrepancy 3 s hs

end Section1BinomialProducts

end Papers.arxiv_2309_16094
