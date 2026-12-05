module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca Bourn, William Q. Erickson,
   "Palindromicity of the numerator of a statistical generating function", arXiv:2307.02652v3,
   https://arxiv.org/abs/2307.02652v3, DOI: https://doi.org/10.1016/j.disc.2024.114336. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.BoxWienerFormula
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2307_02652.Palindromicity

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Explicit Coefficient Formulas, Unimodality, and Expected Earth Mover's Distance

This module formalizes Section 4 (together with the `n = 5, 6, 7, 8` evaluations in Section 2.1 and
the full settlement of Theorem 1.1 / `[BW, Conj. 1]` in Section 1.2) of Bourn and Erickson
(*"Palindromicity of the numerator of a statistical generating function"*,
`main.tex`, `arXiv:2307.02652v3`):

1. **Explicit binomial formulas for `N_n(t)` and low-degree evaluations (`n = 5, 6, 7, 8`)**:
   Combining the combinatorial formula `NPoly_eq_sum_symmDiffSumDiag` with the closed Wiener index
   identity `YoungDiagram.mul_symmDiffSumDiag_eq` (`posetWienerSum_boxDiagram`), we prove
   `coeff_NPoly_eq_posetWienerSum`, `mul_NPoly_eq_sum_choose`, `mul_coeff_NPoly_eq`, and the
   characteristic-zero field specializations `NPoly_map_eq_div_sum` and `coeff_NPoly_map_eq`, then
   deduce `NPoly_five`, `NPoly_six`, `NPoly_seven`, and `NPoly_eight`.
2. **Strict monotonicity up to `⌊n / 2⌋`, unimodality, Lefschetz property, and Theorem 1.1**:
   Proving strict growth of both `k * (n - k)` and `(2 * n + 2).choose (2 * k + 1)` for
   `1 ≤ k` with `k + 1 ≤ n / 2`, we establish `strictMonoOn_coeff_NPoly`,
   `monotoneOn_coeff_NPoly`, centered-mode attainment `isModeOfFin_half_coeff_NPoly`,
   unimodality `isUnimodalFin_coeff_NPoly`, the degree-`n` Lefschetz property
   `isLefschetzAt_NPoly`, shifted support Lefschetz property `isLefschetzAt_NPoly_divByMonic_X`,
   and the combined Bourn–Willenbring conjecture theorems `main_conjecture_settled` and
   `main_conjecture_totalDegree`.
3. **Closed expected value of the one-dimensional Earth Mover's Distance**:
   Via Erickson's bijection `weakCompEquivBoxDiagram` and `compositionEMD_eq_symmDiffCard`, we
   identify `[t^s] H'_n(t)` with `YoungDiagram.symmDiffSumDiag s (n - 1)`
   (`coeff_HDeriv_eq_symmDiffSumDiag`), define the uniform probability law `emdUniformMeasure s n`
   on `weakCompositionsFin s n ×ˢ weakCompositionsFin s n` and its Bochner expectation
   `emdExpVal s n`, and prove both the rational average formula `sum_compositionEMD_div_eq` and the
   closed real expectation formula `emdExpVal_eq`.
4. **Continuous scaling limit and Frohmader–Volkmer equivalence**:
   Using `Real.Gamma_nat_add_half_eq_factorial`, we prove the algebraic equivalence
   `gamma_formula_eq_fv_factorial` between the Gamma limit and Frohmader and Volkmer's factorial
   formula, factor `(s : ℝ)⁻¹ * emdExpVal s n` into a finite product `inv_mul_emdExpVal_eq_prod`,
   and prove the `s → ∞` convergence theorems `tendsto_inv_mul_emdExpVal_fv` and
   `tendsto_inv_mul_emdExpVal`.
5. **Concrete non-vacuity witnesses**:
   `explicitFormulas_NPoly_witness` and `emdExpVal_two_three_witness` verify the polynomial,
   unimodality, expectation, and scaling-limit formulas at `n = 5, 6` and `(s, n) = (2, 3)`.

## Main declarations

- `coeff_NPoly_eq_posetWienerSum`, `mul_NPoly_eq_sum_choose`, `mul_coeff_NPoly_eq`,
  `NPoly_map_eq_div_sum`, `coeff_NPoly_map_eq`, `NPoly_five`, `NPoly_six`, `NPoly_seven`,
  `NPoly_eight`.
- `strictMonoOn_coeff_NPoly`, `monotoneOn_coeff_NPoly`, `isModeOfFin_half_coeff_NPoly`,
  `isUnimodalFin_coeff_NPoly`, `isLefschetzAt_NPoly`, `isLefschetzAt_NPoly_divByMonic_X`,
  `main_conjecture_settled`, `main_conjecture_totalDegree`.
- `coeff_HDeriv_eq_symmDiffSumDiag`, `emdUniformMeasure`, `emdUniformMeasure_def`,
  `isProbabilityMeasure_emdUniformMeasure`, `integrable_compositionEMD_emdUniformMeasure`,
  `emdExpVal`, `emdExpVal_def`, `emdExpVal_eq_sum_div`, `sum_compositionEMD_div_eq`,
  `emdExpVal_eq`.
- `gamma_formula_eq_fv_factorial`, `inv_mul_emdExpVal_eq_prod`, `tendsto_inv_mul_emdExpVal_fv`,
  `tendsto_inv_mul_emdExpVal`, `explicitFormulas_NPoly_witness`, `emdExpVal_two_three_witness`
  (all in `namespace Papers.arxiv_2307_02652`).

## Source correspondence

Anchored to `main.tex` (Sections 1.2, 2.1, and 4):

- Small-`n` table lines 176–180: `NPoly_five`, `NPoly_six`, `NPoly_seven`, `NPoly_eight`.
- `\eqref{Wiener equals S tri}`, `\eqref{Wiener index of Pab}`, and
  (lines 467–485): `coeff_NPoly_eq_posetWienerSum`, `mul_NPoly_eq_sum_choose`, `mul_coeff_NPoly_eq`,
  `NPoly_map_eq_div_sum`, `coeff_NPoly_map_eq`.
-  (lines 489–500) and  (lines 108–120):
  `strictMonoOn_coeff_NPoly`, `monotoneOn_coeff_NPoly`, `isModeOfFin_half_coeff_NPoly`,
  `isUnimodalFin_coeff_NPoly`, `isLefschetzAt_NPoly`, `isLefschetzAt_NPoly_divByMonic_X`,
  `main_conjecture_settled`, `main_conjecture_totalDegree`.
- `\eqref{sum EMD equals Stri}` and  (lines 518–542):
  `coeff_HDeriv_eq_symmDiffSumDiag`, `emdUniformMeasure`, `emdUniformMeasure_def`,
  `isProbabilityMeasure_emdUniformMeasure`, `integrable_compositionEMD_emdUniformMeasure`,
  `emdExpVal`, `emdExpVal_def`, `emdExpVal_eq_sum_div`, `sum_compositionEMD_div_eq`,
  `emdExpVal_eq`.
-  (lines 544–558): `gamma_formula_eq_fv_factorial`, `inv_mul_emdExpVal_eq_prod`,
  `tendsto_inv_mul_emdExpVal_fv`, `tendsto_inv_mul_emdExpVal`.
- Non-vacuity witnesses: `explicitFormulas_NPoly_witness`, `emdExpVal_two_three_witness`.
-/

@[expose] public section

open scoped Finset Topology

namespace Papers.arxiv_2307_02652

open Combinatorics

/-! ### Explicit binomial formulas for `N_n(t)` and small-`n` evaluations -/

/-- For every `n, k : ℕ`, the coefficient `[t^k] N_n(t)` equals the ordered poset Wiener sum
`SimpleGraph.posetWienerSum (YoungDiagram.BoxDiagram k (n - k))` for `1 ≤ k ≤ n - 1` (and `0`
otherwise). -/
theorem coeff_NPoly_eq_posetWienerSum (n k : ℕ) :
    (NPoly n).coeff k =
      if 1 ≤ k ∧ k ≤ n - 1 then
        (SimpleGraph.posetWienerSum (YoungDiagram.BoxDiagram k (n - k)) : ℤ)
      else 0 := by
  rw [coeff_NPoly_eq_symmDiffSumDiag, YoungDiagram.posetWienerSum_boxDiagram]

/-- Cleared-denominator explicit binomial formula for `N_n(t)` over `ℤ` for all `1 ≤ n`:
`(4n + 2) N_n(t) = ∑_{k=1}^{n-1} k (n - k) \binom{2n + 2}{2k + 1} t^k`. -/
theorem mul_NPoly_eq_sum_choose {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.C ((4 * n + 2 : ℕ) : ℤ) * NPoly n =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        Polynomial.C ((k * (n - k) * (2 * n + 2).choose (2 * k + 1) : ℕ) : ℤ) *
          Polynomial.X ^ k := by
  rw [NPoly_def, NpqPoly_eq_sum_symmDiffSum, min_self]
  have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnot, Nat.sub_self, ← YoungDiagram.symmDiffSumDiag_def,
    YoungDiagram.symmDiffSumDiag_zero_right, Nat.cast_zero, map_zero, zero_mul, zero_add,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [← YoungDiagram.symmDiffSumDiag_def, ← mul_assoc, ← Polynomial.C_mul, ← Nat.cast_mul,
    show 4 * n + 2 = 4 * k + 4 * (n - k) + 2 by omega,
    YoungDiagram.mul_symmDiffSumDiag_eq,
    show 2 * k + 2 * (n - k) + 2 = 2 * n + 2 by omega]

/-- Cleared-denominator coefficient formula for `N_n(t)` over `ℤ` for all `1 ≤ n` and `k : ℕ`:
`(4n + 2) [t^k] N_n(t) = k (n - k) \binom{2n + 2}{2k + 1}` for `1 ≤ k ≤ n - 1` (and `0`
otherwise). -/
theorem mul_coeff_NPoly_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (4 * n + 2 : ℤ) * (NPoly n).coeff k =
      if 1 ≤ k ∧ k ≤ n - 1 then (k * (n - k) * (2 * n + 2).choose (2 * k + 1) : ℤ) else 0 := by
  have h := congrArg (fun p : Polynomial ℤ ↦ p.coeff k) (mul_NPoly_eq_sum_choose hn)
  rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff] at h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Polynomial.coeff_C_mul_X_pow] at h
  rw [h]
  by_cases hk : 1 ≤ k ∧ k ≤ n - 1
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · rw [ite_eq_left rfl]
      push_cast [Nat.cast_sub (hk.2.trans (Nat.sub_le n 1))]
      ring
    · intro b _ hne
      exact ite_eq_right hne.symm
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr hk) hnot
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [Finset.mem_Icc] at hb
    have hne : k ≠ b := fun heq ↦ hk (heq ▸ hb)
    exact ite_eq_right hne

/-- Explicit polynomial formula for `N_n(t)` mapped into any characteristic-zero field `K` for
`1 ≤ n`:
`N_n(t) = \frac{1}{4n + 2} \sum_{k=1}^{n-1} k (n - k) \binom{2n + 2}{2k + 1} t^k`. -/
theorem NPoly_map_eq_div_sum {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (NPoly n).map (Int.castRingHom K) =
      Polynomial.C (1 / (4 * (n : K) + 2)) *
        ∑ k ∈ Finset.Icc 1 (n - 1),
          Polynomial.C ((k * (n - k) * (2 * n + 2).choose (2 * k + 1) : ℕ) : K) *
            Polynomial.X ^ k := by
  have hmap := congrArg (Polynomial.map (Int.castRingHom K)) (mul_NPoly_eq_sum_choose hn)
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sum, Polynomial.map_pow,
    Polynomial.map_X, Int.coe_castRingHom, Int.cast_natCast] at hmap
  have hcast : (((4 * n + 2 : ℕ) : K)) = 4 * (n : K) + 2 := by push_cast; ring
  have hden : (4 * (n : K) + 2) ≠ 0 := by
    rw [← hcast]
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [hcast] at hmap
  calc
    (NPoly n).map (Int.castRingHom K)
        = Polynomial.C (1 / (4 * (n : K) + 2)) *
            (Polynomial.C (4 * (n : K) + 2) * (NPoly n).map (Int.castRingHom K)) := by
          rw [← mul_assoc, ← Polynomial.C_mul, one_div_mul_cancel hden, map_one, one_mul]
    _ = Polynomial.C (1 / (4 * (n : K) + 2)) *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            Polynomial.C ((k * (n - k) * (2 * n + 2).choose (2 * k + 1) : ℕ) : K) *
              Polynomial.X ^ k := by
          rw [hmap]

/-- Explicit coefficient formula for `N_n(t)` over any characteristic-zero field `K` for `1 ≤ n`:
`[t^k] N_n(t) = \frac{k (n - k) \binom{2n + 2}{2k + 1}}{4n + 2}` for `1 ≤ k ≤ n - 1` (and `0`
otherwise). -/
theorem coeff_NPoly_map_eq {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ((NPoly n).map (Int.castRingHom K)).coeff k =
      if 1 ≤ k ∧ k ≤ n - 1 then
        (k * (n - k) * (2 * n + 2).choose (2 * k + 1) : ℕ) / (4 * (n : K) + 2)
      else 0 := by
  have h := congrArg (fun p : Polynomial K ↦ p.coeff k) (NPoly_map_eq_div_sum (K := K) hn)
  rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff] at h
  simp only [Polynomial.coeff_C_mul_X_pow] at h
  rw [h]
  by_cases hk : 1 ≤ k ∧ k ≤ n - 1
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · rw [ite_eq_left rfl, one_div_mul_eq_div]
    · intro b _ hne
      exact ite_eq_right hne.symm
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr hk) hnot
  · rw [ite_eq_right hk, Finset.sum_eq_zero, mul_zero]
    intro b hb
    rw [Finset.mem_Icc] at hb
    exact ite_eq_right (fun heq : k = b ↦ hk (heq ▸ hb))

private lemma NPoly_eq_of_mul_eq {n : ℕ} (hn : 1 ≤ n) {q : Polynomial ℤ}
    (hq :
      ∑ k ∈ Finset.Icc 1 (n - 1),
          Polynomial.C ((k * (n - k) * (2 * n + 2).choose (2 * k + 1) : ℕ) : ℤ) *
            Polynomial.X ^ k =
        Polynomial.C ((4 * n + 2 : ℕ) : ℤ) * q) :
    NPoly n = q := by
  have hne : Polynomial.C ((4 * n + 2 : ℕ) : ℤ) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (by omega)
  exact mul_left_cancel₀ hne ((mul_NPoly_eq_sum_choose hn).trans hq)

private lemma sum_Icc_one_four {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 4, f k = f 1 + f 2 + f 3 + f 4 := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, Finset.sum_Icc_succ_top (by decide),
    show (3 : ℕ) = 2 + 1 by rfl, Finset.sum_Icc_succ_top (by decide),
    show (2 : ℕ) = 1 + 1 by rfl, Finset.sum_Icc_succ_top (by decide),
    Finset.Icc_self, Finset.sum_singleton]

private lemma sum_Icc_one_five {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 5, f k = f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [show (5 : ℕ) = 4 + 1 by rfl, Finset.sum_Icc_succ_top (by decide), sum_Icc_one_four]

private lemma sum_Icc_one_six {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 6, f k = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [show (6 : ℕ) = 5 + 1 by rfl, Finset.sum_Icc_succ_top (by decide), sum_Icc_one_five]

private lemma sum_Icc_one_seven {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 7, f k = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  rw [show (7 : ℕ) = 6 + 1 by rfl, Finset.sum_Icc_succ_top (by decide), sum_Icc_one_six]

/-- Explicit evaluation `N_5(t) = 40t + 216t^2 + 216t^3 + 40t^4`. -/
theorem NPoly_five :
    NPoly 5 =
      40 * Polynomial.X + 216 * Polynomial.X ^ 2 + 216 * Polynomial.X ^ 3 +
        40 * Polynomial.X ^ 4 := by
  refine NPoly_eq_of_mul_eq (by decide) ?_
  rw [show 5 - 1 = 4 by rfl, sum_Icc_one_four]
  norm_num [show Nat.choose 12 3 = 220 by decide, show Nat.choose 12 5 = 792 by decide,
    show Nat.choose 12 7 = 792 by decide, show Nat.choose 12 9 = 220 by decide]
  ring

/-- Explicit evaluation `N_6(t) = 70t + 616t^2 + 1188t^3 + 616t^4 + 70t^5`. -/
theorem NPoly_six :
    NPoly 6 =
      70 * Polynomial.X + 616 * Polynomial.X ^ 2 + 1188 * Polynomial.X ^ 3 +
        616 * Polynomial.X ^ 4 + 70 * Polynomial.X ^ 5 := by
  refine NPoly_eq_of_mul_eq (by decide) ?_
  rw [show 6 - 1 = 5 by rfl, sum_Icc_one_five]
  norm_num [show Nat.choose 14 3 = 364 by decide, show Nat.choose 14 5 = 2002 by decide,
    show Nat.choose 14 7 = 3432 by decide, show Nat.choose 14 9 = 2002 by decide,
    show Nat.choose 14 11 = 364 by decide]
  ring

/-- Explicit evaluation
`N_7(t) = 112t + 1456t^2 + 4576t^3 + 4576t^4 + 1456t^5 + 112t^6`. -/
theorem NPoly_seven :
    NPoly 7 =
      112 * Polynomial.X + 1456 * Polynomial.X ^ 2 + 4576 * Polynomial.X ^ 3 +
        4576 * Polynomial.X ^ 4 + 1456 * Polynomial.X ^ 5 + 112 * Polynomial.X ^ 6 := by
  refine NPoly_eq_of_mul_eq (by decide) ?_
  rw [show 7 - 1 = 6 by rfl, sum_Icc_one_six]
  norm_num [show Nat.choose 16 3 = 560 by decide, show Nat.choose 16 5 = 4368 by decide,
    show Nat.choose 16 7 = 11440 by decide, show Nat.choose 16 9 = 11440 by decide,
    show Nat.choose 16 11 = 4368 by decide, show Nat.choose 16 13 = 560 by decide]
  ring

/-- Explicit evaluation
`N_8(t) = 168t + 3024t^2 + 14040t^3 + 22880t^4 + 14040t^5 + 3024t^6 + 168t^7`. -/
theorem NPoly_eight :
    NPoly 8 =
      168 * Polynomial.X + 3024 * Polynomial.X ^ 2 + 14040 * Polynomial.X ^ 3 +
        22880 * Polynomial.X ^ 4 + 14040 * Polynomial.X ^ 5 + 3024 * Polynomial.X ^ 6 +
        168 * Polynomial.X ^ 7 := by
  refine NPoly_eq_of_mul_eq (by decide) ?_
  rw [show 8 - 1 = 7 by rfl, sum_Icc_one_seven]
  norm_num [show Nat.choose 18 3 = 816 by decide, show Nat.choose 18 5 = 8568 by decide,
    show Nat.choose 18 7 = 31824 by decide, show Nat.choose 18 9 = 48620 by decide,
    show Nat.choose 18 11 = 31824 by decide, show Nat.choose 18 13 = 8568 by decide,
    show Nat.choose 18 15 = 816 by decide]
  ring

/-! ### Unimodality, Lefschetz property, and settlement of the Bourn–Willenbring conjecture -/

private lemma choose_lt_choose_succ {M j : ℕ} (hj : 2 * j + 2 ≤ M) :
    M.choose j < M.choose (j + 1) := by
  have hpos : 0 < M.choose j := Nat.choose_pos (by omega)
  have heq := Nat.choose_succ_right_eq M j
  have hlt : j + 1 < M - j := by omega
  nlinarith

private lemma coeff_NPoly_lt_succ {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ n / 2) :
    (NPoly n).coeff k < (NPoly n).coeff (k + 1) := by
  have hn : 1 ≤ n := by omega
  have h1 : k * (n - k) < (k + 1) * (n - (k + 1)) := by
    obtain ⟨m, hm⟩ : ∃ m, n = m + k + 1 := ⟨n - (k + 1), by omega⟩
    have hkm : k + 1 ≤ m := by omega
    rw [show n - k = m + 1 by omega, show n - (k + 1) = m by omega]
    nlinarith
  have h2 : (2 * n + 2).choose (2 * k + 1) < (2 * n + 2).choose (2 * k + 3) :=
    (choose_lt_choose_succ (by omega)).trans (choose_lt_choose_succ (by omega))
  have hprod :
      k * (n - k) * (2 * n + 2).choose (2 * k + 1) <
        (k + 1) * (n - (k + 1)) * (2 * n + 2).choose (2 * (k + 1) + 1) := by
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
    exact Nat.mul_lt_mul'' h1 h2
  have hprodZ :
      ((k * (n - k) * (2 * n + 2).choose (2 * k + 1) : ℕ) : ℤ) <
        (((k + 1) * (n - (k + 1)) * (2 * n + 2).choose (2 * (k + 1) + 1) : ℕ) : ℤ) := by
    exact_mod_cast hprod
  have hL := mul_coeff_NPoly_eq hn k
  have hR := mul_coeff_NPoly_eq hn (k + 1)
  rw [ite_eq_left ⟨hk1, by omega⟩] at hL
  rw [ite_eq_left ⟨by omega, by omega⟩] at hR
  push_cast [Nat.cast_sub (by omega : k ≤ n), Nat.cast_sub (by omega : k + 1 ≤ n)] at hprodZ hL hR
  rw [← hL, ← hR] at hprodZ
  have hden : (0 : ℤ) < 4 * (n : ℤ) + 2 := by omega
  nlinarith

/-- The coefficients `[t^k] N_n(t)` are strictly increasing on `Set.Icc 1 (n / 2)` for every
`n : ℕ`. -/
theorem strictMonoOn_coeff_NPoly (n : ℕ) :
    StrictMonoOn (fun k : ℕ ↦ (NPoly n).coeff k) (Set.Icc 1 (n / 2)) := by
  intro a ha b hb hab
  rw [Set.mem_Icc] at ha hb
  induction b, Nat.succ_le_of_lt hab using Nat.le_induction with
  | base => exact coeff_NPoly_lt_succ ha.1 hb.2
  | succ m ham ih =>
    exact (ih ⟨by omega, by omega⟩ (by omega)).trans (coeff_NPoly_lt_succ (by omega) hb.2)

/-- The coefficients `[t^k] N_n(t)` are nondecreasing on `Set.Icc 0 (n / 2)` for every `n : ℕ`. -/
theorem monotoneOn_coeff_NPoly (n : ℕ) :
    MonotoneOn (fun k : ℕ ↦ (NPoly n).coeff k) (Set.Icc 0 (n / 2)) := by
  intro a ha b hb hab
  rw [Set.mem_Icc] at ha hb
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · dsimp only
    rw [coeff_NPoly_eq_symmDiffSumDiag, ite_eq_right (by omega)]
    exact coeff_NPoly_nonneg n b
  · exact (strictMonoOn_coeff_NPoly n).monotoneOn ⟨ha_pos, ha.2⟩ ⟨ha_pos.trans_le hab, hb.2⟩ hab

/-- The central index `⌊n / 2⌋` is a mode of the coefficient tuple
`fun i : Fin (n + 1) ↦ (NPoly n).coeff i` for every `n : ℕ`. -/
theorem isModeOfFin_half_coeff_NPoly (n : ℕ) :
    IsModeOfFin (fun i : Fin (n + 1) ↦ (NPoly n).coeff i)
      ⟨n / 2, Nat.lt_succ_of_le (Nat.div_le_self n 2)⟩ := by
  rw [isModeOfFin_iff]
  refine ⟨fun i j hij hjm ↦ ?_, fun i j hmi hij ↦ ?_⟩
  · simp only [Fin.le_iff_val_le_val] at hij hjm
    exact monotoneOn_coeff_NPoly n ⟨Nat.zero_le _, hij.trans hjm⟩ ⟨Nat.zero_le _, hjm⟩ hij
  · simp only [Fin.le_iff_val_le_val] at hmi hij
    rcases eq_or_lt_of_le hij with hEq | hlt
    · rw [hEq]
    · have hi_le : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.2
      have hj_le : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.2
      have hmin_eq : (NPoly n).coeff (min (i : ℕ) (n - i)) = (NPoly n).coeff i := by
        rcases min_choice (i : ℕ) (n - i) with hmin | hmin
        · rw [hmin]
        · rw [hmin, coeff_NPoly_sub n hi_le]
      rw [← coeff_NPoly_sub n hj_le, ← hmin_eq]
      exact monotoneOn_coeff_NPoly n ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ (by omega)

/-- The coefficient tuple `fun i : Fin (n + 1) ↦ (NPoly n).coeff i` of `N_n(t)` is unimodal for
every `n : ℕ`. -/
theorem isUnimodalFin_coeff_NPoly (n : ℕ) :
    IsUnimodalFin (fun i : Fin (n + 1) ↦ (NPoly n).coeff i) :=
  isUnimodalFin_iff.mpr ⟨⟨n / 2, Nat.lt_succ_of_le (Nat.div_le_self n 2)⟩,
    isModeOfFin_half_coeff_NPoly n⟩

/-- For every `n : ℕ`, `N_n(t)` is a degree-`n` Lefschetz polynomial (palindromic at formal degree
`n`, coefficientwise nonnegative, and unimodal on `Fin (n + 1)`). -/
theorem isLefschetzAt_NPoly (n : ℕ) : PaperLib.Polynomial.IsLefschetzAt n (NPoly n) :=
  PaperLib.Polynomial.isLefschetzAt_iff_isModeOfFin_half.mpr
    ⟨isPalindromicAt_NPoly n, coeff_NPoly_nonneg n, isModeOfFin_half_coeff_NPoly n⟩

/-- For every `2 ≤ n`, the shifted quotient `(NPoly n) /ₘ Polynomial.X` supported on the positive
degrees `0, ..., n - 2` is Lefschetz at degree `n - 2`. -/
theorem isLefschetzAt_NPoly_divByMonic_X {n : ℕ} (hn : 2 ≤ n) :
    PaperLib.Polynomial.IsLefschetzAt (n - 2) ((NPoly n) /ₘ Polynomial.X) := by
  have hX : Polynomial.X * ((NPoly n) /ₘ Polynomial.X) = NPoly n := by
    have hroot : (NPoly n).IsRoot 0 := by
      rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero,
        coeff_NPoly_eq_symmDiffSumDiag]
      simp
    simpa only [map_zero, sub_zero] using
      (Polynomial.mul_divByMonic_eq_iff_isRoot (p := NPoly n) (a := 0)).mpr hroot
  have hcoeff : ∀ j : ℕ, ((NPoly n) /ₘ Polynomial.X).coeff j = (NPoly n).coeff (j + 1) := by
    intro j
    have h := congrArg (fun p : Polynomial ℤ ↦ p.coeff (j + 1)) hX
    rwa [Polynomial.coeff_X_mul] at h
  have hdeg : ((NPoly n) /ₘ Polynomial.X).natDegree ≤ n - 2 := by
    rw [Polynomial.natDegree_divByMonic _ Polynomial.monic_X,
      natDegree_NPoly_eq (by omega), Polynomial.natDegree_X]
    omega
  rw [PaperLib.Polynomial.isLefschetzAt_iff_isModeOfFin_half]
  refine ⟨PaperLib.Polynomial.isPalindromicAt_iff_coeff.mpr ⟨hdeg, fun i hi ↦ ?_⟩, fun k ↦ ?_, ?_⟩
  · rw [hcoeff, hcoeff, show n - 2 - i + 1 = n - (i + 1) by omega,
      coeff_NPoly_sub n (by omega)]
  · rw [hcoeff]
    exact coeff_NPoly_nonneg n (k + 1)
  · rw [isModeOfFin_iff]
    have hmode := isModeOfFin_iff.mp (isModeOfFin_half_coeff_NPoly n)
    refine ⟨fun i j hij hjm ↦ ?_, fun i j hmi hij ↦ ?_⟩
    · simp only [Fin.le_iff_val_le_val] at hij hjm
      rw [hcoeff, hcoeff]
      exact hmode.1 ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩
        (by simp only [Fin.mk_le_mk]; omega) (by simp only [Fin.mk_le_mk]; omega)
    · simp only [Fin.le_iff_val_le_val] at hmi hij
      rw [hcoeff, hcoeff]
      exact hmode.2 ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩
        (by simp only [Fin.mk_le_mk]; omega) (by simp only [Fin.mk_le_mk]; omega)

/-- Theorem 1.1 (, settling `[BW, Conj. 1]`): for every positive
integer `n`, `N_n(t)` is palindromic at formal degree `n`, unimodal, and Lefschetz at degree
`n`. -/
theorem main_conjecture_settled {n : ℕ} (hn : 1 ≤ n) :
    PaperLib.Polynomial.IsPalindromicAt n (NPoly n) ∧
      IsUnimodalFin (fun i : Fin (n + 1) ↦ (NPoly n).coeff i) ∧
      PaperLib.Polynomial.IsLefschetzAt n (NPoly n) := by
  have hpal : PaperLib.Polynomial.IsPalindromicAt n (NPoly n) :=
    PaperLib.Polynomial.isPalindromicAt_iff_coeff.mpr
      ⟨(natDegree_NPoly_eq hn).le.trans (Nat.sub_le n 1), fun _ hi ↦ coeff_NPoly_sub n hi⟩
  have hlef : PaperLib.Polynomial.IsLefschetzAt n (NPoly n) :=
    PaperLib.Polynomial.isLefschetzAt_iff_isModeOfFin_half.mpr
      ⟨hpal, coeff_NPoly_nonneg n, isModeOfFin_half_coeff_NPoly n⟩
  exact ⟨hpal, hlef.isUnimodalFin, hlef⟩

/-- Total-degree formulation of Theorem 1.1 for `2 ≤ n`:
`N_n(t)` has trailing degree `1`, degree `n - 1`, total-degree reflection invariance at
`natTrailingDegree + natDegree = n`, unimodal coefficients, and the degree-`n` Lefschetz
property. -/
theorem main_conjecture_totalDegree {n : ℕ} (hn : 2 ≤ n) :
    (NPoly n).natTrailingDegree = 1 ∧
      (NPoly n).natDegree = n - 1 ∧
      (NPoly n).reflect ((NPoly n).natTrailingDegree + (NPoly n).natDegree) = NPoly n ∧
      IsUnimodalFin (fun i : Fin (n + 1) ↦ (NPoly n).coeff i) ∧
      PaperLib.Polynomial.IsLefschetzAt n (NPoly n) := by
  have htot := NPoly_palindromic_totalDegree hn
  have hmain := main_conjecture_settled (by omega : 1 ≤ n)
  exact ⟨natTrailingDegree_NPoly_eq hn, natDegree_NPoly_eq (by omega), htot.2,
    hmain.2.1, hmain.2.2⟩

/-! ### Expected value of the one-dimensional Earth Mover's Distance -/

/-- For every `s : ℕ` and `1 ≤ n`, the `s`-th coefficient of `HDeriv n` equals the diagonal
Young-diagram symmetric-difference sum `YoungDiagram.symmDiffSumDiag s (n - 1)`. -/
theorem coeff_HDeriv_eq_symmDiffSumDiag (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff s (HDeriv n) = (YoungDiagram.symmDiffSumDiag s (n - 1) : ℤ) := by
  rw [coeff_HDeriv, ← Finset.sum_coe_sort (weakCompositionsFin s n)]
  have hinner : ∀ α : ↥(weakCompositionsFin s n),
      (∑ β ∈ weakCompositionsFin s n, (compositionEMD α.1 β : ℤ)) =
        ∑ β : ↥(weakCompositionsFin s n),
          (((weakCompEquivBoxDiagram s hn α).1.symmDiffCard
            (weakCompEquivBoxDiagram s hn β).1 : ℕ) : ℤ) := by
    intro α
    rw [← Finset.sum_coe_sort (weakCompositionsFin s n)]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [compositionEMD_eq_symmDiffCard hn α β]
  simp_rw [hinner]
  rw [Equiv.sum_comp (weakCompEquivBoxDiagram s hn)
    (fun lam ↦ ∑ β : ↥(weakCompositionsFin s n),
      ((lam.1.symmDiffCard (weakCompEquivBoxDiagram s hn β).1 : ℕ) : ℤ))]
  have hinner2 : ∀ lam : YoungDiagram.BoxDiagram s (n - 1),
      (∑ β : ↥(weakCompositionsFin s n),
          ((lam.1.symmDiffCard (weakCompEquivBoxDiagram s hn β).1 : ℕ) : ℤ)) =
        ∑ mu : YoungDiagram.BoxDiagram s (n - 1), ((lam.1.symmDiffCard mu.1 : ℕ) : ℤ) :=
    fun lam ↦ Equiv.sum_comp (weakCompEquivBoxDiagram s hn)
      (fun mu ↦ ((lam.1.symmDiffCard mu.1 : ℕ) : ℤ))
  simp_rw [hinner2]
  rw [YoungDiagram.symmDiffSumDiag_def, YoungDiagram.symmDiffSum_def]
  push_cast
  rfl

/-- Uniform measure on ordered pairs of weak compositions
`weakCompositionsFin s n ×ˢ weakCompositionsFin s n` (a probability measure whenever `1 ≤ n` or
`s = 0`, and the zero measure when `n = 0` and `1 ≤ s`). -/
noncomputable def emdUniformMeasure (s n : ℕ) :
    MeasureTheory.Measure ((Fin n → ℕ) × (Fin n → ℕ)) :=
  MeasureTheory.Measure.uniformOfFinset (weakCompositionsFin s n ×ˢ weakCompositionsFin s n)

/-- Definitional unfolding of `emdUniformMeasure`. -/
theorem emdUniformMeasure_def (s n : ℕ) :
    emdUniformMeasure s n =
      MeasureTheory.Measure.uniformOfFinset (weakCompositionsFin s n ×ˢ weakCompositionsFin s n) :=
  rfl

/-- For every `s : ℕ` and `1 ≤ n`, `emdUniformMeasure s n` is a probability measure. -/
theorem isProbabilityMeasure_emdUniformMeasure (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    MeasureTheory.IsProbabilityMeasure (emdUniformMeasure s n) := by
  rw [emdUniformMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  have hne : (weakCompositionsFin s n).Nonempty :=
    (weakCompositionsFin_nonempty_iff s n).mpr (Or.inl hn)
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn (Finset.finite_toSet _)
    (Finset.coe_nonempty.mpr (hne.product hne))

/-- The Earth Mover's Distance functional `fun p ↦ (compositionEMD p.1 p.2 : ℝ)` is Bochner
integrable with respect to `emdUniformMeasure s n` for all `s, n : ℕ`. -/
theorem integrable_compositionEMD_emdUniformMeasure (s n : ℕ) :
    MeasureTheory.Integrable
      (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦ (compositionEMD p.1 p.2 : ℝ))
      (emdUniformMeasure s n) := by
  rw [emdUniformMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  exact Finset.integrable_uniformOn_finset _ _

/-- Expected value of the one-dimensional Earth Mover's Distance with respect to
`emdUniformMeasure s n` (evaluating to `0` when `n = 0` and `1 ≤ s`). -/
noncomputable def emdExpVal (s n : ℕ) : ℝ :=
  ∫ p, (compositionEMD p.1 p.2 : ℝ) ∂(emdUniformMeasure s n)

/-- Definitional unfolding of `emdExpVal`. -/
theorem emdExpVal_def (s n : ℕ) :
    emdExpVal s n = ∫ p, (compositionEMD p.1 p.2 : ℝ) ∂(emdUniformMeasure s n) :=
  rfl

/-- Normalized finite-sum representation of `emdExpVal s n` over
`weakCompositionsFin s n × weakCompositionsFin s n`. -/
theorem emdExpVal_eq_sum_div (s n : ℕ) :
    emdExpVal s n =
      (∑ α ∈ weakCompositionsFin s n, ∑ β ∈ weakCompositionsFin s n, (compositionEMD α β : ℝ)) /
        ((#(weakCompositionsFin s n) : ℝ) ^ 2) := by
  rw [emdExpVal_def, emdUniformMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.integral_uniformOn_finset, Finset.card_product, Finset.sum_product, smul_eq_mul,
    Nat.cast_mul, ← sq, div_eq_inv_mul]

/-- Closed rational average formula for `compositionEMD` over ordered pairs of weak compositions in
`weakCompositionsFin s n` for `1 ≤ n`. -/
theorem sum_compositionEMD_div_eq (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ α ∈ weakCompositionsFin s n, ∑ β ∈ weakCompositionsFin s n, (compositionEMD α β : ℚ)) /
        ((#(weakCompositionsFin s n) : ℚ) ^ 2) =
      ((s : ℚ) * ((n - 1 : ℕ) : ℚ)) / (4 * (s : ℚ) + 4 * (n : ℚ) - 2) *
        (((2 * s + 2 * n).choose (2 * s + 1) : ℚ) / (((s + n - 1).choose s : ℚ) ^ 2)) := by
  have hsum :
      (∑ α ∈ weakCompositionsFin s n, ∑ β ∈ weakCompositionsFin s n, (compositionEMD α β : ℚ)) =
        (YoungDiagram.symmDiffSumDiag s (n - 1) : ℚ) := by
    have hz := congrArg (Int.cast : ℤ → ℚ) (coeff_HDeriv_eq_symmDiffSumDiag s hn)
    rw [coeff_HDeriv] at hz
    simpa only [Int.cast_sum, Int.cast_natCast] using hz
  rw [hsum, card_weakCompositionsFin s hn, YoungDiagram.cast_symmDiffSumDiag_eq,
    show 2 * s + 2 * (n - 1) + 2 = 2 * s + 2 * n by omega,
    show (4 * (s : ℚ) + 4 * ((n - 1 : ℕ) : ℚ) + 2) = 4 * (s : ℚ) + 4 * (n : ℚ) - 2 by
      rw [Nat.cast_sub hn, Nat.cast_one]; ring,
    mul_div_assoc]

/-- Closed binomial formula for the expected one-dimensional Earth Mover's Distance `emdExpVal s n`
over `weakCompositionsFin s n ×ˢ weakCompositionsFin s n` for all `s : ℕ` and `1 ≤ n`. -/
theorem emdExpVal_eq (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    emdExpVal s n =
      ((s : ℝ) * ((n - 1 : ℕ) : ℝ)) / (4 * (s : ℝ) + 4 * (n : ℝ) - 2) *
        (((2 * s + 2 * n).choose (2 * s + 1) : ℝ) / (((s + n - 1).choose s : ℝ) ^ 2)) := by
  rw [emdExpVal_eq_sum_div]
  have hq := congrArg (Rat.cast : ℚ → ℝ) (sum_compositionEMD_div_eq s hn)
  simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_sub,
    Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_sum] using hq

/-! ### Continuous scaling limit and Frohmader–Volkmer factorial equivalence -/

/-- Equivalence between the Gamma-function scaling limit and Frohmader–Volkmer's factorial formula
for every `1 ≤ n`:
`\frac{\sqrt{\pi} (n - 1) \Gamma(n)}{4 \Gamma(n + 1/2)} =
\frac{2^{2n - 3} (n - 1)}{(2n - 1)!} ((n - 1)!)^2`. -/
theorem gamma_formula_eq_fv_factorial {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt Real.pi * ((n - 1 : ℕ) : ℝ) * Real.Gamma (n : ℝ) /
        (4 * Real.Gamma ((n : ℝ) + 1 / 2)) =
      (2 : ℝ) ^ (2 * (n : ℤ) - 3) * ((n - 1 : ℕ) : ℝ) /
        (((2 * n - 1).factorial : ℕ) : ℝ) * ((((n - 1).factorial : ℕ) : ℝ) ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  have hgn : Real.Gamma ((m + 1 : ℕ) : ℝ) = (m.factorial : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Real.Gamma_nat_eq_factorial m
  rw [hgn, Real.Gamma_nat_add_half_eq_factorial (m + 1),
    show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
    show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
    Nat.factorial_succ (2 * m + 1), Nat.factorial_succ m]
  have hzpow :
      (2 : ℝ) ^ (2 * ((m + 1 : ℕ) : ℤ) - 3) = (4 : ℝ) ^ (m + 1) / 8 := by
    have h4 : (4 : ℝ) ^ (m + 1) = (2 : ℝ) ^ ((2 * (m + 1) : ℕ) : ℤ) := by
      rw [zpow_natCast, pow_mul]
      norm_num
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) := by norm_num
    have hexp : 2 * ((m + 1 : ℕ) : ℤ) - 3 = ((2 * (m + 1) : ℕ) : ℤ) - 3 := by omega
    rw [h4, h8, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), hexp]
  rw [hzpow]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2mf : ((2 * m + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m + 1))
  have h4 : (4 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (by norm_num)
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private lemma binom_ratio_eq_prod_aux (s m : ℕ) :
    (1 / (2 * (2 * (s : ℝ) + 2 * (m : ℝ) + 1))) *
        (((2 * s + 2 * m + 2).choose (2 * s + 1) : ℝ) / (((s + m).choose s : ℝ) ^ 2)) =
      (((m.factorial : ℝ) ^ 2) / ((2 * m + 1).factorial : ℝ)) *
        (((s : ℝ) + (m : ℝ) + 1) / (2 * (s : ℝ) + 1)) *
        ∏ j ∈ Finset.range m,
          (2 * (2 * ((s + j : ℕ) : ℝ) + 1) / (((s + j : ℕ) : ℝ) + 1)) := by
  induction m with
  | zero =>
    have hc1 : (2 * s + 2 * 0 + 2).choose (2 * s + 1) = 2 * s + 2 := by
      rw [Nat.add_zero, show 2 * s + 2 = (2 * s + 1) + 1 by omega, Nat.choose_succ_self_right]
    simp only [hc1, Nat.choose_self, Nat.cast_one, one_pow, div_one, Nat.cast_zero,
      add_zero, mul_zero, Nat.factorial_zero, Finset.prod_range_zero, mul_one]
    have h2s1 : (2 * (s : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  | succ m ih =>
    have hden_step :
        (((s + (m + 1)).choose s : ℝ)) =
          (((s + m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * ((s + m).choose s : ℝ) := by
      have h0 := (Nat.choose_mul_succ_eq (s + m) s).symm
      rw [show s + m + 1 - s = m + 1 by omega, show s + m + 1 = s + (m + 1) by omega] at h0
      have h1 : (((s + (m + 1)).choose s : ℝ)) * ((m + 1 : ℕ) : ℝ) =
          ((s + m).choose s : ℝ) * ((s + m + 1 : ℕ) : ℝ) := by
        rw [show s + m + 1 = s + (m + 1) by omega]
        exact_mod_cast h0
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      linarith
    have hnum_step :
        (((2 * s + 2 * (m + 1) + 2).choose (2 * s + 1) : ℝ)) =
          (((2 * s + 2 * m + 4 : ℕ) : ℝ) * ((2 * s + 2 * m + 3 : ℕ) : ℝ)) /
            (((2 * m + 3 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ)) *
            ((2 * s + 2 * m + 2).choose (2 * s + 1) : ℝ) := by
      have hn1 := (Nat.choose_mul_succ_eq (2 * s + 2 * m + 3) (2 * s + 1)).symm
      rw [show 2 * s + 2 * m + 3 + 1 - (2 * s + 1) = 2 * m + 3 by omega,
        show 2 * s + 2 * m + 3 + 1 = 2 * s + 2 * (m + 1) + 2 by omega] at hn1
      have hn2 := (Nat.choose_mul_succ_eq (2 * s + 2 * m + 2) (2 * s + 1)).symm
      rw [show 2 * s + 2 * m + 2 + 1 - (2 * s + 1) = 2 * m + 2 by omega,
        show 2 * s + 2 * m + 2 + 1 = 2 * s + 2 * m + 3 by omega] at hn2
      have h1 : (((2 * s + 2 * (m + 1) + 2).choose (2 * s + 1) : ℝ)) * ((2 * m + 3 : ℕ) : ℝ) =
          ((2 * s + 2 * m + 3).choose (2 * s + 1) : ℝ) * ((2 * s + 2 * m + 4 : ℕ) : ℝ) := by
        rw [show 2 * s + 2 * m + 4 = 2 * s + 2 * (m + 1) + 2 by omega]
        exact_mod_cast hn1
      have h2 : (((2 * s + 2 * m + 3).choose (2 * s + 1) : ℝ)) * ((2 * m + 2 : ℕ) : ℝ) =
          ((2 * s + 2 * m + 2).choose (2 * s + 1) : ℝ) * ((2 * s + 2 * m + 3 : ℕ) : ℝ) := by
        exact_mod_cast hn2
      have d1 : ((2 * m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      have d2 : ((2 * m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      nlinarith
    have hstepL :
        (1 / (2 * (2 * (s : ℝ) + 2 * ((m + 1 : ℕ) : ℝ) + 1))) *
            (((2 * s + 2 * (m + 1) + 2).choose (2 * s + 1) : ℝ) /
              (((s + (m + 1)).choose s : ℝ) ^ 2)) =
          ((1 / (2 * (2 * (s : ℝ) + 2 * (m : ℝ) + 1))) *
            (((2 * s + 2 * m + 2).choose (2 * s + 1) : ℝ) / (((s + m).choose s : ℝ) ^ 2))) *
            (((2 * (s : ℝ) + 2 * (m : ℝ) + 1) * ((s : ℝ) + (m : ℝ) + 2) * ((m : ℝ) + 1)) /
              ((2 * (m : ℝ) + 3) * ((s : ℝ) + (m : ℝ) + 1) ^ 2)) := by
      rw [hnum_step, hden_step]
      have hcs : ((s + m).choose s : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right s m)).ne'
      have d1 : (2 * (s : ℝ) + 2 * (m : ℝ) + 1) ≠ 0 := by positivity
      have d2 : (2 * (s : ℝ) + 2 * (m : ℝ) + 3) ≠ 0 := by positivity
      have d3 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
      have d4 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have d5 : ((s : ℝ) + (m : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    rw [hstepL, ih, Finset.prod_range_succ,
      show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega,
      Nat.factorial_succ (2 * m + 2), Nat.factorial_succ (2 * m + 1), Nat.factorial_succ m]
    have h2mf : ((2 * m + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m + 1))
    have d1 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
    have d2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
    have d3 : (2 * (s : ℝ) + 1) ≠ 0 := by positivity
    have d4 : ((s : ℝ) + (m : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- Algebraic telescoping factorization of `(s : ℝ)⁻¹ * emdExpVal s n` for `1 ≤ s` and `1 ≤ n`
into a finite product of `n - 1` rational factors in `s`. -/
theorem inv_mul_emdExpVal_eq_prod {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) :
    (s : ℝ)⁻¹ * emdExpVal s n =
      ((n - 1 : ℕ) : ℝ) * ((((n - 1).factorial : ℕ) : ℝ) ^ 2 / ((2 * n - 1).factorial : ℝ)) *
        (((s : ℝ) + n) / (2 * (s : ℝ) + 1)) *
        ∏ j ∈ Finset.range (n - 1),
          (2 * (2 * ((s + j : ℕ) : ℝ) + 1) / (((s + j : ℕ) : ℝ) + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [emdExpVal_eq s (Nat.succ_pos m)]
  simp only [Nat.add_sub_cancel]
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden :
      (4 * (s : ℝ) + 4 * ((m + 1 : ℕ) : ℝ) - 2) = 2 * (2 * (s : ℝ) + 2 * (m : ℝ) + 1) := by
    push_cast; ring
  have haux := congrArg (((m : ℝ)) * ·) (binom_ratio_eq_prod_aux s m)
  rw [hden, show 2 * s + 2 * (m + 1) = 2 * s + 2 * m + 2 by omega,
    show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  calc
    (s : ℝ)⁻¹ *
        ((s : ℝ) * (m : ℝ) / (2 * (2 * (s : ℝ) + 2 * (m : ℝ) + 1)) *
          (((2 * s + 2 * m + 2).choose (2 * s + 1) : ℝ) / (((s + m).choose s : ℝ) ^ 2)))
        = (m : ℝ) *
            ((1 / (2 * (2 * (s : ℝ) + 2 * (m : ℝ) + 1))) *
              (((2 * s + 2 * m + 2).choose (2 * s + 1) : ℝ) / (((s + m).choose s : ℝ) ^ 2))) := by
          field_simp
    _ = (m : ℝ) * ((m.factorial : ℝ) ^ 2 / ((2 * m + 1).factorial : ℝ)) *
          (((s : ℝ) + ((m + 1 : ℕ) : ℝ)) / (2 * (s : ℝ) + 1)) *
          ∏ j ∈ Finset.range m,
            (2 * (2 * ((s + j : ℕ) : ℝ) + 1) / (((s + j : ℕ) : ℝ) + 1)) := by
          rw [haux, Nat.cast_add, Nat.cast_one]
          ring

private lemma tendsto_linear_ratio_atTop (a b c d : ℝ) (hc : c ≠ 0) :
    Filter.Tendsto (fun s : ℕ ↦ (a * (s : ℝ) + b) / (c * (s : ℝ) + d)) Filter.atTop
      (𝓝 (a / c)) := by
  have hinv : Filter.Tendsto (fun s : ℕ ↦ (s : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum : Filter.Tendsto (fun s : ℕ ↦ a + b * (s : ℝ)⁻¹) Filter.atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.add (hinv.const_mul b)
  have hden : Filter.Tendsto (fun s : ℕ ↦ c + d * (s : ℝ)⁻¹) Filter.atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.add (hinv.const_mul d)
  refine (hnum.div hden hc).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with s hs
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change (a + b * (s : ℝ)⁻¹) / (c + d * (s : ℝ)⁻¹) = (a * (s : ℝ) + b) / (c * (s : ℝ) + d)
  rw [← mul_div_mul_right (a + b * (s : ℝ)⁻¹) (c + d * (s : ℝ)⁻¹) hs0]
  congr 1 <;> field_simp

private lemma tendsto_range_prod_four (k : ℕ) :
    Filter.Tendsto
      (fun s : ℕ ↦
        ∏ j ∈ Finset.range k,
          (2 * (2 * ((s + j : ℕ) : ℝ) + 1) / (((s + j : ℕ) : ℝ) + 1)))
      Filter.atTop (𝓝 ((4 : ℝ) ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.prod_range_succ, pow_succ]
    refine ih.mul ?_
    have hj := tendsto_linear_ratio_atTop 4 (4 * (k : ℝ) + 2) 1 ((k : ℝ) + 1) one_ne_zero
    rw [div_one] at hj
    refine hj.congr' (Filter.Eventually.of_forall fun s ↦ ?_)
    push_cast
    congr 1 <;> ring

/-- Scaling limit of `(s : ℝ)⁻¹ * emdExpVal s n` as `s → ∞` to Frohmader–Volkmer's closed factorial
formula for `1 ≤ n`. -/
theorem tendsto_inv_mul_emdExpVal_fv {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto (fun s : ℕ ↦ (s : ℝ)⁻¹ * emdExpVal s n) Filter.atTop
      (𝓝 ((2 : ℝ) ^ (2 * (n : ℤ) - 3) * ((n - 1 : ℕ) : ℝ) /
        (((2 * n - 1).factorial : ℕ) : ℝ) * ((((n - 1).factorial : ℕ) : ℝ) ^ 2))) := by
  have hmid :
      Filter.Tendsto (fun s : ℕ ↦ ((s : ℝ) + (n : ℝ)) / (2 * (s : ℝ) + 1)) Filter.atTop
        (𝓝 (1 / 2)) := by
    simpa only [one_mul] using tendsto_linear_ratio_atTop 1 (n : ℝ) 2 1 (by norm_num)
  have hprod := tendsto_range_prod_four (n - 1)
  have hrhs :=
    ((hmid.const_mul
      (((n - 1 : ℕ) : ℝ) *
        ((((n - 1).factorial : ℕ) : ℝ) ^ 2 / ((2 * n - 1).factorial : ℝ)))).mul hprod)
  have hlim_eq :
      ((n - 1 : ℕ) : ℝ) * ((((n - 1).factorial : ℕ) : ℝ) ^ 2 / ((2 * n - 1).factorial : ℝ)) *
          (1 / 2) * (4 : ℝ) ^ (n - 1) =
        (2 : ℝ) ^ (2 * (n : ℤ) - 3) * ((n - 1 : ℕ) : ℝ) /
          (((2 * n - 1).factorial : ℕ) : ℝ) * ((((n - 1).factorial : ℕ) : ℝ) ^ 2) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Nat.add_sub_cancel]
    have hz :
        (2 : ℝ) ^ (2 * ((m + 1 : ℕ) : ℤ) - 3) = (1 / 2 : ℝ) * (4 : ℝ) ^ m := by
      have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ ((2 * m : ℕ) : ℤ) := by
        rw [zpow_natCast, pow_mul]
        norm_num
      have h2 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) := by norm_num
      have hexp : 2 * ((m + 1 : ℕ) : ℤ) - 3 = -1 + ((2 * m : ℕ) : ℤ) := by omega
      rw [h4, h2, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hexp]
    rw [hz]
    ring
  rw [← hlim_eq]
  refine hrhs.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with s hs
  exact (inv_mul_emdExpVal_eq_prod hs hn).symm

/-- Scaling limit of `(s : ℝ)⁻¹ * emdExpVal s n` as `s → ∞` to the Gamma-function closed form
`\frac{\sqrt{\pi} (n - 1) \Gamma(n)}{4 \Gamma(n + 1/2)}` for `1 ≤ n`. -/
theorem tendsto_inv_mul_emdExpVal {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto (fun s : ℕ ↦ (s : ℝ)⁻¹ * emdExpVal s n) Filter.atTop
      (𝓝 (Real.sqrt Real.pi * ((n - 1 : ℕ) : ℝ) * Real.Gamma (n : ℝ) /
        (4 * Real.Gamma ((n : ℝ) + 1 / 2)))) := by
  rw [gamma_formula_eq_fv_factorial hn]
  exact tendsto_inv_mul_emdExpVal_fv hn

/-! ### Concrete non-vacuity witnesses -/

/-- Non-vacuity witness at `n = 5` and `n = 6` verifying the explicit polynomial formulas, strict
increase up to `⌊n / 2⌋`, degree-`n` Lefschetz property, shifted support Lefschetz property, and
rational-field coefficient specialization. -/
theorem explicitFormulas_NPoly_witness :
    (NPoly 5).coeff 1 = 40 ∧
      (NPoly 5).coeff 2 = 216 ∧
      (NPoly 5).coeff 3 = 216 ∧
      (NPoly 5).coeff 1 < (NPoly 5).coeff 2 ∧
      (NPoly 6).coeff 1 < (NPoly 6).coeff 2 ∧
      (NPoly 6).coeff 2 < (NPoly 6).coeff 3 ∧
      PaperLib.Polynomial.IsLefschetzAt 5 (NPoly 5) ∧
      PaperLib.Polynomial.IsLefschetzAt 6 (NPoly 6) ∧
      PaperLib.Polynomial.IsLefschetzAt 3 ((NPoly 5) /ₘ Polynomial.X) ∧
      ((NPoly 5).map (Int.castRingHom ℚ)).coeff 2 = 216 := by
  have hc5_1 : (NPoly 5).coeff 1 = 40 := by
    have h := mul_coeff_NPoly_eq (n := 5) (by decide) 1
    rw [ite_eq_left (by decide), show Nat.choose 12 3 = 220 by decide] at h
    omega
  have hc5_2 : (NPoly 5).coeff 2 = 216 := by
    have h := mul_coeff_NPoly_eq (n := 5) (by decide) 2
    rw [ite_eq_left (by decide), show Nat.choose 12 5 = 792 by decide] at h
    omega
  have hc5_3 : (NPoly 5).coeff 3 = 216 := by
    rw [show (3 : ℕ) = 5 - 2 by rfl, coeff_NPoly_sub 5 (by decide), hc5_2]
  have hmap : ((NPoly 5).map (Int.castRingHom ℚ)).coeff 2 = 216 := by
    rw [coeff_NPoly_map_eq (K := ℚ) (by decide) 2, ite_eq_left (by decide),
      show Nat.choose 12 5 = 792 by decide]
    norm_num
  exact ⟨hc5_1, hc5_2, hc5_3,
    strictMonoOn_coeff_NPoly 5 ⟨le_rfl, by decide⟩ ⟨by decide, by decide⟩ (by decide),
    strictMonoOn_coeff_NPoly 6 ⟨le_rfl, by decide⟩ ⟨by decide, by decide⟩ (by decide),
    strictMonoOn_coeff_NPoly 6 ⟨by decide, by decide⟩ ⟨by decide, le_rfl⟩ (by decide),
    isLefschetzAt_NPoly 5, isLefschetzAt_NPoly 6,
    isLefschetzAt_NPoly_divByMonic_X (n := 5) (by decide), hmap⟩

/-- Joint intended-domain non-vacuity witness at `(s, n) = (2, 3)` verifying probability-measure
normalization, `#C(2, 3) = 6`, `[t^2] H'_3(t) = 56`, exact rational and real expected EMD
`14 / 9`, normalized ratio `7 / 9`, and the `n = 3` scaling limit `8 / 15`. -/
theorem emdExpVal_two_three_witness :
    MeasureTheory.IsProbabilityMeasure (emdUniformMeasure 2 3) ∧
      #(weakCompositionsFin 2 3) = 6 ∧
      PowerSeries.coeff 2 (HDeriv 3) = 56 ∧
      (∑ α ∈ weakCompositionsFin 2 3, ∑ β ∈ weakCompositionsFin 2 3, (compositionEMD α β : ℚ)) /
          ((#(weakCompositionsFin 2 3) : ℚ) ^ 2) = 14 / 9 ∧
      emdExpVal 2 3 = 14 / 9 ∧
      (2 : ℝ)⁻¹ * emdExpVal 2 3 = 7 / 9 ∧
      Real.sqrt Real.pi * ((3 - 1 : ℕ) : ℝ) * Real.Gamma (3 : ℝ) /
          (4 * Real.Gamma ((3 : ℝ) + 1 / 2)) = 8 / 15 ∧
      Filter.Tendsto (fun s : ℕ ↦ (s : ℝ)⁻¹ * emdExpVal s 3) Filter.atTop (𝓝 (8 / 15)) := by
  have hcard : #(weakCompositionsFin 2 3) = 6 := by
    rw [card_weakCompositionsFin 2 (by decide)]
    decide
  have hcoeff : PowerSeries.coeff 2 (HDeriv 3) = 56 := by
    rw [coeff_HDeriv_eq_symmDiffSumDiag 2 (by decide),
      show 3 - 1 = 2 by rfl, YoungDiagram.symmDiffSumDiag_two_two]
    rfl
  have hq :
      (∑ α ∈ weakCompositionsFin 2 3, ∑ β ∈ weakCompositionsFin 2 3, (compositionEMD α β : ℚ)) /
          ((#(weakCompositionsFin 2 3) : ℚ) ^ 2) = 14 / 9 := by
    rw [sum_compositionEMD_div_eq 2 (by decide), show Nat.choose 10 5 = 252 by decide,
      show Nat.choose 4 2 = 6 by decide]
    norm_num
  have hexp : emdExpVal 2 3 = 14 / 9 := by
    rw [emdExpVal_eq 2 (by decide), show Nat.choose 10 5 = 252 by decide,
      show Nat.choose 4 2 = 6 by decide]
    norm_num
  have hgamma :
      Real.sqrt Real.pi * ((3 - 1 : ℕ) : ℝ) * Real.Gamma (3 : ℝ) /
          (4 * Real.Gamma ((3 : ℝ) + 1 / 2)) = 8 / 15 := by
    have hg := gamma_formula_eq_fv_factorial (n := 3) (by decide)
    have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3] at hg
    exact hg.trans (by norm_num [Nat.factorial])
  have htend :
      Filter.Tendsto (fun s : ℕ ↦ (s : ℝ)⁻¹ * emdExpVal s 3) Filter.atTop (𝓝 (8 / 15)) := by
    have h := tendsto_inv_mul_emdExpVal (n := 3) (by decide)
    have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rwa [h3, hgamma] at h
  exact ⟨isProbabilityMeasure_emdUniformMeasure 2 (by decide), hcard, hcoeff, hq, hexp,
    by rw [hexp]; norm_num, hgamma, htend⟩

end Papers.arxiv_2307_02652
