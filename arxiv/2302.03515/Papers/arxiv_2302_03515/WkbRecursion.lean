module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. V. Sukumar, "Comment on WKB series of
   all orders", arXiv:2302.03515 (v1), https://arxiv.org/abs/2302.03515. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv

/-!
# WKB Substitution and Recursion Relations

This module formalizes the formal power-series WKB substitution (`eq:I1`--`eq:I4`), truncated
analytic WKB ODE identities over `ℂ` and `ℝ`, the WKB derivative recursion (`eq:B1`--`eq:B3`),
and the rescaled odd/even recursion (`eq:A1`) from C. V. Sukumar,
"Comment on WKB Series Of All Orders".

## Main declarations

- `wkb_powerSeries_coeff_iff`: formal power-series equivalence for `eq:I3`--`eq:I4`.
- `wkb_truncated_residual_eq`, `hasDerivAt_wkbWave_complex`, `wkb_secondDeriv_eq_complex`,
  `wkb_truncated_residual_eq_complex`, `hasDerivAt_wkbWave_real`, `wkb_secondDeriv_eq_real`,
  `wkb_truncated_residual_eq_real`, `wkb_series_secondDeriv_eq_complex`,
  `wkb_series_residual_eq_complex`, `wkb_series_ode_eq_zero_complex`,
  `wkb_series_schrodinger_eq_zero`, `wkb_truncated_asymptotic_iff_complex`: truncated and
  infinite-series WKB ODE identities, asymptotic equivalence as `ε → 0`, and explicit
  `O(ε^(N+1))` remainder formulas over `ℂ` and `ℝ`.
- `wkbT`, `wkbF`, `wkbG`, `wkbT_riccati_rec`, `wkb_truncated_residual_wkbT_complex`,
  `wkbT_eq_of_riccati_rec`, `wkbT_eq_deriv_div_sub`, `wkbF_rec`: WKB recursion (`eq:I4`,
  `eq:B1`--`eq:B3`) and rescaled odd-term recursion (`eq:A1`).

All declarations are proved under standard Lean axioms.

Source correspondence: arXiv:2302.03515v1, Section 1 (`eq:I1`--`eq:I4`, L29--40) and
Section 2 (`eq:B1`--`eq:B3`, `eq:A1`, L74--91).
Formalization notes: None in this module (note `eq:A1` in L89, L91 holds for `n ≥ 1`, as
`F_0 ≠ G_0'`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_03515

section FormalWkb

private lemma sum_antidiagonal_eq_endpoints_add_Icc {𝕜 : Type*} [CommRing 𝕜]
    (T : ℕ → 𝕜) (m : ℕ) :
    ∑ p ∈ Finset.antidiagonal (m + 1), T p.1 * T p.2 =
      2 * T 0 * T (m + 1) + ∑ j ∈ Finset.Icc 1 m, T j * T (m + 1 - j) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ T i * T j) (m + 1)]
  have hrng : Finset.range (m + 1 + 1) = insert (m + 1) (insert 0 (Finset.Icc 1 m)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrng, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  simp only [Nat.sub_self, Nat.sub_zero]
  ring

private lemma sum_range_sq_mul_eq {𝕜 : Type*} [CommRing 𝕜] (T : ℕ → 𝕜) (ε : 𝕜) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), ε ^ n * T n) ^ 2 =
      (T 0) ^ 2 +
        ∑ k ∈ Finset.Icc 1 N,
          ε ^ k * (2 * T 0 * T k + ∑ j ∈ Finset.Icc 1 (k - 1), T j * T (k - j)) +
        ∑ k ∈ Finset.Icc (N + 1) (2 * N),
          ε ^ k * ∑ j ∈ Finset.Icc (k - N) N, T j * T (k - j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_sq, ih]
    have hsplit :
        2 * (∑ n ∈ Finset.range (N + 1), ε ^ n * T n) * (ε ^ (N + 1) * T (N + 1)) =
          ε ^ (N + 1) * (2 * T 0 * T (N + 1)) +
            ∑ k ∈ Finset.Icc (N + 2) (2 * N + 1),
              ε ^ k * (2 * T (k - (N + 1)) * T (N + 1)) := by
      have h0 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [h0, Finset.sum_insert (by simp), pow_zero, one_mul, mul_add, Finset.mul_sum,
        add_mul, Finset.sum_mul]
      congr 1
      · ring
      · refine Finset.sum_bij (fun j _ ↦ j + (N + 1)) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ _ j₂ _ h; omega
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          exact ⟨k - (N + 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j _
          rw [show j + (N + 1) - (N + 1) = j by omega, pow_add]
          ring
    have hlo :
        ∑ k ∈ Finset.Icc 1 (N + 1),
            ε ^ k * (2 * T 0 * T k + ∑ j ∈ Finset.Icc 1 (k - 1), T j * T (k - j)) =
          (∑ k ∈ Finset.Icc 1 N,
              ε ^ k * (2 * T 0 * T k + ∑ j ∈ Finset.Icc 1 (k - 1), T j * T (k - j))) +
            ε ^ (N + 1) * (2 * T 0 * T (N + 1) +
              ∑ j ∈ Finset.Icc 1 N, T j * T (N + 1 - j)) := by
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      simp only [Nat.add_sub_cancel, add_comm]
    have hhi :
        ∑ k ∈ Finset.Icc (N + 2) (2 * (N + 1)),
            ε ^ k * ∑ j ∈ Finset.Icc (k - (N + 1)) (N + 1), T j * T (k - j) =
          (∑ k ∈ Finset.Icc (N + 2) (2 * N),
              ε ^ k * ∑ j ∈ Finset.Icc (k - (N + 1)) (N + 1), T j * T (k - j)) +
            (if N = 0 then 0 else ε ^ (2 * N + 1) * (2 * T N * T (N + 1))) +
            ε ^ (2 * N + 2) * T (N + 1) ^ 2 := by
      cases N with
      | zero =>
        simp only [Nat.zero_add, mul_one, mul_zero, ↓reduceIte, add_zero]
        have h22 : Finset.Icc 2 2 = {2} := by decide
        have h11 : Finset.Icc 1 1 = {1} := by decide
        rw [h22, Finset.sum_singleton, h11, Finset.sum_singleton]
        simp [sq]
      | succ M =>
        have h1 :
            Finset.Icc (M + 1 + 2) (2 * (M + 1 + 1)) =
              insert (2 * (M + 1) + 2) (insert (2 * (M + 1) + 1)
                (Finset.Icc (M + 1 + 2) (2 * (M + 1)))) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have ha : Finset.Icc (2 * (M + 1) + 2 - (M + 1 + 1)) (M + 1 + 1) = {M + 2} := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
        have hb : Finset.Icc (2 * (M + 1) + 1 - (M + 1 + 1)) (M + 1 + 1) = {M + 1, M + 2} := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
        rw [ha, hb, Finset.sum_singleton, Finset.sum_pair (by omega)]
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have he1 : 2 * (M + 1) + 1 - (M + 1) = M + 2 := by omega
        have he2 : 2 * (M + 1) + 1 - (M + 2) = M + 1 := by omega
        have he3 : 2 * (M + 1) + 2 - (M + 2) = M + 2 := by omega
        rw [he1, he2, he3]
        ring
    have hhi_split :
        ∑ k ∈ Finset.Icc (N + 1) (2 * N),
            ε ^ k * ∑ j ∈ Finset.Icc (k - N) N, T j * T (k - j) +
          ∑ k ∈ Finset.Icc (N + 2) (2 * N + 1),
            ε ^ k * (2 * T (k - (N + 1)) * T (N + 1)) =
          ε ^ (N + 1) * ∑ j ∈ Finset.Icc 1 N, T j * T (N + 1 - j) +
            (∑ k ∈ Finset.Icc (N + 2) (2 * N),
              ε ^ k * ∑ j ∈ Finset.Icc (k - (N + 1)) (N + 1), T j * T (k - j)) +
            if N = 0 then 0 else ε ^ (2 * N + 1) * (2 * T N * T (N + 1)) := by
      cases N with
      | zero => simp
      | succ M =>
        have hA :
            Finset.Icc (M + 1 + 1) (2 * (M + 1)) =
              insert (M + 2) (Finset.Icc (M + 3) (2 * (M + 1))) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hB :
            Finset.Icc (M + 3) (2 * (M + 1) + 1) =
              insert (2 * (M + 1) + 1) (Finset.Icc (M + 3) (2 * (M + 1))) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hA, Finset.sum_insert (by simp), hB, Finset.sum_insert (by simp)]
        have hsub : M + 2 - (M + 1) = 1 := by omega
        rw [hsub, ← add_assoc, add_assoc (ε ^ (M + 2) * _)]
        have hm :
            ∑ k ∈ Finset.Icc (M + 3) (2 * (M + 1)),
                ε ^ k * ∑ j ∈ Finset.Icc (k - (M + 1)) (M + 1), T j * T (k - j) +
              ∑ k ∈ Finset.Icc (M + 3) (2 * (M + 1)),
                ε ^ k * (2 * T (k - (M + 2)) * T (M + 2)) =
              ∑ k ∈ Finset.Icc (M + 3) (2 * (M + 1)),
                ε ^ k * ∑ j ∈ Finset.Icc (k - (M + 2)) (M + 2), T j * T (k - j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          have hlo_j : Finset.Icc (k - (M + 2)) (M + 2) =
              insert (k - (M + 2)) (insert (M + 2) (Finset.Icc (k - (M + 1)) (M + 1))) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hne1 : k - (M + 2) ∉ insert (M + 2) (Finset.Icc (k - (M + 1)) (M + 1)) := by
            simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          have hne2 : M + 2 ∉ Finset.Icc (k - (M + 1)) (M + 1) := by
            simp only [Finset.mem_Icc]; omega
          rw [hlo_j, Finset.sum_insert hne1, Finset.sum_insert hne2]
          have hkk : k - (k - (M + 2)) = M + 2 := by omega
          rw [hkk]
          ring
        have he1 : 2 * (M + 1) + 1 - (M + 2) = M + 1 := by omega
        simp only [Nat.succ_ne_zero, ↓reduceIte, he1]
        have hM1 : M + 1 + 1 = M + 2 := rfl
        have hM2 : M + 1 + 2 = M + 3 := rfl
        rw [hM1, hM2] at *
        linear_combination hm
    rw [hsplit, hlo, hhi]
    linear_combination hhi_split

/-- Formal WKB power-series substitution (`eq:I3`--`eq:I4`): the Riccati power-series equation
`(mk T)^2 + X * mk T' = C q` holds if and only if `(T 0)^2 = q` and the recursion (`eq:I4`)
holds for all `n ≥ 1`. -/
theorem wkb_powerSeries_coeff_iff {𝕜 : Type*} [CommRing 𝕜]
    (T T' : ℕ → 𝕜) (q : 𝕜) :
    PowerSeries.mk T ^ 2 + PowerSeries.X * PowerSeries.mk T' = PowerSeries.C q ↔
      (T 0) ^ 2 = q ∧ ∀ n : ℕ, 1 ≤ n →
        2 * T 0 * T n + (∑ j ∈ Finset.Icc 1 (n - 1), T j * T (n - j)) + T' (n - 1) = 0 := by
  rw [PowerSeries.ext_iff]
  constructor
  · intro h
    refine ⟨?_, fun n hn ↦ ?_⟩
    · have h0 := h 0
      simpa [sq, PowerSeries.coeff_mul] using h0
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
      have hm := h (m + 1)
      simp only [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_succ_C] at hm
      rw [sq, PowerSeries.coeff_mul] at hm
      simp_rw [PowerSeries.coeff_mk, sum_antidiagonal_eq_endpoints_add_Icc] at hm
      simpa using hm
  · rintro ⟨h0, hrec⟩ n
    cases n with
    | zero => simpa [sq, PowerSeries.coeff_mul] using h0
    | succ m =>
      have hm := hrec (m + 1) (Nat.succ_pos m)
      simp only [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_succ_C]
      rw [sq, PowerSeries.coeff_mul]
      simp_rw [PowerSeries.coeff_mk, sum_antidiagonal_eq_endpoints_add_Icc]
      simpa using hm

/-- Algebraic cancellation identity for the truncated WKB polynomial residual: if `(T 0)^2 = Q`
and the WKB recursion (`eq:I4`) holds for `1 ≤ n ≤ N`, all coefficients of `ε^0, ..., ε^N` vanish,
leaving an explicit `O(ε^(N+1))` remainder. -/
theorem wkb_truncated_residual_eq {𝕜 : Type*} [CommRing 𝕜]
    (T T' : ℕ → 𝕜) (Q ε : 𝕜) (N : ℕ)
    (h0 : (T 0) ^ 2 = Q)
    (hrec : ∀ n ∈ Finset.Icc 1 N,
      2 * T 0 * T n + (∑ j ∈ Finset.Icc 1 (n - 1), T j * T (n - j)) + T' (n - 1) = 0) :
    (∑ n ∈ Finset.range (N + 1), ε ^ n * T n) ^ 2 +
      ε * (∑ n ∈ Finset.range (N + 1), ε ^ n * T' n) - Q =
      ε ^ (N + 1) * (T' N + ∑ k ∈ Finset.Icc (N + 1) (2 * N), ε ^ (k - (N + 1)) *
        ∑ j ∈ Finset.Icc (k - N) N, T j * T (k - j)) := by
  rw [sum_range_sq_mul_eq, h0, Finset.sum_range_succ, mul_add, Finset.mul_sum]
  have hshift :
      ∑ n ∈ Finset.range N, ε * (ε ^ n * T' n) =
        ∑ k ∈ Finset.Icc 1 N, ε ^ k * T' (k - 1) := by
    refine Finset.sum_bij (fun n _ ↦ n + 1) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_range, Finset.mem_Icc] at hn ⊢; omega
    · intro n₁ _ n₂ _ h; omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro n _
      rw [Nat.add_sub_cancel, pow_succ']
      ring
  have hcancel :
      (∑ k ∈ Finset.Icc 1 N,
          ε ^ k * (2 * T 0 * T k + ∑ j ∈ Finset.Icc 1 (k - 1), T j * T (k - j))) +
        ∑ k ∈ Finset.Icc 1 N, ε ^ k * T' (k - 1) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [← mul_add, hrec k hk, mul_zero]
  have hrem :
      ∑ k ∈ Finset.Icc (N + 1) (2 * N),
          ε ^ k * ∑ j ∈ Finset.Icc (k - N) N, T j * T (k - j) =
        ε ^ (N + 1) * ∑ k ∈ Finset.Icc (N + 1) (2 * N),
          ε ^ (k - (N + 1)) * ∑ j ∈ Finset.Icc (k - N) N, T j * T (k - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk.1]
  rw [hshift, hrem]
  linear_combination hcancel

end FormalWkb

section AnalyticWkb

/-- First derivative of the truncated complex WKB wave function `exp (ε⁻¹ * ∑ ε^n S_n(x))`. -/
theorem hasDerivAt_wkbWave_complex (S T : ℕ → ℂ → ℂ) (N : ℕ) (ε x : ℂ)
    (hS : ∀ n ≤ N, HasDerivAt (S n) (T n x) x) :
    HasDerivAt
      (fun y ↦ Complex.exp (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * S n y))
      ((ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * T n x) *
        Complex.exp (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * S n x)) x := by
  have hsum : HasDerivAt (fun y ↦ ∑ n ∈ Finset.range (N + 1), ε ^ n * S n y)
      (∑ n ∈ Finset.range (N + 1), ε ^ n * T n x) x := by
    simpa using HasDerivAt.fun_sum fun n hn ↦
      (hS n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).const_mul (ε ^ n)
  convert (hsum.const_mul ε⁻¹).cexp using 1
  ring

/-- Derivative of the formal first-derivative expression of the truncated complex WKB wave
function at `x`. -/
theorem hasDerivAt_wkbWaveDeriv_complex (S T T' : ℕ → ℂ → ℂ) (N : ℕ) (ε x : ℂ)
    (hS : ∀ n ≤ N, HasDerivAt (S n) (T n x) x)
    (hT : ∀ n ≤ N, HasDerivAt (T n) (T' n x) x) :
    HasDerivAt
      (fun y ↦ (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * T n y) *
        Complex.exp (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * S n y))
      (((ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * T' n x) +
        (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * T n x) ^ 2) *
        Complex.exp (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * S n x)) x := by
  have hTsum : HasDerivAt (fun y ↦ ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * T n y)
      (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * T' n x) x := by
    have hs : HasDerivAt (fun y ↦ ∑ n ∈ Finset.range (N + 1), ε ^ n * T n y)
        (∑ n ∈ Finset.range (N + 1), ε ^ n * T' n x) x := by
      simpa using HasDerivAt.fun_sum fun n hn ↦
        (hT n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).const_mul (ε ^ n)
    exact hs.const_mul ε⁻¹
  have hψ := hasDerivAt_wkbWave_complex S T N ε x hS
  convert hTsum.mul hψ using 1
  ring

/-- Second `HasDerivAt` of the truncated complex WKB wave function when `S_n` is differentiable in
a neighborhood of `x`. -/
theorem wkb_secondDeriv_hasDerivAt_complex (S T T' : ℕ → ℂ → ℂ) (N : ℕ) (ε x : ℂ)
    (hS : ∀ᶠ y in nhds x, ∀ n ≤ N, HasDerivAt (S n) (T n y) y)
    (hT : ∀ n ≤ N, HasDerivAt (T n) (T' n x) x) :
    HasDerivAt
      (deriv fun y ↦ Complex.exp (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * S n y))
      (((ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * T' n x) +
        (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * T n x) ^ 2) *
        Complex.exp (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * S n x)) x := by
  have hx := hS.self_of_nhds
  have h2 := hasDerivAt_wkbWaveDeriv_complex S T T' N ε x hx hT
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hS] with y hy
  exact (hasDerivAt_wkbWave_complex S T N ε y hy).deriv

/-- Truncated complex WKB ODE identity: `ε^2 ψ''(x)` equals `((∑ ε^n T_n)^2 + ε ∑ ε^n T'_n) ψ(x)`
for `ε ≠ 0`. -/
theorem wkb_secondDeriv_eq_complex (S T T' : ℕ → ℂ → ℂ) (N : ℕ) (ε x : ℂ)
    (hε : ε ≠ 0)
    (hS : ∀ᶠ y in nhds x, ∀ n ≤ N, HasDerivAt (S n) (T n y) y)
    (hT : ∀ n ≤ N, HasDerivAt (T n) (T' n x) x) :
    let ψ := fun y ↦ Complex.exp (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * S n y)
    ε ^ 2 * deriv (deriv ψ) x =
      ((∑ n ∈ Finset.range (N + 1), ε ^ n * T n x) ^ 2 +
        ε * ∑ n ∈ Finset.range (N + 1), ε ^ n * T' n x) * ψ x := by
  intro ψ
  rw [(wkb_secondDeriv_hasDerivAt_complex S T T' N ε x hS hT).deriv]
  have halg :
      ε ^ 2 * ((ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * T' n x) +
        (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * T n x) ^ 2) =
        (∑ n ∈ Finset.range (N + 1), ε ^ n * T n x) ^ 2 +
          ε * ∑ n ∈ Finset.range (N + 1), ε ^ n * T' n x := by
    field_simp
    ring
  linear_combination ψ x * halg

/-- Truncated complex WKB residual identity: when `(T_0 x)^2 = Q x` and `eq:I4` holds for
`1 ≤ n ≤ N`, `ε^2 ψ''(x) - Q(x) ψ(x)` is explicitly `O(ε^(N+1))`. -/
theorem wkb_truncated_residual_eq_complex (S T T' : ℕ → ℂ → ℂ) (Q : ℂ → ℂ) (N : ℕ) (ε x : ℂ)
    (hε : ε ≠ 0)
    (hS : ∀ᶠ y in nhds x, ∀ n ≤ N, HasDerivAt (S n) (T n y) y)
    (hT : ∀ n ≤ N, HasDerivAt (T n) (T' n x) x)
    (h0 : (T 0 x) ^ 2 = Q x)
    (hrec : ∀ n ∈ Finset.Icc 1 N,
      2 * T 0 x * T n x + (∑ j ∈ Finset.Icc 1 (n - 1), T j x * T (n - j) x) +
        T' (n - 1) x = 0) :
    let ψ := fun y ↦ Complex.exp (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * S n y)
    ε ^ 2 * deriv (deriv ψ) x - Q x * ψ x =
      ε ^ (N + 1) * (T' N x + ∑ k ∈ Finset.Icc (N + 1) (2 * N), ε ^ (k - (N + 1)) *
        ∑ j ∈ Finset.Icc (k - N) N, T j x * T (k - j) x) * ψ x := by
  intro ψ
  rw [wkb_secondDeriv_eq_complex S T T' N ε x hε hS hT]
  have hres := wkb_truncated_residual_eq (fun n ↦ T n x) (fun n ↦ T' n x) (Q x) ε N h0 hrec
  linear_combination ψ x * hres

/-- First derivative of the truncated real WKB wave function `Real.exp (ε⁻¹ * ∑ ε^n S_n(x))`. -/
theorem hasDerivAt_wkbWave_real (S T : ℕ → ℝ → ℝ) (N : ℕ) (ε x : ℝ)
    (hS : ∀ n ≤ N, HasDerivAt (S n) (T n x) x) :
    HasDerivAt
      (fun y ↦ Real.exp (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * S n y))
      ((ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * T n x) *
        Real.exp (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * S n x)) x := by
  have hsum : HasDerivAt (fun y ↦ ∑ n ∈ Finset.range (N + 1), ε ^ n * S n y)
      (∑ n ∈ Finset.range (N + 1), ε ^ n * T n x) x := by
    simpa using HasDerivAt.fun_sum fun n hn ↦
      (hS n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).const_mul (ε ^ n)
  convert (hsum.const_mul ε⁻¹).exp using 1
  ring

/-- Derivative of the formal first-derivative expression of the truncated real WKB wave function
at `x`. -/
theorem hasDerivAt_wkbWaveDeriv_real (S T T' : ℕ → ℝ → ℝ) (N : ℕ) (ε x : ℝ)
    (hS : ∀ n ≤ N, HasDerivAt (S n) (T n x) x)
    (hT : ∀ n ≤ N, HasDerivAt (T n) (T' n x) x) :
    HasDerivAt
      (fun y ↦ (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * T n y) *
        Real.exp (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * S n y))
      (((ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * T' n x) +
        (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * T n x) ^ 2) *
        Real.exp (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * S n x)) x := by
  have hTsum : HasDerivAt (fun y ↦ ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * T n y)
      (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * T' n x) x := by
    have hs : HasDerivAt (fun y ↦ ∑ n ∈ Finset.range (N + 1), ε ^ n * T n y)
        (∑ n ∈ Finset.range (N + 1), ε ^ n * T' n x) x := by
      simpa using HasDerivAt.fun_sum fun n hn ↦
        (hT n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).const_mul (ε ^ n)
    exact hs.const_mul ε⁻¹
  have hψ := hasDerivAt_wkbWave_real S T N ε x hS
  convert hTsum.mul hψ using 1
  ring

/-- Second `HasDerivAt` of the truncated real WKB wave function when `S_n` is differentiable in a
neighborhood of `x`. -/
theorem wkb_secondDeriv_hasDerivAt_real (S T T' : ℕ → ℝ → ℝ) (N : ℕ) (ε x : ℝ)
    (hS : ∀ᶠ y in nhds x, ∀ n ≤ N, HasDerivAt (S n) (T n y) y)
    (hT : ∀ n ≤ N, HasDerivAt (T n) (T' n x) x) :
    HasDerivAt
      (deriv fun y ↦ Real.exp (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * S n y))
      (((ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * T' n x) +
        (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * T n x) ^ 2) *
        Real.exp (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * S n x)) x := by
  have hx := hS.self_of_nhds
  have h2 := hasDerivAt_wkbWaveDeriv_real S T T' N ε x hx hT
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hS] with y hy
  exact (hasDerivAt_wkbWave_real S T N ε y hy).deriv

/-- Truncated real WKB ODE identity: `ε^2 ψ''(x)` equals `((∑ ε^n T_n)^2 + ε ∑ ε^n T'_n) ψ(x)`
for `ε ≠ 0`. -/
theorem wkb_secondDeriv_eq_real (S T T' : ℕ → ℝ → ℝ) (N : ℕ) (ε x : ℝ)
    (hε : ε ≠ 0)
    (hS : ∀ᶠ y in nhds x, ∀ n ≤ N, HasDerivAt (S n) (T n y) y)
    (hT : ∀ n ≤ N, HasDerivAt (T n) (T' n x) x) :
    let ψ := fun y ↦ Real.exp (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * S n y)
    ε ^ 2 * deriv (deriv ψ) x =
      ((∑ n ∈ Finset.range (N + 1), ε ^ n * T n x) ^ 2 +
        ε * ∑ n ∈ Finset.range (N + 1), ε ^ n * T' n x) * ψ x := by
  intro ψ
  rw [(wkb_secondDeriv_hasDerivAt_real S T T' N ε x hS hT).deriv]
  have halg :
      ε ^ 2 * ((ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * T' n x) +
        (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * T n x) ^ 2) =
        (∑ n ∈ Finset.range (N + 1), ε ^ n * T n x) ^ 2 +
          ε * ∑ n ∈ Finset.range (N + 1), ε ^ n * T' n x := by
    field_simp
    ring
  linear_combination ψ x * halg

/-- Truncated real WKB residual identity: when `(T_0 x)^2 = Q x` and `eq:I4` holds for
`1 ≤ n ≤ N`, `ε^2 ψ''(x) - Q(x) ψ(x)` is explicitly `O(ε^(N+1))`. -/
theorem wkb_truncated_residual_eq_real (S T T' : ℕ → ℝ → ℝ) (Q : ℝ → ℝ) (N : ℕ) (ε x : ℝ)
    (hε : ε ≠ 0)
    (hS : ∀ᶠ y in nhds x, ∀ n ≤ N, HasDerivAt (S n) (T n y) y)
    (hT : ∀ n ≤ N, HasDerivAt (T n) (T' n x) x)
    (h0 : (T 0 x) ^ 2 = Q x)
    (hrec : ∀ n ∈ Finset.Icc 1 N,
      2 * T 0 x * T n x + (∑ j ∈ Finset.Icc 1 (n - 1), T j x * T (n - j) x) +
        T' (n - 1) x = 0) :
    let ψ := fun y ↦ Real.exp (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * S n y)
    ε ^ 2 * deriv (deriv ψ) x - Q x * ψ x =
      ε ^ (N + 1) * (T' N x + ∑ k ∈ Finset.Icc (N + 1) (2 * N), ε ^ (k - (N + 1)) *
        ∑ j ∈ Finset.Icc (k - N) N, T j x * T (k - j) x) * ψ x := by
  intro ψ
  rw [wkb_secondDeriv_eq_real S T T' N ε x hε hS hT]
  have hres := wkb_truncated_residual_eq (fun n ↦ T n x) (fun n ↦ T' n x) (Q x) ε N h0 hrec
  linear_combination ψ x * hres

/-- Infinite-series complex WKB ODE identity (`eq:I1`--`eq:I2`, `main.tex:30-35`) under termwise
differentiability of `∑ ε^n S_n` and `∑ ε^n T_n`. -/
theorem wkb_series_secondDeriv_eq_complex (S T T' : ℕ → ℂ → ℂ) (ε x : ℂ) (hε : ε ≠ 0)
    (hS : ∀ᶠ y in nhds x,
      HasDerivAt (fun z ↦ ∑' n : ℕ, ε ^ n * S n z) (∑' n : ℕ, ε ^ n * T n y) y)
    (hT : HasDerivAt (fun z ↦ ∑' n : ℕ, ε ^ n * T n z) (∑' n : ℕ, ε ^ n * T' n x) x) :
    let ψ := fun y ↦ Complex.exp (ε⁻¹ * ∑' n : ℕ, ε ^ n * S n y)
    ε ^ 2 * deriv (deriv ψ) x =
      ((∑' n : ℕ, ε ^ n * T n x) ^ 2 + ε * ∑' n : ℕ, ε ^ n * T' n x) * ψ x := by
  intro ψ
  have hψ : ∀ y, HasDerivAt (fun z ↦ ∑' n : ℕ, ε ^ n * S n z) (∑' n : ℕ, ε ^ n * T n y) y →
      HasDerivAt ψ ((ε⁻¹ * ∑' n : ℕ, ε ^ n * T n y) * ψ y) y := fun y hy ↦ by
    convert (hy.const_mul ε⁻¹).cexp using 1; ring
  have h2 : HasDerivAt (deriv ψ) (((ε⁻¹ * ∑' n : ℕ, ε ^ n * T' n x) +
      (ε⁻¹ * ∑' n : ℕ, ε ^ n * T n x) ^ 2) * ψ x) x := by
    refine (((hT.const_mul ε⁻¹).mul (hψ x hS.self_of_nhds)).congr_of_eventuallyEq
      ?_).congr_deriv (by ring)
    filter_upwards [hS] with y hy
    exact (hψ y hy).deriv
  rw [h2.deriv]
  have halg : ε ^ 2 * ((ε⁻¹ * ∑' n : ℕ, ε ^ n * T' n x) +
      (ε⁻¹ * ∑' n : ℕ, ε ^ n * T n x) ^ 2) =
      (∑' n : ℕ, ε ^ n * T n x) ^ 2 + ε * ∑' n : ℕ, ε ^ n * T' n x := by field_simp; ring
  linear_combination ψ x * halg

/-- Infinite-series complex WKB residual identity (`eq:I1`--`eq:I2`, `main.tex:30-35`). -/
theorem wkb_series_residual_eq_complex (S T T' : ℕ → ℂ → ℂ) (Q : ℂ → ℂ) (ε x : ℂ) (hε : ε ≠ 0)
    (hS : ∀ᶠ y in nhds x,
      HasDerivAt (fun z ↦ ∑' n : ℕ, ε ^ n * S n z) (∑' n : ℕ, ε ^ n * T n y) y)
    (hT : HasDerivAt (fun z ↦ ∑' n : ℕ, ε ^ n * T n z) (∑' n : ℕ, ε ^ n * T' n x) x) :
    let ψ := fun y ↦ Complex.exp (ε⁻¹ * ∑' n : ℕ, ε ^ n * S n y)
    ε ^ 2 * deriv (deriv ψ) x - Q x * ψ x =
      ((∑' n : ℕ, ε ^ n * T n x) ^ 2 + ε * ∑' n : ℕ, ε ^ n * T' n x - Q x) * ψ x := by
  intro ψ
  rw [wkb_series_secondDeriv_eq_complex S T T' ε x hε hS hT]
  ring

open scoped Topology in
private lemma tendsto_inv_pow_mul_poly (c : ℕ → ℂ) {M k : ℕ} (hk : k < M)
    (hzero : ∀ m < k, c m = 0) :
    Filter.Tendsto (fun ε : ℂ ↦ ε⁻¹ ^ k * ∑ m ∈ Finset.range M, ε ^ m * c m)
      (𝓝[≠] 0) (𝓝 (c k)) := by
  let g : ℂ → ℂ := fun ε ↦ ∑ m ∈ Finset.range M,
    if m = k then c k else if m < k then 0 else ε ^ (m - k) * c m
  have heq : Set.EqOn (fun ε : ℂ ↦ ε⁻¹ ^ k * ∑ m ∈ Finset.range M, ε ^ m * c m) g {0}ᶜ := by
    intro ε (hε : ε ≠ 0)
    dsimp only [g]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs with hmk hlt
    · subst hmk; rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero m hε)]
    · rw [hzero m hlt, mul_zero, mul_zero]
    · rw [← mul_assoc, inv_pow, mul_comm _ (ε ^ m), ← pow_sub₀ ε hε (by omega)]
  have hcont : Continuous g := by
    change Continuous fun ε ↦ ∑ m ∈ Finset.range M,
      if m = k then c k else if m < k then 0 else ε ^ (m - k) * c m
    refine Finset.induction_on (Finset.range M) continuous_const fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    refine Continuous.add ?_ ih
    split_ifs <;> fun_prop
  have hg0 : g 0 = c k := by
    dsimp only [g]
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hne; split_ifs with h1 h2
      · exact (hne h1).elim
      · rfl
      · rw [zero_pow (by omega), zero_mul]
    · intro hk_not; exact (hk_not (Finset.mem_range.mpr hk)).elim
  exact (hg0 ▸ tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)).congr'
    heq.eventuallyEq_nhdsWithin.symm

open scoped Topology in
/-- Asymptotic equivalence for the truncated complex WKB ansatz (`main.tex:36-39`,
`eq:I3`--`eq:I4`): vanishing of all `ε^k` (`k ≤ N`) coefficients of `(ε^2 ψ'' - Q ψ) / ψ` as
`ε → 0` is equivalent to `(T_0 x)^2 = Q x` and the WKB recursion (`eq:I4`) for `1 ≤ n ≤ N`. -/
theorem wkb_truncated_asymptotic_iff_complex (S T T' : ℕ → ℂ → ℂ) (Q : ℂ → ℂ) (N : ℕ) (x : ℂ)
    (hS : ∀ᶠ y in nhds x, ∀ n ≤ N, HasDerivAt (S n) (T n y) y)
    (hT : ∀ n ≤ N, HasDerivAt (T n) (T' n x) x) :
    let ψ := fun ε y ↦ Complex.exp (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * S n y)
    (∀ k ≤ N, Filter.Tendsto
      (fun ε : ℂ ↦ ε⁻¹ ^ k * ((ε ^ 2 * deriv (deriv (ψ ε)) x - Q x * ψ ε x) / ψ ε x))
      (𝓝[≠] 0) (𝓝 0)) ↔
      (T 0 x) ^ 2 = Q x ∧ ∀ n ∈ Finset.Icc 1 N,
        2 * T 0 x * T n x + (∑ j ∈ Finset.Icc 1 (n - 1), T j x * T (n - j) x) +
          T' (n - 1) x = 0 := by
  intro ψ
  let c : ℕ → ℂ := fun k ↦
    (if k = 0 then (T 0 x) ^ 2 - Q x else 0) +
    (if k ∈ Finset.Icc 1 N then
      2 * T 0 x * T k x + ∑ j ∈ Finset.Icc 1 (k - 1), T j x * T (k - j) x else 0) +
    (if k ∈ Finset.Icc (N + 1) (2 * N) then
      ∑ j ∈ Finset.Icc (k - N) N, T j x * T (k - j) x else 0) +
    (if k ∈ Finset.Icc 1 (N + 1) then T' (k - 1) x else 0)
  have hpoly : ∀ ε : ℂ, ε ≠ 0 →
      (ε ^ 2 * deriv (deriv (ψ ε)) x - Q x * ψ ε x) / ψ ε x =
        ∑ m ∈ Finset.range (2 * N + 2), ε ^ m * c m := by
    intro ε hε
    have h2 := wkb_secondDeriv_eq_complex S T T' N ε x hε hS hT
    have hne : ψ ε x ≠ 0 := Complex.exp_ne_zero _
    have hdiv : (ε ^ 2 * deriv (deriv (ψ ε)) x - Q x * ψ ε x) / ψ ε x =
        (∑ n ∈ Finset.range (N + 1), ε ^ n * T n x) ^ 2 +
          ε * ∑ n ∈ Finset.range (N + 1), ε ^ n * T' n x - Q x := by
      rw [h2, ← sub_mul, mul_div_cancel_right₀ _ hne]
    rw [hdiv, sum_range_sq_mul_eq]
    simp only [c, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    have hsum_ite : ∀ (I : Finset ℕ) (f : ℕ → ℂ), I ⊆ Finset.range (2 * N + 2) →
        (∑ m ∈ Finset.range (2 * N + 2), if m ∈ I then f m else 0) = ∑ m ∈ I, f m := by
      intro I f hI
      rw [← Finset.sum_subset hI (fun m _ hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hm)]
      exact Finset.sum_congr rfl fun m hm ↦ ite_eq_left_iff.mpr fun h ↦ absurd hm h
    have hsub1 : Finset.Icc 1 N ⊆ Finset.range (2 * N + 2) :=
      fun m hm ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega)
    have hsub2 : Finset.Icc (N + 1) (2 * N) ⊆ Finset.range (2 * N + 2) :=
      fun m hm ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega)
    have hsub3 : Finset.Icc 1 (N + 1) ⊆ Finset.range (2 * N + 2) :=
      fun m hm ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega)
    have hs0 : ∑ m ∈ Finset.range (2 * N + 2),
        (if m = 0 then ε ^ m * ((T 0 x) ^ 2 - Q x) else 0) = (T 0 x) ^ 2 - Q x := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
    have hshift : ε * ∑ n ∈ Finset.range (N + 1), ε ^ n * T' n x =
        ∑ m ∈ Finset.Icc 1 (N + 1), ε ^ m * T' (m - 1) x := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ ↦ n + 1)
        (fun n hn ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hn; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega),
          by rw [Finset.mem_Icc] at hm; omega⟩)
        (fun n _ ↦ by rw [Nat.add_sub_cancel, pow_succ']; ring)
    rw [hs0, hsum_ite _ _ hsub1, hsum_ite _ _ hsub2, hsum_ite _ _ hsub3, hshift,
      Finset.sum_add_distrib]
    ring
  have hc_iff : (∀ k ≤ N, c k = 0) ↔
      (T 0 x) ^ 2 = Q x ∧ ∀ n ∈ Finset.Icc 1 N,
        2 * T 0 x * T n x + (∑ j ∈ Finset.Icc 1 (n - 1), T j x * T (n - j) x) +
          T' (n - 1) x = 0 := by
    have hc0 : c 0 = (T 0 x) ^ 2 - Q x := by simp [c]
    have hcn : ∀ n ∈ Finset.Icc 1 N, c n =
        2 * T 0 x * T n x + (∑ j ∈ Finset.Icc 1 (n - 1), T j x * T (n - j) x) +
          T' (n - 1) x := fun n hn ↦ by
      rw [Finset.mem_Icc] at hn
      have h1 : n ≠ 0 := by omega
      have h2 : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr hn
      have h3 : n ∉ Finset.Icc (N + 1) (2 * N) := by simp; omega
      have h4 : n ∈ Finset.Icc 1 (N + 1) := Finset.mem_Icc.mpr ⟨hn.1, by omega⟩
      simp only [c, h1, ↓reduceIte, h2, h3, h4]
      ring
    constructor
    · intro h
      refine ⟨sub_eq_zero.mp (hc0 ▸ h 0 (Nat.zero_le N)), fun n hn ↦ ?_⟩
      rw [← hcn n hn]
      exact h n (Finset.mem_Icc.mp hn).2
    · rintro ⟨h0, hrec⟩ k hk
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact hc0.trans (sub_eq_zero.mpr h0)
      · have hk_mem : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hk_pos, hk⟩
        exact (hcn k hk_mem).trans (hrec k hk_mem)
  rw [← hc_iff]
  constructor
  · intro hlim k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have ht := tendsto_inv_pow_mul_poly c (by omega : k < 2 * N + 2)
        fun m hm ↦ ih m hm (by omega)
      have ht' : Filter.Tendsto (fun ε : ℂ ↦ ε⁻¹ ^ k * ∑ m ∈ Finset.range (2 * N + 2), ε ^ m * c m)
          (𝓝[≠] 0) (𝓝 0) :=
        (hlim k hk).congr' (Set.EqOn.eventuallyEq_nhdsWithin fun ε hε ↦ by rw [hpoly ε hε])
      exact tendsto_nhds_unique ht ht'
  · intro hc k hk
    have ht := tendsto_inv_pow_mul_poly c (by omega : k < 2 * N + 2)
      fun m hm ↦ hc m (by omega)
    rw [hc k hk] at ht
    exact ht.congr' (Set.EqOn.eventuallyEq_nhdsWithin fun ε hε ↦ by rw [← hpoly ε hε])

/-- Infinite-series complex WKB ODE theorem (`eq:I1`--`eq:I4`, `main.tex:30-35`): if `(T_0 x)^2
= Q x` and the WKB recursion (`eq:I4`) holds for all `n ≥ 1`, then the infinite WKB series
wavefunction `ψ(y) = exp (ε⁻¹ * ∑' n, ε^n S_n(y))` satisfies `ε^2 ψ''(x) - Q(x) ψ(x) = 0`. -/
theorem wkb_series_ode_eq_zero_complex (S T T' : ℕ → ℂ → ℂ) (Q : ℂ → ℂ) (ε x : ℂ) (hε : ε ≠ 0)
    (hS : ∀ᶠ y in nhds x,
      HasDerivAt (fun z ↦ ∑' n : ℕ, ε ^ n * S n z) (∑' n : ℕ, ε ^ n * T n y) y)
    (hT : HasDerivAt (fun z ↦ ∑' n : ℕ, ε ^ n * T n z) (∑' n : ℕ, ε ^ n * T' n x) x)
    (hT_sum : Summable (fun n : ℕ ↦ ‖ε ^ n * T n x‖))
    (hT'_sum : Summable (fun n : ℕ ↦ ε ^ n * T' n x))
    (h0 : (T 0 x) ^ 2 = Q x)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      2 * T 0 x * T n x + (∑ j ∈ Finset.Icc 1 (n - 1), T j x * T (n - j) x) +
        T' (n - 1) x = 0) :
    let ψ := fun y ↦ Complex.exp (ε⁻¹ * ∑' n : ℕ, ε ^ n * S n y)
    ε ^ 2 * deriv (deriv ψ) x - Q x * ψ x = 0 := by
  intro ψ
  rw [wkb_series_residual_eq_complex S T T' Q ε x hε hS hT]
  have hsq :
      (∑' n : ℕ, ε ^ n * T n x) ^ 2 =
        ∑' n : ℕ, ε ^ n * ∑ kl ∈ Finset.antidiagonal n, T kl.1 x * T kl.2 x := by
    rw [sq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hT_sum hT_sum]
    refine tsum_congr fun n ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    have hadd : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
    rw [← hadd, pow_add]
    ring
  have hsq_sum :
      Summable (fun n : ℕ ↦ ε ^ n * ∑ kl ∈ Finset.antidiagonal n, T kl.1 x * T kl.2 x) := by
    refine (summable_sum_mul_antidiagonal_of_summable_norm'
      hT_sum hT_sum.of_norm hT_sum hT_sum.of_norm).congr fun n ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    have hadd : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
    rw [← hadd, pow_add]
    ring
  have hsq_split :
      (∑' n : ℕ, ε ^ n * T n x) ^ 2 =
        Q x + ∑' m : ℕ, ε ^ (m + 1) *
          (2 * T 0 x * T (m + 1) x + ∑ j ∈ Finset.Icc 1 m, T j x * T (m + 1 - j) x) := by
    rw [hsq, hsq_sum.tsum_eq_zero_add]
    congr 1
    · simp only [pow_zero, one_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      rw [← sq, h0]
    · refine tsum_congr fun m ↦ ?_
      rw [sum_antidiagonal_eq_endpoints_add_Icc (fun k ↦ T k x) m]
  have hT'_shift :
      ε * ∑' n : ℕ, ε ^ n * T' n x = ∑' m : ℕ, ε ^ (m + 1) * T' m x := by
    rw [← hT'_sum.tsum_mul_left ε]
    refine tsum_congr fun m ↦ ?_
    rw [pow_succ']
    ring
  have hsq_tail_sum :
      Summable (fun m : ℕ ↦ ε ^ (m + 1) *
        (2 * T 0 x * T (m + 1) x + ∑ j ∈ Finset.Icc 1 m, T j x * T (m + 1 - j) x)) := by
    refine (hsq_sum.comp_injective Nat.succ_injective).congr fun m ↦ ?_
    exact congrArg (ε ^ (m + 1) * ·)
      (sum_antidiagonal_eq_endpoints_add_Icc (fun k ↦ T k x) m)
  have hT'_shift_sum : Summable (fun m : ℕ ↦ ε ^ (m + 1) * T' m x) := by
    refine (hT'_sum.mul_left ε).congr fun m ↦ ?_
    rw [pow_succ']
    ring
  have hvanish :
      (∑' n : ℕ, ε ^ n * T n x) ^ 2 + ε * ∑' n : ℕ, ε ^ n * T' n x - Q x = 0 := by
    rw [hsq_split, hT'_shift, add_assoc, ← hsq_tail_sum.tsum_add hT'_shift_sum]
    have hzero :
        (∑' m : ℕ,
          (ε ^ (m + 1) *
            (2 * T 0 x * T (m + 1) x + ∑ j ∈ Finset.Icc 1 m, T j x * T (m + 1 - j) x) +
           ε ^ (m + 1) * T' m x)) = 0 := by
      have hterm :
          (fun m : ℕ ↦
            ε ^ (m + 1) *
              (2 * T 0 x * T (m + 1) x + ∑ j ∈ Finset.Icc 1 m, T j x * T (m + 1 - j) x) +
            ε ^ (m + 1) * T' m x) = fun _ ↦ 0 := by
        funext m
        have hm := hrec (m + 1) (Nat.succ_pos m)
        simp only [Nat.add_sub_cancel] at hm
        linear_combination ε ^ (m + 1) * hm
      rw [hterm, tsum_zero]
    rw [hzero, add_zero, sub_self]
  rw [hvanish, zero_mul]

/-- Infinite-series complex WKB Schrödinger ODE theorem (`main.tex:26, 30-35`), obtained by
specializing `wkb_series_ode_eq_zero_complex` at `ε = 1` and `Q(y) = V(y) - E`. -/
theorem wkb_series_schrodinger_eq_zero (S T T' : ℕ → ℂ → ℂ) (V : ℂ → ℂ) (E : ℝ) (x : ℂ)
    (hS : ∀ᶠ y in nhds x,
      HasDerivAt (fun z ↦ ∑' n : ℕ, S n z) (∑' n : ℕ, T n y) y)
    (hT : HasDerivAt (fun z ↦ ∑' n : ℕ, T n z) (∑' n : ℕ, T' n x) x)
    (hT_sum : Summable (fun n : ℕ ↦ ‖T n x‖))
    (hT'_sum : Summable (fun n : ℕ ↦ T' n x))
    (h0 : (T 0 x) ^ 2 = V x - (E : ℂ))
    (hrec : ∀ n : ℕ, 1 ≤ n →
      2 * T 0 x * T n x + (∑ j ∈ Finset.Icc 1 (n - 1), T j x * T (n - j) x) +
        T' (n - 1) x = 0) :
    let ψ := fun y ↦ Complex.exp (∑' n : ℕ, S n y);
    -deriv (deriv ψ) x + (V x - (E : ℂ)) * ψ x = 0 := by
  intro ψ
  have hS1 : ∀ᶠ y in nhds x,
      HasDerivAt (fun z ↦ ∑' n : ℕ, (1 : ℂ) ^ n * S n z)
        (∑' n : ℕ, (1 : ℂ) ^ n * T n y) y := by
    simpa only [one_pow, one_mul] using hS
  have hT1 :
      HasDerivAt (fun z ↦ ∑' n : ℕ, (1 : ℂ) ^ n * T n z)
        (∑' n : ℕ, (1 : ℂ) ^ n * T' n x) x := by
    simpa only [one_pow, one_mul] using hT
  have hode := wkb_series_ode_eq_zero_complex S T T' (fun y ↦ V y - (E : ℂ)) 1 x one_ne_zero
    hS1 hT1 (by simpa only [one_pow, one_mul] using hT_sum)
    (by simpa only [one_pow, one_mul] using hT'_sum) h0 hrec
  have hψ :
      (fun y ↦ Complex.exp ((1 : ℂ)⁻¹ * ∑' n : ℕ, (1 : ℂ) ^ n * S n y)) = ψ := by
    ext y
    simp [ψ]
  rw [hψ] at hode
  linear_combination -hode

end AnalyticWkb

section Recursion

section Defs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- WKB derivative sequence `T_n = S_n'` defined recursively from `T₀` (`eq:B1`--`eq:B2`). -/
def wkbT (T₀ : 𝕜 → 𝕜) : ℕ → 𝕜 → 𝕜
  | 0 => T₀
  | n + 1 => fun x ↦
      -(deriv (wkbT T₀ n) x +
        ∑ m ∈ Finset.Icc 1 n,
          if _hm : m ∈ Finset.Icc 1 n then wkbT T₀ m x * wkbT T₀ (n + 1 - m) x else 0) /
        (2 * T₀ x)
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_self n
  · exact Nat.lt_succ_of_le (Finset.mem_Icc.mp _hm).2
  · have hm1 : 1 ≤ m := (Finset.mem_Icc.mp _hm).1
    omega

@[simp]
theorem wkbT_zero (T₀ : 𝕜 → 𝕜) (x : 𝕜) : wkbT T₀ 0 x = T₀ x := by
  rw [wkbT]

theorem wkbT_succ (T₀ : 𝕜 → 𝕜) (n : ℕ) (x : 𝕜) :
    wkbT T₀ (n + 1) x =
      -(deriv (wkbT T₀ n) x +
        ∑ m ∈ Finset.Icc 1 n, wkbT T₀ m x * wkbT T₀ (n + 1 - m) x) / (2 * T₀ x) := by
  have hsum :
      (∑ m ∈ Finset.Icc 1 n,
          if _ : m ∈ Finset.Icc 1 n then wkbT T₀ m x * wkbT T₀ (n + 1 - m) x else 0) =
        ∑ m ∈ Finset.Icc 1 n, wkbT T₀ m x * wkbT T₀ (n + 1 - m) x :=
    Finset.sum_congr rfl fun m hm ↦ dite_eq_left hm
  conv_lhs => rw [wkbT]
  dsimp only
  rw [hsum]

@[simp]
theorem wkbT_one (T₀ : 𝕜 → 𝕜) (x : 𝕜) :
    wkbT T₀ 1 x = -deriv T₀ x / (2 * T₀ x) := by
  rw [wkbT_succ]
  have h0 : wkbT T₀ 0 = T₀ := by funext y; exact wkbT_zero T₀ y
  simp [h0]

@[simp]
theorem wkbT_two (T₀ : 𝕜 → 𝕜) (x : 𝕜) :
    wkbT T₀ 2 x = -(deriv (wkbT T₀ 1) x + wkbT T₀ 1 x ^ 2) / (2 * T₀ x) := by
  rw [wkbT_succ]
  simp [sq]

/-- The recursive sequence `wkbT T₀` satisfies the WKB Riccati recursion (`eq:I4`) at any point
where `T₀ x ≠ 0`. -/
theorem wkbT_riccati_rec [CharZero 𝕜] (T₀ : 𝕜 → 𝕜) {x : 𝕜} (hT₀ : T₀ x ≠ 0) :
    ∀ n : ℕ, 1 ≤ n →
      2 * T₀ x * wkbT T₀ n x +
        (∑ j ∈ Finset.Icc 1 (n - 1), wkbT T₀ j x * wkbT T₀ (n - j) x) +
        deriv (wkbT T₀ (n - 1)) x = 0 := by
  intro n hn
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    rw [wkbT_succ]
    have : 2 * T₀ x ≠ 0 := mul_ne_zero two_ne_zero hT₀
    field_simp
    ring

/-- Truncated complex WKB residual identity specialized to the canonical recursive sequence
`wkbT T₀`: when `(T₀ y)^2 = Q y` and `T₀ y ≠ 0` on an open set `U` containing `x`, and
`S_n' = wkbT T₀ n` near `x`, `ε^2 ψ''(x) - Q(x) ψ(x)` has explicit `O(ε^(N+1))` remainder. -/
theorem wkb_truncated_residual_wkbT_complex (S : ℕ → ℂ → ℂ) (T₀ Q : ℂ → ℂ) (U : Set ℂ)
    (N : ℕ) (ε x : ℂ)
    (hU : IsOpen U) (hx : x ∈ U) (hε : ε ≠ 0)
    (hT₀ : ∀ y ∈ U, (T₀ y) ^ 2 = Q y ∧ T₀ y ≠ 0)
    (hS : ∀ᶠ y in nhds x, ∀ n ≤ N, HasDerivAt (S n) (wkbT T₀ n y) y)
    (hT_diff : ∀ n ≤ N, DifferentiableAt ℂ (wkbT T₀ n) x) :
    let ψ := fun y ↦ Complex.exp (ε⁻¹ * ∑ n ∈ Finset.range (N + 1), ε ^ n * S n y)
    ε ^ 2 * deriv (deriv ψ) x - Q x * ψ x =
      ε ^ (N + 1) * (deriv (wkbT T₀ N) x +
        ∑ k ∈ Finset.Icc (N + 1) (2 * N), ε ^ (k - (N + 1)) *
          ∑ j ∈ Finset.Icc (k - N) N, wkbT T₀ j x * wkbT T₀ (k - j) x) * ψ x := by
  have hT₀x : (T₀ x) ^ 2 = Q x ∧ T₀ x ≠ 0 := by
    have hev : ∀ᶠ y in nhds x, (T₀ y) ^ 2 = Q y ∧ T₀ y ≠ 0 := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hT₀ y hy
    exact hev.self_of_nhds
  obtain ⟨h0, hne⟩ := hT₀x
  exact wkb_truncated_residual_eq_complex S (wkbT T₀) (fun n ↦ deriv (wkbT T₀ n)) Q N ε x hε hS
    (fun n hn ↦ (hT_diff n hn).hasDerivAt)
    (by simpa [wkbT_zero] using h0)
    (fun n hn ↦ by
      simpa [wkbT_zero] using wkbT_riccati_rec T₀ hne n (Finset.mem_Icc.mp hn).1)

/-- Rescaled odd WKB terms `F_j = 2 T_{2j+1}` (L85). -/
def wkbF (T : ℕ → 𝕜 → 𝕜) (j : ℕ) (x : 𝕜) : 𝕜 :=
  2 * T (2 * j + 1) x

/-- Function-level unfolding of `wkbF`. -/
theorem wkbF_def (T : ℕ → 𝕜 → 𝕜) (j : ℕ) :
    wkbF T j = fun x ↦ 2 * T (2 * j + 1) x := (rfl)

@[simp]
theorem wkbF_apply (T : ℕ → 𝕜 → 𝕜) (j : ℕ) (x : 𝕜) :
    wkbF T j x = 2 * T (2 * j + 1) x := (rfl)

/-- Rescaled even WKB terms `G_j = -T_{2j} / T_0` (L85). -/
def wkbG (T : ℕ → 𝕜 → 𝕜) (j : ℕ) (x : 𝕜) : 𝕜 :=
  -T (2 * j) x / T 0 x

/-- Function-level unfolding of `wkbG`. -/
theorem wkbG_def (T : ℕ → 𝕜 → 𝕜) (j : ℕ) :
    wkbG T j = fun x ↦ -T (2 * j) x / T 0 x := (rfl)

@[simp]
theorem wkbG_apply (T : ℕ → 𝕜 → 𝕜) (j : ℕ) (x : 𝕜) :
    wkbG T j x = -T (2 * j) x / T 0 x := (rfl)

end Defs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Uniqueness of the WKB derivative sequence from the Riccati recursion (`eq:I4`) on an open
set where `T₀` is nonvanishing. -/
theorem wkbT_eq_of_riccati_rec (T₀ : 𝕜 → 𝕜) (T : ℕ → 𝕜 → 𝕜) (U : Set 𝕜)
    (hU : IsOpen U) (hT₀_ne : ∀ y ∈ U, T₀ y ≠ 0)
    (h0 : ∀ y ∈ U, T 0 y = T₀ y)
    (hrec : ∀ n : ℕ, 1 ≤ n → ∀ y ∈ U,
      2 * T 0 y * T n y + (∑ j ∈ Finset.Icc 1 (n - 1), T j y * T (n - j) y) +
        deriv (T (n - 1)) y = 0) :
    ∀ n : ℕ, ∀ y ∈ U, T n y = wkbT T₀ n y := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hy
    cases n with
    | zero => exact (h0 y hy).trans (wkbT_zero T₀ y).symm
    | succ m =>
      have hm := hrec (m + 1) (Nat.succ_pos m) y hy
      rw [h0 y hy] at hm
      have hderiv : deriv (T m) y = deriv (wkbT T₀ m) y := by
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [hU.mem_nhds hy] with z hz
        exact ih m (Nat.lt_succ_self m) z hz
      have hsum :
          ∑ j ∈ Finset.Icc 1 m, T j y * T (m + 1 - j) y =
            ∑ j ∈ Finset.Icc 1 m, wkbT T₀ j y * wkbT T₀ (m + 1 - j) y := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
        rw [ih j (Nat.lt_succ_of_le hjm) y hy, ih (m + 1 - j) (by omega) y hy]
      simp only [Nat.add_sub_cancel] at hm
      rw [hderiv, hsum] at hm
      rw [wkbT_succ]
      have h2T : 2 * T₀ y ≠ 0 := mul_ne_zero two_ne_zero (hT₀_ne y hy)
      apply eq_div_of_mul_eq h2T
      linear_combination hm

/-- Derivative-quotient reformulation of the WKB recursion (`eq:B3`, L81) for `n ≥ 3`. -/
theorem wkbT_eq_deriv_div_sub (T₀ : 𝕜 → 𝕜) {n : ℕ} (hn : 3 ≤ n) (x : 𝕜)
    (hT₀_ne : T₀ x ≠ 0)
    (hT₀_diff : DifferentiableAt 𝕜 T₀ x)
    (hTn_diff : DifferentiableAt 𝕜 (wkbT T₀ (n - 1)) x) :
    wkbT T₀ n x =
      -(deriv (fun y ↦ wkbT T₀ (n - 1) y / T₀ y) x +
        (∑ m ∈ Finset.Icc 2 (n - 2), wkbT T₀ m x * wkbT T₀ (n - m) x) / T₀ x) / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hTn_diff ⊢
  rw [wkbT_succ]
  have hsplit :
      ∑ m ∈ Finset.Icc 1 k, wkbT T₀ m x * wkbT T₀ (k + 1 - m) x =
        2 * wkbT T₀ 1 x * wkbT T₀ k x +
          ∑ m ∈ Finset.Icc 2 (k - 1), wkbT T₀ m x * wkbT T₀ (k + 1 - m) x := by
    have hIcc : Finset.Icc 1 k = insert 1 (insert k (Finset.Icc 2 (k - 1))) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1 : (1 : ℕ) ∉ insert k (Finset.Icc 2 (k - 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hk : k ∉ Finset.Icc 2 (k - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert h1, Finset.sum_insert hk, Nat.add_sub_cancel,
      show k + 1 - k = 1 by omega]
    ring
  have hdiv :
      deriv (fun y ↦ wkbT T₀ k y / T₀ y) x =
        (deriv (wkbT T₀ k) x * T₀ x - wkbT T₀ k x * deriv T₀ x) / T₀ x ^ 2 :=
    deriv_fun_div hTn_diff hT₀_diff hT₀_ne
  rw [hsplit, wkbT_one, hdiv]
  have hk1 : k + 1 - 2 = k - 1 := by omega
  rw [hk1]
  field_simp
  ring

private lemma sum_Icc_split_even_odd {α : Type*} [AddCommMonoid α]
    (a : ℕ → α) (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 2 (2 * n - 1), a k =
      (∑ m ∈ Finset.Icc 1 (n - 1), a (2 * m)) +
        ∑ m ∈ Finset.Icc 1 (n - 1), a (2 * (n - m) + 1) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.Icc 2 (2 * n - 1)) (p := Even)]
  congr 1
  · refine Finset.sum_bij' (fun k _ ↦ k / 2) (fun m _ ↦ 2 * m) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      exact ⟨⟨by omega, by omega⟩, even_two_mul m⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      rcases hk.2 with ⟨r, rfl⟩
      omega
    · intro m _
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      rcases hk.2 with ⟨r, rfl⟩
      rw [show 2 * ((r + r) / 2) = r + r by omega]
  · refine Finset.sum_bij' (fun k _ ↦ n - (k - 1) / 2) (fun m _ ↦ 2 * (n - m) + 1)
      ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      rw [Nat.not_even_iff_odd] at hk
      rcases hk.2 with ⟨r, hr⟩
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.even_add_one]
      simp
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Nat.not_even_iff_odd] at hk
      rcases hk.2 with ⟨r, hr⟩
      omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Nat.not_even_iff_odd] at hk
      rcases hk.2 with ⟨r, hr⟩
      have hk_le : k ≤ 2 * n - 1 := hk.1.2
      have heq : 2 * (n - (n - (k - 1) / 2)) + 1 = k := by omega
      rw [heq]

/-- Rescaled recursion for odd WKB members (`eq:A1`, L89):
`F_n = G_n' + ∑_{m=1}^{n-1} G_m F_{n-m}` for `n ≥ 1`. -/
theorem wkbF_rec (T₀ : 𝕜 → 𝕜) {n : ℕ} (hn : 1 ≤ n) (x : 𝕜)
    (hT₀_ne : T₀ x ≠ 0)
    (hT₀_diff : DifferentiableAt 𝕜 T₀ x)
    (hT2n_diff : DifferentiableAt 𝕜 (wkbT T₀ (2 * n)) x) :
    wkbF (wkbT T₀) n x =
      deriv (wkbG (wkbT T₀) n) x +
        ∑ m ∈ Finset.Icc 1 (n - 1), wkbG (wkbT T₀) m x * wkbF (wkbT T₀) (n - m) x := by
  have h3 : 3 ≤ 2 * n + 1 := by omega
  have hB3 := wkbT_eq_deriv_div_sub T₀ h3 x hT₀_ne hT₀_diff (by simpa using hT2n_diff)
  simp only [Nat.add_sub_cancel] at hB3
  rw [wkbF_apply, hB3]
  have hG_deriv :
      deriv (wkbG (wkbT T₀) n) x = -deriv (fun y ↦ wkbT T₀ (2 * n) y / T₀ y) x := by
    have hfun : wkbG (wkbT T₀) n = fun y ↦ -(wkbT T₀ (2 * n) y / T₀ y) := by
      ext y
      simp [wkbG_apply, neg_div]
    rw [hfun]
    exact deriv.neg
  have hsum :
      ∑ k ∈ Finset.Icc 2 (2 * n + 1 - 2),
          wkbT T₀ k x * wkbT T₀ (2 * n + 1 - k) x =
        2 * ∑ m ∈ Finset.Icc 1 (n - 1),
          wkbT T₀ (2 * m) x * wkbT T₀ (2 * (n - m) + 1) x := by
    have hk : 2 * n + 1 - 2 = 2 * n - 1 := by omega
    rw [hk]
    rw [sum_Icc_split_even_odd (fun k ↦ wkbT T₀ k x * wkbT T₀ (2 * n + 1 - k) x) n hn]
    have h1 :
        ∑ m ∈ Finset.Icc 1 (n - 1), wkbT T₀ (2 * m) x * wkbT T₀ (2 * n + 1 - 2 * m) x =
          ∑ m ∈ Finset.Icc 1 (n - 1),
            wkbT T₀ (2 * m) x * wkbT T₀ (2 * (n - m) + 1) x := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ n - 1 := (Finset.mem_Icc.mp hm).2
      congr 2
      omega
    have h2 :
        ∑ m ∈ Finset.Icc 1 (n - 1),
            wkbT T₀ (2 * (n - m) + 1) x * wkbT T₀ (2 * n + 1 - (2 * (n - m) + 1)) x =
          ∑ m ∈ Finset.Icc 1 (n - 1),
            wkbT T₀ (2 * m) x * wkbT T₀ (2 * (n - m) + 1) x := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ n - 1 := (Finset.mem_Icc.mp hm).2
      have heq : 2 * n + 1 - (2 * (n - m) + 1) = 2 * m := by omega
      rw [heq, mul_comm]
    rw [h1, h2, two_mul]
  rw [hG_deriv, hsum]
  have hGF :
      ∑ m ∈ Finset.Icc 1 (n - 1), wkbG (wkbT T₀) m x * wkbF (wkbT T₀) (n - m) x =
        -(2 * ∑ m ∈ Finset.Icc 1 (n - 1),
          wkbT T₀ (2 * m) x * wkbT T₀ (2 * (n - m) + 1) x) / T₀ x := by
    simp only [wkbG_apply, wkbF_apply, wkbT_zero]
    rw [Finset.mul_sum, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hGF]
  field_simp
  ring

end Recursion

end Papers.arxiv_2302_03515

end
end
