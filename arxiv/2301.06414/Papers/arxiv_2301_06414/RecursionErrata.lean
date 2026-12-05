module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad Crowley, Marco Vitturi,
   "A conditional bound on sphere tangencies in all dimensions", arXiv:2301.06414,
   https://arxiv.org/abs/2301.06414v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06414.Recursion

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 3.3 Recursion Errata: Counterexamples and Repaired Intermediate Bounds

Formalizes the counterexamples and repaired intermediate bounds for the Section 3.3
("Conclusion") recursion estimates in Conrad Crowley and Marco Vitturi,
*A conditional bound on sphere tangencies in all dimensions* (`arXiv:2301.06414`).

## Main declarations

* `Papers.arxiv_2301_06414.line272_corrected_bound`,
  `Papers.arxiv_2301_06414.line273_corrected_bound`: repaired intermediate bounds for Term 1
  using `D ^ (2 * n)` and `D ^ (2 * n + 1)`.
* `Papers.arxiv_2301_06414.counterexample_line272_neg_pow`,
  `Papers.arxiv_2301_06414.counterexample_line273_neg_pow`: explicit parameter witnesses showing
  that the printed negative powers `D ^ (-2 * n)` and `D ^ (1 - 2 * n)` fail.
* `Papers.arxiv_2301_06414.counterexample_small_B_term3_diverges`,
  `Papers.arxiv_2301_06414.exists_small_B_term3_gt`: divergence of Term 3 relative to the target
  asymptotic bound as `B → 0⁺` for `ε < 2`.

## Formalization Notes

* `sphere_tangencies.tex`, Section 3.3 ("Conclusion", lines
  272–273): the source prints `D^{-2n}` and `D^{1-2n}` in the upper bounds for
  `(C_4 D^{2n-1})^k C_3^{-2} D^{2n} B^2`, whereas the derivation from `D^{nk} ≤ C_3^k N B^{-1}`
  preserves the positive factor `D^{2n}` (yielding `D^{2n+1}` on the next line). The printed
  inequalities fail at `n = 3, D = 2, C₃ = 1, C₄ = 1, k = 0, B = 2, N = 2`
  (`Papers.arxiv_2301_06414.counterexample_line272_neg_pow`,
  `Papers.arxiv_2301_06414.counterexample_line273_neg_pow`), and the positive-exponent versions
  are proved in `Papers.arxiv_2301_06414.line272_corrected_bound` and
  `Papers.arxiv_2301_06414.line273_corrected_bound`.
* Small-`B` regime (`0 < B < 1`): the recursive Term 3 bound `D^2 (C_4 D^{2n-1})^k` requires
  `1 ≤ B` (since the algebra produces a `B^{-2}` factor). For `ε < 2` and `0 < B < 1`, Term 3
  can strictly exceed `K * B ^ (1 / n - ε) * N ^ (2 - 1 / n + ε)` as `B → 0⁺`
  (`Papers.arxiv_2301_06414.counterexample_small_B_term3_diverges`,
  `Papers.arxiv_2301_06414.exists_small_B_term3_gt`). Geometrically, `0 < B < 1` allows zero
  tangency points per sphere and thus yields no tangent pairs.
-/

public section

namespace Papers.arxiv_2301_06414

private lemma two_le_natCast_pow {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m) :
    (2 : ℝ) ≤ (D : ℝ) ^ m := by
  have h1 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have h2 : (D : ℝ) ^ 1 ≤ (D : ℝ) ^ m :=
    pow_le_pow_right₀ (by norm_cast; omega) hm
  rw [pow_one] at h2
  exact h1.trans h2

private lemma critical_k_ge_of_lt {α N B : ℝ} {k₀ k : ℕ}
    (hα_pos : 0 < α) (hα_lt : α < 1) (hN_pos : 0 < N)
    (hB_lt : B < α ^ k₀ * N) (hk_lower : α ^ (k + 1) * N < B) : k₀ ≤ k := by
  by_contra hlt
  have hk_lt : k < k₀ := lt_of_not_ge hlt
  have hpow : α ^ k₀ ≤ α ^ (k + 1) :=
    pow_le_pow_of_le_one hα_pos.le hα_lt.le (Nat.succ_le_of_lt hk_lt)
  have hB_le_lt : α ^ k₀ * N ≤ α ^ (k + 1) * N := mul_le_mul_of_nonneg_right hpow hN_pos.le
  linarith [hB_lt, hk_lower, hB_le_lt]

private lemma rpow_inv_nat_of_mul_zpow {C₃ : ℝ} {D n : ℕ} (hC₃ : 0 < C₃) (hD : 0 < (D : ℝ))
    (hn : (n : ℝ) ≠ 0) :
    (C₃ * (D : ℝ) ^ (-(n : ℤ))) ^ ((1 : ℝ) / (n : ℝ)) =
      C₃ ^ ((1 : ℝ) / (n : ℝ)) * (D : ℝ)⁻¹ := by
  rw [← Real.rpow_intCast (D : ℝ) (-(n : ℤ)), Int.cast_neg, Int.cast_natCast]
  rw [Real.mul_rpow hC₃.le (Real.rpow_nonneg hD.le _), ← Real.rpow_mul hD.le]
  have hexp : -(n : ℝ) * ((1 : ℝ) / (n : ℝ)) = -1 := by
    field_simp [hn]
  rw [hexp, Real.rpow_neg_one]

private lemma critical_rpow_inv_nat_le {n D k : ℕ} {C₃ B N : ℝ}
    (hn : 1 ≤ n) (hD : 0 < (D : ℝ)) (hC₃ : 0 < C₃) (hB : 0 < B) (hN : 0 < N)
    (hk₁ : (C₃ * (D : ℝ) ^ (-(n : ℤ))) ^ (k + 1) * N < B) :
    ((C₃ * (D : ℝ) ^ (-(n : ℤ))) ^ ((1 : ℝ) / (n : ℝ))) ^ k ≤
      C₃ ^ (-(1 : ℝ) / (n : ℝ)) * (D : ℝ) * B ^ ((1 : ℝ) / (n : ℝ)) *
        N ^ (-((1 : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set α : ℝ := C₃ * (D : ℝ) ^ (-(n : ℤ))
  have hα_pos : 0 < α := by positivity
  set p : ℝ := α ^ ((1 : ℝ) / (n : ℝ))
  have hp_pos : 0 < p := Real.rpow_pos_of_pos hα_pos _
  have hp_eq : p = C₃ ^ ((1 : ℝ) / (n : ℝ)) * (D : ℝ)⁻¹ :=
    rpow_inv_nat_of_mul_zpow hC₃ hD hn_ne
  have hp_inv : p⁻¹ = C₃ ^ (-(1 : ℝ) / (n : ℝ)) * (D : ℝ) := by
    rw [hp_eq, mul_inv, inv_inv, ← Real.rpow_neg hC₃.le, neg_div]
  have hlt : α ^ (k + 1) ≤ B / N := ((lt_div_iff₀ hN).mpr hk₁).le
  have hpow_le : (α ^ (k + 1)) ^ ((1 : ℝ) / (n : ℝ)) ≤ (B / N) ^ ((1 : ℝ) / (n : ℝ)) :=
    Real.rpow_le_rpow (pow_nonneg hα_pos.le _) hlt (by positivity)
  have hlhs : (α ^ (k + 1)) ^ ((1 : ℝ) / (n : ℝ)) = p * p ^ k := by
    rw [← Real.rpow_natCast α (k + 1), ← Real.rpow_mul hα_pos.le, mul_comm ((k + 1 : ℕ) : ℝ),
      Real.rpow_mul hα_pos.le, Real.rpow_natCast, pow_succ']
  have hrhs : (B / N) ^ ((1 : ℝ) / (n : ℝ)) =
      B ^ ((1 : ℝ) / (n : ℝ)) * N ^ (-((1 : ℝ) / (n : ℝ))) := by
    rw [Real.div_rpow hB.le hN.le, div_eq_mul_inv, ← Real.rpow_neg hN.le]
  rw [hlhs, hrhs] at hpow_le
  calc
    p ^ k = p⁻¹ * (p * p ^ k) := by field_simp [hp_pos.ne']
    _ ≤ p⁻¹ * (B ^ ((1 : ℝ) / (n : ℝ)) * N ^ (-((1 : ℝ) / (n : ℝ)))) :=
      mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hp_pos.le)
    _ = C₃ ^ (-(1 : ℝ) / (n : ℝ)) * (D : ℝ) * B ^ ((1 : ℝ) / (n : ℝ)) *
        N ^ (-((1 : ℝ) / (n : ℝ))) := by
      rw [hp_inv]
      ring

/-- Upper bound `(C₄ * D ^ (2n - 1)) ^ k * C₃ ^ (-2) * D ^ (2n) * B ^ 2 ≤
C₃ ^ (-2) * D ^ (2n) * (C₃ ^ 2 * C₄ * D ^ (-1)) ^ k * N ^ 2` when
`B ≤ (C₃ * D ^ (-n)) ^ k * N`, retaining the positive exponent `D ^ (2 * n)`. -/
theorem line272_corrected_bound {n D k : ℕ} {C₃ C₄ B N : ℝ}
    (hn : 1 ≤ n) (hD : 0 < (D : ℝ)) (hC₃ : 0 < C₃) (hC₄ : 0 < C₄) (hB : 0 < B)
    (hk₂ : B ≤ (C₃ * (D : ℝ) ^ (-(n : ℤ))) ^ k * N) :
    (C₄ * (D : ℝ) ^ (2 * n - 1)) ^ k * C₃ ^ (-2 : ℤ) * (D : ℝ) ^ (2 * n) * B ^ 2 ≤
      C₃ ^ (-2 : ℤ) * (D : ℝ) ^ (2 * n) * (C₃ ^ 2 * C₄ * (D : ℝ) ^ (-1 : ℤ)) ^ k * N ^ 2 := by
  have hDn : (D : ℝ) ^ (n * k) ≤ C₃ ^ k * N * B⁻¹ := by
    have h1 : B * (D : ℝ) ^ (n * k) ≤ C₃ ^ k * N := by
      rw [mul_pow] at hk₂
      have hmul := mul_le_mul_of_nonneg_right hk₂ (pow_nonneg hD.le (n * k))
      have hpow : ((D : ℝ) ^ (-(n : ℤ))) ^ k * (D : ℝ) ^ (n * k) = 1 := by
        rw [← zpow_natCast (D : ℝ) (n * k), ← zpow_natCast ((D : ℝ) ^ (-(n : ℤ))) k, ← zpow_mul,
          ← zpow_add₀ hD.ne']
        have hexp : -(n : ℤ) * (k : ℤ) + (n * k : ℕ) = 0 := by
          push_cast
          ring
        rw [hexp, zpow_zero]
      calc
        B * (D : ℝ) ^ (n * k) ≤ C₃ ^ k * ((D : ℝ) ^ (-(n : ℤ))) ^ k * N * (D : ℝ) ^ (n * k) :=
          hmul
        _ = C₃ ^ k * N * (((D : ℝ) ^ (-(n : ℤ))) ^ k * (D : ℝ) ^ (n * k)) := by ring
        _ = C₃ ^ k * N := by rw [hpow, mul_one]
    exact (le_mul_inv_iff₀ hB).mpr (by linarith)
  have hDn_sq : ((D : ℝ) ^ (n * k)) ^ 2 ≤ (C₃ ^ k * N * B⁻¹) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg hD.le (n * k)) hDn 2
  have hD_split : (D : ℝ) ^ (2 * n - 1) = (D : ℝ) ^ n * (D : ℝ) ^ n * (D : ℝ) ^ (-1 : ℤ) := by
    rw [← zpow_natCast (D : ℝ) (2 * n - 1), ← zpow_natCast (D : ℝ) n, ← zpow_add₀ hD.ne',
      ← zpow_add₀ hD.ne']
    congr 1
    omega
  calc
    (C₄ * (D : ℝ) ^ (2 * n - 1)) ^ k * C₃ ^ (-2 : ℤ) * (D : ℝ) ^ (2 * n) * B ^ 2
        = C₃ ^ (-2 : ℤ) * (D : ℝ) ^ (2 * n) * C₄ ^ k * ((D : ℝ) ^ (-1 : ℤ)) ^ k * B ^ 2 *
            ((D : ℝ) ^ (n * k)) ^ 2 := by
          rw [hD_split]
          simp only [mul_pow, ← pow_mul]
          have hpow : n * k * 2 = n * k + n * k := by ring
          rw [hpow, pow_add]
          ring
    _ ≤ C₃ ^ (-2 : ℤ) * (D : ℝ) ^ (2 * n) * C₄ ^ k * ((D : ℝ) ^ (-1 : ℤ)) ^ k * B ^ 2 *
          (C₃ ^ k * N * B⁻¹) ^ 2 := by
        have hnonneg :
            0 ≤ C₃ ^ (-2 : ℤ) * (D : ℝ) ^ (2 * n) * C₄ ^ k * ((D : ℝ) ^ (-1 : ℤ)) ^ k *
              B ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_left hDn_sq hnonneg
    _ = C₃ ^ (-2 : ℤ) * (D : ℝ) ^ (2 * n) * (C₃ ^ 2 * C₄ * (D : ℝ) ^ (-1 : ℤ)) ^ k * N ^ 2 := by
        rw [mul_pow, mul_pow, inv_pow, ← pow_mul C₃ k 2, mul_comm k 2, pow_mul C₃ 2 k]
        field_simp [hB.ne']
        ring

/-- Upper bound substituting `(C₃ * D ^ (-n)) ^ (k + 1) * N < B` to bound
`C₃ ^ (-2) * D ^ (2n) * (C₃ ^ 2 * C₄ * D ^ (-1)) ^ k * N ^ 2` with the positive degree factor
`D ^ (2 * n + 1)`. -/
theorem line273_corrected_bound {n D k : ℕ} {C₃ C₄ B N : ℝ}
    (hn : 1 ≤ n) (hD : 0 < (D : ℝ)) (hC₃ : 0 < C₃) (hC₄ : 0 < C₄) (hB : 0 < B) (hN : 0 < N)
    (hk₁ : (C₃ * (D : ℝ) ^ (-(n : ℤ))) ^ (k + 1) * N < B) :
    C₃ ^ (-2 : ℤ) * (D : ℝ) ^ (2 * n) * (C₃ ^ 2 * C₄ * (D : ℝ) ^ (-1 : ℤ)) ^ k * N ^ 2 ≤
      C₃ ^ (-2 - (1 : ℝ) / (n : ℝ)) * (D : ℝ) ^ (2 * n + 1) *
        (C₄ * C₃ ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ))) ^ k * B ^ ((1 : ℝ) / (n : ℝ)) *
        N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set α : ℝ := C₃ * (D : ℝ) ^ (-(n : ℤ))
  have hα_pos : 0 < α := by positivity
  set p : ℝ := α ^ ((1 : ℝ) / (n : ℝ))
  have hp_eq : p = C₃ ^ ((1 : ℝ) / (n : ℝ)) * (D : ℝ)⁻¹ :=
    rpow_inv_nat_of_mul_zpow hC₃ hD hn_ne
  have hp_le : p ^ k ≤ C₃ ^ (-(1 : ℝ) / (n : ℝ)) * (D : ℝ) * B ^ ((1 : ℝ) / (n : ℝ)) *
      N ^ (-((1 : ℝ) / (n : ℝ))) :=
    critical_rpow_inv_nat_le hn hD hC₃ hB hN hk₁
  have hbase : C₃ ^ 2 * C₄ * (D : ℝ) ^ (-1 : ℤ) =
      (C₄ * C₃ ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ))) * p := by
    rw [hp_eq, zpow_neg_one, ← Real.rpow_natCast C₃ 2]
    have hC_exp : C₃ ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ)) * C₃ ^ ((1 : ℝ) / (n : ℝ)) = C₃ ^ (2 : ℝ) := by
      rw [← Real.rpow_add hC₃]
      congr 1
      ring
    calc
      C₃ ^ (2 : ℝ) * C₄ * (D : ℝ)⁻¹
          = C₄ * (C₃ ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ)) * C₃ ^ ((1 : ℝ) / (n : ℝ))) * (D : ℝ)⁻¹ := by
            rw [hC_exp]
            ring
      _ = (C₄ * C₃ ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ))) * (C₃ ^ ((1 : ℝ) / (n : ℝ)) * (D : ℝ)⁻¹) := by
            ring
  have hC_comb : C₃ ^ (-2 : ℤ) * C₃ ^ (-(1 : ℝ) / (n : ℝ)) = C₃ ^ (-2 - (1 : ℝ) / (n : ℝ)) := by
    rw [← Real.rpow_intCast C₃ (-2 : ℤ), ← Real.rpow_add hC₃]
    congr 1
    norm_num
    ring
  have hN_comb : N ^ 2 * N ^ (-((1 : ℝ) / (n : ℝ))) = N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ)) := by
    rw [← Real.rpow_natCast N 2, ← Real.rpow_add hN]
    rw [sub_eq_add_neg]
    norm_cast
  calc
    C₃ ^ (-2 : ℤ) * (D : ℝ) ^ (2 * n) * (C₃ ^ 2 * C₄ * (D : ℝ) ^ (-1 : ℤ)) ^ k * N ^ 2
        = C₃ ^ (-2 : ℤ) * (D : ℝ) ^ (2 * n) *
            (C₄ * C₃ ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ))) ^ k * N ^ 2 * p ^ k := by
          rw [hbase, mul_pow]
          ring
    _ ≤ C₃ ^ (-2 : ℤ) * (D : ℝ) ^ (2 * n) *
          (C₄ * C₃ ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ))) ^ k * N ^ 2 *
          (C₃ ^ (-(1 : ℝ) / (n : ℝ)) * (D : ℝ) * B ^ ((1 : ℝ) / (n : ℝ)) *
            N ^ (-((1 : ℝ) / (n : ℝ)))) := by
        gcongr
    _ = (C₃ ^ (-2 : ℤ) * C₃ ^ (-(1 : ℝ) / (n : ℝ))) * ((D : ℝ) ^ (2 * n) * (D : ℝ)) *
          (C₄ * C₃ ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ))) ^ k * B ^ ((1 : ℝ) / (n : ℝ)) *
          (N ^ 2 * N ^ (-((1 : ℝ) / (n : ℝ)))) := by ring
    _ = C₃ ^ (-2 - (1 : ℝ) / (n : ℝ)) * (D : ℝ) ^ (2 * n + 1) *
          (C₄ * C₃ ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ))) ^ k * B ^ ((1 : ℝ) / (n : ℝ)) *
          N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ)) := by
        rw [hC_comb, hN_comb, pow_succ (D : ℝ) (2 * n)]

/-- Explicit counterexample showing that replacing `D ^ (2 * n)` by the negative power
`D ^ (-2 * n)` reverses the inequality (`256 > 1 / 16` at
`n = 3, D = 2, C₃ = 1, C₄ = 1, k = 0, B = 2, N = 2`). -/
theorem counterexample_line272_neg_pow :
    let n : ℕ := 3
    let D : ℕ := 2
    let C₃ : ℝ := 1
    let C₄ : ℝ := 1
    let k : ℕ := 0
    let B : ℝ := 2
    let N : ℝ := 2
    (C₃ * (D : ℝ) ^ (-(n : ℤ))) ^ (k + 1) * N < B ∧
    B ≤ (C₃ * (D : ℝ) ^ (-(n : ℤ))) ^ k * N ∧
    (C₄ * (D : ℝ) ^ (2 * n - 1)) ^ k * C₃ ^ (-2 : ℤ) * (D : ℝ) ^ (2 * n) * B ^ 2 >
      C₃ ^ (-2 : ℤ) * (D : ℝ) ^ (-2 * (n : ℤ)) * (C₃ ^ 2 * C₄ * (D : ℝ) ^ (-1 : ℤ)) ^ k *
        N ^ 2 := by
  norm_num

/-- Explicit counterexample showing that replacing `D ^ (2 * n + 1)` by `D ^ (1 - 2 * n)` also
reverses the inequality at `n = 3, D = 2, C₃ = 1, C₄ = 1, k = 0, B = 2, N = 2` (`256 > 1 / 8`). -/
theorem counterexample_line273_neg_pow :
    let n : ℕ := 3
    let D : ℕ := 2
    let C₃ : ℝ := 1
    let C₄ : ℝ := 1
    let k : ℕ := 0
    let B : ℝ := 2
    let N : ℝ := 2
    (C₄ * (D : ℝ) ^ (2 * n - 1)) ^ k * C₃ ^ (-2 : ℤ) * (D : ℝ) ^ (2 * n) * B ^ 2 >
      C₃ ^ (-2 - (1 : ℝ) / (n : ℝ)) * (D : ℝ) ^ (1 - 2 * (n : ℤ)) *
        (C₄ * C₃ ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ))) ^ k * B ^ ((1 : ℝ) / (n : ℝ)) *
        N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ)) := by
  dsimp only
  norm_num
  have h : (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((5 : ℝ) / 3) = 4 := by
    rw [← Real.rpow_add zero_lt_two]
    norm_num
  linarith [h]

/-- For `ε < 2` and `0 < B < 1`, Term 3 `D ^ 2 * (C₄ * D ^ (2 * n - 1)) ^ k` diverges relative to
`K * B ^ (1 / n - ε) * N ^ (2 - 1 / n + ε)` as `B → 0⁺`, showing why `1 ≤ B` is required for the
recursive Term 3 bound. -/
theorem counterexample_small_B_term3_diverges {n D : ℕ} {ε C₃ C₄ N K : ℝ}
    (hn : 2 ≤ n) (hε_lt : ε < 2)
    (hD : 2 ≤ D) (hC₃ : 1 ≤ C₃) (hC₄ : 1 ≤ C₄)
    (hα_lt : C₃ * (D : ℝ) ^ (-(n : ℤ)) < 1) (hN : 1 ≤ N) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ B : ℝ, 0 < B → B < δ → ∀ k : ℕ,
      (C₃ * (D : ℝ) ^ (-(n : ℤ))) ^ (k + 1) * N < B →
      B ≤ (C₃ * (D : ℝ) ^ (-(n : ℤ))) ^ k * N →
      K * B ^ ((1 : ℝ) / (n : ℝ) - ε) * N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε) <
        (D : ℝ) ^ 2 * (C₄ * (D : ℝ) ^ (2 * n - 1)) ^ k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : 0 < N := zero_lt_one.trans_le hN
  set α : ℝ := C₃ * (D : ℝ) ^ (-(n : ℤ))
  set A : ℝ := C₄ * (D : ℝ) ^ (2 * n - 1)
  have hα_pos : 0 < α := by positivity
  have hA_ge : 2 ≤ A := by
    have hD_le_pow : (2 : ℝ) ≤ (D : ℝ) ^ (2 * n - 1) := two_le_natCast_pow hD (by omega)
    nlinarith
  have hA_pos : 0 < A := by linarith
  set K₁ : ℝ := max K 1
  have hK₁_pos : 0 < K₁ := zero_lt_one.trans_le (le_max_right K 1)
  have hK_le : K ≤ K₁ := le_max_left K 1
  obtain ⟨k₁, hk₁⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hN_pos) hα_lt
  have hδ₁ : α ^ k₁ * N < 1 := (lt_div_iff₀ hN_pos).mp (by simpa [one_div] using hk₁)
  by_cases hε_le : ε ≤ (1 : ℝ) / (n : ℝ)
  · set M₀ : ℝ := K₁ * N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε)
    have hM₀_pos : 0 < M₀ := by positivity
    obtain ⟨k₂, hk₂⟩ := pow_unbounded_of_one_lt (M₀ / (D : ℝ) ^ 2) (by linarith : 1 < A)
    set k₀ : ℕ := max k₁ k₂
    refine ⟨α ^ k₀ * N, by positivity, ?_, ?_⟩
    · have hle : α ^ k₀ ≤ α ^ k₁ := pow_le_pow_of_le_one hα_pos.le hα_lt.le (le_max_left _ _)
      nlinarith
    · intro B hB_pos hB_lt k hk_lower _
      have hk₀_le : k₀ ≤ k := critical_k_ge_of_lt hα_pos hα_lt hN_pos hB_lt hk_lower
      have hB_lt_one : B < 1 := by
        have hle : α ^ k₀ ≤ α ^ k₁ := pow_le_pow_of_le_one hα_pos.le hα_lt.le (le_max_left _ _)
        nlinarith
      have hBrpow : B ^ ((1 : ℝ) / (n : ℝ) - ε) ≤ 1 :=
        Real.rpow_le_one hB_pos.le hB_lt_one.le (sub_nonneg.mpr hε_le)
      have hAk : M₀ < (D : ℝ) ^ 2 * A ^ k := by
        have h1 : M₀ < (D : ℝ) ^ 2 * A ^ k₂ := (div_lt_iff₀' (sq_pos_of_pos hD_pos)).mp hk₂
        have h2 : A ^ k₂ ≤ A ^ k :=
          pow_le_pow_right₀ (by linarith) ((le_max_right k₁ k₂).trans hk₀_le)
        nlinarith [sq_pos_of_pos hD_pos]
      have hLHS_le : K * B ^ ((1 : ℝ) / (n : ℝ) - ε) * N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε) ≤
          M₀ := by
        calc
          K * B ^ ((1 : ℝ) / (n : ℝ) - ε) * N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε)
              ≤ K₁ * B ^ ((1 : ℝ) / (n : ℝ) - ε) * N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε) := by
                gcongr
          _ = M₀ * B ^ ((1 : ℝ) / (n : ℝ) - ε) := by
                simp only [M₀]
                ring
          _ ≤ M₀ * 1 := mul_le_mul_of_nonneg_left hBrpow hM₀_pos.le
          _ = M₀ := mul_one M₀
      exact hLHS_le.trans_lt hAk
  · push Not at hε_le
    set δexp : ℝ := ε - (1 : ℝ) / (n : ℝ)
    have hδexp_pos : 0 < δexp := sub_pos.mpr hε_le
    have hδexp_lt : δexp < (2 : ℝ) - (1 : ℝ) / (n : ℝ) := sub_lt_sub_right hε_lt _
    have hα_inv_gt : 1 < α⁻¹ := (one_lt_inv₀ hα_pos).mpr hα_lt
    have hbase_lt : (α⁻¹) ^ δexp < A := by
      have h1 : (α⁻¹) ^ δexp < (α⁻¹) ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt hα_inv_gt hδexp_lt
      have hα_inv_le : α⁻¹ ≤ (D : ℝ) ^ n := by
        rw [← one_div, div_le_iff₀ hα_pos]
        calc
          (1 : ℝ) ≤ C₃ := hC₃
          _ = (D : ℝ) ^ n * α := by
            simp only [α, zpow_neg, zpow_natCast]
            field_simp [hD_pos.ne']
      have h2 : (α⁻¹) ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ)) ≤
          ((D : ℝ) ^ n) ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ)) :=
        Real.rpow_le_rpow (inv_pos.mpr hα_pos).le hα_inv_le (by linarith [hδexp_pos, hδexp_lt])
      have h3 : ((D : ℝ) ^ n) ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ)) = (D : ℝ) ^ (2 * n - 1) := by
        rw [← Real.rpow_natCast (D : ℝ) n, ← Real.rpow_mul hD_pos.le]
        have hexp : (n : ℝ) * ((2 : ℝ) - (1 : ℝ) / (n : ℝ)) = ((2 * n - 1 : ℕ) : ℝ) := by
          have h1le : 1 ≤ 2 * n := by omega
          rw [Nat.cast_sub h1le, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          field_simp [hn_pos.ne']
        rw [hexp, Real.rpow_natCast]
      have h4 : (D : ℝ) ^ (2 * n - 1) ≤ A :=
        le_mul_of_one_le_left (pow_nonneg hD_pos.le _) hC₄
      exact h1.trans_le (h2.trans (h3.trans_le h4))
    set q : ℝ := A / (α⁻¹) ^ δexp
    have hq_gt : 1 < q := (one_lt_div (Real.rpow_pos_of_pos (inv_pos.mpr hα_pos) _)).mpr hbase_lt
    set M₀ : ℝ := K₁ * N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε) * (α⁻¹ * N⁻¹) ^ δexp
    have hM₀_pos : 0 < M₀ := by positivity
    obtain ⟨k₂, hk₂⟩ := pow_unbounded_of_one_lt (M₀ / (D : ℝ) ^ 2) hq_gt
    set k₀ : ℕ := max k₁ k₂
    refine ⟨α ^ k₀ * N, by positivity, ?_, ?_⟩
    · have hle : α ^ k₀ ≤ α ^ k₁ := pow_le_pow_of_le_one hα_pos.le hα_lt.le (le_max_left _ _)
      nlinarith
    · intro B hB_pos hB_lt k hk_lower _
      have hk₀_le : k₀ ≤ k := critical_k_ge_of_lt hα_pos hα_lt hN_pos hB_lt hk_lower
      have hB_inv_lt : B⁻¹ < (α⁻¹ * N⁻¹) * (α⁻¹) ^ k := by
        have hlt1 : N * α ^ (k + 1) < B := by rw [mul_comm]; exact hk_lower
        have hlt2 : B⁻¹ < (N * α ^ (k + 1))⁻¹ :=
          inv_strictAnti₀ (mul_pos hN_pos (pow_pos hα_pos (k + 1))) hlt1
        have heq : (N * α ^ (k + 1))⁻¹ = α⁻¹ * N⁻¹ * (α⁻¹) ^ k := by
          rw [mul_inv, ← inv_pow α (k + 1), pow_succ' α⁻¹ k]
          ring
        rwa [heq] at hlt2
      have hBrpow_lt : B ^ ((1 : ℝ) / (n : ℝ) - ε) ≤
          (α⁻¹ * N⁻¹) ^ δexp * ((α⁻¹) ^ δexp) ^ k := by
        have heq1 : B ^ ((1 : ℝ) / (n : ℝ) - ε) = (B⁻¹) ^ δexp := by
          rw [Real.inv_rpow hB_pos.le, ← Real.rpow_neg hB_pos.le]
          congr 1
          ring
        have hle1 : (B⁻¹) ^ δexp ≤ ((α⁻¹ * N⁻¹) * (α⁻¹) ^ k) ^ δexp :=
          Real.rpow_le_rpow (inv_pos.mpr hB_pos).le hB_inv_lt.le hδexp_pos.le
        have heq2 : ((α⁻¹ * N⁻¹) * (α⁻¹) ^ k) ^ δexp =
            (α⁻¹ * N⁻¹) ^ δexp * ((α⁻¹) ^ δexp) ^ k := by
          rw [Real.mul_rpow (by positivity) (pow_nonneg (inv_pos.mpr hα_pos).le k),
            ← Real.rpow_natCast α⁻¹ k, ← Real.rpow_mul (inv_pos.mpr hα_pos).le,
            mul_comm (k : ℝ) δexp, Real.rpow_mul (inv_pos.mpr hα_pos).le,
            Real.rpow_natCast ((α⁻¹) ^ δexp) k]
        exact heq1.symm ▸ hle1.trans_eq heq2
      have hq_pow : M₀ < (D : ℝ) ^ 2 * q ^ k := by
        have h1 : M₀ < (D : ℝ) ^ 2 * q ^ k₂ := (div_lt_iff₀' (sq_pos_of_pos hD_pos)).mp hk₂
        have h2 : q ^ k₂ ≤ q ^ k := pow_le_pow_right₀ hq_gt.le ((le_max_right k₁ k₂).trans hk₀_le)
        nlinarith [sq_pos_of_pos hD_pos]
      have hdiv_pos : 0 < ((α⁻¹) ^ δexp) ^ k :=
        pow_pos (Real.rpow_pos_of_pos (inv_pos.mpr hα_pos) _) k
      have hmul_lt : M₀ * ((α⁻¹) ^ δexp) ^ k < (D : ℝ) ^ 2 * A ^ k := by
        have hmul := mul_lt_mul_of_pos_right hq_pow hdiv_pos
        have hqA : q ^ k * ((α⁻¹) ^ δexp) ^ k = A ^ k := by
          rw [← mul_pow]
          simp only [q, div_mul_cancel₀ _ (Real.rpow_pos_of_pos (inv_pos.mpr hα_pos) _).ne']
        have hrhs : ((D : ℝ) ^ 2 * q ^ k) * ((α⁻¹) ^ δexp) ^ k = (D : ℝ) ^ 2 * A ^ k := by
          rw [mul_assoc, hqA]
        exact hmul.trans_eq hrhs
      have hLHS_le : K * B ^ ((1 : ℝ) / (n : ℝ) - ε) * N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε) ≤
          M₀ * ((α⁻¹) ^ δexp) ^ k := by
        calc
          K * B ^ ((1 : ℝ) / (n : ℝ) - ε) * N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε)
              ≤ K₁ * B ^ ((1 : ℝ) / (n : ℝ) - ε) * N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε) := by
                gcongr
          _ ≤ K₁ * ((α⁻¹ * N⁻¹) ^ δexp * ((α⁻¹) ^ δexp) ^ k) *
                N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε) := by
                gcongr
          _ = M₀ * ((α⁻¹) ^ δexp) ^ k := by
                simp only [M₀]
                ring
      exact hLHS_le.trans_lt hmul_lt

/-- Existence of an explicit small `B ∈ (0, 1)` (with `B ≤ N`) and critical exponent `k : ℕ`
for which Term 3 strictly exceeds `K * B ^ (1 / n - ε) * N ^ (2 - 1 / n + ε)`. -/
theorem exists_small_B_term3_gt {n D : ℕ} {ε C₃ C₄ N K : ℝ}
    (hn : 2 ≤ n) (hε_lt : ε < 2)
    (hD : 2 ≤ D) (hC₃ : 1 ≤ C₃) (hC₄ : 1 ≤ C₄)
    (hα_lt : C₃ * (D : ℝ) ^ (-(n : ℤ)) < 1) (hN : 1 ≤ N) :
    ∃ B : ℝ, 0 < B ∧ B < 1 ∧ B ≤ N ∧ ∃ k : ℕ,
      (C₃ * (D : ℝ) ^ (-(n : ℤ))) ^ (k + 1) * N < B ∧
      B ≤ (C₃ * (D : ℝ) ^ (-(n : ℤ))) ^ k * N ∧
      K * B ^ ((1 : ℝ) / (n : ℝ) - ε) * N ^ ((2 : ℝ) - (1 : ℝ) / (n : ℝ) + ε) <
        (D : ℝ) ^ 2 * (C₄ * (D : ℝ) ^ (2 * n - 1)) ^ k := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC₃_pos : 0 < C₃ := zero_lt_one.trans_le hC₃
  have hα_pos : 0 < C₃ * (D : ℝ) ^ (-(n : ℤ)) := by positivity
  obtain ⟨δ, hδ_pos, hδ_lt, hfor⟩ :=
    counterexample_small_B_term3_diverges (K := K) hn hε_lt hD hC₃ hC₄ hα_lt hN
  have hB_le_N : δ / 2 ≤ N := by linarith [hδ_lt, hN]
  refine ⟨δ / 2, half_pos hδ_pos, by linarith, hB_le_N, ?_⟩
  obtain ⟨k, hk₁, hk₂⟩ := exists_critical_exponent_k hα_pos hα_lt (half_pos hδ_pos) hB_le_N
  exact ⟨k, hk₁, hk₂, hfor (δ / 2) (half_pos hδ_pos) (half_lt_self hδ_pos) k hk₁ hk₂⟩

end Papers.arxiv_2301_06414

end
