module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ikuya Kaneko, "On a Finite Field Analogue of van der Corput Differencing", arXiv:2312.02525 (v1),
https://arxiv.org/abs/2312.02525. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_02525.Iteration

/-!
# Main Bilinear Form Bounds for Finite-Field van der Corput Differencing

This module completes the proof of Theorem 1.1 in Sections 1 and 3 of Ikuya
Kaneko, "On a Finite Field Analogue of van der Corput Differencing" (`arXiv:2312.02525v1`) by
closing the `k`-step iteration (`Papers.arxiv_2312_02525.iteration_bilinear_exists_coprime` and
`Papers.arxiv_2312_02525.iteration_bilinear_exists_full`) with the Poisson-smoothed trivial bound
at `(M, M)`:

1. Modulus-explicit `k`-step bilinear form bounds (`main_theorem_coprime_exact` and
   `main_theorem_full_exact`) for all `1 ≤ k`, `0 < c`, `0 < M`, and `0 < N`.
2. Asymptotic `k`-step bilinear form bounds (`main_theorem_coprime` and `main_theorem_full`)
   under `M ≍ N` (`c₁ * N ≤ M ≤ c₂ * N` with `0 < c₁`) and `N ≪ c` (`N ≤ R * c`), with implied
   constants independent of `c, M, N, α, β, K, k`.

## Main declarations

- `Papers.arxiv_2312_02525.main_theorem_coprime_exact` and
  `Papers.arxiv_2312_02525.main_theorem_full_exact`: explicit `k`-step bilinear form bounds.
- `Papers.arxiv_2312_02525.main_theorem_coprime` and
  `Papers.arxiv_2312_02525.main_theorem_full`: uniform `k`-step bilinear form bounds for `M ≍ N`
  and `N ≪ c`.

## Source correspondence

- `main.tex` (`arXiv:2312.02525v1`), Section 1, `\label{thm:main}`
  (lines 85–93) and Section 3 (lines 184–198): `main_theorem_coprime_exact`,
  `main_theorem_full_exact`, `main_theorem_coprime`, and `main_theorem_full`.

## Formalization Notes

See `README.md#formalization-notes`. In `\label{thm:main}` (line 90), the terminal term is
written with `‖α‖₂^{-1/2^k}` instead of `1` (i.e., overall factor `‖α‖₂^{1 - 1/2^k}` rather than
`‖α‖₂`), whereas substituting `\label{iteration}` (`‖α‖₂^{1 - 1/2^{k-1}}`) with the trivial bound
at `(M, M)` (`‖α‖₂²` raised to `2⁻ᵏ`) yields `‖α‖₂^{1 - 2/2^k + 2/2^k} = ‖α‖₂`. Both the
coprime-supported (`coprimeRowNorm`) and unrestricted (`fullRowNorm`) versions are proved here
with the corrected `‖α‖₂` scaling.
-/

public section

open scoped SchwartzMap

namespace Papers.arxiv_2312_02525

private lemma main_close_rem_term {c M N k : ℕ} (hc : 0 < c) (hM : 0 < M) (hk : 1 ≤ k)
    (α β : ℤ → ℂ) {R : ℝ} (hR : 0 ≤ R) :
    iterPoissonConst c M N k *
        ((c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) *
          Real.sqrt (N : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ k) *
          dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ (k - 1)) * dyadicL2Norm N β *
          (dyadicPoissonConst c M *
            Real.sqrt (M : ℝ) * Real.sqrt ((c : ℝ) * (M : ℝ) * (M : ℝ)) *
            dyadicL2Norm M α * dyadicL2Norm M α * R) ^ ((1 / 2 : ℝ) ^ k)) =
      iterPoissonConst c M N (k + 1) *
        (Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
          ((M : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1)) * R ^ ((1 / 2 : ℝ) ^ k))) := by
  have hcpos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hPM0 : 0 ≤ dyadicPoissonConst c M := dyadicPoissonConst_nonneg c M
  have hα0 : 0 ≤ dyadicL2Norm M α := dyadicL2Norm_nonneg M α
  have hsqrt_cMM : Real.sqrt ((c : ℝ) * (M : ℝ) * (M : ℝ)) = Real.sqrt (c : ℝ) * (M : ℝ) := by
    rw [mul_assoc, Real.sqrt_mul hcpos.le, Real.sqrt_mul_self hMpos.le]
  have hbase :
      dyadicPoissonConst c M *
          Real.sqrt (M : ℝ) * Real.sqrt ((c : ℝ) * (M : ℝ) * (M : ℝ)) *
          dyadicL2Norm M α * dyadicL2Norm M α * R =
        dyadicPoissonConst c M * (Real.sqrt (c : ℝ) * (Real.sqrt (M : ℝ) * ((M : ℝ) *
          (dyadicL2Norm M α ^ 2 * R)))) := by
    rw [hsqrt_cMM]
    ring
  have hrpow_split :
      (dyadicPoissonConst c M *
          Real.sqrt (M : ℝ) * Real.sqrt ((c : ℝ) * (M : ℝ) * (M : ℝ)) *
          dyadicL2Norm M α * dyadicL2Norm M α * R) ^ ((1 / 2 : ℝ) ^ k) =
        dyadicPoissonConst c M ^ ((1 / 2 : ℝ) ^ k) *
          Real.sqrt (c : ℝ) ^ ((1 / 2 : ℝ) ^ k) *
          Real.sqrt (M : ℝ) ^ ((1 / 2 : ℝ) ^ k) *
          (M : ℝ) ^ ((1 / 2 : ℝ) ^ k) *
          (dyadicL2Norm M α ^ 2) ^ ((1 / 2 : ℝ) ^ k) *
          R ^ ((1 / 2 : ℝ) ^ k) := by
    rw [hbase,
      Real.mul_rpow hPM0 (by positivity),
      Real.mul_rpow (Real.sqrt_nonneg _) (by positivity),
      Real.mul_rpow (Real.sqrt_nonneg _) (by positivity),
      Real.mul_rpow hMpos.le (by positivity),
      Real.mul_rpow (sq_nonneg _) hR]
    ring
  have hc_comb :
      (c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) * Real.sqrt (c : ℝ) ^ ((1 / 2 : ℝ) ^ k) =
        Real.sqrt (c : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hcpos.le, ← Real.rpow_add hcpos]
    congr 1
    rw [pow_succ']
    ring
  have hM_comb :
      (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ k) *
          (Real.sqrt (M : ℝ) ^ ((1 / 2 : ℝ) ^ k) * (M : ℝ) ^ ((1 / 2 : ℝ) ^ k)) =
        Real.sqrt (M : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hMpos.le, ← Real.rpow_add hMpos, ← Real.rpow_add hMpos,
      ← Real.rpow_add hMpos]
    congr 1
    rw [pow_succ']
    ring
  have hα_comb :
      dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ (k - 1)) *
          (dyadicL2Norm M α ^ 2) ^ ((1 / 2 : ℝ) ^ k) =
        dyadicL2Norm M α := by
    rcases eq_or_lt_of_le hα0 with hαz | hαpos
    · have hexp_ne : ((1 / 2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
      rw [← hαz, zero_pow two_ne_zero, Real.zero_rpow hexp_ne, mul_zero]
    · have hsq : (dyadicL2Norm M α ^ 2) ^ ((1 / 2 : ℝ) ^ k) =
          dyadicL2Norm M α ^ ((2 : ℝ) * (1 / 2 : ℝ) ^ k) := by
        rw [← Real.rpow_natCast (dyadicL2Norm M α) 2, ← Real.rpow_mul hαpos.le]
        norm_num
      rw [hsq, ← Real.rpow_add hαpos]
      have hexp : (1 - (1 / 2 : ℝ) ^ (k - 1)) + 2 * (1 / 2 : ℝ) ^ k = 1 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
        rw [Nat.succ_sub_one, pow_succ']
        ring
      rw [hexp, Real.rpow_one]
  have hcMN : Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) =
      Real.sqrt (c : ℝ) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_mul (mul_nonneg hcpos.le hMpos.le), Real.sqrt_mul hcpos.le]
  rw [hrpow_split, iterPoissonConst_succ_of_one_le hk, hcMN]
  calc
    iterPoissonConst c M N k *
        ((c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) *
          Real.sqrt (N : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ k) *
          dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ (k - 1)) * dyadicL2Norm N β *
          (dyadicPoissonConst c M ^ ((1 / 2 : ℝ) ^ k) *
            Real.sqrt (c : ℝ) ^ ((1 / 2 : ℝ) ^ k) *
            Real.sqrt (M : ℝ) ^ ((1 / 2 : ℝ) ^ k) *
            (M : ℝ) ^ ((1 / 2 : ℝ) ^ k) *
            (dyadicL2Norm M α ^ 2) ^ ((1 / 2 : ℝ) ^ k) *
            R ^ ((1 / 2 : ℝ) ^ k))) =
        iterPoissonConst c M N k * dyadicPoissonConst c M ^ ((1 / 2 : ℝ) ^ k) *
          (((c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) *
              Real.sqrt (c : ℝ) ^ ((1 / 2 : ℝ) ^ k)) *
            ((M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ k) *
              (Real.sqrt (M : ℝ) ^ ((1 / 2 : ℝ) ^ k) * (M : ℝ) ^ ((1 / 2 : ℝ) ^ k))) *
            Real.sqrt (N : ℝ) *
            (dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ (k - 1)) *
              (dyadicL2Norm M α ^ 2) ^ ((1 / 2 : ℝ) ^ k)) *
            dyadicL2Norm N β * R ^ ((1 / 2 : ℝ) ^ k)) := by
      ring
    _ = _ := by rw [hc_comb, hM_comb, hα_comb]; ring

/-- Modulus-explicit `k`-step bilinear form bound (`1 ≤ k`) for coprime-supported `α`, obtained by
closing `iteration_bilinear_exists_coprime` with `norm_dyadicBilinearForm_le_trivial_coprime`. -/
theorem main_theorem_coprime_exact {c M N k : ℕ} (hc : 0 < c) (hM : 0 < M) (hN : 0 < N)
    (hk : 1 ≤ k) (α β : ℤ → ℂ) {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K)
    (hα : ∀ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), α m ≠ 0 → IsCoprime m (c : ℤ)) :
    ∃ ℓ : Fin k → ℤ,
      (∀ i : Fin k, |(ℓ i : ℝ)| ≤ (c : ℝ) / (if i.1 = 0 then 4 * (N : ℝ) else 4 * (M : ℝ))) ∧
      ‖dyadicBilinearForm M N α β K‖ ≤
        2 * iterPoissonConst c M N (k + 1) *
          Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
          ((∑ j : Fin k,
              coprimeRowNorm c (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^
                ((1 / 2 : ℝ) ^ j.1)) +
            (M : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1)) *
              coprimeRowNorm c (iterShiftCorr c ℓ K) ^ ((1 / 2 : ℝ) ^ k)) := by
  obtain ⟨ℓ, hℓ, hiter⟩ := iteration_bilinear_exists_coprime hc hM hN hk α β hK hα
  refine ⟨ℓ, hℓ, ?_⟩
  have htriv := norm_dyadicBilinearForm_le_trivial_coprime (M := M) hc hM α
    (fun m ↦ starRingEnd ℂ (α m)) (hK.iterShiftCorr ℓ) hα
  rw [dyadicL2Norm_conj, ← dyadicPoissonConst_def c M] at htriv
  have htriv_rpow :
      ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
          (iterShiftCorr c ℓ K)‖ ^ ((1 / 2 : ℝ) ^ k) ≤
        (dyadicPoissonConst c M *
          Real.sqrt (M : ℝ) * Real.sqrt ((c : ℝ) * (M : ℝ) * (M : ℝ)) *
          dyadicL2Norm M α * dyadicL2Norm M α *
          coprimeRowNorm c (iterShiftCorr c ℓ K)) ^ ((1 / 2 : ℝ) ^ k) :=
    Real.rpow_le_rpow (norm_nonneg _) htriv (by positivity)
  let P_rem : ℝ := iterPoissonConst c M N k *
    ((c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) *
      Real.sqrt (N : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ k) *
      dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ (k - 1)) * dyadicL2Norm N β)
  have hP_rem : 0 ≤ P_rem := mul_nonneg (iterPoissonConst_nonneg c M N k)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg c) _)
      (Real.sqrt_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg M) _))
      (Real.rpow_nonneg (dyadicL2Norm_nonneg M α) _)) (dyadicL2Norm_nonneg N β))
  have hclose := main_close_rem_term (N := N) hc hM hk α β
    (coprimeRowNorm_nonneg c (iterShiftCorr c ℓ K))
  have hmono_P : iterPoissonConst c M N k ≤ iterPoissonConst c M N (k + 1) :=
    iterPoissonConst_le_of_le (Nat.le_succ k)
  let base : ℝ := Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β
  have hbase : 0 ≤ base := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (dyadicL2Norm_nonneg M α)) (dyadicL2Norm_nonneg N β)
  let S_sum : ℝ := ∑ j : Fin k,
    coprimeRowNorm c (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^ ((1 / 2 : ℝ) ^ j.1)
  let S_last : ℝ := (M : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1)) *
    coprimeRowNorm c (iterShiftCorr c ℓ K) ^ ((1 / 2 : ℝ) ^ k)
  have hS_sum : 0 ≤ S_sum :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (coprimeRowNorm_nonneg c _) _
  have hS_last : 0 ≤ S_last :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) _)
      (Real.rpow_nonneg (coprimeRowNorm_nonneg c _) _)
  refine hiter.trans ?_
  calc
    _ = iterPoissonConst c M N k *
          (2 * base * S_sum +
            (c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) *
              Real.sqrt (N : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ k) *
              dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ (k - 1)) * dyadicL2Norm N β *
              ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
                (iterShiftCorr c ℓ K)‖ ^ ((1 / 2 : ℝ) ^ k)) := by
        dsimp only [base, S_sum]
        ring
    _ ≤ iterPoissonConst c M N k * (2 * base * S_sum) +
          P_rem * (dyadicPoissonConst c M *
            Real.sqrt (M : ℝ) * Real.sqrt ((c : ℝ) * (M : ℝ) * (M : ℝ)) *
            dyadicL2Norm M α * dyadicL2Norm M α *
            coprimeRowNorm c (iterShiftCorr c ℓ K)) ^ ((1 / 2 : ℝ) ^ k) := by
      have h1 := add_le_add (le_refl (iterPoissonConst c M N k * (2 * base * S_sum)))
        (mul_le_mul_of_nonneg_left htriv_rpow hP_rem)
      exact Eq.trans_le (by dsimp only [P_rem, base, S_sum]; ring) h1
    _ = iterPoissonConst c M N k * (2 * base * S_sum) +
          iterPoissonConst c M N (k + 1) * (base * S_last) := by
      congr 1
      simpa only [P_rem, base, S_last, mul_assoc] using hclose
    _ ≤ iterPoissonConst c M N (k + 1) * (2 * base * S_sum) +
          iterPoissonConst c M N (k + 1) * (2 * base * S_last) := by
      refine add_le_add ?_ ?_
      · exact mul_le_mul_of_nonneg_right hmono_P (by positivity)
      · exact mul_le_mul_of_nonneg_left (by nlinarith) (iterPoissonConst_nonneg c M N (k + 1))
    _ = _ := by
      dsimp only [base, S_sum, S_last]
      ring

/-- Modulus-explicit `k`-step bilinear form bound (`1 ≤ k`, unconditional on `α`, using
`fullRowNorm`), obtained by closing `iteration_bilinear_exists_full` with
`norm_dyadicBilinearForm_le_trivial_full`. -/
theorem main_theorem_full_exact {c M N k : ℕ} (hc : 0 < c) (hM : 0 < M) (hN : 0 < N)
    (hk : 1 ≤ k) (α β : ℤ → ℂ) {K : ℤ → ℤ → ℂ} (hK : IsBiperiodic c K) :
    ∃ ℓ : Fin k → ℤ,
      (∀ i : Fin k, |(ℓ i : ℝ)| ≤ (c : ℝ) / (if i.1 = 0 then 4 * (N : ℝ) else 4 * (M : ℝ))) ∧
      ‖dyadicBilinearForm M N α β K‖ ≤
        2 * iterPoissonConst c M N (k + 1) *
          Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
          ((∑ j : Fin k,
              fullRowNorm c (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^
                ((1 / 2 : ℝ) ^ j.1)) +
            (M : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1)) *
              fullRowNorm c (iterShiftCorr c ℓ K) ^ ((1 / 2 : ℝ) ^ k)) := by
  obtain ⟨ℓ, hℓ, hiter⟩ := iteration_bilinear_exists_full hc hM hN hk α β hK
  refine ⟨ℓ, hℓ, ?_⟩
  have htriv := norm_dyadicBilinearForm_le_trivial_full (M := M) hc hM α
    (fun m ↦ starRingEnd ℂ (α m)) (hK.iterShiftCorr ℓ)
  rw [dyadicL2Norm_conj, ← dyadicPoissonConst_def c M] at htriv
  have htriv_rpow :
      ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
          (iterShiftCorr c ℓ K)‖ ^ ((1 / 2 : ℝ) ^ k) ≤
        (dyadicPoissonConst c M *
          Real.sqrt (M : ℝ) * Real.sqrt ((c : ℝ) * (M : ℝ) * (M : ℝ)) *
          dyadicL2Norm M α * dyadicL2Norm M α *
          fullRowNorm c (iterShiftCorr c ℓ K)) ^ ((1 / 2 : ℝ) ^ k) :=
    Real.rpow_le_rpow (norm_nonneg _) htriv (by positivity)
  let P_rem : ℝ := iterPoissonConst c M N k *
    ((c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) *
      Real.sqrt (N : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ k) *
      dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ (k - 1)) * dyadicL2Norm N β)
  have hP_rem : 0 ≤ P_rem := mul_nonneg (iterPoissonConst_nonneg c M N k)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg c) _)
      (Real.sqrt_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg M) _))
      (Real.rpow_nonneg (dyadicL2Norm_nonneg M α) _)) (dyadicL2Norm_nonneg N β))
  have hclose := main_close_rem_term (N := N) hc hM hk α β
    (fullRowNorm_nonneg c (iterShiftCorr c ℓ K))
  have hmono_P : iterPoissonConst c M N k ≤ iterPoissonConst c M N (k + 1) :=
    iterPoissonConst_le_of_le (Nat.le_succ k)
  let base : ℝ := Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β
  have hbase : 0 ≤ base := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (dyadicL2Norm_nonneg M α)) (dyadicL2Norm_nonneg N β)
  let S_sum : ℝ := ∑ j : Fin k,
    fullRowNorm c (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^ ((1 / 2 : ℝ) ^ j.1)
  let S_last : ℝ := (M : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1)) *
    fullRowNorm c (iterShiftCorr c ℓ K) ^ ((1 / 2 : ℝ) ^ k)
  have hS_sum : 0 ≤ S_sum :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (fullRowNorm_nonneg c _) _
  have hS_last : 0 ≤ S_last :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) _)
      (Real.rpow_nonneg (fullRowNorm_nonneg c _) _)
  refine hiter.trans ?_
  calc
    _ = iterPoissonConst c M N k *
          (2 * base * S_sum +
            (c : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (k + 1)) *
              Real.sqrt (N : ℝ) * (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ k) *
              dyadicL2Norm M α ^ (1 - (1 / 2 : ℝ) ^ (k - 1)) * dyadicL2Norm N β *
              ‖dyadicBilinearForm M M α (fun m ↦ starRingEnd ℂ (α m))
                (iterShiftCorr c ℓ K)‖ ^ ((1 / 2 : ℝ) ^ k)) := by
        dsimp only [base, S_sum]
        ring
    _ ≤ iterPoissonConst c M N k * (2 * base * S_sum) +
          P_rem * (dyadicPoissonConst c M *
            Real.sqrt (M : ℝ) * Real.sqrt ((c : ℝ) * (M : ℝ) * (M : ℝ)) *
            dyadicL2Norm M α * dyadicL2Norm M α *
            fullRowNorm c (iterShiftCorr c ℓ K)) ^ ((1 / 2 : ℝ) ^ k) := by
      have h1 := add_le_add (le_refl (iterPoissonConst c M N k * (2 * base * S_sum)))
        (mul_le_mul_of_nonneg_left htriv_rpow hP_rem)
      exact Eq.trans_le (by dsimp only [P_rem, base, S_sum]; ring) h1
    _ = iterPoissonConst c M N k * (2 * base * S_sum) +
          iterPoissonConst c M N (k + 1) * (base * S_last) := by
      congr 1
      simpa only [P_rem, base, S_last, mul_assoc] using hclose
    _ ≤ iterPoissonConst c M N (k + 1) * (2 * base * S_sum) +
          iterPoissonConst c M N (k + 1) * (2 * base * S_last) := by
      refine add_le_add ?_ ?_
      · exact mul_le_mul_of_nonneg_right hmono_P (by positivity)
      · exact mul_le_mul_of_nonneg_left (by nlinarith) (iterPoissonConst_nonneg c M N (k + 1))
    _ = _ := by
      dsimp only [base, S_sum, S_last]
      ring

private lemma shift_bound_of_asymp {c M N : ℕ} (hc : 0 < c) (hN : 0 < N) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hMN_lo : c₁ * (N : ℝ) ≤ (M : ℝ)) {x : ℤ} {idx : ℕ}
    (hx : |(x : ℝ)| ≤ (c : ℝ) / (if idx = 0 then 4 * (N : ℝ) else 4 * (M : ℝ))) :
    |(x : ℝ)| ≤ max (1 / 4) (1 / (4 * c₁)) * ((c : ℝ) / (N : ℝ)) := by
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  split_ifs at hx with h0
  · refine hx.trans ?_
    have h1 : (c : ℝ) / (4 * (N : ℝ)) = (1 / 4) * ((c : ℝ) / (N : ℝ)) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg hc0 hNpos.le)
  · refine hx.trans ?_
    have h4cN_pos : 0 < 4 * c₁ * (N : ℝ) := by positivity
    have h4M_ge : 4 * c₁ * (N : ℝ) ≤ 4 * (M : ℝ) := by linarith
    have hdiv : (c : ℝ) / (4 * (M : ℝ)) ≤ (c : ℝ) / (4 * c₁ * (N : ℝ)) :=
      div_le_div_of_nonneg_left hc0 h4cN_pos h4M_ge
    have hrew : (c : ℝ) / (4 * c₁ * (N : ℝ)) = (1 / (4 * c₁)) * ((c : ℝ) / (N : ℝ)) := by
      field_simp [hc₁.ne', hNpos.ne']
    rw [hrew] at hdiv
    exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hc0 hNpos.le))

private lemma two_mul_iterPoissonConst_le_of_asymp {c M N k : ℕ} (hc : 0 < c)
    {c₂ R : ℝ} (hc₂ : 0 ≤ c₂)
    (hMN_hi : (M : ℝ) ≤ c₂ * (N : ℝ)) (hNc : (N : ℝ) ≤ R * (c : ℝ)) :
    2 * iterPoissonConst c M N (k + 1) ≤
      2 * Real.sqrt (SchwartzMap.dyadicBandFourierBound * (1 / 2 + R)) *
        (1 + Real.sqrt (SchwartzMap.dyadicBandFourierBound * (1 / 2 + c₂ * R))) := by
  have hMc : (M : ℝ) ≤ (c₂ * R) * (c : ℝ) := by
    calc
      (M : ℝ) ≤ c₂ * (N : ℝ) := hMN_hi
      _ ≤ c₂ * (R * (c : ℝ)) := mul_le_mul_of_nonneg_left hNc hc₂
      _ = (c₂ * R) * (c : ℝ) := by ring
  have hPN := dyadicPoissonConst_le_of_div_le hc hNc
  have hPM := dyadicPoissonConst_le_of_div_le hc hMc
  have hiter := iterPoissonConst_le_one_add c M N (k + 1)
  have hprod :
      iterPoissonConst c M N (k + 1) ≤
        Real.sqrt (SchwartzMap.dyadicBandFourierBound * (1 / 2 + R)) *
          (1 + Real.sqrt (SchwartzMap.dyadicBandFourierBound * (1 / 2 + c₂ * R))) := by
    refine hiter.trans ?_
    exact mul_le_mul hPN (add_le_add_right hPM 1)
      (by linarith [dyadicPoissonConst_nonneg c M])
      (Real.sqrt_nonneg _)
  linarith

/-- Theorem 1.1 (`\label{thm:main}`, lines 85–93 of `arXiv:2312.02525v1`) for coprime-supported
`α`: uniform `k`-step bilinear form bound in the regime `M ≍ N` and `N ≪ c` with implied constants
depending only on the comparability parameters `c₁, c₂, R`. -/
theorem main_theorem_coprime {c₁ c₂ R : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) :
    ∃ C_shift > 0, ∃ C_bound > 0,
      ∀ {c M N k : ℕ}, 0 < c → 0 < M → 0 < N → 1 ≤ k →
        c₁ * (N : ℝ) ≤ (M : ℝ) → (M : ℝ) ≤ c₂ * (N : ℝ) → (N : ℝ) ≤ R * (c : ℝ) →
        ∀ (α β : ℤ → ℂ) {K : ℤ → ℤ → ℂ}, IsBiperiodic c K →
          (∀ m ∈ Finset.Ico (M : ℤ) (2 * (M : ℤ)), α m ≠ 0 → IsCoprime m (c : ℤ)) →
          ∃ ℓ : Fin k → ℤ,
            (∀ i : Fin k, |(ℓ i : ℝ)| ≤ C_shift * ((c : ℝ) / (N : ℝ))) ∧
            ‖dyadicBilinearForm M N α β K‖ ≤
              C_bound * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) *
                dyadicL2Norm M α * dyadicL2Norm N β *
                ((∑ j : Fin k,
                    coprimeRowNorm c (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^
                      ((1 / 2 : ℝ) ^ j.1)) +
                  (M : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1)) *
                    coprimeRowNorm c (iterShiftCorr c ℓ K) ^ ((1 / 2 : ℝ) ^ k)) := by
  let R' : ℝ := max R 0
  have hR' : 0 ≤ R' := le_max_right R 0
  let C_shift : ℝ := max (1 / 4) (1 / (4 * c₁))
  let C_bound : ℝ := 2 * Real.sqrt (SchwartzMap.dyadicBandFourierBound * (1 / 2 + R')) *
    (1 + Real.sqrt (SchwartzMap.dyadicBandFourierBound * (1 / 2 + c₂ * R')))
  have hCs : 0 < C_shift := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hCb : 0 < C_bound := by
    have h1 : 0 < Real.sqrt (SchwartzMap.dyadicBandFourierBound * (1 / 2 + R')) :=
      Real.sqrt_pos.mpr (mul_pos SchwartzMap.dyadicBandFourierBound_pos (by positivity))
    have h2 : 0 < 1 + Real.sqrt (SchwartzMap.dyadicBandFourierBound * (1 / 2 + c₂ * R')) := by
      linarith [Real.sqrt_nonneg (SchwartzMap.dyadicBandFourierBound * (1 / 2 + c₂ * R'))]
    exact mul_pos (mul_pos (by norm_num) h1) h2
  refine ⟨C_shift, hCs, C_bound, hCb, ?_⟩
  intro c M N k hc hM hN hk hMN_lo hMN_hi hNc α β K hK hα
  have hNc' : (N : ℝ) ≤ R' * (c : ℝ) :=
    hNc.trans (mul_le_mul_of_nonneg_right (le_max_left R 0) (Nat.cast_nonneg c))
  obtain ⟨ℓ, hℓ, hexact⟩ := main_theorem_coprime_exact hc hM hN hk α β hK hα
  refine ⟨ℓ, fun i ↦ shift_bound_of_asymp hc hN hc₁ hMN_lo (hℓ i), ?_⟩
  have hC := two_mul_iterPoissonConst_le_of_asymp (k := k) hc hc₂ hMN_hi hNc'
  let tail : ℝ := Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
    ((∑ j : Fin k,
        coprimeRowNorm c (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^ ((1 / 2 : ℝ) ^ j.1)) +
      (M : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1)) *
        coprimeRowNorm c (iterShiftCorr c ℓ K) ^ ((1 / 2 : ℝ) ^ k))
  have htail : 0 ≤ tail := mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (dyadicL2Norm_nonneg M α)) (dyadicL2Norm_nonneg N β))
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (coprimeRowNorm_nonneg c _) _)
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) _)
        (Real.rpow_nonneg (coprimeRowNorm_nonneg c _) _)))
  refine hexact.trans ?_
  calc
    2 * iterPoissonConst c M N (k + 1) *
        Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
        ((∑ j : Fin k,
            coprimeRowNorm c (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^
              ((1 / 2 : ℝ) ^ j.1)) +
          (M : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1)) *
            coprimeRowNorm c (iterShiftCorr c ℓ K) ^ ((1 / 2 : ℝ) ^ k)) =
        (2 * iterPoissonConst c M N (k + 1)) * tail := by
      dsimp only [tail]
      ring
    _ ≤ C_bound * tail := mul_le_mul_of_nonneg_right hC htail
    _ = _ := by
      dsimp only [C_bound, tail]
      ring

/-- Theorem 1.1 (`\label{thm:main}`, lines 85–93 of `arXiv:2312.02525v1`, unconditional on `α`,
using `fullRowNorm`): uniform `k`-step bilinear form bound in the regime `M ≍ N` and `N ≪ c`. -/
theorem main_theorem_full {c₁ c₂ R : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) :
    ∃ C_shift > 0, ∃ C_bound > 0,
      ∀ {c M N k : ℕ}, 0 < c → 0 < M → 0 < N → 1 ≤ k →
        c₁ * (N : ℝ) ≤ (M : ℝ) → (M : ℝ) ≤ c₂ * (N : ℝ) → (N : ℝ) ≤ R * (c : ℝ) →
        ∀ (α β : ℤ → ℂ) {K : ℤ → ℤ → ℂ}, IsBiperiodic c K →
          ∃ ℓ : Fin k → ℤ,
            (∀ i : Fin k, |(ℓ i : ℝ)| ≤ C_shift * ((c : ℝ) / (N : ℝ))) ∧
            ‖dyadicBilinearForm M N α β K‖ ≤
              C_bound * Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) *
                dyadicL2Norm M α * dyadicL2Norm N β *
                ((∑ j : Fin k,
                    fullRowNorm c (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^
                      ((1 / 2 : ℝ) ^ j.1)) +
                  (M : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1)) *
                    fullRowNorm c (iterShiftCorr c ℓ K) ^ ((1 / 2 : ℝ) ^ k)) := by
  let R' : ℝ := max R 0
  have hR' : 0 ≤ R' := le_max_right R 0
  let C_shift : ℝ := max (1 / 4) (1 / (4 * c₁))
  let C_bound : ℝ := 2 * Real.sqrt (SchwartzMap.dyadicBandFourierBound * (1 / 2 + R')) *
    (1 + Real.sqrt (SchwartzMap.dyadicBandFourierBound * (1 / 2 + c₂ * R')))
  have hCs : 0 < C_shift := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hCb : 0 < C_bound := by
    have h1 : 0 < Real.sqrt (SchwartzMap.dyadicBandFourierBound * (1 / 2 + R')) :=
      Real.sqrt_pos.mpr (mul_pos SchwartzMap.dyadicBandFourierBound_pos (by positivity))
    have h2 : 0 < 1 + Real.sqrt (SchwartzMap.dyadicBandFourierBound * (1 / 2 + c₂ * R')) := by
      linarith [Real.sqrt_nonneg (SchwartzMap.dyadicBandFourierBound * (1 / 2 + c₂ * R'))]
    exact mul_pos (mul_pos (by norm_num) h1) h2
  refine ⟨C_shift, hCs, C_bound, hCb, ?_⟩
  intro c M N k hc hM hN hk hMN_lo hMN_hi hNc α β K hK
  have hNc' : (N : ℝ) ≤ R' * (c : ℝ) :=
    hNc.trans (mul_le_mul_of_nonneg_right (le_max_left R 0) (Nat.cast_nonneg c))
  obtain ⟨ℓ, hℓ, hexact⟩ := main_theorem_full_exact hc hM hN hk α β hK
  refine ⟨ℓ, fun i ↦ shift_bound_of_asymp hc hN hc₁ hMN_lo (hℓ i), ?_⟩
  have hC := two_mul_iterPoissonConst_le_of_asymp (k := k) hc hc₂ hMN_hi hNc'
  let tail : ℝ := Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
    ((∑ j : Fin k,
        fullRowNorm c (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^ ((1 / 2 : ℝ) ^ j.1)) +
      (M : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1)) *
        fullRowNorm c (iterShiftCorr c ℓ K) ^ ((1 / 2 : ℝ) ^ k))
  have htail : 0 ≤ tail := mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (dyadicL2Norm_nonneg M α)) (dyadicL2Norm_nonneg N β))
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (fullRowNorm_nonneg c _) _)
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) _)
        (Real.rpow_nonneg (fullRowNorm_nonneg c _) _)))
  refine hexact.trans ?_
  calc
    2 * iterPoissonConst c M N (k + 1) *
        Real.sqrt ((c : ℝ) * (M : ℝ) * (N : ℝ)) * dyadicL2Norm M α * dyadicL2Norm N β *
        ((∑ j : Fin k,
            fullRowNorm c (iterShiftCorr c (takeShift j.1 j.2.le ℓ) K) ^
              ((1 / 2 : ℝ) ^ j.1)) +
          (M : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1)) *
            fullRowNorm c (iterShiftCorr c ℓ K) ^ ((1 / 2 : ℝ) ^ k)) =
        (2 * iterPoissonConst c M N (k + 1)) * tail := by
      dsimp only [tail]
      ring
    _ ≤ C_bound * tail := mul_le_mul_of_nonneg_right hC htail
    _ = _ := by
      dsimp only [C_bound, tail]
      ring

end Papers.arxiv_2312_02525

end
