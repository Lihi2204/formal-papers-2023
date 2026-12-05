module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktoria Rudykh, Nikita Shulga, "Difference
   of irrationality measure functions", arXiv:2305.10264, https://arxiv.org/abs/2305.10264, DOI:
   https://doi.org/10.1007/s00605-023-01914-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.IrrationalityMeasure

/-!
# Constant-Tail Binet Asymptotics and Interlacing Difference Ratios

This module develops the exact Binet denominator formulas, plateau evaluations, asymptotic
limits, unimodular tail-coincidence obstruction, and normalized asymptotic difference ratios
along constant continued-fraction tails, supporting Sections 4 and 5 of Viktoria Rudykh and
Nikita Shulga, *Difference of irrationality measure functions* (`arXiv:2305.10264`).

## Main declarations

- `Papers.arxiv_2305_10264.cfIter_add`,
  `Papers.arxiv_2305_10264.cfPartQuot_add` (`cfPartQuot_add`): semigroup shift identities for
  complete quotients and integer partial quotients along continued-fraction tails.
- `Papers.arxiv_2305_10264.convDen_tail_add_two`,
  `Papers.arxiv_2305_10264.convDen_tail_binet`,
  `Papers.arxiv_2305_10264.irrationalityMeasureFun_eq_inv_tail_scale`,
  `Papers.arxiv_2305_10264.tendsto_convDen_tail_div_pow`,
  `Papers.arxiv_2305_10264.tendsto_irrationalityMeasureFun_convDen_tail_mul`: unified two-step
  linear recurrence, exact Binet formula, exact plateau evaluation, and asymptotic denominator
  and error limits for any irrational parameter `α` whose `N`-th complete quotient (`2 ≤ N`)
  equals the positive root `lam > 1` of `lam ^ 2 = c * lam + 1` (`1 ≤ c`).
- `Papers.arxiv_2305_10264.convDen_sqrt_two_add_one_eq`,
  `Papers.arxiv_2305_10264.tendsto_irrationalityMeasureFun_convDen_goldenRatio_mul`,
  `Papers.arxiv_2305_10264.tendsto_irrationalityMeasureFun_convDen_sqrt_two_add_one_mul`:
  closed-form Pell denominators of `√2 + 1` and specialization to `Real.goldenRatio` and `√2 + 1`.
- `Papers.arxiv_2305_10264.exists_int_add_or_sub_eq_of_convDen_tail_eq`,
  `Papers.arxiv_2305_10264.exists_tail_ratio_bounds_of_cfIter_eq`: unimodular determinant
  obstruction and unique normalized asymptotic denominator ratio `ρ ∈ (1, lam)` with exact
  asymptotic difference constant `max ρ (lam / ρ) - 1`.

## Source correspondence

In `main.tex` (`arXiv:2305.10264`):
- `\label{sec4}`, `\eqref{keps}`: `convDen_sqrt_two_add_one_eq`, `convDen_tail_binet`,
  `irrationalityMeasureFun_eq_inv_tail_scale`, `tendsto_convDen_tail_div_pow`,
  `tendsto_irrationalityMeasureFun_convDen_sqrt_two_add_one_mul`.
- `\label{sec5}`, `\label{remark1}`, `\label{remark2}`:
  `tendsto_irrationalityMeasureFun_convDen_goldenRatio_mul`,
  `exists_int_add_or_sub_eq_of_convDen_tail_eq`, `exists_tail_ratio_bounds_of_cfIter_eq`.

## Formalization notes

None in this module (see `PeriodicRatios.lean`, `OptimalityAndRemarks.lean`, and `README.md`).
-/

public section

namespace Papers.arxiv_2305_10264

open Real Dynamics PaperLib.Dynamics Filter

/-- Semigroup shift identity `cfIter α (j + k) = cfIter (cfIter α j) k` for complete quotients. -/
theorem cfIter_add (α : ℝ) (j k : ℕ) : cfIter α (j + k) = cfIter (cfIter α j) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, cfIter_succ, ih, ← cfIter_succ]

/-- Shift identity `cfPartQuot α (j + k) = cfPartQuot (cfIter α j) k` for integer partial
quotients. -/
theorem cfPartQuot_add (α : ℝ) (j k : ℕ) :
    cfPartQuot α (j + k) = cfPartQuot (cfIter α j) k := by
  rw [cfPartQuot_def, cfPartQuot_def, cfIter_add]

/-! ### 1. Constant-tail Binet formulas and convergent-error asymptotics -/

private lemma const_tail_bounds {c : ℕ} {lam : ℝ} (hlam : 1 < lam)
    (hsq : lam ^ 2 = (c : ℝ) * lam + 1) :
    lam - (c : ℝ) = lam⁻¹ ∧ 0 < lam⁻¹ ∧ lam⁻¹ < 1 ∧ (c : ℝ) < lam ∧ lam < (c : ℝ) + 1 := by
  have hpos : 0 < lam := zero_lt_one.trans hlam
  have hinv_eq : lam - (c : ℝ) = lam⁻¹ := eq_inv_of_mul_eq_one_left (by linear_combination hsq)
  exact ⟨hinv_eq, inv_pos.mpr hpos, inv_lt_one_of_one_lt₀ hlam, by linarith [inv_pos.mpr hpos],
    by linarith [inv_lt_one_of_one_lt₀ hlam]⟩

private lemma irrational_of_const_tail {c : ℕ} {lam : ℝ} (hlam : 1 < lam)
    (hsq : lam ^ 2 = (c : ℝ) * lam + 1) : Irrational lam := by
  obtain ⟨_, _, _, hgt, hlt⟩ := const_tail_bounds hlam hsq
  rintro ⟨q, hq⟩
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  have hqR : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  have hpolyR : ((q.num : ℝ) ^ 2) = (q.den : ℝ) * ((c : ℝ) * q.num + q.den) := by
    have h1 : ((q.num : ℝ) / (q.den : ℝ)) ^ 2 = (c : ℝ) * ((q.num : ℝ) / (q.den : ℝ)) + 1 := by
      rwa [← hqR, hq]
    field_simp at h1; linarith
  have hpolyZ : q.num ^ 2 = (q.den : ℤ) * ((c : ℤ) * q.num + q.den) := by exact_mod_cast hpolyR
  have hdvdN : q.den ∣ q.num.natAbs ^ 2 := by
    have h := Int.natAbs_dvd_natAbs.mpr ⟨(c : ℤ) * q.num + q.den, hpolyZ⟩
    simpa [Int.natAbs_pow] using h
  have hden1 : q.den = 1 := Nat.eq_one_of_dvd_one ((q.reduced.pow_left 2).symm.dvd_of_dvd_mul_left
    (by simpa using hdvdN))
  have hint : lam = (q.num : ℝ) := by rw [← hq, hqR, hden1, Nat.cast_one, div_one]
  rw [hint] at hgt hlt; have hgtZ : (c : ℤ) < q.num := by exact_mod_cast hgt
  have hltZ : q.num < (c : ℤ) + 1 := by exact_mod_cast hlt
  omega

private lemma cfIter_eq_self_of_const_tail {c : ℕ} {lam : ℝ} (hlam : 1 < lam)
    (hsq : lam ^ 2 = (c : ℝ) * lam + 1) : (∀ n : ℕ, Dynamics.cfIter lam n = lam) ∧
      (∀ n : ℕ, Dynamics.cfPartQuot lam n = (c : ℤ)) ∧
      (∀ n : ℕ, Dynamics.cfPartQuotNat lam n = c) := by
  obtain ⟨hinv_eq, _, _, hgt, hlt⟩ := const_tail_bounds hlam hsq
  have hfloor : ⌊lam⌋ = (c : ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hgt.le, by
    push_cast; exact hlt⟩
  have hfract : Int.fract lam = lam⁻¹ := by rw [Int.fract, hfloor, Int.cast_natCast, hinv_eq]
  have hiter : ∀ n : ℕ, Dynamics.cfIter lam n = lam := fun n ↦ by
    induction n with
    | zero => exact Dynamics.cfIter_zero lam
    | succ n ih => rw [Dynamics.cfIter_succ, ih, hfract, inv_inv]
  have hpq : ∀ n : ℕ, Dynamics.cfPartQuot lam n = (c : ℤ) := fun n ↦ by
    rw [Dynamics.cfPartQuot_def, hiter n, hfloor]
  exact ⟨hiter, hpq, fun n ↦ by rw [Dynamics.cfPartQuotNat_def, hpq n]; omega⟩

private lemma cfIter_tail_add {c : ℕ} {lam α : ℝ} (hlam : 1 < lam)
    (hsq : lam ^ 2 = (c : ℝ) * lam + 1) {N : ℕ} (hiter : Dynamics.cfIter α N = lam) (m : ℕ) :
    Dynamics.cfIter α (N + m) = lam ∧
      Dynamics.cfPartQuot α (N + m) = (c : ℤ) ∧
      Dynamics.cfPartQuotNat α (N + m) = c := by
  obtain ⟨hI, hP, _⟩ := cfIter_eq_self_of_const_tail hlam hsq
  exact ⟨by rw [cfIter_add, hiter, hI m], by rw [cfPartQuot_add, hiter, hP m],
    by rw [Dynamics.cfPartQuotNat_def, cfPartQuot_add, hiter, hP m]; omega⟩

/-- Two-step linear recurrence
`q_{N - 1 + (k + 2)}(α) = c * q_{N - 1 + (k + 1)}(α) + q_{N - 1 + k}(α)` along a constant
continued-fraction tail where `Dynamics.cfIter α N = lam` (`1 ≤ N`) and `lam > 1` satisfies
`lam ^ 2 = c * lam + 1`. -/
theorem convDen_tail_add_two {c : ℕ} {lam α : ℝ} (hlam : 1 < lam)
    (hsq : lam ^ 2 = (c : ℝ) * lam + 1) {N : ℕ} (hN : 1 ≤ N)
    (hiter : Dynamics.cfIter α N = lam) (k : ℕ) : Dynamics.convDen α (N - 1 + (k + 2)) =
      c * Dynamics.convDen α (N - 1 + (k + 1)) + Dynamics.convDen α (N - 1 + k) := by
  have hidx1 : N - 1 + (k + 2) = (N - 1 + k) + 2 := by omega
  have hidx2 : (N - 1 + k) + 2 = N + (k + 1) := by omega
  have hidx3 : N - 1 + (k + 1) = (N - 1 + k) + 1 := by omega
  rw [hidx1, Dynamics.convDen_add_two, hidx2, (cfIter_tail_add hlam hsq hiter (k + 1)).2.2, hidx3]

private lemma convDen_tail_binet_aux {c : ℕ} {lam α : ℝ} (hlam : 1 < lam)
    (hsq : lam ^ 2 = (c : ℝ) * lam + 1) {N : ℕ} (hN : 2 ≤ N)
    (hiter : Dynamics.cfIter α N = lam) (k : ℕ) : (Dynamics.convDen α (N - 1 + k) : ℝ) =
      (((Dynamics.convDen α (N - 1) : ℝ) * lam + (Dynamics.convDen α (N - 2) : ℝ)) * lam ^ k -
        ((Dynamics.convDen α (N - 1) : ℝ) * (-lam⁻¹) + (Dynamics.convDen α (N - 2) : ℝ)) *
          (-lam⁻¹) ^ k) / (lam + lam⁻¹) := by
  have hpos : 0 < lam := zero_lt_one.trans hlam; have hΔ : 0 < lam + lam⁻¹ := by positivity
  have hconj_sq : (-lam⁻¹) ^ 2 = (c : ℝ) * (-lam⁻¹) + 1 := by field_simp; linear_combination -hsq
  have hdiff : lam - lam⁻¹ = (c : ℝ) := by
    obtain ⟨hinv_eq, _, _, _, _⟩ := const_tail_bounds hlam hsq; linarith
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp only [Nat.add_zero, pow_zero, mul_one]
      rw [show ((Dynamics.convDen α (N - 1) : ℝ) * lam + (Dynamics.convDen α (N - 2) : ℝ) -
            ((Dynamics.convDen α (N - 1) : ℝ) * -lam⁻¹ + (Dynamics.convDen α (N - 2) : ℝ))) =
          (Dynamics.convDen α (N - 1) : ℝ) * (lam + lam⁻¹) by ring,
        mul_div_cancel_right₀ _ hΔ.ne']
    · have hN_eq : N - 1 + 1 = (N - 2) + 2 := by omega
      have hN2 : (N - 2) + 2 = N := by omega
      have hN1 : (N - 2) + 1 = N - 1 := by omega
      rw [hN_eq, Dynamics.convDen_add_two, hN2, hN1,
        (show N = N + 0 by omega), (cfIter_tail_add hlam hsq hiter 0).2.2]
      push_cast; rw [eq_div_iff hΔ.ne']
      linear_combination -(Dynamics.convDen α (N - 1) : ℝ) * (lam + lam⁻¹) * hdiff
    · rw [convDen_tail_add_two hlam hsq (by omega) hiter k]
      push_cast; rw [ih (k + 1) (by omega), ih k (by omega)]
      set u := (Dynamics.convDen α (N - 1) : ℝ) * lam + (Dynamics.convDen α (N - 2) : ℝ)
      set v := (Dynamics.convDen α (N - 1) : ℝ) * (-lam⁻¹) + (Dynamics.convDen α (N - 2) : ℝ)
      rw [eq_div_iff hΔ.ne', show ((c : ℝ) * ((u * lam ^ (k + 1) - v * (-lam⁻¹) ^ (k + 1)) /
          (lam + lam⁻¹)) + (u * lam ^ k - v * (-lam⁻¹) ^ k) / (lam + lam⁻¹)) * (lam + lam⁻¹) =
          (c : ℝ) * (u * lam ^ (k + 1) - v * (-lam⁻¹) ^ (k + 1)) +
            (u * lam ^ k - v * (-lam⁻¹) ^ k) by field_simp]
      linear_combination -(u * lam ^ k) * hsq + (v * (-lam⁻¹) ^ k) * hconj_sq

/-- Exact Binet formula for `(Dynamics.convDen α (N - 1 + k) : ℝ)` along a constant
continued-fraction tail `Dynamics.cfIter α N = lam` (`2 ≤ N`), where `lam > 1` satisfies
`lam ^ 2 = c * lam + 1`. -/
theorem convDen_tail_binet {c : ℕ} {lam α : ℝ} (hlam : 1 < lam)
    (hsq : lam ^ 2 = (c : ℝ) * lam + 1) {N : ℕ} (hN : 2 ≤ N)
    (hiter : Dynamics.cfIter α N = lam) (k : ℕ) : (Dynamics.convDen α (N - 1 + k) : ℝ) =
      (((Dynamics.convDen α (N - 1) : ℝ) * lam + (Dynamics.convDen α (N - 2) : ℝ)) * lam ^ k -
        ((Dynamics.convDen α (N - 1) : ℝ) * (-lam)⁻¹ + (Dynamics.convDen α (N - 2) : ℝ)) *
          (-lam) ^ (-(k : ℤ))) / (lam + lam⁻¹) := by
  rw [convDen_tail_binet_aux hlam hsq hN hiter k, neg_inv, zpow_neg, zpow_natCast, ← inv_pow]

private lemma tail_scale_recurrence {c : ℕ} {lam α : ℝ} (hlam : 1 < lam)
    (hsq : lam ^ 2 = (c : ℝ) * lam + 1) {N : ℕ} (hN : 2 ≤ N)
    (hiter : Dynamics.cfIter α N = lam) (k : ℕ) :
    (Dynamics.convDen α (N - 1 + k) : ℝ) * lam + (Dynamics.convDenPred α (N - 1 + k) : ℝ) =
      ((Dynamics.convDen α (N - 1) : ℝ) * lam + (Dynamics.convDen α (N - 2) : ℝ)) * lam ^ k := by
  induction k with
  | zero =>
    obtain ⟨m, hm⟩ : ∃ m, N - 1 = m + 1 := ⟨N - 2, by omega⟩
    simp only [Nat.add_zero, pow_zero, mul_one]
    rw [hm, Dynamics.convDenPred_succ, show m = N - 2 by omega]
  | succ k ih =>
    have hidx : N - 1 + (k + 1) = (N - 1 + k) + 1 := by omega
    have hidxN : (N - 1 + k) + 1 = N + k := by omega
    rw [hidx, Dynamics.convDen_succ_eq, Dynamics.convDenPred_succ, hidxN,
      (cfIter_tail_add hlam hsq hiter k).2.2]
    push_cast; linear_combination -(Dynamics.convDen α (N - 1 + k) : ℝ) * hsq + lam * ih

private lemma tail_scale_shift_convDen {c : ℕ} {lam α : ℝ} (hlam : 1 < lam)
    (hsq : lam ^ 2 = (c : ℝ) * lam + 1) {N : ℕ} (hN : 2 ≤ N)
    (hiter : Dynamics.cfIter α N = lam) (d : ℕ) :
    (Dynamics.convDen α (N + d - 1) : ℝ) * lam + (Dynamics.convDen α (N + d - 2) : ℝ) =
      ((Dynamics.convDen α (N - 1) : ℝ) * lam + (Dynamics.convDen α (N - 2) : ℝ)) * lam ^ d := by
  have hrec := tail_scale_recurrence hlam hsq hN hiter d
  obtain ⟨m, hm⟩ : ∃ m, N - 1 + d = m + 1 := ⟨N + d - 2, by omega⟩
  rwa [hm, Dynamics.convDenPred_succ, show m + 1 = N + d - 1 by omega,
    show m = N + d - 2 by omega] at hrec

private lemma cfApproxDist_tail_eq {c : ℕ} {lam α : ℝ} (hlam : 1 < lam)
    (hsq : lam ^ 2 = (c : ℝ) * lam + 1) {N : ℕ} (hN : 2 ≤ N)
    (hiter : Dynamics.cfIter α N = lam) (k : ℕ) : cfApproxDist α (N - 1 + k) =
      (((Dynamics.convDen α (N - 1) : ℝ) * lam +
        (Dynamics.convDen α (N - 2) : ℝ)) * lam ^ k)⁻¹ := by
  have hα : Irrational α :=
    Dynamics.irrational_cfIter_iff.mp (hiter ▸ irrational_of_const_tail hlam hsq)
  have hidx : N - 1 + k + 1 = N + k := by omega
  rw [cfApproxDist_eq_one_div hα (N - 1 + k), hidx,
    (cfIter_tail_add hlam hsq hiter k).1, mul_comm lam,
    tail_scale_recurrence hlam hsq hN hiter k, one_div]

/-- Exact reciprocal evaluation of `α.irrationalityMeasureFun x` on every convergent plateau
`[q_{N - 1 + k}(α), q_{N + k}(α))` along a constant continued-fraction tail
`Dynamics.cfIter α N = lam` (`2 ≤ N`), where `lam > 1` satisfies `lam ^ 2 = c * lam + 1`. -/
theorem irrationalityMeasureFun_eq_inv_tail_scale {c : ℕ} {lam α : ℝ} (hlam : 1 < lam)
    (hsq : lam ^ 2 = (c : ℝ) * lam + 1) {N : ℕ} (hN : 2 ≤ N)
    (hiter : Dynamics.cfIter α N = lam) (k : ℕ) {x : ℝ}
    (hx_lo : (Dynamics.convDen α (N - 1 + k) : ℝ) ≤ x)
    (hx_hi : x < (Dynamics.convDen α (N - 1 + k + 1) : ℝ)) : α.irrationalityMeasureFun x =
      (((Dynamics.convDen α (N - 1) : ℝ) * lam +
        (Dynamics.convDen α (N - 2) : ℝ)) * lam ^ k)⁻¹ := by
  have hα : Irrational α :=
    Dynamics.irrational_cfIter_iff.mp (hiter ▸ irrational_of_const_tail hlam hsq)
  rw [hα.irrationalityMeasureFun_eq_cfApproxDist hx_lo hx_hi,
    cfApproxDist_tail_eq hlam hsq hN hiter k]

/-- Asymptotic limit `(Dynamics.convDen α (N - 1 + k) : ℝ) / lam ^ k → u / (lam + lam⁻¹)` as
`k → ∞` along a constant continued-fraction tail `Dynamics.cfIter α N = lam` (`2 ≤ N`). -/
theorem tendsto_convDen_tail_div_pow {c : ℕ} {lam α : ℝ} (hlam : 1 < lam)
    (hsq : lam ^ 2 = (c : ℝ) * lam + 1) {N : ℕ} (hN : 2 ≤ N) (hiter : Dynamics.cfIter α N = lam) :
    Tendsto (fun k : ℕ ↦ (Dynamics.convDen α (N - 1 + k) : ℝ) / lam ^ k) atTop
      (nhds (((Dynamics.convDen α (N - 1) : ℝ) * lam + (Dynamics.convDen α (N - 2) : ℝ)) /
        (lam + lam⁻¹))) := by
  have hpos : 0 < lam := zero_lt_one.trans hlam
  set u := (Dynamics.convDen α (N - 1) : ℝ) * lam + (Dynamics.convDen α (N - 2) : ℝ)
  set v := (Dynamics.convDen α (N - 1) : ℝ) * (-lam⁻¹) + (Dynamics.convDen α (N - 2) : ℝ)
  have hzero : Tendsto (fun k : ℕ ↦ (-(lam⁻¹ ^ 2)) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by
      rw [abs_neg, abs_of_pos (by positivity)]
      exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hlam) (by omega))
  have hfn : (fun k : ℕ ↦ (Dynamics.convDen α (N - 1 + k) : ℝ) / lam ^ k) =
      fun k : ℕ ↦ u / (lam + lam⁻¹) - (v / (lam + lam⁻¹)) * (-(lam⁻¹ ^ 2)) ^ k := by
    ext k
    rw [convDen_tail_binet_aux hlam hsq hN hiter k]
    have hpow : (-lam⁻¹) ^ k / lam ^ k = (-(lam⁻¹ ^ 2)) ^ k := by
      rw [← div_pow, show -lam⁻¹ / lam = -(lam⁻¹ ^ 2) by field_simp]
    calc (u * lam ^ k - v * (-lam⁻¹) ^ k) / (lam + lam⁻¹) / lam ^ k
        = (u * (lam ^ k / lam ^ k) - v * ((-lam⁻¹) ^ k / lam ^ k)) / (lam + lam⁻¹) := by ring
      _ = u / (lam + lam⁻¹) - (v / (lam + lam⁻¹)) * (-(lam⁻¹ ^ 2)) ^ k := by
          rw [div_self (pow_ne_zero k hpos.ne'), hpow]; ring
  rw [hfn]; simpa using tendsto_const_nhds.sub (hzero.const_mul (v / (lam + lam⁻¹)))

/-- Asymptotic reciprocal product limit
`α.irrationalityMeasureFun (convDen α (N - 1 + k)) * ((lam + lam⁻¹) * convDen α (N - 1 + k)) → 1`
as `k → ∞` along a constant continued-fraction tail `Dynamics.cfIter α N = lam` (`2 ≤ N`). -/
theorem tendsto_irrationalityMeasureFun_convDen_tail_mul {c : ℕ} {lam α : ℝ} (hlam : 1 < lam)
    (hsq : lam ^ 2 = (c : ℝ) * lam + 1) {N : ℕ} (hN : 2 ≤ N) (hiter : Dynamics.cfIter α N = lam) :
    Tendsto (fun k : ℕ ↦
        α.irrationalityMeasureFun (Dynamics.convDen α (N - 1 + k)) *
          ((lam + lam⁻¹) * (Dynamics.convDen α (N - 1 + k) : ℝ)))
      atTop (nhds 1) := by
  have hpos : 0 < lam := zero_lt_one.trans hlam; have hΔ : (lam + lam⁻¹) ≠ 0 := by positivity
  have hα : Irrational α :=
    Dynamics.irrational_cfIter_iff.mp (hiter ▸ irrational_of_const_tail hlam hsq)
  set u := (Dynamics.convDen α (N - 1) : ℝ) * lam + (Dynamics.convDen α (N - 2) : ℝ)
  set v := (Dynamics.convDen α (N - 1) : ℝ) * (-lam⁻¹) + (Dynamics.convDen α (N - 2) : ℝ)
  have hu_pos : 0 < u := by
    have := Dynamics.one_le_convDen hα (N - 1); have := Dynamics.one_le_convDen hα (N - 2)
    positivity
  have hzero : Tendsto (fun k : ℕ ↦ (-(lam⁻¹ ^ 2)) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by
      rw [abs_neg, abs_of_pos (by positivity)]
      exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hlam) (by omega))
  have hfn : (fun k : ℕ ↦ α.irrationalityMeasureFun (Dynamics.convDen α (N - 1 + k)) *
        ((lam + lam⁻¹) * (Dynamics.convDen α (N - 1 + k) : ℝ))) =
      fun k : ℕ ↦ 1 - (v / u) * (-(lam⁻¹ ^ 2)) ^ k := by
    ext k
    have hlt : (Dynamics.convDen α (N - 1 + k) : ℝ) < (Dynamics.convDen α (N - 1 + k + 1) : ℝ) :=
      mod_cast Dynamics.convDen_lt_succ_of_one_le hα (by omega)
    rw [irrationalityMeasureFun_eq_inv_tail_scale hlam hsq hN hiter k le_rfl hlt,
      convDen_tail_binet_aux hlam hsq hN hiter k]
    have hpow : (-lam⁻¹) ^ k / lam ^ k = (-(lam⁻¹ ^ 2)) ^ k := by
      rw [← div_pow, show -lam⁻¹ / lam = -(lam⁻¹ ^ 2) by field_simp]
    have hmulΔ : (lam + lam⁻¹) * ((u * lam ^ k - v * (-lam⁻¹) ^ k) / (lam + lam⁻¹)) =
        u * lam ^ k - v * (-lam⁻¹) ^ k := mul_div_cancel₀ _ hΔ
    have halg : (u * lam ^ k)⁻¹ * (u * lam ^ k - v * (-lam⁻¹) ^ k) =
        1 - (v / u) * ((-lam⁻¹) ^ k / lam ^ k) := by
      have hne_uk : u * lam ^ k ≠ 0 := mul_ne_zero hu_pos.ne' (pow_ne_zero k hpos.ne'); field_simp
    rw [hmulΔ, halg, hpow]
  rw [hfn]; simpa using tendsto_const_nhds.sub (hzero.const_mul (v / u))

private lemma goldenRatio_add_inv : goldenRatio + goldenRatio⁻¹ = √5 := by
  have hinv : goldenRatio⁻¹ = goldenRatio - 1 :=
    inv_eq_of_mul_eq_one_right (by linear_combination goldenRatio_sq)
  rw [hinv, show goldenRatio = (1 + √5) / 2 from rfl]; ring

private lemma sqrt_two_add_one_sq : (√2 + 1) ^ 2 = (2 : ℕ) * (√2 + 1) + 1 := by
  push_cast
  linear_combination sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)

private lemma sqrt_two_add_one_add_inv : (√2 + 1) + (√2 + 1)⁻¹ = 2 * √2 := by
  have hinv : (√2 + 1)⁻¹ = √2 - 1 :=
    inv_eq_of_mul_eq_one_right (by linear_combination sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2))
  rw [hinv]; ring

private lemma one_lt_sqrt_two_add_one : 1 < √2 + 1 := by
  have hpos : 0 < √2 := sqrt_pos.mpr two_pos; linarith

/-- Closed-form Pell denominator formula
`(Dynamics.convDen (√2 + 1) n : ℝ) = ((2 + √2) * (√2 + 1) ^ n + (2 - √2) * (-(√2 + 1)) ^ (-n)) / 4`
for all `n : ℕ`. -/
theorem convDen_sqrt_two_add_one_eq (n : ℕ) : (Dynamics.convDen (√2 + 1) n : ℝ) =
      ((2 + √2) * (√2 + 1) ^ n + (2 - √2) * (-(√2 + 1)) ^ (-(n : ℤ))) / 4 := by
  have hsq2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two; have hinv : (-(√2 + 1))⁻¹ = 1 - √2 :=
    inv_eq_of_mul_eq_one_right (by linear_combination hsq2)
  have hzpow_eq : ∀ m : ℕ, (-(√2 + 1)) ^ (-(m : ℤ)) = (1 - √2) ^ m := fun m ↦ by
    rw [zpow_neg, zpow_natCast, ← inv_pow, hinv]
  rw [hzpow_eq]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp; ring
    · rw [Dynamics.convDen_one, Dynamics.cfPartQuotNat_sqrt_two_add_one]
      push_cast
      linear_combination -hsq2 / 2
    · rw [Dynamics.convDen_add_two, Dynamics.cfPartQuotNat_sqrt_two_add_one]
      push_cast; rw [ih (k + 1) (by omega), ih k (by omega)]
      linear_combination
        -((2 + √2) * (√2 + 1) ^ k / 4) * hsq2 - ((2 - √2) * (1 - √2) ^ k / 4) * hsq2

/-- Specialization of `tendsto_irrationalityMeasureFun_convDen_tail_mul` to the golden ratio tail:
if `Dynamics.cfIter α N = Real.goldenRatio` (`2 ≤ N`), then
`α.irrationalityMeasureFun (convDen α (N - 1 + k)) * (√5 * convDen α (N - 1 + k)) → 1`. -/
theorem tendsto_irrationalityMeasureFun_convDen_goldenRatio_mul {α : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hiter : Dynamics.cfIter α N = goldenRatio) : Tendsto (fun k : ℕ ↦
        α.irrationalityMeasureFun (Dynamics.convDen α (N - 1 + k)) *
          (√5 * (Dynamics.convDen α (N - 1 + k) : ℝ)))
      atTop (nhds 1) := by
  rw [← goldenRatio_add_inv]
  exact tendsto_irrationalityMeasureFun_convDen_tail_mul (c := 1) one_lt_goldenRatio
    (by push_cast; linear_combination goldenRatio_sq) hN hiter

/-- Specialization of `tendsto_irrationalityMeasureFun_convDen_tail_mul` to the `√2 + 1` tail:
if `Dynamics.cfIter α N = √2 + 1` (`2 ≤ N`), then
`α.irrationalityMeasureFun (convDen α (N - 1 + k)) * (2 * √2 * convDen α (N - 1 + k)) → 1`. -/
theorem tendsto_irrationalityMeasureFun_convDen_sqrt_two_add_one_mul {α : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hiter : Dynamics.cfIter α N = √2 + 1) : Tendsto (fun k : ℕ ↦
        α.irrationalityMeasureFun (Dynamics.convDen α (N - 1 + k)) *
          (2 * √2 * (Dynamics.convDen α (N - 1 + k) : ℝ)))
      atTop (nhds 1) := by
  rw [← sqrt_two_add_one_add_inv]; exact tendsto_irrationalityMeasureFun_convDen_tail_mul (c := 2)
    one_lt_sqrt_two_add_one sqrt_two_add_one_sq hN hiter

/-! ### 2. Tail denominator coincidence and normalized interlacing difference ratios -/

/-- If two irrational real numbers `α` and `β` have identical convergent denominators along shifted
tails `N₀ + k` and `M₀ + k` for all `k : ℕ`, then `α + β` or `α - β` is an integer. -/
theorem exists_int_add_or_sub_eq_of_convDen_tail_eq {α β : ℝ} (hα : Irrational α)
    (hβ : Irrational β) {N₀ M₀ : ℕ}
    (hden : ∀ k : ℕ, Dynamics.convDen α (N₀ + k) = Dynamics.convDen β (M₀ + k)) :
    ∃ z : ℤ, α + β = z ∨ α - β = z := by
  set ε : ℤ := (-1 : ℤ) ^ N₀ * (-1 : ℤ) ^ M₀; have hε_cases : ε = 1 ∨ ε = -1 := by
    rcases neg_one_pow_eq_or ℤ N₀ with h1 | h1 <;> rcases neg_one_pow_eq_or ℤ M₀ with h2 | h2 <;>
      simp [ε, h1, h2]
  have hdist0 : distInt (α - (ε : ℝ) * β) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (distInt_nonneg _)
    rw [zero_add]; set m : ℕ := ⌊2 / δ⌋₊ + 1; have hδ_ge : 2 / (m : ℝ) ≤ δ := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact ((div_lt_iff₀ hδ).mp (by push_cast [m]; exact Nat.lt_floor_add_one (2 / δ))).le
    set k : ℕ := 2 * m + 1; set A : ℕ := N₀ + k
    set B : ℕ := M₀ + k; set Q : ℕ := Dynamics.convDen α A
    set Qprev : ℕ := Dynamics.convDen α (A - 1); set Qnext : ℕ := Dynamics.convDen α (A + 1)
    have hQB : Dynamics.convDen β B = Q := (hden k).symm
    have hQBprev : Dynamics.convDen β (B - 1) = Qprev := by
      have h := (hden (k - 1)).symm
      rwa [show N₀ + (k - 1) = A - 1 by omega, show M₀ + (k - 1) = B - 1 by omega] at h
    have hQBnext : Dynamics.convDen β (B + 1) = Qnext := (hden (k + 1)).symm
    have hdetα : convNum α (A - 1) * (Q : ℤ) - (Qprev : ℤ) * convNum α A =
        (-1 : ℤ) ^ A := convNum_sub_mul_convDen hα (by omega)
    have hdetβ : convNum β (B - 1) * (Q : ℤ) - (Qprev : ℤ) * convNum β B =
        (-1 : ℤ) ^ B := by
      have h1 : 1 ≤ B := by omega
      simpa [hQB, hQBprev] using convNum_sub_mul_convDen hβ h1
    have hsign : (-1 : ℤ) ^ A = ε * (-1 : ℤ) ^ B := by
      simp only [A, B, ε, pow_add]
      rcases neg_one_pow_eq_or ℤ N₀ with h1 | h1 <;>
        rcases neg_one_pow_eq_or ℤ M₀ with h2 | h2 <;>
        rcases neg_one_pow_eq_or ℤ k with h3 | h3 <;> simp [h1, h2, h3]
    have hlin : (convNum α (A - 1) - ε * convNum β (B - 1)) * (Q : ℤ) =
        (Qprev : ℤ) * (convNum α A - ε * convNum β B) := by
      linear_combination hdetα - ε * hdetβ + hsign
    have hcop : IsCoprime (Q : ℤ) (Qprev : ℤ) := by
      refine ⟨(-1 : ℤ) ^ A * convNum α (A - 1), -((-1 : ℤ) ^ A * convNum α A),
        ?_⟩
      have hsqA : ((-1 : ℤ) ^ A) ^ 2 = 1 := by
        rcases neg_one_pow_eq_or ℤ A with ha | ha <;> simp [ha]
      linear_combination (-1 : ℤ) ^ A * hdetα + hsqA
    obtain ⟨z, hz⟩ : (Q : ℤ) ∣ (convNum α A - ε * convNum β B) :=
      hcop.dvd_of_dvd_mul_left ⟨convNum α (A - 1) - ε * convNum β (B - 1),
        by linear_combination -hlin⟩
    have hQpos : (0 : ℝ) < (Q : ℝ) := mod_cast Dynamics.one_le_convDen hα A
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := mod_cast Dynamics.one_le_convDen hα A
    have hQm : m ≤ Qnext := by
      calc m ≤ 2 ^ m := Nat.lt_two_pow_self.le
        _ ≤ 2 ^ m * Dynamics.convDen α (N₀ + 2) :=
            Nat.le_mul_of_pos_right _ (Dynamics.one_le_convDen hα (N₀ + 2))
        _ ≤ Dynamics.convDen α ((N₀ + 2) + 2 * m) := two_pow_mul_convDen_le hα (N₀ + 2) m
        _ = Qnext := by congr 1; omega
    have herrα : |α - (convNum α A : ℝ) / (Q : ℝ)| < 1 / (Qnext : ℝ) := by
      have h1 : |(Q : ℝ) * α - (convNum α A : ℝ)| < 1 / (Qnext : ℝ) := by
        simpa [cfApproxDist_def, Q, Qnext] using
          cfApproxDist_lt_one_div_convDen hα A
      rw [show α - (convNum α A : ℝ) / (Q : ℝ) =
            ((Q : ℝ) * α - (convNum α A : ℝ)) / (Q : ℝ) by field_simp,
        abs_div, abs_of_pos hQpos]
      exact (div_le_self (abs_nonneg _) hQ1).trans_lt h1
    have herrβ : |β - (convNum β B : ℝ) / (Q : ℝ)| < 1 / (Qnext : ℝ) := by
      have h1 : |(Q : ℝ) * β - (convNum β B : ℝ)| < 1 / (Qnext : ℝ) := by
        simpa [cfApproxDist_def, hQB, hQBnext] using
          cfApproxDist_lt_one_div_convDen hβ B
      rw [show β - (convNum β B : ℝ) / (Q : ℝ) =
            ((Q : ℝ) * β - (convNum β B : ℝ)) / (Q : ℝ) by field_simp,
        abs_div, abs_of_pos hQpos]
      exact (div_le_self (abs_nonneg _) hQ1).trans_lt h1
    have hzR : (convNum α A : ℝ) / (Q : ℝ) -
        (ε : ℝ) * ((convNum β B : ℝ) / (Q : ℝ)) = (z : ℝ) := by
      have hz' : (convNum α A : ℝ) - (ε : ℝ) * (convNum β B : ℝ) =
          (Q : ℝ) * (z : ℝ) := mod_cast hz
      field_simp; linarith
    have habsε : |(ε : ℝ)| = 1 := by rcases hε_cases with h | h <;> simp [h]
    calc distInt (α - (ε : ℝ) * β)
        ≤ |(α - (ε : ℝ) * β) - (z : ℝ)| := distInt_le_abs_sub_int _ z
      _ = |(α - (convNum α A : ℝ) / (Q : ℝ)) -
            (ε : ℝ) * (β - (convNum β B : ℝ) / (Q : ℝ))| := by rw [← hzR]; ring_nf
      _ ≤ |α - (convNum α A : ℝ) / (Q : ℝ)| +
            |(ε : ℝ) * (β - (convNum β B : ℝ) / (Q : ℝ))| := abs_sub _ _
      _ = |α - (convNum α A : ℝ) / (Q : ℝ)| +
            |β - (convNum β B : ℝ) / (Q : ℝ)| := by rw [abs_mul, habsε, one_mul]
      _ ≤ 1 / (Qnext : ℝ) + 1 / (Qnext : ℝ) := add_le_add herrα.le herrβ.le
      _ = 2 / (Qnext : ℝ) := by ring
      _ ≤ 2 / (m : ℝ) := div_le_div_of_nonneg_left zero_le_two (by positivity) (mod_cast hQm)
      _ ≤ δ := hδ_ge
  obtain ⟨z, hz⟩ := distInt_eq_zero_iff.mp hdist0
  rcases hε_cases with h1 | h1
  · exact ⟨z, Or.inr (by rw [h1, Int.cast_one, one_mul] at hz; exact hz)⟩
  · exact ⟨z, Or.inl (by rw [h1, Int.cast_neg, Int.cast_one] at hz; linarith)⟩

private lemma existsUnique_zpow_mem_Ico {lam y : ℝ} (hlam : 1 < lam) (hy : 0 < y) :
    ∃! r : ℤ, 1 ≤ y * lam ^ r ∧ y * lam ^ r < lam := by
  have hpos : 0 < lam := zero_lt_one.trans hlam
  have hex : ∃ r : ℤ, 1 ≤ y * lam ^ r ∧ y * lam ^ r < lam := by
    rcases le_or_gt 1 y with hy1 | hy1
    · obtain ⟨K, hK⟩ := (tendsto_pow_atTop_atTop_of_one_lt hlam).eventually_gt_atTop y |>.exists
      classical
      have hexN : ∃ k : ℕ, y < lam ^ k := ⟨K, hK⟩; set k := Nat.find hexN
      have hk_spec : y < lam ^ k := Nat.find_spec hexN; have hk_pos : 1 ≤ k := by
        by_contra! hk0; interval_cases k; simp only [pow_zero] at hk_spec; linarith
      have hk_min : lam ^ (k - 1) ≤ y := by
        by_contra! hlt; exact Nat.find_min hexN (by omega : k - 1 < k) hlt
      refine ⟨-((k - 1 : ℕ) : ℤ), ?_, ?_⟩
      · rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, one_le_div (pow_pos hpos _)]; exact hk_min
      · rw [zpow_neg, zpow_natCast, mul_inv_lt_iff₀ (pow_pos hpos _), ← pow_succ',
          show k - 1 + 1 = k by omega]; exact hk_spec
    · obtain ⟨K, hK⟩ := (tendsto_pow_atTop_atTop_of_one_lt hlam).eventually_gt_atTop y⁻¹ |>.exists
      classical
      have hexN : ∃ k : ℕ, y⁻¹ ≤ lam ^ k := ⟨K, hK.le⟩; set k := Nat.find hexN
      have hk_spec : y⁻¹ ≤ lam ^ k := Nat.find_spec hexN; have hk_pos : 1 ≤ k := by
        by_contra! hk0; interval_cases k; simp only [pow_zero] at hk_spec
        linarith [one_lt_inv_iff₀.mpr ⟨hy, hy1⟩]
      have hk_min : lam ^ (k - 1) < y⁻¹ := by
        by_contra! hle; exact Nat.find_min hexN (by omega : k - 1 < k) hle
      refine ⟨(k : ℤ), (inv_le_iff_one_le_mul₀' hy).mp hk_spec, ?_⟩
      rw [zpow_natCast, show k = (k - 1) + 1 by omega, pow_succ, ← mul_assoc]
      have hlt1 : y * lam ^ (k - 1) < 1 := by
        have hmul := mul_lt_mul_of_pos_left hk_min hy; rwa [mul_inv_cancel₀ hy.ne'] at hmul
      nlinarith
  obtain ⟨r, hr⟩ := hex
  refine ⟨r, hr, fun r' hr' ↦ ?_⟩
  rcases lt_trichotomy r' r with hlt | rfl | hgt
  · exfalso
    have hmul : y * lam ^ (r' + 1) ≤ y * lam ^ r :=
      mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hlam.le (by omega)) hy.le
    rw [zpow_add₀ hpos.ne', zpow_one, ← mul_assoc] at hmul; nlinarith [hr.2, hr'.1]
  · rfl
  · exfalso
    have hmul : y * lam ^ (r + 1) ≤ y * lam ^ r' :=
      mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hlam.le (by omega)) hy.le
    rw [zpow_add₀ hpos.ne', zpow_one, ← mul_assoc] at hmul; nlinarith [hr'.2, hr.1]

/-- Linear lower bound `j < convDen γ (1 + j)` for irrational `γ` and every `j : ℕ`. -/
lemma lt_convDen_add_one {γ : ℝ} (hγ : Irrational γ) :
    ∀ j : ℕ, j < Dynamics.convDen γ (1 + j)
  | 0 => Dynamics.one_le_convDen hγ 1
  | j + 1 => by
    have ih := lt_convDen_add_one hγ j
    have hlt := Dynamics.convDen_lt_succ_of_one_le hγ (by omega : 1 ≤ 1 + j)
    rw [show 1 + (j + 1) = (1 + j) + 1 by omega]; omega

private lemma tail_scale_ne_of_add_sub_ne_int {c : ℕ} {lam α β : ℝ} (hlam : 1 < lam)
    (hsq : lam ^ 2 = (c : ℝ) * lam + 1) {N₁ M₁ : ℕ} (hN₁ : 2 ≤ N₁) (hM₁ : 2 ≤ M₁)
    (hiterα₁ : Dynamics.cfIter α N₁ = lam) (hiterβ₁ : Dynamics.cfIter β M₁ = lam)
    (hne : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z) :
    (Dynamics.convDen α (N₁ - 1) : ℝ) * lam + (Dynamics.convDen α (N₁ - 2) : ℝ) ≠
      (Dynamics.convDen β (M₁ - 1) : ℝ) * lam + (Dynamics.convDen β (M₁ - 2) : ℝ) := by
  intro hu_eq
  have hlam_irr : Irrational lam := irrational_of_const_tail hlam hsq
  have hα : Irrational α := Dynamics.irrational_cfIter_iff.mp (hiterα₁ ▸ hlam_irr)
  have hβ : Irrational β := Dynamics.irrational_cfIter_iff.mp (hiterβ₁ ▸ hlam_irr)
  have hlin : (((Dynamics.convDen α (N₁ - 1) : ℤ) - (Dynamics.convDen β (M₁ - 1) : ℤ) : ℤ) : ℝ) *
        lam + (((Dynamics.convDen α (N₁ - 2) : ℤ) - (Dynamics.convDen β (M₁ - 2) : ℤ) : ℤ) : ℝ) =
      0 := by push_cast; linarith [hu_eq]
  have hq1_eq : Dynamics.convDen α (N₁ - 1) = Dynamics.convDen β (M₁ - 1) := by
    by_contra hne1
    have hneR : (((Dynamics.convDen α (N₁ - 1) : ℤ) -
        (Dynamics.convDen β (M₁ - 1) : ℤ) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hlam_eq : lam = -(((Dynamics.convDen α (N₁ - 2) : ℤ) -
        (Dynamics.convDen β (M₁ - 2) : ℤ) : ℤ) : ℝ) /
          (((Dynamics.convDen α (N₁ - 1) : ℤ) - (Dynamics.convDen β (M₁ - 1) : ℤ) : ℤ) : ℝ) := by
      rw [eq_div_iff hneR]; linarith [hlin]
    have hlam_rat : lam = (((-((Dynamics.convDen α (N₁ - 2) : ℤ) -
        (Dynamics.convDen β (M₁ - 2) : ℤ)) /
          ((Dynamics.convDen α (N₁ - 1) : ℤ) - (Dynamics.convDen β (M₁ - 1) : ℤ)) : ℚ) : ℝ)) := by
      push_cast; simp only [Int.cast_sub, Int.cast_natCast] at hlam_eq; exact hlam_eq
    exact hlam_irr.ne_rat _ hlam_rat
  have hq2_eq : Dynamics.convDen α (N₁ - 2) = Dynamics.convDen β (M₁ - 2) := by
    rw [hq1_eq] at hlin
    simp only [sub_self, Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at hlin; omega
  have hall : ∀ k : ℕ, Dynamics.convDen α (N₁ - 2 + k) = Dynamics.convDen β (M₁ - 2 + k) := by
    intro k; induction k using Nat.strong_induction_on with | ind k ih =>
      rcases k with _ | _ | k
      · simpa using hq2_eq
      · rw [show N₁ - 2 + 1 = N₁ - 1 by omega, show M₁ - 2 + 1 = M₁ - 1 by omega]; exact hq1_eq
      · rw [show N₁ - 2 + (k + 2) = (N₁ - 2 + k) + 2 by omega,
          show M₁ - 2 + (k + 2) = (M₁ - 2 + k) + 2 by omega, Dynamics.convDen_add_two,
          Dynamics.convDen_add_two, show (N₁ - 2 + k) + 2 = N₁ + k by omega,
          show (M₁ - 2 + k) + 2 = M₁ + k by omega, (cfIter_tail_add hlam hsq hiterα₁ k).2.2,
          (cfIter_tail_add hlam hsq hiterβ₁ k).2.2,
          show (N₁ - 2 + k) + 1 = N₁ - 2 + (k + 1) by omega,
          show (M₁ - 2 + k) + 1 = M₁ - 2 + (k + 1) by omega, ih (k + 1) (by omega), ih k (by omega)]
  obtain ⟨z, hz | hz⟩ := exists_int_add_or_sub_eq_of_convDen_tail_eq hα hβ hall
  · exact (hne z).1 hz
  · exact (hne z).2 hz

/-- Asymptotic upper and infinite-natural lower difference bounds for two parameters sharing a
constant continued-fraction tail with dominant Binet scale ratio `ρ ∈ (1, lam)`. -/
lemma interlacing_ratio_bounds {c : ℕ} {lam α β ρ : ℝ} (hlam : 1 < lam)
    (hsq : lam ^ 2 = (c : ℝ) * lam + 1) {N₁ M₁ : ℕ} (hN₁ : 2 ≤ N₁) (hM₁ : 2 ≤ M₁)
    (hiterα₁ : Dynamics.cfIter α N₁ = lam) (hiterβ₁ : Dynamics.cfIter β M₁ = lam)
    (hρ_gt1 : 1 < ρ) (hρ_lt : ρ < lam)
    (hu₁_ρ : (Dynamics.convDen α (N₁ - 1) : ℝ) * lam + (Dynamics.convDen α (N₁ - 2) : ℝ) =
      ρ * ((Dynamics.convDen β (M₁ - 1) : ℝ) * lam + (Dynamics.convDen β (M₁ - 2) : ℝ))) :
    let C := max ρ (lam / ρ) - 1
    (∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
      |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| ≤
        C * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t)) ∧
    {t : ℕ | 1 ≤ t ∧
      C * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) ≤
        |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t|}.Infinite := by
  have hpos : 0 < lam := zero_lt_one.trans hlam; have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1
  have hlam_irr : Irrational lam := irrational_of_const_tail hlam hsq
  have hα : Irrational α := Dynamics.irrational_cfIter_iff.mp (hiterα₁ ▸ hlam_irr)
  have hβ : Irrational β := Dynamics.irrational_cfIter_iff.mp (hiterβ₁ ▸ hlam_irr)
  set u₁ := (Dynamics.convDen α (N₁ - 1) : ℝ) * lam + (Dynamics.convDen α (N₁ - 2) : ℝ)
  set u₂ := (Dynamics.convDen β (M₁ - 1) : ℝ) * lam + (Dynamics.convDen β (M₁ - 2) : ℝ)
  have hu12 : u₁ = ρ * u₂ := hu₁_ρ; have hu₂_pos : 0 < u₂ := by
    have := Dynamics.one_le_convDen hβ (M₁ - 1); have := Dynamics.one_le_convDen hβ (M₁ - 2)
    positivity
  have hu₁_pos : 0 < u₁ := by rw [hu12]; positivity
  set C := max ρ (lam / ρ) - 1; set Δ := lam + lam⁻¹; have hΔ_pos : 0 < Δ := by positivity
  set Q : ℕ → ℕ := fun k ↦ Dynamics.convDen α (N₁ - 1 + k)
  set X : ℕ → ℕ := fun k ↦ Dynamics.convDen β (M₁ - 1 + k)
  have htQ := tendsto_convDen_tail_div_pow hlam hsq hN₁ hiterα₁
  have htX := tendsto_convDen_tail_div_pow hlam hsq hM₁ hiterβ₁
  have htX1 : Tendsto (fun k : ℕ ↦ (X (k + 1) : ℝ) / lam ^ k) atTop (nhds ((u₂ * lam) / Δ)) := by
    have hshift : Tendsto (fun k : ℕ ↦ ((X (k + 1) : ℝ) / lam ^ (k + 1)) * lam) atTop
        (nhds ((u₂ / Δ) * lam)) := (htX.comp (tendsto_add_atTop_nat 1)).mul_const lam
    have hfn : (fun k : ℕ ↦ ((X (k + 1) : ℝ) / lam ^ (k + 1)) * lam) =
        fun k : ℕ ↦ (X (k + 1) : ℝ) / lam ^ k := by ext k; rw [pow_succ]; field_simp
    rwa [← hfn, show u₂ * lam / Δ = (u₂ / Δ) * lam by ring]
  have hu21 : u₂ < u₁ := by nlinarith
  have hu1l : u₁ < u₂ * lam := by nlinarith
  have hev : ∀ᶠ k : ℕ in atTop, X k < Q k ∧ Q k < X (k + 1) := by
    filter_upwards [
      htX.eventually (gt_mem_nhds ((div_lt_div_iff₀ hΔ_pos (by positivity)).mpr
        (by nlinarith : u₂ * (2 * Δ) < (u₂ + u₁) * Δ))),
      htQ.eventually (lt_mem_nhds ((div_lt_div_iff₀ (by positivity) hΔ_pos).mpr
        (by nlinarith : (u₂ + u₁) * Δ < u₁ * (2 * Δ)))),
      htQ.eventually (gt_mem_nhds ((div_lt_div_iff₀ hΔ_pos (by positivity)).mpr
        (by nlinarith : u₁ * (2 * Δ) < (u₁ + u₂ * lam) * Δ))),
      htX1.eventually (lt_mem_nhds ((div_lt_div_iff₀ (by positivity) hΔ_pos).mpr
        (by nlinarith : (u₁ + u₂ * lam) * Δ < (u₂ * lam) * (2 * Δ))))]
      with k hk1 hk2 hk3 hk4
    have hpow : 0 < lam ^ k := pow_pos hpos k
    exact ⟨mod_cast (div_lt_div_iff_of_pos_right hpow).mp (hk1.trans hk2),
      mod_cast (div_lt_div_iff_of_pos_right hpow).mp (hk3.trans hk4)⟩
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
  have hcase1 : ∀ k : ℕ, K₀ + 1 ≤ k → ∀ t : ℝ, (X k : ℝ) ≤ t → t < (Q k : ℝ) →
      |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| =
        (lam / ρ - 1) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) := by
    intro k hk t ht_lo ht_hi
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hprev_lt : (Q m : ℝ) < (X (m + 1) : ℝ) := mod_cast (hK₀ m (by omega)).2
    have hnext_lt : (Q (m + 1) : ℝ) < (X (m + 2) : ℝ) := mod_cast (hK₀ (m + 1) (by omega)).2
    have hψα : α.irrationalityMeasureFun t = (u₁ * lam ^ m)⁻¹ :=
      irrationalityMeasureFun_eq_inv_tail_scale hlam hsq hN₁ hiterα₁ m
        (hprev_lt.le.trans ht_lo)
        (by simpa [Q, show N₁ - 1 + m + 1 = N₁ - 1 + (m + 1) by omega] using ht_hi)
    have hψβ : β.irrationalityMeasureFun t = (u₂ * lam ^ (m + 1))⁻¹ :=
      irrationalityMeasureFun_eq_inv_tail_scale hlam hsq hM₁ hiterβ₁ (m + 1) ht_lo
        (ht_hi.trans hnext_lt)
    have hposβ : 0 < β.irrationalityMeasureFun t := by rw [hψβ]; positivity
    have hrel : α.irrationalityMeasureFun t = (lam / ρ) * β.irrationalityMeasureFun t := by
      rw [hψα, hψβ, hu12, pow_succ]; field_simp
    rw [min_eq_right (by rw [hrel]; nlinarith [(one_lt_div hρ_pos).mpr hρ_lt]), hrel,
      show (lam / ρ) * β.irrationalityMeasureFun t - β.irrationalityMeasureFun t =
        (lam / ρ - 1) * β.irrationalityMeasureFun t by ring,
      abs_of_nonneg (mul_nonneg (by linarith [(one_lt_div hρ_pos).mpr hρ_lt]) hposβ.le)]
  have hcase2 : ∀ k : ℕ, K₀ ≤ k → ∀ t : ℝ, (Q k : ℝ) ≤ t → t < (X (k + 1) : ℝ) →
      |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| =
        (ρ - 1) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) := by
    intro k hk t ht_lo ht_hi
    have hprev_lt : (X k : ℝ) < (Q k : ℝ) := mod_cast (hK₀ k hk).1
    have hnext_lt : (X (k + 1) : ℝ) < (Q (k + 1) : ℝ) := mod_cast (hK₀ (k + 1) (by omega)).1
    have hψα : α.irrationalityMeasureFun t = (u₁ * lam ^ k)⁻¹ :=
      irrationalityMeasureFun_eq_inv_tail_scale hlam hsq hN₁ hiterα₁ k ht_lo (ht_hi.trans hnext_lt)
    have hψβ : β.irrationalityMeasureFun t = (u₂ * lam ^ k)⁻¹ :=
      irrationalityMeasureFun_eq_inv_tail_scale hlam hsq hM₁ hiterβ₁ k
        (hprev_lt.le.trans ht_lo) ht_hi
    have hposα : 0 < α.irrationalityMeasureFun t := by rw [hψα]; positivity
    have hrel : β.irrationalityMeasureFun t = ρ * α.irrationalityMeasureFun t := by
      rw [hψα, hψβ, hu12]; field_simp
    rw [min_eq_left (by rw [hrel]; nlinarith), hrel,
      show α.irrationalityMeasureFun t - ρ * α.irrationalityMeasureFun t =
        -((ρ - 1) * α.irrationalityMeasureFun t) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg (by linarith) hposα.le)]
  refine ⟨⟨(X (K₀ + 1) : ℝ), mod_cast Dynamics.one_le_convDen hβ _, fun t ht ↦ ?_⟩,
    Set.infinite_of_forall_exists_gt fun B ↦ ?_⟩
  · have ht1 : 1 ≤ t := (show (1 : ℝ) ≤ X (K₀ + 1) from
      mod_cast Dynamics.one_le_convDen hβ _).trans ht
    set s := Dynamics.lastConvDenIdx β t
    have hs_ge : M₁ - 1 + (K₀ + 1) ≤ s := Dynamics.le_lastConvDenIdx_of_convDen_le hβ ht
    set k := s - (M₁ - 1); have ht_lo : (X k : ℝ) ≤ t := by
      simpa [X, show M₁ - 1 + k = s by omega] using Dynamics.convDen_lastConvDenIdx_le hβ ht1
    have ht_hi : t < (X (k + 1) : ℝ) := by
      simpa [X, show M₁ - 1 + (k + 1) = s + 1 by omega] using
        Dynamics.lt_convDen_lastConvDenIdx_succ hβ t
    have hmin_nn : 0 ≤ min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) :=
      le_min (irrationalityMeasureFun_nonneg α t) (irrationalityMeasureFun_nonneg β t)
    rcases lt_or_ge t (Q k : ℝ) with hltQ | hgeQ
    · rw [hcase1 k (by omega) t ht_lo hltQ]; exact mul_le_mul_of_nonneg_right (by simp [C]) hmin_nn
    · rw [hcase2 k (by omega) t hgeQ ht_hi]; exact mul_le_mul_of_nonneg_right (by simp [C]) hmin_nn
  · set k := max (K₀ + 1) (B + 1)
    have hXk_gt : B < X k := by
      have h1 := lt_convDen_add_one hβ (M₁ - 2 + k)
      rw [show 1 + (M₁ - 2 + k) = M₁ - 1 + k by omega] at h1; dsimp only [X]; omega
    rcases le_or_gt ρ (lam / ρ) with hle | hgt
    · refine ⟨X k, ⟨Dynamics.one_le_convDen hβ _, ?_⟩, hXk_gt⟩
      rw [show C = lam / ρ - 1 by simp [C, max_eq_right hle],
        (hcase1 k (le_max_left _ _) (X k) le_rfl (mod_cast (hK₀ k (by omega)).1)).symm]
    · have hQX : X k < Q k := (hK₀ k (by omega)).1
      refine ⟨Q k, ⟨Dynamics.one_le_convDen hα _, ?_⟩, hXk_gt.trans hQX⟩
      rw [show C = ρ - 1 by simp [C, max_eq_left hgt.le],
        (hcase2 k (by omega) (Q k) le_rfl (mod_cast (hK₀ k (by omega)).2)).symm]

/-- Exact asymptotic difference ratio along a shared constant continued-fraction tail: if `lam > 1`
satisfies `lam ^ 2 = c * lam + 1`, `Dynamics.cfIter α N = lam` (`2 ≤ N`),
`Dynamics.cfIter β M = lam` (`2 ≤ M`), and `∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z`, then there exists a
unique `r : ℤ` normalizing the dominant Binet scale ratio `ρ := (u_α / u_β) * lam ^ r` into
`[1, lam)`; moreover `1 < ρ`, and `C := max ρ (lam / ρ) - 1` satisfies both the eventual exact
upper bound for all `t ≥ T₀` and the exact lower bound on infinitely many `t : ℕ`. -/
theorem exists_tail_ratio_bounds_of_cfIter_eq {c : ℕ} {lam α β : ℝ} (hlam : 1 < lam)
    (hsq : lam ^ 2 = (c : ℝ) * lam + 1) {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hiterα : Dynamics.cfIter α N = lam) (hiterβ : Dynamics.cfIter β M = lam)
    (hne : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z) :
    let uα := (Dynamics.convDen α (N - 1) : ℝ) * lam + (Dynamics.convDen α (N - 2) : ℝ)
    let uβ := (Dynamics.convDen β (M - 1) : ℝ) * lam + (Dynamics.convDen β (M - 2) : ℝ)
    ∃! r : ℤ, 1 ≤ (uα / uβ) * lam ^ r ∧ (uα / uβ) * lam ^ r < lam ∧
      (let ρ := (uα / uβ) * lam ^ r
       let C := max ρ (lam / ρ) - 1
       1 < ρ ∧
         (∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
           |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| ≤
             C * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t)) ∧
         {t : ℕ | 1 ≤ t ∧
           C * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) ≤
             |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t|}.Infinite) := by
  have hpos : 0 < lam := zero_lt_one.trans hlam
  have hlam_irr : Irrational lam := irrational_of_const_tail hlam hsq
  have hα : Irrational α := Dynamics.irrational_cfIter_iff.mp (hiterα ▸ hlam_irr)
  have hβ : Irrational β := Dynamics.irrational_cfIter_iff.mp (hiterβ ▸ hlam_irr)
  set uα := (Dynamics.convDen α (N - 1) : ℝ) * lam + (Dynamics.convDen α (N - 2) : ℝ)
  set uβ := (Dynamics.convDen β (M - 1) : ℝ) * lam + (Dynamics.convDen β (M - 2) : ℝ)
  have huα : 0 < uα := by
    have := Dynamics.one_le_convDen hα (N - 1); have := Dynamics.one_le_convDen hα (N - 2)
    positivity
  have huβ : 0 < uβ := by
    have := Dynamics.one_le_convDen hβ (M - 1); have := Dynamics.one_le_convDen hβ (M - 2)
    positivity
  obtain ⟨r, ⟨hr_lo, hr_hi⟩, hr_uniq⟩ := existsUnique_zpow_mem_Ico hlam (div_pos huα huβ)
  refine ⟨r, ⟨hr_lo, hr_hi, ?_⟩, fun r' ⟨hr'_lo, hr'_hi, _⟩ ↦ hr_uniq r' ⟨hr'_lo, hr'_hi⟩⟩
  set ρ := (uα / uβ) * lam ^ r; set d₁ : ℕ := r.toNat
  set d₂ : ℕ := (-r).toNat; have hdr : (d₁ : ℤ) - (d₂ : ℤ) = r := by omega
  set N₁ : ℕ := N + d₁; set M₁ : ℕ := M + d₂
  have hiterα₁ : Dynamics.cfIter α N₁ = lam := (cfIter_tail_add hlam hsq hiterα d₁).1
  have hiterβ₁ : Dynamics.cfIter β M₁ = lam := (cfIter_tail_add hlam hsq hiterβ d₂).1
  have hu₁_eq := tail_scale_shift_convDen hlam hsq hN hiterα d₁
  have hu₂_eq := tail_scale_shift_convDen hlam hsq hM hiterβ d₂
  rw [show N + d₁ - 1 = N₁ - 1 by omega, show N + d₁ - 2 = N₁ - 2 by omega] at hu₁_eq
  rw [show M + d₂ - 1 = M₁ - 1 by omega, show M + d₂ - 2 = M₁ - 2 by omega] at hu₂_eq
  have hu₁_ρ : (Dynamics.convDen α (N₁ - 1) : ℝ) * lam + (Dynamics.convDen α (N₁ - 2) : ℝ) =
      ρ * ((Dynamics.convDen β (M₁ - 1) : ℝ) * lam + (Dynamics.convDen β (M₁ - 2) : ℝ)) := by
    have hz : lam ^ r = lam ^ d₁ / lam ^ d₂ := by
      rw [← hdr, zpow_sub₀ hpos.ne', zpow_natCast, zpow_natCast]
    have hpow2 : lam ^ d₂ ≠ 0 := pow_ne_zero d₂ hpos.ne'
    calc (Dynamics.convDen α (N₁ - 1) : ℝ) * lam + (Dynamics.convDen α (N₁ - 2) : ℝ)
        = uα * lam ^ d₁ := hu₁_eq
      _ = ((uα / uβ) * (lam ^ d₁ / lam ^ d₂)) * (uβ * lam ^ d₂) := by field_simp [huβ.ne', hpow2]
      _ = ρ * ((Dynamics.convDen β (M₁ - 1) : ℝ) * lam + (Dynamics.convDen β (M₁ - 2) : ℝ)) := by
          rw [← hz, ← hu₂_eq]
  have hρ_gt1 : 1 < ρ := hr_lo.lt_of_ne' fun hρ1 ↦
    tail_scale_ne_of_add_sub_ne_int hlam hsq (by omega) (by omega) hiterα₁ hiterβ₁ hne
      (by rw [hu₁_ρ, hρ1, one_mul])
  exact ⟨hρ_gt1,
    interlacing_ratio_bounds hlam hsq (by omega) (by omega) hiterα₁ hiterβ₁ hρ_gt1 hr_hi hu₁_ρ⟩

end Papers.arxiv_2305_10264
