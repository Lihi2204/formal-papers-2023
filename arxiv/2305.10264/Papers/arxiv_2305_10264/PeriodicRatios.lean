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

public import Papers.arxiv_2305_10264.PeriodicAsymptotics

import TauCeti.NumberTheory.DiophantineApproximation.Kronecker

/-!
# Quadratic-Field Obstructions, Target-Ratio Realizations, Countability, and Cross-Pair Bounds

This module establishes the quadratic-field obstructions, Kronecker target-ratio realizations,
countability of continued-fraction equivalence classes, and cross-pair `τ` versus `√2` lower
bounds from Sections 4 and 5 of Viktoria Rudykh and Nikita Shulga, *Difference of irrationality
measure functions* (`arXiv:2305.10264`).

## Main declarations

- `Papers.«arxiv-2305.10264».rat_add_mul_sqrt_five_ne_sqrt_goldenRatio`,
  `Papers.«arxiv-2305.10264».rat_add_mul_sqrt_two_ne_sqrt_sqrt_two_add_one`,
  `Papers.«arxiv-2305.10264».exists_asymptotic_ratio_of_isCFEquiv_goldenRatio`,
  `Papers.«arxiv-2305.10264».exists_asymptotic_ratio_of_isCFEquiv_sqrt_two`: `ℚ(√5)` and
  `ℚ(√2)` membership and strict open-interval bounds `(√τ - 1, τ - 1)` and `(√(√2 + 1) - 1, √2)`
  ruling out attainment of the left endpoints `C_1` and `C_2` within the respective equivalence
  classes.
- `Papers.«arxiv-2305.10264».exists_int_abs_add_div_sub_lt`,
  `Papers.«arxiv-2305.10264».exists_isCFEquiv_sqrt_two_approx_ratio`,
  `Papers.«arxiv-2305.10264».exists_isCFEquiv_sqrt_two_approx_const`,
  `Papers.«arxiv-2305.10264».exists_isCFEquiv_goldenRatio_approx_ratio`,
  `Papers.«arxiv-2305.10264».exists_isCFEquiv_goldenRatio_approx_const`,
  `Papers.«arxiv-2305.10264».sqrt_sqrt_two_add_one_sub_one_lt_goldenRatio_sub_one`:
  arbitrary-precision realization of every target ratio `μ ∈ (1, λ)` and every constant in
  `[√λ - 1, λ - 1)` within the `√2` and `Real.goldenRatio` equivalence classes, plus overlap
  comparison `√(√2 + 1) - 1 < τ - 1`.
- `Papers.«arxiv-2305.10264».countable_setOf_isCFEquiv`,
  `Papers.«arxiv-2305.10264».countable_prod_isCFEquiv`,
  `Papers.«arxiv-2305.10264».not_countable_Ico_sqrt_two_consts`,
  `Papers.«arxiv-2305.10264».not_countable_Ico_goldenRatio_consts`: countability of equivalence
  classes versus uncountability of the half-open target intervals.
- `Papers.«arxiv-2305.10264».infinite_convDen_between_of_isCFEquiv_goldenRatio_sqrt_two`:
  cross-pair `τ` versus `√2` `QQ`-subword infinitude and lower bound (Section 4).

## Source correspondence

In `main.tex` (`arXiv:2305.10264`):
- `\label{sec4}`, `\eqref{keps}`: `exists_int_abs_add_div_sub_lt`,
  `exists_isCFEquiv_sqrt_two_approx_ratio`, `exists_isCFEquiv_sqrt_two_approx_const`.
- `\label{sec5}`, `\label{remark1}`, `\label{remark2}`:
  `exists_asymptotic_ratio_of_isCFEquiv_sqrt_two`,
  `exists_asymptotic_ratio_of_isCFEquiv_goldenRatio`,
  `rat_add_mul_sqrt_two_ne_sqrt_sqrt_two_add_one`,
  `rat_add_mul_sqrt_five_ne_sqrt_goldenRatio`,
  `exists_isCFEquiv_goldenRatio_approx_ratio`,
  `exists_isCFEquiv_goldenRatio_approx_const`,
  `countable_setOf_isCFEquiv`, `countable_prod_isCFEquiv`,
  `not_countable_Ico_sqrt_two_consts`, `not_countable_Ico_goldenRatio_consts`,
  `sqrt_sqrt_two_add_one_sub_one_lt_goldenRatio_sub_one`.
- `\label{remark3}`: `infinite_convDen_between_of_isCFEquiv_goldenRatio_sqrt_two`,
  `infinite_irrationalityMeasureFun_diff_of_isCFEquiv_goldenRatio_sqrt_two`.

## Formalization notes

Statement discrepancies in Theorem 4 (`\label{optimality}`) and Remarks 12 and 13
(`\label{remark1}`, `\label{remark2}`) of `arXiv:2305.10264` — where the set of asymptotic
difference constants realized by pairs within the countable continued-fraction equivalence class
of `√2` or `Real.goldenRatio` is countable and lies strictly inside
`(√(√2 + 1) - 1, √2) ∩ ℚ(√2)` or `(√τ - 1, τ - 1) ∩ ℚ(√5)` rather than equaling the
uncountable half-open interval `[√(√2 + 1) - 1, √2)` or `[√τ - 1, τ - 1)`, while forming a dense
subset thereof — are proved here and assembled in `OptimalityAndRemarks.lean` and `README.md`.
-/

public section

namespace Papers.arxiv_2305_10264

open Real Dynamics PaperLib.Dynamics Filter

private lemma const_tail_bounds' {c : ℕ} {lam : ℝ} (hlam : 1 < lam)
    (hsq : lam ^ 2 = (c : ℝ) * lam + 1) :
    lam - (c : ℝ) = lam⁻¹ ∧ 0 < lam⁻¹ ∧ lam⁻¹ < 1 ∧ (c : ℝ) < lam ∧ lam < (c : ℝ) + 1 := by
  have hpos : 0 < lam := zero_lt_one.trans hlam
  have hinv_eq : lam - (c : ℝ) = lam⁻¹ := eq_inv_of_mul_eq_one_left (by linear_combination hsq)
  exact ⟨hinv_eq, inv_pos.mpr hpos, inv_lt_one_of_one_lt₀ hlam, by linarith [inv_pos.mpr hpos],
    by linarith [inv_lt_one_of_one_lt₀ hlam]⟩

private lemma irrational_of_const_tail' {c : ℕ} {lam : ℝ} (hlam : 1 < lam)
    (hsq : lam ^ 2 = (c : ℝ) * lam + 1) : Irrational lam := by
  obtain ⟨_, _, _, hgt, hlt⟩ := const_tail_bounds' hlam hsq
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

private lemma cfIter_eq_self_of_const_tail' {c : ℕ} {lam : ℝ} (hlam : 1 < lam)
    (hsq : lam ^ 2 = (c : ℝ) * lam + 1) : (∀ n : ℕ, Dynamics.cfIter lam n = lam) ∧
      (∀ n : ℕ, Dynamics.cfPartQuot lam n = (c : ℤ)) ∧
      (∀ n : ℕ, Dynamics.cfPartQuotNat lam n = c) := by
  obtain ⟨hinv_eq, _, _, hgt, hlt⟩ := const_tail_bounds' hlam hsq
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

private lemma tail_scale_shift_convDen' {c : ℕ} {lam α : ℝ} (hlam : 1 < lam)
    (hsq : lam ^ 2 = (c : ℝ) * lam + 1) {N : ℕ} (hN : 2 ≤ N)
    (hiter : Dynamics.cfIter α N = lam) (d : ℕ) :
    (Dynamics.convDen α (N + d - 1) : ℝ) * lam + (Dynamics.convDen α (N + d - 2) : ℝ) =
      ((Dynamics.convDen α (N - 1) : ℝ) * lam + (Dynamics.convDen α (N - 2) : ℝ)) * lam ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hidx : N + (d + 1) - 1 = (N + d - 2) + 2 := by omega
    have hidxN : (N + d - 2) + 2 = N + d := by omega
    have hpq : Dynamics.cfPartQuotNat α (N + d) = c := by
      rw [Dynamics.cfPartQuotNat_def, cfPartQuot_add, hiter,
        (cfIter_eq_self_of_const_tail' hlam hsq).2.1 d]; omega
    rw [hidx, Dynamics.convDen_add_two, hidxN, hpq,
      show (N + d - 2) + 1 = N + d - 1 by omega, show N + (d + 1) - 2 = N + d - 1 by omega]
    push_cast
    linear_combination -(Dynamics.convDen α (N + d - 1) : ℝ) * hsq + lam * ih

private lemma sqrt_two_add_one_sq' : (√2 + 1) ^ 2 = (2 : ℕ) * (√2 + 1) + 1 := by
  push_cast
  linear_combination sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)

private lemma one_lt_sqrt_two_add_one' : 1 < √2 + 1 := by
  have hpos : 0 < √2 := sqrt_pos.mpr two_pos; linarith

/-! ### 1. Quadratic-field obstructions and strict open-interval bounds -/

private lemma rat_add_mul_eq_zero_of_irrational {γ : ℝ} (hγ : Irrational γ) {a b : ℚ}
    (h : (a : ℝ) + (b : ℝ) * γ = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb; simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at h; exact ⟨h, rfl⟩
  · exfalso
    have hbR : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb
    have hγ_eq : γ = -(a : ℝ) / (b : ℝ) := by rw [eq_div_iff hbR]; linarith
    exact hγ.ne_rat (-a / b) (by push_cast; linarith [hγ_eq])

private lemma exists_rat_div_add_mul_sqrt {d : ℕ} (hd : Irrational √(d : ℝ)) (p₁ q₁ p₂ q₂ : ℚ)
    (hden : (p₂ : ℝ) + (q₂ : ℝ) * √(d : ℝ) ≠ 0) : ∃ p q : ℚ,
      ((p₁ : ℝ) + (q₁ : ℝ) * √(d : ℝ)) / ((p₂ : ℝ) + (q₂ : ℝ) * √(d : ℝ)) =
        (p : ℝ) + (q : ℝ) * √(d : ℝ) := by
  have hconj : (p₂ : ℝ) - (q₂ : ℝ) * √(d : ℝ) ≠ 0 := fun h0 ↦ hden <| by
    obtain ⟨rfl, hq0⟩ := rat_add_mul_eq_zero_of_irrational hd (a := p₂) (b := -q₂)
      (by push_cast; linarith)
    simp [neg_eq_zero.mp hq0]
  set N : ℚ := p₂ ^ 2 - (d : ℚ) * q₂ ^ 2
  have hsq : √(d : ℝ) ^ 2 = (d : ℝ) := sq_sqrt (Nat.cast_nonneg d)
  have hNR_eq : (N : ℝ) = ((p₂ : ℝ) + (q₂ : ℝ) * √(d : ℝ)) * ((p₂ : ℝ) - (q₂ : ℝ) * √(d : ℝ)) := by
    simp only [N, Rat.cast_sub, Rat.cast_pow, Rat.cast_mul, Rat.cast_natCast]
    linear_combination (q₂ : ℝ) ^ 2 * hsq
  have hNR : (N : ℝ) ≠ 0 := hNR_eq ▸ mul_ne_zero hden hconj
  refine ⟨(p₁ * p₂ - (d : ℚ) * q₁ * q₂) / N, (q₁ * p₂ - p₁ * q₂) / N, ?_⟩
  rw [div_eq_iff hden]; have h1 : ((((p₁ * p₂ - (d : ℚ) * q₁ * q₂) / N : ℚ) : ℝ) +
        (((q₁ * p₂ - p₁ * q₂) / N : ℚ) : ℝ) * √(d : ℝ)) *
      ((p₂ : ℝ) + (q₂ : ℝ) * √(d : ℝ)) =
      (((p₁ : ℝ) * p₂ ^ 2 - (p₁ : ℝ) * d * q₂ ^ 2) +
        ((q₁ : ℝ) * p₂ ^ 2 - (d : ℝ) * q₁ * q₂ ^ 2) * √(d : ℝ)) / (N : ℝ) := by
    push_cast; field_simp; linear_combination (q₂ : ℝ) * ((q₁ : ℝ) * p₂ - p₁ * q₂) * hsq
  have h2 : ((p₁ : ℝ) * p₂ ^ 2 - (p₁ : ℝ) * d * q₂ ^ 2) +
        ((q₁ : ℝ) * p₂ ^ 2 - (d : ℝ) * q₁ * q₂ ^ 2) * √(d : ℝ) =
      ((p₁ : ℝ) + (q₁ : ℝ) * √(d : ℝ)) * (N : ℝ) := by
    simp only [N, Rat.cast_sub, Rat.cast_pow, Rat.cast_mul, Rat.cast_natCast]; ring
  rw [h1, h2, mul_div_cancel_right₀ _ hNR]

private lemma irrational_sqrt_five_aux : Irrational √(5 : ℝ) := by
  simpa using Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5)

/-- No element `(p : ℝ) + (q : ℝ) * √5` of `ℚ(√5)` equals `√Real.goldenRatio`. -/
theorem rat_add_mul_sqrt_five_ne_sqrt_goldenRatio (p q : ℚ) :
    (p : ℝ) + (q : ℝ) * √5 ≠ √goldenRatio := by
  intro h
  have hsq5 : √(5 : ℝ) ^ 2 = 5 := sq_sqrt (by norm_num)
  have hsqφ : √goldenRatio ^ 2 = (1 + √5) / 2 := sq_sqrt goldenRatio_pos.le
  have h2 := congrArg (· ^ 2) h
  have hlin : ((p ^ 2 + 5 * q ^ 2 - 1 / 2 : ℚ) : ℝ) + ((2 * p * q - 1 / 2 : ℚ) : ℝ) * √5 = 0 := by
    push_cast; linear_combination h2 - (q : ℝ) ^ 2 * hsq5 + hsqφ
  obtain ⟨h1, h2q⟩ := rat_add_mul_eq_zero_of_irrational irrational_sqrt_five_aux hlin
  have hquad : (2 * p ^ 2 + 10 * q ^ 2) ^ 2 - 5 * (4 * p * q) ^ 2 = -4 := by
    have ha : 2 * p ^ 2 + 10 * q ^ 2 = 1 := by linarith
    have hb : 4 * p * q = 1 := by linarith
    rw [ha, hb]; norm_num
  have hnn : (0 : ℚ) ≤ 4 * (p ^ 2 - 5 * q ^ 2) ^ 2 := by positivity
  have hid : (2 * p ^ 2 + 10 * q ^ 2) ^ 2 - 5 * (4 * p * q) ^ 2 =
      4 * (p ^ 2 - 5 * q ^ 2) ^ 2 := by ring
  linarith

/-- No element `(p : ℝ) + (q : ℝ) * √5` of `ℚ(√5)` equals `√Real.goldenRatio - 1`. -/
theorem rat_add_mul_sqrt_five_ne_sqrt_goldenRatio_sub_one (p q : ℚ) :
    (p : ℝ) + (q : ℝ) * √5 ≠ √goldenRatio - 1 := fun h ↦
  rat_add_mul_sqrt_five_ne_sqrt_goldenRatio (p + 1) q (by push_cast; linarith)

/-- No element `(p : ℝ) + (q : ℝ) * √2` of `ℚ(√2)` equals `√(√2 + 1)`. -/
theorem rat_add_mul_sqrt_two_ne_sqrt_sqrt_two_add_one (p q : ℚ) :
    (p : ℝ) + (q : ℝ) * √2 ≠ √(√2 + 1) := by
  intro h
  have hsq2 : √(2 : ℝ) ^ 2 = 2 := sq_sqrt zero_le_two
  have hsqθ : √(√2 + 1) ^ 2 = √2 + 1 := sq_sqrt (by positivity); have h2 := congrArg (· ^ 2) h
  have hlin : ((p ^ 2 + 2 * q ^ 2 - 1 : ℚ) : ℝ) + ((2 * p * q - 1 : ℚ) : ℝ) * √2 = 0 := by
    push_cast; linear_combination h2 - (q : ℝ) ^ 2 * hsq2 + hsqθ
  obtain ⟨h1, h2q⟩ := rat_add_mul_eq_zero_of_irrational irrational_sqrt_two hlin
  have hquad : (p ^ 2 + 2 * q ^ 2) ^ 2 - 2 * (2 * p * q) ^ 2 = -1 := by
    have ha : p ^ 2 + 2 * q ^ 2 = 1 := by linarith
    have hb : 2 * p * q = 1 := by linarith
    rw [ha, hb]; norm_num
  have hnn : (0 : ℚ) ≤ (p ^ 2 - 2 * q ^ 2) ^ 2 := by positivity
  have hid : (p ^ 2 + 2 * q ^ 2) ^ 2 - 2 * (2 * p * q) ^ 2 = (p ^ 2 - 2 * q ^ 2) ^ 2 := by ring
  linarith

/-- No element `(p : ℝ) + (q : ℝ) * √2` of `ℚ(√2)` equals `√(√2 + 1) - 1`. -/
theorem rat_add_mul_sqrt_two_ne_sqrt_sqrt_two_add_one_sub_one (p q : ℚ) :
    (p : ℝ) + (q : ℝ) * √2 ≠ √(√2 + 1) - 1 := fun h ↦
  rat_add_mul_sqrt_two_ne_sqrt_sqrt_two_add_one (p + 1) q (by push_cast; linarith)

private lemma strict_bounds_max_ratio {lam ρ : ℝ} (hlam : 1 < lam) (hρ_gt1 : 1 < ρ)
    (hρ_lt : ρ < lam) (hne_sqrt : ρ ≠ √lam) :
    √lam - 1 < max ρ (lam / ρ) - 1 ∧ max ρ (lam / ρ) - 1 < lam - 1 := by
  have hpos : 0 < lam := zero_lt_one.trans hlam; have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1
  have hupper : max ρ (lam / ρ) < lam := max_lt hρ_lt (div_lt_self hpos hρ_gt1)
  have hlower : √lam < max ρ (lam / ρ) := by
    rcases hne_sqrt.lt_or_gt with hlt | hgt
    · have hsqrt_pos : 0 < √lam := sqrt_pos.mpr hpos
      have hdiv_eq : lam / √lam = √lam := by rw [div_eq_iff hsqrt_pos.ne', ← sq, sq_sqrt hpos.le]
      calc √lam = lam / √lam := hdiv_eq.symm
        _ < lam / ρ := div_lt_div_of_pos_left hpos hρ_pos hlt
        _ ≤ max ρ (lam / ρ) := le_max_right _ _
    · exact hgt.trans_le (le_max_left _ _)
  exact ⟨by linarith, by linarith⟩

private lemma exists_asymptotic_ratio_of_quad_tail {c d : ℕ} {lam α β : ℝ} {p₀ q₀ : ℚ}
    (hlam : 1 < lam) (hsq : lam ^ 2 = (c : ℝ) * lam + 1) (hd : Irrational √(d : ℝ))
    (hlam_eq : lam = (p₀ : ℝ) + (q₀ : ℝ) * √(d : ℝ))
    (hne_sqrt : ∀ p q : ℚ, (p : ℝ) + (q : ℝ) * √(d : ℝ) ≠ √lam)
    (hα : IsCFEquiv α lam) (hβ : IsCFEquiv β lam) (hne : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z) :
    ∃ ρ ∈ Set.Ioo 1 lam,
      let C := max ρ (lam / ρ) - 1
      (∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
        |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| ≤
          C * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t)) ∧
      (∀ ε > 0, ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
        |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| ≤
          (C + ε) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t)) ∧
      {t : ℕ | 1 ≤ t ∧ C * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) ≤
        |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t|}.Infinite ∧
      (∀ ε > 0, {t : ℕ | 1 ≤ t ∧
        (C - ε) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) ≤
          |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t|}.Infinite) ∧
      (∃ p q : ℚ, C = p + q * √(d : ℝ)) ∧ (√lam - 1 < C ∧ C < lam - 1) := by
  have hpos : 0 < lam := zero_lt_one.trans hlam
  have hI := (cfIter_eq_self_of_const_tail' hlam hsq).1
  obtain ⟨nα, _, _, _, heqα⟩ := isCFEquiv_iff.mp hα
  obtain ⟨nβ, _, _, _, heqβ⟩ := isCFEquiv_iff.mp hβ; rw [hI] at heqα heqβ
  set N := nα + 1; set M := nβ + 1
  have hiterα : Dynamics.cfIter α N = lam := by rw [cfIter_add α nα 1, heqα, hI]
  have hiterβ : Dynamics.cfIter β M = lam := by rw [cfIter_add β nβ 1, heqβ, hI]
  obtain ⟨r, ⟨_, hr_hi, hρ_gt1, hup, hlow⟩, _⟩ :=
    exists_tail_ratio_bounds_of_cfIter_eq hlam hsq (by omega) (by omega) hiterα hiterβ hne
  set uα := (Dynamics.convDen α (N - 1) : ℝ) * lam + (Dynamics.convDen α (N - 2) : ℝ)
  set uβ := (Dynamics.convDen β (M - 1) : ℝ) * lam + (Dynamics.convDen β (M - 2) : ℝ)
  set ρ := (uα / uβ) * lam ^ r; set C := max ρ (lam / ρ) - 1
  set d₁ : ℕ := r.toNat; set d₂ : ℕ := (-r).toNat; have hdr : (d₁ : ℤ) - (d₂ : ℤ) = r := by omega
  set N₁ := N + d₁; set M₁ := M + d₂
  have hu₁_eq := tail_scale_shift_convDen' hlam hsq (by omega) hiterα d₁
  have hu₂_eq := tail_scale_shift_convDen' hlam hsq (by omega) hiterβ d₂
  rw [show N + d₁ - 1 = N₁ - 1 by omega, show N + d₁ - 2 = N₁ - 2 by omega] at hu₁_eq
  rw [show M + d₂ - 1 = M₁ - 1 by omega, show M + d₂ - 2 = M₁ - 2 by omega] at hu₂_eq
  have hirrβ : Irrational β := hβ.irrational_iff.mpr (irrational_of_const_tail' hlam hsq)
  have hu₂_pos : 0 < (Dynamics.convDen β (M₁ - 1) : ℝ) * lam +
      (Dynamics.convDen β (M₁ - 2) : ℝ) := by
    have := Dynamics.one_le_convDen hirrβ (M₁ - 1); have := Dynamics.one_le_convDen hirrβ (M₁ - 2)
    positivity
  have hρ_quot : ρ = ((Dynamics.convDen α (N₁ - 1) : ℝ) * lam + (Dynamics.convDen α (N₁ - 2) : ℝ)) /
      ((Dynamics.convDen β (M₁ - 1) : ℝ) * lam + (Dynamics.convDen β (M₁ - 2) : ℝ)) := by
    have hz : lam ^ r = lam ^ d₁ / lam ^ d₂ := by
      rw [← hdr, zpow_sub₀ hpos.ne', zpow_natCast, zpow_natCast]
    have hpow2 : lam ^ d₂ ≠ 0 := pow_ne_zero d₂ hpos.ne'; have huβ_pos : 0 < uβ := by
      have := Dynamics.one_le_convDen hirrβ (M - 1); have := Dynamics.one_le_convDen hirrβ (M - 2)
      positivity
    have hnum : (Dynamics.convDen α (N₁ - 1) : ℝ) * lam + (Dynamics.convDen α (N₁ - 2) : ℝ) =
        ρ * ((Dynamics.convDen β (M₁ - 1) : ℝ) * lam + (Dynamics.convDen β (M₁ - 2) : ℝ)) := by
      calc (Dynamics.convDen α (N₁ - 1) : ℝ) * lam + (Dynamics.convDen α (N₁ - 2) : ℝ)
          = uα * lam ^ d₁ := hu₁_eq
        _ = ((uα / uβ) * (lam ^ d₁ / lam ^ d₂)) * (uβ * lam ^ d₂) := by
            field_simp [huβ_pos.ne', hpow2]
        _ = ρ * ((Dynamics.convDen β (M₁ - 1) : ℝ) * lam + (Dynamics.convDen β (M₁ - 2) : ℝ)) := by
            rw [← hz, ← hu₂_eq]
    exact eq_div_of_mul_eq hu₂_pos.ne' hnum.symm
  set A₁ : ℚ := (Dynamics.convDen α (N₁ - 1) : ℚ); set B₁ : ℚ := (Dynamics.convDen α (N₁ - 2) : ℚ)
  set A₂ : ℚ := (Dynamics.convDen β (M₁ - 1) : ℚ); set B₂ : ℚ := (Dynamics.convDen β (M₁ - 2) : ℚ)
  have hden_q : ((A₂ * p₀ + B₂ : ℚ) : ℝ) + ((A₂ * q₀ : ℚ) : ℝ) * √(d : ℝ) =
      (Dynamics.convDen β (M₁ - 1) : ℝ) * lam + (Dynamics.convDen β (M₁ - 2) : ℝ) := by
    simp only [A₂, B₂, hlam_eq]; push_cast; ring
  obtain ⟨pρ, qρ, hpqρ⟩ := exists_rat_div_add_mul_sqrt hd
    (A₁ * p₀ + B₁) (A₁ * q₀) (A₂ * p₀ + B₂) (A₂ * q₀) (by rw [hden_q]; exact hu₂_pos.ne')
  have hρ_rat : ρ = (pρ : ℝ) + (qρ : ℝ) * √(d : ℝ) := by
    rw [hρ_quot, ← hden_q, ← hpqρ]; congr 1; simp only [A₁, B₁, hlam_eq]; push_cast; ring
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1; obtain ⟨p', q', hpq'⟩ :=
    exists_rat_div_add_mul_sqrt hd p₀ q₀ pρ qρ (by rw [← hρ_rat]; exact hρ_pos.ne')
  have hdiv_rat : lam / ρ = (p' : ℝ) + (q' : ℝ) * √(d : ℝ) := by rw [hlam_eq, hρ_rat, hpq']
  have hC_rat : ∃ p q : ℚ, C = p + q * √(d : ℝ) := by
    rcases le_or_gt ρ (lam / ρ) with hle | hgt
    · exact ⟨p' - 1, q', by dsimp only [C]; rw [max_eq_right hle, hdiv_rat]; push_cast; ring⟩
    · exact ⟨pρ - 1, qρ, by dsimp only [C]; rw [max_eq_left hgt.le, hρ_rat]; push_cast; ring⟩
  refine ⟨ρ, ⟨hρ_gt1, hr_hi⟩, hup, ?_, hlow, ?_, hC_rat,
    strict_bounds_max_ratio hlam hρ_gt1 hr_hi (hρ_rat ▸ hne_sqrt pρ qρ)⟩
  · intro ε hε; obtain ⟨T₀, hT₀, hT⟩ := hup
    exact ⟨T₀, hT₀, fun t ht ↦ (hT t ht).trans (mul_le_mul_of_nonneg_right (by linarith)
      (le_min (irrationalityMeasureFun_nonneg α t) (irrationalityMeasureFun_nonneg β t)))⟩
  · intro ε hε; refine hlow.mono fun t ht ↦ ?_
    simp only [Set.mem_ofPred_eq] at ht ⊢
    have hmin := le_min (irrationalityMeasureFun_nonneg α t) (irrationalityMeasureFun_nonneg β t)
    exact ⟨ht.1, (mul_le_mul_of_nonneg_right (by linarith) hmin).trans ht.2⟩

/-- For any two real numbers `α` and `β` continued-fraction tail equivalent to `Real.goldenRatio`
with `∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z`, there exists a ratio `ρ ∈ Set.Ioo 1 Real.goldenRatio` such
that `C := max ρ (Real.goldenRatio / ρ) - 1` satisfies both the asymptotic upper and
infinite-natural lower bounds, belongs to `ℚ(√5)`, and lies strictly in
`(√Real.goldenRatio - 1, Real.goldenRatio - 1)`. -/
theorem exists_asymptotic_ratio_of_isCFEquiv_goldenRatio {α β : ℝ}
    (hα : IsCFEquiv α goldenRatio) (hβ : IsCFEquiv β goldenRatio)
    (hne : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z) : ∃ ρ ∈ Set.Ioo 1 goldenRatio,
      let C := max ρ (goldenRatio / ρ) - 1
      (∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
        |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| ≤
          C * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t)) ∧
      (∀ ε > 0, ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
        |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| ≤
          (C + ε) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t)) ∧
      {t : ℕ | 1 ≤ t ∧
        C * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) ≤
          |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t|}.Infinite ∧
      (∀ ε > 0, {t : ℕ | 1 ≤ t ∧
        (C - ε) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) ≤
          |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t|}.Infinite) ∧
      (∃ p q : ℚ, C = p + q * √5) ∧
      (√goldenRatio - 1 < C ∧ C < goldenRatio - 1) := by
  simpa using exists_asymptotic_ratio_of_quad_tail (c := 1) (d := 5) (p₀ := 1 / 2) (q₀ := 1 / 2)
    one_lt_goldenRatio (by push_cast; linear_combination goldenRatio_sq) irrational_sqrt_five_aux
    (by rw [show goldenRatio = (1 + √5) / 2 from rfl]; push_cast; ring)
    (by simpa using rat_add_mul_sqrt_five_ne_sqrt_goldenRatio) hα hβ hne

/-- For any two real numbers `θ` and `ω` continued-fraction tail equivalent to `√2` with
`∀ z : ℤ, θ + ω ≠ z ∧ θ - ω ≠ z`, there exists a ratio `ρ ∈ Set.Ioo 1 (√2 + 1)` such that
`C := max ρ ((√2 + 1) / ρ) - 1` satisfies both the asymptotic upper and infinite-natural lower
bounds, belongs to `ℚ(√2)`, and lies strictly in `(√(√2 + 1) - 1, √2)`. -/
theorem exists_asymptotic_ratio_of_isCFEquiv_sqrt_two {θ ω : ℝ}
    (hθ : IsCFEquiv θ (√2)) (hω : IsCFEquiv ω (√2)) (hne : ∀ z : ℤ, θ + ω ≠ z ∧ θ - ω ≠ z) :
    ∃ ρ ∈ Set.Ioo 1 (√2 + 1),
      let C := max ρ ((√2 + 1) / ρ) - 1
      (∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
        |θ.irrationalityMeasureFun t - ω.irrationalityMeasureFun t| ≤
          C * min (θ.irrationalityMeasureFun t) (ω.irrationalityMeasureFun t)) ∧
      (∀ ε > 0, ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
        |θ.irrationalityMeasureFun t - ω.irrationalityMeasureFun t| ≤
          (C + ε) * min (θ.irrationalityMeasureFun t) (ω.irrationalityMeasureFun t)) ∧
      {t : ℕ | 1 ≤ t ∧
        C * min (θ.irrationalityMeasureFun t) (ω.irrationalityMeasureFun t) ≤
          |θ.irrationalityMeasureFun t - ω.irrationalityMeasureFun t|}.Infinite ∧
      (∀ ε > 0, {t : ℕ | 1 ≤ t ∧
        (C - ε) * min (θ.irrationalityMeasureFun t) (ω.irrationalityMeasureFun t) ≤
          |θ.irrationalityMeasureFun t - ω.irrationalityMeasureFun t|}.Infinite) ∧
      (∃ p q : ℚ, C = p + q * √2) ∧
      (√(√2 + 1) - 1 < C ∧ C < √2) := by
  have hres := exists_asymptotic_ratio_of_quad_tail (c := 2) (d := 2) (p₀ := 1) (q₀ := 1)
    one_lt_sqrt_two_add_one' sqrt_two_add_one_sq' (by simpa using irrational_sqrt_two)
    (by push_cast; ring) (by simpa using rat_add_mul_sqrt_two_ne_sqrt_sqrt_two_add_one)
    (hθ.trans isCFEquiv_sqrt_two_add_one_sqrt_two.symm)
    (hω.trans isCFEquiv_sqrt_two_add_one_sqrt_two.symm) hne
  simpa [add_sub_cancel_right] using hres

/-! ### 2. Kronecker linear-form approximation and target-ratio realization -/

/-- One-dimensional inhomogeneous Kronecker linear-form approximation: for every irrational `θ : ℝ`,
every target `x : ℝ`, and every `ε > 0`, there exist integers `U, V : ℤ` satisfying
`|(V : ℝ) + (U : ℝ) / θ - x| < ε`. -/
theorem exists_int_abs_add_div_sub_lt {θ : ℝ} (hθ : Irrational θ) (x : ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∃ U V : ℤ, |(V : ℝ) + (U : ℝ) / θ - x| < ε := by
  have hlin : ∀ p : ℤ × (Unit → ℤ),
      (p.1 : ℝ) + ∑ i : Unit, (p.2 i : ℝ) * θ⁻¹ = 0 → p = 0 := by
    rintro ⟨a, b⟩ h
    simp only [Finset.univ_unique, Finset.sum_singleton] at h
    obtain ⟨ha0, hb0⟩ := rat_add_mul_eq_zero_of_irrational hθ.inv (a := a) (b := b ())
      (by simpa using h)
    ext
    · exact_mod_cast ha0
    · exact_mod_cast hb0
  obtain ⟨⟨v, u⟩, hu⟩ :=
    (TauCeti.kronecker_approximation hlin (fun _ : Unit ↦ x) (half_pos hε)).nonempty
  have hbound := hu ()
  refine ⟨u, -v (), ?_⟩
  have hrew : ((-v () : ℤ) : ℝ) + (u : ℝ) / θ - x = θ⁻¹ * (u : ℝ) - (v () : ℝ) - x := by
    push_cast; ring
  rw [hrew]; linarith

private lemma cfIter_two_inv_add_inv {c : ℕ} {lam : ℝ} (hlam : 1 < lam)
    (hsq : lam ^ 2 = (c : ℝ) * lam + 1) {M : ℕ} (hM : 1 ≤ M) : let ω := ((M : ℝ) + lam⁻¹)⁻¹
    Dynamics.cfIter ω 2 = lam ∧
      Dynamics.convDen ω 0 = 1 ∧
      Dynamics.convDen ω 1 = M ∧
      IsCFEquiv ω lam := by
  obtain ⟨_, _, _, _, _⟩ := const_tail_bounds' hlam hsq; set ω := ((M : ℝ) + lam⁻¹)⁻¹
  have hgt1 : 1 < (M : ℝ) + lam⁻¹ := by linarith [(mod_cast hM : (1 : ℝ) ≤ M)]
  have hiter1 : Dynamics.cfIter ω 1 = (M : ℝ) + lam⁻¹ := by
    rw [Dynamics.cfIter_succ, Dynamics.cfIter_zero,
      Int.fract_eq_self.mpr ⟨by positivity, inv_lt_one_of_one_lt₀ hgt1⟩, inv_inv]
  have hfloor : ⌊(M : ℝ) + lam⁻¹⌋ = (M : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hiter2 : Dynamics.cfIter ω 2 = lam := by
    rw [Dynamics.cfIter_succ, hiter1, show Int.fract ((M : ℝ) + lam⁻¹) = lam⁻¹ by
      rw [Int.fract, hfloor, Int.cast_natCast]; ring, inv_inv]
  have hpqN1 : Dynamics.cfPartQuotNat ω 1 = M := by
    rw [Dynamics.cfPartQuotNat_def, Dynamics.cfPartQuot_def, hiter1, hfloor]; omega
  exact ⟨hiter2, Dynamics.convDen_zero ω, by rw [Dynamics.convDen_one, hpqN1], isCFEquiv_iff.mpr
    ⟨2, 1, by omega, le_rfl, by rw [hiter2, (cfIter_eq_self_of_const_tail' hlam hsq).1 1]⟩⟩

private lemma exists_const_tail_approx_ratio {c : ℕ} {lam : ℝ} (hlam : 1 < lam)
    (hsq : lam ^ 2 = (c : ℝ) * lam + 1) {μ : ℝ} (hμ : μ ∈ Set.Ioo 1 lam) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ω C : ℝ,
      IsCFEquiv ω lam ∧
      (∀ z : ℤ, lam + ω ≠ z ∧ lam - ω ≠ z) ∧
      |C - (max μ (lam / μ) - 1)| < δ ∧
      (∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
        |lam.irrationalityMeasureFun t - ω.irrationalityMeasureFun t| ≤
          C * min (lam.irrationalityMeasureFun t) (ω.irrationalityMeasureFun t)) ∧
      {t : ℕ | 1 ≤ t ∧
        C * min (lam.irrationalityMeasureFun t) (ω.irrationalityMeasureFun t) ≤
          |lam.irrationalityMeasureFun t - ω.irrationalityMeasureFun t|}.Infinite := by
  obtain ⟨hμ_gt1, hμ_lt⟩ := hμ; obtain ⟨hinv_eq, _, _, _, _⟩ := const_tail_bounds' hlam hsq
  have hpos : 0 < lam := zero_lt_one.trans hlam; have hμ_pos : 0 < μ := zero_lt_one.trans hμ_gt1
  set η : ℝ := min (μ - 1) (min (lam - μ) (δ / lam))
  have hη_pos : 0 < η := lt_min (by linarith) (lt_min (by linarith) (div_pos hδ hpos))
  set B_M : ℝ := max 1 (max lam (1 - lam⁻¹)⁻¹)
  have htpow := tendsto_pow_atTop_atTop_of_one_lt hlam
  obtain ⟨k, _, hk_η, hk_BM⟩ := (eventually_ge_atTop 1 |>.and
    ((htpow.eventually_gt_atTop η⁻¹).and (htpow.eventually_gt_atTop ((B_M + 1) / μ)))).exists
  have hpow_pos : 0 < lam ^ k := pow_pos hpos k
  have h1_pow : 1 / lam ^ k < η := (div_lt_iff₀ hpow_pos).mpr
    (by have := (inv_lt_iff_one_lt_mul₀' hη_pos).mp hk_η; linarith)
  set M : ℕ := ⌊μ * lam ^ k⌋₊; have hBM_lt : B_M < (M : ℝ) := by
    have := (div_lt_iff₀ hμ_pos).mp hk_BM; linarith [Nat.sub_one_lt_floor (μ * lam ^ k)]
  have hM1 : 1 ≤ M := by exact_mod_cast ((le_max_left _ _).trans_lt hBM_lt).le
  set ω := ((M : ℝ) + lam⁻¹)⁻¹
  obtain ⟨hiterω, hqω0, hqω1, heq_cf⟩ := cfIter_two_inv_add_inv hlam hsq hM1
  have hne_int : ∀ z : ℤ, lam + ω ≠ z ∧ lam - ω ≠ z := by
    have hM_gt_lam : lam < (M : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hBM_lt
    have hM_gt_c : (1 - lam⁻¹)⁻¹ < (M : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hBM_lt
    have hω_pos : 0 < ω := by positivity
    have hω_lt_inv : ω < lam⁻¹ := inv_strictAnti₀ hpos (by linarith)
    have hω_lt_rem : ω < 1 - lam⁻¹ := by
      have hrem_pos : 0 < 1 - lam⁻¹ := by linarith
      rw [← inv_inv (1 - lam⁻¹)]; exact inv_strictAnti₀ (inv_pos.mpr hrem_pos) (by linarith)
    refine fun z ↦ ⟨fun hadd ↦ ?_, fun hsub ↦ ?_⟩
    · have h1 : (c : ℤ) < z := by exact_mod_cast (show (c : ℝ) < (z : ℝ) by linarith)
      have h2 : z < (c : ℤ) + 1 := by
        exact_mod_cast (show (z : ℝ) < (c : ℝ) + 1 by linarith [hinv_eq])
      omega
    · have h1 : (c : ℤ) < z := by exact_mod_cast (show (c : ℝ) < (z : ℝ) by linarith [hinv_eq])
      have h2 : z < (c : ℤ) + 1 := by exact_mod_cast (show (z : ℝ) < (c : ℝ) + 1 by linarith)
      omega
  set ρ := ((M : ℝ) * lam + 1) / lam ^ (k + 1); have hρ_diff : |ρ - μ| < 1 / lam ^ k := by
    have hfl_le : (M : ℝ) ≤ μ * lam ^ k := Nat.floor_le (by positivity)
    have hfl_gt : μ * lam ^ k - 1 < (M : ℝ) := Nat.sub_one_lt_floor (μ * lam ^ k)
    have hρ_eq : ρ - μ = ((M : ℝ) - μ * lam ^ k) / lam ^ k + 1 / lam ^ (k + 1) := by
      simp only [ρ, pow_succ]; field_simp; ring
    have h1 : -(1 / lam ^ k) < ((M : ℝ) - μ * lam ^ k) / lam ^ k := by
      rw [show -(1 / lam ^ k) = (-1 : ℝ) / lam ^ k by ring, div_lt_div_iff_of_pos_right hpow_pos]
      linarith
    have h2 : ((M : ℝ) - μ * lam ^ k) / lam ^ k ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hpow_pos.le
    have h3 : 1 / lam ^ (k + 1) < 1 / lam ^ k :=
      one_div_lt_one_div_of_lt hpow_pos (lt_mul_of_one_lt_right hpow_pos hlam)
    exact abs_lt.mpr ⟨by linarith [(show (0 : ℝ) < 1 / lam ^ (k + 1) by positivity)], by linarith⟩
  have hρ_gt1 : 1 < ρ := by
    linarith [abs_lt.mp (hρ_diff.trans (h1_pow.trans_le (min_le_left _ _)))]
  have hρ_lt : ρ < lam := by
    have hlt := hρ_diff.trans (h1_pow.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    linarith [abs_lt.mp hlt]
  set C := max ρ (lam / ρ) - 1; have hC_close : |C - (max μ (lam / μ) - 1)| < δ := by
    have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1; have hprod_gt1 : 1 < ρ * μ := by nlinarith
    have hdiv_diff : |lam / ρ - lam / μ| ≤ lam * |ρ - μ| := by
      have heq : lam / ρ - lam / μ = (lam * (μ - ρ)) / (ρ * μ) := by field_simp
      rw [heq, abs_div, abs_mul, abs_of_pos hpos, abs_sub_comm, abs_of_pos (mul_pos hρ_pos hμ_pos)]
      exact div_le_self (mul_nonneg hpos.le (abs_nonneg _)) hprod_gt1.le
    have hid_diff : |ρ - μ| ≤ lam * |ρ - μ| := le_mul_of_one_le_left (abs_nonneg _) hlam.le
    have hmax_diff : |max ρ (lam / ρ) - max μ (lam / μ)| ≤ lam * |ρ - μ| := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h1 : μ - ρ ≤ lam * |ρ - μ| := (le_abs_self (μ - ρ)).trans (abs_sub_comm μ ρ ▸ hid_diff)
        have h2 : lam / μ - lam / ρ ≤ lam * |ρ - μ| :=
          (le_abs_self _).trans (abs_sub_comm (lam / μ) (lam / ρ) ▸ hdiv_diff)
        rcases max_cases μ (lam / μ) with ⟨_, _⟩ | ⟨_, _⟩ <;>
          linarith [le_max_left ρ (lam / ρ), le_max_right ρ (lam / ρ)]
      · have h1 : ρ - μ ≤ lam * |ρ - μ| := (le_abs_self _).trans hid_diff
        have h2 : lam / ρ - lam / μ ≤ lam * |ρ - μ| := (le_abs_self _).trans hdiv_diff
        rcases max_cases ρ (lam / ρ) with ⟨_, _⟩ | ⟨_, _⟩ <;>
          linarith [le_max_left μ (lam / μ), le_max_right μ (lam / μ)]
    have hlt1 : |ρ - μ| < δ / lam :=
      hρ_diff.trans (h1_pow.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    simpa [C, sub_sub_sub_cancel_right] using hmax_diff.trans_lt ((lt_div_iff₀' hpos).mp hlt1)
  have hiter_lam : Dynamics.cfIter lam (k + 1) = lam :=
    (cfIter_eq_self_of_const_tail' hlam hsq).1 (k + 1)
  have hu_lam : (Dynamics.convDen lam ((k + 1) - 1) : ℝ) * lam +
      (Dynamics.convDen lam ((k + 1) - 2) : ℝ) = lam ^ (k + 1) := by
    have hrec := tail_scale_shift_convDen' hlam hsq (N := 2) le_rfl
      ((cfIter_eq_self_of_const_tail' hlam hsq).1 2) (k - 1)
    rw [show 2 + (k - 1) - 1 = k + 1 - 1 by omega, show 2 + (k - 1) - 2 = k + 1 - 2 by omega,
      show 2 - 1 = 1 by omega, show 2 - 2 = 0 by omega, Dynamics.convDen_zero, Dynamics.convDen_one,
      (cfIter_eq_self_of_const_tail' hlam hsq).2.2 1] at hrec
    rw [hrec, show k + 1 = 2 + (k - 1) by omega, pow_add]; push_cast
    linear_combination (lam ^ (k - 1)) * (-hsq)
  have hu_rel : (Dynamics.convDen ω (2 - 1) : ℝ) * lam + (Dynamics.convDen ω (2 - 2) : ℝ) =
      ρ * ((Dynamics.convDen lam ((k + 1) - 1) : ℝ) * lam +
        (Dynamics.convDen lam ((k + 1) - 2) : ℝ)) := by
    rw [show 2 - 1 = 1 by omega, show 2 - 2 = 0 by omega, hqω1, hqω0, hu_lam]
    simp only [ρ, Nat.cast_one]; exact (div_mul_cancel₀ _ (pow_ne_zero (k + 1) hpos.ne')).symm
  obtain ⟨hup, hlow⟩ := interlacing_ratio_bounds hlam hsq (N₁ := 2) (M₁ := k + 1)
    le_rfl (by omega) hiterω hiter_lam hρ_gt1 hρ_lt hu_rel
  refine ⟨ω, C, heq_cf, hne_int, hC_close, ?_, ?_⟩
  · obtain ⟨T₀, hT₀, hT⟩ := hup
    exact ⟨T₀, hT₀, fun t ht ↦ by rw [abs_sub_comm, min_comm]; exact hT t ht⟩
  · exact hlow.mono fun t ht ↦ by
      simp only [Set.mem_ofPred_eq] at ht ⊢; rw [abs_sub_comm, min_comm]; exact ht

private lemma exists_const_tail_approx_const {c : ℕ} {lam : ℝ} (hlam : 1 < lam)
    (hsq : lam ^ 2 = (c : ℝ) * lam + 1) {C' : ℝ} (hC' : C' ∈ Set.Ico (√lam - 1) (lam - 1))
    {δ : ℝ} (hδ : 0 < δ) : ∃ ω C : ℝ,
      IsCFEquiv ω lam ∧
      (∀ z : ℤ, lam + ω ≠ z ∧ lam - ω ≠ z) ∧
      |C - C'| < δ ∧
      (∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
        |lam.irrationalityMeasureFun t - ω.irrationalityMeasureFun t| ≤
          C * min (lam.irrationalityMeasureFun t) (ω.irrationalityMeasureFun t)) ∧
      {t : ℕ | 1 ≤ t ∧
        C * min (lam.irrationalityMeasureFun t) (ω.irrationalityMeasureFun t) ≤
          |lam.irrationalityMeasureFun t - ω.irrationalityMeasureFun t|}.Infinite := by
  obtain ⟨hlo, hhi⟩ := hC'; have h1lt : 1 < √lam := (sqrt_one ▸ sqrt_lt_sqrt zero_le_one hlam)
  set μ := C' + 1; have hμ_mem : μ ∈ Set.Ioo 1 lam := ⟨by linarith, by linarith⟩
  have hmax : max μ (lam / μ) - 1 = C' := by
    have hμ_ge : √lam ≤ μ := by linarith
    have hμ_pos : 0 < μ := by linarith
    have hsq_le : lam ≤ μ ^ 2 := by
      calc lam = √lam ^ 2 := (sq_sqrt (zero_lt_one.trans hlam).le).symm
        _ ≤ μ ^ 2 := pow_le_pow_left₀ (by positivity) hμ_ge 2
    rw [max_eq_left ((div_le_iff₀ hμ_pos).mpr (by nlinarith))]; simp [μ]
  simpa [hmax] using exists_const_tail_approx_ratio hlam hsq hμ_mem hδ

/-- Arbitrary-precision realization of every target ratio `μ ∈ Set.Ioo 1 (√2 + 1)` within the
continued-fraction equivalence class of `√2`: for every `δ > 0`, there exist `ω : ℝ` and `C : ℝ`
with `IsCFEquiv ω (√2)`, `(√2 + 1) ± ω ∉ ℤ`, `|C - (max μ ((√2 + 1) / μ) - 1)| < δ`, and exact
upper and infinite-natural lower asymptotic bounds for `(√2 + 1, ω)` with constant `C`. -/
theorem exists_isCFEquiv_sqrt_two_approx_ratio {μ : ℝ} (hμ : μ ∈ Set.Ioo 1 (√2 + 1)) {δ : ℝ}
    (hδ : 0 < δ) : ∃ ω C : ℝ,
      IsCFEquiv ω (√2) ∧
      (∀ z : ℤ, (√2 + 1) + ω ≠ z ∧ (√2 + 1) - ω ≠ z) ∧
      |C - (max μ ((√2 + 1) / μ) - 1)| < δ ∧
      (∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
        |(√2 + 1).irrationalityMeasureFun t - ω.irrationalityMeasureFun t| ≤
          C * min ((√2 + 1).irrationalityMeasureFun t) (ω.irrationalityMeasureFun t)) ∧
      {t : ℕ | 1 ≤ t ∧
        C * min ((√2 + 1).irrationalityMeasureFun t) (ω.irrationalityMeasureFun t) ≤
          |(√2 + 1).irrationalityMeasureFun t - ω.irrationalityMeasureFun t|}.Infinite := by
  obtain ⟨ω, C, heq, hne, hC, hup, hlow⟩ := exists_const_tail_approx_ratio (c := 2)
    one_lt_sqrt_two_add_one' sqrt_two_add_one_sq' hμ hδ
  exact ⟨ω, C, heq.trans isCFEquiv_sqrt_two_add_one_sqrt_two, hne, hC, hup, hlow⟩

/-- Arbitrary-precision realization of every constant `C' ∈ Set.Ico (√(√2 + 1) - 1) (√2)` within
the continued-fraction equivalence class of `√2` (including `C' = √(√2 + 1) - 1` at the left
endpoint). -/
theorem exists_isCFEquiv_sqrt_two_approx_const {C' : ℝ}
    (hC' : C' ∈ Set.Ico (√(√2 + 1) - 1) (√2)) {δ : ℝ} (hδ : 0 < δ) : ∃ ω C : ℝ,
      IsCFEquiv ω (√2) ∧
      (∀ z : ℤ, (√2 + 1) + ω ≠ z ∧ (√2 + 1) - ω ≠ z) ∧
      |C - C'| < δ ∧
      (∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
        |(√2 + 1).irrationalityMeasureFun t - ω.irrationalityMeasureFun t| ≤
          C * min ((√2 + 1).irrationalityMeasureFun t) (ω.irrationalityMeasureFun t)) ∧
      {t : ℕ | 1 ≤ t ∧
        C * min ((√2 + 1).irrationalityMeasureFun t) (ω.irrationalityMeasureFun t) ≤
          |(√2 + 1).irrationalityMeasureFun t - ω.irrationalityMeasureFun t|}.Infinite := by
  have hC'' : C' ∈ Set.Ico (√(√2 + 1) - 1) ((√2 + 1) - 1) := by
    simpa [add_sub_cancel_right] using hC'
  obtain ⟨ω, C, heq, hne, hC, hup, hlow⟩ := exists_const_tail_approx_const (c := 2)
    one_lt_sqrt_two_add_one' sqrt_two_add_one_sq' hC'' hδ
  exact ⟨ω, C, heq.trans isCFEquiv_sqrt_two_add_one_sqrt_two, hne, hC, hup, hlow⟩

/-- Arbitrary-precision realization of every target ratio `μ ∈ Set.Ioo 1 Real.goldenRatio` within
the continued-fraction equivalence class of `Real.goldenRatio`. -/
theorem exists_isCFEquiv_goldenRatio_approx_ratio {μ : ℝ}
    (hμ : μ ∈ Set.Ioo 1 goldenRatio) {δ : ℝ} (hδ : 0 < δ) : ∃ β C : ℝ,
      IsCFEquiv β goldenRatio ∧
      (∀ z : ℤ, goldenRatio + β ≠ z ∧ goldenRatio - β ≠ z) ∧
      |C - (max μ (goldenRatio / μ) - 1)| < δ ∧
      (∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
        |goldenRatio.irrationalityMeasureFun t - β.irrationalityMeasureFun t| ≤
          C * min (goldenRatio.irrationalityMeasureFun t) (β.irrationalityMeasureFun t)) ∧
      {t : ℕ | 1 ≤ t ∧
        C * min (goldenRatio.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) ≤
          |goldenRatio.irrationalityMeasureFun t - β.irrationalityMeasureFun t|}.Infinite :=
  exists_const_tail_approx_ratio (c := 1) one_lt_goldenRatio
    (by push_cast; linear_combination goldenRatio_sq) hμ hδ

/-- Arbitrary-precision realization of every constant
`C' ∈ Set.Ico (√Real.goldenRatio - 1) (Real.goldenRatio - 1)` within the continued-fraction
equivalence class of `Real.goldenRatio`. -/
theorem exists_isCFEquiv_goldenRatio_approx_const {C' : ℝ}
    (hC' : C' ∈ Set.Ico (√goldenRatio - 1) (goldenRatio - 1)) {δ : ℝ} (hδ : 0 < δ) : ∃ β C : ℝ,
      IsCFEquiv β goldenRatio ∧
      (∀ z : ℤ, goldenRatio + β ≠ z ∧ goldenRatio - β ≠ z) ∧
      |C - C'| < δ ∧
      (∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
        |goldenRatio.irrationalityMeasureFun t - β.irrationalityMeasureFun t| ≤
          C * min (goldenRatio.irrationalityMeasureFun t) (β.irrationalityMeasureFun t)) ∧
      {t : ℕ | 1 ≤ t ∧
        C * min (goldenRatio.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) ≤
          |goldenRatio.irrationalityMeasureFun t - β.irrationalityMeasureFun t|}.Infinite :=
  exists_const_tail_approx_const (c := 1) one_lt_goldenRatio
    (by push_cast; linear_combination goldenRatio_sq) hC' hδ

private lemma rad_bounds_five_two :
    (21 : ℝ) / 10 < √5 ∧ √5 < 5 / 2 ∧ 5 / 4 < √2 ∧ √2 < 29 / 20 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 21 / 10)]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 29 / 20)]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Overlap inequality `√(√2 + 1) - 1 < Real.goldenRatio - 1` between the lower endpoint for `√2`
pairs and the upper endpoint for `Real.goldenRatio` pairs. -/
theorem sqrt_sqrt_two_add_one_sub_one_lt_goldenRatio_sub_one :
    √(√2 + 1) - 1 < goldenRatio - 1 := by
  obtain ⟨h5_lo, _, _, h2_hi⟩ := rad_bounds_five_two; have hsq : √2 + 1 < goldenRatio ^ 2 := by
    rw [goldenRatio_sq, show goldenRatio = (1 + √5) / 2 from rfl]; linarith
  have hlt : √(√2 + 1) < goldenRatio := by
    rw [← sqrt_sq goldenRatio_pos.le]; exact sqrt_lt_sqrt (by positivity) hsq
  linarith

/-! ### 3. Countability of continued-fraction equivalence classes -/

private lemma eq_of_cfIter_eq_and_cfPartQuot_eq :
    ∀ (n : ℕ) {ω₁ ω₂ : ℝ}, Irrational ω₁ → Irrational ω₂ →
      Dynamics.cfIter ω₁ n = Dynamics.cfIter ω₂ n →
      (∀ k : ℕ, k < n → Dynamics.cfPartQuot ω₁ k = Dynamics.cfPartQuot ω₂ k) →
      ω₁ = ω₂
  | 0, ω₁, ω₂, _, _, hiter, _ => by simpa using hiter
  | n + 1, ω₁, ω₂, hω₁, hω₂, hiter, hpq => by
    have hiter1 : Dynamics.cfIter ω₁ 1 = Dynamics.cfIter ω₂ 1 := by
      refine eq_of_cfIter_eq_and_cfPartQuot_eq n (Dynamics.irrational_cfIter hω₁ 1)
        (Dynamics.irrational_cfIter hω₂ 1) ?_ fun j hj ↦ ?_
      · rwa [← cfIter_add, ← cfIter_add, show 1 + n = n + 1 by omega]
      · rw [← cfPartQuot_add, ← cfPartQuot_add]
        exact hpq (1 + j) (by omega)
    have hrec : ∀ {x : ℝ}, x = (Dynamics.cfPartQuot x 0 : ℝ) + (Dynamics.cfIter x 1)⁻¹ := by
      intro x
      rw [Dynamics.cfPartQuot_zero, Dynamics.cfIter_succ, Dynamics.cfIter_zero, inv_inv]
      exact (Int.floor_add_fract x).symm
    rw [hrec (x := ω₁), hrec (x := ω₂), hpq 0 (Nat.zero_lt_succ n), hiter1]

/-- For every `α : ℝ`, its continued-fraction tail equivalence class `{ω : ℝ | IsCFEquiv ω α}` is
countable. -/
theorem countable_setOf_isCFEquiv (α : ℝ) : {ω : ℝ | IsCFEquiv ω α}.Countable := by
  by_cases hα : Irrational α
  · set F : (Σ n : ℕ, ℕ × (Fin n → ℤ)) → Set ℝ := fun p ↦
      {ω : ℝ | Irrational ω ∧ Dynamics.cfIter ω p.1 = Dynamics.cfIter α p.2.1 ∧
        ∀ k : Fin p.1, Dynamics.cfPartQuot ω k = p.2.2 k}
    have hsub : ∀ p, (F p).Subsingleton := fun ⟨n, m, f⟩ ω₁ ⟨h1, hi1, hp1⟩ ω₂ ⟨h2, hi2, hp2⟩ ↦
      eq_of_cfIter_eq_and_cfPartQuot_eq n h1 h2 (hi1.trans hi2.symm) fun k hk ↦
        (hp1 ⟨k, hk⟩).trans (hp2 ⟨k, hk⟩).symm
    refine (Set.countable_iUnion fun p ↦ (hsub p).countable).mono fun ω hω ↦ ?_
    obtain ⟨n, m, _, _, heq⟩ := isCFEquiv_iff.mp hω
    exact Set.mem_iUnion.mpr ⟨⟨n, m, fun k ↦ Dynamics.cfPartQuot ω k⟩,
      hω.irrational_iff.mpr hα, heq, fun _ ↦ rfl⟩
  · refine (Set.countable_range (Rat.cast : ℚ → ℝ)).mono fun ω hω ↦ ?_
    have hnot : ¬ Irrational ω := fun h ↦ hα (hω.irrational_iff.mp h)
    exact Classical.not_not.mp hnot

/-- The product `{θ : ℝ | IsCFEquiv θ α} ×ˢ {ω : ℝ | IsCFEquiv ω β}` of any two continued-fraction
tail equivalence classes is countable. -/
theorem countable_prod_isCFEquiv (α β : ℝ) :
    ({θ : ℝ | IsCFEquiv θ α} ×ˢ {ω : ℝ | IsCFEquiv ω β}).Countable :=
  (countable_setOf_isCFEquiv α).prod (countable_setOf_isCFEquiv β)

/-- The half-open target interval `Set.Ico (√(√2 + 1) - 1) (√2)` is uncountable. -/
theorem not_countable_Ico_sqrt_two_consts : ¬ (Set.Ico (√(√2 + 1) - 1) (√2)).Countable := by
  rw [Cardinal.Real.Ico_countable_iff, not_le]; have hlt : √(√2 + 1) < √2 + 1 := by
    conv_rhs => rw [← sq_sqrt (by positivity : (0 : ℝ) ≤ √2 + 1)]
    have h1 : 1 < √(√2 + 1) := by
      calc (1 : ℝ) = √1 := sqrt_one.symm
        _ < √(√2 + 1) := sqrt_lt_sqrt zero_le_one one_lt_sqrt_two_add_one'
    nlinarith
  linarith

/-- The half-open target interval `Set.Ico (√Real.goldenRatio - 1) (Real.goldenRatio - 1)` is
uncountable. -/
theorem not_countable_Ico_goldenRatio_consts :
    ¬ (Set.Ico (√goldenRatio - 1) (goldenRatio - 1)).Countable := by
  rw [Cardinal.Real.Ico_countable_iff, not_le]; have hlt : √goldenRatio < goldenRatio := by
    conv_rhs => rw [← sq_sqrt goldenRatio_pos.le]
    have h1 : 1 < √goldenRatio := by
      rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one one_lt_goldenRatio
    nlinarith
  linarith

/-! ### 4. Cross-pair `τ` versus `√2` `QQ`-subword infinitude and lower bound -/

private lemma tendsto_convDen_shift_ratio {c : ℕ} {lam γ : ℝ} (hlam : 1 < lam)
    (hsq : lam ^ 2 = (c : ℝ) * lam + 1) {N : ℕ} (hN : 2 ≤ N)
    (hiter : Dynamics.cfIter γ N = lam) (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (Dynamics.convDen γ (n + d) : ℝ) / (Dynamics.convDen γ n : ℝ))
      atTop (nhds (lam ^ d)) := by
  have hpos : 0 < lam := zero_lt_one.trans hlam; have hγ : Irrational γ :=
    Dynamics.irrational_cfIter_iff.mp (hiter ▸ irrational_of_const_tail' hlam hsq)
  set u := (Dynamics.convDen γ (N - 1) : ℝ) * lam + (Dynamics.convDen γ (N - 2) : ℝ)
  set Δ := lam + lam⁻¹; have huΔ_ne : u / Δ ≠ 0 := by
    have := Dynamics.one_le_convDen hγ (N - 1); have := Dynamics.one_le_convDen hγ (N - 2)
    positivity
  have ht0 := tendsto_convDen_tail_div_pow hlam hsq hN hiter; have hquot : Tendsto (fun k : ℕ ↦
      ((Dynamics.convDen γ (N - 1 + (k + d)) : ℝ) / lam ^ (k + d)) /
        ((Dynamics.convDen γ (N - 1 + k) : ℝ) / lam ^ k) * lam ^ d)
      atTop (nhds ((u / Δ) / (u / Δ) * lam ^ d)) :=
    ((ht0.comp (tendsto_add_atTop_nat d)).div ht0 huΔ_ne).mul_const (lam ^ d)
  rw [div_self huΔ_ne, one_mul] at hquot; have hshift : Tendsto (fun k : ℕ ↦
      (Dynamics.convDen γ (N - 1 + k + d) : ℝ) / (Dynamics.convDen γ (N - 1 + k) : ℝ))
      atTop (nhds (lam ^ d)) := by
    refine hquot.congr' (Eventually.of_forall fun k ↦ ?_)
    have hden_ne : (Dynamics.convDen γ (N - 1 + k) : ℝ) ≠ 0 := by
      have := Dynamics.one_le_convDen hγ (N - 1 + k); positivity
    have hpow_ne : lam ^ k ≠ 0 := pow_ne_zero k hpos.ne'
    have hpowd_ne : lam ^ d ≠ 0 := pow_ne_zero d hpos.ne'
    dsimp only; rw [Nat.add_assoc, pow_add]; field_simp
  exact (tendsto_add_atTop_iff_nat (N - 1)).mp (by simpa [Nat.add_comm (N - 1)] using hshift)

private lemma exists_convDen_between_large_of_isCFEquiv_goldenRatio_sqrt_two {α β : ℝ}
    (hα : IsCFEquiv α goldenRatio) (hβ : IsCFEquiv β (√2)) (B : ℕ) :
    ∃ n s : ℕ, B < n ∧ 2 ≤ n ∧ 1 ≤ s ∧
      Dynamics.convDen β s < Dynamics.convDen α n ∧
      Dynamics.convDen α (n + 1) < Dynamics.convDen β (s + 1) := by
  have hβ' : IsCFEquiv β (√2 + 1) := hβ.trans isCFEquiv_sqrt_two_add_one_sqrt_two.symm
  obtain ⟨nα, _, _, _, heqα⟩ := isCFEquiv_iff.mp hα
  obtain ⟨nβ, _, _, _, heqβ⟩ := isCFEquiv_iff.mp hβ'
  rw [Dynamics.cfIter_goldenRatio] at heqα; rw [Dynamics.cfIter_sqrt_two_add_one] at heqβ
  have hiterα : Dynamics.cfIter α (nα + 1) = goldenRatio := by
    rw [cfIter_add α nα 1, heqα, Dynamics.cfIter_goldenRatio]
  have hiterβ : Dynamics.cfIter β (nβ + 1) = √2 + 1 := by
    rw [cfIter_add β nβ 1, heqβ, Dynamics.cfIter_sqrt_two_add_one]
  have hirrα : Irrational α := hα.irrational_iff.mpr goldenRatio_irrational
  have hirrβ : Irrational β := hβ.irrational_iff.mpr irrational_sqrt_two
  have hsqφ : goldenRatio ^ 2 = (1 : ℕ) * goldenRatio + 1 := by
    push_cast; linear_combination goldenRatio_sq
  obtain ⟨h5_lo, h5_hi, h2_lo, h2_hi⟩ := rad_bounds_five_two
  have hφ2_gt : 51 / 20 < goldenRatio ^ 2 := by
    rw [goldenRatio_sq, show goldenRatio = (1 + √5) / 2 from rfl]; linarith
  have hφ3_lt : goldenRatio ^ 3 < 9 / 2 := by
    have h3 : goldenRatio ^ 3 = 2 * goldenRatio + 1 := by
      linear_combination (goldenRatio + 1) * goldenRatio_sq
    rw [h3, show goldenRatio = (1 + √5) / 2 from rfl]; linarith
  have hθ_lt : (√2 + 1) ^ 1 < 49 / 20 := by rw [pow_one]; linarith
  have hθ2_gt : 11 / 2 < (√2 + 1) ^ 2 := by
    have hsq2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
    have h2 : (√2 + 1) ^ 2 = 2 * √2 + 3 := by linear_combination hsq2
    rw [h2]; linarith
  have hev : ∀ᶠ k : ℕ in atTop,
      (51 / 20) * (Dynamics.convDen α k : ℝ) < Dynamics.convDen α (k + 2) ∧
      (Dynamics.convDen α (k + 3) : ℝ) < (9 / 2) * Dynamics.convDen α k ∧
      (Dynamics.convDen β (k + 1) : ℝ) < (49 / 20) * Dynamics.convDen β k ∧
      (11 / 2) * (Dynamics.convDen β k : ℝ) < Dynamics.convDen β (k + 2) := by
    filter_upwards [
      (tendsto_convDen_shift_ratio (c := 1) one_lt_goldenRatio hsqφ (by omega) hiterα 2).eventually
        (lt_mem_nhds hφ2_gt),
      (tendsto_convDen_shift_ratio (c := 1) one_lt_goldenRatio hsqφ (by omega) hiterα 3).eventually
        (gt_mem_nhds hφ3_lt),
      (tendsto_convDen_shift_ratio (c := 2) one_lt_sqrt_two_add_one' sqrt_two_add_one_sq' (by omega)
        hiterβ 1).eventually (gt_mem_nhds hθ_lt),
      (tendsto_convDen_shift_ratio (c := 2) one_lt_sqrt_two_add_one' sqrt_two_add_one_sq' (by omega)
        hiterβ 2).eventually (lt_mem_nhds hθ2_gt)] with k h1 h2 h3 h4
    have hq_pos : (0 : ℝ) < Dynamics.convDen α k := mod_cast Dynamics.one_le_convDen hirrα k
    have ht_pos : (0 : ℝ) < Dynamics.convDen β k := mod_cast Dynamics.one_le_convDen hirrβ k
    exact ⟨(lt_div_iff₀ hq_pos).mp h1, (div_lt_iff₀ hq_pos).mp h2,
      (div_lt_iff₀ ht_pos).mp h3, (lt_div_iff₀ ht_pos).mp h4⟩
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev; set K := max (max K₀ (B + 2)) 2
  set s := max K (Dynamics.convDen α K + 1)
  have hs_gt_qK : (Dynamics.convDen α K : ℝ) ≤ (Dynamics.convDen β s : ℝ) := by
    have h1 := lt_convDen_add_one hirrβ (s - 1); rw [show 1 + (s - 1) = s by omega] at h1
    exact_mod_cast (by omega : Dynamics.convDen α K ≤ Dynamics.convDen β s)
  set n := Dynamics.lastConvDenIdx α (Dynamics.convDen β s)
  have hn_K := Dynamics.le_lastConvDenIdx_of_convDen_le hirrα hs_gt_qK
  have hqn_le : (Dynamics.convDen α n : ℝ) ≤ Dynamics.convDen β s := by
    have h1 := Dynamics.one_le_convDen hirrβ s
    exact Dynamics.convDen_lastConvDenIdx_le hirrα (by exact_mod_cast h1)
  have hts_lt : Dynamics.convDen β s < Dynamics.convDen α (n + 1) :=
    mod_cast Dynamics.lt_convDen_lastConvDenIdx_succ hirrα (Dynamics.convDen β s)
  rcases lt_trichotomy (Dynamics.convDen α (n + 2)) (Dynamics.convDen β (s + 1)) with
    hlt | heq | hgt
  · exact ⟨n + 1, s, by omega, by omega, by omega, hts_lt, hlt⟩
  · have heqR : (Dynamics.convDen α (n + 2) : ℝ) = Dynamics.convDen β (s + 1) := mod_cast heq
    have hpos : (0 : ℝ) < Dynamics.convDen α (n + 2) :=
      mod_cast Dynamics.one_le_convDen hirrα (n + 2)
    have htr_lt : Dynamics.convDen β (s + 2) < Dynamics.convDen α (n + 4) := by
      have h_b := (hK₀ (s + 1) (by omega)).2.2.1; have h_a := (hK₀ (n + 2) (by omega)).1
      exact_mod_cast (show (Dynamics.convDen β (s + 2) : ℝ) < Dynamics.convDen α (n + 4) by
        rw [show s + 2 = (s + 1) + 1 by omega, show n + 4 = (n + 2) + 2 by omega]; linarith)
    have hqm_lt : Dynamics.convDen α (n + 5) < Dynamics.convDen β (s + 3) := by
      have h_a := (hK₀ (n + 2) (by omega)).2.1; have h_b := (hK₀ (s + 1) (by omega)).2.2.2
      exact_mod_cast (show (Dynamics.convDen α (n + 5) : ℝ) < Dynamics.convDen β (s + 3) by
        rw [show n + 5 = (n + 2) + 3 by omega, show s + 3 = (s + 1) + 2 by omega]; linarith)
    exact ⟨n + 4, s + 2, by omega, by omega, by omega, htr_lt, hqm_lt⟩
  · have hqn3_lt : Dynamics.convDen α (n + 3) < Dynamics.convDen β (s + 2) := by
      have h_a := (hK₀ n (by omega)).2.1; have h_b := (hK₀ s (by omega)).2.2.2
      have hpos_q : (0 : ℝ) < Dynamics.convDen α n := mod_cast Dynamics.one_le_convDen hirrα n
      exact_mod_cast (by linarith : (Dynamics.convDen α (n + 3) : ℝ) < Dynamics.convDen β (s + 2))
    exact ⟨n + 2, s + 1, by omega, by omega, by omega, hgt, hqn3_lt⟩

/-- If `α` is continued-fraction tail equivalent to `Real.goldenRatio` and `β` is tail equivalent
to `√2`, then infinitely many index pairs `(n, s) : ℕ × ℕ` with `2 ≤ n` and `1 ≤ s` satisfy
`Dynamics.convDen β s < Dynamics.convDen α n` and
`Dynamics.convDen α (n + 1) < Dynamics.convDen β (s + 1)`. -/
theorem infinite_convDen_between_of_isCFEquiv_goldenRatio_sqrt_two {α β : ℝ}
    (hα : IsCFEquiv α goldenRatio) (hβ : IsCFEquiv β (√2)) : {p : ℕ × ℕ | 2 ≤ p.1 ∧ 1 ≤ p.2 ∧
      Dynamics.convDen β p.2 < Dynamics.convDen α p.1 ∧
      Dynamics.convDen α (p.1 + 1) < Dynamics.convDen β (p.2 + 1)}.Infinite := by
  refine Set.Infinite.of_image Prod.fst (Set.infinite_of_forall_exists_gt fun B ↦ ?_)
  obtain ⟨n, s, hBn, hn2, hs1, h1, h2⟩ :=
    exists_convDen_between_large_of_isCFEquiv_goldenRatio_sqrt_two hα hβ B
  exact ⟨n, ⟨(n, s), ⟨hn2, hs1, h1, h2⟩, rfl⟩, hBn⟩

/-- For any `α` continued-fraction tail equivalent to `Real.goldenRatio` and `β` tail equivalent to
`√2`, infinitely many natural numbers `t ≥ 1` satisfy
`(τ - 1) * min (ψ_α t) (ψ_β t) ≤ |ψ_α t - ψ_β t|`. -/
theorem infinite_irrationalityMeasureFun_diff_of_isCFEquiv_goldenRatio_sqrt_two {α β : ℝ}
    (hα : IsCFEquiv α goldenRatio) (hβ : IsCFEquiv β (√2)) : {t : ℕ | 1 ≤ t ∧
      (goldenRatio - 1) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) ≤
        |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t|}.Infinite := by
  have hirrα : Irrational α := hα.irrational_iff.mpr goldenRatio_irrational
  have hirrβ : Irrational β := hβ.irrational_iff.mpr irrational_sqrt_two
  obtain ⟨nα, _, _, _, heqα⟩ := isCFEquiv_iff.mp hα; rw [Dynamics.cfIter_goldenRatio] at heqα
  have hiterα : ∀ k : ℕ, nα ≤ k → Dynamics.cfIter α k = goldenRatio := fun k hk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [cfIter_add α nα d, heqα, Dynamics.cfIter_goldenRatio]
  refine Set.infinite_of_forall_exists_gt fun B ↦ ?_
  obtain ⟨n, s, hBn, hn2, hs1, hts_lt, hqn1_lt⟩ :=
    exists_convDen_between_large_of_isCFEquiv_goldenRatio_sqrt_two hα hβ (max (B + 2) (nα + 1))
  have hqn_lt_qn1 := Dynamics.convDen_lt_succ_of_one_le hirrα (by omega : 1 ≤ n)
  have hqn1_lt_qn2 := Dynamics.convDen_lt_succ_of_one_le hirrα (by omega : 1 ≤ n + 1)
  have hqnpred_lt_qn : Dynamics.convDen α (n - 1) < Dynamics.convDen α n := by
    have h := Dynamics.convDen_lt_succ_of_one_le hirrα (by omega : 1 ≤ n - 1)
    rwa [show n - 1 + 1 = n by omega] at h
  have hqn_gt : B + 1 < Dynamics.convDen α n := by
    have h1 := lt_convDen_add_one hirrα (n - 1); rw [show 1 + (n - 1) = n by omega] at h1; omega
  set ξprev := α.irrationalityMeasureFun (Dynamics.convDen α (n - 1))
  set ξn := α.irrationalityMeasureFun (Dynamics.convDen α n)
  set ξnext := α.irrationalityMeasureFun (Dynamics.convDen α (n + 1))
  set ηs := β.irrationalityMeasureFun (Dynamics.convDen β s); have hξn_pos : 0 < ξn :=
    hirrα.irrationalityMeasureFun_pos (by exact_mod_cast Dynamics.one_le_convDen hirrα n)
  have hξnext_pos : 0 < ξnext :=
    hirrα.irrationalityMeasureFun_pos (by exact_mod_cast Dynamics.one_le_convDen hirrα (n + 1))
  have hrat1 : ξprev = goldenRatio * ξn := by
    have hdiv := hirrα.irrationalityMeasureFun_convDen_pred_div_of_two_le hn2
    rw [hiterα (n + 1) (by omega)] at hdiv; exact (div_eq_iff hξn_pos.ne').mp hdiv
  have hrat2 : ξn = goldenRatio * ξnext := by
    have hdiv := hirrα.irrationalityMeasureFun_convDen_pred_div_of_two_le (n := n + 1) (by omega)
    rw [Nat.add_sub_cancel, hiterα (n + 1 + 1) (by omega)] at hdiv
    exact (div_eq_iff hξnext_pos.ne').mp hdiv
  have hβ_pl : ∀ t : ℕ, Dynamics.convDen β s ≤ t → t < Dynamics.convDen β (s + 1) →
      β.irrationalityMeasureFun t = ηs := fun t ht_lo ht_hi ↦ by
    have hhi0 : (Dynamics.convDen β s : ℝ) < (Dynamics.convDen β (s + 1) : ℝ) :=
      mod_cast Dynamics.convDen_lt_succ_of_one_le hirrβ hs1
    rw [hirrβ.irrationalityMeasureFun_eq_cfApproxDist (mod_cast ht_lo) (mod_cast ht_hi),
      show ηs = cfApproxDist β s from
        hirrβ.irrationalityMeasureFun_eq_cfApproxDist le_rfl hhi0]
  rcases le_or_gt ηs ξn with hle | hgt
  · set t := Dynamics.convDen α n - 1
    have hαt : α.irrationalityMeasureFun t = ξprev := by
      have hlo : (Dynamics.convDen α (n - 1) : ℝ) ≤ (t : ℝ) :=
        mod_cast (by omega : Dynamics.convDen α (n - 1) ≤ t)
      have hhi : (t : ℝ) < (Dynamics.convDen α (n - 1 + 1) : ℝ) := by
        rw [show n - 1 + 1 = n by omega]; exact_mod_cast (by omega : t < Dynamics.convDen α n)
      have hhi0 : (Dynamics.convDen α (n - 1) : ℝ) < (Dynamics.convDen α (n - 1 + 1) : ℝ) := by
        rw [show n - 1 + 1 = n by omega]; exact_mod_cast hqnpred_lt_qn
      rw [hirrα.irrationalityMeasureFun_eq_cfApproxDist hlo hhi,
        show ξprev = cfApproxDist α (n - 1) from
          hirrα.irrationalityMeasureFun_eq_cfApproxDist le_rfl hhi0]
    refine ⟨t, ⟨by omega, ?_⟩, by omega⟩
    rw [hαt, hβ_pl t (by omega) (by omega)]
    have hη_le : ηs ≤ ξprev := hle.trans (by rw [hrat1]; nlinarith [one_lt_goldenRatio])
    rw [min_eq_right hη_le, abs_of_nonneg (by linarith), hrat1]; nlinarith [one_lt_goldenRatio]
  · set t := Dynamics.convDen α (n + 1)
    refine ⟨t, ⟨Dynamics.one_le_convDen hirrα (n + 1), ?_⟩, by omega⟩
    rw [show α.irrationalityMeasureFun t = ξnext from rfl, hβ_pl t (by omega) hqn1_lt]
    have hnext_le : ξnext ≤ ηs :=
      (by rw [hrat2]; nlinarith [one_lt_goldenRatio] : ξnext ≤ ξn).trans hgt.le
    rw [min_eq_left hnext_le, abs_of_nonpos (by linarith), neg_sub]
    have h1 : (goldenRatio - 1) * ξnext = ξn - ξnext := by rw [hrat2]; ring
    linarith [hgt]

end Papers.arxiv_2305_10264
