module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kobayashi, "Applications of
   Ramanujan's work on Eisenstein series", arXiv:2304.13978 (v2),
   https://arxiv.org/abs/2304.13978. Original paper copyright (c) 2023 Masato Kobayashi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import PaperLib.NumberTheory.ModularForms.EllipticModulus

import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.NumberTheory.ModularForms.RamanujanFormula

/-!
# Eisenstein Series, Theta Bridges, and Elliptic Parametrization

This module formalizes Sections 1.1 and 1.3 (including Fact `\label{f0}`) of Masato Kobayashi,
*Applications of Ramanujan's work on Eisenstein series*
(`main.tex`, `arXiv:2304.13978v2`), strictly within
`namespace Papers.«arxiv-2304.13978»`:

1. **Bernoulli values and normalized Eisenstein series on the unit disc**: small Bernoulli values
   $B_0, B_1, B_2, B_4, B_6, B_8, B_{10}, B_{12}, B_{14}$, the unit-disc series
   `eisensteinSeriesDisk`, its identification with `UpperHalfPlane.cuspFunction 1` of Mathlib's
   level-one Eisenstein series, and Ramanujan's Eisenstein series `ramanujanP`, `ramanujanQ`, and
   `ramanujanR`.
2. **Elliptic parametrization and Ramanujan's differential equations (Fact `\label{f0}`)**:
   hypergeometric elliptic evaluations of $P, Q, R$ on `ModularForm.ellipticDomain` and
   Ramanujan's differential equations $q P' = (P^2 - Q)/12$, $q Q' = (PQ - R)/3$, and
   $q R' = (PR - Q^2)/2$ on `Metric.ball (0 : ℂ) 1`.
3. **Section 1.3 theta and $q$-Pochhammer bridges**: positive-index product and series forms for
   $(q; q)_\infty$, $\varphi(q)$, and $f(-q, -q^2) = (q; q)_\infty$.

## Main declarations

* `Papers.«arxiv-2304.13978».bernoulli_four_eq`, `Papers.«arxiv-2304.13978».bernoulli_six_eq`,
  `Papers.«arxiv-2304.13978».bernoulli_eight_eq`, `Papers.«arxiv-2304.13978».bernoulli_ten_eq`,
  `Papers.«arxiv-2304.13978».bernoulli_twelve_eq`,
  `Papers.«arxiv-2304.13978».bernoulli_fourteen_eq`,
  `Papers.«arxiv-2304.13978».bernoulli_small_values`.
* `Papers.«arxiv-2304.13978».eisensteinSeriesDisk`,
  `Papers.«arxiv-2304.13978».eisensteinSeriesDisk_eq_cuspFunction`,
  `Papers.«arxiv-2304.13978».hasSum_eisensteinSeriesDisk`,
  `Papers.«arxiv-2304.13978».analyticOnNhd_eisensteinSeriesDisk`,
  `Papers.«arxiv-2304.13978».ramanujanP`, `Papers.«arxiv-2304.13978».ramanujanQ`,
  `Papers.«arxiv-2304.13978».ramanujanR`.
* `Papers.«arxiv-2304.13978».ramanujanP_ellipticNome`,
  `Papers.«arxiv-2304.13978».ramanujanQ_ellipticNome`,
  `Papers.«arxiv-2304.13978».ramanujanR_ellipticNome`,
  `Papers.«arxiv-2304.13978».mul_deriv_ramanujanP`,
  `Papers.«arxiv-2304.13978».mul_deriv_ramanujanQ`,
  `Papers.«arxiv-2304.13978».mul_deriv_ramanujanR`.
* `Papers.«arxiv-2304.13978».qPochhammerInf_self_eq_tprod_pnat`,
  `Papers.«arxiv-2304.13978».thetaPhi_eq_one_add_two_mul_tsum_pnat`,
  `Papers.«arxiv-2304.13978».ramanujanTheta_neg_self_neg_sq`,
  `Papers.«arxiv-2304.13978».ramanujanTheta_neg_self_neg_sq_eq_tprod`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.13978v2`):

* Section 1.1 (lines 1168–1196): `bernoulli_small_values`, `eisensteinSeriesDisk`, `ramanujanP`,
  `ramanujanQ`, `ramanujanR`, `ramanujanP_eq_tsum`, `ramanujanQ_eq_tsum`, `ramanujanR_eq_tsum`.
* Section 1.3 Notation (lines 1298–1316) and Fact (`\label{f0}`, lines 1318–1330):
  `qPochhammerInf_self_eq_tprod_pnat`, `thetaPhi_eq_one_add_two_mul_tsum_pnat`,
  `ramanujanTheta_neg_self_neg_sq`, `ramanujanP_ellipticNome`, `ramanujanQ_ellipticNome`,
  `ramanujanR_ellipticNome`, `mul_deriv_ramanujanP`, `mul_deriv_ramanujanQ`,
  `mul_deriv_ramanujanR`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_13978

open Complex Filter Topology UpperHalfPlane ModularForm QSeries
open scoped ArithmeticFunction.sigma Manifold ModularForm Real

/-! ### 1. Small Bernoulli Numbers and Normalized Eisenstein Series on the Unit Disc -/

/-- The fourth Bernoulli number $B_4 = -1/30$. -/
theorem bernoulli_four_eq : bernoulli 4 = -1 / 30 := by decide +kernel

/-- The sixth Bernoulli number $B_6 = 1/42$. -/
theorem bernoulli_six_eq : bernoulli 6 = 1 / 42 := by decide +kernel

/-- The eighth Bernoulli number $B_8 = -1/30$. -/
theorem bernoulli_eight_eq : bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9
  have h0 : (Nat.choose 9 2 : ℚ) = 36 := by decide
  have h1 : (Nat.choose 9 4 : ℚ) = 126 := by decide
  have h2 : (Nat.choose 9 6 : ℚ) = 84 := by decide
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four_eq, bernoulli_six_eq,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide : 1 < 3),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide : 1 < 5),
    bernoulli_eq_zero_of_odd (by decide : Odd 7) (by decide : 1 < 7)] at h
  norm_num [h0, h1, h2] at h; linarith

/-- The tenth Bernoulli number $B_{10} = 5/66$. -/
theorem bernoulli_ten_eq : bernoulli 10 = 5 / 66 := by
  have h := sum_bernoulli 11
  have h0 : (Nat.choose 11 2 : ℚ) = 55 := by decide
  have h1 : (Nat.choose 11 4 : ℚ) = 330 := by decide
  have h2 : (Nat.choose 11 6 : ℚ) = 462 := by decide
  have h3 : (Nat.choose 11 8 : ℚ) = 165 := by decide
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four_eq, bernoulli_six_eq,
    bernoulli_eight_eq,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide : 1 < 3),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide : 1 < 5),
    bernoulli_eq_zero_of_odd (by decide : Odd 7) (by decide : 1 < 7),
    bernoulli_eq_zero_of_odd (by decide : Odd 9) (by decide : 1 < 9)] at h
  norm_num [h0, h1, h2, h3] at h; linarith

/-- The twelfth Bernoulli number $B_{12} = -691/2730$. -/
theorem bernoulli_twelve_eq : bernoulli 12 = -691 / 2730 := by
  have h := sum_bernoulli 13
  have h0 : (Nat.choose 13 2 : ℚ) = 78 := by decide
  have h1 : (Nat.choose 13 4 : ℚ) = 715 := by decide
  have h2 : (Nat.choose 13 6 : ℚ) = 1716 := by decide
  have h3 : (Nat.choose 13 8 : ℚ) = 1287 := by decide
  have h4 : (Nat.choose 13 10 : ℚ) = 286 := by decide
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four_eq, bernoulli_six_eq,
    bernoulli_eight_eq, bernoulli_ten_eq,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide : 1 < 3),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide : 1 < 5),
    bernoulli_eq_zero_of_odd (by decide : Odd 7) (by decide : 1 < 7),
    bernoulli_eq_zero_of_odd (by decide : Odd 9) (by decide : 1 < 9),
    bernoulli_eq_zero_of_odd (by decide : Odd 11) (by decide : 1 < 11)] at h
  norm_num [h0, h1, h2, h3, h4] at h; linarith

/-- The fourteenth Bernoulli number $B_{14} = 7/6$. -/
theorem bernoulli_fourteen_eq : bernoulli 14 = 7 / 6 := by
  have h := sum_bernoulli 15
  have h0 : (Nat.choose 15 2 : ℚ) = 105 := by decide
  have h1 : (Nat.choose 15 4 : ℚ) = 1365 := by decide
  have h2 : (Nat.choose 15 6 : ℚ) = 5005 := by decide
  have h3 : (Nat.choose 15 8 : ℚ) = 6435 := by decide
  have h4 : (Nat.choose 15 10 : ℚ) = 3003 := by decide
  have h5 : (Nat.choose 15 12 : ℚ) = 455 := by decide
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four_eq, bernoulli_six_eq,
    bernoulli_eight_eq, bernoulli_ten_eq, bernoulli_twelve_eq,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide : 1 < 3),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide : 1 < 5),
    bernoulli_eq_zero_of_odd (by decide : Odd 7) (by decide : 1 < 7),
    bernoulli_eq_zero_of_odd (by decide : Odd 9) (by decide : 1 < 9),
    bernoulli_eq_zero_of_odd (by decide : Odd 11) (by decide : 1 < 11),
    bernoulli_eq_zero_of_odd (by decide : Odd 13) (by decide : 1 < 13)] at h
  norm_num [h0, h1, h2, h3, h4, h5] at h; linarith

/-- Summary of the first nonzero Bernoulli values $B_0, B_1, B_2, B_4, B_6, B_8, B_{10}$. -/
theorem bernoulli_small_values :
    bernoulli 0 = 1 ∧ bernoulli 1 = -1 / 2 ∧ bernoulli 2 = 1 / 6 ∧
      bernoulli 4 = -1 / 30 ∧ bernoulli 6 = 1 / 42 ∧ bernoulli 8 = -1 / 30 ∧
      bernoulli 10 = 5 / 66 :=
  ⟨bernoulli_zero, bernoulli_one, by rw [bernoulli_two]; norm_num, bernoulli_four_eq,
    bernoulli_six_eq, bernoulli_eight_eq, bernoulli_ten_eq⟩

/-- Normalized weight-$2k$ Eisenstein series on the open unit disc:
$E_{2k}(q) = 1 - \frac{4k}{B_{2k}} \sum_{n=1}^{\infty} \sigma_{2k-1}(n) q^n$ (intended for
$k \ge 1$ and $\lVert q \rVert < 1$). -/
def eisensteinSeriesDisk (k : ℕ) (q : ℂ) : ℂ :=
  1 - (4 * (k : ℂ) / (bernoulli (2 * k) : ℂ)) *
    ∑' n : ℕ+, (ArithmeticFunction.sigma (2 * k - 1) n : ℂ) * q ^ (n : ℕ)

/-- Explicit defining formula for `eisensteinSeriesDisk`. -/
theorem eisensteinSeriesDisk_def (k : ℕ) (q : ℂ) :
    eisensteinSeriesDisk k q =
      1 - (4 * (k : ℂ) / (bernoulli (2 * k) : ℂ)) *
        ∑' n : ℕ+, (ArithmeticFunction.sigma (2 * k - 1) n : ℂ) * q ^ (n : ℕ) := by rfl

@[simp, grind =]
theorem eisensteinSeriesDisk_zero (k : ℕ) : eisensteinSeriesDisk k 0 = 1 := by
  rw [eisensteinSeriesDisk_def]; simp

/-- Explicit $q$-series formula for `eisensteinSeriesDisk 1`. -/
theorem eisensteinSeriesDisk_one_eq_tsum (q : ℂ) :
    eisensteinSeriesDisk 1 q =
      1 - 24 * ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℂ) * q ^ (n : ℕ) := by
  rw [eisensteinSeriesDisk_def, bernoulli_two]; norm_num

/-- Explicit $q$-series formula for `eisensteinSeriesDisk 2`. -/
theorem eisensteinSeriesDisk_two_eq_tsum (q : ℂ) :
    eisensteinSeriesDisk 2 q =
      1 + 240 * ∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℂ) * q ^ (n : ℕ) := by
  rw [eisensteinSeriesDisk_def, bernoulli_four_eq]; norm_num

/-- Explicit $q$-series formula for `eisensteinSeriesDisk 3`. -/
theorem eisensteinSeriesDisk_three_eq_tsum (q : ℂ) :
    eisensteinSeriesDisk 3 q =
      1 - 504 * ∑' n : ℕ+, (ArithmeticFunction.sigma 5 n : ℂ) * q ^ (n : ℕ) := by
  rw [eisensteinSeriesDisk_def, bernoulli_six_eq]; norm_num

/-- Explicit $q$-series formula for `eisensteinSeriesDisk 4`. -/
theorem eisensteinSeriesDisk_four_eq_tsum (q : ℂ) :
    eisensteinSeriesDisk 4 q =
      1 + 480 * ∑' n : ℕ+, (ArithmeticFunction.sigma 7 n : ℂ) * q ^ (n : ℕ) := by
  rw [eisensteinSeriesDisk_def, bernoulli_eight_eq]; norm_num

/-- Explicit $q$-series formula for `eisensteinSeriesDisk 5`. -/
theorem eisensteinSeriesDisk_five_eq_tsum (q : ℂ) :
    eisensteinSeriesDisk 5 q =
      1 - 264 * ∑' n : ℕ+, (ArithmeticFunction.sigma 9 n : ℂ) * q ^ (n : ℕ) := by
  rw [eisensteinSeriesDisk_def, bernoulli_ten_eq]; norm_num

/-- Explicit $q$-series formula for `eisensteinSeriesDisk 7`. -/
theorem eisensteinSeriesDisk_seven_eq_tsum (q : ℂ) :
    eisensteinSeriesDisk 7 q =
      1 - 24 * ∑' n : ℕ+, (ArithmeticFunction.sigma 13 n : ℂ) * q ^ (n : ℕ) := by
  rw [eisensteinSeriesDisk_def, bernoulli_fourteen_eq]; norm_num

private lemma summable_sigma_mul_pow_complex {s : ℕ} {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (ArithmeticFunction.sigma s n : ℂ) * q ^ n := by
  refine Summable.of_norm_bounded
    (summable_norm_pow_mul_geometric_of_norm_lt_one (s + 1) hq) fun n ↦ ?_
  simp only [norm_mul, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right
    (mod_cast ArithmeticFunction.sigma_le_pow_succ s n) (pow_nonneg (norm_nonneg q) n)

private lemma qParam_one_invQParam {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    let τ : ℍ :=
      ⟨Function.Periodic.invQParam 1 q,
        Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0⟩
    Function.Periodic.qParam 1 (τ : ℂ) = q :=
  Function.Periodic.qParam_right_inv one_ne_zero hq0

/-- For $k \ge 2$ and $\lVert q \rVert < 1$, `eisensteinSeriesDisk k q` agrees with the cusp
function of Mathlib's normalized level-one Eisenstein series `ModularForm.E (k := 2 * k)`. -/
theorem eisensteinSeriesDisk_eq_cuspFunction {k : ℕ} (hk : 2 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    eisensteinSeriesDisk k q =
      UpperHalfPlane.cuspFunction 1 (ModularForm.E (k := 2 * k) (by omega)) q := by
  suffices ∀ h3 : 3 ≤ 2 * k, eisensteinSeriesDisk k q =
      UpperHalfPlane.cuspFunction 1 (ModularForm.E (k := 2 * k) h3) q from this _
  intro h3
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [eisensteinSeriesDisk_zero, UpperHalfPlane.cuspFunction_apply_zero one_pos
      (ModularFormClass.analyticAt_cuspFunction_zero _ one_pos one_mem_strictPeriods_SL)
      (SlashInvariantFormClass.periodic_comp_ofComplex _ one_mem_strictPeriods_SL)]
    exact (EisensteinSeries.tendsto_E_atImInfty h3 (even_two_mul k)).limUnder_eq.symm
  · set τ : ℍ := ⟨Function.Periodic.invQParam 1 q,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0⟩
    have hqτ : Function.Periodic.qParam 1 (τ : ℂ) = q := qParam_one_invQParam hq hq0
    have hcexp : Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) = q := by
      simpa only [Function.Periodic.qParam, Complex.ofReal_one, div_one] using hqτ
    rw [← hqτ, SlashInvariantFormClass.eq_cuspFunction _ τ one_mem_strictPeriods_SL one_ne_zero,
      EisensteinSeries.q_expansion_bernoulli h3 (even_two_mul k) τ, eisensteinSeriesDisk_def]
    simp_rw [zpow_natCast, hcexp, hqτ]; push_cast; ring

/-- Convergent power-series expansion of `eisensteinSeriesDisk k q` on $\lVert q \rVert < 1$
(intended for $k \ge 1$). -/
theorem hasSum_eisensteinSeriesDisk (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (if n = 0 then (1 : ℂ) else -(4 * (k : ℂ) / (bernoulli (2 * k) : ℂ)) *
        (ArithmeticFunction.sigma (2 * k - 1) n : ℂ)) * q ^ n) (eisensteinSeriesDisk k q) := by
  have hS : Summable fun n : ℕ ↦
      (ArithmeticFunction.sigma (2 * k - 1) (n + 1) : ℂ) * q ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (summable_sigma_mul_pow_complex hq)
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, ite_true, pow_zero, mul_one,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
  have hval : eisensteinSeriesDisk k q - 1 =
      -(4 * (k : ℂ) / (bernoulli (2 * k) : ℂ)) *
        ∑' n : ℕ, (ArithmeticFunction.sigma (2 * k - 1) (n + 1) : ℂ) * q ^ (n + 1) := by
    rw [eisensteinSeriesDisk_def, ← tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦
        (ArithmeticFunction.sigma (2 * k - 1) n : ℂ) * q ^ n)]
    ring
  rw [hval]; exact (hS.hasSum.mul_left _).congr_fun fun _ ↦ by ring

/-- Ramanujan's weight-$2$ quasimodular Eisenstein series
$P(q) = 1 - 24\sum_{n\ge 1} \sigma_1(n) q^n$ extended analytically to `Metric.ball (0 : ℂ) 1` via
`UpperHalfPlane.cuspFunction 1 E₂`. -/
def ramanujanP (q : ℂ) : ℂ := UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2 q

/-- Explicit defining formula for `ramanujanP`. -/
theorem ramanujanP_def (q : ℂ) :
    ramanujanP q = UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2 q := by rfl

@[simp, grind =]
theorem ramanujanP_zero : ramanujanP 0 = 1 := by
  rw [ramanujanP_def, UpperHalfPlane.cuspFunction_apply_zero one_pos
    (analyticOnNhd_cuspFunction_E₂ 0 (Metric.mem_ball_self one_pos))
    EisensteinSeries.E2_periodic]
  exact EisensteinSeries.tendsto_E2_atImInfty.limUnder_eq

@[simp, grind =]
theorem ramanujanP_qParam (τ : ℍ) :
    ramanujanP (Function.Periodic.qParam 1 (τ : ℂ)) = EisensteinSeries.E2 τ := by
  rw [ramanujanP_def, UpperHalfPlane.eq_cuspFunction τ one_ne_zero EisensteinSeries.E2_periodic]

/-- Ramanujan's weight-$4$ Eisenstein series $Q(q) = E_4(q) = 1 + 240\sum_{n\ge 1} \sigma_3(n) q^n$
on the unit disc via `UpperHalfPlane.cuspFunction 1 E₄`. -/
def ramanujanQ (q : ℂ) : ℂ := UpperHalfPlane.cuspFunction 1 E₄ q

/-- Explicit defining formula for `ramanujanQ`. -/
theorem ramanujanQ_def (q : ℂ) : ramanujanQ q = UpperHalfPlane.cuspFunction 1 E₄ q := by rfl

@[simp, grind =]
theorem ramanujanQ_zero : ramanujanQ 0 = 1 := by
  rw [ramanujanQ_def, UpperHalfPlane.cuspFunction_apply_zero one_pos
    (analyticOnNhd_cuspFunction_E₄ 0 (Metric.mem_ball_self one_pos))
    (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)]
  exact (EisensteinSeries.tendsto_E_atImInfty (by omega) ⟨2, rfl⟩).limUnder_eq

@[simp, grind =]
theorem ramanujanQ_qParam (τ : ℍ) :
    ramanujanQ (Function.Periodic.qParam 1 (τ : ℂ)) = E₄ τ := by
  rw [ramanujanQ_def,
    SlashInvariantFormClass.eq_cuspFunction E₄ τ one_mem_strictPeriods_SL one_ne_zero]

/-- Ramanujan's weight-$6$ Eisenstein series $R(q) = E_6(q) = 1 - 504\sum_{n\ge 1} \sigma_5(n) q^n$
on the unit disc via `UpperHalfPlane.cuspFunction 1 E₆`. -/
def ramanujanR (q : ℂ) : ℂ := UpperHalfPlane.cuspFunction 1 E₆ q

/-- Explicit defining formula for `ramanujanR`. -/
theorem ramanujanR_def (q : ℂ) : ramanujanR q = UpperHalfPlane.cuspFunction 1 E₆ q := by rfl

@[simp, grind =]
theorem ramanujanR_zero : ramanujanR 0 = 1 := by
  rw [ramanujanR_def, UpperHalfPlane.cuspFunction_apply_zero one_pos
    (analyticOnNhd_cuspFunction_E₆ 0 (Metric.mem_ball_self one_pos))
    (SlashInvariantFormClass.periodic_comp_ofComplex E₆ one_mem_strictPeriods_SL)]
  exact (EisensteinSeries.tendsto_E_atImInfty (by omega) ⟨3, rfl⟩).limUnder_eq

@[simp, grind =]
theorem ramanujanR_qParam (τ : ℍ) :
    ramanujanR (Function.Periodic.qParam 1 (τ : ℂ)) = E₆ τ := by
  rw [ramanujanR_def,
    SlashInvariantFormClass.eq_cuspFunction E₆ τ one_mem_strictPeriods_SL one_ne_zero]

/-- For $\lVert q \rVert < 1$, $P(q) = 1 - 24 \sum_{n=1}^{\infty} \sigma_1(n) q^n$. -/
theorem ramanujanP_eq_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanP q = 1 - 24 * ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℂ) * q ^ (n : ℕ) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · set τ : ℍ := ⟨Function.Periodic.invQParam 1 q,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0⟩
    have hqτ : Function.Periodic.qParam 1 (τ : ℂ) = q := qParam_one_invQParam hq hq0
    have hcexp : Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) = q := by
      simpa only [Function.Periodic.qParam, Complex.ofReal_one, div_one] using hqτ
    rw [← hqτ, ramanujanP_qParam, EisensteinSeries.E2_eq_tsum_cexp]
    simp_rw [hcexp, hqτ]

/-- For $\lVert q \rVert < 1$, `ramanujanP q = eisensteinSeriesDisk 1 q`. -/
theorem ramanujanP_eq_eisensteinSeriesDisk {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanP q = eisensteinSeriesDisk 1 q := by
  rw [ramanujanP_eq_tsum hq, eisensteinSeriesDisk_one_eq_tsum]

/-- For $\lVert q \rVert < 1$, `ramanujanQ q = eisensteinSeriesDisk 2 q`. -/
theorem ramanujanQ_eq_eisensteinSeriesDisk {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanQ q = eisensteinSeriesDisk 2 q := by
  rw [ramanujanQ_def]; exact (eisensteinSeriesDisk_eq_cuspFunction (k := 2) (by decide) hq).symm

/-- For $\lVert q \rVert < 1$, `ramanujanR q = eisensteinSeriesDisk 3 q`. -/
theorem ramanujanR_eq_eisensteinSeriesDisk {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanR q = eisensteinSeriesDisk 3 q := by
  rw [ramanujanR_def]; exact (eisensteinSeriesDisk_eq_cuspFunction (k := 3) (by decide) hq).symm

/-- For $\lVert q \rVert < 1$, $Q(q) = 1 + 240 \sum_{n=1}^{\infty} \sigma_3(n) q^n$. -/
theorem ramanujanQ_eq_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanQ q = 1 + 240 * ∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℂ) * q ^ (n : ℕ) := by
  rw [ramanujanQ_eq_eisensteinSeriesDisk hq, eisensteinSeriesDisk_two_eq_tsum]

/-- For $\lVert q \rVert < 1$, $R(q) = 1 - 504 \sum_{n=1}^{\infty} \sigma_5(n) q^n$. -/
theorem ramanujanR_eq_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanR q = 1 - 504 * ∑' n : ℕ+, (ArithmeticFunction.sigma 5 n : ℂ) * q ^ (n : ℕ) := by
  rw [ramanujanR_eq_eisensteinSeriesDisk hq, eisensteinSeriesDisk_three_eq_tsum]

/-- Convergent $q$-series expansion of `ramanujanP` on $\lVert q \rVert < 1$. -/
theorem hasSum_ramanujanP {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (if n = 0 then (1 : ℂ) else -24 * ArithmeticFunction.sigma 1 n) * q ^ n)
      (ramanujanP q) := by
  rw [ramanujanP_eq_eisensteinSeriesDisk hq]
  refine (hasSum_eisensteinSeriesDisk 1 hq).congr_fun fun n ↦ ?_
  split_ifs
  · rfl
  · rw [Nat.cast_one, mul_one, show 2 * 1 - 1 = 1 by decide, bernoulli_two]; norm_num

/-- Convergent $q$-series expansion of `ramanujanQ` on $\lVert q \rVert < 1$. -/
theorem hasSum_ramanujanQ {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun n : ℕ ↦ (if n = 0 then (1 : ℂ) else 240 * ArithmeticFunction.sigma 3 n) * q ^ n)
      (ramanujanQ q) := by
  rw [ramanujanQ_eq_eisensteinSeriesDisk hq]
  refine (hasSum_eisensteinSeriesDisk 2 hq).congr_fun fun n ↦ ?_
  split_ifs
  · rfl
  · rw [show 2 * 2 - 1 = 3 by decide, bernoulli_four_eq]; norm_num

/-- Convergent $q$-series expansion of `ramanujanR` on $\lVert q \rVert < 1$. -/
theorem hasSum_ramanujanR {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun n : ℕ ↦ (if n = 0 then (1 : ℂ) else -504 * ArithmeticFunction.sigma 5 n) * q ^ n)
      (ramanujanR q) := by
  rw [ramanujanR_eq_eisensteinSeriesDisk hq]
  refine (hasSum_eisensteinSeriesDisk 3 hq).congr_fun fun n ↦ ?_
  split_ifs
  · rfl
  · rw [show 2 * 3 - 1 = 5 by decide, bernoulli_six_eq]; norm_num

/-- `ramanujanP` is complex analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_ramanujanP : AnalyticOnNhd ℂ ramanujanP (Metric.ball (0 : ℂ) 1) := by
  exact analyticOnNhd_cuspFunction_E₂

/-- `ramanujanQ` is complex analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_ramanujanQ : AnalyticOnNhd ℂ ramanujanQ (Metric.ball (0 : ℂ) 1) := by
  exact analyticOnNhd_cuspFunction_E₄

/-- `ramanujanR` is complex analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_ramanujanR : AnalyticOnNhd ℂ ramanujanR (Metric.ball (0 : ℂ) 1) := by
  exact analyticOnNhd_cuspFunction_E₆

/-- For $k \ge 1$, `eisensteinSeriesDisk k` is complex analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_eisensteinSeriesDisk {k : ℕ} (hk : 1 ≤ k) :
    AnalyticOnNhd ℂ (eisensteinSeriesDisk k) (Metric.ball (0 : ℂ) 1) := by
  intro q hq
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine (analyticOnNhd_ramanujanP q hq).congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hq] with w hw
    exact ramanujanP_eq_eisensteinSeriesDisk (mem_ball_zero_iff.mp hw)
  · have hcusp : AnalyticOnNhd ℂ
        (UpperHalfPlane.cuspFunction 1 (ModularForm.E (k := 2 * k) (by omega)))
        (Metric.ball (0 : ℂ) 1) :=
      ModularFormClass.analyticOnNhd_cuspFunction_ball_one _ one_mem_strictPeriods_SL
    refine (hcusp q hq).congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hq] with w hw
    exact (eisensteinSeriesDisk_eq_cuspFunction hk2 (mem_ball_zero_iff.mp hw)).symm

/-- `ramanujanP` is differentiable at every point with $\lVert q \rVert < 1$. -/
theorem differentiableAt_ramanujanP {q : ℂ} (hq : ‖q‖ < 1) : DifferentiableAt ℂ ramanujanP q :=
  (analyticOnNhd_ramanujanP q (mem_ball_zero_iff.mpr hq)).differentiableAt

/-- `ramanujanQ` is differentiable at every point with $\lVert q \rVert < 1$. -/
theorem differentiableAt_ramanujanQ {q : ℂ} (hq : ‖q‖ < 1) : DifferentiableAt ℂ ramanujanQ q :=
  (analyticOnNhd_ramanujanQ q (mem_ball_zero_iff.mpr hq)).differentiableAt

/-- `ramanujanR` is differentiable at every point with $\lVert q \rVert < 1$. -/
theorem differentiableAt_ramanujanR {q : ℂ} (hq : ‖q‖ < 1) : DifferentiableAt ℂ ramanujanR q :=
  (analyticOnNhd_ramanujanR q (mem_ball_zero_iff.mpr hq)).differentiableAt

/-! ### 2. Elliptic Parametrization and Ramanujan's Differential Equations (Fact `\label{f0}`) -/

/-- Elliptic-modulus evaluation of $P$ on `ModularForm.ellipticDomain`:
$P(q(x)) = (1 - 5x) z(x)^2 + 12 x (1 - x) z(x) z'(x)$. -/
theorem ramanujanP_ellipticNome {x : ℂ} (hx : x ∈ ellipticDomain) :
    ramanujanP (ellipticNome x) =
      (1 - 5 * x) * ellipticScale x ^ 2 +
        12 * x * (1 - x) * ellipticScale x * deriv ellipticScale x := by
  rw [← qParam_one_ellipticTau hx, ramanujanP_qParam, E₂_ellipticTau hx]

/-- Elliptic-modulus evaluation of $Q$ on `ModularForm.ellipticDomain`:
$Q(q(x)) = z(x)^4 (1 + 14 x + x^2)$. -/
theorem ramanujanQ_ellipticNome {x : ℂ} (hx : x ∈ ellipticDomain) :
    ramanujanQ (ellipticNome x) = ellipticScale x ^ 4 * (1 + 14 * x + x ^ 2) := by
  rw [← qParam_one_ellipticTau hx, ramanujanQ_qParam, E₄_ellipticTau hx]

/-- Elliptic-modulus evaluation of $R$ on `ModularForm.ellipticDomain`:
$R(q(x)) = z(x)^6 (1 + x) (1 - 34 x + x^2)$. -/
theorem ramanujanR_ellipticNome {x : ℂ} (hx : x ∈ ellipticDomain) :
    ramanujanR (ellipticNome x) = ellipticScale x ^ 6 * (1 + x) * (1 - 34 * x + x ^ 2) := by
  rw [← qParam_one_ellipticTau hx, ramanujanR_qParam, E₆_ellipticTau hx]

private lemma cuspFunction_one_mul_deriv {f : ℍ → ℂ} (hfper : Function.Periodic (f ∘ ofComplex) 1)
    (hfhol : MDiff f) {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    let τ : ℍ :=
      ⟨Function.Periodic.invQParam 1 q,
        Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0⟩
    q * deriv (UpperHalfPlane.cuspFunction 1 f) q =
      Derivative.normalizedDerivOfComplex f τ ∧ Function.Periodic.qParam 1 (τ : ℂ) = q := by
  set τ : ℍ := ⟨Function.Periodic.invQParam 1 q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0⟩
  have hqτ : Function.Periodic.qParam 1 (τ : ℂ) = q := qParam_one_invQParam hq hq0
  exact ⟨by rw [← hqτ]; exact UpperHalfPlane.deriv_cuspFunction_qParam hfper (hfhol τ), hqτ⟩

/-- **Ramanujan's first differential equation** on $\lVert q \rVert < 1$:
$q P'(q) = (P(q)^2 - Q(q)) / 12$. -/
theorem mul_deriv_ramanujanP {q : ℂ} (hq : ‖q‖ < 1) :
    q * deriv ramanujanP q = (ramanujanP q ^ 2 - ramanujanQ q) / 12 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · obtain ⟨hderiv, hqτ⟩ :=
      cuspFunction_one_mul_deriv EisensteinSeries.E2_periodic E2_mdifferentiable hq hq0
    set τ : ℍ := ⟨Function.Periodic.invQParam 1 q,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0⟩
    have hderiv' : q * deriv ramanujanP q =
        Derivative.normalizedDerivOfComplex EisensteinSeries.E2 τ := by
      rw [show ramanujanP = UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2 from
        funext ramanujanP_def]
      exact hderiv
    have hram := congrFun Derivative.normalizedDerivOfComplex_E₂ τ
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, smul_eq_mul] at hram
    rw [hderiv', hram, ← ramanujanP_qParam τ, ← ramanujanQ_qParam τ, hqτ]; ring

/-- **Ramanujan's second differential equation** on $\lVert q \rVert < 1$:
$q Q'(q) = (P(q) Q(q) - R(q)) / 3$. -/
theorem mul_deriv_ramanujanQ {q : ℂ} (hq : ‖q‖ < 1) :
    q * deriv ramanujanQ q = (ramanujanP q * ramanujanQ q - ramanujanR q) / 3 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · obtain ⟨hderiv, hqτ⟩ := cuspFunction_one_mul_deriv
      (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL) E₄.holo' hq hq0
    set τ : ℍ := ⟨Function.Periodic.invQParam 1 q,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0⟩
    have hderiv' : q * deriv ramanujanQ q = Derivative.normalizedDerivOfComplex E₄ τ := by
      rw [show ramanujanQ = UpperHalfPlane.cuspFunction 1 E₄ from funext ramanujanQ_def]
      exact hderiv
    have hram := congrFun Derivative.normalizedDerivOfComplex_E₄ τ
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul] at hram
    rw [hderiv', hram, ← ramanujanP_qParam τ, ← ramanujanQ_qParam τ, ← ramanujanR_qParam τ, hqτ]
    ring

/-- **Ramanujan's third differential equation** on $\lVert q \rVert < 1$:
$q R'(q) = (P(q) R(q) - Q(q)^2) / 2$. -/
theorem mul_deriv_ramanujanR {q : ℂ} (hq : ‖q‖ < 1) :
    q * deriv ramanujanR q = (ramanujanP q * ramanujanR q - ramanujanQ q ^ 2) / 2 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · obtain ⟨hderiv, hqτ⟩ := cuspFunction_one_mul_deriv
      (SlashInvariantFormClass.periodic_comp_ofComplex E₆ one_mem_strictPeriods_SL) E₆.holo' hq hq0
    set τ : ℍ := ⟨Function.Periodic.invQParam 1 q,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0⟩
    have hderiv' : q * deriv ramanujanR q = Derivative.normalizedDerivOfComplex E₆ τ := by
      rw [show ramanujanR = UpperHalfPlane.cuspFunction 1 E₆ from funext ramanujanR_def]
      exact hderiv
    have hram := congrFun Derivative.normalizedDerivOfComplex_E₆ τ
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul] at hram
    rw [hderiv', hram, ← ramanujanP_qParam τ, ← ramanujanQ_qParam τ, ← ramanujanR_qParam τ, hqτ]
    ring

/-! ### 3. Section 1.3 Theta Bridges -/

section ThetaBridges

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Positive-index infinite product form $(q; q)_\infty = \prod_{n=1}^{\infty} (1 - q^n)$ for
$\lVert q \rVert < 1$ over any complete normed field `𝕜`. -/
theorem qPochhammerInf_self_eq_tprod_pnat {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q = ∏' n : ℕ+, (1 - q ^ (n : ℕ)) := by
  rw [qPochhammerInf_self_eq_tprod hq,
    ← tprod_pnat_eq_tprod_succ (f := fun n : ℕ ↦ 1 - q ^ n)]

/-- Positive-index theta expansion $\varphi(q) = 1 + 2 \sum_{k=1}^{\infty} q^{k^2}$ for
$\lVert q \rVert < 1$ over any complete normed field `𝕜`. -/
theorem thetaPhi_eq_one_add_two_mul_tsum_pnat {q : 𝕜} (hq : ‖q‖ < 1) :
    thetaPhi q = 1 + 2 * ∑' k : ℕ+, q ^ ((k : ℕ) ^ 2) := by
  rw [thetaPhi_eq_one_add_two_mul_tsum hq,
    ← tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ q ^ (k ^ 2))]

/-- Euler's $q$-series identity $f(-q, -q^2) = (q; q)_\infty$ for $\lVert q \rVert < 1$ over any
complete normed field `𝕜`. -/
theorem ramanujanTheta_neg_self_neg_sq {q : 𝕜} (hq : ‖q‖ < 1) :
    ramanujanTheta (-q) (-q ^ 2) = TauCeti.qPochhammerInf q q := by
  by_cases hq0 : q = 0
  · subst hq0; simp
  · have hq3 : ‖(-q) * (-q ^ 2)‖ < 1 := by
      rw [show (-q) * (-q ^ 2) = q ^ 3 by ring, norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
    have hcube := QCalculus.qPochhammerInf_eq_mul_cube q hq
    rw [show q * q = q ^ 2 by ring, show q * q ^ 2 = q ^ 3 by ring] at hcube
    rw [ramanujanTheta_eq_qPochhammerInf hq3 (neg_ne_zero.mpr hq0)
        (neg_ne_zero.mpr (pow_ne_zero 2 hq0)),
      show (-q) * (-q ^ 2) = q ^ 3 by ring, neg_neg, neg_neg, ← hcube]

/-- Infinite-product form $f(-q, -q^2) = \prod_{n=1}^{\infty} (1 - q^n)$ for $\lVert q \rVert < 1$
over any complete normed field `𝕜`. -/
theorem ramanujanTheta_neg_self_neg_sq_eq_tprod {q : 𝕜} (hq : ‖q‖ < 1) :
    ramanujanTheta (-q) (-q ^ 2) = ∏' n : ℕ+, (1 - q ^ (n : ℕ)) := by
  rw [ramanujanTheta_neg_self_neg_sq hq, qPochhammerInf_self_eq_tprod_pnat hq]

end ThetaBridges

end Papers.arxiv_2304_13978

end
