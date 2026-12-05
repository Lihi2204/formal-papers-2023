/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar F. Bandtlow, Wolfram Just, Julia
   Slipantschuk, "EDMD for expanding circle maps and their complex perturbations",
   arXiv:2308.01467, https://arxiv.org/abs/2308.01467, DOI:
   https://doi.org/10.1016/j.acha.2024.101690. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_01467.ExpansiveMaps
public import Papers.arxiv_2308_01467.MatrixSpectrum

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2308.01467`

This module formalizes compiling counterexamples on canonical carriers satisfying the standing
hypotheses of O. F. Bandtlow, W. Just, and J. Slipantschuk, *EDMD for expanding circle maps
and their complex perturbations* (`arXiv:2308.01467`,
`mistwon_final.tex`) for four discrepancies in the compiled source:

1. **Missing $\sqrt{2}$ factor in the quadrature error bound (`\label{lem4}`, line 704)**:
   the printed estimate omits a factor of $\sqrt{2}$ from the two-sided tail sum over
   $\mathbb{Z} \setminus \{0\}$. For $\rho = 1/2$, $\alpha = 0$, and every $m \ge 1$, the
   symmetric Hardy-space test function $f(z) = z^m + z^{-m} \in H^2(A_{1/2})$ satisfies
   `‖f‖ / √(1 - (1/2)^2) * (1/2)^m < ‖L(f) - L_m(f)‖`.
2. **Missing interior nonvanishing on $A_{r_1}$ (`defn` lines 467--482, `\label{lem:me}`,
   `\label{cor:HS}`, `\label{lem5}`)**:
   holomorphic expansivity requires only boundary modulus separation on $|z| = r_1$ and
   $|z| = r_1^{-1}$, permitting interior zeros inside $A_{r_1}$. The polynomial
   `τ(z) = z^3 (z - 99/100) (z - 101/100)` is holomorphically $(3/10, 1/100)$-expansive on
   $A_{1/2}$ and nonvanishing on $\mathbb{T}$, yet the $(k = -1, l = 0)$ matrix entry of
   $C_\tau$ on $H^2(A_{9/20}^c)$ exceeds both the entry bound of `\label{lem:me}` and the
   Hilbert--Schmidt bound of `\label{cor:HS}` via Cauchy residues; similarly
   `τ₂(z) = z^3 (z - 1)` is holomorphically $(1/4, 1/25)$-expansive on $A_{1/2}$ with a pole of
   `testFn τ₂ (-1) 0` at $z = 1 \in A_{1/2} \cap \mathbb{T}$, violating `\label{lem5}` line 774.
3. **Missing boundary nonvanishing in the sup/inf criterion (Remark, lines 495--501)**:
   `τ₃(z) = z^3 (z - 1/2)` is entire and satisfies
   `sup_{|z|=1/2} |τ₃(z)| < 1/2` and `2 < inf_{|z|=2} |τ₃(z)|`, yet vanishes at $z = 1/2$ and
   therefore fails holomorphic $(r_2, r_3)$-expansivity on $A_{1/2}$ for all $r_2, r_3$.
4. **Equal-spectra step in the convergence proof (Theorem, line 888)**:
   for any map $\tau$, $r > 0$, $m \ge 1$, and $\alpha \in \mathbb{R}$, at truncation order $n = 1$
   the $1 \times 1$ matrix `edmdMatrix τ m α 1` equals the identity `(1)` so $0$ is not in its
   spectrum, whereas `edmdApproxOp hr0 τ m α 1` is a finite-rank operator on the
   infinite-dimensional space $H^2(A_r^c)$ and always contains $0$ in its spectrum.

## Main declarations

* `quadrature_counterexample_missing_sqrt2`, `quadrature_counterexample_missing_sqrt2_one`.
* `nonvanishingCounterexampleMap`, `nonvanishingCounterexampleMap_def`,
  `nonvanishing_counterexample_map_expansive`, `continuousOn_nonvanishingCounterexample_inv`,
  `nonvanishingCounterexampleImage`, `nonvanishingCounterexampleImage_def`,
  `nonvanishing_counterexample_lem_me`, `nonvanishing_counterexample_cor_HS`.
* `circleZeroCounterexampleMap`, `circleZeroCounterexampleMap_def`,
  `nonvanishing_counterexample_lem5`, `not_exists_hardy_eq_testFn_circleZero`.
* `boundaryZeroCounterexampleMap`, `boundaryZeroCounterexampleMap_def`,
  `remark_sufficient_criterion_counterexample`.
* `spec_edmdMatrix_ne_spec_edmdApproxOp_at_one`, `spec_edmdMatrix_ne_spec_edmdApproxOp`,
  `spec_edmdMatrix_ne_spec_edmdApproxOp_sq`.

## Source correspondence

In `mistwon_final.tex`:
* `\label{lem4}` (lines 698--742): `quadrature_counterexample_missing_sqrt2`,
  `quadrature_counterexample_missing_sqrt2_one`.
* Definition (`defn`, lines 467--482), `\label{lem:me}` (lines 544--552), `\label{cor:HS}`
  (lines 600--608), and `\label{lem5}` (lines 755--792):
  `nonvanishing_counterexample_map_expansive`, `nonvanishing_counterexample_lem_me`,
  `nonvanishing_counterexample_cor_HS`, `nonvanishing_counterexample_lem5`,
  `not_exists_hardy_eq_testFn_circleZero`.
* Remark (1) (`remark`, lines 492--504): `remark_sufficient_criterion_counterexample`.
* Proof of `\label{thm:main2}` (line 888): `spec_edmdMatrix_ne_spec_edmdApproxOp_at_one`,
  `spec_edmdMatrix_ne_spec_edmdApproxOp`, `spec_edmdMatrix_ne_spec_edmdApproxOp_sq`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology InnerProductSpace
open scoped Real

namespace Papers.arxiv_2308_01467

/-! ### 1. Missing $\sqrt{2}$ Factor in the Quadrature Error Bound -/

section QuadratureErratum

/-- Counterexample to the printed quadrature error bound without the $\sqrt{2}$ factor:
at $\rho = 1 / 2$ and $\alpha = 0$, for every positive integer $m$ (`0 < m`), the element
`f := AnnulusHardySpace.monomial (1 / 2) m + AnnulusHardySpace.monomial (1 / 2) (-m)`
in `AnnulusHardySpace (1 / 2)` satisfies
`‖f‖ / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ m < ‖L(f) - L_m(f)‖`. -/
theorem quadrature_counterexample_missing_sqrt2 (m : ℕ) (hm : 0 < m) :
    let f : Complex.AnnulusHardySpace (1 / 2) :=
      Complex.AnnulusHardySpace.monomial (1 / 2) (m : ℤ) +
        Complex.AnnulusHardySpace.monomial (1 / 2) (-(m : ℤ))
    ‖f‖ / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ m <
      ‖Complex.AnnulusHardySpace.unitCircleMeanCLM (by norm_num) (by norm_num) f -
        Complex.AnnulusHardySpace.quadratureFunctionalCLM
          (by norm_num) (by norm_num) m hm 0 f‖ := by
  intro f
  have hr0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hm_ne_int : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm.ne'
  have hneg_ne : -(m : ℤ) ≠ 0 := neg_ne_zero.mpr hm_ne_int
  have hL : Complex.AnnulusHardySpace.unitCircleMeanCLM hr0 hr1 f = 0 := by
    dsimp only [f]
    rw [Complex.AnnulusHardySpace.unitCircleMeanCLM_eq_laurentCoeff_zero,
      Complex.AnnulusHardySpace.laurentCoeff_add,
      Complex.AnnulusHardySpace.laurentCoeff_monomial hr0 hr1,
      Complex.AnnulusHardySpace.laurentCoeff_monomial hr0 hr1]
    simp [hm_ne_int.symm, hneg_ne.symm]
  have hLm : Complex.AnnulusHardySpace.quadratureFunctionalCLM hr0 hr1 m hm 0 f = 2 := by
    rw [Complex.AnnulusHardySpace.quadratureFunctionalCLM_apply]
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hsum :
        (∑ l ∈ Finset.range m,
          f (Complex.exp (((2 * Real.pi * (l : ℝ) / (m : ℝ) + 0 : ℝ) : ℂ) * Complex.I))) =
          ∑ _l ∈ Finset.range m, (2 : ℂ) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      set z : ℂ := Complex.exp (((2 * Real.pi * (l : ℝ) / (m : ℝ) + 0 : ℝ) : ℂ) * Complex.I)
      have hz_mem : z ∈ Complex.openAnnulus (1 / 2) (1 / 2)⁻¹ := by
        rw [Complex.mem_openAnnulus, Complex.norm_exp_ofReal_mul_I]
        norm_num
      have hzm : z ^ (m : ℤ) = 1 := by
        rw [zpow_natCast]
        dsimp only [z]
        rw [← Complex.exp_nat_mul]
        have harg : (m : ℂ) *
            (((2 * Real.pi * (l : ℝ) / (m : ℝ) + 0 : ℝ) : ℂ) * Complex.I) =
            ((l : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [hmC]; ring
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      have hzneg : z ^ (-(m : ℤ)) = 1 := by rw [zpow_neg, hzm, inv_one]
      dsimp only [f]
      rw [Complex.AnnulusHardySpace.add_apply,
        Complex.AnnulusHardySpace.monomial_apply_of_mem _ hz_mem,
        Complex.AnnulusHardySpace.monomial_apply_of_mem _ hz_mem, hzm, hzneg]
      norm_num
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hmC, one_mul]
  have hdiff :
      ‖Complex.AnnulusHardySpace.unitCircleMeanCLM hr0 hr1 f -
          Complex.AnnulusHardySpace.quadratureFunctionalCLM hr0 hr1 m hm 0 f‖ = 2 := by
    rw [hL, hLm, zero_sub, norm_neg, Complex.norm_ofNat]
  rw [hdiff]
  have hinner :
      ⟪Complex.AnnulusHardySpace.monomial (1 / 2) (m : ℤ),
        Complex.AnnulusHardySpace.monomial (1 / 2) (-(m : ℤ))⟫_ℂ = 0 := by
    rw [Complex.AnnulusHardySpace.inner_monomial_monomial hr0 hr1]
    have hne : (m : ℤ) ≠ -(m : ℤ) := by omega
    simp [hne]
  have hnorm_sq : ‖f‖ ^ 2 = 2 * Complex.annulusWeight (1 / 2) (m : ℤ) := by
    dsimp only [f]
    rw [norm_add_sq (𝕜 := ℂ), hinner, map_zero, mul_zero, add_zero,
      Complex.AnnulusHardySpace.norm_sq_monomial hr0 hr1,
      Complex.AnnulusHardySpace.norm_sq_monomial hr0 hr1,
      Complex.annulusWeight_neg, two_mul]
  have hwt : Complex.annulusWeight (1 / 2) (m : ℤ) =
      (1 / 2 : ℝ) ^ (2 * m) + (2 : ℝ) ^ (2 * m) := by
    rw [Complex.annulusWeight_def]
    have hexp : (2 * (m : ℤ) : ℤ) = ((2 * m : ℕ) : ℤ) := by push_cast; ring
    rw [hexp, zpow_natCast, show (1 / 2 : ℝ)⁻¹ = (2 : ℝ) by norm_num, zpow_natCast]
  have hpow_le : (1 / 2 : ℝ) ^ (4 * m) ≤ 1 / 16 := by
    have hle : (1 / 2 : ℝ) ^ (4 * m) ≤ (1 / 2 : ℝ) ^ 4 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact hle.trans_eq (by norm_num)
  have hsq_lt : (‖f‖ / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ m) ^ 2 < 2 ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), hnorm_sq, hwt]
    have hmul : (2 : ℝ) ^ (2 * m) * ((1 / 2 : ℝ) ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm m 2, ← mul_pow]; norm_num
    have hpow4 : (1 / 2 : ℝ) ^ (2 * m) * ((1 / 2 : ℝ) ^ m) ^ 2 = (1 / 2 : ℝ) ^ (4 * m) := by
      rw [← pow_mul, mul_comm m 2, ← pow_add]; congr 1; ring
    have hexpand :
        2 * ((1 / 2 : ℝ) ^ (2 * m) + (2 : ℝ) ^ (2 * m)) / (1 - (1 / 2 : ℝ) ^ 2) *
            ((1 / 2 : ℝ) ^ m) ^ 2 =
          (8 / 3 : ℝ) * ((1 / 2 : ℝ) ^ (4 * m) + 1) := by
      calc
        2 * ((1 / 2 : ℝ) ^ (2 * m) + (2 : ℝ) ^ (2 * m)) / (1 - (1 / 2 : ℝ) ^ 2) *
              ((1 / 2 : ℝ) ^ m) ^ 2
            = (8 / 3 : ℝ) *
                ((1 / 2 : ℝ) ^ (2 * m) * ((1 / 2 : ℝ) ^ m) ^ 2 +
                  (2 : ℝ) ^ (2 * m) * ((1 / 2 : ℝ) ^ m) ^ 2) := by ring
        _ = (8 / 3 : ℝ) * ((1 / 2 : ℝ) ^ (4 * m) + 1) := by rw [hpow4, hmul]
    rw [hexpand]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq_lt

/-- Specialization of `quadrature_counterexample_missing_sqrt2` at `m = 1`, showing explicitly that
`‖f‖ / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ 1 < ‖L(f) - L_1(f)‖`. -/
theorem quadrature_counterexample_missing_sqrt2_one :
    let f : Complex.AnnulusHardySpace (1 / 2) :=
      Complex.AnnulusHardySpace.monomial (1 / 2) 1 +
        Complex.AnnulusHardySpace.monomial (1 / 2) (-1)
    ‖f‖ / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ 1 <
      ‖Complex.AnnulusHardySpace.unitCircleMeanCLM (by norm_num) (by norm_num) f -
        Complex.AnnulusHardySpace.quadratureFunctionalCLM
          (by norm_num) (by norm_num) 1 (by norm_num) 0 f‖ :=
  quadrature_counterexample_missing_sqrt2 1 (by norm_num)

end QuadratureErratum

/-! ### 2. Missing Interior Nonvanishing on $A_{r_1}$ -/

section InteriorZerosErratum

private lemma norm_sub_ofReal_bounds (z : ℂ) {a : ℝ} (ha : 0 ≤ a) :
    |‖z‖ - a| ≤ ‖z - (a : ℂ)‖ ∧ ‖z - (a : ℂ)‖ ≤ ‖z‖ + a := by
  have hna : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha]
  refine ⟨abs_sub_le_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · simpa only [hna] using norm_sub_norm_le z (a : ℂ)
  · simpa only [hna, norm_sub_rev z (a : ℂ)] using norm_sub_norm_le (a : ℂ) z
  · simpa only [hna] using norm_sub_le z (a : ℂ)

/-- Holomorphically $(3/10, 1/100)$-expansive polynomial on $A_{1/2}$ that vanishes inside
$A_{1/2}$ at $z = 99/100$ and $z = 101/100$ while staying nonzero on `Metric.sphere 0 1`:
`τ(z) = z ^ 3 * (z - 99 / 100) * (z - 101 / 100)`. -/
def nonvanishingCounterexampleMap (z : ℂ) : ℂ :=
  z ^ 3 * (z - 99 / 100) * (z - 101 / 100)

/-- Definitional unfolding of `nonvanishingCounterexampleMap`. -/
theorem nonvanishingCounterexampleMap_def (z : ℂ) :
    nonvanishingCounterexampleMap z = z ^ 3 * (z - 99 / 100) * (z - 101 / 100) := rfl

@[simp]
theorem nonvanishingCounterexampleMap_apply (z : ℂ) :
    nonvanishingCounterexampleMap z = z ^ 3 * (z - 99 / 100) * (z - 101 / 100) := rfl

/-- The polynomial `nonvanishingCounterexampleMap` satisfies `IsHolomorphicallyExpansive` with
radii $r_1 = 1/2$, $r_2 = 3/10$, $r_3 = 1/100$ and is nonzero everywhere on the unit circle. -/
theorem nonvanishing_counterexample_map_expansive :
    IsHolomorphicallyExpansive nonvanishingCounterexampleMap (1 / 2) (3 / 10) (1 / 100) ∧
      ∀ z ∈ Metric.sphere (0 : ℂ) 1, nonvanishingCounterexampleMap z ≠ 0 := by
  have han : AnalyticOnNhd ℂ nonvanishingCounterexampleMap
      (Complex.closedAnnulus (1 / 2) (1 / 2)⁻¹) := by
    intro z _
    change AnalyticAt ℂ (fun w : ℂ ↦ w ^ 3 * (w - 99 / 100) * (w - 101 / 100)) z
    fun_prop
  have hc99 : ((99 / 100 : ℝ) : ℂ) = 99 / 100 := by push_cast; rfl
  have hc101 : ((101 / 100 : ℝ) : ℂ) = 101 / 100 := by push_cast; rfl
  have hnorm_eq : ∀ z : ℂ,
      ‖nonvanishingCounterexampleMap z‖ =
        ‖z‖ ^ 3 * ‖z - 99 / 100‖ * ‖z - 101 / 100‖ := fun z ↦ by
    rw [nonvanishingCounterexampleMap_apply, norm_mul, norm_mul, norm_pow]
  have hbd_in : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 2 : ℝ),
      (1 / 100 : ℝ) < ‖nonvanishingCounterexampleMap z‖ ∧
        ‖nonvanishingCounterexampleMap z‖ < (3 / 10 : ℝ) := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have h1 := norm_sub_ofReal_bounds z (a := 99 / 100) (by norm_num)
    have h2 := norm_sub_ofReal_bounds z (a := 101 / 100) (by norm_num)
    rw [hz, hc99] at h1
    rw [hz, hc101] at h2
    have h1_lo : (49 / 100 : ℝ) ≤ ‖z - 99 / 100‖ := by
      have hp : |(1 / 2 : ℝ) - 99 / 100| = 49 / 100 := by norm_num
      linarith [h1.1]
    have h1_hi : ‖z - 99 / 100‖ ≤ 149 / 100 := by linarith [h1.2]
    have h2_lo : (51 / 100 : ℝ) ≤ ‖z - 101 / 100‖ := by
      have hp : |(1 / 2 : ℝ) - 101 / 100| = 51 / 100 := by norm_num
      linarith [h2.1]
    have h2_hi : ‖z - 101 / 100‖ ≤ 151 / 100 := by linarith [h2.2]
    rw [hnorm_eq, hz]
    exact ⟨by nlinarith, by nlinarith⟩
  have hbd_out : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 2 : ℝ)⁻¹,
      (3 / 10 : ℝ)⁻¹ < ‖nonvanishingCounterexampleMap z‖ ∧
        ‖nonvanishingCounterexampleMap z‖ < (1 / 100 : ℝ)⁻¹ := by
    intro z hz
    rw [mem_sphere_zero_iff_norm, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at hz
    have h1 := norm_sub_ofReal_bounds z (a := 99 / 100) (by norm_num)
    have h2 := norm_sub_ofReal_bounds z (a := 101 / 100) (by norm_num)
    rw [hz, hc99] at h1
    rw [hz, hc101] at h2
    have h1_lo : (101 / 100 : ℝ) ≤ ‖z - 99 / 100‖ := by
      have hp : |(2 : ℝ) - 99 / 100| = 101 / 100 := by norm_num
      linarith [h1.1]
    have h1_hi : ‖z - 99 / 100‖ ≤ 299 / 100 := by linarith [h1.2]
    have h2_lo : (99 / 100 : ℝ) ≤ ‖z - 101 / 100‖ := by
      have hp : |(2 : ℝ) - 101 / 100| = 99 / 100 := by norm_num
      linarith [h2.1]
    have h2_hi : ‖z - 101 / 100‖ ≤ 301 / 100 := by linarith [h2.2]
    rw [hnorm_eq, hz]
    refine ⟨?_, ?_⟩
    · rw [show (3 / 10 : ℝ)⁻¹ = 10 / 3 by norm_num]; nlinarith
    · rw [show (1 / 100 : ℝ)⁻¹ = 100 by norm_num]; nlinarith
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, han, Or.inl ⟨hbd_in, hbd_out⟩⟩,
    fun z hz ↦ ?_⟩
  rw [mem_sphere_zero_iff_norm] at hz
  have h1 := norm_sub_ofReal_bounds z (a := 99 / 100) (by norm_num)
  have h2 := norm_sub_ofReal_bounds z (a := 101 / 100) (by norm_num)
  rw [hz, hc99] at h1
  rw [hz, hc101] at h2
  have h1_lo : (1 / 100 : ℝ) ≤ ‖z - 99 / 100‖ := by
    have hp : |(1 : ℝ) - 99 / 100| = 1 / 100 := by norm_num
    linarith [h1.1]
  have h2_lo : (1 / 100 : ℝ) ≤ ‖z - 101 / 100‖ := by
    have hp : |(1 : ℝ) - 101 / 100| = 1 / 100 := by norm_num
    linarith [h2.1]
  refine norm_pos_iff.mp ?_
  rw [hnorm_eq, hz]
  nlinarith

/-- Continuity of `z ↦ ((9 / 20 : ℝ) : ℂ)⁻¹ * nonvanishingCounterexampleMap z ^ (-1 : ℤ)` on
`Metric.sphere 0 1`. -/
theorem continuousOn_nonvanishingCounterexample_inv :
    ContinuousOn
      (fun z : ℂ ↦ ((9 / 20 : ℝ) : ℂ)⁻¹ * nonvanishingCounterexampleMap z ^ (-1 : ℤ))
      (Metric.sphere (0 : ℂ) 1) := by
  have hcont : Continuous nonvanishingCounterexampleMap := by
    change Continuous (fun z : ℂ ↦ z ^ 3 * (z - 99 / 100) * (z - 101 / 100))
    fun_prop
  refine continuousOn_const.mul (hcont.continuousOn.zpow₀ (-1 : ℤ) fun z hz ↦ ?_)
  exact Or.inl (nonvanishing_counterexample_map_expansive.2 z hz)

/-- The image of $e_{-1}^c$ under $C_\tau$ in `AnnulusDualHardySpace (9 / 20)` for
`τ = nonvanishingCounterexampleMap`, represented on the unit circle by `(9 / 20)⁻¹ * τ(z)⁻¹`. -/
def nonvanishingCounterexampleImage : Complex.AnnulusDualHardySpace (9 / 20) :=
  Complex.AnnulusDualHardySpace.ofCircleFun (by norm_num) (by norm_num)
    (fun z ↦ ((9 / 20 : ℝ) : ℂ)⁻¹ * nonvanishingCounterexampleMap z ^ (-1 : ℤ))
    continuousOn_nonvanishingCounterexample_inv

/-- Definitional unfolding of `nonvanishingCounterexampleImage`. -/
theorem nonvanishingCounterexampleImage_def :
    nonvanishingCounterexampleImage =
      Complex.AnnulusDualHardySpace.ofCircleFun (by norm_num) (by norm_num)
        (fun z ↦ ((9 / 20 : ℝ) : ℂ)⁻¹ * nonvanishingCounterexampleMap z ^ (-1 : ℤ))
        continuousOn_nonvanishingCounterexample_inv := rfl

private lemma circleLaurentCoeff_f2_eq_zero :
    TauCeti.circleLaurentCoeff (fun z : ℂ ↦ (z ^ 3 * (z - 99 / 100))⁻¹) 0 1 0 = 0 := by
  let f₂ : ℂ → ℂ := fun z ↦ (z ^ 3 * (z - 99 / 100))⁻¹
  have hc99 : ((99 / 100 : ℝ) : ℂ) = 99 / 100 := by push_cast; rfl
  have hne : ∀ {R : ℝ}, 1 ≤ R → ∀ z : ℂ, R ≤ ‖z‖ → z ^ 3 * (z - 99 / 100) ≠ 0 := by
    intro R hR z hz
    have hz_pos : 0 < ‖z‖ := by linarith
    have hsub : (1 / 100 : ℝ) ≤ ‖z - 99 / 100‖ := by
      have h1 := (norm_sub_ofReal_bounds z (a := 99 / 100) (by norm_num)).1
      rw [hc99] at h1
      have hp : 1 / 100 ≤ |‖z‖ - 99 / 100| := by
        rw [abs_of_nonneg (by linarith)]; linarith
      exact hp.trans h1
    refine mul_ne_zero (pow_ne_zero 3 (norm_pos_iff.mp hz_pos)) ?_
    exact norm_pos_iff.mp (by linarith)
  have hnorm_le : ∀ ε : ℝ, 0 < ε → ‖TauCeti.circleLaurentCoeff f₂ 0 1 0‖ ≤ ε := by
    intro ε hε
    let R : ℝ := max 2 ε⁻¹
    have hR2 : 2 ≤ R := le_max_left 2 ε⁻¹
    have hR1 : 1 ≤ R := by linarith
    have hR0 : 0 < R := by linarith
    have hc : ContinuousOn f₂ (closedBall 0 R \ ball 0 1) := by
      refine ContinuousOn.inv₀ (by fun_prop) fun z hz ↦ ?_
      have hz1 : 1 ≤ ‖z‖ := not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hz.2)
      exact hne le_rfl z hz1
    have hd : ∀ z ∈ (ball 0 R \ closedBall 0 1) \ (∅ : Set ℂ), DifferentiableAt ℂ f₂ z := by
      intro z hz
      have hz1 : 1 ≤ ‖z‖ := by
        have hnot := hz.1.2
        rw [mem_closedBall_zero_iff, not_le] at hnot
        exact hnot.le
      exact ((differentiableAt_id.pow 3).mul (differentiableAt_id.sub_const _)).inv
        (hne le_rfl z hz1)
    have heq := TauCeti.circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable
      zero_lt_one hR1 Set.countable_empty hc hd 0
    have hbd : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f₂ z‖ ≤ R⁻¹ := by
      intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      have hsub : R / 2 ≤ ‖z - 99 / 100‖ := by
        have h1 := (norm_sub_ofReal_bounds z (a := 99 / 100) (by norm_num)).1
        rw [hz, hc99, abs_of_nonneg (by linarith)] at h1
        linarith
      have hden : R ≤ ‖z ^ 3 * (z - 99 / 100)‖ := by
        rw [norm_mul, norm_pow, hz]
        have hcub : (8 : ℝ) ≤ R ^ 3 :=
          (pow_le_pow_left₀ (by norm_num) hR2 3).trans_eq' (by norm_num)
        have hprod : R ^ 3 * (R / 2) ≤ R ^ 3 * ‖z - 99 / 100‖ :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
        have h8 : R ≤ R ^ 3 * (R / 2) := by
          have h4 : 4 * R ≤ R ^ 3 * (R / 2) := by nlinarith
          linarith
        exact h8.trans hprod
      dsimp only [f₂]
      rw [norm_inv]
      exact inv_anti₀ hR0 hden
    have hle := TauCeti.norm_circleLaurentCoeff_le hR0.le hbd 0
    rw [neg_zero, zpow_zero, mul_one, heq] at hle
    exact hle.trans (inv_le_of_inv_le₀ hε (le_max_right 2 ε⁻¹))
  have hle0 : ‖TauCeti.circleLaurentCoeff f₂ 0 1 0‖ ≤ 0 := by
    by_contra hlt
    push Not at hlt
    have hbad := hnorm_le (‖TauCeti.circleLaurentCoeff f₂ 0 1 0‖ / 2) (half_pos hlt)
    linarith
  exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))

private lemma circleLaurentCoeff_f1_eq :
    TauCeti.circleLaurentCoeff (fun z : ℂ ↦ (z ^ 3 * (z - 101 / 100))⁻¹) 0 1 0 =
      -((101 / 100 : ℂ)⁻¹) ^ 4 := by
  let f₁ : ℂ → ℂ := fun z ↦ (z ^ 3 * (z - 101 / 100))⁻¹
  have hcongr :
      TauCeti.circleLaurentCoeff f₁ 0 1 0 =
        TauCeti.circleLaurentCoeff (fun z : ℂ ↦ (z - 0) ^ (-3 : ℤ) • (z - 101 / 100)⁻¹) 0 1 0 := by
    refine TauCeti.circleLaurentCoeff_congr zero_le_one (fun z _ ↦ ?_) 0
    dsimp only [f₁]
    rw [sub_zero, smul_eq_mul, zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast,
      mul_inv]
  rw [hcongr, TauCeti.circleLaurentCoeff_sub_zpow_smul_apply]
  simp only [sub_neg_eq_add, zero_add]
  let a : ℤ → ℂ := fun k ↦ if 0 ≤ k then -((101 / 100 : ℂ)⁻¹) ^ (k.toNat + 1) else 0
  have hs : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      HasSum (fun k : ℤ ↦ (z - 0) ^ k • a k) ((z - 101 / 100)⁻¹) := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hlt : ‖(101 / 100 : ℂ)⁻¹ * z‖ < 1 := by
      rw [norm_mul, norm_inv, hz, mul_one]
      norm_num
    have hgeom := (hasSum_geometric_of_norm_lt_one hlt).mul_left (-(101 / 100 : ℂ)⁻¹)
    have hval : -(101 / 100 : ℂ)⁻¹ * (1 - (101 / 100 : ℂ)⁻¹ * z)⁻¹ = (z - 101 / 100)⁻¹ := by
      rw [← inv_neg, ← mul_inv]
      congr 1
      ring
    rw [hval] at hgeom
    have hpos : HasSum (fun n : ℕ ↦ (z - 0) ^ (n : ℤ) • a (n : ℤ)) ((z - 101 / 100)⁻¹) := by
      refine hgeom.congr_fun fun n ↦ ?_
      simp only [a, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, sub_zero, smul_eq_mul,
        zpow_natCast, mul_pow, pow_succ']
      ring
    have hneg : HasSum (fun n : ℕ ↦ (z - 0) ^ (-((n : ℤ) + 1)) • a (-((n : ℤ) + 1))) 0 := by
      have hzero : ∀ n : ℕ, (z - 0) ^ (-((n : ℤ) + 1)) • a (-((n : ℤ) + 1)) = 0 := fun n ↦ by
        have hlt0 : ¬ (0 : ℤ) ≤ -((n : ℤ) + 1) := by omega
        dsimp only [a]
        rw [ite_eq_right hlt0, smul_zero]
      simp_rw [hzero]
      exact hasSum_zero
    have htot := HasSum.of_nat_of_neg_add_one (f := fun k : ℤ ↦ (z - 0) ^ k • a k) hpos hneg
    rwa [add_zero] at htot
  have hnorm : Summable (fun k : ℤ ↦ ‖a k‖ * (1 : ℝ) ^ k) := by
    have h100 : ‖(101 / 100 : ℂ)‖⁻¹ = (100 / 101 : ℝ) := by norm_num
    have hs_pos : Summable (fun n : ℕ ↦ ‖a (n : ℤ)‖ * (1 : ℝ) ^ (n : ℤ)) := by
      have hgeom : Summable (fun n : ℕ ↦ (100 / 101 : ℝ) * (100 / 101 : ℝ) ^ n) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      refine hgeom.congr fun n ↦ ?_
      simp only [a, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, one_zpow, mul_one, norm_neg,
        pow_succ']
      rw [norm_mul, norm_pow, norm_inv, h100]
    have hs_neg : Summable (fun n : ℕ ↦ ‖a (-((n : ℤ) + 1))‖ * (1 : ℝ) ^ (-((n : ℤ) + 1))) := by
      have hzero : ∀ n : ℕ, ‖a (-((n : ℤ) + 1))‖ * (1 : ℝ) ^ (-((n : ℤ) + 1)) = 0 := fun n ↦ by
        have hlt0 : ¬ (0 : ℤ) ≤ -((n : ℤ) + 1) := by omega
        dsimp only [a]
        rw [ite_eq_right hlt0, norm_zero, zero_mul]
      simp_rw [hzero]
      exact summable_zero
    exact Summable.of_nat_of_neg_add_one (f := fun k : ℤ ↦ ‖a k‖ * (1 : ℝ) ^ k) hs_pos hs_neg
  have heq := TauCeti.circleLaurentCoeff_eq_of_hasSum_sphere zero_lt_one hs hnorm 3
  rw [heq]
  have h3 : (0 : ℤ) ≤ 3 := by norm_num
  have ht : (3 : ℤ).toNat + 1 = 4 := rfl
  change (if (0 : ℤ) ≤ 3 then -((101 / 100 : ℂ)⁻¹) ^ ((3 : ℤ).toNat + 1) else 0) =
    -((101 / 100 : ℂ)⁻¹) ^ 4
  rw [ite_eq_left h3, ht]

private lemma norm_inner_onb_zero_nonvanishingCounterexampleImage :
    ‖⟪Complex.AnnulusDualHardySpace.onb (by norm_num : (0 : ℝ) < 9 / 20) 0,
      nonvanishingCounterexampleImage⟫_ℂ‖ =
      (20 / 9 : ℝ) * 50 * (100 / 101 : ℝ) ^ 4 := by
  have hr0 : (0 : ℝ) < 9 / 20 := by norm_num
  have hr1 : (9 / 20 : ℝ) ≤ 1 := by norm_num
  have hinner :
      ⟪Complex.AnnulusDualHardySpace.onb hr0 0, nonvanishingCounterexampleImage⟫_ℂ =
        ((9 / 20 : ℝ) : ℂ)⁻¹ *
          TauCeti.circleLaurentCoeff (fun z : ℂ ↦ (nonvanishingCounterexampleMap z)⁻¹) 0 1 0 := by
    rw [nonvanishingCounterexampleImage_def,
      Complex.AnnulusDualHardySpace.inner_onb_ofCircleFun hr0 hr1]
    simp only [Int.natAbs_zero, pow_zero, one_mul, zpow_neg_one]
    exact TauCeti.circleLaurentCoeff_smul ((9 / 20 : ℝ) : ℂ)⁻¹
      (fun z ↦ (nonvanishingCounterexampleMap z)⁻¹) 0 1 0
  let f₁ : ℂ → ℂ := fun z ↦ (z ^ 3 * (z - 101 / 100))⁻¹
  let f₂ : ℂ → ℂ := fun z ↦ (z ^ 3 * (z - 99 / 100))⁻¹
  have hc99 : ((99 / 100 : ℝ) : ℂ) = 99 / 100 := by push_cast; rfl
  have hc101 : ((101 / 100 : ℝ) : ℂ) = 101 / 100 := by push_cast; rfl
  have hne_factors : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      z ≠ 0 ∧ z - (99 / 100 : ℂ) ≠ 0 ∧ z - (101 / 100 : ℂ) ≠ 0 := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have h1 := (norm_sub_ofReal_bounds z (a := 99 / 100) (by norm_num)).1
    have h2 := (norm_sub_ofReal_bounds z (a := 101 / 100) (by norm_num)).1
    rw [hz, hc99] at h1
    rw [hz, hc101] at h2
    have hp1 : (1 / 100 : ℝ) ≤ |1 - (99 / 100 : ℝ)| := by norm_num
    have hp2 : (1 / 100 : ℝ) ≤ |1 - (101 / 100 : ℝ)| := by norm_num
    refine ⟨norm_pos_iff.mp (by linarith),
      norm_pos_iff.mp (by linarith),
      norm_pos_iff.mp (by linarith)⟩
  have hpf : TauCeti.circleLaurentCoeff (fun z : ℂ ↦ (nonvanishingCounterexampleMap z)⁻¹) 0 1 0 =
      50 * (TauCeti.circleLaurentCoeff f₁ 0 1 0 +
        (-1 : ℂ) * TauCeti.circleLaurentCoeff f₂ 0 1 0) := by
    have hcongr :
        TauCeti.circleLaurentCoeff (fun z : ℂ ↦ (nonvanishingCounterexampleMap z)⁻¹) 0 1 0 =
          TauCeti.circleLaurentCoeff (fun z : ℂ ↦ (50 : ℂ) • (f₁ z + (-1 : ℂ) • f₂ z)) 0 1 0 := by
      refine TauCeti.circleLaurentCoeff_congr zero_le_one (fun z hz ↦ ?_) 0
      obtain ⟨hz0, hz99, hz101⟩ := hne_factors z hz
      have hden1 : z ^ 3 * (z - 101 / 100) ≠ 0 := mul_ne_zero (pow_ne_zero 3 hz0) hz101
      have hden2 : z ^ 3 * (z - 99 / 100) ≠ 0 := mul_ne_zero (pow_ne_zero 3 hz0) hz99
      have hmul1 : nonvanishingCounterexampleMap z * f₁ z = z - 99 / 100 := by
        calc nonvanishingCounterexampleMap z * f₁ z
            = (z - 99 / 100) * ((z ^ 3 * (z - 101 / 100)) * f₁ z) := by
                rw [nonvanishingCounterexampleMap_apply]; ring
          _ = z - 99 / 100 := by rw [mul_inv_cancel₀ hden1, mul_one]
      have hmul2 : nonvanishingCounterexampleMap z * f₂ z = z - 101 / 100 := by
        calc nonvanishingCounterexampleMap z * f₂ z
            = (z - 101 / 100) * ((z ^ 3 * (z - 99 / 100)) * f₂ z) := by
                rw [nonvanishingCounterexampleMap_apply]; ring
          _ = z - 101 / 100 := by rw [mul_inv_cancel₀ hden2, mul_one]
      have hprod1 :
          nonvanishingCounterexampleMap z * ((50 : ℂ) • (f₁ z + (-1 : ℂ) • f₂ z)) = 1 := by
        rw [smul_eq_mul, smul_eq_mul]
        calc nonvanishingCounterexampleMap z * (50 * (f₁ z + -1 * f₂ z))
            = 50 * (nonvanishingCounterexampleMap z * f₁ z -
                nonvanishingCounterexampleMap z * f₂ z) := by ring
          _ = 50 * ((z - 99 / 100) - (z - 101 / 100)) := by rw [hmul1, hmul2]
          _ = 1 := by norm_num
      have hne_tau : nonvanishingCounterexampleMap z ≠ 0 :=
        nonvanishing_counterexample_map_expansive.2 z hz
      calc (nonvanishingCounterexampleMap z)⁻¹
          = (nonvanishingCounterexampleMap z)⁻¹ * 1 := (mul_one _).symm
        _ = (nonvanishingCounterexampleMap z)⁻¹ *
              (nonvanishingCounterexampleMap z * ((50 : ℂ) • (f₁ z + (-1 : ℂ) • f₂ z))) := by
            rw [hprod1]
        _ = (50 : ℂ) • (f₁ z + (-1 : ℂ) • f₂ z) := by
            rw [← mul_assoc, inv_mul_cancel₀ hne_tau, one_mul]
    have hc1 : CircleIntegrable f₁ 0 1 :=
      (ContinuousOn.inv₀ (by fun_prop) fun z hz ↦
        mul_ne_zero (pow_ne_zero 3 (hne_factors z hz).1) (hne_factors z hz).2.2).circleIntegrable
          zero_le_one
    have hc2 : CircleIntegrable (fun z ↦ (-1 : ℂ) • f₂ z) 0 1 :=
      (ContinuousOn.const_smul (ContinuousOn.inv₀ (by fun_prop) fun z hz ↦
        mul_ne_zero (pow_ne_zero 3 (hne_factors z hz).1)
          (hne_factors z hz).2.1) (-1 : ℂ)).circleIntegrable zero_le_one
    rw [hcongr, TauCeti.circleLaurentCoeff_smul, TauCeti.circleLaurentCoeff_add hc1 hc2,
      TauCeti.circleLaurentCoeff_smul]
    simp
  rw [hinner, hpf, circleLaurentCoeff_f1_eq, circleLaurentCoeff_f2_eq_zero]
  simp only [mul_zero, add_zero, mul_neg, norm_neg, norm_mul, norm_inv, Complex.norm_real,
    norm_pow, Complex.norm_ofNat]
  norm_num

/-- Counterexample to the matrix-entry decay bound when interior nonvanishing on $A_{r_1}$ is
omitted from `IsHolomorphicallyExpansive`: for `τ = nonvanishingCounterexampleMap`
($r_1 = 1/2$, $r_2 = 3/10$, $r_3 = 1/100$, $r = 9/20$), `‖⟪e_0^c, C_τ e_{-1}^c⟫‖` exceeds
`(r₂ / r) ^ 1 * (r / r₁) ^ 0`. -/
theorem nonvanishing_counterexample_lem_me :
    (3 / 10 : ℝ) / (9 / 20) * ((9 / 20) / (1 / 2)) ^ (0 : ℕ) <
      ‖⟪Complex.AnnulusDualHardySpace.onb (by norm_num) 0,
        nonvanishingCounterexampleImage⟫_ℂ‖ := by
  rw [norm_inner_onb_zero_nonvanishingCounterexampleImage]
  norm_num

/-- Counterexample to the Hilbert--Schmidt norm bound when interior nonvanishing on $A_{r_1}$ is
omitted from `IsHolomorphicallyExpansive`: the single matrix-entry square
`‖⟪e_0^c, C_τ e_{-1}^c⟫‖ ^ 2` already exceeds `((r^2 + r₂^2)(r₁^2 + r^2)) /
((r^2 - r₂^2)(r₁^2 - r^2))` at $r_1 = 1/2$, $r_2 = 3/10$, $r = 9/20$. -/
theorem nonvanishing_counterexample_cor_HS :
    ((9 / 20 : ℝ) ^ 2 + (3 / 10) ^ 2) * ((1 / 2) ^ 2 + (9 / 20) ^ 2) /
        (((9 / 20 : ℝ) ^ 2 - (3 / 10) ^ 2) * ((1 / 2) ^ 2 - (9 / 20) ^ 2)) <
      ‖⟪Complex.AnnulusDualHardySpace.onb (by norm_num) 0,
        nonvanishingCounterexampleImage⟫_ℂ‖ ^ 2 := by
  rw [norm_inner_onb_zero_nonvanishingCounterexampleImage]
  norm_num

/-- Holomorphically $(1/4, 1/25)$-expansive polynomial on $A_{1/2}$ that vanishes on the unit
circle at $z = 1$: `τ₂(z) = z ^ 3 * (z - 1)`. -/
def circleZeroCounterexampleMap (z : ℂ) : ℂ := z ^ 3 * (z - 1)

/-- Definitional unfolding of `circleZeroCounterexampleMap`. -/
theorem circleZeroCounterexampleMap_def (z : ℂ) :
    circleZeroCounterexampleMap z = z ^ 3 * (z - 1) := rfl

@[simp]
theorem circleZeroCounterexampleMap_apply (z : ℂ) :
    circleZeroCounterexampleMap z = z ^ 3 * (z - 1) := rfl

private lemma tendsto_norm_testFn_circleZero_atTop :
    Tendsto (fun z : ℂ ↦ ‖testFn circleZeroCounterexampleMap (-1) 0 z‖) (𝓝[≠] (1 : ℂ)) atTop := by
  have hmem : Metric.ball (1 : ℂ) (1 / 2) \ {(1 : ℂ)} ∈ 𝓝[≠] (1 : ℂ) :=
    inter_mem
      (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num))))
      self_mem_nhdsWithin
  have hdiv : Tendsto (fun z : ℂ ↦ (‖z‖ ^ 3 * ‖z - 1‖)⁻¹) (𝓝[≠] (1 : ℂ)) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have ht : Tendsto (fun z : ℂ ↦ ‖z‖ ^ 3 * ‖z - 1‖) (𝓝 (1 : ℂ))
          (𝓝 (‖(1 : ℂ)‖ ^ 3 * ‖(1 : ℂ) - 1‖)) :=
        ((continuous_norm.pow 3).mul (continuous_id.sub continuous_const).norm).tendsto 1
      simp only [norm_one, one_pow, sub_self, norm_zero, mul_zero] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [hmem] with z hz
      have hball : ‖z - 1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz.1
      have hz_norm : (1 / 2 : ℝ) < ‖z‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) z
        rw [norm_one, norm_sub_rev] at htri
        linarith
      exact mul_pos (pow_pos (by linarith) 3) (norm_pos_iff.mpr (sub_ne_zero.mpr hz.2))
  refine hdiv.congr' ?_
  filter_upwards [hmem] with z _
  rw [testFn_apply, neg_zero, zpow_zero, mul_one, zpow_neg_one, norm_inv,
    circleZeroCounterexampleMap_apply, norm_mul, norm_pow]

/-- Counterexample when interior nonvanishing on $A_{r_1}$ is omitted from
`IsHolomorphicallyExpansive`: `τ₂ = circleZeroCounterexampleMap` is holomorphically
$(1/4, 1/25)$-expansive on $A_{1/2}$, vanishes at $1 \in A_{1/2} \cap \mathbb{T}$, and
`testFn τ₂ (-1) 0` is discontinuous at $1 \in A_{1/2}$. -/
theorem nonvanishing_counterexample_lem5 :
    IsHolomorphicallyExpansive circleZeroCounterexampleMap (1 / 2) (1 / 4) (1 / 25) ∧
      circleZeroCounterexampleMap 1 = 0 ∧
      (1 : ℂ) ∈ Complex.openAnnulus (1 / 2) 2 ∩ Metric.sphere (0 : ℂ) 1 ∧
      ∃ w ∈ Complex.openAnnulus (1 / 2) 2,
        ¬ ContinuousAt (testFn circleZeroCounterexampleMap (-1) 0) w := by
  have han : AnalyticOnNhd ℂ circleZeroCounterexampleMap
      (Complex.closedAnnulus (1 / 2) (1 / 2)⁻¹) := by
    intro z _
    change AnalyticAt ℂ (fun w : ℂ ↦ w ^ 3 * (w - 1)) z
    fun_prop
  have hc1 : ((1 : ℝ) : ℂ) = 1 := Complex.ofReal_one
  have hnorm_eq : ∀ z : ℂ, ‖circleZeroCounterexampleMap z‖ = ‖z‖ ^ 3 * ‖z - 1‖ :=
    fun z ↦ by rw [circleZeroCounterexampleMap_apply, norm_mul, norm_pow]
  have hbd_in : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 2 : ℝ),
      (1 / 25 : ℝ) < ‖circleZeroCounterexampleMap z‖ ∧
        ‖circleZeroCounterexampleMap z‖ < (1 / 4 : ℝ) := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have h1 := norm_sub_ofReal_bounds z (a := 1) (by norm_num)
    rw [hz, hc1] at h1
    have h_lo : (1 / 2 : ℝ) ≤ ‖z - 1‖ := by
      have hp : |(1 / 2 : ℝ) - 1| = 1 / 2 := by norm_num
      linarith [h1.1]
    have h_hi : ‖z - 1‖ ≤ 3 / 2 := by linarith [h1.2]
    rw [hnorm_eq, hz]
    exact ⟨by nlinarith, by nlinarith⟩
  have hbd_out : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 2 : ℝ)⁻¹,
      (1 / 4 : ℝ)⁻¹ < ‖circleZeroCounterexampleMap z‖ ∧
        ‖circleZeroCounterexampleMap z‖ < (1 / 25 : ℝ)⁻¹ := by
    intro z hz
    rw [mem_sphere_zero_iff_norm, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at hz
    have h1 := norm_sub_ofReal_bounds z (a := 1) (by norm_num)
    rw [hz, hc1] at h1
    have h_lo : (1 : ℝ) ≤ ‖z - 1‖ := by
      have hp : |(2 : ℝ) - 1| = 1 := by norm_num
      linarith [h1.1]
    have h_hi : ‖z - 1‖ ≤ 3 := by linarith [h1.2]
    rw [hnorm_eq, hz]
    refine ⟨?_, ?_⟩
    · rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num]; nlinarith
    · rw [show (1 / 25 : ℝ)⁻¹ = 25 by norm_num]; nlinarith
  have h1_mem : (1 : ℂ) ∈ Complex.openAnnulus (1 / 2) 2 ∩ Metric.sphere (0 : ℂ) 1 := by
    refine ⟨?_, ?_⟩
    · rw [Complex.mem_openAnnulus, norm_one]; norm_num
    · rw [mem_sphere_zero_iff_norm, norm_one]
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, han, Or.inl ⟨hbd_in, hbd_out⟩⟩,
    by simp, h1_mem, 1, h1_mem.1, fun hc ↦ ?_⟩
  have htend : Tendsto (fun z : ℂ ↦ ‖testFn circleZeroCounterexampleMap (-1) 0 z‖)
      (𝓝[≠] (1 : ℂ)) (𝓝 ‖testFn circleZeroCounterexampleMap (-1) 0 1‖) :=
    hc.norm.tendsto.mono_left nhdsWithin_le_nhds
  exact not_tendsto_atTop_of_tendsto_nhds htend tendsto_norm_testFn_circleZero_atTop

/-- No element of `AnnulusHardySpace (1 / 2)` can agree with `testFn circleZeroCounterexampleMap
(-1) 0` on `openAnnulus (1 / 2) 2 \ {1}`. -/
theorem not_exists_hardy_eq_testFn_circleZero :
    ¬ ∃ f : Complex.AnnulusHardySpace (1 / 2),
      ∀ z ∈ Complex.openAnnulus (1 / 2) 2 \ {(1 : ℂ)},
        f z = testFn circleZeroCounterexampleMap (-1) 0 z := by
  rintro ⟨f, hf⟩
  have h1 : (1 : ℂ) ∈ Complex.openAnnulus (1 / 2) (1 / 2)⁻¹ := by
    rw [Complex.mem_openAnnulus, norm_one]
    norm_num
  have h1_two : (1 : ℂ) ∈ Complex.openAnnulus (1 / 2) 2 := by
    rw [Complex.mem_openAnnulus, norm_one]
    norm_num
  have hcont : ContinuousAt f 1 :=
    f.continuousOn.continuousAt ((Complex.isOpen_openAnnulus _ _).mem_nhds h1)
  have htend : Tendsto (fun z : ℂ ↦ ‖f z‖) (𝓝[≠] (1 : ℂ)) (𝓝 ‖f 1‖) :=
    hcont.norm.tendsto.mono_left nhdsWithin_le_nhds
  have hmem : Complex.openAnnulus (1 / 2) 2 \ {(1 : ℂ)} ∈ 𝓝[≠] (1 : ℂ) :=
    inter_mem (nhdsWithin_le_nhds ((Complex.isOpen_openAnnulus _ _).mem_nhds h1_two))
      self_mem_nhdsWithin
  have heq : (fun z : ℂ ↦ ‖f z‖) =ᶠ[𝓝[≠] (1 : ℂ)]
      fun z : ℂ ↦ ‖testFn circleZeroCounterexampleMap (-1) 0 z‖ := by
    filter_upwards [hmem] with z hz
    rw [hf z hz]
  exact not_tendsto_atTop_of_tendsto_nhds htend
    (tendsto_norm_testFn_circleZero_atTop.congr' heq.symm)

end InteriorZerosErratum

/-! ### 3. Missing Boundary Nonvanishing in the Sup/Inf Expansivity Criterion -/

section RemarkBoundaryNonvanishingErratum

/-- Entire polynomial vanishing on the inner boundary circle $|z| = 1/2$ at $z = 1/2$:
`τ₃(z) = z ^ 3 * (z - 1 / 2)`. -/
def boundaryZeroCounterexampleMap (z : ℂ) : ℂ := z ^ 3 * (z - 1 / 2)

/-- Definitional unfolding of `boundaryZeroCounterexampleMap`. -/
theorem boundaryZeroCounterexampleMap_def (z : ℂ) :
    boundaryZeroCounterexampleMap z = z ^ 3 * (z - 1 / 2) := rfl

@[simp]
theorem boundaryZeroCounterexampleMap_apply (z : ℂ) :
    boundaryZeroCounterexampleMap z = z ^ 3 * (z - 1 / 2) := rfl

/-- Counterexample to the boundary sup/inf sufficiency criterion without explicit boundary
nonvanishing on $|z| = r_1$ and $|z| = r_1^{-1}$: `τ₃(z) = z^3 (z - 1/2)` is entire, satisfies
`sSup |τ₃| < 1/2` on `sphere 0 (1/2)` and `2 < sInf |τ₃|` on `sphere 0 2`, yet `τ₃ (1/2) = 0`
precludes `IsHolomorphicallyExpansive` on $A_{1/2}$ for all $r_2, r_3$. -/
theorem remark_sufficient_criterion_counterexample :
    sSup ((fun z ↦ ‖boundaryZeroCounterexampleMap z‖) '' Metric.sphere (0 : ℂ) (1 / 2)) <
        (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ)⁻¹ <
        sInf ((fun z ↦ ‖boundaryZeroCounterexampleMap z‖) ''
          Metric.sphere (0 : ℂ) (1 / 2)⁻¹) ∧
      ∀ r₂ r₃ : ℝ, ¬ IsHolomorphicallyExpansive boundaryZeroCounterexampleMap (1 / 2) r₂ r₃ := by
  have hc_half : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; rfl
  have hnorm_eq : ∀ z : ℂ,
      ‖boundaryZeroCounterexampleMap z‖ = ‖z‖ ^ 3 * ‖z - 1 / 2‖ := fun z ↦ by
    rw [boundaryZeroCounterexampleMap_apply, norm_mul, norm_pow]
  have hne_in : ((fun z ↦ ‖boundaryZeroCounterexampleMap z‖) ''
      Metric.sphere (0 : ℂ) (1 / 2)).Nonempty :=
    ⟨_, (1 / 2 : ℂ), by rw [mem_sphere_zero_iff_norm]; norm_num, rfl⟩
  have hsup : sSup ((fun z ↦ ‖boundaryZeroCounterexampleMap z‖) ''
      Metric.sphere (0 : ℂ) (1 / 2)) < (1 / 2 : ℝ) := by
    refine (csSup_le hne_in ?_).trans_lt (by norm_num : (1 / 8 : ℝ) < 1 / 2)
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    have h_hi := (norm_sub_ofReal_bounds z (a := 1 / 2) (by norm_num)).2
    rw [hz, hc_half] at h_hi
    dsimp only
    rw [hnorm_eq, hz]
    nlinarith
  have hne_out : ((fun z ↦ ‖boundaryZeroCounterexampleMap z‖) ''
      Metric.sphere (0 : ℂ) (1 / 2)⁻¹).Nonempty :=
    ⟨_, (2 : ℂ), by rw [mem_sphere_zero_iff_norm]; norm_num, rfl⟩
  have hinf : (1 / 2 : ℝ)⁻¹ <
      sInf ((fun z ↦ ‖boundaryZeroCounterexampleMap z‖) '' Metric.sphere (0 : ℂ) (1 / 2)⁻¹) := by
    refine (by norm_num : (1 / 2 : ℝ)⁻¹ < 12).trans_le (le_csInf hne_out ?_)
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at hz
    have h_lo : (3 / 2 : ℝ) ≤ ‖z - 1 / 2‖ := by
      have h1 := (norm_sub_ofReal_bounds z (a := 1 / 2) (by norm_num)).1
      rw [hz, hc_half] at h1
      have hp : (3 / 2 : ℝ) ≤ |(2 : ℝ) - 1 / 2| := by norm_num
      exact hp.trans h1
    dsimp only
    rw [hnorm_eq, hz]
    nlinarith
  refine ⟨hsup, hinf, fun r₂ r₃ h ↦ ?_⟩
  have hne := (ne_zero_on_sphere_of_isHolomorphicallyExpansive h).1 (1 / 2 : ℂ)
    (by rw [mem_sphere_zero_iff_norm]; norm_num)
  simp [boundaryZeroCounterexampleMap_apply] at hne

end RemarkBoundaryNonvanishingErratum

/-! ### 4. Distinct Spectra of `edmdMatrix` and `edmdApproxOp` at Truncation Order `1` -/

section MatrixVsOperatorSpectrumErratum

/-- Counterexample showing `spectrum ℂ (edmdMatrix τ m α 1) ≠ spectrum ℂ (edmdApproxOp hr0 τ m α
1)`: for every map `τ`, every radius `r > 0`, every `m ≥ 1`, and every phase `α : ℝ`, at
truncation level `n = 1` the $1 \times 1$ matrix `edmdMatrix τ m α 1` equals `(1)`, so
`0 ∉ spectrum ℂ (edmdMatrix τ m α 1)`, whereas `0 ∈ spectrum ℂ (edmdApproxOp hr0 τ m α 1)` on the
infinite-dimensional space `AnnulusDualHardySpace r`. -/
theorem spec_edmdMatrix_ne_spec_edmdApproxOp_at_one (τ : ℂ → ℂ) {r : ℝ} (hr0 : 0 < r)
    (m : ℕ) (hm : 1 ≤ m) (α : ℝ) :
    (0 : ℂ) ∉ spectrum ℂ (edmdMatrix τ m α 1) ∧
      (0 : ℂ) ∈ spectrum ℂ (edmdApproxOp hr0 τ m α 1) := by
  have hm_pos : 0 < m := hm
  have hm_col : 2 * 1 - 1 ≤ m := by omega
  have hmat : edmdMatrix τ m α 1 = 1 := by
    rw [edmdMatrix_eq_collocationMatrix τ m α 1 hm_pos le_rfl hm_col]
    ext k l
    have hk := Finset.mem_Ioo.mp k.2
    have hl := Finset.mem_Ioo.mp l.2
    have hk0 : k.1 = 0 := by omega
    have hl0 : l.1 = 0 := by omega
    have hkl : k = l := Subtype.ext (by omega)
    subst hkl
    rw [collocationMatrix_apply, Matrix.one_apply_eq, quadratureMean_def, hk0]
    have hsum : (∑ j ∈ Finset.range m, testFn τ 0 0 (edmdNode m α j)) = (m : ℂ) := by
      have hterm : ∀ j : ℕ, testFn τ 0 0 (edmdNode m α j) = 1 := fun j ↦ by
        rw [testFn_apply, neg_zero, zpow_zero, zpow_zero, mul_one]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one]
    rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm_pos.ne')]
  have hnot : (0 : ℂ) ∉ spectrum ℂ (edmdMatrix τ m α 1) := by
    rw [hmat, spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub]
    exact IsUnit.neg isUnit_one
  have hmem : (0 : ℂ) ∈ spectrum ℂ (edmdApproxOp hr0 τ m α 1) := by
    rw [edmdApproxOp_def]
    exact zero_mem_spectrum_matrixToDualHardyOp hr0 1 _
  exact ⟨hnot, hmem⟩

/-- Direct inequality `spectrum ℂ (edmdMatrix τ m α 1) ≠ spectrum ℂ (edmdApproxOp hr0 τ m α 1)`
for every map `τ`, radius `r > 0`, `m ≥ 1`, and phase `α : ℝ`. -/
theorem spec_edmdMatrix_ne_spec_edmdApproxOp (τ : ℂ → ℂ) {r : ℝ} (hr0 : 0 < r)
    (m : ℕ) (hm : 1 ≤ m) (α : ℝ) :
    spectrum ℂ (edmdMatrix τ m α 1) ≠ spectrum ℂ (edmdApproxOp hr0 τ m α 1) := by
  obtain ⟨hnot, hmem⟩ := spec_edmdMatrix_ne_spec_edmdApproxOp_at_one τ hr0 m hm α
  intro heq
  exact hnot (heq ▸ hmem)

/-- Concrete expanding-circle-map instantiation of `spec_edmdMatrix_ne_spec_edmdApproxOp_at_one`
for the doubling map `z ↦ z ^ 2` at `r = 1 / 2`, `m = 2`, `α = 0`, `n = 1`. -/
theorem spec_edmdMatrix_ne_spec_edmdApproxOp_sq :
    IsExpandingCircleMap (fun z : ℂ ↦ z ^ 2) ∧
      (0 : ℂ) ∉ spectrum ℂ (edmdMatrix (fun z : ℂ ↦ z ^ 2) 2 0 1) ∧
      (0 : ℂ) ∈ spectrum ℂ
        (edmdApproxOp (by norm_num : (0 : ℝ) < 1 / 2) (fun z : ℂ ↦ z ^ 2) 2 0 1) :=
  ⟨witness_sq.1, spec_edmdMatrix_ne_spec_edmdApproxOp_at_one (fun z : ℂ ↦ z ^ 2)
    (by norm_num) 2 (by norm_num) 0⟩

end MatrixVsOperatorSpectrumErratum

end Papers.arxiv_2308_01467
