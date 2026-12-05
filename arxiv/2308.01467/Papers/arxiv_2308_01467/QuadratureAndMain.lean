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

public import Papers.arxiv_2308_01467.KoopmanOperator

/-!
# Quadrature Error Bounds and Main Hilbert–Schmidt Approximation for Annular EDMD

This module formalizes the exponential trapezoidal quadrature error estimate on the Hardy space
`Complex.AnnulusHardySpace`, the collocation test-function embedding and finite-rank quadrature
truncation error bound on `Complex.AnnulusDualHardySpace`, and the main Hilbert--Schmidt and
operator-norm convergence theorem at both general intermediate radii $r \in (r_2, r_1)$ and the
optimal radius $r = \sqrt{r_1 r_2}$ for Bandtlow--Just--Slipantschuk (*EDMD for expanding circle
maps and their complex perturbations*, `arXiv:2308.01467`,
`mistwon_final.tex`).

## Main declarations

- **Quadrature error bound**:
  - `norm_unitCircleMean_sub_quadratureMean_le_sharp`,
    `norm_unitCircleMean_sub_quadratureMean_le`.
- **Collocation test functions and finite-rank quadrature truncation**:
  - `analyticOnNhd_testFn`, `testFnHardy`, `testFnHardy_def`,
    `testFnHardy_apply_of_mem`, `testFnHardy_apply_of_notMem`,
    `unitCircleMean_testFnHardy_eq`, `quadratureMean_testFnHardy_eq`.
  - `norm_sq_testFnHardy_le`, `norm_testFnHardy_le`.
  - `quadratureBoundConst`, `quadratureBoundConst_def`, `quadratureBoundConst_pos`,
    `hilbertSchmidtNorm_projFinite_comp_sub_edmdApproxOp_le`,
    `norm_projFinite_comp_sub_edmdApproxOp_le`,
    `exists_hilbertSchmidtNorm_projFinite_comp_sub_edmdApproxOp_le`.
- **Main Hilbert--Schmidt and operator-norm approximation theorems**:
  - `hilbertSchmidtEnergy_projFinite_comp_koopmanOp_ne_top`,
    `hilbertSchmidtEnergy_edmdApproxOp_ne_top`,
    `hilbertSchmidtEnergy_koopmanOp_sub_edmdApproxOp_ne_top`.
  - `hilbertSchmidtNorm_koopmanOp_sub_edmdApproxOp_le`,
    `norm_koopmanOp_sub_edmdApproxOp_le`,
    `exists_hilbertSchmidtNorm_koopmanOp_sub_edmdApproxOp_le`.
  - `zero_lt_sqrt_mul_r₁`, `r₂_lt_sqrt_mul_r₁`, `sqrt_mul_r₁_lt_r₁`,
    `max_div_eq_sqrt_r₂_div_r₁`, `two_lt_log_mul_div_log`,
    `two_mul_le_of_log_ratio_le`, `pow_div_pow_le_sqrt_div_of_log_ratio_le`.
  - `edmd_hilbertSchmidtNorm_convergence_optimal`, `witness_sq_edmd_hilbertSchmidt_rate`.

## Source correspondence

Corresponds to `mistwon_final.tex` (`arXiv:2308.01467`,
lines 686--842):
- Section 2 (`\label{lem4}`, lines 698--742):
  `norm_unitCircleMean_sub_quadratureMean_le_sharp`, `norm_unitCircleMean_sub_quadratureMean_le`.
- Section 2 (`\label{lem5}`, lines 755--792): `testFnHardy`, `norm_sq_testFnHardy_le`,
  `norm_testFnHardy_le`, `quadratureBoundConst`,
  `hilbertSchmidtNorm_projFinite_comp_sub_edmdApproxOp_le`,
  `norm_projFinite_comp_sub_edmdApproxOp_le`,
  `exists_hilbertSchmidtNorm_projFinite_comp_sub_edmdApproxOp_le`.
- Section 2 (`\label{thm:main}`, lines 825--841):
  `hilbertSchmidtNorm_koopmanOp_sub_edmdApproxOp_le`, `norm_koopmanOp_sub_edmdApproxOp_le`,
  `exists_hilbertSchmidtNorm_koopmanOp_sub_edmdApproxOp_le`,
  `edmd_hilbertSchmidtNorm_convergence_optimal`.

## Formalization notes

- In Lemma 2.8 (line 704), the printed estimate omits a factor of $\sqrt{2}$ arising from the
  two-sided tail sum over $\mathbb{Z} \setminus \{0\}$; the sharp estimate carries
  $\sqrt{2 / (1 - \rho^{2m})} \le \sqrt{2 / (1 - \rho^2)}$.
- Propagating this $\sqrt{2}$ factor into Lemma 2.9 (line 785) replaces the constant `4`
  inside the square root of `quadratureBoundConst` by `8`.
- As documented across the project, Lemma 2.9 and Theorem 2.10 require interior
  nonvanishing of $\tau$ on $A_{r_1}$, captured by `IsNonvanishingHolomorphicallyExpansive`.
-/

@[expose] public section

noncomputable section

open Complex Filter InnerProductSpace Metric Set
open scoped ENNReal Real

namespace Papers.arxiv_2308_01467

/-! ### 1. Quadrature Error Bound -/

section QuadratureError

/-- Sharp exponential trapezoidal quadrature error bound for $f \in H^2(A_\rho)$ ($\rho \in (0, 1)$,
$m \ge 1$): `‖unitCircleMean f - quadratureMean m α f‖ ≤ √(2 / (1 - ρ ^ (2 * m))) * ρ ^ m * ‖f‖`. -/
theorem norm_unitCircleMean_sub_quadratureMean_le_sharp {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {m : ℕ} (hm : 0 < m) (α : ℝ) (f : Complex.AnnulusHardySpace ρ) :
    ‖unitCircleMean f - quadratureMean m α f‖ ≤
      Real.sqrt (2 / (1 - ρ ^ (2 * m))) * ρ ^ m * ‖f‖ := by
  rw [unitCircleMean_eq_unitCircleMeanCLM hρ0 hρ1,
    quadratureMean_eq_quadratureFunctionalCLM hρ0 hρ1 m hm α]
  exact Complex.AnnulusHardySpace.norm_unitCircleMeanCLM_sub_quadratureFunctionalCLM_le_sharp
    hρ0 hρ1 m hm α f

/-- Exponential trapezoidal quadrature error bound for $f \in H^2(A_\rho)$ ($\rho \in (0, 1)$,
$m \ge 1$): `‖unitCircleMean f - quadratureMean m α f‖ ≤ √(2 / (1 - ρ ^ 2)) * ρ ^ m * ‖f‖`. -/
theorem norm_unitCircleMean_sub_quadratureMean_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {m : ℕ} (hm : 0 < m) (α : ℝ) (f : Complex.AnnulusHardySpace ρ) :
    ‖unitCircleMean f - quadratureMean m α f‖ ≤
      Real.sqrt (2 / (1 - ρ ^ 2)) * ρ ^ m * ‖f‖ := by
  rw [unitCircleMean_eq_unitCircleMeanCLM hρ0 hρ1,
    quadratureMean_eq_quadratureFunctionalCLM hρ0 hρ1 m hm α]
  exact Complex.AnnulusHardySpace.norm_unitCircleMeanCLM_sub_quadratureFunctionalCLM_le
    hρ0 hρ1 m hm α f

end QuadratureError

/-! ### 2. Collocation Test Functions in `AnnulusHardySpace r₁` and Truncation Bound -/

section TestFunctionsAndQuadratureTruncation

/-- Analyticity of the collocation test function `testFn τ k l` on `Complex.closedAnnulus r₁ r₁⁻¹`
when `τ` is nonvanishing holomorphically expansive on $A_{r_1}$. -/
theorem analyticOnNhd_testFn {τ : ℂ → ℂ} {r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (k l : ℤ) :
    AnalyticOnNhd ℂ (testFn τ k l) (Complex.closedAnnulus r₁ r₁⁻¹) := by
  have hr₁_pos : 0 < r₁ :=
    hτ.expansive.hr₃_pos.trans (hτ.expansive.hr₃₂.trans hτ.expansive.hr₂₁)
  have hτ_k : AnalyticOnNhd ℂ (fun z ↦ τ z ^ k) (Complex.closedAnnulus r₁ r₁⁻¹) :=
    hτ.expansive.analyticOn.zpow (ne_zero_on_closedAnnulus hτ)
  have hz_l : AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ (-l)) (Complex.closedAnnulus r₁ r₁⁻¹) :=
    analyticOnNhd_id.zpow fun z hz ↦ by
      rw [Complex.mem_closedAnnulus] at hz
      exact norm_pos_iff.mp (hr₁_pos.trans_le hz.1)
  have heq : (fun z ↦ τ z ^ k * z ^ (-l)) = testFn τ k l :=
    funext fun z ↦ (testFn_apply τ k l z).symm
  exact heq ▸ hτ_k.mul hz_l

/-- Realization of the collocation test function $f_{\tau; k, l}(z) = \tau(z)^k z^{-l}$ as an
element of `Complex.AnnulusHardySpace r₁`. -/
def testFnHardy {τ : ℂ → ℂ} {r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (k l : ℤ) :
    Complex.AnnulusHardySpace r₁ :=
  Complex.AnnulusHardySpace.mkOfAnalyticOnClosedAnnulus
    (hτ.expansive.hr₃_pos.trans (hτ.expansive.hr₃₂.trans hτ.expansive.hr₂₁))
    hτ.expansive.hr₁_lt (testFn τ k l) (analyticOnNhd_testFn hτ k l)

/-- Definitional unfolding of `testFnHardy`. -/
theorem testFnHardy_def {τ : ℂ → ℂ} {r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (k l : ℤ) :
    testFnHardy hτ k l =
      Complex.AnnulusHardySpace.mkOfAnalyticOnClosedAnnulus
        (hτ.expansive.hr₃_pos.trans (hτ.expansive.hr₃₂.trans hτ.expansive.hr₂₁))
        hτ.expansive.hr₁_lt (testFn τ k l) (analyticOnNhd_testFn hτ k l) := rfl

@[simp, grind =]
theorem testFnHardy_apply_of_mem {τ : ℂ → ℂ} {r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (k l : ℤ)
    {z : ℂ} (hz : z ∈ Complex.openAnnulus r₁ r₁⁻¹) :
    testFnHardy hτ k l z = testFn τ k l z :=
  Complex.AnnulusHardySpace.mkOfAnalyticOnClosedAnnulus_apply_of_mem _ _ _ _ hz

@[grind =]
theorem testFnHardy_apply_of_notMem {τ : ℂ → ℂ} {r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (k l : ℤ)
    {z : ℂ} (hz : z ∉ Complex.openAnnulus r₁ r₁⁻¹) :
    testFnHardy hτ k l z = 0 :=
  Complex.AnnulusHardySpace.mkOfAnalyticOnClosedAnnulus_apply_of_notMem _ _ _ _ hz

/-- `unitCircleMean` of `testFnHardy hτ k l` agrees with `unitCircleMean (testFn τ k l)`. -/
theorem unitCircleMean_testFnHardy_eq {τ : ℂ → ℂ} {r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (k l : ℤ) :
    unitCircleMean (testFnHardy hτ k l) = unitCircleMean (testFn τ k l) := by
  have hr₁_pos : 0 < r₁ :=
    hτ.expansive.hr₃_pos.trans (hτ.expansive.hr₃₂.trans hτ.expansive.hr₂₁)
  have hr₁_lt : r₁ < 1 := hτ.expansive.hr₁_lt
  rw [unitCircleMean_def, unitCircleMean_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hmem : Complex.exp ((θ : ℂ) * Complex.I) ∈ Complex.openAnnulus r₁ r₁⁻¹ := by
    rw [Complex.mem_openAnnulus, Complex.norm_exp_ofReal_mul_I]
    exact ⟨hr₁_lt, (one_lt_inv₀ hr₁_pos).mpr hr₁_lt⟩
  exact testFnHardy_apply_of_mem hτ k l hmem

/-- `quadratureMean` of `testFnHardy hτ k l` agrees with `quadratureMean m α (testFn τ k l)`. -/
theorem quadratureMean_testFnHardy_eq {τ : ℂ → ℂ} {r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (m : ℕ) (α : ℝ) (k l : ℤ) :
    quadratureMean m α (testFnHardy hτ k l) = quadratureMean m α (testFn τ k l) := by
  have hr₁_pos : 0 < r₁ :=
    hτ.expansive.hr₃_pos.trans (hτ.expansive.hr₃₂.trans hτ.expansive.hr₂₁)
  have hr₁_lt : r₁ < 1 := hτ.expansive.hr₁_lt
  rw [quadratureMean_def, quadratureMean_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [edmdNode_def]
  exact testFnHardy_apply_of_mem hτ k l
    (Complex.AnnulusHardySpace.quadNode_mem_openAnnulus hr₁_pos hr₁_lt m α j)

private lemma norm_zpow_le_inv_pow_natAbs {w : ℂ} {r : ℝ} (hr : 0 < r)
    (hlo : r ≤ ‖w‖) (hhi : ‖w‖ ≤ r⁻¹) (k : ℤ) :
    ‖w ^ k‖ ≤ r⁻¹ ^ k.natAbs := by
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [Int.natAbs_natCast, zpow_natCast, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hhi m
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k)
    have hkm : k = -(m : ℤ) := by omega
    have hnat : k.natAbs = m := by rw [hkm, Int.natAbs_neg, Int.natAbs_natCast]
    have hinv_le : ‖w‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr hlo
    rw [hnat, hkm, zpow_neg, zpow_natCast, norm_inv, norm_pow, ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hinv_le m

private lemma norm_tau_bounds_on_boundary {τ : ℂ → ℂ} {r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) r₁ ∨ z ∈ Metric.sphere (0 : ℂ) r₁⁻¹) :
    r₃ ≤ ‖τ z‖ ∧ ‖τ z‖ ≤ r₃⁻¹ := by
  have hr₃_pos : 0 < r₃ := hτ.expansive.hr₃_pos
  have hr₂_lt1 : r₂ < 1 := hτ.expansive.hr₂₁.trans hτ.expansive.hr₁_lt
  have hr₃_lt1 : r₃ < 1 := hτ.expansive.hr₃₂.trans hr₂_lt1
  have hr₂_lt_inv : r₂ < r₃⁻¹ := hr₂_lt1.trans ((one_lt_inv₀ hr₃_pos).mpr hr₃_lt1)
  have hr₃_lt_inv : r₃ < r₂⁻¹ :=
    hr₃_lt1.trans ((one_lt_inv₀ (hr₃_pos.trans hτ.expansive.hr₃₂)).mpr hr₂_lt1)
  rcases isHolomorphicallyExpansive_iff.mp hτ.expansive with hop | hrev <;> rcases hz with h1 | h2
  · obtain ⟨hlo, hhi⟩ := hop.inner_bounds z h1
    exact ⟨hlo.le, (hhi.trans hr₂_lt_inv).le⟩
  · obtain ⟨hlo, hhi⟩ := hop.outer_bounds z h2
    exact ⟨(hr₃_lt_inv.trans hlo).le, hhi.le⟩
  · obtain ⟨hlo, hhi⟩ := hrev.inner_bounds z h1
    exact ⟨(hr₃_lt_inv.trans hlo).le, hhi.le⟩
  · obtain ⟨hlo, hhi⟩ := hrev.outer_bounds z h2
    exact ⟨hlo.le, (hhi.trans hr₂_lt_inv).le⟩

private lemma norm_testFn_le_on_boundary {τ : ℂ → ℂ} {r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (k l : ℤ) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) r₁ ∨ z ∈ Metric.sphere (0 : ℂ) r₁⁻¹) :
    ‖testFn τ k l z‖ ≤ r₃⁻¹ ^ k.natAbs * r₁⁻¹ ^ l.natAbs := by
  have hr₃_pos : 0 < r₃ := hτ.expansive.hr₃_pos
  have hr₁_pos : 0 < r₁ := hr₃_pos.trans (hτ.expansive.hr₃₂.trans hτ.expansive.hr₂₁)
  have hr₁_le_inv : r₁ ≤ r₁⁻¹ :=
    hτ.expansive.hr₁_lt.le.trans ((one_lt_inv₀ hr₁_pos).mpr hτ.expansive.hr₁_lt).le
  obtain ⟨hτ_lo, hτ_hi⟩ := norm_tau_bounds_on_boundary hτ hz
  have hz_bounds : r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₁⁻¹ := by
    rcases hz with h1 | h2
    · rw [mem_sphere_zero_iff_norm] at h1; exact ⟨h1.symm.le, h1 ▸ hr₁_le_inv⟩
    · rw [mem_sphere_zero_iff_norm] at h2; exact ⟨h2 ▸ hr₁_le_inv, h2.le⟩
  rw [testFn_apply, norm_mul]
  refine mul_le_mul (norm_zpow_le_inv_pow_natAbs hr₃_pos hτ_lo hτ_hi k) ?_
    (norm_nonneg _) (pow_nonneg (inv_nonneg.mpr hr₃_pos.le) _)
  simpa only [Int.natAbs_neg] using
    norm_zpow_le_inv_pow_natAbs hr₁_pos hz_bounds.1 hz_bounds.2 (-l)

/-- Squared Hardy norm bound for the collocation test function `testFnHardy hτ k l`:
`‖testFnHardy hτ k l‖ ^ 2 ≤ 2 * (r₃⁻¹ ^ k.natAbs * r₁⁻¹ ^ l.natAbs) ^ 2`. -/
theorem norm_sq_testFnHardy_le {τ : ℂ → ℂ} {r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (k l : ℤ) :
    ‖testFnHardy hτ k l‖ ^ 2 ≤ 2 * (r₃⁻¹ ^ k.natAbs * r₁⁻¹ ^ l.natAbs) ^ 2 := by
  have hr₃_pos : 0 < r₃ := hτ.expansive.hr₃_pos
  have hr₁_pos : 0 < r₁ := hr₃_pos.trans (hτ.expansive.hr₃₂.trans hτ.expansive.hr₂₁)
  let M : ℝ := r₃⁻¹ ^ k.natAbs * r₁⁻¹ ^ l.natAbs
  have hM0 : 0 ≤ M := mul_nonneg (pow_nonneg (inv_nonneg.mpr hr₃_pos.le) _)
    (pow_nonneg (inv_nonneg.mpr hr₁_pos.le) _)
  rw [testFnHardy_def]
  have hsq := Complex.AnnulusHardySpace.norm_sq_mkOfAnalyticOnClosedAnnulus_le
    hr₁_pos hτ.expansive.hr₁_lt (analyticOnNhd_testFn hτ k l) hM0 hM0
    (fun z hz ↦ norm_testFn_le_on_boundary hτ k l (.inl hz))
    (fun z hz ↦ norm_testFn_le_on_boundary hτ k l (.inr hz))
  linarith

/-- Hardy norm bound for the collocation test function `testFnHardy hτ k l`:
`‖testFnHardy hτ k l‖ ≤ Real.sqrt 2 * (r₃⁻¹ ^ k.natAbs * r₁⁻¹ ^ l.natAbs)`. -/
theorem norm_testFnHardy_le {τ : ℂ → ℂ} {r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (k l : ℤ) :
    ‖testFnHardy hτ k l‖ ≤ Real.sqrt 2 * (r₃⁻¹ ^ k.natAbs * r₁⁻¹ ^ l.natAbs) := by
  have hr₃_pos : 0 < r₃ := hτ.expansive.hr₃_pos
  have hr₁_pos : 0 < r₁ := hr₃_pos.trans (hτ.expansive.hr₃₂.trans hτ.expansive.hr₂₁)
  have hM0 : 0 ≤ r₃⁻¹ ^ k.natAbs * r₁⁻¹ ^ l.natAbs :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr hr₃_pos.le) _)
      (pow_nonneg (inv_nonneg.mpr hr₁_pos.le) _)
  have hsq := Real.sqrt_le_sqrt (norm_sq_testFnHardy_le hτ k l)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul zero_le_two, Real.sqrt_sq hM0] at hsq
  exact hsq

/-- Explicit quadrature error constant depending only on `r`, `r₁`, and `r₃`:
`√(8 * (r₁² + r²) / ((1 - r₁²)(r₁² - r²)(1 - (r r₃)²)))`. -/
def quadratureBoundConst (r r₁ r₃ : ℝ) : ℝ :=
  Real.sqrt (8 * (r₁ ^ 2 + r ^ 2) / ((1 - r₁ ^ 2) * (r₁ ^ 2 - r ^ 2) * (1 - (r * r₃) ^ 2)))

/-- Definitional unfolding of `quadratureBoundConst`. -/
theorem quadratureBoundConst_def (r r₁ r₃ : ℝ) :
    quadratureBoundConst r r₁ r₃ =
      Real.sqrt
        (8 * (r₁ ^ 2 + r ^ 2) / ((1 - r₁ ^ 2) * (r₁ ^ 2 - r ^ 2) * (1 - (r * r₃) ^ 2))) := rfl

/-- Positivity of `quadratureBoundConst r r₁ r₃` whenever `0 < r₃ < 1` and `0 < r < r₁ < 1`. -/
theorem quadratureBoundConst_pos {r r₁ r₃ : ℝ} (hr₃0 : 0 < r₃) (hr₃1 : r₃ < 1)
    (hr0 : 0 < r) (hr₁ : r < r₁) (hr₁1 : r₁ < 1) :
    0 < quadratureBoundConst r r₁ r₃ := by
  have hrr₃_pos : 0 < r * r₃ := mul_pos hr0 hr₃0
  have hrr₃_lt : r * r₃ < 1 := by nlinarith
  have hnum : 0 < 8 * (r₁ ^ 2 + r ^ 2) := by positivity
  have hden : 0 < (1 - r₁ ^ 2) * (r₁ ^ 2 - r ^ 2) * (1 - (r * r₃) ^ 2) :=
    mul_pos (mul_pos (by nlinarith) (by nlinarith)) (by nlinarith)
  rw [quadratureBoundConst_def]
  exact Real.sqrt_pos.mpr (div_pos hnum hden)

private lemma hasSum_pow_natAbs {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun k : ℤ ↦ q ^ k.natAbs) ((1 + q) / (1 - q)) := by
  have hs : HasSum (fun n : ℕ ↦ q ^ n) (1 - q)⁻¹ := hasSum_geometric_of_lt_one hq0 hq1
  have hs_neg : HasSum (fun n : ℕ ↦ q ^ ((-((n : ℤ) + 1)).natAbs)) (q * (1 - q)⁻¹) :=
    (hs.mul_left q).congr_fun fun n ↦ by
      have hnat : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
      rw [hnat, pow_succ']
  have heq : (1 - q)⁻¹ + q * (1 - q)⁻¹ = (1 + q) / (1 - q) := by
    have hne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
    field_simp [hne]
  exact heq ▸ HasSum.of_nat_of_neg_add_one (f := fun k : ℤ ↦ q ^ k.natAbs) hs hs_neg

private lemma sum_Ioo_pow_two_mul_natAbs_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ l ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), q ^ (2 * l.natAbs) ≤ (1 + q ^ 2) / (1 - q ^ 2) := by
  have hs_tot : HasSum (fun l : ℤ ↦ q ^ (2 * l.natAbs)) ((1 + q ^ 2) / (1 - q ^ 2)) :=
    (hasSum_pow_natAbs (sq_nonneg q) (by nlinarith)).congr_fun fun l ↦ by
      rw [← pow_mul, mul_comm 2 l.natAbs]
  rw [← hs_tot.tsum_eq]
  exact hs_tot.summable.sum_le_tsum (Finset.Ioo (-(n : ℤ)) (n : ℤ)) fun _ _ ↦ pow_nonneg hq0 _

private lemma sum_Ioo_inv_pow_natAbs_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    ∑ k ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), a⁻¹ ^ k.natAbs ≤ (2 / (1 - a)) * a⁻¹ ^ n := by
  let S₁ : Finset ℤ := (Finset.range n).image (Nat.cast : ℕ → ℤ)
  let S₂ : Finset ℤ := (Finset.Ico 1 n).image fun j : ℕ ↦ -(j : ℤ)
  have hsub : Finset.Ioo (-(n : ℤ)) (n : ℤ) ⊆ S₁ ∪ S₂ := fun k hk ↦ by
    rw [Finset.mem_Ioo] at hk
    rw [Finset.mem_union]
    rcases le_or_gt 0 k with hk0 | hk0
    · exact .inl (Finset.mem_image.mpr ⟨k.natAbs, Finset.mem_range.mpr (by omega), by omega⟩)
    · exact .inr (Finset.mem_image.mpr ⟨k.natAbs, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        by omega⟩)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hk₁
    obtain ⟨j₂, hj₂, hk₂⟩ := Finset.mem_image.mp hk₂
    have h1 := (Finset.mem_Ico.mp hj₂).1
    omega
  have hsum_split :
      ∑ k ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), a⁻¹ ^ k.natAbs ≤
        2 * ∑ j ∈ Finset.range n, a⁻¹ ^ j := by
    have h1 : ∑ k ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), a⁻¹ ^ k.natAbs ≤
        ∑ k ∈ S₁ ∪ S₂, a⁻¹ ^ k.natAbs :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        pow_nonneg (inv_nonneg.mpr ha0.le) _
    rw [Finset.sum_union hdisj] at h1
    have hS₁ : ∑ k ∈ S₁, a⁻¹ ^ k.natAbs = ∑ j ∈ Finset.range n, a⁻¹ ^ j := by
      dsimp only [S₁]
      rw [Finset.sum_image (fun x _ y _ h ↦ Nat.cast_injective h)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Int.natAbs_natCast]
    have hS₂ : ∑ k ∈ S₂, a⁻¹ ^ k.natAbs ≤ ∑ j ∈ Finset.range n, a⁻¹ ^ j := by
      dsimp only [S₂]
      rw [Finset.sum_image (fun x _ y _ h ↦ by omega)]
      calc ∑ j ∈ Finset.Ico 1 n, a⁻¹ ^ (-(j : ℤ)).natAbs
          = ∑ j ∈ Finset.Ico 1 n, a⁻¹ ^ j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [Int.natAbs_neg, Int.natAbs_natCast]
        _ ≤ ∑ j ∈ Finset.range n, a⁻¹ ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
              fun _ _ _ ↦ pow_nonneg (inv_nonneg.mpr ha0.le) _
    linarith
  have hgeom : (a⁻¹ - 1) * ∑ j ∈ Finset.range n, a⁻¹ ^ j = a⁻¹ ^ n - 1 := by
    rw [mul_comm, geom_sum_mul]
  have h1ma_pos : 0 < 1 - a := sub_pos.mpr ha1
  have hdiff_le : 1 - a ≤ a⁻¹ - 1 := by
    rw [← sub_nonneg, show a⁻¹ - 1 - (1 - a) = (1 - a) ^ 2 / a by field_simp [ha0.ne']]
    exact div_nonneg (sq_nonneg _) ha0.le
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range n, a⁻¹ ^ j :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg (inv_nonneg.mpr ha0.le) _
  have hmul_le : (1 - a) * ∑ j ∈ Finset.range n, a⁻¹ ^ j ≤ a⁻¹ ^ n := by
    calc (1 - a) * ∑ j ∈ Finset.range n, a⁻¹ ^ j
        ≤ (a⁻¹ - 1) * ∑ j ∈ Finset.range n, a⁻¹ ^ j := mul_le_mul_of_nonneg_right hdiff_le hsum_nn
      _ = a⁻¹ ^ n - 1 := hgeom
      _ ≤ a⁻¹ ^ n := sub_le_self _ zero_le_one
  have hrange_le : ∑ j ∈ Finset.range n, a⁻¹ ^ j ≤ a⁻¹ ^ n / (1 - a) :=
    (le_div_iff₀ h1ma_pos).mpr (by linarith [mul_comm (1 - a) (∑ j ∈ Finset.range n, a⁻¹ ^ j)])
  have hfin : 2 * ∑ j ∈ Finset.range n, a⁻¹ ^ j ≤ (2 / (1 - a)) * a⁻¹ ^ n := by
    calc 2 * ∑ j ∈ Finset.range n, a⁻¹ ^ j
        ≤ 2 * (a⁻¹ ^ n / (1 - a)) := mul_le_mul_of_nonneg_left hrange_le zero_le_two
      _ = (2 / (1 - a)) * a⁻¹ ^ n := by ring
  exact hsum_split.trans hfin

/-- Hilbert--Schmidt bound on the quadrature truncation error:
`‖P_n C_\tau P_n - C_{\tau; m, n}‖_{S^2} ≤ quadratureBoundConst r r₁ r₃ *`
`(r₁ ^ m / (r * r₃) ^ n)`. -/
theorem hilbertSchmidtNorm_projFinite_comp_sub_edmdApproxOp_le {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) {m : ℕ} (hm : 1 ≤ m) (α : ℝ) (n : ℕ) :
    (AnnulusDualHardySpace.projFinite hr0 n ∘L koopmanOp hτ hr₂ hr₁ ∘L
        AnnulusDualHardySpace.projFinite hr0 n - edmdApproxOp hr0 τ m α n).hilbertSchmidtNorm ≤
      quadratureBoundConst r r₁ r₃ * (r₁ ^ m / (r * r₃) ^ n) := by
  have hr₃_pos : 0 < r₃ := hτ.expansive.hr₃_pos
  have hr₃_lt1 : r₃ < 1 :=
    hτ.expansive.hr₃₂.trans (hτ.expansive.hr₂₁.trans hτ.expansive.hr₁_lt)
  have hr₁_lt1 : r₁ < 1 := hτ.expansive.hr₁_lt
  have hr₁_pos : 0 < r₁ := hr0.trans hr₁
  have hm_pos : 0 < m := hm
  have h1mr₁_pos : 0 < 1 - r₁ ^ 2 := sub_pos.mpr (by nlinarith)
  have hK_nn : 0 ≤ quadratureBoundConst r r₁ r₃ :=
    (quadratureBoundConst_pos hr₃_pos hr₃_lt1 hr0 hr₁ hr₁_lt1).le
  have hrate_nn : 0 ≤ r₁ ^ m / (r * r₃) ^ n := by positivity
  have hsq :
      (AnnulusDualHardySpace.projFinite hr0 n ∘L koopmanOp hτ hr₂ hr₁ ∘L
          AnnulusDualHardySpace.projFinite hr0 n -
          edmdApproxOp hr0 τ m α n).hilbertSchmidtNorm ^ 2 ≤
        (quadratureBoundConst r r₁ r₃ * (r₁ ^ m / (r * r₃) ^ n)) ^ 2 := by
    rw [edmdApproxOp_def,
      AnnulusDualHardySpace.sq_hilbertSchmidtNorm_projFinite_comp_sub_matrixToDualHardyOp hr0 n]
    let c := (2 / (1 - r₁ ^ 2)) * r₁ ^ (2 * m)
    have hterm :
        ∀ k l : Finset.Ioo (-(n : ℤ)) (n : ℤ),
          ‖⟪AnnulusDualHardySpace.onb hr0 l.1,
              koopmanOp hτ hr₂ hr₁ (AnnulusDualHardySpace.onb hr0 k.1)⟫_ℂ -
              edmdOpMatrix τ r m α n l k‖ ^ 2 ≤
            2 * c * (((r * r₃) ^ 2)⁻¹ ^ k.1.natAbs * (r / r₁) ^ (2 * l.1.natAbs)) := by
      intro k l
      rw [inner_onb_koopmanOp_onb hτ hr₂ hr₁ hr0 l.1 k.1, edmdOpMatrix_apply,
        collocationMatrix_apply, ← mul_sub, ← unitCircleMean_testFnHardy_eq hτ k.1 l.1,
        ← quadratureMean_testFnHardy_eq hτ m α k.1 l.1, norm_mul, norm_mul, norm_zpow, norm_zpow,
        zpow_neg, Complex.norm_real, Real.norm_of_nonneg hr0.le, zpow_natCast, zpow_natCast,
        mul_pow, mul_pow, inv_pow]
      have hquad := norm_unitCircleMean_sub_quadratureMean_le hr₁_pos hr₁_lt1 hm_pos α
        (testFnHardy hτ k.1 l.1)
      have hquad_sq :
          ‖unitCircleMean (testFnHardy hτ k.1 l.1) -
              quadratureMean m α (testFnHardy hτ k.1 l.1)‖ ^ 2 ≤
            c * ‖testFnHardy hτ k.1 l.1‖ ^ 2 := by
        calc ‖unitCircleMean (testFnHardy hτ k.1 l.1) -
                quadratureMean m α (testFnHardy hτ k.1 l.1)‖ ^ 2
            ≤ (Real.sqrt (2 / (1 - r₁ ^ 2)) * r₁ ^ m * ‖testFnHardy hτ k.1 l.1‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hquad 2
          _ = c * ‖testFnHardy hτ k.1 l.1‖ ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg zero_le_two h1mr₁_pos.le),
                ← pow_mul, mul_comm m 2]
      have hhardy := norm_sq_testFnHardy_le hτ k.1 l.1
      have hc_nn : 0 ≤ c := by positivity
      calc (r ^ l.1.natAbs) ^ 2 * ((r ^ k.1.natAbs) ^ 2)⁻¹ *
              ‖unitCircleMean (testFnHardy hτ k.1 l.1) -
                quadratureMean m α (testFnHardy hτ k.1 l.1)‖ ^ 2
          ≤ (r ^ l.1.natAbs) ^ 2 * ((r ^ k.1.natAbs) ^ 2)⁻¹ *
              (c * (2 * (r₃⁻¹ ^ k.1.natAbs * r₁⁻¹ ^ l.1.natAbs) ^ 2)) := by
            gcongr; exact hquad_sq.trans (mul_le_mul_of_nonneg_left hhardy hc_nn)
        _ = 2 * c * (((r * r₃) ^ 2)⁻¹ ^ k.1.natAbs * (r / r₁) ^ (2 * l.1.natAbs)) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, inv_pow, inv_pow,
              mul_pow, inv_pow, mul_pow, ← pow_mul, ← pow_mul, mul_inv, div_pow, div_eq_mul_inv,
              mul_comm k.1.natAbs 2, mul_comm l.1.natAbs 2]
            ring
    have hsum_le :
        (∑ k : Finset.Ioo (-(n : ℤ)) (n : ℤ), ∑ l : Finset.Ioo (-(n : ℤ)) (n : ℤ),
            ‖⟪AnnulusDualHardySpace.onb hr0 l.1,
                koopmanOp hτ hr₂ hr₁ (AnnulusDualHardySpace.onb hr0 k.1)⟫_ℂ -
                edmdOpMatrix τ r m α n l k‖ ^ 2) ≤
          2 * c *
            ((∑ k ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), ((r * r₃) ^ 2)⁻¹ ^ k.natAbs) *
              (∑ l ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), (r / r₁) ^ (2 * l.natAbs))) := by
      have hfactor :
          (∑ k : Finset.Ioo (-(n : ℤ)) (n : ℤ), ∑ l : Finset.Ioo (-(n : ℤ)) (n : ℤ),
              2 * c * (((r * r₃) ^ 2)⁻¹ ^ k.1.natAbs * (r / r₁) ^ (2 * l.1.natAbs))) =
            2 * c *
              ((∑ k ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), ((r * r₃) ^ 2)⁻¹ ^ k.natAbs) *
                (∑ l ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), (r / r₁) ^ (2 * l.natAbs))) := by
        symm
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_coe_sort]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_coe_sort]
      calc (∑ k : Finset.Ioo (-(n : ℤ)) (n : ℤ), ∑ l : Finset.Ioo (-(n : ℤ)) (n : ℤ),
              ‖⟪AnnulusDualHardySpace.onb hr0 l.1,
                  koopmanOp hτ hr₂ hr₁ (AnnulusDualHardySpace.onb hr0 k.1)⟫_ℂ -
                  edmdOpMatrix τ r m α n l k‖ ^ 2)
          ≤ ∑ k : Finset.Ioo (-(n : ℤ)) (n : ℤ), ∑ l : Finset.Ioo (-(n : ℤ)) (n : ℤ),
              2 * c * (((r * r₃) ^ 2)⁻¹ ^ k.1.natAbs * (r / r₁) ^ (2 * l.1.natAbs)) :=
            Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hterm k l
        _ = _ := hfactor
    have ha0 : 0 < (r * r₃) ^ 2 := by positivity
    have ha1 : (r * r₃) ^ 2 < 1 := by
      have hrr₃ : r * r₃ < 1 := by nlinarith
      nlinarith [mul_pos hr0 hr₃_pos]
    have hsum_k := sum_Ioo_inv_pow_natAbs_le ha0 ha1 n
    have hsum_l_raw :=
      sum_Ioo_pow_two_mul_natAbs_le (div_nonneg hr0.le hr₁_pos.le) ((div_lt_one hr₁_pos).mpr hr₁) n
    have hsum_l :
        ∑ l ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), (r / r₁) ^ (2 * l.natAbs) ≤
          (r₁ ^ 2 + r ^ 2) / (r₁ ^ 2 - r ^ 2) := by
      refine hsum_l_raw.trans_eq ?_
      have hden : r₁ ^ 2 - r ^ 2 ≠ 0 := by nlinarith
      field_simp [hr₁_pos.ne', hden]
    have hsum_k_nn : 0 ≤ ∑ k ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), ((r * r₃) ^ 2)⁻¹ ^ k.natAbs :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hsum_l_nn : 0 ≤ ∑ l ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), (r / r₁) ^ (2 * l.natAbs) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hK_sq : quadratureBoundConst r r₁ r₃ ^ 2 =
        8 * (r₁ ^ 2 + r ^ 2) / ((1 - r₁ ^ 2) * (r₁ ^ 2 - r ^ 2) * (1 - (r * r₃) ^ 2)) := by
      rw [quadratureBoundConst_def, Real.sq_sqrt]
      have hden : 0 < (1 - r₁ ^ 2) * (r₁ ^ 2 - r ^ 2) * (1 - (r * r₃) ^ 2) :=
        mul_pos (mul_pos h1mr₁_pos (by nlinarith)) (sub_pos.mpr ha1)
      positivity
    refine hsum_le.trans ?_
    calc 2 * c *
            ((∑ k ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), ((r * r₃) ^ 2)⁻¹ ^ k.natAbs) *
              (∑ l ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), (r / r₁) ^ (2 * l.natAbs)))
        ≤ 2 * c *
            (((2 / (1 - (r * r₃) ^ 2)) * ((r * r₃) ^ 2)⁻¹ ^ n) *
              ((r₁ ^ 2 + r ^ 2) / (r₁ ^ 2 - r ^ 2))) := by
          gcongr
      _ = (quadratureBoundConst r r₁ r₃ * (r₁ ^ m / (r * r₃) ^ n)) ^ 2 := by
          rw [show (quadratureBoundConst r r₁ r₃ * (r₁ ^ m / (r * r₃) ^ n)) ^ 2 =
              quadratureBoundConst r r₁ r₃ ^ 2 * (r₁ ^ m / (r * r₃) ^ n) ^ 2 from mul_pow _ _ 2,
            hK_sq, div_pow, ← pow_mul, mul_comm m 2, ← pow_mul, mul_comm n 2, inv_pow,
            mul_pow, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
            mul_inv, mul_inv,
            show (r ^ 2 * r₃ ^ 2) ^ n = (r * r₃) ^ (2 * n) by rw [← mul_pow, ← pow_mul]]
          dsimp only [c]
          rw [div_eq_mul_inv]
          ring
  rw [← Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg hK_nn hrate_nn)]
  exact Real.sqrt_le_sqrt hsq

/-- Operator-norm bound on the quadrature truncation error
`‖P_n C_\tau P_n - C_{\tau; m, n}‖ ≤ quadratureBoundConst r r₁ r₃ * (r₁ ^ m / (r * r₃) ^ n)`. -/
theorem norm_projFinite_comp_sub_edmdApproxOp_le {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) {m : ℕ} (hm : 1 ≤ m) (α : ℝ) (n : ℕ) :
    ‖AnnulusDualHardySpace.projFinite hr0 n ∘L koopmanOp hτ hr₂ hr₁ ∘L
        AnnulusDualHardySpace.projFinite hr0 n - edmdApproxOp hr0 τ m α n‖ ≤
      quadratureBoundConst r r₁ r₃ * (r₁ ^ m / (r * r₃) ^ n) := by
  have hfin :
      (AnnulusDualHardySpace.projFinite hr0 n ∘L koopmanOp hτ hr₂ hr₁ ∘L
          AnnulusDualHardySpace.projFinite hr0 n - edmdApproxOp hr0 τ m α n).hilbertSchmidtEnergy
        (AnnulusDualHardySpace.onb hr0) ≠ ⊤ := by
    rw [edmdApproxOp_def,
      AnnulusDualHardySpace.projFinite_comp_comp_projFinite_eq_matrixToDualHardyOp,
      ← AnnulusDualHardySpace.matrixToDualHardyOp_sub,
      AnnulusDualHardySpace.hilbertSchmidtEnergy_matrixToDualHardyOp]
    exact ne_of_lt (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.sum_lt_top.mpr fun _ _ ↦
      ENNReal.pow_lt_top eNorm_lt_top)
  exact (ContinuousLinearMap.norm_le_hilbertSchmidtNorm _ (AnnulusDualHardySpace.onb hr0)
    hfin).trans (hilbertSchmidtNorm_projFinite_comp_sub_edmdApproxOp_le hτ hr₂ hr₁ hr0 hm α n)

/-- Existence form of the finite-rank quadrature truncation bound. -/
theorem exists_hilbertSchmidtNorm_projFinite_comp_sub_edmdApproxOp_le {τ : ℂ → ℂ}
    {r r₁ r₂ r₃ : ℝ} (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃)
    (hr₂ : r₂ < r) (hr₁ : r < r₁) (hr0 : 0 < r) :
    ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → ∀ α : ℝ,
      (AnnulusDualHardySpace.projFinite hr0 n ∘L koopmanOp hτ hr₂ hr₁ ∘L
          AnnulusDualHardySpace.projFinite hr0 n - edmdApproxOp hr0 τ m α n).hilbertSchmidtNorm ≤
        K₂ * (r₁ ^ m / (r * r₃) ^ n) :=
  ⟨quadratureBoundConst r r₁ r₃,
    quadratureBoundConst_pos hτ.expansive.hr₃_pos
      (hτ.expansive.hr₃₂.trans (hτ.expansive.hr₂₁.trans hτ.expansive.hr₁_lt)) hr0 hr₁
      hτ.expansive.hr₁_lt,
    fun _ n hm _ α ↦
      hilbertSchmidtNorm_projFinite_comp_sub_edmdApproxOp_le hτ hr₂ hr₁ hr0 hm α n⟩

end TestFunctionsAndQuadratureTruncation

/-! ### 3. Main Hilbert–Schmidt and Operator-Norm Approximation Theorem -/

section MainApproximationTheorem

private lemma hilbertSchmidtEnergy_matrixToDualHardyOp_ne_top {r : ℝ} (hr0 : 0 < r) (n : ℕ)
    (A : Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ) :
    (AnnulusDualHardySpace.matrixToDualHardyOp hr0 n A).hilbertSchmidtEnergy
      (AnnulusDualHardySpace.onb hr0) ≠ ⊤ := by
  rw [AnnulusDualHardySpace.hilbertSchmidtEnergy_matrixToDualHardyOp]
  exact ne_of_lt (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.sum_lt_top.mpr fun _ _ ↦
    ENNReal.pow_lt_top eNorm_lt_top)

private lemma hilbertSchmidtEnergy_sub_ne_top {r : ℝ} (hr0 : 0 < r)
    {S T : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r}
    (hS : S.hilbertSchmidtEnergy (AnnulusDualHardySpace.onb hr0) ≠ ⊤)
    (hT : T.hilbertSchmidtEnergy (AnnulusDualHardySpace.onb hr0) ≠ ⊤) :
    (S - T).hilbertSchmidtEnergy (AnnulusDualHardySpace.onb hr0) ≠ ⊤ := by
  have hneg : (-T).hilbertSchmidtEnergy (AnnulusDualHardySpace.onb hr0) ≠ ⊤ := by
    rw [← neg_one_smul ℂ T, ContinuousLinearMap.hilbertSchmidtEnergy_smul]
    simpa [eNorm_neg] using hT
  have hrpow := ContinuousLinearMap.rpow_hilbertSchmidtEnergy_add_le S (-T)
    (AnnulusDualHardySpace.onb hr0)
  have hrpow_lt :
      (S - T).hilbertSchmidtEnergy (AnnulusDualHardySpace.onb hr0) ^ (1 / 2 : ℝ) < ⊤ := by
    rw [sub_eq_add_neg]
    exact hrpow.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.rpow_lt_top_of_nonneg (by positivity) hS,
        ENNReal.rpow_lt_top_of_nonneg (by positivity) hneg⟩)
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hrpow_lt
  exact lt_irrefl ⊤ hrpow_lt

/-- Finite Hilbert--Schmidt energy of the Galerkin truncation `P_n C_\tau P_n`. -/
theorem hilbertSchmidtEnergy_projFinite_comp_koopmanOp_ne_top {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) (n : ℕ) :
    (AnnulusDualHardySpace.projFinite hr0 n ∘L koopmanOp hτ hr₂ hr₁ ∘L
        AnnulusDualHardySpace.projFinite hr0 n).hilbertSchmidtEnergy
      (AnnulusDualHardySpace.onb hr0) ≠ ⊤ := by
  rw [AnnulusDualHardySpace.projFinite_comp_comp_projFinite_eq_matrixToDualHardyOp]
  exact hilbertSchmidtEnergy_matrixToDualHardyOp_ne_top hr0 n _

/-- Finite Hilbert--Schmidt energy of the finite-rank EDMD approximation `edmdApproxOp hr0 τ m α n`.
-/
theorem hilbertSchmidtEnergy_edmdApproxOp_ne_top {r : ℝ} (hr0 : 0 < r) (τ : ℂ → ℂ)
    (m : ℕ) (α : ℝ) (n : ℕ) :
    (edmdApproxOp hr0 τ m α n).hilbertSchmidtEnergy (AnnulusDualHardySpace.onb hr0) ≠ ⊤ := by
  rw [edmdApproxOp_def]
  exact hilbertSchmidtEnergy_matrixToDualHardyOp_ne_top hr0 n _

/-- Finite Hilbert--Schmidt energy of `koopmanOp hτ hr₂ hr₁ - edmdApproxOp hr0 τ m α n`. -/
theorem hilbertSchmidtEnergy_koopmanOp_sub_edmdApproxOp_ne_top {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) (m : ℕ) (α : ℝ) (n : ℕ) :
    (koopmanOp hτ hr₂ hr₁ - edmdApproxOp hr0 τ m α n).hilbertSchmidtEnergy
      (AnnulusDualHardySpace.onb hr0) ≠ ⊤ :=
  hilbertSchmidtEnergy_sub_ne_top hr0 (hilbertSchmidtEnergy_koopmanOp_ne_top hτ hr₂ hr₁ hr0)
    (hilbertSchmidtEnergy_edmdApproxOp_ne_top hr0 τ m α n)

/-- Hilbert--Schmidt approximation error bound combining Galerkin and quadrature errors:
`‖C_\tau - C_{\tau; m, n}‖_{S^2} ≤ K_1(r, r_1, r_2) max(r_2 / r, r / r_1)^n +`
`K_2(r, r_1, r_3) r_1^m / (r r_3)^n`. -/
theorem hilbertSchmidtNorm_koopmanOp_sub_edmdApproxOp_le {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) {m : ℕ} (hm : 1 ≤ m) (α : ℝ) (n : ℕ) :
    (koopmanOp hτ hr₂ hr₁ - edmdApproxOp hr0 τ m α n).hilbertSchmidtNorm ≤
      galerkinBoundConst r r₁ r₂ * (max (r₂ / r) (r / r₁)) ^ n +
        quadratureBoundConst r r₁ r₃ * (r₁ ^ m / (r * r₃) ^ n) := by
  let C := koopmanOp hτ hr₂ hr₁
  let P := AnnulusDualHardySpace.projFinite hr0 n
  let Cmn := edmdApproxOp hr0 τ m α n
  have hC : C.hilbertSchmidtEnergy (AnnulusDualHardySpace.onb hr0) ≠ ⊤ :=
    hilbertSchmidtEnergy_koopmanOp_ne_top hτ hr₂ hr₁ hr0
  have hPCP : (P ∘L C ∘L P).hilbertSchmidtEnergy (AnnulusDualHardySpace.onb hr0) ≠ ⊤ :=
    hilbertSchmidtEnergy_projFinite_comp_koopmanOp_ne_top hτ hr₂ hr₁ hr0 n
  have hsplit : C - Cmn = (C - P ∘L C ∘L P) + (P ∘L C ∘L P - Cmn) := by abel
  have htri := ContinuousLinearMap.hilbertSchmidtNorm_add_le (C - P ∘L C ∘L P) (P ∘L C ∘L P - Cmn)
    (AnnulusDualHardySpace.onb hr0) (hilbertSchmidtEnergy_sub_ne_top hr0 hC hPCP)
  rw [← hsplit] at htri
  exact htri.trans (add_le_add (hilbertSchmidtNorm_koopmanOp_sub_projFinite_le hτ hr₂ hr₁ hr0 n)
    (hilbertSchmidtNorm_projFinite_comp_sub_edmdApproxOp_le hτ hr₂ hr₁ hr0 hm α n))

/-- Operator-norm approximation error bound combining Galerkin and quadrature errors. -/
theorem norm_koopmanOp_sub_edmdApproxOp_le {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) {m : ℕ} (hm : 1 ≤ m) (α : ℝ) (n : ℕ) :
    ‖koopmanOp hτ hr₂ hr₁ - edmdApproxOp hr0 τ m α n‖ ≤
      galerkinBoundConst r r₁ r₂ * (max (r₂ / r) (r / r₁)) ^ n +
        quadratureBoundConst r r₁ r₃ * (r₁ ^ m / (r * r₃) ^ n) :=
  (ContinuousLinearMap.norm_le_hilbertSchmidtNorm _ (AnnulusDualHardySpace.onb hr0)
    (hilbertSchmidtEnergy_koopmanOp_sub_edmdApproxOp_ne_top hτ hr₂ hr₁ hr0 m α n)).trans
    (hilbertSchmidtNorm_koopmanOp_sub_edmdApproxOp_le hτ hr₂ hr₁ hr0 hm α n)

/-- Main approximation theorem at general intermediate radius $r \in (r_2, r_1)$:
$C_\tau$ is compact (and Hilbert--Schmidt) on $H^2(A_r^c)$ and there exist constants
$K_1, K_2 > 0$ such that both the Hilbert--Schmidt and operator norms of $C_\tau - C_{\tau; m, n}$
are bounded by $K_1 \max(r_2/r, r/r_1)^n + K_2 r_1^m / (r r_3)^n$ for all $m, n \ge 1$ and
$\alpha \in \mathbb{R}$. -/
theorem exists_hilbertSchmidtNorm_koopmanOp_sub_edmdApproxOp_le {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) :
    IsCompactOperator (koopmanOp hτ hr₂ hr₁) ∧
      ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → ∀ α : ℝ,
        (koopmanOp hτ hr₂ hr₁ - edmdApproxOp hr0 τ m α n).hilbertSchmidtNorm ≤
          K₁ * (max (r₂ / r) (r / r₁)) ^ n + K₂ * (r₁ ^ m / (r * r₃) ^ n) ∧
        ‖koopmanOp hτ hr₂ hr₁ - edmdApproxOp hr0 τ m α n‖ ≤
          K₁ * (max (r₂ / r) (r / r₁)) ^ n + K₂ * (r₁ ^ m / (r * r₃) ^ n) :=
  ⟨isCompactOperator_koopmanOp hτ hr₂ hr₁,
    galerkinBoundConst r r₁ r₂, quadratureBoundConst r r₁ r₃,
    galerkinBoundConst_pos (hτ.expansive.hr₃_pos.trans hτ.expansive.hr₃₂).le hr₂ hr₁,
    quadratureBoundConst_pos hτ.expansive.hr₃_pos
      (hτ.expansive.hr₃₂.trans (hτ.expansive.hr₂₁.trans hτ.expansive.hr₁_lt)) hr0 hr₁
      hτ.expansive.hr₁_lt,
    fun _ n hm _ α ↦
      ⟨hilbertSchmidtNorm_koopmanOp_sub_edmdApproxOp_le hτ hr₂ hr₁ hr0 hm α n,
        norm_koopmanOp_sub_edmdApproxOp_le hτ hr₂ hr₁ hr0 hm α n⟩⟩

/-- Positivity of the geometric-mean radius `Real.sqrt (r₁ * r₂)` for `0 < r₂ < r₁`. -/
theorem zero_lt_sqrt_mul_r₁ {r₁ r₂ : ℝ} (hr₂0 : 0 < r₂) (hr₂₁ : r₂ < r₁) :
    0 < Real.sqrt (r₁ * r₂) :=
  Real.sqrt_pos.mpr (mul_pos (hr₂0.trans hr₂₁) hr₂0)

/-- Lower bound `r₂ < Real.sqrt (r₁ * r₂)` for `0 < r₂ < r₁`. -/
theorem r₂_lt_sqrt_mul_r₁ {r₁ r₂ : ℝ} (hr₂0 : 0 < r₂) (hr₂₁ : r₂ < r₁) :
    r₂ < Real.sqrt (r₁ * r₂) := by
  nth_rw 1 [← Real.sqrt_sq hr₂0.le]
  exact Real.sqrt_lt_sqrt (sq_nonneg r₂) (by nlinarith)

/-- Upper bound `Real.sqrt (r₁ * r₂) < r₁` for `0 < r₂ < r₁`. -/
theorem sqrt_mul_r₁_lt_r₁ {r₁ r₂ : ℝ} (hr₂0 : 0 < r₂) (hr₂₁ : r₂ < r₁) :
    Real.sqrt (r₁ * r₂) < r₁ := by
  have hr₁0 : 0 < r₁ := hr₂0.trans hr₂₁
  rw [Real.sqrt_lt' hr₁0]
  nlinarith

private lemma r₂_div_sqrt_mul_eq {r₁ r₂ : ℝ} (hr₂0 : 0 < r₂) (hr₂₁ : r₂ < r₁) :
    r₂ / Real.sqrt (r₁ * r₂) = Real.sqrt (r₂ / r₁) := by
  have hr₁0 : 0 < r₁ := hr₂0.trans hr₂₁
  have hs_pos : 0 < Real.sqrt (r₁ * r₂) := zero_lt_sqrt_mul_r₁ hr₂0 hr₂₁
  have hsq : (r₂ / Real.sqrt (r₁ * r₂)) ^ 2 = (Real.sqrt (r₂ / r₁)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (mul_pos hr₁0 hr₂0).le, Real.sq_sqrt (div_pos hr₂0 hr₁0).le]
    field_simp [hr₁0.ne', hr₂0.ne']
  exact (sq_eq_sq₀ (div_nonneg hr₂0.le hs_pos.le) (Real.sqrt_nonneg _)).mp hsq

/-- Exact balance of the Galerkin ratios at the geometric-mean radius $r = \sqrt{r_1 r_2}$:
`max (r₂ / √(r₁ * r₂)) (√(r₁ * r₂) / r₁) = √(r₂ / r₁)`. -/
theorem max_div_eq_sqrt_r₂_div_r₁ {r₁ r₂ : ℝ} (hr₂0 : 0 < r₂) (hr₂₁ : r₂ < r₁) :
    max (r₂ / Real.sqrt (r₁ * r₂)) (Real.sqrt (r₁ * r₂) / r₁) = Real.sqrt (r₂ / r₁) := by
  have hr₁0 : 0 < r₁ := hr₂0.trans hr₂₁
  have hs_pos : 0 < Real.sqrt (r₁ * r₂) := zero_lt_sqrt_mul_r₁ hr₂0 hr₂₁
  have hright : Real.sqrt (r₁ * r₂) / r₁ = Real.sqrt (r₂ / r₁) := by
    have hsq : (Real.sqrt (r₁ * r₂) / r₁) ^ 2 = (Real.sqrt (r₂ / r₁)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (mul_pos hr₁0 hr₂0).le, Real.sq_sqrt (div_pos hr₂0 hr₁0).le]
      field_simp [hr₁0.ne']
    exact (sq_eq_sq₀ (div_nonneg hs_pos.le hr₁0.le) (Real.sqrt_nonneg _)).mp hsq
  rw [r₂_div_sqrt_mul_eq hr₂0 hr₂₁, hright, max_self]

/-- Strict threshold bound `2 < Real.log (r₂ * r₃) / Real.log r₁` for `0 < r₃ < r₂ < r₁ < 1`. -/
theorem two_lt_log_mul_div_log {r₁ r₂ r₃ : ℝ} (hr₃0 : 0 < r₃) (hr₃₂ : r₃ < r₂)
    (hr₂₁ : r₂ < r₁) (hr₁1 : r₁ < 1) :
    2 < Real.log (r₂ * r₃) / Real.log r₁ := by
  have hr₂0 : 0 < r₂ := hr₃0.trans hr₃₂
  have hr₁0 : 0 < r₁ := hr₂0.trans hr₂₁
  have hlog₁_neg : Real.log r₁ < 0 := Real.log_neg hr₁0 hr₁1
  have hprod_lt : r₂ * r₃ < r₁ ^ 2 := by
    have h := mul_lt_mul' hr₂₁.le (hr₃₂.trans hr₂₁) hr₃0.le hr₁0
    rwa [← sq] at h
  have hlog_lt : Real.log (r₂ * r₃) < 2 * Real.log r₁ := by
    simpa [Real.log_pow] using Real.log_lt_log (mul_pos hr₂0 hr₃0) hprod_lt
  exact (lt_div_iff_of_neg hlog₁_neg).mpr hlog_lt

/-- Any `(m, n)` satisfying the logarithmic threshold `(log (r₂ * r₃) / log r₁) * n ≤ m` satisfies
`2 * n ≤ m`. -/
theorem two_mul_le_of_log_ratio_le {r₁ r₂ r₃ : ℝ} (hr₃0 : 0 < r₃) (hr₃₂ : r₃ < r₂)
    (hr₂₁ : r₂ < r₁) (hr₁1 : r₁ < 1) {m n : ℕ}
    (hm : (Real.log (r₂ * r₃) / Real.log r₁) * (n : ℝ) ≤ (m : ℝ)) :
    2 * n ≤ m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h2 := two_lt_log_mul_div_log hr₃0 hr₃₂ hr₂₁ hr₁1
    have hmul : (2 : ℝ) * (n : ℝ) < (Real.log (r₂ * r₃) / Real.log r₁) * (n : ℝ) :=
      mul_lt_mul_of_pos_right h2 (Nat.cast_pos.mpr hn)
    exact_mod_cast (hmul.le.trans hm)

/-- At the optimal radius $r = \sqrt{r_1 r_2}$, the logarithmic threshold
`(log (r₂ * r₃) / log r₁) * n ≤ m` controls the quadrature error decay rate by `(√(r₂ / r₁)) ^ n`.
-/
theorem pow_div_pow_le_sqrt_div_of_log_ratio_le {r₁ r₂ r₃ : ℝ} (hr₃0 : 0 < r₃) (hr₃₂ : r₃ < r₂)
    (hr₂₁ : r₂ < r₁) (hr₁1 : r₁ < 1) {m n : ℕ}
    (hm : (Real.log (r₂ * r₃) / Real.log r₁) * (n : ℝ) ≤ (m : ℝ)) :
    r₁ ^ m / (Real.sqrt (r₁ * r₂) * r₃) ^ n ≤ (Real.sqrt (r₂ / r₁)) ^ n := by
  have hr₂0 : 0 < r₂ := hr₃0.trans hr₃₂
  have hr₁0 : 0 < r₁ := hr₂0.trans hr₂₁
  have hlog₁_neg : Real.log r₁ < 0 := Real.log_neg hr₁0 hr₁1
  have hlog_mul : (m : ℝ) * Real.log r₁ ≤ (n : ℝ) * Real.log (r₂ * r₃) := by
    have h := mul_le_mul_of_nonpos_right hm hlog₁_neg.le
    rwa [mul_comm (Real.log (r₂ * r₃) / Real.log r₁) (n : ℝ),
      mul_assoc, div_mul_cancel₀ _ hlog₁_neg.ne] at h
  have hexp_le : r₁ ^ m ≤ (r₂ * r₃) ^ n := by
    rw [← Real.rpow_natCast r₁ m, ← Real.rpow_natCast (r₂ * r₃) n,
      Real.rpow_def_of_pos hr₁0, Real.rpow_def_of_pos (mul_pos hr₂0 hr₃0)]
    exact Real.exp_le_exp.mpr (by simpa only [mul_comm] using hlog_mul)
  have hden_pos : 0 < (Real.sqrt (r₁ * r₂) * r₃) ^ n :=
    pow_pos (mul_pos (zero_lt_sqrt_mul_r₁ hr₂0 hr₂₁) hr₃0) n
  calc r₁ ^ m / (Real.sqrt (r₁ * r₂) * r₃) ^ n
      ≤ (r₂ * r₃) ^ n / (Real.sqrt (r₁ * r₂) * r₃) ^ n :=
        div_le_div_of_nonneg_right hexp_le hden_pos.le
    _ = (r₂ / Real.sqrt (r₁ * r₂)) ^ n := by
        rw [mul_pow, mul_pow, mul_div_mul_right _ _ (pow_ne_zero n hr₃0.ne'), ← div_pow]
    _ = (Real.sqrt (r₂ / r₁)) ^ n := by rw [r₂_div_sqrt_mul_eq hr₂0 hr₂₁]

/-- Optimal Hilbert--Schmidt and operator-norm convergence rate at $r = \sqrt{r_1 r_2}$:
when $m \ge \frac{\log(r_2 r_3)}{\log r_1} n$ and $n \ge 1$,
`‖C_\tau - C_{\tau; m, n}‖ ≤ ‖C_\tau - C_{\tau; m, n}‖_{S^2} ≤ K (√(r₂ / r₁)) ^ n`. -/
theorem edmd_hilbertSchmidtNorm_convergence_optimal {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃)
    (hr : r = Real.sqrt (r₁ * r₂)) (hr₂ : r₂ < r) (hr₁ : r < r₁) (hr0 : 0 < r) :
    IsCompactOperator (koopmanOp hτ hr₂ hr₁) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ (m n : ℕ), 1 ≤ n →
        (Real.log (r₂ * r₃) / Real.log r₁) * (n : ℝ) ≤ (m : ℝ) → ∀ α : ℝ,
          (koopmanOp hτ hr₂ hr₁ - edmdApproxOp hr0 τ m α n).hilbertSchmidtNorm ≤
            K * (Real.sqrt (r₂ / r₁)) ^ n ∧
          ‖koopmanOp hτ hr₂ hr₁ - edmdApproxOp hr0 τ m α n‖ ≤
            K * (Real.sqrt (r₂ / r₁)) ^ n := by
  obtain ⟨hc, K₁, K₂, hK₁, hK₂, hbd⟩ :=
    exists_hilbertSchmidtNorm_koopmanOp_sub_edmdApproxOp_le hτ hr₂ hr₁ hr0
  have hr₃0 : 0 < r₃ := hτ.expansive.hr₃_pos
  have hr₃₂ : r₃ < r₂ := hτ.expansive.hr₃₂
  have hr₂₁ : r₂ < r₁ := hτ.expansive.hr₂₁
  have hr₁1 : r₁ < 1 := hτ.expansive.hr₁_lt
  have hr₂0 : 0 < r₂ := hr₃0.trans hr₃₂
  refine ⟨hc, K₁ + K₂, add_pos hK₁ hK₂, fun m n hn hm_log α ↦ ?_⟩
  have hm_2n : 2 * n ≤ m := two_mul_le_of_log_ratio_le hr₃0 hr₃₂ hr₂₁ hr₁1 hm_log
  have hm : 1 ≤ m := by omega
  obtain ⟨hhs, hop⟩ := hbd m n hm hn α
  have hmax : max (r₂ / r) (r / r₁) = Real.sqrt (r₂ / r₁) := by
    rw [hr]; exact max_div_eq_sqrt_r₂_div_r₁ hr₂0 hr₂₁
  have hquad : r₁ ^ m / (r * r₃) ^ n ≤ (Real.sqrt (r₂ / r₁)) ^ n := by
    rw [hr]; exact pow_div_pow_le_sqrt_div_of_log_ratio_le hr₃0 hr₃₂ hr₂₁ hr₁1 hm_log
  have hcomb :
      K₁ * (max (r₂ / r) (r / r₁)) ^ n + K₂ * (r₁ ^ m / (r * r₃) ^ n) ≤
        (K₁ + K₂) * (Real.sqrt (r₂ / r₁)) ^ n := by
    rw [hmax, add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hquad hK₂.le)
  exact ⟨hhs.trans hcomb, hop.trans hcomb⟩

/-- Concrete non-degenerate optimal-radius convergence witness for the doubling map
$\tau(z) = z^2$ with $r_1 = 1/2$, $r_2 = 1/3$, $r_3 = 1/5$, and $r = \sqrt{1/6}$:
for all $n \ge 1$ and $m \ge 4 n$, `‖C_τ - C_{τ; m, n}‖_{S^2} ≤ K (√(2 / 3)) ^ n`. -/
theorem witness_sq_edmd_hilbertSchmidt_rate :
    let hτ := witness_sq.2.2
    let r := Real.sqrt ((1 / 2 : ℝ) * (1 / 3))
    let hr₂ : (1 / 3 : ℝ) < r := r₂_lt_sqrt_mul_r₁ (by norm_num) (by norm_num)
    let hr₁ : r < 1 / 2 := sqrt_mul_r₁_lt_r₁ (by norm_num) (by norm_num)
    let hr0 : 0 < r := zero_lt_sqrt_mul_r₁ (by norm_num) (by norm_num)
    IsCompactOperator (koopmanOp hτ hr₂ hr₁) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ (m n : ℕ), 1 ≤ n → 4 * n ≤ m → ∀ α : ℝ,
        (koopmanOp hτ hr₂ hr₁ - edmdApproxOp hr0 (fun z : ℂ ↦ z ^ 2) m α n).hilbertSchmidtNorm ≤
          K * (Real.sqrt (2 / 3)) ^ n ∧
        ‖koopmanOp hτ hr₂ hr₁ - edmdApproxOp hr0 (fun z : ℂ ↦ z ^ 2) m α n‖ ≤
          K * (Real.sqrt (2 / 3)) ^ n := by
  intro hτ r hr₂ hr₁ hr0
  obtain ⟨hc, K, hK, hbd⟩ := edmd_hilbertSchmidtNorm_convergence_optimal hτ rfl hr₂ hr₁ hr0
  have hlog_neg : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlog_lt : 4 * Real.log (1 / 2 : ℝ) < Real.log ((1 / 3 : ℝ) * (1 / 5)) := by
    simpa [Real.log_pow] using Real.log_lt_log (by norm_num : (0 : ℝ) < (1 / 2 : ℝ) ^ 4)
      (by norm_num : (1 / 2 : ℝ) ^ 4 < (1 / 3 : ℝ) * (1 / 5))
  have hratio_lt : Real.log ((1 / 3 : ℝ) * (1 / 5)) / Real.log (1 / 2 : ℝ) < 4 :=
    (div_lt_iff_of_neg hlog_neg).mpr hlog_lt
  have hdiv : ((1 / 3 : ℝ) / (1 / 2 : ℝ)) = 2 / 3 := by norm_num
  refine ⟨hc, K, hK, fun m n hn hm4 α ↦ ?_⟩
  have hm_log : (Real.log ((1 / 3 : ℝ) * (1 / 5)) / Real.log (1 / 2 : ℝ)) * (n : ℝ) ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right hratio_lt.le (Nat.cast_nonneg n)).trans (by exact_mod_cast hm4)
  simpa only [hdiv] using hbd m n hn hm_log α

end MainApproximationTheorem

end Papers.arxiv_2308_01467
