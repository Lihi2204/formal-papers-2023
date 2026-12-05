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
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns

import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# The Koopman Composition Operator on $H^2(A_r^c)$ and Galerkin Approximation

For a nonvanishing holomorphically $(r_2, r_3)$-expansive map $\tau$ on $A_{r_1}$ and any
intermediate radius $r \in (r_2, r_1)$, this module constructs the Koopman composition operator
$C_\tau : H^2(A_r^c) \to H^2(A_r^c)$ on `Complex.AnnulusDualHardySpace r`, establishes its
matrix-element decay by Cauchy contour shifting, proves that $C_\tau$ is Hilbert--Schmidt and
compact (with countable spectrum accumulating only at $0$, nonzero spectral points being
eigenvalues of finite algebraic multiplicity and finite Riesz ascent $\ge 1$), and proves
exponential Galerkin convergence of $P_n C_\tau P_n$ to $C_\tau$ in the Hilbert--Schmidt norm.

## Main declarations

- **Circle action and contour-shift matrix element bound**:
  - `circleLaurentCoeff_zpow_eq_unitCircleMean`,
    `circleLaurentCoeff_comp_zpow_eq_unitCircleMean`,
    `IsNonvanishingHolomorphicallyExpansive.continuousOn_sphere_zpow`.
  - `koopmanColumn`, `koopmanColumn_def`,
    `inner_onb_koopmanColumn`, `norm_inner_koopmanColumn_le`.
- **Koopman operator $C_\tau$, Hilbert--Schmidt compactness, and spectrum**:
  - `norm_koopmanColumn_le`, `summable_norm_sq_koopmanColumn`,
    `koopmanColumnSeq`, `koopmanColumnSeq_def`, `koopmanColumnSeq_apply`.
  - `koopmanOp`, `koopmanOp_def`, `koopmanOp_onb`, `koopmanOp_ofLaurentPolynomial`.
  - `inner_onb_koopmanOp_onb`, `norm_inner_koopmanOp_onb_le`, `norm_koopmanOp_onb_le`.
  - `hilbertSchmidtEnergy_koopmanOp_ne_top`, `summable_norm_sq_inner_koopmanOp`,
    `hilbertSchmidtNorm_koopmanOp_le`, `isCompactOperator_koopmanOp`.
  - `countable_spectrum_koopmanOp`, `finite_spectrum_norm_ge_koopmanOp`,
    `eq_zero_of_accPt_spectrum_koopmanOp`, `hasEigenvalue_of_mem_spectrum_ne_zero_koopmanOp`,
    `finiteDimensional_iteratedKernel_koopmanOp`, `exists_hasAscent_koopmanOp`.
- **Galerkin Hilbert--Schmidt approximation**:
  - `galerkinBoundConst`, `galerkinBoundConst_def`, `galerkinBoundConst_pos`.
  - `hilbertSchmidtNorm_koopmanOp_sub_projFinite_le`, `norm_koopmanOp_sub_projFinite_le`,
    `exists_hilbertSchmidtNorm_koopmanOp_sub_projFinite_le`.
- **Concrete non-degenerate witnesses**:
  - `witness_sq_koopmanOp_action`, `witness_inv_sq_koopmanOp_action`.

## Source correspondence

Corresponds to `mistwon_final.tex` (`arXiv:2308.01467`,
lines 542--689):
- Section 2 (`\label{lem:me}`, lines 544--597): `circleLaurentCoeff_zpow_eq_unitCircleMean`,
  `circleLaurentCoeff_comp_zpow_eq_unitCircleMean`, `koopmanColumn`, `inner_onb_koopmanColumn`,
  `norm_inner_koopmanColumn_le`, `inner_onb_koopmanOp_onb`, `norm_inner_koopmanOp_onb_le`.
- Section 2 (`\label{cor:HS}`, lines 598--609): `koopmanColumnSeq`, `koopmanOp`, `koopmanOp_onb`,
  `koopmanOp_ofLaurentPolynomial`, `norm_koopmanOp_onb_le`,
  `hilbertSchmidtEnergy_koopmanOp_ne_top`, `summable_norm_sq_inner_koopmanOp`,
  `hilbertSchmidtNorm_koopmanOp_le`, `isCompactOperator_koopmanOp`,
  `countable_spectrum_koopmanOp`, `finite_spectrum_norm_ge_koopmanOp`,
  `eq_zero_of_accPt_spectrum_koopmanOp`, `hasEigenvalue_of_mem_spectrum_ne_zero_koopmanOp`,
  `finiteDimensional_iteratedKernel_koopmanOp`, `exists_hasAscent_koopmanOp`.
- Section 2 (`\label{lem3}`, lines 635--681): `galerkinBoundConst`,
  `hilbertSchmidtNorm_koopmanOp_sub_projFinite_le`, `norm_koopmanOp_sub_projFinite_le`,
  `exists_hilbertSchmidtNorm_koopmanOp_sub_projFinite_le`.
-/

@[expose] public section

noncomputable section

open Complex Filter InnerProductSpace Metric Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2308_01467

/-! ### 1. Circle Action and Contour-Shift Matrix Element Bound -/

section CircleActionAndContourShift

/-- The `l`-th circle Laurent coefficient of `f` on `Metric.sphere 0 1` equals the unit-circle
mean of `z ↦ f z * z ^ (-l)`. -/
theorem circleLaurentCoeff_zpow_eq_unitCircleMean (f : ℂ → ℂ) (l : ℤ) :
    TauCeti.circleLaurentCoeff f 0 1 l = unitCircleMean (fun z ↦ f z * z ^ (-l)) := by
  rw [TauCeti.circleLaurentCoeff_def, unitCircleMean_def, circleIntegral]
  simp only [sub_zero, smul_eq_mul, deriv_circleMap, circleMap, zero_add, ofReal_one, one_mul]
  have hint :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) *
            (Complex.exp ((θ : ℂ) * Complex.I) ^ (-l - 1) *
              f (Complex.exp ((θ : ℂ) * Complex.I)))) =
        Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          f (Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) ^ (-l) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    set e := Complex.exp ((θ : ℂ) * Complex.I)
    have hpow : e * e ^ (-l - 1) = e ^ (-l) := by
      rw [← zpow_one_add₀ (Complex.exp_ne_zero _)]; congr 1; ring
    calc (e * Complex.I) * (e ^ (-l - 1) * f e) = Complex.I * (f e * (e * e ^ (-l - 1))) := by ring
      _ = Complex.I * (f e * e ^ (-l)) := by rw [hpow]
  rw [hint, ← mul_assoc]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  field_simp [hpi, Complex.I_ne_zero]

/-- The `l`-th circle Laurent coefficient of `z ↦ τ z ^ k` on `Metric.sphere 0 1` equals
`unitCircleMean (testFn τ k l)`. -/
theorem circleLaurentCoeff_comp_zpow_eq_unitCircleMean (τ : ℂ → ℂ) (k l : ℤ) :
    TauCeti.circleLaurentCoeff (fun z ↦ τ z ^ k) 0 1 l = unitCircleMean (testFn τ k l) :=
  (circleLaurentCoeff_zpow_eq_unitCircleMean (fun z ↦ τ z ^ k) l).trans
    (congrArg unitCircleMean (funext fun z ↦ (testFn_apply τ k l z).symm))

private lemma continuousOn_closedAnnulus_zpow {τ : ℂ → ℂ} {r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (k : ℤ) :
    ContinuousOn (fun z ↦ τ z ^ k) (Complex.closedAnnulus r₁ r₁⁻¹) :=
  hτ.expansive.analyticOn.continuousOn.zpow₀ k fun z hz ↦
    Or.inl (ne_zero_on_closedAnnulus hτ z hz)

private lemma differentiableAt_closedAnnulus_zpow {τ : ℂ → ℂ} {r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (k : ℤ) {z : ℂ}
    (hz : z ∈ Complex.closedAnnulus r₁ r₁⁻¹) :
    DifferentiableAt ℂ (fun w ↦ τ w ^ k) z :=
  (hτ.expansive.analyticOn z hz).differentiableAt.zpow
    (Or.inl (ne_zero_on_closedAnnulus hτ z hz))

private lemma sphere_one_subset_closedAnnulus_of_expansive {τ : ℂ → ℂ} {r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) :
    Metric.sphere (0 : ℂ) 1 ⊆ Complex.closedAnnulus r₁ r₁⁻¹ := fun z hz ↦ by
  have hr₁_pos : 0 < r₁ :=
    hτ.expansive.hr₃_pos.trans (hτ.expansive.hr₃₂.trans hτ.expansive.hr₂₁)
  rw [mem_sphere_zero_iff_norm] at hz
  rw [Complex.mem_closedAnnulus, hz]
  exact ⟨hτ.expansive.hr₁_lt.le, ((one_lt_inv₀ hr₁_pos).mpr hτ.expansive.hr₁_lt).le⟩

/-- For a nonvanishing holomorphically expansive map `τ`, every integer power `z ↦ τ z ^ k` is
continuous on `Metric.sphere 0 1`. -/
theorem IsNonvanishingHolomorphicallyExpansive.continuousOn_sphere_zpow {τ : ℂ → ℂ}
    {r₁ r₂ r₃ : ℝ} (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (k : ℤ) :
    ContinuousOn (fun z ↦ τ z ^ k) (Metric.sphere (0 : ℂ) 1) :=
  (continuousOn_closedAnnulus_zpow hτ k).mono (sphere_one_subset_closedAnnulus_of_expansive hτ)

/-- Image of the `k`-th orthonormal basis vector $e_k^c = r^{-|k|} z^k$ under the Koopman
composition map $f \mapsto f \circ \tau$ in `AnnulusDualHardySpace r`. -/
def koopmanColumn {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (k : ℤ) : AnnulusDualHardySpace r :=
  AnnulusDualHardySpace.ofCircleFun
    (hτ.expansive.hr₃_pos.trans (hτ.expansive.hr₃₂.trans hr₂))
    (hr₁.trans hτ.expansive.hr₁_lt).le
    (fun z ↦ (r : ℂ) ^ (-(k.natAbs : ℤ)) * τ z ^ k)
    (continuousOn_const.mul (hτ.continuousOn_sphere_zpow k))

/-- Definitional unfolding of `koopmanColumn`. -/
theorem koopmanColumn_def {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (k : ℤ) :
    koopmanColumn hτ hr₂ hr₁ k =
      AnnulusDualHardySpace.ofCircleFun hr0 hr1
        (fun z ↦ (r : ℂ) ^ (-(k.natAbs : ℤ)) * τ z ^ k)
        (continuousOn_const.mul (hτ.continuousOn_sphere_zpow k)) := rfl

/-- Matrix-element identity
`⟪e_l^c, koopmanColumn k⟫ = r^{|l|} * r^{-|k|} * unitCircleMean (testFn τ k l)`. -/
theorem inner_onb_koopmanColumn {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) (l k : ℤ) :
    ⟪AnnulusDualHardySpace.onb hr0 l, koopmanColumn hτ hr₂ hr₁ k⟫_ℂ =
      (r : ℂ) ^ (l.natAbs : ℤ) * (r : ℂ) ^ (-(k.natAbs : ℤ)) * unitCircleMean (testFn τ k l) := by
  have hr1 : r ≤ 1 := (hr₁.trans hτ.expansive.hr₁_lt).le
  rw [koopmanColumn_def hτ hr₂ hr₁ hr0 hr1 k, AnnulusDualHardySpace.inner_onb_ofCircleFun]
  simp_rw [← smul_eq_mul (a := (r : ℂ) ^ (-(k.natAbs : ℤ)))]
  rw [TauCeti.circleLaurentCoeff_smul, smul_eq_mul, circleLaurentCoeff_comp_zpow_eq_unitCircleMean,
    ← zpow_natCast (r : ℂ) l.natAbs, mul_assoc]

private lemma zpow_le_inv_pow_natAbs {r₁ : ℝ} (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ 1) (m : ℤ) :
    r₁ ^ m ≤ r₁⁻¹ ^ m.natAbs := by
  have hle : -(m.natAbs : ℤ) ≤ m := by rw [Int.natCast_natAbs]; exact neg_le.mp (neg_le_abs m)
  calc
    r₁ ^ m ≤ r₁ ^ (-(m.natAbs : ℤ)) := zpow_le_zpow_right_of_le_one₀ hr₁_pos hr₁_le hle
    _ = r₁⁻¹ ^ m.natAbs := by rw [zpow_neg, zpow_natCast, inv_pow]

private lemma norm_zpow_le_of_circle_bounds {τ : ℂ → ℂ} {r₂ R : ℝ} (hr₂_pos : 0 < r₂) (k : ℤ)
    (hbd : (0 ≤ k ∧ ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖τ z‖ < r₂) ∨
      (k < 0 ∧ ∀ z ∈ Metric.sphere (0 : ℂ) R, r₂⁻¹ < ‖τ z‖)) :
    ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖τ z ^ k‖ ≤ r₂ ^ k.natAbs := by
  intro z hz
  rcases hbd with ⟨hk, hlt⟩ | ⟨hk, hgt⟩
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [Int.natAbs_natCast, zpow_natCast, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hlt z hz).le m
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k)
    have hkm : k = -(m : ℤ) := by omega
    have hnat : k.natAbs = m := by rw [hkm, Int.natAbs_neg, Int.natAbs_natCast]
    have hinv_lt : ‖τ z‖⁻¹ < r₂ := by
      simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hr₂_pos) (hgt z hz)
    rw [hnat, hkm, zpow_neg, zpow_natCast, norm_inv, norm_pow, ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hinv_lt.le m

private lemma norm_circleLaurentCoeff_zpow_le {τ : ℂ → ℂ} {r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (k l : ℤ) :
    ‖TauCeti.circleLaurentCoeff (fun z ↦ τ z ^ k) 0 1 l‖ ≤ r₂ ^ k.natAbs * r₁⁻¹ ^ l.natAbs := by
  have hr₂_pos : 0 < r₂ := hτ.expansive.hr₃_pos.trans hτ.expansive.hr₃₂
  have hr₁_pos : 0 < r₁ := hr₂_pos.trans hτ.expansive.hr₂₁
  have hr₁_lt : r₁ < 1 := hτ.expansive.hr₁_lt
  have h1_lt_inv : 1 < r₁⁻¹ := (one_lt_inv₀ hr₁_pos).mpr hr₁_lt
  have hcont := continuousOn_closedAnnulus_zpow hτ k
  have hbound_inner : (∀ z ∈ Metric.sphere (0 : ℂ) r₁, ‖τ z ^ k‖ ≤ r₂ ^ k.natAbs) →
      ‖TauCeti.circleLaurentCoeff (fun z ↦ τ z ^ k) 0 1 l‖ ≤
        r₂ ^ k.natAbs * r₁⁻¹ ^ l.natAbs := fun hs ↦ by
    rw [TauCeti.circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable
      hr₁_pos hr₁_lt.le Set.countable_empty
      (hcont.mono fun z hz ↦ Complex.mem_closedAnnulus.mpr
        ⟨not_lt.mp (by simpa [mem_ball_zero_iff] using hz.2),
          (mem_closedBall_zero_iff.mp hz.1).trans h1_lt_inv.le⟩)
      (fun z hz ↦ differentiableAt_closedAnnulus_zpow hτ k (Complex.mem_closedAnnulus.mpr
        ⟨(not_le.mp (by simpa [mem_closedBall_zero_iff] using hz.1.2)).le,
          (mem_ball_zero_iff.mp hz.1.1).le.trans h1_lt_inv.le⟩)) l]
    exact (TauCeti.norm_circleLaurentCoeff_le hr₁_pos.le hs l).trans <| mul_le_mul_of_nonneg_left
      ((zpow_le_inv_pow_natAbs hr₁_pos hr₁_lt.le (-l)).trans_eq (by simp))
      (pow_nonneg hr₂_pos.le _)
  have hbound_outer : (∀ z ∈ Metric.sphere (0 : ℂ) r₁⁻¹, ‖τ z ^ k‖ ≤ r₂ ^ k.natAbs) →
      ‖TauCeti.circleLaurentCoeff (fun z ↦ τ z ^ k) 0 1 l‖ ≤
        r₂ ^ k.natAbs * r₁⁻¹ ^ l.natAbs := fun hs ↦ by
    rw [← TauCeti.circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable
      zero_lt_one h1_lt_inv.le Set.countable_empty
      (hcont.mono fun z hz ↦ Complex.mem_closedAnnulus.mpr
        ⟨hr₁_lt.le.trans (not_lt.mp (by simpa [mem_ball_zero_iff] using hz.2)),
          mem_closedBall_zero_iff.mp hz.1⟩)
      (fun z hz ↦ differentiableAt_closedAnnulus_zpow hτ k (Complex.mem_closedAnnulus.mpr
        ⟨hr₁_lt.le.trans (not_le.mp (by simpa [mem_closedBall_zero_iff] using hz.1.2)).le,
          (mem_ball_zero_iff.mp hz.1.1).le⟩)) l]
    refine (TauCeti.norm_circleLaurentCoeff_le (inv_pos.mpr hr₁_pos).le hs l).trans ?_
    rw [inv_zpow', neg_neg]
    exact mul_le_mul_of_nonneg_left (zpow_le_inv_pow_natAbs hr₁_pos hr₁_lt.le l)
      (pow_nonneg hr₂_pos.le _)
  rcases isHolomorphicallyExpansive_iff.mp hτ.expansive with hop | hrev <;>
    rcases le_or_gt 0 k with hk | hk
  · exact hbound_inner <| norm_zpow_le_of_circle_bounds hr₂_pos k
      (.inl ⟨hk, fun z hz ↦ (hop.inner_bounds z hz).2⟩)
  · exact hbound_outer <| norm_zpow_le_of_circle_bounds hr₂_pos k
      (.inr ⟨hk, fun z hz ↦ (hop.outer_bounds z hz).1⟩)
  · exact hbound_outer <| norm_zpow_le_of_circle_bounds hr₂_pos k
      (.inl ⟨hk, fun z hz ↦ (hrev.outer_bounds z hz).2⟩)
  · exact hbound_inner <| norm_zpow_le_of_circle_bounds hr₂_pos k
      (.inr ⟨hk, fun z hz ↦ (hrev.inner_bounds z hz).1⟩)

/-- Contour-shift matrix-element bound `‖⟪e_l^c, koopmanColumn k⟫‖ ≤ (r₂ / r)^|k| * (r / r₁)^|l|`.
-/
theorem norm_inner_koopmanColumn_le {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) (l k : ℤ) :
    ‖⟪AnnulusDualHardySpace.onb hr0 l, koopmanColumn hτ hr₂ hr₁ k⟫_ℂ‖ ≤
      (r₂ / r) ^ k.natAbs * (r / r₁) ^ l.natAbs := by
  have hr₂_pos : 0 < r₂ := hτ.expansive.hr₃_pos.trans hτ.expansive.hr₃₂
  have hr₁_pos : 0 < r₁ := hr0.trans hr₁
  rw [inner_onb_koopmanColumn hτ hr₂ hr₁ hr0 l k,
    ← circleLaurentCoeff_comp_zpow_eq_unitCircleMean, norm_mul, norm_mul, norm_zpow, norm_zpow,
    zpow_neg, Complex.norm_real, Real.norm_of_nonneg hr0.le, zpow_natCast, zpow_natCast]
  calc
    r ^ l.natAbs * (r ^ k.natAbs)⁻¹ * ‖TauCeti.circleLaurentCoeff (fun z ↦ τ z ^ k) 0 1 l‖
        ≤ r ^ l.natAbs * (r ^ k.natAbs)⁻¹ * (r₂ ^ k.natAbs * r₁⁻¹ ^ l.natAbs) := by
          gcongr; exact norm_circleLaurentCoeff_zpow_le hτ k l
    _ = (r₂ / r) ^ k.natAbs * (r / r₁) ^ l.natAbs := by
          rw [div_pow, div_pow, inv_eq_one_div, inv_eq_one_div]; ring

end CircleActionAndContourShift

/-! ### 2. Koopman Operator `C_\tau`, Hilbert–Schmidt Compactness, and Spectrum -/

section KoopmanOperatorAndSpectralTheory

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
  exact heq ▸ hs.of_nat_of_neg_add_one hs_neg

private lemma tsum_pow_two_mul_natAbs {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' k : ℤ, q ^ (2 * k.natAbs) = (1 + q ^ 2) / (1 - q ^ 2) := by
  have h := hasSum_pow_natAbs (sq_nonneg q) (by nlinarith : q ^ 2 < 1)
  simpa only [← pow_mul, mul_comm 2 _] using h.tsum_eq

private lemma summable_pow_two_mul_natAbs {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun k : ℤ ↦ q ^ (2 * k.natAbs) :=
  (hasSum_pow_natAbs (sq_nonneg q) (by nlinarith : q ^ 2 < 1)).summable.congr fun k ↦ by
    rw [← pow_mul, mul_comm 2 k.natAbs]

private lemma tsum_r_div_r₁_sq {r r₁ : ℝ} (hr0 : 0 ≤ r) (hr₁ : r < r₁) :
    ∑' l : ℤ, (r / r₁) ^ (2 * l.natAbs) = (r₁ ^ 2 + r ^ 2) / (r₁ ^ 2 - r ^ 2) := by
  have hr₁_pos : 0 < r₁ := hr0.trans_lt hr₁
  rw [tsum_pow_two_mul_natAbs (div_nonneg hr0 hr₁_pos.le) ((div_lt_one hr₁_pos).mpr hr₁)]
  have hne : r₁ ^ 2 - r ^ 2 ≠ 0 := by nlinarith
  field_simp [hr₁_pos.ne', hne]

private lemma tsum_r₂_div_r_sq {r r₂ : ℝ} (hr₂_nonneg : 0 ≤ r₂) (hr₂ : r₂ < r) :
    ∑' k : ℤ, (r₂ / r) ^ (2 * k.natAbs) = (r ^ 2 + r₂ ^ 2) / (r ^ 2 - r₂ ^ 2) := by
  have hr0 : 0 < r := hr₂_nonneg.trans_lt hr₂
  rw [tsum_pow_two_mul_natAbs (div_nonneg hr₂_nonneg hr0.le) ((div_lt_one hr0).mpr hr₂)]
  have hne : r ^ 2 - r₂ ^ 2 ≠ 0 := by nlinarith
  field_simp [hr0.ne', hne]

/-- Column norm bound `‖koopmanColumn k‖ ≤ √((r₁² + r²) / (r₁² - r²)) * (r₂ / r)^|k|`. -/
theorem norm_koopmanColumn_le {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (k : ℤ) :
    ‖koopmanColumn hτ hr₂ hr₁ k‖ ≤
      Real.sqrt ((r₁ ^ 2 + r ^ 2) / (r₁ ^ 2 - r ^ 2)) * (r₂ / r) ^ k.natAbs := by
  have hr₂_pos : 0 < r₂ := hτ.expansive.hr₃_pos.trans hτ.expansive.hr₃₂
  have hr0 : 0 < r := hr₂_pos.trans hr₂
  have hr₁_pos : 0 < r₁ := hr0.trans hr₁
  have hq : 0 ≤ r / r₁ ∧ r / r₁ < 1 := ⟨div_nonneg hr0.le hr₁_pos.le, (div_lt_one hr₁_pos).mpr hr₁⟩
  have hcol_sq :
      ‖koopmanColumn hτ hr₂ hr₁ k‖ ^ 2 ≤
        ((r₁ ^ 2 + r ^ 2) / (r₁ ^ 2 - r ^ 2)) * ((r₂ / r) ^ k.natAbs) ^ 2 := by
    rw [← (AnnulusDualHardySpace.onb hr0).tsum_norm_sq_inner]
    have hs_rhs : Summable fun l : ℤ ↦ ((r₂ / r) ^ k.natAbs) ^ 2 * (r / r₁) ^ (2 * l.natAbs) :=
      (summable_pow_two_mul_natAbs hq.1 hq.2).mul_left _
    have hle :
        ∑' l : ℤ, ‖⟪AnnulusDualHardySpace.onb hr0 l, koopmanColumn hτ hr₂ hr₁ k⟫_ℂ‖ ^ 2 ≤
          ∑' l : ℤ, ((r₂ / r) ^ k.natAbs) ^ 2 * (r / r₁) ^ (2 * l.natAbs) := by
      refine ((AnnulusDualHardySpace.onb hr0).summable_norm_sq_inner _).tsum_le_tsum
        (fun l ↦ ?_) hs_rhs
      calc
        ‖⟪AnnulusDualHardySpace.onb hr0 l, koopmanColumn hτ hr₂ hr₁ k⟫_ℂ‖ ^ 2
            ≤ ((r₂ / r) ^ k.natAbs * (r / r₁) ^ l.natAbs) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_koopmanColumn_le hτ hr₂ hr₁ hr0 l k) 2
        _ = ((r₂ / r) ^ k.natAbs) ^ 2 * (r / r₁) ^ (2 * l.natAbs) := by
          rw [mul_pow]; congr 1; rw [← pow_mul, mul_comm l.natAbs 2]
    refine hle.trans_eq ?_
    rw [tsum_mul_left, tsum_r_div_r₁_sq hr0.le hr₁, mul_comm]
  have hC_nonneg : 0 ≤ (r₁ ^ 2 + r ^ 2) / (r₁ ^ 2 - r ^ 2) :=
    div_nonneg (by positivity) (by nlinarith)
  rw [← Real.sqrt_sq (norm_nonneg (koopmanColumn hτ hr₂ hr₁ k)),
    ← Real.sqrt_sq (pow_nonneg (div_nonneg hr₂_pos.le hr0.le) k.natAbs),
    ← Real.sqrt_mul hC_nonneg]
  exact Real.sqrt_le_sqrt hcol_sq

/-- Square-summability of the Koopman column family `k ↦ ‖koopmanColumn hτ hr₂ hr₁ k‖ ^ 2`. -/
theorem summable_norm_sq_koopmanColumn {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁) :
    Summable fun k : ℤ ↦ ‖koopmanColumn hτ hr₂ hr₁ k‖ ^ 2 := by
  have hr₂_pos : 0 < r₂ := hτ.expansive.hr₃_pos.trans hτ.expansive.hr₃₂
  have hr0 : 0 < r := hr₂_pos.trans hr₂
  have hs_geom :
      Summable fun k : ℤ ↦
        (Real.sqrt ((r₁ ^ 2 + r ^ 2) / (r₁ ^ 2 - r ^ 2))) ^ 2 * (r₂ / r) ^ (2 * k.natAbs) :=
    (summable_pow_two_mul_natAbs (div_nonneg hr₂_pos.le hr0.le)
      ((div_lt_one hr0).mpr hr₂)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hs_geom
  calc
    ‖koopmanColumn hτ hr₂ hr₁ k‖ ^ 2
        ≤ (Real.sqrt ((r₁ ^ 2 + r ^ 2) / (r₁ ^ 2 - r ^ 2)) * (r₂ / r) ^ k.natAbs) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_koopmanColumn_le hτ hr₂ hr₁ k) 2
    _ = (Real.sqrt ((r₁ ^ 2 + r ^ 2) / (r₁ ^ 2 - r ^ 2))) ^ 2 * (r₂ / r) ^ (2 * k.natAbs) := by
      rw [mul_pow]; congr 1; rw [← pow_mul, mul_comm k.natAbs 2]

/-- The `ℓ²(ℤ, H²(A_r^c))` sequence of Koopman columns `(C_\tau e_k^c)_{k \in \mathbb{Z}}`. -/
def koopmanColumnSeq {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁) :
    lp (fun _ : ℤ ↦ AnnulusDualHardySpace r) 2 :=
  ⟨koopmanColumn hτ hr₂ hr₁,
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mpr (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        summable_norm_sq_koopmanColumn hτ hr₂ hr₁)⟩

/-- Definitional unfolding of `koopmanColumnSeq`. -/
theorem koopmanColumnSeq_def {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁) :
    koopmanColumnSeq hτ hr₂ hr₁ =
      ⟨koopmanColumn hτ hr₂ hr₁,
        (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mpr (by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            summable_norm_sq_koopmanColumn hτ hr₂ hr₁)⟩ := rfl

@[simp]
theorem koopmanColumnSeq_apply {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (k : ℤ) : koopmanColumnSeq hτ hr₂ hr₁ k = koopmanColumn hτ hr₂ hr₁ k := rfl

/-- The Koopman composition operator $C_\tau : H^2(A_r^c) \to H^2(A_r^c)$ constructed as the
column operator associated with `koopmanColumnSeq hτ hr₂ hr₁`. -/
def koopmanOp {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁) :
    AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r :=
  (AnnulusDualHardySpace.onb
    (hτ.expansive.hr₃_pos.trans (hτ.expansive.hr₃₂.trans hr₂))).columnOperator
    (koopmanColumnSeq hτ hr₂ hr₁)

/-- Definitional unfolding of `koopmanOp`. -/
theorem koopmanOp_def {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) :
    koopmanOp hτ hr₂ hr₁ =
      (AnnulusDualHardySpace.onb hr0).columnOperator (koopmanColumnSeq hτ hr₂ hr₁) := rfl

/-- Action of `koopmanOp` on the orthonormal basis vector `AnnulusDualHardySpace.onb hr0 k`. -/
@[simp]
theorem koopmanOp_onb {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) (k : ℤ) :
    koopmanOp hτ hr₂ hr₁ (AnnulusDualHardySpace.onb hr0 k) = koopmanColumn hτ hr₂ hr₁ k := by
  rw [koopmanOp_def hτ hr₂ hr₁ hr0, HilbertBasis.columnOperator_apply_self, koopmanColumnSeq_apply]

private lemma ofCircleFun_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    AnnulusDualHardySpace.ofCircleFun hr0 hr1 (fun _ ↦ (0 : ℂ)) continuousOn_const = 0 := by
  rw [AnnulusDualHardySpace.ofCircleFun_def,
    show AnnulusDualHardySpace.circleContinuousOfContinuousOn (fun _ ↦ (0 : ℂ))
        continuousOn_const = 0 by ext t; simp,
    map_zero]

private lemma ofCircleFun_finset_sum {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (s : Finset ℤ)
    (f : ℤ → ℂ → ℂ) (hf : ∀ k : ℤ, ContinuousOn (f k) (Metric.sphere (0 : ℂ) 1)) :
    (∑ k ∈ s, AnnulusDualHardySpace.ofCircleFun hr0 hr1 (f k) (hf k)) =
      AnnulusDualHardySpace.ofCircleFun hr0 hr1 (fun z ↦ ∑ k ∈ s, f k z)
        (continuousOn_finsetSum s fun k _ ↦ hf k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (ofCircleFun_zero hr0 hr1).symm
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← AnnulusDualHardySpace.ofCircleFun_add hr0 hr1]
    exact AnnulusDualHardySpace.ofCircleFun_congr hr0 hr1 _ _ fun z _ ↦ by
      simp [Finset.sum_insert ha]

/-- On any Laurent polynomial `p`, `koopmanOp` acts by composition `p ∘ τ` on `Metric.sphere 0 1`.
-/
theorem koopmanOp_ofLaurentPolynomial {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (p : LaurentPolynomial ℂ) :
    koopmanOp hτ hr₂ hr₁ (AnnulusDualHardySpace.ofLaurentPolynomial r p) =
      AnnulusDualHardySpace.ofCircleFun hr0 hr1
        (fun z ↦ ∑ k ∈ p.coeff.support, p.coeff k * τ z ^ k)
        (continuousOn_finsetSum _ fun k _ ↦
          continuousOn_const.mul (hτ.continuousOn_sphere_zpow k)) := by
  have hp : p = ∑ k ∈ p.coeff.support, p.coeff k • LaurentPolynomial.T k := by
    ext m
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    by_cases hm : m ∈ p.coeff.support
    · simp [hm, AddMonoidAlgebra.coeff_smul, LaurentPolynomial.T_apply, eq_comm]
    · simp only [AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        LaurentPolynomial.T_apply, mul_ite, mul_one, mul_zero, Finsupp.notMem_support_iff.mp hm]
      exact (Finset.sum_eq_zero fun k hk ↦ by
        have hkm : k ≠ m := fun h ↦ hm (h ▸ hk)
        simp [hkm]).symm
  nth_rw 1 [hp]
  rw [map_sum, map_sum]
  have hterm :
      ∀ k ∈ p.coeff.support,
        koopmanOp hτ hr₂ hr₁
            (AnnulusDualHardySpace.ofLaurentPolynomial r (p.coeff k • LaurentPolynomial.T k)) =
          AnnulusDualHardySpace.ofCircleFun hr0 hr1 (fun z ↦ p.coeff k * τ z ^ k)
            (continuousOn_const.mul (hτ.continuousOn_sphere_zpow k)) := by
    intro k _
    rw [map_smul, map_smul, AnnulusDualHardySpace.ofLaurentPolynomial_T_eq_smul_onb hr0, map_smul,
      koopmanOp_onb hτ hr₂ hr₁ hr0 k, koopmanColumn_def hτ hr₂ hr₁ hr0 hr1 k, smul_smul,
      ← AnnulusDualHardySpace.ofCircleFun_smul hr0 hr1]
    refine AnnulusDualHardySpace.ofCircleFun_congr hr0 hr1 _ _ fun z _ ↦ ?_
    have hpow : (r : ℂ) ^ k.natAbs * (r : ℂ) ^ (-(k.natAbs : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast,
        mul_inv_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr0.ne'))]
    calc
      (p.coeff k * (r : ℂ) ^ k.natAbs) * ((r : ℂ) ^ (-(k.natAbs : ℤ)) * τ z ^ k)
          = p.coeff k * (((r : ℂ) ^ k.natAbs * (r : ℂ) ^ (-(k.natAbs : ℤ))) * τ z ^ k) := by
            ring
      _ = p.coeff k * τ z ^ k := by rw [hpow, one_mul]
  rw [Finset.sum_congr rfl hterm]
  exact ofCircleFun_finset_sum hr0 hr1 p.coeff.support (fun k z ↦ p.coeff k * τ z ^ k)
    (fun k ↦ continuousOn_const.mul (hτ.continuousOn_sphere_zpow k))

/-- Matrix-entry identity
`⟪e_l^c, C_\tau e_k^c⟫ = r^{|l|} * r^{-|k|} * unitCircleMean (testFn τ k l)`. -/
theorem inner_onb_koopmanOp_onb {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) (l k : ℤ) :
    ⟪AnnulusDualHardySpace.onb hr0 l,
      koopmanOp hτ hr₂ hr₁ (AnnulusDualHardySpace.onb hr0 k)⟫_ℂ =
      (r : ℂ) ^ (l.natAbs : ℤ) * (r : ℂ) ^ (-(k.natAbs : ℤ)) * unitCircleMean (testFn τ k l) := by
  rw [koopmanOp_onb hτ hr₂ hr₁ hr0 k, inner_onb_koopmanColumn]

/-- Contour-shift matrix-element bound `‖⟪e_l^c, C_\tau e_k^c⟫‖ ≤ (r₂ / r)^|k| * (r / r₁)^|l|`.
-/
theorem norm_inner_koopmanOp_onb_le {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) (l k : ℤ) :
    ‖⟪AnnulusDualHardySpace.onb hr0 l,
        koopmanOp hτ hr₂ hr₁ (AnnulusDualHardySpace.onb hr0 k)⟫_ℂ‖ ≤
      (r₂ / r) ^ k.natAbs * (r / r₁) ^ l.natAbs := by
  rw [koopmanOp_onb hτ hr₂ hr₁ hr0 k]
  exact norm_inner_koopmanColumn_le hτ hr₂ hr₁ hr0 l k

/-- Column norm bound `‖C_\tau e_k^c‖ ≤ √((r₁² + r²) / (r₁² - r²)) * (r₂ / r)^|k|`. -/
theorem norm_koopmanOp_onb_le {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) (k : ℤ) :
    ‖koopmanOp hτ hr₂ hr₁ (AnnulusDualHardySpace.onb hr0 k)‖ ≤
      Real.sqrt ((r₁ ^ 2 + r ^ 2) / (r₁ ^ 2 - r ^ 2)) * (r₂ / r) ^ k.natAbs := by
  rw [koopmanOp_onb hτ hr₂ hr₁ hr0 k]
  exact norm_koopmanColumn_le hτ hr₂ hr₁ k

/-- The Koopman operator `koopmanOp hτ hr₂ hr₁` has finite Hilbert–Schmidt energy. -/
theorem hilbertSchmidtEnergy_koopmanOp_ne_top {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) :
    (koopmanOp hτ hr₂ hr₁).hilbertSchmidtEnergy (AnnulusDualHardySpace.onb hr0) ≠ ⊤ := by
  rw [koopmanOp_def hτ hr₂ hr₁ hr0, HilbertBasis.hilbertSchmidtEnergy_columnOperator]
  exact ENNReal.pow_ne_top eNorm_ne_top

/-- Square-summability of the matrix entries `‖⟪e_l^c, C_\tau e_k^c⟫‖ ^ 2` over `ℤ × ℤ`. -/
theorem summable_norm_sq_inner_koopmanOp {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) :
    Summable fun p : ℤ × ℤ ↦
      ‖⟪AnnulusDualHardySpace.onb hr0 p.2,
          koopmanOp hτ hr₂ hr₁ (AnnulusDualHardySpace.onb hr0 p.1)⟫_ℂ‖ ^ 2 :=
  (AnnulusDualHardySpace.hilbertSchmidtEnergy_onb_ne_top_iff_summable hr0 _).mp
    (hilbertSchmidtEnergy_koopmanOp_ne_top hτ hr₂ hr₁ hr0)

/-- Hilbert–Schmidt norm bound for `koopmanOp hτ hr₂ hr₁`:
`‖C_\tau‖_{S^2} ≤ √(((r² + r₂²)(r₁² + r²)) / ((r² - r₂²)(r₁² - r²)))`. -/
theorem hilbertSchmidtNorm_koopmanOp_le {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁) :
    (koopmanOp hτ hr₂ hr₁).hilbertSchmidtNorm ≤
      Real.sqrt (((r ^ 2 + r₂ ^ 2) * (r₁ ^ 2 + r ^ 2)) /
        ((r ^ 2 - r₂ ^ 2) * (r₁ ^ 2 - r ^ 2))) := by
  have hr₂_pos : 0 < r₂ := hτ.expansive.hr₃_pos.trans hτ.expansive.hr₃₂
  have hr0 : 0 < r := hr₂_pos.trans hr₂
  have hs_geom :
      Summable fun k : ℤ ↦ ((r₁ ^ 2 + r ^ 2) / (r₁ ^ 2 - r ^ 2)) * (r₂ / r) ^ (2 * k.natAbs) :=
    (summable_pow_two_mul_natAbs (div_nonneg hr₂_pos.le hr0.le)
      ((div_lt_one hr0).mpr hr₂)).mul_left _
  have hsq :
      (koopmanOp hτ hr₂ hr₁).hilbertSchmidtNorm ^ 2 ≤
        ((r ^ 2 + r₂ ^ 2) * (r₁ ^ 2 + r ^ 2)) / ((r ^ 2 - r₂ ^ 2) * (r₁ ^ 2 - r ^ 2)) := by
    rw [koopmanOp_def hτ hr₂ hr₁ hr0, HilbertBasis.hilbertSchmidtNorm_columnOperator]
    have hnorm := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (koopmanColumnSeq hτ hr₂ hr₁)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, koopmanColumnSeq_apply] at hnorm
    rw [hnorm]
    calc
      ∑' k : ℤ, ‖koopmanColumn hτ hr₂ hr₁ k‖ ^ 2
          ≤ ∑' k : ℤ, ((r₁ ^ 2 + r ^ 2) / (r₁ ^ 2 - r ^ 2)) * (r₂ / r) ^ (2 * k.natAbs) := by
        refine (summable_norm_sq_koopmanColumn hτ hr₂ hr₁).tsum_le_tsum (fun k ↦ ?_) hs_geom
        have hC_nn : 0 ≤ (r₁ ^ 2 + r ^ 2) / (r₁ ^ 2 - r ^ 2) := by
          have : 0 < r₁ ^ 2 - r ^ 2 := by nlinarith
          positivity
        calc
          ‖koopmanColumn hτ hr₂ hr₁ k‖ ^ 2
              ≤ (Real.sqrt ((r₁ ^ 2 + r ^ 2) / (r₁ ^ 2 - r ^ 2)) * (r₂ / r) ^ k.natAbs) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_koopmanColumn_le hτ hr₂ hr₁ k) 2
          _ = ((r₁ ^ 2 + r ^ 2) / (r₁ ^ 2 - r ^ 2)) * (r₂ / r) ^ (2 * k.natAbs) := by
            rw [mul_pow, Real.sq_sqrt hC_nn, ← pow_mul, mul_comm k.natAbs 2]
      _ = ((r₁ ^ 2 + r ^ 2) / (r₁ ^ 2 - r ^ 2)) * ((r ^ 2 + r₂ ^ 2) / (r ^ 2 - r₂ ^ 2)) := by
        rw [tsum_mul_left, tsum_r₂_div_r_sq hr₂_pos.le hr₂]
      _ = ((r ^ 2 + r₂ ^ 2) * (r₁ ^ 2 + r ^ 2)) / ((r ^ 2 - r₂ ^ 2) * (r₁ ^ 2 - r ^ 2)) := by
        rw [div_mul_div_comm]; ring
  rw [← Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-- The Koopman operator `koopmanOp hτ hr₂ hr₁` is a compact operator on `AnnulusDualHardySpace r`.
-/
theorem isCompactOperator_koopmanOp {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁) :
    IsCompactOperator (koopmanOp hτ hr₂ hr₁) :=
  ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top
    (hilbertSchmidtEnergy_koopmanOp_ne_top hτ hr₂ hr₁
      (hτ.expansive.hr₃_pos.trans (hτ.expansive.hr₃₂.trans hr₂)))

/-- The spectrum of `koopmanOp hτ hr₂ hr₁` is countable. -/
theorem countable_spectrum_koopmanOp {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁) :
    (spectrum ℂ (koopmanOp hτ hr₂ hr₁)).Countable :=
  (isCompactOperator_koopmanOp hτ hr₂ hr₁).countable_spectrum

/-- For every `ε > 0`, only finitely many spectral points of `koopmanOp hτ hr₂ hr₁` have modulus
at least `ε`. -/
theorem finite_spectrum_norm_ge_koopmanOp {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁) :
    ∀ ε > 0, {μ ∈ spectrum ℂ (koopmanOp hτ hr₂ hr₁) | ε ≤ ‖μ‖}.Finite :=
  fun _ hε ↦ (isCompactOperator_koopmanOp hτ hr₂ hr₁).finite_spectrum_norm_ge hε

/-- Zero is the only possible accumulation point of `spectrum ℂ (koopmanOp hτ hr₂ hr₁)`. -/
theorem eq_zero_of_accPt_spectrum_koopmanOp {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    {μ : ℂ} (hμ : AccPt μ (𝓟 (spectrum ℂ (koopmanOp hτ hr₂ hr₁)))) : μ = 0 :=
  (isCompactOperator_koopmanOp hτ hr₂ hr₁).eq_zero_of_accPt_spectrum hμ

/-- Every nonzero point in `spectrum ℂ (koopmanOp hτ hr₂ hr₁)` is an eigenvalue. -/
theorem hasEigenvalue_of_mem_spectrum_ne_zero_koopmanOp {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    {μ : ℂ} (hμ_spec : μ ∈ spectrum ℂ (koopmanOp hτ hr₂ hr₁)) (hμ : μ ≠ 0) :
    Module.End.HasEigenvalue
      ((koopmanOp hτ hr₂ hr₁ : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r) :
        AnnulusDualHardySpace r →ₗ[ℂ] AnnulusDualHardySpace r)
      μ :=
  ((isCompactOperator_koopmanOp hτ hr₂ hr₁).hasEigenvalue_iff_mem_spectrum hμ).mpr hμ_spec

/-- Every iterated kernel `ker ((μ • 1 - C_\tau)^k)` for `μ ≠ 0` is finite-dimensional. -/
theorem finiteDimensional_iteratedKernel_koopmanOp {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    {μ : ℂ} (hμ : μ ≠ 0) (k : ℕ) :
    FiniteDimensional ℂ (ContinuousLinearMap.iteratedKernel (koopmanOp hτ hr₂ hr₁) μ k) :=
  ContinuousLinearMap.finiteDimensional_iteratedKernel_of_isCompactOperator
    (isCompactOperator_koopmanOp hτ hr₂ hr₁) hμ k

/-- Every nonzero spectral point `μ` of `koopmanOp hτ hr₂ hr₁` has finite Riesz ascent `p ≥ 1`. -/
theorem exists_hasAscent_koopmanOp {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    {μ : ℂ} (hμ_spec : μ ∈ spectrum ℂ (koopmanOp hτ hr₂ hr₁)) (hμ : μ ≠ 0) :
    ∃ p : ℕ, 1 ≤ p ∧ ContinuousLinearMap.HasAscent (koopmanOp hτ hr₂ hr₁) μ p := by
  obtain ⟨p, hp⟩ := ContinuousLinearMap.exists_hasAscent_of_isCompactOperator
    (isCompactOperator_koopmanOp hτ hr₂ hr₁) hμ
  refine ⟨p, ?_, hp⟩
  by_contra hp0
  have hp_zero : p = 0 := by omega
  subst hp_zero
  obtain ⟨v, hv⟩ :=
    (hasEigenvalue_of_mem_spectrum_ne_zero_koopmanOp hτ hr₂ hr₁ hμ_spec hμ).exists_hasEigenvector
  have hv_ker1 : v ∈ ContinuousLinearMap.iteratedKernel (koopmanOp hτ hr₂ hr₁) μ 1 := by
    rw [ContinuousLinearMap.mem_iteratedKernel_iff, pow_one,
      ContinuousLinearMap.shiftedCLM_apply,
      show (koopmanOp hτ hr₂ hr₁) v = μ • v from hv.apply_eq_smul, sub_self]
  rw [hp.1, ContinuousLinearMap.iteratedKernel_zero, Submodule.mem_bot] at hv_ker1
  exact hv.2 hv_ker1

end KoopmanOperatorAndSpectralTheory

/-! ### 3. Galerkin Hilbert–Schmidt Approximation -/

section GalerkinApproximation

private lemma hasSum_ite_natAbs_ge {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∃ s : ℝ, s ≤ (2 / (1 - q)) * q ^ n ∧
      HasSum (fun k : ℤ ↦ if n ≤ k.natAbs then q ^ k.natAbs else 0) s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨(1 + q) / (1 - q), ?_, (hasSum_pow_natAbs hq0 hq1).congr_fun fun k ↦ by simp⟩
    rw [pow_zero, mul_one, div_le_div_iff_of_pos_right (sub_pos.mpr hq1)]; linarith
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let f : ℤ → ℝ := fun k ↦ if m + 1 ≤ k.natAbs then q ^ k.natAbs else 0
    have hs : HasSum (fun j : ℕ ↦ q ^ (m + 1) * q ^ j) (q ^ (m + 1) * (1 - q)⁻¹) :=
      (hasSum_geometric_of_lt_one hq0 hq1).mul_left (q ^ (m + 1))
    have hadd : ∀ (g : ℕ → ℝ) (k₀ : ℕ),
        (∀ j, g (j + k₀) = q ^ (m + 1) * q ^ j) → (∀ i < k₀, g i = 0) →
          HasSum g (q ^ (m + 1) * (1 - q)⁻¹) := fun g k₀ h1 h0 ↦ by
      have hnat := (hasSum_nat_add_iff (f := g) k₀).mp (hs.congr_fun fun j ↦ (h1 j))
      rwa [Finset.sum_eq_zero (fun i hi ↦ h0 i (Finset.mem_range.mp hi)), add_zero] at hnat
    have hs_pos := hadd (fun j ↦ f j) (m + 1)
      (fun j ↦ by
        dsimp only [f]; rw [Int.natAbs_natCast]
        split_ifs with h <;> [rw [add_comm j (m + 1), pow_add]; omega])
      (fun i hi ↦ by
        dsimp only [f]; rw [Int.natAbs_natCast]; split_ifs with h <;> [omega; rfl])
    have hs_neg := hadd (fun j ↦ f (-((j : ℤ) + 1))) m
      (fun j ↦ by
        dsimp only [f]; have hnat : (-(((j + m : ℕ) : ℤ) + 1)).natAbs = j + (m + 1) := by omega
        rw [hnat]; split_ifs with h <;> [rw [add_comm j (m + 1), pow_add]; omega])
      (fun i hi ↦ by
        dsimp only [f]; have hnat : (-((i : ℤ) + 1)).natAbs = i + 1 := by omega
        rw [hnat]; split_ifs with h <;> [omega; rfl])
    refine ⟨(2 / (1 - q)) * q ^ (m + 1), le_rfl, ?_⟩
    have heq : q ^ (m + 1) * (1 - q)⁻¹ + q ^ (m + 1) * (1 - q)⁻¹ =
        (2 / (1 - q)) * q ^ (m + 1) := by ring
    exact heq ▸ hs_pos.of_nat_of_neg_add_one hs_neg

private lemma tsum_ite_natAbs_ge_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    Summable (fun k : ℤ ↦ if n ≤ k.natAbs then q ^ k.natAbs else 0) ∧
      ∑' k : ℤ, (if n ≤ k.natAbs then q ^ k.natAbs else 0) ≤ (2 / (1 - q)) * q ^ n := by
  obtain ⟨s, hs_le, hs_sum⟩ := hasSum_ite_natAbs_ge hq0 hq1 n
  exact ⟨hs_sum.summable, hs_sum.tsum_eq.symm ▸ hs_le⟩

private lemma summable_mul_prod {a b : ℤ → ℝ} (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ l, 0 ≤ b l)
    (ha : Summable a) (hb : Summable b) : Summable fun p : ℤ × ℤ ↦ a p.1 * b p.2 :=
  (summable_prod_of_nonneg fun p ↦ mul_nonneg (ha0 p.1) (hb0 p.2)).mpr
    ⟨fun k ↦ hb.mul_left (a k), by simpa only [tsum_mul_left] using ha.mul_right (∑' l, b l)⟩

private lemma tsum_mul_prod {a b : ℤ → ℝ} (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ l, 0 ≤ b l)
    (ha : Summable a) (hb : Summable b) :
    ∑' p : ℤ × ℤ, a p.1 * b p.2 = (∑' k, a k) * (∑' l, b l) :=
  (ha.tsum_mul_tsum hb (summable_mul_prod ha0 hb0 ha hb)).symm

/-- Explicit Galerkin constant depending only on `r`, `r₁`, and `r₂`:
`√((2 r² (r₁² + r²) + 2 r₁² (r² + r₂²)) / ((r² - r₂²)(r₁² - r²)))`. -/
def galerkinBoundConst (r r₁ r₂ : ℝ) : ℝ :=
  Real.sqrt
    ((2 * r ^ 2 * (r₁ ^ 2 + r ^ 2) + 2 * r₁ ^ 2 * (r ^ 2 + r₂ ^ 2)) /
      ((r ^ 2 - r₂ ^ 2) * (r₁ ^ 2 - r ^ 2)))

/-- Definitional unfolding of `galerkinBoundConst`. -/
theorem galerkinBoundConst_def (r r₁ r₂ : ℝ) :
    galerkinBoundConst r r₁ r₂ =
      Real.sqrt
        ((2 * r ^ 2 * (r₁ ^ 2 + r ^ 2) + 2 * r₁ ^ 2 * (r ^ 2 + r₂ ^ 2)) /
          ((r ^ 2 - r₂ ^ 2) * (r₁ ^ 2 - r ^ 2))) := rfl

/-- Positivity of `galerkinBoundConst r r₁ r₂` whenever `0 ≤ r₂ < r < r₁`. -/
theorem galerkinBoundConst_pos {r r₁ r₂ : ℝ} (hr₂_nonneg : 0 ≤ r₂) (hr₂ : r₂ < r) (hr₁ : r < r₁) :
    0 < galerkinBoundConst r r₁ r₂ := by
  have hr0 : 0 < r := hr₂_nonneg.trans_lt hr₂
  have hnum : 0 < 2 * r ^ 2 * (r₁ ^ 2 + r ^ 2) + 2 * r₁ ^ 2 * (r ^ 2 + r₂ ^ 2) := by positivity
  rw [galerkinBoundConst_def]
  exact Real.sqrt_pos.mpr (div_pos hnum (mul_pos (by nlinarith) (by nlinarith)))

private lemma tsum_galerkin_tail_sq_le {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) (n : ℕ) :
    (∑' p : ℤ × ℤ,
        if p.1.natAbs < n ∧ p.2.natAbs < n then 0
        else
          ‖⟪AnnulusDualHardySpace.onb hr0 p.2,
              koopmanOp hτ hr₂ hr₁ (AnnulusDualHardySpace.onb hr0 p.1)⟫_ℂ‖ ^ 2) ≤
      galerkinBoundConst r r₁ r₂ ^ 2 * ((max (r₂ / r) (r / r₁)) ^ n) ^ 2 := by
  have hr₂_pos : 0 < r₂ := hτ.expansive.hr₃_pos.trans hτ.expansive.hr₃₂
  have hr₁_pos : 0 < r₁ := hr0.trans hr₁
  let q₁ : ℝ := (r₂ / r) ^ 2; let q₂ : ℝ := (r / r₁) ^ 2
  have hq₁ : 0 ≤ q₁ ∧ q₁ < 1 :=
    ⟨sq_nonneg _, by have := (div_lt_one hr0).mpr hr₂; have := div_nonneg hr₂_pos.le hr0.le
                     dsimp only [q₁]; nlinarith⟩
  have hq₂ : 0 ≤ q₂ ∧ q₂ < 1 :=
    ⟨sq_nonneg _, by have := (div_lt_one hr₁_pos).mpr hr₁; have := div_nonneg hr0.le hr₁_pos.le
                     dsimp only [q₂]; nlinarith⟩
  let g₁ : ℤ → ℝ := fun k ↦ if n ≤ k.natAbs then q₁ ^ k.natAbs else 0
  let h₁ : ℤ → ℝ := fun k ↦ q₁ ^ k.natAbs
  let g₂ : ℤ → ℝ := fun l ↦ if n ≤ l.natAbs then q₂ ^ l.natAbs else 0
  let h₂ : ℤ → ℝ := fun l ↦ q₂ ^ l.natAbs
  have hg₁_nn : ∀ k, 0 ≤ g₁ k := fun k ↦ by dsimp only [g₁]; split_ifs <;> positivity
  have hh₁_nn : ∀ k, 0 ≤ h₁ k := fun k ↦ pow_nonneg hq₁.1 _
  have hg₂_nn : ∀ l, 0 ≤ g₂ l := fun l ↦ by dsimp only [g₂]; split_ifs <;> positivity
  have hh₂_nn : ∀ l, 0 ≤ h₂ l := fun l ↦ pow_nonneg hq₂.1 _
  obtain ⟨hs_g₁, hle_g₁⟩ := tsum_ite_natAbs_ge_le hq₁.1 hq₁.2 n
  have hs_h₁ := (hasSum_pow_natAbs hq₁.1 hq₁.2).summable
  obtain ⟨hs_g₂, hle_g₂⟩ := tsum_ite_natAbs_ge_le hq₂.1 hq₂.2 n
  have hs_h₂ := (hasSum_pow_natAbs hq₂.1 hq₂.2).summable
  have hs_lhs :
      Summable fun p : ℤ × ℤ ↦
        if p.1.natAbs < n ∧ p.2.natAbs < n then 0
        else ‖⟪AnnulusDualHardySpace.onb hr0 p.2,
              koopmanOp hτ hr₂ hr₁ (AnnulusDualHardySpace.onb hr0 p.1)⟫_ℂ‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun p ↦ by split_ifs <;> positivity) (fun p ↦ ?_)
      (summable_norm_sq_inner_koopmanOp hτ hr₂ hr₁ hr0)
    split_ifs <;> simp
  have hs_rhs : Summable fun p : ℤ × ℤ ↦ g₁ p.1 * h₂ p.2 + h₁ p.1 * g₂ p.2 :=
    (summable_mul_prod hg₁_nn hh₂_nn hs_g₁ hs_h₂).add
      (summable_mul_prod hh₁_nn hg₂_nn hs_h₁ hs_g₂)
  have hpoint :
      ∀ p : ℤ × ℤ,
        (if p.1.natAbs < n ∧ p.2.natAbs < n then 0
         else ‖⟪AnnulusDualHardySpace.onb hr0 p.2,
                koopmanOp hτ hr₂ hr₁ (AnnulusDualHardySpace.onb hr0 p.1)⟫_ℂ‖ ^ 2) ≤
          g₁ p.1 * h₂ p.2 + h₁ p.1 * g₂ p.2 := fun p ↦ by
    split_ifs with hlt
    · exact add_nonneg (mul_nonneg (hg₁_nn p.1) (hh₂_nn p.2))
        (mul_nonneg (hh₁_nn p.1) (hg₂_nn p.2))
    · have hme : ‖⟪AnnulusDualHardySpace.onb hr0 p.2,
          koopmanOp hτ hr₂ hr₁ (AnnulusDualHardySpace.onb hr0 p.1)⟫_ℂ‖ ^ 2 ≤ h₁ p.1 * h₂ p.2 := by
        calc ‖⟪AnnulusDualHardySpace.onb hr0 p.2,
                koopmanOp hτ hr₂ hr₁ (AnnulusDualHardySpace.onb hr0 p.1)⟫_ℂ‖ ^ 2
            ≤ ((r₂ / r) ^ p.1.natAbs * (r / r₁) ^ p.2.natAbs) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _)
                (norm_inner_koopmanOp_onb_le hτ hr₂ hr₁ hr0 p.2 p.1) 2
          _ = h₁ p.1 * h₂ p.2 := by
              dsimp only [h₁, h₂, q₁, q₂]; rw [mul_pow]
              congr 1 <;> [rw [← pow_mul, mul_comm p.1.natAbs 2, pow_mul];
                rw [← pow_mul, mul_comm p.2.natAbs 2, pow_mul]]
      rcases not_and_or.mp hlt with hk | hl
      · have hg₁_eq : g₁ p.1 = h₁ p.1 := by simp [g₁, h₁, Nat.le_of_not_lt hk]
        exact hme.trans (by
          rw [← hg₁_eq]; exact le_add_of_nonneg_right (mul_nonneg (hg₁_nn p.1) (hg₂_nn p.2)))
      · have hg₂_eq : g₂ p.2 = h₂ p.2 := by simp [g₂, h₂, Nat.le_of_not_lt hl]
        exact hme.trans (by
          rw [← hg₂_eq]; exact le_add_of_nonneg_left (mul_nonneg (hg₁_nn p.1) (hg₂_nn p.2)))
  have hsum_split :
      (∑' p : ℤ × ℤ, (g₁ p.1 * h₂ p.2 + h₁ p.1 * g₂ p.2)) =
        (∑' k, g₁ k) * (∑' l, h₂ l) + (∑' k, h₁ k) * (∑' l, g₂ l) := by
    rw [(summable_mul_prod hg₁_nn hh₂_nn hs_g₁ hs_h₂).tsum_add
        (summable_mul_prod hh₁_nn hg₂_nn hs_h₁ hs_g₂),
      tsum_mul_prod hg₁_nn hh₂_nn hs_g₁ hs_h₂, tsum_mul_prod hh₁_nn hg₂_nn hs_h₁ hs_g₂]
  have hsum_h₁ : ∑' k, h₁ k = (r ^ 2 + r₂ ^ 2) / (r ^ 2 - r₂ ^ 2) := by
    simpa only [h₁, q₁, ← pow_mul, mul_comm 2 _] using tsum_r₂_div_r_sq hr₂_pos.le hr₂
  have hsum_h₂ : ∑' l, h₂ l = (r₁ ^ 2 + r ^ 2) / (r₁ ^ 2 - r ^ 2) := by
    simpa only [h₂, q₂, ← pow_mul, mul_comm 2 _] using tsum_r_div_r₁_sq hr0.le hr₁
  let ρ : ℝ := max (r₂ / r) (r / r₁)
  have hq₁_le : q₁ ^ n ≤ (ρ ^ n) ^ 2 := by
    dsimp only [q₁, ρ]; rw [← pow_mul, mul_comm 2 n, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (div_nonneg hr₂_pos.le hr0.le) n)
      (pow_le_pow_left₀ (div_nonneg hr₂_pos.le hr0.le) (le_max_left _ _) n) 2
  have hq₂_le : q₂ ^ n ≤ (ρ ^ n) ^ 2 := by
    dsimp only [q₂, ρ]; rw [← pow_mul, mul_comm 2 n, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (div_nonneg hr0.le hr₁_pos.le) n)
      (pow_le_pow_left₀ (div_nonneg hr0.le hr₁_pos.le) (le_max_right _ _) n) 2
  have hden₁ : r ^ 2 - r₂ ^ 2 ≠ 0 := by nlinarith
  have hden₂ : r₁ ^ 2 - r ^ 2 ≠ 0 := by nlinarith
  have hc₁_eq : (2 / (1 - q₁)) * ((r₁ ^ 2 + r ^ 2) / (r₁ ^ 2 - r ^ 2)) =
      (2 * r ^ 2 * (r₁ ^ 2 + r ^ 2)) / ((r ^ 2 - r₂ ^ 2) * (r₁ ^ 2 - r ^ 2)) := by
    dsimp only [q₁]; field_simp [hr0.ne', hden₁, hden₂]
  have hc₂_eq : ((r ^ 2 + r₂ ^ 2) / (r ^ 2 - r₂ ^ 2)) * (2 / (1 - q₂)) =
      (2 * r₁ ^ 2 * (r ^ 2 + r₂ ^ 2)) / ((r ^ 2 - r₂ ^ 2) * (r₁ ^ 2 - r ^ 2)) := by
    dsimp only [q₂]; field_simp [hr₁_pos.ne', hden₁, hden₂]
  have hh₂_nn' : 0 ≤ (r₁ ^ 2 + r ^ 2) / (r₁ ^ 2 - r ^ 2) :=
    div_nonneg (by positivity) (sub_pos.mpr (by nlinarith)).le
  have hh₁_nn' : 0 ≤ (r ^ 2 + r₂ ^ 2) / (r ^ 2 - r₂ ^ 2) :=
    div_nonneg (by positivity) (sub_pos.mpr (by nlinarith)).le
  have hterm₁ : (∑' k, g₁ k) * (∑' l, h₂ l) ≤
      ((2 * r ^ 2 * (r₁ ^ 2 + r ^ 2)) / ((r ^ 2 - r₂ ^ 2) * (r₁ ^ 2 - r ^ 2))) * (ρ ^ n) ^ 2 :=
    calc (∑' k, g₁ k) * (∑' l, h₂ l)
        ≤ ((2 / (1 - q₁)) * q₁ ^ n) * ((r₁ ^ 2 + r ^ 2) / (r₁ ^ 2 - r ^ 2)) := by
          rw [hsum_h₂]; exact mul_le_mul_of_nonneg_right hle_g₁ hh₂_nn'
      _ = ((2 / (1 - q₁)) * ((r₁ ^ 2 + r ^ 2) / (r₁ ^ 2 - r ^ 2))) * q₁ ^ n := by ring
      _ ≤ _ := by
          rw [hc₁_eq]; exact mul_le_mul_of_nonneg_left hq₁_le
            (hc₁_eq ▸ mul_nonneg (div_nonneg zero_le_two (sub_pos.mpr hq₁.2).le) hh₂_nn')
  have hterm₂ : (∑' k, h₁ k) * (∑' l, g₂ l) ≤
      ((2 * r₁ ^ 2 * (r ^ 2 + r₂ ^ 2)) / ((r ^ 2 - r₂ ^ 2) * (r₁ ^ 2 - r ^ 2))) * (ρ ^ n) ^ 2 :=
    calc (∑' k, h₁ k) * (∑' l, g₂ l)
        ≤ ((r ^ 2 + r₂ ^ 2) / (r ^ 2 - r₂ ^ 2)) * ((2 / (1 - q₂)) * q₂ ^ n) := by
          rw [hsum_h₁]; exact mul_le_mul_of_nonneg_left hle_g₂ hh₁_nn'
      _ = (((r ^ 2 + r₂ ^ 2) / (r ^ 2 - r₂ ^ 2)) * (2 / (1 - q₂))) * q₂ ^ n := by ring
      _ ≤ _ := by
          rw [hc₂_eq]; exact mul_le_mul_of_nonneg_left hq₂_le
            (hc₂_eq ▸ mul_nonneg hh₁_nn' (div_nonneg zero_le_two (sub_pos.mpr hq₂.2).le))
  have hK_sq : galerkinBoundConst r r₁ r₂ ^ 2 =
      (2 * r ^ 2 * (r₁ ^ 2 + r ^ 2) + 2 * r₁ ^ 2 * (r ^ 2 + r₂ ^ 2)) /
        ((r ^ 2 - r₂ ^ 2) * (r₁ ^ 2 - r ^ 2)) := by
    rw [galerkinBoundConst_def, Real.sq_sqrt]
    exact div_nonneg (by positivity) (mul_pos (by nlinarith) (by nlinarith)).le
  calc (∑' p : ℤ × ℤ, if p.1.natAbs < n ∧ p.2.natAbs < n then 0
        else ‖⟪AnnulusDualHardySpace.onb hr0 p.2,
              koopmanOp hτ hr₂ hr₁ (AnnulusDualHardySpace.onb hr0 p.1)⟫_ℂ‖ ^ 2)
      ≤ ∑' p : ℤ × ℤ, (g₁ p.1 * h₂ p.2 + h₁ p.1 * g₂ p.2) :=
        hs_lhs.tsum_le_tsum hpoint hs_rhs
    _ = (∑' k, g₁ k) * (∑' l, h₂ l) + (∑' k, h₁ k) * (∑' l, g₂ l) := hsum_split
    _ ≤ ((2 * r ^ 2 * (r₁ ^ 2 + r ^ 2)) / ((r ^ 2 - r₂ ^ 2) * (r₁ ^ 2 - r ^ 2))) * (ρ ^ n) ^ 2 +
          ((2 * r₁ ^ 2 * (r ^ 2 + r₂ ^ 2)) / ((r ^ 2 - r₂ ^ 2) * (r₁ ^ 2 - r ^ 2))) *
            (ρ ^ n) ^ 2 := add_le_add hterm₁ hterm₂
    _ = galerkinBoundConst r r₁ r₂ ^ 2 * (ρ ^ n) ^ 2 := by rw [hK_sq, ← add_mul, add_div]

private lemma le_galerkin_of_sq_le {x r r₁ r₂ r₃ : ℝ} {τ : ℂ → ℂ} (hx : 0 ≤ x)
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) (n : ℕ)
    (hsq : x ^ 2 ≤ galerkinBoundConst r r₁ r₂ ^ 2 * ((max (r₂ / r) (r / r₁)) ^ n) ^ 2) :
    x ≤ galerkinBoundConst r r₁ r₂ * (max (r₂ / r) (r / r₁)) ^ n := by
  have hr₂_pos : 0 < r₂ := hτ.expansive.hr₃_pos.trans hτ.expansive.hr₃₂
  have hK_nn : 0 ≤ galerkinBoundConst r r₁ r₂ := (galerkinBoundConst_pos hr₂_pos.le hr₂ hr₁).le
  have hρ_nn : 0 ≤ (max (r₂ / r) (r / r₁)) ^ n :=
    pow_nonneg (le_trans (div_nonneg hr₂_pos.le hr0.le) (le_max_left _ _)) n
  rw [← Real.sqrt_sq hx, ← Real.sqrt_sq (mul_nonneg hK_nn hρ_nn), mul_pow]
  exact Real.sqrt_le_sqrt hsq

/-- Exponential Galerkin approximation error bound in the Hilbert–Schmidt norm:
`‖C_\tau - P_n C_\tau P_n‖_{S^2} ≤ galerkinBoundConst r r₁ r₂ * (max (r₂ / r) (r / r₁)) ^ n`.
-/
theorem hilbertSchmidtNorm_koopmanOp_sub_projFinite_le {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) (n : ℕ) :
    (koopmanOp hτ hr₂ hr₁ -
        AnnulusDualHardySpace.projFinite hr0 n ∘L koopmanOp hτ hr₂ hr₁ ∘L
          AnnulusDualHardySpace.projFinite hr0 n).hilbertSchmidtNorm ≤
      galerkinBoundConst r r₁ r₂ * (max (r₂ / r) (r / r₁)) ^ n := by
  refine le_galerkin_of_sq_le (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hτ hr₂ hr₁ hr0 n ?_
  rw [AnnulusDualHardySpace.sq_hilbertSchmidtNorm_sub_projFinite_eq_tsum hr0 n
    (summable_norm_sq_inner_koopmanOp hτ hr₂ hr₁ hr0)]
  exact tsum_galerkin_tail_sq_le hτ hr₂ hr₁ hr0 n

/-- Exponential Galerkin approximation error bound in the operator norm:
`‖C_\tau - P_n C_\tau P_n‖ ≤ galerkinBoundConst r r₁ r₂ * (max (r₂ / r) (r / r₁)) ^ n`. -/
theorem norm_koopmanOp_sub_projFinite_le {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) (n : ℕ) :
    ‖koopmanOp hτ hr₂ hr₁ -
        AnnulusDualHardySpace.projFinite hr0 n ∘L koopmanOp hτ hr₂ hr₁ ∘L
          AnnulusDualHardySpace.projFinite hr0 n‖ ≤
      galerkinBoundConst r r₁ r₂ * (max (r₂ / r) (r / r₁)) ^ n :=
  le_galerkin_of_sq_le (norm_nonneg _) hτ hr₂ hr₁ hr0 n <|
    (AnnulusDualHardySpace.opNorm_sq_sub_projFinite_le hr0 n
      (summable_norm_sq_inner_koopmanOp hτ hr₂ hr₁ hr0)).trans
      (tsum_galerkin_tail_sq_le hτ hr₂ hr₁ hr0 n)

/-- Existence form of the exponential Galerkin Hilbert–Schmidt approximation bound. -/
theorem exists_hilbertSchmidtNorm_koopmanOp_sub_projFinite_le {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ n : ℕ,
      (koopmanOp hτ hr₂ hr₁ -
          AnnulusDualHardySpace.projFinite hr0 n ∘L koopmanOp hτ hr₂ hr₁ ∘L
            AnnulusDualHardySpace.projFinite hr0 n).hilbertSchmidtNorm ≤
        K₁ * (max (r₂ / r) (r / r₁)) ^ n :=
  ⟨galerkinBoundConst r r₁ r₂,
    galerkinBoundConst_pos (hτ.expansive.hr₃_pos.trans hτ.expansive.hr₃₂).le hr₂ hr₁,
    fun n ↦ hilbertSchmidtNorm_koopmanOp_sub_projFinite_le hτ hr₂ hr₁ hr0 n⟩

end GalerkinApproximation

/-! ### 4. Concrete Non-Degenerate Witnesses -/

section ConcreteWitnesses

private lemma koopmanOp_onb_eq_smul_of_laurentCoeff {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) (k m : ℤ)
    (hcoeff : ∀ l : ℤ,
      TauCeti.circleLaurentCoeff (fun z ↦ τ z ^ k) 0 1 l = if l = m then 1 else 0) :
    koopmanOp hτ hr₂ hr₁ (AnnulusDualHardySpace.onb hr0 k) =
      ((r : ℂ) ^ (m.natAbs : ℤ) * (r : ℂ) ^ (-(k.natAbs : ℤ))) •
        AnnulusDualHardySpace.onb hr0 m := by
  apply (AnnulusDualHardySpace.onb hr0).repr.injective
  ext l
  simp only [HilbertBasis.repr_apply_apply, inner_onb_koopmanOp_onb hτ hr₂ hr₁ hr0 l k,
    inner_smul_right, AnnulusDualHardySpace.inner_onb_onb]
  rw [← circleLaurentCoeff_comp_zpow_eq_unitCircleMean, hcoeff l]
  by_cases hl : l = m
  · subst hl; simp
  · simp [hl]

private lemma one_mem_spectrum_of_laurentCoeff_zero {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r)
    (hcoeff : ∀ l : ℤ,
      TauCeti.circleLaurentCoeff (fun z ↦ τ z ^ (0 : ℤ)) 0 1 l = if l = 0 then 1 else 0) :
    koopmanOp hτ hr₂ hr₁ (AnnulusDualHardySpace.onb hr0 0) = AnnulusDualHardySpace.onb hr0 0 ∧
      (1 : ℂ) ∈ spectrum ℂ (koopmanOp hτ hr₂ hr₁) := by
  have h0 :
      koopmanOp hτ hr₂ hr₁ (AnnulusDualHardySpace.onb hr0 0) = AnnulusDualHardySpace.onb hr0 0 := by
    have hs := koopmanOp_onb_eq_smul_of_laurentCoeff hτ hr₂ hr₁ hr0 0 0 hcoeff
    simpa only [Int.natAbs_zero, Nat.cast_zero, zpow_zero, neg_zero, mul_one, one_smul] using hs
  have heig :
      Module.End.HasEigenvalue
        (koopmanOp hτ hr₂ hr₁ : AnnulusDualHardySpace r →ₗ[ℂ] _) 1 :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨by rw [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe, h0, one_smul],
        (AnnulusDualHardySpace.onb hr0).orthonormal.ne_zero 0⟩
  exact ⟨h0,
    ((isCompactOperator_koopmanOp hτ hr₂ hr₁).hasEigenvalue_iff_mem_spectrum one_ne_zero).mp heig⟩

/-- Non-degenerate orientation-preserving Koopman witness for `τ(z) = z ^ 2` at `r = 2 / 5`:
`C_τ e_0^c = e_0^c`, `C_τ e_1^c = (2 / 5) • e_2^c`, and `1 ∈ spectrum ℂ C_τ`. -/
theorem witness_sq_koopmanOp_action :
    let hτ := witness_sq.2.2
    let hr₂ : (1 / 3 : ℝ) < 2 / 5 := by norm_num
    let hr₁ : (2 / 5 : ℝ) < 1 / 2 := by norm_num
    let hr0 : (0 : ℝ) < 2 / 5 := by norm_num
    let C := koopmanOp hτ hr₂ hr₁
    C (AnnulusDualHardySpace.onb hr0 0) = AnnulusDualHardySpace.onb hr0 0 ∧
      C (AnnulusDualHardySpace.onb hr0 1) =
        ((2 / 5 : ℝ) : ℂ) • AnnulusDualHardySpace.onb hr0 2 ∧
      (1 : ℂ) ∈ spectrum ℂ C := by
  intro hτ hr₂ hr₁ hr0 C
  obtain ⟨h0, hspec⟩ := one_mem_spectrum_of_laurentCoeff_zero hτ hr₂ hr₁ hr0 fun l ↦ by
    simpa using TauCeti.circleLaurentCoeff_sub_zpow_smul (1 : ℂ) 0 zero_lt_one 0 l
  have h1 :
      C (AnnulusDualHardySpace.onb hr0 1) =
        ((2 / 5 : ℝ) : ℂ) • AnnulusDualHardySpace.onb hr0 2 := by
    have hs := koopmanOp_onb_eq_smul_of_laurentCoeff hτ hr₂ hr₁ hr0 1 2 fun l ↦ by
      simpa using TauCeti.circleLaurentCoeff_sub_zpow_smul (1 : ℂ) 0 zero_lt_one 2 l
    refine hs.trans ?_; congr 1; norm_num
  exact ⟨h0, h1, hspec⟩

/-- Non-degenerate orientation-reversing Koopman witness for `τ(z) = z ^ (-2 : ℤ)` at
`r = 2 / 5`: `C_τ` is compact, `C_τ e_1^c = (2 / 5) • e_{-2}^c`, and `1 ∈ spectrum ℂ C_τ`. -/
theorem witness_inv_sq_koopmanOp_action :
    let hτ := witness_inv_sq.2.2
    let hr₂ : (1 / 3 : ℝ) < 2 / 5 := by norm_num
    let hr₁ : (2 / 5 : ℝ) < 1 / 2 := by norm_num
    let hr0 : (0 : ℝ) < 2 / 5 := by norm_num
    let C := koopmanOp hτ hr₂ hr₁
    IsCompactOperator C ∧
      C (AnnulusDualHardySpace.onb hr0 1) =
        ((2 / 5 : ℝ) : ℂ) • AnnulusDualHardySpace.onb hr0 (-2) ∧
      (1 : ℂ) ∈ spectrum ℂ C := by
  intro hτ hr₂ hr₁ hr0 C
  obtain ⟨_, hspec⟩ := one_mem_spectrum_of_laurentCoeff_zero hτ hr₂ hr₁ hr0 fun l ↦ by
    simpa using TauCeti.circleLaurentCoeff_sub_zpow_smul (1 : ℂ) 0 zero_lt_one 0 l
  have h1 :
      C (AnnulusDualHardySpace.onb hr0 1) =
        ((2 / 5 : ℝ) : ℂ) • AnnulusDualHardySpace.onb hr0 (-2) := by
    have hs := koopmanOp_onb_eq_smul_of_laurentCoeff hτ hr₂ hr₁ hr0 1 (-2) fun l ↦ by
      simpa using TauCeti.circleLaurentCoeff_sub_zpow_smul (1 : ℂ) 0 zero_lt_one (-2) l
    refine hs.trans ?_; congr 1; norm_num
  exact ⟨isCompactOperator_koopmanOp hτ hr₂ hr₁, h1, hspec⟩

end ConcreteWitnesses

end Papers.arxiv_2308_01467
