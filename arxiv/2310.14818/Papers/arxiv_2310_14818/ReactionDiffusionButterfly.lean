module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike R Jeffrey, "Elementary catastrophes
   underlying bifurcations of vector fields and PDEs", arXiv:2310.14818,
   https://arxiv.org/abs/2310.14818v2, DOI: https://doi.org/10.1088/1361-6544/ad5637. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2310_14818.ReactionDiffusion

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Reaction-Diffusion Cascade, Butterfly Classification, and $\mathcal{G}$-Degeneracy

This module formalizes the second half of Section `\label{sec:pde}` of Mike R. Jeffrey,
*Elementary catastrophes underlying bifurcations of vector fields and PDEs*
(`arXiv:2310.14818v2`), under standard Lean axioms: the steady-state, fold, cusp, swallowtail,
and butterfly cascade (`\label{ss}`–`\label{b4}` and lines 394–402), the closed-form butterfly
extended determinants (eq. 440), full subrank and full underlying catastrophe verification,
counterexamples to the unguarded `k₁, k₂ ≠ 0` butterfly and `\mathcal{G}_{4,ijk}` formulas,
degeneracy of lower-codimension $\mathcal{G}$-determinants at cusps and swallowtails (line 447)
with sharpness of the nonvanishing-diffusion / full-subrank hypotheses, zero-diffusion degeneracy
(line 449), and the counterexample to the literal shift coefficients on line 287.

## Main declarations

* `rdPreShiftField_shift_line287_counterexample`: counterexample to the literal line 287 shift.
* `butterflyX`, `butterflyParam`: the two butterfly branches indexed by `s ∈ {-1, 1}`.
* `rdField_eq_zero_iff`, `bDet_rdField_one_eq_zero_iff`, `bDet_rdField_two_eq_zero_iff`,
  `bDet_rdField_three_eq_zero_iff`, `bDet_rdField_four_eq_zero_iff`,
  `isUnderlyingCatastropheAt_rdParamField_iff`: cascade parameterizations and butterfly locus.
* `gDetSeq_rdParamField_butterfly`, `hasFullSubrankAt_rdParamField_butterfly`,
  `isFullUnderlyingCatastropheAt_rdParamField_butterfly`,
  `rdParamField_butterfly_neg_diffusion_counterexample`,
  `rdParamField_butterfly_mixed_sign_diffusion_counterexample`: eq. (440), butterfly fullness for
  `k₁, k₂ > 0`, and counterexamples for `k₁, k₂ ≠ 0` outside the positive quadrant.
* `rdParamSelField`, `gDet_paramSel1_rdField_eq_zero_at_cusp`,
  `gDet_paramSel1_rdField_eq_zero_at_cusp_of_subrank`,
  `gDetSeq_paramSel2_rdField_eq_zero_at_swallowtail`,
  `gDetSeq_paramSel2_rdField_eq_zero_at_swallowtail_of_subrank`,
  `rdField_cusp_swallowtail_subrank_sharpness_k2_zero`: lower-codimension `\mathcal{G}`-degeneracy
  at cusps and swallowtails and sharpness at `k₂ = 0` without full subrank.
* `gDet_rdParamField_zero_k2`, `gDetSeq_rdParamField_zero_diffusion`,
  `gDetSeq_rdParamField_zero_k1_of_bDet`, `gDetSeq_rdParamField_zero_k1_of_catastrophe`:
  zero-diffusion degeneracy at `k₂ = 0`, `k₁ = k₂ = 0`, and `k₁ = 0`.

## Source correspondence

* `BG-TB-unifiedR.tex` (`arXiv:2310.14818v2`): line 287 shift;
  `\label{ss}`–`\label{b4}` and lines 394–402; lines 437–445 and eq. (440); lines 447 and 449.

## Formalization Notes

* Line 287 omits the factor `k^2` in the constant terms of `β, δ` and flips the signs of `α, γ`
  relative to `\label{pde2}` (`rdPreShiftField_shift_eq` in `ReactionDiffusion.lean`; concrete
  counterexample in `rdPreShiftField_shift_line287_counterexample`).
* Lines 394–402 and 437–442 state the real butterfly parameterizations and eq. (440) without sign
  constraints ("for nonzero `k₁, k₂`" / "`iff k₁, k₂ ≠ 0`"), whereas real eighth/fourth roots and
  eq. (440) require `k₁, k₂ > 0` (`rdParamField_butterfly_neg_diffusion_counterexample`,
  `rdParamField_butterfly_mixed_sign_diffusion_counterexample`).
-/

public section
open Filter Matrix Real
open scoped ContDiff

namespace Papers.arxiv_2310_14818

/-! ### 1. Butterfly branches and cascade parameterizations -/

section ButterflyBranches
/-- Counterexample showing that the literal line 287 shift coefficients without `k^2` in `β, δ`
and with positive signs on `α, γ` disagree with `rdPreShiftField` at `k = 2, d₁ = d₂ = 1`. -/
theorem rdPreShiftField_shift_line287_counterexample :
    rdPreShiftField 2 1 1 0 0 0 0 3 (-1) 3 (-1) ![0 + 3 / 3, 1 + 3 / 3] ≠
      rdField (2 ^ 2 * 1) (2 ^ 2 * 1) (1 / 3 * 3 ^ 2) (1 / 3 * 3 * 1 - 2 / 27 * 3 ^ 3)
        (1 / 3 * 3 ^ 2) (1 / 3 * 3 * 1 - 2 / 27 * 3 ^ 3) ![0, 1] := by
  intro h; have h0 := congrFun h 0
  simp only [rdPreShiftField_zero, rdField_zero, cons_val_zero, cons_val_one,
    cons_val_fin_one] at h0; norm_num at h0
/-- Butterfly state branch `(s (k₁ k₂³)^{1/8} / 3, s (k₁³ k₂)^{1/8} / 3)`. -/
noncomputable def butterflyX (k₁ k₂ s : ℝ) (i : Fin 2) : ℝ :=
  if i.val = 0 then s / 3 * (k₁ * k₂ ^ 3) ^ ((1 : ℝ) / 8)
  else s / 3 * (k₁ ^ 3 * k₂) ^ ((1 : ℝ) / 8)
/-- Definitional equation for `butterflyX`. -/
theorem butterflyX_def (k₁ k₂ s : ℝ) (i : Fin 2) : butterflyX k₁ k₂ s i =
    if i.val = 0 then s / 3 * (k₁ * k₂ ^ 3) ^ ((1 : ℝ) / 8)
    else s / 3 * (k₁ ^ 3 * k₂) ^ ((1 : ℝ) / 8) := by rfl
/-- First coordinate `u` of `butterflyX`. -/
@[simp, grind =] theorem butterflyX_zero (k₁ k₂ s : ℝ) :
    butterflyX k₁ k₂ s 0 = s / 3 * (k₁ * k₂ ^ 3) ^ ((1 : ℝ) / 8) := by rfl
/-- Second coordinate `v` of `butterflyX`. -/
@[simp, grind =] theorem butterflyX_one (k₁ k₂ s : ℝ) :
    butterflyX k₁ k₂ s 1 = s / 3 * (k₁ ^ 3 * k₂) ^ ((1 : ℝ) / 8) := by rfl
/-- Butterfly parameter point `(α, β, γ, δ)` corresponding to branch sign `s ∈ {-1, 1}`. -/
noncomputable def butterflyParam (k₁ k₂ s : ℝ) (j : Fin 4) : ℝ := match j with
  | 0 => 2 / 3 * (k₁ ^ 3 * k₂) ^ ((1 : ℝ) / 4)
  | 1 => -(16 / 27) * s * (k₁ ^ 3 * k₂) ^ ((3 : ℝ) / 8)
  | 2 => 2 / 3 * (k₁ * k₂ ^ 3) ^ ((1 : ℝ) / 4)
  | 3 => -(16 / 27) * s * (k₁ * k₂ ^ 3) ^ ((3 : ℝ) / 8)
/-- Definitional equation for `butterflyParam`. -/
theorem butterflyParam_def (k₁ k₂ s : ℝ) (j : Fin 4) : butterflyParam k₁ k₂ s j = match j with
    | 0 => 2 / 3 * (k₁ ^ 3 * k₂) ^ ((1 : ℝ) / 4)
    | 1 => -(16 / 27) * s * (k₁ ^ 3 * k₂) ^ ((3 : ℝ) / 8)
    | 2 => 2 / 3 * (k₁ * k₂ ^ 3) ^ ((1 : ℝ) / 4)
    | 3 => -(16 / 27) * s * (k₁ * k₂ ^ 3) ^ ((3 : ℝ) / 8) := by rfl
/-- Parameter `α` of `butterflyParam`. -/
@[simp, grind =] theorem butterflyParam_zero (k₁ k₂ s : ℝ) :
    butterflyParam k₁ k₂ s 0 = 2 / 3 * (k₁ ^ 3 * k₂) ^ ((1 : ℝ) / 4) := by rfl
/-- Parameter `β` of `butterflyParam`. -/
@[simp, grind =] theorem butterflyParam_one (k₁ k₂ s : ℝ) :
    butterflyParam k₁ k₂ s 1 = -(16 / 27) * s * (k₁ ^ 3 * k₂) ^ ((3 : ℝ) / 8) := by rfl
/-- Parameter `γ` of `butterflyParam`. -/
@[simp, grind =] theorem butterflyParam_two (k₁ k₂ s : ℝ) :
    butterflyParam k₁ k₂ s 2 = 2 / 3 * (k₁ * k₂ ^ 3) ^ ((1 : ℝ) / 4) := by rfl
/-- Parameter `δ` of `butterflyParam`. -/
@[simp, grind =] theorem butterflyParam_three (k₁ k₂ s : ℝ) :
    butterflyParam k₁ k₂ s 3 = -(16 / 27) * s * (k₁ * k₂ ^ 3) ^ ((3 : ℝ) / 8) := by rfl
end ButterflyBranches

section Cascade
/-- Steady-state parameterization: `rdField = 0` iff `β, δ` lie on the steady-state graph. -/
theorem rdField_eq_zero_iff (k₁ k₂ α β γ δ : ℝ) (x : Fin 2 → ℝ) :
    rdField k₁ k₂ α β γ δ x = 0 ↔
      β = -k₁ * x 0 - α * x 1 - x 1 ^ 3 ∧ δ = -k₂ * x 1 - γ * x 0 - x 0 ^ 3 := by
  rw [funext_iff, Fin.forall_fin_two]; simp only [rdField_zero, rdField_one, Pi.zero_apply]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩
/-- Fold parameterization: when `c = γ + 3 u² ≠ 0`, `\mathcal{B}_1 = 0` iff
`α = k₁ k₂ / (γ + 3 u²) - 3 v²`. -/
theorem bDet_rdField_one_eq_zero_iff {k₁ k₂ α β γ δ : ℝ} {x : Fin 2 → ℝ}
    (hc : γ + 3 * x 0 ^ 2 ≠ 0) :
    bDet (rdField k₁ k₂ α β γ δ) 1 x = 0 ↔ α = k₁ * k₂ / (γ + 3 * x 0 ^ 2) - 3 * x 1 ^ 2 := by
  rw [bDet_rdField_one, sub_eq_zero]; refine ⟨fun h ↦ by linarith [(eq_div_iff hc).mpr h.symm], ?_⟩
  intro h; rw [show α + 3 * x 1 ^ 2 = k₁ * k₂ / (γ + 3 * x 0 ^ 2) by linarith, div_mul_cancel₀ _ hc]
/-- Cusp parameterization: when `\mathcal{B}_1 = 0`, `c ≠ 0`, and `v ≠ 0`, `\mathcal{B}_2 = 0`
iff `(γ + 3 u²)³ = k₁ k₂² u / v`. -/
theorem bDet_rdField_two_eq_zero_iff {k₁ k₂ α β γ δ : ℝ} {x : Fin 2 → ℝ}
    (hB1 : bDet (rdField k₁ k₂ α β γ δ) 1 x = 0) (hc : γ + 3 * x 0 ^ 2 ≠ 0) (hv : x 1 ≠ 0) :
    bDet (rdField k₁ k₂ α β γ δ) 2 x = 0 ↔ (γ + 3 * x 0 ^ 2) ^ 3 = k₁ * k₂ ^ 2 * x 0 / x 1 := by
  have hα : α + 3 * x 1 ^ 2 = k₁ * k₂ / (γ + 3 * x 0 ^ 2) := by
    linarith [(bDet_rdField_one_eq_zero_iff (β := β) (δ := δ) hc).mp hB1]
  have hmul : 6 * (k₂ * x 0 * (k₁ * k₂ / (γ + 3 * x 0 ^ 2)) - x 1 * (γ + 3 * x 0 ^ 2) ^ 2) *
      (γ + 3 * x 0 ^ 2) = 6 * (k₁ * k₂ ^ 2 * x 0 - (γ + 3 * x 0 ^ 2) ^ 3 * x 1) := by
    linear_combination 6 * k₂ * x 0 * (div_mul_cancel₀ (k₁ * k₂) hc)
  rw [bDet_rdField_two, hα, ← mul_eq_zero_iff_right hc, hmul, mul_eq_zero,
    or_iff_right (by norm_num : (6 : ℝ) ≠ 0), sub_eq_zero, eq_comm, eq_div_iff hv]
/-- Swallowtail parameterization: when `k₁, k₂ > 0`, `0 < u * v`, and
`\mathcal{B}_1 = \mathcal{B}_2 = 0`, `\mathcal{B}_3 = 0` iff `q = u v` and `p = v / u` satisfy
`q = (k₁ k₂)^{1/3} (k₂^{1/3} p^{2/3} + k₁^{1/3} p^{-2/3}) / 18`. -/
theorem bDet_rdField_three_eq_zero_iff {k₁ k₂ α β γ δ : ℝ} {x : Fin 2 → ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (huv : 0 < x 0 * x 1)
    (hB1 : bDet (rdField k₁ k₂ α β γ δ) 1 x = 0) (hB2 : bDet (rdField k₁ k₂ α β γ δ) 2 x = 0) :
    bDet (rdField k₁ k₂ α β γ δ) 3 x = 0 ↔
      let p := x 1 / x 0; let q := x 0 * x 1
      q = (k₁ * k₂) ^ ((1 : ℝ) / 3) * (k₂ ^ ((1 : ℝ) / 3) * p ^ ((2 : ℝ) / 3) +
        k₁ ^ ((1 : ℝ) / 3) * p ^ (-(2 : ℝ) / 3)) / 18 := by
  dsimp only; have hu := left_ne_zero_of_mul huv.ne'; have hv := right_ne_zero_of_mul huv.ne'
  have hc_ne : γ + 3 * x 0 ^ 2 ≠ 0 := fun hc0 ↦ by
    rw [bDet_rdField_one, hc0, mul_zero, sub_zero] at hB1; linarith [mul_pos hk₁ hk₂]
  set p := x 1 / x 0; set q := x 0 * x 1
  have hα : α + 3 * x 1 ^ 2 = k₁ * k₂ / (γ + 3 * x 0 ^ 2) := by
    linarith [(bDet_rdField_one_eq_zero_iff (β := β) (δ := δ) hc_ne).mp hB1]
  have hc3 : (γ + 3 * x 0 ^ 2) ^ 3 = k₁ * k₂ ^ 2 * (x 0 / x 1) := by
    simpa [mul_div_assoc] using (bDet_rdField_two_eq_zero_iff hB1 hc_ne hv).mp hB2
  have hp_pos : 0 < p := by
    rw [show p = (x 0 * x 1) / x 0 ^ 2 by dsimp only [p]; field_simp [hu]]; positivity
  have hcub {t : ℝ} (ht : 0 < t) : (t ^ ((1 : ℝ) / 3)) ^ 3 = t := by
    rw [← rpow_natCast, ← rpow_mul ht.le]; norm_num
  set r₁ := k₁ ^ ((1 : ℝ) / 3); set r₂ := k₂ ^ ((1 : ℝ) / 3); set rp := p ^ ((1 : ℝ) / 3)
  have hr₁ := rpow_pos_of_pos hk₁ (1 / 3); have hr₂ := rpow_pos_of_pos hk₂ (1 / 3)
  have hrp := rpow_pos_of_pos hp_pos (1 / 3)
  have hp2 : p ^ ((2 : ℝ) / 3) = rp ^ 2 := by
    rw [← rpow_natCast, show rp = _ from rfl, ← rpow_mul hp_pos.le]; norm_num
  have hpn2 : p ^ (-(2 : ℝ) / 3) = rp⁻¹ ^ 2 := by
    rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, rpow_neg hp_pos.le, hp2, inv_pow]
  have hcr : γ + 3 * x 0 ^ 2 = r₁ * r₂ ^ 2 / rp := ((by decide : Odd 3).pow_inj).mp <| by
    rw [hc3, show x 0 / x 1 = p⁻¹ by simp [p], ← hcub hk₁, ← hcub hk₂, ← hcub hp_pos]
    dsimp only [r₁, r₂, rp] at *; field_simp [hrp.ne']
  have hB3_eq : bDet (rdField k₁ k₂ α β γ δ) 3 x = 6 * (18 * k₂ * q * (γ + 3 * x 0 ^ 2) -
      k₁ * k₂ ^ 3 / (γ + 3 * x 0 ^ 2) - (γ + 3 * x 0 ^ 2) ^ 3) := by
    rw [bDet_rdField_three, hα]; change _ = 6 * (18 * k₂ * (x 0 * x 1) * _ - _ - _)
    field_simp [hc_ne]
  have halg : 6 * (18 * k₂ * q * (r₁ * r₂ ^ 2 / rp) - k₁ * k₂ ^ 3 / (r₁ * r₂ ^ 2 / rp) -
      (r₁ * r₂ ^ 2 / rp) ^ 3) =
      (108 * r₁ * r₂ ^ 5 / rp) * (q - r₁ * r₂ * (r₂ * rp ^ 2 + r₁ * rp⁻¹ ^ 2) / 18) := by
    rw [← hcub hk₁, ← hcub hk₂]; dsimp only [r₁, r₂, rp] at *
    field_simp [hr₁.ne', hr₂.ne', hrp.ne']; ring
  rw [hB3_eq, hcr, halg, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero,
    mul_rpow hk₁.le hk₂.le, hp2, hpn2]

/-- Butterfly step parameterization in `(p, q) = (v / u, u v)` coordinates: when `k₁, k₂ > 0`,
`0 < u * v`, and `\mathcal{B}_1 = \mathcal{B}_2 = \mathcal{B}_3 = 0`, `\mathcal{B}_4 = 0` iff
`v / u = (k₁ / k₂)^{1/4}` and `u * v = 1 / 9 * (k₁ k₂)^{1/2}`. -/
theorem bDet_rdField_four_eq_zero_iff {k₁ k₂ α β γ δ : ℝ} {x : Fin 2 → ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (huv : 0 < x 0 * x 1)
    (hB1 : bDet (rdField k₁ k₂ α β γ δ) 1 x = 0) (hB2 : bDet (rdField k₁ k₂ α β γ δ) 2 x = 0)
    (hB3 : bDet (rdField k₁ k₂ α β γ δ) 3 x = 0) :
    bDet (rdField k₁ k₂ α β γ δ) 4 x = 0 ↔
      x 1 / x 0 = (k₁ / k₂) ^ ((1 : ℝ) / 4) ∧ x 0 * x 1 = 1 / 9 * (k₁ * k₂) ^ ((1 : ℝ) / 2) := by
  have hu := left_ne_zero_of_mul huv.ne'; have hv := right_ne_zero_of_mul huv.ne'
  have hc_ne : γ + 3 * x 0 ^ 2 ≠ 0 := fun hc0 ↦ by
    rw [bDet_rdField_one, hc0, mul_zero, sub_zero] at hB1; linarith [mul_pos hk₁ hk₂]
  set p := x 1 / x 0; set q := x 0 * x 1
  have hp_pos : 0 < p := by
    rw [show p = (x 0 * x 1) / x 0 ^ 2 by dsimp only [p]; field_simp [hu]]; positivity
  set a := k₁ ^ ((1 : ℝ) / 12); set b := k₂ ^ ((1 : ℝ) / 12); set t := p ^ ((1 : ℝ) / 3)
  have ha := rpow_pos_of_pos hk₁ (1 / 12); have hb := rpow_pos_of_pos hk₂ (1 / 12)
  have ht := rpow_pos_of_pos hp_pos (1 / 3)
  have hk1 : k₁ = a ^ 12 := by dsimp only [a]; rw [← rpow_natCast, ← rpow_mul hk₁.le]; norm_num
  have hk2 : k₂ = b ^ 12 := by dsimp only [b]; rw [← rpow_natCast, ← rpow_mul hk₂.le]; norm_num
  have hp3 : p = t ^ 3 := by dsimp only [t]; rw [← rpow_natCast, ← rpow_mul hp_pos.le]; norm_num
  have hpow12 {z : ℝ} (hz : 0 ≤ z) (u : ℕ) (r : ℝ) (hr : (12 : ℝ) * r = u) : (z ^ 12) ^ r = z ^ u :=
    by rw [← rpow_natCast z 12, ← rpow_mul hz]; push_cast at hr ⊢; rw [hr, rpow_natCast]
  have hp23 : p ^ ((2 : ℝ) / 3) = t ^ 2 := by
    rw [hp3, ← rpow_natCast t 3, ← rpow_mul ht.le,
      show ((3 : ℕ) : ℝ) * (2 / 3) = (2 : ℕ) by norm_num, rpow_natCast]
  have hpn23 : p ^ (-(2 : ℝ) / 3) = t⁻¹ ^ 2 := by
    rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, rpow_neg hp_pos.le, hp23, inv_pow]
  have hk12_4 : (k₁ / k₂) ^ ((1 : ℝ) / 4) = (a / b) ^ 3 := by
    rw [hk1, hk2, ← div_pow]; exact hpow12 (by positivity) 3 (1 / 4) (by norm_num)
  have hk12_2 : (k₁ * k₂) ^ ((1 : ℝ) / 2) = a ^ 6 * b ^ 6 := by
    rw [hk1, hk2, ← mul_pow, hpow12 (by positivity) 6 (1 / 2) (by norm_num), mul_pow]
  have hc : γ + 3 * x 0 ^ 2 = a ^ 4 * b ^ 8 / t := ((by decide : Odd 3).pow_inj).mp <| by
    rw [(bDet_rdField_two_eq_zero_iff hB1 hc_ne hv).mp hB2,
      show k₁ * k₂ ^ 2 * x 0 / x 1 = k₁ * k₂ ^ 2 * p⁻¹ by dsimp only [p]; field_simp [hu, hv],
      hk1, hk2, hp3]; field_simp [ht.ne']
  have hq : q = a ^ 4 * b ^ 4 * (b ^ 4 * t ^ 2 + a ^ 4 * t⁻¹ ^ 2) / 18 := by
    have h3 := (bDet_rdField_three_eq_zero_iff hk₁ hk₂ huv hB1 hB2).mp hB3; dsimp only at h3
    rwa [mul_rpow hk₁.le hk₂.le, hk1, hk2, hpow12 ha.le 4 (1 / 3) (by norm_num),
      hpow12 hb.le 4 (1 / 3) (by norm_num), hp23, hpn23] at h3
  have hv_eq : x 1 = p * x 0 := by dsimp only [p]; exact (div_mul_cancel₀ _ hu).symm
  have hB4_fac : bDet (rdField k₁ k₂ α β γ δ) 4 x = (180 * b ^ 28 * x 0 * a ^ 4 / t ^ 2 *
      (a ^ 2 + b ^ 2 * t ^ 2) * (a + b * t)) * (a - b * t) := by
    rw [bDet_rdField_four, show 9 * k₂ * x 0 ^ 2 * x 1 = 9 * k₂ * x 0 * q by dsimp only [q]; ring,
      show 2 * k₂ * x 1 = 2 * k₂ * p * x 0 by rw [hv_eq]; ring, hc, hq, hk2, hp3]
    field_simp [ht.ne']; ring
  have hcoef_ne : 180 * b ^ 28 * x 0 * a ^ 4 / t ^ 2 * (a ^ 2 + b ^ 2 * t ^ 2) * (a + b * t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) hu)
      (by positivity)) (by positivity)) (by positivity)) (by positivity)
  rw [hB4_fac, mul_eq_zero, or_iff_right hcoef_ne]; refine ⟨fun hab ↦ ?_, fun ⟨hp_eq, _⟩ ↦ ?_⟩
  · have ht_eq : t = a / b := (eq_div_iff hb.ne').mpr (by linarith)
    exact ⟨by rw [hp3, ht_eq, hk12_4], by rw [hq, ht_eq, hk12_2]; field_simp [ha.ne', hb.ne']; ring⟩
  · have hbt3 : (b * t) ^ 3 = a ^ 3 := by
      rw [mul_pow, ← hp3, hp_eq, hk12_4, div_pow, mul_div_cancel₀ _ (pow_ne_zero 3 hb.ne')]
    linarith [((by decide : Odd 3).pow_inj).mp hbt3]
private lemma butterfly_rpow_ids {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    let a := k₁ ^ ((1 : ℝ) / 8); let b := k₂ ^ ((1 : ℝ) / 8)
    0 < a ∧ 0 < b ∧ k₁ = a ^ 8 ∧ k₂ = b ^ 8 ∧ (k₁ * k₂ ^ 3) ^ ((1 : ℝ) / 8) = a * b ^ 3 ∧
      (k₁ ^ 3 * k₂) ^ ((1 : ℝ) / 8) = a ^ 3 * b ∧ (k₁ ^ 3 * k₂) ^ ((1 : ℝ) / 4) = a ^ 6 * b ^ 2 ∧
      (k₁ ^ 3 * k₂) ^ ((3 : ℝ) / 8) = a ^ 9 * b ^ 3 ∧
      (k₁ * k₂ ^ 3) ^ ((1 : ℝ) / 4) = a ^ 2 * b ^ 6 ∧
      (k₁ * k₂ ^ 3) ^ ((3 : ℝ) / 8) = a ^ 3 * b ^ 9 := by
  intro a b; have ha := rpow_pos_of_pos hk₁ (1 / 8); have hb := rpow_pos_of_pos hk₂ (1 / 8)
  have hk1 : k₁ = a ^ 8 := by dsimp only [a]; rw [← rpow_natCast, ← rpow_mul hk₁.le]; norm_num
  have hk2 : k₂ = b ^ 8 := by dsimp only [b]; rw [← rpow_natCast, ← rpow_mul hk₂.le]; norm_num
  have hr (p q u v : ℕ) (r : ℝ) (hp : (8 * p : ℝ) * r = u := by norm_num)
      (hq : (8 * q : ℝ) * r = v := by norm_num) : (k₁ ^ p * k₂ ^ q) ^ r = a ^ u * b ^ v := by
    rw [hk1, hk2, ← pow_mul, ← pow_mul, mul_rpow (pow_nonneg ha.le _) (pow_nonneg hb.le _),
      ← rpow_natCast a, ← rpow_mul ha.le, ← rpow_natCast b, ← rpow_mul hb.le]
    push_cast at hp hq ⊢; rw [hp, hq, rpow_natCast, rpow_natCast]
  exact ⟨ha, hb, hk1, hk2, by simpa using hr 1 3 1 3 (1 / 8), by simpa using hr 3 1 3 1 (1 / 8),
    by simpa using hr 3 1 6 2 (1 / 4), by simpa using hr 3 1 9 3 (3 / 8),
    by simpa using hr 1 3 2 6 (1 / 4), by simpa using hr 1 3 3 9 (3 / 8)⟩
private lemma rd_butterfly_fwd_core {a b u v α₀ α₁ α₂ α₃ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hF0 : rdField (a ^ 8) (b ^ 8) α₀ α₁ α₂ α₃ ![u, v] = 0)
    (h1 : a ^ 8 * b ^ 8 - (α₀ + 3 * v ^ 2) * (α₂ + 3 * u ^ 2) = 0)
    (h2 : 6 * (b ^ 8 * u * (α₀ + 3 * v ^ 2) - v * (α₂ + 3 * u ^ 2) ^ 2) = 0)
    (h3 : 6 * (18 * b ^ 8 * u * v * (α₂ + 3 * u ^ 2) - (b ^ 8) ^ 2 * (α₀ + 3 * v ^ 2) -
      (α₂ + 3 * u ^ 2) ^ 3) = 0) (h4 : 72 * b ^ 8 * (3 * u * (α₂ + 3 * u ^ 2) ^ 2 -
      2 * b ^ 8 * v * (α₂ + 3 * u ^ 2) - 9 * b ^ 8 * u ^ 2 * v) = 0) :
    ∃ s ∈ ({-1, 1} : Set ℝ), u = s / 3 * (a * b ^ 3) ∧ v = s / 3 * (a ^ 3 * b) ∧
      α₀ = 2 / 3 * (a ^ 6 * b ^ 2) ∧ α₁ = -(16 / 27) * s * (a ^ 9 * b ^ 3) ∧
      α₂ = 2 / 3 * (a ^ 2 * b ^ 6) ∧ α₃ = -(16 / 27) * s * (a ^ 3 * b ^ 9) := by
  set A := α₀ + 3 * v ^ 2; set C := α₂ + 3 * u ^ 2
  have cz {X Y : ℝ} (hX : 0 < X) (h : X * Y = 0) : Y = 0 := (mul_eq_zero.mp h).resolve_left hX.ne'
  have hAC : A * C = a ^ 8 * b ^ 8 := by linarith
  have hvC3 : v * C ^ 3 = a ^ 8 * b ^ 16 * u := by linear_combination -C / 6 * h2 + b ^ 8 * u * hAC
  have huC2 : 18 * b ^ 8 * u * v * C ^ 2 = a ^ 8 * b ^ 24 + C ^ 4 := by
    linear_combination C / 6 * h3 + b ^ 16 * hAC
  have hpos4 : 0 < a ^ 8 * b ^ 24 + C ^ 4 := by positivity
  have hune : u ≠ 0 := fun h0 ↦ by rw [h0] at huC2; linarith
  have hB4' : 3 * u * C ^ 2 = b ^ 8 * v * (2 * C + 9 * u ^ 2) := by
    linarith [cz (by positivity : 0 < 72 * b ^ 8) h4]
  have hEq2 : 18 * a ^ 8 * b ^ 24 * u ^ 2 = a ^ 8 * b ^ 24 * C + C ^ 5 := by
    linear_combination -18 * b ^ 8 * u * hvC3 + C * huC2
  have hC5 : C ^ 5 = a ^ 8 * b ^ 24 * C := by
    have hmul : u * (3 * C ^ 5 - a ^ 8 * b ^ 24 * (2 * C + 9 * u ^ 2)) = 0 := by
      linear_combination C ^ 3 * hB4' + b ^ 8 * (2 * C + 9 * u ^ 2) * hvC3
    linarith [(mul_eq_zero.mp hmul).resolve_left hune]
  have hCpos : 0 < C := by nlinarith [show 0 < 18 * a ^ 8 * b ^ 24 * u ^ 2 by positivity, hpos4,
    show 18 * a ^ 8 * b ^ 24 * u ^ 2 = C * (a ^ 8 * b ^ 24 + C ^ 4) by linarith]
  have hC : C = a ^ 2 * b ^ 6 := (pow_left_inj₀ hCpos.le (by positivity) (by norm_num : 4 ≠ 0)).mp
    (by linarith [cz hCpos (show C * (C ^ 4 - a ^ 8 * b ^ 24) = 0 by linarith)])
  have hu_sq : u ^ 2 = (a * b ^ 3 / 3) ^ 2 := by
    rw [hC] at hEq2; linarith [cz (by positivity : 0 < 18 * a ^ 8 * b ^ 24)
      (show 18 * a ^ 8 * b ^ 24 * (u ^ 2 - (a * b ^ 3 / 3) ^ 2) = 0 by linarith)]
  have hbr (s : ℝ) (hs : s = 1 ∨ s = -1) (hu : u = s / 3 * (a * b ^ 3)) :
      u = s / 3 * (a * b ^ 3) ∧ v = s / 3 * (a ^ 3 * b) ∧ α₀ = 2 / 3 * (a ^ 6 * b ^ 2) ∧
        α₁ = -(16 / 27) * s * (a ^ 9 * b ^ 3) ∧ α₂ = 2 / 3 * (a ^ 2 * b ^ 6) ∧
        α₃ = -(16 / 27) * s * (a ^ 3 * b ^ 9) := by
    have hv : v = s / 3 * (a ^ 3 * b) := by
      rw [hC, hu] at hvC3; linarith [cz (by positivity : 0 < a ^ 6 * b ^ 18)
        (show a ^ 6 * b ^ 18 * (v - s / 3 * (a ^ 3 * b)) = 0 by linarith)]
    have hA : A = a ^ 6 * b ^ 2 := by
      rw [hC] at hAC; linarith [cz (by positivity : 0 < a ^ 2 * b ^ 6)
        (show a ^ 2 * b ^ 6 * (A - a ^ 6 * b ^ 2) = 0 by linarith)]
    dsimp only [A, C] at hA hC
    have hα₀ : α₀ = 2 / 3 * (a ^ 6 * b ^ 2) := by
      rcases hs with rfl | rfl <;> linarith [show v ^ 2 = a ^ 6 * b ^ 2 / 9 by rw [hv]; ring]
    have hα₂ : α₂ = 2 / 3 * (a ^ 2 * b ^ 6) := by
      rcases hs with rfl | rfl <;> linarith [show u ^ 2 = a ^ 2 * b ^ 6 / 9 by rw [hu]; ring]
    obtain ⟨hβ, hδ⟩ := (rdField_eq_zero_iff (a ^ 8) (b ^ 8) α₀ α₁ α₂ α₃ ![u, v]).mp hF0
    simp only [cons_val_zero, cons_val_one] at hβ hδ
    exact ⟨hu, hv, hα₀, by rcases hs with rfl | rfl <;> (rw [hβ, hv, hu, hα₀]; ring),
      hα₂, by rcases hs with rfl | rfl <;> (rw [hδ, hv, hu, hα₂]; ring)⟩
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hu_sq).elim
    (fun hu ↦ ⟨1, by simp, hbr 1 (.inl rfl) (by linarith)⟩)
    (fun hu ↦ ⟨-1, by simp, hbr (-1) (.inr rfl) (by linarith)⟩)
private lemma rd_butterfly_fwd {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) {x : Fin 2 → ℝ}
    {αp : Fin 4 → ℝ} (hF0 : rdField k₁ k₂ (αp 0) (αp 1) (αp 2) (αp 3) x = 0)
    (hB : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → bDet (rdField k₁ k₂ (αp 0) (αp 1) (αp 2) (αp 3)) i x = 0) :
    ∃ s ∈ ({-1, 1} : Set ℝ), x = butterflyX k₁ k₂ s ∧ αp = butterflyParam k₁ k₂ s := by
  obtain ⟨ha, hb, hk1, hk2, e1, e2, e3, e4, e5, e6⟩ := butterfly_rpow_ids hk₁ hk₂
  have h1 := hB 1 (by omega) (by omega); have h2 := hB 2 (by omega) (by omega)
  have h3 := hB 3 (by omega) (by omega); have h4 := hB 4 (by omega) (by omega)
  rw [bDet_rdField_one] at h1; rw [bDet_rdField_two] at h2
  rw [bDet_rdField_three] at h3; rw [bDet_rdField_four] at h4
  have hx : x = ![x 0, x 1] := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  generalize k₁ ^ ((1 : ℝ) / 8) = a at *; generalize k₂ ^ ((1 : ℝ) / 8) = b at *
  simp only [hk1, hk2] at hF0 h1 h2 h3 h4; rw [hx] at hF0
  obtain ⟨s, hs, hu, hv, h0, h1, h2, h3⟩ := rd_butterfly_fwd_core ha hb hF0 h1 h2 h3 h4
  refine ⟨s, hs, funext (Fin.forall_fin_two.mpr
    ⟨by simp only [butterflyX_zero, e1, hu], by simp only [butterflyX_one, e2, hv]⟩), ?_⟩
  ext j; fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, butterflyParam_zero, e3, h0]
  · simp only [Fin.mk_one, Fin.isValue, butterflyParam_one, e4, h1]
  · change αp 2 = butterflyParam k₁ k₂ s 2; rw [butterflyParam_two, e5, h2]
  · change αp 3 = butterflyParam k₁ k₂ s 3; rw [butterflyParam_three, e6, h3]
private lemma rd_butterfly_bwd {k₁ k₂ s : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hs : s ∈ ({-1, 1} : Set ℝ)) :
    rdField k₁ k₂ (butterflyParam k₁ k₂ s 0) (butterflyParam k₁ k₂ s 1)
      (butterflyParam k₁ k₂ s 2) (butterflyParam k₁ k₂ s 3) (butterflyX k₁ k₂ s) = 0 ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ 4 → bDet (rdField k₁ k₂ (butterflyParam k₁ k₂ s 0)
      (butterflyParam k₁ k₂ s 1) (butterflyParam k₁ k₂ s 2) (butterflyParam k₁ k₂ s 3)) i
        (butterflyX k₁ k₂ s) = 0 := by
  obtain ⟨_, _, hk1, hk2, e1, e2, e3, e4, e5, e6⟩ := butterfly_rpow_ids hk₁ hk₂
  generalize k₁ ^ ((1 : ℝ) / 8) = a at *; generalize k₂ ^ ((1 : ℝ) / 8) = b at *
  refine ⟨?_, fun i hi1 hi2 ↦ ?_⟩
  · rw [funext_iff, Fin.forall_fin_two]; simp only [rdField_zero, rdField_one, Pi.zero_apply,
      butterflyX_zero, butterflyX_one, butterflyParam_zero, butterflyParam_one, butterflyParam_two,
      butterflyParam_three, e1, e2, e3, e4, e5, e6]; rw [hk1, hk2]
    rcases hs with rfl | rfl <;> exact ⟨by ring, by ring⟩
  · rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl
    · rw [bDet_rdField_one, butterflyX_zero, butterflyX_one, butterflyParam_zero,
        butterflyParam_two, e1, e2, e3, e5, hk1, hk2]; rcases hs with rfl | rfl <;> ring
    · rw [bDet_rdField_two, butterflyX_zero, butterflyX_one, butterflyParam_zero,
        butterflyParam_two, e1, e2, e3, e5, hk2]; rcases hs with rfl | rfl <;> ring
    · rw [bDet_rdField_three, butterflyX_zero, butterflyX_one, butterflyParam_zero,
        butterflyParam_two, e1, e2, e3, e5, hk2]; rcases hs with rfl | rfl <;> ring
    · rw [bDet_rdField_four, butterflyX_zero, butterflyX_one, butterflyParam_two, e1, e2, e5, hk2]
      rcases hs with rfl | rfl <;> ring
/-- Exact butterfly classification: for positive diffusion `k₁, k₂ > 0` (repairing the unguarded
parameterization on lines 394–402), `(x, αp)` is a codimension-4 underlying catastrophe of
`rdParamField k₁ k₂` iff `(x, αp)` lies on one of the two butterfly branches `s ∈ {-1, 1}`. -/
theorem isUnderlyingCatastropheAt_rdParamField_iff {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (x : Fin 2 → ℝ) (αp : Fin 4 → ℝ) :
    IsUnderlyingCatastropheAt (rdParamField k₁ k₂) x αp ↔
      ∃ s ∈ ({-1, 1} : Set ℝ), x = butterflyX k₁ k₂ s ∧ αp = butterflyParam k₁ k₂ s := by
  rw [isUnderlyingCatastropheAt_iff, paramSlice_rdParamField,
    show (rdParamField k₁ k₂ (x, αp) = 0) ↔ (rdField k₁ k₂ (αp 0) (αp 1) (αp 2) (αp 3) x = 0) from
      by simp only [funext_iff, rdParamField_def]]
  exact ⟨fun ⟨hF0, hB⟩ ↦ rd_butterfly_fwd hk₁ hk₂ hF0 hB,
    fun ⟨s, hs, hx, hα⟩ ↦ hx ▸ hα ▸ rd_butterfly_bwd hk₁ hk₂ hs⟩
end Cascade

/-! ### 2. Butterfly $\mathcal{G}$-determinants, full subrank, and fullness -/

section ButterflyFullness
open MvPolynomial
private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private noncomputable def rdGMat (k₁ k₂ : ℝ) (z : Fin 2 ⊕ Fin 4 → ℝ) (K : Fin 3 → Fin 2) :
    Matrix (Fin 4) (Fin 4) ℝ := of fun r c ↦ rdGrad4 z (polyParamBDetSeq (rdPoly k₁ k₂)
  (fun t : Fin r.val ↦ K ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_of_lt_succ r.isLt)⟩)) c
private lemma rdGMat_rows (k₁ k₂ : ℝ) (z : Fin 2 ⊕ Fin 4 → ℝ) (K : Fin 3 → Fin 2) (r : Fin 4) :
    rdGMat k₁ k₂ z K r = match r with
      | 0 => rdGrad4 z (rdB1Poly k₁ k₂) | 1 => rdGrad4 z (rdB2Poly k₁ k₂ (K 0))
      | 2 => rdGrad4 z (rdB3Poly k₁ k₂ (K 0) (K 1))
      | 3 => rdGrad4 z (rdBStep k₁ k₂ (K 2) (rdB3Poly k₁ k₂ (K 0) (K 1))) := by
  ext c; fin_cases r <;> exact congrArg (fun p ↦ rdGrad4 z p c) (by
    first | exact polyParamBDetSeq_rd_zero k₁ k₂ _ | exact polyParamBDetSeq_rd_one k₁ k₂ _
          | exact polyParamBDetSeq_rd_two k₁ k₂ _ | exact polyParamBDetSeq_rd_three k₁ k₂ _)
private lemma pderiv_inr_odd_rdBStep {k₁ k₂ : ℝ} {idx : Fin 2}
    {q : MvPolynomial (Fin 2 ⊕ Fin 4) ℝ} {t : Fin 4} (ht : t = 1 ∨ t = 3)
    (hq : pderiv (Sum.inr t) q = 0) : pderiv (Sum.inr t) (rdBStep k₁ k₂ idx q) = 0 := by
  have hd (r c : Fin 2) :
      pderiv (Sum.inr t) (pderiv (Sum.inl c) (Function.update (rdPoly k₁ k₂) idx q r)) = 0 := by
    rw [pderiv_comm]; obtain rfl | hr := eq_or_ne r idx
    · simp [hq]
    · simp only [Function.update_of_ne hr]; rcases fin2_cases r with rfl | rfl <;>
        rcases ht with rfl | rfl <;> simp [rdPoly_zero, rdPoly_one]
  rw [rdBStep_def, det_fin_two]; simp only [of_apply, Fin.isValue, map_sub, pderiv_mul, hd]; ring
private lemma pderiv_inr_odd_polyParamBDetSeq (k₁ k₂ : ℝ) {t : Fin 4} (ht : t = 1 ∨ t = 3) :
    ∀ {m : ℕ} (K : Fin m → Fin 2), pderiv (Sum.inr t) (polyParamBDetSeq (rdPoly k₁ k₂) K) = 0
  | 0, _ => by rw [polyParamBDetSeq_rd_zero]; rcases ht with rfl | rfl <;> simp [rdB1Poly_def]
  | _ + 1, K => by
    rw [polyParamBDetSeq_succ, ← rdBStep_def]
    exact pderiv_inr_odd_rdBStep ht (pderiv_inr_odd_polyParamBDetSeq k₁ k₂ ht (Fin.init K))
private lemma gDetSeq_rd_eval_reduce (k₁ k₂ : ℝ) (K : Fin 3 → Fin 2)
    (x : Fin 2 → ℝ) (αp : Fin 4 → ℝ) :
    gDetSeq (rdParamField k₁ k₂) K x αp = -(rdGMat k₁ k₂ (Sum.elim x αp) K).det := by
  rw [show rdParamField k₁ k₂ = fun p i ↦ eval (Sum.elim p.1 p.2) (rdPoly k₁ k₂ i)
      from funext fun p ↦ funext (rdParamField_eq_eval k₁ k₂ p), gDetSeq_eval_family]
  let z := Sum.elim x αp
  let M := of fun r c : Fin 2 ⊕ Fin 4 ↦ eval z (pderiv c (polyAug (rdPoly k₁ k₂) K r))
  let sw : (Fin 2 ⊕ Fin 4) → (Fin 2 ⊕ Fin 4) → Equiv.Perm (Fin 2 ⊕ Fin 4) := Equiv.swap
  let perm_col := sw (Sum.inl 0) (Sum.inr 1) * sw (Sum.inr 1) (Sum.inl 1) *
    sw (Sum.inl 1) (Sum.inr 3) * sw (Sum.inr 3) (Sum.inr 2) * sw (Sum.inr 2) (Sum.inr 0)
  have hsign : ((perm_col.sign : ℤ) : ℝ) = -1 := by simp [perm_col, sw, Equiv.Perm.sign_mul]
  have hpl (j : Fin 2) : perm_col (Sum.inl j) = Sum.inr (if j = 0 then 1 else 3) := by
    fin_cases j <;> decide
  rw [show M.det = -(M.submatrix id perm_col).det by
    have hperm := det_permute' perm_col M; rw [hsign] at hperm; linarith]
  let A : Matrix (Fin 2) (Fin 2) ℝ := -1
  let D : Matrix (Fin 4) (Fin 4) ℝ := of fun r c ↦ M (Sum.inr r) (perm_col (Sum.inr c))
  have hblocks : M.submatrix id perm_col =
      fromBlocks A (of fun r c ↦ M (Sum.inl r) (perm_col (Sum.inr c))) 0 D := by
    ext (i | r) (j | c)
    · simp only [submatrix_apply, id_eq, fromBlocks_apply₁₁, M, of_apply, polyAug_apply_inl, hpl]
      fin_cases i <;> fin_cases j <;> simp [rdPoly_zero, rdPoly_one, A]
    · rfl
    · simp only [submatrix_apply, id_eq, fromBlocks_apply₂₁, Matrix.zero_apply, M, of_apply,
        polyAug_apply_inr, hpl]
      rw [pderiv_inr_odd_polyParamBDetSeq k₁ k₂ (by fin_cases j <;> simp), map_zero]
    · rfl
  rw [hblocks, det_fromBlocks_zero₂₁, show A.det = 1 by simp [A, det_neg], one_mul, neg_inj]
  congr 1; ext r c
  have hpc : perm_col (Sum.inr c) =
      match c with | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0 | 3 => Sum.inr 2 := by
    fin_cases c <;> decide
  simp only [D, M, z, rdGMat, of_apply, polyAug_apply_inr, rdGrad4_apply, hpc]; rfl
private lemma det_fin4_row_combo (M N : Matrix (Fin 4) (Fin 4) ℝ) (a₁ a₂ a₃ : ℝ)
    (h0 : M 0 = N 0) (h1 : ∃ c₀ : ℝ, M 1 = a₁ • N 1 + c₀ • N 0)
    (h2 : ∃ c₁ c₀ : ℝ, M 2 = a₂ • N 2 + c₁ • N 1 + c₀ • N 0)
    (h3 : ∃ c₂ c₁ c₀ : ℝ, M 3 = a₃ • N 3 + c₂ • N 2 + c₁ • N 1 + c₀ • N 0) :
    M.det = a₁ * a₂ * a₃ * N.det := by
  obtain ⟨c10, h1⟩ := h1; obtain ⟨c21, c20, h2⟩ := h2; obtain ⟨c32, c31, c30, h3⟩ := h3
  let L : Matrix _ _ ℝ := !![1, 0, 0, 0; c10, a₁, 0, 0; c20, c21, a₂, 0; c30, c31, c32, a₃]
  have hLN : M = L * N := by
    ext r col; have h0' := congrFun h0 col; have h1' := congrFun h1 col
    have h2' := congrFun h2 col; have h3' := congrFun h3 col
    fin_cases r <;> simp [L, Matrix.mul_apply, Fin.sum_univ_four, h0', h1', h2', h3'] <;> ring
  rw [hLN, det_mul, det_succ_row_zero]; simp [L, det_fin_three, Fin.sum_univ_succ]
private lemma rdBStep_zero_add (k₁ k₂ : ℝ) (p q : MvPolynomial (Fin 2 ⊕ Fin 4) ℝ) :
    rdBStep k₁ k₂ 0 (p + q) = rdBStep k₁ k₂ 0 p + rdBStep k₁ k₂ 0 q := by
  simp only [rdBStep_zero_eq, map_add]; ring
private lemma rdBStep_zero_neg (k₁ k₂ : ℝ) (p : MvPolynomial (Fin 2 ⊕ Fin 4) ℝ) :
    rdBStep k₁ k₂ 0 (-p) = -rdBStep k₁ k₂ 0 p := by simp only [rdBStep_zero_eq, map_neg]; ring
private lemma rdBStep_zero_C (k₁ k₂ a : ℝ) : rdBStep k₁ k₂ 0 (C a) = 0 := by simp [rdBStep_zero_eq]
private lemma rdBStep_zero_mul (k₁ k₂ : ℝ) (p q : MvPolynomial (Fin 2 ⊕ Fin 4) ℝ) :
    rdBStep k₁ k₂ 0 (p * q) = p * rdBStep k₁ k₂ 0 q + rdBStep k₁ k₂ 0 p * q := by
  simp only [rdBStep_zero_eq, pderiv_mul]; ring
private lemma rdBStep_one_identity (k₁ k₂ : ℝ) (q : MvPolynomial (Fin 2 ⊕ Fin 4) ℝ) :
    C k₂ * rdBStep k₁ k₂ 1 q + rdAPoly * rdBStep k₁ k₂ 0 q =
      -(rdB1Poly k₁ k₂ * pderiv (Sum.inl 1) q) := by
  simp only [rdBStep_zero_eq, rdBStep_one_eq, rdB1Poly_def, rdAPoly_def, rdCPoly_def, map_mul]; ring
private lemma rdBStep_zero_one_identity (k₁ k₂ : ℝ) (q : MvPolynomial (Fin 2 ⊕ Fin 4) ℝ) :
    C k₂ * rdBStep k₁ k₂ 0 (rdBStep k₁ k₂ 1 q) + (rdAPoly * rdBStep k₁ k₂ 0
        (rdBStep k₁ k₂ 0 q) + rdBStep k₁ k₂ 0 rdAPoly * rdBStep k₁ k₂ 0 q) =
      -(rdB1Poly k₁ k₂ * rdBStep k₁ k₂ 0 (pderiv (Sum.inl 1) q) +
        rdB2Poly k₁ k₂ 0 * pderiv (Sum.inl 1) q) := by
  simpa only [rdBStep_zero_add, rdBStep_zero_neg, rdBStep_zero_mul, rdBStep_zero_C, zero_mul,
    add_zero, rdBStep_zero_rdB1] using congrArg (rdBStep k₁ k₂ 0) (rdBStep_one_identity k₁ k₂ q)
private lemma rdBStep_zero_zero_one_identity (k₁ k₂ : ℝ) :
    let B1 := rdB1Poly k₁ k₂; let B20 := rdB2Poly k₁ k₂ 0; let B300 := rdB3Poly k₁ k₂ 0 0
    let S := pderiv (Sum.inl 1) B1
    C k₂ * rdBStep k₁ k₂ 0 (rdBStep k₁ k₂ 0 (rdB2Poly k₁ k₂ 1)) +
      ((rdAPoly * rdBStep k₁ k₂ 0 B300 + rdBStep k₁ k₂ 0 rdAPoly * B300) +
        (rdBStep k₁ k₂ 0 rdAPoly * B300 + rdBStep k₁ k₂ 0 (rdBStep k₁ k₂ 0 rdAPoly) * B20)) =
      -((B1 * rdBStep k₁ k₂ 0 (rdBStep k₁ k₂ 0 S) + B20 * rdBStep k₁ k₂ 0 S) +
        (B20 * rdBStep k₁ k₂ 0 S + B300 * S)) := by
  intro B1 B20 B300 S
  have h := congrArg (rdBStep k₁ k₂ 0) (rdBStep_zero_one_identity k₁ k₂ B1)
  rw [rdBStep_one_rdB1, rdBStep_zero_rdB1, ← rdB3Poly_def] at h
  simpa only [B1, B20, B300, S, rdBStep_zero_add, rdBStep_zero_neg, rdBStep_zero_mul,
    rdBStep_zero_C, zero_mul, add_zero, rdBStep_zero_rdB1, ← rdB3Poly_def] using h
private lemma eq_neg_inv_smul_of_add {k : ℝ} (hk : k ≠ 0) {v a b : Fin 4 → ℝ}
    (h : k • v + a = -b) : v = (-k⁻¹) • (a + b) := by
  rw [← inv_smul_smul₀ hk v, eq_neg_of_add_eq_zero_left (show k • v + (a + b) = 0 by
    rw [← add_assoc, h, neg_add_cancel]), smul_neg, neg_smul]
private lemma rdGrad4_rdBStep_fin2 {k₁ k₂ : ℝ} {z : Fin 2 ⊕ Fin 4 → ℝ} (hk₂ : k₂ ≠ 0)
    (hB1 : eval z (rdB1Poly k₁ k₂) = 0)
    {q : MvPolynomial (Fin 2 ⊕ Fin 4) ℝ} (hq0 : eval z (rdBStep k₁ k₂ 0 q) = 0) (j : Fin 2) :
    ∃ c : ℝ, rdGrad4 z (rdBStep k₁ k₂ j q) = (-(eval z rdAPoly / k₂)) ^ j.val •
      rdGrad4 z (rdBStep k₁ k₂ 0 q) + c • rdGrad4 z (rdB1Poly k₁ k₂) := by
  rcases fin2_cases j with rfl | rfl
  · exact ⟨0, by simp⟩
  · have hid := congrArg (rdGrad4 z) (rdBStep_one_identity k₁ k₂ q)
    rw [rdGrad4_add, rdGrad4_C_mul, rdGrad4_mul, hq0, zero_smul, add_zero, rdGrad4_neg,
      rdGrad4_mul, hB1, zero_smul, zero_add] at hid
    refine ⟨-(eval z (pderiv (Sum.inl 1) q) / k₂), ?_⟩
    rw [eq_neg_inv_smul_of_add hk₂ hid, smul_add, smul_smul, smul_smul]
    simp only [Fin.val_one, pow_one, neg_mul, div_eq_mul_inv, mul_comm k₂⁻¹]
private lemma eval_rdBStep_zero_one_zero {k₁ k₂ : ℝ} (hk₂ : k₂ ≠ 0) {z : Fin 2 ⊕ Fin 4 → ℝ}
    (hB1 : eval z (rdB1Poly k₁ k₂) = 0) (hB2 : eval z (rdB2Poly k₁ k₂ 0) = 0)
    {q : MvPolynomial (Fin 2 ⊕ Fin 4) ℝ} (hq0 : eval z (rdBStep k₁ k₂ 0 q) = 0)
    (hq00 : eval z (rdBStep k₁ k₂ 0 (rdBStep k₁ k₂ 0 q)) = 0) :
    eval z (rdBStep k₁ k₂ 0 (rdBStep k₁ k₂ 1 q)) = 0 := by
  have he := congrArg (eval z) (rdBStep_zero_one_identity k₁ k₂ q)
  simp only [map_add, map_mul, map_neg, eval_C, hB1, hB2, hq0, hq00,
    mul_zero, zero_mul, add_zero, neg_zero] at he; exact (mul_eq_zero.mp he).resolve_left hk₂
private lemma rdGMat_det_reduce {k₁ k₂ : ℝ} (hk₂ : k₂ ≠ 0) {z : Fin 2 ⊕ Fin 4 → ℝ}
    (hB1 : eval z (rdB1Poly k₁ k₂) = 0) (hB2 : eval z (rdB2Poly k₁ k₂ 0) = 0)
    (hB3 : eval z (rdB3Poly k₁ k₂ 0 0) = 0)
    (hB4 : eval z (rdBStep k₁ k₂ 0 (rdB3Poly k₁ k₂ 0 0)) = 0) (K : Fin 3 → Fin 2) :
    (rdGMat k₁ k₂ z K).det = (-(eval z rdAPoly / k₂)) ^
      ((K 2).val + 2 * (K 1).val + 3 * (K 0).val) * (rdGMat k₁ k₂ z ![0, 0, 0]).det := by
  set ρ := -(eval z rdAPoly / k₂); have hρ : -(eval z rdAPoly / k₂) = ρ := rfl
  let N : Matrix (Fin 4) (Fin 4) ℝ := rdGMat k₁ k₂ z ![0, 0, 0]; let V (r : Fin 4) := N r
  have hV0 : V 0 = rdGrad4 z (rdB1Poly k₁ k₂) := by simp [V, N, rdGMat_rows]
  have hV1 : V 1 = rdGrad4 z (rdB2Poly k₁ k₂ 0) := by simp [V, N, rdGMat_rows]
  have hV2 : V 2 = rdGrad4 z (rdB3Poly k₁ k₂ 0 0) := by simp [V, N, rdGMat_rows]
  have hV3 : V 3 = rdGrad4 z (rdBStep k₁ k₂ 0 (rdB3Poly k₁ k₂ 0 0)) := by simp [V, N, rdGMat_rows]
  have hB20 : eval z (rdBStep k₁ k₂ 0 (rdB1Poly k₁ k₂)) = 0 := rdBStep_zero_rdB1 k₁ k₂ ▸ hB2
  have hB30 : eval z (rdBStep k₁ k₂ 0 (rdBStep k₁ k₂ 0 (rdB1Poly k₁ k₂))) = 0 := by
    rw [rdBStep_zero_rdB1, ← rdB3Poly_def]; exact hB3
  have hB3_0 : ∀ i : Fin 2, eval z (rdBStep k₁ k₂ 0 (rdB2Poly k₁ k₂ i)) = 0 :=
    Fin.forall_fin_two.mpr ⟨(rdB3Poly_def k₁ k₂ 0 0) ▸ hB3,
      rdBStep_one_rdB1 k₁ k₂ ▸ eval_rdBStep_zero_one_zero hk₂ hB1 hB2 hB20 hB30⟩
  have hB4_0 : ∀ i : Fin 2, eval z (rdBStep k₁ k₂ 0 (rdBStep k₁ k₂ 0 (rdB2Poly k₁ k₂ i))) = 0 :=
    Fin.forall_fin_two.mpr ⟨(rdB3Poly_def k₁ k₂ 0 0) ▸ hB4, by
      have he := congrArg (eval z) (rdBStep_zero_zero_one_identity k₁ k₂)
      simp only [map_add, map_mul, map_neg, eval_C, hB1, hB2, hB3, hB4, mul_zero, zero_mul,
        add_zero, neg_zero] at he; exact (mul_eq_zero.mp he).resolve_left hk₂⟩
  have hz01 {q : MvPolynomial (Fin 2 ⊕ Fin 4) ℝ} (hq0 : eval z (rdBStep k₁ k₂ 0 q) = 0)
      (hq00 : eval z (rdBStep k₁ k₂ 0 (rdBStep k₁ k₂ 0 q)) = 0) :
      ∃ c₁ c₂ c₃ : ℝ, rdGrad4 z (rdBStep k₁ k₂ 0 (rdBStep k₁ k₂ 1 q)) =
        ρ • rdGrad4 z (rdBStep k₁ k₂ 0 (rdBStep k₁ k₂ 0 q)) + c₁ • rdGrad4 z (rdBStep k₁ k₂ 0 q) +
          c₂ • V 1 + c₃ • V 0 := by
    have hg := congrArg (rdGrad4 z) (rdBStep_zero_one_identity k₁ k₂ q)
    simp only [rdGrad4_add, rdGrad4_neg, rdGrad4_mul, rdGrad4_C, eval_C, smul_zero, add_zero,
      hq00, hq0, hB1, hB2, zero_smul, zero_add] at hg
    have h := eq_neg_inv_smul_of_add hk₂ hg
    simp only [smul_add, smul_smul, neg_mul, mul_comm k₂⁻¹] at h
    exact ⟨_, _, _, by rw [h, ← div_eq_mul_inv, hρ, hV1, hV0]; abel⟩
  have hrow1 (i : Fin 2) : ∃ c₀ : ℝ, rdGrad4 z (rdB2Poly k₁ k₂ i) = ρ ^ i.val • V 1 + c₀ • V 0 := by
    have hrd : ∀ j : Fin 2, rdB2Poly k₁ k₂ j = rdBStep k₁ k₂ j (rdB1Poly k₁ k₂) :=
      Fin.forall_fin_two.mpr ⟨(rdBStep_zero_rdB1 _ _).symm, (rdBStep_one_rdB1 _ _).symm⟩
    obtain ⟨c, hc⟩ := rdGrad4_rdBStep_fin2 hk₂ hB1 hB20 i
    rw [← hrd i, rdBStep_zero_rdB1, hρ, ← hV1, ← hV0] at hc; exact ⟨c, hc⟩
  have hrow2_0 : ∀ i : Fin 2, ∃ c₁ c₀ : ℝ,
      rdGrad4 z (rdB3Poly k₁ k₂ i 0) = ρ ^ i.val • V 2 + c₁ • V 1 + c₀ • V 0 :=
    Fin.forall_fin_two.mpr ⟨⟨0, 0, by simp [hV2]⟩, by
      obtain ⟨d1, d2, d3, hd⟩ := hz01 hB20 hB30
      rw [rdBStep_one_rdB1, rdBStep_zero_rdB1, ← rdB3Poly_def, ← rdB3Poly_def, ← hV2, ← hV1] at hd
      exact ⟨d1 + d2, d3, by rw [hd, Fin.val_one, pow_one]; module⟩⟩
  have hrow2 (i j : Fin 2) : ∃ c₁ c₀ : ℝ,
      rdGrad4 z (rdB3Poly k₁ k₂ i j) = ρ ^ (i.val + j.val) • V 2 + c₁ • V 1 + c₀ • V 0 := by
    obtain ⟨c, hc⟩ := rdGrad4_rdBStep_fin2 hk₂ hB1 (hB3_0 i) j; obtain ⟨c1, c0, hi⟩ := hrow2_0 i
    rw [← rdB3Poly_def, ← rdB3Poly_def, hρ, hi, ← hV0] at hc
    exact ⟨ρ ^ j.val * c1, ρ ^ j.val * c0 + c, by rw [hc, add_comm i.val j.val, pow_add]; module⟩
  have hrow3_00 : ∀ i : Fin 2, ∃ c₂ c₁ c₀ : ℝ, rdGrad4 z (rdBStep k₁ k₂ 0 (rdB3Poly k₁ k₂ i 0)) =
      ρ ^ i.val • V 3 + c₂ • V 2 + c₁ • V 1 + c₀ • V 0 :=
    Fin.forall_fin_two.mpr ⟨⟨0, 0, 0, by simp [hV3]⟩, by
      have hg := congrArg (rdGrad4 z) (rdBStep_zero_zero_one_identity k₁ k₂)
      simp only [rdGrad4_add, rdGrad4_neg, rdGrad4_mul, rdGrad4_C, eval_C, smul_zero, add_zero,
        hB1, hB2, hB3, hB4, zero_smul, zero_add] at hg
      have h := eq_neg_inv_smul_of_add hk₂ hg
      simp only [smul_add, smul_smul, neg_mul, mul_comm k₂⁻¹, ← rdB3Poly_def] at h
      rw [← hV3, ← hV2, ← hV1, ← hV0] at h
      let dA := rdBStep k₁ k₂ 0 rdAPoly; let S := pderiv (Sum.inl 1) (rdB1Poly k₁ k₂)
      exact ⟨-(eval z dA * k₂⁻¹) * 2 - eval z S * k₂⁻¹, -(eval z (rdBStep k₁ k₂ 0 dA) * k₂⁻¹) -
        eval z (rdBStep k₁ k₂ 0 S) * k₂⁻¹ * 2, -(eval z (rdBStep k₁ k₂ 0 (rdBStep k₁ k₂ 0 S)) *
        k₂⁻¹), by rw [h, ← div_eq_mul_inv, hρ, Fin.val_one, pow_one]; dsimp [dA, S]; module⟩⟩
  have hrow3_0 (i : Fin 2) : ∀ j : Fin 2, ∃ c₂ c₁ c₀ : ℝ,
      rdGrad4 z (rdBStep k₁ k₂ 0 (rdB3Poly k₁ k₂ i j)) =
        ρ ^ (i.val + j.val) • V 3 + c₂ • V 2 + c₁ • V 1 + c₀ • V 0 :=
    Fin.forall_fin_two.mpr ⟨by simpa using hrow3_00 i, by
      obtain ⟨d1, d2, d3, hd⟩ := hz01 (hB3_0 i) (hB4_0 i)
      obtain ⟨e2, e1, e0, h3⟩ := hrow3_00 i; obtain ⟨c1, c0, h2⟩ := hrow2_0 i
      simp only [rdB3Poly_def] at h3 h2 ⊢; rw [h3, h2] at hd
      refine ⟨ρ * e2 + d1 * ρ ^ i.val, ρ * e1 + d1 * c1 + d2, ρ * e0 + d1 * c0 + d3, ?_⟩
      rw [hd, Fin.val_one, add_comm i.val 1, pow_add, pow_one]; module⟩
  have hrow3 (i j k : Fin 2) : ∃ c₂ c₁ c₀ : ℝ, rdGrad4 z (rdBStep k₁ k₂ k (rdB3Poly k₁ k₂ i j)) =
      ρ ^ (i.val + j.val + k.val) • V 3 + c₂ • V 2 + c₁ • V 1 + c₀ • V 0 := by
    have hq : ∀ j' : Fin 2, eval z (rdBStep k₁ k₂ 0 (rdB3Poly k₁ k₂ i j')) = 0 :=
      Fin.forall_fin_two.mpr ⟨(rdB3Poly_def k₁ k₂ i 0).symm ▸ hB4_0 i, (rdB3Poly_def k₁ k₂ i 1).symm
        ▸ eval_rdBStep_zero_one_zero hk₂ hB1 hB2 (hB3_0 i) (hB4_0 i)⟩
    obtain ⟨c, hc⟩ := rdGrad4_rdBStep_fin2 hk₂ hB1 (hq j) k; obtain ⟨c2, c1, c0, h30⟩ := hrow3_0 i j
    rw [hρ, h30, ← hV0] at hc; refine ⟨ρ ^ k.val * c2, ρ ^ k.val * c1, ρ ^ k.val * c0 + c, ?_⟩
    rw [hc, add_comm (i.val + j.val) k.val, pow_add]; module
  have hdet := det_fin4_row_combo (rdGMat k₁ k₂ z K) N (ρ ^ (K 0).val)
    (ρ ^ ((K 0).val + (K 1).val)) (ρ ^ ((K 0).val + (K 1).val + (K 2).val))
    (by rw [rdGMat_rows, ← hV0]) (by simpa [rdGMat_rows, V] using hrow1 (K 0))
    (by simpa [rdGMat_rows, V] using hrow2 (K 0) (K 1))
    (by simpa [rdGMat_rows, V] using hrow3 (K 0) (K 1) (K 2))
  rw [hdet, ← pow_add, ← pow_add, show (K 0).val + ((K 0).val + (K 1).val) +
    ((K 0).val + (K 1).val + (K 2).val) = (K 2).val + 2 * (K 1).val + 3 * (K 0).val by ring]
private lemma rdB4Poly_zero_zero_zero (k₁ k₂ : ℝ) :
    rdBStep k₁ k₂ 0 (rdB3Poly k₁ k₂ 0 0) = C (72 * k₂) * (C 3 * X (Sum.inl 0) *
      rdCPoly ^ 2 - C (2 * k₂) * X (Sum.inl 1) * rdCPoly -
      C (9 * k₂) * X (Sum.inl 0) ^ 2 * X (Sum.inl 1)) := by
  rw [rdB3Poly_zero_zero, rdBStep_zero_eq]; simp [rdCPoly_def]; simp only [map_ofNat]; ring
private lemma rdGMat_base_det {k₁ k₂ s : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hs : s ∈ ({-1, 1} : Set ℝ)) :
    -(rdGMat k₁ k₂ (Sum.elim (butterflyX k₁ k₂ s) (butterflyParam k₁ k₂ s)) ![0, 0, 0]).det =
      103680 * (k₁ ^ ((1 : ℝ) / 8)) ^ 14 * (k₂ ^ ((1 : ℝ) / 8)) ^ 50 := by
  obtain ⟨_, _, _, hk2, e1, e2, e3, _, e5, _⟩ := butterfly_rpow_ids hk₁ hk₂
  let z := Sum.elim (butterflyX k₁ k₂ s) (butterflyParam k₁ k₂ s)
  generalize k₁ ^ ((1 : ℝ) / 8) = a at *; generalize k₂ ^ ((1 : ℝ) / 8) = b at *
  have hz : z (Sum.inl 0) = s / 3 * (a * b ^ 3) ∧ z (Sum.inl 1) = s / 3 * (a ^ 3 * b) ∧
      z (Sum.inr 0) = 2 / 3 * (a ^ 6 * b ^ 2) ∧ z (Sum.inr 2) = 2 / 3 * (a ^ 2 * b ^ 6) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [z, Sum.elim_inl, Sum.elim_inr, butterflyX_zero,
      butterflyX_one, butterflyParam_zero, butterflyParam_two, e1, e2, e3, e5]
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    !![-2 * a ^ 7 * b ^ 5 * s, -2 * a ^ 5 * b ^ 7 * s, -(a ^ 2 * b ^ 6), -(a ^ 6 * b ^ 2);
       -2 * a ^ 6 * b ^ 10, -2 * a ^ 4 * b ^ 12, 2 * a * b ^ 11 * s, -4 * a ^ 5 * b ^ 7 * s;
       24 * a ^ 5 * b ^ 15 * s, 24 * a ^ 3 * b ^ 17 * s, -6 * b ^ 16, -6 * a ^ 4 * b ^ 12;
       264 * a ^ 4 * b ^ 20, -216 * a ^ 2 * b ^ 22, 0, 96 * a ^ 3 * b ^ 17 * s]
  have hMat : rdGMat k₁ k₂ z ![0, 0, 0] = M := by
    rcases hs with rfl | rfl <;>
    · ext r c; rw [rdGMat_rows]; fin_cases r
      · fin_cases c <;> simp [M, rdGrad4_apply, rdB1Poly_def, hz] <;> ring
      · fin_cases c <;> simp [M, rdGrad4_apply, rdB2Poly_zero, hz, hk2] <;> ring
      · change rdGrad4 z (rdB3Poly k₁ k₂ 0 0) c = _; rw [rdB3Poly_zero_zero]
        fin_cases c <;> simp [M, rdGrad4_apply, hz, hk2] <;> ring
      · change rdGrad4 z (rdBStep k₁ k₂ 0 (rdB3Poly k₁ k₂ 0 0)) c = _
        rw [rdB4Poly_zero_zero_zero]
        fin_cases c <;> simp [M, rdGrad4_apply, rdCPoly_def, hz, hk2] <;> ring
  rw [hMat, show -M.det = 103680 * a ^ 14 * b ^ 50 * s ^ 2 by
    rw [det_succ_row_zero]; simp [M, det_fin_three, Fin.sum_univ_succ, Fin.succAbove]; ring]
  rcases hs with rfl | rfl <;> ring
private lemma bDetSeq_rdParam_eval {m : ℕ} (k₁ k₂ : ℝ) (K : Fin m → Fin 2)
    (x : Fin 2 → ℝ) (αp : Fin 4 → ℝ) : bDetSeq (paramSlice (rdParamField k₁ k₂) αp) K x =
      eval (Sum.elim x αp) (polyParamBDetSeq (rdPoly k₁ k₂) K) := by
  rw [show paramSlice (rdParamField k₁ k₂) αp = fun y i ↦ eval (Sum.elim y αp) (rdPoly k₁ k₂ i)
      from funext fun y ↦ funext fun i ↦ by rw [paramSlice_apply, rdParamField_eq_eval]]
  exact bDetSeq_param_eval_family (rdPoly k₁ k₂) K x αp

/-- Closed-form butterfly extended-determinant formula: for `0 < k₁, 0 < k₂` (repairing the
`k₁, k₂ ≠ 0` domain on lines 437–442), `s ∈ {-1, 1}`, and all `K : Fin 3 → Fin 2` (with 0-indexed
`K 0, K 1, K 2` corresponding to `i - 1, j - 1, k - 1`),
`\mathcal{G}_{4, ijk} = 103680 (-1)^{i+k} (k₁ k₂)^4 (k₁ / k₂)^{(3/4)(k+2j+3i-9)}`. -/
theorem gDetSeq_rdParamField_butterfly {k₁ k₂ s : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hs : s ∈ ({-1, 1} : Set ℝ)) (K : Fin 3 → Fin 2) :
    gDetSeq (rdParamField k₁ k₂) K (butterflyX k₁ k₂ s) (butterflyParam k₁ k₂ s) =
      103680 * (-1 : ℝ) ^ (K 0).val * (-1 : ℝ) ^ (K 2).val * (k₁ * k₂) ^ 4 *
        (k₁ / k₂) ^ ((3 : ℝ) / 4 * ((K 2).val + 2 * (K 1).val + 3 * (K 0).val - 3 : ℝ)) := by
  obtain ⟨ha, hb, hk1, hk2, _, e2, e3, _, _, _⟩ := butterfly_rpow_ids hk₁ hk₂
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  let z := Sum.elim (butterflyX k₁ k₂ s) (butterflyParam k₁ k₂ s)
  have hcat := (isUnderlyingCatastropheAt_rdParamField_iff hk₁ hk₂ _ _).mpr ⟨s, hs, rfl, rfl⟩
  rw [isUnderlyingCatastropheAt_iff] at hcat
  have hB {m : ℕ} (h1 : 1 ≤ m + 1) (h2 : m + 1 ≤ 4) :
      eval z (polyParamBDetSeq (rdPoly k₁ k₂) (fun _ : Fin m ↦ 0)) = 0 := by
    have h := hcat.2 (m + 1) h1 h2; rwa [bDet_succ_eq_bDetSeq_zero, bDetSeq_rdParam_eval] at h
  have hB1 := polyParamBDetSeq_rd_zero k₁ k₂ (fun _ : Fin 0 ↦ 0) ▸ hB (by omega) (by omega)
  have hB2 := polyParamBDetSeq_rd_one k₁ k₂ (fun _ : Fin 1 ↦ 0) ▸ hB (by omega) (by omega)
  have hB3 := polyParamBDetSeq_rd_two k₁ k₂ (fun _ : Fin 2 ↦ 0) ▸ hB (by omega) (by omega)
  have hB4 := polyParamBDetSeq_rd_three k₁ k₂ (fun _ : Fin 3 ↦ 0) ▸ hB (by omega) (by omega)
  have hA : eval z rdAPoly = (k₁ ^ ((1 : ℝ) / 8)) ^ 6 * (k₂ ^ ((1 : ℝ) / 8)) ^ 2 := by
    simp only [rdAPoly_def, z, map_add, map_mul, map_ofNat, map_pow, eval_X, Sum.elim_inr,
      Sum.elim_inl, butterflyParam_zero, butterflyX_one, e2, e3]
    generalize k₁ ^ ((1 : ℝ) / 8) = a; generalize k₂ ^ ((1 : ℝ) / 8) = b
    rw [show 2 / 3 * (a ^ 6 * b ^ 2) + 3 * (s / 3 * (a ^ 3 * b)) ^ 2 =
      (2 / 3 + s ^ 2 / 3) * (a ^ 6 * b ^ 2) by ring, hs2]; ring
  have hρ : -(eval z rdAPoly / k₂) = -((k₁ ^ ((1 : ℝ) / 8) / k₂ ^ ((1 : ℝ) / 8)) ^ 6) := by
    rw [hA]; nth_rw 2 [hk2]; field_simp [hb.ne']
  rw [gDetSeq_rd_eval_reduce, rdGMat_det_reduce hk₂.ne' hB1 hB2 hB3 hB4 K, neg_mul_eq_mul_neg,
    rdGMat_base_det hk₁ hk₂ hs, hρ]
  let m := (K 2).val + 2 * (K 1).val + 3 * (K 0).val
  have hrpow : (k₁ / k₂) ^ ((3 : ℝ) / 4 * ((K 2).val + 2 * (K 1).val + 3 * (K 0).val - 3 : ℝ)) =
      (k₁ ^ ((1 : ℝ) / 8) / k₂ ^ ((1 : ℝ) / 8)) ^ (6 * m) *
        (k₁ ^ ((1 : ℝ) / 8)) ^ (-18 : ℤ) * (k₂ ^ ((1 : ℝ) / 8)) ^ (18 : ℤ) := by
    rw [show k₁ / k₂ = (k₁ ^ ((1 : ℝ) / 8) / k₂ ^ ((1 : ℝ) / 8)) ^ 8 by rw [div_pow, ← hk1, ← hk2],
      ← rpow_natCast _ 8, ← rpow_mul (by positivity),
      show ((8 : ℕ) : ℝ) * ((3 : ℝ) / 4 * ((K 2).val + 2 * (K 1).val + 3 * (K 0).val - 3 : ℝ)) =
        ((6 * m : ℕ) : ℝ) + (-18 : ℤ) by dsimp only [m]; push_cast; ring,
      rpow_add (by positivity), rpow_natCast, rpow_intCast, div_zpow,
      show (-18 : ℤ) = -(18 : ℤ) from rfl, _root_.zpow_neg, _root_.zpow_neg]
    field_simp [ha.ne', hb.ne']
  have hsgn : (-1 : ℝ) ^ m = (-1 : ℝ) ^ (K 0).val * (-1 : ℝ) ^ (K 2).val := by
    dsimp only [m]; generalize K 0 = i0; generalize K 2 = i2
    fin_cases i0 <;> fin_cases i2 <;> simp [pow_add, pow_mul] <;> norm_num
  rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, show (K 2).val + 2 * (K 1).val + 3 * (K 0).val = m
    from rfl, hsgn, hrpow]
  generalize k₁ ^ ((1 : ℝ) / 8) = a at ha hk1 ⊢; generalize k₂ ^ ((1 : ℝ) / 8) = b at hb hk2 ⊢
  rw [hk1, hk2]; field_simp [ha.ne', hb.ne']

/-- For any `s : ℝ` and positive diffusion `k₁, k₂ > 0`, `rdParamField k₁ k₂` has full subrank
`1` at `(butterflyX k₁ k₂ s, butterflyParam k₁ k₂ s)`. -/
theorem hasFullSubrankAt_rdParamField_butterfly {k₁ k₂ s : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    HasFullSubrankAt (paramSlice (rdParamField k₁ k₂) (butterflyParam k₁ k₂ s))
      (butterflyX k₁ k₂ s) := by
  rw [hasFullSubrankAt_iff, subrank_eq_sub_one_iff_forall_adjugate_col_ne_zero]
  simp only [paramSlice_rdParamField, jacobianMap_rdField, adjugate_fin_two]
  exact Fin.forall_fin_two.mpr ⟨fun h0 ↦ hk₂.ne' (by simpa using congrFun h0 0),
    fun h0 ↦ hk₁.ne' (by simpa using congrFun h0 1)⟩

/-- At any butterfly point with `k₁, k₂ > 0`, `rdParamField k₁ k₂` exhibits a full codimension-4
underlying catastrophe. -/
theorem isFullUnderlyingCatastropheAt_rdParamField_butterfly {k₁ k₂ s : ℝ} (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) (hs : s ∈ ({-1, 1} : Set ℝ)) :
    IsFullUnderlyingCatastropheAt (rdParamField k₁ k₂)
      (butterflyX k₁ k₂ s) (butterflyParam k₁ k₂ s) :=
  (isFullUnderlyingCatastropheAt_iff _ _ _).mpr
    ⟨(isUnderlyingCatastropheAt_rdParamField_iff hk₁ hk₂ _ _).mpr ⟨s, hs, rfl, rfl⟩,
      fun K ↦ by rw [gDetSeq_rdParamField_butterfly hk₁ hk₂ hs K]; positivity⟩

/-- Counterexample to the unguarded butterfly formula (lines 394–402) and eq. (440) for
nonzero negative diffusion `k₁ = k₂ = -1`: `(butterflyX (-1) (-1) 1, butterflyParam (-1) (-1) 1)`
is not a steady state, whereas `(![1 / 3, -1 / 3], ![2 / 3, 16 / 27, 2 / 3, -16 / 27])` is a
genuine full codimension-4 butterfly whose `\mathcal{G}_{4, 111}` equals `-103680 ≠ 103680`. -/
theorem rdParamField_butterfly_neg_diffusion_counterexample :
    rdField (-1) (-1) (butterflyParam (-1) (-1) 1 0) (butterflyParam (-1) (-1) 1 1)
      (butterflyParam (-1) (-1) 1 2) (butterflyParam (-1) (-1) 1 3)
      (butterflyX (-1) (-1) 1) ≠ 0 ∧
    let x : Fin 2 → ℝ := ![1 / 3, -1 / 3]
    let αp : Fin 4 → ℝ := ![2 / 3, 16 / 27, 2 / 3, -16 / 27]
    IsFullUnderlyingCatastropheAt (rdParamField (-1) (-1)) x αp ∧
      gDetSeq (rdParamField (-1) (-1)) 0 x αp ≠
        103680 * (-1 : ℝ) ^ ((0 : Fin 3 → Fin 2) 0).val *
          (-1 : ℝ) ^ ((0 : Fin 3 → Fin 2) 2).val * ((-1 : ℝ) * (-1)) ^ 4 *
          ((-1 : ℝ) / (-1)) ^ ((3 : ℝ) / 4 *
            (((0 : Fin 3 → Fin 2) 2).val + 2 * ((0 : Fin 3 → Fin 2) 1).val +
              3 * ((0 : Fin 3 → Fin 2) 0).val - 3 : ℝ)) := by
  have h1 : ((-1 : ℝ) * (-1) ^ 3) ^ ((1 : ℝ) / 8) = 1 := by norm_num
  have h2 : ((-1 : ℝ) ^ 3 * (-1)) ^ ((1 : ℝ) / 8) = 1 := by norm_num
  have h3 : ((-1 : ℝ) ^ 3 * (-1)) ^ ((1 : ℝ) / 4) = 1 := by norm_num
  have h4 : ((-1 : ℝ) ^ 3 * (-1)) ^ ((3 : ℝ) / 8) = 1 := by norm_num
  have h5 : ((-1 : ℝ) * (-1) ^ 3) ^ ((1 : ℝ) / 4) = 1 := by norm_num
  have hneq : rdField (-1) (-1) (butterflyParam (-1) (-1) 1 0) (butterflyParam (-1) (-1) 1 1)
      (butterflyParam (-1) (-1) 1 2) (butterflyParam (-1) (-1) 1 3)
      (butterflyX (-1) (-1) 1) ≠ 0 := by
    intro h0; have hc := congrFun h0 0
    simp only [rdField_zero, butterflyX_zero, butterflyX_one, butterflyParam_zero,
      butterflyParam_one, butterflyParam_two, h1, h2, h3, h4, h5, Pi.zero_apply] at hc
    norm_num at hc
  dsimp only
  let x : Fin 2 → ℝ := ![1 / 3, -1 / 3]
  let αp : Fin 4 → ℝ := ![2 / 3, 16 / 27, 2 / 3, -16 / 27]
  let z := Sum.elim x αp
  have hF0 : rdParamField (-1) (-1) (x, αp) = 0 := by
    rw [funext_iff, Fin.forall_fin_two]; simp [rdParamField_def, x, αp]; norm_num
  have hB1 : eval z (rdB1Poly (-1) (-1)) = 0 := by simp [z, rdB1Poly_def, x, αp]; norm_num
  have hB2 : eval z (rdB2Poly (-1) (-1) 0) = 0 := by simp [z, rdB2Poly_zero, x, αp]; norm_num
  have hB3 : eval z (rdB3Poly (-1) (-1) 0 0) = 0 := by
    rw [rdB3Poly_zero_zero]; simp [z, x, αp]; norm_num
  have hB4 : eval z (rdBStep (-1) (-1) 0 (rdB3Poly (-1) (-1) 0 0)) = 0 := by
    rw [rdB4Poly_zero_zero_zero]; simp [z, rdCPoly_def, x, αp]; norm_num
  have hA : eval z rdAPoly = 1 := by simp [z, rdAPoly_def, x, αp]; norm_num
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    !![-2, 2, -1, -1; 2, -2, -2, 4; 24, -24, -6, -6; -264, -216, 0, -96]
  have hMat : rdGMat (-1) (-1) z ![0, 0, 0] = M := by
    ext r c; rw [rdGMat_rows]; fin_cases r
    · fin_cases c <;> simp [M, rdGrad4_apply, rdB1Poly_def, z, x, αp] <;> norm_num
    · fin_cases c <;> simp [M, rdGrad4_apply, rdB2Poly_zero, z, x, αp] <;> norm_num
    · change rdGrad4 z (rdB3Poly (-1) (-1) 0 0) c = _; rw [rdB3Poly_zero_zero]
      fin_cases c <;> simp [M, rdGrad4_apply, z, x, αp] <;> norm_num
    · change rdGrad4 z (rdBStep (-1) (-1) 0 (rdB3Poly (-1) (-1) 0 0)) c = _
      rw [rdB4Poly_zero_zero_zero]
      fin_cases c <;> simp [M, rdGrad4_apply, rdCPoly_def, z, x, αp] <;> norm_num
  have hbase : -(rdGMat (-1) (-1) z ![0, 0, 0]).det = -103680 := by
    rw [hMat, det_succ_row_zero]; simp [M, det_fin_three, Fin.sum_univ_succ, Fin.succAbove]
    norm_num
  have hG : ∀ K : Fin 3 → Fin 2, gDetSeq (rdParamField (-1) (-1)) K x αp = -103680 := by
    intro K
    rw [gDetSeq_rd_eval_reduce, rdGMat_det_reduce (by norm_num : (-1 : ℝ) ≠ 0) hB1 hB2 hB3 hB4 K,
      hA, show -(1 / (-1 : ℝ)) = 1 by norm_num, one_pow, one_mul, hbase]
  refine ⟨hneq, (isFullUnderlyingCatastropheAt_iff _ _ _).mpr
    ⟨(isUnderlyingCatastropheAt_iff _ _ _).mpr ⟨hF0, fun i hi1 hi2 ↦ ?_⟩, fun K ↦ ?_⟩, ?_⟩
  · rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl
    · rw [paramSlice_rdParamField, bDet_rdField_one]; simp; norm_num
    · rw [paramSlice_rdParamField, bDet_rdField_two]; simp; norm_num
    · rw [paramSlice_rdParamField, bDet_rdField_three]; simp; norm_num
    · rw [paramSlice_rdParamField, bDet_rdField_four]; simp; norm_num
  · rw [hG K]; norm_num
  · rw [hG 0]; norm_num

/-- Counterexample to eq. (440) and line 442 (`iff k₁, k₂ ≠ 0`) for opposite-sign diffusion
`k₁ = 1, k₂ = -1`: `(![0, 0], ![1, 0, -1, 0])` is a genuine full codimension-4 butterfly of
`rdParamField 1 (-1)` whose `\mathcal{G}_{4, 211}` equals `51840 ≠ -103680`. -/
theorem rdParamField_butterfly_mixed_sign_diffusion_counterexample :
    let x : Fin 2 → ℝ := ![0, 0]
    let αp : Fin 4 → ℝ := ![1, 0, -1, 0]
    let K : Fin 3 → Fin 2 := ![1, 0, 0]
    IsFullUnderlyingCatastropheAt (rdParamField 1 (-1)) x αp ∧
      gDetSeq (rdParamField 1 (-1)) K x αp ≠
        103680 * (-1 : ℝ) ^ (K 0).val * (-1 : ℝ) ^ (K 2).val *
          ((1 : ℝ) * (-1)) ^ 4 * ((1 : ℝ) / (-1)) ^ ((3 : ℝ) / 4 *
            ((K 2).val + 2 * (K 1).val + 3 * (K 0).val - 3 : ℝ)) := by
  dsimp only
  let x : Fin 2 → ℝ := ![0, 0]
  let αp : Fin 4 → ℝ := ![1, 0, -1, 0]
  let z := Sum.elim x αp
  have hF0 : rdParamField 1 (-1) (x, αp) = 0 := by
    rw [funext_iff, Fin.forall_fin_two]; simp [rdParamField_def, x, αp]
  have hB1 : eval z (rdB1Poly 1 (-1)) = 0 := by simp [z, rdB1Poly_def, x, αp]
  have hB2 : eval z (rdB2Poly 1 (-1) 0) = 0 := by simp [z, rdB2Poly_zero, x, αp]
  have hB3 : eval z (rdB3Poly 1 (-1) 0 0) = 0 := by
    rw [rdB3Poly_zero_zero]; simp [z, x, αp]; norm_num
  have hB4 : eval z (rdBStep 1 (-1) 0 (rdB3Poly 1 (-1) 0 0)) = 0 := by
    rw [rdB4Poly_zero_zero_zero]; simp [z, rdCPoly_def, x, αp]
  have hA : eval z rdAPoly = 1 := by simp [z, rdAPoly_def, x, αp]
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, 0, 1, -1; -6, -6, 0, 0; 0, 0, -6, -18; -216, 144, 0, 0]
  have hMat : rdGMat 1 (-1) z ![0, 0, 0] = M := by
    ext r c; rw [rdGMat_rows]; fin_cases r
    · fin_cases c <;> simp [M, rdGrad4_apply, rdB1Poly_def, z, x, αp]
    · fin_cases c <;> simp [M, rdGrad4_apply, rdB2Poly_zero, z, x, αp]
    · change rdGrad4 z (rdB3Poly 1 (-1) 0 0) c = _; rw [rdB3Poly_zero_zero]
      fin_cases c <;> simp [M, rdGrad4_apply, z, x, αp]; norm_num
    · change rdGrad4 z (rdBStep 1 (-1) 0 (rdB3Poly 1 (-1) 0 0)) c = _
      rw [rdB4Poly_zero_zero_zero]
      fin_cases c <;> simp [M, rdGrad4_apply, rdCPoly_def, z, x, αp] <;> norm_num
  have hbase : -(rdGMat 1 (-1) z ![0, 0, 0]).det = 51840 := by
    rw [hMat, det_succ_row_zero]; simp [M, det_fin_three, Fin.sum_univ_succ, Fin.succAbove]
    norm_num
  have hG : ∀ K : Fin 3 → Fin 2, gDetSeq (rdParamField 1 (-1)) K x αp = 51840 := by
    intro K
    rw [gDetSeq_rd_eval_reduce, rdGMat_det_reduce (by norm_num : (-1 : ℝ) ≠ 0) hB1 hB2 hB3 hB4 K,
      hA, show -(1 / (-1 : ℝ)) = 1 by norm_num, one_pow, one_mul, hbase]
  refine ⟨(isFullUnderlyingCatastropheAt_iff _ _ _).mpr
    ⟨(isUnderlyingCatastropheAt_iff _ _ _).mpr ⟨hF0, fun i hi1 hi2 ↦ ?_⟩, fun K ↦ ?_⟩, ?_⟩
  · rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl
    · rw [paramSlice_rdParamField, bDet_rdField_one]; simp
    · rw [paramSlice_rdParamField, bDet_rdField_two]; simp
    · rw [paramSlice_rdParamField, bDet_rdField_three]; simp; norm_num
    · rw [paramSlice_rdParamField, bDet_rdField_four]; simp
  · rw [hG K]; norm_num
  · rw [hG ![1, 0, 0]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_one,
      Fin.val_zero, Nat.cast_one, Nat.cast_zero]
    norm_num

end ButterflyFullness

/-! ### 3. Degeneracy of lower-codimension $\mathcal{G}$-determinants -/

section Degeneracies
open MvPolynomial

/-- Parameter-selected slice of `rdField` around base parameters `αp : Fin 4 → ℝ`, varying `m`
chosen parameters indexed by `sel : Fin m → Fin 4` via `q.2 : Fin m → ℝ`. -/
def rdParamSelField {m : ℕ} (k₁ k₂ : ℝ) (αp : Fin 4 → ℝ) (sel : Fin m → Fin 4)
    (q : (Fin 2 → ℝ) × (Fin m → ℝ)) (i : Fin 2) : ℝ :=
  let βp : Fin 4 → ℝ := fun t ↦ αp t + ∑ j : Fin m, if sel j = t then q.2 j else 0
  rdField k₁ k₂ (βp 0) (βp 1) (βp 2) (βp 3) q.1 i
/-- Definitional equation for `rdParamSelField`. -/
theorem rdParamSelField_def {m : ℕ} (k₁ k₂ : ℝ) (αp : Fin 4 → ℝ) (sel : Fin m → Fin 4)
    (q : (Fin 2 → ℝ) × (Fin m → ℝ)) (i : Fin 2) : rdParamSelField k₁ k₂ αp sel q i =
      let βp : Fin 4 → ℝ := fun t ↦ αp t + ∑ j : Fin m, if sel j = t then q.2 j else 0
      rdField k₁ k₂ (βp 0) (βp 1) (βp 2) (βp 3) q.1 i := by rfl
/-- Evaluation formula for `rdParamSelField`. -/
@[simp, grind =] theorem rdParamSelField_apply {m : ℕ} (k₁ k₂ : ℝ) (αp : Fin 4 → ℝ)
    (sel : Fin m → Fin 4) (q : (Fin 2 → ℝ) × (Fin m → ℝ)) (i : Fin 2) :
    rdParamSelField k₁ k₂ αp sel q i =
      let βp : Fin 4 → ℝ := fun t ↦ αp t + ∑ j : Fin m, if sel j = t then q.2 j else 0
      rdField k₁ k₂ (βp 0) (βp 1) (βp 2) (βp 3) q.1 i := by rfl
/-- Slice at parameter perturbation `0` recovers `rdField`. -/
@[simp, grind =] theorem paramSlice_rdParamSelField {m : ℕ} (k₁ k₂ : ℝ) (αp : Fin 4 → ℝ)
    (sel : Fin m → Fin 4) : paramSlice (rdParamSelField k₁ k₂ αp sel) 0 =
      rdField k₁ k₂ (αp 0) (αp 1) (αp 2) (αp 3) := by ext x i; simp [paramSlice_apply]
/-- Every parameter-selected slice `rdParamSelField` is globally `C^∞`. -/
theorem contDiff_rdParamSelField {m : ℕ} (k₁ k₂ : ℝ) (αp : Fin 4 → ℝ) (sel : Fin m → Fin 4) :
    ContDiff ℝ ∞ (rdParamSelField k₁ k₂ αp sel) := by
  have hβ (t : Fin 4) : ContDiff ℝ ∞ (fun q : (Fin 2 → ℝ) × (Fin m → ℝ) ↦
      αp t + ∑ j : Fin m, if sel j = t then q.2 j else 0) :=
    contDiff_const.add (.sum fun j _ ↦ by by_cases h : sel j = t <;> simp only [h, ↓reduceIte] <;>
      fun_prop)
  have h0 := hβ 0; have h1 := hβ 1; have h2 := hβ 2; have h3 := hβ 3
  refine contDiff_pi.mpr fun i ↦ ?_; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, rdParamSelField_def, rdField_zero,
      rdField_one] <;> fun_prop
private lemma det_eq_zero_of_mulVec_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {w : n → ℝ} (hw0 : w ≠ 0) (hmul : M *ᵥ w = 0) : M.det = 0 := by
  have h := congrArg (M.adjugate *ᵥ ·) hmul
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw0; exact (mul_eq_zero.mp (congrFun h i)).resolve_right hi
private lemma gDetSeq_rdParamSelField_eq_zero {m : ℕ} {k₁ k₂ : ℝ} {αp : Fin 4 → ℝ}
    {sel : Fin (m + 1) → Fin 4} {K : Fin m → Fin 2} {x : Fin 2 → ℝ}
    (hw0 : (fun i : Fin 2 ↦
      (jacobianMap (rdField k₁ k₂ (αp 0) (αp 1) (αp 2) (αp 3)) x).adjugate i 0) ≠ 0)
    (hB1 : bDet (rdField k₁ k₂ (αp 0) (αp 1) (αp 2) (αp 3)) 1 x = 0)
    (hrows : ∀ s : Fin (m + 1), bDetSeq (rdField k₁ k₂ (αp 0) (αp 1) (αp 2) (αp 3)) (Fin.snoc
      (fun t : Fin s.val ↦ K ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_of_lt_succ s.isLt)⟩) 0) x =
        0) : gDetSeq (rdParamSelField k₁ k₂ αp sel) K x 0 = 0 := by
  let F := rdParamSelField k₁ k₂ αp sel; let f := rdField k₁ k₂ (αp 0) (αp 1) (αp 2) (αp 3)
  let w : Fin 2 → ℝ := fun j ↦ (jacobianMap f x).adjugate j 0
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 ⊕ Fin (m + 1) → ℝ) := (sumProdCLE 2 (m + 1)).symm
    |>.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) (Fin (m + 1) → ℝ))
  have hL (y : Fin 2 → ℝ) : L y = Sum.elim y 0 := by simp [L, sumProdCLE_symm_apply]
  have hLs (j : Fin 2) : L (Pi.single j 1) = Pi.single (Sum.inl j) 1 := by
    rw [hL]; ext (a | b) <;> simp [Pi.single_apply]
  have hle : ((m + 2 : ℕ) : WithTop ℕ∞) ≤ ∞ :=
    by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top
  have haug_diff : DifferentiableAt ℝ (augSystem F K) (Sum.elim x 0) :=
    differentiableAt_augSystem ((contDiff_rdParamSelField k₁ k₂ αp sel).contDiffAt.of_le hle)
  have hchain (r : Fin 2 ⊕ Fin (m + 1)) (j : Fin 2) :
      jacobianMap (augSystem F K) (Sum.elim x 0) r (Sum.inl j) =
        fderiv ℝ (fun y ↦ augSystem F K (Sum.elim y 0) r) x (Pi.single j 1) := by
    have hr : DifferentiableAt ℝ (fun p ↦ augSystem F K p r) (L x) :=
      hL x ▸ (differentiableAt_pi.mp haug_diff) r
    rw [show (fun y ↦ augSystem F K (Sum.elim y 0) r) = (fun p ↦ augSystem F K p r) ∘ L from
      funext fun y ↦ by simp [hL], fderiv_comp x hr L.differentiableAt, L.fderiv,
      ContinuousLinearMap.comp_apply, hLs, hL, jacobianMap_apply]
  rw [gDetSeq_apply]; refine det_eq_zero_of_mulVec_eq_zero (w := Sum.elim w 0)
    (fun h ↦ hw0 (funext fun i ↦ congrFun h (Sum.inl i))) ?_
  ext r; simp only [mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    mul_zero, Finset.sum_const_zero, add_zero, Pi.zero_apply]
  cases r with
  | inl i =>
    refine (Finset.sum_congr rfl fun j _ ↦ by
      rw [hchain, show (fun y ↦ augSystem F K (Sum.elim y 0) (Sum.inl i)) = fun y ↦ f y i from
        funext fun y ↦ by simp [F, f, augSystem_apply_inl], ← jacobianMap_apply]).trans ?_
    have hm := congrFun (congrFun (mul_adjugate (jacobianMap f x)) i) 0
    rwa [← bDet_one, hB1, zero_smul, Matrix.zero_apply, Matrix.mul_apply] at hm
  | inr s =>
    let Ks (t : Fin s.val) := K ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_of_lt_succ s.isLt)⟩
    have hfun : (fun y ↦ augSystem F K (Sum.elim y 0) (Sum.inr s)) = bDetSeq f Ks := funext fun y ↦
      by rw [augSystem_apply_inr, show Sum.elim y (0 : Fin _ → ℝ) ∘ Sum.inr = 0 from rfl,
        show Sum.elim y (0 : Fin _ → ℝ) ∘ Sum.inl = y from rfl, paramSlice_rdParamSelField]
    refine (Finset.sum_congr rfl fun j _ ↦ by rw [hchain, hfun]).trans ?_
    have b := bDetSeq_succ_eq_dotProduct_adjugate f (Fin.snoc Ks 0) x
    rw [hrows s, Fin.snoc_last, Fin.init_snoc] at b
    simpa only [dotProduct, w, mul_comm] using b.symm
private lemma bDetSeq_snoc_zero_eq_bDet {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ} :
    (∀ g : Fin 0 → Fin 2, bDetSeq f (Fin.snoc g 0) x = bDet f 2 x) ∧
    (∀ g : Fin 1 → Fin 2, g 0 = 0 → bDetSeq f (Fin.snoc g 0) x = bDet f 3 x) :=
  ⟨fun _ ↦ by rw [bDet_succ_eq_bDetSeq_zero]; congr 1, fun g hg ↦ by
    rw [bDet_succ_eq_bDetSeq_zero]; congr 1; exact funext (Fin.forall_fin_two.mpr ⟨hg, rfl⟩)⟩
private lemma adj_rd_ne {k₁ k₂ : ℝ} (hk₂ : k₂ ≠ 0) (p : Fin 4 → ℝ) (x : Fin 2 → ℝ) :
    (fun i : Fin 2 ↦ (jacobianMap (rdField k₁ k₂ (p 0) (p 1) (p 2) (p 3)) x).adjugate i 0) ≠ 0 := by
  intro h0; have c := congrFun h0 0; rw [jacobianMap_rdField, adjugate_fin_two] at c
  exact hk₂ (by simpa using c)
/-- At any cusp point (`\mathcal{B}_1 = \mathcal{B}_2 = 0`) with `k₂ ≠ 0`, the fold extended
determinant `\mathcal{G}_1` vanishes for every 1-parameter slice `sel : Fin 1 → Fin 4`. -/
theorem gDet_paramSel1_rdField_eq_zero_at_cusp {k₁ k₂ : ℝ} {αp : Fin 4 → ℝ} {x : Fin 2 → ℝ}
    (hk₂ : k₂ ≠ 0) (hB1 : bDet (rdField k₁ k₂ (αp 0) (αp 1) (αp 2) (αp 3)) 1 x = 0)
    (hB2 : bDet (rdField k₁ k₂ (αp 0) (αp 1) (αp 2) (αp 3)) 2 x = 0) (sel : Fin 1 → Fin 4) :
    gDet (rdParamSelField k₁ k₂ αp sel) x 0 = 0 := by
  rw [gDet_def]; refine gDetSeq_rdParamSelField_eq_zero (adj_rd_ne hk₂ αp x) hB1 fun s ↦ ?_
  fin_cases s; rw [bDetSeq_snoc_zero_eq_bDet.1, hB2]
/-- At any cusp point (`\mathcal{B}_1 = \mathcal{B}_2 = 0`) with full subrank, the fold extended
determinant `\mathcal{G}_1` vanishes for every 1-parameter slice `sel : Fin 1 → Fin 4`. -/
theorem gDet_paramSel1_rdField_eq_zero_at_cusp_of_subrank {k₁ k₂ : ℝ} {αp : Fin 4 → ℝ}
    {x : Fin 2 → ℝ} (hsub : HasFullSubrankAt (rdField k₁ k₂ (αp 0) (αp 1) (αp 2) (αp 3)) x)
    (hB1 : bDet (rdField k₁ k₂ (αp 0) (αp 1) (αp 2) (αp 3)) 1 x = 0)
    (hB2 : bDet (rdField k₁ k₂ (αp 0) (αp 1) (αp 2) (αp 3)) 2 x = 0) (sel : Fin 1 → Fin 4) :
    gDet (rdParamSelField k₁ k₂ αp sel) x 0 = 0 := by
  rw [gDet_def]; refine gDetSeq_rdParamSelField_eq_zero
    ((subrank_eq_sub_one_iff_forall_adjugate_col_ne_zero _ _).mp
      (hasFullSubrankAt_iff _ _ |>.mp hsub) 0) hB1 fun s ↦ ?_
  fin_cases s; rw [bDetSeq_snoc_zero_eq_bDet.1, hB2]
/-- At any swallowtail (`\mathcal{B}_1 = \mathcal{B}_2 = \mathcal{B}_3 = 0`) with `k₂ ≠ 0`, both
`\mathcal{G}_{2, 1}` and `\mathcal{G}_{2, 2}` vanish for every 2-parameter slice `sel`. -/
theorem gDetSeq_paramSel2_rdField_eq_zero_at_swallowtail {k₁ k₂ : ℝ} {αp : Fin 4 → ℝ}
    {x : Fin 2 → ℝ} (hk₂ : k₂ ≠ 0) (hB1 : bDet (rdField k₁ k₂ (αp 0) (αp 1) (αp 2) (αp 3)) 1 x = 0)
    (hB2 : bDet (rdField k₁ k₂ (αp 0) (αp 1) (αp 2) (αp 3)) 2 x = 0)
    (hB3 : bDet (rdField k₁ k₂ (αp 0) (αp 1) (αp 2) (αp 3)) 3 x = 0) (sel : Fin 2 → Fin 4)
    (K : Fin 1 → Fin 2) : gDetSeq (rdParamSelField k₁ k₂ αp sel) K x 0 = 0 := by
  refine gDetSeq_rdParamSelField_eq_zero (adj_rd_ne hk₂ αp x) hB1 fun s ↦ ?_
  rcases fin2_cases s with rfl | rfl
  · rw [bDetSeq_snoc_zero_eq_bDet.1, hB2]
  · rcases fin2_cases (K 0) with hK0 | hK0
    · dsimp only [Fin.val_one]
      rw [bDetSeq_snoc_zero_eq_bDet.2 (fun t ↦ K ⟨t.val, _⟩) (by simpa using hK0), hB3]
    · let z : Fin 2 ⊕ Fin 4 → ℝ := Sum.elim x fun j ↦
        match j with | 0 => αp 0 | 1 => αp 1 | 2 => αp 2 | 3 => αp 3
      have hz {n : ℕ} (h : bDet (rdField k₁ k₂ (αp 0) (αp 1) (αp 2) (αp 3)) (n + 1) x = 0) :
          eval z (polyParamBDetSeq (rdPoly k₁ k₂) (fun _ : Fin n ↦ 0)) = 0 := by
        rwa [bDet_succ_eq_bDetSeq_zero, bDetSeq_rdField_eval] at h
      have hz1 := polyParamBDetSeq_rd_zero k₁ k₂ _ ▸ hz hB1
      have hz2 := polyParamBDetSeq_rd_one k₁ k₂ _ ▸ hz hB2
      have hz3 := polyParamBDetSeq_rd_two k₁ k₂ _ ▸ hz hB3
      rw [bDetSeq_rdField_eval, polyParamBDetSeq_rd_two]
      change eval z (rdB3Poly k₁ k₂ (K 0) 0) = 0; rw [hK0, rdB3Poly_def, ← rdBStep_one_rdB1]
      exact eval_rdBStep_zero_one_zero hk₂ hz1 hz2 (by rwa [rdBStep_zero_rdB1])
        (by rwa [rdBStep_zero_rdB1, ← rdB3Poly_def])
/-- At any swallowtail (`\mathcal{B}_1 = \mathcal{B}_2 = \mathcal{B}_3 = 0`) with full subrank,
both `\mathcal{G}_{2, 1}` and `\mathcal{G}_{2, 2}` vanish for every 2-parameter slice `sel`. -/
theorem gDetSeq_paramSel2_rdField_eq_zero_at_swallowtail_of_subrank {k₁ k₂ : ℝ} {αp : Fin 4 → ℝ}
    {x : Fin 2 → ℝ} (hsub : HasFullSubrankAt (rdField k₁ k₂ (αp 0) (αp 1) (αp 2) (αp 3)) x)
    (hB1 : bDet (rdField k₁ k₂ (αp 0) (αp 1) (αp 2) (αp 3)) 1 x = 0)
    (hB2 : bDet (rdField k₁ k₂ (αp 0) (αp 1) (αp 2) (αp 3)) 2 x = 0)
    (hB3 : bDet (rdField k₁ k₂ (αp 0) (αp 1) (αp 2) (αp 3)) 3 x = 0) (sel : Fin 2 → Fin 4)
    (K : Fin 1 → Fin 2) : gDetSeq (rdParamSelField k₁ k₂ αp sel) K x 0 = 0 := by
  by_cases hk₂ : k₂ = 0
  · subst hk₂; rw [bDet_rdField_three] at hB3
    have hc0 : αp 2 + 3 * x 0 ^ 2 = 0 := (pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp (by linarith)
    refine False.elim (((subrank_eq_sub_one_iff_forall_adjugate_col_ne_zero _ _).mp
      (hasFullSubrankAt_iff _ _ |>.mp hsub) 0) ?_)
    ext i; rw [jacobianMap_rdField, adjugate_fin_two]; fin_cases i <;> simp [hc0]
  · exact gDetSeq_paramSel2_rdField_eq_zero_at_swallowtail hk₂ hB1 hB2 hB3 sel K
/-- Sharpness of `k₂ ≠ 0` and `HasFullSubrankAt` in the cusp/swallowtail `\mathcal{G}`-degeneracy
theorems: at `(k₁, k₂) = (1, 0)`, `x = ![1, 0]`, `αp = ![1, -1, -3, 2]` along `γ + 3 u² = 0` where
`HasFullSubrankAt` fails, `rdField = 0` and `\mathcal{B}_1 = \mathcal{B}_2 = \mathcal{B}_3 = 0`, yet
both `\mathcal{G}_1` (varying `δ`) and `\mathcal{G}_{2, 2}` (varying `(γ, δ)`) are nonzero. -/
theorem rdField_cusp_swallowtail_subrank_sharpness_k2_zero :
    let x : Fin 2 → ℝ := ![1, 0]; let αp : Fin 4 → ℝ := ![1, -1, -3, 2]
    let f := rdField 1 0 (αp 0) (αp 1) (αp 2) (αp 3)
    f x = 0 ∧ bDet f 1 x = 0 ∧ bDet f 2 x = 0 ∧ bDet f 3 x = 0 ∧ ¬ HasFullSubrankAt f x ∧
      gDet (rdParamSelField 1 0 αp ![3]) x 0 ≠ 0 ∧
      gDetSeq (rdParamSelField 1 0 αp ![2, 3]) ![1] x 0 ≠ 0 := by
  dsimp only; let x : Fin 2 → ℝ := ![1, 0]; let αp : Fin 4 → ℝ := ![1, -1, -3, 2]
  let f := rdField 1 0 (αp 0) (αp 1) (αp 2) (αp 3)
  have hf : f x = 0 := by rw [funext_iff, Fin.forall_fin_two]; simp [f, x, αp]; norm_num
  have hB1 : bDet f 1 x = 0 := by rw [bDet_rdField_one]; simp [x, αp]
  have hB2 : bDet f 2 x = 0 := by rw [bDet_rdField_two]; simp [x, αp]
  have hB3 : bDet f 3 x = 0 := by rw [bDet_rdField_three]; simp [x, αp]
  have hnsub : ¬ HasFullSubrankAt f x := fun h ↦
    ((subrank_eq_sub_one_iff_forall_adjugate_col_ne_zero _ _).mp
      ((hasFullSubrankAt_iff _ _).mp h) 0)
      (by ext i; rw [jacobianMap_rdField, adjugate_fin_two]; fin_cases i <;> simp [x, αp])
  have hG1 : gDet (rdParamSelField 1 0 αp ![3]) x 0 ≠ 0 := by
    let P1 : Fin 2 → MvPolynomial (Fin 2 ⊕ Fin 1) ℝ := ![-(X (Sum.inl 0) - 1 + X (Sum.inl 1) +
      X (Sum.inl 1) ^ 3), -(C 2 + X (Sum.inr 0) - C 3 * X (Sum.inl 0) + X (Sum.inl 0) ^ 3)]
    have hev : rdParamSelField 1 0 αp ![3] = fun q i ↦ eval (Sum.elim q.1 q.2) (P1 i) := by
      ext q i; fin_cases i <;> (dsimp only [P1, αp]; simp; ring)
    have hp0 : polyAug P1 (fun _ : Fin 0 ↦ 0) (Sum.inr 0) =
        (1 + C 3 * X (Sum.inl 1) ^ 2) * (C 3 - C 3 * X (Sum.inl 0) ^ 2) := by
      rw [polyAug_apply_inr, polyParamBDetSeq_zero, det_fin_two]; dsimp only [P1]; simp
      simp only [map_ofNat]; ring
    have he1 (k : Fin 3) : (finSumFinEquiv (m := 2) (n := 1)).symm k =
      ![Sum.inl 0, Sum.inl 1, Sum.inr 0] k := by fin_cases k <;> decide
    rw [gDet_def, hev, gDetSeq_eval_family, ← det_submatrix_equiv_self finSumFinEquiv.symm]
    have hM : (of fun r c : Fin 2 ⊕ Fin 1 ↦ eval (Sum.elim x 0)
        (pderiv c (polyAug P1 (fun _ : Fin 0 ↦ 0) r))).submatrix finSumFinEquiv.symm
          finSumFinEquiv.symm = !![(-1 : ℝ), -1, 0; 0, 0, -1; -6, 0, 0] := by
      ext i j; rw [submatrix_apply, of_apply, he1 i, he1 j]; dsimp only [x]
      fin_cases i <;> fin_cases j <;>
        (dsimp; (first | rw [hp0] | rw [polyAug_apply_inl]; dsimp only [P1]); simp); norm_num
    rw [hM, det_fin_three]; norm_num
  have hG2 : gDetSeq (rdParamSelField 1 0 αp ![2, 3]) ![1] x 0 ≠ 0 := by
    let P2 : Fin 2 → MvPolynomial (Fin 2 ⊕ Fin 2) ℝ := ![-(X (Sum.inl 0) - 1 + X (Sum.inl 1) +
      X (Sum.inl 1) ^ 3), -(C 2 + X (Sum.inr 1) + (-C 3 + X (Sum.inr 0)) * X (Sum.inl 0) +
      X (Sum.inl 0) ^ 3)]
    have hev : rdParamSelField 1 0 αp ![2, 3] = fun q i ↦ eval (Sum.elim q.1 q.2) (P2 i) := by
      ext q i; fin_cases i <;> (dsimp only [P2, αp]; simp [Fin.sum_univ_two]); ring
    have hq0 : polyParamBDetSeq P2 Fin.elim0 =
        (1 + C 3 * X (Sum.inl 1) ^ 2) * (C 3 - X (Sum.inr 0) - C 3 * X (Sum.inl 0) ^ 2) := by
      rw [polyParamBDetSeq_zero, det_fin_two]; dsimp only [P2]; simp; simp only [map_ofNat]; ring
    have hp0 : polyAug P2 ![1] (Sum.inr 0) = polyParamBDetSeq P2 Fin.elim0 := by
      rw [polyAug_apply_inr]; congr 1; dsimp; exact Subsingleton.elim _ _
    have hp1 : polyAug P2 ![1] (Sum.inr 1) = -(C 6 * X (Sum.inl 1) * (C 3 - X (Sum.inr 0) -
        C 3 * X (Sum.inl 0) ^ 2) + C 6 * X (Sum.inl 0) * (1 + C 3 * X (Sum.inl 1) ^ 2) ^ 2) := by
      rw [polyAug_apply_inr, show (fun t : Fin (1 : Fin 2).val ↦ (![1] : Fin 1 → Fin 2) ⟨t.val, _⟩)
        = ![1] from funext fun t ↦ by fin_cases t; rfl, polyParamBDetSeq_succ,
        show Fin.init (![1] : Fin 1 → Fin 2) = Fin.elim0 from Subsingleton.elim _ _, hq0,
        det_fin_two]; dsimp only [P2]; simp [Fin.last]; simp only [map_ofNat]; ring
    have he2 (k : Fin 4) : (finSumFinEquiv (m := 2) (n := 2)).symm k =
      ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1] k := by fin_cases k <;> decide
    rw [hev, gDetSeq_eval_family, ← det_submatrix_equiv_self finSumFinEquiv.symm]
    have hM : (of fun r c : Fin 2 ⊕ Fin 2 ↦ eval (Sum.elim x 0)
        (pderiv c (polyAug P2 ![1] r))).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
          !![(-1 : ℝ), -1, 0, 0; 0, 0, -1, -1; -6, 0, -1, 0; -6, 0, 0, 0] := by
      ext i j; rw [submatrix_apply, of_apply, he2 i, he2 j]; dsimp only [x]
      fin_cases i <;> fin_cases j <;>
        (dsimp; (first | rw [hp0, hq0] | rw [hp1] | rw [polyAug_apply_inl]; dsimp only [P2]);
          simp); norm_num
    rw [hM, det_succ_row_zero]; norm_num [det_fin_three, Fin.sum_univ_succ, Fin.succAbove]
  exact ⟨hf, hB1, hB2, hB3, hnsub, hG1, hG2⟩
/-- When `k₂ = 0`, `\mathcal{B}_4` vanishes identically and hence `\mathcal{G}_4 = 0`. -/
theorem gDet_rdParamField_zero_k2 (k₁ : ℝ) (x : Fin 2 → ℝ) (αp : Fin 4 → ℝ) :
    gDet (rdParamField k₁ 0) x αp = 0 := by
  rw [gDet_def, gDetSeq_rd_eval_reduce, neg_eq_zero]; refine det_eq_zero_of_row_eq_zero 3 fun c ↦ ?_
  dsimp only [rdGMat, of_apply]
  rw [polyParamBDetSeq_rd_three, rdB3Poly_zero_zero, rdBStep_zero_eq]; simp [rdGrad4_apply]
/-- At the zero-diffusion origin (`k₁ = k₂ = 0`, `x = 0`, `αp = 0`), all `\mathcal{G}_{4, ijk}`
vanish. -/
theorem gDetSeq_rdParamField_zero_diffusion (K : Fin 3 → Fin 2) :
    gDetSeq (rdParamField 0 0) K 0 0 = 0 := by
  rw [gDetSeq_rd_eval_reduce, neg_eq_zero]; refine det_eq_zero_of_row_eq_zero 0 fun c ↦ ?_
  dsimp only [rdGMat, of_apply]; rw [polyParamBDetSeq_rd_zero]
  fin_cases c <;> simp [rdGrad4_apply, rdB1Poly_def]

/-- When `k₁ = 0` and `k₂ ≠ 0`, all `\mathcal{G}_{4, ijk}` vanish at any point where
`\mathcal{B}_1 = \mathcal{B}_2 = \mathcal{B}_3 = 0`. -/
theorem gDetSeq_rdParamField_zero_k1_of_bDet {k₂ : ℝ} (hk₂ : k₂ ≠ 0) {x : Fin 2 → ℝ}
    {αp : Fin 4 → ℝ} (hB1 : bDet (rdField 0 k₂ (αp 0) (αp 1) (αp 2) (αp 3)) 1 x = 0)
    (hB2 : bDet (rdField 0 k₂ (αp 0) (αp 1) (αp 2) (αp 3)) 2 x = 0)
    (hB3 : bDet (rdField 0 k₂ (αp 0) (αp 1) (αp 2) (αp 3)) 3 x = 0)
    (K : Fin 3 → Fin 2) : gDetSeq (rdParamField 0 k₂) K x αp = 0 := by
  rw [bDet_rdField_one] at hB1
  rw [bDet_rdField_two] at hB2
  rw [bDet_rdField_three] at hB3
  set a := αp 0 + 3 * x 1 ^ 2
  set c := αp 2 + 3 * x 0 ^ 2
  have hac : a * c = 0 := by linarith
  have ha0 : a = 0 ∧ c = 0 := by
    by_cases hc : c = 0
    · refine ⟨?_, hc⟩
      have h3 : -(k₂ ^ 2 * a) = 0 := by simpa [hc] using hB3
      exact (mul_eq_zero.mp (neg_eq_zero.mp h3)).resolve_left (pow_ne_zero 2 hk₂)
    · have ha : a = 0 := (mul_eq_zero.mp hac).resolve_right hc
      have hx1 : x 1 = 0 := by
        have h2 : -(x 1 * c ^ 2) = 0 := by simpa [ha] using hB2
        exact (mul_eq_zero.mp (neg_eq_zero.mp h2)).resolve_right (pow_ne_zero 2 hc)
      have hc0 : c = 0 := by
        have h3 : -(c ^ 3) = 0 := by simpa [ha, hx1] using hB3
        exact (pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp (neg_eq_zero.mp h3)
      exact False.elim (hc hc0)
  rw [gDetSeq_rd_eval_reduce, neg_eq_zero]
  refine det_eq_zero_of_row_eq_zero 0 fun col ↦ ?_
  dsimp only [rdGMat, of_apply]
  rw [polyParamBDetSeq_rd_zero]
  have ha0' : αp 0 + 3 * x 1 ^ 2 = 0 := ha0.1
  have hc0' : αp 2 + 3 * x 0 ^ 2 = 0 := ha0.2
  have h2 : rdGrad4 (Sum.elim x αp) (rdB1Poly 0 k₂) ⟨2, by omega⟩ = -(3 * x 0 ^ 2) + -αp 2 := by
    simp [rdGrad4_apply, rdB1Poly_def]
  have h3 : rdGrad4 (Sum.elim x αp) (rdB1Poly 0 k₂) ⟨3, by omega⟩ = -(3 * x 1 ^ 2) + -αp 0 := by
    simp [rdGrad4_apply, rdB1Poly_def]
  fin_cases col
  · simp [rdGrad4_apply, rdB1Poly_def, ha0']
  · simp [rdGrad4_apply, rdB1Poly_def, hc0']
  · dsimp only; rw [h2]; linarith [hc0']
  · dsimp only; rw [h3]; linarith [ha0']

/-- When `k₁ = 0` and `k₂ ≠ 0`, `gDetSeq (rdParamField 0 k₂) K x αp = 0` at every codimension-4
underlying catastrophe `(x, αp)`. -/
theorem gDetSeq_rdParamField_zero_k1_of_catastrophe {k₂ : ℝ} (hk₂ : k₂ ≠ 0) {x : Fin 2 → ℝ}
    {αp : Fin 4 → ℝ} (hcat : IsUnderlyingCatastropheAt (rdParamField 0 k₂) x αp)
    (K : Fin 3 → Fin 2) : gDetSeq (rdParamField 0 k₂) K x αp = 0 := by
  rw [isUnderlyingCatastropheAt_iff, paramSlice_rdParamField] at hcat
  exact gDetSeq_rdParamField_zero_k1_of_bDet hk₂
    (hcat.2 1 (by omega) (by omega))
    (hcat.2 2 (by omega) (by omega))
    (hcat.2 3 (by omega) (by omega)) K

end Degeneracies
end Papers.arxiv_2310_14818
