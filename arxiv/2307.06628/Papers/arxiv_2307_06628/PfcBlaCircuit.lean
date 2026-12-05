/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva Kaslik, Emanuel-Attila Kokovics, Anca
   Radulescu, "Stability of coupled Wilson-Cowan systems with distributed delays",
   arXiv:2307.06628, https://arxiv.org/abs/2307.06628. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06628.KernelComparison

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Prefrontal–Amygdala Models A & B Application (Section 4.2)

Formalization of Section 4.2 ("Modeling oscillations in a prefrontal-limbic emotion regulatory
circuit") of Kaslik–Kökövics–Rădulescu (`arXiv:2307.06628`, `main2.tex` lines 654–717, Table 3)
under standard Lean axioms:

1. **Wilson–Cowan activation function (`main2.tex` line 668)**:
   `pfcBlaSigmoid`, `pfcBlaSigmoid_zero`, `pfcBlaSigmoid_mem_Ioo`, `pfcBlaSigmoid_strictMono`,
   `pfcBlaSigmoidDeriv`, `hasDerivAt_pfcBlaSigmoid`, `pfcBlaSigmoidDeriv_pos_le`,
   `pfcBlaSigmoidDeriv_at_theta`, `pfcBlaSigmoid_lipschitz`.
2. **Model A (Scheme C) and Model B (Scheme A) coupling matrices, characteristic determinants,
   Table 3 parameters, and global equilibrium existence**:
   `pfcBlaModelAMatrix`, `pfcBlaModelBMatrix`, `wcCharDet_pfcBlaModelA`,
   `wcCharDet_pfcBlaModelB`, `exists_pfcBlaModelA_eq`, `exists_pfcBlaModelB_eq`.
3. **Parabola positioning and kernel-contrast separation between Model A and Model B**:
   `pfcBlaModelA_below_parabola`, `pfcBlaModelA_beta_sign_iff`,
   `pfcBlaModelB_discriminant_id`, `pfcBlaModelB_above_parabola_criterion`, and
   `pfcBla_witnesses`.

## Source correspondence

- `main2.tex` lines 654–717.

## Formalization Notes

- Table 3 (`main2.tex` line 692) prints `w_{I_2E_1}, w_{E_2I_1}` and lines 703/711 print
  `w_{E_2I_1}, w_{E_1I_2}` where Scheme C uses `w_{I_1E_2}, w_{I_2E_1}` (see
  `erratum_minor_wang_table3_caption`).
- Line 703 states qualitatively that Model B parameter trajectories lie above the parabola
  `β = α² / 4`; `pfcBlaModelB_discriminant_id` makes this exact, showing symmetric or strong
  positive cross-coupling lies above `β = α² / 4` whereas `w_{E_1E_2} = 0` (`c = 0`) with
  `φ₁ φ₂ ≠ φ₃ φ₄` lies strictly below it.
-/

public section

namespace Papers.arxiv_2307_06628

open Complex Filter Matrix MeasureTheory Set Topology

/-! ### 1. Wilson–Cowan Sigmoidal Activation Function (`main2.tex` line 668) -/

/-- Shifted Wilson–Cowan sigmoidal activation function
`F(u) = (1 + exp (-b * (u - θ)))⁻¹ - (1 + exp (b * θ))⁻¹` (`main2.tex` line 668). -/
@[expose] noncomputable def pfcBlaSigmoid (b θ u : ℝ) : ℝ :=
  (1 + Real.exp (-b * (u - θ)))⁻¹ - (1 + Real.exp (b * θ))⁻¹

/-- Definitional unfolding of `pfcBlaSigmoid`. -/
lemma pfcBlaSigmoid_def (b θ u : ℝ) :
    pfcBlaSigmoid b θ u = (1 + Real.exp (-b * (u - θ)))⁻¹ - (1 + Real.exp (b * θ))⁻¹ := rfl

/-- Pointwise evaluation of `pfcBlaSigmoid`. -/
lemma pfcBlaSigmoid_apply (b θ u : ℝ) :
    pfcBlaSigmoid b θ u = (1 + Real.exp (-b * (u - θ)))⁻¹ - (1 + Real.exp (b * θ))⁻¹ := rfl

/-- Origin normalization `pfcBlaSigmoid b θ 0 = 0`. -/
@[simp] lemma pfcBlaSigmoid_zero (b θ : ℝ) : pfcBlaSigmoid b θ 0 = 0 := by
  simp [pfcBlaSigmoid_apply]

/-- Strict range containment `pfcBlaSigmoid b θ u ∈ (-1, 1)`. -/
theorem pfcBlaSigmoid_mem_Ioo (b θ u : ℝ) : pfcBlaSigmoid b θ u ∈ Ioo (-1 : ℝ) 1 := by
  have h1_pos : 0 < (1 + Real.exp (-b * (u - θ)))⁻¹ :=
    inv_pos.mpr (by linarith [Real.exp_pos (-b * (u - θ))])
  have h1_lt : (1 + Real.exp (-b * (u - θ)))⁻¹ < 1 :=
    (inv_lt_one_iff₀.mpr (Or.inr (by linarith [Real.exp_pos (-b * (u - θ))])) )
  have h2_pos : 0 < (1 + Real.exp (b * θ))⁻¹ :=
    inv_pos.mpr (by linarith [Real.exp_pos (b * θ)])
  have h2_lt : (1 + Real.exp (b * θ))⁻¹ < 1 :=
    (inv_lt_one_iff₀.mpr (Or.inr (by linarith [Real.exp_pos (b * θ)])) )
  rw [pfcBlaSigmoid_apply]
  exact ⟨by linarith, by linarith⟩

/-- Strict monotonicity of `pfcBlaSigmoid b θ` for `0 < b`. -/
theorem pfcBlaSigmoid_strictMono {b : ℝ} (hb : 0 < b) (θ : ℝ) :
    StrictMono (pfcBlaSigmoid b θ) := by
  intro u v huv
  have hden_v : 0 < 1 + Real.exp (-b * (v - θ)) := by linarith [Real.exp_pos (-b * (v - θ))]
  have hexp : Real.exp (-b * (v - θ)) < Real.exp (-b * (u - θ)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  rw [pfcBlaSigmoid_apply, pfcBlaSigmoid_apply]
  exact sub_lt_sub_right (inv_strictAnti₀ hden_v (by linarith)) _

/-- Explicit derivative `b * exp (-b * (u - θ)) / (1 + exp (-b * (u - θ)))²` of
`pfcBlaSigmoid b θ`. -/
@[expose] noncomputable def pfcBlaSigmoidDeriv (b θ u : ℝ) : ℝ :=
  b * Real.exp (-b * (u - θ)) / (1 + Real.exp (-b * (u - θ))) ^ 2

/-- Definitional unfolding of `pfcBlaSigmoidDeriv`. -/
lemma pfcBlaSigmoidDeriv_def (b θ u : ℝ) :
    pfcBlaSigmoidDeriv b θ u =
      b * Real.exp (-b * (u - θ)) / (1 + Real.exp (-b * (u - θ))) ^ 2 := rfl

/-- Pointwise evaluation of `pfcBlaSigmoidDeriv`. -/
lemma pfcBlaSigmoidDeriv_apply (b θ u : ℝ) :
    pfcBlaSigmoidDeriv b θ u =
      b * Real.exp (-b * (u - θ)) / (1 + Real.exp (-b * (u - θ))) ^ 2 := rfl

/-- Value `pfcBlaSigmoidDeriv b θ θ = b / 4` at the inflection threshold `u = θ`. -/
@[simp] lemma pfcBlaSigmoidDeriv_at_theta (b θ : ℝ) : pfcBlaSigmoidDeriv b θ θ = b / 4 := by
  rw [pfcBlaSigmoidDeriv_apply, sub_self, mul_zero, Real.exp_zero]; norm_num

/-- Differentiability of `pfcBlaSigmoid b θ` with `HasDerivAt`. -/
theorem hasDerivAt_pfcBlaSigmoid (b θ u : ℝ) :
    HasDerivAt (pfcBlaSigmoid b θ) (pfcBlaSigmoidDeriv b θ u) u := by
  have hden_pos : 0 < 1 + Real.exp (-b * (u - θ)) := by linarith [Real.exp_pos (-b * (u - θ))]
  have hlin : HasDerivAt (fun t : ℝ ↦ -b * (t - θ)) (-b) u := by
    simpa [id_eq] using (((hasDerivAt_id u).sub_const θ).const_mul (-b))
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-b * (t - θ)))
      (Real.exp (-b * (u - θ)) * (-b)) u := (hlin.exp).const_add 1
  refine ((hden.inv hden_pos.ne').sub_const ((1 + Real.exp (b * θ))⁻¹)).congr_deriv ?_
  rw [pfcBlaSigmoidDeriv_apply]; ring

/-- Continuity of `pfcBlaSigmoid b θ`. -/
theorem pfcBlaSigmoid_continuous (b θ : ℝ) : Continuous (pfcBlaSigmoid b θ) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_pfcBlaSigmoid b θ u).continuousAt

/-- Derivative bounds `0 < pfcBlaSigmoidDeriv b θ u ≤ b / 4` for `0 < b`. -/
theorem pfcBlaSigmoidDeriv_pos_le {b : ℝ} (hb : 0 < b) (θ u : ℝ) :
    0 < pfcBlaSigmoidDeriv b θ u ∧ pfcBlaSigmoidDeriv b θ u ≤ b / 4 := by
  set e : ℝ := Real.exp (-b * (u - θ))
  have he : 0 < e := Real.exp_pos _
  have hden : 0 < (1 + e) ^ 2 := by positivity
  refine ⟨div_pos (mul_pos hb he) hden, ?_⟩
  rw [pfcBlaSigmoidDeriv_apply, div_le_div_iff₀ hden (by norm_num)]
  nlinarith [sq_nonneg (1 - e)]

/-- `(b / 4)`-Lipschitz bound `|pfcBlaSigmoid b θ u - pfcBlaSigmoid b θ v| ≤ (b / 4) * |u - v|`
for `0 < b`. -/
theorem pfcBlaSigmoid_lipschitz {b : ℝ} (hb : 0 < b) (θ u v : ℝ) :
    |pfcBlaSigmoid b θ u - pfcBlaSigmoid b θ v| ≤ (b / 4) * |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm u v, abs_sub_comm (pfcBlaSigmoid b θ u)]
    exact this v u (le_of_not_ge huv)
  have hbound : ∀ x ∈ Ico u v, ‖pfcBlaSigmoidDeriv b θ x‖ ≤ b / 4 := fun x _ ↦ by
    obtain ⟨h0, h1⟩ := pfcBlaSigmoidDeriv_pos_le hb θ x
    rwa [Real.norm_of_nonneg h0.le]
  have hle := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x _ ↦ (hasDerivAt_pfcBlaSigmoid b θ x).hasDerivWithinAt) hbound v (right_mem_Icc.mpr huv)
  rw [Real.norm_eq_abs, abs_sub_comm (pfcBlaSigmoid b θ v)] at hle
  rw [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
  exact hle

/-! ### 2. Model A & Model B Coupling Matrices, Parameters, and Equilibria -/

/-- Coupling matrix for PFC–BLA Model A (Scheme C, `main2.tex` Section 4.2, Table 3). -/
@[expose] def pfcBlaModelAMatrix (wI1E2 wI2E1 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  schemeCMatrix (-16) 2 (-16) 2 wI1E2 wI2E1

/-- Coupling matrix for PFC–BLA Model B (Scheme A, `main2.tex` Section 4.2, Table 3). -/
@[expose] def pfcBlaModelBMatrix (wE1E2 wE2E1 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  schemeAMatrix (-16) 2 (-16) 2 wE1E2 wE2E1

/-- Characteristic coefficient `α_A` for PFC–BLA Model A. -/
@[expose] def pfcBlaModelAAlpha (φ1 φ2 φ3 φ4 : ℝ) : ℝ := -32 * (φ1 * φ2 + φ3 * φ4)

/-- Characteristic coefficient `β_A` for PFC–BLA Model A. -/
@[expose] def pfcBlaModelABeta (φ1 φ2 φ3 φ4 wI1E2 wI2E1 : ℝ) : ℝ :=
  256 * φ1 * φ2 * φ3 * φ4 * (4 - wI1E2 * wI2E1)

/-- Characteristic coefficient `α_B` for PFC–BLA Model B. -/
@[expose] def pfcBlaModelBAlpha (φ1 φ2 φ3 φ4 wE1E2 wE2E1 : ℝ) : ℝ :=
  -32 * (φ1 * φ2 + φ3 * φ4) + φ1 * φ3 * wE1E2 * wE2E1

/-- Characteristic coefficient `β_B` for PFC–BLA Model B. -/
@[expose] def pfcBlaModelBBeta (φ1 φ2 φ3 φ4 : ℝ) : ℝ := 1024 * φ1 * φ2 * φ3 * φ4

/-- Characteristic determinant reduction for PFC–BLA Model A. -/
theorem wcCharDet_pfcBlaModelA (τbar : ℝ) (φ : Fin 4 → ℝ) (wI1E2 wI2E1 : ℝ) (H z : ℂ) :
    wcCharDet τbar (pfcBlaModelAMatrix wI1E2 wI2E1) φ H z =
      wcReducedCharExpr τbar
        (pfcBlaModelAAlpha (φ 0) (φ 1) (φ 2) (φ 3))
        (pfcBlaModelABeta (φ 0) (φ 1) (φ 2) (φ 3) wI1E2 wI2E1) H z := by
  rw [pfcBlaModelAMatrix, wcCharDet_schemeC]
  congr 2 <;> simp [schemeCAlpha_def, schemeCBeta_def, pfcBlaModelAAlpha, pfcBlaModelABeta] <;> ring

/-- Characteristic determinant reduction for PFC–BLA Model B. -/
theorem wcCharDet_pfcBlaModelB (τbar : ℝ) (φ : Fin 4 → ℝ) (wE1E2 wE2E1 : ℝ) (H z : ℂ) :
    wcCharDet τbar (pfcBlaModelBMatrix wE1E2 wE2E1) φ H z =
      wcReducedCharExpr τbar
        (pfcBlaModelBAlpha (φ 0) (φ 1) (φ 2) (φ 3) wE1E2 wE2E1)
        (pfcBlaModelBBeta (φ 0) (φ 1) (φ 2) (φ 3)) H z := by
  rw [pfcBlaModelBMatrix, wcCharDet_schemeA]
  congr 2 <;> simp [schemeAAlpha_def, schemeABeta_def, pfcBlaModelBAlpha, pfcBlaModelBBeta] <;> ring

/-- Baseline excitatory gain `b_e = 1.2` (`main2.tex` line 669). -/
@[expose] noncomputable def pfcBlaBe : ℝ := 6 / 5

/-- Baseline excitatory threshold `θ_e = 4` (`main2.tex` line 669). -/
@[expose] def pfcBlaThetaE : ℝ := 4

/-- Baseline inhibitory gain `b_i = 1` (`main2.tex` line 669). -/
@[expose] def pfcBlaBi : ℝ := 1

/-- Baseline inhibitory threshold `θ_i = 2` (`main2.tex` line 669). -/
@[expose] def pfcBlaThetaI : ℝ := 2

/-- Baseline four-unit sigmoidal activation vector `(E₁, I₁, E₂, I₂)`. -/
@[expose] noncomputable def pfcBlaSigmoidVec : Fin 4 → ℝ → ℝ :=
  ![pfcBlaSigmoid pfcBlaBe pfcBlaThetaE, pfcBlaSigmoid pfcBlaBi pfcBlaThetaI,
    pfcBlaSigmoid pfcBlaBe pfcBlaThetaE, pfcBlaSigmoid pfcBlaBi pfcBlaThetaI]

/-- Baseline external input vector `IN₁ = IN₂ = 6` to excitatory populations (`main2.tex` Table 3).
-/
@[expose] def pfcBlaBaselineP : Fin 4 → ℝ := ![6, 0, 6, 0]

private lemma modelA_mulVec_eq (wI1E2 wI2E1 : ℝ) (x : Fin 4 → ℝ) :
    (pfcBlaModelAMatrix wI1E2 wI2E1 *ᵥ x) 0 = -16 * x 1 ∧
    (pfcBlaModelAMatrix wI1E2 wI2E1 *ᵥ x) 1 = 2 * x 0 + wI1E2 * x 2 ∧
    (pfcBlaModelAMatrix wI1E2 wI2E1 *ᵥ x) 2 = -16 * x 3 ∧
    (pfcBlaModelAMatrix wI1E2 wI2E1 *ᵥ x) 3 = wI2E1 * x 0 + 2 * x 2 := by
  simp only [pfcBlaModelAMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (0 : ℝ) * x 0 + (-16) * x 1 + 0 * x 2 + 0 * x 3 = -16 * x 1; ring
  · change (2 : ℝ) * x 0 + 0 * x 1 + wI1E2 * x 2 + 0 * x 3 = 2 * x 0 + wI1E2 * x 2; ring
  · change (0 : ℝ) * x 0 + 0 * x 1 + 0 * x 2 + (-16) * x 3 = -16 * x 3; ring
  · change wI2E1 * x 0 + 0 * x 1 + 2 * x 2 + 0 * x 3 = wI2E1 * x 0 + 2 * x 2; ring

private lemma modelB_mulVec_eq (wE1E2 wE2E1 : ℝ) (x : Fin 4 → ℝ) :
    (pfcBlaModelBMatrix wE1E2 wE2E1 *ᵥ x) 0 = -16 * x 1 + wE1E2 * x 2 ∧
    (pfcBlaModelBMatrix wE1E2 wE2E1 *ᵥ x) 1 = 2 * x 0 ∧
    (pfcBlaModelBMatrix wE1E2 wE2E1 *ᵥ x) 2 = wE2E1 * x 0 + (-16) * x 3 ∧
    (pfcBlaModelBMatrix wE1E2 wE2E1 *ᵥ x) 3 = 2 * x 2 := by
  simp only [pfcBlaModelBMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (0 : ℝ) * x 0 + (-16) * x 1 + wE1E2 * x 2 + 0 * x 3 = -16 * x 1 + wE1E2 * x 2; ring
  · change (2 : ℝ) * x 0 + 0 * x 1 + 0 * x 2 + 0 * x 3 = 2 * x 0; ring
  · change wE2E1 * x 0 + 0 * x 1 + 0 * x 2 + (-16) * x 3 = wE2E1 * x 0 + (-16) * x 3; ring
  · change (0 : ℝ) * x 0 + 0 * x 1 + 2 * x 2 + 0 * x 3 = 2 * x 2; ring

/-- **Global equilibrium existence for PFC–BLA Model A**: for all positive gains `b j > 0`, all
thresholds `θ j`, all cross-coupling weights `wI1E2, wI2E1 : ℝ`, and all external inputs `P`,
Model A admits an equilibrium in `(-1, 1)⁴`. -/
theorem exists_pfcBlaModelA_eq {b θ P : Fin 4 → ℝ} (hb : ∀ j : Fin 4, 0 < b j)
    (wI1E2 wI2E1 : ℝ) :
    ∃ xStar : Fin 4 → ℝ,
      IsWcEquilibrium (fun j ↦ pfcBlaSigmoid (b j) (θ j))
        (pfcBlaModelAMatrix wI1E2 wI2E1) P xStar := by
  let F : Fin 4 → ℝ → ℝ := fun j ↦ pfcBlaSigmoid (b j) (θ j)
  have hF_rng : ∀ j u, F j u ∈ Ioo (-1 : ℝ) 1 := fun j u ↦ pfcBlaSigmoid_mem_Ioo (b j) (θ j) u
  have hF_mono : ∀ j, StrictMono (F j) := fun j ↦ pfcBlaSigmoid_strictMono (hb j) (θ j)
  have hF_cont : ∀ j, Continuous (F j) := fun j ↦ pfcBlaSigmoid_continuous (b j) (θ j)
  have he_ex : ∀ e₂ : ℝ, ∃ e₁ : ℝ, e₁ = F 0 (-16 * F 1 (2 * e₁ + wI1E2 * e₂ + P 1) + P 0) := by
    intro e₂
    let he : ℝ → ℝ := fun e₁ ↦ e₁ - F 0 (-16 * F 1 (2 * e₁ + wI1E2 * e₂ + P 1) + P 0)
    have he_cont : Continuous he := continuous_id.sub ((hF_cont 0).comp
      ((continuous_const.mul ((hF_cont 1).comp (((continuous_const.mul continuous_id).add
        continuous_const).add continuous_const))).add continuous_const))
    have he_lo : he (-1) ≤ 0 := by
      dsimp only [he]; linarith [(hF_rng 0 (-16 * F 1 (2 * (-1) + wI1E2 * e₂ + P 1) + P 0)).1]
    have he_hi : 0 ≤ he 1 := by
      dsimp only [he]; linarith [(hF_rng 0 (-16 * F 1 (2 * 1 + wI1E2 * e₂ + P 1) + P 0)).2]
    obtain ⟨e₁, _, he₁⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      he_cont.continuousOn ⟨he_lo, he_hi⟩
    exact ⟨e₁, sub_eq_zero.mp he₁⟩
  choose e1Star he1Star_eq using he_ex
  have he1_lip : ∀ e₂ e₂', |e1Star e₂ - e1Star e₂'| ≤ (|wI1E2| / 2) * |e₂ - e₂'| := by
    have hstep : ∀ e₂ e₂', e1Star e₂ ≤ e1Star e₂' →
        |e1Star e₂ - e1Star e₂'| ≤ (|wI1E2| / 2) * |e₂ - e₂'| := fun e₂ e₂' hle ↦ by
      rw [abs_sub_comm (e1Star e₂), abs_of_nonneg (sub_nonneg.mpr hle)]
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq, sub_self]; positivity
      · have hF0 : F 0 (-16 * F 1 (2 * e1Star e₂ + wI1E2 * e₂ + P 1) + P 0) <
            F 0 (-16 * F 1 (2 * e1Star e₂' + wI1E2 * e₂' + P 1) + P 0) := by
          rw [← he1Star_eq e₂, ← he1Star_eq e₂']; exact hlt
        have harg0 := (hF_mono 0).lt_iff_lt.mp hF0
        have hF1 : F 1 (2 * e1Star e₂' + wI1E2 * e₂' + P 1) <
            F 1 (2 * e1Star e₂ + wI1E2 * e₂ + P 1) := by linarith
        have harg1 := (hF_mono 1).lt_iff_lt.mp hF1
        have hbound : wI1E2 * (e₂ - e₂') ≤ |wI1E2| * |e₂ - e₂'| := by
          rw [← abs_mul]; exact le_abs_self _
        linarith
    intro e₂ e₂'
    rcases le_total (e1Star e₂) (e1Star e₂') with h | h
    · exact hstep e₂ e₂' h
    · rw [abs_sub_comm (e1Star e₂), abs_sub_comm e₂ e₂']; exact hstep e₂' e₂ h
  have he1_cont : Continuous e1Star := Metric.continuous_iff.mpr fun e₂ ε hε ↦ by
    refine ⟨ε / (|wI1E2| / 2 + 1), div_pos hε (by positivity), fun t ht ↦ ?_⟩
    rw [Real.dist_eq] at ht ⊢
    calc |e1Star t - e1Star e₂| ≤ (|wI1E2| / 2) * |t - e₂| := he1_lip t e₂
      _ < (|wI1E2| / 2 + 1) * (ε / (|wI1E2| / 2 + 1)) := by
          rcases eq_or_lt_of_le (abs_nonneg (t - e₂)) with h0 | hpos
          · rw [← h0, mul_zero]; positivity
          · exact mul_lt_mul' (by linarith) ht (abs_nonneg _) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  let hg : ℝ → ℝ := fun e₂ ↦ e₂ - F 2 (-16 * F 3 (wI2E1 * e1Star e₂ + 2 * e₂ + P 3) + P 2)
  have hg_cont : Continuous hg := continuous_id.sub ((hF_cont 2).comp
    ((continuous_const.mul ((hF_cont 3).comp (((continuous_const.mul he1_cont).add
      (continuous_const.mul continuous_id)).add continuous_const))).add continuous_const))
  have hg_lo : hg (-1) ≤ 0 := by
    dsimp only [hg]
    linarith [(hF_rng 2 (-16 * F 3 (wI2E1 * e1Star (-1) + 2 * (-1) + P 3) + P 2)).1]
  have hg_hi : 0 ≤ hg 1 := by
    dsimp only [hg]
    linarith [(hF_rng 2 (-16 * F 3 (wI2E1 * e1Star 1 + 2 * 1 + P 3) + P 2)).2]
  obtain ⟨e₂, _, he₂⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    hg_cont.continuousOn ⟨hg_lo, hg_hi⟩
  have he₂_eq : e₂ = F 2 (-16 * F 3 (wI2E1 * e1Star e₂ + 2 * e₂ + P 3) + P 2) :=
    sub_eq_zero.mp he₂
  let xStar : Fin 4 → ℝ := ![e1Star e₂, F 1 (2 * e1Star e₂ + wI1E2 * e₂ + P 1),
    e₂, F 3 (wI2E1 * e1Star e₂ + 2 * e₂ + P 3)]
  refine ⟨xStar, ?_⟩
  rw [isWcEquilibrium_iff]; intro j
  obtain ⟨hm0, hm1, hm2, hm3⟩ := modelA_mulVec_eq wI1E2 wI2E1 xStar
  fin_cases j <;> dsimp [xStar]
  · rw [hm0]; exact (he1Star_eq e₂).symm
  · rw [hm1]; rfl
  · rw [hm2]; exact he₂_eq.symm
  · rw [hm3]; rfl

/-- **Global equilibrium existence for PFC–BLA Model B**: for all positive gains `b j > 0`, all
thresholds `θ j`, all cross-coupling weights `wE1E2, wE2E1 : ℝ`, and all external inputs `P`,
Model B admits an equilibrium in `(-1, 1)⁴`. -/
theorem exists_pfcBlaModelB_eq {b θ P : Fin 4 → ℝ} (hb : ∀ j : Fin 4, 0 < b j)
    (wE1E2 wE2E1 : ℝ) :
    ∃ xStar : Fin 4 → ℝ,
      IsWcEquilibrium (fun j ↦ pfcBlaSigmoid (b j) (θ j))
        (pfcBlaModelBMatrix wE1E2 wE2E1) P xStar := by
  let F : Fin 4 → ℝ → ℝ := fun j ↦ pfcBlaSigmoid (b j) (θ j)
  have hF_rng : ∀ j u, F j u ∈ Ioo (-1 : ℝ) 1 := fun j u ↦ pfcBlaSigmoid_mem_Ioo (b j) (θ j) u
  have hF_mono : ∀ j, StrictMono (F j) := fun j ↦ pfcBlaSigmoid_strictMono (hb j) (θ j)
  have hF_cont : ∀ j, Continuous (F j) := fun j ↦ pfcBlaSigmoid_continuous (b j) (θ j)
  have hF_lip : ∀ j u v, |F j u - F j v| ≤ (b j / 4) * |u - v| :=
    fun j ↦ pfcBlaSigmoid_lipschitz (hb j) (θ j)
  have he_ex : ∀ e₂ : ℝ, ∃ e₁ : ℝ, e₁ = F 0 (-16 * F 1 (2 * e₁ + P 1) + wE1E2 * e₂ + P 0) := by
    intro e₂
    let he : ℝ → ℝ := fun e₁ ↦ e₁ - F 0 (-16 * F 1 (2 * e₁ + P 1) + wE1E2 * e₂ + P 0)
    have he_cont : Continuous he := continuous_id.sub ((hF_cont 0).comp
      (((continuous_const.mul ((hF_cont 1).comp ((continuous_const.mul continuous_id).add
        continuous_const))).add continuous_const).add continuous_const))
    have he_lo : he (-1) ≤ 0 := by
      dsimp only [he]; linarith [(hF_rng 0 (-16 * F 1 (2 * (-1) + P 1) + wE1E2 * e₂ + P 0)).1]
    have he_hi : 0 ≤ he 1 := by
      dsimp only [he]; linarith [(hF_rng 0 (-16 * F 1 (2 * 1 + P 1) + wE1E2 * e₂ + P 0)).2]
    obtain ⟨e₁, _, he₁⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      he_cont.continuousOn ⟨he_lo, he_hi⟩
    exact ⟨e₁, sub_eq_zero.mp he₁⟩
  choose e1Star he1Star_eq using he_ex
  have hb0 : 0 < b 0 := hb 0
  have he1_lip : ∀ e₂ e₂', |e1Star e₂ - e1Star e₂'| ≤ (b 0 / 4 * |wE1E2|) * |e₂ - e₂'| := by
    have hstep : ∀ e₂ e₂', e1Star e₂ ≤ e1Star e₂' →
        |e1Star e₂ - e1Star e₂'| ≤ (b 0 / 4 * |wE1E2|) * |e₂ - e₂'| := fun e₂ e₂' hle ↦ by
      rw [abs_sub_comm (e1Star e₂), abs_of_nonneg (sub_nonneg.mpr hle)]
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq, sub_self]; positivity
      · let u := -16 * F 1 (2 * e1Star e₂ + P 1) + wE1E2 * e₂ + P 0
        let u' := -16 * F 1 (2 * e1Star e₂' + P 1) + wE1E2 * e₂' + P 0
        have hu_lt : u < u' := (hF_mono 0).lt_iff_lt.mp (by
          change F 0 u < F 0 u'; rw [← he1Star_eq e₂, ← he1Star_eq e₂']; exact hlt)
        have hF1 : F 1 (2 * e1Star e₂ + P 1) < F 1 (2 * e1Star e₂' + P 1) :=
          hF_mono 1 (by linarith)
        have hdu_lt : u' - u < wE1E2 * (e₂' - e₂) := by dsimp only [u, u']; linarith
        have hdu_abs : u' - u ≤ |wE1E2| * |e₂ - e₂'| := by
          have hbnd : wE1E2 * (e₂' - e₂) ≤ |wE1E2| * |e₂ - e₂'| := by
            rw [abs_sub_comm e₂ e₂', ← abs_mul]; exact le_abs_self _
          linarith
        have hdiff : e1Star e₂' - e1Star e₂ ≤ (b 0 / 4) * (u' - u) := by
          have h1 := hF_lip 0 u' u
          rw [← he1Star_eq e₂', ← he1Star_eq e₂, abs_of_nonneg (sub_pos.mpr hlt).le,
            abs_of_nonneg (sub_pos.mpr hu_lt).le] at h1
          exact h1
        have hmul : (b 0 / 4) * (u' - u) ≤ (b 0 / 4) * (|wE1E2| * |e₂ - e₂'|) :=
          mul_le_mul_of_nonneg_left hdu_abs (div_nonneg hb0.le (by norm_num))
        linarith
    intro e₂ e₂'
    rcases le_total (e1Star e₂) (e1Star e₂') with h | h
    · exact hstep e₂ e₂' h
    · rw [abs_sub_comm (e1Star e₂), abs_sub_comm e₂ e₂']; exact hstep e₂' e₂ h
  have he1_cont : Continuous e1Star := Metric.continuous_iff.mpr fun e₂ ε hε ↦ by
    refine ⟨ε / (b 0 / 4 * |wE1E2| + 1), div_pos hε (by positivity), fun t ht ↦ ?_⟩
    rw [Real.dist_eq] at ht ⊢
    calc |e1Star t - e1Star e₂| ≤ (b 0 / 4 * |wE1E2|) * |t - e₂| := he1_lip t e₂
      _ < (b 0 / 4 * |wE1E2| + 1) * (ε / (b 0 / 4 * |wE1E2| + 1)) := by
          rcases eq_or_lt_of_le (abs_nonneg (t - e₂)) with h0 | hpos
          · rw [← h0, mul_zero]; positivity
          · exact mul_lt_mul' (by linarith) ht (abs_nonneg _) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  let hg : ℝ → ℝ := fun e₂ ↦ e₂ - F 2 (-16 * F 3 (2 * e₂ + P 3) + wE2E1 * e1Star e₂ + P 2)
  have hg_cont : Continuous hg := continuous_id.sub ((hF_cont 2).comp
    (((continuous_const.mul ((hF_cont 3).comp ((continuous_const.mul continuous_id).add
      continuous_const))).add (continuous_const.mul he1_cont)).add continuous_const))
  have hg_lo : hg (-1) ≤ 0 := by
    dsimp only [hg]
    linarith [(hF_rng 2 (-16 * F 3 (2 * (-1) + P 3) + wE2E1 * e1Star (-1) + P 2)).1]
  have hg_hi : 0 ≤ hg 1 := by
    dsimp only [hg]
    linarith [(hF_rng 2 (-16 * F 3 (2 * 1 + P 3) + wE2E1 * e1Star 1 + P 2)).2]
  obtain ⟨e₂, _, he₂⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    hg_cont.continuousOn ⟨hg_lo, hg_hi⟩
  have he₂_eq : e₂ = F 2 (-16 * F 3 (2 * e₂ + P 3) + wE2E1 * e1Star e₂ + P 2) :=
    sub_eq_zero.mp he₂
  let xStar : Fin 4 → ℝ := ![e1Star e₂, F 1 (2 * e1Star e₂ + P 1), e₂, F 3 (2 * e₂ + P 3)]
  refine ⟨xStar, ?_⟩
  rw [isWcEquilibrium_iff]; intro j
  obtain ⟨hm0, hm1, hm2, hm3⟩ := modelB_mulVec_eq wE1E2 wE2E1 xStar
  fin_cases j
  · change F 0 ((pfcBlaModelBMatrix wE1E2 wE2E1 *ᵥ xStar) 0 + P 0) = e1Star e₂
    rw [hm0]; exact (he1Star_eq e₂).symm
  · change F 1 ((pfcBlaModelBMatrix wE1E2 wE2E1 *ᵥ xStar) 1 + P 1) = F 1 (2 * e1Star e₂ + P 1)
    rw [hm1]; rfl
  · change F 2 ((pfcBlaModelBMatrix wE1E2 wE2E1 *ᵥ xStar) 2 + P 2) = e₂
    rw [hm2, show wE2E1 * xStar 0 + -16 * xStar 3 + P 2 =
        -16 * F 3 (2 * e₂ + P 3) + wE2E1 * e1Star e₂ + P 2 by dsimp [xStar]; ring]
    exact he₂_eq.symm
  · change F 3 ((pfcBlaModelBMatrix wE1E2 wE2E1 *ᵥ xStar) 3 + P 3) = F 3 (2 * e₂ + P 3)
    rw [hm3]; rfl

/-- Existence of Table 3 baseline equilibria for both Model A and Model B at `pfcBlaSigmoidVec`
and `pfcBlaBaselineP`. -/
theorem pfcBlaBaseline_exists_eq (w1 w2 : ℝ) :
    (∃ xStar : Fin 4 → ℝ, IsWcEquilibrium pfcBlaSigmoidVec (pfcBlaModelAMatrix w1 w2)
      pfcBlaBaselineP xStar) ∧
    (∃ xStar : Fin 4 → ℝ, IsWcEquilibrium pfcBlaSigmoidVec (pfcBlaModelBMatrix w1 w2)
      pfcBlaBaselineP xStar) := by
  let b : Fin 4 → ℝ := ![pfcBlaBe, pfcBlaBi, pfcBlaBe, pfcBlaBi]
  let θ : Fin 4 → ℝ := ![pfcBlaThetaE, pfcBlaThetaI, pfcBlaThetaE, pfcBlaThetaI]
  have hb : ∀ j : Fin 4, 0 < b j := fun j ↦ by
    fin_cases j <;> simp [b, pfcBlaBe, pfcBlaBi]
  have hF_eq : (fun j ↦ pfcBlaSigmoid (b j) (θ j)) = pfcBlaSigmoidVec := by
    ext j u; fin_cases j <;> rfl
  obtain ⟨xA, hxA⟩ := exists_pfcBlaModelA_eq (P := pfcBlaBaselineP) hb w1 w2
  obtain ⟨xB, hxB⟩ := exists_pfcBlaModelB_eq (P := pfcBlaBaselineP) hb w1 w2
  rw [hF_eq] at hxA hxB
  exact ⟨⟨xA, hxA⟩, ⟨xB, hxB⟩⟩

/-! ### 3. Parabola Positioning and Kernel-Contrast Witnesses -/

/-- **Model A stays below or on the parabola `β = α² / 4`** (`main2.tex` Section 4.2, lines
701–704): for nonnegative `φ_j` and nonnegative `wI1E2, wI2E1`, we have `α_A ≤ 0` and
`α_A² - 4 β_A = 1024 ((φ₁ φ₂ - φ₃ φ₄)² + φ₁ φ₂ φ₃ φ₄ wI1E2 wI2E1) ≥ 0`, strictly positive
whenever `φ₁ φ₂ ≠ φ₃ φ₄` or all `φ_j > 0` and `wI1E2, wI2E1 > 0`. -/
theorem pfcBlaModelA_below_parabola {φ1 φ2 φ3 φ4 wI1E2 wI2E1 : ℝ}
    (hφ1 : 0 ≤ φ1) (hφ2 : 0 ≤ φ2) (hφ3 : 0 ≤ φ3) (hφ4 : 0 ≤ φ4)
    (hw1 : 0 ≤ wI1E2) (hw2 : 0 ≤ wI2E1) :
    let α := pfcBlaModelAAlpha φ1 φ2 φ3 φ4
    let β := pfcBlaModelABeta φ1 φ2 φ3 φ4 wI1E2 wI2E1
    α ≤ 0 ∧
      α ^ 2 - 4 * β = 1024 * ((φ1 * φ2 - φ3 * φ4) ^ 2 + φ1 * φ2 * φ3 * φ4 * wI1E2 * wI2E1) ∧
      β ≤ α ^ 2 / 4 ∧
      ((φ1 * φ2 ≠ φ3 * φ4 ∨ (0 < φ1 * φ2 * φ3 * φ4 * wI1E2 * wI2E1)) → β < α ^ 2 / 4) := by
  intro α β
  have hid : α ^ 2 - 4 * β =
      1024 * ((φ1 * φ2 - φ3 * φ4) ^ 2 + φ1 * φ2 * φ3 * φ4 * wI1E2 * wI2E1) := by
    dsimp [α, β, pfcBlaModelAAlpha, pfcBlaModelABeta]; ring
  have hdiff_nn : 0 ≤ α ^ 2 - 4 * β := by rw [hid]; positivity
  refine ⟨by dsimp [α, pfcBlaModelAAlpha]; nlinarith, hid, by linarith, fun h ↦ ?_⟩
  rcases h with hne | hpos
  · have hsq : 0 < (φ1 * φ2 - φ3 * φ4) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hprod_nn : 0 ≤ φ1 * φ2 * φ3 * φ4 * wI1E2 * wI2E1 := by positivity
    have h4 : 0 < α ^ 2 - 4 * β := by rw [hid]; nlinarith
    linarith
  · have h4 : 0 < α ^ 2 - 4 * β := by rw [hid]; nlinarith [sq_nonneg (φ1 * φ2 - φ3 * φ4)]
    linarith

/-- Saddle-node sign criterion for Model A (`main2.tex` line 197): for `φ_j > 0`,
`pfcBlaModelABeta < 0 ↔ 4 < wI1E2 * wI2E1`. -/
theorem pfcBlaModelA_beta_sign_iff {φ1 φ2 φ3 φ4 wI1E2 wI2E1 : ℝ}
    (hφ1 : 0 < φ1) (hφ2 : 0 < φ2) (hφ3 : 0 < φ3) (hφ4 : 0 < φ4) :
    pfcBlaModelABeta φ1 φ2 φ3 φ4 wI1E2 wI2E1 < 0 ↔ 4 < wI1E2 * wI2E1 := by
  have hpos : 0 < 256 * φ1 * φ2 * φ3 * φ4 := by positivity
  rw [pfcBlaModelABeta, mul_neg_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> linarith
  · intro h; exact Or.inl ⟨hpos, by linarith⟩

/-- Exact parabola discriminant identity for PFC–BLA Model B:
`4 β_B - α_B² = c (2 (a₁ + a₂) - c) - (a₁ - a₂)²` where `a₁ = 32 φ₁ φ₂`, `a₂ = 32 φ₃ φ₄`,
and `c = φ₁ φ₃ wE1E2 wE2E1`. -/
theorem pfcBlaModelB_discriminant_id (φ1 φ2 φ3 φ4 wE1E2 wE2E1 : ℝ) :
    let a₁ := 32 * φ1 * φ2
    let a₂ := 32 * φ3 * φ4
    let c := φ1 * φ3 * wE1E2 * wE2E1
    4 * pfcBlaModelBBeta φ1 φ2 φ3 φ4 -
        pfcBlaModelBAlpha φ1 φ2 φ3 φ4 wE1E2 wE2E1 ^ 2 =
      c * (2 * (a₁ + a₂) - c) - (a₁ - a₂) ^ 2 := by
  dsimp [pfcBlaModelBBeta, pfcBlaModelBAlpha]; ring

/-- Exact criterion for PFC–BLA Model B to lie strictly above `β = α² / 4` at any symmetric
equilibrium (`φ₁ φ₂ = φ₃ φ₄`, `φ₁, φ₂ ≥ 0`), together with the boundary fact that `wE1E2 = 0`
(`c = 0`) with `φ₁ φ₂ ≠ φ₃ φ₄` places Model B strictly below the parabola. -/
theorem pfcBlaModelB_above_parabola_criterion {φ1 φ2 φ3 φ4 : ℝ}
    (hφ1 : 0 ≤ φ1) (hφ2 : 0 ≤ φ2) (wE1E2 wE2E1 : ℝ) :
    (φ1 * φ2 = φ3 * φ4 →
      (pfcBlaModelBAlpha φ1 φ2 φ3 φ4 wE1E2 wE2E1 ^ 2 / 4 < pfcBlaModelBBeta φ1 φ2 φ3 φ4 ↔
        0 < φ1 * φ3 * wE1E2 * wE2E1 ∧ φ1 * φ3 * wE1E2 * wE2E1 < 128 * φ1 * φ2)) ∧
    (wE1E2 = 0 → φ1 * φ2 ≠ φ3 * φ4 →
      pfcBlaModelBBeta φ1 φ2 φ3 φ4 < pfcBlaModelBAlpha φ1 φ2 φ3 φ4 wE1E2 wE2E1 ^ 2 / 4) := by
  refine ⟨fun hsym ↦ ?_, fun hw0 hne ↦ ?_⟩
  · have hid := pfcBlaModelB_discriminant_id φ1 φ2 φ3 φ4 wE1E2 wE2E1
    have ha : 32 * φ1 * φ2 = 32 * φ3 * φ4 := by linear_combination 32 * hsym
    have h4 : 4 * pfcBlaModelBBeta φ1 φ2 φ3 φ4 -
        pfcBlaModelBAlpha φ1 φ2 φ3 φ4 wE1E2 wE2E1 ^ 2 =
        (φ1 * φ3 * wE1E2 * wE2E1) * (128 * φ1 * φ2 - φ1 * φ3 * wE1E2 * wE2E1) := by
      dsimp only at hid
      have hmul : φ1 * φ3 * wE1E2 * wE2E1 * (128 * φ1 * φ2) =
          φ1 * φ3 * wE1E2 * wE2E1 * (128 * φ3 * φ4) := by
        linear_combination 128 * φ1 * φ3 * wE1E2 * wE2E1 * hsym
      rw [ha, sub_self] at hid
      rw [hid]
      linear_combination -hmul
    constructor
    · intro hlt
      have hpos : 0 < (φ1 * φ3 * wE1E2 * wE2E1) *
          (128 * φ1 * φ2 - φ1 * φ3 * wE1E2 * wE2E1) := by linarith
      rcases mul_pos_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, by linarith⟩
      · have hnn : 0 ≤ 128 * φ1 * φ2 := mul_nonneg (mul_nonneg (by norm_num) hφ1) hφ2
        linarith
    · rintro ⟨h1, h2⟩; linarith [mul_pos h1 (sub_pos.mpr h2)]
  · subst hw0
    have hid := pfcBlaModelB_discriminant_id φ1 φ2 φ3 φ4 0 wE2E1
    dsimp only at hid; rw [mul_zero, zero_mul, zero_mul, zero_sub] at hid
    have hne' : 32 * φ1 * φ2 - 32 * φ3 * φ4 ≠ 0 := fun h0 ↦ hne (by linarith)
    have hsq : 0 < (32 * φ1 * φ2 - 32 * φ3 * φ4) ^ 2 := sq_pos_of_ne_zero hne'
    linarith

/-- Concrete PFC–BLA Model A and Model B witnesses illustrating separation across the parabola
`β = α² / 4` and the kernel contrast on `\mathcal{S} \setminus \mathcal{R}_Γ`:
1. Model A at `(wI1E2, wI2E1) = (1, 3)` realizes `(α_A, β_A) = (-24 / 5, 36 / 25)` strictly below
   `β = α² / 4` and in `\mathcal{S} \setminus \mathcal{R}_Γ`.
2. Model B at `(wE1E2, wE2E1) = (4, 4)` realizes `(α_B, β_B) = (-84 / 25, 144 / 25)` strictly
   above `β = α² / 4` and in `\mathcal{S} \setminus \mathcal{R}_Γ`.
Both exhibit `diracCritDelayMin < weakGammaCritDelayMin` and persistent Dirac oscillations while
Weak Gamma regains stability for `τ > weakGammaCritDelayMax`. -/
theorem pfcBla_witnesses :
    (∃ (P xStar φ : Fin 4 → ℝ),
      IsWcEquilibrium pfcBlaSigmoidVec (pfcBlaModelAMatrix 1 3) P xStar ∧
      (∀ j : Fin 4, HasDerivAt (pfcBlaSigmoidVec j) (φ j)
        ((pfcBlaModelAMatrix 1 3 *ᵥ xStar) j + P j) ∧ 0 < φ j) ∧
      pfcBlaModelAAlpha (φ 0) (φ 1) (φ 2) (φ 3) = -24 / 5 ∧
      pfcBlaModelABeta (φ 0) (φ 1) (φ 2) (φ 3) 1 3 = 36 / 25 ∧
      (36 / 25 : ℝ) < (-24 / 5 : ℝ) ^ 2 / 4 ∧
      inNoDelayStabilityRegion (-24 / 5) (36 / 25) ∧
      ¬ inWeakGammaRegion (-24 / 5) (36 / 25) ∧
      diracCritDelayMin (-24 / 5) (36 / 25) < weakGammaCritDelayMin (-24 / 5) (36 / 25) ∧
      (∀ τ : ℝ, weakGammaCritDelayMax (-24 / 5) (36 / 25) < τ →
        (∃ z : ℂ, 0 < z.re ∧ wcCharDet 1 (pfcBlaModelAMatrix 1 3) φ
            (laplaceTransform (diracDelayMeasure τ) z) z = 0) ∧
        (∀ z : ℂ, wcCharDet 1 (pfcBlaModelAMatrix 1 3) φ
            (laplaceTransform (weakGammaMeasure τ) z) z = 0 → z.re < 0))) ∧
    (∃ (P xStar φ : Fin 4 → ℝ),
      IsWcEquilibrium pfcBlaSigmoidVec (pfcBlaModelBMatrix 4 4) P xStar ∧
      (∀ j : Fin 4, HasDerivAt (pfcBlaSigmoidVec j) (φ j)
        ((pfcBlaModelBMatrix 4 4 *ᵥ xStar) j + P j) ∧ 0 < φ j) ∧
      pfcBlaModelBAlpha (φ 0) (φ 1) (φ 2) (φ 3) 4 4 = -84 / 25 ∧
      pfcBlaModelBBeta (φ 0) (φ 1) (φ 2) (φ 3) = 144 / 25 ∧
      (-84 / 25 : ℝ) ^ 2 / 4 < (144 / 25 : ℝ) ∧
      inNoDelayStabilityRegion (-84 / 25) (144 / 25) ∧
      ¬ inWeakGammaRegion (-84 / 25) (144 / 25) ∧
      diracCritDelayMin (-84 / 25) (144 / 25) < weakGammaCritDelayMin (-84 / 25) (144 / 25) ∧
      (∀ τ : ℝ, weakGammaCritDelayMax (-84 / 25) (144 / 25) < τ →
        (∃ z : ℂ, 0 < z.re ∧ wcCharDet 1 (pfcBlaModelBMatrix 4 4) φ
            (laplaceTransform (diracDelayMeasure τ) z) z = 0) ∧
        (∀ z : ℂ, wcCharDet 1 (pfcBlaModelBMatrix 4 4) φ
            (laplaceTransform (weakGammaMeasure τ) z) z = 0 → z.re < 0))) := by
  let u : Fin 4 → ℝ := ![pfcBlaThetaE, pfcBlaThetaI, pfcBlaThetaE, pfcBlaThetaI]
  let xStar : Fin 4 → ℝ := fun j ↦ pfcBlaSigmoidVec j (u j)
  let φ : Fin 4 → ℝ := ![3 / 10, 1 / 4, 3 / 10, 1 / 4]
  have hdE : HasDerivAt (pfcBlaSigmoid pfcBlaBe pfcBlaThetaE) (3 / 10) pfcBlaThetaE := by
    have h := hasDerivAt_pfcBlaSigmoid pfcBlaBe pfcBlaThetaE pfcBlaThetaE
    rwa [pfcBlaSigmoidDeriv_at_theta, pfcBlaBe, show (6 / 5 : ℝ) / 4 = 3 / 10 by norm_num] at h
  have hdI : HasDerivAt (pfcBlaSigmoid pfcBlaBi pfcBlaThetaI) (1 / 4) pfcBlaThetaI := by
    have h := hasDerivAt_pfcBlaSigmoid pfcBlaBi pfcBlaThetaI pfcBlaThetaI
    rwa [pfcBlaSigmoidDeriv_at_theta, pfcBlaBi] at h
  have mk_eq_deriv : ∀ C : Matrix (Fin 4) (Fin 4) ℝ,
      IsWcEquilibrium pfcBlaSigmoidVec C (u - C *ᵥ xStar) xStar ∧
      (∀ j : Fin 4, HasDerivAt (pfcBlaSigmoidVec j) (φ j)
        ((C *ᵥ xStar) j + (u - C *ᵥ xStar) j) ∧ 0 < φ j) := fun C ↦ by
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [isWcEquilibrium_iff]; intro j
      have harg : (C *ᵥ xStar) j + (u - C *ᵥ xStar) j = u j := by
        simp only [Pi.sub_apply]; ring
      rw [harg]
    · have harg : (C *ᵥ xStar) j + (u - C *ᵥ xStar) j = u j := by
        simp only [Pi.sub_apply]; ring
      rw [harg]
      fin_cases j
      · exact ⟨hdE, by simp [φ]⟩
      · exact ⟨hdI, by simp [φ]⟩
      · exact ⟨hdE, by simp [φ]⟩
      · exact ⟨hdI, by simp [φ]⟩
  have hSA : inNoDelayStabilityRegion (-24 / 5 : ℝ) (36 / 25) := by
    rw [inNoDelayStabilityRegion_iff]; norm_num
  have hnotA : ¬ inWeakGammaRegion (-24 / 5 : ℝ) (36 / 25) := by
    rw [inWeakGammaRegion_iff, ite_eq_left_iff.mpr fun h ↦ absurd h (by norm_num)]
    norm_num
  have hcmpA := thm_dirac_vs_weakGamma_contrast one_pos hSA hnotA
  have hSB : inNoDelayStabilityRegion (-84 / 25 : ℝ) (144 / 25) := by
    rw [inNoDelayStabilityRegion_iff]; norm_num
  have hnotB : ¬ inWeakGammaRegion (-84 / 25 : ℝ) (144 / 25) := by
    rw [inWeakGammaRegion_iff, ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]
    intro ⟨_, hlt⟩
    have hs1 : Real.sqrt (144 / 25 : ℝ) = 12 / 5 := by
      rw [show (144 / 25 : ℝ) = (12 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs1] at hlt
    have hs2_gt : (77 : ℝ) / 50 < Real.sqrt (12 / 5) := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12 / 5), Real.sqrt_nonneg (12 / 5)]
    linarith
  have hcmpB := thm_dirac_vs_weakGamma_contrast one_pos hSB hnotB
  have hαA : pfcBlaModelAAlpha (φ 0) (φ 1) (φ 2) (φ 3) = -24 / 5 := by
    simp [pfcBlaModelAAlpha, φ]; norm_num
  have hβA : pfcBlaModelABeta (φ 0) (φ 1) (φ 2) (φ 3) 1 3 = 36 / 25 := by
    simp [pfcBlaModelABeta, φ]; norm_num
  have hαB : pfcBlaModelBAlpha (φ 0) (φ 1) (φ 2) (φ 3) 4 4 = -84 / 25 := by
    simp [pfcBlaModelBAlpha, φ]; norm_num
  have hβB : pfcBlaModelBBeta (φ 0) (φ 1) (φ 2) (φ 3) = 144 / 25 := by
    simp [pfcBlaModelBBeta, φ]; norm_num
  obtain ⟨hEqA, hDerA⟩ := mk_eq_deriv (pfcBlaModelAMatrix 1 3)
  obtain ⟨hEqB, hDerB⟩ := mk_eq_deriv (pfcBlaModelBMatrix 4 4)
  refine ⟨⟨u - pfcBlaModelAMatrix 1 3 *ᵥ xStar, xStar, φ, hEqA, hDerA, hαA, hβA, by norm_num,
      hSA, hnotA, by simpa using hcmpA.1, fun τ hgt ↦ ?_⟩,
    ⟨u - pfcBlaModelBMatrix 4 4 *ᵥ xStar, xStar, φ, hEqB, hDerB, hαB, hβB, by norm_num,
      hSB, hnotB, by simpa using hcmpB.1, fun τ hgt ↦ ?_⟩⟩
  · have h := hcmpA.2.2 τ (by simpa using hgt)
    simpa only [wcCharDet_pfcBlaModelA, hαA, hβA] using h
  · have h := hcmpB.2.2 τ (by simpa using hgt)
    simpa only [wcCharDet_pfcBlaModelB, hαB, hβB] using h

end Papers.arxiv_2307_06628
