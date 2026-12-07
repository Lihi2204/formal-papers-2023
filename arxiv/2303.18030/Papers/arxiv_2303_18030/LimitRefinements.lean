module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Keeler, Darren Crowdy, "Exact
   solutions for submerged von K\'arm\'an point vortex streets cotravelling with a wave on a
   linear shear current", arXiv:2303.18030 (v1), https://arxiv.org/abs/2303.18030v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_18030.ConicStructure
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Rigorous Refinements of Sections 5.1–5.2 Asymptotic Limits

Supplementary theorems refining the heuristic limiting arguments in Sections 5.1–5.2
(`multiple_vortices_submitted.tex`, lines 850–873, Eqs. `(34)`–`(35)`):

- `Papers.arxiv_2303_18030.coalescence_system_nontrivial_solution`: concrete witness showing the
  truncated coalescence system `(34)` itself admits nontrivial solutions on `a (A + B) = (a² - 1)²`.
- `Papers.arxiv_2303_18030.tendsto_coalescence_bounded_eq_zero`: on any bounded branch
  `(A(b), B(b))` of the full conic equilibrium system `(31)` as `b → a` (`|a| > 1`), both
  `A(b) → 0` and `B(b) → 0` unconditionally without requiring `A + B = 0`.
- `Papers.arxiv_2303_18030.tendsto_mul_nhdsWithin_neg_one_a`,
  `Papers.arxiv_2303_18030.tendsto_mul_nhdsWithin_neg_one_b`: on any bounded branch of `(31)` as
  `a → -1` (with `|b| > 1, b ≠ -1`) or `b → -1` (with `|a| > 1, a ≠ -1`), `A · B → 0`.
- `Papers.arxiv_2303_18030.nearWall_limiting_nonzero_root_a`: exact closed-form nonzero limit
  `A = (b + 1)² / b` at `a = -1, B = 0` solving `μ₁(-1, b) A² + μ₄(-1, b) A + μ₆(-1, b) = 0`,
  demonstrating why `tendsto_A_nhdsWithin_neg_one` assumes the companion amplitude `B` stays
  bounded away from zero.
-/

public section

namespace Papers.arxiv_2303_18030

open Filter Topology

private lemma sq_sub_one_pos_of_gt_abs {x : ℝ} (hx : 1 < |x|) : 0 < x ^ 2 - 1 := by
  have hx2 : 1 < x ^ 2 := by nlinarith [sq_abs x]
  linarith

private lemma ne_zero_of_gt_abs {x : ℝ} (hx : 1 < |x|) : x ≠ 0 := by
  intro h0
  rw [h0, abs_zero] at hx
  linarith

section Section51CoalescenceRefinement

/-- Concrete witness showing the truncated coalescence limit system `(34)` itself admits
nontrivial solutions on the line `a (A + B) = (a² - 1)²` (here `a = -2`, `A = 0`, `B = -9/2`). -/
theorem coalescence_system_nontrivial_solution :
    hatLambda2 (-2) * (-9 / 2 : ℝ) ^ 2 + hatLambda3 (-2) * 0 * (-9 / 2) +
        hatLambda5 (-2) * (-9 / 2) = 0 ∧
      hatMu1 (-2) * (0 : ℝ) ^ 2 + hatMu3 (-2) * 0 * (-9 / 2) + hatMu4 (-2) * 0 = 0 ∧
      (-9 / 2 : ℝ) ≠ 0 := by
  simp only [hatLambda2_apply, hatLambda3_apply, hatLambda5_apply,
    hatMu1_apply, hatMu3_apply, hatMu4_apply]
  norm_num

private lemma reducedCubicB_eq_zero_of_conic {a b A B : ℝ}
    (h1 : conicPoly1 a b A B = 0) (h2 : conicPoly2 a b A B = 0) :
    reducedCubicB a b B = 0 := by
  have hlin : lambda2 a b * B ^ 2 + lambda5 a b * B + lambda6 a b =
      -((lambda3 a b * B + lambda4 a b) * A) := by
    simp only [conicPoly1_apply, lambda1_apply, zero_mul, zero_add] at h1
    linarith
  calc reducedCubicB a b B
      = mu1 a b * (-((lambda3 a b * B + lambda4 a b) * A)) ^ 2 -
          (mu3 a b * B + mu4 a b) * (-((lambda3 a b * B + lambda4 a b) * A)) *
            (lambda3 a b * B + lambda4 a b) +
          (mu5 a b * B + mu6 a b) * (lambda3 a b * B + lambda4 a b) ^ 2 := by
        simp only [reducedCubicB_apply]
        rw [hlin]
    _ = (lambda3 a b * B + lambda4 a b) ^ 2 * conicPoly2 a b A B := by
        simp only [conicPoly2_apply, mu2_apply]
        ring
    _ = 0 := by rw [h2, mul_zero]

private noncomputable def phiCoalesce (a b : ℝ) : ℝ :=
  4 * a ^ 3 * b ^ 3 * (b ^ 2 - 1) * (a * b + 1) / (a * b - 1) ^ 4 -
    4 * a ^ 4 * b ^ 4 * (b ^ 2 - 1) * (Real.log (a ^ 2) + Real.log (b ^ 2)) / (a * b - 1) ^ 5

private noncomputable def l2Clean (a b : ℝ) : ℝ :=
  2 * a ^ 4 * (a ^ 2 - 1) / (a * b - 1) ^ 3

private noncomputable def l3Clean (a b : ℝ) : ℝ :=
  2 * a ^ 4 * (b ^ 2 - 1) / (a * b - 1) ^ 3

private noncomputable def l5Clean (a b : ℝ) : ℝ :=
  2 * a ^ 3 *
      (a * b + a ^ 2 * Real.log (a ^ 2) - a ^ 3 * b + a ^ 2 - a * b * Real.log (a ^ 2) - 1) /
    (a * b - 1) ^ 2

private noncomputable def m1Clean (a b : ℝ) : ℝ :=
  -2 * b ^ 4 * (b ^ 2 - 1) / (a * b - 1) ^ 3

private noncomputable def m3Clean (a b : ℝ) : ℝ :=
  -2 * b ^ 4 * (a ^ 2 - 1) / (a * b - 1) ^ 3

private noncomputable def m4Clean (a b : ℝ) : ℝ :=
  -2 * b ^ 3 *
      (a * b + b ^ 2 * Real.log (b ^ 2) - b ^ 3 * a + b ^ 2 - a * b * Real.log (b ^ 2) - 1) /
    (a * b - 1) ^ 2

private noncomputable def c3Clean (a b : ℝ) : ℝ :=
  l2Clean a b * phiCoalesce a b - m3Clean a b * l2Clean a b * lambda4 a b +
    mu5 a b * l3Clean a b ^ 2

private noncomputable def c2Clean (a b : ℝ) : ℝ :=
  phiCoalesce a b * l5Clean a b + 2 * m1Clean a b * l2Clean a b * lambda6 a b -
    m3Clean a b * lambda4 a b * l5Clean a b - m3Clean a b * l3Clean a b * lambda6 a b -
    m4Clean a b * l2Clean a b * lambda4 a b + mu6 a b * l3Clean a b ^ 2 +
    (a - b) * (2 * mu5 a b * l3Clean a b * lambda4 a b)

private noncomputable def c1Clean (a b : ℝ) : ℝ :=
  2 * m1Clean a b * l5Clean a b * lambda6 a b - m4Clean a b * lambda4 a b * l5Clean a b -
    m4Clean a b * l3Clean a b * lambda6 a b +
    (a - b) * (-m3Clean a b * lambda4 a b * lambda6 a b + 2 * mu6 a b * l3Clean a b * lambda4 a b) +
    (a - b) ^ 2 * (mu5 a b * lambda4 a b ^ 2)

private noncomputable def c0Clean (a b : ℝ) : ℝ :=
  (a - b) * (m1Clean a b * lambda6 a b ^ 2 - m4Clean a b * lambda4 a b * lambda6 a b) +
    (a - b) ^ 2 * (mu6 a b * lambda4 a b ^ 2)

private lemma sub_mul_l2 (a b : ℝ) (hab : a ≠ b) :
    (a - b) * lambda2 a b = l2Clean a b := by
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  simp only [lambda2_apply, l2Clean]
  field_simp [hab']

private lemma sub_mul_l3 (a b : ℝ) (hab : a ≠ b) :
    (a - b) * lambda3 a b = l3Clean a b := by
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  simp only [lambda3_apply, l3Clean]
  field_simp [hab']

private lemma sub_mul_l5 (a b : ℝ) (hab : a ≠ b) :
    (a - b) * lambda5 a b = l5Clean a b := by
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  simp only [lambda5_apply, l5Clean]
  field_simp [hab']

private lemma sub_mul_m1 (a b : ℝ) (hab : a ≠ b) :
    (a - b) * mu1 a b = m1Clean a b := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp only [mu1_apply, m1Clean]
  field_simp [hba]
  ring

private lemma sub_mul_m3 (a b : ℝ) (hab : a ≠ b) :
    (a - b) * mu3 a b = m3Clean a b := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp only [mu3_apply, m3Clean]
  field_simp [hba]
  ring

private lemma sub_mul_m4 (a b : ℝ) (hab : a ≠ b) :
    (a - b) * mu4 a b = m4Clean a b := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp only [mu4_apply, m4Clean]
  field_simp [hba]
  ring

private lemma sub_mul_phi_eq (a b : ℝ) (hab : a ≠ b) (hd : a * b - 1 ≠ 0) :
    (a - b) * (mu1 a b * lambda5 a b - mu4 a b * lambda3 a b) = phiCoalesce a b := by
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp only [mu1_apply, lambda5_apply, mu4_apply, lambda3_apply, phiCoalesce]
  field_simp [hab', hba, hd]
  ring

private lemma sub_sq_c3_eq (a b : ℝ) (hab : a ≠ b) (hd : a * b - 1 ≠ 0) :
    (a - b) ^ 2 *
        (2 * mu1 a b * lambda2 a b * lambda5 a b -
          mu3 a b * (lambda2 a b * lambda4 a b + lambda3 a b * lambda5 a b) -
          mu4 a b * lambda2 a b * lambda3 a b + mu5 a b * lambda3 a b ^ 2) =
      c3Clean a b := by
  have hdeg : mu1 a b * lambda2 a b = mu3 a b * lambda3 a b := by
    have := resultant_quartic_coeff_eq_zero a b
    have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    simp only [mu1_apply, lambda2_apply, mu3_apply, lambda3_apply]
    field_simp [hab', hba, hd]
  have hsplit :
      2 * mu1 a b * lambda2 a b * lambda5 a b -
          mu3 a b * (lambda2 a b * lambda4 a b + lambda3 a b * lambda5 a b) -
          mu4 a b * lambda2 a b * lambda3 a b + mu5 a b * lambda3 a b ^ 2 =
        lambda2 a b * (mu1 a b * lambda5 a b - mu4 a b * lambda3 a b) -
          mu3 a b * lambda2 a b * lambda4 a b + mu5 a b * lambda3 a b ^ 2 := by
    linear_combination lambda5 a b * hdeg
  rw [hsplit]
  calc (a - b) ^ 2 *
        (lambda2 a b * (mu1 a b * lambda5 a b - mu4 a b * lambda3 a b) -
          mu3 a b * lambda2 a b * lambda4 a b + mu5 a b * lambda3 a b ^ 2)
      = ((a - b) * lambda2 a b) * ((a - b) * (mu1 a b * lambda5 a b - mu4 a b * lambda3 a b)) -
          ((a - b) * mu3 a b) * ((a - b) * lambda2 a b) * lambda4 a b +
          mu5 a b * ((a - b) * lambda3 a b) ^ 2 := by ring
    _ = c3Clean a b := by
        rw [sub_mul_l2 a b hab, sub_mul_l3 a b hab, sub_mul_m3 a b hab, sub_mul_phi_eq a b hab hd]
        rfl

private lemma sub_sq_c2_eq (a b : ℝ) (hab : a ≠ b) (hd : a * b - 1 ≠ 0) :
    (a - b) ^ 2 *
        (mu1 a b * (lambda5 a b ^ 2 + 2 * lambda2 a b * lambda6 a b) -
          mu3 a b * (lambda4 a b * lambda5 a b + lambda3 a b * lambda6 a b) -
          mu4 a b * (lambda2 a b * lambda4 a b + lambda3 a b * lambda5 a b) +
          2 * mu5 a b * lambda3 a b * lambda4 a b + mu6 a b * lambda3 a b ^ 2) =
      c2Clean a b := by
  calc (a - b) ^ 2 *
        (mu1 a b * (lambda5 a b ^ 2 + 2 * lambda2 a b * lambda6 a b) -
          mu3 a b * (lambda4 a b * lambda5 a b + lambda3 a b * lambda6 a b) -
          mu4 a b * (lambda2 a b * lambda4 a b + lambda3 a b * lambda5 a b) +
          2 * mu5 a b * lambda3 a b * lambda4 a b + mu6 a b * lambda3 a b ^ 2)
      = ((a - b) * (mu1 a b * lambda5 a b - mu4 a b * lambda3 a b)) * ((a - b) * lambda5 a b) +
          2 * ((a - b) * mu1 a b) * ((a - b) * lambda2 a b) * lambda6 a b -
          ((a - b) * mu3 a b) * lambda4 a b * ((a - b) * lambda5 a b) -
          ((a - b) * mu3 a b) * ((a - b) * lambda3 a b) * lambda6 a b -
          ((a - b) * mu4 a b) * ((a - b) * lambda2 a b) * lambda4 a b +
          mu6 a b * ((a - b) * lambda3 a b) ^ 2 +
          (a - b) * (2 * mu5 a b * ((a - b) * lambda3 a b) * lambda4 a b) := by ring
    _ = c2Clean a b := by
        rw [sub_mul_l2 a b hab, sub_mul_l3 a b hab, sub_mul_l5 a b hab,
          sub_mul_m1 a b hab, sub_mul_m3 a b hab, sub_mul_m4 a b hab, sub_mul_phi_eq a b hab hd]
        rfl

private lemma sub_sq_c1_eq (a b : ℝ) (hab : a ≠ b) :
    (a - b) ^ 2 *
        (2 * mu1 a b * lambda5 a b * lambda6 a b - mu3 a b * lambda4 a b * lambda6 a b -
          mu4 a b * (lambda4 a b * lambda5 a b + lambda3 a b * lambda6 a b) +
          mu5 a b * lambda4 a b ^ 2 + 2 * mu6 a b * lambda3 a b * lambda4 a b) =
      c1Clean a b := by
  calc (a - b) ^ 2 *
        (2 * mu1 a b * lambda5 a b * lambda6 a b - mu3 a b * lambda4 a b * lambda6 a b -
          mu4 a b * (lambda4 a b * lambda5 a b + lambda3 a b * lambda6 a b) +
          mu5 a b * lambda4 a b ^ 2 + 2 * mu6 a b * lambda3 a b * lambda4 a b)
      = 2 * ((a - b) * mu1 a b) * ((a - b) * lambda5 a b) * lambda6 a b -
          ((a - b) * mu4 a b) * lambda4 a b * ((a - b) * lambda5 a b) -
          ((a - b) * mu4 a b) * ((a - b) * lambda3 a b) * lambda6 a b +
          (a - b) * (-((a - b) * mu3 a b) * lambda4 a b * lambda6 a b +
            2 * mu6 a b * ((a - b) * lambda3 a b) * lambda4 a b) +
          (a - b) ^ 2 * (mu5 a b * lambda4 a b ^ 2) := by ring
    _ = c1Clean a b := by
        rw [sub_mul_l3 a b hab, sub_mul_l5 a b hab, sub_mul_m1 a b hab, sub_mul_m3 a b hab,
          sub_mul_m4 a b hab]
        rfl

private lemma sub_sq_c0_eq (a b : ℝ) (hab : a ≠ b) :
    (a - b) ^ 2 *
        (mu1 a b * lambda6 a b ^ 2 - mu4 a b * lambda4 a b * lambda6 a b +
          mu6 a b * lambda4 a b ^ 2) =
      c0Clean a b := by
  calc (a - b) ^ 2 *
        (mu1 a b * lambda6 a b ^ 2 - mu4 a b * lambda4 a b * lambda6 a b +
          mu6 a b * lambda4 a b ^ 2)
      = (a - b) * (((a - b) * mu1 a b) * lambda6 a b ^ 2 -
          ((a - b) * mu4 a b) * lambda4 a b * lambda6 a b) +
          (a - b) ^ 2 * (mu6 a b * lambda4 a b ^ 2) := by ring
    _ = c0Clean a b := by
        rw [sub_mul_m1 a b hab, sub_mul_m4 a b hab]
        rfl

private lemma sub_sq_mul_reducedCubicB_eq {a b B : ℝ} (hab : a ≠ b) (hd : a * b - 1 ≠ 0) :
    (a - b) ^ 2 * reducedCubicB a b B =
      c3Clean a b * B ^ 3 + c2Clean a b * B ^ 2 + c1Clean a b * B + c0Clean a b := by
  rw [reducedCubicB_eq_cubic, mul_add, mul_add, mul_add]
  have h3 : (a - b) ^ 2 *
      ((2 * mu1 a b * lambda2 a b * lambda5 a b -
          mu3 a b * (lambda2 a b * lambda4 a b + lambda3 a b * lambda5 a b) -
          mu4 a b * lambda2 a b * lambda3 a b + mu5 a b * lambda3 a b ^ 2) * B ^ 3) =
      c3Clean a b * B ^ 3 := by
    rw [← mul_assoc, sub_sq_c3_eq a b hab hd]
  have h2 : (a - b) ^ 2 *
      ((mu1 a b * (lambda5 a b ^ 2 + 2 * lambda2 a b * lambda6 a b) -
          mu3 a b * (lambda4 a b * lambda5 a b + lambda3 a b * lambda6 a b) -
          mu4 a b * (lambda2 a b * lambda4 a b + lambda3 a b * lambda5 a b) +
          2 * mu5 a b * lambda3 a b * lambda4 a b + mu6 a b * lambda3 a b ^ 2) * B ^ 2) =
      c2Clean a b * B ^ 2 := by
    rw [← mul_assoc, sub_sq_c2_eq a b hab hd]
  have h1 : (a - b) ^ 2 *
      ((2 * mu1 a b * lambda5 a b * lambda6 a b - mu3 a b * lambda4 a b * lambda6 a b -
          mu4 a b * (lambda4 a b * lambda5 a b + lambda3 a b * lambda6 a b) +
          mu5 a b * lambda4 a b ^ 2 + 2 * mu6 a b * lambda3 a b * lambda4 a b) * B) =
      c1Clean a b * B := by
    rw [← mul_assoc, sub_sq_c1_eq a b hab]
  rw [h3, h2, h1, sub_sq_c0_eq a b hab]

private lemma c3Clean_diag {a : ℝ} (ha : 1 < |a|) : c3Clean a a = 0 := by
  have ha2 : a ^ 2 - 1 ≠ 0 := ne_of_gt (sq_sub_one_pos_of_gt_abs ha)
  have hd : a * a - 1 ≠ 0 := by simpa [sq] using ha2
  simp only [c3Clean, phiCoalesce, l2Clean, l3Clean, m3Clean, lambda4_apply, mu5_apply]
  field_simp [ha2, hd]
  ring

private lemma c2Clean_diag {a : ℝ} (ha : 1 < |a|) : c2Clean a a = 0 := by
  have ha2 : a ^ 2 - 1 ≠ 0 := ne_of_gt (sq_sub_one_pos_of_gt_abs ha)
  have hd : a * a - 1 ≠ 0 := by simpa [sq] using ha2
  simp only [c2Clean, phiCoalesce, l2Clean, l3Clean, l5Clean, m1Clean, m3Clean, m4Clean,
    lambda4_apply, lambda6_apply, mu5_apply, mu6_apply]
  field_simp [ha2, hd]
  ring

private lemma c1Clean_diag {a : ℝ} (ha : 1 < |a|) :
    c1Clean a a = -4 * a ^ 8 * (a ^ 2 + 1) / (a ^ 2 - 1) := by
  have ha2 : a ^ 2 - 1 ≠ 0 := ne_of_gt (sq_sub_one_pos_of_gt_abs ha)
  have hd : a * a - 1 ≠ 0 := by simpa [sq] using ha2
  simp only [c1Clean, l3Clean, l5Clean, m1Clean, m3Clean, m4Clean,
    lambda4_apply, lambda6_apply, mu5_apply, mu6_apply]
  field_simp [ha2, hd]
  ring

private lemma c1Clean_diag_ne_zero {a : ℝ} (ha : 1 < |a|) : c1Clean a a ≠ 0 := by
  rw [c1Clean_diag ha]
  have ha0 : a ≠ 0 := ne_zero_of_gt_abs ha
  have ha2 : a ^ 2 - 1 ≠ 0 := ne_of_gt (sq_sub_one_pos_of_gt_abs ha)
  have hpos : a ^ 2 + 1 ≠ 0 := by positivity
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 8 ha0)) hpos) ha2

private lemma c0Clean_diag (a : ℝ) : c0Clean a a = 0 := by
  simp [c0Clean]

private lemma continuousAt_clean_coeffs {a : ℝ} (ha : 1 < |a|) :
    ContinuousAt (fun p : ℝ × ℝ ↦ c3Clean p.1 p.2) (a, a) ∧
      ContinuousAt (fun p : ℝ × ℝ ↦ c2Clean p.1 p.2) (a, a) ∧
      ContinuousAt (fun p : ℝ × ℝ ↦ c1Clean p.1 p.2) (a, a) ∧
      ContinuousAt (fun p : ℝ × ℝ ↦ c0Clean p.1 p.2) (a, a) := by
  have ha0 : a ≠ 0 := ne_zero_of_gt_abs ha
  have ha2 : a ^ 2 - 1 ≠ 0 := ne_of_gt (sq_sub_one_pos_of_gt_abs ha)
  have hd : a * a - 1 ≠ 0 := by simpa [sq] using ha2
  have hlog1 : ContinuousAt (fun p : ℝ × ℝ ↦ Real.log (p.1 ^ 2)) (a, a) :=
    ((continuous_pow 2).comp continuous_fst).continuousAt.log (pow_ne_zero 2 ha0)
  have hlog2 : ContinuousAt (fun p : ℝ × ℝ ↦ Real.log (p.2 ^ 2)) (a, a) :=
    ((continuous_pow 2).comp continuous_snd).continuousAt.log (pow_ne_zero 2 ha0)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [c3Clean, c2Clean, c1Clean, c0Clean, phiCoalesce,
        l2Clean, l3Clean, l5Clean, m1Clean, m3Clean, m4Clean,
        lambda4_apply, lambda6_apply, mu5_apply, mu6_apply]
      fun_prop (disch := first | exact hlog1 | exact hlog2 |
        exact pow_ne_zero 2 ha2 | exact pow_ne_zero 2 hd | exact pow_ne_zero 3 hd |
        exact pow_ne_zero 4 hd | exact pow_ne_zero 5 hd | exact ha2 | exact hd)

private lemma tendsto_zero_of_cubic_clean {a : ℝ} {B_fn : ℝ → ℝ}
    (c3 c2 c1 c0 : ℝ → ℝ) {L1 : ℝ} (hL1 : L1 ≠ 0)
    (hc3 : Tendsto c3 (𝓝[≠] a) (𝓝 0))
    (hc2 : Tendsto c2 (𝓝[≠] a) (𝓝 0))
    (hc1 : Tendsto c1 (𝓝[≠] a) (𝓝 L1))
    (hc0 : Tendsto c0 (𝓝[≠] a) (𝓝 0))
    (hpoly : ∀ᶠ b in 𝓝[≠] a,
      c3 b * B_fn b ^ 3 + c2 b * B_fn b ^ 2 + c1 b * B_fn b + c0 b = 0)
    (hbnd : ∃ M : ℝ, ∀ᶠ b in 𝓝[≠] a, |B_fn b| ≤ M) :
    Tendsto B_fn (𝓝[≠] a) (𝓝 0) := by
  rcases hbnd with ⟨M, hM⟩
  let M' : ℝ := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hL1_pos : 0 < |L1| := abs_pos.mpr hL1
  have hc1_lb : ∀ᶠ b in 𝓝[≠] a, |L1| / 2 ≤ |c1 b| := by
    have hlt : |L1| / 2 < ‖L1‖ := by rw [Real.norm_eq_abs]; linarith
    simpa only [Real.norm_eq_abs] using (hc1.norm).eventually (le_mem_nhds hlt)
  have hnum_lim :
      Tendsto (fun b ↦ (|c3 b| * M' ^ 3 + |c2 b| * M' ^ 2 + |c0 b|) / (|L1| / 2))
        (𝓝[≠] a) (𝓝 0) := by
    have h0 :
        Tendsto (fun b ↦ (‖c3 b‖ * M' ^ 3 + ‖c2 b‖ * M' ^ 2 + ‖c0 b‖) / (|L1| / 2))
          (𝓝[≠] a) (𝓝 ((‖(0 : ℝ)‖ * M' ^ 3 + ‖(0 : ℝ)‖ * M' ^ 2 + ‖(0 : ℝ)‖) / (|L1| / 2))) :=
      (((hc3.norm.mul_const _).add (hc2.norm.mul_const _)).add hc0.norm).div_const _
    simpa only [Real.norm_eq_abs, norm_zero, zero_mul, zero_add, zero_div] using h0
  have hev : ∀ᶠ b in 𝓝[≠] a,
      |B_fn b| ≤ (|c3 b| * M' ^ 3 + |c2 b| * M' ^ 2 + |c0 b|) / (|L1| / 2) := by
    filter_upwards [hpoly, hM, hc1_lb] with b hpb hBb hcb
    have hBb' : |B_fn b| ≤ M' := hBb.trans (le_max_left M 1)
    have hlin : c1 b * B_fn b = -(c3 b * B_fn b ^ 3 + c2 b * B_fn b ^ 2 + c0 b) := by
      linarith
    have htri1 := abs_add_le (c3 b * B_fn b ^ 3 + c2 b * B_fn b ^ 2) (c0 b)
    have htri2 := abs_add_le (c3 b * B_fn b ^ 3) (c2 b * B_fn b ^ 2)
    have hmul : (|L1| / 2) * |B_fn b| ≤ |c3 b| * M' ^ 3 + |c2 b| * M' ^ 2 + |c0 b| := by
      calc (|L1| / 2) * |B_fn b| ≤ |c1 b| * |B_fn b| :=
            mul_le_mul_of_nonneg_right hcb (abs_nonneg _)
        _ = |c1 b * B_fn b| := (abs_mul _ _).symm
        _ = |c3 b * B_fn b ^ 3 + c2 b * B_fn b ^ 2 + c0 b| := by rw [hlin, abs_neg]
        _ ≤ |c3 b * B_fn b ^ 3| + |c2 b * B_fn b ^ 2| + |c0 b| := by linarith
        _ ≤ |c3 b| * M' ^ 3 + |c2 b| * M' ^ 2 + |c0 b| := by
            rw [abs_mul, abs_mul, abs_pow, abs_pow]
            gcongr
    exact (le_div_iff₀' (by positivity)).mpr hmul
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev hnum_lim)

private lemma tendsto_clean_pair1 {f : ℝ → ℝ → ℝ} {a : ℝ}
    (hf : ContinuousAt (fun p : ℝ × ℝ ↦ f p.1 p.2) (a, a)) :
    Tendsto (fun b ↦ f a b) (𝓝[≠] a) (𝓝 (f a a)) :=
  hf.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds
    (Continuous.continuousAt (continuous_const.prodMk continuous_id)))

private lemma tendsto_clean_pair2 {f : ℝ → ℝ → ℝ} {a : ℝ}
    (hf : ContinuousAt (fun p : ℝ × ℝ ↦ f p.1 p.2) (a, a)) :
    Tendsto (fun b ↦ f b a) (𝓝[≠] a) (𝓝 (f a a)) := by
  have hg : Tendsto (fun b : ℝ ↦ (b, a)) (𝓝[≠] a) (𝓝 (a, a)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  exact hf.tendsto.comp hg

/-- On any bounded branch `(A(b), B(b))` solving the full conic equilibrium system `(31)` as
`b → a` (`|a| > 1`), both `A(b) → 0` and `B(b) → 0` unconditionally without requiring `A + B = 0`
(refining Section 5.1, Eq. (34)). -/
theorem tendsto_coalescence_bounded_eq_zero {a : ℝ} {A_fn B_fn : ℝ → ℝ} (ha : 1 < |a|)
    (heq : ∀ᶠ b in 𝓝[≠] a,
      conicPoly1 a b (A_fn b) (B_fn b) = 0 ∧ conicPoly2 a b (A_fn b) (B_fn b) = 0)
    (hA_bnd : ∃ M : ℝ, ∀ᶠ b in 𝓝[≠] a, |A_fn b| ≤ M)
    (hB_bnd : ∃ M : ℝ, ∀ᶠ b in 𝓝[≠] a, |B_fn b| ≤ M) :
    Tendsto A_fn (𝓝[≠] a) (𝓝 0) ∧ Tendsto B_fn (𝓝[≠] a) (𝓝 0) := by
  have hd_aa : a * a - 1 ≠ 0 := by simpa [sq] using ne_of_gt (sq_sub_one_pos_of_gt_abs ha)
  have hd_ev : ∀ᶠ b in 𝓝[≠] a, a * b - 1 ≠ 0 := by
    have hcont : ContinuousAt (fun b : ℝ ↦ a * b - 1) a := by fun_prop
    exact (tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto).eventually (eventually_ne_nhds hd_aa)
  have hne_ev : ∀ᶠ b in 𝓝[≠] a, a ≠ b := by
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact Ne.symm hb
  rcases continuousAt_clean_coeffs ha with ⟨hc3_cont, hc2_cont, hc1_cont, hc0_cont⟩
  have hB : Tendsto B_fn (𝓝[≠] a) (𝓝 0) := by
    refine tendsto_zero_of_cubic_clean
      (fun b ↦ c3Clean a b) (fun b ↦ c2Clean a b) (fun b ↦ c1Clean a b) (fun b ↦ c0Clean a b)
      (c1Clean_diag_ne_zero ha)
      (by simpa only [c3Clean_diag ha] using tendsto_clean_pair1 hc3_cont)
      (by simpa only [c2Clean_diag ha] using tendsto_clean_pair1 hc2_cont)
      (tendsto_clean_pair1 hc1_cont)
      (by simpa only [c0Clean_diag a] using tendsto_clean_pair1 hc0_cont)
      ?_ hB_bnd
    filter_upwards [heq, hne_ev, hd_ev] with b ⟨h1, h2⟩ hab hdb
    have hrc := reducedCubicB_eq_zero_of_conic h1 h2
    have hmul := congrArg ((a - b) ^ 2 * ·) hrc
    rw [mul_zero, sub_sq_mul_reducedCubicB_eq hab hdb] at hmul
    exact hmul
  have hA : Tendsto A_fn (𝓝[≠] a) (𝓝 0) := by
    refine tendsto_zero_of_cubic_clean
      (fun b ↦ c3Clean b a) (fun b ↦ c2Clean b a) (fun b ↦ c1Clean b a) (fun b ↦ c0Clean b a)
      (c1Clean_diag_ne_zero ha)
      (by simpa only [c3Clean_diag ha] using tendsto_clean_pair2 hc3_cont)
      (by simpa only [c2Clean_diag ha] using tendsto_clean_pair2 hc2_cont)
      (tendsto_clean_pair2 hc1_cont)
      (by simpa only [c0Clean_diag a] using tendsto_clean_pair2 hc0_cont)
      ?_ hA_bnd
    filter_upwards [heq, hne_ev, hd_ev] with b ⟨h1, h2⟩ hab hdb
    have h1' : conicPoly2 b a (B_fn b) (A_fn b) = 0 := by
      have hswap : conicPoly2 b a (B_fn b) (A_fn b) = conicPoly1 a b (A_fn b) (B_fn b) := by
        simp only [conicPoly2_apply, conicPoly1_apply, mu1_apply, mu2_apply, mu3_apply,
          mu4_apply, mu5_apply, mu6_apply, lambda1_apply, lambda2_apply, lambda3_apply,
          lambda4_apply, lambda5_apply, lambda6_apply]
        ring_nf
      rw [hswap, h1]
    have h2' : conicPoly1 b a (B_fn b) (A_fn b) = 0 := by
      have hswap : conicPoly1 b a (B_fn b) (A_fn b) = conicPoly2 a b (A_fn b) (B_fn b) := by
        simp only [conicPoly2_apply, conicPoly1_apply, mu1_apply, mu2_apply, mu3_apply,
          mu4_apply, mu5_apply, mu6_apply, lambda1_apply, lambda2_apply, lambda3_apply,
          lambda4_apply, lambda5_apply, lambda6_apply]
        ring_nf
      rw [hswap, h2]
    have hrc := reducedCubicB_eq_zero_of_conic h2' h1'
    have hdb' : b * a - 1 ≠ 0 := by simpa [mul_comm] using hdb
    have hmul := congrArg ((b - a) ^ 2 * ·) hrc
    rw [mul_zero, sub_sq_mul_reducedCubicB_eq hab.symm hdb'] at hmul
    exact hmul
  exact ⟨hA, hB⟩

end Section51CoalescenceRefinement

section Section52NearWallRefinement

/-- Along any bounded branch `(A(a), B(a))` of `conicPoly1 a b (A a) (B a) = 0` as `a → -1`
(with `|b| > 1, b ≠ -1`), the product `A(a) * B(a)` converges to `0` unconditionally (Section 5.2,
Eq. (35)). -/
theorem tendsto_mul_nhdsWithin_neg_one_a {b : ℝ} {A_fn B_fn : ℝ → ℝ}
    (hb : 1 < |b|) (hb_ne : b ≠ -1)
    (heq : ∀ᶠ a in 𝓝[≠] (-1), conicPoly1 a b (A_fn a) (B_fn a) = 0)
    (hA_bnd : ∃ M : ℝ, ∀ᶠ a in 𝓝[≠] (-1), |A_fn a| ≤ M)
    (hB_bnd : ∃ M : ℝ, ∀ᶠ a in 𝓝[≠] (-1), |B_fn a| ≤ M) :
    Tendsto (fun a ↦ A_fn a * B_fn a) (𝓝[≠] (-1)) (𝓝 0) := by
  rcases hA_bnd with ⟨MA, hMA⟩
  rcases hB_bnd with ⟨MB, hMB⟩
  let M' : ℝ := max (max MA MB) 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hb2 : b ^ 2 - 1 ≠ 0 := ne_of_gt (sq_sub_one_pos_of_gt_abs hb)
  have hd1 : (-1 : ℝ) - b ≠ 0 := by intro h0; apply hb_ne; linarith
  have hd2 : (-1 : ℝ) * b - 1 ≠ 0 := by intro h0; apply hb_ne; linarith
  have hl3_ne : lambda3 (-1) b ≠ 0 := by
    rw [lambda3_apply]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by norm_num)) hb2)
      (mul_ne_zero hd1 (pow_ne_zero 3 hd2))
  have hl2_lim : Tendsto (fun a ↦ lambda2 a b) (𝓝[≠] (-1)) (𝓝 0) := by
    have hlim : Tendsto (fun a ↦ lambda2 a b) (𝓝 (-1)) (𝓝 (lambda2 (-1) b)) := by
      refine ContinuousAt.tendsto ?_
      simp only [lambda2_apply]
      fun_prop (disch := exact mul_ne_zero hd1 (pow_ne_zero 3 hd2))
    simpa [lambda2_apply] using tendsto_nhdsWithin_of_tendsto_nhds hlim
  have hl3_lim : Tendsto (fun a ↦ lambda3 a b) (𝓝[≠] (-1)) (𝓝 (lambda3 (-1) b)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
    simp only [lambda3_apply]
    fun_prop (disch := first | exact mul_ne_zero hd1 (pow_ne_zero 3 hd2) |
      exact pow_ne_zero 4 (by norm_num) | exact by norm_num)
  have hl4_lim : Tendsto (fun a ↦ lambda4 a b) (𝓝[≠] (-1)) (𝓝 0) :=
    tendsto_lambda4_nhdsWithin_neg_one b
  have hl5_lim : Tendsto (fun a ↦ lambda5 a b) (𝓝[≠] (-1)) (𝓝 0) := by
    have hlim : Tendsto (fun a ↦ lambda5 a b) (𝓝 (-1)) (𝓝 (lambda5 (-1) b)) := by
      refine ContinuousAt.tendsto ?_
      simp only [lambda5_apply]
      have hlog : ContinuousAt (fun a : ℝ ↦ Real.log (a ^ 2)) (-1) :=
        (continuous_pow 2).continuousAt.log (by norm_num)
      fun_prop (disch := first | exact hlog | exact mul_ne_zero hd1 (pow_ne_zero 2 hd2) |
        exact pow_ne_zero 3 (by norm_num) | exact by norm_num)
    have hval : lambda5 (-1) b = 0 := by rw [lambda5_apply]; norm_num
    rw [hval] at hlim
    exact tendsto_nhdsWithin_of_tendsto_nhds hlim
  have hl6_lim : Tendsto (fun a ↦ lambda6 a b) (𝓝[≠] (-1)) (𝓝 0) := by
    have hlim : Tendsto (fun a ↦ lambda6 a b) (𝓝 (-1)) (𝓝 (lambda6 (-1) b)) := by
      refine ContinuousAt.tendsto ?_
      simp only [lambda6_apply]
      have hlog : ContinuousAt (fun a : ℝ ↦ Real.log (a ^ 2)) (-1) :=
        (continuous_pow 2).continuousAt.log (by norm_num)
      fun_prop (disch := first | exact hlog | exact pow_ne_zero 3 (by norm_num) | exact by norm_num)
    have hval : lambda6 (-1) b = 0 := by rw [lambda6_apply]; norm_num
    rw [hval] at hlim
    exact tendsto_nhdsWithin_of_tendsto_nhds hlim
  have hl3_pos : 0 < |lambda3 (-1) b| := abs_pos.mpr hl3_ne
  let c₀ : ℝ := |lambda3 (-1) b| / 2
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  have hden : ∀ᶠ a in 𝓝[≠] (-1), c₀ ≤ |lambda3 a b| := by
    have hlt : c₀ < ‖lambda3 (-1) b‖ := by dsimp only [c₀]; rw [Real.norm_eq_abs]; linarith
    simpa only [Real.norm_eq_abs] using (hl3_lim.norm).eventually (le_mem_nhds hlt)
  have hnum_lim :
      Tendsto (fun a ↦ (|lambda2 a b| * M' ^ 2 + |lambda4 a b| * M' +
          |lambda5 a b| * M' + |lambda6 a b|) / c₀) (𝓝[≠] (-1)) (𝓝 0) := by
    have h0 :
        Tendsto (fun a ↦ (‖lambda2 a b‖ * M' ^ 2 + ‖lambda4 a b‖ * M' +
            ‖lambda5 a b‖ * M' + ‖lambda6 a b‖) / c₀)
          (𝓝[≠] (-1))
          (𝓝 ((‖(0 : ℝ)‖ * M' ^ 2 + ‖(0 : ℝ)‖ * M' +
            ‖(0 : ℝ)‖ * M' + ‖(0 : ℝ)‖) / c₀)) :=
      ((((hl2_lim.norm.mul_const _).add (hl4_lim.norm.mul_const _)).add
        (hl5_lim.norm.mul_const _)).add hl6_lim.norm).div_const _
    simpa only [Real.norm_eq_abs, norm_zero, zero_mul, zero_add, zero_div] using h0
  have hev : ∀ᶠ a in 𝓝[≠] (-1),
      |A_fn a * B_fn a| ≤ (|lambda2 a b| * M' ^ 2 + |lambda4 a b| * M' +
        |lambda5 a b| * M' + |lambda6 a b|) / c₀ := by
    filter_upwards [heq, hMA, hMB, hden] with a hconic hAa hBa hda
    have hAa' : |A_fn a| ≤ M' := hAa.trans ((le_max_left _ _).trans (le_max_left _ 1))
    have hBa' : |B_fn a| ≤ M' := hBa.trans ((le_max_right _ _).trans (le_max_left _ 1))
    have hlin : lambda3 a b * (A_fn a * B_fn a) =
        -(lambda2 a b * B_fn a ^ 2 + lambda4 a b * A_fn a +
          lambda5 a b * B_fn a + lambda6 a b) := by
      simp only [conicPoly1_apply, lambda1_apply, zero_mul, zero_add] at hconic
      linarith
    have htri1 := abs_add_le
      (lambda2 a b * B_fn a ^ 2 + lambda4 a b * A_fn a + lambda5 a b * B_fn a) (lambda6 a b)
    have htri2 := abs_add_le
      (lambda2 a b * B_fn a ^ 2 + lambda4 a b * A_fn a) (lambda5 a b * B_fn a)
    have htri3 := abs_add_le (lambda2 a b * B_fn a ^ 2) (lambda4 a b * A_fn a)
    have hmul :
        c₀ * |A_fn a * B_fn a| ≤
          |lambda2 a b| * M' ^ 2 + |lambda4 a b| * M' + |lambda5 a b| * M' + |lambda6 a b| := by
      calc c₀ * |A_fn a * B_fn a| ≤ |lambda3 a b| * |A_fn a * B_fn a| :=
            mul_le_mul_of_nonneg_right hda (abs_nonneg _)
        _ = |lambda3 a b * (A_fn a * B_fn a)| := (abs_mul _ _).symm
        _ = |lambda2 a b * B_fn a ^ 2 + lambda4 a b * A_fn a +
              lambda5 a b * B_fn a + lambda6 a b| := by rw [hlin, abs_neg]
        _ ≤ |lambda2 a b * B_fn a ^ 2| + |lambda4 a b * A_fn a| +
              |lambda5 a b * B_fn a| + |lambda6 a b| := by linarith
        _ ≤ |lambda2 a b| * M' ^ 2 + |lambda4 a b| * M' +
              |lambda5 a b| * M' + |lambda6 a b| := by
            rw [abs_mul, abs_mul, abs_mul, abs_pow]
            gcongr
    exact (le_div_iff₀' hc₀).mpr hmul
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev hnum_lim)

/-- Symmetric product collapse: along any bounded branch `(A(b), B(b))` of
`conicPoly2 a b (A b) (B b) = 0` as `b → -1` (with `|a| > 1, a ≠ -1`), `A(b) * B(b) → 0`
unconditionally (Section 5.2, Eq. (35)). -/
theorem tendsto_mul_nhdsWithin_neg_one_b {a : ℝ} {A_fn B_fn : ℝ → ℝ}
    (ha : 1 < |a|) (ha_ne : a ≠ -1)
    (heq : ∀ᶠ b in 𝓝[≠] (-1), conicPoly2 a b (A_fn b) (B_fn b) = 0)
    (hA_bnd : ∃ M : ℝ, ∀ᶠ b in 𝓝[≠] (-1), |A_fn b| ≤ M)
    (hB_bnd : ∃ M : ℝ, ∀ᶠ b in 𝓝[≠] (-1), |B_fn b| ≤ M) :
    Tendsto (fun b ↦ A_fn b * B_fn b) (𝓝[≠] (-1)) (𝓝 0) := by
  have heq' : ∀ᶠ b in 𝓝[≠] (-1), conicPoly1 b a (B_fn b) (A_fn b) = 0 := by
    filter_upwards [heq] with b h2
    have hswap : conicPoly1 b a (B_fn b) (A_fn b) = conicPoly2 a b (A_fn b) (B_fn b) := by
      simp only [conicPoly2_apply, conicPoly1_apply, mu1_apply, mu2_apply, mu3_apply,
        mu4_apply, mu5_apply, mu6_apply, lambda1_apply, lambda2_apply, lambda3_apply,
        lambda4_apply, lambda5_apply, lambda6_apply]
      ring_nf
    rw [hswap, h2]
  have hmul := tendsto_mul_nhdsWithin_neg_one_a ha ha_ne heq' hB_bnd hA_bnd
  simpa only [mul_comm] using hmul

/-- Exact closed-form nonzero limit `A = (b + 1)² / b` at `a = -1, B = 0` of the second conic
equation `μ₁(-1, b) A² + μ₄(-1, b) A + μ₆(-1, b) = 0` for `|b| > 1, b ≠ -1`, demonstrating why
`tendsto_A_nhdsWithin_neg_one` must exclude branches with `B(a) → 0`. -/
theorem nearWall_limiting_nonzero_root_a {b : ℝ} (hb : 1 < |b|) (hb_ne : b ≠ -1) :
    let A₀ : ℝ := (b + 1) ^ 2 / b
    A₀ ≠ 0 ∧ conicPoly2 (-1) b A₀ 0 = 0 := by
  have hb0 : b ≠ 0 := ne_zero_of_gt_abs hb
  have hb1 : b + 1 ≠ 0 := by intro h0; apply hb_ne; linarith
  refine ⟨div_ne_zero (pow_ne_zero 2 hb1) hb0, ?_⟩
  simp only [conicPoly2_apply, mu1_apply, mu2_apply, mu3_apply, mu4_apply, mu5_apply, mu6_apply]
  have h1 : b - (-1 : ℝ) = b + 1 := by ring
  have h2 : (-1 : ℝ) * b - 1 = -(b + 1) := by ring
  rw [h1, h2]
  field_simp [hb0, hb1]
  ring

end Section52NearWallRefinement

end Papers.arxiv_2303_18030
