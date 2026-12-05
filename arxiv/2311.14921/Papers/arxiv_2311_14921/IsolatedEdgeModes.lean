module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuncheng Xiong, Haiping Hu, "Graph
   Morphology of Non-Hermitian Bands", arXiv:2311.14921 (v1), https://arxiv.org/abs/2311.14921.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14921.Defs
public import Mathlib.Analysis.Complex.CauchyIntegral
public import TauCeti.MeasureTheory.Integral.Circle.Reciprocal

/-!
# Isolated Topological Edge Modes via the Edge Matrix

Formalization of the isolated edge-mode criterion via the block edge matrix `M_edge` for
Yuncheng Xiong and Haiping Hu, *Graph Morphology of Non-Hermitian Bands* (`arXiv:2311.14921v1`),
covering the non-Hermitian SSH model and the chiral-symmetry-breaking model with nonzero complex
edge modes, together with the exact diagonal-entry correction and counterexample for the latter
model. All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_14921

open Complex Matrix
open scoped Real

/-! ### Rational Contour-Integral Lemmas -/

private lemma two_pi_I_ne_zero : (2 * Real.pi * I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, I_ne_zero]

private lemma sub_ne_zero_of_mem_sphere {z w : ℂ} {R : ℝ} (hz : z ∈ Metric.sphere (0 : ℂ) R)
    (hw : ‖w‖ ≠ R) : z - w ≠ 0 := by
  intro h; rw [Metric.mem_sphere, dist_zero_right] at hz; rw [sub_eq_zero.mp h] at hz; exact hw hz

private lemma ne_zero_of_mem_sphere {z : ℂ} {R : ℝ} (hR : 0 < R)
    (hz : z ∈ Metric.sphere (0 : ℂ) R) : z ≠ 0 := by
  rw [Metric.mem_sphere, dist_zero_right] at hz; exact norm_ne_zero_iff.mp (hz.symm ▸ hR.ne')

private lemma circleIntegrable_const_mul {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (a : ℂ)
    (hf : CircleIntegrable f c R) : CircleIntegrable (fun z : ℂ => a * f z) c R := by
  rw [circleIntegrable_def] at hf ⊢; exact hf.const_mul a

private lemma circleIntegrable_add_fn {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) (hg : CircleIntegrable g c R) :
    CircleIntegrable (fun z : ℂ => f z + g z) c R := by
  rw [circleIntegrable_def] at hf hg ⊢; exact hf.add hg

private lemma circleIntegrable_sub_inv_of_norm_ne {w : ℂ} {R : ℝ} (hR : 0 < R)
    (hw : ‖w‖ ≠ R) : CircleIntegrable (fun β : ℂ => (β - w)⁻¹) 0 R :=
  circleIntegrable_sub_inv_iff.mpr
    (Or.inr (by simpa [Metric.mem_sphere, dist_zero_right, abs_of_pos hR] using hw))

private lemma circleIntegral_sub_inv_of_lt_norm {w : ℂ} {R : ℝ} (hR : 0 < R) (hw : R < ‖w‖) :
    (∮ β in C(0, R), (β - w)⁻¹) = 0 := by
  have hd : DifferentiableOn ℂ (fun β : ℂ => (β - w)⁻¹) (Metric.closedBall (0 : ℂ) R) := by
    intro z hz
    have hne : z - w ≠ 0 := by
      intro h; rw [sub_eq_zero.mp h, Metric.mem_closedBall, dist_zero_right] at hz; linarith
    exact ((differentiableAt_id.sub (differentiableAt_const w)).inv hne).differentiableWithinAt
  exact (⟨hd.mono Metric.ball_subset_closedBall,
    hd.continuousOn.mono Metric.closure_ball_subset_closedBall⟩ :
    DiffContOnCl ℂ _ (Metric.ball (0 : ℂ) R)).circleIntegral_eq_zero hR.le

private lemma circleIntegral_sub_inv_eq {w : ℂ} {R : ℝ} (hR : 0 < R) (hw : ‖w‖ ≠ R) :
    (2 * Real.pi * I : ℂ)⁻¹ * (∮ β in C(0, R), (β - w)⁻¹) = if ‖w‖ < R then 1 else 0 := by
  split_ifs with hlt
  · have hmem : w ∈ Metric.ball (0 : ℂ) R := by simpa [Metric.mem_ball, dist_zero_right] using hlt
    rw [circleIntegral.integral_sub_inv_of_mem_ball hmem, inv_mul_cancel₀ two_pi_I_ne_zero]
  · rw [circleIntegral_sub_inv_of_lt_norm hR (lt_of_le_of_ne (le_of_not_gt hlt) hw.symm), mul_zero]

private lemma circleIntegral_inv_mul_sub_inv_eq {w : ℂ} {R : ℝ} (hR : 0 < R) (hw0 : w ≠ 0)
    (hw : ‖w‖ ≠ R) :
    (2 * Real.pi * I : ℂ)⁻¹ * (∮ β in C(0, R), (β * (β - w))⁻¹) =
      if ‖w‖ < R then 0 else -w⁻¹ := by
  have hcongr : Set.EqOn (fun β : ℂ => (β * (β - w))⁻¹)
      (fun β : ℂ => (-1 : ℂ) * (β⁻¹ * (w - β)⁻¹)) (Metric.sphere 0 R) := fun β hβ => by
    have hβ0 := ne_zero_of_mem_sphere hR hβ
    have hβw := sub_ne_zero_of_mem_sphere hβ hw
    have hwβ : w - β ≠ 0 := fun h => hβw (sub_eq_zero.mpr (sub_eq_zero.mp h).symm)
    field_simp [hβ0, hβw, hwβ]; ring
  rw [circleIntegral.integral_congr hR.le hcongr, circleIntegral.integral_const_mul,
    TauCeti.circleIntegral_inv_mul_sub_inv_eq hR.ne',
    TauCeti.integral_circleMap_sub_inv hR hw]
  by_cases hlt : ‖w‖ < R
  · simp [hlt, not_lt.mpr hlt.le]
  · have hgt : R < ‖w‖ := lt_of_le_of_ne (not_lt.mp hlt) hw.symm
    rw [ite_eq_left_iff.mpr (fun h => absurd hgt h), ite_eq_right_iff.mpr (fun h => absurd h hlt)]
    field_simp [two_pi_I_ne_zero, hw0]

private lemma circleIntegral_lin_two_poles {c a b β₁ β₂ : ℂ} {R : ℝ}
    (hc : c ≠ 0) (hR : 0 < R) (h₁ : ‖β₁‖ < R) (h₂ : R < ‖β₂‖) :
    (2 * Real.pi * I : ℂ)⁻¹ * (∮ β in C(0, R), (c * (β - β₁) * (β - β₂))⁻¹ * (a + b * β)) =
      (a + b * β₁) / (c * (β₁ - β₂)) := by
  have hne : β₁ - β₂ ≠ 0 := by intro h; rw [sub_eq_zero.mp h] at h₁; linarith
  have hcongr : Set.EqOn (fun β : ℂ => (c * (β - β₁) * (β - β₂))⁻¹ * (a + b * β))
      (fun β : ℂ => ((a + b * β₁) / (c * (β₁ - β₂))) * (β - β₁)⁻¹ -
        ((a + b * β₂) / (c * (β₁ - β₂))) * (β - β₂)⁻¹) (Metric.sphere 0 R) := fun β hβ => by
    have hβ₁ := sub_ne_zero_of_mem_sphere hβ (ne_of_lt h₁)
    have hβ₂ := sub_ne_zero_of_mem_sphere hβ (ne_of_gt h₂)
    field_simp [hc, hne, hβ₁, hβ₂]; ring
  rw [circleIntegral.integral_congr hR.le hcongr,
    circleIntegral.integral_sub
      (circleIntegrable_const_mul _ (circleIntegrable_sub_inv_of_norm_ne hR (ne_of_lt h₁)))
      (circleIntegrable_const_mul _ (circleIntegrable_sub_inv_of_norm_ne hR (ne_of_gt h₂))),
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul]
  have hI₁ : (2 * Real.pi * I : ℂ)⁻¹ * (∮ β in C(0, R), (β - β₁)⁻¹) = 1 := by
    simpa [h₁] using circleIntegral_sub_inv_eq hR (ne_of_lt h₁)
  have hI₂ : (2 * Real.pi * I : ℂ)⁻¹ * (∮ β in C(0, R), (β - β₂)⁻¹) = 0 := by
    simpa [not_lt.mpr h₂.le] using circleIntegral_sub_inv_eq hR (ne_of_gt h₂)
  linear_combination ((a + b * β₁) / (c * (β₁ - β₂))) * hI₁ -
    ((a + b * β₂) / (c * (β₁ - β₂))) * hI₂

private lemma circleIntegral_inv_lin_two_poles {c a b β₁ β₂ : ℂ} {R : ℝ}
    (hc : c ≠ 0) (hR : 0 < R) (hβ₁0 : β₁ ≠ 0) (h₁ : ‖β₁‖ < R) (h₂ : R < ‖β₂‖) :
    (2 * Real.pi * I : ℂ)⁻¹ *
        (∮ β in C(0, R), (c * (β - β₁) * (β - β₂))⁻¹ * (a + b * β⁻¹)) =
      b / (c * β₁ * β₂) + (a + b * β₁⁻¹) / (c * (β₁ - β₂)) := by
  have hβ₂0 : β₂ ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans hR h₂))
  have hne : β₁ - β₂ ≠ 0 := by intro h; rw [sub_eq_zero.mp h] at h₁; linarith
  have hcongr : Set.EqOn (fun β : ℂ => (c * (β - β₁) * (β - β₂))⁻¹ * (a + b * β⁻¹))
      (fun β : ℂ =>
        ((b / (c * β₁ * β₂)) * (β - 0)⁻¹ + ((a + b * β₁⁻¹) / (c * (β₁ - β₂))) * (β - β₁)⁻¹) -
          ((a + b * β₂⁻¹) / (c * (β₁ - β₂))) * (β - β₂)⁻¹) (Metric.sphere 0 R) := fun β hβ => by
    have hβ0 := ne_zero_of_mem_sphere hR hβ
    have hβ₁ := sub_ne_zero_of_mem_sphere hβ (ne_of_lt h₁)
    have hβ₂ := sub_ne_zero_of_mem_sphere hβ (ne_of_gt h₂)
    simp only [sub_zero]; field_simp [hc, hβ0, hβ₁, hβ₂, hβ₁0, hβ₂0, hne]; ring
  have h0lt : ‖(0 : ℂ)‖ < R := by simpa using hR
  have hi₀ := circleIntegrable_const_mul (b / (c * β₁ * β₂))
    (circleIntegrable_sub_inv_of_norm_ne hR (ne_of_lt h0lt))
  have hi₁ := circleIntegrable_const_mul ((a + b * β₁⁻¹) / (c * (β₁ - β₂)))
    (circleIntegrable_sub_inv_of_norm_ne hR (ne_of_lt h₁))
  have hi₂ := circleIntegrable_const_mul ((a + b * β₂⁻¹) / (c * (β₁ - β₂)))
    (circleIntegrable_sub_inv_of_norm_ne hR (ne_of_gt h₂))
  rw [circleIntegral.integral_congr hR.le hcongr,
    circleIntegral.integral_sub (circleIntegrable_add_fn hi₀ hi₁) hi₂,
    circleIntegral.integral_add hi₀ hi₁, circleIntegral.integral_const_mul,
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul]
  have hI₀ : (2 * Real.pi * I : ℂ)⁻¹ * (∮ β in C(0, R), (β - 0)⁻¹) = 1 := by
    simpa [hR] using circleIntegral_sub_inv_eq hR (ne_of_lt h0lt)
  have hI₁ : (2 * Real.pi * I : ℂ)⁻¹ * (∮ β in C(0, R), (β - β₁)⁻¹) = 1 := by
    simpa [h₁] using circleIntegral_sub_inv_eq hR (ne_of_lt h₁)
  have hI₂ : (2 * Real.pi * I : ℂ)⁻¹ * (∮ β in C(0, R), (β - β₂)⁻¹) = 0 := by
    simpa [not_lt.mpr h₂.le] using circleIntegral_sub_inv_eq hR (ne_of_gt h₂)
  linear_combination (b / (c * β₁ * β₂)) * hI₀ +
    ((a + b * β₁⁻¹) / (c * (β₁ - β₂))) * hI₁ - ((a + b * β₂⁻¹) / (c * (β₁ - β₂))) * hI₂

private lemma circleIntegral_two_poles_inv {β₁ β₂ : ℂ} {R : ℝ} (hR : 0 < R)
    (h₁ : ‖β₁‖ < R) (h₂ : R < ‖β₂‖) :
    (2 * Real.pi * I : ℂ)⁻¹ * (∮ β in C(0, R), ((β - β₁) * (β - β₂))⁻¹) = (β₁ - β₂)⁻¹ := by
  simpa using circleIntegral_lin_two_poles (c := 1) (a := 1) (b := 0) one_ne_zero hR h₁ h₂

private lemma circleIntegral_two_poles_mul {β₁ β₂ : ℂ} {R : ℝ} (hR : 0 < R)
    (h₁ : ‖β₁‖ < R) (h₂ : R < ‖β₂‖) :
    (2 * Real.pi * I : ℂ)⁻¹ * (∮ β in C(0, R), β * ((β - β₁) * (β - β₂))⁻¹) =
      β₁ / (β₁ - β₂) := by
  simpa [mul_comm] using
    circleIntegral_lin_two_poles (c := 1) (a := 0) (b := 1) one_ne_zero hR h₁ h₂

private lemma circleIntegral_zero_two_poles_inv {β₁ β₂ : ℂ} {R : ℝ} (hR : 0 < R)
    (hβ₁0 : β₁ ≠ 0) (h₁ : ‖β₁‖ < R) (h₂ : R < ‖β₂‖) :
    (2 * Real.pi * I : ℂ)⁻¹ * (∮ β in C(0, R), (β * (β - β₁) * (β - β₂))⁻¹) =
      (β₁ * β₂)⁻¹ + (β₁ * (β₁ - β₂))⁻¹ := by
  have h := circleIntegral_inv_lin_two_poles (c := 1) (a := 0) (b := 1) one_ne_zero hR hβ₁0 h₁ h₂
  have hcongr : Set.EqOn (fun β : ℂ => (β * (β - β₁) * (β - β₂))⁻¹)
      (fun β : ℂ => (1 * (β - β₁) * (β - β₂))⁻¹ * (0 + 1 * β⁻¹)) (Metric.sphere 0 R) :=
    fun _ _ => by simp only [one_mul, zero_add, mul_assoc, mul_inv]; ring
  rw [circleIntegral.integral_congr hR.le hcongr, h]
  simp only [one_mul, zero_add, div_eq_mul_inv, mul_inv]

private lemma quadratic_factor_of_roots (a b c : ℂ) {β₁ β₂ : ℂ} (hne : β₁ ≠ β₂)
    (h₁ : a * β₁ ^ 2 + b * β₁ + c = 0) (h₂ : a * β₂ ^ 2 + b * β₂ + c = 0) (β : ℂ) :
    a * β ^ 2 + b * β + c = a * (β - β₁) * (β - β₂) := by
  have hb : b = -a * (β₁ + β₂) := by
    have hsub : (β₁ - β₂) * (a * (β₁ + β₂) + b) = 0 := by linear_combination h₁ - h₂
    linear_combination (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  have hc : c = a * β₁ * β₂ := by linear_combination h₁ - β₁ * hb
  rw [hb, hc]; ring

private lemma inv_fin_two_entries (a b c d : ℂ) :
    (!![a, b; c, d]⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = (a * d - b * c)⁻¹ • !![d, -b; -c, a] := by
  have hM : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ).det = a * d - b * c := by
    simp [Matrix.det_fin_two]
  rw [Matrix.inv_def, hM, Ring.inverse_eq_inv', Matrix.adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma edgeMatrixOne_eq_of_eqOn {H : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {E : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (f₀₀ f₀₁ f₁₀ f₁₁ : ℂ → ℂ) {v₀₀ v₀₁ v₁₀ v₁₁ : ℂ}
    (heq : ∀ β ∈ Metric.sphere (0 : ℂ) R, β⁻¹ • (H β - E • 1)⁻¹ = !![f₀₀ β, f₀₁ β; f₁₀ β, f₁₁ β])
    (h₀₀ : (2 * Real.pi * I : ℂ)⁻¹ * (∮ β in C(0, R), f₀₀ β) = v₀₀)
    (h₀₁ : (2 * Real.pi * I : ℂ)⁻¹ * (∮ β in C(0, R), f₀₁ β) = v₀₁)
    (h₁₀ : (2 * Real.pi * I : ℂ)⁻¹ * (∮ β in C(0, R), f₁₀ β) = v₁₀)
    (h₁₁ : (2 * Real.pi * I : ℂ)⁻¹ * (∮ β in C(0, R), f₁₁ β) = v₁₁) :
    edgeMatrixOne 2 H E R = !![v₀₀, v₀₁; v₁₀, v₁₁] := by
  ext i j; rw [edgeMatrixOne_apply]
  have hc : Set.EqOn (fun β : ℂ => β⁻¹ * (H β - E • 1)⁻¹ i j)
      (fun β : ℂ => (!![f₀₀ β, f₀₁ β; f₁₀ β, f₁₁ β] : Matrix (Fin 2) (Fin 2) ℂ) i j)
      (Metric.sphere 0 R) := fun β hβ => by
    simpa [Matrix.smul_apply, smul_eq_mul] using congr_arg (fun M => M i j) (heq β hβ)
  rw [circleIntegral.integral_congr hR hc]; fin_cases i <;> fin_cases j <;> assumption

private lemma edgeMatrixOne_twoBand_caseI {H : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {E d₀ d₁ a₁ b₁ a₂ b₂ β₁ β₂ : ℂ} {R : ℝ}
    (hH : ∀ β, H β - E • 1 = !![d₀, a₁ + b₁ * β⁻¹; a₂ + b₂ * β, d₁])
    (hc : a₁ * b₂ ≠ 0) (hβ₁pos : 0 < ‖β₁‖) (h₁R : ‖β₁‖ < R) (hR₂ : R < ‖β₂‖)
    (hdet₁ : (H β₁ - E • 1).det = 0) (hdet₂ : (H β₂ - E • 1).det = 0) :
    edgeMatrixOne 2 H E R =
      !![-d₁ / (a₁ * b₂ * (β₁ - β₂)),
         b₁ / (a₁ * b₂ * β₁ * β₂) + (a₁ + b₁ * β₁⁻¹) / (a₁ * b₂ * (β₁ - β₂));
         (a₂ + b₂ * β₁) / (a₁ * b₂ * (β₁ - β₂)), -d₀ / (a₁ * b₂ * (β₁ - β₂))] := by
  have hR : 0 < R := lt_trans hβ₁pos h₁R
  have hβ₁0 : β₁ ≠ 0 := norm_ne_zero_iff.mp hβ₁pos.ne'
  have hβ₂0 : β₂ ≠ 0 := norm_ne_zero_iff.mp (lt_trans hR hR₂).ne'
  have hne : β₁ ≠ β₂ := by intro h; subst h; linarith
  have hq : ∀ β, β ≠ 0 → β * (H β - E • 1).det =
      -(a₁ * b₂) * β ^ 2 + (d₀ * d₁ - a₁ * a₂ - b₁ * b₂) * β - a₂ * b₁ := fun β hβ0 => by
    rw [hH, Matrix.det_fin_two]; simp; field_simp [hβ0]; ring
  have hq₁ : -(a₁ * b₂) * β₁ ^ 2 + (d₀ * d₁ - a₁ * a₂ - b₁ * b₂) * β₁ + (-(a₂ * b₁)) = 0 := by
    linear_combination -(hq β₁ hβ₁0) + β₁ * hdet₁
  have hq₂ : -(a₁ * b₂) * β₂ ^ 2 + (d₀ * d₁ - a₁ * a₂ - b₁ * b₂) * β₂ + (-(a₂ * b₁)) = 0 := by
    linear_combination -(hq β₂ hβ₂0) + β₂ * hdet₂
  refine edgeMatrixOne_eq_of_eqOn hR.le
    (fun β => (a₁ * b₂ * (β - β₁) * (β - β₂))⁻¹ * (-d₁))
    (fun β => (a₁ * b₂ * (β - β₁) * (β - β₂))⁻¹ * (a₁ + b₁ * β⁻¹))
    (fun β => (a₁ * b₂ * (β - β₁) * (β - β₂))⁻¹ * (a₂ + b₂ * β))
    (fun β => (a₁ * b₂ * (β - β₁) * (β - β₂))⁻¹ * (-d₀)) (fun β hβ => ?_)
    (by simpa only [zero_mul, add_zero] using
      circleIntegral_lin_two_poles (c := a₁ * b₂) (a := -d₁) (b := 0) hc hR h₁R hR₂)
    (circleIntegral_inv_lin_two_poles hc hR hβ₁0 h₁R hR₂)
    (circleIntegral_lin_two_poles hc hR h₁R hR₂)
    (by simpa only [zero_mul, add_zero] using
      circleIntegral_lin_two_poles (c := a₁ * b₂) (a := -d₀) (b := 0) hc hR h₁R hR₂)
  have hβ0 := ne_zero_of_mem_sphere hR hβ
  have hβ₁ := sub_ne_zero_of_mem_sphere hβ (ne_of_lt h₁R)
  have hβ₂ := sub_ne_zero_of_mem_sphere hβ (ne_of_gt hR₂)
  have hdet : d₀ * d₁ - (a₁ + b₁ * β⁻¹) * (a₂ + b₂ * β) =
      -(a₁ * b₂) * β⁻¹ * (β - β₁) * (β - β₂) := by
    have hmul : β * (d₀ * d₁ - (a₁ + b₁ * β⁻¹) * (a₂ + b₂ * β)) =
        -(a₁ * b₂) * (β - β₁) * (β - β₂) := by
      have h1 : β * (H β - E • 1).det = β * (d₀ * d₁ - (a₁ + b₁ * β⁻¹) * (a₂ + b₂ * β)) := by
        rw [hH, Matrix.det_fin_two]; simp
      linear_combination -h1 + hq β hβ0 + quadratic_factor_of_roots (-(a₁ * b₂))
        (d₀ * d₁ - a₁ * a₂ - b₁ * b₂) (-(a₂ * b₁)) hne hq₁ hq₂ β
    have hinv := congr_arg (β⁻¹ * ·) hmul
    field_simp [hβ0] at hinv ⊢; linear_combination hinv
  have hsc : β⁻¹ * (-(a₁ * b₂) * β⁻¹ * (β - β₁) * (β - β₂))⁻¹ =
      -(a₁ * b₂ * (β - β₁) * (β - β₂))⁻¹ := by field_simp [hc, hβ0, hβ₁, hβ₂]
  rw [hH, inv_fin_two_entries, hdet, smul_smul, hsc]
  ext i j; fin_cases i <;> fin_cases j <;> simp
  · ring
  · ring

private lemma edgeMatrixOne_twoBand_caseI_det {H : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {E d₀ d₁ a₁ b₁ a₂ b₂ β₁ β₂ : ℂ} {R : ℝ}
    (hH : ∀ β, H β - E • 1 = !![d₀, a₁ + b₁ * β⁻¹; a₂ + b₂ * β, d₁])
    (hc : a₁ * b₂ ≠ 0) (hβ₁pos : 0 < ‖β₁‖) (h₁R : ‖β₁‖ < R) (hR₂ : R < ‖β₂‖)
    (hdet₁ : (H β₁ - E • 1).det = 0) (hdet₂ : (H β₂ - E • 1).det = 0) :
    (edgeMatrixOne 2 H E R).det =
      -b₁ * (a₂ + b₂ * β₁) / ((a₁ * b₂) ^ 2 * β₁ * β₂ * (β₁ - β₂)) := by
  have ha₁ : a₁ ≠ 0 := (mul_ne_zero_iff.mp hc).1
  have hb₂ : b₂ ≠ 0 := (mul_ne_zero_iff.mp hc).2
  have hβ₁0 : β₁ ≠ 0 := norm_ne_zero_iff.mp hβ₁pos.ne'
  have hβ₂0 : β₂ ≠ 0 := norm_ne_zero_iff.mp (lt_trans (lt_trans hβ₁pos h₁R) hR₂).ne'
  have hne : β₁ - β₂ ≠ 0 := by intro h; rw [sub_eq_zero.mp h] at h₁R; linarith
  have hE : β₁ * (d₀ * d₁) - (a₁ * β₁ + b₁) * (a₂ + b₂ * β₁) = 0 := by
    have h0 : β₁ * (H β₁ - E • 1).det = 0 := by rw [hdet₁, mul_zero]
    rw [hH, Matrix.det_fin_two] at h0; simp only [Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0
    have h1 : β₁ * (a₁ + b₁ * β₁⁻¹) = a₁ * β₁ + b₁ := by field_simp [hβ₁0]
    linear_combination h0 + (a₂ + b₂ * β₁) * h1
  rw [edgeMatrixOne_twoBand_caseI hH hc hβ₁pos h₁R hR₂ hdet₁ hdet₂, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  field_simp [ha₁, hb₂, hβ₁0, hβ₂0, hne]; linear_combination β₂ * hE

private lemma edgeMatrixOne_twoBand_caseII {H : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {E d₀ d₁ a₁ b₂ β₁ β₂ d : ℂ} {R : ℝ}
    (ha₁ : a₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hβ₂0 : β₂ ≠ 0) (hdiag0 : d₀ * d₁ = 0)
    (hR : 0 < R) (h₁ne : ‖β₁‖ ≠ R) (h₂ne : ‖β₂‖ ≠ R)
    (hH : ∀ β ≠ 0, H β - E • 1 = !![d₀, a₁ * β⁻¹ * (β - β₁); b₂ * (β - β₂), d₁])
    (hI0 : (2 * Real.pi * I : ℂ)⁻¹ * (∮ β in C(0, R), ((β - β₁) * (β - β₂))⁻¹) = d⁻¹) :
    edgeMatrixOne 2 H E R =
      !![-d₁ / (a₁ * b₂ * d), if ‖β₂‖ < R then 0 else -(b₂ * β₂)⁻¹;
         if ‖β₁‖ < R then a₁⁻¹ else 0, -d₀ / (a₁ * b₂ * d)] := by
  refine edgeMatrixOne_eq_of_eqOn hR.le
    (fun β => (-d₁) / (a₁ * b₂) * ((β - β₁) * (β - β₂))⁻¹)
    (fun β => b₂⁻¹ * (β * (β - β₂))⁻¹) (fun β => a₁⁻¹ * (β - β₁)⁻¹)
    (fun β => (-d₀) / (a₁ * b₂) * ((β - β₁) * (β - β₂))⁻¹) (fun β hβ => ?_) ?_ ?_ ?_ ?_
  · have hβ0 := ne_zero_of_mem_sphere hR hβ
    have hβ₁ := sub_ne_zero_of_mem_sphere hβ h₁ne
    have hβ₂ := sub_ne_zero_of_mem_sphere hβ h₂ne
    have hdet : d₀ * d₁ - a₁ * β⁻¹ * (β - β₁) * (b₂ * (β - β₂)) =
        -(a₁ * b₂) * β⁻¹ * (β - β₁) * (β - β₂) := by rw [hdiag0]; ring
    have hsc : β⁻¹ * (-(a₁ * b₂) * β⁻¹ * (β - β₁) * (β - β₂))⁻¹ =
        -(a₁ * b₂ * (β - β₁) * (β - β₂))⁻¹ := by field_simp [ha₁, hb₂, hβ0, hβ₁, hβ₂]
    rw [hH β hβ0, inv_fin_two_entries, hdet, smul_smul, hsc]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;>
      field_simp [ha₁, hb₂, hβ0, hβ₁, hβ₂]
  · rw [circleIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi * I : ℂ)⁻¹,
      mul_assoc, hI0]; simp only [div_eq_mul_inv, mul_inv]; ring
  · rw [circleIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi * I : ℂ)⁻¹ b₂⁻¹,
      mul_assoc, circleIntegral_inv_mul_sub_inv_eq hR hβ₂0 h₂ne]; split_ifs <;> simp [mul_comm]
  · rw [circleIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi * I : ℂ)⁻¹ a₁⁻¹,
      mul_assoc, circleIntegral_sub_inv_eq hR h₁ne]; split_ifs <;> simp
  · rw [circleIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi * I : ℂ)⁻¹,
      mul_assoc, hI0]; simp only [div_eq_mul_inv, mul_inv]; ring

/-! ### Part A: Non-Hermitian SSH Model -/

/-- Non-Hermitian SSH Bloch Hamiltonian with intracell hopping `t₁`, intercell hopping `t₂`,
and nonreciprocity parameter `γ`. -/
noncomputable def sshHam (t₁ t₂ γ β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (t₁ + t₂ / 2 * (β + β⁻¹)) • pauliX +
    (t₂ / (2 * I) * (β - β⁻¹) + I * (γ / 2)) • pauliY

/-- Explicit `2 × 2` matrix entries of `sshHam`. -/
theorem sshHam_eq (t₁ t₂ γ β : ℂ) :
    sshHam t₁ t₂ γ β = !![0, t₁ + γ / 2 + t₂ * β⁻¹; t₁ - γ / 2 + t₂ * β, 0] := by
  have h1 : t₂ / (2 * I) * (-I) = -(t₂ / 2) := by field_simp [I_ne_zero]
  have h2 : t₂ / (2 * I) * I = t₂ / 2 := by field_simp [I_ne_zero]
  ext i j; fin_cases i <;> fin_cases j <;> simp [sshHam, pauliX_eq, pauliY_eq]
  · linear_combination (β - β⁻¹) * h1 - (γ / 2) * I_mul_I
  · linear_combination (β - β⁻¹) * h2 + (γ / 2) * I_mul_I

/-- Characteristic polynomial identity for `sshHam`. -/
theorem sshHam_det_sub (t₁ t₂ γ E β : ℂ) :
    (sshHam t₁ t₂ γ β - E • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      E ^ 2 - (t₁ - γ / 2 + t₂ * β) * (t₁ + γ / 2 + t₂ * β⁻¹) := by
  rw [sshHam_eq]; simp [Matrix.det_fin_two]; ring

/-- Factorization of `det (sshHam t₁ t₂ γ β - E I)` in terms of distinct roots `β₁, β₂` of the
associated quadratic polynomial. -/
theorem sshHam_det_factor {t₁ t₂ γ E β₁ β₂ β : ℂ} (hne : β₁ ≠ β₂) (hβ : β ≠ 0)
    (h₁ : -(t₂ * (t₁ + γ / 2)) * β₁ ^ 2 + (E ^ 2 - t₁ ^ 2 + γ ^ 2 / 4 - t₂ ^ 2) * β₁ -
      t₂ * (t₁ - γ / 2) = 0)
    (h₂ : -(t₂ * (t₁ + γ / 2)) * β₂ ^ 2 + (E ^ 2 - t₁ ^ 2 + γ ^ 2 / 4 - t₂ ^ 2) * β₂ -
      t₂ * (t₁ - γ / 2) = 0) :
    (sshHam t₁ t₂ γ β - E • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      -t₂ * (t₁ + γ / 2) * β⁻¹ * (β - β₁) * (β - β₂) := by
  have hq := quadratic_factor_of_roots (-(t₂ * (t₁ + γ / 2)))
    (E ^ 2 - t₁ ^ 2 + γ ^ 2 / 4 - t₂ ^ 2) (-(t₂ * (t₁ - γ / 2))) hne
    (by linear_combination h₁) (by linear_combination h₂) β
  have hmul : β * (sshHam t₁ t₂ γ β - E • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      -(t₂ * (t₁ + γ / 2)) * (β - β₁) * (β - β₂) := by
    rw [sshHam_det_sub]; have h0 : β * (E ^ 2 - (t₁ - γ / 2 + t₂ * β) * (t₁ + γ / 2 + t₂ * β⁻¹)) =
      -(t₂ * (t₁ + γ / 2)) * β ^ 2 + (E ^ 2 - t₁ ^ 2 + γ ^ 2 / 4 - t₂ ^ 2) * β -
        t₂ * (t₁ - γ / 2) := by field_simp [hβ]; ring
    linear_combination h0 + hq
  have hinv := congr_arg (β⁻¹ * ·) hmul
  field_simp [hβ] at hinv ⊢; linear_combination hinv

private lemma sshHam_sub_eq (t₁ t₂ γ E β : ℂ) :
    sshHam t₁ t₂ γ β - E • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      !![-E, t₁ + γ / 2 + t₂ * β⁻¹; t₁ - γ / 2 + t₂ * β, -E] := by
  rw [sshHam_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Exact entries of the edge matrix for `sshHam` in Case I (`E ≠ 0`, `0 < |β₁| < R < |β₂|`). -/
theorem ssh_caseI_entries {t₁ t₂ γ E β₁ β₂ : ℂ} {R : ℝ}
    (ht₂ : t₂ ≠ 0) (ht₁p : t₁ + γ / 2 ≠ 0)
    (hβ₁pos : 0 < ‖β₁‖) (h₁R : ‖β₁‖ < R) (hR₂ : R < ‖β₂‖)
    (hdet₁ : (sshHam t₁ t₂ γ β₁ - E • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0)
    (hdet₂ : (sshHam t₁ t₂ γ β₂ - E • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0) :
    edgeMatrixOne 2 (sshHam t₁ t₂ γ) E R =
      (t₂ * (t₁ + γ / 2))⁻¹ •
        !![E / (β₁ - β₂), t₂ / (β₁ * β₂) + (t₁ + γ / 2 + t₂ * β₁⁻¹) / (β₁ - β₂);
           (t₁ - γ / 2 + t₂ * β₁) / (β₁ - β₂), E / (β₁ - β₂)] := by
  have hβ₁0 : β₁ ≠ 0 := norm_ne_zero_iff.mp hβ₁pos.ne'
  have hβ₂0 : β₂ ≠ 0 := norm_ne_zero_iff.mp (lt_trans (lt_trans hβ₁pos h₁R) hR₂).ne'
  have hne : β₁ - β₂ ≠ 0 := by intro h; rw [sub_eq_zero.mp h] at h₁R; linarith
  rw [edgeMatrixOne_twoBand_caseI (sshHam_sub_eq t₁ t₂ γ E)
    (mul_ne_zero ht₁p ht₂) hβ₁pos h₁R hR₂ hdet₁ hdet₂]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [ht₂, ht₁p, hβ₁0, hβ₂0, hne]

/-- Exact determinant of the edge matrix for `sshHam` in Case I. -/
theorem ssh_caseI_det {t₁ t₂ γ E β₁ β₂ : ℂ} {R : ℝ}
    (ht₂ : t₂ ≠ 0) (ht₁p : t₁ + γ / 2 ≠ 0)
    (hβ₁pos : 0 < ‖β₁‖) (h₁R : ‖β₁‖ < R) (hR₂ : R < ‖β₂‖)
    (hdet₁ : (sshHam t₁ t₂ γ β₁ - E • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0)
    (hdet₂ : (sshHam t₁ t₂ γ β₂ - E • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0) :
    (edgeMatrixOne 2 (sshHam t₁ t₂ γ) E R).det =
      -(t₂ * (t₁ - γ / 2 + t₂ * β₁)) /
        ((t₂ * (t₁ + γ / 2)) ^ 2 * β₁ * β₂ * (β₁ - β₂)) := by
  rw [edgeMatrixOne_twoBand_caseI_det (sshHam_sub_eq t₁ t₂ γ E)
    (mul_ne_zero ht₁p ht₂) hβ₁pos h₁R hR₂ hdet₁ hdet₂]; ring

/-- In the non-Hermitian SSH model, no nonzero energy `E ≠ 0` outside the spectral graph can be
an isolated edge mode (`det M_edge ≠ 0`). -/
theorem ssh_caseI_det_ne_zero {t₁ t₂ γ E β₁ β₂ : ℂ} {R : ℝ}
    (ht₂ : t₂ ≠ 0) (ht₁p : t₁ + γ / 2 ≠ 0) (hE : E ≠ 0)
    (hβ₁pos : 0 < ‖β₁‖) (h₁R : ‖β₁‖ < R) (hR₂ : R < ‖β₂‖)
    (hdet₁ : (sshHam t₁ t₂ γ β₁ - E • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0)
    (hdet₂ : (sshHam t₁ t₂ γ β₂ - E • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0) :
    (edgeMatrixOne 2 (sshHam t₁ t₂ γ) E R).det ≠ 0 := by
  rw [ssh_caseI_det ht₂ ht₁p hβ₁pos h₁R hR₂ hdet₁ hdet₂]
  have hβ₁0 : β₁ ≠ 0 := norm_ne_zero_iff.mp hβ₁pos.ne'
  have hβ₂0 : β₂ ≠ 0 := norm_ne_zero_iff.mp (lt_trans (lt_trans hβ₁pos h₁R) hR₂).ne'
  have hne : β₁ - β₂ ≠ 0 := by intro h; rw [sub_eq_zero.mp h] at h₁R; linarith
  have hfac : t₁ - γ / 2 + t₂ * β₁ ≠ 0 := fun h => by
    rw [sshHam_det_sub, h, zero_mul, sub_zero] at hdet₁; exact hE (sq_eq_zero_iff.mp hdet₁)
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ht₂ hfac))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero ht₂ ht₁p)) hβ₁0) hβ₂0) hne)

private lemma ssh_caseII_entries_general {t₁ t₂ γ : ℂ} {R : ℝ}
    (ht₂ : t₂ ≠ 0) (ht₁p : t₁ + γ / 2 ≠ 0) (ht₁m : t₁ - γ / 2 ≠ 0)
    (hR : 0 < R) (h₁ne : ‖-t₂ / (t₁ + γ / 2)‖ ≠ R) (h₂ne : ‖-(t₁ - γ / 2) / t₂‖ ≠ R) :
    edgeMatrixOne 2 (sshHam t₁ t₂ γ) 0 R =
      !![0, if ‖-(t₁ - γ / 2) / t₂‖ < R then 0 else -(t₂ * (-(t₁ - γ / 2) / t₂))⁻¹;
         if ‖-t₂ / (t₁ + γ / 2)‖ < R then (t₁ + γ / 2)⁻¹ else 0, 0] := by
  have hβ₂0 : -(t₁ - γ / 2) / t₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr ht₁m) ht₂
  have h2 : t₁ * 2 + γ ≠ 0 := fun h => ht₁p (by linear_combination h / 2)
  have hH : ∀ β ≠ 0, sshHam t₁ t₂ γ β - (0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      !![0, (t₁ + γ / 2) * β⁻¹ * (β - (-t₂ / (t₁ + γ / 2)));
         t₂ * (β - (-(t₁ - γ / 2) / t₂)), 0] := fun β hβ0 => by
    rw [sshHam_eq, zero_smul, sub_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp
    · field_simp [ht₁p, h2, hβ0]; ring
    · field_simp [ht₂]; ring
  set val := (2 * Real.pi * I : ℂ)⁻¹ *
    (∮ β in C(0, R), ((β - (-t₂ / (t₁ + γ / 2))) * (β - (-(t₁ - γ / 2) / t₂)))⁻¹)
  rw [edgeMatrixOne_twoBand_caseII (d₀ := 0) (d₁ := 0) (d := val⁻¹) ht₁p ht₂ hβ₂0 (mul_zero 0)
    hR h₁ne h₂ne hH (inv_inv val).symm]; simp only [neg_zero, zero_div]

/-- Exact edge matrix for `sshHam` at `E = 0` when `|β₁| < R < |β₂|` (trivial phase). -/
theorem ssh_caseII_entries_lt {t₁ t₂ γ : ℂ} {R : ℝ}
    (ht₂ : t₂ ≠ 0) (ht₁p : t₁ + γ / 2 ≠ 0) (ht₁m : t₁ - γ / 2 ≠ 0)
    (h₁R : ‖-t₂ / (t₁ + γ / 2)‖ < R) (hR₂ : R < ‖-(t₁ - γ / 2) / t₂‖) :
    edgeMatrixOne 2 (sshHam t₁ t₂ γ) 0 R =
      !![0, -(t₂ * (-(t₁ - γ / 2) / t₂))⁻¹; (t₁ + γ / 2)⁻¹, 0] := by
  rw [ssh_caseII_entries_general ht₂ ht₁p ht₁m (lt_of_le_of_lt (norm_nonneg _) h₁R)
      (ne_of_lt h₁R) (ne_of_gt hR₂),
    ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hR₂.le)),
    ite_eq_left_iff.mpr (fun h => absurd h₁R h)]

/-- Exact edge matrix for `sshHam` at `E = 0` when `|β₂| < R < |β₁|` (topological phase):
the entire edge matrix vanishes. -/
theorem ssh_caseII_entries_gt {t₁ t₂ γ : ℂ} {R : ℝ}
    (ht₂ : t₂ ≠ 0) (ht₁p : t₁ + γ / 2 ≠ 0) (ht₁m : t₁ - γ / 2 ≠ 0)
    (h₂R : ‖-(t₁ - γ / 2) / t₂‖ < R) (hR₁ : R < ‖-t₂ / (t₁ + γ / 2)‖) :
    edgeMatrixOne 2 (sshHam t₁ t₂ γ) 0 R = 0 := by
  rw [ssh_caseII_entries_general ht₂ ht₁p ht₁m (lt_of_le_of_lt (norm_nonneg _) h₂R)
      (ne_of_gt hR₁) (ne_of_lt h₂R),
    ite_eq_left_iff.mpr (fun h => absurd h₂R h),
    ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hR₁.le))]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Zero-mode criterion for the non-Hermitian SSH model: for `R` strictly between the two
root moduli, `det M_edge(0) = 0 ↔ ‖t₁² - γ²/4‖ < ‖t₂‖²`. -/
theorem ssh_zero_mode_iff {t₁ t₂ γ : ℂ} {R : ℝ}
    (ht₂ : t₂ ≠ 0) (ht₁p : t₁ + γ / 2 ≠ 0) (ht₁m : t₁ - γ / 2 ≠ 0)
    (hne : ‖-t₂ / (t₁ + γ / 2)‖ ≠ ‖-(t₁ - γ / 2) / t₂‖)
    (hR : min ‖-t₂ / (t₁ + γ / 2)‖ ‖-(t₁ - γ / 2) / t₂‖ < R ∧
      R < max ‖-t₂ / (t₁ + γ / 2)‖ ‖-(t₁ - γ / 2) / t₂‖) :
    (edgeMatrixOne 2 (sshHam t₁ t₂ γ) 0 R).det = 0 ↔ ‖t₁ ^ 2 - γ ^ 2 / 4‖ < ‖t₂‖ ^ 2 := by
  have hnorm_iff : ‖-(t₁ - γ / 2) / t₂‖ < ‖-t₂ / (t₁ + γ / 2)‖ ↔
      ‖t₁ ^ 2 - γ ^ 2 / 4‖ < ‖t₂‖ ^ 2 := by
    rw [norm_div, norm_div, norm_neg, norm_neg,
      div_lt_div_iff₀ (norm_pos_iff.mpr ht₂) (norm_pos_iff.mpr ht₁p), ← sq, ← norm_mul,
      show (t₁ - γ / 2) * (t₁ + γ / 2) = t₁ ^ 2 - γ ^ 2 / 4 by ring]
  rw [← hnorm_iff]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hR
    rw [ssh_caseII_entries_lt ht₂ ht₁p ht₁m hR.1 hR.2, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, zero_sub, neg_mul, neg_neg]
    have hdet_ne : (t₂ * (-(t₁ - γ / 2) / t₂))⁻¹ * (t₁ + γ / 2)⁻¹ ≠ 0 :=
      mul_ne_zero (inv_ne_zero (mul_ne_zero ht₂ (div_ne_zero (neg_ne_zero.mpr ht₁m) ht₂)))
        (inv_ne_zero ht₁p)
    exact ⟨fun h => absurd h hdet_ne, fun h => absurd h (not_lt.mpr hlt.le)⟩
  · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hR
    rw [ssh_caseII_entries_gt ht₂ ht₁p ht₁m hR.1 hR.2, Matrix.det_zero]
    exact ⟨fun _ => hgt, fun _ => rfl⟩

/-- Real-parameter specialization of the non-Hermitian SSH zero-mode criterion:
`det M_edge(0) = 0 ↔ |t₁² - γ²/4| < t₂²`. -/
theorem ssh_zero_mode_iff_real {t₁ t₂ γ : ℝ} {R : ℝ}
    (ht₂ : t₂ ≠ 0) (ht₁p : t₁ + γ / 2 ≠ 0) (ht₁m : t₁ - γ / 2 ≠ 0)
    (hne : ‖-(t₂ : ℂ) / ((t₁ : ℂ) + (γ : ℂ) / 2)‖ ≠ ‖-((t₁ : ℂ) - (γ : ℂ) / 2) / (t₂ : ℂ)‖)
    (hR : min ‖-(t₂ : ℂ) / ((t₁ : ℂ) + (γ : ℂ) / 2)‖
        ‖-((t₁ : ℂ) - (γ : ℂ) / 2) / (t₂ : ℂ)‖ < R ∧
      R < max ‖-(t₂ : ℂ) / ((t₁ : ℂ) + (γ : ℂ) / 2)‖
        ‖-((t₁ : ℂ) - (γ : ℂ) / 2) / (t₂ : ℂ)‖) :
    (edgeMatrixOne 2 (sshHam (t₁ : ℂ) (t₂ : ℂ) (γ : ℂ)) 0 R).det = 0 ↔
      |t₁ ^ 2 - γ ^ 2 / 4| < t₂ ^ 2 := by
  rw [ssh_zero_mode_iff (ofReal_ne_zero.mpr ht₂) (by exact_mod_cast ht₁p)
      (by exact_mod_cast ht₁m) hne hR,
    show (t₁ : ℂ) ^ 2 - (γ : ℂ) ^ 2 / 4 = ((t₁ ^ 2 - γ ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]

/-! ### Part B: Topological Model with Non-Zero Complex Edge Modes -/

/-- Chiral-symmetry-breaking two-band Bloch Hamiltonian supporting nonzero complex isolated
edge modes at `E = t₁ ± i (g + t₂)`. -/
noncomputable def nonzeroEdgeHam (t₁ t₂ g u v β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  t₁ • pauli0 + (u + v / 2 * (β + β⁻¹)) • pauliX +
    (v / (2 * I) * (β - β⁻¹)) • pauliY + (I * (g + t₂)) • pauliZ

/-- Explicit `2 × 2` matrix entries of `nonzeroEdgeHam`. -/
theorem nonzeroEdgeHam_eq (t₁ t₂ g u v β : ℂ) :
    nonzeroEdgeHam t₁ t₂ g u v β =
      !![t₁ + I * (g + t₂), u + v * β⁻¹; u + v * β, t₁ - I * (g + t₂)] := by
  have h1 : v / (2 * I) * (-I) = -(v / 2) := by field_simp [I_ne_zero]
  have h2 : v / (2 * I) * I = v / 2 := by field_simp [I_ne_zero]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [nonzeroEdgeHam, pauli0_eq, pauliX_eq, pauliY_eq, pauliZ_eq]
  · linear_combination (β - β⁻¹) * h1
  · linear_combination (β - β⁻¹) * h2
  · ring

/-- Characteristic polynomial identity for `nonzeroEdgeHam`. -/
theorem nonzeroEdgeHam_det_sub (t₁ t₂ g u v E β : ℂ) :
    (nonzeroEdgeHam t₁ t₂ g u v β - E • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      (t₁ + I * (g + t₂) - E) * (t₁ - I * (g + t₂) - E) -
        (u + v * β⁻¹) * (u + v * β) := by
  rw [nonzeroEdgeHam_eq]; simp [Matrix.det_fin_two]

/-- Factorization of `det (nonzeroEdgeHam t₁ t₂ g u v β - E I)` in terms of distinct roots
`β₁, β₂` of the associated quadratic polynomial. -/
theorem nonzeroEdgeHam_det_factor {t₁ t₂ g u v E β₁ β₂ β : ℂ} (hne : β₁ ≠ β₂) (hβ : β ≠ 0)
    (h₁ : -(u * v) * β₁ ^ 2 +
      ((t₁ + I * (g + t₂) - E) * (t₁ - I * (g + t₂) - E) - u ^ 2 - v ^ 2) * β₁ - u * v = 0)
    (h₂ : -(u * v) * β₂ ^ 2 +
      ((t₁ + I * (g + t₂) - E) * (t₁ - I * (g + t₂) - E) - u ^ 2 - v ^ 2) * β₂ - u * v = 0) :
    (nonzeroEdgeHam t₁ t₂ g u v β - E • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      -(u * v) * β⁻¹ * (β - β₁) * (β - β₂) := by
  have hq := quadratic_factor_of_roots (-(u * v))
    ((t₁ + I * (g + t₂) - E) * (t₁ - I * (g + t₂) - E) - u ^ 2 - v ^ 2) (-(u * v)) hne
    (by linear_combination h₁) (by linear_combination h₂) β
  have hmul : β * (nonzeroEdgeHam t₁ t₂ g u v β - E • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      -(u * v) * (β - β₁) * (β - β₂) := by
    rw [nonzeroEdgeHam_det_sub]
    have h0 : β * ((t₁ + I * (g + t₂) - E) * (t₁ - I * (g + t₂) - E) -
        (u + v * β⁻¹) * (u + v * β)) = -(u * v) * β ^ 2 +
        ((t₁ + I * (g + t₂) - E) * (t₁ - I * (g + t₂) - E) - u ^ 2 - v ^ 2) * β - u * v := by
      field_simp [hβ]; ring
    linear_combination h0 + hq
  have hinv := congr_arg (β⁻¹ * ·) hmul
  field_simp [hβ] at hinv ⊢; linear_combination hinv

private lemma nonzeroEdgeHam_sub_eq (t₁ t₂ g u v E β : ℂ) :
    nonzeroEdgeHam t₁ t₂ g u v β - E • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      !![t₁ + I * (g + t₂) - E, u + v * β⁻¹; u + v * β, t₁ - I * (g + t₂) - E] := by
  rw [nonzeroEdgeHam_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Exact entries of the edge matrix for `nonzeroEdgeHam` in Case I
(`E ≠ t₁ ± i (g + t₂)`, `0 < |β₁| < R < |β₂|`). -/
theorem nonzeroEdge_caseI_entries {t₁ t₂ g u v E β₁ β₂ : ℂ} {R : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hβ₁pos : 0 < ‖β₁‖) (h₁R : ‖β₁‖ < R) (hR₂ : R < ‖β₂‖)
    (hdet₁ : (nonzeroEdgeHam t₁ t₂ g u v β₁ - E • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0)
    (hdet₂ : (nonzeroEdgeHam t₁ t₂ g u v β₂ - E • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0) :
    edgeMatrixOne 2 (nonzeroEdgeHam t₁ t₂ g u v) E R =
      !![(E - t₁ + I * (g + t₂)) / (u * v * (β₁ - β₂)),
         v / (u * v * β₁ * β₂) + (u + v * β₁⁻¹) / (u * v * (β₁ - β₂));
         (u + v * β₁) / (u * v * (β₁ - β₂)),
         (E - t₁ - I * (g + t₂)) / (u * v * (β₁ - β₂))] := by
  rw [edgeMatrixOne_twoBand_caseI (nonzeroEdgeHam_sub_eq t₁ t₂ g u v E)
    (mul_ne_zero hu hv) hβ₁pos h₁R hR₂ hdet₁ hdet₂]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Exact determinant of the edge matrix for `nonzeroEdgeHam` in Case I. -/
theorem nonzeroEdge_caseI_det {t₁ t₂ g u v E β₁ β₂ : ℂ} {R : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hβ₁pos : 0 < ‖β₁‖) (h₁R : ‖β₁‖ < R) (hR₂ : R < ‖β₂‖)
    (hdet₁ : (nonzeroEdgeHam t₁ t₂ g u v β₁ - E • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0)
    (hdet₂ : (nonzeroEdgeHam t₁ t₂ g u v β₂ - E • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0) :
    (edgeMatrixOne 2 (nonzeroEdgeHam t₁ t₂ g u v) E R).det =
      -v * (u + v * β₁) / ((u * v) ^ 2 * β₁ * β₂ * (β₁ - β₂)) :=
  edgeMatrixOne_twoBand_caseI_det (nonzeroEdgeHam_sub_eq t₁ t₂ g u v E)
    (mul_ne_zero hu hv) hβ₁pos h₁R hR₂ hdet₁ hdet₂

/-- In the chiral-symmetry-breaking model, any energy `E ≠ t₁ ± i (g + t₂)` outside the spectral
graph has `det M_edge(E) ≠ 0` and thus cannot be an isolated edge mode. -/
theorem nonzeroEdge_caseI_det_ne_zero {t₁ t₂ g u v E β₁ β₂ : ℂ} {R : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hEp : E ≠ t₁ + I * (g + t₂)) (hEm : E ≠ t₁ - I * (g + t₂))
    (hβ₁pos : 0 < ‖β₁‖) (h₁R : ‖β₁‖ < R) (hR₂ : R < ‖β₂‖)
    (hdet₁ : (nonzeroEdgeHam t₁ t₂ g u v β₁ - E • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0)
    (hdet₂ : (nonzeroEdgeHam t₁ t₂ g u v β₂ - E • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0) :
    (edgeMatrixOne 2 (nonzeroEdgeHam t₁ t₂ g u v) E R).det ≠ 0 := by
  rw [nonzeroEdge_caseI_det hu hv hβ₁pos h₁R hR₂ hdet₁ hdet₂]
  have hβ₁0 : β₁ ≠ 0 := norm_ne_zero_iff.mp hβ₁pos.ne'
  have hβ₂0 : β₂ ≠ 0 := norm_ne_zero_iff.mp (lt_trans (lt_trans hβ₁pos h₁R) hR₂).ne'
  have hne : β₁ - β₂ ≠ 0 := by intro h; rw [sub_eq_zero.mp h] at h₁R; linarith
  have hfac : u + v * β₁ ≠ 0 := fun h => by
    rw [nonzeroEdgeHam_det_sub, h, mul_zero, sub_zero] at hdet₁
    rcases mul_eq_zero.mp hdet₁ with hp | hm
    · exact hEp (sub_eq_zero.mp hp).symm
    · exact hEm (sub_eq_zero.mp hm).symm
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hv) hfac)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hu hv)) hβ₁0) hβ₂0) hne)

private lemma nonzeroEdge_caseII_entries_general {t₁ t₂ g u v E : ℂ} {R : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hE : E = t₁ + I * (g + t₂) ∨ E = t₁ - I * (g + t₂))
    {d : ℂ} (hR : 0 < R) (h₁ne : ‖-v / u‖ ≠ R) (h₂ne : ‖-u / v‖ ≠ R)
    (hI0 : (2 * Real.pi * I : ℂ)⁻¹ *
      (∮ β in C(0, R), ((β - (-v / u)) * (β - (-u / v)))⁻¹) = d⁻¹) :
    edgeMatrixOne 2 (nonzeroEdgeHam t₁ t₂ g u v) E R =
      !![(E - t₁ + I * (g + t₂)) / (u * v * d),
         if ‖-u / v‖ < R then 0 else -(v * (-u / v))⁻¹;
         if ‖-v / u‖ < R then u⁻¹ else 0,
         (E - t₁ - I * (g + t₂)) / (u * v * d)] := by
  have hβ₂0 : -u / v ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu) hv
  have hdiag0 : (t₁ + I * (g + t₂) - E) * (t₁ - I * (g + t₂) - E) = 0 := by
    rcases hE with rfl | rfl <;> ring
  have hH : ∀ β ≠ 0, nonzeroEdgeHam t₁ t₂ g u v β - E • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      !![t₁ + I * (g + t₂) - E, u * β⁻¹ * (β - (-v / u));
         v * (β - (-u / v)), t₁ - I * (g + t₂) - E] := fun β hβ0 => by
    rw [nonzeroEdgeHam_sub_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp
    · field_simp [hu, hβ0]; ring
    · field_simp [hv]; ring
  rw [edgeMatrixOne_twoBand_caseII hu hv hβ₂0 hdiag0 hR h₁ne h₂ne hH hI0]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma circleIntegral_two_poles_swap {β₁ β₂ : ℂ} {R : ℝ} (hR : 0 < R)
    (h₂ : ‖β₂‖ < R) (h₁ : R < ‖β₁‖) :
    (2 * Real.pi * I : ℂ)⁻¹ * (∮ β in C(0, R), ((β - β₁) * (β - β₂))⁻¹) = (β₂ - β₁)⁻¹ := by
  have hswap : (∮ β in C(0, R), ((β - β₁) * (β - β₂))⁻¹) =
      ∮ β in C(0, R), ((β - β₂) * (β - β₁))⁻¹ :=
    circleIntegral.integral_congr hR.le (fun _ _ => by ring)
  rw [hswap]; exact circleIntegral_two_poles_inv hR h₂ h₁

/-- Exact edge matrix for `nonzeroEdgeHam` at `E = t₁ + i (g + t₂)` when `|β₁| < R < |β₂|`.
The `(1, 1)` entry vanishes while the `(0, 0)` entry is `2 i (g + t₂) / (u v (β₁ - β₂))`. -/
theorem nonzeroEdge_caseII_plus_entries_lt {t₁ t₂ g u v : ℂ} {R : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (h₁R : ‖-v / u‖ < R) (hR₂ : R < ‖-u / v‖) :
    edgeMatrixOne 2 (nonzeroEdgeHam t₁ t₂ g u v) (t₁ + I * (g + t₂)) R =
      !![2 * I * (g + t₂) / (u * v * (-v / u - -u / v)), -(v * (-u / v))⁻¹; u⁻¹, 0] := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) h₁R
  rw [nonzeroEdge_caseII_entries_general hu hv (Or.inl rfl) hR (ne_of_lt h₁R) (ne_of_gt hR₂)
      (circleIntegral_two_poles_inv hR h₁R hR₂),
    ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hR₂.le)),
    ite_eq_left_iff.mpr (fun h => absurd h₁R h)]
  ext i j; fin_cases i <;> fin_cases j <;> simp; ring

/-- Exact edge matrix for `nonzeroEdgeHam` at `E = t₁ + i (g + t₂)` when `|β₂| < R < |β₁|`.
All entries except `(0, 0)` vanish, while `(0, 0)` equals `2 i (g + t₂) / (u v (β₂ - β₁))`. -/
theorem nonzeroEdge_caseII_plus_entries_gt {t₁ t₂ g u v : ℂ} {R : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (h₂R : ‖-u / v‖ < R) (hR₁ : R < ‖-v / u‖) :
    edgeMatrixOne 2 (nonzeroEdgeHam t₁ t₂ g u v) (t₁ + I * (g + t₂)) R =
      !![2 * I * (g + t₂) / (u * v * (-u / v - -v / u)), 0; 0, 0] := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) h₂R
  rw [nonzeroEdge_caseII_entries_general hu hv (Or.inl rfl) hR (ne_of_gt hR₁) (ne_of_lt h₂R)
      (circleIntegral_two_poles_swap hR h₂R hR₁),
    ite_eq_left_iff.mpr (fun h => absurd h₂R h),
    ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hR₁.le))]
  ext i j; fin_cases i <;> fin_cases j <;> simp; ring

/-- Exact edge matrix for `nonzeroEdgeHam` at `E = t₁ - i (g + t₂)` when `|β₁| < R < |β₂|`.
The `(0, 0)` entry vanishes while the `(1, 1)` entry is `-2 i (g + t₂) / (u v (β₁ - β₂))`. -/
theorem nonzeroEdge_caseII_minus_entries_lt {t₁ t₂ g u v : ℂ} {R : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (h₁R : ‖-v / u‖ < R) (hR₂ : R < ‖-u / v‖) :
    edgeMatrixOne 2 (nonzeroEdgeHam t₁ t₂ g u v) (t₁ - I * (g + t₂)) R =
      !![0, -(v * (-u / v))⁻¹; u⁻¹, -2 * I * (g + t₂) / (u * v * (-v / u - -u / v))] := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) h₁R
  rw [nonzeroEdge_caseII_entries_general hu hv (Or.inr rfl) hR (ne_of_lt h₁R) (ne_of_gt hR₂)
      (circleIntegral_two_poles_inv hR h₁R hR₂),
    ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hR₂.le)),
    ite_eq_left_iff.mpr (fun h => absurd h₁R h)]
  ext i j; fin_cases i <;> fin_cases j <;> simp; ring

/-- Exact edge matrix for `nonzeroEdgeHam` at `E = t₁ - i (g + t₂)` when `|β₂| < R < |β₁|`.
All entries except `(1, 1)` vanish, while `(1, 1)` equals `-2 i (g + t₂) / (u v (β₂ - β₁))`. -/
theorem nonzeroEdge_caseII_minus_entries_gt {t₁ t₂ g u v : ℂ} {R : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (h₂R : ‖-u / v‖ < R) (hR₁ : R < ‖-v / u‖) :
    edgeMatrixOne 2 (nonzeroEdgeHam t₁ t₂ g u v) (t₁ - I * (g + t₂)) R =
      !![0, 0; 0, -2 * I * (g + t₂) / (u * v * (-u / v - -v / u))] := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) h₂R
  rw [nonzeroEdge_caseII_entries_general hu hv (Or.inr rfl) hR (ne_of_gt hR₁) (ne_of_lt h₂R)
      (circleIntegral_two_poles_swap hR h₂R hR₁),
    ite_eq_left_iff.mpr (fun h => absurd h₂R h),
    ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hR₁.le))]
  ext i j; fin_cases i <;> fin_cases j <;> simp; ring

private lemma norm_roots_ne_of_norm_ne {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (huv : ‖u‖ ≠ ‖v‖) :
    ‖-v / u‖ ≠ ‖-u / v‖ := by
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_div, norm_div, norm_neg, norm_neg]
  intro h
  have hsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 := by
    have := (div_eq_div_iff hnu.ne' hnv.ne').mp h; linarith [sq ‖u‖, sq ‖v‖]
  exact huv (by nlinarith [hnu, hnv])

/-- Disproof of the vanishing-diagonal claim for `nonzeroEdgeHam` at `E = t₁ ± i (g + t₂)`:
whenever `g + t₂ ≠ 0`, `u ≠ 0`, `v ≠ 0`, `‖u‖ ≠ ‖v‖`, and `R` separates the two root moduli,
the `(0, 0)` entry is nonzero at `E = t₁ + i (g + t₂)` and the `(1, 1)` entry is nonzero at
`E = t₁ - i (g + t₂)`. -/
theorem nonzeroEdge_caseII_diag_ne_zero {t₁ t₂ g u v : ℂ} {R : ℝ}
    (hgt : g + t₂ ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (huv : ‖u‖ ≠ ‖v‖)
    (hR : min ‖-v / u‖ ‖-u / v‖ < R ∧ R < max ‖-v / u‖ ‖-u / v‖) :
    edgeMatrixOne 2 (nonzeroEdgeHam t₁ t₂ g u v) (t₁ + I * (g + t₂)) R 0 0 ≠ 0 ∧
      edgeMatrixOne 2 (nonzeroEdgeHam t₁ t₂ g u v) (t₁ - I * (g + t₂)) R 1 1 ≠ 0 := by
  have hpair : ∀ d : ℂ, d ≠ 0 →
      2 * I * (g + t₂) / (u * v * d) ≠ 0 ∧ -2 * I * (g + t₂) / (u * v * d) ≠ 0 := fun d hd =>
    ⟨div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hgt)
      (mul_ne_zero (mul_ne_zero hu hv) hd),
     div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) I_ne_zero) hgt)
      (mul_ne_zero (mul_ne_zero hu hv) hd)⟩
  rcases lt_or_gt_of_ne (norm_roots_ne_of_norm_ne hu hv huv) with hlt | hgt'
  · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hR
    rw [nonzeroEdge_caseII_plus_entries_lt hu hv hR.1 hR.2,
      nonzeroEdge_caseII_minus_entries_lt hu hv hR.1 hR.2]
    exact hpair _ (fun h => lt_irrefl _ (sub_eq_zero.mp h ▸ hlt))
  · rw [min_eq_right hgt'.le, max_eq_left hgt'.le] at hR
    rw [nonzeroEdge_caseII_plus_entries_gt hu hv hR.1 hR.2,
      nonzeroEdge_caseII_minus_entries_gt hu hv hR.1 hR.2]
    exact hpair _ (fun h => lt_irrefl _ (sub_eq_zero.mp h ▸ hgt'))

/-- Concrete counterexample at parameters `t₁ = 3/10`, `t₂ = 1/10`, `g = 3/10`, `u = 1/5`,
`v = 1/2`, `R = 1`: at `E = t₁ + i (g + t₂)`, `[M_edge]_{00} = (80 / 21) i ≠ 0`, and at
`E = t₁ - i (g + t₂)`, `[M_edge]_{11} = -(80 / 21) i ≠ 0`, while `det M_edge = 0` in both cases. -/
theorem nonzeroEdge_figS3b_counterexample :
    let t₁ : ℂ := 3 / 10; let t₂ : ℂ := 1 / 10; let g : ℂ := 3 / 10
    let u : ℂ := 1 / 5; let v : ℂ := 1 / 2; let R : ℝ := 1
    edgeMatrixOne 2 (nonzeroEdgeHam t₁ t₂ g u v) (t₁ + I * (g + t₂)) R 0 0 = (80 / 21 : ℂ) * I ∧
    edgeMatrixOne 2 (nonzeroEdgeHam t₁ t₂ g u v) (t₁ + I * (g + t₂)) R 0 0 ≠ 0 ∧
    (edgeMatrixOne 2 (nonzeroEdgeHam t₁ t₂ g u v) (t₁ + I * (g + t₂)) R).det = 0 ∧
    edgeMatrixOne 2 (nonzeroEdgeHam t₁ t₂ g u v) (t₁ - I * (g + t₂)) R 1 1 = -(80 / 21 : ℂ) * I ∧
    edgeMatrixOne 2 (nonzeroEdgeHam t₁ t₂ g u v) (t₁ - I * (g + t₂)) R 1 1 ≠ 0 ∧
    (edgeMatrixOne 2 (nonzeroEdgeHam t₁ t₂ g u v) (t₁ - I * (g + t₂)) R).det = 0 := by
  dsimp only
  have h₂R : ‖-(1 / 5 : ℂ) / (1 / 2 : ℂ)‖ < (1 : ℝ) := by
    rw [show -(1 / 5 : ℂ) / (1 / 2 : ℂ) = ((-2 / 5 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hR₁ : (1 : ℝ) < ‖-(1 / 2 : ℂ) / (1 / 5 : ℂ)‖ := by
    rw [show -(1 / 2 : ℂ) / (1 / 5 : ℂ) = ((-5 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]; norm_num
  rw [nonzeroEdge_caseII_plus_entries_gt (t₁ := 3 / 10) (t₂ := 1 / 10) (g := 3 / 10)
      (by norm_num) (by norm_num) h₂R hR₁,
    nonzeroEdge_caseII_minus_entries_gt (t₁ := 3 / 10) (t₂ := 1 / 10) (g := 3 / 10)
      (by norm_num) (by norm_num) h₂R hR₁]
  have hvalp : (2 * I * (3 / 10 + 1 / 10 : ℂ)) /
      ((1 / 5 : ℂ) * (1 / 2 : ℂ) * (-(1 / 5 : ℂ) / (1 / 2 : ℂ) - -(1 / 2 : ℂ) / (1 / 5 : ℂ))) =
      (80 / 21 : ℂ) * I := by ring
  have hvalm : (-2 * I * (3 / 10 + 1 / 10 : ℂ)) /
      ((1 / 5 : ℂ) * (1 / 2 : ℂ) * (-(1 / 5 : ℂ) / (1 / 2 : ℂ) - -(1 / 2 : ℂ) / (1 / 5 : ℂ))) =
      -(80 / 21 : ℂ) * I := by ring
  refine ⟨by simpa using hvalp, ?_, by simp [Matrix.det_fin_two],
    by simpa using hvalm, ?_, by simp [Matrix.det_fin_two]⟩
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    rw [hvalp]; exact mul_ne_zero (by norm_num) I_ne_zero
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hvalm]; exact mul_ne_zero (by norm_num) I_ne_zero

/-- Repaired isolated edge-mode criterion for `nonzeroEdgeHam` at `E = t₁ ± i (g + t₂)`:
despite one diagonal entry being nonzero, the matrix is triangular and satisfies
`det M_edge(E) = 0 ↔ ‖u‖ < ‖v‖`. -/
theorem nonzeroEdge_mode_iff {t₁ t₂ g u v E : ℂ} {R : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : ‖u‖ ≠ ‖v‖)
    (hE : E = t₁ + I * (g + t₂) ∨ E = t₁ - I * (g + t₂))
    (hR : min ‖-v / u‖ ‖-u / v‖ < R ∧ R < max ‖-v / u‖ ‖-u / v‖) :
    (edgeMatrixOne 2 (nonzeroEdgeHam t₁ t₂ g u v) E R).det = 0 ↔ ‖u‖ < ‖v‖ := by
  have hnorm_iff : ‖-u / v‖ < ‖-v / u‖ ↔ ‖u‖ < ‖v‖ := by
    have hnu := norm_pos_iff.mpr hu; have hnv := norm_pos_iff.mpr hv
    rw [norm_div, norm_div, norm_neg, norm_neg, div_lt_div_iff₀ hnv hnu]
    exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  rw [← hnorm_iff]
  rcases lt_or_gt_of_ne (norm_roots_ne_of_norm_ne hu hv huv) with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hR
    have hdet : (edgeMatrixOne 2 (nonzeroEdgeHam t₁ t₂ g u v) E R).det =
        (v * (-u / v))⁻¹ * u⁻¹ := by
      rcases hE with rfl | rfl
      · rw [nonzeroEdge_caseII_plus_entries_lt hu hv hR.1 hR.2, Matrix.det_fin_two]; simp
      · rw [nonzeroEdge_caseII_minus_entries_lt hu hv hR.1 hR.2, Matrix.det_fin_two]; simp
    have hne := mul_ne_zero (inv_ne_zero (mul_ne_zero hv (div_ne_zero (neg_ne_zero.mpr hu) hv)))
      (inv_ne_zero hu)
    rw [hdet]; exact ⟨fun h => absurd h hne, fun h => absurd h (not_lt.mpr hlt.le)⟩
  · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hR
    have hdet : (edgeMatrixOne 2 (nonzeroEdgeHam t₁ t₂ g u v) E R).det = 0 := by
      rcases hE with rfl | rfl
      · rw [nonzeroEdge_caseII_plus_entries_gt hu hv hR.1 hR.2, Matrix.det_fin_two]; simp
      · rw [nonzeroEdge_caseII_minus_entries_gt hu hv hR.1 hR.2, Matrix.det_fin_two]; simp
    rw [hdet]; exact ⟨fun _ => hgt, fun _ => rfl⟩

/-- Real-parameter specialization of the nonzero edge-mode criterion:
`det M_edge(E) = 0 ↔ |u| < |v|` for `E = t₁ ± i (g + t₂)`. -/
theorem nonzeroEdge_mode_iff_real {t₁ t₂ g u v : ℝ} {E : ℂ} {R : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : |u| ≠ |v|)
    (hE : E = (t₁ : ℂ) + I * ((g : ℂ) + (t₂ : ℂ)) ∨
      E = (t₁ : ℂ) - I * ((g : ℂ) + (t₂ : ℂ)))
    (hR : min ‖-(v : ℂ) / (u : ℂ)‖ ‖-(u : ℂ) / (v : ℂ)‖ < R ∧
      R < max ‖-(v : ℂ) / (u : ℂ)‖ ‖-(u : ℂ) / (v : ℂ)‖) :
    (edgeMatrixOne 2 (nonzeroEdgeHam (t₁ : ℂ) (t₂ : ℂ) (g : ℂ) (u : ℂ) (v : ℂ)) E R).det = 0 ↔
      |u| < |v| := by
  have huvc : ‖(u : ℂ)‖ ≠ ‖(v : ℂ)‖ := by simpa [Complex.norm_real, Real.norm_eq_abs] using huv
  rw [nonzeroEdge_mode_iff (ofReal_ne_zero.mpr hu) (ofReal_ne_zero.mpr hv) huvc hE hR,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]

end Papers.arxiv_2311_14921

end
