module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Cavalheiro, Alexandre Santana, João
   Cossich, Victor Ayala, "Controllability of discrete-time linear systems on solvable Lie
   groups", arXiv:2302.00145, https://arxiv.org/abs/2302.00145. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00145.Accessibility
public import Papers.arxiv_2302_00145.Affine
public import Papers.arxiv_2302_00145.Solvable

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Accessibility, Openness Criteria, Center Subalgebra, and Controllability on `Aff2`

This module formalizes the differential criteria and final controllability theorem for Section 3.2
of Cavalheiro, Santana, Cossich, and Ayala, *Controllability of discrete-time linear systems on
solvable Lie groups* (`arXiv:2302.00145v6`):

* Step Jacobians `aff2StepJacobian`, `aff2StepJacobianInv`, infinitesimal generators
  `aff2VecPlus` / `aff2VecMinus`, `HasDerivAt` bridges `aff2_hasDerivAt_comp_symm`, and
  matrix-adjoint bridges (`aff2_ad1Plus_eq_invJacobian_mulVec`, `aff2_ad2Plus_eq`,
  `aff2_ad1Minus_eq`, `aff2_ad2Minus_eq`);
* `Proposition accesscriteria` (`aff2_isAccessible_of_deriv`), proved via
  `jakubczykSontag_accessible` from `Accessibility.lean` and linear independence of adjoint frames;
* `Proposition opennessofR` (`main.tex:956-957`,
  `aff2_isOpen_reachable_and_controllable_of_deriv`), the general intersection characterization
  (`aff2_isOpen_reachable_and_controllable_iff`), and global controllability for `d = 1`
  (`aff2_isControllable_of_deriv_of_d_eq_one`, `aff2_isControllable_of_inner_of_d_eq_one`,
  `aff2Aut_isInner_of_d_eq_one`) with witnesses `example_aff2_controllable` and
  `example_aff2_controllable_inner`;
* Center Lie subalgebra triviality `aff2_centerSubalgebra_eq_top_of_d_eq_one` when `d = 1`
  (examples in `AffineCounterexample.lean` prove sharpness of `Proposition opennessofR` against
  mere accessibility).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2302_00145

open Filter Matrix TensorProduct
open scoped ContDiff Manifold Pointwise Topology

/-! ### 1. Vector Fields, Derivatives, and Adjoint Frames -/

section Aff2Accessibility

/-- Jacobian matrix `df_u = [[h(u), 0], [a + g(u), d]]` (`main.tex:859-865`). -/
def aff2StepJacobian (a d : ℝ) (h g : ℝ → ℝ) (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![h u, 0; a + g u, d]

/-- Inverse Jacobian matrix `(df_u)⁻¹ = [[1/h(u), 0], [-(a + g(u))/(d h(u)), 1/d]]`
(`main.tex:866-872`). -/
noncomputable def aff2StepJacobianInv (a d : ℝ) (h g : ℝ → ℝ) (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(h u)⁻¹, 0; -(a + g u) / (d * h u), d⁻¹]

theorem aff2StepJacobian_mul_inv (a d : ℝ) (hd : d ≠ 0) (h g : ℝ → ℝ) {u : ℝ} (hu : h u ≠ 0) :
    aff2StepJacobian a d h g u * aff2StepJacobianInv a d h g u = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [aff2StepJacobian, aff2StepJacobianInv, Matrix.mul_apply, Fin.sum_univ_two]
  · exact mul_inv_cancel₀ hu
  · field_simp [hd, hu]; ring
  · exact mul_inv_cancel₀ hd

/-- Forward infinitesimal generator `X^+_u(x, y)` (`main.tex:880-883`). -/
noncomputable def aff2VecPlus (a d : ℝ) (h h' g g' : ℝ → ℝ) (u : ℝ) (p : Aff2) : ℝ × ℝ :=
  ((h' u / h u) * p.x, (p.x / d) * ((h' u / h u) * (-a - g u) + g' u))

/-- Backward infinitesimal generator `X^-_u(x, y)` (`main.tex:883-884`). -/
noncomputable def aff2VecMinus (h h' g' : ℝ → ℝ) (u : ℝ) (p : Aff2) : ℝ × ℝ :=
  (-(h' u / h u) * p.x, -(g' u / h u) * p.x)

/-- One-step forward adjoint vector `Ad_{u₁} X^+_{u₀}(x, y)` (`main.tex:888-891`). -/
noncomputable def aff2Ad1Plus (a d : ℝ) (h h' g g' : ℝ → ℝ) (u₁ u₀ : ℝ) (p : Aff2) : ℝ × ℝ :=
  ((h' u₀ / h u₀) * p.x,
    -(a + g u₁) / (d * h u₀) * h' u₀ * p.x -
      (a + g u₀) * h' u₀ * h u₁ / (d ^ 2 * h u₀) * p.x + g' u₀ * h u₁ / d ^ 2 * p.x)

/-- One-step backward adjoint vector `Ad⁻¹_{u₁} X^-_{u₀}(x, y)` (`main.tex:893-897`). -/
noncomputable def aff2Ad1Minus (a d : ℝ) (h h' g g' : ℝ → ℝ) (u₁ u₀ : ℝ) (p : Aff2) : ℝ × ℝ :=
  (-(h' u₀ / h u₀) * p.x,
    -(a + g u₁) / (h u₀ * h u₁) * h' u₀ * p.x - d * g' u₀ / (h u₀ * h u₁) * p.x)

/-- Two-step forward adjoint vector `Ad_{u₂ u₁} X^+_{u₀}(x, y)` (`main.tex:900-904, 913-914`). -/
noncomputable def aff2Ad2Plus (a d : ℝ) (h h' g g' : ℝ → ℝ) (u₂ u₁ u₀ : ℝ) (p : Aff2) : ℝ × ℝ :=
  ((h' u₀ / h u₀) * p.x,
    -(a + g u₂) / (d * h u₀) * h' u₀ * p.x -
      (a + g u₁) * h' u₀ * h u₂ / (d ^ 2 * h u₀) * p.x -
      (a + g u₀) * h' u₀ * h u₁ * h u₂ / (d ^ 3 * h u₀) * p.x +
      g' u₀ * h u₂ * h u₁ / d ^ 3 * p.x)

/-- Two-step backward adjoint vector `Ad⁻¹⁻¹_{u₂ u₁} X^-_{u₀}(x, y)` (`main.tex:905-909, 914`). -/
noncomputable def aff2Ad2Minus (a d : ℝ) (h h' g g' : ℝ → ℝ) (u₂ u₁ u₀ : ℝ) (p : Aff2) : ℝ × ℝ :=
  (-(h' u₀ / h u₀) * p.x,
    -(a + g u₁) * h' u₀ * p.x / (h u₀ * h u₁) -
      d * (a + g u₂) * h' u₀ * p.x / (h u₀ * h u₁ * h u₂) -
      d ^ 2 * g' u₀ * p.x / (h u₀ * h u₁ * h u₂))

section BridgesAndIFT

variable {a d : ℝ} {hd : d ≠ 0} {U : Set ℝ}
  {hU_comp : IsCompact U} {hU_nhds : U ∈ 𝓝 (0 : ℝ)}
  {h g : ℝ → ℝ} {hh_cont : ContinuousOn h U} {hg_cont : ContinuousOn g U}
  {hh_pos : ∀ u ∈ U, 0 < h u} {hh0 : h 0 = 1} {hg0 : g 0 = 0}

/-- On `u ∈ U`, `sys.reverse.f p u` coincides with `(sys.homeomorphStep u hu).symm p`. -/
theorem aff2LinearSystem_reverse_f_eq_symm (p : Aff2) {u : ℝ} (hu : u ∈ U) :
    let sys := aff2LinearSystem a d hd hU_comp hU_nhds h g hh_cont hg_cont hh_pos hh0 hg0
    sys.reverse.f p u = (sys.homeomorphStep u hu).symm p := by
  intro sys
  rw [LinearControlSystem.reverse_f_apply, LinearControlSystem.homeomorphStep_symm_apply]

/-- Coordinate formulas for `sys.reverse.f p u` when `u ∈ U`. -/
theorem aff2LinearSystem_reverse_f_coords (p : Aff2) {u : ℝ} (hu : u ∈ U) :
    let sys := aff2LinearSystem a d hd hU_comp hU_nhds h g hh_cont hg_cont hh_pos hh0 hg0
    (sys.reverse.f p u).x = p.x / h u ∧
      (sys.reverse.f p u).y = (-a / d) * (p.x / h u - 1) + (p.y - g u * (p.x / h u)) / d := by
  intro sys
  have hhu : h u ≠ 0 := (hh_pos u hu).ne'
  rw [aff2LinearSystem_reverse_f_eq_symm p hu, sys.homeomorphStep_symm_apply,
    aff2LinearSystem_f₀, aff2Aut_symm_x, aff2Aut_symm_y, Aff2.mul_x, Aff2.mul_y,
    Aff2.inv_x, Aff2.inv_y, aff2LinearSystem_f_x 1 hu, aff2LinearSystem_f_y,
    Aff2.one_x, Aff2.one_y]
  exact ⟨by field_simp [hhu], by field_simp [hd, hhu]; ring⟩

/-- Explicit coordinate formulas for `f_u⁻¹ ∘ f_{u+v}` and `f_u ∘ f_{u+v}⁻¹`
(`main.tex:874-878`). -/
theorem aff2_step_comp_symm_formulas (p : Aff2) {u v : ℝ} (hu : u ∈ U) (huv : u + v ∈ U) :
    let sys := aff2LinearSystem a d hd hU_comp hU_nhds h g hh_cont hg_cont hh_pos hh0 hg0
    ((sys.homeomorphStep u hu).symm (sys.f p (u + v))).x = (h (u + v) / h u) * p.x ∧
      ((sys.homeomorphStep u hu).symm (sys.f p (u + v))).y =
        (p.x / d) * (g (u + v) + a - (h (u + v) / h u) * (a + g u)) + p.y ∧
      (sys.f ((sys.homeomorphStep (u + v) huv).symm p) u).x = (h u / h (u + v)) * p.x ∧
      (sys.f ((sys.homeomorphStep (u + v) huv).symm p) u).y =
        p.y + p.x * (g u / h (u + v) - g (u + v) / h (u + v)) := by
  intro sys
  have hhu : h u ≠ 0 := (hh_pos u hu).ne'
  have hhuv : h (u + v) ≠ 0 := (hh_pos (u + v) huv).ne'
  have h1 : (sys.f 1 u).x = h u := by rw [aff2LinearSystem_f_x 1 hu, Aff2.one_x, mul_one]
  have h2 : (sys.f p (u + v)).x = h (u + v) * p.x := aff2LinearSystem_f_x p huv
  have h3 : (sys.f ((sys.homeomorphStep (u + v) huv).symm p) u).x =
      h u * ((sys.homeomorphStep (u + v) huv).symm p).x := aff2LinearSystem_f_x _ hu
  have h4 : (sys.f 1 (u + v)).x = h (u + v) := by
    rw [aff2LinearSystem_f_x 1 huv, Aff2.one_x, mul_one]
  rw [h3, sys.homeomorphStep_symm_apply, sys.homeomorphStep_symm_apply]
  dsimp only [sys] at h1 h2 h4 ⊢
  simp only [aff2LinearSystem_f₀, aff2Aut_symm_x, aff2Aut_symm_y, Aff2.mul_x, Aff2.mul_y,
    Aff2.inv_x, Aff2.inv_y, aff2LinearSystem_f_y, Aff2.one_x, Aff2.one_y, mul_one]
  rw [h1, h2, h4]
  exact ⟨by field_simp [hhu], by field_simp [hd, hhu]; ring,
    by field_simp [hhuv], by field_simp [hd, hhuv]; ring⟩

private theorem hasDerivAt_prodMk {f₁ f₂ : ℝ → ℝ} {d₁ d₂ x : ℝ}
    (h₁ : HasDerivAt f₁ d₁ x) (h₂ : HasDerivAt f₂ d₂ x) :
    HasDerivAt (fun t ↦ (f₁ t, f₂ t)) (d₁, d₂) x := by
  convert (h₁.hasFDerivAt.prodMk h₂.hasFDerivAt).hasDerivAt using 1; simp

private theorem hasDerivAt_of_eq {f : ℝ → ℝ} {d₁ d₂ x : ℝ}
    (hf : HasDerivAt f d₁ x) (h : d₁ = d₂) : HasDerivAt f d₂ x := h ▸ hf

private theorem hasStrictFDerivAt_of_eq {f : ℝ × ℝ → ℝ} {L₁ L₂ : (ℝ × ℝ) →L[ℝ] ℝ} {x : ℝ × ℝ}
    (hf : HasStrictFDerivAt f L₁ x) (h : L₁ = L₂) : HasStrictFDerivAt f L₂ x := h ▸ hf

/-- Derivative definitions of `X^+_u` and `X^-_u` (`main.tex:826-827, 880-884`). -/
theorem aff2_hasDerivAt_comp_symm (p : Aff2) {u : ℝ} (hu : u ∈ U)
    (hu_nhds : ∀ᶠ v in 𝓝 (0 : ℝ), u + v ∈ U) {h' g' : ℝ → ℝ}
    (hh' : HasDerivAt h (h' u) u) (hg' : HasDerivAt g (g' u) u) :
    let sys := aff2LinearSystem a d hd hU_comp hU_nhds h g hh_cont hg_cont hh_pos hh0 hg0
    HasDerivAt (fun v ↦ ((sys.homeomorphStep u hu).symm (sys.f p (u + v))).toProd)
      (aff2VecPlus a d h h' g g' u p) 0 ∧
    HasDerivAt (fun v ↦ (sys.f (sys.reverse.f p (u + v)) u).toProd)
      (aff2VecMinus h h' g' u p) 0 := by
  intro sys
  have hhu : h u ≠ 0 := (hh_pos u hu).ne'
  have hh0_ne : h (u + 0) ≠ 0 := by simpa using hhu
  have hh_add : HasDerivAt (fun v : ℝ ↦ h (u + v)) (h' u) 0 :=
    (by rw [add_zero]; exact hh' : HasDerivAt h (h' u) (u + 0)).comp_const_add u 0
  have hg_add : HasDerivAt (fun v : ℝ ↦ g (u + v)) (g' u) 0 :=
    (by rw [add_zero]; exact hg' : HasDerivAt g (g' u) (u + 0)).comp_const_add u 0
  have hstep {v : ℝ} (huv : u + v ∈ U) := aff2_step_comp_symm_formulas (a := a) (hd := hd)
    (hU_comp := hU_comp) (hU_nhds := hU_nhds) (hh_cont := hh_cont) (hg_cont := hg_cont)
    (hh_pos := hh_pos) (hh0 := hh0) (hg0 := hg0) p hu huv
  refine ⟨?_, ?_⟩
  · have h2 : HasDerivAt
        (fun v : ℝ ↦ (p.x / d) * (g (u + v) + a - (h (u + v) / h u) * (a + g u)) + p.y)
        ((p.x / d) * ((h' u / h u) * (-a - g u) + g' u)) 0 :=
      hasDerivAt_of_eq ((((hg_add.add_const a).sub
        ((hh_add.div_const (h u)).mul_const (a + g u))).const_mul (p.x / d)).add_const p.y)
        (by ring)
    refine (hasDerivAt_prodMk ((hh_add.div_const (h u)).mul_const p.x) h2).congr_of_eventuallyEq ?_
    filter_upwards [hu_nhds] with v huv
    rw [Aff2.toProd_apply, (hstep huv).1, (hstep huv).2.1]
  · have h1 : HasDerivAt (fun v : ℝ ↦ (h u / h (u + v)) * p.x) (-(h' u / h u) * p.x) 0 :=
      hasDerivAt_of_eq (((hasDerivAt_const 0 (h u)).div hh_add hh0_ne).mul_const p.x)
        (by simp only [add_zero]; field_simp [hhu]; ring)
    have h2 : HasDerivAt (fun v : ℝ ↦ p.y + p.x * (g u / h (u + v) - g (u + v) / h (u + v)))
        (-(g' u / h u) * p.x) 0 :=
      hasDerivAt_of_eq ((((hasDerivAt_const 0 (g u)).div hh_add hh0_ne).sub
        (hg_add.div hh_add hh0_ne)).const_mul p.x |>.const_add p.y)
        (by simp only [add_zero]; field_simp [hhu]; ring)
    refine (hasDerivAt_prodMk h1 h2).congr_of_eventuallyEq ?_
    filter_upwards [hu_nhds] with v huv
    rw [aff2LinearSystem_reverse_f_eq_symm p huv, Aff2.toProd_apply, (hstep huv).2.2.1,
      (hstep huv).2.2.2]

/-- Matrix bridge for `Ad_{u₁} X^+_{u₀}` (`main.tex:888-891`). -/
theorem aff2_ad1Plus_eq_invJacobian_mulVec (h' g' : ℝ → ℝ) (p : Aff2)
    {u₁ u₀ : ℝ} (hu₁ : u₁ ∈ U) :
    let sys := aff2LinearSystem a d hd hU_comp hU_nhds h g hh_cont hg_cont hh_pos hh0 hg0
    let v := aff2VecPlus a d h h' g g' u₀ (sys.f p u₁)
    ![(aff2Ad1Plus a d h h' g g' u₁ u₀ p).1, (aff2Ad1Plus a d h h' g g' u₁ u₀ p).2] =
      (aff2StepJacobianInv a d h g u₁).mulVec ![v.1, v.2] := by
  intro sys v
  have hhu₁ : h u₁ ≠ 0 := (hh_pos u₁ hu₁).ne'
  have hx₁ : (sys.f p u₁).x = h u₁ * p.x := aff2LinearSystem_f_x p hu₁
  simp only [v, aff2VecPlus, hx₁]
  ext i; fin_cases i <;>
    norm_num [aff2Ad1Plus, aff2StepJacobianInv, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    field_simp [hd, hhu₁]; ring

/-- Matrix bridge for `Ad_{u₂ u₁} X^+_{u₀}` (`main.tex:900-904, 913-914`). -/
theorem aff2_ad2Plus_eq (h' g' : ℝ → ℝ) (p : Aff2) {u₂ u₁ u₀ : ℝ} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) :
    let sys := aff2LinearSystem a d hd hU_comp hU_nhds h g hh_cont hg_cont hh_pos hh0 hg0
    let v := aff2VecPlus a d h h' g g' u₀ (sys.f (sys.f p u₂) u₁)
    ![(aff2Ad2Plus a d h h' g g' u₂ u₁ u₀ p).1, (aff2Ad2Plus a d h h' g g' u₂ u₁ u₀ p).2] =
      (aff2StepJacobianInv a d h g u₂ * aff2StepJacobianInv a d h g u₁).mulVec ![v.1, v.2] := by
  intro sys v
  have hhu₁ : h u₁ ≠ 0 := (hh_pos u₁ hu₁).ne'
  have hhu₂ : h u₂ ≠ 0 := (hh_pos u₂ hu₂).ne'
  have hx₁ : (sys.f (sys.f p u₂) u₁).x = h u₁ * (h u₂ * p.x) := by
    rw [aff2LinearSystem_f_x _ hu₁, aff2LinearSystem_f_x p hu₂]
  simp only [v, aff2VecPlus, hx₁]
  ext i; fin_cases i <;>
    norm_num [aff2Ad2Plus, aff2StepJacobianInv, Matrix.mulVec, Matrix.mul_apply,
      dotProduct, Fin.sum_univ_two] <;>
    field_simp [hd, hhu₁, hhu₂]; ring

/-- Matrix bridge for `Ad⁻¹_{u₁} X^-_{u₀}` (`main.tex:893-897`). -/
theorem aff2_ad1Minus_eq (h' g' : ℝ → ℝ) (p : Aff2) {u₁ u₀ : ℝ} (hu₁ : u₁ ∈ U) :
    let sys := aff2LinearSystem a d hd hU_comp hU_nhds h g hh_cont hg_cont hh_pos hh0 hg0
    let v := aff2VecMinus h h' g' u₀ (sys.reverse.f p u₁)
    ![(aff2Ad1Minus a d h h' g g' u₁ u₀ p).1, (aff2Ad1Minus a d h h' g g' u₁ u₀ p).2] =
      (aff2StepJacobian a d h g u₁).mulVec ![v.1, v.2] := by
  intro sys v
  have hhu₁ : h u₁ ≠ 0 := (hh_pos u₁ hu₁).ne'
  have hrx₁ : (sys.reverse.f p u₁).x = p.x / h u₁ :=
    (aff2LinearSystem_reverse_f_coords p hu₁).1
  simp only [v, aff2VecMinus, hrx₁]
  ext i; fin_cases i <;>
    norm_num [aff2Ad1Minus, aff2StepJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    field_simp [hhu₁]; ring

/-- Matrix bridge for `Ad⁻¹⁻¹_{u₂ u₁} X^-_{u₀}` (`main.tex:905-909, 914`). -/
theorem aff2_ad2Minus_eq (h' g' : ℝ → ℝ) (p : Aff2)
    {u₂ u₁ u₀ : ℝ} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) :
    let sys := aff2LinearSystem a d hd hU_comp hU_nhds h g hh_cont hg_cont hh_pos hh0 hg0
    let v := aff2VecMinus h h' g' u₀ (sys.reverse.f (sys.reverse.f p u₁) u₂)
    ![(aff2Ad2Minus a d h h' g g' u₂ u₁ u₀ p).1,
      (aff2Ad2Minus a d h h' g g' u₂ u₁ u₀ p).2] =
      (aff2StepJacobian a d h g u₁ * aff2StepJacobian a d h g u₂).mulVec ![v.1, v.2] := by
  intro sys v
  have hhu₁ : h u₁ ≠ 0 := (hh_pos u₁ hu₁).ne'
  have hhu₂ : h u₂ ≠ 0 := (hh_pos u₂ hu₂).ne'
  have hrx₂ : (sys.reverse.f (sys.reverse.f p u₁) u₂).x = p.x / h u₁ / h u₂ := by
    rw [(aff2LinearSystem_reverse_f_coords _ hu₂).1, (aff2LinearSystem_reverse_f_coords p hu₁).1]
  simp only [v, aff2VecMinus, hrx₂]
  ext i; fin_cases i <;>
    norm_num [aff2Ad2Minus, aff2StepJacobian, Matrix.mulVec, Matrix.mul_apply,
      dotProduct, Fin.sum_univ_two] <;>
    field_simp [hhu₁, hhu₂]; ring

end BridgesAndIFT

/-- Specialization of the 1-step and 2-step adjoint vectors at `u₀ = u₁ = u₂ = 0`
(`main.tex:917-944`). -/
theorem aff2Ad_at_zero (a d : ℝ) (hd : d ≠ 0) (h h' g g' : ℝ → ℝ)
    (hh0 : h 0 = 1) (hg0 : g 0 = 0) (p : Aff2) :
    aff2Ad2Plus a d h h' g g' 0 0 0 p =
      (h' 0 * p.x, -(a * h' 0 * p.x / d) * (1 / d ^ 2 + 1 / d + 1) + g' 0 / d ^ 3 * p.x) ∧
    aff2Ad1Plus a d h h' g g' 0 0 p =
      (h' 0 * p.x, -(a * h' 0 * p.x / d) * (1 / d + 1) + g' 0 / d ^ 2 * p.x) ∧
    aff2Ad2Minus a d h h' g g' 0 0 0 p =
      (-h' 0 * p.x, -a * h' 0 * p.x - d * a * h' 0 * p.x - d ^ 2 * g' 0 * p.x) ∧
    aff2Ad1Minus a d h h' g g' 0 0 p =
      (-h' 0 * p.x, -a * h' 0 * p.x - d * g' 0 * p.x) := by
  simp only [aff2Ad2Plus, aff2Ad1Plus, aff2Ad2Minus, aff2Ad1Minus, hh0, hg0, Prod.mk.injEq]
  refine ⟨⟨by ring, ?_⟩, ⟨by ring, ?_⟩, ⟨by ring, ?_⟩, ⟨by ring, ?_⟩⟩ <;>
    (field_simp [hd]; ring)

/-- Linear independence of the adjoint frames `α` and `β` at `u₀ = u₁ = u₂ = 0` holds if and
only if `h'(0) ≠ 0` and `-a h'(0) ≠ g'(0)(d - 1)` (`main.tex:946-952`). -/
theorem aff2_linearIndependent_ad_iff (a d : ℝ) (hd : d ≠ 0) (h h' g g' : ℝ → ℝ)
    (hh0 : h 0 = 1) (hg0 : g 0 = 0) (p : Aff2) :
    (LinearIndependent ℝ
        ![aff2Ad2Plus a d h h' g g' 0 0 0 p, aff2Ad1Plus a d h h' g g' 0 0 p] ∧
      LinearIndependent ℝ
        ![aff2Ad2Minus a d h h' g g' 0 0 0 p, aff2Ad1Minus a d h h' g g' 0 0 p]) ↔
      h' 0 ≠ 0 ∧ -a * h' 0 ≠ g' 0 * (d - 1) := by
  have hpair : ∀ v₁ v₂ : ℝ × ℝ, LinearIndependent ℝ ![v₁, v₂] ↔ v₁.1 * v₂.2 - v₂.1 * v₁.2 ≠ 0 := by
    intro v₁ v₂; rw [Fintype.linearIndependent_iff]
    refine ⟨fun hli hdet ↦ ?_, fun hdet c hc i ↦ ?_⟩
    · by_cases hv : v₁.1 = 0 ∧ v₂.1 = 0
      · by_cases h2 : v₁.2 = 0 ∧ v₂.2 = 0
        · exact one_ne_zero (hli ![1, 0] (by ext <;> simp [Fin.sum_univ_two, hv.1, h2.1]) 0)
        · have hz := hli ![v₂.2, -v₁.2] (by ext <;> simp [Fin.sum_univ_two, hv.1, hv.2]; ring)
          exact h2 ⟨neg_eq_zero.mp (by simpa using hz 1), by simpa using hz 0⟩
      · have hz := hli ![v₂.1, -v₁.1] (by ext <;> simp [Fin.sum_univ_two] <;> linarith)
        exact hv ⟨neg_eq_zero.mp (by simpa using hz 1), by simpa using hz 0⟩
    · have hfst : c 0 * v₁.1 + c 1 * v₂.1 = 0 := by
        simpa [Fin.sum_univ_two] using congrArg Prod.fst hc
      have hsnd : c 0 * v₁.2 + c 1 * v₂.2 = 0 := by
        simpa [Fin.sum_univ_two] using congrArg Prod.snd hc
      have hc0 : c 0 * (v₁.1 * v₂.2 - v₂.1 * v₁.2) = 0 := by
        linear_combination v₂.2 * hfst - v₂.1 * hsnd
      have hc1 : c 1 * (v₁.1 * v₂.2 - v₂.1 * v₁.2) = 0 := by
        linear_combination v₁.1 * hsnd - v₁.2 * hfst
      fin_cases i <;> exact (mul_eq_zero.mp ‹_›).resolve_right hdet
  have hvals := aff2Ad_at_zero a d hd h h' g g' hh0 hg0 p
  rw [hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2, hpair, hpair]
  have hx : p.x ≠ 0 := p.hx.ne'
  rw [show (h' 0 * p.x) * (-(a * h' 0 * p.x / d) * (1 / d + 1) + g' 0 / d ^ 2 * p.x) -
        (h' 0 * p.x) * (-(a * h' 0 * p.x / d) * (1 / d ^ 2 + 1 / d + 1) + g' 0 / d ^ 3 * p.x) =
      (p.x ^ 2 / d ^ 3) * (h' 0 * (a * h' 0 + g' 0 * (d - 1))) by field_simp [hd]; ring,
    show (-h' 0 * p.x) * (-a * h' 0 * p.x - d * g' 0 * p.x) -
        (-h' 0 * p.x) * (-a * h' 0 * p.x - d * a * h' 0 * p.x - d ^ 2 * g' 0 * p.x) =
      (-d * p.x ^ 2) * (h' 0 * (a * h' 0 + g' 0 * (d - 1))) by ring]
  have hf1 : p.x ^ 2 / d ^ 3 ≠ 0 := div_ne_zero (pow_ne_zero 2 hx) (pow_ne_zero 3 hd)
  have hf2 : -d * p.x ^ 2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hd) (pow_ne_zero 2 hx)
  simp only [ne_eq, mul_eq_zero, hf1, hf2, false_or]
  refine ⟨fun ⟨hnon, _⟩ ↦ ?_, fun ⟨hh', hcond⟩ ↦ ?_⟩
  · rw [not_or] at hnon; exact ⟨hnon.1, fun heq ↦ hnon.2 (by linarith)⟩
  · have hsum : a * h' 0 + g' 0 * (d - 1) ≠ 0 := fun h0 ↦ hcond (by linarith)
    exact ⟨not_or.mpr ⟨hh', hsum⟩, not_or.mpr ⟨hh', hsum⟩⟩

section IFTCriteria

variable {a d : ℝ} {hd : d ≠ 0} {U : Set ℝ}
  {hU_comp : IsCompact U} {hU_nhds : U ∈ 𝓝 (0 : ℝ)}
  {h g : ℝ → ℝ} {hh_cont : ContinuousOn h U} {hg_cont : ContinuousOn g U}
  {hh_pos : ∀ u ∈ U, 0 < h u} {hh0 : h 0 = 1} {hg0 : g 0 = 0}

/-- Inverse Function Theorem neighborhood helper for 2-step maps on `Aff2`. -/
theorem twoStep_preimage_mem_nhds
    {step : Aff2 → ℝ → Aff2} {p : Aff2} {U : Set ℝ} {u₀ v₀ : ℝ}
    (hUU : U ×ˢ U ∈ 𝓝 (u₀, v₀)) {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ} (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0)
    (hf : HasStrictFDerivAt (fun uv : ℝ × ℝ ↦ (step (step p uv.2) uv.1).toProd)
      ((a₁₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + a₁₂ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (a₂₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + a₂₂ • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (u₀, v₀)) :
    Aff2.toProd ⁻¹' ((fun uv : ℝ × ℝ ↦ (step (step p uv.2) uv.1).toProd) '' (U ×ˢ U)) ∈
      𝓝 (step (step p v₀) u₀) := by
  set L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (a₁₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + a₁₂ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (a₂₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + a₂₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hinj : LinearMap.ker L.toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro ⟨u, v⟩ huv; rw [LinearMap.mem_ker] at huv
    have h1 : a₁₁ * u + a₁₂ * v = 0 := by simpa [L] using congrArg Prod.fst huv
    have h2 : a₂₁ * u + a₂₂ * v = 0 := by simpa [L] using congrArg Prod.snd huv
    have hu : u * (a₁₁ * a₂₂ - a₁₂ * a₂₁) = 0 := by linear_combination a₂₂ * h1 - a₁₂ * h2
    have hv : v * (a₁₁ * a₂₂ - a₁₂ * a₂₁) = 0 := by linear_combination a₁₁ * h2 - a₂₁ * h1
    exact Prod.ext ((mul_eq_zero.mp hu).resolve_right hdet) ((mul_eq_zero.mp hv).resolve_right hdet)
  let Lequiv := LinearEquiv.ofInjectiveEndo L.toLinearMap (LinearMap.ker_eq_bot.mp hinj)
  have himg : (fun uv : ℝ × ℝ ↦ (step (step p uv.2) uv.1).toProd) '' (U ×ˢ U) ∈
      𝓝 (step (step p v₀) u₀).toProd := by
    rw [← hf.map_nhds_eq_of_equiv (f' := Lequiv.toContinuousLinearEquiv)]
    exact Filter.image_mem_map hUU
  exact Aff2.isOpenEmbedding_toProd.continuous.continuousAt.preimage_mem_nhds himg

/-- Preimage points of the 2-step map lie in `sys.reachableAt 2 p`. -/
theorem twoStep_preimage_subset_reachableAt
    {U : Set ℝ} (sys : LinearControlSystem 𝓘(ℝ, ℝ × ℝ) Aff2 U) (p : Aff2) :
    Aff2.toProd ⁻¹' ((fun uv : ℝ × ℝ ↦ (sys.f (sys.f p uv.2) uv.1).toProd) '' (U ×ˢ U)) ⊆
      sys.reachableAt 2 p := by
  rintro q ⟨⟨u, v⟩, ⟨hu, hv⟩, hq_eq⟩
  rw [sys.reachableAt_def, DiscreteControlSystem.mem_reachableAt_iff]
  refine ⟨fun j ↦ if j = 0 then ⟨v, hv⟩ else ⟨u, hu⟩, ?_⟩
  simp only [DiscreteControlSystem.traj_succ, DiscreteControlSystem.traj_zero, ↓reduceIte,
    one_ne_zero, sys.toDiscreteControlSystem_f]
  exact Aff2.toProd_injective hq_eq

/-- Strict Fréchet derivative of the 2-step forward map `(u, v) ↦ f_u(f_v(1))` at `(0, 0)`
(`main.tex:960-976`). -/
theorem aff2_hasStrictFDerivAt_twoStep {h' g' : ℝ}
    (hh' : HasStrictDerivAt h h' 0) (hg' : HasStrictDerivAt g g' 0) :
    let sys := aff2LinearSystem a d hd hU_comp hU_nhds h g hh_cont hg_cont hh_pos hh0 hg0
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      ((h' • ContinuousLinearMap.fst ℝ ℝ ℝ) + (h' • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
        ((g' • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          ((a * h' + d * g') • ContinuousLinearMap.snd ℝ ℝ ℝ))
    HasStrictFDerivAt (fun uv : ℝ × ℝ ↦ (sys.f (sys.f 1 uv.2) uv.1).toProd) L (0, 0) := by
  intro sys L
  have hhu := hh'.comp_hasStrictFDerivAt ((0 : ℝ), (0 : ℝ))
    (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hhv := hh'.comp_hasStrictFDerivAt ((0 : ℝ), (0 : ℝ))
    (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hprod_x : HasStrictFDerivAt (fun uv : ℝ × ℝ ↦ h uv.1 * h uv.2)
      ((h' • ContinuousLinearMap.fst ℝ ℝ ℝ) + (h' • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) :=
    hasStrictFDerivAt_of_eq (hhu.mul hhv) (by ext <;> simp [hh0])
  have hprod_y :
      HasStrictFDerivAt (fun uv : ℝ × ℝ ↦ a * (h uv.2 - 1) + d * g uv.2 + g uv.1 * h uv.2)
      ((g' • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        ((a * h' + d * g') • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) :=
    hasStrictFDerivAt_of_eq ((((hhv.sub_const 1).const_mul a).add
      ((hg'.comp_hasStrictFDerivAt ((0 : ℝ), (0 : ℝ))
        (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))).const_mul d)).add
      ((hg'.comp_hasStrictFDerivAt ((0 : ℝ), (0 : ℝ))
        (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).mul hhv))
      (by ext <;> simp [hh0, hg0])
  have hUU : U ×ˢ U ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
    rw [nhds_prod_eq]; exact Filter.prod_mem_prod hU_nhds hU_nhds
  refine (hprod_x.prodMk hprod_y).congr_of_eventuallyEq ?_
  filter_upwards [hUU] with uv ⟨hu, hv⟩
  have hix : (sys.f 1 uv.2).x = h uv.2 := by rw [aff2LinearSystem_f_x 1 hv, Aff2.one_x, mul_one]
  rw [Aff2.toProd_apply, Prod.mk.injEq, aff2LinearSystem_f_x _ hu, hix]
  refine ⟨rfl, ?_⟩; dsimp only [sys]
  rw [aff2LinearSystem_f_y, aff2LinearSystem_f_y, hix, Aff2.one_x, Aff2.one_y, mul_one]; ring

/-- `Proposition opennessofR` (`main.tex:956-982`): if `h'(0) ≠ 0` and `-a h'(0) ≠ g'(0)(d - 1)`,
then the reachable set `ℛ(1)` and controllable set `𝒞(1)` of the linear system on `Aff2` are
open. For sharpness against mere accessibility without these derivative conditions, see
`AffineCounterexample.lean`. -/
theorem aff2_isOpen_reachable_and_controllable_of_deriv {h' g' : ℝ}
    (hh' : HasStrictDerivAt h h' 0) (hg' : HasStrictDerivAt g g' 0)
    (hh'_ne : h' ≠ 0) (hcond : -a * h' ≠ g' * (d - 1)) :
    let sys := aff2LinearSystem a d hd hU_comp hU_nhds h g hh_cont hg_cont hh_pos hh0 hg0
    IsOpen (sys.reachable 1) ∧ IsOpen (sys.controllable 1) := by
  intro sys
  have hdet : h' * (a * h' + d * g') - h' * g' ≠ 0 := by
    rw [show h' * (a * h' + d * g') - h' * g' = h' * (a * h' + d * g' - g') by ring]
    exact mul_ne_zero hh'_ne fun h0 ↦ hcond (by linarith)
  have hnhds_pre := twoStep_preimage_mem_nhds
    (by rw [nhds_prod_eq]; exact Filter.prod_mem_prod hU_nhds hU_nhds) hdet
    (aff2_hasStrictFDerivAt_twoStep (hd := hd) (hU_comp := hU_comp) (hU_nhds := hU_nhds)
      (hh_cont := hh_cont) (hg_cont := hg_cont) (hh_pos := hh_pos) (hh0 := hh0) (hg0 := hg0)
      hh' hg')
  rw [show sys.f (sys.f 1 0) 0 = 1 by simp only [sys.f_zero, map_one]] at hnhds_pre
  have hnhds_reach2 : sys.reachableAt 2 1 ∈ 𝓝 (1 : Aff2) :=
    Filter.mem_of_superset hnhds_pre (twoStep_preimage_subset_reachableAt sys 1)
  refine ⟨?_, ?_⟩
  · rw [← sys.one_mem_interior_reachable_iff_isOpen, mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset hnhds_reach2 fun q hq ↦ ?_
    rw [sys.reachable_def, DiscreteControlSystem.mem_reachable_iff]
    exact ⟨2, by omega, by rwa [← sys.reachableAt_def]⟩
  · rw [← sys.one_mem_interior_controllable_iff_isOpen, mem_interior_iff_mem_nhds]
    have : IsTopologicalGroup Aff2 := topologicalGroup_of_lieGroup 𝓘(ℝ, ℝ × ℝ) ∞
    let ψ : Aff2 ≃ₜ Aff2 := (Homeomorph.inv Aff2).trans (sys.autNatPow 2).symm.toHomeomorph
    have hψ_nhds : ψ '' sys.reachableAt 2 1 ∈ 𝓝 (1 : Aff2) := by
      simpa [show ψ 1 = 1 by simp [ψ]] using ψ.isOpenMap.image_mem_nhds hnhds_reach2
    refine Filter.mem_of_superset hψ_nhds ?_
    rintro _ ⟨q, hq, rfl⟩; rw [sys.reachableAt_def, DiscreteControlSystem.mem_reachableAt_iff] at hq
    obtain ⟨seq, hseq⟩ := hq
    simp only [DiscreteControlSystem.traj_succ, DiscreteControlSystem.traj_zero,
      sys.toDiscreteControlSystem_f] at hseq
    rw [sys.controllable_def, DiscreteControlSystem.mem_controllable_iff]
    refine ⟨2, by omega, ?_⟩
    rw [DiscreteControlSystem.mem_controllableAt_iff]; refine ⟨seq, ?_⟩
    simp only [DiscreteControlSystem.traj_succ, DiscreteControlSystem.traj_zero,
      sys.toDiscreteControlSystem_f]
    rw [sys.transl (seq 0).1 (seq 0).2, sys.transl (seq 1).1 (seq 1).2, map_mul, ← mul_assoc,
      ← sys.transl (seq 1).1 (seq 1).2 (sys.f 1 (seq 0).1), hseq, ← sys.autNatPow_one,
      ← sys.autNatPow_add 1 1, show sys.autNatPow (1 + 1) (ψ q) = q⁻¹ from
        (sys.autNatPow 2).apply_symm_apply q⁻¹, mul_inv_cancel]

private theorem aff2_extChartAt_apply (q p : Aff2) :
    extChartAt 𝓘(ℝ, ℝ × ℝ) q p = p.toProd := by
  have hp := Aff2.isOpenEmbedding_toProd.isLocalHomeomorph
  change hp.chartedSpaceComap.chartAt q p = Aff2.toProd p
  rw [hp.chartAt_chartedSpaceComap_apply]; rfl

private theorem aff2_mfderiv_curve_at_zero {ψ : ℝ → Aff2} {w : ℝ × ℝ}
    (hψ_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ψ 0)
    (hderiv : HasDerivAt (fun v : ℝ ↦ (ψ v).toProd) w 0) :
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ψ 0 (1 : ℝ) : ℝ × ℝ) = w := by
  have hchart : ((extChartAt 𝓘(ℝ, ℝ × ℝ) (ψ 0)) ∘ ψ ∘ (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).symm) =
      fun v : ℝ ↦ (ψ v).toProd := by
    funext v
    change (extChartAt 𝓘(ℝ, ℝ × ℝ) (ψ 0)) (ψ ((extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).symm v)) = _
    rw [aff2_extChartAt_apply]; rfl
  have hf := hψ_md.mfderiv_eq_fderiv_extChartAt_conj (y := ψ 0) rfl
  have hpt : (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)) 0 = (0 : ℝ) := rfl
  exact (congrArg (fun L : ℝ →L[ℝ] ℝ × ℝ ↦ L (1 : ℝ)) hf).trans <| by
    rw [hchart, hpt, hderiv.hasFDerivAt.fderiv]; simp

private theorem aff2_mfderiv_self_eq {ψ : Aff2 → Aff2} {Ψ : ℝ × ℝ → ℝ × ℝ}
    {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {q : Aff2}
    (hψ_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ψ q)
    (hψ_eq : ∀ z : Aff2, (ψ z).toProd = Ψ z.toProd)
    (hΨ : HasFDerivAt Ψ L q.toProd) :
    ∀ v : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ψ q v : ℝ × ℝ) = L v := by
  intro v
  have hchart : ((extChartAt 𝓘(ℝ, ℝ × ℝ) (ψ q)) ∘ ψ ∘ (extChartAt 𝓘(ℝ, ℝ × ℝ) q).symm) =ᶠ[
      𝓝 q.toProd] Ψ := by
    have htgt : (extChartAt 𝓘(ℝ, ℝ × ℝ) q).target ∈ 𝓝 (extChartAt 𝓘(ℝ, ℝ × ℝ) q q) :=
      (isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q)
    rw [aff2_extChartAt_apply] at htgt
    filter_upwards [htgt] with w hw
    change (extChartAt 𝓘(ℝ, ℝ × ℝ) (ψ q)) (ψ ((extChartAt 𝓘(ℝ, ℝ × ℝ) q).symm w)) = Ψ w
    rw [aff2_extChartAt_apply, hψ_eq, ← aff2_extChartAt_apply q,
      (extChartAt 𝓘(ℝ, ℝ × ℝ) q).right_inv hw]
  have hf := hψ_md.mfderiv_eq_fderiv_extChartAt_conj (y := ψ q) rfl
  have hpt : (extChartAt 𝓘(ℝ, ℝ × ℝ) q) q = q.toProd := aff2_extChartAt_apply q q
  have hfd : fderiv ℝ ((extChartAt 𝓘(ℝ, ℝ × ℝ) (ψ q)) ∘ ψ ∘ (extChartAt 𝓘(ℝ, ℝ × ℝ) q).symm)
      ((extChartAt 𝓘(ℝ, ℝ × ℝ) q) q) = L := by
    rw [hpt]; exact (hΨ.congr_of_eventuallyEq hchart).fderiv
  exact congrArg (fun T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ T v) (hf.trans hfd)

/-- `Proposition accesscriteria` (`main.tex:855-952`): if `h'(0) ≠ 0` and `-a h'(0) ≠ g'(0)(d - 1)`,
then the linear system on `Aff2` is accessible (proved via `jakubczykSontag_accessible` and linear
independence of the 1-step and 2-step adjoint frames). -/
theorem aff2_isAccessible_of_deriv
    {a d : ℝ} {hd : d ≠ 0} {U O : Set ℝ}
    (hO_open : IsOpen O) (hU_sub : U ⊆ O) (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) (hU_nhds : U ∈ 𝓝 (0 : ℝ))
    {h g : ℝ → ℝ} (hh_cd : ContDiffOn ℝ ∞ h O) (hg_cd : ContDiffOn ℝ ∞ g O)
    (hh_pos : ∀ u ∈ O, 0 < h u) (hh0 : h 0 = 1) (hg0 : g 0 = 0)
    {h' g' : ℝ} (hh' : HasDerivAt h h' 0) (hg' : HasDerivAt g g' 0)
    (hh'_ne : h' ≠ 0) (hcond : -a * h' ≠ g' * (d - 1)) :
    (aff2LinearSystem a d hd hU_comp hU_nhds h g (hh_cd.continuousOn.mono hU_sub)
      (hg_cd.continuousOn.mono hU_sub) (fun u hu ↦ hh_pos u (hU_sub hu)) hh0 hg0).IsAccessible := by
  let hh_cont := hh_cd.continuousOn.mono hU_sub
  let hg_cont := hg_cd.continuousOn.mono hU_sub
  let hh_posU : ∀ u ∈ U, 0 < h u := fun u hu ↦ hh_pos u (hU_sub hu)
  let sys := aff2LinearSystem a d hd hU_comp hU_nhds h g hh_cont hg_cont hh_posU hh0 hg0
  let I := 𝓘(ℝ, ℝ × ℝ)
  have h0U : (0 : ℝ) ∈ U := mem_of_mem_nhds hU_nhds
  have h0O : (0 : ℝ) ∈ O := hU_sub h0U
  have hf_x : ∀ (z : Aff2) {u : ℝ}, u ∈ O → (sys.f z u).x = h u * z.x := fun z {u} hu ↦
    aff2LinearSystem_f_x_of_pos z (hh_pos u hu)
  have hf_y : ∀ (z : Aff2) (u : ℝ), (sys.f z u).y = a * (z.x - 1) + d * z.y + g u * z.x :=
    fun z u ↦ aff2LinearSystem_f_y z u
  have hp := Aff2.isOpenEmbedding_toProd.isLocalHomeomorph
  have hx_md : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun p : Aff2 ↦ p.x) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff.comp hp.contMDiff_chartedSpaceComap).congr
      fun p ↦ by simp [Aff2.toProd_apply]
  have hy_md : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun p : Aff2 ↦ p.y) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff.comp hp.contMDiff_chartedSpaceComap).congr
      fun p ↦ by simp [Aff2.toProd_apply]
  have hx_cont : Continuous (fun p : Aff2 ↦ p.x) := hx_md.continuous
  have hy_cont : Continuous (fun p : Aff2 ↦ p.y) := hy_md.continuous
  let φ : ∀ u ∈ O, Aff2 ≃ₘ^∞⟮I, I⟯ Aff2 := fun u hu ↦
    { toFun := fun p ↦ sys.f p u
      invFun := fun q ↦ ⟨q.x / h u, div_pos q.hx (hh_pos u hu),
        (-a / d) * (q.x / h u - 1) + (q.y - g u * (q.x / h u)) / d⟩
      left_inv := fun p ↦ Aff2.toProd_injective <| by
        simp only [Aff2.toProd_apply, hf_x _ hu, hf_y]
        refine Prod.ext (by field_simp [(hh_pos u hu).ne']) ?_
        field_simp [hd, (hh_pos u hu).ne']; ring
      right_inv := fun q ↦ Aff2.toProd_injective <| by
        simp only [Aff2.toProd_apply, hf_x _ hu, hf_y]
        refine Prod.ext (by field_simp [(hh_pos u hu).ne']) ?_
        field_simp [hd, (hh_pos u hu).ne']; ring
      contMDiff_toFun := by
        rw [hp.contMDiff_chartedSpaceComap_iff]
        refine ⟨?_, ?_⟩
        · rw [Aff2.isOpenEmbedding_toProd.isEmbedding.continuous_iff]
          refine (((continuous_const (y := h u)).mul hx_cont).prodMk
            ((((continuous_const (y := a)).mul (hx_cont.sub (continuous_const (y := (1 : ℝ))))).add
              ((continuous_const (y := d)).mul hy_cont)).add
              ((continuous_const (y := g u)).mul hx_cont))).congr fun p ↦ ?_
          change _ = (sys.f p u).toProd
          simp only [Aff2.toProd_apply, hf_x p hu, hf_y]
          rfl
        · refine (((contMDiff_const (c := h u)).mul hx_md).prodMk_space
            ((((contMDiff_const (c := a)).mul (hx_md.sub (contMDiff_const (c := (1 : ℝ))))).add
              ((contMDiff_const (c := d)).mul hy_md)).add
              ((contMDiff_const (c := g u)).mul hx_md))).congr fun p ↦ ?_
          change (sys.f p u).toProd = _
          simp only [Aff2.toProd_apply, hf_x p hu, hf_y]
          rfl
      contMDiff_invFun := by
        rw [hp.contMDiff_chartedSpaceComap_iff]
        refine ⟨?_, ?_⟩
        · rw [Aff2.isOpenEmbedding_toProd.isEmbedding.continuous_iff]
          refine ((hx_cont.div_const (h u)).prodMk
            (((continuous_const (y := (-a / d))).mul
              ((hx_cont.div_const (h u)).sub (continuous_const (y := (1 : ℝ))))).add
              ((hy_cont.sub ((continuous_const (y := g u)).mul
                (hx_cont.div_const (h u)))).div_const d))).congr fun q ↦ ?_
          change _ = (⟨q.x / h u, div_pos q.hx (hh_pos u hu),
            (-a / d) * (q.x / h u - 1) + (q.y - g u * (q.x / h u)) / d⟩ : Aff2).toProd
          simp only [Aff2.toProd_apply]
          rfl
        · refine ((hx_md.div_const (h u)).prodMk_space
            (((contMDiff_const (c := (-a / d))).mul
              ((hx_md.div_const (h u)).sub (contMDiff_const (c := (1 : ℝ))))).add
              ((hy_md.sub ((contMDiff_const (c := g u)).mul
                (hx_md.div_const (h u)))).div_const d))).congr fun q ↦ ?_
          change (⟨q.x / h u, div_pos q.hx (hh_pos u hu),
            (-a / d) * (q.x / h u - 1) + (q.y - g u * (q.x / h u)) / d⟩ : Aff2).toProd = _
          simp only [Aff2.toProd_apply]
          rfl }
  have hφ : ∀ u (hu : u ∈ O) (p : Aff2), φ u hu p = sys.f p u := fun _ _ _ ↦ rfl
  have hf_smooth :
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (Function.uncurry sys.f) (Set.univ ×ˢ O) := by
    have hopen : IsOpen (Set.univ ×ˢ O : Set (Aff2 × ℝ)) := isOpen_univ.prod hO_open
    intro ⟨p₀, u₀⟩ ⟨_, hu₀⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [contMDiffAt_iff]
    refine ⟨?_, ?_⟩
    · have hcontOn : ContinuousOn (Function.uncurry sys.f) (Set.univ ×ˢ O) := by
        rw [Aff2.isOpenEmbedding_toProd.isEmbedding.continuousOn_iff]
        have heq : Set.EqOn (Aff2.toProd ∘ Function.uncurry sys.f)
            (fun w : Aff2 × ℝ ↦
              (h w.2 * w.1.x, a * (w.1.x - 1) + d * w.1.y + g w.2 * w.1.x))
            (Set.univ ×ˢ O) := fun ⟨p, u⟩ ⟨_, hu⟩ ↦ by
          simp only [Function.comp_apply, Function.uncurry_apply_pair, Aff2.toProd_apply,
            hf_x p hu, hf_y]
        have hch : ContinuousOn (fun w : Aff2 × ℝ ↦ h w.2) (Set.univ ×ˢ O) :=
          hh_cd.continuousOn.comp continuous_snd.continuousOn fun _ hw ↦ hw.2
        have hcg : ContinuousOn (fun w : Aff2 × ℝ ↦ g w.2) (Set.univ ×ˢ O) :=
          hg_cd.continuousOn.comp continuous_snd.continuousOn fun _ hw ↦ hw.2
        exact ((hch.mul (hx_cont.comp continuous_fst).continuousOn).prodMk
          (((continuousOn_const.mul ((hx_cont.comp continuous_fst).continuousOn.sub
            continuousOn_const)).add (continuousOn_const.mul
            (hy_cont.comp continuous_fst).continuousOn)).add
            (hcg.mul (hx_cont.comp continuous_fst).continuousOn))).congr heq
      exact hcontOn.continuousAt (hopen.mem_nhds ⟨trivial, hu₀⟩)
    · let Φ : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun w ↦
        (h w.2 * w.1.1, a * (w.1.1 - 1) + d * w.1.2 + g w.2 * w.1.1)
      have hΦ_cdOn : ContDiffOn ℝ ∞ Φ (Set.univ ×ˢ O) := by
        have hx1 : ContDiffOn ℝ ∞ (fun w : (ℝ × ℝ) × ℝ ↦ w.1.1) (Set.univ ×ˢ O) :=
          (contDiff_fst.comp contDiff_fst).contDiffOn
        have hy1 : ContDiffOn ℝ ∞ (fun w : (ℝ × ℝ) × ℝ ↦ w.1.2) (Set.univ ×ˢ O) :=
          (contDiff_snd.comp contDiff_fst).contDiffOn
        have hh2 : ContDiffOn ℝ ∞ (fun w : (ℝ × ℝ) × ℝ ↦ h w.2) (Set.univ ×ˢ O) :=
          hh_cd.comp contDiff_snd.contDiffOn fun _ hw ↦ hw.2
        have hg2 : ContDiffOn ℝ ∞ (fun w : (ℝ × ℝ) × ℝ ↦ g w.2) (Set.univ ×ˢ O) :=
          hg_cd.comp contDiff_snd.contDiffOn fun _ hw ↦ hw.2
        exact (hh2.mul hx1).prodMk (((contDiffOn_const.mul (hx1.sub contDiffOn_const)).add
          (contDiffOn_const.mul hy1)).add (hg2.mul hx1))
      have hΦ_at : ContDiffAt ℝ ∞ Φ (extChartAt (I.prod 𝓘(ℝ, ℝ)) (p₀, u₀) (p₀, u₀)) :=
        hΦ_cdOn.contDiffAt ((isOpen_univ.prod hO_open).mem_nhds ⟨trivial, hu₀⟩)
      have hev : (extChartAt I (sys.f p₀ u₀) ∘ Function.uncurry sys.f ∘
            (extChartAt (I.prod 𝓘(ℝ, ℝ)) (p₀, u₀)).symm) =ᶠ[𝓝
            (extChartAt (I.prod 𝓘(ℝ, ℝ)) (p₀, u₀) (p₀, u₀))] Φ := by
        have htgt : (extChartAt I p₀).target ×ˢ O ∈
            𝓝 (extChartAt (I.prod 𝓘(ℝ, ℝ)) (p₀, u₀) (p₀, u₀)) := by
          rw [nhds_prod_eq]
          exact Filter.prod_mem_prod ((isOpen_extChartAt_target p₀).mem_nhds
            (mem_extChartAt_target p₀)) (hO_open.mem_nhds hu₀)
        filter_upwards [htgt] with ⟨z, v⟩ ⟨hz, hv⟩
        change (extChartAt I (sys.f p₀ u₀)) (sys.f ((extChartAt I p₀).symm z) v) = Φ (z, v)
        rw [aff2_extChartAt_apply]
        have hzp : ((extChartAt I p₀).symm z).toProd = z := by
          rw [← aff2_extChartAt_apply p₀]; exact (extChartAt I p₀).right_inv hz
        rw [Aff2.toProd_apply] at hzp
        simp only [Aff2.toProd_apply, Φ, hf_x _ hv, hf_y]
        have hx : ((extChartAt I p₀).symm z).x = z.1 := congrArg Prod.fst hzp
        have hy : ((extChartAt I p₀).symm z).y = z.2 := congrArg Prod.snd hzp
        rw [hx, hy]
      exact (hΦ_at.congr_of_eventuallyEq hev).contDiffWithinAt
  let sysSmooth := smoothControlSystem hU_sub hU_nhds sys.f φ hφ
  have htraj_eq : ∀ (k : ℕ) (p : Aff2) (u : ControlSeq U),
      sys.toDiscreteControlSystem.traj k p u = sysSmooth.traj k p u := by
    intro k p u
    induction k with
    | zero => simp [DiscreteControlSystem.traj_zero]
    | succ k ih =>
      rw [DiscreteControlSystem.traj_succ, DiscreteControlSystem.traj_succ, ih,
        sys.toDiscreteControlSystem_f, smoothControlSystem_f]
  have hr_eq (p : Aff2) : sys.toDiscreteControlSystem.reachable p = sysSmooth.reachable p := by
    ext q
    rw [DiscreteControlSystem.mem_reachable_iff, DiscreteControlSystem.mem_reachable_iff]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    rw [DiscreteControlSystem.mem_reachableAt_iff, DiscreteControlSystem.mem_reachableAt_iff]
    exact exists_congr fun u ↦ by rw [htraj_eq]
  have hc_eq (p : Aff2) :
      sys.toDiscreteControlSystem.controllable p = sysSmooth.controllable p := by
    ext q
    rw [DiscreteControlSystem.mem_controllable_iff, DiscreteControlSystem.mem_controllable_iff]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    rw [DiscreteControlSystem.mem_controllableAt_iff, DiscreteControlSystem.mem_controllableAt_iff]
    exact exists_congr fun u ↦ by rw [htraj_eq]
  have hacc_eq : sys.IsAccessible ↔ sysSmooth.IsAccessible := by
    rw [sys.isAccessible_def, DiscreteControlSystem.isAccessible_def,
      DiscreteControlSystem.isAccessible_def, DiscreteControlSystem.isForwardAccessible_def,
      DiscreteControlSystem.isForwardAccessible_def,
      DiscreteControlSystem.isBackwardAccessible_def,
      DiscreteControlSystem.isBackwardAccessible_def]
    simp only [hr_eq, hc_eq]
  rw [hacc_eq, jakubczykSontag_accessible I hO_open hU_sub hU_comp hU_conv hU_nhds sys.f
    hf_smooth φ hφ]
  let h'_fn : ℝ → ℝ := fun _ ↦ h'
  let g'_fn : ℝ → ℝ := fun _ ↦ g'
  have hgenPlus (q : Aff2) :
      (forwardGen I O sys.f φ hφ 0 h0O q 1 : ℝ × ℝ) = aff2VecPlus a d h h'_fn g g'_fn 0 q := by
    rw [forwardGen_eq_mfderiv]
    let ψ : ℝ → Aff2 := fun v ↦ (φ 0 h0O).symm (sys.f q v)
    have hψ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I ψ 0 :=
      ((φ 0 h0O).symm.contMDiff.contMDiffAt.comp 0
        ((hf_smooth.contMDiffAt ((isOpen_univ.prod hO_open).mem_nhds ⟨trivial, h0O⟩)).comp 0
          (contMDiffAt_const.prodMk contMDiffAt_id))).mdifferentiableAt (by simp)
    have hcomp := (aff2_hasDerivAt_comp_symm (a := a) (hd := hd) (hU_comp := hU_comp)
      (hU_nhds := hU_nhds) (hh_cont := hh_cont) (hg_cont := hg_cont) (hh_pos := hh_posU)
      (hh0 := hh0) (hg0 := hg0) q h0U
      (Filter.eventually_of_mem hU_nhds fun {v} hv ↦ by simpa only [zero_add] using hv)
      (h' := h'_fn) (g' := g'_fn) hh' hg').1
    have heq_symm : (fun v ↦ (ψ v).toProd) =
        (fun v ↦ ((sys.homeomorphStep 0 h0U).symm (sys.f q (0 + v))).toProd) := funext fun v ↦ by
      have hinv : ∀ z : Aff2, (φ 0 h0O).symm z = (sys.homeomorphStep 0 h0U).symm z := fun z ↦ by
        apply Aff2.ext
        · rw [← aff2LinearSystem_reverse_f_eq_symm, (aff2LinearSystem_reverse_f_coords z h0U).1]
          rfl
        · rw [← aff2LinearSystem_reverse_f_eq_symm, (aff2LinearSystem_reverse_f_coords z h0U).2]
          rfl
      simp only [ψ, zero_add, hinv]
    exact aff2_mfderiv_curve_at_zero hψ_md (heq_symm ▸ hcomp)
  have hgenMinus (q : Aff2) :
      (backwardGen I O φ 0 h0O q 1 : ℝ × ℝ) = aff2VecMinus h h'_fn g'_fn 0 q := by
    let ψ : ℝ → Aff2 := fun v ↦ sys.f (sys.reverse.f q v) 0
    have hψ_ev : ∀ᶠ v in 𝓝 (0 : ℝ), ∃ hv : v ∈ O, ψ v = (φ 0 h0O) ((φ v hv).symm q) := by
      filter_upwards [hO_open.mem_nhds h0O, hU_nhds] with v hvO hvU
      refine ⟨hvO, ?_⟩
      rw [hφ 0 h0O]
      have hsymm : (φ v hvO).symm q = sys.reverse.f q v := by
        rw [aff2LinearSystem_reverse_f_eq_symm q hvU]
        apply Aff2.ext
        · change ((φ v hvO).symm q).x = ((sys.homeomorphStep v hvU).symm q).x
          rw [← aff2LinearSystem_reverse_f_eq_symm, (aff2LinearSystem_reverse_f_coords q hvU).1]
          rfl
        · change ((φ v hvO).symm q).y = ((sys.homeomorphStep v hvU).symm q).y
          rw [← aff2LinearSystem_reverse_f_eq_symm, (aff2LinearSystem_reverse_f_coords q hvU).2]
          rfl
      rw [hsymm]
    rw [backwardGen_eq_mfderiv_of_eventuallyEq I hO_open φ h0O q 1 hψ_ev]
    have hrevF_cd : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (Function.uncurry (revF O φ))
        (Set.univ ×ˢ O) :=
      contMDiffOn_uncurry_revF I hO_open sys.f hf_smooth φ hφ
    have hψ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I ψ 0 := by
      have hrev0 : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun v ↦ revF O φ q v) 0 :=
        (hrevF_cd.contMDiffAt ((isOpen_univ.prod hO_open).mem_nhds ⟨trivial, h0O⟩)).comp 0
          (contMDiffAt_const.prodMk contMDiffAt_id)
      have hcomp := ((φ 0 h0O).contMDiff.contMDiffAt.comp 0 hrev0).mdifferentiableAt (by simp)
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hψ_ev] with v ⟨hvO, hv_eq⟩
      simp only [Function.comp_apply, revF_of_mem φ hvO, hv_eq]
    have hcomp2 := (aff2_hasDerivAt_comp_symm (a := a) (hd := hd) (hU_comp := hU_comp)
      (hU_nhds := hU_nhds) (hh_cont := hh_cont) (hg_cont := hg_cont) (hh_pos := hh_posU)
      (hh0 := hh0) (hg0 := hg0) q h0U
      (Filter.eventually_of_mem hU_nhds fun {v} hv ↦ by simpa only [zero_add] using hv)
      (h' := h'_fn) (g' := g'_fn) hh' hg').2
    exact aff2_mfderiv_curve_at_zero hψ_md (by
      simpa only [zero_add] using hcomp2)
  let Lf : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let Linv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((-a / d) • ContinuousLinearMap.fst ℝ ℝ ℝ + d⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hmf_inv (q : Aff2) (v : ℝ × ℝ) :
      (mfderiv I I (⇑(φ 0 h0O).symm) q v : ℝ × ℝ) = Linv v := by
    refine aff2_mfderiv_self_eq
      (Ψ := fun w : ℝ × ℝ ↦ (w.1, (-a / d) * (w.1 - 1) + d⁻¹ * w.2))
      ((φ 0 h0O).symm.mdifferentiable (by simp) q) ?_ ?_ v
    · intro z
      have h := congrArg Aff2.toProd ((aff2LinearSystem_reverse_f_eq_symm (a := a) (hd := hd)
        (hU_comp := hU_comp) (hU_nhds := hU_nhds) (hh_cont := hh_cont) (hg_cont := hg_cont)
        (hh_pos := hh_posU) (hh0 := hh0) (hg0 := hg0) z h0U).symm)
      have hc := aff2LinearSystem_reverse_f_coords (a := a) (hd := hd)
        (hU_comp := hU_comp) (hU_nhds := hU_nhds) (hh_cont := hh_cont) (hg_cont := hg_cont)
        (hh_pos := hh_posU) (hh0 := hh0) (hg0 := hg0) z h0U
      have hsymm_eq : (φ 0 h0O).symm z = (sys.homeomorphStep 0 h0U).symm z := by
        apply Aff2.ext
        · rw [← aff2LinearSystem_reverse_f_eq_symm, hc.1]; rfl
        · rw [← aff2LinearSystem_reverse_f_eq_symm, hc.2]; rfl
      rw [hsymm_eq]
      simp only [Aff2.toProd_apply] at h ⊢
      rw [h, hc.1, hc.2, hh0, hg0]
      exact Prod.ext (by simp) (by simp [div_eq_inv_mul])
    · have hf1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := q.toProd)
      have hf2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := q.toProd)
      convert hf1.prodMk (((hf1.sub_const 1).const_mul (-a / d)).add (hf2.const_mul d⁻¹)) using 1
      ext <;> simp
  have hmf_fwd (q : Aff2) (v : ℝ × ℝ) :
      (mfderiv I I (⇑(φ 0 h0O)) q v : ℝ × ℝ) = Lf v := by
    refine aff2_mfderiv_self_eq
      (Ψ := fun w : ℝ × ℝ ↦ (w.1, a * (w.1 - 1) + d * w.2))
      ((φ 0 h0O).mdifferentiable (by simp) q) ?_ ?_ v
    · intro z
      simp only [Aff2.toProd_apply, hφ 0 h0O, hf_x z h0O, hf_y, hh0, hg0]
      exact Prod.ext (by ring) (by ring)
    · have hf1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := q.toProd)
      have hf2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := q.toProd)
      convert hf1.prodMk (((hf1.sub_const 1).const_mul a).add (hf2.const_mul d)) using 1
      ext <;> simp
  have hLinv_mul (v : ℝ × ℝ) :
      Linv v = ((aff2StepJacobianInv a d h g 0).mulVec ![v.1, v.2] 0,
        (aff2StepJacobianInv a d h g 0).mulVec ![v.1, v.2] 1) := by
    ext <;> simp [Linv, aff2StepJacobianInv, hh0, hg0, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
  have hLf_mul (v : ℝ × ℝ) :
      Lf v = ((aff2StepJacobian a d h g 0).mulVec ![v.1, v.2] 0,
        (aff2StepJacobian a d h g 0).mulVec ![v.1, v.2] 1) := by
    ext <;> simp [Lf, aff2StepJacobian, hh0, hg0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hLinv_sq (v : ℝ × ℝ) :
      Linv (Linv v) =
        (((aff2StepJacobianInv a d h g 0 * aff2StepJacobianInv a d h g 0).mulVec ![v.1, v.2]) 0,
         ((aff2StepJacobianInv a d h g 0 * aff2StepJacobianInv a d h g 0).mulVec
           ![v.1, v.2]) 1) := by
    simp only [hLinv_mul]
    ext <;> simp [aff2StepJacobianInv, hh0, hg0, Matrix.mulVec, Matrix.mul_apply,
      dotProduct, Fin.sum_univ_two]; ring
  have hLf_sq (v : ℝ × ℝ) :
      Lf (Lf v) =
        (((aff2StepJacobian a d h g 0 * aff2StepJacobian a d h g 0).mulVec ![v.1, v.2]) 0,
        ((aff2StepJacobian a d h g 0 * aff2StepJacobian a d h g 0).mulVec ![v.1, v.2]) 1) := by
    simp only [hLf_mul]
    ext <;> simp [aff2StepJacobian, hh0, hg0, Matrix.mulVec, Matrix.mul_apply,
      dotProduct, Fin.sum_univ_two]; ring
  let w1 : Fin 1 → ℝ := fun _ ↦ 0
  let w2 : Fin 2 → ℝ := fun _ ↦ 0
  have hw1 : ∀ i : Fin 1, w1 i ∈ O := fun _ ↦ h0O
  have hw2 : ∀ i : Fin 2, w2 i ∈ O := fun _ ↦ h0O
  have had1P (p : Aff2) :
      (adForwardVec I O sys.f φ hφ w1 hw1 0 h0O p 1 : ℝ × ℝ) =
        aff2Ad1Plus a d h h'_fn g g'_fn 0 0 p := by
    rw [adForwardVec_eq_mfderiv]
    have htr : finTraj_smooth sys.f 1 p w1 = sys.f p 0 := by
      simp only [finTraj_smooth_succ, finTraj_smooth_zero, Fin.init_def, w1]
    have hsymm_fn : ⇑(finTrajDiffeo I O φ 1 w1 hw1).symm = ⇑(φ 0 h0O).symm := funext fun q ↦ by
      rw [finTrajDiffeo_one_symm]
    rw [htr, hsymm_fn, hgenPlus (sys.f p 0), hmf_inv, hLinv_mul]
    have had := aff2_ad1Plus_eq_invJacobian_mulVec (a := a) (hd := hd) (hU_comp := hU_comp)
      (hU_nhds := hU_nhds) (hh_cont := hh_cont) (hg_cont := hg_cont) (hh_pos := hh_posU)
      (hh0 := hh0) (hg0 := hg0) h'_fn g'_fn p (u₀ := 0) h0U
    exact Prod.ext (congrFun had 0).symm (congrFun had 1).symm
  have had2P (p : Aff2) :
      (adForwardVec I O sys.f φ hφ w2 hw2 0 h0O p 1 : ℝ × ℝ) =
        aff2Ad2Plus a d h h'_fn g g'_fn 0 0 0 p := by
    rw [adForwardVec_eq_mfderiv]
    have htr : finTraj_smooth sys.f 2 p w2 = sys.f (sys.f p 0) 0 := by
      simp only [finTraj_smooth_succ, finTraj_smooth_zero, Fin.init_def, w2]
    have hsymm_fn : ⇑(finTrajDiffeo I O φ 2 w2 hw2).symm =
        ⇑(φ 0 h0O).symm ∘ ⇑(φ 0 h0O).symm := funext fun q ↦ by
      dsimp only [Function.comp_apply]
      rw [finTrajDiffeo_two_symm]
    rw [htr, hsymm_fn,
      mfderiv_comp _ ((φ 0 h0O).symm.mdifferentiable (by simp) _)
        ((φ 0 h0O).symm.mdifferentiable (by simp) _),
      ContinuousLinearMap.comp_apply, hgenPlus (sys.f (sys.f p 0) 0),
      hmf_inv, hmf_inv, hLinv_sq]
    have had := aff2_ad2Plus_eq (a := a) (hd := hd) (hU_comp := hU_comp)
      (hU_nhds := hU_nhds) (hh_cont := hh_cont) (hg_cont := hg_cont) (hh_pos := hh_posU)
      (hh0 := hh0) (hg0 := hg0) h'_fn g'_fn p (u₀ := 0) h0U h0U
    exact Prod.ext (congrFun had 0).symm (congrFun had 1).symm
  have hrev_eq (q : Aff2) : revF O φ q 0 = sys.reverse.f q 0 := by
    rw [revF_of_mem φ h0O, aff2LinearSystem_reverse_f_eq_symm q h0U]
    apply Aff2.ext
    · change ((φ 0 h0O).symm q).x = ((sys.homeomorphStep 0 h0U).symm q).x
      rw [← aff2LinearSystem_reverse_f_eq_symm, (aff2LinearSystem_reverse_f_coords q h0U).1]; rfl
    · change ((φ 0 h0O).symm q).y = ((sys.homeomorphStep 0 h0U).symm q).y
      rw [← aff2LinearSystem_reverse_f_eq_symm, (aff2LinearSystem_reverse_f_coords q h0U).2]; rfl
  have had1M (p : Aff2) :
      (adBackwardVec I O φ w1 hw1 0 h0O p 1 : ℝ × ℝ) =
        aff2Ad1Minus a d h h'_fn g g'_fn 0 0 p := by
    rw [adBackwardVec_eq_mfderiv]
    have htr : finTraj_smooth (revF O φ) 1 p w1 = sys.reverse.f p 0 := by
      simp only [finTraj_smooth_succ, finTraj_smooth_zero, Fin.init_def, hrev_eq, w1]
    have hsymm_fn : ⇑(finTrajDiffeo I O (φ_rev O φ) 1 w1 hw1).symm = ⇑(φ 0 h0O) :=
      funext fun q ↦ by
        rw [finTrajDiffeo_one_symm, φ_rev_symm_apply]
    rw [htr, hsymm_fn, hgenMinus (sys.reverse.f p 0), hmf_fwd, hLf_mul]
    have had := aff2_ad1Minus_eq (a := a) (hd := hd) (hU_comp := hU_comp)
      (hU_nhds := hU_nhds) (hh_cont := hh_cont) (hg_cont := hg_cont) (hh_pos := hh_posU)
      (hh0 := hh0) (hg0 := hg0) h'_fn g'_fn p (u₀ := 0) h0U
    exact Prod.ext (congrFun had 0).symm (congrFun had 1).symm
  have had2M (p : Aff2) :
      (adBackwardVec I O φ w2 hw2 0 h0O p 1 : ℝ × ℝ) =
        aff2Ad2Minus a d h h'_fn g g'_fn 0 0 0 p := by
    rw [adBackwardVec_eq_mfderiv]
    have htr : finTraj_smooth (revF O φ) 2 p w2 =
        sys.reverse.f (sys.reverse.f p 0) 0 := by
      simp only [finTraj_smooth_succ, finTraj_smooth_zero, Fin.init_def, hrev_eq, w2]
    have hsymm_fn : ⇑(finTrajDiffeo I O (φ_rev O φ) 2 w2 hw2).symm =
        ⇑(φ 0 h0O) ∘ ⇑(φ 0 h0O) := funext fun q ↦ by
      dsimp only [Function.comp_apply]
      rw [finTrajDiffeo_two_symm, φ_rev_symm_apply, φ_rev_symm_apply]
    rw [htr, hsymm_fn,
      mfderiv_comp _ ((φ 0 h0O).mdifferentiable (by simp) _)
        ((φ 0 h0O).mdifferentiable (by simp) _),
      ContinuousLinearMap.comp_apply, hgenMinus (sys.reverse.f (sys.reverse.f p 0) 0),
      hmf_fwd, hmf_fwd, hLf_sq]
    have had := aff2_ad2Minus_eq (a := a) (hd := hd) (hU_comp := hU_comp)
      (hU_nhds := hU_nhds) (hh_cont := hh_cont) (hg_cont := hg_cont) (hh_pos := hh_posU)
      (hh0 := hh0) (hg0 := hg0) h'_fn g'_fn p (u₀ := 0) h0U h0U
    exact Prod.ext (congrFun had 0).symm (congrFun had 1).symm
  refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
  · have hli := (aff2_linearIndependent_ad_iff a d hd h h'_fn g g'_fn hh0 hg0 p).mpr
      ⟨hh'_ne, hcond⟩ |>.1
    let v2 : TangentSpace I p := aff2Ad2Plus a d h h'_fn g g'_fn 0 0 0 p
    let v1 : TangentSpace I p := aff2Ad1Plus a d h h'_fn g g'_fn 0 0 p
    have hli' : LinearIndependent ℝ ![v2, v1] := hli
    have hle : Submodule.span ℝ (Set.range ![v2, v1]) ≤
        gammaPlusSpan I U O hU_sub sys.f φ hφ p := by
      rw [Submodule.span_le]
      rintro v ⟨i, rfl⟩
      fin_cases i
      · have hv2 : v2 = adForwardVec I O sys.f φ hφ w2 hw2 0 h0O p 1 := (had2P p).symm
        rw [hv2]
        exact adForwardVec_mem_gammaPlusSpan I hU_sub hφ (fun _ ↦ ⟨0, h0U⟩) ⟨0, h0U⟩ p 1
      · have hv1 : v1 = adForwardVec I O sys.f φ hφ w1 hw1 0 h0O p 1 := (had1P p).symm
        rw [hv1]
        exact adForwardVec_mem_gammaPlusSpan I hU_sub hφ (fun _ ↦ ⟨0, h0U⟩) ⟨0, h0U⟩ p 1
    have hge : 2 ≤ Module.finrank ℝ (gammaPlusSpan I U O hU_sub sys.f φ hφ p) := by
      simpa [finrank_span_eq_card hli'] using Submodule.finrank_mono hle
    have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
    have htop : Module.finrank ℝ (gammaPlusSpan I U O hU_sub sys.f φ hφ p) ≤ 2 := by
      have : Module.Finite ℝ (TangentSpace I p) := inferInstanceAs (Module.Finite ℝ (ℝ × ℝ))
      have hle' := Submodule.finrank_le (gammaPlusSpan I U O hU_sub sys.f φ hφ p)
      rwa [show Module.finrank ℝ (TangentSpace I p) = 2 from hfin] at hle'
    omega
  · have hli := (aff2_linearIndependent_ad_iff a d hd h h'_fn g g'_fn hh0 hg0 p).mpr
      ⟨hh'_ne, hcond⟩ |>.2
    let v2 : TangentSpace I p := aff2Ad2Minus a d h h'_fn g g'_fn 0 0 0 p
    let v1 : TangentSpace I p := aff2Ad1Minus a d h h'_fn g g'_fn 0 0 p
    have hli' : LinearIndependent ℝ ![v2, v1] := hli
    have hle : Submodule.span ℝ (Set.range ![v2, v1]) ≤
        gammaMinusSpan I U O hU_sub φ p := by
      rw [Submodule.span_le]
      rintro v ⟨i, rfl⟩
      fin_cases i
      · have hv2 : v2 = adBackwardVec I O φ w2 hw2 0 h0O p 1 := (had2M p).symm
        rw [hv2]
        exact adBackwardVec_mem_gammaMinusSpan I hU_sub φ (fun _ ↦ ⟨0, h0U⟩) ⟨0, h0U⟩ p 1
      · have hv1 : v1 = adBackwardVec I O φ w1 hw1 0 h0O p 1 := (had1M p).symm
        rw [hv1]
        exact adBackwardVec_mem_gammaMinusSpan I hU_sub φ (fun _ ↦ ⟨0, h0U⟩) ⟨0, h0U⟩ p 1
    have hge : 2 ≤ Module.finrank ℝ (gammaMinusSpan I U O hU_sub φ p) := by
      simpa [finrank_span_eq_card hli'] using Submodule.finrank_mono hle
    have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
    have htop : Module.finrank ℝ (gammaMinusSpan I U O hU_sub φ p) ≤ 2 := by
      have : Module.Finite ℝ (TangentSpace I p) := inferInstanceAs (Module.Finite ℝ (ℝ × ℝ))
      have hle' := Submodule.finrank_le (gammaMinusSpan I U O hU_sub φ p)
      rwa [show Module.finrank ℝ (TangentSpace I p) = 2 from hfin] at hle'
    omega

/-- General sharp openness characterization on `Aff2`, complementing `Proposition opennessofR`
(`main.tex:956-957`): `ℛ(1)` and `𝒞(1)` are open if and only if the system is accessible and the
interiors of `ℛ(1)` and `𝒞(1)` meet `𝒞(1)` and `ℛ(1)`, respectively (see
`AffineCounterexample.lean` for sharpness against accessibility alone). -/
theorem aff2_isOpen_reachable_and_controllable_iff
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    {hU_comp : IsCompact U} {hU_nhds : U ∈ 𝓝 (0 : V)}
    {h g : V → ℝ} {hh_cont : ContinuousOn h U} {hg_cont : ContinuousOn g U}
    {hh_pos : ∀ u ∈ U, 0 < h u} {hh0 : h 0 = 1} {hg0 : g 0 = 0} :
    let sys := aff2LinearSystem a d hd hU_comp hU_nhds h g hh_cont hg_cont hh_pos hh0 hg0
    (IsOpen (sys.reachable 1) ∧ IsOpen (sys.controllable 1)) ↔
      sys.IsAccessible ∧
        (interior (sys.reachable 1) ∩ sys.controllable 1).Nonempty ∧
        (interior (sys.controllable 1) ∩ sys.reachable 1).Nonempty := by
  intro sys
  exact LinearControlSystem.isOpen_reachable_and_controllable_iff sys

end IFTCriteria

end Aff2Accessibility

/-! ### 2. Center Lie Subalgebra of `aff2Aut a 1 hd` and Global Controllability (`d = 1`) -/

section Aff2CenterSubalgebra

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- When `d = 1`, the differential `d(f₀)₁` has unipotent matrix `[[1, 0], [a, 1]]` whose only
eigenvalue is `1`, so the center Lie subalgebra `𝔤⁰` is all of `𝔤` (`main.tex:990`). -/
theorem aff2_centerSubalgebra_eq_top_of_d_eq_one (a : ℝ) (hd : (1 : ℝ) ≠ 0) :
    (lieAut 𝓘(ℝ, ℝ × ℝ) (aff2Aut a 1 hd)).centerSubalgebra = ⊤ := by
  set φ := aff2Aut a 1 hd
  set ξ := lieAut 𝓘(ℝ, ℝ × ℝ) φ
  let T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((a • ContinuousLinearMap.fst ℝ ℝ ℝ) + (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hp := Aff2.isOpenEmbedding_toProd.isLocalHomeomorph
  have hchart : ∀ q p : Aff2, (extChartAt 𝓘(ℝ, ℝ × ℝ) q) p = Aff2.toProd p := fun q p ↦ by
    change hp.chartedSpaceComap.chartAt q p = Aff2.toProd p
    rw [hp.chartAt_chartedSpaceComap_apply]; rfl
  have hφ_smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ φ := by
    rw [hp.contMDiff_chartedSpaceComap_iff]
    refine ⟨φ.continuous, ?_⟩
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : Aff2 ↦ p.x) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff.comp hp.contMDiff_chartedSpaceComap).congr
        fun p ↦ by simp [Aff2.toProd_apply]
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : Aff2 ↦ p.y) :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff.comp hp.contMDiff_chartedSpaceComap).congr
        fun p ↦ by simp [Aff2.toProd_apply]
    exact (h1.prodMk_space
      (((contMDiff_const (c := a)).mul (h1.sub (contMDiff_const (c := (1 : ℝ))))).add h2)).congr
      fun p ↦ by simp [φ, Aff2.toProd_apply]
  have hmf : fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (1 : Aff2) φ)
      ((extChartAt 𝓘(ℝ, ℝ × ℝ) (1 : Aff2)) 1) = T := by
    have hev : writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (1 : Aff2) φ =ᶠ[𝓝
        ((extChartAt 𝓘(ℝ, ℝ × ℝ) (1 : Aff2)) 1)]
        fun q : ℝ × ℝ ↦ (q.1, a * (q.1 - 1) + q.2) := by
      have hmem : {q : ℝ × ℝ | 0 < q.1} ∈ 𝓝 ((extChartAt 𝓘(ℝ, ℝ × ℝ) (1 : Aff2)) 1) := by
        rw [hchart]; exact (isOpen_lt continuous_const continuous_fst).mem_nhds (by simp)
      let lift : ℝ × ℝ → Aff2 := fun q ↦ ⟨Real.exp (Real.log q.1), Real.exp_pos _, q.2⟩
      have hlift_contAt : ContinuousAt lift ((extChartAt 𝓘(ℝ, ℝ × ℝ) (1 : Aff2)) 1) := by
        rw [Aff2.isOpenEmbedding_toProd.isEmbedding.continuousAt_iff, hchart,
          show Aff2.toProd ∘ lift = fun q : ℝ × ℝ ↦ (Real.exp (Real.log q.1), q.2) by
            funext q; simp [Aff2.toProd_apply, lift]]
        exact (Real.continuous_exp.continuousAt.comp
          ((Real.continuousAt_log (by simp)).comp continuousAt_fst)).prodMk continuousAt_snd
      have hsrc_mem : lift ⁻¹' (extChartAt 𝓘(ℝ, ℝ × ℝ) (1 : Aff2)).source ∈
          𝓝 ((extChartAt 𝓘(ℝ, ℝ × ℝ) (1 : Aff2)) 1) := hlift_contAt.preimage_mem_nhds (by
        rw [show lift ((extChartAt 𝓘(ℝ, ℝ × ℝ) (1 : Aff2)) 1) = 1 from
          Aff2.toProd_injective (by rw [hchart]; simp [Aff2.toProd_apply, lift])]
        exact (isOpen_extChartAt_source (I := 𝓘(ℝ, ℝ × ℝ)) (x := (1 : Aff2))).mem_nhds
          (mem_extChartAt_source (I := 𝓘(ℝ, ℝ × ℝ)) (1 : Aff2)))
      filter_upwards [hmem, hsrc_mem] with q hq hsrc
      have hlift_q : lift q = ⟨q.1, hq, q.2⟩ :=
        Aff2.toProd_injective (by simp [Aff2.toProd_apply, lift, Real.exp_log hq])
      have hsymm : (extChartAt 𝓘(ℝ, ℝ × ℝ) (1 : Aff2)).symm q = ⟨q.1, hq, q.2⟩ := by
        conv_lhs => rw [← show (extChartAt 𝓘(ℝ, ℝ × ℝ) (1 : Aff2)) ⟨q.1, hq, q.2⟩ = q by
          rw [hchart, Aff2.toProd_apply]]
        exact (extChartAt 𝓘(ℝ, ℝ × ℝ) (1 : Aff2)).left_inv (hlift_q ▸ hsrc)
      change (extChartAt 𝓘(ℝ, ℝ × ℝ) (φ (1 : Aff2)))
        (φ ((extChartAt 𝓘(ℝ, ℝ × ℝ) (1 : Aff2)).symm q)) = (q.1, a * (q.1 - 1) + q.2)
      rw [hsymm, hchart]; simp [φ, Aff2.toProd_apply, aff2Aut_x, aff2Aut_y]
    have hderiv : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1, a * (q.1 - 1) + q.2)) T
        ((extChartAt 𝓘(ℝ, ℝ × ℝ) (1 : Aff2)) 1) := by
      have hf1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
        (x := (extChartAt 𝓘(ℝ, ℝ × ℝ) (1 : Aff2)) 1)
      convert hf1.prodMk (((hf1.sub_const 1).const_mul a).add
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt) using 1; ext <;> simp
    exact (hderiv.congr_of_eventuallyEq hev).fderiv
  let 𝔤 := LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ) Aff2
  have hunip : ∀ X : 𝔤, ((((ξ : 𝔤 →ₗ⁅ℝ⁆ 𝔤).toLinearMap - 1 : Module.End ℝ 𝔤) ^ 2) X) = 0 := by
    intro X
    let e := leftInvariantDerivationLinearIsometryEquivModelVectorSpace
      (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2)
    apply e.injective; rw [map_zero]
    have hcomm : ∀ Y : 𝔤, e (ξ Y) = T (e Y) := fun Y ↦ by
      let hφm := (continuousMulEquivToHom φ).toContMDiffMonoidMorphism 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      have hφm_coe : (hφm : Aff2 → Aff2) = φ := funext fun p ↦ by
        rw [ContinuousMonoidHom.coe_toContMDiffMonoidMorphism, continuousMulEquivToHom_apply]
      have hlie := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_lieMap
        (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) hφm Y
      have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) hφm 1 := by
        rw [hφm_coe]; exact hφ_smooth.mdifferentiableAt (by simp)
      change e (lieMap hφm Y) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (hφm : Aff2 → Aff2) 1 (e Y) at hlie
      rw [lieAut_apply, ContinuousMonoidHom.lieMap_def, hlie,
        hmd.mfderiv_eq_fderiv_extChartAt_conj rfl, hφm_coe]
      exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ L (e Y)) hmf
    have hsub1 : ∀ Y : 𝔤, e ((((ξ : 𝔤 →ₗ⁅ℝ⁆ 𝔤).toLinearMap - 1 : Module.End ℝ 𝔤) Y)) =
        (T - ContinuousLinearMap.id ℝ (ℝ × ℝ)) (e Y) := fun Y ↦ by
      change e (ξ Y - Y) = (T - ContinuousLinearMap.id ℝ (ℝ × ℝ)) (e Y); rw [map_sub, hcomm]; rfl
    rw [pow_two, mul_apply_eq_comp, hsub1, hsub1]
    ext <;> dsimp only [T] <;> simp
  rw [eq_top_iff]; intro X _; rw [LieEquiv.centerSubalgebra_def]
  refine Submodule.mem_iSup_of_mem ⟨1, norm_one⟩ ?_
  rw [Module.End.mem_maxGenEigenspace]; refine ⟨2, ?_⟩
  have hX := hunip X
  simp only [pow_two, mul_apply_eq_comp, LinearMap.sub_apply, LieHom.coe_toLinearMap,
    LieEquiv.coe_toLieHom, one_apply_eq_self, map_sub] at hX
  simp only [pow_two, mul_apply_eq_comp, LinearMap.sub_apply, LieHom.coe_toLinearMap,
    LieEquiv.coe_toLieHom, one_apply_eq_self, one_smul, map_sub,
    LieEquiv.complexifiedMap_tmul, ← TensorProduct.tmul_sub, hX, TensorProduct.tmul_zero]

/-- General derivative controllability criterion on `Aff2`, combining `Proposition opennessofR`
(`main.tex:956-982`) and `Theorem theoremcontrol` (`main.tex:754-759`): if `d = 1`, `h'(0) ≠ 0`,
and `-a h'(0) ≠ g'(0)(d - 1)`, then the system is controllable (see
`aff2_isControllable_of_inner_of_d_eq_one` for the `v6` `Theorem` at `main.tex:986-991`). -/
theorem aff2_isControllable_of_deriv_of_d_eq_one (a d : ℝ) (hd : d ≠ 0) (hd_eq : d = 1)
    {U : Set ℝ} (hU_comp : IsCompact U) (hU_nhds : U ∈ 𝓝 (0 : ℝ))
    {h g : ℝ → ℝ} (hh_cont : ContinuousOn h U) (hg_cont : ContinuousOn g U)
    (hh_pos : ∀ u ∈ U, 0 < h u) (hh0 : h 0 = 1) (hg0 : g 0 = 0)
    {h' g' : ℝ} (hh' : HasStrictDerivAt h h' 0) (hg' : HasStrictDerivAt g g' 0)
    (hh'_ne : h' ≠ 0) (hcond : -a * h' ≠ g' * (d - 1)) :
    (aff2LinearSystem a d hd hU_comp hU_nhds h g
      hh_cont hg_cont hh_pos hh0 hg0).IsControllable := by
  subst hd_eq
  have hopen := aff2_isOpen_reachable_and_controllable_of_deriv (a := a) (d := 1)
    (hd := hd) (hU_comp := hU_comp) (hU_nhds := hU_nhds) (hh_cont := hh_cont)
    (hg_cont := hg_cont) (hh_pos := hh_pos) (hh0 := hh0) (hg0 := hg0)
    hh' hg' hh'_ne hcond
  have hcent_grp :
      centerSubgroup 𝓘(ℝ, ℝ × ℝ) (aff2LinearSystem a 1 hd hU_comp hU_nhds h g
        hh_cont hg_cont hh_pos hh0 hg0).f₀ = ⊤ := by
    rw [aff2LinearSystem_f₀]
    exact centerSubgroup_eq_top_of_centerSubalgebra_eq_top 𝓘(ℝ, ℝ × ℝ)
      (aff2Aut a 1 hd) (aff2_centerSubalgebra_eq_top_of_d_eq_one a hd)
  exact LinearControlSystem.isControllable_of_isOpen_of_centerSubgroup_eq_top _
    hopen.1 hopen.2 hcent_grp

/-- Joint non-vacuity witness for `aff2_isControllable_of_deriv_of_d_eq_one`: the system
`(a, d, U, h, g) = (1, 1, [-1/2, 1/2], 1 + u, u)` on the non-abelian solvable Lie group `Aff2`
satisfies all hypotheses jointly and is controllable. -/
theorem example_aff2_controllable :
    let U : Set ℝ := Set.Icc (-1 / 2 : ℝ) (1 / 2)
    let hU_comp : IsCompact U := isCompact_Icc
    let hU_nhds : U ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    let h : ℝ → ℝ := fun u ↦ 1 + u
    let g : ℝ → ℝ := fun u ↦ u
    (aff2LinearSystem 1 1 one_ne_zero hU_comp hU_nhds h g
      (continuous_const.add continuous_id).continuousOn continuous_id.continuousOn
      (fun u hu ↦ by simp only [U, Set.mem_Icc] at hu; linarith)
      (by norm_num) rfl).IsControllable := by
  refine aff2_isControllable_of_deriv_of_d_eq_one 1 1 one_ne_zero rfl isCompact_Icc
    (Icc_mem_nhds (by norm_num) (by norm_num))
    (continuous_const.add continuous_id).continuousOn continuous_id.continuousOn
    (fun u hu ↦ by simp only [Set.mem_Icc, Pi.add_apply, id_eq] at hu ⊢; linarith)
    (by norm_num) rfl
    (by simpa using (hasStrictDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasStrictDerivAt_id 0))
    (hasStrictDerivAt_id 0) one_ne_zero (by norm_num)

/-- For `d = 1`, every automorphism `aff2Aut a 1 hd` of `Aff2` is inner, given by conjugation by
`z = (1, a)` (`main.tex:986`). -/
theorem aff2Aut_isInner_of_d_eq_one (a : ℝ) (hd : (1 : ℝ) ≠ 0) :
    ∃ z : Aff2, ∀ p : Aff2, aff2Aut a 1 hd p = z * p * z⁻¹ := by
  refine ⟨⟨1, zero_lt_one, a⟩, fun p ↦ Aff2.ext ?_ ?_⟩
  · simp only [aff2Aut_x, Aff2.mul_x, Aff2.inv_x, inv_one]; ring
  · simp only [aff2Aut_y, Aff2.mul_y, Aff2.inv_x, Aff2.inv_y, inv_one]; ring

/-- `Theorem` (`main.tex:986-991`): for a discrete-time linear control system on `Aff2`, if
`d = 1` (which automatically makes `aff2Aut a 1 hd` an inner automorphism by
`aff2Aut_isInner_of_d_eq_one`) and `a * h'(0) ≠ 0`, then the system is controllable. -/
theorem aff2_isControllable_of_inner_of_d_eq_one (a d : ℝ) (hd : d ≠ 0)
    {U : Set ℝ} (hU_comp : IsCompact U) (hU_nhds : U ∈ 𝓝 (0 : ℝ))
    {h g : ℝ → ℝ} (hh_cont : ContinuousOn h U) (hg_cont : ContinuousOn g U)
    (hh_pos : ∀ u ∈ U, 0 < h u) (hh0 : h 0 = 1) (hg0 : g 0 = 0)
    {h' g' : ℝ} (hh' : HasStrictDerivAt h h' 0) (hg' : HasStrictDerivAt g g' 0)
    (hd_eq : d = 1) (hah' : a * h' ≠ 0) :
    (aff2LinearSystem a d hd hU_comp hU_nhds h g
      hh_cont hg_cont hh_pos hh0 hg0).IsControllable :=
  aff2_isControllable_of_deriv_of_d_eq_one a d hd hd_eq hU_comp hU_nhds
    hh_cont hg_cont hh_pos hh0 hg0 hh' hg' (right_ne_zero_of_mul hah')
    (by rw [hd_eq, sub_self, mul_zero, neg_mul, neg_ne_zero]; exact hah')

/-- Joint non-vacuity witness for `aff2_isControllable_of_inner_of_d_eq_one`: the system
`(a, d, U, h, g) = (1, 1, [-1/2, 1/2], 1 + u, u)` has inner drift `aff2Aut 1 1 one_ne_zero`
(by `aff2Aut_isInner_of_d_eq_one`) and is controllable. -/
theorem example_aff2_controllable_inner :
    let U : Set ℝ := Set.Icc (-1 / 2 : ℝ) (1 / 2)
    let hU_comp : IsCompact U := isCompact_Icc
    let hU_nhds : U ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    let h : ℝ → ℝ := fun u ↦ 1 + u
    let g : ℝ → ℝ := fun u ↦ u
    (∃ z : Aff2, ∀ p : Aff2, (aff2Aut 1 1 one_ne_zero) p = z * p * z⁻¹) ∧
      (aff2LinearSystem 1 1 one_ne_zero hU_comp hU_nhds h g
        (continuous_const.add continuous_id).continuousOn continuous_id.continuousOn
        (fun u hu ↦ by simp only [U, Set.mem_Icc] at hu; linarith)
        (by norm_num) rfl).IsControllable := by
  refine ⟨aff2Aut_isInner_of_d_eq_one 1 one_ne_zero,
    aff2_isControllable_of_inner_of_d_eq_one 1 1 one_ne_zero isCompact_Icc
      (Icc_mem_nhds (by norm_num) (by norm_num))
      (continuous_const.add continuous_id).continuousOn continuous_id.continuousOn
      (fun u hu ↦ by simp only [Set.mem_Icc, Pi.add_apply, id_eq] at hu ⊢; linarith)
      (by norm_num) rfl (h' := 1) (g' := 1)
      (by simpa using (hasStrictDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasStrictDerivAt_id 0))
      (hasStrictDerivAt_id 0) rfl (by norm_num)⟩

end Aff2CenterSubalgebra

end Papers.arxiv_2302_00145
