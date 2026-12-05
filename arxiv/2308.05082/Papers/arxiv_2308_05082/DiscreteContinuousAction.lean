module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2308_05082.TorusCalculus

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuous Actions and Functional DEL Operators for Discrete Field Theories

This module formalizes the continuous-action interpretation of autonomous 3-point and 4-point
discrete field theories (`SymmetricCriticality.tex`, Lemma "Continuous action for discrete field
theory", `\eqref{eq:SLdCont}`–`\eqref{eq:DEL3ptFunc}`).

## Main declarations

- `Papers.arxiv_2308_05082.del3ptDir`,
  `Papers.arxiv_2308_05082.discreteContAction3pt`,
  `Papers.arxiv_2308_05082.del3ptFunc`,
  `Papers.arxiv_2308_05082.hasFDerivAt_discreteContAction3pt`,
  `Papers.arxiv_2308_05082.isStationary_discreteContAction3pt_iff_del3ptFunc`:
  continuous 3-point discrete action, exact Fréchet derivative, and equivalence with the 7-point
  functional discrete Euler--Lagrange equation.
- `Papers.arxiv_2308_05082.discreteContAction4pt`,
  `Papers.arxiv_2308_05082.del4ptFunc`,
  `Papers.arxiv_2308_05082.hasFDerivAt_discreteContAction4pt`,
  `Papers.arxiv_2308_05082.isStationary_discreteContAction4pt_iff_del4ptFunc`:
  continuous 4-point discrete action, exact Fréchet derivative, and equivalence with the 9-point
  functional discrete Euler--Lagrange equation.

## Source correspondence

* `SymmetricCriticality.tex`: Lemma "Continuous action for discrete field theory" (lines 79–100,
  `eq:SLdCont`, `eq:DEL3ptFunc`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology Interval

namespace Papers.arxiv_2308_05082

/-! ### Continuous Actions and Functional DEL Equations (`eq:SLdCont`–`eq:DEL3ptFunc`) -/

section DiscreteContinuousAction

/-- Functional 3-point discrete Euler--Lagrange operator on `ℝ × ℝ → E`. -/
noncomputable def del3ptDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ld : E × E × E → ℝ) (Δt Δx : ℝ) (u : ℝ × ℝ → E) (t x : ℝ) : E →L[ℝ] ℝ :=
  (fderiv ℝ Ld (u (t, x), u (t + Δt, x), u (t, x + Δx))).comp
      ((ContinuousLinearMap.id ℝ E).prod 0) +
  (fderiv ℝ Ld (u (t - Δt, x), u (t, x), u (t - Δt, x + Δx))).comp
      ((0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0)) +
  (fderiv ℝ Ld (u (t, x - Δx), u (t + Δt, x - Δx), u (t, x))).comp
      ((0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)))

theorem del3ptDir_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ld : E × E × E → ℝ) (Δt Δx : ℝ) (u : ℝ × ℝ → E) (t x : ℝ) :
    del3ptDir Ld Δt Δx u t x =
      (fderiv ℝ Ld (u (t, x), u (t + Δt, x), u (t, x + Δx))).comp
          ((ContinuousLinearMap.id ℝ E).prod 0) +
      (fderiv ℝ Ld (u (t - Δt, x), u (t, x), u (t - Δt, x + Δx))).comp
          ((0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0)) +
      (fderiv ℝ Ld (u (t, x - Δx), u (t + Δt, x - Δx), u (t, x))).comp
          ((0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))) := rfl

/-- The continuous action functional associated to a 3-point autonomous discrete Lagrangian
`L_d(u(t, x), u(t + Δt, x), u(t, x + Δx))`:
`S(u) = ∫₀^{T_end} ∫₀^{b₁} L_d(u(t, x), u(t + Δt, x), u(t, x + Δx)) dx dt`. -/
noncomputable def discreteContAction3pt {b₀ b₁ : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T_end Δt Δx : ℝ) (Ld : E × E × E → ℝ) (u : TorusC1 b₀ b₁ E) : ℝ :=
  ∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b₁,
    Ld (u (t, x), u (t + Δt, x), u (t, x + Δx))

theorem discreteContAction3pt_def {b₀ b₁ : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T_end Δt Δx : ℝ) (Ld : E × E × E → ℝ) (u : TorusC1 b₀ b₁ E) :
    discreteContAction3pt T_end Δt Δx Ld u =
      ∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b₁,
        Ld (u (t, x), u (t + Δt, x), u (t, x + Δx)) := rfl

/-- The functional discrete Euler--Lagrange operator for a 3-point discrete Lagrangian `L_d`,
returning the continuous linear functional in `E →L[ℝ] ℝ` at `(t, x)`. -/
noncomputable def del3ptFunc {b₀ b₁ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Δt Δx : ℝ) (Ld : E × E × E → ℝ) (u : TorusC1 b₀ b₁ E) (t x : ℝ) : E →L[ℝ] ℝ :=
  del3ptDir Ld Δt Δx u t x

theorem del3ptFunc_def {b₀ b₁ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Δt Δx : ℝ) (Ld : E × E × E → ℝ) (u : TorusC1 b₀ b₁ E) (t x : ℝ) :
    del3ptFunc Δt Δx Ld u t x = del3ptDir Ld Δt Δx u t x := rfl

/-- The continuous action functional associated to a 4-point autonomous discrete Lagrangian
`L_d(u(t, x), u(t + Δt, x), u(t, x + Δx), u(t + Δt, x + Δx))`. -/
noncomputable def discreteContAction4pt {b₀ b₁ : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T_end Δt Δx : ℝ) (Ld : E × E × E × E → ℝ) (u : TorusC1 b₀ b₁ E) : ℝ :=
  ∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b₁,
    Ld (u (t, x), u (t + Δt, x), u (t, x + Δx), u (t + Δt, x + Δx))

theorem discreteContAction4pt_def {b₀ b₁ : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T_end Δt Δx : ℝ) (Ld : E × E × E × E → ℝ) (u : TorusC1 b₀ b₁ E) :
    discreteContAction4pt T_end Δt Δx Ld u =
      ∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b₁,
        Ld (u (t, x), u (t + Δt, x), u (t, x + Δx), u (t + Δt, x + Δx)) := rfl

/-- The functional 9-point discrete Euler--Lagrange operator for a 4-point discrete Lagrangian
`L_d`. -/
noncomputable def del4ptFunc {b₀ b₁ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Δt Δx : ℝ) (Ld : E × E × E × E → ℝ) (u : TorusC1 b₀ b₁ E) (t x : ℝ) : E →L[ℝ] ℝ :=
  (fderiv ℝ Ld (u (t, x), u (t + Δt, x), u (t, x + Δx), u (t + Δt, x + Δx))).comp
      ((ContinuousLinearMap.id ℝ E).prod 0) +
  (fderiv ℝ Ld (u (t - Δt, x), u (t, x), u (t - Δt, x + Δx), u (t, x + Δx))).comp
      ((0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0)) +
  (fderiv ℝ Ld (u (t, x - Δx), u (t + Δt, x - Δx), u (t, x), u (t + Δt, x))).comp
      ((0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0))) +
  (fderiv ℝ Ld (u (t - Δt, x - Δx), u (t, x - Δx), u (t - Δt, x), u (t, x))).comp
      ((0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod
        ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))))

theorem del4ptFunc_def {b₀ b₁ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Δt Δx : ℝ) (Ld : E × E × E × E → ℝ) (u : TorusC1 b₀ b₁ E) (t x : ℝ) :
    del4ptFunc Δt Δx Ld u t x =
      (fderiv ℝ Ld (u (t, x), u (t + Δt, x), u (t, x + Δx), u (t + Δt, x + Δx))).comp
          ((ContinuousLinearMap.id ℝ E).prod 0) +
      (fderiv ℝ Ld (u (t - Δt, x), u (t, x), u (t - Δt, x + Δx), u (t, x + Δx))).comp
          ((0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0)) +
      (fderiv ℝ Ld (u (t, x - Δx), u (t + Δt, x - Δx), u (t, x), u (t + Δt, x))).comp
          ((0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0))) +
      (fderiv ℝ Ld (u (t - Δt, x - Δx), u (t, x - Δx), u (t - Δt, x), u (t, x))).comp
          ((0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod
            ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)))) := rfl

private lemma clm_triple_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E × E × E →L[ℝ] ℝ) (v₁ v₂ v₃ : E) :
    A (v₁, v₂, v₃) =
      A.comp ((ContinuousLinearMap.id ℝ E).prod 0) v₁ +
      A.comp ((0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0)) v₂ +
      A.comp ((0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))) v₃ := by
  have hvec : (v₁, v₂, v₃) = (v₁, (0 : E), (0 : E)) + ((0 : E), v₂, (0 : E)) +
      ((0 : E), (0 : E), v₃) := by ext <;> simp
  conv_lhs => rw [hvec]
  simp only [map_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply]
  rfl

private lemma clm_quad_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E × E × E × E →L[ℝ] ℝ) (v₁ v₂ v₃ v₄ : E) :
    A (v₁, v₂, v₃, v₄) =
      A.comp ((ContinuousLinearMap.id ℝ E).prod 0) v₁ +
      A.comp ((0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0)) v₂ +
      A.comp ((0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0)))
        v₃ +
      A.comp ((0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod
        ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)))) v₄ := by
  have hvec : (v₁, v₂, v₃, v₄) = (v₁, (0 : E), (0 : E), (0 : E)) +
      ((0 : E), v₂, (0 : E), (0 : E)) + ((0 : E), (0 : E), v₃, (0 : E)) +
      ((0 : E), (0 : E), (0 : E), v₄) := by ext <;> simp
  conv_lhs => rw [hvec]
  simp only [map_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply]
  rfl

private lemma doubleIntegral_add {T_end b₁ : ℝ} {a₁ a₂ : ℝ × ℝ → ℝ}
    (ha₁ : Continuous a₁) (ha₂ : Continuous a₂) :
    (∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b₁, (a₁ (t, x) + a₂ (t, x))) =
      (∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b₁, a₁ (t, x)) +
      (∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b₁, a₂ (t, x)) := by
  have hi : ∀ t, ∫ x in (0 : ℝ)..b₁, (a₁ (t, x) + a₂ (t, x)) =
      (∫ x in (0 : ℝ)..b₁, a₁ (t, x)) + (∫ x in (0 : ℝ)..b₁, a₂ (t, x)) := fun t ↦
    intervalIntegral.integral_add
      ((ha₁.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 b₁)
      ((ha₂.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 b₁)
  simp_rw [hi]
  have hc₁ : Continuous (Function.uncurry fun t x ↦ a₁ (t, x)) := ha₁
  have hc₂ : Continuous (Function.uncurry fun t x ↦ a₂ (t, x)) := ha₂
  exact intervalIntegral.integral_add
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hc₁ 0 b₁).intervalIntegrable 0 T_end)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hc₂ 0 b₁).intervalIntegrable 0 T_end)

/-- Exact Fréchet derivative of the 3-point discrete continuous action `discreteContAction3pt`,
computed by periodic index shifts to obtain the functional discrete Euler--Lagrange operator
`del3ptFunc`. -/
theorem hasFDerivAt_discreteContAction3pt {b₀ b₁ : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (0 < b₀)] [Fact (0 < b₁)]
    (T_end Δt Δx : ℝ) (hT_eq : T_end = b₀ ∨ T_end = -b₀)
    {Ld : E × E × E → ℝ} (hLd : ContDiff ℝ 1 Ld) (u : TorusC1 b₀ b₁ E) :
    ∃ D : TorusC1 b₀ b₁ E →L[ℝ] ℝ,
      (∀ v : TorusC1 b₀ b₁ E, D v =
        ∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b₁, del3ptFunc Δt Δx Ld u t x (v (t, x))) ∧
      HasFDerivAt (discreteContAction3pt T_end Δt Δx Ld) D u := by
  let J : TorusC1 b₀ b₁ E → ℝ × ℝ → E × E × E :=
    fun v p ↦ (v p, v (p.1 + Δt, p.2), v (p.1, p.2 + Δx))
  have hJ_add : ∀ v₁ v₂ p, J (v₁ + v₂) p = J v₁ p + J v₂ p := fun _ _ _ ↦ rfl
  have hJ_smul : ∀ (a : ℝ) v p, J (a • v) p = a • J v p := fun _ _ _ ↦ rfl
  have hJ_cont : ∀ v, Continuous (J v) := fun v ↦
    v.continuous.prodMk
      ((v.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)).prodMk
        (v.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))))
  have hJ_bound : ∀ v p, ‖J v p‖ ≤ 1 * ‖v‖ := fun v p ↦ by
    rw [one_mul]; simp only [J, Prod.norm_def]
    exact max_le (v.norm_apply_le_norm p) (max_le (v.norm_apply_le_norm _) (v.norm_apply_le_norm _))
  obtain ⟨D, hD_eq, hD⟩ := hasFDerivAt_torusIntegral_comp (T_end := T_end) (b := b₁)
    zero_le_one J hJ_add hJ_smul hJ_cont hJ_bound hLd u
  refine ⟨D, fun v ↦ ?_, hD⟩
  rw [hD_eq v]
  let P₁ : E →L[ℝ] E × E × E := (ContinuousLinearMap.id ℝ E).prod 0
  let P₂ : E →L[ℝ] E × E × E := (0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0)
  let P₃ : E →L[ℝ] E × E × E :=
    (0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))
  let g₁ : ℝ × ℝ → ℝ := fun p ↦ (fderiv ℝ Ld (J u p)).comp P₁ (v p)
  let g₂ : ℝ × ℝ → ℝ := fun p ↦ (fderiv ℝ Ld (J u p)).comp P₂ (v (p.1 + Δt, p.2))
  let g₃ : ℝ × ℝ → ℝ := fun p ↦ (fderiv ℝ Ld (J u p)).comp P₃ (v (p.1, p.2 + Δx))
  let g₂' : ℝ × ℝ → ℝ := fun p ↦ g₂ (p.1 - Δt, p.2)
  let g₃' : ℝ × ℝ → ℝ := fun p ↦ g₃ (p.1, p.2 - Δx)
  have hLd'_cont : Continuous (fderiv ℝ Ld) := hLd.continuous_fderiv one_ne_zero
  have hg₁_cont : Continuous g₁ :=
    ((((ContinuousLinearMap.compL ℝ E (E × E × E) ℝ).flip P₁).continuous.comp
      (hLd'_cont.comp (hJ_cont u)))).clm_apply v.continuous
  have hg₂_cont : Continuous g₂ :=
    ((((ContinuousLinearMap.compL ℝ E (E × E × E) ℝ).flip P₂).continuous.comp
      (hLd'_cont.comp (hJ_cont u)))).clm_apply
      (v.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))
  have hg₃_cont : Continuous g₃ :=
    ((((ContinuousLinearMap.compL ℝ E (E × E × E) ℝ).flip P₃).continuous.comp
      (hLd'_cont.comp (hJ_cont u)))).clm_apply
      (v.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)))
  have hg₂'_cont : Continuous g₂' :=
    hg₂_cont.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)
  have hg₃'_cont : Continuous g₃' :=
    hg₃_cont.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
  have hsplit_lhs : ∀ t x, fderiv ℝ Ld (J u (t, x)) (J v (t, x)) =
      g₁ (t, x) + g₂ (t, x) + g₃ (t, x) := fun t x ↦ clm_triple_apply _ _ _ _
  have hsplit_rhs : ∀ t x, del3ptFunc Δt Δx Ld u t x (v (t, x)) =
      g₁ (t, x) + g₂' (t, x) + g₃' (t, x) := fun t x ↦ by
    simp [del3ptFunc_def, del3ptDir_def, g₁, g₂', g₃', g₂, g₃, J, P₁, P₂, P₃]
  have hshift₂ : (∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b₁, g₂ (t, x)) =
      ∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b₁, g₂' (t, x) := by
    have h := torus_integral_translate_eq hT_eq (g := g₂)
      (fun t x ↦ by have h1 : t + b₀ + Δt = t + Δt + b₀ := by ring
                    dsimp only [g₂, J]
                    rw [h1, u.periodic_fst_apply, u.periodic_fst_apply, u.periodic_fst_apply,
                      v.periodic_fst_apply])
      (fun t x ↦ by have h1 : x + b₁ + Δx = x + Δx + b₁ := by ring
                    dsimp only [g₂, J]
                    rw [h1, u.periodic_snd_apply, u.periodic_snd_apply, u.periodic_snd_apply,
                      v.periodic_snd_apply]) (-Δt) 0
    have heq : ∀ t x, g₂ (t + -Δt, x + 0) = g₂' (t, x) := fun t x ↦ by
      simp [g₂', sub_eq_add_neg]
    simp_rw [heq] at h; exact h.symm
  have hshift₃ : (∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b₁, g₃ (t, x)) =
      ∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b₁, g₃' (t, x) := by
    have h := torus_integral_translate_eq hT_eq (g := g₃)
      (fun t x ↦ by have h1 : t + b₀ + Δt = t + Δt + b₀ := by ring
                    dsimp only [g₃, J]
                    rw [h1, u.periodic_fst_apply, u.periodic_fst_apply, u.periodic_fst_apply,
                      v.periodic_fst_apply])
      (fun t x ↦ by have h1 : x + b₁ + Δx = x + Δx + b₁ := by ring
                    dsimp only [g₃, J]
                    rw [h1, u.periodic_snd_apply, u.periodic_snd_apply, u.periodic_snd_apply,
                      v.periodic_snd_apply]) 0 (-Δx)
    have heq : ∀ t x, g₃ (t + 0, x + -Δx) = g₃' (t, x) := fun t x ↦ by
      simp [g₃', sub_eq_add_neg]
    simp_rw [heq] at h; exact h.symm
  simp_rw [hsplit_lhs, hsplit_rhs]
  rw [doubleIntegral_add (hg₁_cont.fun_add hg₂_cont) hg₃_cont, doubleIntegral_add hg₁_cont hg₂_cont,
    doubleIntegral_add (hg₁_cont.fun_add hg₂'_cont) hg₃'_cont,
    doubleIntegral_add hg₁_cont hg₂'_cont, hshift₂, hshift₃]

/-- Exact Fréchet derivative of the 4-point discrete continuous action `discreteContAction4pt`,
yielding the 9-point functional discrete Euler--Lagrange operator `del4ptFunc`. -/
theorem hasFDerivAt_discreteContAction4pt {b₀ b₁ : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (0 < b₀)] [Fact (0 < b₁)]
    (T_end Δt Δx : ℝ) (hT_eq : T_end = b₀ ∨ T_end = -b₀)
    {Ld : E × E × E × E → ℝ} (hLd : ContDiff ℝ 1 Ld) (u : TorusC1 b₀ b₁ E) :
    ∃ D : TorusC1 b₀ b₁ E →L[ℝ] ℝ,
      (∀ v : TorusC1 b₀ b₁ E, D v =
        ∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b₁, del4ptFunc Δt Δx Ld u t x (v (t, x))) ∧
      HasFDerivAt (discreteContAction4pt T_end Δt Δx Ld) D u := by
  let J : TorusC1 b₀ b₁ E → ℝ × ℝ → E × E × E × E :=
    fun v p ↦ (v p, v (p.1 + Δt, p.2), v (p.1, p.2 + Δx), v (p.1 + Δt, p.2 + Δx))
  have hJ_add : ∀ v₁ v₂ p, J (v₁ + v₂) p = J v₁ p + J v₂ p := fun _ _ _ ↦ rfl
  have hJ_smul : ∀ (a : ℝ) v p, J (a • v) p = a • J v p := fun _ _ _ ↦ rfl
  have hJ_cont : ∀ v, Continuous (J v) := fun v ↦
    v.continuous.prodMk
      ((v.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)).prodMk
        ((v.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).prodMk
          (v.continuous.comp ((continuous_fst.add continuous_const).prodMk
            (continuous_snd.add continuous_const)))))
  have hJ_bound : ∀ v p, ‖J v p‖ ≤ 1 * ‖v‖ := fun v p ↦ by
    rw [one_mul]; simp only [J, Prod.norm_def]
    exact max_le (v.norm_apply_le_norm p)
      (max_le (v.norm_apply_le_norm _) (max_le (v.norm_apply_le_norm _) (v.norm_apply_le_norm _)))
  obtain ⟨D, hD_eq, hD⟩ := hasFDerivAt_torusIntegral_comp (T_end := T_end) (b := b₁)
    zero_le_one J hJ_add hJ_smul hJ_cont hJ_bound hLd u
  refine ⟨D, fun v ↦ ?_, hD⟩
  rw [hD_eq v]
  let P₁ : E →L[ℝ] E × E × E × E := (ContinuousLinearMap.id ℝ E).prod 0
  let P₂ : E →L[ℝ] E × E × E × E :=
    (0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0)
  let P₃ : E →L[ℝ] E × E × E × E :=
    (0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0))
  let P₄ : E →L[ℝ] E × E × E × E :=
    (0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod
      ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)))
  let g₁ : ℝ × ℝ → ℝ := fun p ↦ (fderiv ℝ Ld (J u p)).comp P₁ (v p)
  let g₂ : ℝ × ℝ → ℝ := fun p ↦ (fderiv ℝ Ld (J u p)).comp P₂ (v (p.1 + Δt, p.2))
  let g₃ : ℝ × ℝ → ℝ := fun p ↦ (fderiv ℝ Ld (J u p)).comp P₃ (v (p.1, p.2 + Δx))
  let g₄ : ℝ × ℝ → ℝ := fun p ↦ (fderiv ℝ Ld (J u p)).comp P₄ (v (p.1 + Δt, p.2 + Δx))
  let g₂' : ℝ × ℝ → ℝ := fun p ↦ g₂ (p.1 - Δt, p.2)
  let g₃' : ℝ × ℝ → ℝ := fun p ↦ g₃ (p.1, p.2 - Δx)
  let g₄' : ℝ × ℝ → ℝ := fun p ↦ g₄ (p.1 - Δt, p.2 - Δx)
  have hLd'_cont : Continuous (fderiv ℝ Ld) := hLd.continuous_fderiv one_ne_zero
  have hg₁_cont : Continuous g₁ :=
    ((((ContinuousLinearMap.compL ℝ E (E × E × E × E) ℝ).flip P₁).continuous.comp
      (hLd'_cont.comp (hJ_cont u)))).clm_apply v.continuous
  have hg₂_cont : Continuous g₂ :=
    ((((ContinuousLinearMap.compL ℝ E (E × E × E × E) ℝ).flip P₂).continuous.comp
      (hLd'_cont.comp (hJ_cont u)))).clm_apply
      (v.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))
  have hg₃_cont : Continuous g₃ :=
    ((((ContinuousLinearMap.compL ℝ E (E × E × E × E) ℝ).flip P₃).continuous.comp
      (hLd'_cont.comp (hJ_cont u)))).clm_apply
      (v.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)))
  have hg₄_cont : Continuous g₄ :=
    ((((ContinuousLinearMap.compL ℝ E (E × E × E × E) ℝ).flip P₄).continuous.comp
      (hLd'_cont.comp (hJ_cont u)))).clm_apply
      (v.continuous.comp ((continuous_fst.add continuous_const).prodMk
        (continuous_snd.add continuous_const)))
  have hg₂'_cont : Continuous g₂' :=
    hg₂_cont.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)
  have hg₃'_cont : Continuous g₃' :=
    hg₃_cont.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
  have hg₄'_cont : Continuous g₄' :=
    hg₄_cont.comp
      ((continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const))
  have hsplit_lhs : ∀ t x, fderiv ℝ Ld (J u (t, x)) (J v (t, x)) =
      g₁ (t, x) + g₂ (t, x) + g₃ (t, x) + g₄ (t, x) := fun t x ↦ clm_quad_apply _ _ _ _ _
  have hsplit_rhs : ∀ t x, del4ptFunc Δt Δx Ld u t x (v (t, x)) =
      g₁ (t, x) + g₂' (t, x) + g₃' (t, x) + g₄' (t, x) := fun t x ↦ by
    simp [del4ptFunc_def, g₁, g₂', g₃', g₄', g₂, g₃, g₄, J, P₁, P₂, P₃, P₄]
  have hshift₂ : (∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b₁, g₂ (t, x)) =
      ∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b₁, g₂' (t, x) := by
    have h := torus_integral_translate_eq hT_eq (g := g₂)
      (fun t x ↦ by have h1 : t + b₀ + Δt = t + Δt + b₀ := by ring
                    dsimp only [g₂, J]
                    rw [h1, u.periodic_fst_apply, u.periodic_fst_apply, u.periodic_fst_apply,
                      u.periodic_fst_apply, v.periodic_fst_apply])
      (fun t x ↦ by have h1 : x + b₁ + Δx = x + Δx + b₁ := by ring
                    dsimp only [g₂, J]
                    rw [h1, u.periodic_snd_apply, u.periodic_snd_apply, u.periodic_snd_apply,
                      u.periodic_snd_apply, v.periodic_snd_apply]) (-Δt) 0
    have heq : ∀ t x, g₂ (t + -Δt, x + 0) = g₂' (t, x) := fun t x ↦ by
      simp [g₂', sub_eq_add_neg]
    simp_rw [heq] at h; exact h.symm
  have hshift₃ : (∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b₁, g₃ (t, x)) =
      ∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b₁, g₃' (t, x) := by
    have h := torus_integral_translate_eq hT_eq (g := g₃)
      (fun t x ↦ by have h1 : t + b₀ + Δt = t + Δt + b₀ := by ring
                    dsimp only [g₃, J]
                    rw [h1, u.periodic_fst_apply, u.periodic_fst_apply, u.periodic_fst_apply,
                      u.periodic_fst_apply, v.periodic_fst_apply])
      (fun t x ↦ by have h1 : x + b₁ + Δx = x + Δx + b₁ := by ring
                    dsimp only [g₃, J]
                    rw [h1, u.periodic_snd_apply, u.periodic_snd_apply, u.periodic_snd_apply,
                      u.periodic_snd_apply, v.periodic_snd_apply]) 0 (-Δx)
    have heq : ∀ t x, g₃ (t + 0, x + -Δx) = g₃' (t, x) := fun t x ↦ by
      simp [g₃', sub_eq_add_neg]
    simp_rw [heq] at h; exact h.symm
  have hshift₄ : (∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b₁, g₄ (t, x)) =
      ∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b₁, g₄' (t, x) := by
    have h := torus_integral_translate_eq hT_eq (g := g₄)
      (fun t x ↦ by have h1 : t + b₀ + Δt = t + Δt + b₀ := by ring
                    dsimp only [g₄, J]
                    rw [h1, u.periodic_fst_apply, u.periodic_fst_apply, u.periodic_fst_apply,
                      u.periodic_fst_apply, v.periodic_fst_apply])
      (fun t x ↦ by have h1 : x + b₁ + Δx = x + Δx + b₁ := by ring
                    dsimp only [g₄, J]
                    rw [h1, u.periodic_snd_apply, u.periodic_snd_apply, u.periodic_snd_apply,
                      u.periodic_snd_apply, v.periodic_snd_apply]) (-Δt) (-Δx)
    have heq : ∀ t x, g₄ (t + -Δt, x + -Δx) = g₄' (t, x) := fun t x ↦ by
      simp [g₄', sub_eq_add_neg]
    simp_rw [heq] at h; exact h.symm
  simp_rw [hsplit_lhs, hsplit_rhs]
  rw [doubleIntegral_add ((hg₁_cont.fun_add hg₂_cont).fun_add hg₃_cont) hg₄_cont,
    doubleIntegral_add (hg₁_cont.fun_add hg₂_cont) hg₃_cont,
    doubleIntegral_add hg₁_cont hg₂_cont,
    doubleIntegral_add ((hg₁_cont.fun_add hg₂'_cont).fun_add hg₃'_cont) hg₄'_cont,
    doubleIntegral_add (hg₁_cont.fun_add hg₂'_cont) hg₃'_cont,
    doubleIntegral_add hg₁_cont hg₂'_cont, hshift₂, hshift₃, hshift₄]

/-- **Lemma "Continuous action for discrete field theory"**
**(`\eqref{eq:SLdCont}`–`\eqref{eq:DEL3ptFunc}`):**
For a `C^1` 3-point discrete Lagrangian `L_d : E × E × E → ℝ` on `TorusC1 b₀ b₁ E` (`T_end = ±b₀`),
a function `u` is a stationary point of `discreteContAction3pt T_end Δt Δx Ld` if and only if it
solves the functional discrete Euler--Lagrange equation `del3ptFunc Δt Δx Ld u t x = 0` for all
`(t, x) ∈ ℝ × ℝ`. -/
theorem isStationary_discreteContAction3pt_iff_del3ptFunc {b₀ b₁ : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (0 < b₀)] [Fact (0 < b₁)]
    (T_end Δt Δx : ℝ) (hT_eq : T_end = b₀ ∨ T_end = -b₀)
    {Ld : E × E × E → ℝ} (hLd : ContDiff ℝ 1 Ld)
    {u : TorusC1 b₀ b₁ E} {D : TorusC1 b₀ b₁ E →L[ℝ] ℝ}
    (hD : HasFDerivAt (discreteContAction3pt T_end Δt Δx Ld) D u) :
    D = 0 ↔ ∀ t x : ℝ, del3ptFunc Δt Δx Ld u t x = 0 := by
  obtain ⟨D', hD'_eq, hD'⟩ := hasFDerivAt_discreteContAction3pt T_end Δt Δx hT_eq hLd u
  have hDeq : D = D' := hD.unique hD'
  subst hDeq
  constructor
  · intro h0
    have hF_cont : Continuous (fun p : ℝ × ℝ ↦ del3ptFunc Δt Δx Ld u p.1 p.2) := by
      have hLd' : Continuous (fderiv ℝ Ld) := hLd.continuous_fderiv one_ne_zero
      let P₁ : E →L[ℝ] E × E × E := (ContinuousLinearMap.id ℝ E).prod 0
      let P₂ : E →L[ℝ] E × E × E := (0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0)
      let P₃ : E →L[ℝ] E × E × E :=
        (0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))
      have hc1 : Continuous (fun p : ℝ × ℝ ↦
          (fderiv ℝ Ld (u p, u (p.1 + Δt, p.2), u (p.1, p.2 + Δx))).comp P₁) :=
        ((ContinuousLinearMap.compL ℝ E (E × E × E) ℝ).flip P₁).continuous.comp
          (hLd'.comp (u.continuous.prodMk
            ((u.continuous.comp
              ((continuous_fst.add continuous_const).prodMk continuous_snd)).prodMk
              (u.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))))))
      have hc2 : Continuous (fun p : ℝ × ℝ ↦
          (fderiv ℝ Ld (u (p.1 - Δt, p.2), u p, u (p.1 - Δt, p.2 + Δx))).comp P₂) :=
        ((ContinuousLinearMap.compL ℝ E (E × E × E) ℝ).flip P₂).continuous.comp
          (hLd'.comp ((u.continuous.comp
            ((continuous_fst.sub continuous_const).prodMk continuous_snd)).prodMk
              (u.continuous.prodMk (u.continuous.comp
                ((continuous_fst.sub continuous_const).prodMk
                  (continuous_snd.add continuous_const))))))
      have hc3 : Continuous (fun p : ℝ × ℝ ↦
          (fderiv ℝ Ld (u (p.1, p.2 - Δx), u (p.1 + Δt, p.2 - Δx), u p)).comp P₃) :=
        ((ContinuousLinearMap.compL ℝ E (E × E × E) ℝ).flip P₃).continuous.comp
          (hLd'.comp ((u.continuous.comp
            (continuous_fst.prodMk (continuous_snd.sub continuous_const))).prodMk
              ((u.continuous.comp ((continuous_fst.add continuous_const).prodMk
                (continuous_snd.sub continuous_const))).prodMk u.continuous)))
      exact (hc1.add hc2).add hc3
    have hF_per₁ : ∀ t x, del3ptFunc Δt Δx Ld u (t + b₀) x = del3ptFunc Δt Δx Ld u t x := by
      intro t x
      have h1 : t + b₀ + Δt = t + Δt + b₀ := by ring
      have h2 : t + b₀ - Δt = t - Δt + b₀ := by ring
      simp only [del3ptFunc_def, del3ptDir_def, h1, h2, u.periodic_fst_apply]
    have hF_per₂ : ∀ t x, del3ptFunc Δt Δx Ld u t (x + b₁) = del3ptFunc Δt Δx Ld u t x := by
      intro t x
      have h1 : x + b₁ + Δx = x + Δx + b₁ := by ring
      have h2 : x + b₁ - Δx = x - Δx + b₁ := by ring
      simp only [del3ptFunc_def, del3ptDir_def, h1, h2, u.periodic_snd_apply]
    exact eq_zero_of_torusIntegral_eq_zero hT_eq hF_cont hF_per₁ hF_per₂ fun v ↦ by
      rw [← hD'_eq v, h0]; rfl
  · intro hdel
    ext v
    rw [hD'_eq v]
    simp [hdel]

/-- **4-point analogue of Lemma "Continuous action for discrete field theory"
(`SymmetricCriticality.tex` line 100):** `u` is a stationary point of
`discreteContAction4pt T_end Δt Δx Ld` if and only if `del4ptFunc Δt Δx Ld u t x = 0` for all
`(t, x) ∈ ℝ × ℝ`. -/
theorem isStationary_discreteContAction4pt_iff_del4ptFunc {b₀ b₁ : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (0 < b₀)] [Fact (0 < b₁)]
    (T_end Δt Δx : ℝ) (hT_eq : T_end = b₀ ∨ T_end = -b₀)
    {Ld : E × E × E × E → ℝ} (hLd : ContDiff ℝ 1 Ld)
    {u : TorusC1 b₀ b₁ E} {D : TorusC1 b₀ b₁ E →L[ℝ] ℝ}
    (hD : HasFDerivAt (discreteContAction4pt T_end Δt Δx Ld) D u) :
    D = 0 ↔ ∀ t x : ℝ, del4ptFunc Δt Δx Ld u t x = 0 := by
  obtain ⟨D', hD'_eq, hD'⟩ := hasFDerivAt_discreteContAction4pt T_end Δt Δx hT_eq hLd u
  have hDeq : D = D' := hD.unique hD'
  subst hDeq
  constructor
  · intro h0
    have hF_cont : Continuous (fun p : ℝ × ℝ ↦ del4ptFunc Δt Δx Ld u p.1 p.2) := by
      have hLd' : Continuous (fderiv ℝ Ld) := hLd.continuous_fderiv one_ne_zero
      let P₁ : E →L[ℝ] E × E × E × E := (ContinuousLinearMap.id ℝ E).prod 0
      let P₂ : E →L[ℝ] E × E × E × E :=
        (0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0)
      let P₃ : E →L[ℝ] E × E × E × E :=
        (0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0))
      let P₄ : E →L[ℝ] E × E × E × E :=
        (0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod
          ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)))
      have hsh : ∀ a b : ℝ, Continuous (fun p : ℝ × ℝ ↦ u (p.1 + a, p.2 + b)) := fun a b ↦
        u.continuous.comp ((continuous_fst.add continuous_const).prodMk
          (continuous_snd.add continuous_const))
      have hsh' : ∀ a b : ℝ, Continuous (fun p : ℝ × ℝ ↦ u (p.1 - a, p.2 - b)) := fun a b ↦
        u.continuous.comp ((continuous_fst.sub continuous_const).prodMk
          (continuous_snd.sub continuous_const))
      have hsh1 : Continuous (fun p : ℝ × ℝ ↦ u (p.1 + Δt, p.2)) :=
        u.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)
      have hsh2 : Continuous (fun p : ℝ × ℝ ↦ u (p.1, p.2 + Δx)) :=
        u.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
      have hsh3 : Continuous (fun p : ℝ × ℝ ↦ u (p.1 - Δt, p.2)) :=
        u.continuous.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)
      have hsh4 : Continuous (fun p : ℝ × ℝ ↦ u (p.1, p.2 - Δx)) :=
        u.continuous.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
      have hsh5 : Continuous (fun p : ℝ × ℝ ↦ u (p.1 - Δt, p.2 + Δx)) :=
        u.continuous.comp ((continuous_fst.sub continuous_const).prodMk
          (continuous_snd.add continuous_const))
      have hsh6 : Continuous (fun p : ℝ × ℝ ↦ u (p.1 + Δt, p.2 - Δx)) :=
        u.continuous.comp ((continuous_fst.add continuous_const).prodMk
          (continuous_snd.sub continuous_const))
      have hc1 : Continuous (fun p : ℝ × ℝ ↦
          (fderiv ℝ Ld (u p, u (p.1 + Δt, p.2), u (p.1, p.2 + Δx),
            u (p.1 + Δt, p.2 + Δx))).comp P₁) :=
        ((ContinuousLinearMap.compL ℝ E (E × E × E × E) ℝ).flip P₁).continuous.comp
          (hLd'.comp (u.continuous.prodMk (hsh1.prodMk (hsh2.prodMk (hsh Δt Δx)))))
      have hc2 : Continuous (fun p : ℝ × ℝ ↦
          (fderiv ℝ Ld (u (p.1 - Δt, p.2), u p, u (p.1 - Δt, p.2 + Δx),
            u (p.1, p.2 + Δx))).comp P₂) :=
        ((ContinuousLinearMap.compL ℝ E (E × E × E × E) ℝ).flip P₂).continuous.comp
          (hLd'.comp (hsh3.prodMk (u.continuous.prodMk (hsh5.prodMk hsh2))))
      have hc3 : Continuous (fun p : ℝ × ℝ ↦
          (fderiv ℝ Ld (u (p.1, p.2 - Δx), u (p.1 + Δt, p.2 - Δx), u p,
            u (p.1 + Δt, p.2))).comp P₃) :=
        ((ContinuousLinearMap.compL ℝ E (E × E × E × E) ℝ).flip P₃).continuous.comp
          (hLd'.comp (hsh4.prodMk (hsh6.prodMk (u.continuous.prodMk hsh1))))
      have hc4 : Continuous (fun p : ℝ × ℝ ↦
          (fderiv ℝ Ld (u (p.1 - Δt, p.2 - Δx), u (p.1, p.2 - Δx),
            u (p.1 - Δt, p.2), u p)).comp P₄) :=
        ((ContinuousLinearMap.compL ℝ E (E × E × E × E) ℝ).flip P₄).continuous.comp
          (hLd'.comp ((hsh' Δt Δx).prodMk (hsh4.prodMk (hsh3.prodMk u.continuous))))
      exact ((hc1.add hc2).add hc3).add hc4
    have hF_per₁ : ∀ t x, del4ptFunc Δt Δx Ld u (t + b₀) x = del4ptFunc Δt Δx Ld u t x := by
      intro t x
      have h1 : t + b₀ + Δt = t + Δt + b₀ := by ring
      have h2 : t + b₀ - Δt = t - Δt + b₀ := by ring
      simp only [del4ptFunc_def, h1, h2, u.periodic_fst_apply]
    have hF_per₂ : ∀ t x, del4ptFunc Δt Δx Ld u t (x + b₁) = del4ptFunc Δt Δx Ld u t x := by
      intro t x
      have h1 : x + b₁ + Δx = x + Δx + b₁ := by ring
      have h2 : x + b₁ - Δx = x - Δx + b₁ := by ring
      simp only [del4ptFunc_def, h1, h2, u.periodic_snd_apply]
    exact eq_zero_of_torusIntegral_eq_zero hT_eq hF_cont hF_per₁ hF_per₂ fun v ↦ by
      rw [← hD'_eq v, h0]; rfl
  · intro hdel
    ext v
    rw [hD'_eq v]
    simp [hdel]

end DiscreteContinuousAction

end Papers.arxiv_2308_05082
