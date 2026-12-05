module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeru Takata, Aoto Takahashi, "Note on
   the summational invariant and corresponding local Maxwellian for the Enskog equation",
   arXiv:2312.03183, https://arxiv.org/abs/2312.03183, DOI: https://doi.org/10.3934/krm.2023040.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03183.MaxwellianCollision

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Streaming Operator, Grad Moment System, and Rigid-Body Flow Reduction

This module formalizes the streaming operator expansion `\eqref{eq:LHS}`, Grad's moment system
`\eqref{eq:const}`–`\eqref{eq:square3}`, the rigid-body flow specialization
`\eqref{eq:Tconst}`–`\eqref{eq:last}`, Remark 4.1 on radial Boltzmann flows, and the chord-rigidity
derivation of Appendix A (`\label{sec:app}`, lines 1039–1070) in Shigeru Takata and Aoto Takahashi,
*Note on the summational invariant and corresponding local Maxwellian for the Enskog equation*
(`arXiv:2312.03183`, `Note20231128.tex`, lines 493–591 and 1039–1070).

## Main declarations

* `streaming_localMaxwellian`, `localMaxwellian_grad_iff`, `grad_square_iff_coord`,
  `grad_trace_eq_zero`, `grad_continuity_eq`: streaming expansion `\eqref{eq:LHS}`, Grad moment
  system `\eqref{eq:const}`–`\eqref{eq:square3}`, and continuity equation.
* `satisfiesEnskogEqOn_localMaxwellian_rigidFlowVel_iff`: rigid-flow Maxwellian PDE equivalence
  via `\eqref{eq:Tconst}`, `\eqref{eq:lnrho}`, and `\eqref{eq:last}`.
* `boltzmann_radial_flow_admissible`, `eq_rigidFlowVel_and_deriv_T_zero_of_grad_and_chord`.

## Source correspondence

* `Note20231128.tex` (`arXiv:2312.03183`):
  - `\label{eq:LHS}`, `\label{eq:const}`–`\label{eq:square3}` (lines 493–529):
    `streaming_localMaxwellian`, `localMaxwellian_grad_iff`, `grad_trace_eq_zero`,
    `grad_continuity_eq`.
  - `\label{eq:Tconst}`, `\label{eq:last}` and Remark 4.1 (lines 530–591):
    `satisfiesEnskogEqOn_localMaxwellian_rigidFlowVel_iff`, `boltzmann_radial_flow_admissible`.
  - `\label{sec:app}`, `\label{eq:app}` (lines 1039–1070):
    `eq_rigidFlowVel_and_deriv_T_zero_of_grad_and_chord`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2312_03183

/-- Exact temporal derivative, spatial Fréchet derivative, and streaming expansion `\eqref{eq:LHS}`
(lines 493–504) of a general time- and space-dependent local Maxwellian
$f_e(t, \bm{X}, \bm{\xi}) = \mathrm{localMaxwellian}(\rho(t,\bm{X}), R, T(t), \bm{v}(t,\bm{X}),
\bm{\xi})$. -/
theorem streaming_localMaxwellian {ρ : ℝ → Vec3 → ℝ} {R : ℝ} {T : ℝ → ℝ}
    {v : ℝ → Vec3 → Vec3} {t : ℝ} {X : Vec3} {dρ_dt dT_dt : ℝ}
    {dρ_dX : Vec3 →L[ℝ] ℝ} {dv_dt : Vec3} {dv_dX : Vec3 →L[ℝ] Vec3}
    (hρ : 0 < ρ t X) (hR : 0 < R) (hT : 0 < T t)
    (hρ_t : HasDerivAt (fun s ↦ ρ s X) dρ_dt t)
    (hρ_X : HasFDerivAt (ρ t) dρ_dX X)
    (hT_t : HasDerivAt T dT_dt t)
    (hv_t : HasDerivAt (fun s ↦ v s X) dv_dt t)
    (hv_X : HasFDerivAt (v t) dv_dX X) (ξ : Vec3) :
    HasDerivAt (fun s ↦ localMaxwellian (ρ s X) R (T s) (v s X) ξ)
      ((dρ_dt / ρ t X + ⟪ξ - v t X, dv_dt⟫ / (R * T t) +
        (‖ξ - v t X‖ ^ 2 / (2 * R * T t) - 3 / 2) * (dT_dt / T t)) *
        localMaxwellian (ρ t X) R (T t) (v t X) ξ) t ∧
    HasFDerivAt (fun Y ↦ localMaxwellian (ρ t Y) R (T t) (v t Y) ξ)
      (localMaxwellian (ρ t X) R (T t) (v t X) ξ • ((1 / ρ t X) • dρ_dX +
        (1 / (R * T t)) • (innerSL ℝ (ξ - v t X)).comp dv_dX)) X ∧
    ((dρ_dt / ρ t X + ⟪ξ - v t X, dv_dt⟫ / (R * T t) +
        (‖ξ - v t X‖ ^ 2 / (2 * R * T t) - 3 / 2) * (dT_dt / T t)) *
        localMaxwellian (ρ t X) R (T t) (v t X) ξ +
      (localMaxwellian (ρ t X) R (T t) (v t X) ξ • ((1 / ρ t X) • dρ_dX +
        (1 / (R * T t)) • (innerSL ℝ (ξ - v t X)).comp dv_dX)) ξ =
      (dρ_dt / ρ t X + ⟪ξ - v t X, dv_dt⟫ / (R * T t) +
        (‖ξ - v t X‖ ^ 2 / (2 * R * T t) - 3 / 2) * (dT_dt / T t) +
        dρ_dX (v t X) / ρ t X + ⟪ξ - v t X, dv_dX (v t X)⟫ / (R * T t) +
        dρ_dX (ξ - v t X) / ρ t X + ⟪ξ - v t X, dv_dX (ξ - v t X)⟫ / (R * T t)) *
        localMaxwellian (ρ t X) R (T t) (v t X) ξ) := by
  have h2RT_pos : 0 < 2 * R * T t := by positivity
  have h2πRT_pos : 0 < 2 * Real.pi * R * T t := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hT_ev : ∀ᶠ s : ℝ in 𝓝 t, 0 < T s :=
      hT_t.continuousAt.eventually (lt_mem_nhds hT)
    set E : ℝ → ℝ := fun s ↦
      -(3 / 2 : ℝ) * Real.log (2 * Real.pi * R * T s) - ‖ξ - v s X‖ ^ 2 * (2 * R * T s)⁻¹
    have hfun_ev : (fun s ↦ localMaxwellian (ρ s X) R (T s) (v s X) ξ) =ᶠ[𝓝 t]
        fun s ↦ ρ s X * Real.exp (E s) := by
      filter_upwards [hT_ev] with s hs
      have hbase_s : 0 < 2 * Real.pi * R * T s := by positivity
      rw [localMaxwellian_def, Real.rpow_def_of_pos hbase_s, div_eq_mul_inv,
        ← Real.exp_neg, mul_assoc, ← Real.exp_add]
      dsimp [E]; congr 2; ring
    have hlog_d : HasDerivAt (fun s ↦ -(3 / 2 : ℝ) * Real.log (2 * Real.pi * R * T s))
        (-(3 / 2 : ℝ) * ((2 * Real.pi * R * dT_dt) / (2 * Real.pi * R * T t))) t :=
      ((hT_t.const_mul (2 * Real.pi * R)).log h2πRT_pos.ne').const_mul (-(3 / 2 : ℝ))
    have hnorm_d : HasDerivAt (fun s ↦ ‖ξ - v s X‖ ^ 2) (-2 * ⟪ξ - v t X, dv_dt⟫) t := by
      have hsub : HasDerivAt (fun s ↦ ξ - v s X) (-dv_dt) t := by
        convert (hasDerivAt_const t ξ).sub hv_t using 1; rw [zero_sub]
      have hinn := hsub.inner ℝ hsub
      have hfun_sq : (fun s ↦ ⟪ξ - v s X, ξ - v s X⟫) = fun s ↦ ‖ξ - v s X‖ ^ 2 := by
        ext s; exact real_inner_self_eq_norm_sq _
      rw [hfun_sq] at hinn
      convert hinn using 1
      rw [inner_neg_right, inner_neg_left, real_inner_comm (ξ - v t X) dv_dt]
      ring
    have hinv_d : HasDerivAt (fun s ↦ (2 * R * T s)⁻¹)
        (-(2 * R * dT_dt) / (2 * R * T t) ^ 2) t :=
      (hT_t.const_mul (2 * R)).inv h2RT_pos.ne'
    have htot_d := hρ_t.mul ((hlog_d.sub (hnorm_d.mul hinv_d)).exp)
    have hexp_val : Real.exp (E t) =
        ((2 * Real.pi * R * T t) ^ ((3 : ℝ) / 2))⁻¹ *
          Real.exp (-‖ξ - v t X‖ ^ 2 / (2 * R * T t)) := by
      dsimp [E]
      have hsub_eq : -(3 / 2 : ℝ) * Real.log (2 * Real.pi * R * T t) -
          ‖ξ - v t X‖ ^ 2 * (2 * R * T t)⁻¹ =
          -(Real.log (2 * Real.pi * R * T t) * ((3 : ℝ) / 2)) +
            (-‖ξ - v t X‖ ^ 2 / (2 * R * T t)) := by ring
      rw [hsub_eq, Real.exp_add, Real.exp_neg, ← Real.rpow_def_of_pos h2πRT_pos]
    have htot_eq : dρ_dt * Real.exp (E t) + ρ t X *
        (Real.exp (E t) * (-(3 / 2 : ℝ) * ((2 * Real.pi * R * dT_dt) / (2 * Real.pi * R * T t)) -
          ((-2 * ⟪ξ - v t X, dv_dt⟫) * (2 * R * T t)⁻¹ +
            ‖ξ - v t X‖ ^ 2 * (-(2 * R * dT_dt) / (2 * R * T t) ^ 2)))) =
        (dρ_dt / ρ t X + ⟪ξ - v t X, dv_dt⟫ / (R * T t) +
          (‖ξ - v t X‖ ^ 2 / (2 * R * T t) - 3 / 2) * (dT_dt / T t)) *
          localMaxwellian (ρ t X) R (T t) (v t X) ξ := by
      rw [localMaxwellian_def, hexp_val]
      have hρ_ne : ρ t X ≠ 0 := hρ.ne'
      have hT_ne : T t ≠ 0 := hT.ne'
      have hR_ne : R ≠ 0 := hR.ne'
      have hπ_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hpow_ne : (2 * Real.pi * R * T t) ^ ((3 : ℝ) / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos h2πRT_pos _).ne'
      field_simp [hρ_ne, hT_ne, hR_ne, hπ_ne, hpow_ne]
      ring
    convert htot_d.congr_of_eventuallyEq hfun_ev using 1
    exact htot_eq.symm
  · set Z : ℝ := (2 * Real.pi * R * T t) ^ ((3 : ℝ) / 2)
    have hZ_ne : Z ≠ 0 := (Real.rpow_pos_of_pos h2πRT_pos _).ne'
    have hnsq : HasFDerivAt (fun Y ↦ ‖v t Y - ξ‖ ^ 2)
        ((2 • innerSL ℝ (v t X - ξ)).comp dv_dX) X :=
      (TauCeti.hasFDerivAt_norm_sq_sub ξ (v t X)).comp X hv_X
    have hexp_Y := (hnsq.const_mul (-(2 * R * T t)⁻¹)).exp
    have htot_Y := (hρ_X.mul hexp_Y).const_mul Z⁻¹
    convert htot_Y using 1
    · ext Y; rw [localMaxwellian_def, norm_sub_rev]; dsimp [Z]; ring_nf
    · ext w
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
      rw [localMaxwellian_def, norm_sub_rev (v t X) ξ, inner_sub_left, inner_sub_left]
      have harg_eq : -(2 * R * T t)⁻¹ * ‖ξ - v t X‖ ^ 2 = -‖ξ - v t X‖ ^ 2 / (2 * R * T t) := by
        ring
      rw [harg_eq]; dsimp [Z]
      have hρ_ne : ρ t X ≠ 0 := hρ.ne'
      have hR_ne : R ≠ 0 := hR.ne'
      have hT_ne : T t ≠ 0 := hT.ne'
      field_simp [hρ_ne, hR_ne, hT_ne, hZ_ne]
      ring
  · simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul]
    have h1 : dρ_dX ξ = dρ_dX (v t X) + dρ_dX (ξ - v t X) := by
      rw [← map_add, add_sub_cancel]
    have h2 : dv_dX ξ = dv_dX (v t X) + dv_dX (ξ - v t X) := by
      rw [← map_add, add_sub_cancel]
    rw [h1, h2, inner_add_right]
    ring

private lemma quad_poly_vec3_eq_zero_iff (c₀ a : ℝ) (b : Vec3) (A : Vec3 →L[ℝ] Vec3) :
    (∀ w : Vec3, c₀ + ⟪b, w⟫ + (a * ‖w‖ ^ 2 + ⟪w, A w⟫) = 0) ↔
      c₀ = 0 ∧ b = 0 ∧ (∀ w₁ w₂ : Vec3, 2 * a * ⟪w₁, w₂⟫ + ⟪w₁, A w₂⟫ + ⟪w₂, A w₁⟫ = 0) := by
  constructor
  · intro h
    have hc₀ : c₀ = 0 := by
      have h0 := h 0
      simp only [inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, map_zero, add_zero] at h0
      exact h0
    have hb : b = 0 := by
      have hpos := h b; have hneg := h (-b)
      simp only [hc₀, zero_add, inner_neg_right, norm_neg, map_neg, inner_neg_left,
        neg_neg] at hpos hneg
      exact inner_self_eq_zero.mp (by linarith : ⟪b, b⟫ = 0)
    refine ⟨hc₀, hb, fun w₁ w₂ ↦ ?_⟩
    have h12 := h (w₁ + w₂); have h1 := h w₁; have h2 := h w₂
    simp only [hc₀, hb, zero_add, inner_zero_left] at h12 h1 h2
    rw [norm_add_sq_real, map_add, inner_add_left, inner_add_right, inner_add_right] at h12
    linarith
  · rintro ⟨rfl, rfl, hquad⟩ w
    have hww := hquad w w
    rw [real_inner_self_eq_norm_sq] at hww
    simp only [zero_add, inner_zero_left]
    linarith

/-- Equivalence between the pointwise Enskog PDE (`\eqref{ES}`, line 414) on a local Maxwellian at
$(t, \bm{X})$ and Grad's three macroscopic moment equations `\eqref{eq:const}`–`\eqref{eq:square2}`
(lines 506–520). -/
theorem localMaxwellian_grad_iff {σ m R : ℝ} {g : ℝ → Vec3 → Vec3 → ℝ}
    {ρ : ℝ → Vec3 → ℝ} {T : ℝ → ℝ} {v : ℝ → Vec3 → Vec3}
    {t : ℝ} {X : Vec3} {dρ_dt dT_dt : ℝ}
    {dρ_dX : Vec3 →L[ℝ] ℝ} {dv_dt : Vec3} {dv_dX : Vec3 →L[ℝ] Vec3}
    {df_dt : Vec3 → ℝ} {df_dX : Vec3 → (Vec3 →L[ℝ] ℝ)}
    (hρ : 0 < ρ t X) (hR : 0 < R) (hT : 0 < T t)
    (hρ_t : HasDerivAt (fun s ↦ ρ s X) dρ_dt t)
    (hρ_X : HasFDerivAt (ρ t) dρ_dX X)
    (hT_t : HasDerivAt T dT_dt t)
    (hv_t : HasDerivAt (fun s ↦ v s X) dv_dt t)
    (hv_X : HasFDerivAt (v t) dv_dX X)
    (hf_t : ∀ ξ : Vec3, HasDerivAt (fun s ↦ localMaxwellian (ρ s X) R (T s) (v s X) ξ) (df_dt ξ) t)
    (hf_X : ∀ ξ : Vec3, HasFDerivAt (fun Y ↦ localMaxwellian (ρ t Y) R (T t) (v t Y) ξ) (df_dX ξ) X)
    (hchord : ∀ α : Metric.sphere (0 : Vec3) 1, ⟪v t (X + σ • α.1) - v t X, α.1⟫ = 0)
    (hv_cont : Continuous (fun α : Metric.sphere (0 : Vec3) 1 ↦ v t (X + σ • α.1)))
    (hgρ_int : Integrable (fun α : Metric.sphere (0 : Vec3) 1 ↦
      g t (X + σ • α.1) X * ρ t (X + σ • α.1)) sphereMeasure)
    (hg_symm : ∀ α : Metric.sphere (0 : Vec3) 1, g t (X + σ • α.1) X = g t X (X + σ • α.1)) :
    (∀ ξ : Vec3, df_dt ξ + (df_dX ξ) ξ =
      enskogCollision σ m (g t) (fun Y u ↦ localMaxwellian (ρ t Y) R (T t) (v t Y) u) X ξ) ↔
      (dρ_dt / ρ t X - (3 / 2 : ℝ) * (dT_dt / T t) + dρ_dX (v t X) / ρ t X = 0) ∧
      ((1 / (R * T t)) • (dv_dt + dv_dX (v t X)) + (1 / ρ t X) • gradVec dρ_dX =
        -(σ ^ 2 / m) • ∫ α : Metric.sphere (0 : Vec3) 1,
          (ρ t (X + σ • α.1) * g t X (X + σ • α.1)) • α.1 ∂sphereMeasure) ∧
      (∀ w₁ w₂ : Vec3, (dT_dt / T t) * ⟪w₁, w₂⟫ + ⟪w₁, dv_dX w₂⟫ + ⟪w₂, dv_dX w₁⟫ = 0) := by
  set I_vec : Vec3 := ∫ α : Metric.sphere (0 : Vec3) 1,
    (ρ t (X + σ • α.1) * g t X (X + σ • α.1)) • α.1 ∂sphereMeasure
  have hI_eq : (∫ α : Metric.sphere (0 : Vec3) 1,
      (g t (X + σ • α.1) X * ρ t (X + σ • α.1)) • α.1 ∂sphereMeasure) = I_vec := by
    refine integral_congr_ae (ae_of_all _ fun α ↦ ?_)
    dsimp only; rw [hg_symm α, mul_comm]
  set c₀ : ℝ := dρ_dt / ρ t X - (3 / 2 : ℝ) * (dT_dt / T t) + dρ_dX (v t X) / ρ t X
  set b_lhs : Vec3 := (1 / (R * T t)) • (dv_dt + dv_dX (v t X)) + (1 / ρ t X) • gradVec dρ_dX
  set b_rhs : Vec3 := -(σ ^ 2 / m) • I_vec
  set b : Vec3 := b_lhs - b_rhs
  set a : ℝ := (1 / (2 * R * T t)) * (dT_dt / T t)
  set A : Vec3 →L[ℝ] Vec3 := (1 / (R * T t)) • dv_dX
  have hpde_iff :
      (∀ ξ : Vec3, df_dt ξ + (df_dX ξ) ξ =
        enskogCollision σ m (g t) (fun Y u ↦ localMaxwellian (ρ t Y) R (T t) (v t Y) u) X ξ) ↔
      (∀ w : Vec3, c₀ + ⟪b, w⟫ + (a * ‖w‖ ^ 2 + ⟪w, A w⟫) = 0) := by
    have hξ_iff : ∀ ξ : Vec3,
        (df_dt ξ + (df_dX ξ) ξ =
          enskogCollision σ m (g t) (fun Y u ↦ localMaxwellian (ρ t Y) R (T t) (v t Y) u) X ξ) ↔
        (c₀ + ⟪b, ξ - v t X⟫ + (a * ‖ξ - v t X‖ ^ 2 + ⟪ξ - v t X, A (ξ - v t X)⟫) = 0) := by
      intro ξ
      obtain ⟨hd_t, hd_X, hstream⟩ :=
        streaming_localMaxwellian hρ hR hT hρ_t hρ_X hT_t hv_t hv_X ξ
      rw [(hf_t ξ).unique hd_t, (hf_X ξ).unique hd_X, hstream,
        enskogCollision_localMaxwellian σ m hR hT (g t) (ρ t) (v t) X ξ hchord hv_cont hgρ_int,
        hI_eq]
      have hf_pos : 0 < localMaxwellian (ρ t X) R (T t) (v t X) ξ :=
        localMaxwellian_pos hρ hR hT (v t X) ξ
      have hlin_id : ⟪b, ξ - v t X⟫ =
          ⟪ξ - v t X, dv_dt⟫ / (R * T t) + ⟪ξ - v t X, dv_dX (v t X)⟫ / (R * T t) +
            dρ_dX (ξ - v t X) / ρ t X + (σ ^ 2 / m) * ⟪ξ - v t X, I_vec⟫ := by
        dsimp [b, b_lhs, b_rhs]
        rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
          inner_add_left, inner_gradVec, real_inner_comm (ξ - v t X) dv_dt,
          real_inner_comm (ξ - v t X) (dv_dX (v t X)), real_inner_comm (ξ - v t X) I_vec]
        simp only [conj_trivial, map_neg]
        ring
      have hquad_id : a * ‖ξ - v t X‖ ^ 2 + ⟪ξ - v t X, A (ξ - v t X)⟫ =
          (‖ξ - v t X‖ ^ 2 / (2 * R * T t)) * (dT_dt / T t) +
            ⟪ξ - v t X, dv_dX (ξ - v t X)⟫ / (R * T t) := by
        dsimp [a, A]; rw [smul_apply, inner_smul_right]; ring
      rw [hlin_id, hquad_id]; dsimp [c₀]
      constructor
      · intro h
        have hsub : (dρ_dt / ρ t X - 3 / 2 * (dT_dt / T t) + dρ_dX (v t X) / ρ t X +
            (⟪ξ - v t X, dv_dt⟫ / (R * T t) + ⟪ξ - v t X, dv_dX (v t X)⟫ / (R * T t) +
              dρ_dX (ξ - v t X) / ρ t X + (σ ^ 2 / m) * ⟪ξ - v t X, I_vec⟫) +
            (‖ξ - v t X‖ ^ 2 / (2 * R * T t) * (dT_dt / T t) +
              ⟪ξ - v t X, dv_dX (ξ - v t X)⟫ / (R * T t))) *
            localMaxwellian (ρ t X) R (T t) (v t X) ξ = 0 := by linarith
        exact (mul_eq_zero.mp hsub).resolve_right hf_pos.ne'
      · intro h0
        have hmul := congrArg (fun z ↦ z * localMaxwellian (ρ t X) R (T t) (v t X) ξ) h0
        linarith
    constructor
    · intro hpde w
      have hw := (hξ_iff (v t X + w)).mp (hpde (v t X + w))
      rwa [add_sub_cancel_left] at hw
    · intro hpoly ξ
      exact (hξ_iff ξ).mpr (hpoly (ξ - v t X))
  rw [hpde_iff, quad_poly_vec3_eq_zero_iff]
  have hb_iff : b = 0 ↔ b_lhs = b_rhs := sub_eq_zero
  have hRT_ne : R * T t ≠ 0 := (mul_pos hR hT).ne'
  have hT_ne : T t ≠ 0 := hT.ne'
  have hquad_iff :
      (∀ w₁ w₂ : Vec3, 2 * a * ⟪w₁, w₂⟫ + ⟪w₁, A w₂⟫ + ⟪w₂, A w₁⟫ = 0) ↔
      (∀ w₁ w₂ : Vec3, (dT_dt / T t) * ⟪w₁, w₂⟫ + ⟪w₁, dv_dX w₂⟫ + ⟪w₂, dv_dX w₁⟫ = 0) := by
    constructor <;> intro h w₁ w₂
    · have hw := congrArg ((R * T t) * ·) (h w₁ w₂)
      dsimp [a, A] at hw
      simp only [smul_apply, inner_smul_right] at hw
      field_simp [hR.ne', hT_ne] at hw ⊢
      linarith
    · have hw := h w₁ w₂
      dsimp [a, A]
      simp only [smul_apply, inner_smul_right]
      field_simp [hR.ne', hT_ne] at hw ⊢
      linarith
  rw [hb_iff, hquad_iff]

/-- Coordinate form of Grad's symmetric strain-rate equation `\eqref{eq:square2}` (lines 517–520)
with respect to the standard orthonormal basis `![eX, eY, eZ]`. -/
theorem grad_square_iff_coord {dT_dt T : ℝ} {dv_dX : Vec3 →L[ℝ] Vec3} :
    (∀ w₁ w₂ : Vec3, (dT_dt / T) * ⟪w₁, w₂⟫ + ⟪w₁, dv_dX w₂⟫ + ⟪w₂, dv_dX w₁⟫ = 0) ↔
      ∀ i j : Fin 3,
        (if i = j then dT_dt / T else 0) +
          dv_dX (![eX, eY, eZ] i) j + dv_dX (![eX, eY, eZ] j) i = 0 := by
  constructor
  · intro h i j
    have hij := h (![eX, eY, eZ] i) (![eX, eY, eZ] j)
    fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;>
      simp only [inner_vec3_eq, eX_zero, eX_one, eX_two,
        eY_zero, eY_one, eY_two, eZ_zero, eZ_one, eZ_two] at hij ⊢ <;> linarith
  · intro hc w₁ w₂
    have hw₁ : w₁ = w₁ 0 • eX + w₁ 1 • eY + w₁ 2 • eZ := by apply vec3_ext <;> simp
    have hw₂ : w₂ = w₂ 0 • eX + w₂ 1 • eY + w₂ 2 • eZ := by apply vec3_ext <;> simp
    have h00 := hc 0 0; have h01 := hc 0 1; have h02 := hc 0 2
    have h11 := hc 1 1; have h12 := hc 1 2; have h22 := hc 2 2
    dsimp at h00 h01 h02 h11 h12 h22
    conv_lhs => rw [hw₁, hw₂]
    simp only [map_add, map_smul, inner_vec3_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      eX_zero, eX_one, eX_two, eY_zero, eY_one, eY_two, eZ_zero, eZ_one, eZ_two]
    linarith [congrArg (fun z ↦ w₁ 0 * w₂ 0 * z) h00,
      congrArg (fun z ↦ (w₁ 0 * w₂ 1 + w₁ 1 * w₂ 0) * z) h01,
      congrArg (fun z ↦ (w₁ 0 * w₂ 2 + w₁ 2 * w₂ 0) * z) h02,
      congrArg (fun z ↦ w₁ 1 * w₂ 1 * z) h11,
      congrArg (fun z ↦ (w₁ 1 * w₂ 2 + w₁ 2 * w₂ 1) * z) h12,
      congrArg (fun z ↦ w₁ 2 * w₂ 2 * z) h22]

/-- Trace of `\eqref{eq:square2}` yielding `\eqref{eq:square3}` (lines 524–527):
$\frac{3}{2}\frac{d \ln T}{dt} + \nabla_{\bm{X}} \cdot \bm{v} = 0$. -/
theorem grad_trace_eq_zero {dT_dt T : ℝ} {dv_dX : Vec3 →L[ℝ] Vec3}
    (hsq : ∀ w₁ w₂ : Vec3, (dT_dt / T) * ⟪w₁, w₂⟫ + ⟪w₁, dv_dX w₂⟫ + ⟪w₂, dv_dX w₁⟫ = 0) :
    (3 / 2 : ℝ) * (dT_dt / T) + (dv_dX eX 0 + dv_dX eY 1 + dv_dX eZ 2) = 0 := by
  have hx := hsq eX eX; have hy := hsq eY eY; have hz := hsq eZ eZ
  simp only [inner_vec3_eq, eX_zero, eX_one, eX_two, eY_zero, eY_one, eY_two,
    eZ_zero, eZ_one, eZ_two] at hx hy hz
  linarith

/-- Combining `\eqref{eq:const}` with `\eqref{eq:square3}` yields the macroscopic continuity
equation $\partial_t \rho + \bm{v} \cdot \nabla_{\bm{X}} \rho + \rho (\nabla_{\bm{X}} \cdot \bm{v})
= 0$ (line 528). -/
theorem grad_continuity_eq {ρ dρ_dt dT_dt T : ℝ} {v : Vec3}
    {dρ_dX : Vec3 →L[ℝ] ℝ} {dv_dX : Vec3 →L[ℝ] Vec3} (hρ : ρ ≠ 0)
    (hconst : dρ_dt / ρ - (3 / 2 : ℝ) * (dT_dt / T) + dρ_dX v / ρ = 0)
    (hsq : ∀ w₁ w₂ : Vec3, (dT_dt / T) * ⟪w₁, w₂⟫ + ⟪w₁, dv_dX w₂⟫ + ⟪w₂, dv_dX w₁⟫ = 0) :
    dρ_dt + dρ_dX v + ρ * (dv_dX eX 0 + dv_dX eY 1 + dv_dX eZ 2) = 0 := by
  have htr := grad_trace_eq_zero hsq
  have hsum : dρ_dt / ρ + dρ_dX v / ρ + (dv_dX eX 0 + dv_dX eY 1 + dv_dX eZ 2) = 0 := by
    linarith
  have hmul := congrArg (ρ * ·) hsum
  field_simp [hρ] at hmul
  linarith

/-! ### 4. Rigid-body flow specialization, Remark 4.1, and Appendix A -/

/-- Continuous linear map $\bm{h} \mapsto \bm{h} \times \bm{\omega}$ representing the spatial
Jacobian of `rigidFlowVel u ω` (`\eqref{eq:velocity}`, line 535). -/
def crossRightCLM (ω : Vec3) : Vec3 →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ crossVec h ω
      map_add' := fun a b ↦ crossVec_add_left a b ω
      map_smul' := fun r a ↦ crossVec_smul_left r a ω }

@[simp] theorem crossRightCLM_apply (ω h : Vec3) :
    crossRightCLM ω h = crossVec h ω := by rfl

/-- Spatial Fréchet derivative of `rigidFlowVel u ω` is `crossRightCLM ω` (Eq. (22), line 535). -/
theorem hasFDerivAt_rigidFlowVel (u ω X : Vec3) :
    HasFDerivAt (rigidFlowVel u ω) (crossRightCLM ω) X := by
  have hfun : rigidFlowVel u ω = fun Y ↦ u + crossRightCLM ω Y :=
    funext fun Y ↦ rigidFlowVel_def u ω Y
  rw [hfun]
  exact (crossRightCLM ω).hasFDerivAt.const_add u

/-- Time derivative of `s ↦ rigidFlowVel (u s) (ω s) X` for differentiable `u` and `ω`. -/
theorem hasDerivAt_rigidFlowVel {u ω : ℝ → Vec3} {du_dt dω_dt : Vec3} {t : ℝ}
    (hu : HasDerivAt u du_dt t) (hω : HasDerivAt ω dω_dt t) (X : Vec3) :
    HasDerivAt (fun s ↦ rigidFlowVel (u s) (ω s) X) (du_dt + crossVec X dω_dt) t := by
  set L_X : Vec3 →L[ℝ] Vec3 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ crossVec X w
        map_add' := fun a b ↦ crossVec_add_right X a b
        map_smul' := fun r a ↦ crossVec_smul_right r X a }
  have hfun : (fun s ↦ rigidFlowVel (u s) (ω s) X) = fun s ↦ u s + L_X (ω s) :=
    funext fun s ↦ rigidFlowVel_def (u s) (ω s) X
  rw [hfun]
  exact hu.add (L_X.hasFDerivAt.comp_hasDerivAt t hω)

/-- Skew-symmetry of the spatial velocity gradient of `rigidFlowVel` (Eq. (23), lines 539–540). -/
theorem rigidFlowVel_fderiv_skew (ω w₁ w₂ : Vec3) :
    ⟪w₁, crossRightCLM ω w₂⟫ + ⟪w₂, crossRightCLM ω w₁⟫ = 0 := by
  simp only [crossRightCLM_apply]
  rw [inner_crossVec_permutation w₁ w₂ ω, ← crossVec_anticomm w₁ ω, inner_neg_right]
  ring

/-- Incompressibility ($\nabla_{\bm{X}} \cdot \bm{v} = 0$) of `rigidFlowVel` (Eq. (23), line 541).
-/
theorem rigidFlowVel_div_zero (ω : Vec3) :
    crossRightCLM ω eX 0 + crossRightCLM ω eY 1 + crossRightCLM ω eZ 2 = 0 := by
  simp [crossRightCLM_apply]

/-- BAC--CAB simplification of the convective acceleration $(\bm{v} \cdot \nabla_{\bm{X}}) \bm{v}$
for rigid-body flow (lines 561–569). -/
theorem crossVec_rigidFlowVel (u ω X : Vec3) :
    crossVec (rigidFlowVel u ω X) ω = crossVec u ω + ⟪X, ω⟫ • ω - ‖ω‖ ^ 2 • X := by
  rw [rigidFlowVel_def, crossVec_add_left, ← crossVec_anticomm ω (crossVec X ω),
    crossVec_crossVec ω X ω, real_inner_self_eq_norm_sq, real_inner_comm X ω]
  abel

/-- Complete characterization of admissible rigid-flow local Maxwellian solutions of the Enskog
equation on a nonempty spatial domain $D$ (`\eqref{eq:Tconst}`, `\eqref{eq:lnrho}`, and
`\eqref{eq:last}`, lines 544–583). -/
theorem satisfiesEnskogEqOn_localMaxwellian_rigidFlowVel_iff {D : Set Vec3} (hD : D.Nonempty)
    {σ m R : ℝ} (hR : 0 < R) {g : ℝ → Vec3 → Vec3 → ℝ}
    {ρ dρ_dt : ℝ → Vec3 → ℝ} {dρ_dX : ℝ → Vec3 → (Vec3 →L[ℝ] ℝ)}
    {T dT_dt : ℝ → ℝ} {u du_dt ω dω_dt : ℝ → Vec3}
    (hρ_pos : ∀ t : ℝ, ∀ X ∈ D, 0 < ρ t X)
    (hT_pos : ∀ t : ℝ, 0 < T t)
    (hρ_t : ∀ t : ℝ, ∀ X ∈ D, HasDerivAt (fun s ↦ ρ s X) (dρ_dt t X) t)
    (hρ_X : ∀ t : ℝ, ∀ X ∈ D, HasFDerivAt (ρ t) (dρ_dX t X) X)
    (hT_t : ∀ t : ℝ, HasDerivAt T (dT_dt t) t)
    (hu_t : ∀ t : ℝ, HasDerivAt u (du_dt t) t)
    (hω_t : ∀ t : ℝ, HasDerivAt ω (dω_dt t) t)
    (hg_symm : ∀ t : ℝ, ∀ X ∈ D, ∀ α : Metric.sphere (0 : Vec3) 1,
      g t (X + σ • α.1) X = g t X (X + σ • α.1))
    (hgρ_int : ∀ t : ℝ, ∀ X ∈ D, Integrable (fun α : Metric.sphere (0 : Vec3) 1 ↦
      g t (X + σ • α.1) X * ρ t (X + σ • α.1)) sphereMeasure) :
    SatisfiesEnskogEqOn D σ m g
        (fun t X ξ ↦ localMaxwellian (ρ t X) R (T t) (rigidFlowVel (u t) (ω t) X) ξ) ↔
      (∀ t : ℝ, dT_dt t = 0) ∧
      (∀ t : ℝ, ∀ X ∈ D, dρ_dt t X + dρ_dX t X (rigidFlowVel (u t) (ω t) X) = 0) ∧
      (∀ t : ℝ, ∀ X ∈ D,
        du_dt t + crossVec (u t) (ω t) + crossVec X (dω_dt t) +
          ⟪X, ω t⟫ • ω t - ‖ω t‖ ^ 2 • X + (R * T t / ρ t X) • gradVec (dρ_dX t X) =
          -(R * T t * (σ ^ 2 / m)) • ∫ α : Metric.sphere (0 : Vec3) 1,
            (ρ t (X + σ • α.1) * g t X (X + σ • α.1)) • α.1 ∂sphereMeasure) := by
  set v : ℝ → Vec3 → Vec3 := fun t X ↦ rigidFlowVel (u t) (ω t) X
  have hv_cont : ∀ (t : ℝ) (X : Vec3),
      Continuous (fun α : Metric.sphere (0 : Vec3) 1 ↦ v t (X + σ • α.1)) := by
    intro t X
    have hfun : rigidFlowVel (u t) (ω t) = fun Y ↦ u t + crossRightCLM (ω t) Y :=
      funext fun Y ↦ rigidFlowVel_def (u t) (ω t) Y
    have hc : Continuous (rigidFlowVel (u t) (ω t)) := by
      rw [hfun]
      exact continuous_const.add (crossRightCLM (ω t)).continuous
    have harg : Continuous (fun α : Metric.sphere (0 : Vec3) 1 ↦ X + σ • α.1) := by fun_prop
    exact hc.comp harg
  have hpointwise : ∀ (t : ℝ) (X : Vec3), X ∈ D →
      ((∀ ξ : Vec3, ∃ (df_dt : ℝ) (df_dX : Vec3 →L[ℝ] ℝ),
          HasDerivAt (fun s ↦ localMaxwellian (ρ s X) R (T s) (v s X) ξ) df_dt t ∧
          HasFDerivAt (fun Y ↦ localMaxwellian (ρ t Y) R (T t) (v t Y) ξ) df_dX X ∧
          df_dt + df_dX ξ = enskogCollision σ m (g t)
            (fun Y w ↦ localMaxwellian (ρ t Y) R (T t) (v t Y) w) X ξ) ↔
        (dT_dt t = 0 ∧
          (dρ_dt t X + dρ_dX t X (v t X) = 0) ∧
          (du_dt t + crossVec (u t) (ω t) + crossVec X (dω_dt t) +
            ⟪X, ω t⟫ • ω t - ‖ω t‖ ^ 2 • X + (R * T t / ρ t X) • gradVec (dρ_dX t X) =
            -(R * T t * (σ ^ 2 / m)) • ∫ α : Metric.sphere (0 : Vec3) 1,
              (ρ t (X + σ • α.1) * g t X (X + σ • α.1)) • α.1 ∂sphereMeasure))) := by
    intro t X hX
    have hv_t : HasDerivAt (fun s ↦ v s X) (du_dt t + crossVec X (dω_dt t)) t :=
      hasDerivAt_rigidFlowVel (hu_t t) (hω_t t) X
    have hv_X : HasFDerivAt (v t) (crossRightCLM (ω t)) X :=
      hasFDerivAt_rigidFlowVel (u t) (ω t) X
    have hstream := fun ξ ↦ streaming_localMaxwellian
      (hρ_pos t X hX) hR (hT_pos t) (hρ_t t X hX) (hρ_X t X hX) (hT_t t) hv_t hv_X ξ
    have hexists_iff :
        (∀ ξ : Vec3, ∃ (df_dt : ℝ) (df_dX : Vec3 →L[ℝ] ℝ),
          HasDerivAt (fun s ↦ localMaxwellian (ρ s X) R (T s) (v s X) ξ) df_dt t ∧
          HasFDerivAt (fun Y ↦ localMaxwellian (ρ t Y) R (T t) (v t Y) ξ) df_dX X ∧
          df_dt + df_dX ξ = enskogCollision σ m (g t)
            (fun Y w ↦ localMaxwellian (ρ t Y) R (T t) (v t Y) w) X ξ) ↔
        (∀ ξ : Vec3,
          ((dρ_dt t X / ρ t X + ⟪ξ - v t X, du_dt t + crossVec X (dω_dt t)⟫ / (R * T t) +
              (‖ξ - v t X‖ ^ 2 / (2 * R * T t) - 3 / 2) * (dT_dt t / T t)) *
              localMaxwellian (ρ t X) R (T t) (v t X) ξ) +
            (localMaxwellian (ρ t X) R (T t) (v t X) ξ • ((1 / ρ t X) • dρ_dX t X +
              (1 / (R * T t)) • (innerSL ℝ (ξ - v t X)).comp (crossRightCLM (ω t)))) ξ =
          enskogCollision σ m (g t)
            (fun Y w ↦ localMaxwellian (ρ t Y) R (T t) (v t Y) w) X ξ) := by
      constructor
      · intro hex ξ
        obtain ⟨dt_w, dX_w, hdt_w, hdX_w, heq_w⟩ := hex ξ
        rwa [← (hstream ξ).1.unique hdt_w, ← (hstream ξ).2.1.unique hdX_w] at heq_w
      · intro heq ξ
        exact ⟨_, _, (hstream ξ).1, (hstream ξ).2.1, heq ξ⟩
    rw [hexists_iff, localMaxwellian_grad_iff (hρ_pos t X hX) hR (hT_pos t)
      (hρ_t t X hX) (hρ_X t X hX) (hT_t t) hv_t hv_X
      (fun ξ ↦ (hstream ξ).1) (fun ξ ↦ (hstream ξ).2.1)
      (rigidFlowVel_chord (u t) (ω t) X σ) (hv_cont t X)
      (hgρ_int t X hX) (hg_symm t X hX)]
    have hT_ne : T t ≠ 0 := (hT_pos t).ne'
    have hρ_ne : ρ t X ≠ 0 := (hρ_pos t X hX).ne'
    have hRT_ne : R * T t ≠ 0 := (mul_pos hR (hT_pos t)).ne'
    have hsq_iff :
        (∀ w₁ w₂ : Vec3, (dT_dt t / T t) * ⟪w₁, w₂⟫ +
          ⟪w₁, crossRightCLM (ω t) w₂⟫ + ⟪w₂, crossRightCLM (ω t) w₁⟫ = 0) ↔
        dT_dt t = 0 := by
      constructor
      · intro hsq
        have htr := grad_trace_eq_zero hsq
        rw [rigidFlowVel_div_zero, add_zero] at htr
        exact (div_eq_zero_iff.mp (by linarith : dT_dt t / T t = 0)).resolve_right hT_ne
      · intro hdT w₁ w₂
        rw [hdT, zero_div, zero_mul, zero_add]
        exact rigidFlowVel_fderiv_skew (ω t) w₁ w₂
    have hlin_iff :
        ((1 / (R * T t)) • ((du_dt t + crossVec X (dω_dt t)) + crossRightCLM (ω t) (v t X)) +
          (1 / ρ t X) • gradVec (dρ_dX t X) =
          -(σ ^ 2 / m) • ∫ α : Metric.sphere (0 : Vec3) 1,
            (ρ t (X + σ • α.1) * g t X (X + σ • α.1)) • α.1 ∂sphereMeasure) ↔
        (du_dt t + crossVec (u t) (ω t) + crossVec X (dω_dt t) +
          ⟪X, ω t⟫ • ω t - ‖ω t‖ ^ 2 • X + (R * T t / ρ t X) • gradVec (dρ_dX t X) =
          -(R * T t * (σ ^ 2 / m)) • ∫ α : Metric.sphere (0 : Vec3) 1,
            (ρ t (X + σ • α.1) * g t X (X + σ • α.1)) • α.1 ∂sphereMeasure) := by
      have hconv : (du_dt t + crossVec X (dω_dt t)) + crossRightCLM (ω t) (v t X) =
          du_dt t + crossVec (u t) (ω t) + crossVec X (dω_dt t) +
            ⟪X, ω t⟫ • ω t - ‖ω t‖ ^ 2 • X := by
        rw [crossRightCLM_apply, crossVec_rigidFlowVel]; abel
      rw [hconv]
      set I_s : Vec3 := ∫ α : Metric.sphere (0 : Vec3) 1,
        (ρ t (X + σ • α.1) * g t X (X + σ • α.1)) • α.1 ∂sphereMeasure
      constructor
      · intro h
        have hsm := congrArg ((R * T t) • ·) h
        rw [smul_add, smul_smul, smul_smul, neg_smul, smul_neg, smul_smul,
          mul_one_div_cancel hRT_ne, one_smul, mul_one_div] at hsm
        rwa [← neg_smul] at hsm
      · intro h
        have hsm := congrArg ((R * T t)⁻¹ • ·) h
        rw [smul_add, smul_smul, neg_smul, smul_neg, smul_smul] at hsm
        have hc1 : (R * T t)⁻¹ * (R * T t / ρ t X) = 1 / ρ t X := by field_simp [hRT_ne]
        have hc2 : -(((R * T t)⁻¹ * (R * T t * (σ ^ 2 / m))) • I_s) = -(σ ^ 2 / m) • I_s := by
          rw [neg_smul]; congr 2; field_simp [hRT_ne]
        rwa [hc1, hc2, inv_eq_one_div] at hsm
    rw [hsq_iff, hlin_iff]
    constructor
    · rintro ⟨hc, hl, hdT⟩
      refine ⟨hdT, ?_, hl⟩
      rw [hdT, zero_div, mul_zero, sub_zero] at hc
      have hmul := congrArg (ρ t X * ·) hc
      field_simp [hρ_ne] at hmul
      linarith
    · rintro ⟨hdT, hρ_eq, hl⟩
      refine ⟨?_, hl, hdT⟩
      rw [hdT, zero_div, mul_zero, sub_zero, ← add_div, hρ_eq, zero_div]
  rw [satisfiesEnskogEqOn_iff]
  obtain ⟨X₀, hX₀⟩ := hD
  exact ⟨fun hens ↦ ⟨fun t ↦ ((hpointwise t X₀ hX₀).mp (hens t X₀ hX₀)).1,
      fun t X hX ↦ ((hpointwise t X hX).mp (hens t X hX)).2.1,
      fun t X hX ↦ ((hpointwise t X hX).mp (hens t X hX)).2.2⟩,
    fun ⟨hdT, hρ_eq, hmom⟩ t X hX ↦
      (hpointwise t X hX).mpr ⟨hdT t, hρ_eq t X hX, hmom t X hX⟩⟩

/-- Uniform temperature constancy (`\eqref{eq:Tconst}`, line 545): for any rigid-flow local
Maxwellian satisfying the Enskog equation on a nonempty domain $D$, $T(t_1) = T(t_2)$ for all
$t_1, t_2 \in \mathbb{R}$, and the logarithmic density equation `\eqref{eq:lnrho}` holds. -/
theorem temp_const_and_log_rho_of_satisfiesEnskogEqOn {D : Set Vec3} (hD : D.Nonempty)
    {σ m R : ℝ} (hR : 0 < R) {g : ℝ → Vec3 → Vec3 → ℝ}
    {ρ dρ_dt : ℝ → Vec3 → ℝ} {dρ_dX : ℝ → Vec3 → (Vec3 →L[ℝ] ℝ)}
    {T dT_dt : ℝ → ℝ} {u du_dt ω dω_dt : ℝ → Vec3}
    (hρ_pos : ∀ t : ℝ, ∀ X ∈ D, 0 < ρ t X)
    (hT_pos : ∀ t : ℝ, 0 < T t)
    (hρ_t : ∀ t : ℝ, ∀ X ∈ D, HasDerivAt (fun s ↦ ρ s X) (dρ_dt t X) t)
    (hρ_X : ∀ t : ℝ, ∀ X ∈ D, HasFDerivAt (ρ t) (dρ_dX t X) X)
    (hT_t : ∀ t : ℝ, HasDerivAt T (dT_dt t) t)
    (hu_t : ∀ t : ℝ, HasDerivAt u (du_dt t) t)
    (hω_t : ∀ t : ℝ, HasDerivAt ω (dω_dt t) t)
    (hg_symm : ∀ t : ℝ, ∀ X ∈ D, ∀ α : Metric.sphere (0 : Vec3) 1,
      g t (X + σ • α.1) X = g t X (X + σ • α.1))
    (hgρ_int : ∀ t : ℝ, ∀ X ∈ D, Integrable (fun α : Metric.sphere (0 : Vec3) 1 ↦
      g t (X + σ • α.1) X * ρ t (X + σ • α.1)) sphereMeasure)
    (hens : SatisfiesEnskogEqOn D σ m g
      (fun t X ξ ↦ localMaxwellian (ρ t X) R (T t) (rigidFlowVel (u t) (ω t) X) ξ)) :
    (∀ t₁ t₂ : ℝ, T t₁ = T t₂) ∧
      (∀ t : ℝ, ∀ X ∈ D,
        dρ_dt t X / ρ t X + dρ_dX t X (rigidFlowVel (u t) (ω t) X) / ρ t X = 0) := by
  obtain ⟨hdT, hρ_eq, _⟩ := (satisfiesEnskogEqOn_localMaxwellian_rigidFlowVel_iff
    hD hR hρ_pos hT_pos hρ_t hρ_X hT_t hu_t hω_t hg_symm hgρ_int).mp hens
  refine ⟨fun t₁ t₂ ↦ is_const_of_deriv_eq_zero (fun s ↦ (hT_t s).differentiableAt)
      (fun s ↦ by rw [(hT_t s).deriv, hdT s]) t₁ t₂,
    fun t X hX ↦ by rw [← add_div, hρ_eq t X hX, zero_div]⟩

/-! #### Remark 4.1: Global radial-flow Maxwellian at $\sigma = 0$ (Boltzmann contrast) -/

/-- Radial macroscopic flow velocity $\bm{v}(t, \bm{X}) = \frac{t}{1 + t^2} \bm{X}$ for the
$\sigma = 0$ Boltzmann contrast of Remark 4.1 (lines 584–588). -/
def boltzmannRadialVel (t : ℝ) (X : Vec3) : Vec3 :=
  (t / (1 + t ^ 2)) • X

/-- Time-dependent uniform temperature $T(t) = \frac{T_0}{1 + t^2}$ for Remark 4.1. -/
def boltzmannRadialTemp (T₀ t : ℝ) : ℝ :=
  T₀ / (1 + t ^ 2)

/-- Gaussian spatial density profile
$\rho(t, \bm{X}) = \rho_0 (1 + t^2)^{-3/2} \exp\left(-\frac{\|\bm{X}\|^2}{2 R T_0 (1 + t^2)}\right)$
for Remark 4.1. -/
def boltzmannRadialDensity (ρ₀ R T₀ t : ℝ) (X : Vec3) : ℝ :=
  ρ₀ * (1 + t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖X‖ ^ 2 / (2 * R * T₀ * (1 + t ^ 2)))

/-- Remark 4.1 (lines 584–588): at $\sigma = 0$ (where the non-local molecular diameter vanishes, as
in the Boltzmann equation), `SatisfiesEnskogEqOn Set.univ 0 m g` admits a globally smooth, strictly
positive local Maxwellian on $\mathbb{R} \times \mathbb{R}^3 \times \mathbb{R}^3$ whose flow
velocity `boltzmannRadialVel` is genuinely radial (not a rigid-body flow) and whose temperature
`boltzmannRadialTemp` genuinely varies with time $t$. -/
theorem boltzmann_radial_flow_admissible {ρ₀ R T₀ : ℝ} (hρ₀ : 0 < ρ₀) (hR : 0 < R)
    (hT₀ : 0 < T₀) (m : ℝ) (g : ℝ → Vec3 → Vec3 → ℝ) :
    (∀ (t : ℝ) (X ξ : Vec3), 0 < localMaxwellian (boltzmannRadialDensity ρ₀ R T₀ t X) R
      (boltzmannRadialTemp T₀ t) (boltzmannRadialVel t X) ξ) ∧
    SatisfiesEnskogEqOn Set.univ 0 m g
      (fun t X ξ ↦ localMaxwellian (boltzmannRadialDensity ρ₀ R T₀ t X) R
        (boltzmannRadialTemp T₀ t) (boltzmannRadialVel t X) ξ) ∧
    boltzmannRadialTemp T₀ 1 ≠ boltzmannRadialTemp T₀ 0 ∧
    (¬ ∃ u ω : Vec3, ∀ X : Vec3, boltzmannRadialVel 1 X = rigidFlowVel u ω X) := by
  have hD_pos : ∀ t : ℝ, 0 < 1 + t ^ 2 := fun t ↦ by positivity
  have hρ_pos : ∀ (t : ℝ) (X : Vec3), 0 < boltzmannRadialDensity ρ₀ R T₀ t X := by
    intro t X; dsimp [boltzmannRadialDensity]; have := hD_pos t; positivity
  have hT_pos : ∀ t : ℝ, 0 < boltzmannRadialTemp T₀ t := by
    intro t; dsimp [boltzmannRadialTemp]; have := hD_pos t; positivity
  refine ⟨fun t X ξ ↦ localMaxwellian_pos (hρ_pos t X) hR (hT_pos t) _ _, ?_, ?_, ?_⟩
  · rw [satisfiesEnskogEqOn_iff]
    intro t X _
    set Dt : ℝ := 1 + t ^ 2
    have hDt_ne : Dt ≠ 0 := (hD_pos t).ne'
    have hR_ne : R ≠ 0 := hR.ne'
    have hT₀_ne : T₀ ≠ 0 := hT₀.ne'
    have h1t_deriv : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
      convert (hasDerivAt_pow 2 t).const_add 1 using 1; simp
    have hT_t : HasDerivAt (boltzmannRadialTemp T₀) (-2 * t * T₀ / Dt ^ 2) t := by
      convert (h1t_deriv.inv hDt_ne).const_mul T₀ using 1
      · ext s; dsimp [boltzmannRadialTemp]; ring
      · ring
    have ha_t : HasDerivAt (fun s : ℝ ↦ s / (1 + s ^ 2)) ((1 - t ^ 2) / Dt ^ 2) t := by
      convert (hasDerivAt_id' t).div h1t_deriv hDt_ne using 1
      dsimp [Dt]; ring
    have hv_t : HasDerivAt (fun s : ℝ ↦ boltzmannRadialVel s X)
        (((1 - t ^ 2) / Dt ^ 2) • X) t := ha_t.smul_const X
    have hv_X : HasFDerivAt (boltzmannRadialVel t)
        ((t / Dt) • ContinuousLinearMap.id ℝ Vec3) X :=
      (hasFDerivAt_id X).const_smul (t / Dt)
    set ρ_val : ℝ := boltzmannRadialDensity ρ₀ R T₀ t X
    have hρ_ne : ρ_val ≠ 0 := (hρ_pos t X).ne'
    set dρ_dt : ℝ := (-3 * t / Dt + t * ‖X‖ ^ 2 / (R * T₀ * Dt ^ 2)) * ρ_val
    have hρ_t : HasDerivAt (fun s : ℝ ↦ boltzmannRadialDensity ρ₀ R T₀ s X) dρ_dt t := by
      set E : ℝ → ℝ := fun s ↦ -(3 / 2 : ℝ) * Real.log (1 + s ^ 2) -
        (‖X‖ ^ 2 / (2 * R * T₀)) * (1 + s ^ 2)⁻¹
      have hfun : (fun s : ℝ ↦ boltzmannRadialDensity ρ₀ R T₀ s X) =
          fun s ↦ ρ₀ * Real.exp (E s) := by
        ext s; dsimp [boltzmannRadialDensity, E]
        rw [Real.rpow_def_of_pos (hD_pos s), mul_assoc, ← Real.exp_add]
        congr 2; field_simp [(hD_pos s).ne']; ring
      rw [hfun]
      have hlog_s := (h1t_deriv.log hDt_ne).const_mul (-(3 / 2 : ℝ))
      have hinv_s := (h1t_deriv.inv hDt_ne).const_mul (‖X‖ ^ 2 / (2 * R * T₀))
      have hE_d : HasDerivAt (fun s ↦ ρ₀ * Real.exp (E s))
          (ρ₀ * (Real.exp (E t) *
            (-(3 / 2 : ℝ) * ((2 * t) / Dt) -
              (‖X‖ ^ 2 / (2 * R * T₀)) * (-(2 * t) / Dt ^ 2)))) t :=
        ((hlog_s.sub hinv_s).exp).const_mul ρ₀
      convert hE_d using 1
      have hρ_eq_E : ρ_val = ρ₀ * Real.exp (E t) := congrFun hfun t
      dsimp only [dρ_dt]
      rw [hρ_eq_E]
      field_simp [hDt_ne, hR_ne, hT₀_ne]
      ring
    set dρ_dX : Vec3 →L[ℝ] ℝ := (-ρ_val / (R * T₀ * Dt)) • innerSL ℝ X
    have hρ_X : HasFDerivAt (boltzmannRadialDensity ρ₀ R T₀ t) dρ_dX X := by
      set c_t : ℝ := ρ₀ * Dt ^ (-(3 : ℝ) / 2)
      have hnsq : HasFDerivAt (fun Y : Vec3 ↦ ‖Y‖ ^ 2) (2 • innerSL ℝ X) X := by
        convert TauCeti.hasFDerivAt_norm_sq_sub (0 : Vec3) X using 1
        · ext Y; rw [sub_zero]
        · rw [sub_zero]
      have htot := ((hnsq.const_mul (-(2 * R * T₀ * Dt)⁻¹)).exp).const_mul c_t
      convert htot using 1
      · ext Y; dsimp [boltzmannRadialDensity, c_t, Dt]
        congr 2; field_simp [(hD_pos t).ne', hR_ne, hT₀_ne]
      · ext w
        dsimp only [dρ_dX, ρ_val, boltzmannRadialDensity, c_t, Dt]
        simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
        have harg_eq : -(2 * R * T₀ * (1 + t ^ 2))⁻¹ * ‖X‖ ^ 2 =
            -‖X‖ ^ 2 / (2 * R * T₀ * (1 + t ^ 2)) := by ring
        rw [harg_eq]
        field_simp [hR_ne, hT₀_ne, hDt_ne]
    have hstream := fun ξ ↦ streaming_localMaxwellian
      (hρ_pos t X) hR (hT_pos t) hρ_t hρ_X hT_t hv_t hv_X ξ
    have hpde0 : ∀ ξ : Vec3,
        ((dρ_dt / ρ_val + ⟪ξ - boltzmannRadialVel t X, ((1 - t ^ 2) / Dt ^ 2) • X⟫ /
            (R * boltzmannRadialTemp T₀ t) +
            (‖ξ - boltzmannRadialVel t X‖ ^ 2 / (2 * R * boltzmannRadialTemp T₀ t) - 3 / 2) *
              ((-2 * t * T₀ / Dt ^ 2) / boltzmannRadialTemp T₀ t)) *
          localMaxwellian ρ_val R (boltzmannRadialTemp T₀ t) (boltzmannRadialVel t X) ξ) +
        (localMaxwellian ρ_val R (boltzmannRadialTemp T₀ t) (boltzmannRadialVel t X) ξ •
          ((1 / ρ_val) • dρ_dX + (1 / (R * boltzmannRadialTemp T₀ t)) •
            (innerSL ℝ (ξ - boltzmannRadialVel t X)).comp
              ((t / Dt) • ContinuousLinearMap.id ℝ Vec3))) ξ =
        enskogCollision 0 m (fun _ _ ↦ (0 : ℝ))
          (fun Y u ↦ localMaxwellian (boltzmannRadialDensity ρ₀ R T₀ t Y) R
            (boltzmannRadialTemp T₀ t) (boltzmannRadialVel t Y) u) X ξ := by
      refine (localMaxwellian_grad_iff (g := fun _ _ _ ↦ 0)
        (hρ_pos t X) hR (hT_pos t) hρ_t hρ_X hT_t hv_t hv_X
        (fun ξ ↦ (hstream ξ).1) (fun ξ ↦ (hstream ξ).2.1)
        (fun α ↦ by simp) (by simp only [zero_smul, add_zero]; exact continuous_const)
        (by simp) (fun _ ↦ rfl)).mpr ⟨?_, ?_, ?_⟩
      · have hρ_ne' : boltzmannRadialDensity ρ₀ R T₀ t X ≠ 0 := hρ_ne
        dsimp only [dρ_dt, dρ_dX, ρ_val, boltzmannRadialTemp, boltzmannRadialVel, Dt]
        simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_right,
          real_inner_self_eq_norm_sq]
        field_simp [hρ_ne', hR_ne, hT₀_ne, hDt_ne]
        ring
      · have hgrad_dρ : gradVec dρ_dX = (-ρ_val / (R * T₀ * Dt)) • X := by
          apply vec3_ext <;>
            simp [gradVec_coord_zero, gradVec_coord_one, gradVec_coord_two, dρ_dX,
              innerSL_apply_apply, inner_vec3_eq]
        have hrhs0 : -((0 : ℝ) ^ 2 / m) • ∫ α : Metric.sphere (0 : Vec3) 1,
            (boltzmannRadialDensity ρ₀ R T₀ t (X + (0 : ℝ) • α.1) * (0 : ℝ)) • α.1 ∂sphereMeasure =
            (0 : Vec3) := by simp
        have hρ_ne' : boltzmannRadialDensity ρ₀ R T₀ t X ≠ 0 := hρ_ne
        rw [hgrad_dρ, hrhs0]
        ext i
        dsimp only [ρ_val, boltzmannRadialTemp, boltzmannRadialVel, Dt]
        simp only [smul_apply, ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply,
          PiLp.zero_apply, smul_eq_mul]
        field_simp [hρ_ne', hR_ne, hT₀_ne, hDt_ne]
        ring
      · intro w₁ w₂
        dsimp only [boltzmannRadialTemp, Dt]
        simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]
        rw [real_inner_comm w₂ w₁]
        field_simp [hT₀_ne, hDt_ne]
        ring
    intro ξ
    refine ⟨_, _, (hstream ξ).1, (hstream ξ).2.1, ?_⟩
    have hcol_eq : enskogCollision 0 m (g t)
        (fun Y u ↦ localMaxwellian (boltzmannRadialDensity ρ₀ R T₀ t Y) R
          (boltzmannRadialTemp T₀ t) (boltzmannRadialVel t Y) u) X ξ =
        enskogCollision 0 m (fun _ _ ↦ (0 : ℝ))
          (fun Y u ↦ localMaxwellian (boltzmannRadialDensity ρ₀ R T₀ t Y) R
            (boltzmannRadialTemp T₀ t) (boltzmannRadialVel t Y) u) X ξ := by
      simp [enskogCollision_def, enskogGain_def, enskogLoss_def]
    rw [hcol_eq]
    exact hpde0 ξ
  · dsimp [boltzmannRadialTemp]; norm_num; linarith
  · rintro ⟨u, ω, hrig⟩
    have h0 : (0 : Vec3) = u := by
      simpa [boltzmannRadialVel, rigidFlowVel_def] using hrig 0
    have h1 := hrig eX
    rw [← h0, rigidFlowVel_def, zero_add] at h1
    have hinn := congrArg (fun v : Vec3 ↦ ⟪eX, v⟫) h1
    simp only [boltzmannRadialVel, inner_smul_right, real_inner_self_eq_norm_sq, norm_eX,
      inner_self_crossVec] at hinn
    norm_num at hinn

/-! #### Appendix A: Chord condition plus `\eqref{eq:square2}` forces rigid flow & constant $T$ -/

/-- Appendix A (`\label{sec:app}`, lines 1047–1066): if a $C^2$ velocity field $\bm{v}$ on a
preconnected open domain $U \subseteq \mathbb{R}^3$ satisfies Grad's conformal-Killing condition
`\eqref{eq:square2}` with $T > 0$ together with the chord condition `\eqref{eq:app}` along at least
one interior chord $[\bm{X}_0, \bm{X}_0 + \sigma \bm{\alpha}_0]$ ($\sigma > 0$,
$\bm{X}_0, \bm{X}_0 + \sigma\bm{\alpha}_0 \in U$), then $dT/dt = 0$ and $\bm{v}$ is a rigid-body
flow `rigidFlowVel u ω` on $U$. -/
theorem eq_rigidFlowVel_and_deriv_T_zero_of_grad_and_chord {U : Set Vec3}
    (hUo : IsOpen U) (hUconn : IsPreconnected U)
    {v : Vec3 → Vec3} (hv : ContDiffOn ℝ 2 v U)
    {T dT_dt σ : ℝ} (hT : 0 < T) (hσ : 0 < σ)
    (hgrad : ∀ X ∈ U, ∀ w₁ w₂ : Vec3,
      (dT_dt / T) * ⟪w₁, w₂⟫ + ⟪w₁, fderiv ℝ v X w₂⟫ + ⟪w₂, fderiv ℝ v X w₁⟫ = 0)
    {X₀ : Vec3} (hX₀ : X₀ ∈ U) {α₀ : Metric.sphere (0 : Vec3) 1}
    (hX₀α : X₀ + σ • α₀.1 ∈ U)
    (hchord : ⟪v (X₀ + σ • α₀.1) - v X₀, α₀.1⟫ = 0) :
    dT_dt = 0 ∧ ∃ u ω : Vec3, ∀ X ∈ U, v X = rigidFlowVel u ω X := by
  obtain ⟨u₀, ω, hv_eq⟩ :=
    eq_const_add_linear_crossVec_of_conformalKillingOn hUo hUconn hX₀ hv hgrad
  have hdiff : v (X₀ + σ • α₀.1) - v X₀ =
      (-(σ * (dT_dt / T / 2))) • α₀.1 + σ • crossVec α₀.1 ω := by
    rw [hv_eq (X₀ + σ • α₀.1) hX₀α, hv_eq X₀ hX₀, smul_add, smul_smul,
      crossVec_add_left, crossVec_smul_left]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hα2 : ⟪α₀.1, α₀.1⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp α₀.2, one_pow]
  have hchord' := hchord
  rw [hdiff, inner_add_left, inner_smul_left, inner_smul_left, hα2,
    real_inner_comm α₀.1 (crossVec α₀.1 ω), inner_self_crossVec] at hchord'
  simp only [conj_trivial, mul_one, mul_zero, add_zero] at hchord'
  have hprod0 : σ * (dT_dt / T / 2) = 0 := neg_eq_zero.mp hchord'
  have hc2 : dT_dt / T / 2 = 0 := (mul_eq_zero.mp hprod0).resolve_left hσ.ne'
  have hdT : dT_dt = 0 := (div_eq_zero_iff.mp (by linarith : dT_dt / T = 0)).resolve_right hT.ne'
  refine ⟨hdT, u₀, ω, fun X hX ↦ ?_⟩
  rw [hv_eq X hX, hdT, zero_div, zero_div, zero_smul, sub_zero, rigidFlowVel_def]

end Papers.arxiv_2312_03183
