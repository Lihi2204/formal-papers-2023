module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Johannes G. Borgqvist, Fredrik Ohlsson, Ruth E. Baker, "Energy translation symmetries and
dynamics of separable autonomous two-dimensional ODEs", arXiv:2302.10053 (v2),
https://arxiv.org/abs/2302.10053. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Autonomous Two-State ODEs and Phase-Plane Representation

This module formalizes the autonomous two-state ODE system, its phase-plane reduction from
Section 2 of Borgqvist, Ohlsson, and Baker (`arXiv:2302.10053v2`), its equivalence with Mathlib's
`IsIntegralCurve` / `IsIntegralCurveOn` / `IsIntegralCurveAt` carriers, and a joint Fréchet
differentiability lemma for parametric interval integrals used in time-domain lifts.

## Main declarations

* `Papers.«arxiv-2302.10053».planarVectorField`,
  `Papers.«arxiv-2302.10053».IsAutTwoStateSolAt`,
  `Papers.«arxiv-2302.10053».IsAutTwoStateSolOn`: autonomous two-state ODEs and equivalences with
  Mathlib's `IsIntegralCurve`, `IsIntegralCurveOn`, and `IsIntegralCurveAt`.
* `Papers.«arxiv-2302.10053».phasePlaneSlope`, `Papers.«arxiv-2302.10053».IsPhasePlaneSolAt`,
  `Papers.«arxiv-2302.10053».IsPhasePlaneSolOn`: phase-plane slope $\Omega = \omega_v / \omega_u$
  and phase-plane ODE solutions.
* `Papers.«arxiv-2302.10053».hasDerivAt_comp_of_isAutTwoStateSolAt_iff`,
  `Papers.«arxiv-2302.10053».hasDerivAt_phasePlaneSol_of_isAutTwoStateSolAt`: chain-rule and
  implicit graph slope correspondences between time-domain trajectories and phase-plane curves.
* `Papers.«arxiv-2302.10053».hasFDerivAt_intervalIntegral_snd`: joint Fréchet differentiability
  of parametric interval integrals $(u, c) \mapsto \int_{u_0}^u g(z, c)\,\mathrm{d}z$.

## Source correspondence

* `eq:sys_auto` -> `planarVectorField`, `IsAutTwoStateSolAt`, `IsAutTwoStateSolOn`
* `eq:sys_phase_plane` -> `phasePlaneSlope`, `IsPhasePlaneSolAt`, `IsPhasePlaneSolOn`,
  `hasDerivAt_comp_of_isAutTwoStateSolAt_iff`, `hasDerivAt_phasePlaneSol_of_isAutTwoStateSolAt`

## Formalization notes

None for the autonomous planar ODE setup in this module.
-/

public section

namespace Papers.arxiv_2302_10053

open Asymptotics Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Autonomous Two-State ODEs and `IsIntegralCurve` Bridges -/

/-- The autonomous planar vector field $t, (u, v) \mapsto (\omega_u(u, v), \omega_v(u, v))$ on
$\mathbb{R} \times \mathbb{R}$ for use with Mathlib's `IsIntegralCurve` predicates. -/
def planarVectorField (ω_u ω_v : ℝ → ℝ → ℝ) : ℝ → ℝ × ℝ → ℝ × ℝ :=
  fun _ p ↦ (ω_u p.1 p.2, ω_v p.1 p.2)

theorem planarVectorField_def (ω_u ω_v : ℝ → ℝ → ℝ) :
    planarVectorField ω_u ω_v = fun _ p ↦ (ω_u p.1 p.2, ω_v p.1 p.2) := by rfl

@[simp, grind =]
theorem planarVectorField_apply (ω_u ω_v : ℝ → ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    planarVectorField ω_u ω_v t p = (ω_u p.1 p.2, ω_v p.1 p.2) := by rfl

/-- Pointwise solution condition for the autonomous two-state ODE system
$\dot{u}(t) = \omega_u(u(t), v(t))$, $\dot{v}(t) = \omega_v(u(t), v(t))$ at time $t$. -/
def IsAutTwoStateSolAt (ω_u ω_v : ℝ → ℝ → ℝ) (u v : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt u (ω_u (u t) (v t)) t ∧ HasDerivAt v (ω_v (u t) (v t)) t

theorem isAutTwoStateSolAt_def (ω_u ω_v : ℝ → ℝ → ℝ) (u v : ℝ → ℝ) (t : ℝ) :
    IsAutTwoStateSolAt ω_u ω_v u v t =
      (HasDerivAt u (ω_u (u t) (v t)) t ∧ HasDerivAt v (ω_v (u t) (v t)) t) := by rfl

@[simp, grind =]
theorem isAutTwoStateSolAt_iff (ω_u ω_v : ℝ → ℝ → ℝ) (u v : ℝ → ℝ) (t : ℝ) :
    IsAutTwoStateSolAt ω_u ω_v u v t ↔
      HasDerivAt u (ω_u (u t) (v t)) t ∧ HasDerivAt v (ω_v (u t) (v t)) t := Iff.rfl

/-- Equivalence between `IsAutTwoStateSolAt` and Mathlib's vector-valued `HasDerivAt` for the
planar curve $t \mapsto (u(t), v(t))$ and vector field `planarVectorField`. -/
theorem isAutTwoStateSolAt_iff_hasDerivAt_prod (ω_u ω_v : ℝ → ℝ → ℝ) (u v : ℝ → ℝ) (t : ℝ) :
    IsAutTwoStateSolAt ω_u ω_v u v t ↔
      HasDerivAt (fun τ ↦ (u τ, v τ))
        (planarVectorField ω_u ω_v t (u t, v t)) t := by
  constructor
  · rintro ⟨hu, hv⟩
    exact hu.prodMk hv
  · intro huv
    exact ⟨by simpa [Function.comp_def] using
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t huv,
      by simpa [Function.comp_def] using
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t huv⟩

/-- Solution condition for the autonomous two-state ODE system on a time domain
$S \subseteq \mathbb{R}$. -/
def IsAutTwoStateSolOn (ω_u ω_v : ℝ → ℝ → ℝ) (u v : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, IsAutTwoStateSolAt ω_u ω_v u v t

theorem isAutTwoStateSolOn_def (ω_u ω_v : ℝ → ℝ → ℝ) (u v : ℝ → ℝ) (S : Set ℝ) :
    IsAutTwoStateSolOn ω_u ω_v u v S = ∀ t ∈ S, IsAutTwoStateSolAt ω_u ω_v u v t := by rfl

@[simp, grind =]
theorem isAutTwoStateSolOn_iff (ω_u ω_v : ℝ → ℝ → ℝ) (u v : ℝ → ℝ) (S : Set ℝ) :
    IsAutTwoStateSolOn ω_u ω_v u v S ↔ ∀ t ∈ S, IsAutTwoStateSolAt ω_u ω_v u v t := Iff.rfl

/-- Global autonomous solutions match Mathlib's `IsIntegralCurve` for `planarVectorField`. -/
theorem isAutTwoStateSolOn_univ_iff_isIntegralCurve (ω_u ω_v : ℝ → ℝ → ℝ) (u v : ℝ → ℝ) :
    IsAutTwoStateSolOn ω_u ω_v u v Set.univ ↔
      IsIntegralCurve (fun τ ↦ (u τ, v τ)) (planarVectorField ω_u ω_v) := by
  simp only [IsAutTwoStateSolOn, Set.mem_univ, forall_true_left,
    isAutTwoStateSolAt_iff_hasDerivAt_prod, IsIntegralCurve]

/-- On an open time set $S$, `IsAutTwoStateSolOn` is equivalent to Mathlib's
`IsIntegralCurveOn` for `planarVectorField`. -/
theorem isAutTwoStateSolOn_iff_isIntegralCurveOn_of_isOpen {ω_u ω_v : ℝ → ℝ → ℝ}
    {u v : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) :
    IsAutTwoStateSolOn ω_u ω_v u v S ↔
      IsIntegralCurveOn (fun τ ↦ (u τ, v τ)) (planarVectorField ω_u ω_v) S := by
  constructor
  · intro h t ht
    exact ((isAutTwoStateSolAt_iff_hasDerivAt_prod ω_u ω_v u v t).mp
      (h t ht)).hasDerivWithinAt
  · intro h t ht
    exact (isAutTwoStateSolAt_iff_hasDerivAt_prod ω_u ω_v u v t).mpr
      ((h t ht).hasDerivAt (hS.mem_nhds ht))

/-- Local autonomous solutions near $t_0$ match Mathlib's `IsIntegralCurveAt` for
`planarVectorField`. -/
theorem eventually_isAutTwoStateSolAt_iff_isIntegralCurveAt (ω_u ω_v : ℝ → ℝ → ℝ)
    (u v : ℝ → ℝ) (t₀ : ℝ) :
    (∀ᶠ t in 𝓝 t₀, IsAutTwoStateSolAt ω_u ω_v u v t) ↔
      IsIntegralCurveAt (fun τ ↦ (u τ, v τ)) (planarVectorField ω_u ω_v) t₀ := by
  simp only [isAutTwoStateSolAt_iff_hasDerivAt_prod, IsIntegralCurveAt]

/-! ### 2. Phase-Plane ODE Reduction -/

/-- The phase-plane slope $\Omega(u, v) = \omega_v(u, v) / \omega_u(u, v)$. -/
noncomputable def phasePlaneSlope (ω_u ω_v : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  ω_v u v / ω_u u v

theorem phasePlaneSlope_def (ω_u ω_v : ℝ → ℝ → ℝ) (u v : ℝ) :
    phasePlaneSlope ω_u ω_v u v = ω_v u v / ω_u u v := by rfl

@[simp, grind =]
theorem phasePlaneSlope_apply (ω_u ω_v : ℝ → ℝ → ℝ) (u v : ℝ) :
    phasePlaneSlope ω_u ω_v u v = ω_v u v / ω_u u v := by rfl

/-- Pointwise solution condition for the phase-plane ODE $V'(u) = \Omega(u, V(u))$ with the
non-vanishing denominator condition $\omega_u(u, V(u)) \neq 0$. -/
def IsPhasePlaneSolAt (ω_u ω_v : ℝ → ℝ → ℝ) (V : ℝ → ℝ) (u : ℝ) : Prop :=
  ω_u u (V u) ≠ 0 ∧ HasDerivAt V (phasePlaneSlope ω_u ω_v u (V u)) u

theorem isPhasePlaneSolAt_def (ω_u ω_v : ℝ → ℝ → ℝ) (V : ℝ → ℝ) (u : ℝ) :
    IsPhasePlaneSolAt ω_u ω_v V u =
      (ω_u u (V u) ≠ 0 ∧ HasDerivAt V (phasePlaneSlope ω_u ω_v u (V u)) u) := by rfl

@[simp, grind =]
theorem isPhasePlaneSolAt_iff (ω_u ω_v : ℝ → ℝ → ℝ) (V : ℝ → ℝ) (u : ℝ) :
    IsPhasePlaneSolAt ω_u ω_v V u ↔
      ω_u u (V u) ≠ 0 ∧ HasDerivAt V (phasePlaneSlope ω_u ω_v u (V u)) u := Iff.rfl

/-- Solution condition for the phase-plane ODE $V'(u) = \Omega(u, V(u))$ on a domain
$U \subseteq \mathbb{R}$. -/
def IsPhasePlaneSolOn (ω_u ω_v : ℝ → ℝ → ℝ) (V : ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∀ u ∈ U, IsPhasePlaneSolAt ω_u ω_v V u

theorem isPhasePlaneSolOn_def (ω_u ω_v : ℝ → ℝ → ℝ) (V : ℝ → ℝ) (U : Set ℝ) :
    IsPhasePlaneSolOn ω_u ω_v V U = ∀ u ∈ U, IsPhasePlaneSolAt ω_u ω_v V u := by rfl

@[simp, grind =]
theorem isPhasePlaneSolOn_iff (ω_u ω_v : ℝ → ℝ → ℝ) (V : ℝ → ℝ) (U : Set ℝ) :
    IsPhasePlaneSolOn ω_u ω_v V U ↔ ∀ u ∈ U, IsPhasePlaneSolAt ω_u ω_v V u := Iff.rfl

/-- Chain-rule correspondence between the time-domain equation $\dot{v}(t) = \omega_v(u(t), v(t))$
and the phase-plane ODE $V'(u(t)) = \Omega(u(t), V(u(t)))$ along a composite trajectory
$v = V \circ u$ when $\dot{u}(t) = \omega_u(u(t), v(t)) \neq 0$. -/
theorem hasDerivAt_comp_of_isAutTwoStateSolAt_iff {ω_u ω_v : ℝ → ℝ → ℝ} {u v V : ℝ → ℝ}
    {t v' : ℝ} (hu : HasDerivAt u (ω_u (u t) (v t)) t) (hωu : ω_u (u t) (V (u t)) ≠ 0)
    (hvV : v = V ∘ u) (hV : HasDerivAt V v' (u t)) :
    HasDerivAt v (ω_v (u t) (v t)) t ↔ v' = phasePlaneSlope ω_u ω_v (u t) (V (u t)) := by
  subst hvV
  have hcomp : HasDerivAt (V ∘ u) (v' * ω_u (u t) (V (u t))) t := hV.comp t hu
  constructor
  · intro hv
    have heq : v' * ω_u (u t) (V (u t)) = ω_v (u t) (V (u t)) := hcomp.unique hv
    rw [phasePlaneSlope_apply, eq_div_iff hωu]
    exact heq
  · intro hv'
    have heq : v' * ω_u (u t) (V (u t)) = ω_v (u t) (V (u t)) := by
      rw [hv', phasePlaneSlope_apply, div_mul_cancel₀ _ hωu]
    rwa [heq] at hcomp

/-- Implicit graph slope theorem: if $(u, v)$ solves the autonomous system with strict derivative
`HasStrictDerivAt u (ω_u (u t) (v t)) t`, $\omega_u(u(t), v(t)) \neq 0$, and $V(u(s)) = v(s)$
near $t$, then $V$ solves the phase-plane ODE `IsPhasePlaneSolAt` at $u(t)$. -/
theorem hasDerivAt_phasePlaneSol_of_isAutTwoStateSolAt {ω_u ω_v : ℝ → ℝ → ℝ} {u v V : ℝ → ℝ}
    {t : ℝ} (hu : HasStrictDerivAt u (ω_u (u t) (v t)) t)
    (hv : HasDerivAt v (ω_v (u t) (v t)) t) (hωu : ω_u (u t) (v t) ≠ 0)
    (hgraph : ∀ᶠ s in 𝓝 t, V (u s) = v s) :
    IsPhasePlaneSolAt ω_u ω_v V (u t) := by
  let uInv := hu.localInverse u (ω_u (u t) (v t)) t hωu
  have huInv_deriv : HasDerivAt uInv (ω_u (u t) (v t))⁻¹ (u t) :=
    (hu.to_localInverse hωu).hasDerivAt
  have huInv_at : uInv (u t) = t := (hu.hasStrictFDerivAt_equiv hωu).localInverse_apply_image
  have huInv_tend : Tendsto uInv (𝓝 (u t)) (𝓝 t) :=
    (hu.hasStrictFDerivAt_equiv hωu).localInverse_tendsto
  have hvt : V (u t) = v t := hgraph.self_of_nhds
  have hv' : HasDerivAt v (ω_v (u t) (v t)) (uInv (u t)) := by rwa [huInv_at]
  have hcomp : HasDerivAt (fun x ↦ v (uInv x)) (ω_v (u t) (v t) / ω_u (u t) (v t)) (u t) := by
    rw [div_eq_mul_inv]
    exact hv'.comp (u t) huInv_deriv
  have hev : V =ᶠ[𝓝 (u t)] fun x ↦ v (uInv x) := by
    filter_upwards [hu.eventually_right_inverse hωu, huInv_tend.eventually hgraph] with x hru hgu
    simpa [uInv, hru] using hgu
  refine ⟨by rwa [hvt], ?_⟩
  rw [phasePlaneSlope_apply, hvt]
  exact hcomp.congr_of_eventuallyEq hev

/-! ### 3. Joint Differentiability of Parametric Interval Integrals -/

/-- Joint Fréchet differentiability of a parametric interval integral
$\Phi(u, c) = \int_{u_0}^u g(z, c)\,\mathrm{d}z$ at $(u_1, c_1)$ whenever $g$ is continuous on a
product neighborhood containing $[[u_0, u_1]] \times \{c_1\}$ and
$c \mapsto \int_{u_0}^{u_1} g(z, c)\,\mathrm{d}z$ has derivative $D_2$ at $c_1$. -/
theorem hasFDerivAt_intervalIntegral_snd {g : ℝ → ℝ → ℝ} {u₀ u₁ c₁ D₂ : ℝ}
    {Uz Uc : Set ℝ} (hUz : IsOpen Uz) (hUc : IsOpen Uc)
    (hsub : uIcc u₀ u₁ ⊆ Uz) (hc₁ : c₁ ∈ Uc)
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Uz ×ˢ Uc))
    (hd₂ : HasDerivAt (fun c ↦ ∫ z in u₀..u₁, g z c) D₂ c₁) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ ∫ z in u₀..p.1, g z p.2)
      (g u₁ c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + D₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (u₁, c₁) := by
  have hu₁ : u₁ ∈ Uz := hsub right_mem_uIcc
  have hmem : Uz ×ˢ Uc ∈ 𝓝 (u₁, c₁) := (hUz.prod hUc).mem_nhds ⟨hu₁, hc₁⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp hmem
  have hg_cont : ContinuousAt (fun p : ℝ × ℝ ↦ g p.1 p.2) (u₁, c₁) := hg.continuousAt hmem
  have hF₁ : HasFDerivAt (fun p : ℝ × ℝ ↦ ∫ z in u₀..u₁, g z p.2)
      (D₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (u₁, c₁) := by
    simpa [Function.comp_def, smul_eq_mul] using
      hd₂.comp_hasFDerivAt (u₁, c₁) (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hF₂ : HasFDerivAt (fun p : ℝ × ℝ ↦ ∫ z in u₁..p.1, g z p.2)
      (g u₁ c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ) (u₁, c₁) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁_bound⟩ := Metric.continuousAt_iff.mp hg_cont ε hε
    refine Metric.eventually_nhds_iff.mpr ⟨min δ₀ δ₁, lt_min hδ₀_pos hδ₁_pos, fun h hh ↦ ?_⟩
    have hnorm_lt : ‖h‖ < min δ₀ δ₁ := by simpa [dist_zero_right] using hh
    have hball : ∀ z ∈ uIcc u₁ (u₁ + h.1), (z, c₁ + h.2) ∈ Uz ×ˢ Uc := by
      intro z hz
      apply hδ₀_sub
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · have hz_dist : dist z u₁ ≤ dist (u₁ + h.1) u₁ := by
          rcases le_total u₁ (u₁ + h.1) with hle | hle
          · rw [uIcc_of_le hle] at hz
            rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1),
              abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [hz.2]
          · rw [uIcc_of_ge hle] at hz
            rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_sub_comm (u₁ + h.1),
              abs_of_nonneg (sub_nonneg.mpr hz.2), abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [hz.1]
        have h1 : dist (u₁ + h.1) u₁ ≤ ‖h‖ := by
          simpa [Real.dist_eq, add_sub_cancel_left] using norm_fst_le h
        exact hz_dist.trans_lt (h1.trans_lt (hnorm_lt.trans_le (min_le_left _ _)))
      · have h2 : dist (c₁ + h.2) c₁ ≤ ‖h‖ := by
          simpa [Real.dist_eq, add_sub_cancel_left] using norm_snd_le h
        exact h2.trans_lt (hnorm_lt.trans_le (min_le_left _ _))
    have hint_g : IntervalIntegrable (fun z ↦ g z (c₁ + h.2)) volume u₁ (u₁ + h.1) := by
      refine ContinuousOn.intervalIntegrable ?_
      exact hg.comp (continuous_id.prodMk continuous_const).continuousOn hball
    have hint_c : IntervalIntegrable (fun _ : ℝ ↦ g u₁ c₁) volume u₁ (u₁ + h.1) :=
      intervalIntegrable_const
    have hsub_int : (∫ z in u₁..u₁ + h.1, g z (c₁ + h.2)) -
        (g u₁ c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ) h =
        ∫ z in u₁..u₁ + h.1, (g z (c₁ + h.2) - g u₁ c₁) := by
      have hc_eq : (g u₁ c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ) h =
          ∫ _ in u₁..u₁ + h.1, g u₁ c₁ := by
        rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
        simp [mul_comm]
      rw [hc_eq, ← intervalIntegral.integral_sub hint_g hint_c]
    have hbound_int : ∀ z ∈ uIoc u₁ (u₁ + h.1), ‖g z (c₁ + h.2) - g u₁ c₁‖ ≤ ε := by
      intro z hz
      have hzIcc : z ∈ uIcc u₁ (u₁ + h.1) := Ioc_subset_Icc_self hz
      have hdist : dist (z, c₁ + h.2) (u₁, c₁) < δ₁ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, ?_⟩
        · have hz_dist : dist z u₁ ≤ dist (u₁ + h.1) u₁ := by
            rcases le_total u₁ (u₁ + h.1) with hle | hle
            · rw [uIcc_of_le hle] at hzIcc
              rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hzIcc.1),
                abs_of_nonneg (sub_nonneg.mpr hle)]
              linarith [hzIcc.2]
            · rw [uIcc_of_ge hle] at hzIcc
              rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_sub_comm (u₁ + h.1),
                abs_of_nonneg (sub_nonneg.mpr hzIcc.2), abs_of_nonneg (sub_nonneg.mpr hle)]
              linarith [hzIcc.1]
          have h1 : dist (u₁ + h.1) u₁ ≤ ‖h‖ := by
            simpa [Real.dist_eq, add_sub_cancel_left] using norm_fst_le h
          exact hz_dist.trans_lt (h1.trans_lt (hnorm_lt.trans_le (min_le_right _ _)))
        · have h2 : dist (c₁ + h.2) c₁ ≤ ‖h‖ := by
            simpa [Real.dist_eq, add_sub_cancel_left] using norm_snd_le h
          exact h2.trans_lt (hnorm_lt.trans_le (min_le_right _ _))
      exact (hδ₁_bound hdist).le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound_int
    have hnorm_h1 : |u₁ + h.1 - u₁| ≤ ‖h‖ := by
      simpa [add_sub_cancel_left] using norm_fst_le h
    have hsimp : (∫ z in u₁..u₁ + h.1, g z (c₁ + h.2)) - (∫ z in u₁..u₁, g z c₁) -
        (g u₁ c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ) h =
        (∫ z in u₁..u₁ + h.1, g z (c₁ + h.2)) -
          (g u₁ c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ) h := by
      simp
    dsimp only [Prod.fst_add, Prod.snd_add]
    rw [hsimp, hsub_int]
    exact hle.trans (mul_le_mul_of_nonneg_left hnorm_h1 hε.le)
  have hSplit : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₁, c₁),
      (∫ z in u₀..p.1, g z p.2) =
        (∫ z in u₀..u₁, g z p.2) + ∫ z in u₁..p.1, g z p.2 := by
    filter_upwards [Metric.ball_mem_nhds (u₁, c₁) hδ₀_pos] with p hp
    have hp_mem : p ∈ Uz ×ˢ Uc := hδ₀_sub hp
    have hp_dist : dist p.1 u₁ < δ₀ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
      exact hp.1
    have hu_int : IntervalIntegrable (fun z ↦ g z p.2) volume u₀ u₁ := by
      refine ContinuousOn.intervalIntegrable ?_
      exact hg.comp (continuous_id.prodMk continuous_const).continuousOn
        fun z hz ↦ ⟨hsub hz, hp_mem.2⟩
    have hp_int : IntervalIntegrable (fun z ↦ g z p.2) volume u₁ p.1 := by
      refine ContinuousOn.intervalIntegrable ?_
      refine hg.comp (continuous_id.prodMk continuous_const).continuousOn fun z hz ↦ ⟨?_, hp_mem.2⟩
      apply (hδ₀_sub ?_).1
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rcases le_total u₁ p.1 with hle | hle
        · rw [uIcc_of_le hle] at hz
          dsimp
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] at hp_dist
          linarith [hz.2]
        · rw [uIcc_of_ge hle] at hz
          dsimp
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hz.2)]
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hp_dist
          linarith [hz.1]
      · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
        exact hp.2
    exact (intervalIntegral.integral_add_adjacent_intervals hu_int hp_int).symm
  have hsum := hF₁.add hF₂
  rw [add_comm (g u₁ c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ)]
  exact hsum.congr_of_eventuallyEq hSplit

end Papers.arxiv_2302_10053
