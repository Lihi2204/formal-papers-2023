module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto de A. Capistrano-Filho, Boumediène
   Chentouf, Victor H. Gonzalez Martinez, Juan Ricardo Muñoz, "On the boundary stabilization of
   the KdV-KdV system with time-dependent delay", arXiv:2305.15532 (arXiv:2305.15532v1),
   https://arxiv.org/abs/2305.15532, DOI: https://doi.org/10.1016/j.nonrwa2024.104122. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2305.15532/README.md.
-/

public import Papers.arxiv_2305_15532.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Resolvent Surjectivity and Maximality for the Linearized KdV--KdV Delay Operator

This module proves Claim 1 (`\label{CL1}`) of Capistrano-Filho, Chentouf, Gonzalez Martinez, and
Muñoz (`arXiv:2305.15532v1`) under standard Lean axioms: for every $\lambda > 0$, $0 < \tau_t$, and
$\dot\tau_t \le d$ under `IsFeedbackGain α β d`, $\lambda I - A(t) : D(A(t)) \to H$ is surjective.
We establish spatial cubic integration by parts, dissipativity and injectivity of
$\lambda I - \hat{A}$, surjectivity of $\lambda I - \hat{A}$ via 6D matrix-exponential variation of
parameters, and explicit $H^1(0, 1)$ transport resolvent formulas with quadratic homogenization.

## Main declarations

* `inner_kdvSpatialPair_of_h01`: coupled cubic integration-by-parts identity on
  $H^3(0, L) \cap H^1_0(0, L)$.
* `inner_kdvDampedOp_eq`, `inner_kdvDampedOp_nonpos`, `injective_sub_kdvDampedOp`: boundary
  dissipation identity and resolvent injectivity for `kdvDampedOp`.
* `surjective_sub_kdvDampedOp`: surjectivity of $\lambda I - \hat{A}$ for $0 < L$, $0 < \lambda$,
  and $0 \le \hat{\alpha}$.
* `delayResolventGain`, `delayResolventForcing`, `delayResolventGain_pos`,
  `delayResolventGain_lt_one`, `effectiveDamping_pos`, `exists_delayH1_resolvent`: explicit
  transport resolvent gain $g_0 \in (0, 1)$, forcing functional $g_h$, and $H^1(0, 1)$ solution.
* `surjective_sub_kdvDelayOp`: surjectivity of $\lambda I - A(t)$ for every $\lambda > 0$.

## Source correspondence

* `KdV-KdV-Boundary-time-dep-delay.tex` (`arXiv:2305.15532v1`):
  * Claim 1 (`\label{CL1}`, `\label{eq:WP_ewz}`): `surjective_sub_kdvDelayOp`.
  * Transport resolvent $z(\rho)$, $g_0(t)$, $g_h(t)$ (Section 2.1): `delayResolventGain`,
    `delayResolventForcing`, `delayResolventGain_pos`, `delayResolventGain_lt_one`,
    `exists_delayH1_resolvent`.
  * Homogenized spatial system (`\label{eq:WP_ew1}`--`\label{eq:WP_ew2}`) and $\hat{A}$:
    `effectiveDamping_pos`, `inner_kdvDampedOp_eq`, `surjective_sub_kdvDampedOp`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory NormedSpace Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2305_15532

/-! ### Section 1: Spatial Integration by Parts and Dissipativity of `kdvDampedOp` -/

private lemma inner_w1p_gradient_symm {L : ℝ} (hL : 0 < L) (u v : SpatialH1 L) :
    ⟪TauCeti.W1p.gradient v, TauCeti.W1p.value u⟫_ℝ +
      ⟪TauCeti.W1p.gradient u, TauCeti.W1p.value v⟫_ℝ =
      (TauCeti.W1p.intervalTraceL hL u).2 * (TauCeti.W1p.intervalTraceL hL v).2 -
        (TauCeti.W1p.intervalTraceL hL u).1 * (TauCeti.W1p.intervalTraceL hL v).1 := by
  have hterm : ∀ a b : SpatialH1 L,
      ⟪TauCeti.W1p.gradient b, TauCeti.W1p.value a⟫_ℝ =
        ∫ x in (0 : ℝ)..L,
          TauCeti.W1p.intervalRepresentativeL hL a (projIcc 0 L hL.le x) *
            TauCeti.W1p.gradient b x := fun a b ↦ by
    rw [L2.inner_def, intervalIntegral.integral_of_le hL.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL a] with x hx
    simp [RCLike.inner_apply, hx, mul_comm]
  rw [hterm u v, hterm v u, TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hL u v]
  have hcomm :
      (∫ x in (0 : ℝ)..L,
          TauCeti.W1p.gradient u x *
            TauCeti.W1p.intervalRepresentativeL hL v (projIcc 0 L hL.le x)) =
        ∫ x in (0 : ℝ)..L,
          TauCeti.W1p.intervalRepresentativeL hL v (projIcc 0 L hL.le x) *
            TauCeti.W1p.gradient u x :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [hcomm]
  ring

private lemma inner_w1p_gradient_eq_sub {L : ℝ} (hL : 0 < L) (u v : SpatialH1 L) :
    ⟪TauCeti.W1p.gradient v, TauCeti.W1p.value u⟫_ℝ =
      (TauCeti.W1p.intervalTraceL hL u).2 * (TauCeti.W1p.intervalTraceL hL v).2 -
        (TauCeti.W1p.intervalTraceL hL u).1 * (TauCeti.W1p.intervalTraceL hL v).1 -
        ⟪TauCeti.W1p.value v, TauCeti.W1p.gradient u⟫_ℝ := by
  have h := inner_w1p_gradient_symm hL u v
  rw [real_inner_comm (TauCeti.W1p.gradient u) (TauCeti.W1p.value v)]
  linarith

/-- Coupled cubic integration-by-parts identity on `H³(0, L) ∩ H₀¹(0, L)`:
for `η, ω ∈ H³(0, L)` with `η(0) = η(L) = ω(0) = ω(L) = 0`,
`⟪-ω_x - ω_{xxx}, η⟫ + ⟪-η_x - η_{xxx}, ω⟫ = η_x(L) ω_x(L) - η_x(0) ω_x(0)`. -/
theorem inner_kdvSpatialPair_of_h01 {L : ℝ} (hL : 0 < L) (η ω : SpatialH3 L)
    (hη0 : h3ToH1L η ∈ SpatialH01Submodule L) (hω0 : h3ToH1L ω ∈ SpatialH01Submodule L) :
    ⟪-h3Deriv1L2L ω - h3Deriv3L2L ω, h3ValueL η⟫_ℝ +
      ⟪-h3Deriv1L2L η - h3Deriv3L2L η, h3ValueL ω⟫_ℝ =
      h3DerivTraceL hL η * h3DerivTraceL hL ω - h3DerivTrace0 hL η * h3DerivTrace0 hL ω := by
  have htr_η : TauCeti.W1p.intervalTraceL hL (h3ToH1L η) = 0 :=
    (TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (p := 2) (by norm_num) hL
      (h3ToH1L η)).mp hη0
  have htr_ω : TauCeti.W1p.intervalTraceL hL (h3ToH1L ω) = 0 :=
    (TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (p := 2) (by norm_num) hL
      (h3ToH1L ω)).mp hω0
  have h1 : ⟪h3Deriv1L2L ω, h3ValueL η⟫_ℝ + ⟪h3Deriv1L2L η, h3ValueL ω⟫_ℝ = 0 := by
    have hs := inner_w1p_gradient_symm hL (h3ToH1L η) (h3ToH1L ω)
    rw [value_h3ToH1L, value_h3ToH1L, gradient_h3ToH1L, gradient_h3ToH1L, htr_η, htr_ω] at hs
    simpa using hs
  have h3a : ⟪h3Deriv3L2L ω, h3ValueL η⟫_ℝ = -⟪h3Deriv2L2L ω, h3Deriv1L2L η⟫_ℝ := by
    have hs := inner_w1p_gradient_eq_sub hL (h3ToH1L η) (h3Deriv2H1L ω)
    rw [value_h3ToH1L, value_h3Deriv2H1L, gradient_h3ToH1L, gradient_h3Deriv2H1L, htr_η] at hs
    simpa using hs
  have h3b : ⟪h3Deriv3L2L η, h3ValueL ω⟫_ℝ = -⟪h3Deriv2L2L η, h3Deriv1L2L ω⟫_ℝ := by
    have hs := inner_w1p_gradient_eq_sub hL (h3ToH1L ω) (h3Deriv2H1L η)
    rw [value_h3ToH1L, value_h3Deriv2H1L, gradient_h3ToH1L, gradient_h3Deriv2H1L, htr_ω] at hs
    simpa using hs
  have h2 : ⟪h3Deriv2L2L ω, h3Deriv1L2L η⟫_ℝ + ⟪h3Deriv2L2L η, h3Deriv1L2L ω⟫_ℝ =
      h3DerivTraceL hL η * h3DerivTraceL hL ω - h3DerivTrace0 hL η * h3DerivTrace0 hL ω := by
    have hs := inner_w1p_gradient_symm hL (h3Deriv1H1L η) (h3Deriv1H1L ω)
    rw [value_h3Deriv1H1L, value_h3Deriv1H1L, gradient_h3Deriv1H1L, gradient_h3Deriv1H1L,
      TauCeti.W1p.intervalTraceL_apply, TauCeti.W1p.intervalTraceL_apply,
      ← h3Rep1L_apply, ← h3Rep1L_apply, ← h3DerivTraceL_apply, ← h3DerivTraceL_apply,
      ← h3DerivTrace0_apply, ← h3DerivTrace0_apply] at hs
    exact hs
  simp only [sub_eq_add_neg, inner_add_left, inner_neg_left]
  linarith

/-- Boundary dissipation identity for the undelayed damped operator `kdvDampedOp`:
for `w ∈ D(Â)` with lift `(η, ω)`, `⟪Â w, w⟫_{X₀} = -αHat * η_x(L)²`. -/
theorem inner_kdvDampedOp_eq {L : ℝ} (hL : 0 < L) (αHat : ℝ)
    (w : (kdvDampedOp hL αHat).domain) (η ω : SpatialH3 L)
    (hη : h3ValueL η = w.1.fst) (hω : h3ValueL ω = w.1.snd) :
    ⟪kdvDampedOp hL αHat w, (w : PairL2 L)⟫_ℝ = -αHat * (h3DerivTraceL hL η) ^ 2 := by
  have hw_dom : (w : PairL2 L) ∈ kdvDampedDomain hL αHat := by
    rw [← kdvDampedOp_domain]; exact w.2
  obtain ⟨η₀, ω₀, hη₀, hω₀, h0η₀, h0ω₀, hd0₀, hbc₀⟩ :=
    (mem_kdvDampedDomain_iff hL αHat w.1).mp hw_dom
  have heq_η : η₀ = η := h3ValueL_injective (hη₀.trans hη.symm)
  have heq_ω : ω₀ = ω := h3ValueL_injective (hω₀.trans hω.symm)
  subst heq_η heq_ω
  rw [kdvDampedOp_apply_of_lift hL αHat w η₀ ω₀ hη₀ hω₀, WithLp.prod_inner_apply]
  change ⟪-h3Deriv1L2L ω₀ - h3Deriv3L2L ω₀, w.1.fst⟫_ℝ +
      ⟪-h3Deriv1L2L η₀ - h3Deriv3L2L η₀, w.1.snd⟫_ℝ = _
  rw [← hη₀, ← hω₀, inner_kdvSpatialPair_of_h01 hL η₀ ω₀ h0η₀ h0ω₀, hd0₀, hbc₀]
  ring

/-- Dissipativity of `kdvDampedOp hL αHat` on `PairL2 L` whenever `0 ≤ αHat`. -/
theorem inner_kdvDampedOp_nonpos {L αHat : ℝ} (hL : 0 < L) (hα : 0 ≤ αHat)
    (w : (kdvDampedOp hL αHat).domain) :
    ⟪kdvDampedOp hL αHat w, (w : PairL2 L)⟫_ℝ ≤ 0 := by
  have hw_dom : (w : PairL2 L) ∈ kdvDampedDomain hL αHat := by
    rw [← kdvDampedOp_domain]; exact w.2
  obtain ⟨η, ω, hη, hω, _, _, _, _⟩ := (mem_kdvDampedDomain_iff hL αHat w.1).mp hw_dom
  rw [inner_kdvDampedOp_eq hL αHat w η ω hη hω]
  nlinarith [sq_nonneg (h3DerivTraceL hL η)]

/-- Injectivity of `λ • id - kdvDampedOp hL αHat` whenever `0 < λ` and `0 ≤ αHat`. -/
theorem injective_sub_kdvDampedOp {L lam αHat : ℝ} (hL : 0 < L) (hlam : 0 < lam)
    (hα : 0 ≤ αHat) :
    Function.Injective (fun w : (kdvDampedOp hL αHat).domain ↦
      lam • (w : PairL2 L) - kdvDampedOp hL αHat w) := by
  let T : (kdvDampedOp hL αHat).domain →ₗ[ℝ] PairL2 L :=
    { toFun := fun w ↦ lam • (w : PairL2 L) - kdvDampedOp hL αHat w
      map_add' := fun u v ↦ by simp only [Submodule.coe_add, smul_add, LinearPMap.map_add]; abel
      map_smul' := fun c u ↦ by
        simp only [Submodule.coe_smul, LinearPMap.map_smul, RingHom.id_apply, smul_sub]
        rw [smul_comm] }
  change Function.Injective T
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro w hw
  have h0 : ⟪T w, (w : PairL2 L)⟫_ℝ = 0 := by rw [LinearMap.mem_ker.mp hw, inner_zero_left]
  change ⟪lam • (w : PairL2 L) - kdvDampedOp hL αHat w, (w : PairL2 L)⟫_ℝ = 0 at h0
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h0
  have hdiss := inner_kdvDampedOp_nonpos hL hα w
  have hsq : ‖(w : PairL2 L)‖ ^ 2 ≤ 0 := by nlinarith
  have hw0 : (w : PairL2 L) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (w : PairL2 L)])
  exact Subtype.ext hw0

/-! ### Section 2: 6-Dimensional First-Order ODE and Surjectivity of `λ • id - kdvDampedOp` -/

private lemma absolutelyContinuousOnInterval_finset_sum {ι : Type*} (s : Finset ι) {a b : ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun x ↦ ∑ i ∈ s, f i x) a b := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa using (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | cons i s hi ih =>
    exact ((hf i (Finset.mem_cons_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))).congr fun x _ ↦ by
        simp only [Pi.add_apply, Finset.sum_cons]

/-- Weak-derivative constructor for `SpatialH3 L` from continuous `u₀, u₁, u₂` on `[0, L]` and
`u₃ ∈ L²(0, L)` satisfying `u₀' = u₁`, `u₁' = u₂`, `u₂' = u₃` weakly on `(0, L)`. -/
private lemma exists_spatialH3_of_weakLineDeriv {L : ℝ} (hL : 0 < L) {u₀ u₁ u₂ u₃ : ℝ → ℝ}
    (hu₀ : ContinuousOn u₀ (Icc (0 : ℝ) L)) (hu₁ : ContinuousOn u₁ (Icc (0 : ℝ) L))
    (hu₂ : ContinuousOn u₂ (Icc (0 : ℝ) L))
    (hm₃ : MemLp u₃ 2 (volume.restrict (Ioo (0 : ℝ) L)))
    (hd₁ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ u₀ u₁ 1)
    (hd₂ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ u₁ u₂ 1)
    (hd₃ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ u₂ u₃ 1) :
    ∃ w : SpatialH3 L,
      (∀ x : Icc (0 : ℝ) L, h3Rep0L hL w x = u₀ x) ∧
      (∀ x : Icc (0 : ℝ) L, h3Rep1L hL w x = u₁ x) ∧
      (∀ x : Icc (0 : ℝ) L, h3Rep2L hL w x = u₂ x) ∧
      (h3ValueL w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] u₀ ∧
      (h3Deriv1L2L w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] u₁ ∧
      (h3Deriv3L2L w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] u₃ := by
  have hm₀ : MemLp u₀ 2 (volume.restrict (Ioo (0 : ℝ) L)) :=
    hu₀.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hm₁ : MemLp u₁ 2 (volume.restrict (Ioo (0 : ℝ) L)) :=
    hu₁.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hm₂ : MemLp u₂ 2 (volume.restrict (Ioo (0 : ℝ) L)) :=
    hu₂.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  obtain ⟨w₂, hw₂0, hw₂1, hw₂2⟩ :=
    TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn hm₀ hm₁ hm₂ hd₁ hd₂
  let smulOne1 : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  let smulOne2 : ℝ →L[ℝ] TauCeti.IteratedGradient ℝ 2 :=
    (ContinuousLinearMap.smulRightL ℝ ℝ (ℝ →L[ℝ] ℝ) (1 : ℝ →L[ℝ] ℝ)).comp smulOne1
  let D₃ : Lp (TauCeti.IteratedGradient ℝ 2) 2 (volume.restrict (Ioo (0 : ℝ) L)) :=
    smulOne2.compLpL 2 (volume.restrict (Ioo (0 : ℝ) L)) (hm₃.toLp u₃)
  have hD₃_ae : (D₃ : ℝ → TauCeti.IteratedGradient ℝ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)]
      fun x ↦ smulOne2 (u₃ x) := by
    filter_upwards [smulOne2.coeFn_compLpL (μ := volume.restrict (Ioo (0 : ℝ) L)) (p := 2)
      (hm₃.toLp u₃), hm₃.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
  have hiter1_ae : (TauCeti.Wkp.iteratedGradient 1 w₂ : ℝ → ℝ →L[ℝ] ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) L)] fun x ↦ smulOne1 (u₂ x) := by
    filter_upwards [hw₂2] with x hx
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv : TauCeti.Wkp.iteratedGradient 1 w₂ x v =
        v * TauCeti.Wkp.iteratedGradient 1 w₂ x 1 := by
      simpa only [smul_eq_mul, mul_one] using
        map_smul (TauCeti.Wkp.iteratedGradient 1 w₂ x) v (1 : ℝ)
    rw [hv, hx]
    simp [smulOne1, smul_eq_mul]
  have hF₃ : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩
      (TauCeti.Wkp.iteratedGradient 1 w₂) D₃ := by
    refine TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hsmul := (hd₃.clm_comp smulOne1).smul_direction v
    simp only [smul_eq_mul, mul_one] at hsmul
    refine (hsmul.congr_ae hiter1_ae.symm).congr_ae_deriv ?_
    filter_upwards [hD₃_ae] with x hx
    rw [hx]
    refine ContinuousLinearMap.ext fun y ↦ ?_
    simp only [Pi.smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, smul_eq_mul, smulOne2, smulOne1]
  let w : SpatialH3 L := TauCeti.Wkp.mk 1 w₂ D₃ hF₃
  have hw_toH2 : h3ToH2L w = w₂ := (h3ToH2L_apply w).trans (TauCeti.Wkp.lowerOrder_mk 1 w₂ D₃ hF₃)
  have hw_val : (h3ValueL w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] u₀ := by
    rw [h3ValueL_apply]
    change (TauCeti.Wkp.value 3 (TauCeti.Wkp.mk 1 w₂ D₃ hF₃) : ℝ → ℝ) =ᵐ[_] u₀
    rw [TauCeti.Wkp.value_mk 1 w₂ D₃ hF₃]
    exact hw₂0
  have hw_d1 : (h3Deriv1L2L w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] u₁ := by
    rw [← gradient_h3ToH1L, h3ToH1L_apply, hw_toH2]
    exact hw₂1
  have hw_d2 : (h3Deriv2L2L w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] u₂ := by
    refine (h3Deriv2L2L_ae_eq w).trans ?_
    rw [hw_toH2]; exact hw₂2
  have hw_d3 : (h3Deriv3L2L w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] u₃ := by
    refine (h3Deriv3L2L_ae_eq w).trans ?_
    change (fun x ↦ TauCeti.Wkp.iteratedGradient 2 (TauCeti.Wkp.mk 1 w₂ D₃ hF₃) x 1 1) =ᵐ[_] u₃
    rw [TauCeti.Wkp.iteratedGradient_mk 1 w₂ D₃ hF₃]
    filter_upwards [hD₃_ae] with x hx
    rw [hx]
    change (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (u₃ x)) 1) 1 = u₃ x
    simp [ContinuousLinearMap.smulRight_apply]
  have mk_rep : ∀ (v : SpatialH1 L) (u : ℝ → ℝ) (hu : ContinuousOn u (Icc (0 : ℝ) L)),
      (TauCeti.W1p.value v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] u →
      ∀ x : Icc (0 : ℝ) L, TauCeti.W1p.intervalRepresentativeL hL v x = u x := by
    intro v u hu hae x
    let cu : C(Icc (0 : ℝ) L, ℝ) := ⟨(Icc (0 : ℝ) L).domRestrict u, hu.domRestrict⟩
    have heq : TauCeti.W1p.intervalRepresentativeL hL v = cu := by
      refine (TauCeti.W1p.intervalRepresentativeL_eq_iff hL v cu).2 ?_
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with y hy hmem
      rw [hy]
      change u y = u (projIcc (0 : ℝ) L hL.le y).1
      rw [projIcc_of_mem hL.le (Ioo_subset_Icc_self hmem)]
    exact congrArg (· x) heq
  refine ⟨w, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, hw_val, hw_d1, hw_d3⟩
  · rw [h3Rep0L_apply]; exact mk_rep (h3ToH1L w) u₀ hu₀ (value_h3ToH1L w ▸ hw_val) x
  · rw [h3Rep1L_apply]; exact mk_rep (h3Deriv1H1L w) u₁ hu₁ (value_h3Deriv1H1L w ▸ hw_d1) x
  · rw [h3Rep2L_apply]; exact mk_rep (h3Deriv2H1L w) u₂ hu₂ (value_h3Deriv2H1L w ▸ hw_d2) x

/-- The 6-dimensional linear system operator `M_λ` for `(η, η', η'', ω, ω', ω'')`. -/
private def kdvSystemCLM (lam : ℝ) : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ ![y 1, y 2, -y 1 - lam * y 3, y 4, y 5, -lam * y 0 - y 4]
      map_add' := fun y z ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c y ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- Variation-of-parameters particular solution `(η_p, ω_p) ∈ H³(0, L)²` of the inhomogeneous
spatial KdV--KdV resolvent system `λ η + ω_x + ω_{xxx} = f₁`, `λ ω + η_x + η_{xxx} = f₂`. -/
private lemma exists_particular_kdvDamped {L : ℝ} (hL : 0 < L) (lam : ℝ) (f : PairL2 L) :
    ∃ η_p ω_p : SpatialH3 L,
      lam • h3ValueL η_p + h3Deriv1L2L ω_p + h3Deriv3L2L ω_p = f.fst ∧
      lam • h3ValueL ω_p + h3Deriv1L2L η_p + h3Deriv3L2L η_p = f.snd := by
  let M : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) := kdvSystemCLM lam
  let F : ℝ → (Fin 6 → ℝ) := fun x ↦ ![0, 0, f.snd x, 0, 0, f.fst x]
  have hF_int_j : ∀ j : Fin 6, IntegrableOn (fun x ↦ F x j) (Ioo (0 : ℝ) L) volume := by
    intro j
    fin_cases j
    · exact integrable_zero _ _ _
    · exact integrable_zero _ _ _
    · exact (Lp.memLp f.snd).integrable one_le_two
    · exact integrable_zero _ _ _
    · exact integrable_zero _ _ _
    · exact (Lp.memLp f.fst).integrable one_le_two
  have hF_int : IntegrableOn F (Ioo (0 : ℝ) L) volume := integrable_pi_iff.mpr hF_int_j
  have hexp_cd : ∀ sgn : ℝ, ContDiff ℝ 1 (fun x : ℝ ↦ exp ((sgn * x) • M)) := fun sgn ↦
    (NormedSpace.contDiff_exp (𝕂 := ℝ)).comp
      ((contDiff_const.mul contDiff_id).smul contDiff_const)
  have hexp_entry_cd : ∀ (sgn : ℝ) (j i : Fin 6),
      ContDiff ℝ 1 (fun x : ℝ ↦ exp ((sgn * x) • M) (Pi.single j 1) i) :=
    fun sgn j i ↦ contDiff_pi.mp ((hexp_cd sgn).clm_apply contDiff_const) i
  let g : ℝ → (Fin 6 → ℝ) := fun s ↦ exp ((-1 * s) • M) (F s)
  have hg_aesm : AEStronglyMeasurable g (volume.restrict (Ioo (0 : ℝ) L)) := by
    have heq : g = fun s ↦ ∑ j : Fin 6, F s j • exp ((-1 * s) • M) (Pi.single j 1) := by
      ext s i
      have hsum : F s = ∑ j : Fin 6, F s j • Pi.single j (1 : ℝ) := by
        ext k; simp [Pi.single_apply]
      conv_lhs => rw [show g s = exp ((-1 * s) • M) (F s) from rfl, hsum, map_sum]
      simp [Finset.sum_apply]
    rw [heq]
    exact Finset.univ.aestronglyMeasurable_fun_sum fun j _ ↦
      (hF_int_j j).aestronglyMeasurable.smul
        ((hexp_cd (-1)).clm_apply contDiff_const).continuous.aestronglyMeasurable
  have hg_int : IntegrableOn g (Ioo (0 : ℝ) L) volume := by
    have hcont : Continuous (fun s : ℝ ↦ exp ((-1 * s) • M)) := (hexp_cd (-1)).continuous
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) L) hcont.continuousOn
    refine Integrable.mono' (hF_int.norm.const_mul (max C 0)) hg_aesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    calc
      ‖g s‖ ≤ ‖exp ((-1 * s) • M)‖ * ‖F s‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ max C 0 * ‖F s‖ :=
        mul_le_mul_of_nonneg_right ((hC s (Ioo_subset_Icc_self hs)).trans (le_max_left _ _))
          (norm_nonneg _)
  have hint : IntervalIntegrable g volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).2 hg_int
  let I : ℝ → (Fin 6 → ℝ) := fun x ↦ ∫ s in (0 : ℝ)..x, g s
  let Yp : ℝ → (Fin 6 → ℝ) := fun x ↦ exp ((1 * x) • M) (I x)
  have hI_ac : AbsolutelyContinuousOnInterval I 0 L :=
    hint.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hYp_ac : ∀ i : Fin 6, AbsolutelyContinuousOnInterval (fun x ↦ Yp x i) 0 L := by
    intro i
    have hlin : ∀ x : ℝ, Yp x i =
        ∑ j : Fin 6, exp ((1 * x) • M) (Pi.single j 1) i * I x j := by
      intro x
      have hsum : I x = ∑ j : Fin 6, I x j • Pi.single j (1 : ℝ) := by
        ext k; simp [Pi.single_apply]
      conv_lhs => rw [show Yp x = exp ((1 * x) • M) (I x) from rfl, hsum, map_sum]
      simp [Finset.sum_apply, mul_comm]
    refine (absolutelyContinuousOnInterval_finset_sum Finset.univ fun j _ ↦ ?_).congr
      fun x _ ↦ (hlin x).symm
    have hlip_j : LipschitzWith 1 (fun y : Fin 6 → ℝ ↦ y j) :=
      LipschitzWith.of_dist_le_mul fun y z ↦ by simpa [one_mul] using dist_le_pi_dist y z j
    exact (hexp_entry_cd 1 j i).contDiffOn.absolutelyContinuousOnInterval.mul
      (hlip_j.comp_absolutelyContinuousOnInterval hI_ac)
  have hYp_cont : ∀ i : Fin 6, ContinuousOn (fun x ↦ Yp x i) (Icc (0 : ℝ) L) :=
    fun i ↦ uIcc_of_le hL.le ▸ (hYp_ac i).continuousOn
  have hYp_deriv : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) L),
      ∀ i : Fin 6, deriv (fun t ↦ Yp t i) x = (M (Yp x) + F x) i := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hint.ae_hasDerivAt_integral] with x hx hxIoo
    have hmem : x ∈ uIcc (0 : ℝ) L := uIcc_of_le hL.le ▸ Ioo_subset_Icc_self hxIoo
    have hId : HasDerivAt I (g x) x := hx hmem 0 left_mem_uIcc
    have hexp_d1 : HasDerivAt (fun u : ℝ ↦ exp ((1 * u) • M)) (M * exp ((1 * x) • M)) x := by
      simpa only [one_mul] using hasDerivAt_exp_smul_const' M x
    have hYd : HasDerivAt Yp (M (Yp x) + F x) x := by
      have hc := hexp_d1.clm_apply hId
      have hinv : exp ((1 * x) • M) (g x) = F x := by
        change exp ((1 * x) • M) (exp ((-1 * x) • M) (F x)) = F x
        rw [← ContinuousLinearMap.exp_add_smul_apply]
        have hz : (1 * x + -1 * x) = 0 := by ring
        rw [hz, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
      simpa only [Yp, mul_apply_eq_comp, ContinuousLinearMap.comp_apply, hinv] using hc
    intro i
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i).hasFDerivAt
      |>.comp_hasDerivAt x hYd).deriv
  have hYp_weak : ∀ i : Fin 6,
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩
        (fun x ↦ Yp x i) (fun x ↦ (M (Yp x) + F x) i) 1 := fun i ↦
    (hYp_ac i).hasWeakLineDerivOn.congr_ae_deriv
      (by filter_upwards [hYp_deriv] with x hx; exact hx i)
  have hm_Yp : ∀ i : Fin 6, MemLp (fun x ↦ Yp x i) 2 (volume.restrict (Ioo (0 : ℝ) L)) :=
    fun i ↦ (hYp_cont i).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hm_u3 : MemLp (fun x ↦ -Yp x 1 - lam * Yp x 3 + f.snd x) 2
      (volume.restrict (Ioo (0 : ℝ) L)) :=
    (((hm_Yp 1).neg.sub ((hm_Yp 3).const_mul lam)).add (Lp.memLp f.snd)).ae_eq
      (Eventually.of_forall fun _ ↦ rfl)
  have hm_w3 : MemLp (fun x ↦ -(lam * Yp x 0) - Yp x 4 + f.fst x) 2
      (volume.restrict (Ioo (0 : ℝ) L)) :=
    (((hm_Yp 0).const_mul lam).neg.sub (hm_Yp 4) |>.add (Lp.memLp f.fst)).ae_eq
      (Eventually.of_forall fun _ ↦ rfl)
  obtain ⟨η_p, _, _, _, hη_val, hη_d1, hη_d3⟩ :=
    exists_spatialH3_of_weakLineDeriv hL (hYp_cont 0) (hYp_cont 1) (hYp_cont 2) hm_u3
      (by simpa [M, kdvSystemCLM, F] using hYp_weak 0)
      (by simpa [M, kdvSystemCLM, F] using hYp_weak 1)
      (by simpa [M, kdvSystemCLM, F] using hYp_weak 2)
  obtain ⟨ω_p, _, _, _, hω_val, hω_d1, hω_d3⟩ :=
    exists_spatialH3_of_weakLineDeriv hL (hYp_cont 3) (hYp_cont 4) (hYp_cont 5) hm_w3
      (by simpa [M, kdvSystemCLM, F] using hYp_weak 3)
      (by simpa [M, kdvSystemCLM, F] using hYp_weak 4)
      (by simpa [M, kdvSystemCLM, F] using hYp_weak 5)
  refine ⟨η_p, ω_p, Lp.ext ?_, Lp.ext ?_⟩
  · filter_upwards [Lp.coeFn_add (lam • h3ValueL η_p + h3Deriv1L2L ω_p) (h3Deriv3L2L ω_p),
      Lp.coeFn_add (lam • h3ValueL η_p) (h3Deriv1L2L ω_p),
      Lp.coeFn_smul lam (h3ValueL η_p), hη_val, hω_d1, hω_d3] with x ha1 ha2 hsm hv hd1 hd3
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hv, hd1, hd3]; ring
  · filter_upwards [Lp.coeFn_add (lam • h3ValueL ω_p + h3Deriv1L2L η_p) (h3Deriv3L2L η_p),
      Lp.coeFn_add (lam • h3ValueL ω_p) (h3Deriv1L2L η_p),
      Lp.coeFn_smul lam (h3ValueL ω_p), hω_val, hη_d1, hη_d3] with x ha1 ha2 hsm hv hd1 hd3
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hv, hd1, hd3]; ring

/-- Homogeneous fundamental-matrix lift: for every `c : Fin 6 → ℝ`, `x ↦ exp (x • M_λ) c` lifts to
`(η_c, ω_c) ∈ H³(0, L)²` solving the homogeneous KdV--KdV resolvent equations. -/
private lemma exists_homogeneous_kdvDamped {L : ℝ} (hL : 0 < L) (lam : ℝ) (c : Fin 6 → ℝ) :
    ∃ η_c ω_c : SpatialH3 L,
      h3Trace0 hL η_c = c 0 ∧
      h3TraceL hL η_c = exp (L • kdvSystemCLM lam) c 0 ∧
      h3DerivTrace0 hL η_c = c 1 ∧
      h3DerivTraceL hL η_c = exp (L • kdvSystemCLM lam) c 1 ∧
      h3Trace0 hL ω_c = c 3 ∧
      h3TraceL hL ω_c = exp (L • kdvSystemCLM lam) c 3 ∧
      h3DerivTraceL hL ω_c = exp (L • kdvSystemCLM lam) c 4 ∧
      (η_c = 0 → ω_c = 0 → c = 0) ∧
      lam • h3ValueL η_c + h3Deriv1L2L ω_c + h3Deriv3L2L ω_c = 0 ∧
      lam • h3ValueL ω_c + h3Deriv1L2L η_c + h3Deriv3L2L η_c = 0 := by
  let M : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) := kdvSystemCLM lam
  let Yc : ℝ → (Fin 6 → ℝ) := fun x ↦ exp (x • M) c
  have hYc_cd : ContDiff ℝ 1 Yc :=
    ((NormedSpace.contDiff_exp (𝕂 := ℝ)).comp
      (contDiff_id.smul contDiff_const)).clm_apply contDiff_const
  have hYc_cont : ∀ i : Fin 6, ContinuousOn (fun x ↦ Yc x i) (Icc (0 : ℝ) L) :=
    fun i ↦ ((continuous_apply i).comp hYc_cd.continuous).continuousOn
  have hYc_deriv : ∀ (x : ℝ) (i : Fin 6), HasDerivAt (fun t ↦ Yc t i) (M (Yc x) i) x := by
    intro x i
    have hd : HasDerivAt Yc (M (Yc x)) x := by
      simpa [Yc] using (hasDerivAt_exp_smul_const' M x).clm_apply (hasDerivAt_const x c)
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i).hasFDerivAt
      |>.comp_hasDerivAt x hd
  have hYc_weak : ∀ i : Fin 6,
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩
        (fun x ↦ Yc x i) (fun x ↦ M (Yc x) i) 1 := fun i ↦ by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((hYc_cont i).mono Ioo_subset_Icc_self |>.locallyIntegrableOn measurableSet_Ioo)
      ((((continuous_apply i).comp
        (M.continuous.comp hYc_cd.continuous)).continuousOn.mono Ioo_subset_Icc_self)
        |>.locallyIntegrableOn measurableSet_Ioo)
      fun x _ ↦ ?_
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hYc_deriv x i).hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hm_Yc : ∀ i : Fin 6, MemLp (fun x ↦ Yc x i) 2 (volume.restrict (Ioo (0 : ℝ) L)) :=
    fun i ↦ (hYc_cont i).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hm_u3c : MemLp (fun x ↦ -Yc x 1 - lam * Yc x 3) 2 (volume.restrict (Ioo (0 : ℝ) L)) :=
    ((hm_Yc 1).neg.sub ((hm_Yc 3).const_mul lam)).ae_eq (Eventually.of_forall fun _ ↦ rfl)
  have hm_w3c : MemLp (fun x ↦ -(lam * Yc x 0) - Yc x 4) 2 (volume.restrict (Ioo (0 : ℝ) L)) :=
    (((hm_Yc 0).const_mul lam).neg.sub (hm_Yc 4)).ae_eq (Eventually.of_forall fun _ ↦ rfl)
  obtain ⟨η_c, hη0, hη1, hη2, hη_val, hη_d1, hη_d3⟩ :=
    exists_spatialH3_of_weakLineDeriv hL (hYc_cont 0) (hYc_cont 1) (hYc_cont 2) hm_u3c
      (by simpa [M, kdvSystemCLM] using hYc_weak 0)
      (by simpa [M, kdvSystemCLM] using hYc_weak 1)
      (by simpa [M, kdvSystemCLM] using hYc_weak 2)
  obtain ⟨ω_c, hω0, hω1, hω2, hω_val, hω_d1, hω_d3⟩ :=
    exists_spatialH3_of_weakLineDeriv hL (hYc_cont 3) (hYc_cont 4) (hYc_cont 5) hm_w3c
      (by simpa [M, kdvSystemCLM] using hYc_weak 3)
      (by simpa [M, kdvSystemCLM] using hYc_weak 4)
      (by simpa [M, kdvSystemCLM] using hYc_weak 5)
  have hYc0 : Yc 0 = c := by
    change exp ((0 : ℝ) • M) c = c
    rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
  let x0 : Icc (0 : ℝ) L := ⟨0, left_mem_Icc.mpr hL.le⟩
  let xL : Icc (0 : ℝ) L := ⟨L, right_mem_Icc.mpr hL.le⟩
  have hx0 : (x0 : ℝ) = 0 := rfl
  refine ⟨η_c, ω_c,
    by rw [h3Trace0_apply hL η_c, hη0 x0, hx0, hYc0],
    by rw [h3TraceL_apply hL η_c, hη0 xL],
    by rw [h3DerivTrace0_apply hL η_c, hη1 x0, hx0, hYc0],
    by rw [h3DerivTraceL_apply hL η_c, hη1 xL],
    by rw [h3Trace0_apply hL ω_c, hω0 x0, hx0, hYc0],
    by rw [h3TraceL_apply hL ω_c, hω0 xL],
    by rw [h3DerivTraceL_apply hL ω_c, hω1 xL],
    fun hη_z hω_z ↦ ?_, Lp.ext ?_, Lp.ext ?_⟩
  · ext i
    fin_cases i
    · have h := (hη0 x0).symm; rw [hx0, hYc0, hη_z, map_zero] at h; exact h
    · have h := (hη1 x0).symm; rw [hx0, hYc0, hη_z, map_zero] at h; exact h
    · have h := (hη2 x0).symm; rw [hx0, hYc0, hη_z, map_zero] at h; exact h
    · have h := (hω0 x0).symm; rw [hx0, hYc0, hω_z, map_zero] at h; exact h
    · have h := (hω1 x0).symm; rw [hx0, hYc0, hω_z, map_zero] at h; exact h
    · have h := (hω2 x0).symm; rw [hx0, hYc0, hω_z, map_zero] at h; exact h
  · filter_upwards [Lp.coeFn_add (lam • h3ValueL η_c + h3Deriv1L2L ω_c) (h3Deriv3L2L ω_c),
      Lp.coeFn_add (lam • h3ValueL η_c) (h3Deriv1L2L ω_c),
      Lp.coeFn_smul lam (h3ValueL η_c), Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) L)),
      hη_val, hω_d1, hω_d3] with x ha1 ha2 hsm hz hv hd1 hd3
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hz, Pi.zero_apply,
      hv, hd1, hd3]; ring
  · filter_upwards [Lp.coeFn_add (lam • h3ValueL ω_c + h3Deriv1L2L η_c) (h3Deriv3L2L η_c),
      Lp.coeFn_add (lam • h3ValueL ω_c) (h3Deriv1L2L η_c),
      Lp.coeFn_smul lam (h3ValueL ω_c), Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) L)),
      hω_val, hη_d1, hη_d3] with x ha1 ha2 hsm hz hv hd1 hd3
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hz, Pi.zero_apply,
      hv, hd1, hd3]; ring

/-- Surjectivity of `λ • id - kdvDampedOp hL αHat` on `PairL2 L` for `0 < L`, `0 < λ`, and
`0 ≤ αHat`. -/
theorem surjective_sub_kdvDampedOp {L lam αHat : ℝ} (hL : 0 < L) (hlam : 0 < lam)
    (hα : 0 ≤ αHat) :
    Function.Surjective (fun w : (kdvDampedOp hL αHat).domain ↦
      lam • (w : PairL2 L) - kdvDampedOp hL αHat w) := by
  let M : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) := kdvSystemCLM lam
  let B : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) :=
    { toFun := fun c ↦
        ![c 0, exp (L • M) c 0, c 1, c 3, exp (L • M) c 3,
          exp (L • M) c 4 + αHat * exp (L • M) c 1]
      map_add' := fun c₁ c₂ ↦ by ext i; fin_cases i <;> simp [map_add]; ring
      map_smul' := fun r c ↦ by ext i; fin_cases i <;> simp [map_smul]; ring }
  have hB_inj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    obtain ⟨η_c, ω_c, hη0, hηL, hdη0, hdηL, hω0, hωL, hdωL, hzero_c, hpde1, hpde2⟩ :=
      exists_homogeneous_kdvDamped hL lam c
    have hbc_i : ∀ i : Fin 6, B c i = 0 := fun i ↦ congrFun hc i
    have hdtr_L : h3DerivTraceL hL ω_c = -αHat * h3DerivTraceL hL η_c := by
      have h5 : exp (L • M) c 4 + αHat * exp (L • M) c 1 = 0 := hbc_i 5
      rw [hdωL, hdηL]; linarith
    let wc : PairL2 L := WithLp.toLp 2 (h3ValueL η_c, h3ValueL ω_c)
    have hwc_dom : wc ∈ (kdvDampedOp hL αHat).domain := by
      rw [kdvDampedOp_domain, mem_kdvDampedDomain_iff]
      exact ⟨η_c, ω_c, rfl, rfl,
        (h3ToH1L_mem_h01_iff hL η_c).mpr ⟨hη0.trans (hbc_i 0), hηL.trans (hbc_i 1)⟩,
        (h3ToH1L_mem_h01_iff hL ω_c).mpr ⟨hω0.trans (hbc_i 3), hωL.trans (hbc_i 4)⟩,
        hdη0.trans (hbc_i 2), hdtr_L⟩
    have hwc_ker : lam • wc - kdvDampedOp hL αHat ⟨wc, hwc_dom⟩ = 0 := by
      rw [kdvDampedOp_apply_of_lift hL αHat ⟨wc, hwc_dom⟩ η_c ω_c rfl rfl]
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · change lam • h3ValueL η_c - (-h3Deriv1L2L ω_c - h3Deriv3L2L ω_c) = 0; rw [← hpde1]; abel
      · change lam • h3ValueL ω_c - (-h3Deriv1L2L η_c - h3Deriv3L2L η_c) = 0; rw [← hpde2]; abel
    have hwc_eq : (⟨wc, hwc_dom⟩ : (kdvDampedOp hL αHat).domain) = 0 :=
      injective_sub_kdvDampedOp hL hlam hα (hwc_ker.trans (by simp))
    exact hzero_c
      (h3ValueL_injective <| by
        simpa [wc] using congrArg (fun p : PairL2 L ↦ p.fst) (congrArg Subtype.val hwc_eq))
      (h3ValueL_injective <| by
        simpa [wc] using congrArg (fun p : PairL2 L ↦ p.snd) (congrArg Subtype.val hwc_eq))
  have hB_surj : Function.Surjective B := LinearMap.injective_iff_surjective.mp hB_inj
  intro f
  obtain ⟨η_p, ω_p, hpde1_p, hpde2_p⟩ := exists_particular_kdvDamped hL lam f
  let rhs : Fin 6 → ℝ :=
    ![-h3Trace0 hL η_p, -h3TraceL hL η_p, -h3DerivTrace0 hL η_p,
      -h3Trace0 hL ω_p, -h3TraceL hL ω_p, -(h3DerivTraceL hL ω_p + αHat * h3DerivTraceL hL η_p)]
  obtain ⟨c, hc⟩ := hB_surj rhs
  obtain ⟨η_c, ω_c, hη0, hηL, hdη0, hdηL, hω0, hωL, hdωL, _, hpde1_c, hpde2_c⟩ :=
    exists_homogeneous_kdvDamped hL lam c
  have hc_i : ∀ i : Fin 6, B c i = rhs i := fun i ↦ congrFun hc i
  let η : SpatialH3 L := η_p + η_c
  let ω : SpatialH3 L := ω_p + ω_c
  have htr_η0 : h3Trace0 hL η = 0 := by
    have h0 : c 0 = -h3Trace0 hL η_p := hc_i 0; rw [map_add, hη0]; linarith
  have htr_ηL : h3TraceL hL η = 0 := by
    have h1 : exp (L • M) c 0 = -h3TraceL hL η_p := hc_i 1; rw [map_add, hηL]; linarith
  have hdtr_η0 : h3DerivTrace0 hL η = 0 := by
    have h2 : c 1 = -h3DerivTrace0 hL η_p := hc_i 2; rw [map_add, hdη0]; linarith
  have htr_ω0 : h3Trace0 hL ω = 0 := by
    have h3 : c 3 = -h3Trace0 hL ω_p := hc_i 3; rw [map_add, hω0]; linarith
  have htr_ωL : h3TraceL hL ω = 0 := by
    have h4 : exp (L • M) c 3 = -h3TraceL hL ω_p := hc_i 4; rw [map_add, hωL]; linarith
  have hdtr_L : h3DerivTraceL hL ω = -αHat * h3DerivTraceL hL η := by
    have h5 : exp (L • M) c 4 + αHat * exp (L • M) c 1 =
        -(h3DerivTraceL hL ω_p + αHat * h3DerivTraceL hL η_p) := hc_i 5
    rw [map_add, map_add, hdωL, hdηL]; linarith
  let w : PairL2 L := WithLp.toLp 2 (h3ValueL η, h3ValueL ω)
  have hw_dom : w ∈ (kdvDampedOp hL αHat).domain := by
    rw [kdvDampedOp_domain, mem_kdvDampedDomain_iff]
    exact ⟨η, ω, rfl, rfl, (h3ToH1L_mem_h01_iff hL η).mpr ⟨htr_η0, htr_ηL⟩,
      (h3ToH1L_mem_h01_iff hL ω).mpr ⟨htr_ω0, htr_ωL⟩, hdtr_η0, hdtr_L⟩
  refine ⟨⟨w, hw_dom⟩, ?_⟩
  dsimp only
  rw [kdvDampedOp_apply_of_lift hL αHat ⟨w, hw_dom⟩ η ω rfl rfl]
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · change lam • h3ValueL (η_p + η_c) -
        (-h3Deriv1L2L (ω_p + ω_c) - h3Deriv3L2L (ω_p + ω_c)) = f.fst
    have hrew : lam • h3ValueL (η_p + η_c) -
        (-h3Deriv1L2L (ω_p + ω_c) - h3Deriv3L2L (ω_p + ω_c)) =
        (lam • h3ValueL η_p + h3Deriv1L2L ω_p + h3Deriv3L2L ω_p) +
          (lam • h3ValueL η_c + h3Deriv1L2L ω_c + h3Deriv3L2L ω_c) := by
      rw [map_add, map_add, map_add, smul_add]; abel
    rw [hrew, hpde1_p, hpde1_c, add_zero]
  · change lam • h3ValueL (ω_p + ω_c) -
        (-h3Deriv1L2L (η_p + η_c) - h3Deriv3L2L (η_p + η_c)) = f.snd
    have hrew : lam • h3ValueL (ω_p + ω_c) -
        (-h3Deriv1L2L (η_p + η_c) - h3Deriv3L2L (η_p + η_c)) =
        (lam • h3ValueL ω_p + h3Deriv1L2L η_p + h3Deriv3L2L η_p) +
          (lam • h3ValueL ω_c + h3Deriv1L2L η_c + h3Deriv3L2L η_c) := by
      rw [map_add, map_add, map_add, smul_add]; abel
    rw [hrew, hpde2_p, hpde2_c, add_zero]

/-! ### Section 3: Explicit Transport Resolvent and Claim 1 (`surjective_sub_kdvDelayOp`) -/

/-- The delay transport resolvent boundary gain `g₀(t)` at spectral parameter `lam`. -/
def delayResolventGain (lam τ_t dτ_t : ℝ) : ℝ :=
  if dτ_t = 0 then Real.exp (-lam * τ_t)
  else Real.exp (lam * (τ_t / dτ_t) * Real.log (1 - dτ_t))

/-- Definitional formula for `delayResolventGain`. -/
theorem delayResolventGain_def (lam τ_t dτ_t : ℝ) :
    delayResolventGain lam τ_t dτ_t =
      if dτ_t = 0 then Real.exp (-lam * τ_t)
      else Real.exp (lam * (τ_t / dτ_t) * Real.log (1 - dτ_t)) := by
  rfl

/-- The delay transport resolvent forcing functional `g_h(t)` at spectral parameter `lam`. -/
def delayResolventForcing (lam τ_t dτ_t : ℝ) (h : DelayL2) : ℝ :=
  if dτ_t = 0 then
    τ_t * Real.exp (-lam * τ_t) * ∫ σ in (0 : ℝ)..1, Real.exp (lam * τ_t * σ) * h σ
  else
    Real.exp (lam * (τ_t / dτ_t) * Real.log (1 - dτ_t)) *
      ∫ σ in (0 : ℝ)..1,
        (h σ * τ_t / (1 - dτ_t * σ)) *
          Real.exp (-(lam * (τ_t / dτ_t) * Real.log (1 - dτ_t * σ)))

/-- Definitional formula for `delayResolventForcing`. -/
theorem delayResolventForcing_def (lam τ_t dτ_t : ℝ) (h : DelayL2) :
    delayResolventForcing lam τ_t dτ_t h =
      if dτ_t = 0 then
        τ_t * Real.exp (-lam * τ_t) * ∫ σ in (0 : ℝ)..1, Real.exp (lam * τ_t * σ) * h σ
      else
        Real.exp (lam * (τ_t / dτ_t) * Real.log (1 - dτ_t)) *
          ∫ σ in (0 : ℝ)..1,
            (h σ * τ_t / (1 - dτ_t * σ)) *
              Real.exp (-(lam * (τ_t / dτ_t) * Real.log (1 - dτ_t * σ))) := by
  rfl

/-- Strict positivity `0 < delayResolventGain lam τ_t dτ_t`. -/
theorem delayResolventGain_pos (lam τ_t dτ_t : ℝ) : 0 < delayResolventGain lam τ_t dτ_t := by
  rw [delayResolventGain_def]; split_ifs <;> exact Real.exp_pos _

/-- Strict upper bound `delayResolventGain lam τ_t dτ_t < 1` for `0 < lam`, `0 < τ_t`, and
`dτ_t < 1` (covering `dτ_t = 0`, `0 < dτ_t < 1`, and `dτ_t < 0`). -/
theorem delayResolventGain_lt_one {lam τ_t dτ_t : ℝ} (hlam : 0 < lam) (hτ : 0 < τ_t)
    (hdτ : dτ_t < 1) :
    delayResolventGain lam τ_t dτ_t < 1 := by
  rw [delayResolventGain_def]
  split_ifs with hz
  · exact Real.exp_lt_one_iff.mpr (by nlinarith)
  · rw [Real.exp_lt_one_iff]
    rcases lt_trichotomy dτ_t 0 with hneg | rfl | hpos
    · exact mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg hlam (div_neg_of_pos_of_neg hτ hneg))
        (Real.log_pos (by linarith))
    · exact absurd rfl hz
    · exact mul_neg_of_pos_of_neg (mul_pos hlam (div_pos hτ hpos))
        (Real.log_neg (sub_pos.mpr hdτ) (by linarith))

/-- Strict positivity of the effective boundary damping `α - β * delayResolventGain lam τ_t dτ_t`
under `IsFeedbackGain α β d`, `0 < lam`, `0 < τ_t`, and `dτ_t ≤ d`. -/
theorem effectiveDamping_pos {α β d lam τ_t dτ_t : ℝ} (hgain : IsFeedbackGain α β d)
    (hlam : 0 < lam) (hτ : 0 < τ_t) (hdτ : dτ_t ≤ d) :
    0 < α - β * delayResolventGain lam τ_t dτ_t := by
  have hg0_pos : 0 < delayResolventGain lam τ_t dτ_t := delayResolventGain_pos lam τ_t dτ_t
  have hg0_lt : delayResolventGain lam τ_t dτ_t < 1 :=
    delayResolventGain_lt_one hlam hτ (lt_of_le_of_lt hdτ hgain.d_lt_one)
  have habs : |β| < α := hgain.alpha_gt_abs_beta
  have hmul : β * delayResolventGain lam τ_t dτ_t ≤ |β| := calc
    β * delayResolventGain lam τ_t dτ_t ≤ |β| * delayResolventGain lam τ_t dτ_t :=
      mul_le_mul_of_nonneg_right (le_abs_self β) hg0_pos.le
    _ ≤ |β| * 1 := mul_le_mul_of_nonneg_left hg0_lt.le (abs_nonneg β)
    _ = |β| := mul_one _
  linarith

private def delayPhase (lam τ_t dτ_t ρ : ℝ) : ℝ :=
  if dτ_t = 0 then -lam * τ_t * ρ
  else lam * (τ_t / dτ_t) * Real.log (1 - dτ_t * ρ)

private lemma one_sub_mul_pos_of_mem_Icc {dτ_t ρ : ℝ} (hdτ : dτ_t < 1)
    (hρ : ρ ∈ Icc (0 : ℝ) 1) : 0 < 1 - dτ_t * ρ := by
  rcases le_or_gt 0 dτ_t with h0 | h0 <;> nlinarith [hρ.1, hρ.2]

/-- Explicit `DelayH1` solution of the transport resolvent equation
`lam • delayValueL z - delayTransportMulL τ_t dτ_t (delayDerivL z) = h` with initial trace
`delayTrace0 z = c₀` and terminal trace `c₀ * delayResolventGain + delayResolventForcing`. -/
theorem exists_delayH1_resolvent {lam τ_t dτ_t : ℝ} (hτ : 0 < τ_t) (hdτ : dτ_t < 1)
    (c₀ : ℝ) (h : DelayL2) :
    ∃ z : DelayH1,
      lam • delayValueL z - delayTransportMulL τ_t dτ_t (delayDerivL z) = h ∧
      delayTrace0 z = c₀ ∧
      delayTrace1 z =
        c₀ * delayResolventGain lam τ_t dτ_t + delayResolventForcing lam τ_t dτ_t h := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  let E : ℝ → ℝ := fun ρ ↦ Real.exp (delayPhase lam τ_t dτ_t ρ)
  let K : ℝ → ℝ := fun σ ↦
    (τ_t / (1 - dτ_t * σ)) * Real.exp (-delayPhase lam τ_t dτ_t σ) * h σ
  have hphase_cd : ContDiffOn ℝ 1 (delayPhase lam τ_t dτ_t) (Icc (0 : ℝ) 1) := by
    change ContDiffOn ℝ 1 (fun ρ ↦
      if dτ_t = 0 then -lam * τ_t * ρ
      else lam * (τ_t / dτ_t) * Real.log (1 - dτ_t * ρ)) (Icc (0 : ℝ) 1)
    split_ifs with hz
    · exact (contDiff_const.mul contDiff_id).contDiffOn
    · exact contDiffOn_const.mul ((contDiffOn_const.sub
        (contDiffOn_const.mul contDiffOn_id)).log fun _ hρ ↦
          (one_sub_mul_pos_of_mem_Icc hdτ hρ).ne')
  have hE_cd : ContDiffOn ℝ 1 E (Icc (0 : ℝ) 1) := Real.contDiff_exp.comp_contDiffOn hphase_cd
  have hE_deriv : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      HasDerivAt E ((-lam * τ_t / (1 - dτ_t * ρ)) * E ρ) ρ := by
    intro ρ hρ
    have hpos : 0 < 1 - dτ_t * ρ := one_sub_mul_pos_of_mem_Icc hdτ (Ioo_subset_Icc_self hρ)
    by_cases hz : dτ_t = 0
    · have hEq : E = fun r : ℝ ↦ Real.exp (-lam * τ_t * r) := funext fun r ↦ by
        simp [E, delayPhase, hz]
      rw [hEq]
      exact ((hasDerivAt_id ρ).const_mul (-lam * τ_t)).exp.congr_deriv (by simp [hz, mul_comm])
    · have hEq : E = fun r : ℝ ↦ Real.exp (lam * (τ_t / dτ_t) * Real.log (1 - dτ_t * r)) :=
        funext fun r ↦ by simp [E, delayPhase, hz]
      rw [hEq]
      have hlin : HasDerivAt (fun r : ℝ ↦ 1 - dτ_t * r) (-dτ_t) ρ :=
        ((hasDerivAt_const ρ (1 : ℝ)).sub ((hasDerivAt_id ρ).const_mul dτ_t)).congr_deriv (by ring)
      refine ((hlin.log hpos.ne').const_mul (lam * (τ_t / dτ_t))).exp.congr_deriv ?_
      have hcoeff : lam * (τ_t / dτ_t) * (-dτ_t / (1 - dτ_t * ρ)) =
          -lam * τ_t / (1 - dτ_t * ρ) := by field_simp [hz, hpos.ne']
      rw [hcoeff, mul_comm]
  have hw_cont : ContinuousOn
      (fun σ : ℝ ↦ (τ_t / (1 - dτ_t * σ)) * Real.exp (-delayPhase lam τ_t dτ_t σ))
      (Icc (0 : ℝ) 1) :=
    (continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun _ hσ ↦ (one_sub_mul_pos_of_mem_Icc hdτ hσ).ne').mul
      (Real.continuous_exp.comp_continuousOn hphase_cd.continuousOn.neg)
  have hK_memLp : MemLp K 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
    refine MemLp.mono' ((Lp.memLp h).norm.const_smul (max C 0))
      ((hw_cont.mono Ioo_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioo).mul
        (Lp.aestronglyMeasurable h)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
    simp only [K, Pi.smul_apply, smul_eq_mul]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((hC σ (Ioo_subset_Icc_self hσ)).trans (le_max_left _ _)) (norm_nonneg _)
  have hK_int : IntervalIntegrable K volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h01).2 (hK_memLp.integrable one_le_two)
  let P : ℝ → ℝ := fun ρ ↦ c₀ + ∫ σ in (0 : ℝ)..ρ, K σ
  let zf : ℝ → ℝ := fun ρ ↦ E ρ * P ρ
  have hP_ac : AbsolutelyContinuousOnInterval P 0 1 :=
    ((LipschitzWith.const c₀).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hK_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
  have hzf_ac : AbsolutelyContinuousOnInterval zf 0 1 :=
    (uIcc_of_le h01 ▸ hE_cd).absolutelyContinuousOnInterval.mul hP_ac
  let zf_d : ℝ → ℝ := fun ρ ↦ (τ_t / (1 - dτ_t * ρ)) * (h ρ - lam * zf ρ)
  have hzf_deriv_ae : deriv zf =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] zf_d := by
    change ∀ᵐ ρ ∂volume.restrict (Ioo (0 : ℝ) 1), deriv zf ρ = zf_d ρ
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hK_int.ae_hasDerivAt_integral] with ρ hρ hρIoo
    have hpos : 0 < 1 - dτ_t * ρ := one_sub_mul_pos_of_mem_Icc hdτ (Ioo_subset_Icc_self hρIoo)
    have hmem : ρ ∈ uIcc (0 : ℝ) 1 := uIcc_of_le h01 ▸ Ioo_subset_Icc_self hρIoo
    have hPd : HasDerivAt P (K ρ) ρ := (hρ hmem 0 left_mem_uIcc).const_add c₀
    have hzf_hd : HasDerivAt zf ((-lam * τ_t / (1 - dτ_t * ρ)) * E ρ * P ρ + E ρ * K ρ) ρ :=
      (hE_deriv ρ hρIoo).mul hPd
    rw [hzf_hd.deriv]
    have hexp_cancel : E ρ * Real.exp (-delayPhase lam τ_t dτ_t ρ) = 1 := by
      dsimp [E]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    dsimp [zf_d, zf, K]
    have hrew : E ρ * (τ_t / (1 - dτ_t * ρ) * Real.exp (-delayPhase lam τ_t dτ_t ρ) * h ρ) =
        (τ_t / (1 - dτ_t * ρ)) * h ρ * (E ρ * Real.exp (-delayPhase lam τ_t dτ_t ρ)) := by ring
    rw [hrew, hexp_cancel]
    field_simp [hpos.ne']; ring
  have hzf_d_memLp : MemLp (deriv zf) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hzf_lp : MemLp zf 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (uIcc_of_le h01 ▸ hzf_ac.continuousOn).memLp_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
    have hcoeff_cont : ContinuousOn (fun ρ : ℝ ↦ τ_t / (1 - dτ_t * ρ)) (Icc (0 : ℝ) 1) :=
      continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        fun _ hρ ↦ (one_sub_mul_pos_of_mem_Icc hdτ hρ).ne'
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcoeff_cont
    have hrhs_lp := (Lp.memLp h).sub (hzf_lp.const_mul lam)
    refine (MemLp.mono' (hrhs_lp.norm.const_smul (max C 0))
      ((hcoeff_cont.mono Ioo_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioo).mul
        hrhs_lp.aestronglyMeasurable) ?_).ae_eq hzf_deriv_ae.symm
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((hC ρ (Ioo_subset_Icc_self hρ)).trans (le_max_left _ _)) (norm_nonneg _)
  obtain ⟨z, hz_val, hz_grad⟩ := hzf_ac.exists_w1p_value_gradient_ae_eq hzf_d_memLp
  rw [← delayValueL_apply] at hz_val
  rw [← delayDerivL_apply] at hz_grad
  let zc : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨(Icc (0 : ℝ) 1).domRestrict zf, (uIcc_of_le h01 ▸ hzf_ac.continuousOn).domRestrict⟩
  have hrep : delayRepL z = zc := by
    rw [delayRepL_apply]
    refine (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one z zc).2 ?_
    rw [← delayValueL_apply]
    filter_upwards [hz_val, ae_restrict_mem measurableSet_Ioo] with ρ hρ hmem
    rw [hρ]
    change zf ρ = zf (projIcc (0 : ℝ) 1 h01 ρ).1
    rw [projIcc_of_mem h01 (Ioo_subset_Icc_self hmem)]
  refine ⟨z, Lp.ext ?_, ?_, ?_⟩
  · filter_upwards [
      Lp.coeFn_sub (lam • delayValueL z) (delayTransportMulL τ_t dτ_t (delayDerivL z)),
      Lp.coeFn_smul lam (delayValueL z), delayTransportMulL_ae τ_t dτ_t (delayDerivL z),
      hz_val, hz_grad, hzf_deriv_ae, ae_restrict_mem measurableSet_Ioo]
      with ρ hsub hsm htr hv hg hd hρIoo
    have hpos : 0 < 1 - dτ_t * ρ := one_sub_mul_pos_of_mem_Icc hdτ (Ioo_subset_Icc_self hρIoo)
    change (lam • delayValueL z - delayTransportMulL τ_t dτ_t (delayDerivL z)) ρ = h ρ
    rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, htr, hv, hg.trans hd]
    dsimp [zf_d]; field_simp [hτ.ne', hpos.ne']; ring
  · rw [delayTrace0_apply, hrep]
    change E 0 * (c₀ + ∫ σ in (0 : ℝ)..0, K σ) = c₀
    have hE0 : E 0 = 1 := by simp [E, delayPhase]
    rw [hE0, intervalIntegral.integral_same, add_zero, one_mul]
  · rw [delayTrace1_apply, hrep]
    change E 1 * (c₀ + ∫ σ in (0 : ℝ)..1, K σ) =
      c₀ * delayResolventGain lam τ_t dτ_t + delayResolventForcing lam τ_t dτ_t h
    have hE1 : E 1 = delayResolventGain lam τ_t dτ_t := by
      dsimp [E, delayPhase]; rw [delayResolventGain_def]; split_ifs <;> simp only [mul_one]
    rw [mul_add, mul_comm (E 1) c₀, hE1]
    congr 1
    rw [← hE1, delayResolventForcing_def]
    simp only [E, delayPhase, K]
    split_ifs with hz
    · subst hz
      have hint_eq : (∫ σ in (0 : ℝ)..1,
          (τ_t / (1 - 0 * σ)) * Real.exp (-(-lam * τ_t * σ)) * h σ) =
          τ_t * ∫ σ in (0 : ℝ)..1, Real.exp (lam * τ_t * σ) * h σ := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring_nf
      rw [hint_eq]; ring_nf
    · rw [mul_one]
      congr 1
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Quadratic boundary homogenization lift `ψ(x) = (x (x - L) / L) c_b ∈ H³(0, L) ∩ H₀¹(0, L)`
satisfying `ψ_x(L) = c_b` and `ψ_{xxx} = 0`. -/
private lemma exists_quadratic_homogenizer {L : ℝ} (hL : 0 < L) (c_b : ℝ) :
    ∃ ψ : SpatialH3 L,
      h3ToH1L ψ ∈ SpatialH01Submodule L ∧
      h3DerivTraceL hL ψ = c_b ∧
      h3Deriv3L2L ψ = 0 := by
  let p₀ : ℝ → ℝ := fun x ↦ (x * (x - L) / L) * c_b
  let p₁ : ℝ → ℝ := fun x ↦ ((2 * x - L) / L) * c_b
  let p₂ : ℝ → ℝ := fun _ ↦ (2 / L) * c_b
  have hp₀_cont : ContinuousOn p₀ (Icc (0 : ℝ) L) := by dsimp [p₀]; fun_prop
  have hp₁_cont : ContinuousOn p₁ (Icc (0 : ℝ) L) := by dsimp [p₁]; fun_prop
  have hp₂_cont : ContinuousOn p₂ (Icc (0 : ℝ) L) := continuousOn_const
  have hd₁ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ p₀ p₁ 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hp₀_cont.mono Ioo_subset_Icc_self |>.locallyIntegrableOn measurableSet_Ioo)
      (hp₁_cont.mono Ioo_subset_Icc_self |>.locallyIntegrableOn measurableSet_Ioo) fun x _ ↦ ?_
    have hd : HasDerivAt p₀ (p₁ x) x :=
      ((((hasDerivAt_id x).mul ((hasDerivAt_id x).sub (hasDerivAt_const x L))).div_const L
        ).mul_const c_b).congr_deriv (by dsimp [p₁]; ring)
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hd.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hd₂ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ p₁ p₂ 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hp₁_cont.mono Ioo_subset_Icc_self |>.locallyIntegrableOn measurableSet_Ioo)
      (hp₂_cont.mono Ioo_subset_Icc_self |>.locallyIntegrableOn measurableSet_Ioo) fun x _ ↦ ?_
    have hd : HasDerivAt p₁ (p₂ x) x :=
      (((((hasDerivAt_id x).const_mul (2 : ℝ)).sub (hasDerivAt_const x L)).div_const L
        ).mul_const c_b).congr_deriv (by dsimp [p₂]; ring)
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hd.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  obtain ⟨ψ, hψ0, hψ1, _, _, _, hψ_d3⟩ :=
    exists_spatialH3_of_weakLineDeriv hL hp₀_cont hp₁_cont hp₂_cont (memLp_const 0) hd₁ hd₂
      (TauCeti.hasWeakLineDerivOn_const _)
  refine ⟨ψ, (h3ToH1L_mem_h01_iff hL ψ).mpr ⟨?_, ?_⟩, ?_, Lp.ext ?_⟩
  · rw [h3Trace0_apply hL ψ, hψ0 ⟨0, left_mem_Icc.mpr hL.le⟩]; simp [p₀]
  · rw [h3TraceL_apply hL ψ, hψ0 ⟨L, right_mem_Icc.mpr hL.le⟩]; simp [p₀]
  · rw [h3DerivTraceL_apply hL ψ, hψ1 ⟨L, right_mem_Icc.mpr hL.le⟩]
    dsimp [p₁]; field_simp [hL.ne']; ring
  · filter_upwards [hψ_d3, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))] with x hx hz
    rw [hx, hz, Pi.zero_apply]

/-- Surjectivity of `λ • id - kdvDelayOp hL α β τ_t dτ_t` on `PhaseSpace L` for `0 < L`,
`IsFeedbackGain α β d`, `0 < τ_t`, `dτ_t ≤ d`, and every `λ > 0`. -/
theorem surjective_sub_kdvDelayOp {L α β d τ_t dτ_t lam : ℝ} (hL : 0 < L)
    (hgain : IsFeedbackGain α β d) (hτ : 0 < τ_t) (hdτ : dτ_t ≤ d) (hlam : 0 < lam) :
    Function.Surjective (fun u : (kdvDelayOp hL α β τ_t dτ_t).domain ↦
      lam • (u : PhaseSpace L) - kdvDelayOp hL α β τ_t dτ_t u) := by
  intro f
  have hdτ_lt : dτ_t < 1 := lt_of_le_of_lt hdτ hgain.d_lt_one
  let g₀ : ℝ := delayResolventGain lam τ_t dτ_t
  let g_h : ℝ := delayResolventForcing lam τ_t dτ_t f.snd
  let αHat : ℝ := α - β * g₀
  have hαHat : 0 < αHat := effectiveDamping_pos hgain hlam hτ hdτ
  obtain ⟨ψ, hψ_h01, hψ_dL, hψ_d3⟩ := exists_quadratic_homogenizer hL (β * g_h)
  let fHat : PairL2 L := WithLp.toLp 2 (f.fst.fst - h3Deriv1L2L ψ, f.fst.snd - lam • h3ValueL ψ)
  obtain ⟨wHat, hwHat_eq⟩ := surjective_sub_kdvDampedOp hL hlam hαHat.le fHat
  dsimp only at hwHat_eq
  have hwHat_dom : (wHat : PairL2 L) ∈ kdvDampedDomain hL αHat := by
    rw [← kdvDampedOp_domain]; exact wHat.2
  obtain ⟨η, ωHat, hη_val, hωHat_val, hη_h01, hωHat_h01, hη_d0, hωHat_bc⟩ :=
    (mem_kdvDampedDomain_iff hL αHat wHat.1).mp hwHat_dom
  rw [kdvDampedOp_apply_of_lift hL αHat wHat η ωHat hη_val hωHat_val] at hwHat_eq
  have hpde1_hat : lam • h3ValueL η + h3Deriv1L2L ωHat + h3Deriv3L2L ωHat =
      f.fst.fst - h3Deriv1L2L ψ := by
    have h1 := congrArg (fun p : PairL2 L ↦ p.fst) hwHat_eq
    change lam • wHat.1.fst - (-h3Deriv1L2L ωHat - h3Deriv3L2L ωHat) =
      f.fst.fst - h3Deriv1L2L ψ at h1
    rw [← hη_val] at h1; rw [← h1]; abel
  have hpde2_hat : lam • h3ValueL ωHat + h3Deriv1L2L η + h3Deriv3L2L η =
      f.fst.snd - lam • h3ValueL ψ := by
    have h2 := congrArg (fun p : PairL2 L ↦ p.snd) hwHat_eq
    change lam • wHat.1.snd - (-h3Deriv1L2L η - h3Deriv3L2L η) =
      f.fst.snd - lam • h3ValueL ψ at h2
    rw [← hωHat_val] at h2; rw [← h2]; abel
  let ω : SpatialH3 L := ωHat + ψ
  obtain ⟨z, hz_pde, hz_0, hz_1⟩ := exists_delayH1_resolvent (lam := lam) hτ hdτ_lt
    (h3DerivTraceL hL η) f.snd
  let u : PhaseSpace L :=
    WithLp.toLp 2 (WithLp.toLp 2 (h3ValueL η, h3ValueL ω), delayValueL z)
  have hu_dom : u ∈ (kdvDelayOp hL α β τ_t dτ_t).domain := by
    rw [kdvDelayOp_domain, mem_kdvDelayDomain_iff]
    refine ⟨η, ω, z, rfl, rfl, rfl, hη_h01, ?_, hη_d0, hz_0, ?_⟩
    · rw [map_add]; exact Submodule.add_mem _ hωHat_h01 hψ_h01
    · rw [map_add, hωHat_bc, hψ_dL, hz_1]; dsimp [αHat, g₀, g_h]; ring
  refine ⟨⟨u, hu_dom⟩, ?_⟩
  dsimp only
  rw [kdvDelayOp_apply_of_lift hL α β τ_t dτ_t ⟨u, hu_dom⟩ η ω z rfl rfl rfl]
  apply WithLp.ofLp_injective 2
  refine Prod.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)) ?_
  · change lam • h3ValueL η - (-h3Deriv1L2L (ωHat + ψ) - h3Deriv3L2L (ωHat + ψ)) = f.fst.fst
    have hrew : lam • h3ValueL η - (-h3Deriv1L2L (ωHat + ψ) - h3Deriv3L2L (ωHat + ψ)) =
        (lam • h3ValueL η + h3Deriv1L2L ωHat + h3Deriv3L2L ωHat) +
          h3Deriv1L2L ψ + h3Deriv3L2L ψ := by
      rw [map_add, map_add]; abel
    rw [hrew, hpde1_hat, hψ_d3]; abel
  · change lam • h3ValueL (ωHat + ψ) - (-h3Deriv1L2L η - h3Deriv3L2L η) = f.fst.snd
    have hrew : lam • h3ValueL (ωHat + ψ) - (-h3Deriv1L2L η - h3Deriv3L2L η) =
        (lam • h3ValueL ωHat + h3Deriv1L2L η + h3Deriv3L2L η) + lam • h3ValueL ψ := by
      rw [map_add, smul_add]; abel
    rw [hrew, hpde2_hat]; abel
  · exact hz_pde

end Papers.arxiv_2305_15532

end
