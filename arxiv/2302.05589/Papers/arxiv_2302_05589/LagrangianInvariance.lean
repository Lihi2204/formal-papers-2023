module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir A. Dorodnitsyn, Roman V. Kozlov,
   Sergey V. Meleshko, "Lagrangian formalism and Noether-type theorems for second-order delay
   ODEs", arXiv:2302.05589 (arXiv:2302.05589v1), https://arxiv.org/abs/2302.05589v1, DOI:
   https://doi.org/10.1088/1751-8121/ace5f6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2302_05589.DelayOperators

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Lie Point Transformation Flows and Invariance of Delay Lagrangians

One-parameter Lie point transformation flows `(t_*, u_*) = (f(t, u, a), g(t, u, a))`, prolonged
velocity transformations, reparametrization pullback of first-order delay action functionals, the
group-parameter Lie derivative of the elementary delay action, the bidirectional first Noether
invariance criterion for delay ODEs, and the `τ = 0` bridge to classical Noether point symmetries.

## Main declarations

- **One-parameter Lie point flows**: `IsPlanarLieFlowOn`, `isPlanarLieFlowOn_iff`,
  `flowTimeJacobian`, `prolongedFlowVel`, `transformedDelayJet1`, `transformedElemAction`,
  `isPlanarLieFlowOn_zero`, `isPlanarLieFlowOn_paramTrans`, `isPlanarLieFlowOn_stateTrans`,
  `isPlanarLieFlowOn_paramScale`, `isPlanarLieFlowOn_stateScale`, `isPlanarLieFlowOn_verticalShift`.
- **Delay action functional and pullback**: `delayActionFunctional`,
  `delayJet1_transformedGraph_eq`, `reparamActionIntegral_eq_pullback`,
  `continuousOn_transformedElemAction`, `integral_transformedElemAction_eq_iff_pointwise`.
- **Group-parameter Lie derivative and delay Lagrangian invariance**: `hasDerivAt_flowTimeJacobian`,
  `hasDerivAt_prolongedFlowVel`, `hasDerivAt_transformedElemAction`,
  `deriv_transformedElemAction_zero`, `transformedElemAction_eq_of_isDelayLagInvariant`,
  `integral_transformedElemAction_eq_of_isDelayLagInvariant`,
  `transformedElemAction_eq_of_constantDelay_locus`,
  `delayLagInvarianceExpr_eq_zero_of_elemAction_invariant`,
  `delayLagInvarianceExpr_eq_zero_of_subintervalAction_invariant`,
  `constantDelay_lagInvariance_iff_elemAction`, `constantDelay_lagInvariance_iff_subintervalAction`,
  `isDelayLagInvariant_iff_forall_delay_elemAction`,
  `isDelayLagInvariant_iff_elemAction_of_autonomous`.
- **Classical `τ = 0` Noether bridge and benchmarks**: `liftClassicalLag`,
  `delayLagInvarianceExpr_liftClassicalLag`, `isDelayLagInvariant_liftClassicalLag_iff`,
  `coupledDelayLag_invariance_benchmark`.

## Source correspondence

All results are proved under standard Lean axioms. Read against
`main.tex` (`arXiv:2302.05589v1`, Section 3):

- `\label{Group}`: `IsPlanarLieFlowOn`, `flowTimeJacobian`, `prolongedFlowVel`,
  `transformedDelayJet1`, `isPlanarLieFlowOn_paramTrans`, `isPlanarLieFlowOn_stateTrans`,
  `isPlanarLieFlowOn_paramScale`, `isPlanarLieFlowOn_stateScale`, `isPlanarLieFlowOn_verticalShift`.
- `\label{eq:feb09.1}`: `delayActionFunctional`, `reparamActionIntegral_eq_pullback`.
- `\label{Group1}`: `transformedElemAction`, `integral_transformedElemAction_eq_iff_pointwise`.
- `\label{thm_D1}`, `\label{Group2}`: `hasDerivAt_transformedElemAction`,
  `deriv_transformedElemAction_zero`, `transformedElemAction_eq_of_isDelayLagInvariant`,
  `integral_transformedElemAction_eq_of_isDelayLagInvariant`,
  `transformedElemAction_eq_of_constantDelay_locus`, `constantDelay_lagInvariance_iff_elemAction`,
  `constantDelay_lagInvariance_iff_subintervalAction`,
  `isDelayLagInvariant_iff_forall_delay_elemAction`,
  `isDelayLagInvariant_iff_elemAction_of_autonomous`, `delayLagInvarianceExpr_liftClassicalLag`,
  `isDelayLagInvariant_liftClassicalLag_iff`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Manifold MeasureTheory Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2302_05589

/-! ### Private calculus, interval, and Schwarz-symmetry helpers -/
section PrivateHelpers
private lemma planarTotalDeriv1_fst_eq (t u v : ℝ) :
    planarTotalDeriv1 (fun p : ℝ × ℝ ↦ p.1) t u v = 1 := by
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (t, u) :=
    hasFDerivAt_fst
  rw [planarTotalDeriv1_def, hfst.fderiv]; rfl
private lemma planarTotalDeriv1_snd_eq (t u v : ℝ) :
    planarTotalDeriv1 (fun p : ℝ × ℝ ↦ p.2) t u v = v := by
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (t, u) :=
    hasFDerivAt_snd
  rw [planarTotalDeriv1_def, hsnd.fderiv]; rfl
private lemma eq_const_on_preconnected_of_hasDerivAt_zero {I_a : Set ℝ} (hI : IsPreconnected I_a)
    {φ : ℝ → ℝ} (hd : ∀ s ∈ I_a, HasDerivAt φ 0 s) {a₀ a : ℝ} (ha₀ : a₀ ∈ I_a) (ha : a ∈ I_a) :
    φ a = φ a₀ := by
  have hsub : uIcc a₀ a ⊆ I_a := hI.ordConnected.uIcc_subset ha₀ ha
  have hnorm := (convex_uIcc a₀ a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hd s (hsub hs)).hasDerivWithinAt) (C := 0) (fun _ _ ↦ by simp)
    left_mem_uIcc right_mem_uIcc
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
private lemma continuous_delayJet1_of_contDiff_one {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (τ : ℝ) :
    Continuous (delayJet1 u τ) := by
  rw [funext (delayJet1_def u τ)]; have := hu.continuous; have := hu.continuous_deriv_one; fun_prop
private lemma continuous_planarTotalDeriv1_of_contDiff_one {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ planarTotalDeriv1 F q.1 q.2.1 q.2.2) := by
  have h1 : Continuous (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ F (q.1, q.2.1)) :=
    (hF.continuous_fderiv one_ne_zero).comp (by fun_prop)
  simpa [planarTotalDeriv1_def] using h1.clm_apply (by fun_prop)
private lemma continuous_planarTotalDeriv1_param {h : ℝ → ℝ → ℝ → ℝ}
    (hh : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ h q.1 q.2.1 q.2.2)) :
    Continuous (fun r : ℝ × ℝ × ℝ × ℝ ↦
      planarTotalDeriv1 (fun p ↦ h p.1 p.2 r.2.2.2) r.1 r.2.1 r.2.2.1) := by
  let H : (ℝ × ℝ) × ℝ → ℝ := fun z ↦ h z.1.1 z.1.2 z.2
  have hH : ContDiff ℝ 1 H := hh.comp ((contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  have hfn : (fun r : ℝ × ℝ × ℝ × ℝ ↦
      planarTotalDeriv1 (fun p ↦ h p.1 p.2 r.2.2.2) r.1 r.2.1 r.2.2.1) =
      fun r ↦ fderiv ℝ H ((r.1, r.2.1), r.2.2.2) ((1, r.2.2.1), 0) := funext fun r ↦ by
    have hinl : HasFDerivAt (fun p' : ℝ × ℝ ↦ (p', r.2.2.2))
        ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)) (r.1, r.2.1) :=
      (hasFDerivAt_id (r.1, r.2.1)).prodMk (hasFDerivAt_const r.2.2.2 (r.1, r.2.1))
    simpa [planarTotalDeriv1_def, H, Function.comp_def] using congrArg (· (1, r.2.2.1))
      ((hH.differentiable one_ne_zero ((r.1, r.2.1), r.2.2.2)).hasFDerivAt.comp
        (r.1, r.2.1) hinl).fderiv
  rw [hfn]
  have h1 : Continuous (fun r : ℝ × ℝ × ℝ × ℝ ↦ fderiv ℝ H ((r.1, r.2.1), r.2.2.2)) :=
    (hH.continuous_fderiv one_ne_zero).comp (by fun_prop)
  exact h1.clm_apply (by fun_prop)
private theorem hasDerivAt_planarTotalDeriv1_flow {f g φ : ℝ → ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    {t₀ u₀ v₀ a : ℝ} (hf : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2))
    (hg : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2))
    (hφ : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ φ q.1 q.2.1 q.2.2))
    (hW_flow : ∀ t u : ℝ, HasDerivAt (fun s ↦ φ t u s) (W (f t u a) (g t u a)) a)
    (hW_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ W p.1 p.2) (f t₀ u₀ a, g t₀ u₀ a))
    (hjac : planarTotalDeriv1 (fun p ↦ f p.1 p.2 a) t₀ u₀ v₀ ≠ 0) :
    HasDerivAt (fun s ↦ planarTotalDeriv1 (fun p ↦ φ p.1 p.2 s) t₀ u₀ v₀)
      (planarTotalDeriv1 (fun p ↦ f p.1 p.2 a) t₀ u₀ v₀ *
        planarTotalDeriv1 (fun p ↦ W p.1 p.2) (f t₀ u₀ a) (g t₀ u₀ a)
          (planarTotalDeriv1 (fun p ↦ g p.1 p.2 a) t₀ u₀ v₀ /
            planarTotalDeriv1 (fun p ↦ f p.1 p.2 a) t₀ u₀ v₀)) a := by
  let Φ : (ℝ × ℝ) × ℝ → ℝ := fun z ↦ φ z.1.1 z.1.2 z.2
  have hΦ : ContDiff ℝ 2 Φ := hφ.comp ((contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by norm_num)
  let p₀ : ℝ × ℝ := (t₀, u₀); let z₀ : (ℝ × ℝ) × ℝ := (p₀, a)
  let w₁ : (ℝ × ℝ) × ℝ := ((1, v₀), 0); let w₂ : (ℝ × ℝ) × ℝ := ((0, 0), 1)
  have hslice_p : ∀ (p : ℝ × ℝ) (s : ℝ),
      planarTotalDeriv1 (fun p' ↦ φ p'.1 p'.2 s) p.1 p.2 v₀ = fderiv ℝ Φ (p, s) w₁ := fun p s ↦ by
    have hinl : HasFDerivAt (fun p' : ℝ × ℝ ↦ (p', s))
        ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)) p :=
      (hasFDerivAt_id p).prodMk (hasFDerivAt_const s p)
    simpa [planarTotalDeriv1_def, Φ, w₁, Function.comp_def] using congrArg (· (1, v₀))
      ((hΦ1.differentiable one_ne_zero (p, s)).hasFDerivAt.comp p hinl).fderiv
  have hslice_s : ∀ p : ℝ × ℝ, fderiv ℝ Φ (p, a) w₂ = W (f p.1 p.2 a) (g p.1 p.2 a) := fun p ↦
    ((hΦ1.differentiable one_ne_zero (p, a)).hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_const a p).prodMk (hasDerivAt_id a))).unique (hW_flow p.1 p.2)
  have hΦ' : DifferentiableAt ℝ (fderiv ℝ Φ) z₀ :=
    (hΦ.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm := second_derivative_symmetric_of_eventually_of_real
    (Eventually.of_forall fun z ↦ (hΦ1.differentiable one_ne_zero z).hasFDerivAt)
    hΦ'.hasFDerivAt w₂ w₁
  have hlhs : HasDerivAt (fun s ↦ planarTotalDeriv1 (fun p ↦ φ p.1 p.2 s) t₀ u₀ v₀)
      (fderiv ℝ (fderiv ℝ Φ) z₀ w₂ w₁) a := by
    rw [funext fun s ↦ hslice_p p₀ s]
    exact ((hΦ'.hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_const a p₀).prodMk
      (hasDerivAt_id a))).clm_apply (hasDerivAt_const a w₁)).congr_deriv (by simp; rfl)
  have hrhs_p : fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ Φ (p, a) w₂) p₀ (1, v₀) =
      fderiv ℝ (fderiv ℝ Φ) z₀ w₁ w₂ := by
    have hinl : HasFDerivAt (fun p : ℝ × ℝ ↦ (p, a))
        ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)) p₀ :=
      (hasFDerivAt_id p₀).prodMk (hasFDerivAt_const a p₀)
    simpa [z₀, w₁, Function.comp_def] using congrArg (· (1, v₀))
      ((hΦ'.hasFDerivAt.comp p₀ hinl).clm_apply (hasFDerivAt_const w₂ p₀)).fderiv
  have hfa : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2 a) p₀ :=
    (hf.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).differentiable
      one_ne_zero p₀
  have hga : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ g p.1 p.2 a) p₀ :=
    (hg.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).differentiable
      one_ne_zero p₀
  set Df := planarTotalDeriv1 (fun p ↦ f p.1 p.2 a) t₀ u₀ v₀
  set Dg := planarTotalDeriv1 (fun p ↦ g p.1 p.2 a) t₀ u₀ v₀
  have hvec : (Df, Dg) = Df • ((1 : ℝ), Dg / Df) := by ext <;> simp [mul_div_cancel₀ _ hjac]
  have hW_comp : fderiv ℝ (fun p : ℝ × ℝ ↦ W (f p.1 p.2 a) (g p.1 p.2 a)) p₀ (1, v₀) =
      Df * planarTotalDeriv1 (fun p ↦ W p.1 p.2) (f t₀ u₀ a) (g t₀ u₀ a) (Dg / Df) := by
    have hc : fderiv ℝ (fun p : ℝ × ℝ ↦ W (f p.1 p.2 a) (g p.1 p.2 a)) p₀ (1, v₀) =
        fderiv ℝ (fun p : ℝ × ℝ ↦ W p.1 p.2) (f t₀ u₀ a, g t₀ u₀ a) (Df, Dg) := by
      simpa [planarTotalDeriv1_def, p₀, Df, Dg, Function.comp_def] using congrArg (· (1, v₀))
        (hW_diff.hasFDerivAt.comp p₀ (hfa.hasFDerivAt.prodMk hga.hasFDerivAt)).fderiv
    rw [hc, hvec, map_smul, smul_eq_mul]; rfl
  rw [funext hslice_s] at hrhs_p
  exact hlhs.congr_deriv (hsymm.trans (hrhs_p.symm.trans hW_comp))
private lemma continuousOn_subinterval_eq_zero_iff {c d : ℝ} (hcd : c < d) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc c d)) :
    (∀ t₁ t₂, c ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ d → ∫ t in t₁..t₂, h t = 0) ↔ (∀ t ∈ Icc c d, h t = 0) := by
  refine ⟨fun hint ↦ ?_, fun hzero t₁ t₂ ht₁ ht₁₂ ht₂ ↦ ?_⟩
  · let g : ℝ → ℝ := fun x ↦ h (max c (min d x))
    have hg : Continuous g := hh.comp_continuous (by fun_prop)
      fun x ↦ ⟨le_max_left _ _, max_le hcd.le (min_le_left _ _)⟩
    have hg_eq : ∀ x ∈ Icc c d, g x = h x := fun x hx ↦ by
      simp [g, min_eq_right hx.2, max_eq_right hx.1]
    have hIoo : Ioo c d ⊆ {t : ℝ | g t = 0} := fun t ht ↦ by
      have hev : (fun u ↦ ∫ x in c..u, g x) =ᶠ[𝓝 t] fun _ ↦ 0 :=
        eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun u hu ↦ by
          have heq : EqOn g h (uIcc c u) := by
            rw [uIcc_of_le hu.1.le]; exact fun x hx ↦ hg_eq x ⟨hx.1, hx.2.trans hu.2.le⟩
          exact (intervalIntegral.integral_congr heq).trans (hint c u le_rfl hu.1.le hu.2.le)
      change g t = 0; rw [← Continuous.deriv_integral g hg c t, hev.deriv_eq, deriv_const]
    intro t ht; rw [← hg_eq t ht]
    exact closure_minimal hIoo (isClosed_eq hg continuous_const)
      (by rw [closure_Ioo hcd.ne]; exact ht)
  · have heq : EqOn h (fun _ ↦ 0) (uIcc t₁ t₂) := by
      rw [uIcc_of_le ht₁₂]; exact fun t ht ↦ hzero t ⟨ht₁.trans ht.1, ht.2.trans ht₂⟩
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
end PrivateHelpers

/-! ### 1. One-Parameter Lie Point Transformation Flows -/

/-- A one-parameter Lie point transformation flow `(t_*, u_*) = (f(t, u, a), g(t, u, a))` of a
planar vector field `X = ξ(t, u) ∂_t + η(t, u) ∂_u` on `I_a`. -/
def IsPlanarLieFlowOn (X : PlanarVectorField) (I_a : Set ℝ) (f g : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ t u, f t u 0 = t ∧ g t u 0 = u) ∧ ∀ a ∈ I_a, ∀ t u,
    HasDerivAt (fun s ↦ f t u s) (X.xi (f t u a) (g t u a)) a ∧
    HasDerivAt (fun s ↦ g t u s) (X.eta (f t u a) (g t u a)) a
@[simp, grind =] lemma isPlanarLieFlowOn_iff (X : PlanarVectorField) (I_a : Set ℝ)
    (f g : ℝ → ℝ → ℝ → ℝ) : IsPlanarLieFlowOn X I_a f g ↔
      (∀ t u, f t u 0 = t ∧ g t u 0 = u) ∧ ∀ a ∈ I_a, ∀ t u,
        HasDerivAt (fun s ↦ f t u s) (X.xi (f t u a) (g t u a)) a ∧
        HasDerivAt (fun s ↦ g t u s) (X.eta (f t u a) (g t u a)) a := Iff.rfl
/-- Restriction of `IsPlanarLieFlowOn` to a subset of group parameters. -/
theorem IsPlanarLieFlowOn.mono {X : PlanarVectorField} {I_a J_a : Set ℝ} {f g : ℝ → ℝ → ℝ → ℝ}
    (h : IsPlanarLieFlowOn X I_a f g) (hsub : J_a ⊆ I_a) : IsPlanarLieFlowOn X J_a f g :=
  ⟨h.1, fun a ha ↦ h.2 a (hsub ha)⟩
/-- Time-differential Jacobian `dt_*/dt = Df(t, u(t), a)` along `u`. -/
noncomputable def flowTimeJacobian (f : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t a : ℝ) : ℝ :=
  planarTotalDeriv1 (fun p ↦ f p.1 p.2 a) t (u t) (deriv u t)
/-- First-order prolonged velocity `u̇_* = Dg(t, u, v, a) / Df(t, u, v, a)`. -/
noncomputable def prolongedFlowVel (f g : ℝ → ℝ → ℝ → ℝ) (t u v a : ℝ) : ℝ :=
  planarTotalDeriv1 (fun p ↦ g p.1 p.2 a) t u v / planarTotalDeriv1 (fun p ↦ f p.1 p.2 a) t u v
/-- Transformed delay 1-jet `(t_*, t_*^-, u_*, u_*^-, u̇_*, u̇_*^-)` along `u`. -/
noncomputable def transformedDelayJet1 (f g : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (τ t a : ℝ) :
    ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (f t (u t) a, f (t - τ) (u (t - τ)) a, g t (u t) a, g (t - τ) (u (t - τ)) a,
   prolongedFlowVel f g t (u t) (deriv u t) a,
   prolongedFlowVel f g (t - τ) (u (t - τ)) (deriv u (t - τ)) a)
/-- Transformed elementary delay action `L(transformedDelayJet1 f g u τ t a) * Df(t, u(t), a)`. -/
noncomputable def transformedElemAction (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (f g : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (τ t a : ℝ) : ℝ :=
  L (transformedDelayJet1 f g u τ t a) * flowTimeJacobian f u t a

section FlowDefsAndZeroEval
variable (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (f g : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (τ t u₀ v₀ a : ℝ)
lemma flowTimeJacobian_def :
    flowTimeJacobian f u t a = planarTotalDeriv1 (fun p ↦ f p.1 p.2 a) t (u t) (deriv u t) := rfl
lemma prolongedFlowVel_def : prolongedFlowVel f g t u₀ v₀ a =
    planarTotalDeriv1 (fun p ↦ g p.1 p.2 a) t u₀ v₀ /
      planarTotalDeriv1 (fun p ↦ f p.1 p.2 a) t u₀ v₀ := rfl
lemma transformedDelayJet1_def : transformedDelayJet1 f g u τ t a =
    (f t (u t) a, f (t - τ) (u (t - τ)) a, g t (u t) a, g (t - τ) (u (t - τ)) a,
     prolongedFlowVel f g t (u t) (deriv u t) a,
     prolongedFlowVel f g (t - τ) (u (t - τ)) (deriv u (t - τ)) a) := rfl
lemma transformedElemAction_def : transformedElemAction L f g u τ t a =
    L (transformedDelayJet1 f g u τ t a) * flowTimeJacobian f u t a := rfl
@[simp] lemma transformedElemAction_zero_lag : transformedElemAction 0 f g u τ t a = 0 := by
  simp [transformedElemAction_def]
@[simp] lemma flowTimeJacobian_id : flowTimeJacobian (fun s _ _ ↦ s) u t a = 1 :=
  planarTotalDeriv1_fst_eq t (u t) (deriv u t)
@[simp] lemma prolongedFlowVel_id :
    prolongedFlowVel (fun s _ _ ↦ s) (fun _ w _ ↦ w) t u₀ v₀ a = v₀ := by
  rw [prolongedFlowVel_def, planarTotalDeriv1_snd_eq, planarTotalDeriv1_fst_eq, div_one]
@[simp] lemma transformedDelayJet1_id :
    transformedDelayJet1 (fun s _ _ ↦ s) (fun _ w _ ↦ w) u τ t a = delayJet1 u τ t := by
  simp [transformedDelayJet1_def, delayJet1_def]
@[simp] lemma transformedElemAction_id :
    transformedElemAction L (fun s _ _ ↦ s) (fun _ w _ ↦ w) u τ t a = L (delayJet1 u τ t) := by
  simp [transformedElemAction_def]
end FlowDefsAndZeroEval

section FlowZeroIdentity
variable {f g : ℝ → ℝ → ℝ → ℝ}
@[simp] lemma flowTimeJacobian_zero_of_id (hf0 : ∀ s w, f s w 0 = s) (u : ℝ → ℝ) (t : ℝ) :
    flowTimeJacobian f u t 0 = 1 := by
  rw [flowTimeJacobian_def, show (fun p : ℝ × ℝ ↦ f p.1 p.2 0) = Prod.fst from
    funext fun p ↦ hf0 p.1 p.2, planarTotalDeriv1_fst_eq]
@[simp] lemma prolongedFlowVel_zero_of_id (hf0 : ∀ s w, f s w 0 = s) (hg0 : ∀ s w, g s w 0 = w)
    (t u₀ v₀ : ℝ) : prolongedFlowVel f g t u₀ v₀ 0 = v₀ := by
  rw [prolongedFlowVel_def,
    show (fun p : ℝ × ℝ ↦ f p.1 p.2 0) = Prod.fst from funext fun p ↦ hf0 p.1 p.2,
    show (fun p : ℝ × ℝ ↦ g p.1 p.2 0) = Prod.snd from funext fun p ↦ hg0 p.1 p.2,
    planarTotalDeriv1_snd_eq, planarTotalDeriv1_fst_eq, div_one]
@[simp] lemma transformedDelayJet1_zero_of_id (hf0 : ∀ s w, f s w 0 = s)
    (hg0 : ∀ s w, g s w 0 = w) (u : ℝ → ℝ) (τ t : ℝ) :
    transformedDelayJet1 f g u τ t 0 = delayJet1 u τ t := by
  rw [transformedDelayJet1_def, delayJet1_def, hf0, hf0, hg0, hg0,
    prolongedFlowVel_zero_of_id hf0 hg0, prolongedFlowVel_zero_of_id hf0 hg0]
@[simp] lemma transformedElemAction_zero_of_id (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (hf0 : ∀ s w, f s w 0 = s) (hg0 : ∀ s w, g s w 0 = w) (u : ℝ → ℝ) (τ t : ℝ) :
    transformedElemAction L f g u τ t 0 = L (delayJet1 u τ t) := by
  rw [transformedElemAction_def, transformedDelayJet1_zero_of_id hf0 hg0,
    flowTimeJacobian_zero_of_id hf0, mul_one]
/-- Chain rule differentiating `s ↦ f s (u s) a` along a differentiable curve `u`. -/
theorem hasDerivAt_flowTime {u : ℝ → ℝ} {t a : ℝ}
    (hf : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2 a) (t, u t)) (hu : DifferentiableAt ℝ u t) :
    HasDerivAt (fun s ↦ f s (u s) a) (flowTimeJacobian f u t a) t :=
  hasDerivAt_comp_planarCurve hf hu
end FlowZeroIdentity

section ConcreteLieFlows
variable (I_a : Set ℝ)
/-- The identity flow `(t, u)` integrates `0` on `I_a`. -/
theorem isPlanarLieFlowOn_zero : IsPlanarLieFlowOn 0 I_a (fun t _ _ ↦ t) (fun _ u _ ↦ u) :=
  ⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun a _ t u ↦ ⟨hasDerivAt_const a t, hasDerivAt_const a u⟩⟩
/-- Time translation `(t + a, u)` integrates `PlanarVectorField.paramTrans` (`∂_t`) on `I_a`. -/
theorem isPlanarLieFlowOn_paramTrans :
    IsPlanarLieFlowOn PlanarVectorField.paramTrans I_a (fun t _ a ↦ t + a) (fun _ u _ ↦ u) :=
  ⟨fun t _ ↦ ⟨add_zero t, rfl⟩,
   fun a _ t u ↦ ⟨(hasDerivAt_id a).const_add t, hasDerivAt_const a u⟩⟩
/-- State translation `(t, u + a)` integrates `PlanarVectorField.stateTrans` (`∂_u`) on `I_a`. -/
theorem isPlanarLieFlowOn_stateTrans :
    IsPlanarLieFlowOn PlanarVectorField.stateTrans I_a (fun t _ _ ↦ t) (fun _ u a ↦ u + a) :=
  ⟨fun _ u ↦ ⟨rfl, add_zero u⟩,
   fun a _ t u ↦ ⟨hasDerivAt_const a t, (hasDerivAt_id a).const_add u⟩⟩
/-- Time scaling `(e^a t, u)` integrates `PlanarVectorField.paramScale` (`t ∂_t`) on `I_a`. -/
theorem isPlanarLieFlowOn_paramScale :
    IsPlanarLieFlowOn PlanarVectorField.paramScale I_a
      (fun t _ a ↦ Real.exp a * t) (fun _ u _ ↦ u) :=
  ⟨fun _ _ ↦ ⟨by simp, rfl⟩,
   fun a _ t u ↦ ⟨(Real.hasDerivAt_exp a).mul_const t, hasDerivAt_const a u⟩⟩
/-- State scaling `(t, e^a u)` integrates `PlanarVectorField.stateScale` (`u ∂_u`) on `I_a`. -/
theorem isPlanarLieFlowOn_stateScale :
    IsPlanarLieFlowOn PlanarVectorField.stateScale I_a
      (fun t _ _ ↦ t) (fun _ u a ↦ Real.exp a * u) :=
  ⟨fun _ _ ↦ ⟨rfl, by simp⟩,
   fun a _ t u ↦ ⟨hasDerivAt_const a t, (Real.hasDerivAt_exp a).mul_const u⟩⟩
/-- Vertical shift `(t, u + a h(t))` integrates `PlanarVectorField.vertical (fun t _ ↦ h t)` on
`I_a`. -/
theorem isPlanarLieFlowOn_verticalShift (h : ℝ → ℝ) :
    IsPlanarLieFlowOn (PlanarVectorField.vertical (fun t _ ↦ h t)) I_a
      (fun t _ _ ↦ t) (fun t u a ↦ u + a * h t) :=
  ⟨fun _ _ ↦ ⟨rfl, by simp⟩, fun a _ t u ↦
    ⟨hasDerivAt_const a t,
      (((hasDerivAt_id a).mul_const (h t)).const_add u).congr_deriv (by simp)⟩⟩
end ConcreteLieFlows

/-! ### 2. Delay Action Functional, Reparametrization Pullback, and `\label{Group1}` -/

/-- First-order delay action functional `∫ t in t₁..t₂, L (delayJet1 u τ t)`. -/
noncomputable def delayActionFunctional (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ)
    (u : ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ := ∫ t in t₁..t₂, L (delayJet1 u τ t)
lemma delayActionFunctional_def (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ)
    (t₁ t₂ : ℝ) : delayActionFunctional L τ u t₁ t₂ = ∫ t in t₁..t₂, L (delayJet1 u τ t) := rfl
@[simp] lemma delayActionFunctional_zero_lag (τ : ℝ) (u : ℝ → ℝ) (t₁ t₂ : ℝ) :
    delayActionFunctional 0 τ u t₁ t₂ = 0 := by simp [delayActionFunctional_def]
@[simp] lemma delayActionFunctional_same (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ)
    (u : ℝ → ℝ) (t : ℝ) : delayActionFunctional L τ u t t = 0 := by simp [delayActionFunctional_def]

/-- Pointwise identification of `delayJet1 u_star τ (f t (u t) a)` of a `C¹` transformed graph
`u_star (f r (u r) a) = g r (u r) a` with `transformedDelayJet1 f g u τ t a`. -/
theorem delayJet1_transformedGraph_eq {f g : ℝ → ℝ → ℝ → ℝ} {u u_star : ℝ → ℝ} {τ t a : ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ f p.1 p.2 a))
    (hg : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ g p.1 p.2 a))
    (hu : Differentiable ℝ u) (hu_star : Differentiable ℝ u_star)
    (hgraph : ∀ r : ℝ, u_star (f r (u r) a) = g r (u r) a)
    (hdelay : f t (u t) a - τ = f (t - τ) (u (t - τ)) a)
    (hjac : flowTimeJacobian f u t a ≠ 0) (hjac_m : flowTimeJacobian f u (t - τ) a ≠ 0) :
    delayJet1 u_star τ (f t (u t) a) = transformedDelayJet1 f g u τ t a := by
  have hvel : ∀ r : ℝ, flowTimeJacobian f u r a ≠ 0 →
      deriv u_star (f r (u r) a) = prolongedFlowVel f g r (u r) (deriv u r) a := fun r hr ↦ by
    have hdf := hasDerivAt_flowTime (hf.differentiable one_ne_zero (r, u r)) (hu r)
    have hdg : HasDerivAt (fun s ↦ g s (u s) a)
        (planarTotalDeriv1 (fun p ↦ g p.1 p.2 a) r (u r) (deriv u r)) r :=
      hasDerivAt_comp_planarCurve (hg.differentiable one_ne_zero (r, u r)) (hu r)
    have hcomp : HasDerivAt (fun s ↦ u_star (f s (u s) a))
        (deriv u_star (f r (u r) a) * flowTimeJacobian f u r a) r := by
      simpa [Function.comp_def] using (hu_star (f r (u r) a)).hasDerivAt.comp r hdf
    have heq := (hcomp.congr_of_eventuallyEq (Eventually.of_forall
      fun s ↦ (hgraph s).symm)).unique hdg
    rw [prolongedFlowVel_def, eq_div_iff (by rwa [flowTimeJacobian_def] at hr)]; exact heq
  rw [delayJet1_def, transformedDelayJet1_def, hdelay, hgraph t, hgraph (t - τ),
    hvel t hjac, hvel (t - τ) hjac_m]

/-- **Change-of-variables pullback formula.** For a continuous Lagrangian `L`, `C¹` curve `u`,
and `C¹` transformed graph `u_star` satisfying `u_star (f r (u r) a) = g r (u r) a` with
constant-delay preservation and nonvanishing `flowTimeJacobian` at `t` and `t - τ` on `uIcc t₁
t₂`, the transformed action integral equals the pullback integral of `transformedElemAction`. -/
theorem reparamActionIntegral_eq_pullback {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ}
    {f g : ℝ → ℝ → ℝ → ℝ} {u u_star : ℝ → ℝ} {τ a t₁ t₂ : ℝ} (hL : Continuous L)
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ f p.1 p.2 a))
    (hg : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ g p.1 p.2 a))
    (hu : ContDiff ℝ 1 u) (hu_star : ContDiff ℝ 1 u_star)
    (hgraph : ∀ r : ℝ, u_star (f r (u r) a) = g r (u r) a)
    (hdelay : ∀ t ∈ uIcc t₁ t₂, f t (u t) a - τ = f (t - τ) (u (t - τ)) a)
    (hjac : ∀ t ∈ uIcc t₁ t₂, flowTimeJacobian f u t a ≠ 0)
    (hjac_m : ∀ t ∈ uIcc t₁ t₂, flowTimeJacobian f u (t - τ) a ≠ 0) :
    (∫ s in (f t₁ (u t₁) a)..(f t₂ (u t₂) a), L (delayJet1 u_star τ s)) =
      ∫ t in t₁..t₂, transformedElemAction L f g u τ t a := by
  have hdf : ∀ t ∈ uIcc t₁ t₂, HasDerivAt (fun r ↦ f r (u r) a) (flowTimeJacobian f u t a) t :=
    fun t _ ↦ hasDerivAt_flowTime (hf.differentiable one_ne_zero (t, u t))
      (hu.differentiable one_ne_zero t)
  have hdf_cont : Continuous (fun t ↦ flowTimeJacobian f u t a) := by
    rw [funext fun t ↦ flowTimeJacobian_def f u t a]
    exact (continuous_planarTotalDeriv1_of_contDiff_one hf).comp
      (continuous_id.prodMk (hu.continuous.prodMk hu.continuous_deriv_one))
  have hg_cont : Continuous (fun s ↦ L (delayJet1 u_star τ s)) :=
    hL.comp (continuous_delayJet1_of_contDiff_one hu_star τ)
  rw [← intervalIntegral.integral_comp_mul_deriv hdf hdf_cont.continuousOn hg_cont]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  simp only [Function.comp_apply, transformedElemAction_def]
  rw [delayJet1_transformedGraph_eq hf hg (hu.differentiable one_ne_zero)
    (hu_star.differentiable one_ne_zero) hgraph (hdelay t ht) (hjac t ht) (hjac_m t ht)]

/-- Continuity of `t ↦ transformedElemAction L f g u τ t a` on `s` under `C¹` regularity and
nonvanishing time Jacobians at `t` and `t - τ`. -/
theorem continuousOn_transformedElemAction {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ}
    {f g : ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ} {τ a : ℝ} {s : Set ℝ} (hL : Continuous L)
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ f p.1 p.2 a))
    (hg : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ g p.1 p.2 a)) (hu : ContDiff ℝ 1 u)
    (hjac : ∀ t ∈ s, flowTimeJacobian f u t a ≠ 0)
    (hjac_m : ∀ t ∈ s, flowTimeJacobian f u (t - τ) a ≠ 0) :
    ContinuousOn (fun t ↦ transformedElemAction L f g u τ t a) s := by
  have hj1 : Continuous (fun r : ℝ ↦ (r, u r, deriv u r)) :=
    continuous_id.prodMk (hu.continuous.prodMk hu.continuous_deriv_one)
  have htm : Continuous (fun t : ℝ ↦ t - τ) := continuous_id.sub continuous_const
  have hDf : Continuous (fun r ↦ flowTimeJacobian f u r a) := by
    rw [funext fun r ↦ flowTimeJacobian_def f u r a]
    exact (continuous_planarTotalDeriv1_of_contDiff_one hf).comp hj1
  have hDg := (continuous_planarTotalDeriv1_of_contDiff_one hg).comp hj1
  have hf_c := hf.continuous.comp (continuous_id.prodMk hu.continuous)
  have hg_c := hg.continuous.comp (continuous_id.prodMk hu.continuous)
  have hjet : ContinuousOn (fun t ↦ transformedDelayJet1 f g u τ t a) s :=
    hf_c.continuousOn.prodMk ((hf_c.comp htm).continuousOn.prodMk (hg_c.continuousOn.prodMk
      ((hg_c.comp htm).continuousOn.prodMk ((hDg.continuousOn.div hDf.continuousOn hjac).prodMk
        ((hDg.comp htm).continuousOn.div (hDf.comp htm).continuousOn hjac_m)))))
  exact (hL.comp_continuousOn hjet).mul hDf.continuousOn

/-- **Equivalence of subinterval functional invariance and pointwise elementary action
invariance.** For `a₀ + τ < b₀` and continuous integrands on `[a₀ + τ, b₀]`, subinterval action
invariance holds if and only if `transformedElemAction` equals `L (delayJet1 u τ t)` at every `t
∈ Icc (a₀ + τ) b₀`. -/
theorem integral_transformedElemAction_eq_iff_pointwise {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ}
    {f g : ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a₀ b₀ τ a : ℝ} (hab : a₀ + τ < b₀)
    (h_trans : ContinuousOn (fun t ↦ transformedElemAction L f g u τ t a) (Icc (a₀ + τ) b₀))
    (h_orig : ContinuousOn (fun t ↦ L (delayJet1 u τ t)) (Icc (a₀ + τ) b₀)) :
    (∀ t₁ t₂, a₀ + τ ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b₀ →
      (∫ t in t₁..t₂, transformedElemAction L f g u τ t a) = delayActionFunctional L τ u t₁ t₂) ↔
      (∀ t ∈ Icc (a₀ + τ) b₀, transformedElemAction L f g u τ t a = L (delayJet1 u τ t)) := by
  have hsub_iff : ∀ t₁ t₂, a₀ + τ ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b₀ →
      ((∫ t in t₁..t₂, transformedElemAction L f g u τ t a) = delayActionFunctional L τ u t₁ t₂ ↔
        (∫ t in t₁..t₂, (transformedElemAction L f g u τ t a - L (delayJet1 u τ t))) = 0) :=
    fun t₁ t₂ ht₁ ht₁₂ ht₂ ↦ by
      have hsub : uIcc t₁ t₂ ⊆ Icc (a₀ + τ) b₀ := by
        rw [uIcc_of_le ht₁₂]; exact Icc_subset_Icc ht₁ ht₂
      rw [delayActionFunctional_def, intervalIntegral.integral_sub
        (h_trans.mono hsub).intervalIntegrable (h_orig.mono hsub).intervalIntegrable, sub_eq_zero]
  have hmain := continuousOn_subinterval_eq_zero_iff hab (h_trans.sub h_orig)
  exact ⟨fun h t ht ↦ sub_eq_zero.mp (hmain.mp
      (fun t₁ t₂ h1 h12 h2 ↦ (hsub_iff t₁ t₂ h1 h12 h2).mp (h t₁ t₂ h1 h12 h2)) t ht),
    fun h t₁ t₂ h1 h12 h2 ↦ (hsub_iff t₁ t₂ h1 h12 h2).mpr
      (hmain.mpr (fun t ht ↦ sub_eq_zero.mpr (h t ht)) t₁ t₂ h1 h12 h2)⟩

/-! ### 3. Group-Parameter Lie Derivative and Delay Lagrangian Invariance -/

section PrivateSection3Helpers
private lemma exists_small_param_interval_on_Icc {I_a : Set ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hIo : IsOpen I_a) (h0 : (0 : ℝ) ∈ I_a) (hf0 : ∀ t w, f t w 0 = t)
    (hf : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2))
    {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (τ c d : ℝ) :
    ∃ J_a : Set ℝ, IsPreconnected J_a ∧ (0 : ℝ) ∈ J_a ∧ J_a ⊆ I_a ∧ J_a ∈ 𝓝 (0 : ℝ) ∧
      ∀ s ∈ J_a, ∀ t ∈ Icc c d,
        flowTimeJacobian f u t s ≠ 0 ∧ flowTimeJacobian f u (t - τ) s ≠ 0 := by
  let J1 : ℝ × ℝ → ℝ := fun p ↦ flowTimeJacobian f u p.2 p.1
  let J : ℝ × ℝ → ℝ := fun p ↦ J1 p * J1 (p.1, p.2 - τ)
  have hJ1 : Continuous J1 := (continuous_planarTotalDeriv1_param hf).comp
    (continuous_snd.prodMk ((hu.continuous.comp continuous_snd).prodMk
      ((hu.continuous_deriv_one.comp continuous_snd).prodMk continuous_fst)))
  have hU : IsOpen {p : ℝ × ℝ | J p ≠ 0} :=
    isOpen_ne_fun (hJ1.mul (hJ1.comp (by fun_prop))) continuous_const
  obtain ⟨V, _, hVo, _, h0V, hIccW, hVW⟩ := generalized_tube_lemma (isCompact_singleton (x := 0))
    (isCompact_Icc (a := c) (b := d)) hU fun ⟨r, s⟩ hp ↦ by
      have hr0 : r = 0 := mem_singleton_iff.mp hp.1
      simp [hr0, J, J1, flowTimeJacobian_zero_of_id hf0]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hIo.inter hVo) 0 ⟨h0, h0V (mem_singleton 0)⟩
  have hmem : ∀ s ∈ Ioo (-δ) δ, s ∈ I_a ∩ V := fun s hs ↦
    hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hs)
  refine ⟨Ioo (-δ) δ, isPreconnected_Ioo, ⟨by linarith, hδ⟩, fun s hs ↦ (hmem s hs).1,
    Ioo_mem_nhds (by linarith) hδ, fun s hs t ht ↦ ?_⟩
  have hne : J1 (s, t) * J1 (s, t - τ) ≠ 0 := hVW ⟨(hmem s hs).2, hIccW ht⟩
  exact ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩
private lemma isDelayLagInvariant_of_forall_ne_zero_delay {X : PlanarVectorField}
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 L)
    (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hall : ∀ τ : ℝ, τ ≠ 0 → ∀ t u₀ um v₀ vm : ℝ,
      X.delayLagInvarianceExpr L (t, t - τ, u₀, um, v₀, vm) = 0) :
    X.IsDelayLagInvariant L := by
  rw [PlanarVectorField.isDelayLagInvariant_iff]; rintro ⟨t, tm, u₀, um, v₀, vm⟩
  by_cases hne : t - tm ≠ 0
  · simpa [sub_sub_cancel] using hall (t - tm) hne t u₀ um v₀ vm
  · have htm_eq : tm = t := (sub_eq_zero.mp (not_not.mp hne)).symm; subst tm
    have hL01 : ContDiff ℝ (0 + 1 : ℕ) L := by simpa using hL
    have := (contDiff_lagPartialT hL01).continuous; have := (contDiff_lagPartialTm hL01).continuous
    have := (contDiff_lagPartialU hL01).continuous; have := (contDiff_lagPartialUm hL01).continuous
    have := (contDiff_lagPartialV hL01).continuous; have := (contDiff_lagPartialVm hL01).continuous
    have := hL.continuous; have := hxi.continuous; have := heta.continuous
    have := continuous_planarTotalDeriv1_of_contDiff_one hxi
    have := continuous_planarTotalDeriv1_of_contDiff_one heta
    have hexpr_c : Continuous (fun s ↦ X.delayLagInvarianceExpr L (t, s, u₀, um, v₀, vm)) := by
      simp_rw [PlanarVectorField.delayLagInvarianceExpr_def, PlanarVectorField.prolongDelayLag_def,
        PlanarVectorField.prolong1_def]; fun_prop
    have hseq : Tendsto (fun n : ℕ ↦ t - ((n : ℝ) + 1)⁻¹) atTop (𝓝 t) := by
      simpa only [one_div, sub_zero] using
        (tendsto_const_nhds (x := t)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_nhds_unique (hexpr_c.continuousAt.tendsto.comp hseq)
      (tendsto_const_nhds.congr fun n ↦
        (hall (((n : ℝ) + 1)⁻¹) (by positivity) t u₀ um v₀ vm).symm)
end PrivateSection3Helpers

section ProlongationDerivatives
variable {X : PlanarVectorField} {I_a : Set ℝ} {f g : ℝ → ℝ → ℝ → ℝ}
/-- Group-parameter derivative of `s ↦ flowTimeJacobian f u t s` at `a` along a `C²` Lie flow
`(f, g)` of `X` with `flowTimeJacobian f u t a ≠ 0`. -/
theorem hasDerivAt_flowTimeJacobian {u : ℝ → ℝ} {t a : ℝ}
    (hflow : IsPlanarLieFlowOn X I_a f g) (ha : a ∈ I_a)
    (hf : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2))
    (hg : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2))
    (hxi : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ X.xi p.1 p.2) (f t (u t) a, g t (u t) a))
    (hjac : flowTimeJacobian f u t a ≠ 0) :
    HasDerivAt (fun s ↦ flowTimeJacobian f u t s)
      (planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) (f t (u t) a) (g t (u t) a)
        (prolongedFlowVel f g t (u t) (deriv u t) a) * flowTimeJacobian f u t a) a :=
  (hasDerivAt_planarTotalDeriv1_flow (hf.of_le (by norm_num)) hg hf
    (fun r w ↦ (hflow.2 a ha r w).1) hxi hjac).congr_deriv (mul_comm _ _)

/-- Group-parameter derivative of `s ↦ prolongedFlowVel f g t u₀ v₀ s` at `a` along a `C²` Lie
flow `(f, g)` of `X` with nonvanishing time Jacobian at `(t, u₀, v₀, a)`. -/
theorem hasDerivAt_prolongedFlowVel {t u₀ v₀ a : ℝ}
    (hflow : IsPlanarLieFlowOn X I_a f g) (ha : a ∈ I_a)
    (hf : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2))
    (hg : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2))
    (hxi : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ X.xi p.1 p.2) (f t u₀ a, g t u₀ a))
    (heta : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ X.eta p.1 p.2) (f t u₀ a, g t u₀ a))
    (hjac : planarTotalDeriv1 (fun p ↦ f p.1 p.2 a) t u₀ v₀ ≠ 0) :
    HasDerivAt (fun s ↦ prolongedFlowVel f g t u₀ v₀ s)
      (X.prolong1 (f t u₀ a) (g t u₀ a) (prolongedFlowVel f g t u₀ v₀ a)) a := by
  have hdf := hasDerivAt_planarTotalDeriv1_flow (hf.of_le (by norm_num)) (hg.of_le (by norm_num))
    hf (fun r w ↦ (hflow.2 a ha r w).1) hxi hjac
  have hdg := hasDerivAt_planarTotalDeriv1_flow (hf.of_le (by norm_num)) (hg.of_le (by norm_num))
    hg (fun r w ↦ (hflow.2 a ha r w).2) heta hjac
  rw [funext fun s ↦ prolongedFlowVel_def f g t u₀ v₀ s]
  refine (hdg.div hdf hjac).congr_deriv ?_
  set Df := planarTotalDeriv1 (fun p ↦ f p.1 p.2 a) t u₀ v₀
  set Dg := planarTotalDeriv1 (fun p ↦ g p.1 p.2 a) t u₀ v₀; set v_star := Dg / Df
  change (Df * planarTotalDeriv1 (fun p ↦ X.eta p.1 p.2) (f t u₀ a) (g t u₀ a) v_star * Df -
      Dg * (Df * planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) (f t u₀ a) (g t u₀ a) v_star)) /
      Df ^ 2 = PlanarVectorField.prolong1 X (f t u₀ a) (g t u₀ a) v_star
  have hDg_eq : Dg = v_star * Df := (div_mul_cancel₀ _ hjac).symm
  rw [PlanarVectorField.prolong1_def, hDg_eq]; field_simp [hjac]
end ProlongationDerivatives

section SmoothFlowTheorems
variable {X : PlanarVectorField} {I_a : Set ℝ} {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ}
  {f g : ℝ → ℝ → ℝ → ℝ} (hflow : IsPlanarLieFlowOn X I_a f g) (hL : ContDiff ℝ 1 L)
  (hf : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2))
  (hg : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2))
  (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
  (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))

include hflow hL hf hg hxi heta in
/-- **Exact group-parameter Lie derivative of the transformed elementary action.** Along a `C²`
Lie flow `(f, g)` of `C¹` `X` with nonvanishing `flowTimeJacobian` at `t` and `t - τ`, `s ↦
transformedElemAction L f g u τ t s` has derivative `X.delayLagInvarianceExpr L
(transformedDelayJet1 f g u τ t a) * flowTimeJacobian f u t a` at `a`. -/
theorem hasDerivAt_transformedElemAction {u : ℝ → ℝ} {τ t a : ℝ} (ha : a ∈ I_a)
    (hjac : flowTimeJacobian f u t a ≠ 0) (hjac_m : flowTimeJacobian f u (t - τ) a ≠ 0) :
    HasDerivAt (fun s ↦ transformedElemAction L f g u τ t s)
      (X.delayLagInvarianceExpr L (transformedDelayJet1 f g u τ t a) *
        flowTimeJacobian f u t a) a := by
  let q_a := transformedDelayJet1 f g u τ t a
  have hjet := (hflow.2 a ha t (u t)).1.prodMk ((hflow.2 a ha (t - τ) (u (t - τ))).1.prodMk
    ((hflow.2 a ha t (u t)).2.prodMk ((hflow.2 a ha (t - τ) (u (t - τ))).2.prodMk
      ((hasDerivAt_prolongedFlowVel hflow ha hf hg
          (hxi.differentiable one_ne_zero _) (heta.differentiable one_ne_zero _) hjac).prodMk
        (hasDerivAt_prolongedFlowVel hflow ha hf hg
          (hxi.differentiable one_ne_zero _) (heta.differentiable one_ne_zero _) hjac_m)))))
  have hLd : DifferentiableAt ℝ L q_a := hL.differentiable one_ne_zero q_a
  have hL_comp : HasDerivAt (fun s ↦ L (transformedDelayJet1 f g u τ t s))
      (X.prolongDelayLag L q_a) a :=
    (hLd.hasFDerivAt.comp_hasDerivAt a hjet).congr_deriv (by
      rw [fderiv_delayLag_eq hLd]
      simp only [q_a, transformedDelayJet1_def, PlanarVectorField.prolongDelayLag_def]; ring)
  have hJ := hasDerivAt_flowTimeJacobian hflow ha hf (hg.of_le (by norm_num))
    (hxi.differentiable one_ne_zero _) hjac
  rw [funext fun s ↦ transformedElemAction_def L f g u τ t s]
  refine (hL_comp.mul hJ).congr_deriv ?_
  simp only [q_a, transformedDelayJet1_def, PlanarVectorField.delayLagInvarianceExpr_def]; ring

include hflow hL hf hg hxi heta in
/-- Specialization of `hasDerivAt_transformedElemAction` at `a = 0`. -/
theorem deriv_transformedElemAction_zero {u : ℝ → ℝ} {τ t : ℝ} (h0 : (0 : ℝ) ∈ I_a) :
    deriv (fun s ↦ transformedElemAction L f g u τ t s) 0 =
      X.delayLagInvarianceExpr L (delayJet1 u τ t) := by
  have hjac0 := flowTimeJacobian_zero_of_id (fun s w ↦ (hflow.1 s w).1) u t
  have hjac_m0 := flowTimeJacobian_zero_of_id (fun s w ↦ (hflow.1 s w).1) u (t - τ)
  have hd := hasDerivAt_transformedElemAction hflow hL hf hg hxi heta h0
    (by rw [hjac0]; exact one_ne_zero) (by rw [hjac_m0]; exact one_ne_zero)
  rw [transformedDelayJet1_zero_of_id (fun s w ↦ (hflow.1 s w).1) (fun s w ↦ (hflow.1 s w).2),
    hjac0, mul_one] at hd; exact hd.deriv

include hflow hL hf hg hxi heta in
/-- **First Noether theorem for delay ODEs — elementary action sufficiency.** Under
`X.IsDelayLagInvariant L`, on any preconnected `I_a` containing `0` with nonvanishing
`flowTimeJacobian` at `t` and `t - τ`, `transformedElemAction` equals `L (delayJet1 u τ t)`. -/
theorem transformedElemAction_eq_of_isDelayLagInvariant {u : ℝ → ℝ} {τ t a : ℝ}
    (hinv : X.IsDelayLagInvariant L) (hI : IsPreconnected I_a) (h0 : (0 : ℝ) ∈ I_a) (ha : a ∈ I_a)
    (hjac : ∀ s ∈ I_a, flowTimeJacobian f u t s ≠ 0)
    (hjac_m : ∀ s ∈ I_a, flowTimeJacobian f u (t - τ) s ≠ 0) :
    transformedElemAction L f g u τ t a = L (delayJet1 u τ t) := by
  have hd : ∀ s ∈ I_a, HasDerivAt (fun r ↦ transformedElemAction L f g u τ t r) 0 s := fun s hs ↦ by
    have hds := hasDerivAt_transformedElemAction hflow hL hf hg hxi heta hs
      (hjac s hs) (hjac_m s hs)
    rwa [hinv _, zero_mul] at hds
  rw [eq_const_on_preconnected_of_hasDerivAt_zero hI hd h0 ha,
    transformedElemAction_zero_of_id L (fun s w ↦ (hflow.1 s w).1) (fun s w ↦ (hflow.1 s w).2)]

include hflow hL hf hg hxi heta in
/-- **First Noether theorem for delay ODEs — subinterval functional sufficiency.** Under
`X.IsDelayLagInvariant L`, the transformed action integral on `[t₁, t₂]` equals
`delayActionFunctional L τ u t₁ t₂`. -/
theorem integral_transformedElemAction_eq_of_isDelayLagInvariant {u : ℝ → ℝ} {τ t₁ t₂ a : ℝ}
    (hinv : X.IsDelayLagInvariant L) (hI : IsPreconnected I_a) (h0 : (0 : ℝ) ∈ I_a) (ha : a ∈ I_a)
    (hjac : ∀ s ∈ I_a, ∀ t ∈ uIcc t₁ t₂, flowTimeJacobian f u t s ≠ 0)
    (hjac_m : ∀ s ∈ I_a, ∀ t ∈ uIcc t₁ t₂, flowTimeJacobian f u (t - τ) s ≠ 0) :
    (∫ t in t₁..t₂, transformedElemAction L f g u τ t a) = delayActionFunctional L τ u t₁ t₂ := by
  rw [delayActionFunctional_def]
  exact intervalIntegral.integral_congr fun t ht ↦
    transformedElemAction_eq_of_isDelayLagInvariant hflow hL hf hg hxi heta hinv hI h0 ha
      (fun s hs ↦ hjac s hs t ht) (fun s hs ↦ hjac_m s hs t ht)

include hflow hL hf hg hxi heta in
/-- **Refined constant-delay locus sufficiency.** When `X.delayLagInvarianceExpr L` vanishes on
`{q | q.2.1 = q.1 - τ}` and `(f, g)` preserves constant delay `f t (u t) s - f (t - τ) (u (t -
τ)) s = τ` on `I_a`, the elementary action is invariant. -/
theorem transformedElemAction_eq_of_constantDelay_locus {u : ℝ → ℝ} {τ t a : ℝ}
    (hlocus : ∀ r u₀ um v₀ vm : ℝ, X.delayLagInvarianceExpr L (r, r - τ, u₀, um, v₀, vm) = 0)
    (hI : IsPreconnected I_a) (h0 : (0 : ℝ) ∈ I_a) (ha : a ∈ I_a)
    (hdelay : ∀ s ∈ I_a, f t (u t) s - f (t - τ) (u (t - τ)) s = τ)
    (hjac : ∀ s ∈ I_a, flowTimeJacobian f u t s ≠ 0)
    (hjac_m : ∀ s ∈ I_a, flowTimeJacobian f u (t - τ) s ≠ 0) :
    transformedElemAction L f g u τ t a = L (delayJet1 u τ t) := by
  have hd : ∀ s ∈ I_a, HasDerivAt (fun r ↦ transformedElemAction L f g u τ t r) 0 s := fun s hs ↦ by
    have hds := hasDerivAt_transformedElemAction hflow hL hf hg hxi heta hs
      (hjac s hs) (hjac_m s hs)
    have htm : f (t - τ) (u (t - τ)) s = f t (u t) s - τ := by linarith [hdelay s hs]
    have hz : X.delayLagInvarianceExpr L (transformedDelayJet1 f g u τ t s) = 0 := by
      rw [transformedDelayJet1_def, htm]; exact hlocus _ _ _ _ _
    rwa [hz, zero_mul] at hds
  rw [eq_const_on_preconnected_of_hasDerivAt_zero hI hd h0 ha,
    transformedElemAction_zero_of_id L (fun s w ↦ (hflow.1 s w).1) (fun s w ↦ (hflow.1 s w).2)]

include hflow hL hf hg hxi heta in
/-- **First Noether theorem for delay ODEs — necessity from elementary action invariance.** For
`τ ≠ 0`, local elementary action invariance along smooth curves implies
`X.delayLagInvarianceExpr L (t, t - τ, u₀, um, v₀, vm) = 0`. -/
theorem delayLagInvarianceExpr_eq_zero_of_elemAction_invariant {τ : ℝ} (hτ : τ ≠ 0)
    (hIo : IsOpen I_a) (h0 : (0 : ℝ) ∈ I_a)
    (hinv : ∀ (u : ℝ → ℝ), ContDiff ℝ ⊤ u → ∀ (t : ℝ) (J_a : Set ℝ),
      IsPreconnected J_a → (0 : ℝ) ∈ J_a → J_a ⊆ I_a →
      (∀ s ∈ J_a, flowTimeJacobian f u t s ≠ 0 ∧ flowTimeJacobian f u (t - τ) s ≠ 0) →
      ∀ a ∈ J_a, transformedElemAction L f g u τ t a = L (delayJet1 u τ t)) :
    ∀ t u₀ um v₀ vm : ℝ, X.delayLagInvarianceExpr L (t, t - τ, u₀, um, v₀, vm) = 0 := by
  intro t u₀ um v₀ vm
  obtain ⟨u, hu, hjet⟩ := exists_contDiff_delayJet1 hτ t u₀ um v₀ vm
  obtain ⟨J_a, hJc, hJ0, hJsub, hJnhds, hJjac⟩ := exists_small_param_interval_on_Icc hIo h0
    (fun s w ↦ (hflow.1 s w).1) (hf.of_le (by norm_num)) (hu.of_le (by norm_num)) τ t t
  have hev : (fun s ↦ transformedElemAction L f g u τ t s) =ᶠ[𝓝 0]
      fun _ ↦ L (delayJet1 u τ t) := eventually_of_mem hJnhds
        (hinv u hu t J_a hJc hJ0 hJsub fun s hs ↦ hJjac s hs t ⟨le_rfl, le_rfl⟩)
  rw [← hjet, ← deriv_transformedElemAction_zero hflow hL hf hg hxi heta h0,
    hev.deriv_eq, deriv_const]

include hflow hL hf hg hxi heta in
/-- **First Noether theorem for delay ODEs — necessity from subinterval functional invariance.**
For `τ ≠ 0` and `a₀ + τ < b₀`, local subinterval action invariance on `[a₀ + τ, b₀]` along
smooth curves implies `X.delayLagInvarianceExpr L (t, t - τ, u₀, um, v₀, vm) = 0` for all `t ∈
Icc (a₀ + τ) b₀`. -/
theorem delayLagInvarianceExpr_eq_zero_of_subintervalAction_invariant {a₀ b₀ τ : ℝ}
    (hτ : τ ≠ 0) (hab : a₀ + τ < b₀) (hIo : IsOpen I_a) (h0 : (0 : ℝ) ∈ I_a)
    (hinv : ∀ (u : ℝ → ℝ), ContDiff ℝ ⊤ u → ∀ (J_a : Set ℝ),
      IsPreconnected J_a → (0 : ℝ) ∈ J_a → J_a ⊆ I_a →
      (∀ s ∈ J_a, ∀ r ∈ Icc (a₀ + τ) b₀,
        flowTimeJacobian f u r s ≠ 0 ∧ flowTimeJacobian f u (r - τ) s ≠ 0) →
      ∀ a ∈ J_a, ∀ t₁ t₂, a₀ + τ ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b₀ →
        (∫ r in t₁..t₂, transformedElemAction L f g u τ r a) = delayActionFunctional L τ u t₁ t₂) :
    ∀ t ∈ Icc (a₀ + τ) b₀, ∀ u₀ um v₀ vm : ℝ,
      X.delayLagInvarianceExpr L (t, t - τ, u₀, um, v₀, vm) = 0 := by
  intro t ht u₀ um v₀ vm
  obtain ⟨u, hu, hjet⟩ := exists_contDiff_delayJet1 hτ t u₀ um v₀ vm
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  obtain ⟨J_a, hJc, hJ0, hJsub, hJnhds, hJjac⟩ := exists_small_param_interval_on_Icc hIo h0
    (fun s w ↦ (hflow.1 s w).1) (hf.of_le (by norm_num)) hu1 τ (a₀ + τ) b₀
  have hpt : ∀ a ∈ J_a, transformedElemAction L f g u τ t a = L (delayJet1 u τ t) := fun a ha ↦ by
    have htr_c := continuousOn_transformedElemAction hL.continuous
      ((hf.of_le (by norm_num)).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))
      ((hg.of_le (by norm_num)).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))
      hu1 (fun r hr ↦ (hJjac a ha r hr).1) (fun r hr ↦ (hJjac a ha r hr).2)
    have hor_c : ContinuousOn (fun r ↦ L (delayJet1 u τ r)) (Icc (a₀ + τ) b₀) :=
      (hL.continuous.comp (continuous_delayJet1_of_contDiff_one hu1 τ)).continuousOn
    exact (integral_transformedElemAction_eq_iff_pointwise hab htr_c hor_c).mp
      (hinv u hu J_a hJc hJ0 hJsub hJjac a ha) t ht
  have hev : (fun s ↦ transformedElemAction L f g u τ t s) =ᶠ[𝓝 0]
      fun _ ↦ L (delayJet1 u τ t) := eventually_of_mem hJnhds hpt
  rw [← hjet, ← deriv_transformedElemAction_zero hflow hL hf hg hxi heta h0,
    hev.deriv_eq, deriv_const]

include hflow hL hf hg hxi heta in
/-- **Bidirectional First Noether theorem on the constant-delay locus — elementary action
form.** For `τ ≠ 0` and a constant-delay preserving `C²` flow `(f, g)` on open `I_a` containing
`0`, elementary action invariance along smooth curves is equivalent to `X.delayLagInvarianceExpr
L (t, t - τ, u₀, um, v₀, vm) = 0`. -/
theorem constantDelay_lagInvariance_iff_elemAction {τ : ℝ} (hτ : τ ≠ 0)
    (hIo : IsOpen I_a) (h0 : (0 : ℝ) ∈ I_a)
    (hdelay : ∀ s ∈ I_a, ∀ t u₀ um : ℝ, f t u₀ s - f (t - τ) um s = τ) :
    (∀ (u : ℝ → ℝ), ContDiff ℝ ⊤ u → ∀ (t : ℝ) (J_a : Set ℝ),
      IsPreconnected J_a → (0 : ℝ) ∈ J_a → J_a ⊆ I_a →
      (∀ s ∈ J_a, flowTimeJacobian f u t s ≠ 0 ∧ flowTimeJacobian f u (t - τ) s ≠ 0) →
      ∀ a ∈ J_a, transformedElemAction L f g u τ t a = L (delayJet1 u τ t)) ↔
      (∀ t u₀ um v₀ vm : ℝ, X.delayLagInvarianceExpr L (t, t - τ, u₀, um, v₀, vm) = 0) :=
  ⟨delayLagInvarianceExpr_eq_zero_of_elemAction_invariant hflow hL hf hg hxi heta hτ hIo h0,
    fun hlocus u _ t _ hJc hJ0 hJsub hJjac _ ha ↦
      transformedElemAction_eq_of_constantDelay_locus (hflow.mono hJsub) hL hf hg hxi heta
        hlocus hJc hJ0 ha (fun s hs ↦ hdelay s (hJsub hs) t (u t) (u (t - τ)))
        (fun s hs ↦ (hJjac s hs).1) (fun s hs ↦ (hJjac s hs).2)⟩

include hflow hL hf hg hxi heta in
/-- **Bidirectional First Noether theorem on the constant-delay locus — subinterval functional
form.** For `τ ≠ 0` and a constant-delay preserving `C²` flow `(f, g)` on open `I_a` containing
`0`, subinterval functional invariance along smooth curves is equivalent to
`X.delayLagInvarianceExpr L (t, t - τ, u₀, um, v₀, vm) = 0`. -/
theorem constantDelay_lagInvariance_iff_subintervalAction {τ : ℝ} (hτ : τ ≠ 0)
    (hIo : IsOpen I_a) (h0 : (0 : ℝ) ∈ I_a)
    (hdelay : ∀ s ∈ I_a, ∀ t u₀ um : ℝ, f t u₀ s - f (t - τ) um s = τ) :
    (∀ (u : ℝ → ℝ), ContDiff ℝ ⊤ u → ∀ (c d : ℝ), c < d → ∀ (J_a : Set ℝ),
      IsPreconnected J_a → (0 : ℝ) ∈ J_a → J_a ⊆ I_a →
      (∀ s ∈ J_a, ∀ r ∈ Icc c d,
        flowTimeJacobian f u r s ≠ 0 ∧ flowTimeJacobian f u (r - τ) s ≠ 0) →
      ∀ a ∈ J_a, ∀ t₁ t₂, c ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ d →
        (∫ r in t₁..t₂, transformedElemAction L f g u τ r a) = delayActionFunctional L τ u t₁ t₂) ↔
      (∀ t u₀ um v₀ vm : ℝ, X.delayLagInvarianceExpr L (t, t - τ, u₀, um, v₀, vm) = 0) :=
  ⟨fun hinv t u₀ um v₀ vm ↦
      delayLagInvarianceExpr_eq_zero_of_subintervalAction_invariant hflow hL hf hg hxi heta
        (a₀ := t - τ) (b₀ := t + 1) hτ (by rw [sub_add_cancel]; linarith) hIo h0
        (fun u hu ↦ hinv u hu (t - τ + τ) (t + 1) (by rw [sub_add_cancel]; linarith))
        t ⟨by linarith, by linarith⟩ u₀ um v₀ vm,
    fun hlocus u _ c d _ _ hJc hJ0 hJsub hJjac _ ha _ _ ht₁ ht₁₂ ht₂ ↦ by
      rw [delayActionFunctional_def]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      have hr_mem : r ∈ Icc c d := by
        rw [uIcc_of_le ht₁₂] at hr; exact ⟨ht₁.trans hr.1, hr.2.trans ht₂⟩
      exact transformedElemAction_eq_of_constantDelay_locus (hflow.mono hJsub) hL hf hg hxi heta
        hlocus hJc hJ0 ha (fun s hs ↦ hdelay s (hJsub hs) r (u r) (u (r - τ)))
        (fun s hs ↦ (hJjac s hs r hr_mem).1) (fun s hs ↦ (hJjac s hs r hr_mem).2)⟩

include hflow hL hf hg hxi heta in
/-- **Bidirectional First Noether theorem across all nonzero delays.** On open `I_a` containing
`0`, `X.IsDelayLagInvariant L` holds if and only if the elementary action is locally invariant
along smooth curves for all `τ ≠ 0`. -/
theorem isDelayLagInvariant_iff_forall_delay_elemAction (hIo : IsOpen I_a) (h0 : (0 : ℝ) ∈ I_a) :
    X.IsDelayLagInvariant L ↔
      ∀ (τ : ℝ), τ ≠ 0 → ∀ (u : ℝ → ℝ), ContDiff ℝ ⊤ u → ∀ (t : ℝ) (J_a : Set ℝ),
        IsPreconnected J_a → (0 : ℝ) ∈ J_a → J_a ⊆ I_a →
        (∀ s ∈ J_a, flowTimeJacobian f u t s ≠ 0 ∧ flowTimeJacobian f u (t - τ) s ≠ 0) →
        ∀ a ∈ J_a, transformedElemAction L f g u τ t a = L (delayJet1 u τ t) :=
  ⟨fun hinv _ _ _ _ _ _ hJc hJ0 hJsub hJjac _ ha ↦
      transformedElemAction_eq_of_isDelayLagInvariant (hflow.mono hJsub) hL hf hg hxi heta
        hinv hJc hJ0 ha (fun s hs ↦ (hJjac s hs).1) (fun s hs ↦ (hJjac s hs).2),
    fun hall ↦ isDelayLagInvariant_of_forall_ne_zero_delay hL hxi heta fun τ hτ ↦
      delayLagInvarianceExpr_eq_zero_of_elemAction_invariant hflow hL hf hg hxi heta hτ hIo h0
        (hall τ hτ)⟩

include hflow hL hf hg hxi heta in
/-- **Single-delay bidirectional First Noether theorem for `t⁻`-independent Lagrangians under
autonomous generators.** When `L` is independent of `t⁻` and `X` has `t`-independent components,
single fixed-delay (`τ ≠ 0`) elementary action invariance on open `I_a` containing `0` is
equivalent to `X.IsDelayLagInvariant L`. -/
theorem isDelayLagInvariant_iff_elemAction_of_autonomous {τ : ℝ} (hτ : τ ≠ 0)
    (hL_tm : ∀ t tm₁ tm₂ u₀ um v₀ vm : ℝ, L (t, tm₁, u₀, um, v₀, vm) = L (t, tm₂, u₀, um, v₀, vm))
    (hX_aut : ∀ t₁ t₂ w : ℝ, X.xi t₁ w = X.xi t₂ w ∧ X.eta t₁ w = X.eta t₂ w)
    (hIo : IsOpen I_a) (h0 : (0 : ℝ) ∈ I_a) :
    X.IsDelayLagInvariant L ↔
      ∀ (u : ℝ → ℝ), ContDiff ℝ ⊤ u → ∀ (t : ℝ) (J_a : Set ℝ),
        IsPreconnected J_a → (0 : ℝ) ∈ J_a → J_a ⊆ I_a →
        (∀ s ∈ J_a, flowTimeJacobian f u t s ≠ 0 ∧ flowTimeJacobian f u (t - τ) s ≠ 0) →
        ∀ a ∈ J_a, transformedElemAction L f g u τ t a = L (delayJet1 u τ t) := by
  refine ⟨fun hinv _ _ _ _ hJc hJ0 hJsub hJjac _ ha ↦
      transformedElemAction_eq_of_isDelayLagInvariant (hflow.mono hJsub) hL hf hg hxi heta
        hinv hJc hJ0 ha (fun s hs ↦ (hJjac s hs).1) (fun s hs ↦ (hJjac s hs).2), fun hinv ↦ ?_⟩
  have hlocus := delayLagInvarianceExpr_eq_zero_of_elemAction_invariant hflow hL hf hg hxi heta
    hτ hIo h0 hinv
  rw [PlanarVectorField.isDelayLagInvariant_iff]; rintro ⟨t, tm, u₀, um, v₀, vm⟩
  have hpr_aut : ∀ s₁ s₂ w z : ℝ, X.prolong1 s₁ w z = X.prolong1 s₂ w z := fun s₁ s₂ w z ↦ by
    have htd : ∀ (F : ℝ × ℝ → ℝ), Differentiable ℝ F → (∀ r₁ r₂ y, F (r₁, y) = F (r₂, y)) →
        planarTotalDeriv1 F s₁ w z = planarTotalDeriv1 F s₂ w z := fun F hFd hFa ↦ by
      rw [planarTotalDeriv1_eq (hFd (s₁, w)), planarTotalDeriv1_eq (hFd (s₂, w)),
        planarPartialT_def, planarPartialT_def, planarPartialU_def, planarPartialU_def,
        show (fun s ↦ F (s, w)) = fun _ ↦ F (0, w) from funext fun s ↦ hFa s 0 w,
        show (fun y ↦ F (s₁, y)) = fun y ↦ F (s₂, y) from funext fun y ↦ hFa s₁ s₂ y]
      simp only [deriv_const]
    rw [PlanarVectorField.prolong1_def, PlanarVectorField.prolong1_def,
      htd _ (heta.differentiable one_ne_zero) (fun r₁ r₂ y ↦ (hX_aut r₁ r₂ y).2),
      htd _ (hxi.differentiable one_ne_zero) (fun r₁ r₂ y ↦ (hX_aut r₁ r₂ y).1)]
  have hLTm : ∀ s : ℝ, lagPartialTm L (t, s, u₀, um, v₀, vm) = 0 := fun s ↦ by
    rw [lagPartialTm_def, show (fun r ↦ L (t, r, u₀, um, v₀, vm)) =
      fun _ ↦ L (t, 0, u₀, um, v₀, vm) from funext fun r ↦ hL_tm t r 0 u₀ um v₀ vm, deriv_const]
  have heq : X.delayLagInvarianceExpr L (t, tm, u₀, um, v₀, vm) =
      X.delayLagInvarianceExpr L (t, t - τ, u₀, um, v₀, vm) := by
    simp only [PlanarVectorField.delayLagInvarianceExpr_def, PlanarVectorField.prolongDelayLag_def,
      hLTm, mul_zero, add_zero, lagPartialT_def, lagPartialU_def, lagPartialUm_def,
      lagPartialV_def, lagPartialVm_def,
      congrArg (deriv · t) (funext fun r ↦ hL_tm r tm (t - τ) u₀ um v₀ vm),
      congrArg (deriv · u₀) (funext fun r ↦ hL_tm t tm (t - τ) r um v₀ vm),
      congrArg (deriv · um) (funext fun r ↦ hL_tm t tm (t - τ) u₀ r v₀ vm),
      congrArg (deriv · v₀) (funext fun r ↦ hL_tm t tm (t - τ) u₀ um r vm),
      congrArg (deriv · vm) (funext fun r ↦ hL_tm t tm (t - τ) u₀ um v₀ r),
      (hX_aut tm (t - τ) um).2, hpr_aut tm (t - τ) um vm, hL_tm t tm (t - τ) u₀ um v₀ vm]
  rw [heq, hlocus]

end SmoothFlowTheorems

/-! ### 4. Classical `τ = 0` First Noether Theorem Bridge -/

/-- Lift of a classical `m = 1` first-order Lagrangian `L₀ : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ`
to a delay Lagrangian ignoring the delayed slots `(tm, um, vm)`. -/
def liftClassicalLag (L₀ : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ)
    (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ := L₀ (q.1, (fun _ ↦ q.2.2.1), (fun _ ↦ q.2.2.2.2.1))
lemma liftClassicalLag_def (L₀ : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ) (t tm u um v vm : ℝ) :
    liftClassicalLag L₀ (t, tm, u, um, v, vm) = L₀ (t, (fun _ ↦ u), (fun _ ↦ v)) := rfl
@[simp] lemma delayActionFunctional_liftClassicalLag (L₀ : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ)
    (τ : ℝ) (u : ℝ → ℝ) (t₁ t₂ : ℝ) : delayActionFunctional (liftClassicalLag L₀) τ u t₁ t₂ =
      ∫ t in t₁..t₂, L₀ (t, (fun _ ↦ u t), (fun _ ↦ deriv u t)) := rfl
private def liftJet1CLM : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
  (ContinuousLinearMap.fst ℝ ℝ _).prod
    ((ContinuousLinearMap.pi fun _ ↦ (ContinuousLinearMap.fst ℝ ℝ _).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))).prod
      (ContinuousLinearMap.pi fun _ ↦ (ContinuousLinearMap.fst ℝ ℝ _).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
          ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))))))

/-- **Classical `τ = 0` reduction of the delay Lagrangian invariance expression.** For `L₀`
differentiable at `(t, fun _ ↦ u, fun _ ↦ v)`, `X.delayLagInvarianceExpr (liftClassicalLag L₀)
(t, tm, u, um, v, vm)` (in particular at `(t, t, u, u, v, v)`) equals the classical strict
Noether expression on `m = 1`. -/
theorem delayLagInvarianceExpr_liftClassicalLag (X : PlanarVectorField)
    {L₀ : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ} {t tm u um v vm : ℝ}
    (hL₀ : DifferentiableAt ℝ L₀ (t, (fun _ ↦ u), (fun _ ↦ v))) :
    X.delayLagInvarianceExpr (liftClassicalLag L₀) (t, tm, u, um, v, vm) =
      (PlanarVectorField.toPointVectorField X).prolong1Action L₀ t (fun _ ↦ u) (fun _ ↦ v) +
        L₀ (t, (fun _ ↦ u), (fun _ ↦ v)) *
          totalDeriv1 (fun p ↦ (PlanarVectorField.toPointVectorField X).xi p.1 p.2)
            t (fun _ ↦ u) (fun _ ↦ v) := by
  let q := (t, tm, u, um, v, vm)
  have hcomp : HasFDerivAt (liftClassicalLag L₀)
      ((fderiv ℝ L₀ (t, (fun _ ↦ u), (fun _ ↦ v))).comp liftJet1CLM) q :=
    hL₀.hasFDerivAt.comp q liftJet1CLM.hasFDerivAt
  have hact : X.prolongDelayLag (liftClassicalLag L₀) q =
      (PlanarVectorField.toPointVectorField X).prolong1Action L₀ t (fun _ ↦ u) (fun _ ↦ v) := by
    have hfd := fderiv_delayLag_eq hcomp.differentiableAt
      (X.xi t u) (X.xi tm um) (X.eta t u) (X.eta tm um) (X.prolong1 t u v) (X.prolong1 tm um vm)
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply] at hfd
    have hdir : liftJet1CLM
        (X.xi t u, X.xi tm um, X.eta t u, X.eta tm um, X.prolong1 t u v, X.prolong1 tm um vm) =
        ((PlanarVectorField.toPointVectorField X).xi t (fun _ ↦ u),
         (PlanarVectorField.toPointVectorField X).eta t (fun _ ↦ u),
         (PlanarVectorField.toPointVectorField X).prolong1Coeff t (fun _ ↦ u) (fun _ ↦ v)) := by
      ext i; · rfl
      · rw [Fin.eq_zero i]; rfl
      · rw [Fin.eq_zero i]; exact PlanarVectorField.prolong1_eq_prolong1Coeff X t u v
    rw [hdir, ← PointVectorField.prolong1Action_def] at hfd
    rw [PlanarVectorField.prolongDelayLag_def]; linarith [hfd]
  rw [PlanarVectorField.delayLagInvarianceExpr_def, hact, liftClassicalLag_def,
    planarTotalDeriv1_eq_totalDeriv1]; rfl

/-- **Equivalence between `IsDelayLagInvariant` on `liftClassicalLag L₀` and classical
`IsStrictNoetherPointSymmetryOn Set.univ`.** For differentiable `L₀`, `X.IsDelayLagInvariant
(liftClassicalLag L₀)` holds if and only if `X.toPointVectorField` is a classical strict Noether
point symmetry of `L₀` on `Set.univ`. -/
theorem isDelayLagInvariant_liftClassicalLag_iff (X : PlanarVectorField)
    {L₀ : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ} (hL₀ : Differentiable ℝ L₀) :
    X.IsDelayLagInvariant (liftClassicalLag L₀) ↔
      IsStrictNoetherPointSymmetryOn Set.univ (PlanarVectorField.toPointVectorField X) L₀ := by
  rw [PlanarVectorField.isDelayLagInvariant_iff, isStrictNoetherPointSymmetryOn_iff]
  refine ⟨fun h s x _ v ↦ ?_, fun h ⟨t, tm, u, um, v, vm⟩ ↦ ?_⟩
  · have hx : (fun _ : Fin 1 ↦ x 0) = x := funext fun i ↦ by rw [Fin.eq_zero i]
    have hv : (fun _ : Fin 1 ↦ v 0) = v := funext fun i ↦ by rw [Fin.eq_zero i]
    have h0 := h (s, s, x 0, x 0, v 0, v 0)
    rw [delayLagInvarianceExpr_liftClassicalLag X (by simpa [hx, hv] using hL₀ (s, x, v)),
      hx, hv, mul_comm (L₀ (s, x, v))] at h0; exact h0
  · rw [delayLagInvarianceExpr_liftClassicalLag X (hL₀ (t, (fun _ ↦ u), (fun _ ↦ v))),
      mul_comm (L₀ _)]
    exact h t (fun _ ↦ u) (mem_univ _) (fun _ ↦ v)

/-! ### 5. Intended-Domain Non-Vacuity Benchmark Witnesses -/

/-- **Intended-domain joint non-vacuity benchmark.** For the genuinely delay-coupled smooth
Lagrangian `L(t, tm, u, um, v, vm) = u * um - v * vm` (`∂²L/∂u∂um = 1`, `∂²L/∂v∂vm = -1`),
`PlanarVectorField.paramTrans` satisfies `IsDelayLagInvariant` and preserves
`delayActionFunctional L τ u t₁ t₂` under time shift `s ↦ u (s - a)` on `[t₁ + a, t₂ + a]`,
whereas `PlanarVectorField.stateScale` violates `IsDelayLagInvariant L` and breaks
elementary-action invariance along `(t, e^a u)`. -/
theorem coupledDelayLag_invariance_benchmark :
    let L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ :=
      fun q ↦ q.2.2.1 * q.2.2.2.1 - q.2.2.2.2.1 * q.2.2.2.2.2
    (∀ q, lagPartialUm (lagPartialU L) q = 1 ∧ lagPartialVm (lagPartialV L) q = -1) ∧
    PlanarVectorField.paramTrans.IsDelayLagInvariant L ∧
    (∀ (u : ℝ → ℝ), ContDiff ℝ 1 u → ∀ (τ a t₁ t₂ : ℝ),
      (∫ s in (t₁ + a)..(t₂ + a), L (delayJet1 (fun r ↦ u (r - a)) τ s)) =
        delayActionFunctional L τ u t₁ t₂) ∧
    ¬ PlanarVectorField.stateScale.IsDelayLagInvariant L ∧
    (transformedElemAction L (fun t _ _ ↦ t) (fun _ w a ↦ Real.exp a * w)
      (fun _ ↦ 1) 1 0 1 ≠ L (delayJet1 (fun _ ↦ 1) 1 0)) := by
  intro L
  have hL_cd : ContDiff ℝ ⊤ L := by dsimp [L]; fun_prop
  have hLU : lagPartialU L = fun q ↦ q.2.2.2.1 := funext fun ⟨_, _, u0, um, v, vm⟩ ↦ by
    rw [lagPartialU_def]
    exact (((hasDerivAt_id u0).mul_const um).sub_const (v * vm)).congr_deriv (one_mul um) |>.deriv
  have hLV : lagPartialV L = fun q ↦ -q.2.2.2.2.2 := funext fun ⟨_, _, u0, um, v, vm⟩ ↦ by
    rw [lagPartialV_def]
    exact ((hasDerivAt_const v (u0 * um)).sub ((hasDerivAt_id v).mul_const vm)).congr_deriv
      (by ring) |>.deriv
  have hinv : PlanarVectorField.paramTrans.IsDelayLagInvariant L :=
    PlanarVectorField.isDelayLagInvariant_iff _ _ |>.mpr fun ⟨_, _, _, _, _, _⟩ ↦ by
      simp [PlanarVectorField.delayLagInvarianceExpr_def, PlanarVectorField.prolongDelayLag_def,
        lagPartialT_def, lagPartialTm_def, L]
  refine ⟨fun ⟨_, _, _, um, _, vm⟩ ↦ ?_, hinv, fun u hu τ a t₁ t₂ ↦ ?_, ?_, ?_⟩
  · rw [hLU, hLV, lagPartialUm_def, lagPartialVm_def]
    exact ⟨(hasDerivAt_id um).deriv, (hasDerivAt_id vm).neg.deriv⟩
  · let f_tr : ℝ → ℝ → ℝ → ℝ := fun r _ s ↦ r + s
    have hjac_tr : ∀ (r s : ℝ), flowTimeJacobian f_tr u r s = 1 := fun r s ↦ by
      have hd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 + s) (ContinuousLinearMap.fst ℝ ℝ ℝ) (r, u r) :=
        hasFDerivAt_fst.add_const s
      rw [flowTimeJacobian_def, planarTotalDeriv1_def]; simp [f_tr, hd.fderiv]
    exact (reparamActionIntegral_eq_pullback (L := L) (f := f_tr) (g := fun _ w _ ↦ w)
      (u := u) (u_star := fun r ↦ u (r - a)) (τ := τ) (a := a) (t₁ := t₁) (t₂ := t₂)
      hL_cd.continuous (by fun_prop) contDiff_snd hu (hu.comp (by fun_prop))
      (fun r ↦ by simp [f_tr]) (fun r _ ↦ by simp [f_tr]; ring)
      (fun r _ ↦ by rw [hjac_tr]; exact one_ne_zero)
      (fun r _ ↦ by rw [hjac_tr]; exact one_ne_zero)).trans
      (integral_transformedElemAction_eq_of_isDelayLagInvariant (isPlanarLieFlowOn_paramTrans univ)
        (hL_cd.of_le le_top) (by fun_prop) (by fun_prop) contDiff_const contDiff_const hinv
        isPreconnected_univ (mem_univ 0) (mem_univ a)
        (fun s _ r _ ↦ by rw [hjac_tr]; exact one_ne_zero)
        (fun s _ r _ ↦ by rw [hjac_tr]; exact one_ne_zero))
  · rw [PlanarVectorField.isDelayLagInvariant_iff]; intro h
    have h0 := h (0, 0, 1, 1, 0, 0)
    have hLUm : lagPartialUm L (0, 0, 1, 1, 0, 0) = 1 := by rw [lagPartialUm_def]; simp [L]
    rw [PlanarVectorField.delayLagInvarianceExpr_def, PlanarVectorField.prolongDelayLag_def,
      hLU, hLUm] at h0
    simp only [PlanarVectorField.stateScale_xi, PlanarVectorField.stateScale_eta,
      PlanarVectorField.prolong1_stateScale, zero_mul, add_zero, zero_add] at h0
    have hz := planarTotalDeriv1_zero 0 1 0
    rw [show (0 : ℝ × ℝ → ℝ) = fun _ ↦ 0 from rfl] at hz
    rw [hz, mul_zero, add_zero] at h0; norm_num at h0
  · intro heq
    have hdg0 : ∀ r : ℝ,
        planarTotalDeriv1 (fun p : ℝ × ℝ ↦ Real.exp 1 * p.2) r 1 0 = 0 := fun r ↦ by
      rw [show (fun p : ℝ × ℝ ↦ Real.exp 1 * p.2) = fun p : ℝ × ℝ ↦ Real.exp 1 * Prod.snd p from
        rfl, planarTotalDeriv1_smul, planarTotalDeriv1_snd_eq, mul_zero]
    have h1 : transformedElemAction L (fun t _ _ ↦ t) (fun _ w a ↦ Real.exp a * w)
        (fun _ ↦ 1) 1 0 1 = Real.exp 1 * Real.exp 1 := by
      simp [transformedElemAction_def, transformedDelayJet1_def, prolongedFlowVel_def,
        planarTotalDeriv1_fst_eq, hdg0, L]
    have h2 : L (delayJet1 (fun _ ↦ 1) 1 0) = 1 := by simp [delayJet1_def, L]
    rw [h1, h2] at heq
    have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    nlinarith

end Papers.arxiv_2302_05589
