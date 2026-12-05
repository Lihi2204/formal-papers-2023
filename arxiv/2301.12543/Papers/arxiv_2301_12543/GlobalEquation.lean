module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Marino, Doriano Brogioli,
   "Covariant Lyapunov vectors as global solutions of a partial differential equation on the
   phase space", arXiv:2301.12543v2, https://arxiv.org/abs/2301.12543, DOI:
   https://doi.org/10.1088/1751-8121/ae1f6d. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Birkhoff.FlowErgodic.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2301_12543.FlowLieDeriv

import PaperLib.Dynamics.Birkhoff.FlowErgodic.ErgodicTheorem
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Global Lie-Derivative Equation and Ergodic Characterization of Covariant Lyapunov Fields

This module formalizes Sections 4, 5 (gauge-average invariance), and 7 (`F` as a `λ = 0` CLF) of
Massimo Marino and Doriano Brogioli, `arXiv:2301.12543v2`, under standard Lean axioms:

* **Lemma 4.2** (`\label{lemma:eq_br}`,
  `\label{eq:delta_x}`–`\label{eq:sol_cauchy}`): `clfTrajectoryRatio`, `clfExponentField`,
  `flowPullback_eq_clfTrajectoryRatio_smul`, `apply_flowOf_eq_clfTrajectoryRatio_smul`,
  `hasFlowLieDerivAt_clfExponentField`, `eq_clfExponentField_of_hasFlowLieDerivAt`,
  `clfExponentField_flowOf_eq_neg_deriv_log`, `log_clfTrajectoryRatio_eq_neg_integral`,
  `mlieBracket_eq_clfExponentField_smul`, `tendsto_timeAverage_clfExponentField_atTop`,
  `tendsto_timeAverage_clfExponentField_atBot`, `hasDerivAt_flowOf_clfExponentField_modelSpace`.
* **Lemma 4.3 & Section 5** (`\label{lemma:lie}`, gauge average `<b - 𝓛_F φ> = <b>`):
  `integral_flowScalarLieDeriv_eq_zero_of_invariant`, `integral_flowScalarLieDeriv_eq_zero`,
  `integral_flowScalarLieDeriv_eq_zero_of_compactSpace`, `average_gauge_transformed_eq`.
* **Two-sided Birkhoff helper**: `isErgodicSemiflow_flowOf_neg`,
  `exists_isFlowInvariant_tendsto_timeAverage`.
* **Propositions 4.4 & 4.5 and Section 7**:
  `clfExponentField_normalizeVectorField`, `prop_global_equation_average_normalized`,
  `prop_global_equation_average`, `prop_global_equation_average_of_integrable`,
  `prop_clf_of_global_equation`, `integrable_log_norm_of_bdd`,
  `exists_isCovariantLyapunovField_self_zero`,
  `exists_isCovariantLyapunovField_self_zero_of_compactSpace`.

## Formalization notes

On noncompact manifolds in `arXiv:2301.12543v2`, exchanging `d/dt|_{t=0}` with `∫_X dμ` in
`\label{lemma:lie}` requires `Integrable (𝓛_F c) μ` (proved unconditionally on compact `X` in
`integral_flowScalarLieDeriv_eq_zero_of_compactSpace`), and passing from `<c>` to `<b>` in
`\label{prop:1}` and `\label{prop:alt:def}` requires integrability of `b` (or `c`) and
`𝓛_F (ln ‖v‖)`; see `Papers/arxiv_2301_12543/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2301_12543

open Bundle Filter Function MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-! ### 1. Canonical exponent field and trajectory proportionality (Section 4) -/

section ExponentFieldDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [RiemannianBundle (TangentSpace I : X → Type _)]

variable (I) in
/-- Trajectory norm-ratio factor `a(t) = ‖v(φ_t x₀)‖ / ‖d(φ_t)_{x₀} (v x₀)‖` comparing `v` along
the trajectory of `x₀` to the linearized-flow pushforward of `v x₀`. -/
noncomputable def clfTrajectoryRatio (F v : (x : X) → TangentSpace I x) (x₀ : X) (t : ℝ) : ℝ :=
  ‖v (TauCeti.flowOf F t x₀)‖ / ‖mfderiv I I (TauCeti.flowOf F t) x₀ (v x₀)‖

variable (I) in
theorem clfTrajectoryRatio_def (F v : (x : X) → TangentSpace I x) (x₀ : X) :
    clfTrajectoryRatio I F v x₀ = fun t : ℝ ↦
      ‖v (TauCeti.flowOf F t x₀)‖ / ‖mfderiv I I (TauCeti.flowOf F t) x₀ (v x₀)‖ := by rfl

variable (I) in
@[simp, grind =]
theorem clfTrajectoryRatio_apply (F v : (x : X) → TangentSpace I x) (x₀ : X) (t : ℝ) :
    clfTrajectoryRatio I F v x₀ t =
      ‖v (TauCeti.flowOf F t x₀)‖ / ‖mfderiv I I (TauCeti.flowOf F t) x₀ (v x₀)‖ := by rfl

theorem clfTrajectoryRatio_zero {F v : (x : X) → TangentSpace I x} {x₀ : X} (hv : v x₀ ≠ 0) :
    clfTrajectoryRatio I F v x₀ 0 = 1 := by
  rw [clfTrajectoryRatio_apply, show TauCeti.flowOf F 0 = id from funext (TauCeti.flowOf_zero F),
    mfderiv_id, ContinuousLinearMap.id_apply, id_eq, div_self (norm_ne_zero_iff.mpr hv)]

variable (I) in
/-- Canonical scalar field `b(x) = -d/ds|_{s=0} (‖v(φ_s x)‖ / ‖d(φ_s)_x (v x)‖)` in the global
Lie-derivative equation `𝓛_F v + b v = 0` of a covariant Lyapunov field `v`. -/
noncomputable def clfExponentField (F v : (x : X) → TangentSpace I x) (x : X) : ℝ :=
  -deriv (clfTrajectoryRatio I F v x) 0

variable (I) in
theorem clfExponentField_def (F v : (x : X) → TangentSpace I x) :
    clfExponentField I F v = fun x : X ↦
      -deriv (fun s : ℝ ↦ ‖v (TauCeti.flowOf F s x)‖ /
        ‖mfderiv I I (TauCeti.flowOf F s) x (v x)‖) 0 := by rfl

variable (I) in
@[simp, grind =]
theorem clfExponentField_apply (F v : (x : X) → TangentSpace I x) (x : X) :
    clfExponentField I F v x =
      -deriv (fun s : ℝ ↦ ‖v (TauCeti.flowOf F s x)‖ /
        ‖mfderiv I I (TauCeti.flowOf F s) x (v x)‖) 0 := by rfl

end ExponentFieldDefs

section TrajectoryEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [T2Space X] [BoundarylessManifold I X]
  [RiemannianBundle (TangentSpace I : X → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : X → Type _)]

omit [RiemannianBundle (TangentSpace I : X → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : X → Type _)] in
/-- Pushforward inverse identity `d(φ_t)_x ((φ_t^* v)_x) = v(φ_t x)` for a complete `C¹` flow. -/
theorem mfderiv_flowOf_flowPullback {F v : (x : X) → TangentSpace I x}
    (hF : CMDiff 1 (T% F)) (hcomp : TauCeti.IsCompleteVectorField F) (t : ℝ) (x : X) :
    mfderiv I I (TauCeti.flowOf F t) x (flowPullback I F t x v) = v (TauCeti.flowOf F t x) := by
  let _ : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by simp)
  rw [flowPullback_apply]
  let y := TauCeti.flowOf F t x
  have hyx : TauCeti.flowOf F (-t) y = x :=
    TauCeti.flowOf_neg_flowOf hF (hcomp.mem_flowDomain t x)
  have h1 := mfderiv_flowOf_apply_mfderiv_flowOf_neg hF hcomp t y (v y)
  refine (tangentSpaceCastModel I y).injective ?_
  have hpt : tangentSpaceCastModel I (TauCeti.flowOf F t (TauCeti.flowOf F (-t) y))
        (mfderiv I I (TauCeti.flowOf F t) (TauCeti.flowOf F (-t) y)
          (mfderiv I I (TauCeti.flowOf F (-t)) y (v y))) =
      tangentSpaceCastModel I y (mfderiv I I (TauCeti.flowOf F t) x
        (mfderiv I I (TauCeti.flowOf F (-t)) y (v y))) := by
    revert h1; generalize hq : TauCeti.flowOf F (-t) y = q
    rw [hq] at hyx; subst hyx; intro _; rfl
  exact hpt.symm.trans h1

omit [RiemannianBundle (TangentSpace I : X → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : X → Type _)] in
private lemma contMDiff_uncurry_flowOf {n : ℕ∞} (hn : 1 ≤ n)
    {F : (x : X) → TangentSpace I x} (hF : CMDiff n (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I n (Function.uncurry (TauCeti.flowOf F)) := by
  let _ : IsManifold I n X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  rw [← contMDiffOn_univ, ← hcomp.flowDomain_eq_univ]
  exact TauCeti.contMDiffOn_flowOf hn hF

omit [RiemannianBundle (TangentSpace I : X → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : X → Type _)] in
private lemma tangentMap_uncurry_flowOf_zero_fst {F : (x : X) → TangentSpace I x}
    (hF : CMDiff 2 (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    (s : ℝ) (y : X) (u : TangentSpace I y) :
    tangentMap (𝓘(ℝ, ℝ).prod I) I (Function.uncurry (TauCeti.flowOf F))
      ((equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ I X).symm
        (Bundle.zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) s, ⟨y, u⟩)) =
      ⟨TauCeti.flowOf F s y, mfderiv I I (TauCeti.flowOf F s) y u⟩ := by
  let Φ : ℝ × X → X := Function.uncurry (TauCeti.flowOf F)
  have hΦ_diff : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I Φ (s, y) :=
    ((contMDiff_uncurry_flowOf (n := 2) one_le_two hF hcomp) (s, y)).mdifferentiableAt
      (by norm_num)
  let vProd : TangentSpace (𝓘(ℝ, ℝ).prod I) (s, y) :=
    (tangentSpaceCastModel (𝓘(ℝ, ℝ).prod I) (s, y)).symm ((0 : ℝ), tangentSpaceCastModel I y u)
  have hp : (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ I X).symm
      (Bundle.zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) s, ⟨y, u⟩) = ⟨(s, y), vProd⟩ :=
    TotalSpace.ext (by simp [Bundle.zeroSection]) (by simp [vProd, Bundle.zeroSection]; rfl)
  rw [hp]; dsimp only [tangentMap]
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  exact (mfderiv_prod_eq_add_apply (v := vProd) hΦ_diff).trans
    ((congrArg (· + _) (map_zero _)).trans (zero_add _))

private lemma contDiff_norm_mfderiv_flowOf {F : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    {x₀ : X} {u : TangentSpace I x₀} (hu : u ≠ 0) :
    ContDiff ℝ 1 (fun t : ℝ ↦ ‖mfderiv I I (TauCeti.flowOf F t) x₀ u‖) := by
  let _ : IsManifold I (1 + 1) X := IsManifold.of_le (n := ∞) (by simp)
  have _ : ContMDiffVectorBundle 1 E (TangentSpace I : X → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (Function.uncurry (TauCeti.flowOf F)) :=
    contMDiff_uncurry_flowOf (n := 2) one_le_two (hF.of_le (by simp)) hcomp
  have hzero : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent 1
      (Bundle.zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)
  have hsec : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I).tangent 1 (fun t : ℝ ↦
      (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ I X).symm
        (Bundle.zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) t,
          (⟨x₀, u⟩ : TangentBundle I X))) :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := I) (M' := X)).comp
      (hzero.prodMk contMDiff_const)
  have hpush : ContMDiff 𝓘(ℝ, ℝ) I.tangent 1 (fun t : ℝ ↦
      (⟨TauCeti.flowOf F t x₀, mfderiv I I (TauCeti.flowOf F t) x₀ u⟩ : TangentBundle I X)) :=
    ((hΦ.contMDiff_tangentMap (m := 1) (by norm_num)).comp hsec).congr fun t ↦
      (tangentMap_uncurry_flowOf_zero_fst (hF.of_le (by simp)) hcomp t x₀ u).symm
  have hsq : ContDiff ℝ 1 (fun t : ℝ ↦
      inner ℝ (mfderiv I I (TauCeti.flowOf F t) x₀ u) (mfderiv I I (TauCeti.flowOf F t) x₀ u)) :=
    contMDiff_iff_contDiff.mp (ContMDiff.inner_bundle (IM := 𝓘(ℝ, ℝ)) (IB := I) (F := E)
      (E := fun y : X ↦ TangentSpace I y) (b := fun t : ℝ ↦ TauCeti.flowOf F t x₀) hpush hpush)
  rw [show (fun t : ℝ ↦ ‖mfderiv I I (TauCeti.flowOf F t) x₀ u‖) = fun t : ℝ ↦
      Real.sqrt (inner ℝ (mfderiv I I (TauCeti.flowOf F t) x₀ u)
        (mfderiv I I (TauCeti.flowOf F t) x₀ u)) from funext fun _ ↦ norm_eq_sqrt_real_inner _]
  exact hsq.sqrt fun t ↦ by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr
      ((mfderiv_flowOf_eq_zero_iff (hF.of_le (by simp)) hcomp t x₀ u).not.mpr hu))

omit [RiemannianBundle (TangentSpace I : X → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : X → Type _)] in
private lemma continuous_flowPullback_along_domain {F v : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    {D : Set X} (hD_inv : IsFlowInvariant F D)
    (hv_cont : ContinuousOn (fun x ↦ (⟨x, v x⟩ : TangentBundle I X)) D) {x₀ : X} (hx₀ : x₀ ∈ D) :
    Continuous (fun t : ℝ ↦ flowPullback I F t x₀ v) := by
  let _ : IsManifold I (1 + 1) X := IsManifold.of_le (n := ∞) (by simp)
  have hF₁ : CMDiff 1 (T% F) := hF.of_le (by simp)
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (Function.uncurry (TauCeti.flowOf F)) :=
    contMDiff_uncurry_flowOf (n := 2) one_le_two (hF.of_le (by simp)) hcomp
  have hv_traj : Continuous (fun t : ℝ ↦
      (⟨TauCeti.flowOf F t x₀, v (TauCeti.flowOf F t x₀)⟩ : TangentBundle I X)) :=
    hv_cont.comp_continuous (hΦ.continuous.comp (continuous_id.prodMk continuous_const))
      (fun t ↦ isFlowInvariant_iff.mp hD_inv x₀ hx₀ t)
  have hzero : Continuous (fun t : ℝ ↦
      Bundle.zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) (-t)) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)
      (IB := 𝓘(ℝ, ℝ)) (n := 0)).continuous.comp continuous_neg
  have hsec : Continuous (fun t : ℝ ↦ (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ I X).symm
      (Bundle.zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) (-t),
        ⟨TauCeti.flowOf F t x₀, v (TauCeti.flowOf F t x₀)⟩)) :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := I)
      (M' := X) (n := 0)).continuous.comp (hzero.prodMk hv_traj)
  have hpush : Continuous (fun t : ℝ ↦ (⟨x₀, flowPullback I F t x₀ v⟩ : TangentBundle I X)) := by
    have mk_eq {x₁ x₂ : X} {v₁ : TangentSpace I x₁} {v₂ : TangentSpace I x₂} (hx : x₁ = x₂)
        (hv : tangentSpaceCastModel I x₁ v₁ = tangentSpaceCastModel I x₂ v₂) :
        (⟨x₁, v₁⟩ : TangentBundle I X) = ⟨x₂, v₂⟩ := by
      subst hx; obtain rfl := (tangentSpaceCastModel I x₁).injective hv; rfl
    refine ((hΦ.contMDiff_tangentMap (m := 1) (by norm_num)).continuous.comp hsec).congr
      fun t ↦ ?_
    dsimp only [Function.comp_apply]
    rw [tangentMap_uncurry_flowOf_zero_fst (hF.of_le (by simp)) hcomp (-t)]
    refine mk_eq (TauCeti.flowOf_neg_flowOf hF₁ (hcomp.mem_flowDomain t x₀)) ?_
    rw [flowPullback_apply]; rfl
  let tr := trivializationAt E (TangentSpace I) x₀
  have hx₀_base : x₀ ∈ tr.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let L : TangentSpace I x₀ ≃L[ℝ] E := tr.continuousLinearEquivAt ℝ x₀ hx₀_base
  have htr : Continuous (fun t : ℝ ↦ (tr ⟨x₀, flowPullback I F t x₀ v⟩).2) :=
    continuous_snd.comp
      (tr.continuousOn_toFun.comp_continuous hpush fun _ ↦ tr.mem_source.mpr hx₀_base)
  exact (L.symm.continuous.comp htr).congr fun t ↦ L.symm_apply_apply (flowPullback I F t x₀ v)

omit [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : X → Type _)] in
/-- Positivity of `clfTrajectoryRatio I F v x₀ t` along any trajectory in `D`. -/
theorem clfTrajectoryRatio_pos {F v : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    {D : Set X} {lam : ℝ} (hv : IsCovariantLyapunovField I F D v lam)
    {x₀ : X} (hx₀ : x₀ ∈ D) (t : ℝ) : 0 < clfTrajectoryRatio I F v x₀ t := by
  rw [clfTrajectoryRatio_apply]
  exact div_pos (hv.norm_pos (isFlowInvariant_iff.mp hv.isFlowInvariant x₀ hx₀ t))
    (norm_pos_iff.mpr ((mfderiv_flowOf_eq_zero_iff (hF.of_le (by simp)) hcomp t x₀
      (v x₀)).not.mpr (hv.ne_zero hx₀)))

/-- `C¹` regularity in time of `clfTrajectoryRatio I F v x₀` along any trajectory in `D`. -/
theorem contDiff_clfTrajectoryRatio {F v : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    {D : Set X} {lam : ℝ} (hv : IsCovariantLyapunovField I F D v lam)
    {x₀ : X} (hx₀ : x₀ ∈ D) : ContDiff ℝ 1 (clfTrajectoryRatio I F v x₀) := by
  rw [clfTrajectoryRatio_def]
  refine (hv.contDiff_norm_flowOf hx₀).div
    (contDiff_norm_mfderiv_flowOf hF hcomp (hv.ne_zero hx₀)) fun t ↦ norm_ne_zero_iff.mpr ?_
  exact (mfderiv_flowOf_eq_zero_iff (hF.of_le (by simp)) hcomp t x₀ (v x₀)).not.mpr
    (hv.ne_zero hx₀)

omit [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : X → Type _)] in
/-- Pullback proportionality identity `(φ_t^* v)_{x₀} = a(t) • v(x₀)` for a covariant Lyapunov
field `v` associated with a nondegenerate Lyapunov exponent `lam`. -/
theorem flowPullback_eq_clfTrajectoryRatio_smul {F v : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    {D : Set X} {lam : ℝ} (hv : IsCovariantLyapunovField I F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn I F D lam) {x₀ : X} (hx₀ : x₀ ∈ D) (t : ℝ) :
    flowPullback I F t x₀ v = clfTrajectoryRatio I F v x₀ t • v x₀ := by
  have hF₁ : CMDiff 1 (T% F) := hF.of_le (by simp)
  have hex (s : ℝ) : ∃ c : ℝ, flowPullback I F s x₀ v = c • v x₀ ∧
      |c| = clfTrajectoryRatio I F v x₀ s := by
    have hxs : TauCeti.flowOf F s x₀ ∈ D := isFlowInvariant_iff.mp hv.isFlowInvariant x₀ hx₀ s
    have hclv_push := (hv.isCovariantLyapunovVector hx₀).mfderiv_flowOf hF₁ hcomp s
    obtain ⟨c, hc⟩ := (isNondegenerateLyapunovExponentOn_iff.mp hnondeg).2 _ hxs _ _
      hclv_push (hv.isCovariantLyapunovVector hxs)
    have hfp : flowPullback I F s x₀ v = c • v x₀ := by
      refine (tangentSpaceCastModel I x₀).injective ?_
      have hcast : tangentSpaceCastModel I x₀ (flowPullback I F s x₀ v) =
          tangentSpaceCastModel I _ (mfderiv I I (TauCeti.flowOf F (-s)) (TauCeti.flowOf F s x₀)
            (v (TauCeti.flowOf F s x₀))) := by rw [flowPullback_apply]; rfl
      rw [hcast, hc, map_smul, map_smul, map_smul]
      exact congrArg (c • ·) (mfderiv_flowOf_neg_apply_mfderiv_flowOf hF₁ hcomp s x₀ (v x₀))
    have hn := congrArg norm hc
    rw [norm_smul, Real.norm_eq_abs] at hn
    exact ⟨c, hfp, by
      rw [clfTrajectoryRatio_apply, hn,
        mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hclv_push.ne_zero)]⟩
  let cFun : ℝ → ℝ := fun s ↦ inner ℝ (flowPullback I F s x₀ v) (v x₀) / ‖v x₀‖ ^ 2
  have hnsq : ‖v x₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hv.ne_zero hx₀))
  have hcFun_spec (s : ℝ) :
      flowPullback I F s x₀ v = cFun s • v x₀ ∧ |cFun s| = clfTrajectoryRatio I F v x₀ s := by
    obtain ⟨c, hfp, habs⟩ := hex s
    have hceq : cFun s = c := by
      dsimp only [cFun]; rw [hfp, real_inner_smul_left, real_inner_self_eq_norm_sq,
        mul_div_cancel_right₀ _ hnsq]
    exact hceq ▸ ⟨hfp, habs⟩
  have hcFun_cont : Continuous cFun :=
    (Continuous.inner (continuous_flowPullback_along_domain hF hcomp hv.isFlowInvariant
      hv.continuousOn hx₀) continuous_const).div_const _
  have hcFun_zero : cFun 0 = 1 := by
    dsimp only [cFun]; rw [flowPullback_zero, real_inner_self_eq_norm_sq, div_self hnsq]
  have hcFun_ne (s : ℝ) : cFun s ≠ 0 :=
    abs_ne_zero.mp ((hcFun_spec s).2 ▸ (clfTrajectoryRatio_pos hF hcomp hv hx₀ s).ne')
  have hcFun_pos (s : ℝ) : 0 < cFun s := by
    by_contra hle
    have hlt : cFun s < 0 := lt_of_le_of_ne (not_lt.mp hle) (hcFun_ne s)
    obtain ⟨r, -, hr0⟩ := isPreconnected_univ.intermediate_value (mem_univ s) (mem_univ 0)
      hcFun_cont.continuousOn ⟨hlt.le, hcFun_zero ▸ zero_le_one⟩
    exact hcFun_ne r hr0
  rw [← (abs_of_pos (hcFun_pos t)).symm.trans (hcFun_spec t).2]
  exact (hcFun_spec t).1

omit [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : X → Type _)] in
/-- Forward proportionality identity `v(φ_t x₀) = a(t) • d(φ_t)_{x₀}(v x₀)` along any trajectory
in `D` for a covariant Lyapunov field associated with a nondegenerate exponent. -/
theorem apply_flowOf_eq_clfTrajectoryRatio_smul {F v : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    {D : Set X} {lam : ℝ} (hv : IsCovariantLyapunovField I F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn I F D lam) {x₀ : X} (hx₀ : x₀ ∈ D) (t : ℝ) :
    v (TauCeti.flowOf F t x₀) =
      clfTrajectoryRatio I F v x₀ t • mfderiv I I (TauCeti.flowOf F t) x₀ (v x₀) := by
  rw [← mfderiv_flowOf_flowPullback (v := v) (hF.of_le (by simp)) hcomp t x₀,
    flowPullback_eq_clfTrajectoryRatio_smul hF hcomp hv hnondeg hx₀ t, map_smul]

/-- Global Lie-derivative PDE `(𝓛_F v)_x = -clfExponentField I F v x • v x` on `D`. -/
theorem hasFlowLieDerivAt_clfExponentField {F v : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    {D : Set X} {lam : ℝ} (hv : IsCovariantLyapunovField I F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn I F D lam) {x : X} (hx : x ∈ D) :
    HasFlowLieDerivAt I F v x (-clfExponentField I F v x • v x) := by
  rw [hasFlowLieDerivAt_iff]
  have hd : HasDerivAt (fun s : ℝ ↦ clfTrajectoryRatio I F v x s • v x)
      (-clfExponentField I F v x • v x) 0 := by
    rw [clfExponentField_apply, neg_neg, ← clfTrajectoryRatio_def]
    exact ((contDiff_clfTrajectoryRatio hF hcomp hv hx).differentiable one_ne_zero 0
      ).hasDerivAt.smul_const (v x)
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
    flowPullback_eq_clfTrajectoryRatio_smul hF hcomp hv hnondeg hx s)

/-- Existential form of the global Lie-derivative PDE on `D`. -/
theorem exists_hasFlowLieDerivAt_of_isCovariantLyapunovField {F v : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    {D : Set X} {lam : ℝ} (hv : IsCovariantLyapunovField I F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn I F D lam) :
    ∃ b : X → ℝ, ∀ x ∈ D, HasFlowLieDerivAt I F v x (-b x • v x) :=
  ⟨clfExponentField I F v, fun _ hx ↦ hasFlowLieDerivAt_clfExponentField hF hcomp hv hnondeg hx⟩

/-- Uniqueness of `b(x)` in `(𝓛_F v)_x = -b(x) v(x)` at `x ∈ D` for a covariant Lyapunov field. -/
theorem eq_clfExponentField_of_hasFlowLieDerivAt {F v : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    {D : Set X} {lam : ℝ} (hv : IsCovariantLyapunovField I F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn I F D lam)
    {b : X → ℝ} {x : X} (hx : x ∈ D) (hb : HasFlowLieDerivAt I F v x (-b x • v x)) :
    b x = clfExponentField I F v x :=
  neg_injective (smul_left_injective ℝ (hv.ne_zero hx)
    (hb.unique (hasFlowLieDerivAt_clfExponentField hF hcomp hv hnondeg hx)))

/-- Logarithmic-derivative formula `b(φ_t x₀) = -d/dt (ln a(t))` along any trajectory in `D`. -/
theorem clfExponentField_flowOf_eq_neg_deriv_log {F v : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    {D : Set X} {lam : ℝ} (hv : IsCovariantLyapunovField I F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn I F D lam) {x₀ : X} (hx₀ : x₀ ∈ D) (t : ℝ) :
    clfExponentField I F v (TauCeti.flowOf F t x₀) =
      -deriv (fun s : ℝ ↦ Real.log (clfTrajectoryRatio I F v x₀ s)) t := by
  let a := clfTrajectoryRatio I F v x₀
  have ha_diff : DifferentiableAt ℝ a t :=
    (contDiff_clfTrajectoryRatio hF hcomp hv hx₀).differentiable one_ne_zero t
  have ha_pos : 0 < a t := clfTrajectoryRatio_pos hF hcomp hv hx₀ t
  have hxt : TauCeti.flowOf F t x₀ ∈ D := isFlowInvariant_iff.mp hv.isFlowInvariant x₀ hx₀ t
  let κ := tangentSpaceCastModel I x₀
  have hpull_κ : HasDerivAt (fun s : ℝ ↦ κ (flowPullback I F s x₀ v))
      ((-clfExponentField I F v (TauCeti.flowOf F t x₀) * a t) • κ (v x₀)) t := by
    refine (κ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((hasFlowLieDerivAt_clfExponentField hF hcomp hv hnondeg hxt).hasDerivAt_flowPullback
        (hF.of_le (by simp)) hcomp)).congr_deriv ?_
    change κ _ = _
    have hcast : κ (mfderiv I I (TauCeti.flowOf F (-t)) (TauCeti.flowOf F t x₀)
          (-clfExponentField I F v (TauCeti.flowOf F t x₀) • v (TauCeti.flowOf F t x₀))) =
        -clfExponentField I F v (TauCeti.flowOf F t x₀) • κ (flowPullback I F t x₀ v) := by
      rw [map_smul, flowPullback_apply]; rfl
    rw [hcast, flowPullback_eq_clfTrajectoryRatio_smul hF hcomp hv hnondeg hx₀ t, map_smul,
      smul_smul]
  have had_κ : HasDerivAt (fun s : ℝ ↦ κ (flowPullback I F s x₀ v)) (deriv a t • κ (v x₀)) t :=
    (ha_diff.hasDerivAt.smul_const (κ (v x₀))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        dsimp only
        rw [flowPullback_eq_clfTrajectoryRatio_smul hF hcomp hv hnondeg hx₀ s, map_smul])
  have hκ_ne : κ (v x₀) ≠ 0 := fun h0 ↦ hv.ne_zero hx₀ (κ.injective (h0.trans (map_zero κ).symm))
  have hscal : -clfExponentField I F v (TauCeti.flowOf F t x₀) * a t = deriv a t :=
    smul_left_injective ℝ hκ_ne (hpull_κ.unique had_κ)
  rw [(ha_diff.hasDerivAt.log ha_pos.ne').deriv, ← hscal, mul_div_cancel_right₀ _ ha_pos.ne',
    neg_neg]

/-- Cauchy integral identity `ln a(t) = -∫_0^t b(φ_s x₀) ds` along any trajectory in `D`. -/
theorem log_clfTrajectoryRatio_eq_neg_integral {F v : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    {D : Set X} {lam : ℝ} (hv : IsCovariantLyapunovField I F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn I F D lam) {x₀ : X} (hx₀ : x₀ ∈ D) (t : ℝ) :
    Real.log (clfTrajectoryRatio I F v x₀ t) =
      -∫ s in (0 : ℝ)..t, clfExponentField I F v (TauCeti.flowOf F s x₀) := by
  let g : ℝ → ℝ := fun s ↦ Real.log (clfTrajectoryRatio I F v x₀ s)
  have hg_c1 : ContDiff ℝ 1 g := (contDiff_clfTrajectoryRatio hF hcomp hv hx₀).log fun s ↦
    (clfTrajectoryRatio_pos hF hcomp hv hx₀ s).ne'
  simp_rw [fun s ↦ clfExponentField_flowOf_eq_neg_deriv_log hF hcomp hv hnondeg hx₀ s,
    intervalIntegral.integral_neg, neg_neg]
  rw [intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ hg_c1.differentiable one_ne_zero s)
    ((hg_c1.continuous_deriv le_rfl).intervalIntegrable 0 t)]
  dsimp only [g]; rw [clfTrajectoryRatio_zero (hv.ne_zero hx₀), Real.log_one, sub_zero]

/-- Lie-bracket commutator form `[v, F]_x = b(x) v(x)` at `x ∈ D` when `v` is differentiable
at `x`. -/
theorem mlieBracket_eq_clfExponentField_smul {F v : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    {D : Set X} {lam : ℝ} (hv : IsCovariantLyapunovField I F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn I F D lam)
    {x : X} (hx : x ∈ D) (hv_diff : MDiffAt (T% v) x) :
    VectorField.mlieBracket I v F x = clfExponentField I F v x • v x :=
  (hasFlowLieDerivAt_commutator_iff (hF.of_le (by simp)) hv_diff).mp
    (hasFlowLieDerivAt_clfExponentField hF hcomp hv hnondeg hx)

private lemma tendsto_timeAverage_clfExponentField_of_abs_atTop {l : Filter ℝ}
    (hl : Tendsto (fun t : ℝ ↦ |t|) l atTop) {F v : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    {D : Set X} {lam : ℝ} (hv : IsCovariantLyapunovField I F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn I F D lam) {x₀ : X} (hx₀ : x₀ ∈ D)
    (hclv : Tendsto (fun t : ℝ ↦ Real.log ‖mfderiv I I (TauCeti.flowOf F t) x₀ (v x₀)‖ / t)
      l (𝓝 lam))
    {m M : ℝ} (hm : 0 < m)
    (hbdd : ∀ t : ℝ, m ≤ ‖v (TauCeti.flowOf F t x₀)‖ ∧ ‖v (TauCeti.flowOf F t x₀)‖ ≤ M) :
    Tendsto (fun t : ℝ ↦
      (∫ s in (0 : ℝ)..t, clfExponentField I F v (TauCeti.flowOf F s x₀)) / t) l (𝓝 lam) := by
  have hlog_v : Tendsto (fun t : ℝ ↦ Real.log ‖v (TauCeti.flowOf F t x₀)‖ / t) l (𝓝 0) := by
    refine squeeze_zero_norm (fun t ↦ ?_)
      ((tendsto_const_nhds (x := max |Real.log m| |Real.log M|)).div_atTop hl)
    have hlo := Real.log_le_log hm (hbdd t).1
    have hhi := Real.log_le_log (hm.trans_le (hbdd t).1) (hbdd t).2
    rw [Real.norm_eq_abs, abs_div]
    exact div_le_div_of_nonneg_right (abs_le.mpr
      ⟨by linarith [neg_abs_le (Real.log m), le_max_left |Real.log m| |Real.log M|],
        by linarith [le_abs_self (Real.log M), le_max_right |Real.log m| |Real.log M|]⟩)
      (abs_nonneg t)
  refine (sub_zero lam ▸ hclv.sub hlog_v).congr fun t ↦ ?_
  have hsol := log_clfTrajectoryRatio_eq_neg_integral hF hcomp hv hnondeg hx₀ t
  have hvn_ne := (hv.norm_pos (isFlowInvariant_iff.mp hv.isFlowInvariant x₀ hx₀ t)).ne'
  have hmn_ne : ‖mfderiv I I (TauCeti.flowOf F t) x₀ (v x₀)‖ ≠ 0 := norm_ne_zero_iff.mpr
    ((mfderiv_flowOf_eq_zero_iff (hF.of_le (by simp)) hcomp t x₀ (v x₀)).not.mpr (hv.ne_zero hx₀))
  rw [clfTrajectoryRatio_apply, Real.log_div hvn_ne hmn_ne] at hsol
  rw [show (∫ s in (0 : ℝ)..t, clfExponentField I F v (TauCeti.flowOf F s x₀)) =
    Real.log ‖mfderiv I I (TauCeti.flowOf F t) x₀ (v x₀)‖ -
      Real.log ‖v (TauCeti.flowOf F t x₀)‖ by linarith, sub_div]

/-- Forward trajectory time average of `clfExponentField I F v` equals `lam` when `‖v‖` is bounded
above and away from zero along the trajectory. -/
theorem tendsto_timeAverage_clfExponentField_atTop {F v : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    {D : Set X} {lam : ℝ} (hv : IsCovariantLyapunovField I F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn I F D lam)
    {x₀ : X} (hx₀ : x₀ ∈ D) {m M : ℝ} (hm : 0 < m)
    (hbdd : ∀ t : ℝ, m ≤ ‖v (TauCeti.flowOf F t x₀)‖ ∧ ‖v (TauCeti.flowOf F t x₀)‖ ≤ M) :
    Tendsto (fun t : ℝ ↦
      (∫ s in (0 : ℝ)..t, clfExponentField I F v (TauCeti.flowOf F s x₀)) / t) atTop (𝓝 lam) :=
  tendsto_timeAverage_clfExponentField_of_abs_atTop tendsto_abs_atTop_atTop hF hcomp hv hnondeg
    hx₀ (hv.isCovariantLyapunovVector hx₀).tendsto_atTop hm hbdd

/-- Backward trajectory time average of `clfExponentField I F v` equals `lam` when `‖v‖` is
bounded above and away from zero along the trajectory. -/
theorem tendsto_timeAverage_clfExponentField_atBot {F v : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    {D : Set X} {lam : ℝ} (hv : IsCovariantLyapunovField I F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn I F D lam)
    {x₀ : X} (hx₀ : x₀ ∈ D) {m M : ℝ} (hm : 0 < m)
    (hbdd : ∀ t : ℝ, m ≤ ‖v (TauCeti.flowOf F t x₀)‖ ∧ ‖v (TauCeti.flowOf F t x₀)‖ ≤ M) :
    Tendsto (fun t : ℝ ↦
      (∫ s in (0 : ℝ)..t, clfExponentField I F v (TauCeti.flowOf F s x₀)) / t) atBot (𝓝 lam) :=
  tendsto_timeAverage_clfExponentField_of_abs_atTop tendsto_abs_atBot_atTop hF hcomp hv hnondeg
    hx₀ (hv.isCovariantLyapunovVector hx₀).tendsto_atBot hm hbdd

end TrajectoryEquation

section NormedSpaceTrajectoryODE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Normed-space trajectory ODE `d/dt v(φ_t x₀) = DF_{φ_t x₀}(v(φ_t x₀)) - b(φ_t x₀) v(φ_t x₀)`
for a covariant Lyapunov field on `I = 𝓘(ℝ, E)`. -/
theorem hasDerivAt_flowOf_clfExponentField_modelSpace
    {F v : (x : E) → TangentSpace 𝓘(ℝ, E) x}
    (hF : CMDiff ∞ (T% F)) (hcomp : TauCeti.IsCompleteVectorField (I := 𝓘(ℝ, E)) F)
    {D : Set E} {lam : ℝ} (hv : IsCovariantLyapunovField 𝓘(ℝ, E) F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn 𝓘(ℝ, E) F D lam)
    {x₀ : E} (hx₀ : x₀ ∈ D) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (v (TauCeti.flowOf (I := 𝓘(ℝ, E)) F s x₀) : E))
      (fderiv ℝ F (TauCeti.flowOf (I := 𝓘(ℝ, E)) F t x₀)
          (v (TauCeti.flowOf (I := 𝓘(ℝ, E)) F t x₀)) -
        clfExponentField 𝓘(ℝ, E) F v (TauCeti.flowOf (I := 𝓘(ℝ, E)) F t x₀) •
          NormedSpace.fromTangentSpace (TauCeti.flowOf (I := 𝓘(ℝ, E)) F t x₀)
            (v (TauCeti.flowOf (I := 𝓘(ℝ, E)) F t x₀))) t := by
  have hxt := isFlowInvariant_iff.mp hv.isFlowInvariant x₀ hx₀ t
  have hmod := (hasFlowLieDerivAt_modelSpace_iff (hF.of_le (by simp)) hcomp).mp
    (hasFlowLieDerivAt_clfExponentField hF hcomp hv hnondeg hxt)
  exact hmod.congr_deriv (by rw [map_smul, neg_smul, ← sub_eq_add_neg])

end NormedSpaceTrajectoryODE

/-! ### 2. Zero phase-space integral of scalar Lie derivatives and gauge averages -/

section ScalarLieDerivIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  [T2Space X] [BoundarylessManifold I X] [MeasurableSpace X] [BorelSpace X]

private lemma measurable_uncurry_flowOf {F : (x : X) → TangentSpace I x}
    (hF : CMDiff 1 (T% F)) (hcomp : TauCeti.IsCompleteVectorField F) :
    Measurable (Function.uncurry (TauCeti.flowOf F)) := by
  have hcont : ContMDiff (𝓘(ℝ, ℝ).prod I) I 1 (Function.uncurry (TauCeti.flowOf F)) := by
    rw [← contMDiffOn_univ, ← hcomp.flowDomain_eq_univ]
    exact TauCeti.contMDiffOn_flowOf le_rfl hF
  exact hcont.continuous.measurable

omit [CompleteSpace E] [IsManifold I 1 X] [T2Space X] [BoundarylessManifold I X] [BorelSpace X] in
private lemma integral_comp_flowOf_eq {μ : Measure X} {F : (x : X) → TangentSpace I x}
    {t : ℝ} (hmp : MeasurePreserving (TauCeti.flowOf F t) μ μ)
    {g : X → ℝ} (hg : AEStronglyMeasurable g μ) :
    ∫ x, g (TauCeti.flowOf F t x) ∂μ = ∫ x, g x ∂μ := by
  have hmap : Measure.map (TauCeti.flowOf F t) μ = μ := hmp.map_eq
  rw [← integral_map hmp.measurable.aemeasurable (by rwa [hmap]), hmap]

/-- Vanishing phase-space integral `∫_X (𝓛_F c) dμ = 0` for a flow-invariant `σ`-finite measure
`μ` when `c` is differentiable along trajectories on `D` (`μ Dᶜ = 0`) and `c, 𝓛_F c ∈ L¹(μ)`. -/
theorem integral_flowScalarLieDeriv_eq_zero_of_invariant {μ : Measure X} [SigmaFinite μ]
    {F : (x : X) → TangentSpace I x} (hF : CMDiff 1 (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F)
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    {D : Set X} (hD_null : μ Dᶜ = 0) {c : X → ℝ}
    (hc_traj : ∀ x ∈ D, Differentiable ℝ (fun t : ℝ ↦ c (TauCeti.flowOf F t x)))
    (hc_int : Integrable c μ) (hLc_int : Integrable (flowScalarLieDeriv F c) μ) :
    ∫ x, flowScalarLieDeriv F c x ∂μ = 0 := by
  let φ := TauCeti.flowOf F
  let L := flowScalarLieDeriv F c
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have _ : Fact (volume (Icc (0 : ℝ) 1) < ⊤) := ⟨measure_Icc_lt_top⟩
  have hφ_meas : Measurable (Function.uncurry φ) := measurable_uncurry_flowOf hF hcomp
  have hG_meas : AEStronglyMeasurable (fun p : ℝ × X ↦ L (φ p.1 p.2)) (ν.prod μ) := by
    obtain ⟨Z, hZ_sub, hZ_meas, hZ_zero⟩ :=
      exists_measurable_superset_of_null (ae_iff.mp hLc_int.aestronglyMeasurable.ae_eq_mk.symm)
    refine (hLc_int.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
      hφ_meas).aestronglyMeasurable.congr ?_
    have hnull : (ν.prod μ) ((Function.uncurry φ) ⁻¹' Z) = 0 := by
      rw [Measure.prod_apply (hφ_meas hZ_meas)]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left (hφ_meas hZ_meas))).mpr
        (Eventually.of_forall fun t ↦ ?_)
      change μ (φ t ⁻¹' Z) = 0
      rw [(hmp t).measure_preimage hZ_meas.nullMeasurableSet, hZ_zero]
    exact ae_iff.mpr (measure_mono_null (fun _ hp ↦ hZ_sub hp) hnull)
  have hG_int : Integrable (fun p : ℝ × X ↦ L (φ p.1 p.2)) (ν.prod μ) :=
    (integrable_prod_iff hG_meas).mpr
      ⟨Eventually.of_forall fun t ↦ (hmp t).integrable_comp_of_integrable hLc_int,
        (integrable_const (∫ y, ‖L y‖ ∂μ)).congr (Eventually.of_forall fun t ↦
          (integral_comp_flowOf_eq (hmp t) hLc_int.norm.aestronglyMeasurable).symm)⟩
  have hrhs : ∫ t, (∫ x, L (φ t x) ∂μ) ∂ν = ∫ x, L x ∂μ := by
    simp_rw [show ∀ t : ℝ, ∫ x, L (φ t x) ∂μ = ∫ x, L x ∂μ from fun t ↦
      integral_comp_flowOf_eq (hmp t) hLc_int.aestronglyMeasurable]
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  have hlhs : ∫ x, (∫ t, L (φ t x) ∂ν) ∂μ = 0 := by
    have hae_ftc : ∀ᵐ x ∂μ, ∫ t, L (φ t x) ∂ν = c (φ 1 x) - c x := by
      filter_upwards [mem_ae_iff.mpr hD_null, hG_int.prod_left_ae] with x hxD hx_int
      let g : ℝ → ℝ := fun t ↦ c (φ t x)
      have hderiv (t : ℝ) : L (φ t x) = deriv g t :=
        ((hasFlowScalarLieDerivAt_flowOf_iff hF hcomp).mpr (hc_traj x hxD t).hasDerivAt
          ).flowScalarLieDeriv_eq
      have hg_int : IntervalIntegrable (deriv g) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
          (hx_int.congr (Eventually.of_forall hderiv))
      change ∫ t in Icc (0 : ℝ) 1, L (φ t x) = c (φ 1 x) - c x
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      simp_rw [hderiv]
      rw [intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ hc_traj x hxD t) hg_int]
      dsimp only [g, φ]; rw [TauCeti.flowOf_zero]
    rw [integral_congr_ae hae_ftc, integral_sub (f := fun x ↦ c (φ 1 x)) (g := c)
      ((hmp 1).integrable_comp_of_integrable hc_int) hc_int,
      integral_comp_flowOf_eq (hmp 1) hc_int.aestronglyMeasurable, sub_self]
  exact hrhs.symm.trans ((integral_integral_swap (f := fun t x ↦ L (φ t x)) hG_int).trans hlhs)

/-- Vanishing phase-space integral `∫_X (𝓛_F c) dμ = 0` for differentiable `c ∈ L¹(μ)` with
`𝓛_F c ∈ L¹(μ)`. -/
theorem integral_flowScalarLieDeriv_eq_zero {μ : Measure X} [SigmaFinite μ]
    {F : (x : X) → TangentSpace I x} (hF : CMDiff 1 (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F)
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ) {c : X → ℝ}
    (hc_diff : MDifferentiable I 𝓘(ℝ) c) (hc_int : Integrable c μ)
    (hLc_int : Integrable (flowScalarLieDeriv F c) μ) :
    ∫ x, flowScalarLieDeriv F c x ∂μ = 0 :=
  integral_flowScalarLieDeriv_eq_zero_of_invariant hF hcomp hmp (by simp : μ (univ : Set X)ᶜ = 0)
    (fun x _ t ↦ (TauCeti.hasDerivAt_comp_flowOf hF (hcomp.mem_flowDomain t x)
      (hc_diff (TauCeti.flowOf F t x))).differentiableAt) hc_int hLc_int

/-- On a compact manifold with finite invariant measure `μ`, every `C¹` scalar function `c` has
`μ`-integrable Lie derivative `𝓛_F c` with zero integral. -/
theorem integral_flowScalarLieDeriv_eq_zero_of_compactSpace [CompactSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {F : (x : X) → TangentSpace I x} (hF : CMDiff 1 (T% F))
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ) {c : X → ℝ} (hc : CMDiff 1 c) :
    Integrable (flowScalarLieDeriv F c) μ ∧ ∫ x, flowScalarLieDeriv F c x ∂μ = 0 := by
  have hcomp := TauCeti.isCompleteVectorField_of_compactSpace hF
  have int_of_cont {g : X → ℝ} (hg : Continuous g) : Integrable g μ := by
    obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hg.norm.continuousOn
    exact Integrable.of_bound hg.aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ hC (mem_image_of_mem _ (mem_univ x)))
  have hLc_cont : Continuous (flowScalarLieDeriv F c) := by
    have htmap : ContMDiff I 𝓘(ℝ).tangent 0 (fun x : X ↦ tangentMap I 𝓘(ℝ) c ⟨x, F x⟩) :=
      (hc.contMDiff_tangentMap (m := 0) (by norm_num)).comp (hF.of_le zero_le_one)
    refine ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).continuous).comp
      htmap.continuous).congr fun x ↦ ?_
    rw [Function.comp_apply, tangentBundleModelSpaceHomeomorph_coe, tangentMap,
      flowScalarLieDeriv_eq_mvfderiv hF (hc.mdifferentiable one_ne_zero x)]; rfl
  exact ⟨int_of_cont hLc_cont, integral_flowScalarLieDeriv_eq_zero hF hcomp hmp
    (hc.mdifferentiable one_ne_zero) (int_of_cont hc.continuous) (int_of_cont hLc_cont)⟩

/-- Gauge invariance `<b'> = <b>` under `b' = b - 𝓛_F φ` on a full-measure domain `D` when `b`,
`φ`, and `𝓛_F φ` are `μ`-integrable. -/
theorem average_gauge_transformed_eq {μ : Measure X} [SigmaFinite μ]
    {F : (x : X) → TangentSpace I x} (hF : CMDiff 1 (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F)
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    {D : Set X} (hD_null : μ Dᶜ = 0) {b b' φ : X → ℝ}
    (hb'_eq : ∀ x ∈ D, b' x = b x - flowScalarLieDeriv F φ x)
    (hφ_traj : ∀ x ∈ D, Differentiable ℝ (fun t : ℝ ↦ φ (TauCeti.flowOf F t x)))
    (hb_int : Integrable b μ) (hφ_int : Integrable φ μ)
    (hLφ_int : Integrable (flowScalarLieDeriv F φ) μ) :
    Integrable b' μ ∧ ⨍ x, b' x ∂μ = ⨍ x, b x ∂μ := by
  have hae : (fun x ↦ b x - flowScalarLieDeriv F φ x) =ᵐ[μ] b' := by
    filter_upwards [mem_ae_iff.mpr hD_null] with x hx using (hb'_eq x hx).symm
  refine ⟨(hb_int.sub hLφ_int).congr hae, ?_⟩
  rw [average_eq, average_eq, ← integral_congr_ae hae, integral_sub hb_int hLφ_int,
    integral_flowScalarLieDeriv_eq_zero_of_invariant hF hcomp hmp hD_null hφ_traj hφ_int hLφ_int,
    sub_zero]

end ScalarLieDerivIntegral

/-! ### 3. Two-sided continuous-time Birkhoff helper on flow-invariant domains -/

section TwoSidedBirkhoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  [T2Space X] [BoundarylessManifold I X] [MeasurableSpace X] [BorelSpace X]

omit [CompleteSpace E] [BorelSpace X] in
/-- Time-reversal invariance of `MeasureTheory.IsErgodicSemiflow`: if `t ↦ φ_t` is `μ`-ergodic,
then `t ↦ φ_{-t}` is also `μ`-ergodic. -/
theorem isErgodicSemiflow_flowOf_neg {μ : Measure X} {F : (x : X) → TangentSpace I x}
    (hF : CMDiff 1 (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ) :
    MeasureTheory.IsErgodicSemiflow (fun t ↦ TauCeti.flowOf F (-t)) μ := by
  rw [MeasureTheory.isErgodicSemiflow_iff] at herg ⊢
  refine fun A hA hinv ↦ herg hA fun t ht ↦ ?_
  ext x; simp only [mem_preimage]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hmem : TauCeti.flowOf F (-t) (TauCeti.flowOf F t x) ∈ A := by
      change TauCeti.flowOf F t x ∈ TauCeti.flowOf F (-t) ⁻¹' A; rwa [hinv t ht]
    rwa [TauCeti.flowOf_neg_flowOf hF (hcomp.mem_flowDomain t x)] at hmem
  · have hpre : TauCeti.flowOf F t x ∈ TauCeti.flowOf F (-t) ⁻¹' A := by
      change TauCeti.flowOf F (-t) (TauCeti.flowOf F t x) ∈ A
      rwa [TauCeti.flowOf_neg_flowOf hF (hcomp.mem_flowDomain t x)]
    rwa [hinv t ht] at hpre

private lemma tendsto_shift_div_abs {l : Filter ℝ} (hl : Tendsto (fun s : ℝ ↦ |s|) l atTop)
    (τ : ℝ) : Tendsto (fun s : ℝ ↦ (τ + s) / s) l (𝓝 1) := by
  have h0 : Tendsto (fun s : ℝ ↦ τ / s) l (𝓝 0) :=
    squeeze_zero_norm (fun s ↦ by rw [Real.norm_eq_abs, abs_div])
      ((tendsto_const_nhds (x := |τ|)).div_atTop hl)
  refine (by simpa using h0.add (tendsto_const_nhds (x := (1 : ℝ))) :
      Tendsto (fun s ↦ τ / s + 1) l (𝓝 1)).congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0] with s hs
  rw [add_div, div_self (abs_pos.mp hs)]

/-- Two-sided continuous-time Birkhoff ergodic theorem for complete `C¹` flows: for `f ∈ L¹(μ)`,
there exists a strictly flow-invariant full-measure set `B ⊆ X` (`μ Bᶜ = 0`) on which `f(φ_s x)`
is interval-integrable on `[0, T]` for all `T : ℝ` and `(∫_0^t f(φ_s x) ds) / t → ⨍ f dμ` as
`t → ±∞`. -/
theorem exists_isFlowInvariant_tendsto_timeAverage {μ : Measure X} [IsFiniteMeasure μ]
    {F : (x : X) → TangentSpace I x} (hF : CMDiff 1 (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F)
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ) {f : X → ℝ}
    (hf : Integrable f μ) :
    ∃ B : Set X, μ Bᶜ = 0 ∧ IsFlowInvariant F B ∧
      (∀ x ∈ B, ∀ T : ℝ, IntervalIntegrable (fun s ↦ f (TauCeti.flowOf F s x)) volume 0 T) ∧
      (∀ x ∈ B, Tendsto (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, f (TauCeti.flowOf F s x)) / t)
        atTop (𝓝 (⨍ y, f y ∂μ))) ∧
      (∀ x ∈ B, Tendsto (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, f (TauCeti.flowOf F s x)) / t)
        atBot (𝓝 (⨍ y, f y ∂μ))) := by
  let φPos := TauCeti.flowOf F
  let φNeg : ℝ → X → X := fun t x ↦ TauCeti.flowOf F (-t) x
  have hφPos_meas : Measurable (Function.uncurry φPos) := measurable_uncurry_flowOf hF hcomp
  have hφNeg_meas : Measurable (Function.uncurry φNeg) :=
    hφPos_meas.comp (measurable_fst.neg.prodMk measurable_snd)
  have h0Pos : ∀ x, φPos 0 x = x := TauCeti.flowOf_zero F
  have h0Neg : ∀ x, φNeg 0 x = x := fun x ↦ by
    dsimp only [φNeg]; rw [neg_zero, TauCeti.flowOf_zero]
  have haddPos : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φPos (s + t) x = φPos t (φPos s x) :=
    fun s t _ _ x ↦ flowOf_add_apply hF hcomp s t x
  have haddNeg : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ x, φNeg (s + t) x = φNeg t (φNeg s x) :=
    fun s t _ _ x ↦ by
      dsimp only [φNeg]; rw [show -(s + t) = -s + -t by ring]
      exact flowOf_add_apply hF hcomp (-s) (-t) x
  let L := ⨍ y, f y ∂μ
  let B : Set X := {x : X |
    (∀ T : ℝ, IntervalIntegrable (fun s ↦ f (φPos s x)) volume 0 T) ∧
    Tendsto (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, f (φPos s x)) / t) atTop (𝓝 L) ∧
    Tendsto (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, f (φPos s x)) / t) atBot (𝓝 L)}
  have hae_B : ∀ᵐ x ∂μ, x ∈ B := by
    filter_upwards [ae_intervalIntegrable_semiflow hφPos_meas (fun _ _ ↦ hmp _) hf,
      ae_intervalIntegrable_semiflow hφNeg_meas (fun t _ ↦ hmp (-t)) hf,
      herg.ae_tendsto_flowBirkhoffAverage_average h0Pos haddPos hφPos_meas (fun _ _ ↦ hmp _) hf,
      (isErgodicSemiflow_flowOf_neg hF hcomp herg).ae_tendsto_flowBirkhoffAverage_average h0Neg
        haddNeg hφNeg_meas (fun t _ ↦ hmp (-t)) hf] with x hintPos hintNeg hlimPos hlimNeg
    refine ⟨fun T ↦ ?_, hlimPos.congr fun t ↦ ?_, (hlimNeg.comp tendsto_neg_atBot_atTop).congr
      fun t ↦ ?_⟩
    · rcases le_or_gt 0 T with hT | hT
      · exact hintPos T hT
      · have hneg := (hintNeg (-T) (by linarith)).comp_sub_left 0
        simp only [zero_sub, neg_zero, neg_neg] at hneg
        exact hneg.congr fun s _ ↦ by dsimp only [φPos, φNeg]; rw [neg_neg]
    · rw [flowBirkhoffAverage_def, flowOrbitalIntegral_def, smul_eq_mul, div_eq_inv_mul]
    · dsimp only [Function.comp_apply, φNeg]
      rw [flowBirkhoffAverage_def, flowOrbitalIntegral_def, smul_eq_mul,
        intervalIntegral.integral_comp_neg (f := fun s ↦ f (TauCeti.flowOf F s x)), neg_neg,
        neg_zero, intervalIntegral.integral_symm]
      dsimp only [φPos]; ring
  have hB_inv : IsFlowInvariant F B := by
    rw [isFlowInvariant_iff]; intro x ⟨hint, htop, hbot⟩ τ
    have hshift_int (T : ℝ) : IntervalIntegrable (fun s ↦ f (φPos s (φPos τ x))) volume 0 T := by
      have hc := ((hint τ).symm.trans (hint (τ + T))).comp_add_left τ
      rw [sub_self, add_sub_cancel_left] at hc
      exact hc.congr fun s _ ↦ congrArg f (flowOf_add_apply hF hcomp τ s x)
    have hshift_lim {l : Filter ℝ} (hsh : Tendsto (fun t : ℝ ↦ τ + t) l l)
        (hab : Tendsto (fun t : ℝ ↦ |t|) l atTop) (hne : ∀ᶠ t : ℝ in l, τ + t ≠ 0 ∧ t ≠ 0)
        (hlim : Tendsto (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, f (φPos s x)) / t) l (𝓝 L)) :
        Tendsto (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, f (φPos s (φPos τ x))) / t) l (𝓝 L) := by
      let C := ∫ u in (0 : ℝ)..τ, f (φPos u x)
      have hC0 : Tendsto (fun t : ℝ ↦ C / t) l (𝓝 0) :=
        squeeze_zero_norm (fun t ↦ by rw [Real.norm_eq_abs, abs_div])
          ((tendsto_const_nhds (x := |C|)).div_atTop hab)
      have hmain := ((hlim.comp hsh).mul (tendsto_shift_div_abs hab τ)).sub hC0
      rw [mul_one, sub_zero] at hmain
      refine hmain.congr' ?_
      filter_upwards [hne] with t ⟨htτ, _⟩
      dsimp only [Function.comp_apply]
      have hfn : (fun s ↦ f (φPos s (φPos τ x))) = fun s ↦ f (φPos (s + τ) x) := funext fun s ↦
        congrArg f ((flowOf_add_apply hF hcomp τ s x).symm.trans (by rw [add_comm]))
      have heq_int : (∫ s in (0 : ℝ)..t, f (φPos s (φPos τ x))) =
          (∫ u in (0 : ℝ)..(τ + t), f (φPos u x)) - C := by
        rw [hfn, intervalIntegral.integral_comp_add_right (fun u ↦ f (φPos u x)) τ, zero_add,
          add_comm t τ]
        exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals (hint τ)
          ((hint τ).symm.trans (hint (τ + t))))
      rw [heq_int, sub_div, div_mul_div_cancel₀ htτ]
    exact ⟨hshift_int,
      hshift_lim (tendsto_atTop_add_const_left atTop τ tendsto_id) tendsto_abs_atTop_atTop
        ((eventually_gt_atTop (max (-τ) 0)).mono fun t ht ↦
          ⟨by linarith [le_max_left (-τ) 0], by linarith [le_max_right (-τ) 0]⟩) htop,
      hshift_lim (tendsto_atBot_add_const_left atBot τ tendsto_id) tendsto_abs_atBot_atTop
        ((eventually_lt_atBot (min (-τ) 0)).mono fun t ht ↦
          ⟨by linarith [min_le_left (-τ) 0], by linarith [min_le_right (-τ) 0]⟩) hbot⟩
  exact ⟨B, mem_ae_iff.mp hae_B, hB_inv, fun _ hx ↦ hx.1, fun _ hx ↦ hx.2.1, fun _ hx ↦ hx.2.2⟩

end TwoSidedBirkhoff

/-! ### 4. Space-average formula and converse ergodic characterization (Sections 4 & 7) -/

section ErgodicCLF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [T2Space X] [BoundarylessManifold I X]
  [RiemannianBundle (TangentSpace I : X → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : X → Type _)]
  [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- Gauge relation `c(x) = b(x) + (𝓛_F ln ‖v‖)(x)` between the exponent fields of
`normalizeVectorField v` and `v` on `D`. -/
theorem clfExponentField_normalizeVectorField {F v : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    {D : Set X} {lam : ℝ} (hv : IsCovariantLyapunovField I F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn I F D lam) {x : X} (hx : x ∈ D) :
    clfExponentField I F (normalizeVectorField v) x =
      clfExponentField I F v x + flowScalarLieDeriv F (fun y ↦ Real.log ‖v y‖) x :=
  (eq_clfExponentField_of_hasFlowLieDerivAt
    (b := fun z ↦ clfExponentField I F v z + flowScalarLieDeriv F (fun y ↦ Real.log ‖v y‖) z)
    hF hcomp hv.normalizeVectorField hnondeg hx
    (hasFlowLieDerivAt_normalizeVectorField (hv.ne_zero hx)
      ((hv.contDiff_norm_flowOf hx).differentiable one_ne_zero 0)
      (hasFlowLieDerivAt_clfExponentField hF hcomp hv hnondeg hx))).symm

/-- Space-average formula `λ = <c> = μ(X)⁻¹ ∫_X c dμ` for
`c = clfExponentField I F (normalizeVectorField v)` under an ergodic finite invariant measure
`μ`. -/
theorem prop_global_equation_average_normalized {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ]
    {F v : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F)
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ)
    {D : Set X} (hD : μ Dᶜ = 0) {lam : ℝ} (hv : IsCovariantLyapunovField I F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn I F D lam)
    (hc_int : Integrable (clfExponentField I F (normalizeVectorField v)) μ) :
    lam = ⨍ x, clfExponentField I F (normalizeVectorField v) x ∂μ ∧
      lam = (μ.real Set.univ)⁻¹ * ∫ x, clfExponentField I F (normalizeVectorField v) x ∂μ := by
  let w := normalizeVectorField v
  obtain ⟨B, hB_null, -, -, hB_top, -⟩ :=
    exists_isFlowInvariant_tendsto_timeAverage (hF.of_le (by simp)) hcomp hmp herg hc_int
  have hDB_null : μ (D ∩ B)ᶜ = 0 := compl_inter D B ▸ measure_union_null hD hB_null
  have hDB_ne : (D ∩ B).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp; rw [hemp, compl_empty] at hDB_null
    exact NeZero.ne (μ univ) hDB_null
  obtain ⟨x₀, hxD, hxB⟩ := hDB_ne
  have hbdd (t : ℝ) : 1 ≤ ‖w (TauCeti.flowOf F t x₀)‖ ∧ ‖w (TauCeti.flowOf F t x₀)‖ ≤ 1 := by
    have hn : ‖w (TauCeti.flowOf F t x₀)‖ = 1 :=
      norm_normalizeVectorField (hv.ne_zero (isFlowInvariant_iff.mp hv.isFlowInvariant x₀ hxD t))
    exact ⟨hn.ge, hn.le⟩
  have heq : lam = ⨍ x, clfExponentField I F w x ∂μ := tendsto_nhds_unique
    (tendsto_timeAverage_clfExponentField_atTop hF hcomp hv.normalizeVectorField hnondeg hxD
      zero_lt_one hbdd) (hB_top x₀ hxB)
  exact ⟨heq, heq.trans (by rw [average_eq, smul_eq_mul])⟩

/-- Space-average formula `λ = <b> = μ(X)⁻¹ ∫_X b dμ` for `b = clfExponentField I F v` when
`ln ‖v‖`, `𝓛_F (ln ‖v‖)`, and `clfExponentField I F (normalizeVectorField v)` are
`μ`-integrable. -/
theorem prop_global_equation_average {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ]
    {F v : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F)
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ)
    {D : Set X} (hD : μ Dᶜ = 0) {lam : ℝ} (hv : IsCovariantLyapunovField I F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn I F D lam)
    (hlog : Integrable (fun x ↦ Real.log ‖v x‖) μ)
    (hLlog : Integrable (flowScalarLieDeriv F (fun x ↦ Real.log ‖v x‖)) μ)
    (hc_int : Integrable (clfExponentField I F (normalizeVectorField v)) μ) :
    Integrable (clfExponentField I F v) μ ∧ lam = ⨍ x, clfExponentField I F v x ∂μ ∧
      lam = (μ.real Set.univ)⁻¹ * ∫ x, clfExponentField I F v x ∂μ := by
  have hnorm := prop_global_equation_average_normalized hF hcomp hmp herg hD hv hnondeg hc_int
  have hlog_traj (x : X) (hx : x ∈ D) :
      Differentiable ℝ (fun t : ℝ ↦ Real.log ‖v (TauCeti.flowOf F t x)‖) :=
    ((hv.contDiff_norm_flowOf hx).log fun t ↦
      (hv.norm_pos (isFlowInvariant_iff.mp hv.isFlowInvariant x hx t)).ne'
      ).differentiable one_ne_zero
  have hgauge := average_gauge_transformed_eq (hF.of_le (by simp)) hcomp hmp hD
    (b := clfExponentField I F (normalizeVectorField v)) (b' := clfExponentField I F v)
    (φ := fun y ↦ Real.log ‖v y‖)
    (fun x hx ↦ by linarith [clfExponentField_normalizeVectorField hF hcomp hv hnondeg hx])
    hlog_traj hc_int hlog hLlog
  have hlam : lam = ⨍ x, clfExponentField I F v x ∂μ := hnorm.1.trans hgauge.2.symm
  exact ⟨hgauge.1, hlam, hlam.trans (by rw [average_eq, smul_eq_mul])⟩

/-- Variant of `prop_global_equation_average` assuming `Integrable (clfExponentField I F v) μ`
directly together with `Integrable (ln ‖v‖) μ` and `Integrable (𝓛_F (ln ‖v‖)) μ`. -/
theorem prop_global_equation_average_of_integrable {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ]
    {F v : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F)
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ)
    {D : Set X} (hD : μ Dᶜ = 0) {lam : ℝ} (hv : IsCovariantLyapunovField I F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn I F D lam)
    (hlog : Integrable (fun x ↦ Real.log ‖v x‖) μ)
    (hLlog : Integrable (flowScalarLieDeriv F (fun x ↦ Real.log ‖v x‖)) μ)
    (hb_int : Integrable (clfExponentField I F v) μ) :
    lam = ⨍ x, clfExponentField I F v x ∂μ ∧
      lam = (μ.real Set.univ)⁻¹ * ∫ x, clfExponentField I F v x ∂μ := by
  have hc_int : Integrable (clfExponentField I F (normalizeVectorField v)) μ := by
    refine (hb_int.add hLlog).congr ?_
    filter_upwards [mem_ae_iff.mpr hD] with x hx using
      (clfExponentField_normalizeVectorField hF hcomp hv hnondeg hx).symm
  exact (prop_global_equation_average hF hcomp hmp herg hD hv hnondeg hlog hLlog hc_int).2

omit [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : X → Type _)] in
/-- Converse ergodic characterization: if a continuous nonvanishing vector field `v` on an
invariant full-measure domain `D` has `C¹` norm along trajectories and satisfies
`(𝓛_F v)_x = -b(x) v(x)` on `D` with `c(x) = b(x) + (𝓛_F ln ‖v‖)(x)` integrable on `(X, μ)`, then
`v` is a covariant Lyapunov field with exponent `<c>` on an invariant full-measure subdomain
`D' ⊆ D`; if `ln ‖v‖` and `𝓛_F (ln ‖v‖)` are also `μ`-integrable, then `b` is integrable and
`<b> = <c>`. -/
theorem prop_clf_of_global_equation {μ : Measure X} [IsFiniteMeasure μ]
    {F v : (x : X) → TangentSpace I x} {b : X → ℝ}
    (hF : CMDiff ∞ (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ)
    {D : Set X} (hD_inv : IsFlowInvariant F D) (hD_full : μ Dᶜ = 0)
    (hv_cont : ContinuousOn (fun x ↦ (⟨x, v x⟩ : TangentBundle I X)) D)
    (hv_ne : ∀ x ∈ D, v x ≠ 0)
    (hv_norm : ∀ x ∈ D, ContDiff ℝ 1 (fun t : ℝ ↦ ‖v (TauCeti.flowOf F t x)‖))
    (heq : ∀ x ∈ D, HasFlowLieDerivAt I F v x (-b x • v x))
    (hc_int : Integrable (fun x ↦ b x + flowScalarLieDeriv F (fun y ↦ Real.log ‖v y‖) x) μ) :
    (∃ D' ⊆ D, μ D'ᶜ = 0 ∧ IsFlowInvariant F D' ∧
      IsCovariantLyapunovField I F D' v
        (⨍ x, (b x + flowScalarLieDeriv F (fun y ↦ Real.log ‖v y‖) x) ∂μ)) ∧
    (Integrable (fun x ↦ Real.log ‖v x‖) μ →
      Integrable (flowScalarLieDeriv F (fun y ↦ Real.log ‖v y‖)) μ →
      Integrable b μ ∧
        ⨍ x, b x ∂μ = ⨍ x, (b x + flowScalarLieDeriv F (fun y ↦ Real.log ‖v y‖) x) ∂μ) := by
  have hF₁ : CMDiff 1 (T% F) := hF.of_le (by simp)
  let w := normalizeVectorField v
  let c : X → ℝ := fun x ↦ b x + flowScalarLieDeriv F (fun y ↦ Real.log ‖v y‖) x
  obtain ⟨B, hB_null, hB_inv, hB_int, hB_top, hB_bot⟩ :=
    exists_isFlowInvariant_tendsto_timeAverage hF₁ hcomp hmp herg hc_int
  let D' : Set X := D ∩ B
  have hD'_null : μ D'ᶜ = 0 := compl_inter D B ▸ measure_union_null hD_full hB_null
  have hw_lie (y : X) (hy : y ∈ D) : HasFlowLieDerivAt I F w y (-c y • w y) :=
    hasFlowLieDerivAt_normalizeVectorField (hv_ne y hy)
      ((hv_norm y hy).differentiable one_ne_zero 0) (heq y hy)
  have hclv_on_D' (x₀ : X) (hx₀ : x₀ ∈ D') :
      IsCovariantLyapunovVector I F x₀ (v x₀) (⨍ x, c x ∂μ) := by
    obtain ⟨hxD, hxB⟩ := hx₀
    let u : ℝ → TangentSpace I x₀ := fun t ↦ flowPullback I F t x₀ w
    have hpush_u (t : ℝ) : mfderiv I I (TauCeti.flowOf F t) x₀ (u t) =
        w (TauCeti.flowOf F t x₀) := mfderiv_flowOf_flowPullback hF₁ hcomp t x₀
    have hw_unit (t : ℝ) : ‖w (TauCeti.flowOf F t x₀)‖ = 1 :=
      norm_normalizeVectorField (hv_ne _ (isFlowInvariant_iff.mp hD_inv x₀ hxD t))
    have hu_ne (t : ℝ) : u t ≠ 0 := fun h0 ↦ by
      have hn := hw_unit t; rw [← hpush_u t, h0, map_zero, norm_zero] at hn; exact zero_ne_one hn
    have hu_deriv (t : ℝ) : HasDerivAt u (-c (TauCeti.flowOf F t x₀) • u t) t := by
      let κ := tangentSpaceCastModel I x₀
      have hp' : HasDerivAt (⇑κ ∘ u) (κ (-c (TauCeti.flowOf F t x₀) • u t)) t := by
        refine (κ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
          ((hw_lie _ (isFlowInvariant_iff.mp hD_inv x₀ hxD t)).hasDerivAt_flowPullback hF₁ hcomp)
          ).congr_deriv ?_
        dsimp only [u]; rw [flowPullback_apply]
        exact (congrArg (tangentSpaceCastModel I _) (map_smul _ _ _)).trans (map_smul _ _ _)
      exact ((κ.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        hp').congr_of_eventuallyEq (Eventually.of_forall fun s ↦
          κ.symm_apply_apply (u s))).congr_deriv (κ.symm_apply_apply _)
    have hnsq_deriv (t : ℝ) :
        HasDerivAt (fun s : ℝ ↦ ‖u s‖ ^ 2) (-2 * c (TauCeti.flowOf F t x₀) * ‖u t‖ ^ 2) t := by
      have hin := (hu_deriv t).inner ℝ (hu_deriv t)
      simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hin
      exact hin.congr_deriv (by ring)
    let L₁ : ℝ → ℝ := fun s ↦ -Real.log ‖u s‖
    have hL₁_zero : L₁ 0 = 0 := by
      dsimp only [L₁, u]
      rw [flowPullback_zero, norm_normalizeVectorField (hv_ne x₀ hxD), Real.log_one, neg_zero]
    have hL₁_deriv (t : ℝ) : HasDerivAt L₁ (c (TauCeti.flowOf F t x₀)) t := by
      have hpos : ‖u t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hu_ne t))
      have hd := ((hnsq_deriv t).log hpos).const_mul (-1 / 2 : ℝ)
      rw [show (fun s : ℝ ↦ (-1 / 2 : ℝ) * Real.log (‖u s‖ ^ 2)) = L₁ from funext fun s ↦ by
        dsimp only [L₁]; rw [Real.log_pow, Nat.cast_ofNat]; ring] at hd
      exact hd.congr_deriv (by rw [mul_div_cancel_right₀ _ hpos]; ring)
    let z : ℝ → TangentSpace I x₀ := fun s ↦ Real.exp (L₁ s) • u s
    have hz_deriv (t : ℝ) : HasDerivAt z 0 t := by
      refine ((hL₁_deriv t).exp.smul (hu_deriv t)).congr_deriv ?_
      rw [smul_smul, ← add_smul, show Real.exp (L₁ t) * -c (TauCeti.flowOf F t x₀) +
        Real.exp (L₁ t) * c (TauCeti.flowOf F t x₀) = 0 by ring, zero_smul]
    have hz_const (t : ℝ) : z t = w x₀ := by
      let κ := tangentSpaceCastModel I x₀
      have hκ_deriv (s : ℝ) : HasDerivAt (⇑κ ∘ z) 0 s := by
        simpa using κ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hz_deriv s)
      have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hκ_deriv s).differentiableAt)
        (fun s ↦ (hκ_deriv s).deriv) t 0
      have hz0 : z 0 = w x₀ := by
        dsimp only [z, u]; rw [hL₁_zero, Real.exp_zero, one_smul, flowPullback_zero]
      exact κ.injective (hconst.trans (congrArg κ hz0))
    have hlog_push (t : ℝ) : Real.log ‖mfderiv I I (TauCeti.flowOf F t) x₀ (w x₀)‖ =
        ∫ s in (0 : ℝ)..t, c (TauCeti.flowOf F s x₀) := by
      have hm := congrArg (fun p ↦ ‖mfderiv I I (TauCeti.flowOf F t) x₀ p‖) (hz_const t).symm
      dsimp only [z] at hm
      rw [map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hpush_u t, hw_unit t,
        mul_one] at hm
      rw [hm, Real.log_exp]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hL₁_deriv s)
        (hB_int x₀ hxB t)
      rw [hL₁_zero, sub_zero] at hftc; exact hftc.symm
    have hw_ne : w x₀ ≠ 0 := fun h0 ↦ by
      have hn : ‖w x₀‖ = 1 := norm_normalizeVectorField (hv_ne x₀ hxD)
      rw [h0, norm_zero] at hn; exact zero_ne_one hn
    have hw_clv : IsCovariantLyapunovVector I F x₀ (w x₀) (⨍ x, c x ∂μ) :=
      isCovariantLyapunovVector_iff.mpr ⟨hw_ne, (hB_top x₀ hxB).congr fun t ↦ by rw [hlog_push t],
        (hB_bot x₀ hxB).congr fun t ↦ by rw [hlog_push t]⟩
    rw [(smul_normalizeVectorField v x₀).symm]
    exact hw_clv.smul (norm_ne_zero_iff.mpr (hv_ne x₀ hxD))
  refine ⟨⟨D', inter_subset_left, hD'_null, hD_inv.inter hB_inv,
    isCovariantLyapunovField_iff.mpr ⟨hD_inv.inter hB_inv, hv_cont.mono inter_subset_left,
      fun x hx ↦ hv_norm x hx.1, hclv_on_D'⟩⟩, fun hlog hLlog ↦ ?_⟩
  exact average_gauge_transformed_eq hF₁ hcomp hmp hD_full
    (b := c) (b' := b) (φ := fun y ↦ Real.log ‖v y‖) (fun _ _ ↦ by dsimp only [c]; ring)
    (fun x hx ↦ ((hv_norm x hx).log fun t ↦ norm_ne_zero_iff.mpr
      (hv_ne _ (isFlowInvariant_iff.mp hD_inv x hx t))).differentiable one_ne_zero)
    hc_int hlog hLlog

omit [CompleteSpace E] [T2Space X] [BoundarylessManifold I X] in
/-- On a finite measure space `(X, μ)`, if `v` is continuous on `D` (`μ Dᶜ = 0`) and
`0 < m ≤ ‖v x‖ ≤ M` on `D`, then `x ↦ ln ‖v x‖` is `μ`-integrable. -/
theorem integrable_log_norm_of_bdd {μ : Measure X} [IsFiniteMeasure μ]
    {v : (x : X) → TangentSpace I x} {D : Set X} (hD_null : μ Dᶜ = 0)
    (hv_cont : ContinuousOn (fun x ↦ (⟨x, v x⟩ : TangentBundle I X)) D)
    {m M : ℝ} (hm : 0 < m) (hbdd : ∀ x ∈ D, m ≤ ‖v x‖ ∧ ‖v x‖ ≤ M) :
    Integrable (fun x ↦ Real.log ‖v x‖) μ := by
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : X → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0)
  have hlog_cont : ContinuousOn (fun x ↦ Real.log ‖v x‖) D :=
    ((Real.continuous_sqrt.comp_continuousOn
      (ContinuousOn.inner_bundle (F := E) hv_cont hv_cont)).congr
      fun x _ ↦ (norm_eq_sqrt_real_inner (v x)).symm).log fun x hx ↦
        (hm.trans_le (hbdd x hx).1).ne'
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hD_null
  have hae_meas : AEStronglyMeasurable (fun x ↦ Real.log ‖v x‖) μ := by
    have hrest : AEStronglyMeasurable (fun x ↦ Real.log ‖v x‖) (μ.restrict Nᶜ) :=
      (hlog_cont.mono (compl_subset_comm.mp hN_sub)).aestronglyMeasurable hN_meas.compl
    rwa [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simpa using hN_zero))] at hrest
  refine Integrable.of_bound hae_meas (max |Real.log m| |Real.log M|) ?_
  filter_upwards [mem_ae_iff.mpr hD_null] with x hx
  rw [Real.norm_eq_abs]
  have h1 := Real.log_le_log hm (hbdd x hx).1
  have h2 := Real.log_le_log (hm.trans_le (hbdd x hx).1) (hbdd x hx).2
  exact abs_le.mpr
    ⟨by linarith [neg_abs_le (Real.log m), le_max_left |Real.log m| |Real.log M|],
      by linarith [le_abs_self (Real.log M), le_max_right |Real.log m| |Real.log M|]⟩

/-- The generating vector field `F` itself is a covariant Lyapunov field with exponent `0` on an
invariant full-measure subdomain `D' ⊆ D` when `F ≠ 0` on `D` and
`ln ‖F‖, 𝓛_F (ln ‖F‖) ∈ L¹(μ)`. -/
theorem exists_isCovariantLyapunovField_self_zero {μ : Measure X} [IsFiniteMeasure μ]
    {F : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F)
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ)
    {D : Set X} (hD_inv : IsFlowInvariant F D) (hD_full : μ Dᶜ = 0) (hF_ne : ∀ x ∈ D, F x ≠ 0)
    (hlog : Integrable (fun x ↦ Real.log ‖F x‖) μ)
    (hLlog : Integrable (flowScalarLieDeriv F (fun x ↦ Real.log ‖F x‖)) μ) :
    ∃ D' ⊆ D, μ D'ᶜ = 0 ∧ IsFlowInvariant F D' ∧ IsCovariantLyapunovField I F D' F 0 := by
  let _ : IsManifold I (1 + 1) X := IsManifold.of_le (n := ∞) (by simp)
  have hF₁ : CMDiff 1 (T% F) := hF.of_le (by simp)
  obtain ⟨⟨D', hD'_sub, hD'_null, hD'_inv, hF_clf⟩, havg⟩ :=
    prop_clf_of_global_equation (b := fun _ ↦ 0) hF hcomp hmp herg hD_inv hD_full
      hF.continuous.continuousOn hF_ne
      (contDiff_norm_flowOf_of_contMDiffOn hF₁ hcomp hD_inv isOpen_univ (subset_univ D)
        hF₁.contMDiffOn hF_ne)
      (fun x _ ↦ by simpa using hasFlowLieDerivAt_self hF₁ x)
      (by simpa only [zero_add] using hLlog)
  have hzero : ⨍ x, ((0 : ℝ) + flowScalarLieDeriv F (fun y ↦ Real.log ‖F y‖) x) ∂μ = 0 := by
    rw [← (havg hlog hLlog).2]; simp
  exact ⟨D', hD'_sub, hD'_null, hD'_inv, hzero ▸ hF_clf⟩

/-- On a compact manifold with an ergodic finite invariant measure `μ`, a nowhere-vanishing smooth
vector field `F` is unconditionally a covariant Lyapunov field with exponent `0` on a
flow-invariant full-measure set `D' ⊆ X`. -/
theorem exists_isCovariantLyapunovField_self_zero_of_compactSpace [CompactSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {F : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ) (hF_ne : ∀ x : X, F x ≠ 0) :
    ∃ D' : Set X, μ D'ᶜ = 0 ∧ IsFlowInvariant F D' ∧ IsCovariantLyapunovField I F D' F 0 := by
  let _ : IsManifold I (1 + 1) X := IsManifold.of_le (n := ∞) (by simp)
  have hF₁ : CMDiff 1 (T% F) := hF.of_le (by simp)
  have _ : ContMDiffVectorBundle 1 E (TangentSpace I : X → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hlog_c1 : CMDiff 1 (fun x : X ↦ Real.log ‖F x‖) := fun x ↦ by
    have hinner : CMDiffAt 1 (fun y : X ↦ inner ℝ (F y) (F y)) x :=
      ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : X ↦ TangentSpace I y) (b := id)
        (hF₁ x) (hF₁ x)
    have hsq_ne : inner ℝ (F x) (F x) ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hF_ne x))
    have hf_log : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun r : ℝ ↦ (1 / 2 : ℝ) * Real.log r)
        (inner ℝ (F x) (F x)) :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_const.mul (Real.contDiffAt_log.mpr hsq_ne))
    refine (hf_log.comp x hinner).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [real_inner_self_eq_norm_sq, Real.log_pow, Nat.cast_ofNat]
    ring
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hlog_c1.continuous.norm.continuousOn
  have hlog_int : Integrable (fun x : X ↦ Real.log ‖F x‖) μ :=
    Integrable.of_bound hlog_c1.continuous.aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ hC (mem_image_of_mem _ (mem_univ x)))
  obtain ⟨D', -, hD'_null, hD'_inv, hclf⟩ := exists_isCovariantLyapunovField_self_zero hF
    (TauCeti.isCompleteVectorField_of_compactSpace hF₁) hmp herg (isFlowInvariant_univ F)
    (by simp) (fun x _ ↦ hF_ne x) hlog_int
    (integral_flowScalarLieDeriv_eq_zero_of_compactSpace hF₁ hmp hlog_c1).1
  exact ⟨D', hD'_null, hD'_inv, hclf⟩

end ErgodicCLF

end Papers.arxiv_2301_12543
