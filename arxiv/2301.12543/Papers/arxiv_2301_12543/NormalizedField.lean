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

public import Papers.arxiv_2301_12543.GlobalEquation
public import Papers.arxiv_2301_12543.MetricCalculus

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Topology.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

/-!
# Normalized Covariant Lyapunov Fields, Metric Integral Formulas, and Upper Bounds

This module formalizes Section 6 of Massimo Marino and Doriano Brogioli, `arXiv:2301.12543v2`
(`lyapunov.tex`), under standard Lean axioms:

* **Metric-Leibniz rule and Proposition 6.1** (`\label{prop:blim}`, lines 1070–1102 and 1155–1161):
  `hasDerivAt_norm_sq_flowOf_of_hasFlowLieDerivAt`,
  `eq_half_metricLieDeriv_of_hasFlowLieDerivAt_unit`,
  `eq_half_metricLieDeriv_of_hasFlowLieDerivAt_unit_on`, `prop_normalized_clf_equation`.
* **Proposition 6.2 and Lyapunov-exponent upper bounds** (`\label{prop:LE}`, lines 1107–1168):
  `clfExponentField_normalizeVectorField_eq_metricLieDeriv_div`,
  `aestronglyMeasurable_metricLieDeriv_div_two_mul_norm_sq`,
  `integrable_metricLieDeriv_div_of_hilbertSchmidt`, `prop_lyapunov_exponent_integral`,
  `prop_lyapunov_exponent_integral_of_hilbertSchmidt`,
  `prop_lyapunov_exponent_integral_of_compactSpace`,
  `abs_lyapunov_exponent_le_integral_hilbertSchmidtNorm`,
  `abs_lyapunov_exponent_le_integral_hilbertSchmidtNorm_of_compactSpace`.
* **Euclidean coordinate specializations** (lines 1195–1210):
  `clfExponentField_euclideanSpace_unit`, `lyapunov_exponent_integral_euclideanSpace`,
  `abs_lyapunov_exponent_le_euclideanSpace`.
* **Proposition 6.3 on compact Riemannian manifolds** (`\label{prop:alt:def2}`, lines 1220–1252):
  `prop_clf_of_global_equation_of_compactSpace`,
  `prop_clf_of_global_equation_of_compactSpace_univ`.

## Formalization notes

On noncompact manifolds `(X, μ)` in `arXiv:2301.12543v2`, applying Birkhoff's ergodic theorem in
`\label{prop:LE}` requires `μ`-integrability of `(𝓛_F g)_x(v_x, v_x) / (2 ‖v_x‖^2)` (implied by
`Integrable (‖𝓛_F g‖_HS) μ` and automatic when `X` is compact, proved unconditionally in
`prop_lyapunov_exponent_integral_of_compactSpace`); similarly, the final `<b> = <c>` clause of
`\label{prop:alt:def2}` when `D ⊊ X` requires integrability of `𝓛_F (ln ‖v‖)` (automatic when
`D = X` and `‖v‖` is `C¹`, proved unconditionally in
`prop_clf_of_global_equation_of_compactSpace_univ`); see `Papers/arxiv_2301_12543/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2301_12543

open Bundle CovariantDerivative Filter Function MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-! ### 1. Metric-Leibniz identity and Proposition 6.1 -/

section NormalizedEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [T2Space X] [BoundarylessManifold I X]
  [RiemannianBundle (TangentSpace I : X → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : X → Type _)]

omit [RiemannianBundle (TangentSpace I : X → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : X → Type _)] in
private lemma mfderiv_flowOf_flowPullback_of_mem_flowDomain
    {F w : (y : X) → TangentSpace I y} (hF : CMDiff 1 (T% F)) {s : ℝ} {x : X}
    (hs : (s, x) ∈ TauCeti.flowDomain F) :
    mfderiv I I (TauCeti.flowOf F s) x (flowPullback I F s x w) = w (TauCeti.flowOf F s x) := by
  let _ : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by simp)
  let y := TauCeti.flowOf F s x
  have hneg : (-s, y) ∈ TauCeti.flowDomain F := TauCeti.neg_mem_flowDomain_flowOf hF hs
  have hyx : TauCeti.flowOf F (-s) y = x := TauCeti.flowOf_neg_flowOf hF hs
  have hev : (TauCeti.flowOf F s ∘ TauCeti.flowOf F (-s)) =ᶠ[𝓝 y] id := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
      ((TauCeti.isOpen_flowDomain hF).mem_nhds hneg)] with z hz
    have hsz := TauCeti.flowOf_neg_flowOf hF hz
    rw [neg_neg] at hsz; exact hsz
  have hd_neg : MDifferentiableAt I I (TauCeti.flowOf F (-s)) y :=
    (TauCeti.contMDiffAt_flowOf_comp le_rfl hF contMDiffAt_const contMDiffAt_id
      hneg).mdifferentiableAt one_ne_zero
  have hd_pos : MDifferentiableAt I I (TauCeti.flowOf F s) (TauCeti.flowOf F (-s) y) :=
    (TauCeti.contMDiffAt_flowOf_comp le_rfl hF contMDiffAt_const contMDiffAt_id
      (hyx.symm ▸ hs)).mdifferentiableAt one_ne_zero
  have h1 := congrArg (tangentSpaceCastModel I _)
    (DFunLike.congr_fun ((mfderiv_comp y hd_pos hd_neg).symm.trans hev.mfderiv_eq) (w y))
  simp only [ContinuousLinearMap.comp_apply, mfderiv_id, ContinuousLinearMap.id_apply] at h1
  rw [flowPullback_apply]
  refine (tangentSpaceCastModel I y).injective ?_
  have hpt : tangentSpaceCastModel I (TauCeti.flowOf F s (TauCeti.flowOf F (-s) y))
        (mfderiv I I (TauCeti.flowOf F s) (TauCeti.flowOf F (-s) y)
          (mfderiv I I (TauCeti.flowOf F (-s)) y (w y))) =
      tangentSpaceCastModel I y (mfderiv I I (TauCeti.flowOf F s) x
        (mfderiv I I (TauCeti.flowOf F (-s)) y (w y))) := by
    revert h1; generalize hq : TauCeti.flowOf F (-s) y = q
    rw [hq] at hyx; subst hyx; intro _; rfl
  exact hpt.symm.trans h1

/-- Metric-Leibniz rule along the flow of a smooth vector field `F`: if `w` has flow Lie
derivative `u'` at `x`, then `d/ds|_{s=0} ‖w(φ_s x)‖^2 = (𝓛_F g)_x(w x, w x) + 2 ⟪u', w x⟫`. -/
theorem hasDerivAt_norm_sq_flowOf_of_hasFlowLieDerivAt {F w : (y : X) → TangentSpace I y}
    (hF : CMDiff ∞ (T% F)) {x : X} {u' : TangentSpace I x}
    (hlie : HasFlowLieDerivAt I F w x u') :
    HasDerivAt (fun s : ℝ ↦ ‖w (TauCeti.flowOf F s x)‖ ^ 2)
      (metricLieDeriv I F x (w x) (w x) + 2 * inner ℝ u' (w x)) 0 := by
  have hF₁ : CMDiff 1 (T% F) := hF.of_le (by simp)
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let u : ℝ → TangentSpace I x := fun s ↦ flowPullback I F s x w
  have hu0 : u 0 = w x := flowPullback_zero I F x w
  have hu : HasDerivAt u u' 0 := hasFlowLieDerivAt_iff.mp hlie
  let M : (s : ℝ) → TangentSpace I x →L[ℝ] TangentSpace I (TauCeti.flowOf F s x) :=
    fun s ↦ mfderiv I I (TauCeti.flowOf F s) x
  have hcoord (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      HasDerivAt (fun s : ℝ ↦ inner ℝ (b i) (u s)) (inner ℝ (b i) u') 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (b i)).inner ℝ hu
  have hM0 (i j : Fin (Module.finrank ℝ (TangentSpace I x))) :
      inner ℝ (M 0 (b i)) (M 0 (b j)) = inner ℝ (b i) (b j) := by
    dsimp only [M]
    rw [show TauCeti.flowOf F 0 = id from funext (TauCeti.flowOf_zero F), mfderiv_id]
    rfl
  have hterm (i j : Fin (Module.finrank ℝ (TangentSpace I x))) :
      HasDerivAt
        (fun s : ℝ ↦ (inner ℝ (b i) (u s) * inner ℝ (b j) (u s)) *
          inner ℝ (M s (b i)) (M s (b j)))
        ((inner ℝ (b i) u' * inner ℝ (b j) (w x) +
            inner ℝ (b i) (w x) * inner ℝ (b j) u') * inner ℝ (b i) (b j) +
          (inner ℝ (b i) (w x) * inner ℝ (b j) (w x)) *
            metricLieDeriv I F x (b i) (b j)) 0 := by
    have hprod := ((hcoord i).mul (hcoord j)).mul
      (hasDerivAt_inner_mfderiv_flowOf_zero hF x (b i) (b j))
    exact (hprod.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by dsimp only [Pi.mul_apply]; rw [hu0, hM0 i j])
  have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
    HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hterm i j
  have hbilin (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (v₁ v₂ : TangentSpace I x) :
      (∑ i, ∑ j, (inner ℝ (b i) v₁ * inner ℝ (b j) v₂) * B (b i) (b j)) = B v₁ v₂ := by
    have hexp₁ : B v₁ v₂ = ∑ i, inner ℝ (b i) v₁ * B (b i) v₂ := by
      conv_lhs => rw [← b.sum_repr' v₁]
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
    rw [hexp₁]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp₂ : B (b i) v₂ = ∑ j, inner ℝ (b j) v₂ * B (b i) (b j) := by
      conv_lhs => rw [← b.sum_repr' v₂]
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [hexp₂, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
  have hinner_sum (v₁ v₂ : TangentSpace I x) :
      (∑ i, ∑ j, (inner ℝ (b i) v₁ * inner ℝ (b j) v₂) * inner ℝ (b i) (b j)) =
        inner ℝ v₁ v₂ :=
    hbilin (innerSL ℝ) v₁ v₂
  have hval :
      (∑ i, ∑ j, ((inner ℝ (b i) u' * inner ℝ (b j) (w x) +
          inner ℝ (b i) (w x) * inner ℝ (b j) u') * inner ℝ (b i) (b j) +
        (inner ℝ (b i) (w x) * inner ℝ (b j) (w x)) * metricLieDeriv I F x (b i) (b j))) =
      metricLieDeriv I F x (w x) (w x) + 2 * inner ℝ u' (w x) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hinner_sum u' (w x), hinner_sum (w x) u', hbilin (metricLieDeriv I F x) (w x) (w x),
      real_inner_comm (w x) u']
    ring
  rw [hval] at hsum
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
    ((TauCeti.isOpen_flowDomain hF₁).mem_nhds (TauCeti.mem_flowDomain_zero hF₁ x))] with s hs
  simp only [Finset.sum_apply]
  have hexp_s : M s (u s) = ∑ i, inner ℝ (b i) (u s) • M s (b i) := by
    conv_lhs => rw [← b.sum_repr' (u s)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul (M s) _ _
  have hpush : M s (u s) = w (TauCeti.flowOf F s x) :=
    mfderiv_flowOf_flowPullback_of_mem_flowDomain hF₁ hs
  rw [← hpush, ← real_inner_self_eq_norm_sq, hexp_s, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- Pointwise quadratic formula for the scalar factor `c₀` of any vector field `w` satisfying
`(𝓛_F w)_x = -c₀ • w x` with `‖w x‖ = 1` and `d/ds|_{s=0} ‖w(φ_s x)‖^2 = 0`:
`c₀ = (1 / 2) * (𝓛_F g)_x(w x, w x)`. -/
theorem eq_half_metricLieDeriv_of_hasFlowLieDerivAt_of_hasDerivAt_zero
    {F w : (y : X) → TangentSpace I y} (hF : CMDiff ∞ (T% F)) {x : X} {c₀ : ℝ}
    (hlie : HasFlowLieDerivAt I F w x (-c₀ • w x)) (hx : ‖w x‖ = 1)
    (hzero : HasDerivAt (fun s : ℝ ↦ ‖w (TauCeti.flowOf F s x)‖ ^ 2) 0 0) :
    c₀ = (1 / 2 : ℝ) * metricLieDeriv I F x (w x) (w x) := by
  have hd := hasDerivAt_norm_sq_flowOf_of_hasFlowLieDerivAt hF hlie
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hx, one_pow, mul_one] at hd
  linarith [hd.unique hzero]

/-- Pointwise quadratic formula for `c₀` when `(𝓛_F w)_x = -c₀ • w x` and `‖w(φ_s x)‖ = 1` for
`s` in a neighborhood of `0`. -/
theorem eq_half_metricLieDeriv_of_hasFlowLieDerivAt_unit
    {F w : (y : X) → TangentSpace I y} (hF : CMDiff ∞ (T% F)) {x : X} {c₀ : ℝ}
    (hlie : HasFlowLieDerivAt I F w x (-c₀ • w x))
    (hunit : ∀ᶠ s : ℝ in 𝓝 0, ‖w (TauCeti.flowOf F s x)‖ = 1) :
    c₀ = (1 / 2 : ℝ) * metricLieDeriv I F x (w x) (w x) := by
  have hx : ‖w x‖ = 1 := by
    have h0 := hunit.self_of_nhds
    rwa [TauCeti.flowOf_zero] at h0
  have hzero : HasDerivAt (fun s : ℝ ↦ ‖w (TauCeti.flowOf F s x)‖ ^ 2) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
      (hunit.mono fun s hs ↦ by dsimp only; rw [hs, one_pow])
  exact eq_half_metricLieDeriv_of_hasFlowLieDerivAt_of_hasDerivAt_zero hF hlie hx hzero

/-- Domain-invariant form of `eq_half_metricLieDeriv_of_hasFlowLieDerivAt_unit`: if `D` is
flow-invariant, `‖w y‖ = 1` on `D`, and `(𝓛_F w)_x = -c₀ • w x` at `x ∈ D`, then
`c₀ = (1 / 2) * (𝓛_F g)_x(w x, w x)`. -/
theorem eq_half_metricLieDeriv_of_hasFlowLieDerivAt_unit_on
    {F w : (y : X) → TangentSpace I y} (hF : CMDiff ∞ (T% F))
    {D : Set X} (hD_inv : IsFlowInvariant F D) (hw : ∀ y ∈ D, ‖w y‖ = 1)
    {x : X} (hx : x ∈ D) {c₀ : ℝ} (hlie : HasFlowLieDerivAt I F w x (-c₀ • w x)) :
    c₀ = (1 / 2 : ℝ) * metricLieDeriv I F x (w x) (w x) :=
  eq_half_metricLieDeriv_of_hasFlowLieDerivAt_unit hF hlie
    (Eventually.of_forall fun s ↦ hw _ (isFlowInvariant_iff.mp hD_inv x hx s))

/-- Unit-norm global PDE and pointwise bound: if `w` is a unit-norm covariant Lyapunov field on
`D` corresponding to a nondegenerate Lyapunov exponent `lam` of a smooth complete vector field `F`,
then `w` satisfies the closed quadratic PDE `(𝓛_F w)_x = -((1 / 2) (𝓛_F g)_x(w x, w x)) • w x` on
`D`, its exponent field is `c(x) = (1 / 2) (𝓛_F g)_x(w x, w x)`, and
`|c(x)| ≤ (1 / 2) ‖(𝓛_F g)_x‖_HS`. -/
theorem prop_normalized_clf_equation {F w : (y : X) → TangentSpace I y}
    (hF : CMDiff ∞ (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    {D : Set X} {lam : ℝ} (hw : IsCovariantLyapunovField I F D w lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn I F D lam)
    (hunit : ∀ x ∈ D, ‖w x‖ = 1) :
    (∀ x ∈ D, HasFlowLieDerivAt I F w x
      (-((1 / 2 : ℝ) * metricLieDeriv I F x (w x) (w x)) • w x)) ∧
    (∀ x ∈ D, clfExponentField I F w x = (1 / 2 : ℝ) * metricLieDeriv I F x (w x) (w x)) ∧
    (∀ x ∈ D, |clfExponentField I F w x| ≤
      (1 / 2 : ℝ) * hilbertSchmidtNorm (metricLieDeriv I F x)) := by
  have hc_eq (x : X) (hx : x ∈ D) :
      clfExponentField I F w x = (1 / 2 : ℝ) * metricLieDeriv I F x (w x) (w x) :=
    eq_half_metricLieDeriv_of_hasFlowLieDerivAt_unit_on hF hw.isFlowInvariant hunit hx
      (hasFlowLieDerivAt_clfExponentField hF hcomp hw hnondeg hx)
  refine ⟨fun x hx ↦ ?_, hc_eq, fun x hx ↦ ?_⟩
  · rw [← hc_eq x hx]
    exact hasFlowLieDerivAt_clfExponentField hF hcomp hw hnondeg hx
  · rw [hc_eq x hx]
    exact abs_half_metricLieDeriv_self_le F x (hunit x hx)

end NormalizedEquation

/-! ### 2. Proposition 6.2, upper bounds, and Proposition 6.3 -/

section MetricIntegralAndCompact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [T2Space X] [BoundarylessManifold I X]
  [RiemannianBundle (TangentSpace I : X → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : X → Type _)]
  [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- Rayleigh-quotient formula `c(x) = (𝓛_F g)_x(v x, v x) / (2 * ‖v x‖^2)` for the exponent field
of `normalizeVectorField v` on `D`. -/
theorem clfExponentField_normalizeVectorField_eq_metricLieDeriv_div
    {F v : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F)
    {D : Set X} {lam : ℝ} (hv : IsCovariantLyapunovField I F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn I F D lam) {x : X} (hx : x ∈ D) :
    clfExponentField I F (normalizeVectorField v) x =
      metricLieDeriv I F x (v x) (v x) / (2 * ‖v x‖ ^ 2) := by
  have hunit : ∀ y ∈ D, ‖normalizeVectorField v y‖ = 1 :=
    fun y hy ↦ norm_normalizeVectorField (hv.ne_zero hy)
  have hc :=
    (prop_normalized_clf_equation hF hcomp hv.normalizeVectorField hnondeg hunit).2.1 x hx
  rw [hc, normalizeVectorField_apply, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
    div_eq_mul_inv (metricLieDeriv I F x (v x) (v x)), mul_inv, sq, mul_inv]
  ring

omit [T2Space X] [BoundarylessManifold I X] [MeasurableSpace X] [BorelSpace X] in
private lemma continuousOn_metricLieDeriv_self {F v : (x : X) → TangentSpace I x}
    (hF : CMDiff ∞ (T% F)) {D : Set X}
    (hv_cont : ContinuousOn (fun x ↦ (⟨x, v x⟩ : TangentBundle I X)) D) :
    ContinuousOn (fun x ↦ metricLieDeriv I F x (v x) (v x)) D := by
  let _ : IsManifold I (1 + 1) X := IsManifold.of_le (n := ∞) (by simp)
  have _ : ContMDiffVectorBundle 1 E (TangentSpace I : X → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : X → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0)
  have hF₂ : CMDiff (1 + 1) (T% F) := hF.of_le (by simp)
  have hconn : ContinuousOn
      (fun x : X ↦ TotalSpace.mk' (E →L[ℝ] E) x (leviCivitaConnection I X F x)) D :=
    (contMDiffOn_leviCivitaConnection (I := I) (M := X) (n := (1 : ℕ∞ω)) (m := ∞) (k := ∞)
      isOpen_univ (by simp) (by simp) hF₂.contMDiffOn).continuousOn.mono (subset_univ D)
  have hinner : ContinuousOn (fun x ↦ inner ℝ (leviCivitaConnection I X F x (v x)) (v x)) D :=
    ContinuousOn.inner_bundle (F := E) (hconn.clm_bundle_apply hv_cont) hv_cont
  refine ((continuousOn_const (c := (2 : ℝ))).mul hinner).congr fun x _ ↦ ?_
  dsimp only [Pi.mul_apply]
  linarith [half_metricLieDeriv_self_eq_inner_leviCivita I F x (v x)]

omit [T2Space X] [BoundarylessManifold I X] in
/-- Almost-everywhere strong measurability of `(𝓛_F g)_x(v x, v x) / (2 * ‖v x‖^2)` when `v` is
continuous and nonvanishing on a full-measure set `D` (`μ Dᶜ = 0`). -/
theorem aestronglyMeasurable_metricLieDeriv_div_two_mul_norm_sq {μ : Measure X}
    {F v : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    {D : Set X} (hD_null : μ Dᶜ = 0)
    (hv_cont : ContinuousOn (fun x ↦ (⟨x, v x⟩ : TangentBundle I X)) D)
    (hv_ne : ∀ x ∈ D, v x ≠ 0) :
    AEStronglyMeasurable (fun x ↦ metricLieDeriv I F x (v x) (v x) / (2 * ‖v x‖ ^ 2)) μ := by
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : X → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0)
  have hnsq_cont : ContinuousOn (fun x ↦ 2 * ‖v x‖ ^ 2) D :=
    continuousOn_const.mul ((ContinuousOn.inner_bundle (F := E) hv_cont hv_cont).congr
      fun x _ ↦ (real_inner_self_eq_norm_sq (v x)).symm)
  have hquot_cont : ContinuousOn
      (fun x ↦ metricLieDeriv I F x (v x) (v x) / (2 * ‖v x‖ ^ 2)) D :=
    (continuousOn_metricLieDeriv_self hF hv_cont).div hnsq_cont fun x hx ↦
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hv_ne x hx)))
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hD_null
  have hrest : AEStronglyMeasurable
      (fun x ↦ metricLieDeriv I F x (v x) (v x) / (2 * ‖v x‖ ^ 2)) (μ.restrict Nᶜ) :=
    (hquot_cont.mono (compl_subset_comm.mp hN_sub)).aestronglyMeasurable hN_meas.compl
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simpa using hN_zero))] at hrest

omit [T2Space X] [BoundarylessManifold I X] in
/-- Integrability of `(𝓛_F g)_x(v x, v x) / (2 * ‖v x‖^2)` dominated by
`Integrable (fun x ↦ hilbertSchmidtNorm (metricLieDeriv I F x)) μ`. -/
theorem integrable_metricLieDeriv_div_of_hilbertSchmidt {μ : Measure X}
    {F v : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    {D : Set X} (hD_null : μ Dᶜ = 0)
    (hv_cont : ContinuousOn (fun x ↦ (⟨x, v x⟩ : TangentBundle I X)) D)
    (hv_ne : ∀ x ∈ D, v x ≠ 0)
    (hHS : Integrable (fun x ↦ hilbertSchmidtNorm (metricLieDeriv I F x)) μ) :
    Integrable (fun x ↦ metricLieDeriv I F x (v x) (v x) / (2 * ‖v x‖ ^ 2)) μ :=
  (hHS.const_mul (1 / 2 : ℝ)).mono'
    (aestronglyMeasurable_metricLieDeriv_div_two_mul_norm_sq hF hD_null hv_cont hv_ne)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_metricLieDeriv_div_two_mul_norm_sq_le F x (v x))

/-- Metric Rayleigh-quotient integral formula: under an ergodic finite `μ`-invariant flow of a
smooth complete vector field `F`, the nondegenerate Lyapunov exponent `lam` of a covariant Lyapunov
field `v` on `D` (`μ Dᶜ = 0`) equals the phase-space average of
`(𝓛_F g)_x(v x, v x) / (2 * ‖v x‖^2)` whenever that quotient is `μ`-integrable. -/
theorem prop_lyapunov_exponent_integral {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ]
    {F v : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F)
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ)
    {D : Set X} (hD : μ Dᶜ = 0) {lam : ℝ}
    (hv : IsCovariantLyapunovField I F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn I F D lam)
    (hint : Integrable (fun x ↦ metricLieDeriv I F x (v x) (v x) / (2 * ‖v x‖ ^ 2)) μ) :
    lam = ⨍ x, (metricLieDeriv I F x (v x) (v x) / (2 * ‖v x‖ ^ 2)) ∂μ ∧
      lam = (μ.real Set.univ)⁻¹ *
        ∫ x, (metricLieDeriv I F x (v x) (v x) / (2 * ‖v x‖ ^ 2)) ∂μ := by
  have hae : (fun x ↦ metricLieDeriv I F x (v x) (v x) / (2 * ‖v x‖ ^ 2)) =ᵐ[μ]
      clfExponentField I F (normalizeVectorField v) := by
    filter_upwards [mem_ae_iff.mpr hD] with x hx using
      (clfExponentField_normalizeVectorField_eq_metricLieDeriv_div hF hcomp hv hnondeg hx).symm
  have hnorm := prop_global_equation_average_normalized hF hcomp hmp herg hD hv hnondeg
    (hint.congr hae)
  have hint_eq : ∫ x, clfExponentField I F (normalizeVectorField v) x ∂μ =
      ∫ x, (metricLieDeriv I F x (v x) (v x) / (2 * ‖v x‖ ^ 2)) ∂μ :=
    integral_congr_ae hae.symm
  exact ⟨hnorm.1.trans (by rw [average_eq, average_eq, hint_eq]),
    hnorm.2.trans (by rw [hint_eq])⟩

/-- Metric Rayleigh-quotient integral formula assuming `Integrable (fun x ↦ ‖(𝓛_F g)_x‖_HS) μ`.
-/
theorem prop_lyapunov_exponent_integral_of_hilbertSchmidt
    {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ]
    {F v : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F)
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ)
    {D : Set X} (hD : μ Dᶜ = 0) {lam : ℝ}
    (hv : IsCovariantLyapunovField I F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn I F D lam)
    (hHS : Integrable (fun x ↦ hilbertSchmidtNorm (metricLieDeriv I F x)) μ) :
    lam = ⨍ x, (metricLieDeriv I F x (v x) (v x) / (2 * ‖v x‖ ^ 2)) ∂μ ∧
      lam = (μ.real Set.univ)⁻¹ *
        ∫ x, (metricLieDeriv I F x (v x) (v x) / (2 * ‖v x‖ ^ 2)) ∂μ :=
  prop_lyapunov_exponent_integral hF hcomp hmp herg hD hv hnondeg
    (integrable_metricLieDeriv_div_of_hilbertSchmidt hF hD hv.continuousOn
      (fun _ hx ↦ hv.ne_zero hx) hHS)

/-- Compact-manifold metric Rayleigh-quotient integral formula: on a compact Riemannian manifold
`X`, both `‖𝓛_F g‖_HS` and `(𝓛_F g)_x(v x, v x) / (2 * ‖v x‖^2)` are unconditionally
`μ`-integrable and `lam = μ(X)⁻¹ ∫_X ((𝓛_F g)_x(v x, v x) / (2 * ‖v x‖^2)) dμ`. -/
theorem prop_lyapunov_exponent_integral_of_compactSpace [CompactSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ]
    {F v : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ)
    {D : Set X} (hD : μ Dᶜ = 0) {lam : ℝ}
    (hv : IsCovariantLyapunovField I F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn I F D lam) :
    Integrable (fun x ↦ hilbertSchmidtNorm (metricLieDeriv I F x)) μ ∧
      Integrable (fun x ↦ metricLieDeriv I F x (v x) (v x) / (2 * ‖v x‖ ^ 2)) μ ∧
      lam = ⨍ x, (metricLieDeriv I F x (v x) (v x) / (2 * ‖v x‖ ^ 2)) ∂μ ∧
      lam = (μ.real Set.univ)⁻¹ *
        ∫ x, (metricLieDeriv I F x (v x) (v x) / (2 * ‖v x‖ ^ 2)) ∂μ := by
  let _ : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by simp)
  have hcomp := TauCeti.isCompleteVectorField_of_compactSpace (hF.of_le (by simp))
  have hcont_hs := continuous_hilbertSchmidtNorm_metricLieDeriv hF
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hcont_hs.norm.continuousOn
  have hHS : Integrable (fun x ↦ hilbertSchmidtNorm (metricLieDeriv I F x)) μ :=
    Integrable.of_bound hcont_hs.aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ hC (mem_image_of_mem _ (mem_univ x)))
  have hquot := integrable_metricLieDeriv_div_of_hilbertSchmidt hF hD hv.continuousOn
    (fun _ hx ↦ hv.ne_zero hx) hHS
  exact ⟨hHS, hquot, prop_lyapunov_exponent_integral hF hcomp hmp herg hD hv hnondeg hquot⟩

/-- CLF-independent upper bound `|lam| ≤ (1 / (2 * μ(X))) ∫_X ‖(𝓛_F g)_x‖_HS dμ` on any
nondegenerate Lyapunov exponent admitting a covariant Lyapunov field. -/
theorem abs_lyapunov_exponent_le_integral_hilbertSchmidtNorm
    {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ]
    {F v : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F)
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ)
    {D : Set X} (hD : μ Dᶜ = 0) {lam : ℝ}
    (hv : IsCovariantLyapunovField I F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn I F D lam)
    (hHS : Integrable (fun x ↦ hilbertSchmidtNorm (metricLieDeriv I F x)) μ) :
    |lam| ≤ (1 / (2 * μ.real Set.univ)) *
      ∫ x, hilbertSchmidtNorm (metricLieDeriv I F x) ∂μ := by
  have hquot := integrable_metricLieDeriv_div_of_hilbertSchmidt hF hD hv.continuousOn
    (fun _ hx ↦ hv.ne_zero hx) hHS
  have hlam := (prop_lyapunov_exponent_integral hF hcomp hmp herg hD hv hnondeg hquot).2
  have hinv_nn : 0 ≤ (μ.real Set.univ)⁻¹ := inv_nonneg.mpr measureReal_nonneg
  rw [hlam, abs_mul, abs_of_nonneg hinv_nn]
  calc (μ.real Set.univ)⁻¹ *
        |∫ x, (metricLieDeriv I F x (v x) (v x) / (2 * ‖v x‖ ^ 2)) ∂μ|
      ≤ (μ.real Set.univ)⁻¹ *
          ∫ x, |metricLieDeriv I F x (v x) (v x) / (2 * ‖v x‖ ^ 2)| ∂μ :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hinv_nn
    _ ≤ (μ.real Set.univ)⁻¹ *
          ∫ x, (1 / 2 : ℝ) * hilbertSchmidtNorm (metricLieDeriv I F x) ∂μ := by
        refine mul_le_mul_of_nonneg_left (integral_mono hquot.abs (hHS.const_mul _) fun x ↦ ?_)
          hinv_nn
        exact abs_metricLieDeriv_div_two_mul_norm_sq_le F x (v x)
    _ = (1 / (2 * μ.real Set.univ)) * ∫ x, hilbertSchmidtNorm (metricLieDeriv I F x) ∂μ := by
        rw [integral_const_mul]; ring

/-- Unconditional compact-manifold upper bound
`|lam| ≤ (1 / (2 * μ(X))) ∫_X ‖(𝓛_F g)_x‖_HS dμ`. -/
theorem abs_lyapunov_exponent_le_integral_hilbertSchmidtNorm_of_compactSpace [CompactSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ]
    {F v : (x : X) → TangentSpace I x} (hF : CMDiff ∞ (T% F))
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ)
    {D : Set X} (hD : μ Dᶜ = 0) {lam : ℝ}
    (hv : IsCovariantLyapunovField I F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn I F D lam) :
    |lam| ≤ (1 / (2 * μ.real Set.univ)) *
      ∫ x, hilbertSchmidtNorm (metricLieDeriv I F x) ∂μ := by
  let _ : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by simp)
  exact abs_lyapunov_exponent_le_integral_hilbertSchmidtNorm hF
    (TauCeti.isCompleteVectorField_of_compactSpace (hF.of_le (by simp))) hmp herg hD hv hnondeg
    (prop_lyapunov_exponent_integral_of_compactSpace hF hmp herg hD hv hnondeg).1

/-- Compact-manifold converse ergodic characterization: on a compact Riemannian manifold `X` with
an ergodic finite `μ`-invariant flow of a smooth vector field `F`, if a continuous nonvanishing
vector field `v` on an invariant full-measure domain `D` (`μ Dᶜ = 0`) has `C¹` norm along
trajectories and satisfies `(𝓛_F v)_x = -b(x) v(x)` on `D`, then `c(x) = b(x) + (𝓛_F ln ‖v‖)(x)`
equals `(1 / 2) (𝓛_F g)_x(w x, w x)` on `D`, is unconditionally `μ`-integrable, and makes `v` a
covariant Lyapunov field with exponent `<c>` on an invariant full-measure subdomain `D' ⊆ D`; if
`ln ‖v‖` and `𝓛_F (ln ‖v‖)` are also `μ`-integrable, then `b` is integrable and `<b> = <c>`. -/
theorem prop_clf_of_global_equation_of_compactSpace [CompactSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {F v : (x : X) → TangentSpace I x} {b : X → ℝ} (hF : CMDiff ∞ (T% F))
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ)
    {D : Set X} (hD_inv : IsFlowInvariant F D) (hD_full : μ Dᶜ = 0)
    (hv_cont : ContinuousOn (fun x ↦ (⟨x, v x⟩ : TangentBundle I X)) D)
    (hv_ne : ∀ x ∈ D, v x ≠ 0)
    (hv_norm : ∀ x ∈ D, ContDiff ℝ 1 (fun t : ℝ ↦ ‖v (TauCeti.flowOf F t x)‖))
    (heq : ∀ x ∈ D, HasFlowLieDerivAt I F v x (-b x • v x)) :
    (∀ x ∈ D, b x + flowScalarLieDeriv F (fun y ↦ Real.log ‖v y‖) x =
      (1 / 2 : ℝ) * metricLieDeriv I F x (normalizeVectorField v x) (normalizeVectorField v x)) ∧
    Integrable (fun x ↦ b x + flowScalarLieDeriv F (fun y ↦ Real.log ‖v y‖) x) μ ∧
    (∃ D' ⊆ D, μ D'ᶜ = 0 ∧ IsFlowInvariant F D' ∧
      IsCovariantLyapunovField I F D' v
        (⨍ x, (b x + flowScalarLieDeriv F (fun y ↦ Real.log ‖v y‖) x) ∂μ)) ∧
    (Integrable (fun x ↦ Real.log ‖v x‖) μ →
      Integrable (flowScalarLieDeriv F (fun y ↦ Real.log ‖v y‖)) μ →
      Integrable b μ ∧
        ⨍ x, b x ∂μ = ⨍ x, (b x + flowScalarLieDeriv F (fun y ↦ Real.log ‖v y‖) x) ∂μ) := by
  let _ : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by simp)
  have hcomp := TauCeti.isCompleteVectorField_of_compactSpace (hF.of_le (by simp))
  let w := normalizeVectorField v
  let c : X → ℝ := fun x ↦ b x + flowScalarLieDeriv F (fun y ↦ Real.log ‖v y‖) x
  have hunit : ∀ y ∈ D, ‖w y‖ = 1 := fun y hy ↦ norm_normalizeVectorField (hv_ne y hy)
  have hc_on_D (x : X) (hx : x ∈ D) : c x = (1 / 2 : ℝ) * metricLieDeriv I F x (w x) (w x) :=
    eq_half_metricLieDeriv_of_hasFlowLieDerivAt_unit_on hF hD_inv hunit hx
      (hasFlowLieDerivAt_normalizeVectorField (hv_ne x hx)
        ((hv_norm x hx).differentiable one_ne_zero 0) (heq x hx))
  have hc_quot (x : X) (hx : x ∈ D) :
      c x = metricLieDeriv I F x (v x) (v x) / (2 * ‖v x‖ ^ 2) := by
    rw [hc_on_D x hx]
    dsimp only [w]
    rw [normalizeVectorField_apply, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
      div_eq_mul_inv (metricLieDeriv I F x (v x) (v x)), mul_inv, sq, mul_inv]
    ring
  have hcont_hs := continuous_hilbertSchmidtNorm_metricLieDeriv hF
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hcont_hs.norm.continuousOn
  have hHS : Integrable (fun x ↦ hilbertSchmidtNorm (metricLieDeriv I F x)) μ :=
    Integrable.of_bound hcont_hs.aestronglyMeasurable M
      (Eventually.of_forall fun x ↦ hM (mem_image_of_mem _ (mem_univ x)))
  have hquot_int := integrable_metricLieDeriv_div_of_hilbertSchmidt hF hD_full hv_cont hv_ne hHS
  have hc_int : Integrable c μ := by
    refine hquot_int.congr ?_
    filter_upwards [mem_ae_iff.mpr hD_full] with x hx using (hc_quot x hx).symm
  obtain ⟨hex, havg⟩ :=
    prop_clf_of_global_equation hF hcomp hmp herg hD_inv hD_full hv_cont hv_ne hv_norm heq hc_int
  exact ⟨hc_on_D, hc_int, hex, havg⟩

/-- Unconditional global `C¹`-norm compact-manifold converse characterization: when `v` is
continuous and nowhere vanishing on `X` with `‖v‖` of class `C¹` on `X` and
`(𝓛_F v)_x = -b(x) v(x)` on `X`, both `b` and `c` are `μ`-integrable, `<b> = <c>`, and `v` is a
covariant Lyapunov field with exponent `<b>` on a full-measure invariant set `D' ⊆ X`. -/
theorem prop_clf_of_global_equation_of_compactSpace_univ [CompactSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {F v : (x : X) → TangentSpace I x} {b : X → ℝ} (hF : CMDiff ∞ (T% F))
    (hmp : ∀ t : ℝ, MeasurePreserving (TauCeti.flowOf F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf F) μ)
    (hv_cont : Continuous (fun x ↦ (⟨x, v x⟩ : TangentBundle I X)))
    (hv_ne : ∀ x : X, v x ≠ 0)
    (hv_norm : CMDiff 1 (fun x : X ↦ ‖v x‖))
    (heq : ∀ x : X, HasFlowLieDerivAt I F v x (-b x • v x)) :
    Integrable b μ ∧
      ⨍ x, b x ∂μ =
        ⨍ x, (b x + flowScalarLieDeriv F (fun y ↦ Real.log ‖v y‖) x) ∂μ ∧
      ∃ D' : Set X, μ D'ᶜ = 0 ∧ IsFlowInvariant F D' ∧
        IsCovariantLyapunovField I F D' v (⨍ x, b x ∂μ) := by
  let _ : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by simp)
  have hF₁ : CMDiff 1 (T% F) := hF.of_le (by simp)
  have hcomp := TauCeti.isCompleteVectorField_of_compactSpace hF₁
  have hv_norm_traj (x : X) (_ : x ∈ (univ : Set X)) :
      ContDiff ℝ 1 (fun t : ℝ ↦ ‖v (TauCeti.flowOf F t x)‖) := by
    refine contMDiff_iff_contDiff.mp (hv_norm.comp fun t ↦ ?_)
    exact TauCeti.contMDiffAt_flowOf_comp le_rfl hF₁ contMDiffAt_id contMDiffAt_const
      (hcomp.mem_flowDomain t x)
  have hlog_c1 : CMDiff 1 (fun x : X ↦ Real.log ‖v x‖) := fun x ↦
    (contMDiffAt_iff_contDiffAt.mpr
      (Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr (hv_ne x)))).comp x (hv_norm x)
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hlog_c1.continuous.norm.continuousOn
  have hlog_int : Integrable (fun x : X ↦ Real.log ‖v x‖) μ :=
    Integrable.of_bound hlog_c1.continuous.aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ hC (mem_image_of_mem _ (mem_univ x)))
  have hLlog_int := (integral_flowScalarLieDeriv_eq_zero_of_compactSpace hF₁ hmp hlog_c1).1
  obtain ⟨-, -, ⟨D', -, hD'_null, hD'_inv, hclf⟩, havg⟩ :=
    prop_clf_of_global_equation_of_compactSpace hF hmp herg (isFlowInvariant_univ F) (by simp)
      hv_cont.continuousOn (fun x _ ↦ hv_ne x) hv_norm_traj fun x _ ↦ heq x
  obtain ⟨hb_int, hba⟩ := havg hlog_int hLlog_int
  exact ⟨hb_int, hba, D', hD'_null, hD'_inv, hba ▸ hclf⟩

end MetricIntegralAndCompact

/-! ### 3. Euclidean coordinate formulas on `EuclideanSpace ℝ (Fin n)` (Section 6) -/

section EuclideanFormulas

variable {n : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
  [BorelSpace (EuclideanSpace ℝ (Fin n))]

omit [MeasurableSpace (EuclideanSpace ℝ (Fin n))] [BorelSpace (EuclideanSpace ℝ (Fin n))] in
/-- On `EuclideanSpace ℝ (Fin n)`, the exponent field of a unit-norm covariant Lyapunov field `w`
associated with a nondegenerate Lyapunov exponent `lam` equals `⟪DF_x (w x), w x⟫`. -/
theorem clfExponentField_euclideanSpace_unit
    {F w : (x : EuclideanSpace ℝ (Fin n)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x}
    (hF : CMDiff ∞ (T% F))
    (hcomp : TauCeti.IsCompleteVectorField (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) F)
    {D : Set (EuclideanSpace ℝ (Fin n))} {lam : ℝ}
    (hw : IsCovariantLyapunovField 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) F D w lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) F D lam)
    (hunit : ∀ x ∈ D, ‖w x‖ = 1) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    clfExponentField 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) F w x =
      inner ℝ (fderiv ℝ F x (w x)) (w x) := by
  have hc := (prop_normalized_clf_equation hF hcomp hw hnondeg hunit).2.1 x hx
  exact hc.trans (half_metricLieDeriv_euclideanSpace_self
    (contMDiff_vectorSpace_iff_contDiff.mp hF) x (w x))

/-- Euclidean coordinate integral formula `lam = μ(X)⁻¹ ∫_X (⟪DF_x (v x), v x⟫ / ‖v x‖^2) dμ`
for a nondegenerate Lyapunov exponent on `EuclideanSpace ℝ (Fin n)`. -/
theorem lyapunov_exponent_integral_euclideanSpace
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ] [NeZero μ]
    {F v : (x : EuclideanSpace ℝ (Fin n)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x}
    (hF : CMDiff ∞ (T% F))
    (hcomp : TauCeti.IsCompleteVectorField (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) F)
    (hmp : ∀ t : ℝ, MeasurePreserving
      (TauCeti.flowOf (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow
      (TauCeti.flowOf (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) F) μ)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : μ Dᶜ = 0) {lam : ℝ}
    (hv : IsCovariantLyapunovField 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) F D lam)
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      inner ℝ (fderiv ℝ F x (v x)) (v x) / ‖(v x : EuclideanSpace ℝ (Fin n))‖ ^ 2) μ) :
    lam = (μ.real Set.univ)⁻¹ * ∫ x,
      (inner ℝ (fderiv ℝ F x (v x)) (v x) / ‖(v x : EuclideanSpace ℝ (Fin n))‖ ^ 2) ∂μ := by
  have hF_cd : ContDiff ℝ ∞ F := contMDiff_vectorSpace_iff_contDiff.mp hF
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦
        metricLieDeriv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) F x (v x) (v x) / (2 * ‖v x‖ ^ 2)) =
      fun x ↦ inner ℝ (fderiv ℝ F x (v x)) (v x) / ‖(v x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
    funext x
    have hhalf := half_metricLieDeriv_euclideanSpace_self hF_cd x (v x)
    have hm : metricLieDeriv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) F x (v x) (v x) =
        2 * inner ℝ (fderiv ℝ F x (v x)) (v x) := by linarith
    rw [hm, norm_tangentSpace_vectorSpace]
    exact mul_div_mul_left _ _ two_ne_zero
  have hres := (prop_lyapunov_exponent_integral hF hcomp hmp herg hD hv hnondeg (hfun ▸ hint)).2
  rwa [hfun] at hres

/-- Euclidean coordinate Jacobian upper bound on `|lam|` on `EuclideanSpace ℝ (Fin n)`. -/
theorem abs_lyapunov_exponent_le_euclideanSpace
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ] [NeZero μ]
    {F v : (x : EuclideanSpace ℝ (Fin n)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x}
    (hF : CMDiff ∞ (T% F))
    (hcomp : TauCeti.IsCompleteVectorField (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) F)
    (hmp : ∀ t : ℝ, MeasurePreserving
      (TauCeti.flowOf (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) F t) μ μ)
    (herg : MeasureTheory.IsErgodicSemiflow
      (TauCeti.flowOf (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) F) μ)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : μ Dᶜ = 0) {lam : ℝ}
    (hv : IsCovariantLyapunovField 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) F D v lam)
    (hnondeg : IsNondegenerateLyapunovExponentOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) F D lam)
    (hHS : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.sqrt ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        (fderiv ℝ F x (EuclideanSpace.single i 1) j) *
          (fderiv ℝ F x (EuclideanSpace.single i 1) j +
            fderiv ℝ F x (EuclideanSpace.single j 1) i))) μ) :
    |lam| ≤ (μ.real Set.univ)⁻¹ * ∫ x,
      Real.sqrt ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        (fderiv ℝ F x (EuclideanSpace.single i 1) j) *
          (fderiv ℝ F x (EuclideanSpace.single i 1) j +
            fderiv ℝ F x (EuclideanSpace.single j 1) i)) ∂μ := by
  have hF_cd : ContDiff ℝ ∞ F := contMDiff_vectorSpace_iff_contDiff.mp hF
  have hhalf_eq (x : EuclideanSpace ℝ (Fin n)) :
      hilbertSchmidtNorm (metricLieDeriv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) F x) =
        2 * Real.sqrt ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          (fderiv ℝ F x (EuclideanSpace.single i 1) j) *
            (fderiv ℝ F x (EuclideanSpace.single i 1) j +
              fderiv ℝ F x (EuclideanSpace.single j 1) i)) := by
    linarith [half_hilbertSchmidtNorm_metricLieDeriv_euclideanSpace hF_cd x]
  have hHS_man : Integrable (fun x ↦
      hilbertSchmidtNorm (metricLieDeriv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) F x)) μ :=
    (hHS.const_mul 2).congr (Eventually.of_forall fun x ↦ (hhalf_eq x).symm)
  have hbd :=
    abs_lyapunov_exponent_le_integral_hilbertSchmidtNorm hF hcomp hmp herg hD hv hnondeg hHS_man
  simp_rw [hhalf_eq, integral_const_mul] at hbd
  calc |lam|
      ≤ (1 / (2 * μ.real Set.univ)) * (2 * ∫ x, Real.sqrt ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          (fderiv ℝ F x (EuclideanSpace.single i 1) j) *
            (fderiv ℝ F x (EuclideanSpace.single i 1) j +
              fderiv ℝ F x (EuclideanSpace.single j 1) i)) ∂μ) := hbd
    _ = (μ.real Set.univ)⁻¹ * ∫ x, Real.sqrt ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          (fderiv ℝ F x (EuclideanSpace.single i 1) j) *
            (fderiv ℝ F x (EuclideanSpace.single i 1) j +
              fderiv ℝ F x (EuclideanSpace.single j 1) i)) ∂μ := by ring

end EuclideanFormulas

end Papers.arxiv_2301_12543
